-- SPDX-License-Identifier: Apache-2.0
module

import Mathlib.Tactic.IntervalCases
public import Kernels.TmlFa4Fwd.Proof.Ref.LoaderLedger
import Kernels.TmlFa4Fwd.Proof.Ref.LoaderV5
import Kernels.TmlFa4Fwd.Proof.Ref.ValuesLoader
import Lemmas.Hw.Tensor.LoadBox
import Tactics.KernelRfl
public import Kernels.TmlFa4Fwd.Proof.Ref.TraceStart
import Kernels.TmlFa4Fwd.Proof.Cert.Shard0
import Lemmas.V5.SiteStep.Sync

public section

/-! # The loader warps' trace facts (`Ref/TraceLoader.lean`)

Every event of a loader state is classified (`EvCls`) from the role's event shapes (`Loader.Ev`)
and its ledger (`Ref/LoaderLedger.lean`): mbarrier polls with their parities, the arrivals and
tensor copies of warp 14's TMA groups after won elections and their gates, the K/V arrive-ons and
their gates, the `cp.async` copies, and the events no mbarrier fact is about. From the classes:
the loader's rows (`rows`, for `Ref/Facts.lean`) and the loader's gates (`ldFacts`). -/

namespace PTX.Kernels.TmlFa4Fwd.Proof.TraceLoader
open PTX PTX.V5 PTX.V5.Core PTX.Kernels.TmlFa4Fwd.Proof.Iface PTX.Kernels.TmlFa4Fwd.Proof.Thread
open PTX.Kernels.TmlFa4Fwd.Proof.Arith32 PTX.Kernels.TmlFa4Fwd.Proof.Loader PTX.MbarRing

noncomputable section
variable {p : Params} {L : Launch} {m : Mem0} {X : Execution}

theorem succ_ne_setmax {p : Params} {L : Launch} {g w : Nat} {d : D} {e : Event} {d' : D}
    (h : succ p L g w d e = some (some d')) : d'.site ≠ .setmax := by
  rcases d with ⟨s, v, kk⟩
  intro hs
  cases s <;> simp only [succ, word32, toExit] at h <;> (repeat' split at h) <;>
    (try simp only [Option.some.injEq, reduceCtorEq,
      Option.map_eq_some_iff] at h) <;>
    (try obtain ⟨_, hT, h⟩ := h) <;> (try subst h) <;>
    (try simp only [D.ite, D.iteS, D.mk', scAt, afterTotal, scanExit, loopHead,
      passStart, pgEnter, pkStart, afterArrive, afterPrime, afterWarm, afterTail, warmEnd,
      steadyEnd, groupEnd, teNext, teElected, dwNext] at hs) <;>
    (repeat' split at hs) <;> (try simp at hs)
  all_goals
    simp only [afterTiles] at hT
    repeat' split at hT
    all_goals simp only [Option.some.injEq, reduceCtorEq] at hT
    all_goals subst hT; simp only [D.ite, D.mk'] at hs; split at hs <;> simp at hs

/-! ## The events of a loader state, classified -/

/-- Thread `g` won a full-mask election before its event `k`. -/
@[expose] def WonBefore (L : Launch) (X : Execution) (g k : Nat) : Prop :=
  ∃ i < k, ∃ pc inst, X.get (g, i) = some ⟨pc, .elect 4294967295 inst (lane L g)⟩

/-- The kinds no mbarrier fact is about. -/
@[expose] def QuietK : Kind → Prop
  | .rd .. | .wr .. | .shfl .. | .vote .. | .elect .. | .setMaxReg .. | .asyncCommit | .exit => True
  | _ => False

/-- The object a full object's producer polls before producing. -/
@[expose] def partner : Mb → Mb
  | .qFull st => .qEmpty st
  | .biasFull st => .biasEmpty st
  | .kvFull j => .kvEmpty j
  | b => b

/-- **The loader's event classes** at a ledger state. -/
@[expose] def EvCls (L : Launch) (X : Execution) (g k : Nat) (e : Event) : Prop :=
  QuietK e.kind ∨
  (∃ (c : Mb) (par : Nat) (ok : Bool), e.kind = .wait (c.loc L (cta L g)) par ok true .cta ∧
    c.Poller L g ∧
    par % 2 = (polls L X g k c + c.pollOffset) % 2) ∨
  (∃ c : Mb, e.kind = .arrive (c.loc L (cta L g)) 32768 1 true .cta ∧ Iface.warp L g = 14 ∧
    (∃ st, c = .qFull st ∨ c = .biasFull st) ∧ WonBefore L X g k ∧
    arrs L X g k c < polls L X g k (partner c)) ∨
  (∃ j : Fin 3, e.kind = .asyncArrive ((Mb.kvFull j).loc L (cta L g)) true ∧ IsLd L g ∧
    arriveOns L X g k (.kvFull j) < polls L X g k (.kvEmpty j)) ∨
  (∃ (a : Nat) (sp : TensorCopy.Spec) (c : Mb), e.kind = .tensorIssue a sp ∧
    sp.mbar = c.loc L (cta L g) ∧ Iface.warp L g = 14 ∧
    (∃ st, c = .qFull st ∨ c = .biasFull st) ∧ WonBefore L X g k ∧
    issues L X g k c + 1 ≤ 2 * arrs L X g k c) ∨
  (∃ s : AsyncCopy.Spec, e.kind = .copy s ∧ s.completion = .asyncGroup)


/-- The hypotheses of a classification at site `s`. -/
@[expose] def ClsOK (p : Params) (L : Launch) (X : Execution) (g k : Nat) (b W : Bool)
    (s : Site) : Prop :=
  ∀ (v : V) (kk : Fin 2) (e : Event) (j A R : Nat) (t6 : Bool), Words b W s v j A R →
    Counts L X g k W (snap b W s j A R t6) → ElectBefore L X g k s →
    Ev p L g (wOf b) ⟨s, v, kk⟩ e → (∀ f, e.kind ≠ .ub f) → Iface.warp L g = wOf b →
    EvCls L X g k e

set_option hygiene false in
macro "quietk" : tactic => `(tactic| (
  intro v kk e j A R t6 hw hC hb hEv hub hwp
  refine Or.inl ?_
  simp only [Ev] at hEv
  first
    | (obtain ⟨_, _, _, hk⟩ := hEv; simp [QuietK, hk]; done)
    | (obtain ⟨_, _, hk⟩ := hEv; simp [QuietK, hk]; done)
    | (obtain ⟨_, hk⟩ := hEv; simp [QuietK, hk]; done)
    | (rcases hEv with ⟨_, hk⟩ | ⟨_, hk⟩ <;>
        first | exact absurd hk (hub _) | (simp [QuietK, hk]; done))
    | (rcases hEv with ⟨_, _, hk⟩ | ⟨_, hk⟩ <;>
        first | exact absurd hk (hub _) | (simp [QuietK, hk]; done))
    | (rcases hEv with ⟨_, _, _, hk⟩ | ⟨_, hk⟩ <;>
        first | exact absurd hk (hub _) | (simp [QuietK, hk]; done))
    | (rcases hEv with ⟨_, _, _, hk⟩ | ⟨_, hk⟩ <;>
        first | exact absurd hk (hub _) | (simp [QuietK, hk.2]; done))
    | (simp [QuietK, hEv]; done)))

section Cls
variable {g k : Nat} {b W : Bool}

theorem cls_setmax : ClsOK p L X g k b W .setmax := by quietk
theorem cls_word {sk : Epilogue.Scan} : ClsOK p L X g k b W (.word sk) := by
  intro v kk e j A R t6 hw hC hb hEv hub hwp
  refine Or.inl ?_
  cases sk <;> simp only [Ev] at hEv <;> rcases hEv with ⟨_, hk⟩ | ⟨_, hk⟩ <;>
    first | exact absurd hk (hub _) | simp [QuietK, hk]
theorem cls_down {sk : Epilogue.Scan} : ClsOK p L X g k b W (.down sk) := by quietk
theorem cls_up {sk : Epilogue.Scan} {i : Fin 5} : ClsOK p L X g k b W (.up sk i) := by quietk
theorem cls_total {sk : Epilogue.Scan} : ClsOK p L X g k b W (.total sk) := by quietk
theorem cls_vote {l : Bool} : ClsOK p L X g k b W (.vote l) := by quietk
theorem cls_pre {l : Bool} : ClsOK p L X g k b W (.pre l) := by quietk
theorem cls_tiles {l : Bool} : ClsOK p L X g k b W (.tiles l) := by quietk
theorem cls_q0 : ClsOK p L X g k b W .q0 := by quietk
theorem cls_q1 : ClsOK p L X g k b W .q1 := by quietk
theorem cls_uk : ClsOK p L X g k b W .uk := by quietk
theorem cls_pgLd {per : Per} {it : Fin 2} : ClsOK p L X g k b W (.pgLd per it) := by quietk
theorem cls_pgSt {per : Per} {it : Fin 2} : ClsOK p L X g k b W (.pgSt per it) := by quietk
theorem cls_rwSt {per : Per} {it : Fin 2} : ClsOK p L X g k b W (.rwSt per it) := by quietk
theorem cls_ptP {per : Per} {v : Bool} {it : Fin 2} : ClsOK p L X g k b W (.ptP per v it) := by
  quietk
theorem cls_ptR {per : Per} {v : Bool} {it : Fin 2} : ClsOK p L X g k b W (.ptR per v it) := by
  quietk
theorem cls_ptS {per : Per} {v : Bool} {it : Fin 2} : ClsOK p L X g k b W (.ptS per v it) := by
  quietk
theorem cls_lw {per : Per} {v : Bool} {h : Fin 2} : ClsOK p L X g k b W (.lw per v h) := by
  quietk
theorem cls_xl {per : Per} {v : Bool} {i : Fin 16} : ClsOK p L X g k b W (.xl per v i) := by
  quietk
theorem cls_xh {per : Per} {v : Bool} {i : Fin 16} : ClsOK p L X g k b W (.xh per v i) := by
  quietk
theorem cls_commit {per : Per} {v : Bool} : ClsOK p L X g k b W (.commit per v) := by quietk
theorem cls_te {t : Fin 7} {i : Fin 3} : ClsOK p L X g k b W (.te t i) := by quietk
theorem cls_de : ClsOK p L X g k b W .de := by quietk
theorem cls_exit : ClsOK p L X g k b W .exit := by quietk
theorem cls_cp {per : Per} {v : Bool} {i : Fin 16} {c : Fin 2} :
    ClsOK p L X g k b W (.cp per v i c) := by
  intro v kk e j A R t6 hw hC hb hEv hub hwp
  noub hEv
  obtain ⟨n, hk⟩ := hEv
  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨_, hk, rfl⟩))))

theorem isLd_of {g : Nat} {b : Bool} (h : Iface.warp L g = wOf b) : IsLd L g := by
  cases b <;> simp_all [IsLd, wOf]

theorem w14_of {g : Nat} (h : Iface.warp L g = wOf false) : Iface.warp L g = 14 := h

theorem par_ofNat {n : Nat} (h : n < 2) : (truncBits 32 (BitVec.ofNat 64 n)).toNat % 2 = n := by
  simp [truncBits]; omega

set_option hygiene false in
/-- Close a poll's class: the poller, then the parity from the counts. -/
macro "pcls" b0:term:max hk:term:max hpl:term:max : tactic => `(tactic| (
  refine Or.inr (Or.inl ⟨$b0, _, _, $hk, $hpl, ?_⟩)
  have hc0 := (hC.1 $b0).1
  simp [FP, snap, kvPos, ph, prog, late4, blkPh, pkt, pbase, cnt, dqDone, daDone, pollsOf,
    Mb.pollOffset, bit] at hc0
  rw [hc0]
  simp [truncBits, Mb.pollOffset] <;> (try split_ifs) <;> omega))

theorem cls_slot (hp : Pre p L m) {per : Per} {hv : Bool} : ClsOK p L X g k b W (.slot per hv) := by
  intro v kk e j A R t6 hw hC hb hEv hub hwp
  obtain ⟨ok, hk⟩ := hEv
  have hS := hw.2.2.1
  cases per <;> cases hv
  · have hk2 : e.kind = .wait (smLoc L g (addi (sbW L) 56) 0) 1 ok true .cta := hk
    rw [loc_addi' hp (.kvEmpty 0) (o := 56) rfl] at hk2
    pcls (Mb.kvEmpty 0) hk2 (isLd_of hwp)
  · have hk2 : e.kind = .wait (smLoc L g (addi (sbW L) 64) 0) 1 ok true .cta := hk
    rw [loc_addi' hp (.kvEmpty 1) (o := 64) rfl] at hk2
    pcls (Mb.kvEmpty 1) hk2 (isLd_of hwp)
  · obtain ⟨⟨h1, h2⟩, -⟩ := hS
    have hk2 : e.kind = .wait (smLoc L g (addi (add32 (sbW L) (shl v.slot 3)) 56) 0)
      ((truncBits 32 v.par).toNat % 2) ok true .cta := hk
    rw [h1, loc_kvE hp, h2] at hk2
    pcls (Mb.kvEmpty ⟨j % 3, Nat.mod_lt _ (by decide)⟩) hk2 (isLd_of hwp)
  · obtain ⟨hS, -⟩ := hS
    have hk2 : e.kind = .wait (smLoc L g (addi (add32 (sbW L) (shl (nslot v.slot) 3)) 56) 0)
      ((truncBits 32 (npar v.slot v.par)).toNat % 2) ok true .cta := hk
    rw [hS.next.1, loc_kvE hp, hS.next.2] at hk2
    pcls (Mb.kvEmpty ⟨(j + 1) % 3, Nat.mod_lt _ (by decide)⟩) hk2 (isLd_of hwp)
  · obtain ⟨⟨h1, h2⟩, -⟩ := hS
    have hk2 : e.kind = .wait (smLoc L g (addi (add32 (sbW L) (shl v.slot 3)) 56) 0)
      ((truncBits 32 v.par).toNat % 2) ok true .cta := hk
    rw [h1, loc_kvE hp, h2] at hk2
    pcls (Mb.kvEmpty ⟨j % 3, Nat.mod_lt _ (by decide)⟩) hk2 (isLd_of hwp)
  · obtain ⟨hS, -⟩ := hS
    have hk2 : e.kind = .wait (smLoc L g (addi (add32 (sbW L) (shl (nslot v.slot) 3)) 56) 0)
      ((truncBits 32 (npar v.slot v.par)).toNat % 2) ok true .cta := hk
    rw [hS.next.1, loc_kvE hp, hS.next.2] at hk2
    pcls (Mb.kvEmpty ⟨(j + 1) % 3, Nat.mod_lt _ (by decide)⟩) hk2 (isLd_of hwp)

set_option hygiene false in
/-- Close a count inequality between two counters from the counts. -/
macro "ccnt" c1:term:max c2:term:max : tactic => `(tactic| (
  have h1 := hC.1 $c1
  have h2 := hC.1 $c2
  simp [FP, FA, FI, FO, snap, kvPos, ph, prog, late4, blkPh, pkt, pbase, cnt, dqDone, daDone,
    pollsOf, arrsOf, issOf, wb, partner, bit] at h1 h2 ⊢
  (try split_ifs at h1 h2 ⊢) <;> omega))

theorem wonBefore_of {g k : Nat} {s : Site} (hb : ElectBefore L X g k s) (hs : isWon s = true) :
    WonBefore L X g k := hb hs

theorem cls_tw_0 (hp : Pre p L m) : ClsOK p L X g k b W (.tw ⟨0, by omega⟩) := by
  intro v kk e j A R t6 hw hC hb hEv hub hwp
  obtain rfl : b = false := hw.1 rfl
  obtain ⟨ok, hk⟩ := hEv
  have hk2 : e.kind = .wait (smLoc L g (addi (sbW L) 16) 0) 1 ok true .cta := hk
  rw [loc_addi' hp (.qEmpty 0) (o := 16) rfl] at hk2
  pcls (Mb.qEmpty 0) hk2 (w14_of hwp)

theorem cls_tw_1 (hp : Pre p L m) : ClsOK p L X g k b W (.tw ⟨1, by omega⟩) := by
  intro v kk e j A R t6 hw hC hb hEv hub hwp
  obtain rfl : b = false := hw.1 rfl
  obtain ⟨ok, hk⟩ := hEv
  have hk2 : e.kind = .wait (smLoc L g (addi (sbW L) 336) 0) 1 ok
    true .cta := hk
  rw [loc_addi' hp (.biasEmpty 0) (o := 336) rfl] at hk2
  pcls (Mb.biasEmpty 0) hk2 (w14_of hwp)

theorem cls_tw_2 (hp : Pre p L m) : ClsOK p L X g k b W (.tw ⟨2, by omega⟩) := by
  intro v kk e j A R t6 hw hC hb hEv hub hwp
  obtain rfl : b = false := hw.1 rfl
  obtain ⟨ok, hk⟩ := hEv
  have hk2 : e.kind = .wait (smLoc L g (addi (sbW L) 24) 0) 1 ok true .cta := hk
  rw [loc_addi' hp (.qEmpty 1) (o := 24) rfl] at hk2
  pcls (Mb.qEmpty 1) hk2 (w14_of hwp)

theorem cls_tw_3 (hp : Pre p L m) : ClsOK p L X g k b W (.tw ⟨3, by omega⟩) := by
  intro v kk e j A R t6 hw hC hb hEv hub hwp
  obtain rfl : b = false := hw.1 rfl
  obtain ⟨ok, hk⟩ := hEv
  have hk2 : e.kind = .wait (smLoc L g (addi (sbW L) 344) 0) 1 ok
    true .cta := hk
  rw [loc_addi' hp (.biasEmpty 1) (o := 344) rfl] at hk2
  pcls (Mb.biasEmpty 1) hk2 (w14_of hwp)

theorem cls_tw_4 (hp : Pre p L m) : ClsOK p L X g k b W (.tw ⟨4, by omega⟩) := by
  intro v kk e j A R t6 hw hC hb hEv hub hwp
  obtain rfl : b = false := hw.1 rfl
  obtain ⟨ok, hk⟩ := hEv
  have hk2 : e.kind = .wait (smLoc L g (addi (sbW L) 336) 0) ((truncBits 32 v.bq0).toNat % 2) ok
    true .cta := hk
  rw [loc_addi' hp (.biasEmpty 0) (o := 336) rfl] at hk2
  have hB := ((hw.2.2.2.1 rfl).2.1 (.inl rfl)).1
  rw [hB] at hk2
  pcls (Mb.biasEmpty 0) hk2 (w14_of hwp)

theorem cls_tw_5 (hp : Pre p L m) : ClsOK p L X g k b W (.tw ⟨5, by omega⟩) := by
  intro v kk e j A R t6 hw hC hb hEv hub hwp
  obtain rfl : b = false := hw.1 rfl
  obtain ⟨ok, hk⟩ := hEv
  have hk2 : e.kind = .wait (smLoc L g (addi (sbW L) 344) 0) ((truncBits 32 v.bq1).toNat % 2) ok
    true .cta := hk
  rw [loc_addi' hp (.biasEmpty 1) (o := 344) rfl] at hk2
  have hB := (hw.2.2.2.1 rfl).2.1 (.inr rfl)
  rw [hB.2, hB.1] at hk2
  pcls (Mb.biasEmpty 1) hk2 (w14_of hwp)

theorem cls_tw_6 (hp : Pre p L m) : ClsOK p L X g k b W (.tw ⟨6, by omega⟩) := by
  intro v kk e j A R t6 hw hC hb hEv hub hwp
  obtain rfl : b = false := hw.1 rfl
  obtain ⟨ok, hk⟩ := hEv
  have hk2 : e.kind = .wait (smLoc L g (addi (sbW L) 336) 0) ((truncBits 32 v.bq0).toNat % 2) ok
    true .cta := hk
  rw [loc_addi' hp (.biasEmpty 0) (o := 336) rfl] at hk2
  have hB := (hw.2.2.2.1 rfl).2.2 rfl
  rw [hB] at hk2
  pcls (Mb.biasEmpty 0) hk2 (w14_of hwp)

theorem cls_ta_0 (hp : Pre p L m) : ClsOK p L X g k b W (.ta ⟨0, by omega⟩) := by
  intro v kk e j A R t6 hw hC hb hEv hub hwp
  obtain rfl : b = false := hw.1 rfl
  obtain rfl : W = true := hw.2.1 rfl
  have hk : e.kind = .arrive (smLoc L g (sbW L) 0) 32768 1 true .cta := hEv
  rw [loc_sb' hp (.qFull 0) (o := 0) rfl] at hk
  refine Or.inr (Or.inr (Or.inl ⟨.qFull 0, hk, w14_of hwp, ⟨0, .inl rfl⟩, hb rfl, ?_⟩))
  ccnt (Mb.qFull 0) (Mb.qEmpty 0)

theorem cls_tc_0_0 (hp : Pre p L m) :
    ClsOK p L X g k b W (.tc ⟨0, by omega⟩ ⟨0, by omega⟩) := by
  intro v kk e j A R t6 hw hC hb hEv hub hwp
  obtain rfl : b = false := hw.1 rfl
  obtain rfl : W = true := hw.2.1 rfl
  noub hEv
  obtain ⟨a, sp, hk, hm⟩ := hEv
  have hm : sp.mbar = smLoc L g (sbW L) 0 := hm
  rw [loc_sb' hp (.qFull 0) (o := 0) rfl] at hm
  refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨a, sp, .qFull 0, hk, hm, w14_of hwp,
    ⟨0, .inl rfl⟩,
    hb rfl, ?_⟩))))
  ccnt (Mb.qFull 0) (Mb.qFull 0)

theorem cls_tc_0_1 (hp : Pre p L m) :
    ClsOK p L X g k b W (.tc ⟨0, by omega⟩ ⟨1, by omega⟩) := by
  intro v kk e j A R t6 hw hC hb hEv hub hwp
  obtain rfl : b = false := hw.1 rfl
  obtain rfl : W = true := hw.2.1 rfl
  noub hEv
  obtain ⟨a, sp, hk, hm⟩ := hEv
  have hm : sp.mbar = smLoc L g (sbW L) 0 := hm
  rw [loc_sb' hp (.qFull 0) (o := 0) rfl] at hm
  refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨a, sp, .qFull 0, hk, hm, w14_of hwp,
    ⟨0, .inl rfl⟩,
    hb rfl, ?_⟩))))
  ccnt (Mb.qFull 0) (Mb.qFull 0)

theorem cls_ta_1 (hp : Pre p L m) : ClsOK p L X g k b W (.ta ⟨1, by omega⟩) := by
  intro v kk e j A R t6 hw hC hb hEv hub hwp
  obtain rfl : b = false := hw.1 rfl
  obtain rfl : W = true := hw.2.1 rfl
  have hk : e.kind = .arrive (smLoc L g (addi (sbW L) 320) 0) 32768 1 true .cta := hEv
  rw [loc_addi' hp (.biasFull 0) (o := 320) rfl] at hk
  refine Or.inr (Or.inr (Or.inl ⟨.biasFull 0, hk, w14_of hwp, ⟨0, .inr rfl⟩, hb rfl, ?_⟩))
  ccnt (Mb.biasFull 0) (Mb.biasEmpty 0)

theorem cls_tc_1_0 (hp : Pre p L m) :
    ClsOK p L X g k b W (.tc ⟨1, by omega⟩ ⟨0, by omega⟩) := by
  intro v kk e j A R t6 hw hC hb hEv hub hwp
  obtain rfl : b = false := hw.1 rfl
  obtain rfl : W = true := hw.2.1 rfl
  noub hEv
  obtain ⟨a, sp, hk, hm⟩ := hEv
  have hm : sp.mbar = smLoc L g (addi (sbW L) 320) 0 := hm
  rw [loc_addi' hp (.biasFull 0) (o := 320) rfl] at hm
  refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨a, sp, .biasFull 0, hk, hm, w14_of hwp,
    ⟨0, .inr rfl⟩,
    hb rfl, ?_⟩))))
  ccnt (Mb.biasFull 0) (Mb.biasFull 0)

theorem cls_tc_1_1 (hp : Pre p L m) :
    ClsOK p L X g k b W (.tc ⟨1, by omega⟩ ⟨1, by omega⟩) := by
  intro v kk e j A R t6 hw hC hb hEv hub hwp
  obtain rfl : b = false := hw.1 rfl
  obtain rfl : W = true := hw.2.1 rfl
  noub hEv
  obtain ⟨a, sp, hk, hm⟩ := hEv
  have hm : sp.mbar = smLoc L g (addi (sbW L) 320) 0 := hm
  rw [loc_addi' hp (.biasFull 0) (o := 320) rfl] at hm
  refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨a, sp, .biasFull 0, hk, hm, w14_of hwp,
    ⟨0, .inr rfl⟩,
    hb rfl, ?_⟩))))
  ccnt (Mb.biasFull 0) (Mb.biasFull 0)

theorem cls_ta_2 (hp : Pre p L m) : ClsOK p L X g k b W (.ta ⟨2, by omega⟩) := by
  intro v kk e j A R t6 hw hC hb hEv hub hwp
  obtain rfl : b = false := hw.1 rfl
  obtain rfl : W = true := hw.2.1 rfl
  have hk : e.kind = .arrive (smLoc L g (sbW L) 8) 32768 1 true .cta := hEv
  rw [loc_sb' hp (.qFull 1) (o := 8) rfl] at hk
  refine Or.inr (Or.inr (Or.inl ⟨.qFull 1, hk, w14_of hwp, ⟨1, .inl rfl⟩, hb rfl, ?_⟩))
  ccnt (Mb.qFull 1) (Mb.qEmpty 1)

theorem cls_tc_2_0 (hp : Pre p L m) :
    ClsOK p L X g k b W (.tc ⟨2, by omega⟩ ⟨0, by omega⟩) := by
  intro v kk e j A R t6 hw hC hb hEv hub hwp
  obtain rfl : b = false := hw.1 rfl
  obtain rfl : W = true := hw.2.1 rfl
  noub hEv
  obtain ⟨a, sp, hk, hm⟩ := hEv
  have hm : sp.mbar = smLoc L g (sbW L) 8 := hm
  rw [loc_sb' hp (.qFull 1) (o := 8) rfl] at hm
  refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨a, sp, .qFull 1, hk, hm, w14_of hwp,
    ⟨1, .inl rfl⟩,
    hb rfl, ?_⟩))))
  ccnt (Mb.qFull 1) (Mb.qFull 1)

theorem cls_tc_2_1 (hp : Pre p L m) :
    ClsOK p L X g k b W (.tc ⟨2, by omega⟩ ⟨1, by omega⟩) := by
  intro v kk e j A R t6 hw hC hb hEv hub hwp
  obtain rfl : b = false := hw.1 rfl
  obtain rfl : W = true := hw.2.1 rfl
  noub hEv
  obtain ⟨a, sp, hk, hm⟩ := hEv
  have hm : sp.mbar = smLoc L g (sbW L) 8 := hm
  rw [loc_sb' hp (.qFull 1) (o := 8) rfl] at hm
  refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨a, sp, .qFull 1, hk, hm, w14_of hwp,
    ⟨1, .inl rfl⟩,
    hb rfl, ?_⟩))))
  ccnt (Mb.qFull 1) (Mb.qFull 1)

theorem cls_ta_3 (hp : Pre p L m) : ClsOK p L X g k b W (.ta ⟨3, by omega⟩) := by
  intro v kk e j A R t6 hw hC hb hEv hub hwp
  obtain rfl : b = false := hw.1 rfl
  obtain rfl : W = true := hw.2.1 rfl
  have hk : e.kind = .arrive (smLoc L g (sbW L) 328) 32768 1 true .cta := hEv
  rw [loc_sb' hp (.biasFull 1) (o := 328) rfl] at hk
  refine Or.inr (Or.inr (Or.inl ⟨.biasFull 1, hk, w14_of hwp, ⟨1, .inr rfl⟩, hb rfl, ?_⟩))
  ccnt (Mb.biasFull 1) (Mb.biasEmpty 1)

theorem cls_tc_3_0 (hp : Pre p L m) :
    ClsOK p L X g k b W (.tc ⟨3, by omega⟩ ⟨0, by omega⟩) := by
  intro v kk e j A R t6 hw hC hb hEv hub hwp
  obtain rfl : b = false := hw.1 rfl
  obtain rfl : W = true := hw.2.1 rfl
  noub hEv
  obtain ⟨a, sp, hk, hm⟩ := hEv
  have hm : sp.mbar = smLoc L g (sbW L) 328 := hm
  rw [loc_sb' hp (.biasFull 1) (o := 328) rfl] at hm
  refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨a, sp, .biasFull 1, hk, hm, w14_of hwp,
    ⟨1, .inr rfl⟩,
    hb rfl, ?_⟩))))
  ccnt (Mb.biasFull 1) (Mb.biasFull 1)

theorem cls_tc_3_1 (hp : Pre p L m) :
    ClsOK p L X g k b W (.tc ⟨3, by omega⟩ ⟨1, by omega⟩) := by
  intro v kk e j A R t6 hw hC hb hEv hub hwp
  obtain rfl : b = false := hw.1 rfl
  obtain rfl : W = true := hw.2.1 rfl
  noub hEv
  obtain ⟨a, sp, hk, hm⟩ := hEv
  have hm : sp.mbar = smLoc L g (sbW L) 328 := hm
  rw [loc_sb' hp (.biasFull 1) (o := 328) rfl] at hm
  refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨a, sp, .biasFull 1, hk, hm, w14_of hwp,
    ⟨1, .inr rfl⟩,
    hb rfl, ?_⟩))))
  ccnt (Mb.biasFull 1) (Mb.biasFull 1)

theorem cls_ta_4 (hp : Pre p L m) : ClsOK p L X g k b W (.ta ⟨4, by omega⟩) := by
  intro v kk e j A R t6 hw hC hb hEv hub hwp
  obtain rfl : b = false := hw.1 rfl
  obtain rfl : W = true := hw.2.1 rfl
  have hk : e.kind = .arrive (smLoc L g (addi (sbW L) 320) 0) 32768 1 true .cta := hEv
  rw [loc_addi' hp (.biasFull 0) (o := 320) rfl] at hk
  refine Or.inr (Or.inr (Or.inl ⟨.biasFull 0, hk, w14_of hwp, ⟨0, .inr rfl⟩, hb rfl, ?_⟩))
  ccnt (Mb.biasFull 0) (Mb.biasEmpty 0)

theorem cls_tc_4_0 (hp : Pre p L m) :
    ClsOK p L X g k b W (.tc ⟨4, by omega⟩ ⟨0, by omega⟩) := by
  intro v kk e j A R t6 hw hC hb hEv hub hwp
  obtain rfl : b = false := hw.1 rfl
  obtain rfl : W = true := hw.2.1 rfl
  noub hEv
  obtain ⟨a, sp, hk, hm⟩ := hEv
  have hm : sp.mbar = smLoc L g (addi (sbW L) 320) 0 := hm
  rw [loc_addi' hp (.biasFull 0) (o := 320) rfl] at hm
  refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨a, sp, .biasFull 0, hk, hm, w14_of hwp,
    ⟨0, .inr rfl⟩,
    hb rfl, ?_⟩))))
  ccnt (Mb.biasFull 0) (Mb.biasFull 0)

theorem cls_tc_4_1 (hp : Pre p L m) :
    ClsOK p L X g k b W (.tc ⟨4, by omega⟩ ⟨1, by omega⟩) := by
  intro v kk e j A R t6 hw hC hb hEv hub hwp
  obtain rfl : b = false := hw.1 rfl
  obtain rfl : W = true := hw.2.1 rfl
  noub hEv
  obtain ⟨a, sp, hk, hm⟩ := hEv
  have hm : sp.mbar = smLoc L g (addi (sbW L) 320) 0 := hm
  rw [loc_addi' hp (.biasFull 0) (o := 320) rfl] at hm
  refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨a, sp, .biasFull 0, hk, hm, w14_of hwp,
    ⟨0, .inr rfl⟩,
    hb rfl, ?_⟩))))
  ccnt (Mb.biasFull 0) (Mb.biasFull 0)

theorem cls_ta_5 (hp : Pre p L m) : ClsOK p L X g k b W (.ta ⟨5, by omega⟩) := by
  intro v kk e j A R t6 hw hC hb hEv hub hwp
  obtain rfl : b = false := hw.1 rfl
  obtain rfl : W = true := hw.2.1 rfl
  have hk : e.kind = .arrive (smLoc L g (sbW L) 328) 32768 1 true .cta := hEv
  rw [loc_sb' hp (.biasFull 1) (o := 328) rfl] at hk
  refine Or.inr (Or.inr (Or.inl ⟨.biasFull 1, hk, w14_of hwp, ⟨1, .inr rfl⟩, hb rfl, ?_⟩))
  ccnt (Mb.biasFull 1) (Mb.biasEmpty 1)

theorem cls_tc_5_0 (hp : Pre p L m) :
    ClsOK p L X g k b W (.tc ⟨5, by omega⟩ ⟨0, by omega⟩) := by
  intro v kk e j A R t6 hw hC hb hEv hub hwp
  obtain rfl : b = false := hw.1 rfl
  obtain rfl : W = true := hw.2.1 rfl
  noub hEv
  obtain ⟨a, sp, hk, hm⟩ := hEv
  have hm : sp.mbar = smLoc L g (sbW L) 328 := hm
  rw [loc_sb' hp (.biasFull 1) (o := 328) rfl] at hm
  refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨a, sp, .biasFull 1, hk, hm, w14_of hwp,
    ⟨1, .inr rfl⟩,
    hb rfl, ?_⟩))))
  ccnt (Mb.biasFull 1) (Mb.biasFull 1)

theorem cls_tc_5_1 (hp : Pre p L m) :
    ClsOK p L X g k b W (.tc ⟨5, by omega⟩ ⟨1, by omega⟩) := by
  intro v kk e j A R t6 hw hC hb hEv hub hwp
  obtain rfl : b = false := hw.1 rfl
  obtain rfl : W = true := hw.2.1 rfl
  noub hEv
  obtain ⟨a, sp, hk, hm⟩ := hEv
  have hm : sp.mbar = smLoc L g (sbW L) 328 := hm
  rw [loc_sb' hp (.biasFull 1) (o := 328) rfl] at hm
  refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨a, sp, .biasFull 1, hk, hm, w14_of hwp,
    ⟨1, .inr rfl⟩,
    hb rfl, ?_⟩))))
  ccnt (Mb.biasFull 1) (Mb.biasFull 1)

theorem cls_ta_6 (hp : Pre p L m) : ClsOK p L X g k b W (.ta ⟨6, by omega⟩) := by
  intro v kk e j A R t6 hw hC hb hEv hub hwp
  obtain rfl : b = false := hw.1 rfl
  obtain rfl : W = true := hw.2.1 rfl
  have hk : e.kind = .arrive (smLoc L g (addi (sbW L) 320) 0) 32768 1 true .cta := hEv
  rw [loc_addi' hp (.biasFull 0) (o := 320) rfl] at hk
  refine Or.inr (Or.inr (Or.inl ⟨.biasFull 0, hk, w14_of hwp, ⟨0, .inr rfl⟩, hb rfl, ?_⟩))
  ccnt (Mb.biasFull 0) (Mb.biasEmpty 0)

theorem cls_tc_6_0 (hp : Pre p L m) :
    ClsOK p L X g k b W (.tc ⟨6, by omega⟩ ⟨0, by omega⟩) := by
  intro v kk e j A R t6 hw hC hb hEv hub hwp
  obtain rfl : b = false := hw.1 rfl
  obtain rfl : W = true := hw.2.1 rfl
  noub hEv
  obtain ⟨a, sp, hk, hm⟩ := hEv
  have hm : sp.mbar = smLoc L g (addi (sbW L) 320) 0 := hm
  rw [loc_addi' hp (.biasFull 0) (o := 320) rfl] at hm
  refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨a, sp, .biasFull 0, hk, hm, w14_of hwp,
    ⟨0, .inr rfl⟩,
    hb rfl, ?_⟩))))
  ccnt (Mb.biasFull 0) (Mb.biasFull 0)

theorem cls_tc_6_1 (hp : Pre p L m) :
    ClsOK p L X g k b W (.tc ⟨6, by omega⟩ ⟨1, by omega⟩) := by
  intro v kk e j A R t6 hw hC hb hEv hub hwp
  obtain rfl : b = false := hw.1 rfl
  obtain rfl : W = true := hw.2.1 rfl
  noub hEv
  obtain ⟨a, sp, hk, hm⟩ := hEv
  have hm : sp.mbar = smLoc L g (addi (sbW L) 320) 0 := hm
  rw [loc_addi' hp (.biasFull 0) (o := 320) rfl] at hm
  refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨a, sp, .biasFull 0, hk, hm, w14_of hwp,
    ⟨0, .inr rfl⟩,
    hb rfl, ?_⟩))))
  ccnt (Mb.biasFull 0) (Mb.biasFull 0)

theorem cls_dw_0 (hp : Pre p L m) : ClsOK p L X g k b W (.dw ⟨0, by omega⟩) := by
  intro v kk e j A R t6 hw hC hb hEv hub hwp
  obtain ⟨ok, hk⟩ := hEv
  have hS : SlotIs v A := hw.2.2.1
  have hk2 : e.kind = .wait (smLoc L g (emptyAt L v.slot) 0) ((truncBits 32 v.par).toNat % 2) ok
    true .cta := hk
  rw [hS.1, emptyAt_loc hp, hS.2] at hk2
  pcls (Mb.kvEmpty ⟨A % 3, Nat.mod_lt _ (by decide)⟩) hk2 (isLd_of hwp)

theorem cls_dw_1 (hp : Pre p L m) : ClsOK p L X g k b W (.dw ⟨1, by omega⟩) := by
  intro v kk e j A R t6 hw hC hb hEv hub hwp
  obtain ⟨ok, hk⟩ := hEv
  have hS : SlotIs v A := hw.2.2.1
  have hk2 : e.kind = .wait (smLoc L g (emptyAt L (nslot v.slot)) 0)
    ((truncBits 32 (npar v.slot v.par)).toNat % 2) ok true .cta := hk
  rw [hS.next.1, emptyAt_loc hp, hS.next.2] at hk2
  pcls (Mb.kvEmpty ⟨(A + 1) % 3, Nat.mod_lt _ (by decide)⟩) hk2 (isLd_of hwp)

theorem cls_dw_2 (hp : Pre p L m) : ClsOK p L X g k b W (.dw ⟨2, by omega⟩) := by
  intro v kk e j A R t6 hw hC hb hEv hub hwp
  obtain ⟨ok, hk⟩ := hEv
  have hS : SlotIs v A := hw.2.2.1
  have hp2 : npar (nslot v.slot) (npar v.slot v.par) = _ := hS.round.2
  have hk2 : e.kind = .wait (smLoc L g (emptyAt L (nslot (nslot v.slot))) 0)
    ((truncBits 32 (npar (nslot v.slot) (npar v.slot v.par))).toNat % 2) ok true .cta := hk
  rw [nslot2 hS, emptyAt_loc hp, hp2] at hk2
  pcls (Mb.kvEmpty ⟨(A + 2) % 3, Nat.mod_lt _ (by decide)⟩) hk2 (isLd_of hwp)

theorem cls_dq (hp : Pre p L m) : ClsOK p L X g k b W .dq := by
  intro v kk e j A R t6 hw hC hb hEv hub hwp
  obtain rfl : b = false := hw.1 rfl
  obtain ⟨ok, hk⟩ := hEv
  have hq : v.qp = _ := hw.2.2.2.2
  have hk2 : e.kind = .wait (smLoc L g (addi (sbW L) 24) 0) ((truncBits 32 v.qp).toNat % 2) ok
    true .cta := hk
  rw [loc_addi' hp (.qEmpty 1) (o := 24) rfl, hq] at hk2
  pcls (Mb.qEmpty 1) hk2 (w14_of hwp)

theorem cls_da (hp : Pre p L m) : ClsOK p L X g k b W .da := by
  intro v kk e j A R t6 hw hC hb hEv hub hwp
  obtain rfl : b = false := hw.1 rfl
  obtain rfl : W = true := hw.2.1 rfl
  have hk : e.kind = .arrive (smLoc L g (sbW L) 8) 32768 1 true .cta := hEv
  rw [loc_sb' hp (.qFull 1) (o := 8) rfl] at hk
  refine Or.inr (Or.inr (Or.inl ⟨.qFull 1, hk, w14_of hwp, ⟨1, .inl rfl⟩, hb rfl, ?_⟩))
  ccnt (Mb.qFull 1) (Mb.qEmpty 1)

theorem cls_arrive (hp : Pre p L m) {per : Per} {hv : Bool} :
    ClsOK p L X g k b W (.arrive per hv) := by
  intro v kk e j A R t6 hw hC hb hEv hub hwp
  have hS := hw.2.2.1
  cases per <;> cases hv
  · have hk : e.kind = .asyncArrive (smLoc L g (sbW L) 32) true := hEv
    rw [loc_sb' hp (.kvFull 0) (o := 32) rfl] at hk
    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨0, hk, isLd_of hwp,
      by ccnt (Mb.kvFull 0) (Mb.kvEmpty 0)⟩)))
  · have hk : e.kind = .asyncArrive (smLoc L g (sbW L) 40) true := hEv
    rw [loc_sb' hp (.kvFull 1) (o := 40) rfl] at hk
    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨1, hk, isLd_of hwp,
      by ccnt (Mb.kvFull 1) (Mb.kvEmpty 1)⟩)))
  · obtain ⟨hS, -⟩ := hS
    have hk : e.kind = .asyncArrive (smLoc L g (add32 (sbW L) (shl v.slot 3)) 32) true := hEv
    rw [hS.1, loc_kvF hp j] at hk
    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨_, hk, isLd_of hwp,
      by ccnt (Mb.kvFull ⟨j % 3, Nat.mod_lt _ (by decide)⟩)
        (Mb.kvEmpty ⟨j % 3, Nat.mod_lt _ (by decide)⟩)⟩)))
  · obtain ⟨hS, -⟩ := hS
    have hk : e.kind = .asyncArrive (smLoc L g (add32 (sbW L) (shl (nslot v.slot) 3)) 32) true :=
      hEv
    rw [hS.next.1, loc_kvF hp (j + 1)] at hk
    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨_, hk, isLd_of hwp,
      by ccnt (Mb.kvFull ⟨(j + 1) % 3, Nat.mod_lt _ (by decide)⟩)
        (Mb.kvEmpty ⟨(j + 1) % 3, Nat.mod_lt _ (by decide)⟩)⟩)))
  · obtain ⟨hS, -⟩ := hS
    have hk : e.kind = .asyncArrive (smLoc L g (add32 (sbW L) (shl v.slot 3)) 32) true := hEv
    rw [hS.1, loc_kvF hp j] at hk
    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨_, hk, isLd_of hwp,
      by ccnt (Mb.kvFull ⟨j % 3, Nat.mod_lt _ (by decide)⟩)
        (Mb.kvEmpty ⟨j % 3, Nat.mod_lt _ (by decide)⟩)⟩)))
  · obtain ⟨hS, -⟩ := hS
    have hk : e.kind = .asyncArrive (smLoc L g (add32 (sbW L) (shl (nslot v.slot) 3)) 32) true :=
      hEv
    rw [hS.next.1, loc_kvF hp (j + 1)] at hk
    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨_, hk, isLd_of hwp,
      by ccnt (Mb.kvFull ⟨(j + 1) % 3, Nat.mod_lt _ (by decide)⟩)
        (Mb.kvEmpty ⟨(j + 1) % 3, Nat.mod_lt _ (by decide)⟩)⟩)))

theorem cls_tw (hp : Pre p L m) {t : Fin 7} : ClsOK p L X g k b W (.tw t) := by
  rcases t with ⟨_ | _ | _ | _ | _ | _ | _ | n, ht⟩
  · exact cls_tw_0 hp
  · exact cls_tw_1 hp
  · exact cls_tw_2 hp
  · exact cls_tw_3 hp
  · exact cls_tw_4 hp
  · exact cls_tw_5 hp
  · exact cls_tw_6 hp
  · omega

theorem cls_ta (hp : Pre p L m) {t : Fin 7} : ClsOK p L X g k b W (.ta t) := by
  rcases t with ⟨_ | _ | _ | _ | _ | _ | _ | n, ht⟩
  · exact cls_ta_0 hp
  · exact cls_ta_1 hp
  · exact cls_ta_2 hp
  · exact cls_ta_3 hp
  · exact cls_ta_4 hp
  · exact cls_ta_5 hp
  · exact cls_ta_6 hp
  · omega

theorem cls_tc (hp : Pre p L m) {t : Fin 7} {c : Fin 2} : ClsOK p L X g k b W (.tc t c) := by
  rcases c with ⟨_ | _ | n, hc⟩ <;> rcases t with ⟨_ | _ | _ | _ | _ | _ | _ | n', ht⟩
  · exact cls_tc_0_0 hp
  · exact cls_tc_1_0 hp
  · exact cls_tc_2_0 hp
  · exact cls_tc_3_0 hp
  · exact cls_tc_4_0 hp
  · exact cls_tc_5_0 hp
  · exact cls_tc_6_0 hp
  · omega
  · exact cls_tc_0_1 hp
  · exact cls_tc_1_1 hp
  · exact cls_tc_2_1 hp
  · exact cls_tc_3_1 hp
  · exact cls_tc_4_1 hp
  · exact cls_tc_5_1 hp
  · exact cls_tc_6_1 hp
  · omega
  all_goals omega

theorem cls_dw (hp : Pre p L m) {i : Fin 3} : ClsOK p L X g k b W (.dw i) := by
  rcases i with ⟨_ | _ | _ | n, hi⟩
  · exact cls_dw_0 hp
  · exact cls_dw_1 hp
  · exact cls_dw_2 hp
  · omega

/-- **The class of every loader event.** -/
theorem cls (hp : Pre p L m) (s : Site) : ClsOK p L X g k b W s := by
  cases s with
  | setmax => exact cls_setmax
  | word sk => exact cls_word
  | down sk => exact cls_down
  | up sk i => exact cls_up
  | total sk => exact cls_total
  | vote l => exact cls_vote
  | pre l => exact cls_pre
  | tiles l => exact cls_tiles
  | q0 => exact cls_q0
  | q1 => exact cls_q1
  | uk => exact cls_uk
  | pgLd per it => exact cls_pgLd
  | pgSt per it => exact cls_pgSt
  | rwSt per it => exact cls_rwSt
  | slot per v => exact cls_slot hp
  | ptP per v it => exact cls_ptP
  | ptR per v it => exact cls_ptR
  | ptS per v it => exact cls_ptS
  | lw per v h => exact cls_lw
  | xl per v i => exact cls_xl
  | xh per v i => exact cls_xh
  | cp per v i c => exact cls_cp
  | commit per v => exact cls_commit
  | arrive per v => exact cls_arrive hp
  | tw t => exact cls_tw hp
  | te t i => exact cls_te
  | ta t => exact cls_ta hp
  | tc t c => exact cls_tc hp
  | dw i => exact cls_dw hp
  | dq => exact cls_dq hp
  | de => exact cls_de
  | da => exact cls_da hp
  | exit => exact cls_exit

end Cls

/-! ## The `cp.async` destinations -/

/-- The swizzled offset of lane `t`'s 16-byte chunk in its 1024-byte row block. -/
@[expose] def swOff (t : Nat) : Nat := 128 * (t % 64 / 8) + 16 * ((t % 8) ^^^ (t % 64 / 8))

/-- The address of copy `(i, c)` of packet `n` of a lane with thread index `t`. -/
@[expose] def cpAddr (L : Launch) (t n i c : Nat) : Nat :=
  L.sharedBase + 68608 + 32768 * (n % 3) + swOff t + 1024 * i + 16384 * c

theorem tab1008 : ∀ n < 512, n * 16 &&& 1008 = 16 * (n % 64) := by decide +kernel
theorem tab896 : ∀ n < 512, n * 16 &&& 896 = 128 * (n / 8 % 8) := by decide +kernel
theorem tab56 : ∀ n < 512, n * 8 &&& 56 = 8 * (n % 8) := by decide +kernel
theorem tabor : ∀ n < 512, 128 * (n / 8 % 8) ||| 8 * (n % 8) * 2 = 16 * (n % 64) := by
  decide +kernel
theorem swOff_tab : ∀ t < 512, swOff t % 16 = 0 ∧ swOff t + 16 ≤ 1024 := by decide +kernel

theorem andi_Wn {a n : Nat} (ha : a < 2 ^ 32) (hn : n < 2 ^ 31) :
    andi (W a) (n : Int) = W (a &&& n) := by
  apply BitVec.eq_of_toNat_eq
  have hi : (i32 (n : Int)).toNat = n := by
    simp only [i32, truncBits, BitVec.toNat_ofNat, BitVec.toNat_ofInt]; omega
  have hl : a &&& n ≤ a := Nat.and_le_left
  simp only [andi, BitVec.toNat_and, r32_W ha, hi, toNat_W (show a < 2 ^ 64 by omega),
    toNat_W (show a &&& n < 2 ^ 64 by omega)]

theorem or32_Wn {a b : Nat} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) :
    or32 (W a) (W b) = W (a ||| b) := by
  apply BitVec.eq_of_toNat_eq
  have hl : a ||| b < 2 ^ 32 := Nat.or_lt_two_pow ha hb
  simp only [or32, BitVec.toNat_or, r32_W ha, r32_W hb, toNat_W (show a < 2 ^ 64 by omega),
    toNat_W (show b < 2 ^ 64 by omega), toNat_W (show a ||| b < 2 ^ 64 by omega)]

theorem tid_lt (hp : Pre p L m) (g : Nat) : g % L.block < 512 := by
  have := hp.block; rw [this]; exact Nat.mod_lt _ (by decide)

theorem rowBase_W (hp : Pre p L m) (g : Nat) :
    rowBase L g = W (L.sharedBase + 16 * (g % L.block % 64)) := by
  have ht := tid_lt hp g
  have hs := hp.shared.2.1
  show add32 (W L.sharedBase) (andi (shl (W (g % L.block)) 4) 1008) = _
  rw [show (4 : Int) = ((4 : Nat) : Int) from rfl,
    show (1008 : Int) = ((1008 : Nat) : Int) from rfl,
    shl_W (k := 4) (by norm_num) (by norm_num; omega), andi_Wn (by norm_num; omega)
    (by norm_num), show g % L.block * 2 ^ 4 = g % L.block * 16 by norm_num, tab1008 _ ht,
    add32_W (by omega)]

theorem rowsAt_W (hp : Pre p L m) (g : Nat) :
    rowsAt L g (andi (shl (tidW L g) 3) 56) = W (L.sharedBase + 16 * (g % L.block % 64)) := by
  have ht := tid_lt hp g
  have hs := hp.shared.2.1
  show add32 (W L.sharedBase) (or32 (andi (shl (W (g % L.block)) 4) 896)
    (shl (andi (shl (W (g % L.block)) 3) 56) 1)) = _
  rw [show (4 : Int) = ((4 : Nat) : Int) from rfl, show (896 : Int) = ((896 : Nat) : Int) from rfl,
    show (3 : Int) = ((3 : Nat) : Int) from rfl, show (56 : Int) = ((56 : Nat) : Int) from rfl,
    show (1 : Int) = ((1 : Nat) : Int) from rfl,
    shl_W (k := 4) (by norm_num) (by norm_num; omega), andi_Wn (by norm_num; omega)
    (by norm_num), show g % L.block * 2 ^ 4 = g % L.block * 16 by norm_num, tab896 _ ht,
    shl_W (k := 3) (by norm_num) (by norm_num; omega), andi_Wn (by norm_num; omega)
    (by norm_num), show g % L.block * 2 ^ 3 = g % L.block * 8 by norm_num, tab56 _ ht,
    shl_W (k := 1) (by norm_num) (by norm_num; omega), or32_Wn (by omega) (by omega),
    show 8 * (g % L.block % 8) * 2 ^ 1 = 8 * (g % L.block % 8) * 2 by norm_num, tabor _ ht,
    add32_W (by omega)]

/-- **The swizzle of a lane's row address** (from a 1024-aligned base). -/
theorem swz_W {B t : Nat} (hB : B % 1024 = 0) (hb : B + 1024 < 2 ^ 32) (ht : t < 512) :
    swz (W (B + 16 * (t % 64))) = W (B + swOff t) := by
  apply BitVec.eq_of_toNat_eq
  have hx : (W (B + 16 * (t % 64))).toNat = 128 * (B / 128 + t % 64 / 8) + 16 * (t % 8) := by
    rw [toNat_W (by omega)]; omega
  rw [swz_val hx (by omega) (by omega), toNat_W (by have := swOff_tab t ht; omega)]
  have h8 : (B / 128 + t % 64 / 8) % 8 = t % 64 / 8 := by omega
  rw [h8]; unfold swOff; omega

theorem wrap_W {a : Nat} {o : Nat} (h : a + o < 2 ^ 32) : wrapAddr 32 (W a) (o : Int) = a + o := by
  simp only [wrapAddr, truncBits, W, BitVec.toNat_ofNat, BitVec.toNat_add, BitVec.toNat_ofInt]
  omega

/-- The swizzled row word of a lane (row base `68608` or `69632`) and its slot offset. -/
theorem rowWord (hp : Pre p L m) (g : Nat) (o : Nat) (ho : o = 68608 ∨ o = 69632) :
    swz (addi (rowBase L g) (o : Int)) = W (L.sharedBase + o + swOff (g % L.block)) := by
  have ht := tid_lt hp g
  have hs := hp.shared
  rw [rowBase_W hp, addi_W (by omega) (by omega),
    show L.sharedBase + 16 * (g % L.block % 64) + o = (L.sharedBase + o) + 16 * (g % L.block % 64)
      by omega, swz_W (by omega) (by omega) ht]

theorem slotOff {n : Nat} : shl (W (n % 3)) 15 = W (32768 * (n % 3)) := by
  rw [show (15 : Int) = ((15 : Nat) : Int) from rfl, shl_W (by norm_num) (by omega)]
  congr 1; omega

/-- **The destination of a `cp.async`**: copy `(i, c)` of packet `n`. -/
theorem cp_dst (hp : Pre p L m) {g : Nat} {per : Per} {half : Bool} {i : Fin 16} {c : Fin 2}
    {v : V} {n : Nat}
    (hslot : per ≠ .prime → (if half then nslot v.slot else v.slot) = W (n % 3))
    (hn : per = .prime → n = if half then 1 else 0) :
    smLoc L g (if i.val % 2 = 0 then cpDstWord L g v per half else cpDstWordOdd L g v per half)
      (cpDstOff per half i c) = ⟨.shared, g / L.block, cpAddr L (g % L.block) n i c⟩ := by
  have ht := tid_lt hp g
  have hs := hp.shared
  have hsw := swOff_tab _ ht
  have hrb : add32 (sbW L) (andi (shl (tidW L g) 4) 1008) = rowBase L g := rfl
  have hra := rowsAt_W hp g
  have h1 : swz (addi (rowBase L g) 68608) = W (L.sharedBase + 68608 + swOff (g % L.block)) :=
    rowWord hp g 68608 (.inl rfl)
  have h2 : swz (addi (rowBase L g) 69632) = W (L.sharedBase + 69632 + swOff (g % L.block)) :=
    rowWord hp g 69632 (.inr rfl)
  have h1' : swz (addi (rowsAt L g (andi (shl (tidW L g) 3) 56)) 68608) =
      W (L.sharedBase + 68608 + swOff (g % L.block)) := by rw [hra, ← rowBase_W hp]; exact h1
  have h2' : swz (addi (rowsAt L g (andi (shl (tidW L g) 3) 56)) 69632) =
      W (L.sharedBase + 69632 + swOff (g % L.block)) := by rw [hra, ← rowBase_W hp]; exact h2
  have hi := i.isLt
  have hc := c.isLt
  simp only [smLoc, Loc.mk.injEq, true_and, cpAddr]
  cases per <;> cases half <;>
    simp only [cpDstWord, cpDstWordOdd, cpDstOff, hrb, h1, h2, h1', h2', reduceCtorEq, ne_eq,
      not_false_eq_true, forall_const, Bool.false_eq_true, ↓reduceIte,
      and_true, and_false] at hslot hn ⊢
  all_goals (try rw [hslot, slotOff])
  all_goals split <;> (try rw [add32_W (by omega)]) <;> rw [wrap_W (by omega)] <;> omega


/-! ## The families of warp 14's productions -/

/-- The empty object polled before each family's productions. -/
@[expose] def famE : Fin 4 → Mb
  | 0 => .qEmpty 0
  | 1 => .qEmpty 1
  | 2 => .biasEmpty 0
  | 3 => .biasEmpty 1

/-- The full object of each family. -/
@[expose] def famF : Fin 4 → Mb
  | 0 => .qFull 0
  | 1 => .qFull 1
  | 2 => .biasFull 0
  | 3 => .biasFull 1

theorem full_member : ∀ l < 32, electMember 4294967295 l := by decide

/-! ## The events of a loader thread -/

/-! ## The placement of the tensor loads -/

private theorem tc_dreg : (List.finRange 7).all (fun tg => (List.finRange 2).all (fun c =>
    match kernel.code[tcPc tg c]? with
    | some ⟨none, .cpTensor false false 2535 _ _ _ _ _ none .tile _⟩ => true
    | _ => false)) = true := by kernel_rfl

/-- The instruction of a TMA copy site: its destination is the shared base register. -/
private theorem tc_code' (tg : Fin 7) (c : Fin 2) : ∃ doff map cs mb moff hint,
    kernel.code[tcPc tg c]? = some ⟨none, .cpTensor false false 2535 doff map cs mb moff none
      .tile hint⟩ := by
  have h := List.all_eq_true.mp (List.all_eq_true.mp tc_dreg tg (List.mem_finRange tg)) c
    (List.mem_finRange c)
  split at h
  · rename_i doff map cs mb moff hint hc
    exact ⟨doff, map, cs, mb, moff, hint, hc⟩
  · cases h

/-- The shared base of a tensor copy whose destination register holds the shared window. -/
private theorem issue_base {g pc mb : Nat} {doff moff : Int} {map : Opnd} {cs : List Opnd}
    {hint : Option Opnd} {t : TState} {ins : Instr} {e : Event} {o : Option TState} {a : Nat}
    {sp : TensorCopy.Spec}
    (hcode : kernel.code[pc]? = some ⟨none, .cpTensor false false 2535 doff map cs mb moff none
      .tile hint⟩)
    (hc : kernel.code[pc]? = some ins)
    (hf : Fires pc (eventTmpl Assumptions.all L g t ins.op) e o) (hk : e.kind = .tensorIssue a sp)
    (hsb : t.regs 2535 = some (w32 (sbW L))) :
    sp.sharedBase = ⟨.shared, g / L.block,
      (truncBits 32 (truncBits 32 (sbW L) + BitVec.ofInt 64 doff)).toNat⟩ := by
  obtain rfl := Option.some.inj (hc.symm.trans hcode)
  have h := ValuesLoader.tensor_issue hf hk
  obtain ⟨dst, -, -, hdst, -, -, -, hsbase, -⟩ := ValuesLoader.copy_parts h
  rw [hsbase]
  simp only [sharedEffAddr, readReg, hsb, readBits, bind, Except.bind, pure, Except.pure,
    Except.ok.injEq] at hdst
  exact hdst.symm

/-- The box geometry of a copy through the Q map: 64 two-byte columns, 128 rows, 128-byte
swizzle. -/
private theorem q_desc {p : Params} {a : Nat} {sp : TensorCopy.Spec}
    (hM : L.tensorMaps a = some ⟨sp.outer, sp.descriptor⟩)
    (hq : L.tensorMaps a = some ⟨2, p.qMap⟩) :
    TensorTile.count sp.descriptor.box 0 = 64 ∧ TensorTile.rows sp.descriptor.box = 128 ∧
      sp.descriptor.format.bytes = 2 ∧ sp.descriptor.swizzle = .b128 := by
  have hd := Option.some.inj (hM.symm.trans hq)
  rcases sp with ⟨⟨so, sd, sorg, ssb, srows⟩, smb, sca, sgr⟩
  simp only at hd
  obtain ⟨rfl, hd⟩ := Sigma.mk.inj hd
  cases eq_of_heq hd
  simp [Params.qMap, TensorTile.rows, TensorTile.rowsOf, TensorTile.count, TensorTile.step,
    TensorDescriptor.Format.bytes]

private theorem base_addr (hp : Pre p L m) (o : Int) (h0 : 0 ≤ o) (h1 : o < 2 ^ 20) :
    (truncBits 32 (truncBits 32 (sbW L) + BitVec.ofInt 64 o)).toNat = L.sharedBase + o.toNat := by
  have hs := hp.shared.2.1
  simp only [sbW, truncBits, BitVec.toNat_ofNat, BitVec.toNat_add, BitVec.toNat_ofInt]
  omega

private theorem writeLoc_cta {sp : TensorCopy.Spec} {x y z : Nat} {l : Loc}
    (h : TensorCopy.writeLoc sp x y z = some l) : l.cta = sp.sharedBase.cta := by
  unfold TensorCopy.writeLoc at h
  obtain ⟨slot, -, rfl⟩ := Option.map_eq_some_iff.mp h
  rfl

section Rows
variable (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
include hp hX

omit hp hX in
theorem warp_ld {g k : Nat} {b : Bool} (hq : InRole p L X g k (.loader b)) :
    Iface.warp L g = wOf b := by
  have h := hq.1
  change Role.ofWarp (Iface.warp L g) = _ at h
  unfold Role.ofWarp at h
  cases b <;> split_ifs at h <;> first | (simp [wOf]; omega) | cases h

/-- **The class of an event of a loader state.** -/
theorem at_ld {g k : Nat} {b : Bool} {e : Event} (hq : InRole p L X g k (.loader b))
    (he : At X g k e) (hub : ∀ f, e.kind ≠ .ub f) :
    ∃ d : D, Frame.stateAt (ctl p L) X g k = some (some (.inr ⟨.loader b, d⟩)) ∧
      Ev p L g (wOf b) d e ∧ EvCls L X g k e := by
  obtain ⟨hr, d, hσ⟩ := hq
  have hg := Frame.lt_of_get hX he
  obtain ⟨t, ins, o, hat, hinv, hc, hf⟩ := fires hp hX he hub hσ
  have hEv := Loader.shape hp hinv hat hc hf
  obtain ⟨j, A, R, t6, hw, hC, hb, -⟩ := led_at hp hX hg hσ (List.getElem?_eq_some_iff.mp he).1
  rcases d with ⟨s, v, kk⟩
  exact ⟨_, hσ, hEv, cls hp s v kk e j A R t6 hw hC hb hEv hub (warp_ld ⟨hr, _, hσ⟩)⟩

/-- No loader event has kind `K` when `K` is in no class. -/
theorem not_kind {g k : Nat} {b : Bool} {e : Event} {K : Kind}
    (hq : InRole p L X g k (.loader b)) (he : At X g k e) (hk : e.kind = K)
    (hK : ¬ QuietK K) (hw : ∀ m par ok acq sc, K ≠ .wait m par ok acq sc)
    (ha : ∀ m tx c rel sc, K ≠ .arrive m tx c rel sc) (hn : ∀ m ni, K ≠ .asyncArrive m ni)
    (hi : ∀ a sp, K ≠ .tensorIssue a sp) (hc : ∀ s, K ≠ .copy s) (hub : ∀ f, K ≠ .ub f) :
    False := by
  obtain ⟨d, -, -, hC⟩ := at_ld hp hX hq he (hk ▸ hub)
  unfold EvCls at hC
  rw [hk] at hC
  rcases hC with h | ⟨_, _, _, h, -⟩ | ⟨_, h, -⟩ | ⟨_, h, -⟩ | ⟨_, _, _, h, -⟩ | ⟨_, h, -⟩
  · exact hK h
  · exact hw _ _ _ _ _ h
  · exact ha _ _ _ _ _ h
  · exact hn _ _ h
  · exact hi _ _ h
  · exact hc _ h

/-- Discharges the side conditions of `not_kind` for a constructor in no class. -/
macro "nk" : tactic => `(tactic| (refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  first | (intro h; exact h) | (intros; intro h; cases h) | (intro h; cases h) | simp [QuietK]))

omit hp hX in
theorem setmax_site {g w : Nat} {d : D} {e : Event} {inc : Bool} {n t : Nat}
    (hE : Ev p L g w d e) (hk : e.kind = .setMaxReg inc n t) : d.site = .setmax := by
  rcases d with ⟨s, v, kk⟩
  cases s
  case word sk =>
    cases sk <;> simp only [Ev] at hE <;> rcases hE with ⟨_, h⟩ | ⟨_, h⟩ <;> simp_all
  all_goals simp only [Ev] at hE
  all_goals first | rfl | (exfalso; simp_all)

omit hp hX in
theorem elect_mask {g w : Nat} {d : D} {e : Event} {mask inst ld : Nat}
    (hE : Ev p L g w d e) (hk : e.kind = .elect mask inst ld) : mask = 4294967295 := by
  rcases d with ⟨s, v, kk⟩
  cases s
  case word sk =>
    cases sk <;> simp only [Ev] at hE <;> rcases hE with ⟨_, h⟩ | ⟨_, h⟩ <;> simp_all
  all_goals simp only [Ev] at hE
  all_goals simp_all

omit hp hX in
/-- A loader state at the setmax site is the role's first state. -/
theorem setmax_first {g k : Nat} {b : Bool} {d : D} {e : Event} (he : At X g k e)
    (hσ : Frame.stateAt (ctl p L) X g k = some (some (.inr ⟨.loader b, d⟩)))
    (hs : d.site = .setmax) : ∀ j < k, ¬ InRole p L X g j (.loader b) := by
  intro j hj ⟨_, d', hj'⟩
  have hk : k < (X.tr g).length := (List.getElem?_eq_some_iff.mp he).1
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  rcases step_of (C := ctl p L) hσ with ⟨hl, -⟩ | ⟨σ, e', hσ', -, hn⟩
  · omega
  · cases σ with
    | inl s0 =>
      obtain ⟨s1, h1⟩ := inl_le (R := roleCtl p L) hσ' (show j ≤ k' by omega)
      rw [h1] at hj'; cases hj'
    | inr a =>
      obtain ⟨i, d0⟩ := a
      obtain ⟨rfl, hn'⟩ := br_next_inr_some (R := roleCtl p L) hn
      exact succ_ne_setmax hn' hs

/-- **The loader's rows.** -/
theorem rows (b : Bool) : RoleRows L X (fun g k => InRole p L X g k (.loader b)) where
  own := by
    intro g k e ml hg hq he hm
    have hub : ∀ f, e.kind ≠ .ub f := fun f h => by rw [h] at hm; cases hm
    obtain ⟨d, -, -, hC⟩ := at_ld hp hX hq he hub
    rcases hC with h | ⟨c, _, _, h, -⟩ | ⟨c, h, -⟩ | ⟨jj, h, -⟩ | ⟨_, sp, c, h, hm', -⟩ | ⟨_, h, -⟩
    · revert hm h; cases e.kind <;> simp [QuietK, namedMbar]
    all_goals rw [h] at hm; simp only [namedMbar, reduceCtorEq, Option.some.injEq] at hm
    · exact ⟨c, hm.symm⟩
    · exact ⟨c, hm.symm⟩
    · exact ⟨_, hm.symm⟩
    · exact ⟨c, hm.symm.trans hm'⟩
  wait := by
    intro g k e c par ok acq sc hg hq he hk
    obtain ⟨d, -, -, hC⟩ := at_ld hp hX hq he (by rw [hk]; intros; simp)
    unfold EvCls at hC
    rw [hk] at hC
    rcases hC with h | ⟨c', par', ok', h, hpl, hpar⟩ | ⟨_, h, -⟩ | ⟨_, h, -⟩ | ⟨_, _, _, h, -⟩ |
      ⟨_, h, -⟩
    · simp [QuietK] at h
    · simp only [Kind.wait.injEq] at h
      obtain ⟨hl, rfl, rfl, rfl, -⟩ := h
      obtain rfl := Mb.loc_inj.mp hl.symm
      exact ⟨hpl, rfl, hpar⟩
    all_goals cases h
  arrive := by
    intro g k e c tx cc rel sc hg hq he hk
    obtain ⟨d, -, -, hC⟩ := at_ld hp hX hq he (by rw [hk]; intros; simp)
    unfold EvCls at hC
    rw [hk] at hC
    rcases hC with h | ⟨_, _, _, h, -⟩ | ⟨c', h, hw, ⟨st, hst⟩, -⟩ | ⟨_, h, -⟩ | ⟨_, _, _, h, -⟩ |
      ⟨_, h, -⟩
    · simp [QuietK] at h
    · cases h
    · simp only [Kind.arrive.injEq] at h
      obtain ⟨hl, rfl, rfl, rfl, -⟩ := h
      obtain rfl := Mb.loc_inj.mp hl.symm
      rcases hst with rfl | rfl <;> exact ⟨hw, rfl, rfl, rfl⟩
    all_goals cases h
  commit := by
    intro g k e sp hg hq he hk
    exact (not_kind hp hX hq he hk (by simp [QuietK]) (by intros; simp) (by intros; simp)
      (by intros; simp) (by intros; simp) (by intros; simp) (by intros; simp)).elim
  issue := by
    intro g k e a sp hg hq he hk
    obtain ⟨d, -, -, hC⟩ := at_ld hp hX hq he (by rw [hk]; intros; simp)
    unfold EvCls at hC
    rw [hk] at hC
    rcases hC with h | ⟨_, _, _, h, -⟩ | ⟨_, h, -⟩ | ⟨_, h, -⟩ |
      ⟨a', sp', c, h, hm, hw, ⟨st, hst⟩, -⟩ | ⟨_, h, -⟩
    · simp [QuietK] at h
    · cases h
    · cases h
    · cases h
    · simp only [Kind.tensorIssue.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      rcases hst with rfl | rfl <;> exact ⟨_, hm, hw⟩
    · cases h
  arriveOn := by
    intro g k e ml noinc hg hq he hk
    obtain ⟨d, -, -, hC⟩ := at_ld hp hX hq he (by rw [hk]; intros; simp)
    unfold EvCls at hC
    rw [hk] at hC
    rcases hC with h | ⟨_, _, _, h, -⟩ | ⟨_, h, -⟩ | ⟨jj, h, hld, -⟩ | ⟨_, _, _, h, -⟩ |
      ⟨_, h, -⟩
    · simp [QuietK] at h
    · cases h
    · cases h
    · simp only [Kind.asyncArrive.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨rfl, _, rfl, hld⟩
    · cases h
    · cases h
  no_init := fun hg hq he hk => not_kind hp hX hq he hk (by simp [QuietK]) (by intros; simp)
    (by intros; simp) (by intros; simp) (by intros; simp) (by intros; simp) (by intros; simp)
  no_inval := fun hg hq he hk => not_kind hp hX hq he hk (by simp [QuietK]) (by intros; simp)
    (by intros; simp) (by intros; simp) (by intros; simp) (by intros; simp) (by intros; simp)
  elected := by
    intro g k e ml c hg hq he hm hml hel hnw
    have hub : ∀ f, e.kind ≠ .ub f := fun f h => by rw [h] at hm; cases hm
    obtain ⟨d, -, -, hC⟩ := at_ld hp hX hq he hub
    rcases hC with h | ⟨_, _, _, h, -⟩ | ⟨c', h, -, -, hwb, -⟩ | ⟨jj, h, -⟩ |
      ⟨_, sp, c', h, hm', -, -, hwb, -⟩ | ⟨_, h, -⟩
    · revert hm h; cases e.kind <;> simp [QuietK, namedMbar]
    · rw [h] at hm; simp only [namedMbar, Option.some.injEq] at hm; subst hm
      exact (hnw _ _ _ _ h).elim
    · exact hwb
    · rw [h] at hm; simp only [namedMbar, Option.some.injEq] at hm
      rw [← hm] at hml
      obtain rfl := Mb.loc_inj.mp hml
      cases hel
    · exact hwb
    · rw [h] at hm; cases hm
  no_cp := fun c hg hq he hk => not_kind hp hX hq he hk (by simp [QuietK]) (by intros; simp)
    (by intros; simp) (by intros; simp) (by intros; simp) (by intros; simp) (by intros; simp)
  no_shift := fun s hg hq he hk => not_kind hp hX hq he hk (by simp [QuietK]) (by intros; simp)
    (by intros; simp) (by intros; simp) (by intros; simp) (by intros; simp) (by intros; simp)
  tmem_ops := fun hg hq he hk => (not_kind hp hX hq he hk (by simp [QuietK]) (by intros; simp)
    (by intros; simp) (by intros; simp) (by intros; simp) (by intros; simp) (by intros; simp)).elim
  bar_count := fun hg hq he hk => (not_kind hp hX hq he hk (by simp [QuietK]) (by intros; simp)
    (by intros; simp) (by intros; simp) (by intros; simp) (by intros; simp) (by intros; simp)).elim
  no_bar0 := fun hg hq he hk => not_kind hp hX hq he hk (by simp [QuietK]) (by intros; simp)
    (by intros; simp) (by intros; simp) (by intros; simp) (by intros; simp) (by intros; simp)
  no_clc := fun hg hq he hk => not_kind hp hX hq he hk (by simp [QuietK]) (by intros; simp)
    (by intros; simp) (by intros; simp) (by intros; simp) (by intros; simp) (by intros; simp)
  copy_group := by
    intro g k e s hg hq he hk
    obtain ⟨d, -, -, hC⟩ := at_ld hp hX hq he (by rw [hk]; intros; simp)
    unfold EvCls at hC
    rw [hk] at hC
    rcases hC with h | ⟨_, _, _, h, -⟩ | ⟨_, h, -⟩ | ⟨_, h, -⟩ | ⟨_, _, _, h, -⟩ | ⟨s', h, hc⟩
    · simp [QuietK] at h
    all_goals first | (simp only [Kind.copy.injEq] at h; subst h; exact hc) | cases h
  reg := by
    intro g k e inc n t hg hq he hk
    obtain ⟨d, hσ, hE, -⟩ := at_ld hp hX hq he (by rw [hk]; intros; simp)
    have hs := setmax_site hE hk
    refine ⟨setmax_first he hσ hs, ?_⟩
    obtain ⟨t', ins, o, -, -, hc, hf⟩ := fires hp hX he (by rw [hk]; intros; simp) hσ
    change kernel.code[d.site.pc]? = some ins at hc
    change Fires d.site.pc _ e o at hf
    rw [hs] at hc hf
    obtain ⟨inst, h, -⟩ := V5.site_set_max_reg hc Cert.Shard0.code_setMaxReg_0 (by decide) hf
    rw [h] at hk
    simp only [Kind.setMaxReg.injEq] at hk
    obtain ⟨rfl, rfl, -⟩ := hk
    have hw := warp_ld hq
    cases b <;> simp_all [regInc, regN, wOf, Thread.warp, Iface.warp]
  commit_self := fun hg hq he hk => (not_kind hp hX hq he hk (by simp [QuietK])
    (by intros; simp) (by intros; simp) (by intros; simp) (by intros; simp) (by intros; simp)
    (by intros; simp)).elim
  bar_group := fun hg hq he => (not_kind hp hX hq he rfl (by simp [QuietK]) (by intros; simp)
    (by intros; simp) (by intros; simp) (by intros; simp) (by intros; simp) (by intros; simp)).elim
  arrive_ids := fun hg hq he => (not_kind hp hX hq he rfl (by simp [QuietK]) (by intros; simp)
    (by intros; simp) (by intros; simp) (by intros; simp) (by intros; simp) (by intros; simp)).elim
  bar2_last := fun hg hq he _ _ => (not_kind hp hX hq he rfl (by simp [QuietK])
    (by intros; simp) (by intros; simp) (by intros; simp) (by intros; simp) (by intros; simp)
    (by intros; simp)).elim
  stat_mode := fun hg hq _ _ he => (not_kind hp hX hq he rfl (by simp [QuietK])
    (by intros; simp) (by intros; simp) (by intros; simp) (by intros; simp) (by intros; simp)
    (by intros; simp)).elim
  bar_warp := fun hg hq he => (not_kind hp hX hq he rfl (by simp [QuietK]) (by intros; simp)
    (by intros; simp) (by intros; simp) (by intros; simp) (by intros; simp) (by intros; simp)).elim
  bar_sync := fun hg hq he _ => (not_kind hp hX hq he rfl (by simp [QuietK]) (by intros; simp)
    (by intros; simp) (by intros; simp) (by intros; simp) (by intros; simp) (by intros; simp)).elim
  bar_exit := fun hg hq hw _ => by
    have := warp_ld hq
    unfold Thread.warp at hw; unfold Iface.warp at this
    cases b <;> simp [wOf] at this <;> omega
  ldst := by
    intro g k e hg hq he hl
    exfalso
    have hub : ∀ f, e.kind ≠ .ub f := fun f h => by simp [isLdSt, h] at hl
    obtain ⟨d, -, -, hC⟩ := at_ld hp hX hq he hub
    obtain ⟨pc, kd⟩ := e
    rcases hC with h | ⟨_, _, _, h, -⟩ | ⟨_, h, -⟩ | ⟨_, h, -⟩ | ⟨_, _, _, h, -⟩ | ⟨_, h, -⟩ <;>
      simp only at h
    · revert h hl; cases kd <;> simp [QuietK, isLdSt]
    all_goals simp [isLdSt, h] at hl
  commit_rank := fun hg hq he hk => (not_kind hp hX hq he hk (by simp [QuietK])
    (by intros; simp) (by intros; simp) (by intros; simp) (by intros; simp) (by intros; simp)
    (by intros; simp)).elim
  elect_full := by
    intro g k pc mask inst ld hg hq he
    obtain ⟨d, -, hE, -⟩ := at_ld hp hX hq he (by intros; simp)
    exact elect_mask hE rfl
  no_mma := by
    intro g k e hg hq he hm
    exfalso
    obtain ⟨pc, kd⟩ := e
    simp only [isMmaEv] at hm
    split at hm
    · exact not_kind hp hX hq he rfl (by simp [QuietK]) (by intros; simp) (by intros; simp)
        (by intros; simp) (by intros; simp) (by intros; simp) (by intros; simp)
    · cases hm
  ldst_shape := by
    intro g k pc a vals sh hg hq he
    exfalso
    rcases he with he | he <;>
      exact not_kind hp hX hq he rfl (by simp [QuietK]) (by intros; simp) (by intros; simp)
        (by intros; simp) (by intros; simp) (by intros; simp) (by intros; simp)

omit hp hX in
theorem exit_site {g w : Nat} {d : D} {e : Event} (hE : Ev p L g w d e) (hk : e.kind = .exit) :
    d.site = .exit := by
  rcases d with ⟨s, v, kk⟩
  cases s
  case word sk =>
    cases sk <;> simp only [Ev] at hE <;> rcases hE with ⟨_, h⟩ | ⟨_, h⟩ <;> simp_all
  all_goals simp only [Ev] at hE
  all_goals first | rfl | (exfalso; simp_all)

/-- A loader warp's event that the startup never makes is at a state of its role. -/
theorem in_role (ht : Frame.Tracked (ctl p L) X) {g k : Nat} {b : Bool} {e : Event}
    (hw : Iface.warp L g = wOf b) (he : At X g k e) (hub : ∀ f, e.kind ≠ .ub f)
    (hns : ¬ TraceStart.StartKind L X g k e) : InRole p L X g k (.loader b) := by
  have hg := Frame.lt_of_get hX he
  rcases start_or_role hp hX ht he hub with hs | hr
  · exact (hns (TraceStart.start_kind hp hX hg he hub hs)).elim
  · have h : Role.ofWarp (Thread.warp L g) = .loader b := by
      change Role.ofWarp (Iface.warp L g) = _
      rw [hw]; cases b <;> rfl
    rw [h] at hr
    exact hr

omit hp hX in
theorem w14 {g : Nat} (h : Iface.warp L g = 14) : Iface.warp L g = wOf false := h

omit hp hX in
theorem ld_wOf {g : Nat} (h : IsLd L g) : ∃ b, Iface.warp L g = wOf b := by
  rcases h with h | h
  · exact ⟨false, h⟩
  · exact ⟨true, h⟩

omit hp hX in
/-- No startup event is of kind `K`. -/
theorem not_start {g k : Nat} {e : Event} {K : Kind} (hk : e.kind = K)
    (h1 : ∀ md a b c r o, K ≠ .shfl md a b c r o) (h2 : ∀ inst ld, K ≠ .elect 4294967295 inst ld)
    (h3 : ∀ ml c, K ≠ .mbInit ml c) (h4 : K ≠ .fenceMbarInit)
    (h5 : K ≠ .bar barStart none .sync) : ¬ TraceStart.StartKind L X g k e := by
  intro hs
  rcases hs with ⟨_, _, _, _, _, _, h⟩ | ⟨_, _, h⟩ | ⟨_, h, -⟩ | h | h <;> rw [hk] at h
  · exact h1 _ _ _ _ _ _ h
  · exact h2 _ _ h
  · exact h3 _ _ h
  · exact h4 h
  · exact h5 h

macro "nst" : tactic =>
  `(tactic| first
    | exact not_start (by assumption) (by intros; simp) (by intros; simp) (by intros; simp)
        (by simp) (by simp)
    | exact not_start rfl (by intros; simp) (by intros; simp) (by intros; simp) (by simp) (by simp))

/-- **The Q and Bias gates**: an arrival on a Q-full or Bias-full object follows one more poll of
its empty object. -/
theorem full_gate (ht : Frame.Tracked (ctl p L) X) (hring : RingFacts L X) {g k : Nat}
    {e : Event} {c : Mb} {tx cc : Nat} {rel : Bool} {sc : MbarScope} (hg : g < L.threads)
    (hcq : ∃ st, c = .qFull st ∨ c = .biasFull st)
    (he : At X g k e) (hk : e.kind = .arrive (c.loc L (cta L g)) tx cc rel sc) :
    arrs L X g k c < polls L X g k (partner c) := by
  have hub : ∀ f, e.kind ≠ .ub f := by rw [hk]; intros; simp
  have hA := (hring.arrive hg he hk).1
  have hw : Iface.warp L g = wOf false := by
    obtain ⟨st, rfl | rfl⟩ := hcq <;> exact hA
  have hq := in_role hp hX ht hw he hub (by nst)
  obtain ⟨d, -, -, hC⟩ := at_ld hp hX hq he hub
  unfold EvCls at hC
  rw [hk] at hC
  rcases hC with h | ⟨_, _, _, h, -⟩ | ⟨c', h, -, -, -, hlt⟩ | ⟨_, h, -⟩ | ⟨_, _, _, h, -⟩ |
    ⟨_, h, -⟩
  · simp [QuietK] at h
  · cases h
  · simp only [Kind.arrive.injEq] at h
    obtain rfl := Mb.loc_inj.mp h.1
    exact hlt
  all_goals cases h

/-- **The K/V gate.** -/
theorem kv_gate (ht : Frame.Tracked (ctl p L) X) (hring : RingFacts L X) {g k : Nat}
    {e : Event} {j : Fin 3} {noinc : Bool} (hg : g < L.threads) (he : At X g k e)
    (hk : e.kind = .asyncArrive ((Mb.kvFull j).loc L (cta L g)) noinc) :
    arriveOns L X g k (.kvFull j) < polls L X g k (.kvEmpty j) := by
  have hub : ∀ f, e.kind ≠ .ub f := by rw [hk]; intros; simp
  obtain ⟨-, c, hc, hAo⟩ := hring.arriveOn hg he hk
  obtain rfl := Mb.loc_inj.mp hc
  obtain ⟨b, hw⟩ := ld_wOf hAo
  have hq := in_role hp hX ht hw he hub (by nst)
  obtain ⟨d, -, -, hC⟩ := at_ld hp hX hq he hub
  unfold EvCls at hC
  rw [hk] at hC
  rcases hC with h | ⟨_, _, _, h, -⟩ | ⟨_, h, -⟩ | ⟨j', h, -, hlt⟩ | ⟨_, _, _, h, -⟩ | ⟨_, h, -⟩
  · simp [QuietK] at h
  · cases h
  · cases h
  · simp only [Kind.asyncArrive.injEq] at h
    obtain ⟨h1, -⟩ := h
    have := Mb.loc_inj.mp h1
    simp only [Mb.kvFull.injEq] at this
    subst this
    exact hlt
  all_goals cases h

/-- **The tensor copies of an object follow its arrival.** -/
theorem copy_after (ht : Frame.Tracked (ctl p L) X) (hring : RingFacts L X) {g k : Nat}
    {e : Event} {a : Nat} {sp : TensorCopy.Spec} {c : Mb} (hg : g < L.threads) (he : At X g k e)
    (hk : e.kind = .tensorIssue a sp) (hm : sp.mbar = c.loc L (cta L g)) :
    issues L X g k c + 1 ≤ c.copiesPerArrive * arrs L X g k c := by
  have hub : ∀ f, e.kind ≠ .ub f := by rw [hk]; intros; simp
  obtain ⟨c0, hc0, hcp⟩ := hring.issue hg he hk
  have hw : Iface.warp L g = wOf false := by
    cases c0 <;> simp_all [Mb.Copier, wOf]
  have hq := in_role hp hX ht hw he hub (by nst)
  obtain ⟨d, -, -, hC⟩ := at_ld hp hX hq he hub
  unfold EvCls at hC
  rw [hk] at hC
  rcases hC with h | ⟨_, _, _, h, -⟩ | ⟨_, h, -⟩ | ⟨_, h, -⟩ |
    ⟨a', sp', c', h, hm', -, ⟨st, hst⟩, -, hle⟩ | ⟨_, h, -⟩
  · simp [QuietK] at h
  · cases h
  · cases h
  · cases h
  · simp only [Kind.tensorIssue.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    obtain rfl := Mb.loc_inj.mp (hm.symm.trans hm')
    rcases hst with rfl | rfl <;> simpa [Mb.copiesPerArrive] using hle
  · cases h

/-- **The K/V drain**: a loader lane exits after one more empty poll of each slot than its
arrive-ons on it. -/
theorem exit_kv (ht : Frame.Tracked (ctl p L) X) {g k pc : Nat} {j : Fin 3}
    (hg : g < L.threads) (hld : IsLd L g) (he : At X g k ⟨pc, .exit⟩) :
    arriveOns L X g k (.kvFull j) < polls L X g k (.kvEmpty j) := by
  obtain ⟨b, hw⟩ := ld_wOf hld
  have hq := in_role hp hX ht hw he (by intros; simp) (by nst)
  obtain ⟨-, d, hσ⟩ := hq
  obtain ⟨t, ins, o, hat, hinv, hc, hf⟩ := fires hp hX he (by intros; simp) hσ
  have hs := exit_site (Loader.shape hp hinv hat hc hf) rfl
  obtain ⟨jj, A, R, t6, -, hC, -, -⟩ := led_at hp hX hg hσ (List.getElem?_eq_some_iff.mp he).1
  rw [hs] at hC
  have h1 := (hC.1 (.kvFull j)).2.2.2
  have h2 := (hC.1 (.kvEmpty j)).1
  obtain ⟨j, hj⟩ := j
  simp [FO, FP, snap, kvPos, cnt] at h1 h2
  rw [h1, h2]; omega

/-- **Every `cp.async` of a loader lane is closed by a later arrive-on before its exit.** -/
theorem copy_arrive (ht : Frame.Tracked (ctl p L) X) {g k j pc pcx : Nat}
    {s : AsyncCopy.Spec} (hg : g < L.threads) (hld : IsLd L g) (hc : At X g k ⟨pc, .copy s⟩)
    (he : At X g j ⟨pcx, .exit⟩) :
    ∃ i, k < i ∧ i < j ∧ ∃ pci l noinc, At X g i ⟨pci, .asyncArrive l noinc⟩ := by
  obtain ⟨b, hw⟩ := ld_wOf hld
  have hq := in_role hp hX ht hw he (by intros; simp) (by nst)
  obtain ⟨-, d, hσ⟩ := hq
  obtain ⟨t, ins, o, hat, hinv, hc', hf⟩ := fires hp hX he (by intros; simp) hσ
  have hs := exit_site (Loader.shape hp hinv hat hc' hf) rfl
  obtain ⟨jj, A, R, t6, -, -, -, hcl⟩ := led_at hp hX hg hσ (List.getElem?_eq_some_iff.mp he).1
  rw [hs] at hcl
  rcases hcl with h | h
  · cases h
  · have hkj : k < j := by
      obtain ⟨o, hr⟩ := hX.thr g hg
      have h1 : j + 1 = (X.tr g).length := run_end_last hr he (.inr rfl)
      have h2 : k < (X.tr g).length := (List.getElem?_eq_some_iff.mp hc).1
      rcases Nat.lt_or_ge k j with hlt | hge
      · exact hlt
      · rcases Nat.eq_or_lt_of_le hge with heq | hlt
        · subst heq
          have hc' : X.get (g, j) = some ⟨pc, .copy s⟩ := hc
          rw [he] at hc'; cases hc'
        · omega
    exact h k hkj pc s hc

omit hp hX in
theorem shfl_word {g w : Nat} {d : D} {e : Event} {md : ShflMode} {a : Value} {bb c : Nat}
    {recv : Value} {ok : Bool} (hE : Ev p L g w d e) (hk : e.kind = .shfl md a bb c recv ok) :
    ∃ x, a = .bits 32 x := by
  rcases d with ⟨s, v, kk⟩
  cases s
  case word sk =>
    cases sk <;> simp only [Ev] at hE <;> rcases hE with ⟨_, h⟩ | ⟨_, h⟩ <;> simp_all
  all_goals simp only [Ev] at hE
  all_goals simp_all

/-- **The loader's shuffles shuffle 32-bit words.** -/
theorem shflOperand {g : Nat} {b : Bool} : ShflOperand p L X g (.loader b) := by
  intro k d pc md a bb c recv ok hσ he
  obtain ⟨t, ins, o, hat, hinv, hc, hf⟩ := fires hp hX he (by intros; simp) hσ
  exact shfl_word (Loader.shape hp hinv hat hc hf) rfl

/-- The ledger at every followed loader state with no undefined behaviour before it (also at the
trace's end). -/
theorem led_le {g k : Nat} (hg : g < L.threads) {b : Bool} {d : D}
    (hσ : Frame.stateAt (ctl p L) X g k = some (some (.inr ⟨.loader b, d⟩)))
    (hk : k ≤ (X.tr g).length) (hnub : ∀ j < k, ∀ e, X.get (g, j) = some e → ∀ f, e.kind ≠ .ub f) :
    Led L X g k b (Won L X g) d := by
  refine Thread.lift (R := roleCtl p L) (i := .loader b)
    (fun d k => (∀ j < k, ∀ e, X.get (g, j) = some e → ∀ f, e.kind ≠ .ub f) →
      Led L X g k b (Won L X g) d) ?_ ?_ k d hk hσ hnub
  · intro k s e hs _ _ _
    exact led_entry hp hX hg hs
  · intro k d e d' hσ hP he hn hnub
    have hub := hnub k (by omega) e he
    have hled := hP fun j hj => hnub j (by omega)
    obtain ⟨t, ins, o, hat, hinv, hc, hf⟩ := fires hp hX he hub hσ
    have hEv := Loader.shape hp hinv hat hc hf
    rcases d with ⟨s, v, kk⟩
    exact step hp s v kk e d' hled he hEv hub (fun inst ld hk => won_iff hX he hk) hn

/-- **The poll row at a loader state**, for a hypothetical poll of the state's site: the polled
object, its poller and the parity from the successful polls before `k`. -/
theorem pollAt {g k : Nat} {b : Bool} {d : D} (hg : g < L.threads)
    (hk : k ≤ (X.tr g).length) (hnub : ∀ j < k, ∀ e, X.get (g, j) = some e → ∀ f, e.kind ≠ .ub f)
    (hσ : Frame.stateAt (ctl p L) X g k = some (some (.inr ⟨.loader b, d⟩)))
    {e : Event} (hE : Ev p L g (wOf b) d e) {ml : Loc} {par : Nat} {ok acq : Bool}
    {sc : MbarScope} (hw : e.kind = .wait ml par ok acq sc) :
    ∃ c : Mb, c.Poller L g ∧ ml = c.loc L (cta L g) ∧
      par % 2 = (polls L X g k c + c.pollOffset) % 2 := by
  have hr := no_stub hp hX hg hσ
  have hwp : Iface.warp L g = wOf b := warp_ld (k := k) ⟨hr.symm, d, hσ⟩
  obtain ⟨j, A, R, t6, hW, hC, hb, -⟩ := led_le hp hX hg hσ hk hnub
  rcases d with ⟨s, v, kk⟩
  have hc := cls hp s v kk e j A R t6 hW hC hb hE (by rw [hw]; intros; simp) hwp
  unfold EvCls at hc
  rw [hw] at hc
  rcases hc with h | ⟨c, par', ok', h, hpl, hpar⟩ | ⟨_, h, -⟩ | ⟨_, h, -⟩ | ⟨_, _, _, h, -⟩ |
    ⟨_, h, -⟩
  · simp [QuietK] at h
  · simp only [Kind.wait.injEq] at h
    obtain ⟨rfl, rfl, -⟩ := h
    exact ⟨c, hpl, rfl, hpar⟩
  all_goals cases h


/-! ## Packets: destinations, groups and arrive-ons -/

omit hp hX in
theorem copy_site {g w : Nat} {d : D} {e : Event} {s : AsyncCopy.Spec} (hE : Ev p L g w d e)
    (hk : e.kind = .copy s) : ∃ per v i c, d.site = .cp per v i c := by
  rcases d with ⟨st, v, kk⟩
  cases st
  case word sk =>
    exfalso; cases sk <;> simp only [Ev] at hE <;> rcases hE with ⟨_, h⟩ | ⟨_, h⟩ <;> simp_all
  all_goals simp only [Ev] at hE
  all_goals first | exact ⟨_, _, _, _, rfl⟩ | (exfalso; simp_all)

omit hp hX in
theorem aon_site {g w : Nat} {d : D} {e : Event} {ml : Loc} {ni : Bool} (hE : Ev p L g w d e)
    (hk : e.kind = .asyncArrive ml ni) : ∃ per v, d.site = .arrive per v := by
  rcases d with ⟨st, v, kk⟩
  cases st
  case word sk =>
    exfalso; cases sk <;> simp only [Ev] at hE <;> rcases hE with ⟨_, h⟩ | ⟨_, h⟩ <;> simp_all
  all_goals simp only [Ev] at hE
  all_goals first | exact ⟨_, _, rfl⟩ | (exfalso; simp_all)

/-- **A `cp.async` of a loader lane**: copy `(i, c)` of packet `n` (the lane's arrive-ons so
far), with its destination, the lane's copies and commits before it, and the slot's acquisition. -/
theorem copy_at {g k : Nat} {b : Bool} {e : Event} {s : AsyncCopy.Spec}
    (hq : InRole p L X g k (.loader b)) (he : At X g k e) (hk : e.kind = .copy s) :
    ∃ (n : Nat) (i : Fin 16) (c : Fin 2),
      s.dst.loc = ⟨.shared, cta L g, cpAddr L (g % L.block) n i c⟩ ∧ s.dst.size = 16 ∧
      kvPackets L X g k = n ∧ copies X g k = 32 * n + 2 * i.val + c.val ∧ acoms X g k = n ∧
      ∀ jj : Fin 3, polls L X g k (.kvEmpty jj) = cnt (n + 1) jj.val := by
  obtain ⟨hr, d, hσ⟩ := hq
  have hg := Frame.lt_of_get hX he
  have hub : ∀ f, e.kind ≠ .ub f := by rw [hk]; intros; simp
  obtain ⟨t, ins, o, hat, hinv, hc, hf⟩ := fires hp hX he hub hσ
  have hEv := Loader.shape hp hinv hat hc hf
  obtain ⟨j, A, R, t6, hw, hC, -, -⟩ := led_at hp hX hg hσ (List.getElem?_eq_some_iff.mp he).1
  obtain ⟨per, hv, i, c, hs⟩ := copy_site hEv hk
  rcases d with ⟨st, v, kk⟩
  simp only at hs
  subst hs
  have hEv' := hEv
  simp only [Ev] at hEv'
  rcases hEv' with ⟨n0, hk'⟩ | ⟨f, hu⟩
  swap
  · exact absurd hu (hub f)
  rw [hk] at hk'
  simp only [Kind.copy.injEq] at hk'
  subst hk'
  obtain ⟨hP, hcp, hco, -⟩ := hC
  have hS := hw.2.2.1
  refine ⟨pkt per hv j, i, c, ?_, rfl, ?_, ?_, ?_, ?_⟩
  · show smLoc L g _ _ = _
    rw [cp_dst hp (n := pkt per hv j)]
    · rfl
    · intro hne
      cases per <;> cases hv <;> simp only [ph, blkPh, SlotIs] at hS <;>
        simp_all [pkt, pbase, W, nslot_mod]
    · intro hpr; subst hpr; cases hv <;> rfl
  · unfold kvPackets
    rw [(hP (.kvFull 0)).2.2.2, (hP (.kvFull 1)).2.2.2, (hP (.kvFull 2)).2.2.2]
    simp only [FO, snap, kvPos, cnt, Fin.val_zero, Fin.val_one, Fin.val_two]
    omega
  · rw [hcp]; simp only [snap, kvPos, cpPos]; omega
  · rw [hco]; simp [snap, kvPos, isArr]
  · intro jj; rw [(hP _).1]; simp [FP, snap, kvPos]

omit hp hX in
/-- Counts over an interval with no counted event. -/
theorem countP_const {g i j : Nat} (f : Event → Bool) (hij : i ≤ j)
    (h : ∀ k, i ≤ k → k < j → ∀ e, X.get (g, k) = some e → f e = false) :
    ((X.tr g).take j).countP f = ((X.tr g).take i).countP f := by
  induction j with
  | zero => obtain rfl : i = 0 := by omega
            rfl
  | succ j ih =>
    rcases Nat.eq_or_lt_of_le hij with rfl | hlt
    · rfl
    rw [← ih (by omega) (fun k h1 h2 => h k h1 (by omega))]
    by_cases hj : j < (X.tr g).length
    · obtain ⟨e, he⟩ := get_of_lt hj
      rw [countP_succ he, h j (by omega) (by omega) e he]
      simp
    · rw [List.take_of_length_le (by omega), List.take_of_length_le (by omega)]

omit hp hX in
/-- **The last counted event before `k`.** -/
theorem last_occ {g : Nat} (f : Event → Bool) :
    ∀ {k : Nat}, 0 < ((X.tr g).take k).countP f → ∃ i < k, ∃ e, X.get (g, i) = some e ∧
      f e = true ∧ ((X.tr g).take (i + 1)).countP f = ((X.tr g).take k).countP f
  | 0, h => by simp at h
  | k + 1, h => by
    by_cases hk : k < (X.tr g).length
    · obtain ⟨e, he⟩ := get_of_lt hk
      by_cases hf : f e = true
      · exact ⟨k, by omega, e, he, hf, rfl⟩
      · have hs := countP_succ (f := f) he
        simp only [hf, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hs
        rw [hs] at h ⊢
        obtain ⟨i, hi, e', he', hf', hc⟩ := last_occ f h
        exact ⟨i, by omega, e', he', hf', hc⟩
    · have he : (X.tr g).take (k + 1) = (X.tr g).take k := by
        rw [List.take_of_length_le (by omega), List.take_of_length_le (by omega)]
      rw [he] at h ⊢
      obtain ⟨i, hi, e', he', hf', hc⟩ := last_occ f h
      exact ⟨i, by omega, e', he', hf', hc⟩

/-- **The K/V destinations**: every `cp.async` of a loader lane writes inside the slot of its
packet (`kvPackets` mod 3). -/
theorem kv_dst (ht : Frame.Tracked (ctl p L) X) {g k : Nat} {e : Event} {s : AsyncCopy.Spec}
    (hld : IsLd L g) (he : At X g k e) (hk : e.kind = .copy s) :
    ∀ l, s.dst.Covers l → Sh.Contains L (cta L g) (.kv ⟨kvPackets L X g k % 3,
      Nat.mod_lt _ (by decide)⟩) l := by
  obtain ⟨b, hw⟩ := ld_wOf hld
  have hq := in_role hp hX ht hw he (by rw [hk]; intros; simp) (by nst)
  obtain ⟨n, i, c, hloc, hsz, hn, -⟩ := copy_at hp hX hq he hk
  have hsw := swOff_tab _ (tid_lt hp g)
  have hs := hp.shared
  intro l hl
  unfold Acc.Covers Loc.InRange at hl
  rw [hloc, hsz] at hl
  obtain ⟨h1, h2, h3, h4⟩ := hl
  simp only [Sh.Contains, Sh.base, Sh.size, hn]
  refine ⟨h1, h2, .inl ⟨?_, ?_⟩⟩ <;> simp only [cpAddr] at h3 h4 <;>
    have := i.isLt <;> have := c.isLt <;> omega

omit hp hX in
/-- A loader lane's commits are constant between two of its events with no commit between. -/
theorem acoms_const {g i j : Nat} (hij : i ≤ j)
    (h : ∀ k pc, i ≤ k → k < j → X.get (g, k) ≠ some ⟨pc, .asyncCommit⟩) :
    acoms X g j = acoms X g i := by
  unfold acoms pre
  refine countP_const isACom hij fun k h1 h2 e he => ?_
  obtain ⟨pc, kd⟩ := e
  cases kd <;> simp only [isACom]
  exact absurd he (h k pc h1 h2)

/-- **Two `cp.async` of one lane in one async group write disjoint bytes.** -/
theorem no_overlap (ht : Frame.Tracked (ctl p L) X)
    (hcopy : ∀ {g k pc} {s : AsyncCopy.Spec}, g < L.threads → At X g k ⟨pc, .copy s⟩ → IsLd L g)
    {g i j : Nat} {s s' : AsyncCopy.Spec} (hg : g < L.threads) (_hij : i ≠ j)
    (hgrp : SameAsyncGroup X (g, i) (g, j)) (hci : X.Copy (g, i) s) (hcj : X.Copy (g, j) s') :
    ¬ s.dst.Overlap s'.dst := by
  obtain ⟨-, -, -, hlt, hnc⟩ := hgrp
  simp only at hlt hnc
  obtain ⟨pci, hei⟩ := hci
  obtain ⟨pcj, hej⟩ := hcj
  obtain ⟨b, hw⟩ := ld_wOf (hcopy hg hei)
  have hqi := in_role hp hX ht hw hei (by intros; simp) (by nst)
  have hqj := in_role hp hX ht hw hej (by intros; simp) (by nst)
  obtain ⟨n, i0, c0, hl0, hs0, -, hcp0, hco0, -⟩ := copy_at hp hX hqi hei rfl
  obtain ⟨n', i1, c1, hl1, hs1, -, hcp1, hco1, -⟩ := copy_at hp hX hqj hej rfl
  have hco : acoms X g j = acoms X g (i + 1) :=
    acoms_const (by omega) fun k pc h1 h2 => hnc k pc (by omega) h2
  have hco' : acoms X g (i + 1) = acoms X g i := by
    unfold acoms pre; rw [countP_succ hei]; simp [isACom]
  have hcpm : copies X g (i + 1) ≤ copies X g j := countP_mono _ (by omega)
  have hcp' : copies X g (i + 1) = copies X g i + 1 := by
    unfold copies pre; rw [countP_succ hei]; simp [isCopy]
  rintro ⟨l, ⟨-, -, a1, a2⟩, ⟨-, -, b1, b2⟩⟩
  simp only [hl0, hs0] at a1 a2
  simp only [hl1, hs1] at b1 b2
  simp only [cpAddr] at a1 a2 b1 b2
  have := i0.isLt; have := i1.isLt; have := c0.isLt; have := c1.isLt
  have hnn : n = n' := by omega
  subst hnn
  omega

/-- **Each K/V arrive-on tracks a copy made after its slot's acquisition**: the packet's last
`cp.async`. -/
theorem kv_copy (ht : Frame.Tracked (ctl p L) X) (hring : RingFacts L X) {g k : Nat}
    {e : Event} {j : Fin 3} {noinc : Bool} (hg : g < L.threads) (he : At X g k e)
    (hk : e.kind = .asyncArrive ((Mb.kvFull j).loc L (cta L g)) noinc) :
    ∃ i < k, ∃ pc s, At X g i ⟨pc, .copy s⟩ ∧
      arriveOns L X g k (.kvFull j) < polls L X g i (.kvEmpty j) := by
  have hlt := kv_gate hp hX ht hring hg he hk
  have hub : ∀ f, e.kind ≠ .ub f := by rw [hk]; intros; simp
  obtain ⟨-, c, hc, hAo⟩ := hring.arriveOn hg he hk
  obtain rfl := Mb.loc_inj.mp hc
  obtain ⟨b, hw⟩ := ld_wOf hAo
  have hq := in_role hp hX ht hw he hub (by nst)
  obtain ⟨-, d, hσ⟩ := hq
  obtain ⟨t, ins, o, hat, hinv, hcd, hf⟩ := fires hp hX he hub hσ
  have hEv := Loader.shape hp hinv hat hcd hf
  obtain ⟨per, hv, hs⟩ := aon_site hEv hk
  obtain ⟨jj, A, R, t6, -, hC, -, -⟩ := led_at hp hX hg hσ (List.getElem?_eq_some_iff.mp he).1
  rw [hs] at hC
  obtain ⟨hP, hcp, -, -⟩ := hC
  have hcpk : copies X g k = 32 * pkt per hv jj + 32 := by
    rw [hcp]; simp only [snap, kvPos, cpPos]
  have hpos : 0 < ((X.tr g).take k).countP isCopy := by
    have h := hcpk; unfold copies pre at h; omega
  obtain ⟨i, hi, e', he', hf', hci⟩ := last_occ isCopy hpos
  obtain ⟨pc', kd⟩ := e'
  cases kd <;> simp only [isCopy, Bool.false_eq_true] at hf'
  rename_i s
  have hqi := in_role hp hX ht hw he' (by intros; simp) (by nst)
  obtain ⟨n, i0, c0, -, -, -, hcp0, -, hpl⟩ := copy_at hp hX hqi he' rfl
  refine ⟨i, hi, pc', s, he', ?_⟩
  have hc1 : copies X g (i + 1) = copies X g i + 1 := by
    unfold copies pre; rw [countP_succ he']; simp [isCopy]
  have hck : copies X g (i + 1) = copies X g k := hci
  have := i0.isLt; have := c0.isLt
  have hn : n = pkt per hv jj := by omega
  rw [hpl j, hn]
  rw [(hP (.kvEmpty j)).1] at hlt
  simpa [FP, snap, kvPos] using hlt

/-- **The Q drain (CR-WP2-1 form)**: warp 14 exits after polling Q-empty 0 once and Q-empty 1
twice when it has issued a tensor copy. -/
theorem exit_q' (ht : Frame.Tracked (ctl p L) X) {g k pc : Nat} {st : Fin 2}
    (hg : g < L.threads) (hw : Iface.warp L g = 14) (he : At X g k ⟨pc, .exit⟩)
    (hi : 0 < issues L X g k (.qFull st)) :
    1 ≤ polls L X g k (.qEmpty 0) ∧ 2 ≤ polls L X g k (.qEmpty 1) := by
  have hq := in_role hp hX ht (b := false) hw he (by intros; simp) (by nst)
  obtain ⟨-, d, hσ⟩ := hq
  obtain ⟨t, ins, o, hat, hinv, hc, hf⟩ := fires hp hX he (by intros; simp) hσ
  have hs := exit_site (Loader.shape hp hinv hat hc hf) rfl
  obtain ⟨jj, A, R, t6, -, hC, -, -⟩ := led_at hp hX hg hσ (List.getElem?_eq_some_iff.mp he).1
  rw [hs] at hC
  have h1 := (hC.1 (.qEmpty 0)).1
  have h2 := (hC.1 (.qEmpty 1)).1
  have h3 := (hC.1 (.qFull st)).2.2.1
  rw [h1, h2]
  rw [h3] at hi
  obtain ⟨st, hst⟩ := st
  by_cases hA : A = 0 <;>
    interval_cases st <;> simp_all [FP, FI, snap, prog, ph, late4, dqDone, pollsOf, issOf, wb, bit]

omit hp hX in
theorem arr_site {g w : Nat} {d : D} {e : Event} {ml : Loc} {tx cc : Nat} {rel : Bool}
    {sc : MbarScope} (hE : Ev p L g w d e) (hk : e.kind = .arrive ml tx cc rel sc) :
    (∃ t, d.site = .ta t) ∨ d.site = .da := by
  rcases d with ⟨st, v, kk⟩
  cases st
  case word sk =>
    exfalso; cases sk <;> simp only [Ev] at hE <;> rcases hE with ⟨_, h⟩ | ⟨_, h⟩ <;> simp_all
  all_goals simp only [Ev] at hE
  all_goals first | exact .inl ⟨_, rfl⟩ | exact .inr rfl | (exfalso; simp_all)

omit hp hX in
theorem el_site {g w : Nat} {d : D} {e : Event} {mask inst ld : Nat} (hE : Ev p L g w d e)
    (hk : e.kind = .elect mask inst ld) :
    ((∃ t i, d.site = .te t i) ∨ d.site = .de) ∧ e.pc = d.site.pc := by
  rcases d with ⟨st, v, kk⟩
  cases st
  case word sk =>
    exfalso; cases sk <;> simp only [Ev] at hE <;> rcases hE with ⟨_, h⟩ | ⟨_, h⟩ <;> simp_all
  all_goals simp only [Ev] at hE
  all_goals first
    | (rcases hE with ⟨_, _, hpc, -⟩ | ⟨_, h⟩
       · exact ⟨.inl ⟨_, _, rfl⟩, hpc⟩
       · simp_all)
    | (rcases hE with ⟨_, _, hpc, -⟩ | ⟨_, h⟩
       · exact ⟨.inr rfl, hpc⟩
       · simp_all)
    | (exfalso; simp_all)

omit hp hX in
theorem arr_es_ta_0 {g k : Nat} {f : Fin 4} {j A R : Nat} {t6 : Bool}
    (hC : Counts L X g k true (snap false true (.ta ⟨0, by omega⟩) j A R t6))
    (hf : famF f = .qFull 0) :
    arrs L X g k (famF f) + 1 ≤ ElectOrd.siteOrdinal (famS f) X g k := by
  fin_cases f <;> simp [famF] at hf
  all_goals rw [(hC.1 _).2.1, hC.2.2.2]
  all_goals simp [FA, famF, snap, esOf, ph, prog, arrsOf, elOf, wb, daDone]

omit hp hX in
theorem arr_es_ta_1 {g k : Nat} {f : Fin 4} {j A R : Nat} {t6 : Bool}
    (hC : Counts L X g k true (snap false true (.ta ⟨1, by omega⟩) j A R t6))
    (hf : famF f = .biasFull 0) :
    arrs L X g k (famF f) + 1 ≤ ElectOrd.siteOrdinal (famS f) X g k := by
  fin_cases f <;> simp [famF] at hf
  all_goals rw [(hC.1 _).2.1, hC.2.2.2]
  all_goals simp [FA, famF, snap, esOf, ph, prog, arrsOf, elOf, wb, daDone]

omit hp hX in
theorem arr_es_ta_2 {g k : Nat} {f : Fin 4} {j A R : Nat} {t6 : Bool}
    (hC : Counts L X g k true (snap false true (.ta ⟨2, by omega⟩) j A R t6))
    (hf : famF f = .qFull 1) :
    arrs L X g k (famF f) + 1 ≤ ElectOrd.siteOrdinal (famS f) X g k := by
  fin_cases f <;> simp [famF] at hf
  all_goals rw [(hC.1 _).2.1, hC.2.2.2]
  all_goals simp [FA, famF, snap, esOf, ph, prog, arrsOf, elOf, wb, daDone, bit]

omit hp hX in
theorem arr_es_ta_3 {g k : Nat} {f : Fin 4} {j A R : Nat} {t6 : Bool}
    (hC : Counts L X g k true (snap false true (.ta ⟨3, by omega⟩) j A R t6))
    (hf : famF f = .biasFull 1) :
    arrs L X g k (famF f) + 1 ≤ ElectOrd.siteOrdinal (famS f) X g k := by
  fin_cases f <;> simp [famF] at hf
  all_goals rw [(hC.1 _).2.1, hC.2.2.2]
  all_goals simp [FA, famF, snap, esOf, ph, prog, arrsOf, elOf, wb, daDone]

omit hp hX in
theorem arr_es_ta_4 {g k : Nat} {f : Fin 4} {j A R : Nat} {t6 : Bool}
    (hC : Counts L X g k true (snap false true (.ta ⟨4, by omega⟩) j A R t6))
    (hf : famF f = .biasFull 0) :
    arrs L X g k (famF f) + 1 ≤ ElectOrd.siteOrdinal (famS f) X g k := by
  fin_cases f <;> simp [famF] at hf
  all_goals rw [(hC.1 _).2.1, hC.2.2.2]
  all_goals (simp [FA, famF, snap, esOf, ph, prog, late4, arrsOf, elOf, wb, daDone]; omega)

omit hp hX in
theorem arr_es_ta_5 {g k : Nat} {f : Fin 4} {j A R : Nat} {t6 : Bool}
    (hC : Counts L X g k true (snap false true (.ta ⟨5, by omega⟩) j A R t6))
    (hf : famF f = .biasFull 1) :
    arrs L X g k (famF f) + 1 ≤ ElectOrd.siteOrdinal (famS f) X g k := by
  fin_cases f <;> simp [famF] at hf
  all_goals rw [(hC.1 _).2.1, hC.2.2.2]
  all_goals (simp [FA, famF, snap, esOf, ph, prog, late4, arrsOf, elOf, wb, daDone]; omega)

omit hp hX in
theorem arr_es_ta_6 {g k : Nat} {f : Fin 4} {j A R : Nat} {t6 : Bool}
    (hC : Counts L X g k true (snap false true (.ta ⟨6, by omega⟩) j A R t6))
    (hf : famF f = .biasFull 0) :
    arrs L X g k (famF f) + 1 ≤ ElectOrd.siteOrdinal (famS f) X g k := by
  fin_cases f <;> simp [famF] at hf
  all_goals rw [(hC.1 _).2.1, hC.2.2.2]
  all_goals (simp [FA, famF, snap, esOf, ph, prog, late4, arrsOf, elOf, wb, daDone]; omega)

omit hp hX in
theorem el_polls_te_0 {g k : Nat} {f : Fin 4} {i : Fin 3} {W : Bool} {j A R : Nat}
    {t6 : Bool} (hC : Counts L X g k W (snap false W (.te ⟨0, by omega⟩ i) j A R t6))
    (hfam : famS f (Site.pc (.te ⟨0, by omega⟩ i)) = true) :
    ElectOrd.siteOrdinal (famS f) X g k + 1 ≤ polls L X g k (famE f) := by
  rcases i with ⟨_ | _ | _ | n, hi⟩ <;> fin_cases f <;>
    simp [famS, famPcs, Site.pc, tePc] at hfam
  all_goals first | omega | (rw [(hC.1 _).1, hC.2.2.2]; simp [FP, famE, snap, esOf, ph, prog,
    pollsOf, elOf, dqDone, deDone])

omit hp hX in
theorem el_polls_te_1 {g k : Nat} {f : Fin 4} {i : Fin 3} {W : Bool} {j A R : Nat}
    {t6 : Bool} (hC : Counts L X g k W (snap false W (.te ⟨1, by omega⟩ i) j A R t6))
    (hfam : famS f (Site.pc (.te ⟨1, by omega⟩ i)) = true) :
    ElectOrd.siteOrdinal (famS f) X g k + 1 ≤ polls L X g k (famE f) := by
  rcases i with ⟨_ | _ | _ | n, hi⟩ <;> fin_cases f <;>
    simp [famS, famPcs, Site.pc, tePc] at hfam
  all_goals first | omega | (rw [(hC.1 _).1, hC.2.2.2]; simp [FP, famE, snap, esOf, ph, prog,
    pollsOf, elOf, dqDone, deDone])

omit hp hX in
theorem el_polls_te_2 {g k : Nat} {f : Fin 4} {i : Fin 3} {W : Bool} {j A R : Nat}
    {t6 : Bool} (hC : Counts L X g k W (snap false W (.te ⟨2, by omega⟩ i) j A R t6))
    (hfam : famS f (Site.pc (.te ⟨2, by omega⟩ i)) = true) :
    ElectOrd.siteOrdinal (famS f) X g k + 1 ≤ polls L X g k (famE f) := by
  rcases i with ⟨_ | _ | _ | n, hi⟩ <;> fin_cases f <;>
    simp [famS, famPcs, Site.pc, tePc] at hfam
  all_goals first | omega | (rw [(hC.1 _).1, hC.2.2.2]; simp [FP, famE, snap, esOf, ph, prog,
    pollsOf, elOf, bit, dqDone, deDone])

omit hp hX in
theorem el_polls_te_3 {g k : Nat} {f : Fin 4} {i : Fin 3} {W : Bool} {j A R : Nat}
    {t6 : Bool} (hC : Counts L X g k W (snap false W (.te ⟨3, by omega⟩ i) j A R t6))
    (hfam : famS f (Site.pc (.te ⟨3, by omega⟩ i)) = true) :
    ElectOrd.siteOrdinal (famS f) X g k + 1 ≤ polls L X g k (famE f) := by
  rcases i with ⟨_ | _ | _ | n, hi⟩ <;> fin_cases f <;>
    simp [famS, famPcs, Site.pc, tePc] at hfam
  all_goals first | omega | (rw [(hC.1 _).1, hC.2.2.2]; simp [FP, famE, snap, esOf, ph, prog,
    pollsOf, elOf, dqDone, deDone])

omit hp hX in
theorem el_polls_te_4 {g k : Nat} {f : Fin 4} {i : Fin 3} {W : Bool} {j A R : Nat}
    {t6 : Bool} (hC : Counts L X g k W (snap false W (.te ⟨4, by omega⟩ i) j A R t6))
    (hfam : famS f (Site.pc (.te ⟨4, by omega⟩ i)) = true) :
    ElectOrd.siteOrdinal (famS f) X g k + 1 ≤ polls L X g k (famE f) := by
  rcases i with ⟨_ | _ | _ | n, hi⟩ <;> fin_cases f <;>
    simp [famS, famPcs, Site.pc, tePc] at hfam
  all_goals first | omega | (rw [(hC.1 _).1, hC.2.2.2]; simp [FP, famE, snap, esOf, ph, prog,
    late4, pollsOf, elOf, dqDone, deDone]; omega)

omit hp hX in
theorem el_polls_te_5 {g k : Nat} {f : Fin 4} {i : Fin 3} {W : Bool} {j A R : Nat}
    {t6 : Bool} (hC : Counts L X g k W (snap false W (.te ⟨5, by omega⟩ i) j A R t6))
    (hfam : famS f (Site.pc (.te ⟨5, by omega⟩ i)) = true) :
    ElectOrd.siteOrdinal (famS f) X g k + 1 ≤ polls L X g k (famE f) := by
  rcases i with ⟨_ | _ | _ | n, hi⟩ <;> fin_cases f <;>
    simp [famS, famPcs, Site.pc, tePc] at hfam
  all_goals first | omega | (rw [(hC.1 _).1, hC.2.2.2]; simp [FP, famE, snap, esOf, ph, prog,
    late4, pollsOf, elOf, dqDone, deDone]; omega)

omit hp hX in
theorem el_polls_te_6 {g k : Nat} {f : Fin 4} {i : Fin 3} {W : Bool} {j A R : Nat}
    {t6 : Bool} (hC : Counts L X g k W (snap false W (.te ⟨6, by omega⟩ i) j A R t6))
    (hfam : famS f (Site.pc (.te ⟨6, by omega⟩ i)) = true) :
    ElectOrd.siteOrdinal (famS f) X g k + 1 ≤ polls L X g k (famE f) := by
  rcases i with ⟨_ | _ | _ | n, hi⟩ <;> fin_cases f <;>
    simp [famS, famPcs, Site.pc, tePc] at hfam
  all_goals first | omega | (rw [(hC.1 _).1, hC.2.2.2]; simp [FP, famE, snap, esOf, ph, prog,
    late4, pollsOf, elOf, dqDone, deDone]; omega)

omit hp hX in
theorem el_polls_de {g k : Nat} {f : Fin 4} {W : Bool} {j A R : Nat} {t6 : Bool}
    (hC : Counts L X g k W (snap false W .de j A R t6))
    (hfam : famS f (Site.pc .de) = true) :
    ElectOrd.siteOrdinal (famS f) X g k + 1 ≤ polls L X g k (famE f) := by
  fin_cases f <;> simp [famS, famPcs, Site.pc] at hfam
  rw [(hC.1 _).1, hC.2.2.2]
  simp [FP, famE, snap, esOf, ph, prog, late4, pollsOf, elOf, dqDone, deDone, bit]
  split_ifs <;> omega

omit hp hX in
theorem arr_es_da {g k : Nat} {f : Fin 4} {j A R : Nat} {t6 : Bool}
    (hC : Counts L X g k true (snap false true .da j A R t6)) (hf : famF f = .qFull 1) :
    arrs L X g k (famF f) + 1 ≤ ElectOrd.siteOrdinal (famS f) X g k := by
  fin_cases f <;> simp [famF] at hf
  rw [(hC.1 _).2.1, hC.2.2.2]
  simp [FA, famF, snap, esOf, ph, prog, late4, arrsOf, elOf, wb, daDone, deDone, bit]
  split_ifs <;> omega

/-- **An arrival of a family's full object follows the family's elections**: one more election
than arrivals. -/
theorem arr_es {g k : Nat} {b : Bool} {e : Event} {f : Fin 4} {tx cc : Nat} {rel : Bool}
    {sc : MbarScope} (hq : InRole p L X g k (.loader b)) (he : At X g k e)
    (hk : e.kind = .arrive ((famF f).loc L (cta L g)) tx cc rel sc) :
    arrs L X g k (famF f) + 1 ≤ ElectOrd.siteOrdinal (famS f) X g k := by
  have hub : ∀ f, e.kind ≠ .ub f := by rw [hk]; intros; simp
  obtain ⟨-, d, hσ⟩ := hq
  have hg := Frame.lt_of_get hX he
  obtain ⟨t, ins, o, hat, hinv, hc, hf⟩ := fires hp hX he hub hσ
  have hEv := Loader.shape hp hinv hat hc hf
  obtain ⟨j, A, R, t6, hw, hC, -, -⟩ := led_at hp hX hg hσ (List.getElem?_eq_some_iff.mp he).1
  rcases d with ⟨st, v, kk⟩
  rcases arr_site hEv hk with ⟨t, hs⟩ | hs <;> simp only at hs <;> subst hs
  · obtain rfl : b = false := hw.1 rfl
    have hW : Won L X g = true := hw.2.1 rfl
    rw [hW] at hC
    rcases t with ⟨_ | _ | _ | _ | _ | _ | _ | n, ht⟩
    · have hk2 : e.kind = .arrive (smLoc L g (sbW L) 0) 32768 1 true .cta := hEv
      rw [loc_sb' hp (.qFull 0) (o := 0) rfl, hk] at hk2
      simp only [Kind.arrive.injEq] at hk2
      exact arr_es_ta_0 hC (Mb.loc_inj.mp hk2.1)
    · have hk2 : e.kind = .arrive (smLoc L g (addi (sbW L) 320) 0) 32768 1 true .cta := hEv
      rw [loc_addi' hp (.biasFull 0) (o := 320) rfl, hk] at hk2
      simp only [Kind.arrive.injEq] at hk2
      exact arr_es_ta_1 hC (Mb.loc_inj.mp hk2.1)
    · have hk2 : e.kind = .arrive (smLoc L g (sbW L) 8) 32768 1 true .cta := hEv
      rw [loc_sb' hp (.qFull 1) (o := 8) rfl, hk] at hk2
      simp only [Kind.arrive.injEq] at hk2
      exact arr_es_ta_2 hC (Mb.loc_inj.mp hk2.1)
    · have hk2 : e.kind = .arrive (smLoc L g (sbW L) 328) 32768 1 true .cta := hEv
      rw [loc_sb' hp (.biasFull 1) (o := 328) rfl, hk] at hk2
      simp only [Kind.arrive.injEq] at hk2
      exact arr_es_ta_3 hC (Mb.loc_inj.mp hk2.1)
    · have hk2 : e.kind = .arrive (smLoc L g (addi (sbW L) 320) 0) 32768 1 true .cta := hEv
      rw [loc_addi' hp (.biasFull 0) (o := 320) rfl, hk] at hk2
      simp only [Kind.arrive.injEq] at hk2
      exact arr_es_ta_4 hC (Mb.loc_inj.mp hk2.1)
    · have hk2 : e.kind = .arrive (smLoc L g (sbW L) 328) 32768 1 true .cta := hEv
      rw [loc_sb' hp (.biasFull 1) (o := 328) rfl, hk] at hk2
      simp only [Kind.arrive.injEq] at hk2
      exact arr_es_ta_5 hC (Mb.loc_inj.mp hk2.1)
    · have hk2 : e.kind = .arrive (smLoc L g (addi (sbW L) 320) 0) 32768 1 true .cta := hEv
      rw [loc_addi' hp (.biasFull 0) (o := 320) rfl, hk] at hk2
      simp only [Kind.arrive.injEq] at hk2
      exact arr_es_ta_6 hC (Mb.loc_inj.mp hk2.1)
    · omega
  · obtain rfl : b = false := hw.1 rfl
    have hW : Won L X g = true := hw.2.1 rfl
    rw [hW] at hC
    have hk2 : e.kind = .arrive (smLoc L g (sbW L) 8) 32768 1 true .cta := hEv
    rw [loc_sb' hp (.qFull 1) (o := 8) rfl, hk] at hk2
    simp only [Kind.arrive.injEq] at hk2
    exact arr_es_da hC (Mb.loc_inj.mp hk2.1)

/-- **A family election follows one more poll of the family's empty object.** -/
theorem el_polls {g k : Nat} {b : Bool} {e : Event} {f : Fin 4}
    (hq : InRole p L X g k (.loader b)) (he : At X g k e)
    (hat : ElectOrd.atSites (famS f) e = true) :
    ElectOrd.siteOrdinal (famS f) X g k + 1 ≤ polls L X g k (famE f) := by
  obtain ⟨pc, kd⟩ := e
  cases kd <;> simp only [ElectOrd.atSites, isElectEv, Bool.false_and, Bool.true_and,
    Bool.false_eq_true] at hat
  rename_i mask inst ld
  have hub : ∀ f, Kind.elect mask inst ld ≠ .ub f := by intros; simp
  obtain ⟨-, d, hσ⟩ := hq
  have hg := Frame.lt_of_get hX he
  obtain ⟨t, ins, o, hat', hinv, hc, hf⟩ := fires hp hX he hub hσ
  have hEv := Loader.shape hp hinv hat' hc hf
  obtain ⟨j, A, R, t6, hw, hC, -, -⟩ := led_at hp hX hg hσ (List.getElem?_eq_some_iff.mp he).1
  rcases d with ⟨st, v, kk⟩
  obtain ⟨hs, hpc⟩ := el_site hEv rfl
  simp only at hpc
  rcases hs with ⟨t, i, hs⟩ | hs <;> simp only at hs <;> subst hs
  · obtain rfl : b = false := hw.1 rfl
    rcases t with ⟨_ | _ | _ | _ | _ | _ | _ | n, ht⟩
    · exact el_polls_te_0 hC (by rw [← hpc]; exact hat)
    · exact el_polls_te_1 hC (by rw [← hpc]; exact hat)
    · exact el_polls_te_2 hC (by rw [← hpc]; exact hat)
    · exact el_polls_te_3 hC (by rw [← hpc]; exact hat)
    · exact el_polls_te_4 hC (by rw [← hpc]; exact hat)
    · exact el_polls_te_5 hC (by rw [← hpc]; exact hat)
    · exact el_polls_te_6 hC (by rw [← hpc]; exact hat)
    · omega
  · obtain rfl : b = false := hw.1 rfl
    exact el_polls_de hC (by rw [← hpc]; exact hat)

/-- A family election of a loader warp is at a state of its role (the startup's elections are
at none of the families' sites). -/
theorem fam_in_role (ht : Frame.Tracked (ctl p L) X) {g k : Nat} {b : Bool} {e : Event}
    {f : Fin 4} (hw : Iface.warp L g = wOf b) (he : At X g k e)
    (hat : ElectOrd.atSites (famS f) e = true) : InRole p L X g k (.loader b) := by
  have hub : ∀ x, e.kind ≠ .ub x := by
    intro x h; simp [ElectOrd.atSites, isElectEv, h] at hat
  rcases start_or_role hp hX ht he hub with ⟨s, hs⟩ | hr
  · have := start_fam hp hX he hs f
    rw [hat] at this; cases this
  · have h : Role.ofWarp (Thread.warp L g) = .loader b := by
      change Role.ofWarp (Iface.warp L g) = _
      rw [hw]; cases b <;> rfl
    rw [h] at hr
    exact hr

/-- A family election of a warp-14 lane uses the full mask. -/
theorem fam_member (ht : Frame.Tracked (ctl p L) X) {g j pc mask inst ld : Nat} {f : Fin 4}
    (hw : Iface.warp L g = 14) (hfam : famS f pc = true)
    (he : X.Elect (g, j) pc mask inst ld) (l : Nat) (hl : l < 32) : electMember mask l := by
  have hq := fam_in_role hp hX ht (b := false) (f := f) hw he
    (by simp [ElectOrd.atSites, isElectEv, hfam])
  have hg := Frame.lt_of_get hX he
  rw [(rows hp hX false).elect_full hg hq he]
  exact full_member l hl

/-- **Warp 14 polls each family's empty object in step with any lane's arrivals on its full
object**, over the whole traces. -/
theorem lock (ht : Frame.Tracked (ctl p L) X) (hring : RingFacts L X) (f : Fin 4) {g h : Nat}
    (hg : g < L.threads) (hh : h < L.threads) (hc : cta L g = cta L h)
    (hw : Iface.warp L h = 14) :
    arrs L X g (X.tr g).length (famF f) ≤ polls L X h (X.tr h).length (famE f) := by
  by_contra hlt
  have hpos : 0 < ((X.tr g).take (X.tr g).length).countP
      (arrivesOn ((famF f).loc L (cta L g))) := by
    unfold arrs arrivals pre at hlt; omega
  obtain ⟨a, ha, ea, hea, hfa, hca⟩ := last_occ _ hpos
  obtain ⟨pca, kd⟩ := ea
  have hk : ∃ tx cc rel sc, kd = .arrive ((famF f).loc L (cta L g)) tx cc rel sc := by
    cases kd <;> simp [arrivesOn, sourceArrive] at hfa
    exact ⟨_, _, _, _, by rw [hfa]⟩
  obtain ⟨tx, cc, rel, sc, rfl⟩ := hk
  have hA := (hring.arrive hg hea rfl).1
  have hwg : Iface.warp L g = 14 := by
    fin_cases f <;> simpa [famF, Mb.Arriver] using hA
  have hqa := in_role hp hX ht (b := false) hwg hea (by intros; simp) (by nst)
  have hes := arr_es hp hX hqa hea rfl
  have h1 : arrs L X g (a + 1) (famF f) = arrs L X g a (famF f) + 1 := by
    unfold arrs arrivals pre; rw [countP_succ hea]; simp [arrivesOn, sourceArrive]
  have h2 : arrs L X g (X.tr g).length (famF f) = arrs L X g (a + 1) (famF f) := by
    unfold arrs arrivals pre; exact hca.symm
  have hNpos : 0 < ((X.tr g).take a).countP (ElectOrd.atSites (famS f)) := by
    unfold ElectOrd.siteOrdinal at hes; omega
  obtain ⟨y, hy, ey, hey, hfy, hcy⟩ := last_occ _ hNpos
  obtain ⟨pcy, kdy⟩ := ey
  cases kdy <;> simp only [ElectOrd.atSites, isElectEv, Bool.false_and, Bool.true_and,
    Bool.false_eq_true] at hfy
  rename_i mask inst ld
  have hsw : SameWarp L g h := ⟨⟨hg, hh, hc⟩, by
    have := hwg; have := hw; unfold Iface.warp at *; omega⟩
  have hsw' : SameWarp L h g := ⟨⟨hh, hg, hc.symm⟩, hsw.2.symm⟩
  obtain ⟨x, hpx⟩ := ElectOrd.partner hX hsw hey
    (fam_member hp hX ht hwg hfy hey _ (Nat.mod_lt _ (by decide)))
  obtain ⟨pc1, pc2, m1, m2, i1, l1, l2, hE1, hE2⟩ := hpx
  have hE1' : X.get (g, y) = some ⟨pc1, .elect m1 i1 l1⟩ := hE1
  rw [hey] at hE1'
  simp only [Option.some.injEq, Event.mk.injEq, Kind.elect.injEq] at hE1'
  obtain ⟨rfl, rfl, rfl, rfl⟩ := hE1'
  obtain ⟨hpc12, -, -⟩ := hX.elect.2.1 _ _ _ _ _ _ _ _ _ hE1 hE2 hsw
  subst hpc12
  have heq := ElectOrd.siteOrdinal_eq hX (famS f) hsw'
    (fun j pc mask inst leader hs he' =>
      fam_member hp hX ht hw hs he' _ (Nat.mod_lt _ (by decide)))
    (fun j pc mask inst leader hs he' =>
      fam_member hp hX ht hwg hs he' _ (Nat.mod_lt _ (by decide)))
    ⟨_, _, _, _, _, _, _, hE2, hE1⟩
  have hatx : ElectOrd.atSites (famS f) ⟨pcy, .elect m2 inst l2⟩ = true := by
    simp [ElectOrd.atSites, isElectEv, hfy]
  have hqx := fam_in_role hp hX ht (b := false) hw hE2 hatx
  have hel := el_polls hp hX hqx hE2 hatx
  have hxl : x < (X.tr h).length := (List.getElem?_eq_some_iff.mp hE2).1
  have hmono : polls L X h x (famE f) ≤ polls L X h (X.tr h).length (famE f) := by
    unfold polls okPolls pre; exact countP_mono _ (by omega)
  have hcy1 : ((X.tr g).take (y + 1)).countP (ElectOrd.atSites (famS f)) =
      ((X.tr g).take y).countP (ElectOrd.atSites (famS f)) + 1 := by
    rw [countP_succ hey]; simp [ElectOrd.atSites, isElectEv, hfy]
  unfold ElectOrd.siteOrdinal at heq hel hes
  omega

/-- **Warp 14's Q-empty polls keep pace with the Q-full arrivals.** -/
theorem lock_q (ht : Frame.Tracked (ctl p L) X) (hring : RingFacts L X) {g h : Nat}
    {st : Fin 2} (hg : g < L.threads) (hh : h < L.threads) (hc : cta L g = cta L h)
    (hw : Iface.warp L h = 14) :
    arrs L X g (X.tr g).length (.qFull st) ≤ polls L X h (X.tr h).length (.qEmpty st) := by
  obtain ⟨st, hst⟩ := st
  interval_cases st
  · exact lock hp hX ht hring 0 hg hh hc hw
  · exact lock hp hX ht hring 1 hg hh hc hw

/-- **Warp 14's Bias-empty polls keep pace with the Bias-full arrivals.** -/
theorem lock_bias (ht : Frame.Tracked (ctl p L) X) (hring : RingFacts L X) {g h : Nat}
    {st : Fin 2} (hg : g < L.threads) (hh : h < L.threads) (hc : cta L g = cta L h)
    (hw : Iface.warp L h = 14) :
    arrs L X g (X.tr g).length (.biasFull st) ≤ polls L X h (X.tr h).length (.biasEmpty st) := by
  obtain ⟨st, hst⟩ := st
  interval_cases st
  · exact lock hp hX ht hring 2 hg hh hc hw
  · exact lock hp hX ht hring 3 hg hh hc hw

omit hp hX in
theorem tc_site {g w : Nat} {d : D} {e : Event} {a : Nat} {sp : TensorCopy.Spec}
    (hE : Ev p L g w d e) (hk : e.kind = .tensorIssue a sp) : ∃ t c, d.site = .tc t c := by
  rcases d with ⟨st, v, kk⟩
  cases st
  case word sk =>
    exfalso; cases sk <;> simp only [Ev] at hE <;> rcases hE with ⟨_, h⟩ | ⟨_, h⟩ <;> simp_all
  all_goals simp only [Ev] at hE
  all_goals first | exact ⟨_, _, rfl⟩ | (exfalso; simp_all)

/-- **Each Q stage is filled once**: a Q copy is the stage's first or second. -/
theorem q_once (ht : Frame.Tracked (ctl p L) X) (hring : RingFacts L X) {g k pc a : Nat}
    {sp : TensorCopy.Spec} {st : Fin 2} (hg : g < L.threads)
    (he : At X g k ⟨pc, .tensorIssue a sp⟩) (hm : sp.mbar = (Mb.qFull st).loc L (cta L g)) :
    issues L X g k (.qFull st) < 2 := by
  obtain ⟨c0, hc0, hcp⟩ := hring.issue hg he rfl
  have hw : Iface.warp L g = wOf false := by cases c0 <;> simp_all [Mb.Copier, wOf]
  have hq := in_role hp hX ht hw he (by intros; simp) (by nst)
  obtain ⟨-, d, hσ⟩ := hq
  obtain ⟨t, ins, o, hat, hinv, hc, hf⟩ := fires hp hX he (by intros; simp) hσ
  have hEv := Loader.shape hp hinv hat hc hf
  obtain ⟨j, A, R, t6, hw', hC, -, -⟩ := led_at hp hX hg hσ (List.getElem?_eq_some_iff.mp he).1
  rcases d with ⟨st', v, kk⟩
  obtain ⟨t, c, hs⟩ := tc_site hEv rfl
  simp only at hs
  subst hs
  have hEv' := hEv
  simp only [Ev] at hEv'
  rcases hEv' with ⟨a', sp', hk', hm2⟩ | ⟨f, hu⟩
  swap
  · cases hu
  simp only [Kind.tensorIssue.injEq] at hk'
  obtain ⟨rfl, rfl⟩ := hk'
  rcases t with ⟨_ | _ | _ | _ | _ | _ | _ | n, ht⟩
  · have hm2 : sp.mbar = smLoc L g (sbW L) 0 := hm2
    rw [loc_sb' hp (.qFull 0) (o := 0) rfl, hm] at hm2
    have hb := Mb.loc_inj.mp hm2
    obtain ⟨st, hst⟩ := st
    interval_cases st <;> simp at hb
    all_goals (rw [(hC.1 _).2.2.1]; rcases c with ⟨_ | _ | n, hc⟩ <;>
      simp [FI, snap, ph, prog, issOf, wb] <;> (try split_ifs) <;> omega)
  · have hm2 : sp.mbar = smLoc L g (addi (sbW L) 320) 0 := hm2
    rw [loc_addi' hp (.biasFull 0) (o := 320) rfl, hm] at hm2
    have hb := Mb.loc_inj.mp hm2
    obtain ⟨st, hst⟩ := st
    interval_cases st <;> simp at hb
  · have hm2 : sp.mbar = smLoc L g (sbW L) 8 := hm2
    rw [loc_sb' hp (.qFull 1) (o := 8) rfl, hm] at hm2
    have hb := Mb.loc_inj.mp hm2
    obtain ⟨st, hst⟩ := st
    interval_cases st <;> simp at hb
    all_goals (rw [(hC.1 _).2.2.1]; rcases c with ⟨_ | _ | n, hc⟩ <;>
      simp [FI, snap, ph, prog, issOf, wb] <;> (try split_ifs) <;> omega)
  · have hm2 : sp.mbar = smLoc L g (sbW L) 328 := hm2
    rw [loc_sb' hp (.biasFull 1) (o := 328) rfl, hm] at hm2
    have hb := Mb.loc_inj.mp hm2
    obtain ⟨st, hst⟩ := st
    interval_cases st <;> simp at hb
  · have hm2 : sp.mbar = smLoc L g (addi (sbW L) 320) 0 := hm2
    rw [loc_addi' hp (.biasFull 0) (o := 320) rfl, hm] at hm2
    have hb := Mb.loc_inj.mp hm2
    obtain ⟨st, hst⟩ := st
    interval_cases st <;> simp at hb
  · have hm2 : sp.mbar = smLoc L g (sbW L) 328 := hm2
    rw [loc_sb' hp (.biasFull 1) (o := 328) rfl, hm] at hm2
    have hb := Mb.loc_inj.mp hm2
    obtain ⟨st, hst⟩ := st
    interval_cases st <;> simp at hb
  · have hm2 : sp.mbar = smLoc L g (addi (sbW L) 320) 0 := hm2
    rw [loc_addi' hp (.biasFull 0) (o := 320) rfl, hm] at hm2
    have hb := Mb.loc_inj.mp hm2
    obtain ⟨st, hst⟩ := st
    interval_cases st <;> simp at hb
  · omega

omit hp hX in
/-- The loader lanes' row chunks: lane `t mod 64` of the loader warps owns a distinct chunk. -/
theorem swOff_inj : ∀ a < 64, ∀ b < 64, swOff a = swOff b → a = b := by decide +kernel

/-- **One copy of a packet writes each byte of its slot.** -/
theorem kv_unique (ht : Frame.Tracked (ctl p L) X) {y y' jc jc' pc pc' : Nat} {l : Loc}
    {sp sp' : AsyncCopy.Spec} (_hy : y < L.threads) (_hy' : y' < L.threads) (hl : IsLd L y)
    (hl' : IsLd L y') (hc : cta L y = cta L y') (he : At X y jc ⟨pc, .copy sp⟩)
    (he' : At X y' jc' ⟨pc', .copy sp'⟩) (hn : kvPackets L X y jc = kvPackets L X y' jc')
    (hcv : sp.dst.Covers l) (hcv' : sp'.dst.Covers l) : (y, jc) = (y', jc') := by
  obtain ⟨b, hw⟩ := ld_wOf hl
  obtain ⟨b', hw'⟩ := ld_wOf hl'
  have hq := in_role hp hX ht hw he (by intros; simp) (by nst)
  have hq' := in_role hp hX ht hw' he' (by intros; simp) (by nst)
  obtain ⟨n, i, c, hloc, hsz, hn1, hcp, -, -⟩ := copy_at hp hX hq he rfl
  obtain ⟨n', i', c', hloc', hsz', hn1', hcp', -, -⟩ := copy_at hp hX hq' he' rfl
  obtain ⟨-, -, a1, a2⟩ := hcv
  obtain ⟨-, -, b1, b2⟩ := hcv'
  simp only [hloc, hsz] at a1 a2
  simp only [hloc', hsz'] at b1 b2
  simp only [cpAddr] at a1 a2 b1 b2
  have hb := hp.block
  have ht1 := swOff_tab _ (tid_lt hp y)
  have ht2 := swOff_tab _ (tid_lt hp y')
  have := i.isLt; have := i'.isLt; have := c.isLt; have := c'.isLt
  have hnn : n = n' := by omega
  subst hnn
  have hsw : swOff (y % L.block) = swOff (y' % L.block) := by omega
  have hii : i.val = i'.val ∧ c.val = c'.val := by omega
  have hr1 : 448 ≤ y % L.block := by
    rcases hl with h | h <;> unfold Iface.warp at h <;> omega
  have hr2 : 448 ≤ y' % L.block := by
    rcases hl' with h | h <;> unfold Iface.warp at h <;> omega
  have hm64 : ∀ t, swOff (t % 64) = swOff t := fun t => by unfold swOff; simp
  have hmod := swOff_inj _ (Nat.mod_lt (y % L.block) (by decide)) _
    (Nat.mod_lt (y' % L.block) (by decide)) (by rw [hm64, hm64]; exact hsw)
  have htid : y % L.block = y' % L.block := by
    have := tid_lt hp y; have := tid_lt hp y'; omega
  have hyy : y = y' := by
    unfold Iface.cta at hc
    rw [← Nat.div_add_mod y L.block, ← Nat.div_add_mod y' L.block, hc, htid]
  subst hyy
  have hjj : jc = jc' := by
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · have hs : copies X y (jc + 1) = copies X y jc + 1 := by
        unfold copies pre; rw [countP_succ he]; simp [isCopy]
      have : copies X y (jc + 1) ≤ copies X y jc' := countP_mono _ (by omega)
      omega
    · have hs : copies X y (jc' + 1) = copies X y jc' + 1 := by
        unfold copies pre; rw [countP_succ he']; simp [isCopy]
      have : copies X y (jc' + 1) ≤ copies X y jc := countP_mono _ (by omega)
      omega
  rw [hjj]

/-- **Tensor loads write their issuer's CTA** (`LdFacts.tma_cta`). -/
theorem tma_cta (ht : Frame.Tracked (ctl p L) X) (hring : RingFacts L X) {g k pc a x y z : Nat}
    {l : Loc} {sp : TensorCopy.Spec} (hg : g < L.threads) (he : At X g k ⟨pc, .tensorIssue a sp⟩)
    (hw : TensorCopy.writeLoc sp x y z = some l) : l.cta = cta L g := by
  obtain ⟨tg, c, v, kk, t, ins, o, -, hat, hc, hf, -⟩ :=
    ValuesLoader.issue_at hp hX ht hring hg he rfl
  obtain ⟨doff, map, cs, mb, moff, hint, hcode⟩ := tc_code' tg c
  rw [writeLoc_cta hw, issue_base hcode hc hf rfl (ValuesLoader.sb_reg hat)]
  rfl

/-- The `c`-th copy of Q group `0` (stage 0) or `2` (stage 1) follows `c` copies of the stage. -/
theorem q_count {g k : Nat} {tg : Fin 7} {c : Fin 2} {v : V} {kk : Fin 2} {st : Fin 2}
    (hg : g < L.threads)
    (hσ : Frame.stateAt (ctl p L) X g k = some (some (.inr ⟨.loader false, ⟨.tc tg c, v, kk⟩⟩)))
    (hk : k < (X.tr g).length) (htg : (tg.val = 0 ∧ st.val = 0) ∨ (tg.val = 2 ∧ st.val = 1)) :
    issues L X g k (.qFull st) = c.val := by
  obtain ⟨j, A, R, t6, hw', hC, -, -⟩ := led_at hp hX hg hσ hk
  rcases htg with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · obtain rfl : tg = 0 := Fin.ext h1
    obtain rfl : st = 0 := Fin.ext h2
    have hW : Won L X g = true := hw'.2.1 rfl
    rw [(hC.1 _).2.2.1]
    rcases c with ⟨_ | _ | n, hc⟩
    · simp [FI, snap, ph, prog, issOf, wb, hW]
    · simp [FI, snap, ph, prog, issOf, wb, hW]
    · omega
  · obtain rfl : tg = 2 := Fin.ext h1
    obtain rfl : st = 1 := Fin.ext h2
    have hW : Won L X g = true := hw'.2.1 rfl
    rw [(hC.1 _).2.2.1]
    rcases c with ⟨_ | _ | n, hc⟩
    · simp [FI, snap, ph, prog, issOf, wb, hW]
    · simp [FI, snap, ph, prog, issOf, wb, hW]
    · omega

/-- **The `n`-th Q copy of a stage writes box `n` of the stage** (`LdFacts.q_box`). -/
theorem q_box (ht : Frame.Tracked (ctl p L) X) (hring : RingFacts L X) {g k pc a x y z : Nat}
    {l : Loc} {sp : TensorCopy.Spec} {st : Fin 2} (hg : g < L.threads)
    (he : At X g k ⟨pc, .tensorIssue a sp⟩) (hm : sp.mbar = (Mb.qFull st).loc L (cta L g))
    (hw : TensorCopy.writeLoc sp x y z = some l) :
    (qBoxLoc L (cta L g) st.val (issues L X g k (.qFull st))).addr ≤ l.addr ∧
      l.addr < (qBoxLoc L (cta L g) st.val (issues L X g k (.qFull st))).addr + 16384 := by
  obtain ⟨tg, c, v, kk, t, ins, o, hσ, hat, hc, hf, hE⟩ :=
    ValuesLoader.issue_at hp hX ht hring hg he rfl
  have hmb : sp.mbar = smLoc L g (tmaBarSpec L tg).1 (tmaBarSpec L tg).2 := by
    rcases hE with ⟨a', s', hk', hm'⟩ | ⟨f, hu⟩
    · simp only [Kind.tensorIssue.injEq] at hk'
      obtain ⟨rfl, rfl⟩ := hk'
      exact hm'
    · cases hu
  have hgrp := ValuesLoader.q_group hp (hmb.symm.trans hm)
  have hcnt := q_count hp hX hg hσ (List.getElem?_eq_some_iff.mp he).1 hgrp
  have hsb := ValuesLoader.sb_reg hat
  obtain ⟨dreg, doff, cs, mb, moff, h⟩ := ValuesLoader.tc_fires hc hf rfl
  have hM := (ValuesLoader.copy_mapAddress (ValuesLoader.copy_map h)).2
  have ha := ValuesLoader.tc_map hp hat hc hf rfl rfl
  have hq : tg.val = 0 ∨ tg.val = 2 := by omega
  simp only [ha, ValuesLoader.tcMapAddress, hq, ↓reduceIte] at hM
  obtain ⟨-, -, -, hqm, -⟩ := hp.maps 9 p.qMapAddress ⟨2, p.qMap⟩ (by simp)
  obtain ⟨h0, hR, hb, hsw⟩ := q_desc hM hqm
  obtain ⟨-, -, hlo, hhi⟩ := TensorCopy.writeLoc_b128_64 h0 hR hb hsw hw
  have hbase : sp.sharedBase.addr = L.sharedBase + (3072 + 32768 * st.val + 16384 * c.val) := by
    rcases hgrp with ⟨htg, hst⟩ | ⟨htg, hst⟩
    · obtain rfl : tg = 0 := Fin.ext htg
      obtain rfl : st = 0 := Fin.ext hst
      obtain rfl | rfl : c = 0 ∨ c = 1 := by fin_cases c <;> simp
      · rw [issue_base ValuesLoader.code_q00 hc hf rfl hsb, base_addr hp _ (by norm_num)
          (by norm_num)]; rfl
      · rw [issue_base ValuesLoader.code_q01 hc hf rfl hsb, base_addr hp _ (by norm_num)
          (by norm_num)]; rfl
    · obtain rfl : tg = 2 := Fin.ext htg
      obtain rfl : st = 1 := Fin.ext hst
      obtain rfl | rfl : c = 0 ∨ c = 1 := by fin_cases c <;> simp
      · rw [issue_base ValuesLoader.code_q20 hc hf rfl hsb, base_addr hp _ (by norm_num)
          (by norm_num)]; rfl
      · rw [issue_base ValuesLoader.code_q21 hc hf rfl hsb, base_addr hp _ (by norm_num)
          (by norm_num)]; rfl
  rw [hcnt, ValuesLoader.qBoxLoc_eq _ _ _ st.isLt]
  simp only
  omega

/-- **The loader warps' facts**, given that only loader lanes issue `cp.async` (`hcopy`, an
all-role fact: `TraceKinds.copy_ld`; `TraceKinds.ldFacts_all` discharges it). -/
theorem ldFacts (ht : Frame.Tracked (ctl p L) X) (hring : RingFacts L X)
    (hcopy : ∀ {g k pc} {s : AsyncCopy.Spec}, g < L.threads → At X g k ⟨pc, .copy s⟩ → IsLd L g) :
    LdFacts L X where
  q_gate hg he hk := full_gate hp hX ht hring hg ⟨_, .inl rfl⟩ he hk
  bias_gate hg he hk := full_gate hp hX ht hring hg ⟨_, .inr rfl⟩ he hk
  kv_gate hg he hk := kv_gate hp hX ht hring hg he hk
  copy_after hg he hk hm := copy_after hp hX ht hring hg he hk hm
  kv_dst _ hld he hk := kv_dst hp hX ht hld he hk
  exit_kv hg hld he := exit_kv hp hX ht hg hld he
  exit_q hg hw he hi := exit_q' hp hX ht hg hw he hi
  copy_arrive hg hc he := copy_arrive hp hX ht hg (hcopy hg hc) hc he
  q_once hg he hm := q_once hp hX ht hring hg he hm
  q_box hg he hm hw := q_box hp hX ht hring hg he hm hw
  tma_cta hg he hw := tma_cta hp hX ht hring hg he hw
  kv_unique hy hy' hl hl' hc he he' hn hcv hcv' :=
    kv_unique hp hX ht hy hy' hl hl' hc he he' hn hcv hcv'
  tma_bytes hg he hk := ValuesLoader.tma_bytes hp hX ht hring hg he hk
  kv_copy hg he hk := kv_copy hp hX ht hring hg he hk
  no_overlap hg hij hgrp hci hcj := no_overlap hp hX ht hcopy hg hij hgrp hci hcj
  lock_q hg hh hc hw := lock_q hp hX ht hring hg hh hc hw
  lock_bias hg hh hc hw := lock_bias hp hX ht hring hg hh hc hw

end Rows

end
end PTX.Kernels.TmlFa4Fwd.Proof.TraceLoader
