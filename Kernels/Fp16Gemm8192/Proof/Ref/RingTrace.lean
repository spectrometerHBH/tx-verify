-- SPDX-License-Identifier: Apache-2.0
module

import Mathlib.Tactic.IntervalCases
public import Kernels.Fp16Gemm8192.Proof.Contracts
public import Kernels.Fp16Gemm8192.Proof.Protocol.InputRing.Ring
public import Kernels.Fp16Gemm8192.Proof.Ref.ClcTrace
public import Kernels.Fp16Gemm8192.Proof.Ref.CodeInst
public import Kernels.Fp16Gemm8192.Proof.Ref.Loader
public import Kernels.Fp16Gemm8192.Proof.Ref.LoaderTasks
public import Kernels.Fp16Gemm8192.Proof.Ref.Machine
public import Kernels.Fp16Gemm8192.Proof.Ref.MmaCounts
public import Kernels.Fp16Gemm8192.Proof.Ref.Pcs
public import Kernels.Fp16Gemm8192.Proof.Ref.Prologue
public import Kernels.Fp16Gemm8192.Proof.Ref.PrologueTrace
public import Kernels.Fp16Gemm8192.Proof.Rings
public import Kernels.Fp16Gemm8192.Proof.Support
public import Lemmas.Exec.Snoc.ObjectAppend
public import Lemmas.Exec.Snoc.SnocObjectOrder
public import Lemmas.V5.Frame
import Kernels.Fp16Gemm8192.Proof.Cert.Shard1
import Kernels.Fp16Gemm8192.Proof.Cert.Shard2
import Kernels.Fp16Gemm8192.Proof.Cert.Shard3
import Kernels.Fp16Gemm8192.Proof.Cert.Shard4
import Kernels.Fp16Gemm8192.Proof.Ref.ConsumerV5Entry
import Kernels.Fp16Gemm8192.Proof.Ref.ConsumerV5Load
import Kernels.Fp16Gemm8192.Proof.Ref.LoaderV5
import Kernels.Fp16Gemm8192.Proof.Ref.PrologueV5
import Kernels.Fp16Gemm8192.Proof.Ref.SchedulerV5
import Lemmas.V5.NotEvent
import Lemmas.V5.SiteStep.Tc
import Lemmas.V5.SiteStep.Tma

public section

/-! ## RingUsers -/
namespace PTX.Kernels.Fp16Gemm8192.Proof
open PTX PTX.Proof PTX.V5 PTX.V5.Core PTX.V5.Domain
noncomputable section
section Generic

variable {L : Launch} {g k : Nat} {d : ThreadD} {e : Event}
theorem ringEvent_of_notObject (h : ¬ ObjectKind e.kind) : RingEvent L g k d e where
  wait _ _ _ _ _ _ hk _ := absurd (by rw [hk]; trivial) h
  arrive _ _ _ _ _ _ hk _ := absurd (by rw [hk]; trivial) h
  tensor _ _ _ _ hk _ _ := absurd (by rw [hk]; trivial) h
  commit _ _ _ _ hk _ _ := absurd (by rw [hk]; trivial) h
  init _ _ _ hk _ := absurd (by rw [hk]; trivial) h
  clc _ _ hk := absurd (by rw [hk]; trivial) h
  copy _ hk := h (by rw [hk]; trivial)
  inval _ hk := h (by rw [hk]; trivial)
  loc _ hm := by
    rcases hm with ⟨_, _, _, _, hk⟩ | ⟨_, _, _, _, hk⟩ | ⟨_, _, hk, -⟩ <;>
      exact absurd (by rw [hk]; trivial) h
  wait_leader _ _ _ _ _ _ hk _ _ := absurd (by rw [hk]; trivial) h
  init_site _ _ hk := absurd (by rw [hk]; trivial) h

/-- A poll at `m`, which is barrier `b0` of CTA `c0`, by a thread that polls `b0`. -/
theorem ringEvent_wait {b0 : Bar} {c0 pc q : Nat} {m : Loc} {ok acq : Bool} {sc : MbarScope}
    (he : e = ⟨pc, .wait m q ok acq sc⟩) (hm : m = b0.loc L c0) (hb0 : b0.Valid)
    (hp : b0.pollBy L g d) (hc : c0 = g / L.block)
    (hlead : b0.leaderOnly = true → c0 % 2 = 0 := by intro h; simp [Bar.leaderOnly] at h) :
    RingEvent L g k d e := by
  subst he; exact { wait := fun b cta _ _ _ _ hk hb => by
                      cases hk
                      obtain ⟨rfl, rfl⟩ := Bar.loc_inj hb hb0 hm
                      exact ⟨hp, hc⟩
                    arrive := fun _ _ _ _ _ _ hk _ => by cases hk
                    tensor := fun _ _ _ _ hk _ _ => by cases hk
                    commit := fun _ _ _ _ hk _ _ => by cases hk
                    init := fun _ _ _ hk _ => by cases hk
                    clc := fun _ _ hk => by cases hk
                    copy := fun _ hk => by cases hk
                    inval := fun _ hk => by cases hk
                    loc := fun m' hm' => by
                      rcases hm' with ⟨_, _, _, _, hk⟩ | ⟨_, _, _, _, hk⟩ | ⟨_, _, hk, -⟩
                      · cases hk
                      · cases hk
                        exact ⟨b0, c0, hb0, hm⟩
                      · cases hk
                    wait_leader := fun b cta _ _ _ _ hk hb hlo => by
                      cases hk
                      obtain ⟨rfl, rfl⟩ := Bar.loc_inj hb hb0 hm
                      exact hlead hlo
                    init_site := fun _ _ hk => by cases hk }

/-- An arrival at `m`, which is barrier `b0` of CTA `c0`, with an arrival count of one. -/
theorem ringEvent_arrive {b0 : Bar} {c0 pc tx c : Nat} {m : Loc} {rel : Bool} {sc : MbarScope}
    (he : e = ⟨pc, .arrive m tx c rel sc⟩) (hm : m = b0.loc L c0) (hb0 : b0.Valid)
    (hp : b0.arriveBy L g d) (hc : c0 = b0.arriveCta L g) (htx : tx = b0.arriveTx) (hc1 : c = 1) :
    RingEvent L g k d e := by
  subst he; exact { wait := fun _ _ _ _ _ _ hk _ => by cases hk
                    arrive := fun b cta _ _ _ _ hk hb => by
                      cases hk
                      obtain ⟨rfl, rfl⟩ := Bar.loc_inj hb hb0 hm
                      exact ⟨hp, hc, htx, hc1⟩
                    tensor := fun _ _ _ _ hk _ _ => by cases hk
                    commit := fun _ _ _ _ hk _ _ => by cases hk
                    init := fun _ _ _ hk _ => by cases hk
                    clc := fun _ _ hk => by cases hk
                    copy := fun _ hk => by cases hk
                    inval := fun _ hk => by cases hk
                    loc := fun m' hm' => by
                      rcases hm' with ⟨_, _, _, _, hk⟩ | ⟨_, _, _, _, hk⟩ | ⟨_, _, hk, -⟩
                      · cases hk
                        exact ⟨b0, c0, hb0, hm⟩
                      · cases hk
                      · cases hk
                    wait_leader := fun _ _ _ _ _ _ hk _ _ => by cases hk
                    init_site := fun _ _ hk => by cases hk }

/-- A copy completing at `sp.mbar`, which is barrier `b0` of CTA `c0`, with its bytes. -/
theorem ringEvent_tensor {b0 : Bar} {c0 pc a : Nat} {sp : TensorCopy.Spec}
    (he : e = ⟨pc, .tensorIssue a sp⟩) (hm : sp.mbar = b0.loc L c0) (hb0 : b0.Valid)
    (hp : b0.copyBy d) (hc : c0 = 2 * (g / L.block / 2))
    (hbytes : TensorTransfer.bytes sp.descriptor = b0.completeBytes) : RingEvent L g k d e := by
  subst he; exact { wait := fun _ _ _ _ _ _ hk _ => by cases hk
                    arrive := fun _ _ _ _ _ _ hk _ => by cases hk
                    tensor := fun _ _ b cta hk hm' hb => by
                      cases hk
                      obtain ⟨rfl, rfl⟩ := Bar.loc_inj hb hb0 (hm'.symm.trans hm)
                      exact ⟨hp, hc, hbytes⟩
                    commit := fun _ _ _ _ hk _ _ => by cases hk
                    init := fun _ _ _ hk _ => by cases hk
                    clc := fun _ _ hk => by cases hk
                    copy := fun _ hk => by cases hk
                    inval := fun _ hk => by cases hk
                    loc := fun _ hm' => by
                      rcases hm' with ⟨_, _, _, _, hk⟩ | ⟨_, _, _, _, hk⟩ | ⟨_, _, hk, -⟩ <;>
                        cases hk
                    wait_leader := fun _ _ _ _ _ _ hk _ _ => by cases hk
                    init_site := fun _ _ hk => by cases hk }

/-- A leader CTA's thread commits to the barrier at `a` of its CTA, mask 3, over its cluster. -/
theorem ringEvent_commit {b0 : Bar} {pc a : Nat} {grp : CtaGroup}
    (he : e = ⟨pc, .tc (.commit ⟨grp, ⟨.shared, g / L.block, a⟩, 3, g / L.block / 2 * 2, 2⟩)⟩)
    (hev : g / L.block % 2 = 0) (hb0 : b0.Valid) (ha : a = L.sharedBase + b0.off)
    (hp : b0.commitBy d) : RingEvent L g k d e := by
  subst he
  have hloc : ∀ m', NamesMbar (Kind.tc (.commit ⟨grp, ⟨.shared, g / L.block, a⟩, 3,
    g / L.block / 2 * 2, 2⟩))
      m' → ∃ (b : Bar) (cta : Nat), b.Valid ∧ m' = b.loc L cta := by
    intro m' hm'
    rcases hm' with ⟨_, _, _, _, hk⟩ | ⟨_, _, _, _, hk⟩ | ⟨sp', rank, hk, ht'⟩
    · cases hk
    · cases hk
    · cases hk
      simp only [TcCommit.target] at ht'
      by_cases hr : (rank : ℕ) < 2 ∧ BitVec.toNat (3 : BitVec 16) / 2 ^ (rank : ℕ) % 2 = 1
      · simp only [hr.1, hr.2, and_self, ↓reduceIte, Option.some.injEq] at ht'
        exact ⟨b0, g / L.block / 2 * 2 + rank, hb0, by rw [← ht', ha]; simp only [Bar.loc]⟩
      · simp only [hr, ↓reduceIte, reduceCtorEq] at ht'
  refine { wait := fun _ _ _ _ _ _ hk _ => by cases hk
           arrive := fun _ _ _ _ _ _ hk _ => by cases hk
           tensor := fun _ _ _ _ hk _ _ => by cases hk
           commit := fun sp rank b cta hk ht hb => ?_
           init := fun _ _ _ hk _ => by cases hk
           clc := fun _ _ hk => by cases hk
           copy := fun _ hk => by cases hk
           inval := fun _ hk => by cases hk
           loc := hloc
           wait_leader := fun _ _ _ _ _ _ hk _ _ => by cases hk
           init_site := fun _ _ hk => by cases hk }
  cases hk
  simp only [TcCommit.target] at ht
  by_cases hr : (rank : ℕ) < 2 ∧ BitVec.toNat (3 : BitVec 16) / 2 ^ (rank : ℕ) % 2 = 1
  · simp only [hr.1, hr.2, and_self, ↓reduceIte, Option.some.injEq, Bar.loc, Loc.mk.injEq,
      true_and] at ht
    obtain rfl := Bar.off_inj hb hb0 (by have := ht.2; omega)
    refine ⟨hp, hev, hr.1, by omega, ?_⟩
    simp only [Bar.loc, ← ht.2]
  · simp only [hr, ↓reduceIte, reduceCtorEq] at ht
end Generic

section Bytes

variable {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat} {t u : TState} {e : Event}
/-- A copy through a map held as the A or B parameter moves sixteen kilobytes. -/
theorem copy_bytes (hpre : Pre P L mem0) {grp : Bool} {dst mb r : Nat} {off moff : Int}
    {cs : List Opnd} {pc : Nat}
    (hf : Fires pc (eventTmpl Prod L g t (.cpTensor true grp dst off (.reg r) cs mb moff none
      .tile))
      e (some u))
    {name : String} (hr0 : t.regs r = some (.ptr 64 true (.param name) 0))
    (hn : name = "gemm_kernel_param_0" ∨ name = "gemm_kernel_param_1") :
    ∀ a sp, e.kind = .tensorIssue a sp → TensorTransfer.bytes sp.descriptor = 16384 := by
  intro a sp hk
  obtain ⟨a', sp', he, hma, ⟨d, hd, hdesc⟩, -⟩ := fires_cpTensor_box hf
  rw [he] at hk
  obtain ⟨ha, hs⟩ := Kind.tensorIssue.inj hk
  subst a'
  subst sp'
  simp only [TensorMode.transfer] at hdesc
  obtain ⟨M, hpar, h1, h2, D, hD, hbD⟩ : ∃ M, L.paramObjects name = some (mapParam name, M) ∧
      M % 128 = 0 ∧ M + 128 ≤ 2 ^ 64 ∧ ∃ D : Σ n, TensorDescriptor.Descriptor n,
      L.tensorMaps M = some D ∧ TensorTransfer.bytes D.2 = 16384 := by
    rcases hn with rfl | rfl
    · exact ⟨_, hpre.paramA, hpre.mapAlignment.1, hpre.mapRange.1, _, hpre.mapA, by
        norm_num [TensorTransfer.bytes, Fp16Gemm8192.mapA, encodeTiled, TensorTile.count,
          TensorTile.step, TensorTile.rows, TensorTile.rowsOf, TensorDescriptor.Format.bytes]⟩
    · exact ⟨_, hpre.paramB, hpre.mapAlignment.2.1, hpre.mapRange.2.1, _, hpre.mapB, by
        norm_num [TensorTransfer.bytes, Fp16Gemm8192.mapB, encodeTiled, TensorTile.count,
          TensorTile.step, TensorTile.rows, TensorTile.rowsOf, TensorDescriptor.Format.bytes]⟩
  obtain rfl : a = M := by
    simp only [tensorMapAddress, readValue, readReg, hr0, hpar, mapParam, ParamObjectDecl.bytes,
      bind, Except.bind, pure, Except.pure, le_refl, Nat.ofNat_pos, h1,
      show M + 128 ≤ 2 ^ 64 from h2, and_self, ↓reduceIte, Except.ok.injEq] at hma
    exact hma.symm
  rw [hD] at hd
  obtain rfl := Option.some.inj hd
  rw [hdesc]
  exact hbD

/-- An acknowledgement through a cluster pointer to the leader CTA's acknowledgement barrier. -/
theorem ringEvent_ack (hpre : Pre P L mem0) (hg : g < L.threads) {k : Nat} {d : ThreadD}
    {base : Nat} {rel : Bool} {sc : MbarScope} {pc : Nat} {o : Option TState}
    (hr : t.regs base = some (.ptr 32 false (.shared (g / L.block) (2 * ((g / L.block) / 2)))
          (BitVec.ofNat 64 (L.sharedBase + 128))))
    (hf : Fires pc (eventTmpl Prod L g t (.mbarArrive base 0 (.imm 0) (.imm 1) true rel sc)) e o)
    (hd : Bar.arriveBy L g d ⟨.clc, 0, false⟩) : RingEvent L g k d e := by
  have hbase : L.sharedBase + 230400 ≤ 2 ^ 18 := hpre.sharedRange
  have hal := hpre.sharedAlignment
  have hcta := cta_lt hpre hg
  have hm := mbarClusterLoc_ptr hr hg (by rw [hpre.grid] at hcta ⊢; omega)
    (by simp only [clusterOfCta_eq hpre]; omega) (by omega) (by omega)
  obtain ⟨rel', sc', he, -⟩ := fires_arrive_at (cluster := true) (by simpa using hm)
    (show readBits L g t 32 (.imm 0) = .ok 0 by rfl)
    (show readBits L g t 32 (.imm 1) = .ok 1 by rfl) hf
  exact ringEvent_arrive (b0 := ⟨.clc, 0, false⟩) (c0 := 2 * (g / L.block / 2)) he
    (by simp only [Bar.loc, Bar.off]) (show (0 : Nat) < 1 by decide) hd rfl rfl rfl
end Bytes

private theorem loader_nonobj : ∀ s : Loader.Site,
    (match s with
      | .wait _ | .drain _ | .clcWait | .ack | .arrive _ | .load _ _ => true
      | _ => (kernel.code[Ref.refPcs.loaderPc s]?).all (fun ins => !objectOp ins.op)) = true := by
  decide +kernel

private theorem mma_nonobj : ∀ s : Mma.Site,
    (match s with
      | .full _ | .accWait | .clcWait | .ack | .commit _ | .accCommit => true
      | _ => (kernel.code[Ref.refPcs.mmaPc s]?).all (fun ins => !objectOp ins.op)) = true := by
  decide +kernel

private theorem sched_nonobj (s : Scheduler.Site) :
    (match s with
      | .ackWait | .clcWait | .ack | .arriveTx | .tryCancel => true
      | _ => (kernel.code[Ref.refPcs.schedPc s]?).all (fun ins => !objectOp ins.op)) = true := by
  cases s <;> decide +kernel

private theorem cons_nonobj : ∀ s : Consumer.Site,
    (match s with
      | .clcWait | .accWait | .ack | .accArrive => true
      | _ => (kernel.code[Ref.refPcs.consPc s]?).all (fun ins => !objectOp ins.op)) = true := by
  decide +kernel

private theorem pro_nonobj : ∀ s : Prologue.Site,
    (match s with
      | .init _ => true
      | _ => (kernel.code[Ref.refPcs.proPc s]?).all (fun ins => !objectOp ins.op)) = true := by
  decide +kernel

namespace Loader
variable {P : Params} {L : Launch} {mem0 : Mem0} {g k : Nat} {t u : TState} {e : Event}
  {ins : Instr}

private theorem loadInstr_cp (b : Fin 8) (j : Fin 3) :
    loadInstr b j = Instr.mk none (.cpTensor true true (rLoadDst b j) 0
      (.reg (if j.val < 2 then rMapA else rMapB))
      [.reg (rLoadK b), .reg (rLoadRow b j)]
      (rFullPtr (InputRing.slotOf b)) 0 none .tile) := by
  fin_cases b <;> fin_cases j <;> rfl

theorem ringEvent (hpre : Pre P L mem0) (hg : g < L.threads) {l : D} (hal : ArriveLead L g l)
    (h : AtD L g l t) (hc : kernel.code[Ref.refPcs.loaderPc l.site]? = some ins)
    (hf : Fires (Ref.refPcs.loaderPc l.site) (eventTmpl Prod L g t ins.op) e (some u))
    (hop : ¬ objectOp ins.op = false) :
    RingEvent L g k (.inr (.loader l)) e := by
  obtain ⟨s, m, n, q, cp, r, x⟩ := l
  have hno := loader_nonobj s
  cases s with
  | wait b =>
    obtain ⟨ok, acq, sc, he⟩ := wait_event hpre b rfl h hc hf
    exact ringEvent_wait (b0 := ⟨.input, (InputRing.slotOf b).val, false⟩) (c0 := g / L.block)
      he (InputRing.emptyLoc_bar L _ _) (InputRing.slotOf b).isLt ⟨_, rfl⟩ rfl
  | drain i =>
    obtain ⟨ok, acq, sc, he⟩ := drain_event hpre i rfl h hc hf
    exact ringEvent_wait (b0 := ⟨.input, i.val, false⟩) (c0 := g / L.block) he
      (InputRing.emptyLoc_bar L _ _) i.isLt ⟨_, rfl⟩ rfl
  | clcWait =>
    obtain ⟨p, ok, acq, sc, -, he⟩ := clcWait_event hpre rfl h hc hf
    exact ringEvent_wait (b0 := ⟨.clc, 0, true⟩) (c0 := g / L.block) he
      (by simp only [Bar.loc, Bar.off]) (show (0 : Nat) < 1 by decide) ⟨_, rfl⟩ rfl
  | ack =>
    obtain ⟨sc, he, -⟩ := ack_event_step hpre hg rfl h hc hf
    exact ringEvent_arrive (b0 := ⟨.clc, 0, false⟩) (c0 := 2 * (g / L.block / 2)) he
      (by simp only [Bar.loc, Bar.off]) (show (0 : Nat) < 1 by decide) (.inl ⟨_, rfl⟩) rfl rfl rfl
  | arrive b =>
    obtain ⟨rel, sc, he⟩ := arrive_event hpre hg b rfl h hc hf
    have hlead : g / L.block % 2 = 0 := by simpa [leader] using hal b rfl
    exact ringEvent_arrive (b0 := ⟨.input, (InputRing.slotOf b).val, true⟩)
      (c0 := 2 * (g / L.block / 2)) he (InputRing.fullLoc_bar L _ _) (InputRing.slotOf b).isLt
      ⟨⟨_, rfl⟩, hlead⟩ rfl rfl rfl
  | load b j =>
    have hcode : kernel.code[Ref.refPcs.loaderPc (.load b j)]? =
        some (Instr.mk none (.cpTensor true true (rLoadDst b j) 0
          (.reg (if j.val < 2 then rMapA else rMapB))
          [.reg (rLoadK b), .reg (rLoadRow b j)]
          (rFullPtr (InputRing.slotOf b)) 0 none .tile)) :=
      (code_load b j).trans (congrArg some (loadInstr_cp b j))
    have hmap_reg : t.regs (if j.val < 2 then rMapA else rMapB) =
        some (.ptr 64 true (.param (if j.val < 2 then "gemm_kernel_param_0" else
          "gemm_kernel_param_1")) 0) := by
      have hjlt := j.isLt
      split_ifs with hj2
      · exact h.2.2.2.2.2.2.1
      · exact h.2.2.2.2.2.2.2.1 (Or.inr (by omega))
    have hb : ∀ a sp, e.kind = .tensorIssue a sp → TensorTransfer.bytes sp.descriptor = 16384 := by
      have h' := Option.some.inj (hc.symm.trans hcode)
      subst h'
      exact copy_bytes hpre hf hmap_reg (by split_ifs <;> simp)
    obtain ⟨a, sp, he, hm⟩ := load_event hpre hg b j rfl h hc hf
    exact ringEvent_tensor (b0 := ⟨.input, (InputRing.slotOf b).val, true⟩)
      (c0 := 2 * (g / L.block / 2)) he (hm.trans (InputRing.fullLoc_bar L _ _))
      (InputRing.slotOf b).isLt ⟨_, rfl⟩ rfl (hb a sp (by rw [he]))
  | _ =>
    exfalso; simp only [hc, Option.all_some, Bool.not_eq_true'] at hno
    exact hop hno
end Loader

namespace Mma
variable {P : Params} {L : Launch} {mem0 : Mem0} {g k : Nat} {t u : TState} {e : Event}
  {ins : Instr}

theorem ringEvent (hpre : Pre P L mem0) (hg : g < L.threads) {d : D} (hi : Inv d)
    (hl : Lead L g d) (h : AtD L g d t) (hc : kernel.code[Ref.refPcs.mmaPc d.site]? = some ins)
    (hf : Fires (Ref.refPcs.mmaPc d.site) (eventTmpl Prod L g t ins.op) e (some u))
    (hop : ¬ objectOp ins.op = false) :
    RingEvent L g k (.inr (.mma d)) e := by
  obtain ⟨s, w, q, fp, ap, cp, r, x⟩ := d
  have hno := mma_nonobj s
  cases s with
  | full s =>
    obtain ⟨ok, acq, sc, he⟩ := full_event hpre s rfl hi h hc hf
    have hev : g / L.block % 2 = 0 := by
      rcases hl with h' | h' | h' | h' <;> first | (simp only at h'; cases h') | exact h'
    exact ringEvent_wait (b0 := ⟨.input, s.val, true⟩) (c0 := g / L.block) he
      (by simp only [Bar.loc, Bar.off, Nat.add_assoc]) s.isLt ⟨_, rfl⟩ rfl (fun _ => hev)
  | accWait =>
    obtain ⟨ok, acq, sc, he⟩ := accWait_event hpre rfl hi h hc hf
    have hev : g / L.block % 2 = 0 := by
      rcases hl with h' | h' | h' | h' <;> first | (simp only at h'; cases h') | exact h'
    exact ringEvent_wait (b0 := ⟨.acc, w % 2, false⟩) (c0 := g / L.block) he
      (by simp only [Bar.loc, Bar.off, Loc.mk.injEq, true_and]; omega)
      (Nat.mod_lt _ (by decide)) ⟨_, rfl, rfl⟩ rfl (fun _ => hev)
  | clcWait =>
    obtain ⟨p, ok, acq, sc, -, he⟩ := clcWait_event hpre rfl h hc hf
    exact ringEvent_wait (b0 := ⟨.clc, 0, true⟩) (c0 := g / L.block) he
      (by simp only [Bar.loc, Bar.off]) (show (0 : Nat) < 1 by decide) ⟨_, rfl⟩ rfl
  | ack =>
    obtain rfl := Option.some.inj (hc.symm.trans Cert.Shard3.code_mbarArrive_11)
    exact ringEvent_ack hpre hg h.2.2.2.2.2.2.2.1 hf (.inr (.inl ⟨⟨_, rfl⟩, by
      rcases hl with h | h | h | h <;> first | cases h | exact h⟩))
  | commit s =>
    have hev : g / L.block % 2 = 0 := by rcases hl with h' | h' | h' | h' <;>
      first | cases h' | exact h'
    exact ringEvent_commit (b0 := ⟨.input, s.val, false⟩) (commit_event hpre hg s rfl h hc hf) hev
      s.isLt (by simp only [Bar.off]; omega) ⟨_, rfl⟩
  | accCommit =>
    have hev : g / L.block % 2 = 0 := by rcases hl with h' | h' | h' | h' <;>
      first | cases h' | exact h'
    exact ringEvent_commit (b0 := ⟨.acc, w % 2, true⟩) (accCommit_spec hpre hg rfl h hc hf) hev
      (Nat.mod_lt _ (by decide)) (by simp only [Bar.off]; omega) ⟨_, rfl, rfl⟩
  | _ =>
    exfalso; simp only [hc, Option.all_some, Bool.not_eq_true'] at hno
    exact hop hno
end Mma

namespace Scheduler
variable {P : Params} {L : Launch} {mem0 : Mem0} {g k : Nat} {t u : TState} {e : Event}
  {ins : Instr}

theorem ringEvent (hpre : Pre P L mem0) (hg : g < L.threads) {d : D} (hi : Inv d)
    (hl : Lead L g d) (h : AtD L g d t) (hc : kernel.code[Ref.refPcs.schedPc d.site]? = some ins)
    (hf : Fires (Ref.refPcs.schedPc d.site) (eventTmpl Prod L g t ins.op) e (some u))
    (hop : ¬ objectOp ins.op = false) :
    RingEvent L g k (.inr (.sched d)) e := by
  obtain ⟨s, ap, cp, r, x⟩ := d
  have hno := sched_nonobj s
  cases s with
  | ackWait =>
    obtain ⟨ok, sc, he, -⟩ := ackWait_event_v5 hpre hi rfl h hc hf
    exact ringEvent_wait (b0 := ⟨.clc, 0, false⟩) (c0 := g / L.block) he
      (by simp only [ackBar, Bar.loc, Bar.off]) (show (0 : Nat) < 1 by decide) ⟨_, rfl⟩ rfl
      (fun _ => by have := hl (.inl rfl); simpa [Loader.leader] using this)
  | clcWait =>
    obtain ⟨ok, sc, he, -⟩ := clcWait_event_v5 hpre hi rfl h hc hf
    exact ringEvent_wait (b0 := ⟨.clc, 0, true⟩) (c0 := g / L.block) he
      (by simp only [respBar, Bar.loc, Bar.off]) (show (0 : Nat) < 1 by decide) ⟨_, rfl⟩ rfl
  | ack =>
    obtain ⟨sc, he, -⟩ := ack_event_v5 hpre hg rfl h hc hf
    exact ringEvent_arrive (b0 := ⟨.clc, 0, false⟩) (c0 := 2 * (g / L.block / 2)) he
      (by simp only [leadAck, Bar.loc, Bar.off]) (show (0 : Nat) < 1 by decide)
      (.inr (.inr (.inl ⟨_, rfl⟩))) rfl rfl rfl
  | arriveTx =>
    obtain ⟨sc, he, -⟩ := arriveTx_event_v5 hpre rfl h hc hf
    exact ringEvent_arrive (b0 := ⟨.clc, 0, true⟩) (c0 := g / L.block) he
      (by simp only [respBar, Bar.loc, Bar.off]) (show (0 : Nat) < 1 by decide) ⟨_, rfl⟩ rfl rfl rfl
  | tryCancel =>
    have hl' := hl (.inr rfl)
    simp only [Loader.leader, decide_eq_true_eq] at hl'
    obtain ⟨he, -⟩ := tryCancel_event hpre rfl h hc hf
    subst he
    exact { wait := fun _ _ _ _ _ _ h' _ => by cases h'
            arrive := fun _ _ _ _ _ _ h' _ => by cases h'
            tensor := fun _ _ _ _ h' _ _ => by cases h'
            commit := fun _ _ _ _ h' _ _ => by cases h'
            init := fun _ _ _ h' _ => by cases h'
            clc := fun sp' tg' h' => by
              cases h'
              refine ⟨⟨.clc, 0, true⟩, Nat.one_pos, ⟨⟨_, rfl⟩, hl'⟩,
                by simp only [respBar, Bar.loc, Bar.off], rfl, fun c hc' => ?_⟩
              simp only [List.mem_filter, List.mem_range, beq_iff_eq, clusterOfCta_eq hpre] at hc'
              exact hc'.2
            copy := fun _ h' => by cases h'
            inval := fun _ h' => by cases h'
            loc := fun _ hm' => by
              rcases hm' with ⟨_, _, _, _, h'⟩ | ⟨_, _, _, _, h'⟩ | ⟨_, _, h', -⟩ <;> cases h'
            wait_leader := fun _ _ _ _ _ _ h' _ _ => by cases h'
            init_site := fun _ _ h' => by cases h' }
  | _ =>
    exfalso; simp only [hc, Option.all_some, Bool.not_eq_true'] at hno
    exact hop hno
end Scheduler

namespace Consumer
variable {P : Params} {L : Launch} {mem0 : Mem0} {g k : Nat} {t u : TState} {e : Event}
  {ins : Instr}

theorem ringEvent (hpre : Pre P L mem0) (hg : g < L.threads) {d : D} (hi : Inv d)
    (hw : tidOf L g / 32 < 8) (hfirst : d.site = .ack → first L g = true)
    (h : AtD L g d t) (hc : kernel.code[Ref.refPcs.consPc d.site]? = some ins)
    (hf : Fires (Ref.refPcs.consPc d.site) (eventTmpl Prod L g t ins.op) e (some u))
    (hop : ¬ objectOp ins.op = false) :
    RingEvent L g k (.inr (.cons d)) e := by
  have hj : tidOf L g / 32 / 4 < 2 := by omega
  have htid : tidOf L g < 256 := by omega
  obtain ⟨s, m, n, m', n', cp, ap, resp, x, acc, base⟩ := d
  have hno := cons_nonobj s
  cases s with
  | clcWait =>
    obtain ⟨k', sc, htm⟩ := tmpl_clcWait hpre rfl hi h hc
    rw [htm] at hf; obtain ⟨ok, he, -⟩ := hf
    exact ringEvent_wait (b0 := ⟨.clc, 0, true⟩) (c0 := g / L.block) he
      (by simp only [clcResp, Bar.loc, Bar.off]) (show (0 : Nat) < 1 by decide) ⟨_, rfl⟩ rfl
  | accWait =>
    obtain ⟨k', sc, htm⟩ := tmpl_accWait hpre rfl hi htid h hc
    rw [htm] at hf; obtain ⟨ok, he, -⟩ := hf
    exact ringEvent_wait (b0 := ⟨.acc, tidOf L g / 32 / 4, true⟩) (c0 := g / L.block) he
      rfl hj ⟨⟨_, rfl⟩, rfl⟩ rfl
  | ack =>
    obtain ⟨sc, htm⟩ := tmpl_ack hpre hg rfl h hc
    rw [htm] at hf; obtain ⟨he, -⟩ := hf
    exact ringEvent_arrive (b0 := ⟨.clc, 0, false⟩) (c0 := 2 * (g / L.block / 2)) he
      (by simp only [clcAck, Bar.loc, Bar.off]) (show (0 : Nat) < 1 by decide)
      (.inr (.inr (.inr ⟨⟨_, rfl⟩, hfirst rfl⟩))) rfl rfl rfl
  | accArrive =>
    obtain ⟨sc, htm⟩ := tmpl_accArrive hpre hg htid rfl h hc
    rw [htm] at hf; obtain ⟨he, -⟩ := hf
    exact ringEvent_arrive (b0 := ⟨.acc, tidOf L g / 32 / 4, false⟩)
      (c0 := 2 * (g / L.block / 2)) he rfl hj ⟨⟨_, rfl⟩, rfl⟩ rfl rfl rfl
  | _ =>
    exfalso; simp only [hc, Option.all_some, Bool.not_eq_true'] at hno
    exact hop hno
end Consumer

section Execution

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}
/-- Prologue initialization `i` is of ring barrier `b` exactly when the offsets agree, and then
it is the barrier's initialization, with its index and count. -/
theorem init_bar (i : Fin 18) {b : Bar} (hb : b.Valid) (h : Prologue.initOff i = b.off) :
    2 + i.val = b.initIndex ∧ Prologue.initCount i = b.count := by
  obtain ⟨r, s, f⟩ := b
  simp only [Bar.Valid] at hb; simp only [Bar.initIndex]
  cases r <;> cases f <;> simp only [Ring.slots] at hb <;>
    fin_cases i <;> simp only [Prologue.initOff, Bar.off, Prologue.initCount, Bar.count] at h ⊢ <;>
    constructor <;> first | trivial | omega

/-- The prologue initialization of ring barrier `b`. -/
@[expose]
def Bar.initSlot (b : Bar) : Fin 18 := ⟨(b.off / 8 - 1) % 18, Nat.mod_lt _ (by decide)⟩

theorem Bar.initSlot_off {b : Bar} (hb : b.Valid) : Prologue.initOff b.initSlot = b.off := by
  obtain ⟨r, s, f⟩ := b
  simp only [Bar.Valid] at hb
  cases r <;> cases f <;> simp only [Ring.slots] at hb <;>
    · interval_cases s <;> rfl

/-- The prologue initializes an input object only on its CTA's thread 0, as its initialization. -/
theorem prologue_ringEvent (hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X)
    {g k : Nat} {e : Event} {p : Prologue.D} (hg : g < L.threads) (he : X.get (g, k) = some e)
    (hσ : V5.Frame.stateAt (code L) X g k =
      some (some (.inl p))) {t : TState} {ins : Instr} {o : Option TState}
    (hc : kernel.code[Ref.refPcs.proPc p.site]? = some ins)
    (_hf : Fires (Ref.refPcs.proPc p.site) (eventTmpl Prod L g t ins.op) e o)
    (hop : ¬ objectOp ins.op = false) : RingEvent L g k (.inl p) e := by
  have hlen : k ≤ (X.tr g).length := (List.getElem?_eq_some_iff.mp he).1.le
  obtain ⟨hidx, -, hcanon⟩ := (onPath_all hpre hX hg k hlen).1 p hσ
  obtain ⟨s, w⟩ := p
  have hno := pro_nonobj s
  cases s with
  | init i =>
    have hf0 : g % L.block = 0 := (Prologue.first_iff L g).1 (hcanon.2.1 i rfl)
    have hk : k = 2 + i.val := by simpa [Prologue.index] using hidx
    subst hk
    have hkind := init_event hpre hX hg hf0 i he
    exact
      { wait := fun _ _ _ _ _ _ hk _ => by rw [hkind] at hk; cases hk
        arrive := fun _ _ _ _ _ _ hk _ => by rw [hkind] at hk; cases hk
        tensor := fun _ _ _ _ hk _ _ => by rw [hkind] at hk; cases hk
        commit := fun _ _ _ _ hk _ _ => by rw [hkind] at hk; cases hk
        init := fun b cta c hk hb => by
          simp only [hkind, Kind.mbInit.injEq] at hk
          obtain ⟨hl, rfl⟩ := hk
          simp only [Prologue.initLoc, Bar.loc, Loc.mk.injEq, true_and] at hl
          exact ⟨hf0, hl.1.symm, init_bar i hb (by omega)⟩
        clc := fun _ _ hk => by rw [hkind] at hk; cases hk
        copy := fun _ hk => by rw [hkind] at hk; cases hk
        inval := fun _ hk => by rw [hkind] at hk; cases hk
        loc := fun _ hm' => by
          rcases hm' with ⟨_, _, _, _, hk⟩ | ⟨_, _, _, _, hk⟩ | ⟨_, _, hk, -⟩ <;>
            (rw [hkind] at hk; cases hk)
        wait_leader := fun _ _ _ _ _ _ hk _ _ => by rw [hkind] at hk; cases hk
        init_site := fun m c hk => by
          simp only [hkind, Kind.mbInit.injEq] at hk
          obtain ⟨rfl, rfl⟩ := hk
          refine ⟨hf0, rfl, ?_, ?_, ?_, rfl, ?_, ?_⟩
          · simp only [Prologue.initLoc, Nat.add_sub_cancel_left]
            fin_cases i <;> rfl
          · fin_cases i <;> decide
          · fin_cases i <;> decide
          · simp only [Prologue.initLoc]
            fin_cases i <;> simp only [Prologue.initOff] <;> omega
          · simp only [Prologue.initLoc]
            fin_cases i <;> simp only [Prologue.initOff] <;> omega }
  | _ =>
    exfalso; simp only [hc, Option.all_some, Bool.not_eq_true'] at hno
    exact hop hno

/-- Every event of a tracked thread uses the input ring's objects as `RingEvent` says. -/
theorem ring_event (hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X) {g k : Nat}
    {e : Event} {d : ThreadD} (hg : g < L.threads) (he : X.get (g, k) = some e)
    (hσ : V5.Frame.stateAt (code L) X g k = some (some d)) : RingEvent L g k d e := by
  obtain ⟨t, ins, o, hat, hinv, hc, hfire⟩ :=
    V5.Frame.fired_site (fun _ => sound hpre) hX he hσ (.inl rfl)
  cases o with
  | none => exact ringEvent_of_notObject (fires_none_notObject hfire)
  | some u =>
    by_cases hop : objectOp ins.op = false
    · exact ringEvent_of_notObject (notObject_of_op hop hfire)
    rcases d with p | (l | m | s | c)
    · exact prologue_ringEvent hpre hX hg he hσ hc hfire hop
    · exact Loader.ringEvent hpre hg hinv.2 hat hc hfire hop
    · exact Mma.ringEvent hpre hg hinv.1 hinv.2.2 hat hc hfire hop
    · exact Scheduler.ringEvent hpre hg hinv.1 hinv.2 hat hc hfire hop
    · have hw := role_warp hpre hX hg k (List.getElem?_eq_some_iff.mp he).1.le _ hσ
      simp only [roleWarp, Prologue.warpOf] at hw
      exact Consumer.ringEvent hpre hg hinv.1 hw hinv.2.2 hat hc hfire hop

/-- A poll is on an mbarrier of the polling thread's own CTA. -/
theorem wait_local (hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X) {g k : Nat}
    {e : Event} {d : ThreadD} (hg : g < L.threads) (he : X.get (g, k) = some e)
    (hσ : V5.Frame.stateAt (code L) X g k =
      some (some d)) {m : Loc} {p : Nat} {ok acq : Bool} {sc : MbarScope}
    (hk : e.kind = .wait m p ok acq sc) : m.space = .shared ∧ m.cta = g / L.block := by
  obtain ⟨o, hfo⟩ := (V5.Frame.trace (fun _ => sound hpre) hX hg).fired_at he hσ
  obtain ⟨t, ins, -, -, -, hfire⟩ := SiteMachine.fired_site (sound hpre hg) hfo (.inl rfl)
  obtain ⟨pred, base, off, par, sc', hop, -⟩ := fires_wait_flags hfire hk
  rw [hop] at hfire
  cases o with
  | none => exact (fires_none_notWait hfire _ _ _ _ _ hk).elim
  | some u =>
    cases hm : mbarLoc L g t base off with
    | error f =>
      simp [eventTmpl, tmaTmpl, hm, bind, Except.bind, ofExec, widenMbarScope, Fires] at hfire
    | ok loc =>
      cases hp : readBits L g t 32 par with
      | error f =>
        simp [eventTmpl, tmaTmpl, hm, hp, bind, Except.bind, ofExec, widenMbarScope, Fires] at hfire
      | ok bits =>
        obtain ⟨ok', acq', sc'', he, -⟩ := fires_wait_at hm hp hfire
        rw [he] at hk
        cases hk
        exact mbarLoc_local hm

/-- Before a role's event, CTA thread 0 of each cluster CTA has initialized each ring barrier,
published to the event. -/
theorem ring_initialized (hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X)
    {g j : Nat} {ev : Event} {r : Prologue.Role} {b : Bar} {cta : Nat} (hg : g < L.threads)
    (he : X.get (g, j) = some ev) (hσ : V5.Frame.stateAt (code L) X g j =
      some (some (.inr r))) (hbv : b.Valid)
    (hcta : cta < L.grid) (hcl : L.clusterOfCta cta = L.clusterOfCta (g / L.block)) :
    ∃ pc, X.get (cta * L.block, b.initIndex) = some ⟨pc, .mbInit (b.loc L cta) b.count⟩ ∧
      baseCausality L X (cta * L.block, b.initIndex) (g, j) := by
  have hblock : 0 < L.block := by rw [hpre.block]; norm_num
  set g0 := cta * L.block with hg0
  have hg0t : g0 < L.threads := Nat.mul_lt_mul_of_pos_right hcta hblock
  have hf0 : g0 % L.block = 0 := Nat.mul_mod_left _ _
  have hc0 : g0 / L.block = cta := Nat.mul_div_cancel _ hblock
  have hcl' : SameCluster L g0 g := ⟨hg0t, hg, by rw [hc0, hcl]⟩
  have hj := Prologue.post_cluster hpre hX (List.getElem?_eq_some_iff.mp he).1.le hσ
  set i := b.initSlot
  have hloc : Prologue.initLoc L g0 i = b.loc L cta := by
    simp only [Prologue.initLoc, Bar.loc, hc0, i, Bar.initSlot_off hbv]
  have hsync := clusterSync_of_post_event hX hblock hpre.oneDimLaunch.1
    (Prologue.cluster_before hpre hX)
    (Prologue.cluster_arrive hpre hX) (Prologue.cluster_wait hpre hX) hcl' he hj
    (i := 2 + i.val) (by rw [Prologue.clusterIndex_first ((Prologue.first_iff L g0).2 hf0)]; omega)
  have hhb : baseCausality L X (g0, 2 + i.val) (g, j) :=
    Relation.TransGen.single (Or.inr (Or.inr (Or.inr (Or.inl hsync))))
  obtain ⟨-, a, -, -, ha, hai, -, -⟩ := hsync
  obtain ⟨e0, he0⟩ : ∃ e0, X.get (g0, 2 + i.val) = some e0 :=
    ⟨_, List.getElem?_eq_getElem (by omega)⟩
  have hkind := init_event hpre hX hg0t hf0 i he0
  rw [hloc] at hkind
  obtain ⟨hidx, hcnt⟩ := init_bar i hbv (Bar.initSlot_off hbv)
  rw [← hidx]
  refine ⟨e0.pc, ?_, ?_⟩
  · rw [he0, ← hcnt, ← hkind]
  · exact hhb
end Execution
end
end PTX.Kernels.Fp16Gemm8192.Proof

/-! ## ClusterStart -/
namespace PTX.Kernels.Fp16Gemm8192.Proof
open PTX PTX.Proof PTX.V5 PTX.V5.Core PTX.V5.Domain
noncomputable section
set_option maxRecDepth 100000
variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}
/-- After a role's event, every thread of the cluster has started: its trace is nonempty. -/
theorem cluster_started_thm (hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X) {g j h :
    Nat}
    {ev : Event} {r : Prologue.Role} (hg : g < L.threads) (he : X.get (g, j) = some ev)
    (hσ : V5.Frame.stateAt (code L) X g j = some (some (.inr r))) (hh : h < L.threads)
    (hcl : L.clusterOfCta (h / L.block) = L.clusterOfCta (g / L.block)) : X.tr h ≠ [] := by
  have hblock : 0 < L.block := by rw [hpre.block]; norm_num
  have hlen : j ≤ (X.tr g).length := (List.getElem?_eq_some_iff.mp he).1.le
  have hj := Prologue.post_cluster hpre hX hlen hσ
  have hcl' : SameCluster L h g := ⟨hh, hg, hcl⟩
  have hsync := clusterSync_of_post_event hX hblock hpre.oneDimLaunch.1
    (Prologue.cluster_before hpre hX)
    (Prologue.cluster_arrive hpre hX) (Prologue.cluster_wait hpre hX) hcl' he hj
    (i := 0) (Prologue.clusterIndex_pos L h)
  obtain ⟨-, a, -, -, ha, -, -, -⟩ := hsync
  intro hnil
  rw [hnil, List.length_nil] at ha
  exact absurd ha (Nat.not_lt_zero a)

/-- **The ring initialization before a warp 8 to 11 role.** A role state of such a thread lies
past its cluster wait, and the state after the wait is the register lowering, a prologue state.
So the event after the wait is in the trace, and the cluster barrier orders thread 0's
initialization of each ring barrier of the CTA before that event. -/
theorem ring_init_exists_thm (hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X) :
    ∀ {g k : Nat} {r : Prologue.Role} {b : Bar} {cta : Nat}, g < L.threads →
    8 ≤ g % L.block / 32 → k ≤ (X.tr g).length → V5.Frame.stateAt (code L) X g k =
      some (some (.inr r)) →
    b.Valid → cta < L.grid → L.clusterOfCta cta = L.clusterOfCta (g / L.block) →
    ∃ pc, X.get (cta * L.block, b.initIndex) = some ⟨pc, .mbInit (b.loc L cta) b.count⟩ := by
  intro g k r b cta hg h8 hk hσ hb hcta hcl
  have hblock : 0 < L.block := by rw [hpre.block]; norm_num
  have hpost := Prologue.post_cluster hpre hX hk hσ
  have hA : Prologue.clusterIndex L g < (X.tr g).length := by omega
  obtain ⟨p, hp⟩ := Prologue.prologue_state hpre hX hg (Prologue.clusterIndex L g)
    (Prologue.clusterIndex_pos L g) le_rfl hA
  obtain ⟨hidx, hwp, hcp⟩ := (onPath_all hpre hX hg _ hA.le).1 p hp
  have hw : p.w = Prologue.warpOf L g := hwp (Prologue.clusterIndex_pos L g)
  have hsite := Prologue.site_of_clusterIndex hcp hw hidx.symm
  obtain ⟨s, w⟩ := p
  simp only at hsite
  subst hsite
  have hw' : w = g % L.block / 32 := hw
  have hw12 : g % L.block / 32 < 12 := Prologue.warpOf_lt hpre g
  obtain ⟨e, he⟩ : ∃ e, (X.tr g)[Prologue.clusterIndex L g]? = some e :=
    ⟨_, List.getElem?_eq_getElem hA⟩
  have hs1 : V5.Frame.stateAt (code L) X g (Prologue.clusterIndex L g + 1) =
    some (some (.inl ⟨.wait, w⟩)) :=
    (stateAt_succ_inl he hp).trans rfl
  -- the state after the wait is the register lowering, a prologue state, not the role state
  have hne : k ≠ Prologue.clusterIndex L g + 2 := by
    intro hkeq
    rw [hkeq] at hσ
    obtain ⟨e', he'⟩ : ∃ e, (X.tr g)[Prologue.clusterIndex L g + 1]? = some e :=
      ⟨_, List.getElem?_eq_getElem (by omega)⟩
    have hs2 : V5.Frame.stateAt (code L) X g (Prologue.clusterIndex L g + 2) =
        Prologue.next L g ⟨.wait, w⟩ e' := stateAt_succ_inl he' hs1
    have hw4 : w / 4 = 2 := by omega
    have hnext : Prologue.next L g ⟨.wait, w⟩ e' =
        some (some (.inl ⟨.setMaxReg, w⟩)) := by
      simp [Prologue.next, hw4]
    rw [hs2, hnext] at hσ
    simp at hσ
  have hj : Prologue.clusterIndex L g + 2 < k := by omega
  have hlt2 : Prologue.clusterIndex L g + 2 < (X.tr g).length := by omega
  obtain ⟨ev, he2⟩ : ∃ ev, X.get (g, Prologue.clusterIndex L g + 2) = some ev :=
    ⟨_, List.getElem?_eq_getElem hlt2⟩
  set g0 := cta * L.block
  have hg0t : g0 < L.threads := by
    unfold Launch.threads
    exact Nat.mul_lt_mul_of_pos_right hcta hblock
  have hf0 : g0 % L.block = 0 := Nat.mul_mod_left _ _
  have hc0 : g0 / L.block = cta := Nat.mul_div_cancel _ hblock
  have hcl' : SameCluster L g0 g := ⟨hg0t, hg, by rw [hc0, hcl]⟩
  set i := b.initSlot
  have hloc : Prologue.initLoc L g0 i = b.loc L cta := by
    simp only [Prologue.initLoc, Bar.loc, hc0, i, Bar.initSlot_off hb]
  have hjs : Prologue.clusterIndex L g + 1 < Prologue.clusterIndex L g + 2 := by omega
  have hsync := clusterSync_of_post_event hX hblock hpre.oneDimLaunch.1
    (Prologue.cluster_before hpre hX)
    (Prologue.cluster_arrive hpre hX) (Prologue.cluster_wait hpre hX) hcl' he2 hjs
    (i := 2 + i.val) (by rw [Prologue.clusterIndex_first ((Prologue.first_iff L g0).2 hf0)]; omega)
  obtain ⟨-, a, -, -, ha, hai, -, -⟩ := hsync
  obtain ⟨e0, he0⟩ : ∃ e0, X.get (g0, 2 + i.val) = some e0 :=
    ⟨_, List.getElem?_eq_getElem (by omega)⟩
  have hkind := init_event hpre hX hg0t hf0 i he0
  rw [hloc] at hkind
  obtain ⟨hinit, hcnt⟩ := init_bar i hb (Bar.initSlot_off hb)
  rw [← hinit]
  refine ⟨e0.pc, ?_⟩
  rw [he0, ← hcnt, ← hkind]
end
end PTX.Kernels.Fp16Gemm8192.Proof

/-! ## ConsumerInit -/
namespace PTX.Kernels.Fp16Gemm8192.Proof
open PTX PTX.Proof PTX.V5 PTX.V5.Core PTX.V5.Domain
noncomputable section
set_option maxRecDepth 100000
variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}
/-- A consumer state after one more event is the register increase, or follows a consumer state
one event earlier. -/
theorem cons_pred {g k : Nat} {e : Event} {c : Consumer.D}
    (he : (X.tr g)[k]? = some e)
    (hσ : V5.Frame.stateAt (code L) X g (k + 1) = some (some (.inr (.cons c)))) :
    (∃ c', V5.Frame.stateAt (code L) X g k = some (some (.inr (.cons c')))) ∨ c =
      Prologue.consStart :=
    by
  have hs1 := V5.Frame.stateAt_succ (C := code L) (X := X) he
  rw [hσ] at hs1
  cases hs : V5.Frame.stateAt (code L) X g k with
  | none => rw [hs] at hs1; simp at hs1
  | some σ =>
    cases σ with
    | none =>
      rw [hs] at hs1
      have hdead : (code L g).toMachine.next none e = some none := rfl
      cases hs1.trans hdead
    | some d =>
      cases d with
      | inl p =>
        have hp : Prologue.next L g p e = some (some (.inr (.cons c))) :=
          (stateAt_succ_inl he hs).symm.trans hσ
        exact .inr (Prologue.next_cons hp)
      | inr r =>
        rw [hs] at hs1
        cases r with
        | cons c' => exact .inl ⟨c', rfl⟩
        | loader l =>
          have hn : (code L g).toMachine.next (some (.inr (.loader l))) e =
              some (some (.inr (.cons c))) := hs1.symm
          obtain ⟨l', -, h⟩ := next_of_loader (d' := .inr (.cons c)) hn
          cases h
        | mma m =>
          have hn : (code L g).toMachine.next (some (.inr (.mma m))) e =
              some (some (.inr (.cons c))) := hs1.symm
          obtain ⟨m', -, h⟩ := next_of_mma (d' := .inr (.cons c)) hn
          cases h
        | sched s =>
          have hn : (code L g).toMachine.next (some (.inr (.sched s))) e =
              some (some (.inr (.cons c))) := hs1.symm
          obtain ⟨s', -, h⟩ := next_of_sched (d' := .inr (.cons c)) hn
          cases h

/-- **The consumer's accumulator-full barrier is initialized before its accumulator wait.** A
consumer at its accumulator-full wait is in a consumer state, which CTA thread 0 of its own CTA
initialized (`ring_initialized`, at the event before its state). -/
theorem cons_acc_init_thm (hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X)
    {g : Nat} {c : Consumer.D} (hg : g < L.threads)
    (hσ : V5.Frame.stateAt (code L) X g (X.tr g).length = some (some (.inr (.cons c))))
    (hs : c.site = .accWait) :
    ∃ ipc, X.get (g / L.block * L.block, Bar.initIndex ⟨.acc, g % L.block / 32 / 4, true⟩) =
      some ⟨ipc, .mbInit (Bar.loc L (g / L.block) ⟨.acc, g % L.block / 32 / 4, true⟩)
        (Bar.count ⟨.acc, g % L.block / 32 / 4, true⟩)⟩ := by
  have hblock : 0 < L.block := by rw [hpre.block]; norm_num
  have hlen : (X.tr g).length ≠ 0 := by
    intro h0
    rw [h0, stateAt_zero] at hσ
    cases hσ
  obtain ⟨k, hk⟩ : ∃ k, (X.tr g).length = k + 1 := ⟨(X.tr g).length - 1, by omega⟩
  have hkl : k < (X.tr g).length := by omega
  obtain ⟨e, he⟩ : ∃ e, (X.tr g)[k]? = some e := ⟨_, List.getElem?_eq_getElem hkl⟩
  rw [hk] at hσ
  rcases cons_pred he hσ with ⟨c', hc'⟩ | hcs
  · -- the state before the last event is a consumer state, whose warp is below eight
    have hwarp := role_warp hpre hX hg k (by omega) (.cons c') hc'
    simp only [roleWarp, Prologue.warpOf] at hwarp
    have hvalid : (⟨.acc, g % L.block / 32 / 4, true⟩ : Bar).Valid := by
      simp only [Bar.Valid, Ring.slots]
      omega
    have hgrid : g / L.block < L.grid := by
      have hg' : g < L.grid * L.block := hg
      rw [Nat.div_lt_iff_lt_mul hblock]
      exact hg'
    have he' : X.get (g, k) = some e := he
    obtain ⟨pc, hpc, -⟩ := ring_initialized hpre hX (b := ⟨.acc, g % L.block / 32 / 4, true⟩)
      (cta := g / L.block) hg he' hc' hvalid hgrid rfl
    exact ⟨pc, hpc⟩
  · -- the register increase is not an accumulator wait
    rw [hcs] at hs
    simp [Prologue.consStart] at hs
end
end PTX.Kernels.Fp16Gemm8192.Proof

/-! ## InputOps -/
namespace PTX.Kernels.Fp16Gemm8192.Proof
open PTX PTX.Proof PTX.V5 PTX.V5.Core PTX.V5.Domain PTX.V5
noncomputable section
/-! ## The kernel's loads and MMAs are at the loader's and the MMA thread's sites -/
/-- The positions of the loader's loads. -/
@[expose]
def loadPcs : List Nat := Ref.refLoadPcs

@[expose]
def mmaPcs : List Nat := Ref.refMmaPcs

@[expose]
def tcMmaOp (op : Op) : Bool :=
  decide (opEventClass op = .tcMma)

theorem fires_tcMma_op {A : List Assumption} {L : Launch} {g pc : Nat}
    {t : TState} {op : Op} {e : Event} {o : Option TState}
    (hf : Fires pc (eventTmpl A L g t op) e o)
    {dst : Nat} {sp : TcMma.OperandSpec} {acc : Bool} {mask : List Nat}
    (hk : e.kind = .tc (.mma dst sp acc mask)) : tcMmaOp op = true := by
  have hc := fires_eventClass hf
  rw [hk] at hc
  cases hcls : opEventClass op <;> simp [hcls, EventInClass, tcMmaOp] at hc ⊢

theorem kernel_load_pcs : OpPcsFast kernel.code tensorOp loadPcs = true := by
  decide +kernel

/-- The kernel's MMAs are the MMA thread's (decided on the code, in one pass). -/
theorem kernel_mma_pcs : OpPcsFast kernel.code tcMmaOp mmaPcs = true := by
  decide +kernel

/-- A state at a load position is the loader at a load. -/
theorem load_state {L : Launch} {g : Nat} {d : ThreadD} (h : (code L g).pc d ∈ loadPcs) :
    ∃ l b j, d = .inr (.loader l) ∧ l.site = .load b j := by
  rcases d with ⟨site, w⟩ | (⟨site, m, n, q, cp, r, x⟩ | ⟨site, w, q, fp, ap, cp, r, x⟩ |
      ⟨site, ap, cp, r, x⟩ | ⟨site, mm, n, m', n', cp, ap, resp, x, acc, base⟩)
  · change Ref.refPcs.proPc site ∈ loadPcs at h
    cases site <;> (exfalso; clear * - h; revert h; decide +kernel +revert)
  · change Ref.refPcs.loaderPc site ∈ loadPcs at h
    cases site <;> first
      | exact ⟨_, _, _, rfl, rfl⟩
      | (exfalso; clear * - h; revert h; decide +kernel +revert)
  · change Ref.refPcs.mmaPc site ∈ loadPcs at h
    cases site <;> (exfalso; clear * - h; revert h; decide +kernel +revert)
  · change Ref.refPcs.schedPc site ∈ loadPcs at h
    cases site <;> (exfalso; clear * - h; revert h; decide +kernel +revert)
  · change Ref.refPcs.consPc site ∈ loadPcs at h
    cases site <;> (exfalso; clear * - h; revert h; decide +kernel +revert)

/-- A state at an MMA position is the MMA thread at an MMA. -/
theorem mma_state {L : Launch} {g : Nat} {d : ThreadD} (h : (code L g).pc d ∈ mmaPcs) :
    ∃ m s j, d = .inr (.mma m) ∧ m.site = .mma s j := by
  rcases d with ⟨site, w⟩ | (⟨site, m, n, q, cp, r, x⟩ | ⟨site, w, q, fp, ap, cp, r, x⟩ |
      ⟨site, ap, cp, r, x⟩ | ⟨site, mm, n, m', n', cp, ap, resp, x, acc, base⟩)
  · change Ref.refPcs.proPc site ∈ mmaPcs at h
    cases site <;> (exfalso; clear * - h; revert h; decide +kernel +revert)
  · change Ref.refPcs.loaderPc site ∈ mmaPcs at h
    cases site <;> (exfalso; clear * - h; revert h; decide +kernel +revert)
  · change Ref.refPcs.mmaPc site ∈ mmaPcs at h
    cases site <;> first
      | exact ⟨_, _, _, rfl, rfl⟩
      | (exfalso; clear * - h; revert h; decide +kernel +revert)
  · change Ref.refPcs.schedPc site ∈ mmaPcs at h
    cases site <;> (exfalso; clear * - h; revert h; decide +kernel +revert)
  · change Ref.refPcs.consPc site ∈ mmaPcs at h
    cases site <;> (exfalso; clear * - h; revert h; decide +kernel +revert)

namespace Loader
variable {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat} {t u : TState} {e : Event}
/-- A tensor load through a map held as the A or B parameter, to a destination held as a 32-bit
shared address: the copy of the map's 64 x 128 box into that address of the thread's CTA. -/
theorem copy_stage (hpre : Pre P L mem0) {dst mb r : Nat} {cs : List Opnd} {pc : Nat}
    (hf : Fires pc (eventTmpl Prod L g t (.cpTensor true true dst 0 (.reg r) cs mb 0 none .tile))
      e (some u))
    {name : String} (hr0 : t.regs r = some (.ptr 64 true (.param name) 0))
    (hn : name = "gemm_kernel_param_0" ∨ name = "gemm_kernel_param_1")
    {st : Nat} (hd : t.regs dst = some (PTX.V5.Core.b32 st)) (hst : st < 2 ^ 32) :
    ∃ a sp, e = ⟨pc, .tensorIssue a sp⟩ ∧ ∃ base cls origin,
      sp = stageCopy (Fp16Gemm8192.mapA base cls) origin (g / L.block) st sp.mbar true .two ∧
      L.tensorMaps a = some ⟨1, Fp16Gemm8192.mapA base cls⟩ ∧
      (L.paramObjects "gemm_kernel_param_0" = some (mapParam "gemm_kernel_param_0", a) ∨
        L.paramObjects "gemm_kernel_param_1" = some (mapParam "gemm_kernel_param_1", a)) ∧
      TensorCopy.RoutingOk L (g / L.block) sp := by
  obtain ⟨a, sp, rfl, hma, ⟨d, hd', hdesc⟩, hrows, hdst, hca, hgrp⟩ := fires_cpTensor_box hf
  have hroute := (fires_cpTensor_route hf rfl).1
  obtain ⟨M, base, cls, hpar, h1, h2, hD⟩ : ∃ M base cls,
      L.paramObjects name = some (mapParam name, M) ∧ M % 128 = 0 ∧ M + 128 ≤ 2 ^ 64 ∧
      L.tensorMaps M = some ⟨1, Fp16Gemm8192.mapA base cls⟩ := by
    rcases hn with rfl | rfl
    · exact ⟨_, _, _, hpre.paramA, hpre.mapAlignment.1, hpre.mapRange.1, hpre.mapA⟩
    · exact ⟨_, _, _, hpre.paramB, hpre.mapAlignment.2.1, hpre.mapRange.2.1, hpre.mapB⟩
  obtain rfl : a = M := by
    simp only [tensorMapAddress, readValue, readReg, hr0, hpar, mapParam, ParamObjectDecl.bytes,
      bind, Except.bind, pure, Except.pure, le_refl, Nat.ofNat_pos, h1,
      show M + 128 ≤ 2 ^ 64 from h2, and_self, ↓reduceIte, Except.ok.injEq] at hma
    exact hma.symm
  refine ⟨a, sp, rfl, base, cls, ?_⟩
  obtain ⟨⟨outer, desc, origin, sb, rows⟩, mbar, ca, grp⟩ := sp
  rw [hD] at hd'
  simp only [Option.some.injEq] at hd'
  cases hd'
  simp only [TensorMode.transfer] at hdesc
  subst hdesc
  simp only [iff_true] at hrows
  subst hrows
  simp only at hca hgrp
  subst hca hgrp
  have hsb : sb = ⟨.shared, g / L.block, st⟩ := by
    simp only [sharedEffAddr, readReg, hd, PTX.V5.Core.b32, bind, Except.bind, pure,
      Except.pure, readBits,
      Except.ok.injEq] at hdst
    rw [← hdst]
    simp only [truncBits]
    simp
    omega
  subst hsb
  refine ⟨origin, rfl, hD, ?_, hroute⟩
  rcases hn with rfl | rfl
  · exact .inl hpar
  · exact .inr hpar

private theorem loadInstr_cp_ops (b : Fin 8) (j : Fin 3) :
    loadInstr b j = Instr.mk none (.cpTensor true true (rLoadDst b j) 0
      (.reg (if j.val < 2 then rMapA else rMapB))
      [.reg (rLoadK b), .reg (rLoadRow b j)]
      (rFullPtr (InputRing.slotOf b)) 0 none .tile) := by
  fin_cases b <;> fin_cases j <;> rfl

/-- **The loader's loads.** The load at block `b`, part `j`, is a tensor issue completing on slot
`b % 4`'s full barrier in the cluster's leader CTA: the copy of the A or B map's 64 x 128 box
into tile `j` of slot `b % 4` of the loader's CTA. -/
theorem load_stage (hpre : Pre P L mem0) (hg : g < L.threads) {d : D} {ins : Instr} (b : Fin 8)
    (j : Fin 3) (hs : d.site = .load b j) (h : AtD L g d t)
    (hc : kernel.code[Ref.refPcs.loaderPc d.site]? = some ins)
    (hf : Fires (Ref.refPcs.loaderPc d.site) (eventTmpl Prod L g t ins.op) e (some u)) :
    ∃ a sp, e = ⟨Ref.refPcs.loaderPc d.site, .tensorIssue a sp⟩ ∧
      sp.mbar = InputRing.fullLoc L ((g / L.block) / 2) (InputRing.slotOf b) ∧
      ∃ base cls origin, sp = stageCopy (Fp16Gemm8192.mapA base cls) origin (g / L.block)
        (L.sharedBase + InputRing.stageOff (InputRing.slotOf b).val j.val) sp.mbar true .two ∧
        L.tensorMaps a = some ⟨1, Fp16Gemm8192.mapA base cls⟩ ∧
        (L.paramObjects "gemm_kernel_param_0" = some (mapParam "gemm_kernel_param_0", a) ∨
          L.paramObjects "gemm_kernel_param_1" = some (mapParam "gemm_kernel_param_1", a)) ∧
        TensorCopy.RoutingOk L (g / L.block) sp := by
  obtain ⟨a, sp, he, hm⟩ := load_event hpre hg b j hs h hc hf
  refine ⟨a, sp, he, hm, ?_⟩
  have hbase := hpre.sharedRange
  unfold sharedBytes at hbase
  obtain ⟨site, m, n, q, cp, r, x⟩ := d
  simp only at hs h hc hf he ⊢
  subst hs
  have hst : L.sharedBase + InputRing.stageOff (InputRing.slotOf b).val j.val < 2 ^ 32 := by
    have := InputRing.stageOff_lt (InputRing.slotOf b).isLt j.isLt
    omega
  have hcode : kernel.code[Ref.refPcs.loaderPc (.load b j)]? =
      some (Instr.mk none (.cpTensor true true (rLoadDst b j) 0
        (.reg (if j.val < 2 then rMapA else rMapB))
        [.reg (rLoadK b), .reg (rLoadRow b j)]
        (rFullPtr (InputRing.slotOf b)) 0 none .tile)) :=
    (code_load b j).trans (congrArg some (loadInstr_cp_ops b j))
  obtain rfl := Option.some.inj (hc.symm.trans hcode)
  have hmap_reg : t.regs (if j.val < 2 then rMapA else rMapB) =
      some (.ptr 64 true (.param (if j.val < 2 then "gemm_kernel_param_0" else
        "gemm_kernel_param_1")) 0) := by
    have hjlt := j.isLt
    split_ifs with hj2
    · exact h.2.2.2.2.2.2.1
    · exact h.2.2.2.2.2.2.2.1 (Or.inr (by omega))
  have hdst_reg : t.regs (rLoadDst b j) =
      some (PTX.V5.Core.b32 (L.sharedBase + InputRing.stageOff (InputRing.slotOf b).val j.val)) :=
    h.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨a', sp', he', base, cls, origin, hrest⟩ :=
    copy_stage hpre hf hmap_reg (by split_ifs <;> simp) hdst_reg hst
  rw [he] at he'
  simp only [Event.mk.injEq, Kind.tensorIssue.injEq] at he'
  obtain ⟨-, rfl, rfl⟩ := he'
  exact ⟨base, cls, origin, hrest⟩
end Loader

namespace Mma
variable {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat} {t u : TState} {e : Event}
/-- The MMAs' CTA pair: the two CTAs of the issuing thread's cluster. -/
theorem make_operands (hpre : Pre P L mem0) (hg : g < L.threads) (da db : TcShared.Descriptor) :
    TcMma.makeOperands L (g / L.block) InputRing.mmaDescriptor da db =
      some ⟨InputRing.mmaDescriptor, da, db, g / L.block / 2 * 2, g / L.block / 2 * 2 + 1, none,
        {}⟩ := by
  have hc : g / L.block < L.grid := cta_lt hpre hg
  simp [TcMma.makeOperands, Launch.ctaGroup, Launch.ctaGroupRanks, InputRing.mmaDescriptor,
    CtaGroup.size, rankOfCta_eq hpre, List.range_succ, peerCta_eq hpre hc]

/-- The A descriptor of slot `s`, K step `j`, of MMA warp `8 + w % 2`, as the code builds it. -/
theorem aDesc_units (L : Launch) (hsb : L.sharedBase % 1024 = 0) (w s j : Nat) :
    aDesc L w + 2048 * s + 2 * j =
      descC + (L.sharedBase + InputRing.stageOff s (w % 2)) / 16 + 2 * j := by
  unfold aDesc InputRing.stageOff
  have := Nat.mod_lt w (show 0 < 2 by decide)
  split_ifs <;> omega

/-- The B descriptor of slot `s`, K step `j`, as the code builds it. -/
theorem bDesc_units (L : Launch) (hsb : L.sharedBase % 1024 = 0) (s j : Nat) :
    descC + bBase L + 1024 * s + 2 * j =
      descC + (L.sharedBase + InputRing.stageOff s 2) / 16 + 2 * j := by
  unfold bBase InputRing.stageOff
  simp only [↓reduceIte]
  omega

private theorem mmaSite_code : ∀ s j : Fin 4, kernel.code[Ref.refPcs.mmaPc (.mma s j)]? =
    some (Instr.mk none (.tcMma (.dense .two false .f16 rTmemD (.smem (.reg (mmaA s j)))
      (.reg (mmaB s j)) (.reg rIdesc) (List.replicate 8 (.reg rMask0)) (.reg (mmaEn s j)))))
  | 0, 0 => Cert.Shard3.code_mma_0
  | 0, 1 => Cert.Shard3.code_mma_1
  | 0, 2 => Cert.Shard3.code_mma_2
  | 0, 3 => Cert.Shard3.code_mma_3
  | 1, 0 => Cert.Shard3.code_mma_4
  | 1, 1 => Cert.Shard3.code_mma_5
  | 1, 2 => Cert.Shard3.code_mma_6
  | 1, 3 => Cert.Shard3.code_mma_7
  | 2, 0 => Cert.Shard3.code_mma_8
  | 2, 1 => Cert.Shard3.code_mma_9
  | 2, 2 => Cert.Shard3.code_mma_10
  | 2, 3 => Cert.Shard3.code_mma_11
  | 3, 0 => Cert.Shard3.code_mma_12
  | 3, 1 => Cert.Shard3.code_mma_13
  | 3, 2 => Cert.Shard3.code_mma_14
  | 3, 3 => Cert.Shard3.code_mma_15

/-- **The MMA thread's MMAs.** The MMA at slot `s`, K step `j`, is the MMA of slot `s`'s A tile
of the thread's warp and B tile, K step `j`, over the cluster's CTA pair (`InputRing.mmaSpec`). -/
theorem mma_event (hpre : Pre P L mem0) (hg : g < L.threads) {d : D} {ins : Instr}
    {o : Option TState} (s j : Fin 4) (hs : d.site = .mma s j) (h : AtD L g d t)
    (hc : kernel.code[Ref.refPcs.mmaPc d.site]? = some ins)
    (hf : Fires (Ref.refPcs.mmaPc d.site) (eventTmpl Prod L g t ins.op) e o) :
    e = ⟨Ref.refPcs.mmaPc d.site, .tc (.mma (256 * (d.w % 2))
      (InputRing.mmaSpec L (g / L.block) d.w s.val j.val) (accumulates d.q s.val j.val)
      (List.replicate 8 0))⟩ := by
  obtain ⟨site, w, q, fp, ap, cp, resp, x⟩ := d; simp only at hs; subst hs
  have hbase := hpre.sharedRange; unfold sharedBytes at hbase; have hal := hpre.sharedAlignment
  obtain ⟨-, -, -, -, hli, _, _, _, hI, hZ, hA, hB, hP, _, _⟩ := h
  have hd := hli.2.2.2.1
  have hw2 : w % 2 < 2 := Nat.mod_lt _ (by decide)
  have hA' : t.regs (mmaA s j) = some (PTX.V5.Core.b64 (descC +
      (L.sharedBase + InputRing.stageOff s.val (w % 2)) / 16 + 2 * j.val)) := by
    rw [hA, aDesc_units L hal]
  have hB' : t.regs (mmaB s j) = some (PTX.V5.Core.b64 (descC +
      (L.sharedBase + InputRing.stageOff s.val 2) / 16 + 2 * j.val)) := by
    rw [hB, bDesc_units L hal]
  have hsa : (L.sharedBase + InputRing.stageOff s.val (w % 2)) / 16 + 2 * j.val < 32768 := by
    unfold InputRing.stageOff; have := s.isLt; have := j.isLt; split_ifs <;> omega
  have hsb : (L.sharedBase + InputRing.stageOff s.val 2) / 16 + 2 * j.val < 32768 := by
    unfold InputRing.stageOff; have := s.isLt; have := j.isLt; split_ifs <;> omega
  have hda : 16 * ((L.sharedBase + InputRing.stageOff s.val (w % 2)) / 16) =
      L.sharedBase + InputRing.stageOff s.val (w % 2) := by
    unfold InputRing.stageOff; split_ifs <;> omega
  have hdb : 16 * ((L.sharedBase + InputRing.stageOff s.val 2) / 16) =
      L.sharedBase + InputRing.stageOff s.val 2 := by
    unfold InputRing.stageOff; split_ifs <;> omega
  have hz : readBits L g t 32 (.reg rMask0) = .ok (BitVec.ofNat 64 0) :=
    readBits_b32 hZ (by decide)
  have hmask : (List.replicate 8 (.reg rMask0)).mapM (readBits L g t 32) =
      .ok (List.replicate 8 (BitVec.ofNat 64 0)) := by
    simp [List.replicate, List.mapM_cons, hz]; rfl
  obtain ⟨he, -⟩ := site_tc_mma hc (mmaSite_code s j) hg hd (by omega)
    hA' (by unfold descC; omega) hB' (by unfold descC; omega) hI (by decide)
    hmask rfl hP (production_descriptor hsa rfl) (production_descriptor hsb rfl) rfl
    (make_operands hpre hg _ _) hf
  simpa [InputRing.mmaSpec, hda, hdb] using he
end Mma
end
end PTX.Kernels.Fp16Gemm8192.Proof

/-! ## InputIssues -/
namespace PTX.Kernels.Fp16Gemm8192.Proof
open PTX PTX.Proof PTX.V5 PTX.V5.Core PTX.V5.Domain
noncomputable section
set_option maxRecDepth 100000
variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}
/-- An event that the trace continues after is not undefined behaviour, so a trace's events
before a given event are not. -/
theorem run_noUb_take {K : Kernel} {A : List Assumption} {g : Nat} :
    ∀ {t : TState} {l : List Event} {o : Option TState}, Run K A L g t l o →
      ∀ k, k < l.length → LoaderTasks.NoUb (l.take k)
  | _, _, _, .nil _, k, hk => by simp at hk
  | _, _, _, .step (e := e) (rest := rest) _ hst hr, k, hk => by
    cases k with
    | zero => intro x hx; simp at hx
    | succ k =>
      intro x hx f hf
      rw [List.take_succ_cons] at hx
      rcases List.mem_cons.mp hx with rfl | hx
      · obtain ⟨m, -, hfire⟩ := hst
        obtain ⟨pc, kd⟩ := x
        simp only at hf
        subst hf
        exact fires_some_not_ub hfire pc f rfl
      · exact run_noUb_take hr k (by simp at hk; omega) x hx f hf
  | _, _, _, .last _ _, k, hk => by
    have : k = 0 := by simp at hk; omega
    subst this
    intro x hx
    simp at hx

/-- **The loader's copies.** A tensor issue of a followed thread is the loader's load at block
`b`, part `j`: the copy of the A or B map's box into tile `j` of slot `b % 4` of the loader's
CTA, completing on the slot's full barrier, after three issues there per earlier successful poll
of the slot's empty barrier, less the batch's loads still to issue. -/
theorem tensor_issue_fact (hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X)
    {g k : Nat} {e : Event} {d : ThreadD} {a : Nat} {sp : TensorCopy.Spec} (hg : g < L.threads)
    (he : X.get (g, k) = some e) (hσ : PTX.V5.Frame.stateAt (code L) X g k = some (some d))
    (hk : e.kind = .tensorIssue a sp) :
    ∃ (l : Loader.D) (b : Fin 8) (j : Fin 3), d = .inr (.loader l) ∧ l.site = .load b j ∧
      sp.mbar = InputRing.fullLoc L (g / L.block / 2) (InputRing.slotOf b) ∧
      (∃ base cls origin, sp = stageCopy (Fp16Gemm8192.mapA base cls) origin (g / L.block)
        (L.sharedBase + InputRing.stageOff (InputRing.slotOf b).val j.val) sp.mbar true .two ∧
        L.tensorMaps a = some ⟨1, Fp16Gemm8192.mapA base cls⟩ ∧
        (L.paramObjects "gemm_kernel_param_0" = some (mapParam "gemm_kernel_param_0", a) ∨
          L.paramObjects "gemm_kernel_param_1" = some (mapParam "gemm_kernel_param_1", a))) ∧
      TensorCopy.RoutingOk L (g / L.block) sp ∧
      ((X.tr g).take k).countP (issuesTo (Loader.fullOf L g (InputRing.slotOf b))) + 3 =
        3 * okPolls (Loader.emptyOf L g (InputRing.slotOf b)) ((X.tr g).take k) + j.val := by
  have htr := PTX.V5.Frame.trace (fun _ => sound hpre) hX hg
  obtain ⟨t, ins, o, hat, -, hc, hfire⟩ :=
    PTX.V5.Frame.fired_site (fun _ => sound hpre) hX he hσ (.inl rfl)
  have hop : tensorOp ins.op = true := by
    cases h : tensorOp ins.op
    · exact absurd hk (notTensor_of_tensorOp h hfire a sp)
    · rfl
  obtain ⟨l, b, j, rfl, hs⟩ := load_state (OpPcsFast.mem kernel_load_pcs hc hop)
  cases o with
  | none => exact absurd hk (fires_none_notTensor hfire a sp)
  | some u =>
    obtain ⟨a', sp', he', hm, base, cls, origin, hsp, hmap, hpar, hroute⟩ :=
      Loader.load_stage hpre hg b j hs hat hc hfire
    rw [he'] at hk
    simp only [Kind.tensorIssue.injEq] at hk
    obtain ⟨rfl, rfl⟩ := hk
    refine ⟨l, b, j, rfl, hs, hm, ⟨base, cls, origin, hsp, hmap, hpar⟩, hroute, ?_⟩
    have c : LoaderTasks.Counts L g l ((X.tr g).take k) :=
      LoaderTasks.run hpre hg htr k (.inr (.loader l)) hσ
    obtain ⟨o', hrun⟩ := hX.thr g hg
    have hklt : k < (X.tr g).length := (List.getElem?_eq_some_iff.mp he).1
    obtain ⟨c1, -⟩ := c.exact (by simp [hs, Loader.Site.done])
      (run_noUb_take hrun k hklt)
    have h1 := c1 (InputRing.slotOf b)
    simp only [Loader.remaining, Loader.drained, hs, ↓reduceIte] at h1
    have := j.isLt
    omega

/-- **The MMA thread's MMAs.** An MMA of a followed thread is the MMA thread's MMA at slot `s`,
K step `j`, of its warp's A tile and the B tile of slot `s`, after one more successful poll of
the slot's full barrier than its commits to the slot's empty barrier. -/
theorem mma_issue_fact (hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X)
    {g k : Nat} {e : Event} {d : ThreadD} {dst : Nat} {sp : TcMma.OperandSpec} {acc : Bool}
    {mask : List Nat} (hg : g < L.threads) (he : X.get (g, k) = some e)
    (hσ : PTX.V5.Frame.stateAt (code L) X g k = some (some d))
    (hk : e.kind = .tc (.mma dst sp acc mask)) :
    ∃ (m : Mma.D) (s j : Fin 4), d = .inr (.mma m) ∧ m.site = .mma s j ∧ g / L.block % 2 = 0 ∧
      sp = InputRing.mmaSpec L (g / L.block) (g % L.block / 32) s.val j.val ∧
      ((X.tr g).take k).countP (commitsTo (emptyAt L g s)) + 1 =
        okPolls (Mma.fullOf L g s) ((X.tr g).take k) := by
  have htr := PTX.V5.Frame.trace (fun _ => sound hpre) hX hg
  obtain ⟨t, ins, o, hat, hinv, hc, hfire⟩ :=
    PTX.V5.Frame.fired_site (fun _ => sound hpre) hX he hσ (.inl rfl)
  obtain ⟨m, s, j, rfl, hs⟩ := mma_state (OpPcsFast.mem kernel_mma_pcs hc (fires_tcMma_op hfire hk))
  have hlead : g / L.block % 2 = 0 := by
    rcases hinv.2.2 with h | h | h | h <;> first | exact h | (rw [hs] at h; cases h)
  have he' := Mma.mma_event hpre hg s j hs hat hc hfire
  rw [he'] at hk
  simp only [Kind.tc.injEq, TcKind.mma.injEq] at hk
  obtain ⟨-, rfl, -, -⟩ := hk
  have hw := role_warp hpre hX hg k (List.getElem?_eq_some_iff.mp he).1.le _ hσ
  simp only [roleWarp] at hw
  refine ⟨m, s, j, rfl, hs, hlead, by rw [hw.1], ?_⟩
  have hC : Mma.Counts L g m ((X.tr g).take k) := threadCounts_run hpre hg htr k _ hσ
  have h := hC.commit s
  simp only [Mma.pendingCommit, hs, decide_true, ↓reduceIte] at h
  exact h

/-- The state before a commit to slot `s` is the slot's last MMA. -/
theorem Mma.next_commit_pred {m m' : Mma.D} {e : Event} (hn : Mma.next L g m e = some (some m'))
    {s : Fin 4} (h : m'.site = .commit s) : m.site = .mma s 3 := by
  obtain ⟨site, w, q, fp, ap, cp, r, x⟩ := m
  cases site
  all_goals simp only [Mma.next] at hn
  all_goals (repeat' split at hn)
  all_goals (try simp only [Option.some.injEq, reduceCtorEq, Option.map_eq_some_iff] at hn)
  all_goals (try obtain ⟨_, -, rfl⟩ := hn)
  all_goals (try (unfold Mma.endOfTrip at h; split_ifs at h))
  all_goals (try simp_all)
  all_goals (try (apply Fin.ext; omega))

/-- The state before the MMA of K step `j + 1` of a slot is its MMA of K step `j`. -/
theorem Mma.next_mma_pred {m m' : Mma.D} {e : Event} (hn : Mma.next L g m e = some (some m'))
    {s : Fin 4} (j : Fin 3) (h : m'.site = .mma s ⟨j.val + 1, by omega⟩) :
    m.site = .mma s ⟨j.val, by omega⟩ := by
  obtain ⟨site, w, q, fp, ap, cp, r, x⟩ := m
  cases site
  all_goals simp only [Mma.next] at hn
  all_goals (repeat' split at hn)
  all_goals (try simp only [Option.some.injEq, reduceCtorEq, Option.map_eq_some_iff] at hn)
  all_goals (try obtain ⟨_, -, rfl⟩ := hn)
  all_goals (try (unfold Mma.endOfTrip at h; split_ifs at h))
  all_goals (try simp_all)
  all_goals (try exact Fin.ext h.2)

/-- An MMA state with an MMA or commit site after an event: the state before it is an MMA state
whose step is that event. -/
theorem stateAt_mma_pred {g k : Nat} {e : Event} (he : (X.tr g)[k]? = some e) {m' : Mma.D}
    (hσ : PTX.V5.Frame.stateAt (code L) X g (k + 1) = some (some (.inr (.mma m'))))
    (hs : m'.site ≠ .elect ∧ m'.site ≠ .exitArrive) :
    ∃ m, PTX.V5.Frame.stateAt (code L) X g k = some (some (.inr (.mma m))) ∧ Mma.next L g m e =
      some (some m') := by
  rw [PTX.V5.Frame.stateAt_succ he] at hσ
  cases h : PTX.V5.Frame.stateAt (code L) X g k with
  | none => rw [h] at hσ; cases hσ
  | some σ =>
    rw [h] at hσ
    simp only [Option.bind_some] at hσ
    cases σ with
    | none => cases hσ
    | some d =>
      change (code L g).next d e = _ at hσ
      rcases d with p | (l | m | sd | cs)
      · rcases Prologue.next_mma hσ with h' | h'
        · exact absurd h' hs.1
        · exact absurd h' hs.2
      · obtain ⟨l', -, hd⟩ := next_of_loader hσ; cases hd
      · obtain ⟨m'', hn, hd⟩ := next_of_mma hσ
        simp only [Sum.inr.injEq, Prologue.Role.mma.injEq] at hd
        subst hd
        exact ⟨m, rfl, hn⟩
      · obtain ⟨s', -, hd⟩ := next_of_sched hσ; cases hd
      · obtain ⟨c', -, hd⟩ := next_of_cons hσ; cases hd

/-- The event a state at an MMA site fires is that MMA. -/
theorem mma_site_event (hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X) {g k : Nat}
    {e : Event} {m : Mma.D} {s t : Fin 4} (hg : g < L.threads) (he : X.get (g, k) = some e)
    (hσ : PTX.V5.Frame.stateAt (code L) X g k = some (some (.inr (.mma m))))
    (hs : m.site = .mma s t) :
    ∃ pc dst acc mask, e = ⟨pc, .tc (.mma dst
      (InputRing.mmaSpec L (g / L.block) (g % L.block / 32) s.val t.val) acc mask)⟩ := by
  obtain ⟨tt, ins, o, hat, -, hc, hfire⟩ :=
    PTX.V5.Frame.fired_site (fun _ => sound hpre) hX he hσ (.inl rfl)
  obtain rfl := Mma.mma_event hpre hg s t hs hat hc hfire
  have hw := role_warp hpre hX hg k (List.getElem?_eq_some_iff.mp he).1.le _ hσ
  simp only [roleWarp] at hw
  exact ⟨_, _, _, _, by rw [hw.1]⟩

/-- One step back from an MMA state at a slot's MMA of K step `t + 1`, or at its commit (`t = 3`):
the state before is at the slot's MMA of K step `t`. -/
theorem mma_back {g k : Nat} {m' : Mma.D} {s t : Fin 4} (hk : k < (X.tr g).length)
    (hσ : PTX.V5.Frame.stateAt (code L) X g (k + 1) = some (some (.inr (.mma m'))))
    (hs : (t.val = 3 ∧ m'.site = .commit s) ∨ ∃ h : t.val < 3, m'.site =
    .mma s ⟨t.val + 1, by omega⟩) :
    ∃ m, PTX.V5.Frame.stateAt (code L) X g k = some (some (.inr (.mma m))) ∧ m.site = .mma s t := by
  have he : (X.tr g)[k]? = some (X.tr g)[k] := List.getElem?_eq_getElem hk
  have hs' : m'.site ≠ .elect ∧ m'.site ≠ .exitArrive := by
    rcases hs with ⟨_, hh⟩ | ⟨_, hh⟩ <;> rw [hh] <;> simp
  obtain ⟨m, hm, hn⟩ := stateAt_mma_pred he hσ hs'
  refine ⟨m, hm, ?_⟩
  rcases hs with ⟨ht, hh⟩ | ⟨ht, hh⟩
  · rw [Mma.next_commit_pred hn hh]; congr; exact Fin.ext (by simp [ht])
  · exact Mma.next_mma_pred hn ⟨t.val, ht⟩ hh

/-- A state at an MMA or commit site is not the first: the thread starts in its prologue. -/
theorem mma_state_pos {g k : Nat} {m : Mma.D} (hσ : PTX.V5.Frame.stateAt (code L) X g k =
    some (some (.inr (.mma m)))) :
    0 < k := by
  rcases Nat.eq_zero_or_pos k with rfl | h
  · rw [stateAt_zero] at hσ; cases hσ
  · exact h

/-- **The MMAs of a commit.** A commit of the MMA thread to slot `s`'s empty barrier follows the
slot's four MMAs, right before it: the MMA of K step `t` is `4 - t` events before the commit,
with the same commits to the slot before it. -/
theorem mma_batch_fact (hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X)
    {g jc : Nat} {e : Event} {m : Mma.D} {sp : TcCommit.Spec} {s : Fin 4} (hg : g < L.threads)
    (he : X.get (g, jc) = some e)
    (hσ : PTX.V5.Frame.stateAt (code L) X g jc = some (some (.inr (.mma m))))
    (hk : e.kind = .tc (.commit sp)) (hm : sp.mbar = emptyAt L g s) :
    4 ≤ jc ∧ ∀ t : Fin 4, ∃ pc dst acc mask, X.get (g, jc - 4 + t.val) =
        some ⟨pc, .tc (.mma dst (InputRing.mmaSpec L (g / L.block) (g % L.block / 32) s.val t.val)
          acc mask)⟩ ∧
      ((X.tr g).take (jc - 4 + t.val)).countP (commitsTo (emptyAt L g s)) =
        ((X.tr g).take jc).countP (commitsTo (emptyAt L g s)) ∧
      ((X.tr g).take (jc - 4 + t.val)).countP (commitsTo (emptyAt L g s)) + 1 =
        okPolls (Mma.fullOf L g s) ((X.tr g).take (jc - 4 + t.val)) := by
  have htr := PTX.V5.Frame.trace (fun _ => sound hpre) hX hg
  obtain ⟨tt, ins, o, hat, -, hc, hfire⟩ :=
    PTX.V5.Frame.fired_site (fun _ => sound hpre) hX he hσ (.inl rfl)
  have hsite : m.site = .commit s := by
    have h := commitsTo_iff_site hpre hg hat hc hfire s
    have hct : commitsTo (emptyAt L g s) e = true := by
      obtain ⟨pc, kd⟩ := e
      simp only at hk
      subst hk
      simp [commitsTo, hm]
    rw [hct] at h
    exact of_decide_eq_true h.symm
  have hlen : jc < (X.tr g).length := (List.getElem?_eq_some_iff.mp he).1
  -- Four steps back.
  obtain ⟨k3, rfl⟩ : ∃ k3, jc = k3 + 1 := ⟨jc - 1, by have := mma_state_pos hσ; omega⟩
  obtain ⟨m3, h3, hs3⟩ := mma_back (t := 3) (by omega) hσ (.inl ⟨rfl, hsite⟩)
  obtain ⟨k2, rfl⟩ : ∃ k2, k3 = k2 + 1 := ⟨k3 - 1, by have := mma_state_pos h3; omega⟩
  obtain ⟨m2, h2, hs2⟩ := mma_back (t := 2) (by omega) h3 (.inr ⟨by decide, hs3⟩)
  obtain ⟨k1, rfl⟩ : ∃ k1, k2 = k1 + 1 := ⟨k2 - 1, by have := mma_state_pos h2; omega⟩
  obtain ⟨m1, h1, hs1⟩ := mma_back (t := 1) (by omega) h2 (.inr ⟨by decide, hs2⟩)
  obtain ⟨k0, rfl⟩ : ∃ k0, k1 = k0 + 1 := ⟨k1 - 1, by have := mma_state_pos h1; omega⟩
  obtain ⟨m0, h0, hs0⟩ := mma_back (t := 0) (by omega) h1 (.inr ⟨by decide, hs1⟩)
  have hev : ∀ (i : Nat) (mi : Mma.D) (t : Fin 4), i < (X.tr g).length →
      PTX.V5.Frame.stateAt (code L) X g i = some (some (.inr (.mma mi))) → mi.site = .mma s t →
      ∃ pc dst acc mask, X.get (g, i) = some ⟨pc, .tc (.mma dst
        (InputRing.mmaSpec L (g / L.block) (g % L.block / 32) s.val t.val) acc mask)⟩ := by
    intro i mi t hi hσi hsi
    have hei : X.get (g, i) = some (X.tr g)[i] := List.getElem?_eq_getElem hi
    obtain ⟨pc, dst, acc, mask, hk'⟩ := mma_site_event hpre hX hg hei hσi hsi
    exact ⟨pc, dst, acc, mask, by rw [hei, hk']⟩
  obtain ⟨p0, d0, a0, q0, e0⟩ := hev k0 m0 0 (by omega) h0 hs0
  obtain ⟨p1, d1, a1, q1, e1⟩ := hev (k0 + 1) m1 1 (by omega) h1 hs1
  obtain ⟨p2, d2, a2, q2, e2⟩ := hev (k0 + 2) m2 2 (by omega) h2 hs2
  obtain ⟨p3, d3, a3, q3, e3⟩ := hev (k0 + 3) m3 3 (by omega) h3 hs3
  have hstep : ∀ i pc dst spec acc mask, X.get (g, i) = some ⟨pc, .tc (.mma dst spec acc mask)⟩ →
      ((X.tr g).take (i + 1)).countP (commitsTo (emptyAt L g s)) =
        ((X.tr g).take i).countP (commitsTo (emptyAt L g s)) := by
    intro i pc dst spec acc mask hi
    rw [List.take_add_one, show (X.tr g)[i]? = _ from hi]
    simp [commitsTo]
  have hpol : ∀ (i : Nat) (mi : Mma.D) (t : Fin 4),
      PTX.V5.Frame.stateAt (code L) X g i = some (some (.inr (.mma mi))) → mi.site = .mma s t →
      ((X.tr g).take i).countP (commitsTo (emptyAt L g s)) + 1 =
        okPolls (Mma.fullOf L g s) ((X.tr g).take i) := by
    intro i mi t hσi hsi
    have hC : Mma.Counts L g mi ((X.tr g).take i) := threadCounts_run hpre hg htr i _ hσi
    have h := hC.commit s
    simp only [Mma.pendingCommit, hsi, decide_true, ↓reduceIte] at h
    exact h
  have o0 := hpol _ _ _ h0 hs0
  have o1 := hpol _ _ _ h1 hs1
  have o2 := hpol _ _ _ h2 hs2
  have o3 := hpol _ _ _ h3 hs3
  have c0 := hstep _ _ _ _ _ _ e0
  have c1 := hstep _ _ _ _ _ _ e1
  have c2 := hstep _ _ _ _ _ _ e2
  have c3 := hstep _ _ _ _ _ _ e3
  have c0' : ((X.tr g).take (k0 + 1)).countP (commitsTo (emptyAt L g s)) =
      ((X.tr g).take k0).countP (commitsTo (emptyAt L g s)) := c0
  have c1' : ((X.tr g).take (k0 + 2)).countP (commitsTo (emptyAt L g s)) =
      ((X.tr g).take (k0 + 1)).countP (commitsTo (emptyAt L g s)) := c1
  have c2' : ((X.tr g).take (k0 + 3)).countP (commitsTo (emptyAt L g s)) =
      ((X.tr g).take (k0 + 2)).countP (commitsTo (emptyAt L g s)) := c2
  have c3' : ((X.tr g).take (k0 + 4)).countP (commitsTo (emptyAt L g s)) =
      ((X.tr g).take (k0 + 3)).countP (commitsTo (emptyAt L g s)) := c3
  refine ⟨by omega, fun ⟨t, ht⟩ => ?_⟩
  have hidx : k0 + 1 + 1 + 1 + 1 - 4 + t = k0 + t := by omega
  simp only [hidx]
  rw [show k0 + 1 + 1 + 1 + 1 = k0 + 4 by omega]
  interval_cases t
  · exact ⟨p0, d0, a0, q0, e0, by simp only [Nat.add_zero]; omega, o0⟩
  · exact ⟨p1, d1, a1, q1, e1, by omega, o1⟩
  · exact ⟨p2, d2, a2, q2, e2, by omega, o2⟩
  · exact ⟨p3, d3, a3, q3, e3, by omega, o3⟩
end
end PTX.Kernels.Fp16Gemm8192.Proof

/-! ## LoaderOrigin -/
namespace PTX.Kernels.Fp16Gemm8192.Proof
open PTX PTX.Proof PTX.V5 PTX.V5.Core PTX.V5.Domain
noncomputable section
namespace Loader
variable {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat}
private theorem code_load_coords : ∀ (b : Fin 8) (j : Fin 3),
    (kernel.code[Ref.refPcs.loaderPc (.load b j)]?).any (fun ins =>
      match ins.op with
      | .cpTensor true true _ 0 (.reg map) [.reg c0, .reg c1] _ 0 none .tile =>
        decide (map = if j.val < 2 then rMapA else rMapB) &&
        decide (c0 = rLoadK b) && decide (c1 = rLoadRow b j)
      | _ => false) = true := by
  decide +kernel

private theorem code_load_shape {b : Fin 8} {j : Fin 3} {ins : Instr}
    (hc : kernel.code[Ref.refPcs.loaderPc (.load b j)]? = some ins) :
    ∃ dst mb, ins.op = .cpTensor true true dst 0
      (.reg (if j.val < 2 then rMapA else rMapB))
      [.reg (rLoadK b), .reg (rLoadRow b j)] mb 0 none .tile := by
  have h := code_load_coords b j
  rw [hc, Option.any_some] at h
  split at h
  · rename_i dst map c0 c1 mb hmatch
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
    exact ⟨dst, mb, hmatch⟩
  · cases h

/-- **The origin of a load's box.** -/
theorem load_origin {d : D} {t u : TState} {ins : Instr} {e : Event}
    {b : Fin 8} {j : Fin 3} (hs : d.site = .load b j) (h : AtD L g d t)
    (hi : Inv d) (hc : kernel.code[d.site.pc]? = some ins)
    (hf : Fires d.site.pc (eventTmpl Prod L g t ins.op) e (some u)) :
    ∀ a sp, e.kind = .tensorIssue a sp → ∀ i : Fin (sp.outer + 1),
      sp.origin i = if i.val = 0 then ((64 * (d.q + b.val) : Nat) : Int)
        else if i.val = 1 then ((loadRow d.m d.n (g / L.block % 2) j.val : Nat) : Int) else 0 := by
  have hm := hi.m
  have hn := hi.n
  have hq := hi.q
  have hr : g / L.block % 2 < 2 := Nat.mod_lt _ (by decide)
  obtain ⟨site, m, n, q, cp, r, x⟩ := d
  simp only at hs h hc hf hm hn hq ⊢
  subst hs
  obtain ⟨dst, mb, hop⟩ := code_load_shape hc
  rw [hop] at hf
  have hk : t.regs (rLoadK b) = some (PTX.V5.Core.b32 (64 * (q + b.val))) := h.2.2.2.2.2.2.2.2.1
  have hrow : t.regs (rLoadRow b j) =
      some (PTX.V5.Core.b32 (loadRow m n (g / L.block % 2) j.val)) :=
    h.2.2.2.2.2.2.2.2.2.2.2.2
  have hb := b.isLt
  have hj := j.isLt
  exact fires_cpTensor_origin2 hf hk hrow (by omega)
    (by simp only [loadRow, outputRow]; split_ifs <;> omega)

/-- A tensor map held as a kernel parameter's pointer is the parameter's map. -/
theorem map_param (hpre : Pre P L mem0) {t : TState} {r : Nat} {name : String} {a : Nat}
    (hr0 : t.regs r = some (.ptr 64 true (.param name) 0))
    (hn : name = "gemm_kernel_param_0" ∨ name = "gemm_kernel_param_1")
    (hma : tensorMapAddress L g t (.reg r) = .ok a) :
    L.paramObjects name = some (mapParam name, a) := by
  obtain ⟨M, hpar, h1, h2⟩ : ∃ M, L.paramObjects name = some (mapParam name, M) ∧ M % 128 = 0 ∧
      M + 128 ≤ 2 ^ 64 := by
    rcases hn with rfl | rfl
    · exact ⟨_, hpre.paramA, hpre.mapAlignment.1, hpre.mapRange.1⟩
    · exact ⟨_, hpre.paramB, hpre.mapAlignment.2.1, hpre.mapRange.2.1⟩
  obtain rfl : a = M := by
    simp only [tensorMapAddress, readValue, readReg, hr0, hpar, mapParam, ParamObjectDecl.bytes,
      bind, Except.bind, pure, Except.pure, le_refl, Nat.ofNat_pos, h1,
      show M + 128 ≤ 2 ^ 64 from h2, and_self, ↓reduceIte, Except.ok.injEq] at hma
    exact hma.symm
  exact hpar

/-- **The map a load reads**: the A parameter's for an A part, the B parameter's for the B part. -/
theorem load_param (hpre : Pre P L mem0) {d : D} {t u : TState} {ins : Instr} {e : Event}
    {b : Fin 8} {j : Fin 3} (hs : d.site = .load b j) (h : AtD L g d t)
    (hc : kernel.code[d.site.pc]? = some ins)
    (hf : Fires d.site.pc (eventTmpl Prod L g t ins.op) e (some u)) :
    ∀ a sp, e.kind = .tensorIssue a sp →
      L.paramObjects (if j.val < 2 then "gemm_kernel_param_0" else "gemm_kernel_param_1") =
        some (mapParam (if j.val < 2 then "gemm_kernel_param_0" else "gemm_kernel_param_1"), a) :=
          by
  obtain ⟨site, m, n, q, cp, r, x⟩ := d
  simp only at hs h hc hf ⊢
  subst hs
  intro a sp hk
  obtain ⟨dst, mb, hop⟩ := code_load_shape hc
  rw [hop] at hf
  obtain ⟨a', s', he', hma, -⟩ := fires_cpTensor_box hf
  rw [he'] at hk
  simp only [Kind.tensorIssue.injEq] at hk
  obtain ⟨rfl, rfl⟩ := hk
  have hmap : t.regs (if j.val < 2 then rMapA else rMapB) =
      some (.ptr 64 true (.param (if j.val < 2 then "gemm_kernel_param_0" else
        "gemm_kernel_param_1")) 0) := by
    have hj := j.isLt
    split_ifs with hj2
    · exact h.2.2.2.2.2.2.1
    · exact h.2.2.2.2.2.2.2.1 (.inr (by omega))
  exact map_param hpre hmap (by split_ifs <;> simp) hma
end Loader

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution} {g : Nat}
/-- **A load's block and box.** A loader's tensor issue at block `b`, part `j`, of the trip at `q`
is its load of block `q + b` of the task numbered by its successful response polls, on that task's
tile `(m, n)`; it is the slot's share of the blocks so far; its box is at column `64 (q + b)` and
row `loadRow m n r j`. -/
theorem loader_block_fact (hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X)
    (hg : g < L.threads) {k pc a : Nat} {sp : TensorCopy.Spec} {l : Loader.D} {b : Fin 8}
    {j : Fin 3} (he : X.get (g, k) = some ⟨pc, .tensorIssue a sp⟩)
    (hσ : PTX.V5.Frame.stateAt (code L) X g k = some (some (.inr (.loader l))))
    (hs : l.site = .load b j) :
    loaderCount L g ((X.tr g).take k) =
      128 * okPolls (Bar.loc L (g / L.block) ⟨.clc, 0, true⟩) ((X.tr g).take k) + l.q + b.val + 1 ∧
    l.q % 8 = 0 ∧ l.q < 128 ∧
    okPolls (InputRing.emptyLoc L (g / L.block) (InputRing.slotOf b)) ((X.tr g).take k) =
      (loaderCount L g ((X.tr g).take k) + 3 - (InputRing.slotOf b).val) / 4 ∧
    Consumer.TileAt L g ((X.tr g).take k)
      (okPolls (Bar.loc L (g / L.block) ⟨.clc, 0, true⟩) ((X.tr g).take k)) l.m l.n ∧
    l.m < 16 ∧ l.n < 32 ∧
    (∀ i : Fin (sp.outer + 1), sp.origin i = if i.val = 0 then ((64 * (l.q + b.val) : Nat) : Int)
      else if i.val = 1 then ((Loader.loadRow l.m l.n (g / L.block % 2) j.val : Nat) : Int)
      else 0) ∧
    L.paramObjects (if j.val < 2 then "gemm_kernel_param_0" else "gemm_kernel_param_1") =
      some (mapParam (if j.val < 2 then "gemm_kernel_param_0" else "gemm_kernel_param_1"), a) := by
  have htr := PTX.V5.Frame.trace (fun _ => sound hpre) hX hg
  obtain ⟨hC, hT, -⟩ : LoaderTasks.AlongT L g (.inr (.loader l)) ((X.tr g).take k) :=
    LoaderTasks.runT hpre hg htr k _ hσ
  obtain ⟨t, ins, o, hat, hinv, hc, hfire⟩ :=
    PTX.V5.Frame.fired_site (fun _ => sound hpre) hX he hσ (.inl rfl)
  have hi : Loader.Inv l := hinv.1
  have hcond : LoaderCond l (lcount L g ((X.tr g).take k)) := hC.cond
  have hresp : LoaderTasks.CountOK l (lcount L g ((X.tr g).take k))
      (okPolls (clcResp L g) ((X.tr g).take k)) := hC.resp
  simp only [LoaderCond, LoaderTasks.CountOK, hs] at hcond hresp
  have hrank := hC.rank (InputRing.slotOf b)
  have hq8 := hi.q8
  have hq := hi.q
  have hb := b.isLt
  cases o with
  | none => exact absurd rfl (fires_none_notTensor hfire _ _)
  | some u =>
    have horig := Loader.load_origin hs hat hi hc hfire a sp rfl
    have hpar := Loader.load_param hpre hs hat hc hfire a sp rfl
    refine ⟨?_, hq8, hq, ?_, hT (by simp [Loader.Site.inTask, hs]), hi.m, hi.n, horig, hpar⟩
    · rw [loaderCount_eq]
      have h1 := hcond.2
      have h2 := hcond.1
      simp only [clcResp] at hresp
      omega
    · rw [loaderCount_eq]
      exact hrank
end
end PTX.Kernels.Fp16Gemm8192.Proof

/-! ## MmaPrev -/
namespace PTX.Kernels.Fp16Gemm8192.Proof
open PTX PTX.Proof PTX.V5 PTX.V5.Core PTX.V5.Domain
noncomputable section
variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution} {g : Nat}
/-- The state before a slot's full poll: the poll itself failed, the previous slot's commit, the
previous trip's last commit, or the accumulator poll. -/
theorem Mma.next_full_pred {m m' : Mma.D} {e : Event} (hn : Mma.next L g m e = some (some m'))
    {s : Fin 4} (h : m'.site = .full s) :
    (m.site = .full s ∧ m.q = m'.q) ∨
    (∃ s' : Fin 4, m.site = .commit s' ∧ ((s'.val + 1 = s.val ∧ m.q = m'.q) ∨
      (s'.val = 3 ∧ s.val = 0 ∧ m.q + 4 = m'.q))) ∨
    (m.site = .accWait ∧ s.val = 0 ∧ m.q = m'.q) := by
  obtain ⟨site, w, q, fp, ap, cp, r, x⟩ := m
  cases site
  all_goals simp only [Mma.next] at hn
  all_goals (repeat' split at hn)
  all_goals (try simp only [Option.some.injEq, reduceCtorEq, Option.map_eq_some_iff] at hn)
  all_goals (try obtain ⟨_, -, rfl⟩ := hn)
  all_goals (try (unfold Mma.endOfTrip at h; split_ifs at h))
  all_goals (try (unfold Mma.endOfTrip))
  all_goals (try split_ifs)
  all_goals (try simp_all)
  all_goals (try omega)
  all_goals (try (subst_vars; rfl))

/-- The state before a slot's first MMA is the slot's full poll. -/
theorem Mma.next_mma0_pred {m m' : Mma.D} {e : Event} (hn : Mma.next L g m e = some (some m'))
    {s : Fin 4} (h : m'.site = .mma s 0) : m.site = .full s ∧ m.q = m'.q := by
  obtain ⟨site, w, q, fp, ap, cp, r, x⟩ := m
  cases site
  all_goals simp only [Mma.next] at hn
  all_goals (repeat' split at hn)
  all_goals (try simp only [Option.some.injEq, reduceCtorEq, Option.map_eq_some_iff] at hn)
  all_goals (try obtain ⟨_, -, rfl⟩ := hn)
  all_goals (try (unfold Mma.endOfTrip at h; split_ifs at h))
  all_goals simp_all

/-- The state before an accumulator commit is the last trip's last commit. -/
theorem Mma.next_accCommit_pred {m m' : Mma.D} {e : Event} (hn : Mma.next L g m e = some (some m'))
    (h : m'.site = .accCommit) : m.site = .commit 3 := by
  obtain ⟨site, w, q, fp, ap, cp, r, x⟩ := m
  cases site
  all_goals simp only [Mma.next] at hn
  all_goals (repeat' split at hn)
  all_goals (try simp only [Option.some.injEq, reduceCtorEq, Option.map_eq_some_iff] at hn)
  all_goals (try obtain ⟨_, -, rfl⟩ := hn)
  all_goals (try (unfold Mma.endOfTrip at h; split_ifs at h))
  all_goals (try simp_all)
  all_goals (try (apply Fin.ext; omega))

/-- The MMA thread's commits to the input empty barriers step by its commit sites. -/
theorem mcount_step (hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X) (hg : g <
    L.threads)
    {i : Nat} {m : Mma.D} (hi : i < (X.tr g).length)
    (hσ : V5.Frame.stateAt (code L) X g i = some (some (.inr (.mma m)))) :
    mmaCount L g ((X.tr g).take (i + 1)) =
      mmaCount L g ((X.tr g).take i) + if ∃ s, m.site = .commit s then 1 else 0 := by
  have he : (X.tr g)[i]? = some (X.tr g)[i] := List.getElem?_eq_getElem hi
  have htr := V5.Frame.trace (fun _ => sound hpre) hX hg
  obtain ⟨tt, ins, o, hat, -, hc, hfire⟩ :=
    V5.Frame.fired_site (fun _ => sound hpre) hX he hσ (.inl rfl)
  have ht : (X.tr g).take (i + 1) = (X.tr g).take i ++ [(X.tr g)[i]] := by
    rw [List.take_add_one, he]; rfl
  rw [ht, mmaCount_eq, mmaCount_eq]
  have hcs := commitsTo_iff_site hpre hg hat hc hfire
  by_cases hs : ∃ s, m.site = .commit s
  · obtain ⟨s0, hs0⟩ := hs
    simp only [show ∃ s, m.site = .commit s from ⟨s0, hs0⟩, ↓reduceIte]
    refine mcount_snoc (r := s0) fun s => ?_
    rw [commits_snoc, hcs s, hs0]
    by_cases h : s0 = s
    · subst h; simp
    · simp [h]
  · simp only [hs, ↓reduceIte, Nat.add_zero]
    refine mcount_snoc_none fun s => ?_
    rw [hcs s]
    exact decide_eq_false fun h => hs ⟨s, h⟩

/-- The MMA thread's site against its commits at a state of its run (`Mma.Counts.cond`). -/
theorem mma_cond (hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X) (hg : g < L.threads)
    {i : Nat} {m : Mma.D} (hσ : V5.Frame.stateAt (code L) X g i = some (some (.inr (.mma m)))) :
    MmaCond m (mmaCount L g ((X.tr g).take i)) := by
  have htr := V5.Frame.trace (fun _ => sound hpre) hX hg
  have hC : Mma.Counts L g m ((X.tr g).take i) := threadCounts_run hpre hg htr i _ hσ
  rw [mmaCount_eq]
  exact hC.cond

/-- **The failed polls of a slot's full barrier back to the commit before them.** From a state at
slot `s`'s full poll, not the task's first block, the thread's latest commit is to the slot before
(`s - 1`, or slot 3 of the previous trip), one block before; between them the thread stays at the
full poll. -/
theorem full_back (hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X)
    (hg : g < L.threads) : ∀ i (m : Mma.D) (s : Fin 4), i ≤ (X.tr g).length →
    V5.Frame.stateAt (code L) X g i = some (some (.inr (.mma m))) → m.site = .full s → 0 < m.q +
      s.val →
    ∃ ic mc, ∃ s' : Fin 4, ic < i ∧
      V5.Frame.stateAt (code L) X g ic = some (some (.inr (.mma mc))) ∧
      mc.site = .commit s' ∧ mc.q + s'.val + 1 = m.q + s.val ∧
      mmaCount L g ((X.tr g).take i) = mmaCount L g ((X.tr g).take ic) + 1 ∧
      ∀ i', ic < i' → i' < i → ∃ m',
        V5.Frame.stateAt (code L) X g i' = some (some (.inr (.mma m'))) ∧
        m'.site = .full s := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
  intro m s hle hσ hs hpos
  obtain ⟨i1, rfl⟩ : ∃ i1, i = i1 + 1 := ⟨i - 1, by have := mma_state_pos hσ; omega⟩
  have hi1 : i1 < (X.tr g).length := by omega
  have he : (X.tr g)[i1]? = some (X.tr g)[i1] := List.getElem?_eq_getElem hi1
  obtain ⟨m0, hσ0, hn⟩ := stateAt_mma_pred he hσ (by rw [hs]; simp)
  have hM := mcount_step hpre hX hg hi1 hσ0
  rcases Mma.next_full_pred hn hs with ⟨h0s, h0q⟩ | ⟨s', h0s, hcase⟩ | ⟨h0s, hs0, -⟩
  · obtain ⟨ic, mc, s', hic, hσc, hcs, hq, hMc, hall⟩ :=
      ih i1 (by omega) m0 s hi1.le hσ0 h0s (by rw [h0q]; exact hpos)
    refine ⟨ic, mc, s', by omega, hσc, hcs, by rw [hq, h0q], ?_, fun i' h1 h2 => ?_⟩
    · rw [hM, hMc]
      simp [h0s]
    · rcases Nat.lt_or_ge i' i1 with h3 | h3
      · exact hall i' h1 h3
      · obtain rfl : i' = i1 := by omega
        exact ⟨m0, hσ0, h0s⟩
  · refine ⟨i1, m0, s', by omega, hσ0, h0s, ?_, ?_, fun i' h1 h2 => absurd h2 (by omega)⟩
    · rcases hcase with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
      · rw [h2]; omega
      · omega
    · rw [hM]
      simp only [show ∃ s, m0.site = .commit s from ⟨s', h0s⟩, ↓reduceIte]
  · exfalso
    have hc0 := mma_cond hpre hX hg hσ0
    have hc1 := mma_cond hpre hX hg hσ
    simp only [MmaCond, h0s] at hc0
    simp only [MmaCond, hs] at hc1
    rw [hM] at hc1
    simp only [h0s, reduceCtorEq, exists_false, ↓reduceIte, Nat.add_zero] at hc1
    omega

/-- **The MMA before an accumulating MMA**: the MMA one earlier in the same task, with no MMA of
the thread between. -/
theorem mma_prev_fact (hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X)
    (hg : g < L.threads) {k : Nat} {m : Mma.D} {s j : Fin 4} (hk : k < (X.tr g).length)
    (hσ : V5.Frame.stateAt (code L) X g k = some (some (.inr (.mma m)))) (hs : m.site = .mma s j)
    (hacc : Mma.accumulates m.q s.val j.val = true) :
    ∃ k' m', ∃ s' j' : Fin 4, k' < k ∧ V5.Frame.stateAt (code L) X g k' =
      some (some (.inr (.mma m'))) ∧
      m'.site = .mma s' j' ∧
      (∃ pc dst sp acc mask, X.get (g, k') = some ⟨pc, .tc (.mma dst sp acc mask)⟩) ∧
      (∀ i pc dst sp acc mask, k' < i → i < k →
        X.get (g, i) ≠ some ⟨pc, .tc (.mma dst sp acc mask)⟩) ∧
      4 * (mmaCount L g ((X.tr g).take k') % 128) + j'.val + 1 =
        4 * (mmaCount L g ((X.tr g).take k) % 128) + j.val ∧
      mmaCount L g ((X.tr g).take k') / 128 = mmaCount L g ((X.tr g).take k) / 128 := by
  -- an MMA event's state is at an MMA site
  have hmma : ∀ i pc dst sp acc mask (mi : Mma.D), X.get (g, i) =
    some ⟨pc, .tc (.mma dst sp acc mask)⟩ →
      V5.Frame.stateAt (code L) X g i = some (some (.inr (.mma mi))) → ∃ si ji : Fin 4, mi.site =
        .mma si ji := by
    intro i pc dst sp acc mask mi hget hσi
    obtain ⟨mi', si, ji, hd, hsi, -⟩ := mma_issue_fact hpre hX hg hget hσi rfl
    simp only [Sum.inr.injEq, Prologue.Role.mma.injEq] at hd
    subst hd
    exact ⟨si, ji, hsi⟩
  rcases Nat.eq_zero_or_pos j.val with hj0 | hjpos
  · -- the first MMA of a block: back over the full poll to the previous block's last MMA
    have hpos : 0 < m.q + s.val := by
      by_contra hc
      have h1 : m.q = 0 := by omega
      have h2 : s.val = 0 := by omega
      simp [Mma.accumulates, h1, h2, hj0] at hacc
    obtain ⟨k1, rfl⟩ : ∃ k1, k = k1 + 1 := ⟨k - 1, by have := mma_state_pos hσ; omega⟩
    have he1 : (X.tr g)[k1]? = some (X.tr g)[k1] := List.getElem?_eq_getElem (by omega)
    obtain ⟨m1, hσ1, hn1⟩ := stateAt_mma_pred he1 hσ (by rw [hs]; simp)
    obtain ⟨h1s, h1q⟩ := Mma.next_mma0_pred hn1 (s := s) (by rw [hs]; congr; exact Fin.ext hj0)
    obtain ⟨ic, mc, s', hic, hσc, hcs, hq, hMc, hall⟩ :=
      full_back hpre hX hg k1 m1 s (by omega) hσ1 h1s (by rw [h1q]; exact hpos)
    obtain ⟨k', rfl⟩ : ∃ k', ic = k' + 1 := ⟨ic - 1, by have := mma_state_pos hσc; omega⟩
    obtain ⟨m', hσ', hs'⟩ := mma_back (t := 3) (by omega) hσc (.inl ⟨rfl, hcs⟩)
    have hM1 := mcount_step hpre hX hg (by omega) hσ1
    have hM' := mcount_step hpre hX hg (by omega) hσ'
    simp only [h1s, reduceCtorEq, exists_false, ↓reduceIte, Nat.add_zero] at hM1
    simp only [hs', reduceCtorEq, exists_false, ↓reduceIte, Nat.add_zero] at hM'
    have hcK := mma_cond hpre hX hg hσ
    have hcC := mma_cond hpre hX hg hσc
    simp only [MmaCond, hs] at hcK
    simp only [MmaCond, hcs] at hcC
    have hk'l : k' < (X.tr g).length := by omega
    have hek : X.get (g, k') = some (X.tr g)[k'] := List.getElem?_eq_getElem hk'l
    obtain ⟨pck, dk, acck, maskk, hkk⟩ := mma_site_event hpre hX hg hek hσ' hs'
    refine ⟨k', m', s', 3, by omega, hσ', hs', ⟨pck, dk, _, acck, maskk, by rw [hek, hkk]⟩,
      fun i pc dst sp acc mask h1 h2 hget => ?_, ?_, ?_⟩
    · rcases Nat.lt_or_ge i (k' + 1 + 1) with h3 | h3
      · obtain rfl : i = k' + 1 := by omega
        obtain ⟨si, ji, hsi⟩ := hmma _ pc dst sp acc mask mc hget hσc
        rw [hcs] at hsi
        cases hsi
      · rcases Nat.lt_or_ge i k1 with h4 | h4
        · obtain ⟨m'', hσ'', hs''⟩ := hall i (by omega) h4
          obtain ⟨si, ji, hsi⟩ := hmma _ pc dst sp acc mask m'' hget hσ''
          rw [hs''] at hsi
          cases hsi
        · obtain rfl : i = k1 := by omega
          obtain ⟨si, ji, hsi⟩ := hmma _ pc dst sp acc mask m1 hget hσ1
          rw [h1s] at hsi
          cases hsi
    · rw [hj0]
      change 4 * (mmaCount L g ((X.tr g).take k') % 128) + 3 + 1 = _
      rw [hM1] at hcK
      have : mmaCount L g ((X.tr g).take (k' + 1)) = mmaCount L g ((X.tr g).take k') := hM'
      omega
    · rw [hM1]
      have : mmaCount L g ((X.tr g).take (k' + 1)) = mmaCount L g ((X.tr g).take k') := hM'
      rw [hM1] at hcK
      omega
  · -- K step `j - 1` right before
    obtain ⟨k1, rfl⟩ : ∃ k1, k = k1 + 1 := ⟨k - 1, by have := mma_state_pos hσ; omega⟩
    obtain ⟨m', hσ', hs'⟩ := mma_back (t := ⟨j.val - 1, by omega⟩) (by omega) hσ
      (.inr ⟨by simp only; omega, by rw [hs]; congr; apply Fin.ext; simp only; omega⟩)
    have hM' := mcount_step hpre hX hg (by omega) hσ'
    simp only [hs', reduceCtorEq, exists_false, ↓reduceIte, Nat.add_zero] at hM'
    have hk'l : k1 < (X.tr g).length := by omega
    have hek : X.get (g, k1) = some (X.tr g)[k1] := List.getElem?_eq_getElem hk'l
    obtain ⟨pck, dk, acck, maskk, hkk⟩ := mma_site_event hpre hX hg hek hσ' hs'
    refine ⟨k1, m', s, ⟨j.val - 1, by omega⟩, by omega, hσ', hs',
      ⟨pck, dk, _, acck, maskk, by rw [hek, hkk]⟩,
      fun i pc dst sp acc mask h1 h2 => absurd h2 (by omega), ?_, ?_⟩
    · rw [hM']; simp only; omega
    · rw [hM']

/-- **An MMA's place in its task.** An MMA of K step `j` at slot `s` is at block `q + s` of its
task (modulo 128), with as many accumulator commits before it as completed tasks, and its
round-robin share of commits to the slot; it accumulates unless it is the task's first. -/
theorem mma_block_fact (hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X)
    (hg : g < L.threads) {k : Nat} {m : Mma.D} {s j : Fin 4} {pc dst : Nat}
    {sp : TcMma.OperandSpec} {acc : Bool} {mask : List Nat}
    (he : X.get (g, k) = some ⟨pc, .tc (.mma dst sp acc mask)⟩)
    (hσ : V5.Frame.stateAt (code L) X g k = some (some (.inr (.mma m)))) (hs : m.site = .mma s j) :
    mmaCount L g ((X.tr g).take k) % 128 = m.q + s.val ∧ m.q % 4 = 0 ∧
    ((X.tr g).take k).countP (commitsTo (inputEmpty L (g / L.block) s.val)) =
      (mmaCount L g ((X.tr g).take k) + 3 - s.val) / 4 ∧
    ((X.tr g).take k).countP
        (commitsTo (Bar.loc L (g / L.block) ⟨.acc, g % L.block / 32 % 2, true⟩)) =
      mmaCount L g ((X.tr g).take k) / 128 ∧
    acc = Mma.accumulates m.q s.val j.val := by
  have htr := V5.Frame.trace (fun _ => sound hpre) hX hg
  obtain ⟨hrank, hcond⟩ := mma_counts hpre hg htr hσ
  simp only [hs] at hcond
  have hC : Mma.Counts L g m ((X.tr g).take k) := threadCounts_run hpre hg htr k _ hσ
  have hR := hC.accRound
  have hw := role_warp hpre hX hg k (List.getElem?_eq_some_iff.mp he).1.le _ hσ
  simp only [roleWarp] at hw
  simp only [hs, reduceCtorEq, ↓reduceIte, Nat.add_zero, ← mmaCount_eq, hw.1, Mma.accBar,
    Prologue.warpOf] at hR
  obtain ⟨tt, ins, o, hat, -, hc, hfire⟩ :=
    V5.Frame.fired_site (fun _ => sound hpre) hX he hσ (.inl rfl)
  have hev := Mma.mma_event hpre hg s j hs hat hc hfire
  simp only [Event.mk.injEq, Kind.tc.injEq, TcKind.mma.injEq] at hev
  exact ⟨hcond.1, hcond.2, hrank s, hR, hev.2.2.2.1⟩

/-- **The task's last MMA before an accumulator commit.** Two events before an accumulator commit
the thread made its MMA of K step 3 at slot 3, the task's last: its commits are one fewer than 128
per accumulator commit then made. -/
theorem acc_commit_last_fact (hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X)
    (hg : g < L.threads) {jc : Nat} {m : Mma.D} (hjc : jc ≤ (X.tr g).length)
    (hσ : V5.Frame.stateAt (code L) X g jc = some (some (.inr (.mma m)))) (hs : m.site =
      .accCommit) :
    2 ≤ jc ∧ (∃ m2,
      V5.Frame.stateAt (code L) X g (jc - 2) = some (some (.inr (.mma m2))) ∧ m2.site =
      .mma 3 3) ∧
    (∃ pc dst sp acc mask, X.get (g, jc - 2) = some ⟨pc, .tc (.mma dst sp acc mask)⟩) ∧
    (∃ pc sp, X.get (g, jc - 1) = some ⟨pc, .tc (.commit sp)⟩) ∧
    mmaCount L g ((X.tr g).take (jc - 2)) + 1 =
      128 * (((X.tr g).take jc).countP
        (commitsTo (Bar.loc L (g / L.block) ⟨.acc, g % L.block / 32 % 2, true⟩)) + 1) := by
  have htr := V5.Frame.trace (fun _ => sound hpre) hX hg
  obtain ⟨j1, rfl⟩ : ∃ j1, jc = j1 + 1 := ⟨jc - 1, by have := mma_state_pos hσ; omega⟩
  have he1 : (X.tr g)[j1]? = some (X.tr g)[j1] := List.getElem?_eq_getElem (by omega)
  obtain ⟨m1, hσ1, hn1⟩ := stateAt_mma_pred he1 hσ (by rw [hs]; simp)
  have h1s := Mma.next_accCommit_pred hn1 hs
  obtain ⟨j2, rfl⟩ : ∃ j2, j1 = j2 + 1 := ⟨j1 - 1, by have := mma_state_pos hσ1; omega⟩
  obtain ⟨m2, hσ2, hs2⟩ := mma_back (t := 3) (by omega) hσ1 (.inl ⟨rfl, h1s⟩)
  have hM1 := mcount_step hpre hX hg (by omega) hσ1
  have hM2 := mcount_step hpre hX hg (by omega) hσ2
  simp only [show ∃ s, m1.site = .commit s from ⟨3, h1s⟩, ↓reduceIte] at hM1
  simp only [hs2, reduceCtorEq, exists_false, ↓reduceIte, Nat.add_zero] at hM2
  have hC : Mma.Counts L g m ((X.tr g).take (j2 + 1 + 1)) := threadCounts_run hpre hg htr _ _ hσ
  have hR := hC.accRound
  have hcond := hC.cond
  have hw := role_warp hpre hX hg _ hjc _ hσ
  simp only [roleWarp] at hw
  simp only [hs, ↓reduceIte, ← mmaCount_eq, hw.1, Mma.accBar, Prologue.warpOf] at hR
  simp only [MmaCond, hs, ← mmaCount_eq] at hcond
  have hj2 : j2 < (X.tr g).length := by omega
  have he2 : X.get (g, j2) = some (X.tr g)[j2] := List.getElem?_eq_getElem hj2
  obtain ⟨pc, dst, acc, mask, hk2⟩ := mma_site_event hpre hX hg he2 hσ2 hs2
  have hj1 : j2 + 1 < (X.tr g).length := by omega
  have he1' : X.get (g, j2 + 1) = some (X.tr g)[j2 + 1] := List.getElem?_eq_getElem hj1
  obtain ⟨tt, ins, o1, hat, -, hc, hfire⟩ :=
    V5.Frame.fired_site (fun _ => sound hpre) hX he1' hσ1 (.inl rfl)
  have hcev := Mma.commit_event hpre hg 3 h1s hat hc hfire
  refine ⟨by omega, ⟨m2, by simpa using hσ2, hs2⟩, ⟨pc, dst, _, acc, mask, by
    simp only [show j2 + 1 + 1 - 2 = j2 by omega]; rw [he2, hk2]⟩, ⟨_, _, by
    simp only [show j2 + 1 + 1 - 1 = j2 + 1 by omega]; rw [he1', hcev]⟩, ?_⟩
  simp only [show j2 + 1 + 1 - 2 = j2 by omega]
  omega
end
end PTX.Kernels.Fp16Gemm8192.Proof

/-! ## NoTcCp -/
namespace PTX.Kernels.Fp16Gemm8192.Proof
open PTX PTX.Proof PTX.V5 PTX.V5.Core PTX.V5.Domain
noncomputable section
/-- No event of a followed thread is a Tensor Core copy. -/
theorem no_tc_cp {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}
    (_hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X) {g k : Nat} {e : Event}
    {d : ThreadD} (_hg : g < L.threads) (he : X.get (g, k) = some e)
    (_hσ : V5.Frame.stateAt (code L) X g k =
      some (some d)) {s : TcCopy.Spec} :
    e.kind ≠ .tc (.cp s) :=
  fun hk => not_event_of_code hX (bad := isTcCpClass) (pred := fun k => ∃ s, k = .tc (.cp s))
    (by decide +kernel) (fun _ ⟨_, h⟩ => by cases h)
    (fun c k hc ⟨_, hk'⟩ => by rw [hk'] at hc; cases c <;> simp [EventInClass, isTcCpClass] at hc ⊢)
    he ⟨s, hk⟩

/-- No event of a followed thread is a Tensor Memory store. -/
theorem no_tc_st {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}
    (_hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X) {g k : Nat} {e : Event}
    {d : ThreadD} (_hg : g < L.threads) (he : X.get (g, k) = some e)
    (_hσ : V5.Frame.stateAt (code L) X g k = some (some d)) {a : Nat} {vals : List Value}
    {sh : TcShape} :
    e.kind ≠ .tc (.st a vals sh) :=
  fun hk => not_event_of_code hX (bad := isTcStClass)
    (pred := fun k => ∃ a vals sh, k = .tc (.st a vals sh)) (by decide +kernel)
    (fun _ ⟨_, _, _, h⟩ => by cases h)
    (fun c k hc ⟨_, _, _, hk'⟩ => by
      rw [hk'] at hc; cases c <;> simp [EventInClass, isTcStClass] at hc ⊢)
    he ⟨a, vals, sh, hk⟩

/-- No event of a followed thread is a tensor prefetch. -/
theorem no_tensor_prefetch {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}
    (_hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X) {g k : Nat} {e : Event}
    {d : ThreadD} (_hg : g < L.threads) (he : X.get (g, k) = some e)
    (_hσ : V5.Frame.stateAt (code L) X g k = some (some d)) {a : Nat} {s : TensorPrefetch.Spec} :
    e.kind ≠ .tensorPrefetch a s :=
  fun hk => not_event_of_code hX (bad := isTensorPrefetchClass)
    (pred := fun k => ∃ a s, k = .tensorPrefetch a s) (by decide +kernel)
    (fun _ ⟨_, _, h⟩ => by cases h)
    (fun c k hc ⟨_, _, hk'⟩ => by
      rw [hk'] at hc; cases c <;> simp [EventInClass, isTensorPrefetchClass] at hc ⊢)
    he ⟨a, s, hk⟩
end
end PTX.Kernels.Fp16Gemm8192.Proof

/-! ## AccTiles -/
namespace PTX.Kernels.Fp16Gemm8192.Proof
open PTX PTX.Proof PTX.V5 PTX.V5.Core PTX.V5.Domain
noncomputable section
set_option maxRecDepth 100000
namespace Consumer
variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution} {g : Nat}
/-- A consumer's successful polls of the full barrier of another accumulator than its own are
none: a poll of a full barrier is by the thread's own accumulator. -/
theorem okPolls_other (hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X)
    (hg : g < L.threads) {j : Nat} (hj : j < 2) (hne : j ≠ accIdx L g) :
    okPolls (accFull L g j) (X.tr g) = 0 := by
  unfold okPolls
  rw [List.countP_eq_zero]
  intro e he hok
  obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp he
  have hget : X.get (g, k) = some e := hk
  obtain ⟨p, acq, sc, hw⟩ := okPoll_wait_form hok
  have hfa : (∃ σ, V5.Frame.stateAt (code L) X g k = some σ) ∨ ∃ pc f, e = ⟨pc, .ub f⟩ := by
    rcases (V5.Frame.trace (fun _ => sound hpre) hX hg).fired hget with
      ⟨τ, -, ha, -⟩ | ⟨-, hub⟩
    · exact .inl ⟨τ, ha⟩
    · exact .inr hub
  rcases hfa with ⟨σ, hσ⟩ | ⟨pc, f, hf⟩
  · cases σ with
    | none => exact absurd hσ (tracked hpre hX g k hg)
    | some d =>
      have hr := ring_event hpre hX hg hget hσ
      have hvalid : (⟨.acc, j, true⟩ : Bar).Valid := by
        simp only [Bar.Valid, Ring.slots]
        omega
      obtain ⟨hby, -⟩ := hr.wait ⟨.acc, j, true⟩ (g / L.block) p true acq sc hw hvalid
      simp only [Bar.pollBy] at hby
      exact hne hby.2
  · rw [hf] at hw
    simp at hw

/-- **The consumer's accumulator count.** A consumer at its trace's end has as many successful
accumulator-full polls as its arrivals on its accumulator's empty barrier plus the accumulator it
holds. -/
theorem cons_acc_count (hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X)
    (hg : g < L.threads) {c : Consumer.D}
    (hσ : V5.Frame.stateAt (code L) X g (X.tr g).length = some (some (.inr (.cons c)))) :
    consCount L g (X.tr g) = arrivals (accEmpty L g (accIdx L g)) (X.tr g) + holds c := by
  have htr := V5.Frame.trace (fun _ => sound hpre) hX hg
  have hA := Consumer.accInv hpre hg htr (X.tr g).length _ hσ
  rw [List.take_length] at hA
  obtain ⟨hC, -, -⟩ := hA
  have hw := role_warp hpre hX hg (X.tr g).length le_rfl (.cons c) hσ
  simp only [roleWarp, Prologue.warpOf] at hw
  have hi : accIdx L g < 2 := by
    simp only [accIdx, tidOf]
    omega
  have h1 := hC (accIdx L g) hi
  simp only [ite_true] at h1
  unfold consCount
  rw [Finset.sum_eq_single (⟨accIdx L g, hi⟩ : Fin 2)]
  · exact h1
  · intro b _ hb
    have hbv : b.val ≠ accIdx L g := by
      intro h
      exact hb (Fin.ext h)
    exact okPolls_other hpre hX hg b.isLt hbv
  · intro h
    exact absurd (Finset.mem_univ _) h
end Consumer
end
end PTX.Kernels.Fp16Gemm8192.Proof

/-! ## ClcMulticast -/
namespace PTX.Kernels.Fp16Gemm8192.Proof
open PTX PTX.Proof PTX.V5 PTX.V5.Core PTX.V5.Domain
noncomputable section
/-- A multicast cancellation request's targets are every CTA below the grid in the issuing CTA's
cluster. -/
theorem fires_clcIssue_all {A : List Assumption} {L : Launch} {g : Nat} {t : TState}
    {dst mb : Nat} {doff moff : Int} {pc : Nat} {e : Event} {o : Option TState}
    (hf : Fires pc (eventTmpl A L g t (.clcTryCancel true dst doff mb moff)) e o) :
    ∀ sp targets, e.kind = .clcIssue sp targets →
      ∀ c, c < L.grid → L.clusterOfCta c = L.clusterOfCta (g / L.block) → c ∈ targets := by
  intro sp targets hk c hcg hcl
  simp only [eventTmpl, clcTmpl, bind, Except.bind, pure, Except.pure] at hf
  cases hd : effAddr L g t .shared dst doff with
  | error f =>
    simp only [hd, ofExec, Fires] at hf
    rw [hf.1] at hk
    cases hk
  | ok d =>
    cases hm : mbarLoc L g t mb moff with
    | error f =>
      simp only [hd, hm, ofExec, Fires] at hf
      rw [hf.1] at hk
      cases hk
    | ok m =>
      simp only [hd, hm] at hf
      split at hf
      · simp only [ofExec, Fires] at hf
        rw [hf.1] at hk
        cases hk
        simp [List.mem_filter, List.mem_range, hcg, hcl]
      · simp only [ofExec, Fires] at hf
        rw [hf.1] at hk
        cases hk

/-- **Every cancellation request of a thread names every CTA of its cluster below the grid.** The
request is the scheduler's (`ring_event`), at its `tryCancel` site (`Scheduler.clcIssue_site`),
whose
instruction is the kernel's multicast cancellation request. -/
theorem clc_multicast_thm {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}
    (hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X) :
    ∀ (h ki pc : Nat) (sp : Clc.Spec) (tg : List Nat),
      X.get (h, ki) = some ⟨pc, .clcIssue sp tg⟩ →
      ∀ c', c' < L.grid → c' / 2 = h / L.block / 2 → c' ∈ tg := by
  intro h ki pc sp tg hget c' hc' hcl
  have hh : h < L.threads := V5.Frame.lt_of_get hX hget
  have hk : (⟨pc, .clcIssue sp tg⟩ : Event).kind = .clcIssue sp tg := rfl
  rcases (V5.Frame.trace (fun _ => sound hpre) hX hh).fired hget with
    ⟨τ, -, hτ, -⟩ | ⟨-, hub⟩
  swap
  · obtain ⟨pc', f, hf'⟩ := hub
    cases hf'
  have hσ : V5.Frame.stateAt (code L) X h ki = some τ := hτ
  cases τ with
  | none => exact absurd hσ (tracked hpre hX h ki hh)
  | some d =>
    have hR := ring_event hpre hX hh hget hσ
    obtain ⟨b, -, hb, -⟩ := hR.clc sp tg hk
    obtain ⟨k, i, f⟩ := b
    have hsd : ∃ sd, d = .inr (.sched sd) := by
      cases k <;> cases f <;> simp only [Bar.clcBy] at hb
      exact hb.1
    obtain ⟨sd, rfl⟩ := hsd
    obtain ⟨t, ins, o, hat, -, hc, hfire⟩ :=
      V5.Frame.fired_site (fun _ => sound hpre) hX hget hσ (.inl rfl)
    have hs := Scheduler.clcIssue_site hat hc hfire hk
    exact Scheduler.tryCancel_multicast hpre hs hat hc hfire hk c' hc' hcl
end
end PTX.Kernels.Fp16Gemm8192.Proof

/-! ## MmaElectState -/
namespace PTX.Kernels.Fp16Gemm8192.Proof
open PTX PTX.Proof PTX.V5 PTX.V5.Core PTX.V5.Domain
noncomputable section
set_option maxRecDepth 100000
/-- **The state of an elected MMA lane at the end of its trace.** -/
theorem mma_elect_state {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}
    (hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X) {g j pc mask inst : Nat}
    (hg : g < L.threads) (hl : g / L.block % 2 = 0)
    (hw : g % L.block / 32 = 8 ∨ g % L.block / 32 = 9)
    (hel : X.Elect (g, j) pc mask inst (laneOf L g)) :
    V5.Frame.stateAt (code L) X g (X.tr g).length = none ∨
      ∃ m, V5.Frame.stateAt (code L) X g (X.tr g).length = some (some (.inr (.mma m))) := by
  have hj6 := elect_index hpre hX hg hw hl hel
  subst hj6
  have hE : X.get (g, 6) = some ⟨pc, .elect mask inst (laneOf L g)⟩ := hel
  have hlen : 6 < (X.tr g).length := (List.getElem?_eq_some_iff.mp
    (show (X.tr g)[6]? = some ⟨pc, .elect mask inst (laneOf L g)⟩ from hE)).1
  obtain ⟨e6, he6⟩ : ∃ e, (X.tr g)[6]? = some e := ⟨_, List.getElem?_eq_getElem hlen⟩
  have hget : X.get (g, 6) = some e6 := he6
  have he6eq : e6 = ⟨pc, .elect mask inst (laneOf L g)⟩ := Option.some.inj (hget.symm.trans hE)
  -- the state before the election is a live state
  obtain ⟨σ, hσ⟩ : ∃ σ, V5.Frame.stateAt (code L) X g 6 = some σ := by
    rcases (V5.Frame.trace (fun _ => sound hpre) hX hg).fired hget with ⟨τ, -, ha, -⟩ | ⟨-, hub⟩
    · exact ⟨τ, ha⟩
    · obtain ⟨pc', f, hf⟩ := hub
      subst hf
      cases he6eq
  obtain ⟨d, hd⟩ : ∃ d, V5.Frame.stateAt (code L) X g 6 = some (some d) := by
    cases σ with
    | none => exact absurd hσ (tracked hpre hX g 6 hg)
    | some d => exact ⟨d, hσ⟩
  -- the pre-state of the election is an MMA state
  obtain ⟨m6, hm6⟩ : ∃ m6, V5.Frame.stateAt (code L) X g 6 = some (some (.inr (.mma m6))) := by
    cases d with
    | inl p =>
      exfalso
      obtain ⟨-, hwp, hcp⟩ := (onPath_all hpre hX hg 6 (by omega)).1 p hd
      have hwarp : p.w = g % L.block / 32 := by
        rw [hwp (by omega)]
      have hk : e6.kind = .elect mask inst (laneOf L g) := by rw [he6eq]
      by_cases hs : p.site = .elect
      · have hw0 := hcp.1 (Or.inl hs)
        omega
      · by_cases hs' : p.site = .roleElect
        · have hw11 := hcp.2.2.2.2 hs'
          omega
        · exact prologue_not_elect hpre hX hg hget hd hs hs' mask inst (laneOf L g) hk
    | inr r =>
      have hrw := role_warp hpre hX hg 6 (by omega) r hd
      cases r with
      | loader l =>
        simp only [roleWarp, Prologue.warpOf] at hrw
        omega
      | sched s =>
        simp only [roleWarp, Prologue.warpOf] at hrw
        omega
      | cons c =>
        simp only [roleWarp, Prologue.warpOf] at hrw
        omega
      | mma m6 => exact ⟨m6, hd⟩
  have hs7 := stateAt_seven hm6 he6
  have hrun := mma_run hs7 ((X.tr g).length - 7)
  rw [show 7 + ((X.tr g).length - 7) = (X.tr g).length by omega] at hrun
  rcases hrun (by omega) with h | ⟨m, hm, -⟩
  · exact Or.inl h
  · exact Or.inr ⟨m, hm⟩
end
end PTX.Kernels.Fp16Gemm8192.Proof

/-! ## MmaExitAcc -/
namespace PTX.Kernels.Fp16Gemm8192.Proof
open PTX PTX.Proof PTX.V5 PTX.V5.Core PTX.V5.Domain MBarrier AsyncCopy
noncomputable section
set_option maxRecDepth 100000
/-- **An exited MMA thread's accumulator commits are its tasks.** -/
theorem mma_exit_acc_count {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}
    (hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X) {g : Nat} (hg : g < L.threads)
    (hw : g % L.block / 32 = 8 ∨ g % L.block / 32 = 9) {pc : Nat}
    (hlast : (X.tr g).getLast? = some ⟨pc, .exit⟩) :
    (X.tr g).countP (commitsTo (Bar.loc L (g / L.block) ⟨.acc, g % L.block / 32 % 2, true⟩)) =
      mmaCount L g (X.tr g) / 128 := by
  obtain ⟨ys, hys⟩ := List.getLast?_eq_some_iff.mp hlast
  have hlen : (X.tr g).length - 1 = ys.length := by
    rw [hys]
    simp
  have htake : (X.tr g).take ((X.tr g).length - 1) = ys := by
    rw [hlen, hys, List.take_left' rfl]
  have hget : X.get (g, (X.tr g).length - 1) = some ⟨pc, .exit⟩ := by
    change (X.tr g)[(X.tr g).length - 1]? = _
    rw [← List.getLast?_eq_getElem?, hlast]
  have htr := V5.Frame.trace (fun _ => sound hpre) hX hg
  -- the state before the exit event is a live role state
  obtain ⟨σ, hσ⟩ : ∃ σ, V5.Frame.stateAt (code L) X g ((X.tr g).length - 1) = some σ := by
    rcases htr.fired hget with ⟨τ, -, ha, -⟩ | ⟨-, hub⟩
    · exact ⟨τ, ha⟩
    · obtain ⟨pc', f, hf⟩ := hub
      cases hf
  obtain ⟨d, hd⟩ : ∃ d, V5.Frame.stateAt (code L) X g ((X.tr g).length - 1) = some (some d) := by
    cases σ with
    | none => exact absurd hσ (tracked hpre hX g _ hg)
    | some d => exact ⟨d, hσ⟩
  obtain ⟨r, rfl⟩ := exit_role hpre hX hg hget hd rfl
  have hrw := role_warp hpre hX hg ((X.tr g).length - 1) (Nat.sub_le _ _) _ hd
  cases r with
  | loader l =>
    simp only [roleWarp, Prologue.warpOf] at hrw
    omega
  | sched s =>
    simp only [roleWarp, Prologue.warpOf] at hrw
    omega
  | cons c =>
    simp only [roleWarp, Prologue.warpOf] at hrw
    omega
  | mma m =>
    simp only [roleWarp, Prologue.warpOf] at hrw
    have hmw : m.w = g % L.block / 32 := hrw.1
    have hsite : m.site = .exit := by
      by_contra hne
      exact mma_not_exit hpre hX hget hd hne rfl
    have hC : Mma.Counts L g m ((X.tr g).take ((X.tr g).length - 1)) :=
      threadCounts_run hpre hg htr _ _ hd
    have hacc := hC.accRound
    rw [htake, hsite] at hacc
    simp only [show Mma.Site.exit ≠ Mma.Site.accCommit from by simp, ↓reduceIte, add_zero] at hacc
    rw [hys]
    rw [← hmw]
    simp only [List.countP_append, List.countP_singleton, commitsTo, mmaCount, List.countP_append]
    unfold mcount at hacc
    simpa [Bar.loc, Bar.off, emptyAt, inputEmpty, Mma.accBar, Nat.add_assoc] using hacc
end
end PTX.Kernels.Fp16Gemm8192.Proof

/-! ## PollRead -/
namespace PTX.Kernels.Fp16Gemm8192.Proof
open PTX PTX.Proof PTX.V5 PTX.V5.Core PTX.V5.Domain
noncomputable section
/-- A thread state at the load of its response, by role. -/
@[expose]
def ThreadD.AtClcLoad : ThreadD → Prop
  | .inl _ => False
  | .inr (.loader l) => l.site = .clcLoad
  | .inr (.mma m) => m.site = .clcLoad
  | .inr (.sched s) => s.site = .clcLoad
  | .inr (.cons c) => c.site = .clcLoad

variable {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat}
/-- An acquire load of sixteen bytes at an aligned shared address fires a read of them. -/
theorem fires_ldAcquire128_rd {A : List Assumption} {t : TState}
    {d base : Nat} {pc : Nat} {e : Event} {o : Option TState} {loc : Loc}
    (hd : effAddr L g t .shared base 0 = .ok loc) (hsub : t.sub = 0) (hal : loc.addr % 16 = 0)
    (hf : Fires pc (eventTmpl A L g t (.mem
      { kind := .load, space := some (.shared .cta), sem := .acquire, scope := some .cta,
        elem := .int .b 128, addr := ⟨.reg base 32, 0⟩, dsts := [some d] })) e o) :
    ∃ a bs, e.kind = .rd a bs ∧ a.loc = loc ∧ a.size = 16 := by
  have hm := memTmpl_acquire (A := A) (L := L) (g := g) (t := t) (sp := .shared) (base := base)
    (w := 32) (d := d)
    (a := { kind := .load, space := some (.shared .cta), sem := .acquire, scope := some .cta,
            elem := .int .b 128, addr := ⟨.reg base 32, 0⟩, dsts := [some d] })
    rfl rfl rfl rfl rfl rfl
  simp only [eventTmpl, hm, DType.width, acquireLoadTmpl, loadTmpl, hd, hsub, bind,
    Except.bind] at hf
  have helem : elemAcc loc (128 / 8) [d].length 0 = .ok { loc := loc.at (128 / 8 * 0), size :=
    128 / 8 } := by
    unfold elemAcc
    have hne : ¬ (128 / 8 = 0 ∨ loc.addr % (128 / 8 * [d].length) ≠ 0) := by
      simp only [List.length_singleton]
      omega
    simp only [hne, ↓reduceIte]
    rfl
  simp only [helem, Bool.false_eq_true, ↓reduceIte, Fires] at hf
  obtain ⟨bs, -, he, -⟩ := hf
  exact ⟨_, bs, by rw [he], by simp [Loc.at], by norm_num⟩

namespace Loader
theorem clcLoad_read (hpre : Pre P L mem0) {d : D} {t : TState} {ins : Instr} {e : Event}
    {o : Option TState} (hs : d.site = .clcLoad) (hat : AtD L g d t)
    (hc : kernel.code[d.site.pc]? = some ins)
    (hf : Fires d.site.pc (eventTmpl Prod L g t ins.op) e o) :
    ∃ a bs, e.kind = .rd a bs ∧ a.loc = respLoc L g ∧ a.size = 16 := by
  have hbase := hpre.sharedRange
  unfold sharedBytes at hbase
  have hal := hpre.sharedAlignment
  obtain ⟨site, m, n, q, cp, resp, x⟩ := d
  simp only at hs
  subst hs
  obtain rfl := Option.some.inj (hc.symm.trans Cert.Shard1.code_load_0)
  have hr : t.regs 814 = some (PTX.V5.Core.b32 (L.sharedBase + 144)) := hat.2.2.2.2.2.2
  exact fires_ldAcquire128_rd (effAddr_b32 hr (by omega)) hat.2.1 (by simp only; omega) hf
end Loader

namespace Mma
theorem clcLoad_read (hpre : Pre P L mem0) {d : D} {t : TState} {ins : Instr} {e : Event}
    {o : Option TState} (hs : d.site = .clcLoad) (hat : AtD L g d t)
    (hc : kernel.code[d.site.pc]? = some ins)
    (hf : Fires d.site.pc (eventTmpl Prod L g t ins.op) e o) :
    ∃ a bs, e.kind = .rd a bs ∧ a.loc = respLoc L g ∧ a.size = 16 := by
  have hbase := hpre.sharedRange
  unfold sharedBytes at hbase
  have hal := hpre.sharedAlignment
  obtain ⟨site, w, q, fp, ap, cp, resp, x⟩ := d
  simp only at hs
  subst hs
  obtain rfl := Option.some.inj (hc.symm.trans Cert.Shard3.code_load_2)
  have hr : t.regs 851 = some (PTX.V5.Core.b32 (L.sharedBase + 144)) := hat.2.2.2.2.2.2
  exact fires_ldAcquire128_rd (effAddr_b32 hr (by omega)) hat.2.1 (by simp only; omega) hf
end Mma

namespace Scheduler
theorem clcLoad_read (hpre : Pre P L mem0) {d : D} {t : TState} {ins : Instr} {e : Event}
    {o : Option TState} (hs : d.site = .clcLoad) (hat : AtD L g d t)
    (hc : kernel.code[d.site.pc]? = some ins)
    (hf : Fires d.site.pc (eventTmpl Prod L g t ins.op) e o) :
    ∃ a bs, e.kind = .rd a bs ∧ a.loc = respLoc L g ∧ a.size = 16 := by
  have hbase := hpre.sharedRange
  unfold sharedBytes at hbase
  have hal := hpre.sharedAlignment
  obtain ⟨site, ap, cp, resp, x⟩ := d
  simp only at hs
  subst hs
  obtain rfl := Option.some.inj (hc.symm.trans Cert.Shard2.code_load_1)
  have hr : t.regs 640 = some (PTX.V5.Core.b32 (L.sharedBase + 144)) := hat.2.2.2.2.2.2.1
  exact fires_ldAcquire128_rd (effAddr_b32 hr (by omega)) hat.2.1 (by simp only; omega) hf
end Scheduler

namespace Consumer
theorem clcLoad_read (hpre : Pre P L mem0) {d : D} {t : TState} {ins : Instr} {e : Event}
    {o : Option TState} (hs : d.site = .clcLoad) (hat : (code L g).AtD (.inr (.cons d)) t)
    (hc : kernel.code[d.site.pc]? = some ins)
    (hf : Fires d.site.pc (eventTmpl Prod L g t ins.op) e o) :
    ∃ a bs, e.kind = .rd a bs ∧ a.loc = respLoc L g ∧ a.size = 16 := by
  have hbase := hpre.sharedRange
  unfold sharedBytes at hbase
  have hal := hpre.sharedAlignment
  obtain ⟨site, mm, n, m', n', cp, ap, resp, x, acc, base⟩ := d
  simp only at hs
  subst hs
  obtain rfl := Option.some.inj (hc.symm.trans Cert.Shard4.code_load_3)
  have hr : t.regs 142 = some (PTX.V5.Core.b32 (L.sharedBase + 144)) := by
    have hreg : rClcLoadAddr = 142 := by decide +kernel
    rw [← hreg]; exact hat.2.2.2.2.2.2.2.1
  exact fires_ldAcquire128_rd (effAddr_b32 hr (by omega)) hat.2.1 (by simp only; omega) hf
end Consumer

/-- A thread state at the load of its response fires a read of the response buffer. -/
theorem clcLoad_read {d : ThreadD} (hpre : Pre P L mem0) (hd : d.AtClcLoad) {t : TState}
    {ins : Instr} {e : Event} {o : Option TState} (hat : (code L g).AtD d t)
    (hc : kernel.code[(code L g).pc d]? = some ins)
    (hf : Fires ((code L g).pc d) (eventTmpl Prod L g t ins.op) e o) :
    ∃ a bs, e.kind = .rd a bs ∧ a.loc = respLoc L g ∧ a.size = 16 := by
  rcases d with p | (l | m | s | c)
  · exact hd.elim
  · exact Loader.clcLoad_read hpre hd hat hc hf
  · exact Mma.clcLoad_read hpre hd hat hc hf
  · exact Scheduler.clcLoad_read hpre hd hat hc hf
  · exact Consumer.clcLoad_read hpre hd hat hc hf

/-- A thread's event on its CTA's response barrier is fired at its response wait. -/
theorem clc_wait_site (hpre : Pre P L mem0) (hg : g < L.threads) {d : ThreadD} {t : TState}
    {ins : Instr} {e : Event} {o : Option TState} (hat : (code L g).AtD d t)
    (hinv : (code L g).inv d) (hc : kernel.code[(code L g).pc d]? = some ins)
    (hf : Fires ((code L g).pc d) (eventTmpl Prod L g t ins.op) e o) {p : Nat} {ok acq : Bool}
    {sc : MbarScope} (hk : e.kind = .wait (clcResp L g) p ok acq sc) : d.AtClcWait := by
  rcases d with p' | (l | m | s | c)
  · exact (notWait_of_op (Prologue.code_notPoll p'.site hc) hf _ _ _ _ _ hk).elim
  · exact ((Loader.clc_sites hpre hg hat hc hf).1 p ok acq sc hk).1
  · exact ((Mma.clc_sites hpre hinv.1 hat hc hf).1 p ok acq sc hk).1
  · exact ((Scheduler.clc_sites hpre hg hinv.1 hat hc hf).1 p ok acq sc hk).1
  · exact ((Consumer.clc_sites hpre hg hinv.1 hat hc hf).1 p ok acq sc hk).1

/-- A successful response poll of a thread at its response wait leads to its response load. -/
theorem clc_ok_next {d : ThreadD} (hd : d.AtClcWait) {m : Loc} {p pc : Nat} {acq : Bool}
    {sc : MbarScope} :
    ∃ d', (code L g).next d ⟨pc, .wait m p true acq sc⟩ = some (some d') ∧ d'.AtClcLoad := by
  rcases d with p' | (l | m' | s | c)
  · exact hd.elim
  · obtain ⟨s, m1, n, q, cp, r, x⟩ := l
    simp only [ThreadD.AtClcWait] at hd
    subst hd
    exact ⟨.inr (.loader ⟨.clcLoad, m1, n, q, cp, r, x⟩), by simp [code, Loader.next], rfl⟩
  · obtain ⟨s, w, q, fp, ap, cp, r, x⟩ := m'
    simp only [ThreadD.AtClcWait] at hd
    subst hd
    exact ⟨.inr (.mma ⟨.clcLoad, w, q, fp, ap, cp, r, x⟩), by simp [code, Mma.next], rfl⟩
  · obtain ⟨s, ap, cp, r, x⟩ := s
    simp only [ThreadD.AtClcWait] at hd
    subst hd
    exact ⟨.inr (.sched ⟨.clcLoad, ap, 1 - cp, r, x⟩), by simp [code, Scheduler.next], rfl⟩
  · obtain ⟨s, mm, n, m', n', cp, ap, r, x, acc, base⟩ := c
    simp only [ThreadD.AtClcWait] at hd
    subst hd
    exact ⟨.inr (.cons ⟨.clcLoad, mm, n, m', n', cp, ap, r, x, acc, base⟩),
      by simp [code, Consumer.next], rfl⟩

/-- **A successful poll of a thread's response barrier is followed by the read of the response
buffer.** A successful poll that is not the thread's last event is followed by an event that reads
the sixteen bytes of the CTA's response buffer. -/
theorem poll_read_thm {X : Execution} (hpre : Pre P L mem0)
    (hX : Consistent L kernel Prod mem0 X) (hg : g < L.threads) {j pc p : Nat} {acq : Bool}
    {sc : MbarScope} (he : X.get (g, j) = some ⟨pc, .wait (clcResp L g) p true acq sc⟩)
    (hj : j + 1 < (X.tr g).length) :
    ∃ pcr a bs, X.get (g, j + 1) = some ⟨pcr, .rd a bs⟩ ∧ a.loc = respLoc L g ∧ a.size = 16 := by
  rcases (V5.Frame.trace (fun _ => sound hpre) hX hg).fired he with ⟨σ, -, hσ, -⟩ | ⟨-, hub⟩
  · rcases σ with _ | d
    · exact absurd hσ (tracked hpre hX g j hg)
    obtain ⟨t, ins, o, hat, hinv, hc, hf⟩ :=
      V5.Frame.fired_site (fun _ => sound hpre) hX he hσ (.inl rfl)
    have hd : d.AtClcWait :=
      clc_wait_site hpre hg hat hinv hc hf (p := p) (ok := true) (acq := acq) (sc := sc) rfl
    obtain ⟨d', hn, hd'⟩ := clc_ok_next (L := L) (g := g) hd (m := clcResp L g) (p := p) (pc := pc)
      (acq := acq) (sc := sc)
    have hσ' : V5.Frame.stateAt (code L) X g (j + 1) = some (some d') := by
      have he0 : (X.tr g)[j]? = some ⟨pc, .wait (clcResp L g) p true acq sc⟩ := he
      have hσ0 : V5.Frame.stateAt (code L) X g j = some (some d) := hσ
      rw [V5.Frame.stateAt_succ he0, hσ0]
      exact hn
    obtain ⟨⟨epc, ek⟩, he'⟩ : ∃ e, X.get (g, j + 1) = some e := ⟨_, List.getElem?_eq_getElem hj⟩
    obtain ⟨t', ins', o', hat', hinv', hc', hf'⟩ :=
      V5.Frame.fired_site (fun _ => sound hpre) hX he' hσ' (.inl rfl)
    obtain ⟨a, bs, hk, ha, hs⟩ := clcLoad_read hpre hd' hat' hc' hf'
    simp only at hk
    subst hk
    exact ⟨epc, a, bs, he', ha, hs⟩
  · obtain ⟨pc', f, h⟩ := hub
    simp at h
end
end PTX.Kernels.Fp16Gemm8192.Proof

/-! ## AccessAddr -/
namespace PTX.Kernels.Fp16Gemm8192.Proof
open PTX PTX.Proof PTX.V5 PTX.V5.Core PTX.V5.Domain
noncomputable section
set_option maxRecDepth 100000
variable {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat}
/-- The prologue stores only at the allocation (decided on the code). -/
theorem prologue_stores : ∀ s : Prologue.Site,
    (kernel.code[Ref.refPcs.proPc s]?).all (fun ins => !writeOp ins.op || allocOp ins.op) =
      true := by
  decide +kernel

theorem loader_stores : ∀ s : Loader.Site,
    (kernel.code[Ref.refPcs.loaderPc s]?).all (fun ins => !writeOp ins.op) = true := by
  decide +kernel

theorem mma_stores : ∀ s : Mma.Site,
    (kernel.code[Ref.refPcs.mmaPc s]?).all (fun ins => !writeOp ins.op) = true := by
  decide +kernel

theorem sched_stores (s : Scheduler.Site) :
    (kernel.code[Ref.refPcs.schedPc s]?).all (fun ins => !writeOp ins.op) = true := by
  cases s <;> decide +kernel

/-- **The stores of the kernel are the consumer's and the allocation.** -/
theorem write_site {d : ThreadD} {ins : Instr} (hc : kernel.code[(code L g).pc d]? = some ins)
    (hw : writeOp ins.op = true) : (∃ c, d = .inr (.cons c)) ∨ allocOp ins.op = true := by
  rcases d with p | (l | m | s | c)
  · have h := prologue_stores p.site
    change kernel.code[Ref.refPcs.proPc p.site]? = some ins at hc
    simp only [hc, Option.all_some, hw, Bool.not_true, Bool.false_or] at h
    exact .inr h
  all_goals try exact .inl ⟨_, rfl⟩
  all_goals exfalso
  · have h := loader_stores l.site
    change kernel.code[Ref.refPcs.loaderPc l.site]? = some ins at hc
    simp [hc, hw] at h
  · have h := mma_stores m.site
    change kernel.code[Ref.refPcs.mmaPc m.site]? = some ins at hc
    simp [hc, hw] at h
  · have h := sched_stores s.site
    change kernel.code[Ref.refPcs.schedPc s.site]? = some ins at hc
    simp [hc, hw] at h

/-- The allocation's write is of the Tensor Memory base word, at the start of the thread's CTA's
shared window. -/
theorem alloc_write (hpre : Pre P L mem0) {p : Prologue.D} (hs : p.site = .alloc ∨ p.site =
    .allocWrite)
    {t : TState} {ins : Instr} {e : Event} {o : Option TState}
    (hat : (code L g).AtD (.inl p) t) (hc : kernel.code[(code L g).pc (.inl p)]? = some ins)
    (hf : Fires ((code L g).pc (.inl p)) (eventTmpl Prod L g t ins.op) e o) :
    ∀ a bs, e.kind = .wr a bs → a.loc = ⟨.shared, g / L.block, L.sharedBase⟩ ∧ a.size = 4 := by
  rcases hs with hs | hs
  · obtain ⟨he, -⟩ := Prologue.event_alloc hpre hs hat hc hf
    intro a bs hk; rw [he] at hk; cases hk
  · obtain ⟨_, -, he, -⟩ := Prologue.event_allocWrite hpre hs hat hc hf
    intro a bs hk; rw [he] at hk; cases hk; exact ⟨rfl, rfl⟩

/-- The consumer's load of the Tensor Memory base word reads the four bytes at the start of its
CTA's shared window. -/
theorem Consumer.ldBase_read (hpre : Pre P L mem0) {c : Consumer.D} (hs : c.site = .ldBase)
    {t : TState} {ins : Instr} {e : Event} {o : Option TState}
    (hat : (code L g).AtD (.inr (.cons c)) t)
    (hc : kernel.code[Ref.refPcs.consPc c.site]? = some ins)
    (hf : Fires (Ref.refPcs.consPc c.site) (eventTmpl Prod L g t ins.op) e o) :
    ∀ a bs, e.kind = .rd a bs → a.loc = ⟨.shared, g / L.block, L.sharedBase⟩ ∧ a.size = 4 := by
  have hbase := hpre.sharedRange
  unfold sharedBytes at hbase
  obtain ⟨site, mm, n, m', n', cp, ap, resp, x, acc, base⟩ := c
  simp only at hs
  subst hs
  obtain rfl := Option.some.inj (hc.symm.trans Cert.Shard4.code_load_4)
  have hr : t.regs rBaseAddr = some (PTX.V5.Core.b32 L.sharedBase) := hat.2.2.2.2.2
  exact fires_ld_rd (effAddr_b32 hr (by omega)) hat.2.1 hf

/-- A read is fired at a site of the read kind. -/
theorem read_kind {d : ThreadD} {t : TState} {ins : Instr} {pc : Nat} {e : Event}
    {o : Option TState} (hc : kernel.code[(code L g).pc d]? = some ins)
    (hf : Fires pc (eventTmpl Prod L g t ins.op) e o) {a : Acc} {bs : List (Option Byte)}
    (hk : e.kind = .rd a bs) : nextKind d = .read := by
  obtain ⟨epc, ek⟩ := e
  simp only at hk
  subst hk
  obtain ⟨kk, hm⟩ := fires_read_tmpl hf
  rcases eventTmpl_opTmpl (A := Prod) (L := L) (g := g) (t := t) ins.op with ⟨f, hub⟩ | hev
  · rw [hub] at hm
    cases hm
  rw [hm] at hev
  have h := kindTmpl_of (site_kindOp d hc) hev
    (fun _ _ _ _ _ => ⟨(fun _ _ _ _ _ h => by cases h), fun _ _ _ h => by cases h⟩)
  cases hn : nextKind d <;> rw [hn] at h <;> simp [KindTmpl] at h ⊢

@[expose]
def tensorStoreOp (op : Op) : Bool :=
  decide (opEventClass op = .tensorStore)

theorem fires_tensorStore_op {A : List Assumption} {L : Launch} {g pc : Nat}
    {t : TState} {op : Op} {e : Event} {o : Option TState}
    (hf : Fires pc (eventTmpl A L g t op) e o) {a : Nat} {sp : TensorStore.Spec}
    (hk : e.kind = .tensorStore a sp) : tensorStoreOp op = true := by
  have hc := fires_eventClass hf
  rw [hk] at hc
  cases hcls : opEventClass op <;> simp [hcls, EventInClass, tensorStoreOp] at hc ⊢

/-- A tensor store is fired at a consumer's TMA store site. -/
theorem tensorStore_cons {d : ThreadD} {t : TState} {ins : Instr} {pc : Nat} {e : Event}
    {o : Option TState} (hc : kernel.code[(code L g).pc d]? = some ins)
    (hf : Fires pc (eventTmpl Prod L g t ins.op) e o) {a : Nat} {sp : TensorStore.Spec}
    (hk : e.kind = .tensorStore a sp) : ∃ c, d = .inr (.cons c) := by
  have hop := fires_tensorStore_op hf hk
  have hko := site_kindOp d hc
  have hn : nextKind d = .tensorStore := by
    have hcls : opEventClass ins.op = .tensorStore := by simpa [tensorStoreOp] using hop
    cases h : ins.op <;> simp [h, opEventClass] at hcls
    case mem a => cases hkind : a.kind <;> simp [hkind] at hcls
    case warp w =>
      cases hkind : w.kind <;> simp [hkind] at hcls
      cases ‹VoteMode› <;> simp_all
    case fence f => cases f <;> simp at hcls
    case cpTensorStore =>
      rw [h] at hko
      cases hn : nextKind d <;> simp [hn, kindOp] at hko ⊢
  rcases d with p | (l | m | s | c)
  · cases hs : p.site <;> simp [nextKind, prologueKind, hs] at hn
  · cases hs : l.site <;> simp [nextKind, loaderKind, hs] at hn
  · cases hs : m.site <;> simp [nextKind, mmaKind, hs] at hn
  · cases hs : s.site <;> simp [nextKind, schedKind, hs] at hn
  · exact ⟨c, rfl⟩

/-- **Where a thread accesses memory**, by the state it fires from: it reads its CTA's response
buffer or the Tensor Memory base word; it writes the base word, or is a consumer; it issues tensor
stores as a consumer. -/
theorem access_fact {X : Execution} (hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X)
    {k : Nat} {e : Event} {d : ThreadD} (he : X.get (g, k) = some e)
    (hσ : V5.Frame.stateAt (code L) X g k = some (some d)) :
    (∀ a bs, e.kind = .rd a bs →
      (a.loc = ⟨.shared, g / L.block, L.sharedBase + 144⟩ ∧ a.size = 16) ∨
        (a.loc = ⟨.shared, g / L.block, L.sharedBase⟩ ∧ a.size = 4)) ∧
    (∀ a bs, e.kind = .wr a bs → (∃ c, d = .inr (.cons c)) ∨
      (a.loc = ⟨.shared, g / L.block, L.sharedBase⟩ ∧ a.size = 4)) ∧
    (∀ a sp, e.kind = .tensorStore a sp → ∃ c, d = .inr (.cons c)) := by
  obtain ⟨t, ins, o, hat, -, hc, hf⟩ :=
    V5.Frame.fired_site (fun _ => sound hpre) hX he hσ (.inl rfl)
  refine ⟨fun a bs hk => ?_, fun a bs hk => ?_, fun a sp hk => tensorStore_cons hc hf hk⟩
  · have hn := read_kind hc hf hk
    rcases d with p | (l | m | s | c)
    · cases hs : p.site <;> simp [nextKind, prologueKind, hs] at hn
    · have hl : l.site = .clcLoad := by
        cases hs : l.site <;> simp [nextKind, loaderKind, hs] at hn ⊢
      obtain ⟨a', bs', hk', ha, hsz⟩ := clcLoad_read hpre (d := .inr (.loader l)) hl hat hc hf
      rw [hk] at hk'
      cases hk'
      exact .inl ⟨ha, hsz⟩
    · have hl : m.site = .clcLoad := by
        cases hs : m.site <;> simp [nextKind, mmaKind, hs] at hn ⊢
      obtain ⟨a', bs', hk', ha, hsz⟩ := clcLoad_read hpre (d := .inr (.mma m)) hl hat hc hf
      rw [hk] at hk'
      cases hk'
      exact .inl ⟨ha, hsz⟩
    · have hl : s.site = .clcLoad := by
        cases hs : s.site <;> simp [nextKind, schedKind, hs] at hn ⊢
      obtain ⟨a', bs', hk', ha, hsz⟩ := clcLoad_read hpre (d := .inr (.sched s)) hl hat hc hf
      rw [hk] at hk'
      cases hk'
      exact .inl ⟨ha, hsz⟩
    · have hl : c.site = .clcLoad ∨ c.site = .ldBase := by
        cases hs : c.site <;> simp [nextKind, consKind, hs] at hn ⊢
      rcases hl with hl | hl
      · obtain ⟨a', bs', hk', ha, hsz⟩ := clcLoad_read hpre (d := .inr (.cons c)) hl hat hc hf
        rw [hk] at hk'
        cases hk'
        exact .inl ⟨ha, hsz⟩
      · exact .inr (Consumer.ldBase_read hpre hl hat hc hf a bs hk)
  · rcases write_site hc (fires_write_op hf hk) with hcons | halloc
    · exact .inl hcons
    obtain ⟨p, rfl, hs⟩ := alloc_site hc halloc
    exact .inr (alloc_write hpre hs hat hc hf a bs hk)
end
end PTX.Kernels.Fp16Gemm8192.Proof

/-! ## BaseAccess -/
namespace PTX.Kernels.Fp16Gemm8192.Proof
open PTX PTX.Proof PTX.V5 PTX.V5.Core PTX.V5.Domain
noncomputable section
variable {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat}
/-- The allocation's first sub-step fires no write. -/
theorem alloc_zero_notWrite {A : List Assumption} {L : Launch} {g : Nat} {t : TState}
    {grp : CtaGroup} {base : Nat} {off : Int} {nc : Opnd} {pc : Nat} {e : Event}
    {o : Option TState} {a : Acc} {bs : List Byte} (hs : t.sub = 0)
    (hf : Fires pc (eventTmpl A L g t (.tcAlloc grp base off nc)) e o)
    (hk : e.kind = .wr a bs) : False := by
  obtain ⟨epc, ek⟩ := e; simp only at hk; subst hk
  rcases fires_write_tmpl hf with ⟨u, hm⟩ | ⟨u, hm, -⟩ <;>
    (simp only [eventTmpl, tcTmpl, hs, ite_true] at hm;
     split at hm <;>
     simp only [ofExec, bind, Except.bind, pure, Except.pure, throw, throwThe,
       MonadExceptOf.throw] at hm;
     · cases he1 : effAddr L g t Space.shared base off <;>
         simp only [he1] at hm <;>
         try (cases he2 : readBits L g t 32 nc <;> simp only [he2] at hm)
       all_goals try split_ifs at hm
       all_goals cases hm
     · cases hm)

/-- **The base word's write.** A write other than a consumer's is CTA thread 0's event 21, and it
happens before every role event of its cluster. -/
theorem base_write_fact {X : Execution} (hpre : Pre P L mem0)
    (hX : Consistent L kernel Prod mem0 X) {k : Nat} {e : Event} {d : ThreadD} {a : Acc}
    {bs : List Byte} (hg : g < L.threads) (he : X.get (g, k) = some e)
    (hσ : V5.Frame.stateAt (code L) X g k = some (some d)) (hk : e.kind = .wr a bs)
    (hnc : ∀ c, d ≠ .inr (.cons c)) :
    g % L.block = 0 ∧ k = 21 ∧ ∀ h j ev r, X.get (h, j) = some ev →
      V5.Frame.stateAt (code L) X h j = some (some (.inr r)) → SameCluster L g h →
        baseCausality L X (g, k) (h, j) := by
  obtain ⟨t, ins, o, hat, -, hc, hf⟩ :=
    V5.Frame.fired_site (fun _ => sound hpre) hX he hσ (.inl rfl)
  rcases write_site hc (fires_write_op hf hk) with ⟨c, rfl⟩ | halloc
  · exact absurd rfl (hnc c)
  obtain ⟨p, rfl, hs⟩ := alloc_site hc halloc
  have hs' : p.site = .allocWrite := by
    rcases hs with hs | hs
    · exfalso
      obtain ⟨grp, base, off, nc, hop⟩ : ∃ grp base off nc, ins.op = .tcAlloc grp base off nc := by
        revert halloc
        cases ins.op <;> simp [allocOp]
      have hsub : t.sub = 0 := by
        have := hat.2.1
        simpa [code, Prologue.sub, hs] using this
      rw [hop] at hf
      exact alloc_zero_notWrite hsub hf hk
    · exact hs
  have hk' : k ≤ (X.tr g).length := (len_of_get he).le
  obtain ⟨hidx, -, hcan⟩ := (onPath_all hpre hX hg k hk').1 p hσ
  have hfirst : Prologue.first L g = true := hcan.2.2.1 hs'
  have h21 : k = 21 := by simp [hidx, Prologue.index, hs', hfirst]
  refine ⟨(Prologue.first_iff L g).1 hfirst, h21, fun h j ev r hev hr hcl => ?_⟩
  have hblock : 0 < L.block := by rw [hpre.block]; norm_num
  have hj := Prologue.post_cluster hpre hX (len_of_get hev).le hr
  have hsync := clusterSync_of_post_event hX hblock hpre.oneDimLaunch.1
    (Prologue.cluster_before hpre hX)
    (Prologue.cluster_arrive hpre hX) (Prologue.cluster_wait hpre hX) hcl hev hj
    (i := k) (by rw [Prologue.clusterIndex_first hfirst]; omega)
  exact .single (.inr (.inr (.inr (.inl hsync))))

/-- **Reads are role events.** No prologue site reads. -/
theorem read_role_fact {X : Execution} (hpre : Pre P L mem0)
    (hX : Consistent L kernel Prod mem0 X) {k : Nat} {e : Event} {d : ThreadD} {a : Acc}
    {bs : List (Option Byte)} (he : X.get (g, k) = some e)
    (hσ : V5.Frame.stateAt (code L) X g k = some (some d)) (hk : e.kind = .rd a bs) : ∃ r, d =
    .inr r := by
  obtain ⟨t, ins, o, -, -, hc, hf⟩ := V5.Frame.fired_site (fun _ => sound hpre) hX he hσ (.inl rfl)
  have hn := read_kind hc hf hk
  rcases d with p | r
  · cases hs : p.site <;> simp [nextKind, prologueKind, hs] at hn
  · exact ⟨r, rfl⟩
end
end PTX.Kernels.Fp16Gemm8192.Proof

/-! ## ReadPoll -/
namespace PTX.Kernels.Fp16Gemm8192.Proof
open PTX PTX.Proof PTX.V5 PTX.V5.Core PTX.V5.Domain
noncomputable section
variable {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat}
/-- Unfold a role's successor to the cases that reach a given site. -/
macro "prev_cases" h:ident hs:ident unf:ident : tactic => `(tactic| (
  unfold $unf at $h:ident
  split at $h:ident <;> (repeat' split at $h:ident)
  all_goals (try simp only [Option.some.injEq, Option.map_eq_some_iff] at $h:ident)
  all_goals (try obtain ⟨_, _, $h:ident⟩ := $h:ident)
  all_goals (try subst $h:ident)
  all_goals (try simp only [Loader.endOfTrip, Mma.endOfTrip, Scheduler.loopHead] at $hs:ident)
  all_goals (try split_ifs at $hs:ident)
  all_goals simp_all))

theorem Loader.clcLoad_prev {l l' : Loader.D} {e : Event} (h : Loader.next L g l e = some (some l'))
    (hs : l'.site = .clcLoad) : l.site = .clcWait ∧ ∃ m p acq sc, e.kind = .wait m p true acq sc :=
      by
  prev_cases h hs Loader.next

theorem Mma.clcLoad_prev {l l' : Mma.D} {e : Event} (h : Mma.next L g l e = some (some l'))
    (hs : l'.site = .clcLoad) : l.site = .clcWait ∧ ∃ m p acq sc, e.kind = .wait m p true acq sc :=
      by
  prev_cases h hs Mma.next

theorem Scheduler.clcLoad_prev {l l' : Scheduler.D} {e : Event}
    (h : Scheduler.next L g l e = some (some l')) (hs : l'.site = .clcLoad) :
    l.site = .clcWait ∧ ∃ m p acq sc, e.kind = .wait m p true acq sc := by
  prev_cases h hs Scheduler.next

theorem Consumer.clcLoad_prev {l l' : Consumer.D} {e : Event}
    (h : Consumer.next L g l e = some (some l')) (hs : l'.site = .clcLoad) :
    l.site = .clcWait ∧ ∃ m p acq sc, e.kind = .wait m p true acq sc := by
  prev_cases h hs Consumer.next

/-- The prologue reaches no response load. -/
theorem Prologue.not_clcLoad {p : Prologue.D} {e : Event} {d : ThreadD}
    (h : Prologue.next L g p e = some (some d)) (hd : d.AtClcLoad) : False := by
  unfold Prologue.next at h
  split at h <;> (repeat' split at h)
  all_goals (try simp only [Option.some.injEq] at h)
  all_goals (try subst h)
  all_goals (try simp only [ThreadD.AtClcLoad, Prologue.loaderStart, Prologue.loaderIdle,
    Prologue.mmaStart, Prologue.consStart, Prologue.schedStart] at hd)
  all_goals (try split_ifs at hd)
  all_goals simp_all

/-- **A thread reaches its response load only by a successful poll at its response wait.** -/
theorem clcLoad_prev {d0 d : ThreadD} {e : Event} (h : (code L g).next d0 e = some (some d))
    (hd : d.AtClcLoad) : d0.AtClcWait ∧ ∃ m p acq sc, e.kind = .wait m p true acq sc := by
  rcases d0 with p | (l | m | s | c)
  · exact (Prologue.not_clcLoad h hd).elim
  · rcases h1 : Loader.next L g l e with _ | _ | l'
    all_goals simp [code, h1] at h
    subst h
    exact Loader.clcLoad_prev h1 hd
  · rcases h1 : Mma.next L g m e with _ | _ | l'
    all_goals simp [code, h1] at h
    subst h
    exact Mma.clcLoad_prev h1 hd
  · rcases h1 : Scheduler.next L g s e with _ | _ | l'
    all_goals simp [code, h1] at h
    subst h
    exact Scheduler.clcLoad_prev h1 hd
  · rcases h1 : Consumer.next L g c e with _ | _ | l'
    all_goals simp [code, h1] at h
    subst h
    exact Consumer.clcLoad_prev h1 hd

/-- **A read follows a successful response poll**, unless it is the read of the Tensor Memory
base word. -/
theorem read_poll_fact {X : Execution} (hpre : Pre P L mem0)
    (hX : Consistent L kernel Prod mem0 X) {k : Nat} {e : Event} {d : ThreadD} {a : Acc}
    {bs : List (Option Byte)} (hg : g < L.threads) (he : X.get (g, k) = some e)
    (hσ : V5.Frame.stateAt (code L) X g k = some (some d)) (hk : e.kind = .rd a bs) :
    a.loc = ⟨.shared, g / L.block, L.sharedBase⟩ ∨
      (0 < k ∧ ∃ pc p acq sc, X.get (g, k - 1) =
        some ⟨pc, .wait (Bar.loc L (g / L.block) ⟨.clc, 0, true⟩) p true acq sc⟩) := by
  obtain ⟨_, hfo⟩ := (V5.Frame.trace (fun _ => sound hpre) hX hg).fired_at he hσ
  obtain ⟨t, ins, hat, -, hc, hf⟩ := SiteMachine.fired_site (sound hpre hg) hfo (.inl rfl)
  have hn := read_kind hc hf hk
  have hd : d.AtClcLoad ∨ a.loc = ⟨.shared, g / L.block, L.sharedBase⟩ := by
    rcases d with p | (l | m | s | c)
    · cases hs : p.site <;> simp [nextKind, prologueKind, hs] at hn
    · left; cases hs : l.site <;> simp [nextKind, loaderKind, hs, ThreadD.AtClcLoad] at hn ⊢
    · left; cases hs : m.site <;> simp [nextKind, mmaKind, hs, ThreadD.AtClcLoad] at hn ⊢
    · left; cases hs : s.site <;> simp [nextKind, schedKind, hs, ThreadD.AtClcLoad] at hn ⊢
    · have hl : c.site = .clcLoad ∨ c.site = .ldBase := by
        cases hs : c.site <;> simp [nextKind, consKind, hs] at hn ⊢
      rcases hl with hl | hl
      · exact .inl hl
      · exact .inr (Consumer.ldBase_read hpre hl hat hc hf a bs hk).1
  rcases hd with hd | hd
  swap
  · exact .inl hd
  right
  rcases k with _ | k
  · rw [stateAt_zero] at hσ
    cases hσ
    exact hd.elim
  have hk' : k < (X.tr g).length := by
    have := len_of_get he
    simp only at this
    omega
  obtain ⟨e', he'⟩ : ∃ e', (X.tr g)[k]? = some e' := ⟨_, List.getElem?_eq_getElem hk'⟩
  rw [V5.Frame.stateAt_succ he'] at hσ
  rcases hσk : V5.Frame.stateAt (code L) X g k with _ | _ | d0
  · rw [hσk] at hσ; cases hσ
  · rw [hσk] at hσ; cases hσ
  rw [hσk] at hσ
  obtain ⟨hw, m0, p, acq, sc, hkw⟩ := clcLoad_prev hσ hd
  obtain ⟨t0, ins0, o0, hat0, hinv0, hc0, hf0⟩ :=
    V5.Frame.fired_site (fun _ => sound hpre) hX he' hσk (.inl rfl)
  obtain ⟨ok, acq', sc', rfl⟩ := clc_event hpre hinv0 hw hat0 hc0 hf0
  simp only at hkw
  obtain ⟨-, -, rfl, -, -⟩ := hkw
  exact ⟨by omega, _, _, _, _, he'⟩
end
end PTX.Kernels.Fp16Gemm8192.Proof

/-! ## ProgressFacts -/
namespace PTX.Kernels.Fp16Gemm8192.Proof
open PTX PTX.Proof PTX.V5 PTX.V5.Core PTX.V5.Domain
noncomputable section
set_option maxRecDepth 100000
/-- A loader at a slot's empty wait after its whole trace can poll that slot's empty barrier,
succeeding or failing; after a failed poll it is still at that wait. -/
theorem loader_poll {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat} {X : Execution}
    (hpre : Pre P L mem0) (hg : g < L.threads) {l : Loader.D} {b : Fin 8} {t : TState}
    (hσ : (code L g).toMachine.after (some (code L g).init) (X.tr g) =
      some (some (.inr (.loader l))))
    (hs : l.site = .wait b) (hr : Run kernel Prod L g {} (X.tr g) (some t)) (ok : Bool) :
    ∃ t1 u sc, Relation.ReflTransGen (Tau kernel Prod L g) t t1 ∧
      EStep kernel Prod L g t1 ⟨(Loader.Site.wait b).pc,
        .wait (InputRing.emptyLoc L (g / L.block) (InputRing.slotOf b)) (InputRing.producerParity b)
          ok true sc⟩ (some u) ∧
      (ok = false → (code L g).toMachine.after (some (code L g).init) (X.tr g ++
        [⟨(Loader.Site.wait b).pc, .wait (InputRing.emptyLoc L (g / L.block) (InputRing.slotOf b))
          (InputRing.producerParity b) false true sc⟩]) = some (some (.inr (.loader l)))) := by
  obtain ⟨t1, hl, hgood⟩ := SiteMachine.end_good (sound hpre hg) hr hσ
  have hat := hgood.1
  have hinv := hgood.2
  have hpc : (code L g).pc (.inr (.loader l)) = (Loader.Site.wait b).pc := by
    show l.site.pc = _
    rw [hs]
  have hout := SiteMachine.out_eq_of (sound hpre hg) hgood
  have hc : kernel.code[l.site.pc]? = some ⟨none, .mbarWait (Loader.waitPred b)
      (Loader.waitBase b) 0 (.reg (Loader.waitPar b)) true .cta⟩ := by
    rw [hs]; exact Loader.code_wait_ops b
  rw [SiteMachine.tmpl, hpc, Loader.code_wait_ops b] at hout
  dsimp only at hout
  have htpc : t1.pc = l.site.pc := hat.1
  rcases mbarWait_tmpl (A := Prod) (L := L) (g := g) (t := t1) (p' := Loader.waitPred b)
      (b := Loader.waitBase b) (off := 0) (par := .reg (Loader.waitPar b)) (acq := true)
      (sc := .cta) with ⟨f, hw⟩ | ⟨m0, q, k, acq', sc', hw⟩
  · exfalso
    have hf : Fires l.site.pc (eventTmpl Prod L g t1 (.mbarWait (Loader.waitPred b)
        (Loader.waitBase b) 0 (.reg (Loader.waitPar b)) true .cta)) ⟨l.site.pc, .ub f⟩ none := by
      rw [hw]; exact ⟨rfl, rfl⟩
    obtain ⟨ok', acq0, sc0, he⟩ := Loader.wait_event hpre b hs hat hc hf
    cases he
  · have hf : Fires l.site.pc (eventTmpl Prod L g t1 (.mbarWait (Loader.waitPred b)
        (Loader.waitBase b) 0 (.reg (Loader.waitPar b)) true .cta))
        ⟨l.site.pc, .wait m0 q ok acq' sc'⟩ (some (k ok)) := by
      rw [hw]; exact ⟨ok, rfl, rfl⟩
    obtain ⟨ok', acq0, sc0, he⟩ := Loader.wait_event hpre b hs hat hc hf
    simp only [Event.mk.injEq, Kind.wait.injEq] at he
    obtain ⟨-, rfl, rfl, -, -, -⟩ := he
    obtain ⟨p1, b1, o1, q1, s1, hop, -⟩ := fires_wait_flags hf rfl
    simp only [Op.mbarWait.injEq] at hop
    obtain ⟨-, -, -, -, rfl, -⟩ := hop
    refine ⟨t1, k ok, sc', hl, ⟨.wait (InputRing.emptyLoc L (g / L.block) (InputRing.slotOf b))
      (InputRing.producerParity b) k true sc', hout.trans (by rw [hw]), ?_⟩, ?_⟩
    · rw [htpc, hs]
      exact ⟨ok, rfl, rfl⟩
    · intro hok
      subst hok
      have hn : Loader.next L g l ⟨(Loader.Site.wait b).pc, .wait
          (InputRing.emptyLoc L (g / L.block) (InputRing.slotOf b))
          (InputRing.producerParity b) false true sc'⟩ = some (some l) := by
        obtain ⟨site, m, n, q, cp, r, x⟩ := l
        simp only at hs
        subst hs
        simp [Loader.next]
      rw [Machine.after_snoc (code L g).toMachine (some (code L g).init) (X.tr g), hσ]
      simp [SiteMachine.toMachine, code, hn]

/-- The kernel's Tensor Core commits are at the commit pcs (decided on the code). -/
private def commitPcs : List Nat :=
  [Ref.refPcs.mmaPc (.commit 0), Ref.refPcs.mmaPc (.commit 1),
   Ref.refPcs.mmaPc (.commit 2), Ref.refPcs.mmaPc (.commit 3), Ref.refPcs.mmaPc .accCommit]

private theorem kernel_tcCommit_pcs : OpPcs kernel.code commitOp commitPcs = true :=
  OpPcsFast.opPcs (by decide +kernel)

private theorem pf_ret_pcs :
    OpPcs kernel.code (fun op => match op with | .ret | .exit => true | _ => false)
      [Ref.refPcs.loaderPc .exit] = true :=
  OpPcsFast.opPcs (by decide +kernel)

/-- A Tensor Core commit is fired at an MMA thread's commit site or accumulator commit site. -/
theorem commit_role {L : Launch} {g : Nat} {d : ThreadD} {t : TState} {ins : Instr} {e : Event}
    {o : Option TState}
    (hat : (code L g).AtD d t) (hc : kernel.code[(code L g).pc d]? = some ins)
    (hfire : Fires ((code L g).pc d) (eventTmpl Prod L g t ins.op) e o) {sp : TcCommit.Spec}
    (hk : e.kind = .tc (.commit sp)) :
    ∃ m : Mma.D, d = .inr (.mma m) ∧ ((∃ s0, m.site = .commit s0) ∨ m.site = .accCommit) := by
  have hcm : commitOp ins.op = true := by
    cases h : commitOp ins.op
    · exact absurd hk (notCommit_of_commitOp h hfire sp)
    · rfl
  have hp : (code L g).pc d ∈ commitPcs := OpPcs.mem kernel_tcCommit_pcs hc hcm
  rcases d with p | (l | m | sd | cs)
  · exact absurd hk (Prologue.notCommit_fires p.site hc hfire sp)
  · exfalso
    obtain ⟨site, mm, n, q, cp, r, x⟩ := l
    change Ref.refPcs.loaderPc site ∈ commitPcs at hp
    cases site <;> (exfalso; clear * - hp; revert hp; decide +revert)
  · obtain ⟨site, w, q, fp, ap, cp, r, x⟩ := m
    by_cases hs : site.commits = false
    · exact absurd hk (Mma.notCommit_fires site hs hc hfire sp)
    · have hs' : site.commits = true := by simpa using hs
      cases site with
      | commit s0 => exact ⟨⟨.commit s0, w, q, fp, ap, cp, r, x⟩, rfl, Or.inl ⟨s0, rfl⟩⟩
      | accCommit => exact ⟨⟨.accCommit, w, q, fp, ap, cp, r, x⟩, rfl, Or.inr rfl⟩
      | _ => simp [Mma.Site.commits] at hs'
  · exfalso
    obtain ⟨site, ap, cp, r, x⟩ := sd
    change Ref.refPcs.schedPc site ∈ commitPcs at hp
    cases site <;> (exfalso; clear * - hp; revert hp; decide +revert)
  · exfalso
    obtain ⟨site, mm, n, m', n', cp, ap, resp, x, acc, base⟩ := cs
    change Ref.refPcs.consPc site ∈ commitPcs at hp
    cases site <;> (exfalso; clear * - hp; revert hp; decide +revert)

/-- A commit to slot `s`'s input empty barrier by an MMA thread of a leader CTA: its target at
rank `r < 2` is the same slot's barrier in the cluster's CTA `r`. -/
theorem commit_ranks_fact {P : Params} {L : Launch} {mem0 : Mem0} {g k : Nat} {X : Execution}
    {e : Event} {d : ThreadD} {sp : TcCommit.Spec}
    (hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X) (hg : g < L.threads) (s : Fin 4)
    (rank : Fin 16) (he : X.get (g, k) = some e)
    (hσ : (code L g).toMachine.after (some (code L g).init) ((X.tr g).take k) = some (some d))
    (hk : e.kind = .tc (.commit sp)) (hm : sp.mbar = inputEmpty L (g / L.block) s) (hr : rank.val <
      2) :
    TcCommit.target sp rank = some (inputEmpty L (g / L.block + rank.val) s) := by
  have htr := V5.Frame.trace (fun _ => sound hpre) hX hg
  obtain ⟨t, ins, o, hat, hinv, hc, hfire⟩ :=
    V5.Frame.fired_site (fun _ => sound hpre) hX he hσ (.inl rfl)
  obtain ⟨m, rfl, hsite⟩ := commit_role hat hc hfire hk
  rcases hsite with ⟨s0, hs0⟩ | hacc
  · obtain rfl := Mma.commit_event hpre hg s0 hs0 hat hc hfire
    have hsp : Mma.commitSpec L g s0 = sp := TcKind.commit.inj (Kind.tc.inj hk)
    subst hsp
    have hlead : Mma.Lead L g m := hinv.2.2
    have heven : g / L.block % 2 = 0 := by
      rcases hlead with h | h | h | h <;> first | exact h | simp [hs0] at h
    have hs0v : s0.val = s.val := by
      have h1 := congrArg Loc.addr hm
      simp [Mma.commitSpec, inputEmpty, Bar.loc, Bar.off] at h1
      omega
    obtain rfl : s0 = s := Fin.ext hs0v
    have hev2 : g / L.block / 2 * 2 = g / L.block := by omega
    have hcond : rank.val < (Mma.commitSpec L g s0).clusterSize ∧
        (Mma.commitSpec L g s0).mask.toNat / 2 ^ rank.val % 2 = 1 := by
      have : rank.val = 0 ∨ rank.val = 1 := by omega
      rcases this with h | h <;> simp [Mma.commitSpec, h]
    unfold TcCommit.target
    simp only [hcond.1, hcond.2, and_self, ↓reduceIte]
    simp [Mma.commitSpec, inputEmpty, Bar.loc, Bar.off, hev2, Nat.add_assoc]
  · exfalso
    obtain ⟨sp', hk', hmb⟩ := Mma.accCommit_event hpre hg hacc hat hc hfire
    subst hk'
    have hsp : sp' = sp := TcKind.commit.inj (Kind.tc.inj hk)
    subst hsp
    have h1 := congrArg Loc.addr (hmb.symm.trans hm)
    simp [inputEmpty, Bar.loc, Bar.off] at h1
    have := s.isLt
    omega

/-- An exit event fired at a role's exit site leads to no machine state. -/
theorem exit_role_next {L : Launch} {g : Nat} {d : ThreadD} {t : TState} {ins : Instr} {e : Event}
    {o : Option TState} (_hat : (code L g).AtD d t) (hc : kernel.code[(code L g).pc d]? = some ins)
    (hfire : Fires ((code L g).pc d) (eventTmpl Prod L g t ins.op) e o) (hk : e.kind = .exit) :
    (code L g).next d e = none := by
  have hp : (code L g).pc d ∈ [Ref.refPcs.loaderPc .exit] :=
    OpPcs.mem pf_ret_pcs hc (by rcases fires_exit_op hfire hk with h | h <;> simp [h])
  rcases d with p | (l | m | sd | cs)
  · exfalso
    obtain ⟨site, w⟩ := p
    change Ref.refPcs.proPc site ∈ [Ref.refPcs.loaderPc .exit] at hp
    cases site <;> (clear * - hp; revert hp; decide +revert)
  · obtain ⟨site, mm, n, q, cp, r, x⟩ := l
    have hsite : site = .exit := by
      change Ref.refPcs.loaderPc site ∈ [Ref.refPcs.loaderPc .exit] at hp
      cases site <;> first | rfl | (exfalso; clear * - hp; revert hp; decide +revert)
    subst hsite
    simp [code, Loader.next]
  · obtain ⟨site, w, q, fp, ap, cp, r, x⟩ := m
    have hsite : site = .exit := by
      change Ref.refPcs.mmaPc site ∈ [Ref.refPcs.loaderPc .exit] at hp
      cases site <;> first | rfl | (exfalso; clear * - hp; revert hp; decide +revert)
    subst hsite
    simp [code, Mma.next]
  · obtain ⟨site, ap, cp, r, x⟩ := sd
    have hsite : site = .exit := by
      change Ref.refPcs.schedPc site ∈ [Ref.refPcs.loaderPc .exit] at hp
      cases site <;> first | rfl | (exfalso; clear * - hp; revert hp; decide +revert)
    subst hsite
    simp [code, Scheduler.next]
  · obtain ⟨site, mm, n, m', n', cp, ap, resp, x, acc, base⟩ := cs
    have hsite : site = .exit := by
      change Ref.refPcs.consPc site ∈ [Ref.refPcs.loaderPc .exit] at hp
      cases site <;> first | rfl | (exfalso; clear * - hp; revert hp; decide +revert)
    subst hsite
    simp [code, Consumer.next]

/-- A thread that exited has no machine state: its last event is an exit, which leads to none. -/
theorem exited_state_fact {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat} {X : Execution}
    {pc : Nat} (hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X)
    (hg : g < L.threads) (hl : (X.tr g).getLast? = some ⟨pc, .exit⟩) :
    V5.Frame.stateAt (code L) X g (X.tr g).length = none := by
  obtain ⟨pre, hpe⟩ := List.getLast?_eq_some_iff.mp hl
  have htr := V5.Frame.trace (fun _ => sound hpre) hX hg
  have hta : (code L g).toMachine.after (some (code L g).init) ((X.tr g).take pre.length) =
      (code L g).toMachine.after (some (code L g).init) pre := by
    rw [hpe, List.take_left' rfl]
  show (code L g).toMachine.after (some (code L g).init) ((X.tr g).take (X.tr g).length) = none
  rw [List.take_length, hpe, Machine.after_snoc (code L g).toMachine (some (code L g).init) pre
    ⟨pc, .exit⟩]
  cases ha : (code L g).toMachine.after (some (code L g).init) pre with
  | none => rfl
  | some τ =>
    rcases τ with _ | d'
    · exact absurd (hta.trans ha) (tracked hpre hX g pre.length hg)
    · have hj : (X.tr g)[pre.length]? = some ⟨pc, .exit⟩ := by rw [hpe]; simp
      have hta' : (code L g).toMachine.after (some (code L g).init)
          ((X.tr g).take pre.length) = some (some d') := hta.trans ha
      obtain ⟨o, hf⟩ := htr.fired_at hj hta'
      obtain ⟨t, ins, hat, -, hc, hfire⟩ := SiteMachine.fired_site (sound hpre hg) hf (.inl rfl)
      exact exit_role_next hat hc hfire rfl
end
end PTX.Kernels.Fp16Gemm8192.Proof

/-! ## AccCommitRanks -/
namespace PTX.Kernels.Fp16Gemm8192.Proof
open PTX PTX.Proof PTX.V5 PTX.V5.Core PTX.V5.Domain
noncomputable section
set_option maxRecDepth 100000
/-- An accumulator commit of an MMA thread `g` of a leader CTA, to the accumulator-full barrier of
buffer `j`, targets that barrier in CTA `g / L.block + r` at rank `r < 2`. -/
theorem acc_commit_ranks_fact {P : Params} {L : Launch} {mem0 : Mem0} {g k : Nat} {X : Execution}
    {e : Event} {d : ThreadD} {sp : TcCommit.Spec} {j : Fin 2}
    (hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X) (hg : g < L.threads)
    (rank : Fin 16) (he : X.get (g, k) = some e)
    (hσ : (code L g).toMachine.after (some (code L g).init) ((X.tr g).take k) = some (some d))
    (hk : e.kind = .tc (.commit sp)) (hm : sp.mbar = Bar.loc L (g / L.block) ⟨.acc, j.val, true⟩)
    (hr : rank.val < 2) :
    TcCommit.target sp rank = some (Bar.loc L (g / L.block + rank.val) ⟨.acc, j.val, true⟩) := by
  obtain ⟨t, ins, o, hat, hinv, hc, hfire⟩ :=
    V5.Frame.fired_site (fun _ => sound hpre) hX he hσ (.inl rfl)
  obtain ⟨m, rfl, hsite⟩ := commit_role hat hc hfire hk
  rcases hsite with ⟨s0, hs0⟩ | hacc
  · -- an input commit targets an input empty barrier, never the accumulator-full barrier
    obtain rfl := Mma.commit_event hpre hg s0 hs0 hat hc hfire
    have hsp : Mma.commitSpec L g s0 = sp := TcKind.commit.inj (Kind.tc.inj hk)
    subst hsp
    exfalso
    have h1 := congrArg Loc.addr hm
    simp [Mma.commitSpec, Bar.loc, Bar.off] at h1
    have := s0.isLt
    have := j.isLt
    omega
  · -- the accumulator commit: its specification is `accSpec` of the thread's warp
    obtain rfl := Mma.accCommit_spec hpre hg hacc hat hc hfire
    have hsp : Mma.accSpec L g m.w = sp := TcKind.commit.inj (Kind.tc.inj hk)
    subst hsp
    have hjw : m.w % 2 = j.val := by
      have h1 := congrArg Loc.addr hm
      simp [Mma.accSpec, Bar.loc, Bar.off] at h1
      have := j.isLt
      omega
    have heven : g / L.block % 2 = 0 := by
      have hlead : Mma.Lead L g m := hinv.2.2
      rcases hlead with h | h | h | h <;> first | exact h | simp [hacc] at h
    have hcond : rank.val < (Mma.accSpec L g m.w).clusterSize ∧
        (Mma.accSpec L g m.w).mask.toNat / 2 ^ rank.val % 2 = 1 := by
      have : rank.val = 0 ∨ rank.val = 1 := by omega
      rcases this with h | h <;> simp [Mma.accSpec, h]
    have hev2 : g / L.block / 2 * 2 = g / L.block := by omega
    unfold TcCommit.target
    simp only [hcond.1, hcond.2, and_self, ↓reduceIte]
    simp [Mma.accSpec, Bar.loc, Bar.off, hjw, hev2, Nat.add_assoc]
    try omega
end
end PTX.Kernels.Fp16Gemm8192.Proof

/-! ## TcSpecs -/
namespace PTX.Kernels.Fp16Gemm8192.Proof
open PTX PTX.Proof PTX.V5 PTX.V5.Core PTX.V5.Domain
noncomputable section
set_option maxRecDepth 100000
variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}
/-- An MMA writes its warp's accumulator buffer, at column `256 * (w % 2)`, unmasked. -/
theorem mma_dst_fact (hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X)
    {g k : Nat} {e : Event} {d : ThreadD} {dst : Nat} {sp : TcMma.OperandSpec} {acc : Bool}
    {mask : List Nat} (hg : g < L.threads) (he : X.get (g, k) = some e)
    (hσ : V5.Frame.stateAt (code L) X g k = some (some d)) (hk : e.kind = .tc (.mma dst sp acc
      mask)) :
    dst = 256 * (g % L.block / 32 % 2) ∧ mask = List.replicate 8 0 := by
  have htr := V5.Frame.trace (fun _ => sound hpre) hX hg
  obtain ⟨t, ins, o, hat, -, hc, hfire⟩ :=
    V5.Frame.fired_site (fun _ => sound hpre) hX he hσ (.inl rfl)
  obtain ⟨m, s, j, rfl, hs⟩ := mma_state (OpPcsFast.mem kernel_mma_pcs hc (fires_tcMma_op hfire hk))
  have he' := Mma.mma_event hpre hg s j hs hat hc hfire
  rw [he'] at hk
  simp only [Kind.tc.injEq, TcKind.mma.injEq] at hk
  obtain ⟨rfl, -, -, rfl⟩ := hk
  have hw := role_warp hpre hX hg k (List.getElem?_eq_some_iff.mp he).1.le _ hσ
  simp only [roleWarp] at hw
  exact ⟨by rw [hw.1], rfl⟩

/-- A commit is the MMA thread's, on a leader CTA: a slot's input commit or its accumulator
commit, both to its own CTA's barrier with the pair's mask. -/
theorem commit_spec_fact (hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X)
    {g k : Nat} {e : Event} {d : ThreadD} {sp : TcCommit.Spec} (hg : g < L.threads)
    (he : X.get (g, k) = some e) (hσ : V5.Frame.stateAt (code L) X g k = some (some d))
    (hk : e.kind = .tc (.commit sp)) :
    ∃ m : Mma.D, d = .inr (.mma m) ∧ g / L.block % 2 = 0 ∧
      ((∃ s : Fin 4, m.site = .commit s ∧
          sp = ⟨.two, ⟨.shared, g / L.block, L.sharedBase + 40 + 8 * s.val⟩, 3,
            g / L.block / 2 * 2, 2⟩) ∨
        (m.site = .accCommit ∧ sp = ⟨.two, ⟨.shared, g / L.block,
          L.sharedBase + 8 * (g % L.block / 32 % 2) + 72⟩, 3, g / L.block / 2 * 2, 2⟩)) := by
  have htr := V5.Frame.trace (fun _ => sound hpre) hX hg
  obtain ⟨t, ins, o, hat, hinv, hc, hfire⟩ :=
    V5.Frame.fired_site (fun _ => sound hpre) hX he hσ (.inl rfl)
  obtain ⟨m, rfl, hsite⟩ := commit_role hat hc hfire hk
  have hlead : Mma.Lead L g m := hinv.2.2
  refine ⟨m, rfl, ?_⟩
  rcases hsite with ⟨s0, hs0⟩ | hacc
  · obtain rfl := Mma.commit_event hpre hg s0 hs0 hat hc hfire
    have hsp : Mma.commitSpec L g s0 = sp := TcKind.commit.inj (Kind.tc.inj hk)
    subst hsp
    refine ⟨?_, .inl ⟨s0, hs0, rfl⟩⟩
    rcases hlead with h | h | h | h <;> first | exact h | simp [hs0] at h
  · obtain rfl := Mma.accCommit_spec hpre hg hacc hat hc hfire
    have hsp : Mma.accSpec L g m.w = sp := TcKind.commit.inj (Kind.tc.inj hk)
    subst hsp
    have hw := role_warp hpre hX hg k (List.getElem?_eq_some_iff.mp he).1.le _ hσ
    simp only [roleWarp] at hw
    refine ⟨?_, .inr ⟨hacc, ?_⟩⟩
    · rcases hlead with h | h | h | h <;> first | exact h | simp [hacc] at h
    · simp only [Mma.accSpec, hw.1]
end
end PTX.Kernels.Fp16Gemm8192.Proof

/-! ## WaitSpins -/
namespace PTX.Kernels.Fp16Gemm8192.Proof
open PTX PTX.Proof PTX.V5 PTX.V5.Core PTX.V5.Domain
noncomputable section
/-- Every poll of the kernel is at a listed position (decided on the code). -/
theorem kernel_poll_pcs : OpPcsFast kernel.code pollOp Ref.refMbarWaitPcs = true := by
  decide +kernel

/-- Every listed poll heads a wait loop that no branch enters, and its predicate is read nowhere
but in the loop's branch (decided on the code). -/
theorem kernel_wait_loops : waitLoopPcs kernel Ref.refMbarWaitPcs = true := by
  decide +kernel

/-- **Every successful wait of a thread is the poll of a canonical spin**: it fires from a poll
of the code, which is listed and heads a wait loop. -/
theorem wait_spins {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}
    (hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X) {g k pc : Nat} {m : Loc}
    {p : Nat} {acq : Bool} {sc : MbarScope}
    (he : X.get (g, k) = some ⟨pc, .wait m p true acq sc⟩) :
    ∃ exit, kernel.CanonicalSpin pc exit := by
  obtain ⟨d, hσ⟩ := V5.Frame.event_state (fun _ => sound hpre) hX (tracked hpre hX) he
    (fun _ _ h => by cases h)
  obtain ⟨t, ins, o, -, -, hc, hf⟩ := V5.Frame.fired_site (fun _ => sound hpre) hX he hσ (.inl rfl)
  have hpc := EventFrame.fires_source_pc hf
  simp only at hpc
  subst hpc
  by_cases hw : ∃ q b off par a s, ins.op = .mbarWait q b off par a s
  · obtain ⟨q, b, off, par, a, s, hop⟩ := hw
    exact canonicalSpin_of_waitLoopPcs kernel_poll_pcs kernel_wait_loops hc hop
  · push Not at hw
    exact absurd rfl (notWait_of_op hw hf m p true acq sc)

/-- The kernel has no `releaseOp` instruction (decided on the code). -/
theorem kernel_no_releaseOp : kernel.code.all (fun ins => !releaseOp ins.op) = true := by
  decide +kernel

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}
/-- No write event of a thread has release semantics. -/
theorem write_no_release (hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X)
    {e : EvId} {pc : Nat} {a : Acc} {bs : List Byte} (he : X.get e = some ⟨pc, .wr a bs⟩) :
    a.release = false :=
  V5.Domain.write_no_release (fun _ => sound hpre) hX (tracked hpre hX) kernel_no_releaseOp he
end
end PTX.Kernels.Fp16Gemm8192.Proof
