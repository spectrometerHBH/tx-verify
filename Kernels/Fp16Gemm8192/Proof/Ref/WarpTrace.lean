-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.Fp16Gemm8192.Proof.Contracts
public import Kernels.Fp16Gemm8192.Proof.Protocol.ClcRing.Ring
public import Kernels.Fp16Gemm8192.Proof.Ref.CodeInst
public import Kernels.Fp16Gemm8192.Proof.Ref.Machine
public import Kernels.Fp16Gemm8192.Proof.Ref.PrologueTrace
public import Kernels.Fp16Gemm8192.Proof.Rings
public import Kernels.Fp16Gemm8192.Proof.Support
public import Lemmas.V5.Frame
import Kernels.Fp16Gemm8192.Proof.Cert.Shard0
import Kernels.Fp16Gemm8192.Proof.Cert.Shard2
import Kernels.Fp16Gemm8192.Proof.Cert.Shard3
import Kernels.Fp16Gemm8192.Proof.Ref.ClcTrace
import Kernels.Fp16Gemm8192.Proof.Ref.ConsumerTmem
import Kernels.Fp16Gemm8192.Proof.Ref.MmaCounts
import Kernels.Fp16Gemm8192.Proof.Ref.RingTrace
import Kernels.Fp16Gemm8192.Proof.Ref.SchedulerTrace

public section

/-! ## WarpFire -/
namespace PTX.Kernels.Fp16Gemm8192.Proof
open PTX PTX.Proof PTX.V5 PTX.V5.Core PTX.V5.Domain
noncomputable section
variable {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat}
/-- A full-mask election's template admits every instance label and leader. -/
theorem fires_elect_any {A : List Assumption} {t : TState} {dst : Option Nat} {p : Nat}
    {mask : Opnd} {pc : Nat} {bits : BitVec 64} (hm : readBits L g t 32 mask = .ok bits)
    (hb : bits.toNat = fullMask) (inst leader : Nat) :
    ∃ u, Fires pc (eventTmpl A L g t (.warp ⟨.elect, none, [dst, some p], [], some mask⟩))
      ⟨pc, .elect fullMask inst leader⟩ (some u) := by
  have hlane : laneOf L g < 32 := Nat.mod_lt _ (by norm_num)
  have hmem : electMember bits.toNat (laneOf L g) := by
    refine ⟨hlane, ?_⟩
    have h32 : (4294967295 : Nat) = 2 ^ 32 - 1 := by norm_num
    rw [hb, fullMask, h32, Nat.testBit_two_pow_sub_one]
    exact decide_eq_true hlane
  simp only [eventTmpl, warpTmpl_elect, electTmpl, hm]
  rw [ite_eq_left hmem]
  exact ⟨_, inst, leader, by rw [hb], rfl⟩

/-- The full-mask warp barrier's template admits every instance label. -/
theorem fires_warpBar_any {A : List Assumption} {t : TState} {pc : Nat} (inst : Nat) :
    ∃ u, Fires pc (eventTmpl A L g t (.warp ⟨.barWarp, none, [], [], some (.imm (-1))⟩))
      ⟨pc, .warpBar fullMask inst⟩ (some u) := by
  have hlane : laneOf L g < 32 := Nat.mod_lt _ (by norm_num)
  have hb : (truncBits 32 (BitVec.ofInt 64 (-1))).toNat = fullMask := by decide
  have hmem : electMember (truncBits 32 (BitVec.ofInt 64 (-1))).toNat (laneOf L g) := by
    refine ⟨hlane, ?_⟩
    have h32 : (4294967295 : Nat) = 2 ^ 32 - 1 := by norm_num
    rw [hb, fullMask, h32, Nat.testBit_two_pow_sub_one]
    exact decide_eq_true hlane
  simp only [eventTmpl, warpTmpl_barWarp, warpBarTmpl, readBits, pure, Except.pure]
  rw [ite_eq_left hmem]
  exact ⟨_, inst, by rw [hb], rfl⟩

/-- **A thread at a collective site can perform it**: after local steps from the end of its run,
every event of the site is a step of the thread. -/
theorem coll_fire_thm (hpre : Pre P L mem0) (hg : g < L.threads) {es : List Event} {d : ThreadD}
    {t : TState} {s : CollSite}
    (hσ : (code L g).toMachine.after (some (code L g).init) es = some (some d))
    (hs : d.coll = some s) (hr : Run kernel Prod L g {} es (some t)) :
    ∃ t1, Relation.ReflTransGen (Tau kernel Prod L g) t t1 ∧
      ∀ e, s.Fires L g e → ∃ u, EStep kernel Prod L g t1 e (some u) := by
  obtain ⟨t1, hl, hgood⟩ := SiteMachine.end_good (sound hpre hg) hr hσ
  have hout := SiteMachine.out_eq_of (sound hpre hg) hgood
  have hat := hgood.1
  refine ⟨t1, hl, fun e he => ?_⟩
  rcases d with ⟨site, w⟩ | (l | ⟨site, w', q, fp, ap, cp, r, x⟩ | ⟨site, ap, cp, r, x⟩ | c)
  · cases site <;> simp only [ThreadD.coll, reduceCtorEq, Option.some.injEq] at hs <;> subst hs
    · obtain ⟨recv, ok, rfl⟩ := he
      have hr9 : t1.regs 55 = some (PTX.V5.Core.b32 (g % L.block / 32)) := by
        have hreg : Prologue.regShflVal = 55 := by decide +kernel
        rw [← hreg]; exact hat.2.2.2.2.2.2.2.2
      have hb : L.block % 32 = 0 := by rw [hpre.block]
      have hpc : t1.pc = Prologue.Site.shfl.pc := hat.1
      have hc := Cert.Shard0.code_shfl_0
      change kernel.code[(code L g).pc (.inl ⟨.shfl, w⟩)]? = _ at hc
      have hu : ∃ u, Fires t1.pc ((code L g).tmpl (some (.inl ⟨.shfl, w⟩)) t1)
          ⟨CollSite.shfl.pc, .shfl .idx (PTX.V5.Core.b32 (g % L.block / 32)) 0 31 recv ok⟩
          (some u) := by
        simp only [SiteMachine.tmpl, hc, Cert.Shard0.instr_shfl_0, eventTmpl, warpTmpl_shfl_idx,
          shflTmpl,
          readBits, readValue, readReg, hr9, PTX.V5.Core.b32, Value.bytes, hb, pure, Except.pure]
        rw [ite_eq_left (by decide), ite_eq_left trivial,
          show (truncBits 32 (BitVec.ofInt 64 0)).toNat = 0 by decide,
          show (truncBits 32 (BitVec.ofInt 64 31)).toNat = 31 by decide]
        rw [hpc]
        exact ⟨_, recv, ok, rfl, rfl⟩
      obtain ⟨u, hu⟩ := hu
      exact ⟨u, _, hout, hu⟩
    · obtain ⟨inst, leader, rfl⟩ := he
      have hm : readBits L g t1 32 (.reg 57) = .ok (BitVec.ofNat 64 4294967295) := by
        have hreg : Prologue.regElectMask = 57 := by decide +kernel
        have h57 : t1.regs 57 = some (PTX.V5.Core.b32 4294967295) := by
          rw [← hreg]; exact hat.2.2.2.2.2.2.2.2.2.2
        exact readBits_b32 h57 (by decide)
      obtain ⟨u, hu⟩ := fires_elect_any (A := Prod) (dst := none) (p := 976)
        (pc := t1.pc) hm (by decide) inst leader
      refine ⟨u, _, hout, ?_⟩
      have hpc : t1.pc = Prologue.Site.elect.pc := hat.1
      have hc := Cert.Shard0.code_elect_0
      change kernel.code[(code L g).pc (.inl ⟨.elect, w⟩)]? = _ at hc
      simp only [SiteMachine.tmpl, hc, hpc] at hu ⊢
      exact hu
    · obtain ⟨inst, rfl⟩ := he
      obtain ⟨u, hu⟩ := fires_warpBar_any (A := Prod) (L := L) (g := g) (t := t1) (pc := t1.pc) inst
      refine ⟨u, _, hout, ?_⟩
      have hpc : t1.pc = Prologue.Site.warpBar.pc := hat.1
      have hc := Cert.Shard0.code_bar_0
      change kernel.code[(code L g).pc (.inl ⟨.warpBar, w⟩)]? = _ at hc
      simp only [SiteMachine.tmpl, hc, hpc] at hu ⊢
      exact hu
    · obtain ⟨inst, leader, rfl⟩ := he
      have hm : readBits L g t1 32 (.reg 649) = .ok (BitVec.ofNat 64 4294967295) := by
        have hreg : Prologue.regRoleElectMask = 649 := by decide +kernel
        have h649 : t1.regs 649 = some (PTX.V5.Core.b32 4294967295) := by
          rw [← hreg]; exact hat.2.2.2.2.2.2.2.2.2.2.2
        exact readBits_b32 h649 (by decide)
      obtain ⟨u, hu⟩ := fires_elect_any (A := Prod) (dst := none) (p := 977)
        (pc := t1.pc) hm (by decide) inst leader
      refine ⟨u, _, hout, ?_⟩
      have hpc : t1.pc = Prologue.Site.roleElect.pc := hat.1
      have hc := Cert.Shard0.code_elect_1
      change kernel.code[(code L g).pc (.inl ⟨.roleElect, w⟩)]? = _ at hc
      simp only [SiteMachine.tmpl, hc, hpc] at hu ⊢
      exact hu
  · simp [ThreadD.coll] at hs
  · cases site <;> simp only [ThreadD.coll, reduceCtorEq, Option.some.injEq] at hs
    subst hs
    obtain ⟨inst, leader, rfl⟩ := he
    have hm : readBits L g t1 32 (.reg 836) = .ok (BitVec.ofNat 64 4294967295) :=
      readBits_b32 hat.2.2.2.2.2.2 (by decide)
    obtain ⟨u, hu⟩ := fires_elect_any (A := Prod) (dst := none) (p := 1000)
      (pc := t1.pc) hm (by decide) inst leader
    refine ⟨u, _, hout, ?_⟩
    have hpc : t1.pc = Mma.Site.elect.pc := hat.1
    have hc := Cert.Shard3.code_elect_3
    change kernel.code[(code L g).pc (.inr (.mma ⟨.elect, w', q, fp, ap, cp, r, x⟩))]? = _ at hc
    simp only [SiteMachine.tmpl, hc, hpc] at hu ⊢
    exact hu
  · cases site <;> simp only [ThreadD.coll, reduceCtorEq, Option.some.injEq] at hs
    subst hs
    obtain ⟨inst, leader, rfl⟩ := he
    have hm : readBits L g t1 32 (.reg 630) = .ok (BitVec.ofNat 64 4294967295) :=
      readBits_b32 hat.2.2.2.2.2.1 (by decide)
    obtain ⟨u, hu⟩ := fires_elect_any (A := Prod) (dst := none) (p := 994)
      (pc := t1.pc) hm (by decide) inst leader
    refine ⟨u, _, hout, ?_⟩
    have hpc : t1.pc = Scheduler.Site.elect.pc := hat.1
    have hc := Cert.Shard2.code_elect_2
    change kernel.code[(code L g).pc (.inr (.sched ⟨.elect, ap, cp, r, x⟩))]? = _ at hc
    simp only [SiteMachine.tmpl, hc, hpc] at hu ⊢
    exact hu
  · simp [ThreadD.coll] at hs
end
end PTX.Kernels.Fp16Gemm8192.Proof

/-! ## WarpStage -/
namespace PTX.Kernels.Fp16Gemm8192.Proof
open PTX PTX.Proof PTX.V5 PTX.V5.Core PTX.V5.Domain
noncomputable section
/-! ## Warp barrier events of instructions that are not warp barriers -/
/-- A template that is not a warp barrier. -/
@[expose]
def NotWarpBar : Tmpl → Prop
  | .warpBar .. => False
  | _ => True

theorem fires_notWarpBar {pc : Nat} {m : Tmpl} {e : Event} {o : Option TState}
    (hm : NotWarpBar m) (hf : Fires pc m e o) : ∀ mask inst, e.kind ≠ .warpBar mask inst := by
  intro mask inst he
  obtain ⟨pe, ke⟩ := e
  cases m <;> simp only [NotWarpBar] at hm <;> simp only [Fires] at hf <;> aesop

theorem ofExec_notWarpBar {r : Exec Tmpl} (h : PTX.EventFrame.AllOk NotWarpBar r) :
    NotWarpBar (ofExec r) := by
  cases r with
  | error => trivial
  | ok m => exact h

theorem widen_notWarpBar {A : List Assumption} {site : Nat} {m : Tmpl} (h : NotWarpBar m) :
    NotWarpBar (widenMbarScope A site m) := by
  unfold widenMbarScope
  split
  · cases m
    all_goals try exact h
    case arrive m tx t count release scope =>
      cases release <;> cases scope <;> exact trivial
    case wait m parity k acquire scope =>
      cases acquire <;> cases scope <;> exact trivial
  · exact h

/-- Every instruction other than a warp barrier fires no warp barrier event. -/
theorem eventTmpl_notWarpBar {A : List Assumption} {L : Launch} {g : Nat} {t : TState} {op : Op}
    (hop : ∀ w : WarpInstr, op = .warp w → w.kind ≠ .barWarp) :
    NotWarpBar (eventTmpl A L g t op) := by
  have hclass : opEventClass op ≠ .warpBar := by
    cases op <;> simp [opEventClass]
    case mem a => cases a.kind <;> simp
    case warp w =>
      have hw := hop w rfl
      cases h : w.kind <;> simp_all
      rename_i mode _
      cases mode <;> simp
    case fence f => cases f <;> simp
  generalize hm : eventTmpl A L g t op = m
  cases m <;> try trivial
  case warpBar mask u =>
    have hf : Fires 0 (eventTmpl A L g t op) ⟨0, .warpBar mask 0⟩ (some u) := by
      rw [hm]
      exact ⟨0, rfl, rfl⟩
    have hc := fires_eventClass hf
    cases h : opEventClass op <;> simp [h, EventInClass] at hc hclass

theorem fires_notWarpBar_op {A : List Assumption} {L : Launch} {g : Nat} {t : TState} {op : Op}
    {pc : Nat} {e : Event} {o : Option TState}
    (hop : ∀ w : WarpInstr, op = .warp w → w.kind ≠ .barWarp)
    (hf : Fires pc (eventTmpl A L g t op) e o) : ∀ mask inst, e.kind ≠ .warpBar mask inst :=
  fires_notWarpBar (eventTmpl_notWarpBar hop) hf

private def isBarWarpOp : Op → Bool
  | .warp w => decide (w.kind = .barWarp)
  | _ => false

private theorem pro_notWarpBar_all : ∀ s : Prologue.Site,
    s ≠ .warpBar →
      (kernel.code[Ref.refPcs.proPc s]?).all (fun ins => !isBarWarpOp ins.op) = true := by
  decide +kernel

/-- The prologue sites other than the warp barrier are not warp barriers. -/
theorem Prologue.notWarpBar_site {s : Prologue.Site} (hs : s ≠ .warpBar) {ins : Instr}
    (hc : kernel.code[s.pc]? = some ins) :
    ∀ w : WarpInstr, ins.op = .warp w → w.kind ≠ .barWarp := by
  intro w h hkind
  have hall := pro_notWarpBar_all s hs
  change kernel.code[Ref.refPcs.proPc s]? = some ins at hc
  simp [hc, h, isBarWarpOp, hkind] at hall

/-- The warp barrier fires a full-mask warp barrier event. -/
theorem fires_warpBar_full {A : List Assumption} {L : Launch} {g : Nat} {t : TState} {pc : Nat}
    {e : Event} {o : Option TState}
    (hf : Fires pc (eventTmpl A L g t (.warp ⟨.barWarp, none, [], [], some (.imm (-1))⟩)) e o) :
    ∃ inst, e = ⟨pc, .warpBar fullMask inst⟩ := by
  have hlane : laneOf L g < 32 := Nat.mod_lt _ (by norm_num)
  have hb : (truncBits 32 (BitVec.ofInt 64 (-1))).toNat = fullMask := by decide
  have hmem : electMember (truncBits 32 (BitVec.ofInt 64 (-1))).toNat (laneOf L g) := by
    refine ⟨hlane, ?_⟩
    have h32 : (4294967295 : Nat) = 2 ^ 32 - 1 := by norm_num
    rw [hb, fullMask, h32, Nat.testBit_two_pow_sub_one]
    exact decide_eq_true hlane
  simp only [eventTmpl, warpTmpl_barWarp, warpBarTmpl, readBits, pure, Except.pure] at hf
  rw [ite_eq_left hmem] at hf
  obtain ⟨inst, rfl, -⟩ := hf
  exact ⟨inst, by rw [hb]⟩

/-- Lane 0's address store fires a write, unless it is undefined behaviour. -/
theorem fires_tcAlloc_wr {A : List Assumption} {L : Launch} {g : Nat} {t : TState}
    {group : CtaGroup} {base : Nat} {off : Int} {nc : Opnd} {pc : Nat} {e : Event}
    {o : Option TState} (hs : t.sub = 1)
    (hf : Fires pc (eventTmpl A L g t (.tcAlloc group base off nc)) e o)
    (hnu : ∀ f, e ≠ ⟨pc, .ub f⟩) : ∃ a bs, e = ⟨pc, .wr a bs⟩ := by
  simp only [eventTmpl, tcTmpl] at hf
  cases hd : effAddr L g t .shared base off with
  | error f =>
    simp [ofExec, hd, bind, Except.bind, throw, throwThe, MonadExceptOf.throw, Fires] at hf
    split_ifs at hf <;> simp at hf <;> exact absurd hf.1 (hnu _)
  | ok dst =>
    cases hn : readBits L g t 32 nc with
    | error f =>
      simp [ofExec, hd, hn, bind, Except.bind, throw, throwThe, MonadExceptOf.throw, Fires] at hf
      split_ifs at hf <;> simp at hf <;> exact absurd hf.1 (hnu _)
    | ok n =>
      simp [ofExec, hd, hn, hs, bind, Except.bind, pure, Except.pure, throw, throwThe,
        MonadExceptOf.throw] at hf
      split_ifs at hf
      all_goals first
        | (simp only [Fires] at hf; obtain ⟨_, -, he, -⟩ := hf; exact ⟨_, _, he⟩)
        | (simp only [Fires] at hf; exact absurd hf.1 (hnu _))
end
end PTX.Kernels.Fp16Gemm8192.Proof

/-! ## WarpPro -/
namespace PTX.Kernels.Fp16Gemm8192.Proof
open PTX PTX.Proof PTX.V5 PTX.V5.Core PTX.V5.Domain Prologue
noncomputable section
set_option maxRecDepth 100000
variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution} {g : Nat}
/-- The index of warp 0's warp barrier. -/
@[expose]
def wbIdx (L : Launch) (g : Nat) : Nat := index L g ⟨.warpBar, 0⟩

/-- Warp 0's prologue states up to the warp barrier: the warp barrier at its index, and the earlier
sites, of time at most 42. -/
theorem w0_site {p : D} (hw : p.site ≠ .shfl → p.w = 0) (hc : Canon L g p)
    (hle : index L g p ≤ wbIdx L g) :
    (index L g p = wbIdx L g → p.site = .warpBar) ∧
      (index L g p < wbIdx L g → p.site.vtime + 2 ≤ 44) := by
  obtain ⟨site, w⟩ := p
  obtain ⟨-, hinit, hwrite, hset, hrole⟩ := hc
  simp only at hw hinit hwrite hset hrole
  cases site with
  | shfl => simp [Prologue.index, wbIdx, Site.vtime]; cases first L g <;> simp
  | elect => simp [Prologue.index, wbIdx, Site.vtime]; cases first L g <;> simp
  | init i =>
    have hf := hinit i rfl
    have := i.isLt
    simp [Prologue.index, wbIdx, Site.vtime, hf]
    omega
  | alloc => simp [Prologue.index, wbIdx, Site.vtime]; cases first L g <;> simp
  | allocWrite =>
    have hf := hwrite rfl
    simp [Prologue.index, wbIdx, Site.vtime, hf]
  | warpBar => simp [Prologue.index, wbIdx]
  | fence | fenceInit | arrive | wait =>
    have hw0 := hw (by simp)
    subst hw0
    simp [Prologue.index, wbIdx, Prologue.fenceIdx] at hle ⊢
    split_ifs at hle <;> omega
  | setMaxReg => have := hset rfl; have := hw (by simp); omega
  | roleElect => have := hrole rfl; have := hw (by simp); omega

/-- Warp 0's warp barrier comes before its cluster wait. -/
theorem wbIdx_lt_wait : wbIdx L g < index L g ⟨.wait, 0⟩ := by
  simp only [wbIdx, Prologue.index, Prologue.fenceIdx, ↓reduceIte]
  split_ifs <;> omega

/-- A prologue state at the end of a run is at the index of the run's length. -/
theorem pro_end (hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X) (hg : g < L.threads)
    {k : Nat} (hk : k ≤ (X.tr g).length) {p : D} (hσ : V5.Frame.stateAt (code L) X g k =
      some (some (.inl p))) :
    k = index L g p ∧ (0 < k → p.w = warpOf L g) ∧ Canon L g p :=
  (onPath_all hpre hX hg k hk).1 p hσ

/-- An exit is fired after the prologue's cluster wait. -/
theorem exit_after_wait (hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X)
    (hg : g < L.threads) {k pc : Nat} (he : X.get (g, k) = some ⟨pc, .exit⟩) :
    index L g ⟨.wait, warpOf L g⟩ < k := by
  obtain ⟨d, hσ, hx⟩ := exit_event_state' hpre hX hg he
  rcases d with p | r
  · exact absurd rfl hx
  · exact (onPath_all hpre hX hg k (len_of_get he).le).2 r hσ

/-- A stopped thread before its cluster wait has not exited. -/
theorem not_exit_before_wait (hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X)
    (hg : g < L.threads) (hle : (X.tr g).length ≤ index L g ⟨.wait, warpOf L g⟩ + 1) :
    ∀ pc, (X.tr g).getLast? ≠ some ⟨pc, .exit⟩ := by
  intro pc hl
  have hpos : 0 < (X.tr g).length := by
    rcases h : X.tr g with _ | ⟨x, xs⟩
    · rw [h] at hl; cases hl
    · simp
  have he : X.get (g, (X.tr g).length - 1) = some ⟨pc, .exit⟩ := by
    change (X.tr g)[(X.tr g).length - 1]? = _
    rw [← List.getLast?_eq_getElem?]
    exact hl
  have := exit_after_wait hpre hX hg he
  omega
end
end PTX.Kernels.Fp16Gemm8192.Proof

/-! ## MmaAccPrev -/
namespace PTX.Kernels.Fp16Gemm8192.Proof
open PTX PTX.Proof PTX.V5 PTX.V5.Core PTX.V5.Domain
noncomputable section
variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}
/-- **An accumulating MMA follows an MMA of its thread.** -/
theorem mma_acc_prev_fact (hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X)
    {g k : Nat} {e : Event} {d : ThreadD} {dst : Nat} {sp : TcMma.OperandSpec} {mask : List Nat}
    (hg : g < L.threads) (he : X.get (g, k) = some e) (hσ : V5.Frame.stateAt (code L) X g k =
      some (some d))
    (hk : e.kind = .tc (.mma dst sp true mask)) :
    ∃ k' pc' dst' sp' acc' mask', k' < k ∧
      X.get (g, k') = some ⟨pc', .tc (.mma dst' sp' acc' mask')⟩ := by
  have htr := V5.Frame.trace (fun _ => sound hpre) hX hg
  obtain ⟨t, ins, o, hat, -, hc, hfire⟩ :=
    V5.Frame.fired_site (fun _ => sound hpre) hX he hσ (.inl rfl)
  obtain ⟨m, s, j, rfl, hs⟩ := mma_state (OpPcsFast.mem kernel_mma_pcs hc (fires_tcMma_op hfire hk))
  have hacc : Mma.accumulates m.q s.val j.val = true := by
    rw [Mma.mma_event hpre hg s j hs hat hc hfire] at hk
    simp only [Kind.tc.injEq, TcKind.mma.injEq] at hk
    exact hk.2.2.1
  have hC : Mma.Counts L g m ((X.tr g).take k) := threadCounts_run hpre hg htr k _ hσ
  have hcond := hC.cond
  have hq4 := hC.q4
  simp only [MmaCond, hs] at hcond
  have hklt : k < (X.tr g).length := (List.getElem?_eq_some_iff.mp he).1
  by_cases hM : mcount L g ((X.tr g).take k) = 0
  · -- the task's first slot, at a K step after the first
    have hq : m.q = 0 ∧ s.val = 0 := by rw [hM] at hcond; omega
    have hj : j.val ≠ 0 := by
      intro h0
      simp [Mma.accumulates, hq.1, hq.2, h0] at hacc
    obtain ⟨k0, rfl⟩ : ∃ k0, k = k0 + 1 := ⟨k - 1, by have := mma_state_pos hσ; omega⟩
    obtain ⟨m0, h0, hs0⟩ := mma_back (t := ⟨j.val - 1, by omega⟩) (s := s) (by omega) hσ
      (.inr ⟨by have := j.isLt; simp only; omega, by rw [hs]; congr; ext; simp only; omega⟩)
    have he0 : X.get (g, k0) = some (X.tr g)[k0] :=
      List.getElem?_eq_getElem (show k0 < (X.tr g).length by omega)
    obtain ⟨pc, dst', acc', mask', hk0⟩ := mma_site_event hpre hX hg he0 h0 hs0
    exact ⟨k0, pc, dst', _, acc', mask', by omega, he0.trans (congrArg some hk0)⟩
  · -- a commit before it, and the slot's MMAs before that
    obtain ⟨s', hs'⟩ : ∃ s' : Fin 4, 0 < ((X.tr g).take k).countP (commitsTo (emptyAt L g s')) := by
      by_contra hn
      simp only [not_exists, not_lt, Nat.le_zero] at hn
      apply hM
      unfold mcount
      exact Finset.sum_eq_zero fun s' _ => hn s'
    obtain ⟨ec, hmem, hecm⟩ := List.countP_pos_iff.mp hs'
    obtain ⟨jc, hjcl, rfl⟩ := List.getElem_of_mem hmem
    have hjc : jc < k := by simp only [List.length_take] at hjcl; omega
    have hec : (X.tr g)[jc]? = some ((X.tr g).take k)[jc] := by
      rw [← List.getElem?_take_of_lt hjc]; exact List.getElem?_eq_getElem hjcl
    set ec := ((X.tr g).take k)[jc]
    have hec' : X.get (g, jc) = some ec := hec
    obtain ⟨csp, hck, hcmb⟩ : ∃ csp, ec.kind = .tc (.commit csp) ∧ csp.mbar = emptyAt L g s' := by
      obtain ⟨pc, kd⟩ := ec
      cases kd with
      | tc op =>
        cases op with
        | commit sp => exact ⟨sp, rfl, by simpa [commitsTo] using hecm⟩
        | _ => simp [commitsTo] at hecm
      | _ => simp [commitsTo] at hecm
    obtain ⟨dc, hσc⟩ := V5.Frame.stateAt_live (tracked hpre hX) hg hσ hjc.le
    obtain ⟨mc, rfl, -⟩ := commit_spec_fact hpre hX hg hec' hσc hck
    obtain ⟨h4, hb⟩ := mma_batch_fact hpre hX hg hec' hσc hck hcmb
    obtain ⟨pc, dst', acc', mask', hm0, -⟩ := hb 0
    exact ⟨jc - 4 + (0 : Fin 4).val, pc, dst', _, acc', mask', by simp only [Fin.val_zero]; omega,
      hm0⟩
end
end PTX.Kernels.Fp16Gemm8192.Proof

/-! ## WarpFacts -/
namespace PTX.Kernels.Fp16Gemm8192.Proof
open PTX PTX.Proof PTX.V5 PTX.V5.Core PTX.V5.Domain Prologue
noncomputable section
variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution} {g : Nat}
/-! ## Static facts of the sites -/
theorem Prologue.Site.vtime_le (s : Prologue.Site) : s.vtime ≤ 56 := by
  cases s <;> simp [Prologue.Site.vtime]
  omega

theorem Prologue.Site.vtime_le_of_ne (s : Prologue.Site) (h : s ≠ .roleElect) : s.vtime ≤ 54 := by
  cases s <;> simp_all [Prologue.Site.vtime]
  omega

theorem Prologue.index_pos {p : Prologue.D} (h : p.site ≠ .shfl) : 1 ≤ Prologue.index L g p := by
  obtain ⟨site, w⟩ := p
  cases site <;> simp_all [Prologue.index, Prologue.fenceIdx] <;> (try split_ifs) <;> omega

theorem Mma.vtime_ge {D : Nat} {m : Mma.D} (hx : Mma.exitOff m = none) (hs : m.site ≠ .elect) :
    64 ≤ Mma.vtime D m := by
  obtain ⟨site, w, q, fp, ap, cp, r, x⟩ := m
  cases site <;> simp_all [Mma.vtime, Mma.exitOff, ringAt, blockAt] <;> omega

/-! ## Events at the sites -/
section
variable (hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X)
include hpre hX

/-- Warp 0's event 1 is its full-mask election. -/
theorem elect_event (hg : g < L.threads) (hw : warpOf L g = 0) (h1 : 1 < (X.tr g).length) :
    ∃ inst leader, X.get (g, 1) = some ⟨Prologue.Site.elect.pc, .elect fullMask inst leader⟩ := by
  obtain ⟨e, he⟩ : ∃ e, (X.tr g)[1]? = some e := ⟨_, List.getElem?_eq_getElem h1⟩
  have hσ := stateAt_one hpre hX hg (by omega)
  simp only [hw, ↓reduceIte] at hσ
  obtain ⟨t, ins, o, hat, -, hc, hf⟩ :=
    V5.Frame.fired_site (fun _ => sound hpre) hX he hσ (.inl rfl)
  change kernel.code[Prologue.Site.elect.pc]? = some ins at hc
  obtain rfl := Option.some.inj (hc.symm.trans Cert.Shard0.code_elect_0)
  have hm : readBits L g t 32 (.reg 57) = .ok (BitVec.ofNat 64 4294967295) := by
    have hreg : Prologue.regElectMask = 57 := by decide +kernel
    have h57 : t.regs 57 = some (Core.b32 4294967295) := by
      rw [← hreg]; exact hat.2.2.2.2.2.2.2.2.2.2
    exact readBits_b32 h57 (by decide)
  obtain ⟨inst, leader, rfl⟩ := fires_elect_full hm (by decide) hf
  exact ⟨inst, leader, he⟩

/-- The state of a warp-0 thread at its warp barrier's index is the warp barrier. -/
theorem wb_state (hg : g < L.threads) (hw : warpOf L g = 0) {d : ThreadD}
    (hk : wbIdx L g ≤ (X.tr g).length) (hσ : V5.Frame.stateAt (code L) X g (wbIdx L g) =
      some (some d)) :
    d = .inl ⟨.warpBar, 0⟩ := by
  rcases d with q | r
  · obtain ⟨h1, h2, hc⟩ := pro_end hpre hX hg hk hσ
    have hq0 : q.site ≠ .shfl → q.w = 0 := fun hs =>
      (h2 (by have := Prologue.index_pos (L := L) (g := g) hs; omega)).trans hw
    have hsite := (w0_site hq0 hc (by omega)).1 h1.symm
    obtain ⟨site, w⟩ := q
    simp only at hsite hq0
    subst hsite
    rw [hq0 (by simp)]
  · have := (onPath_all hpre hX hg _ hk).2 r hσ
    have h2 := wbIdx_lt_wait (L := L) (g := g)
    rw [hw] at this
    omega

/-- A warp-0 thread past its warp barrier's index has made its full-mask warp barrier there. -/
theorem warpBar_event (hg : g < L.threads) (hw : warpOf L g = 0)
    (hnu : ∀ k pc f, X.get (g, k) ≠ some ⟨pc, .ub f⟩) (hlt : wbIdx L g < (X.tr g).length) :
    ∃ inst, X.get (g, wbIdx L g) = some ⟨Prologue.Site.warpBar.pc, .warpBar fullMask inst⟩ := by
  obtain ⟨e, he⟩ : ∃ e, (X.tr g)[wbIdx L g]? = some e := ⟨_, List.getElem?_eq_getElem hlt⟩
  obtain ⟨d, hτ⟩ := V5.Frame.event_state (fun _ => sound hpre) hX (tracked hpre hX) he
    (fun pc f h => hnu _ pc f (h ▸ he))
  have hd := wb_state hpre hX hg hw hlt.le hτ
  subst hd
  obtain ⟨t, ins, o, -, -, hc, hf⟩ := V5.Frame.fired_site (fun _ => sound hpre) hX he hτ (.inl rfl)
  change kernel.code[Prologue.Site.warpBar.pc]? = some ins at hc
  obtain rfl := Option.some.inj (hc.symm.trans Cert.Shard0.code_bar_0)
  obtain ⟨inst, rfl⟩ := fires_warpBar_full hf
  exact ⟨inst, he⟩

/-- A role state before the thread's event 5 is impossible for warps 8 to 11: event 5 follows the
register request's site. -/
theorem role_len (hg : g < L.threads) {r : Prologue.Role}
    (hσ : V5.Frame.stateAt (code L) X g (X.tr g).length = some (some (.inr r))) (hw0 : warpOf
      L g ≠ 0)
    (hq : warpOf L g / 4 = 2) : 6 ≤ (X.tr g).length := by
  have hwait := (onPath_all hpre hX hg _ le_rfl).2 r hσ
  simp only [Prologue.index, Prologue.fenceIdx, hw0, ↓reduceIte] at hwait
  by_contra hlt
  have h5 : (X.tr g).length = 5 := by omega
  have hs5 := mmaPath5 hpre hX hg hw0 hq (by omega)
  rw [← h5, hσ] at hs5
  cases hs5

/-- The event before a role election (event 5) is the register request. -/
theorem role_before (hg : g < L.threads) (hw0 : warpOf L g ≠ 0) (hq : warpOf L g / 4 = 2)
    (h5 : 5 < (X.tr g).length) :
    ∃ pc inc n inst, X.get (g, 5) = some ⟨pc, .setMaxReg inc n inst⟩ := by
  obtain ⟨e, he⟩ : ∃ e, (X.tr g)[5]? = some e := ⟨_, List.getElem?_eq_getElem h5⟩
  have hs5 := mmaPath5 hpre hX hg hw0 hq (by omega)
  obtain ⟨t, ins, o, -, -, hc, hf⟩ := V5.Frame.fired_site (fun _ => sound hpre) hX he hs5 (.inl rfl)
  obtain ⟨inst, rfl⟩ := reg_fire (d := .inl ⟨.setMaxReg, warpOf L g⟩) rfl hc hf
  exact ⟨_, _, _, inst, he⟩

/-- An MMA thread at its election has made six events, on a leader CTA. -/
theorem mma_elect_len (hg : g < L.threads) {m : Mma.D}
    (hσ : V5.Frame.stateAt (code L) X g (X.tr g).length = some (some (.inr (.mma m)))) (hs :
      m.site =
      .elect) :
    (X.tr g).length = 6 ∧ (warpOf L g = 8 ∨ warpOf L g = 9) ∧ g / L.block % 2 = 0 := by
  have hrw := role_warp hpre hX hg _ le_rfl _ hσ
  simp only [roleWarp] at hrw
  obtain ⟨-, hw89⟩ := hrw
  have hlead := mma_lead (V5.Frame.stateAt_end ▸ hσ)
  simp only [Mma.Lead, hs, reduceCtorEq, false_or] at hlead
  refine ⟨?_, hw89, hlead⟩
  have h6 := role_len hpre hX hg hσ (by omega) (by omega)
  by_contra hne
  have hs6 := mmaPath6 hpre hX hg hw89 (by omega)
  obtain ⟨e6, he6⟩ : ∃ e, (X.tr g)[6]? = some e := ⟨_, List.getElem?_eq_getElem (by omega)⟩
  have hrun := mma_run (stateAt_seven hs6 he6) ((X.tr g).length - 7) (by omega)
  rw [show 7 + ((X.tr g).length - 7) = (X.tr g).length by omega, hσ] at hrun
  rcases hrun with h | ⟨m', h, hm'⟩
  · cases h
  · cases h
    exact hm' hs

/-- A scheduler at its election has made six events. -/
theorem sched_elect_len (hg : g < L.threads) {sd : Scheduler.D}
    (hσ : V5.Frame.stateAt (code L) X g (X.tr g).length =
      some (some (.inr (.sched sd)))) (hs : sd.site = .elect) :
    (X.tr g).length = 6 ∧ warpOf L g = 10 := by
  have hrw := role_warp hpre hX hg _ le_rfl _ hσ
  simp only [roleWarp] at hrw
  refine ⟨?_, hrw⟩
  have h6 := role_len hpre hX hg hσ (by omega) (by omega)
  by_contra hne
  have hs6 := schedPath6 hpre hX hg hrw (by omega)
  obtain ⟨e6, he6⟩ : ∃ e, (X.tr g)[6]? = some e := ⟨_, List.getElem?_eq_getElem (by omega)⟩
  have hbase : V5.Frame.stateAt (code L) X g 7 = none ∨
      ∃ s7, V5.Frame.stateAt (code L) X g 7 = some (some (.inr (.sched s7))) ∧ s7.site ≠
        .elect := by
    have h7 := stateAt_sched he6 hs6
    cases hn : Scheduler.next L g Prologue.schedStart e6 with
    | none => exact Or.inl (by rw [h7, hn]; rfl)
    | some o =>
      cases o with
      | none => exact absurd (by rw [h7, hn]; rfl) (tracked hpre hX g 7 hg)
      | some s7 => exact Or.inr ⟨s7, by rw [h7, hn]; rfl, Scheduler.next_site_ne_elect hn⟩
  have hrun := sched_run (tracked hpre hX) hg hbase ((X.tr g).length - 7) (by omega)
  rw [show 7 + ((X.tr g).length - 7) = (X.tr g).length by omega, hσ] at hrun
  rcases hrun with h | ⟨s', h, hs'⟩
  · cases h
  · cases h
    exact hs' hs

/-- A thread past event 6 of a role warp has made its election there: the role's full-mask
election at `pc`. -/
theorem role_elect_event (hg : g < L.threads) {j pc' mask inst leader : Nat}
    (hel : X.Elect (g, j) pc' mask inst leader) (hw0 : warpOf L g ≠ 0) :
    j = 6 ∧ 6 < (X.tr g).length := by
  have hj := len_of_get hel
  rcases elect_pos hpre hX hg hel with ⟨-, h⟩ | ⟨h, -⟩
  · exact absurd h hw0
  · exact ⟨h, by simp only at hj; omega⟩
end
end
end PTX.Kernels.Fp16Gemm8192.Proof

/-! ## WarpLane -/
namespace PTX.Kernels.Fp16Gemm8192.Proof
open PTX PTX.Proof PTX.V5 PTX.V5.Core PTX.V5.Domain Prologue
noncomputable section
variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution} {g : Nat}
/-- Warp 0's allocation is at its allocation index. -/
theorem w0_alloc_site {p : D} (hw : p.site ≠ .shfl → p.w = 0) (hc : Canon L g p)
    (h : index L g p = index L g ⟨.alloc, 0⟩) : p.site = .alloc := by
  obtain ⟨site, w⟩ := p
  obtain ⟨-, hinit, hwrite, hset, hrole⟩ := hc
  simp only at hw hinit hwrite hset hrole
  cases site with
  | alloc => rfl
  | init i =>
    have hf := hinit i rfl
    have := i.isLt
    simp [Prologue.index, hf] at h
    omega
  | allocWrite =>
    have hf := hwrite rfl
    simp [Prologue.index, hf] at h
  | setMaxReg => have := hset rfl; have := hw (by simp); omega
  | roleElect => have := hrole rfl; have := hw (by simp); omega
  | fence | fenceInit | arrive | wait =>
    have hw0 := hw (by simp)
    subst hw0
    simp [Prologue.index, Prologue.fenceIdx] at h
    split_ifs at h <;> omega
  | shfl | elect | warpBar =>
    simp [Prologue.index] at h
    split_ifs at h <;> omega

section
variable (hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X)
include hpre hX

/-- A thread at warp 0's warp barrier is at its index, in warp 0. -/
theorem wb_end (hg : g < L.threads) {w : Nat}
    (hσ : V5.Frame.stateAt (code L) X g (X.tr g).length = some (some (.inl ⟨.warpBar, w⟩))) :
    (X.tr g).length = wbIdx L g ∧ warpOf L g = 0 := by
  obtain ⟨h1, h2, hc⟩ := pro_end hpre hX hg le_rfl hσ
  have hl : (X.tr g).length = wbIdx L g := by rw [h1]; simp [Prologue.index, wbIdx]
  refine ⟨hl, ?_⟩
  have hw : w = 0 := hc.1 (.inr (.inr rfl))
  rw [← h2 (by rw [hl]; simp only [wbIdx, Prologue.index]; split_ifs <;> omega)]
  exact hw

/-- A thread at warp 11's role election has made six events, in warp 11. -/
theorem roleElect_end (hg : g < L.threads) {w : Nat}
    (hσ : V5.Frame.stateAt (code L) X g (X.tr g).length = some (some (.inl ⟨.roleElect, w⟩))) :
    (X.tr g).length = 6 ∧ warpOf L g = 11 := by
  obtain ⟨h1, h2, hc⟩ := pro_end hpre hX hg le_rfl hσ
  have hw : w = 11 := hc.2.2.2.2 rfl
  subst hw
  have hl : (X.tr g).length = 6 := by rw [h1]; simp [Prologue.index, Prologue.fenceIdx]
  exact ⟨hl, by rw [← h2 (by omega)]⟩

/-- **A thread at a collective site has made no event of an instance of it.** -/
theorem coll_none_fact (hg : g < L.threads) {d : ThreadD} {s : CollSite}
    (hσ : V5.Frame.stateAt (code L) X g (X.tr g).length = some (some d)) (hs : d.coll = some s) :
    ∀ j e, X.get (g, j) = some e → ¬ s.Matches e := by
  intro j e he hm
  have hj := len_of_get he
  simp only at hj
  rcases d with ⟨site, w⟩ | (l | ⟨site, w', q, fp, ap, cp, r, x⟩ | ⟨site, ap, cp, r, x⟩ | c)
  · cases site <;> simp only [ThreadD.coll, reduceCtorEq, Option.some.injEq] at hs <;> subst hs
    · have := (pro_end hpre hX hg le_rfl hσ).1
      simp only [Prologue.index] at this
      omega
    · obtain ⟨inst, leader, rfl⟩ := hm
      have := (pro_end hpre hX hg le_rfl hσ).1
      simp only [Prologue.index] at this
      have hj0 : j = 0 := by omega
      subst hj0
      have h0 := first_event hpre hX hg he
      cases h0
    · obtain ⟨pc, inst, rfl⟩ := hm
      obtain ⟨hl, hw0⟩ := wb_end hpre hX hg hσ
      obtain ⟨d', hd'⟩ := V5.Frame.stateAt_live (tracked hpre hX) hg hσ (k := j) (by omega)
      rcases d' with q | r
      · obtain ⟨h1, h2, hc⟩ := pro_end hpre hX hg (by omega) hd'
        have hq0 : q.site ≠ .shfl → q.w = 0 := fun hq =>
          (h2 (by have := Prologue.index_pos (L := L) (g := g) hq; omega)).trans hw0
        have hne : q.site ≠ .warpBar := by
          intro hq
          have := (w0_site hq0 hc (by omega)).1
          have hi : index L g q = wbIdx L g := by
            obtain ⟨site, w⟩ := q
            simp only at hq
            subst hq
            simp [Prologue.index, wbIdx]
          omega
        obtain ⟨t, ins, o, -, -, hc', hf⟩ :=
          V5.Frame.fired_site (fun _ => sound hpre) hX he hd' (.inl rfl)
        exact fires_notWarpBar_op (Prologue.notWarpBar_site hne hc') hf _ _ rfl
      · have := (onPath_all hpre hX hg j (by omega)).2 r hd'
        have h2 := wbIdx_lt_wait (L := L) (g := g)
        rw [hw0] at this
        omega
    · obtain ⟨inst, leader, rfl⟩ := hm
      obtain ⟨hl, hw11⟩ := roleElect_end hpre hX hg hσ
      have := role_elect_event hpre hX hg (j := j) he (by omega)
      omega
  · simp [ThreadD.coll] at hs
  · cases site <;> simp only [ThreadD.coll, reduceCtorEq, Option.some.injEq] at hs
    subst hs
    obtain ⟨inst, leader, rfl⟩ := hm
    obtain ⟨hl, hw, -⟩ := mma_elect_len hpre hX hg hσ rfl
    have := role_elect_event hpre hX hg (j := j) he (by omega)
    omega
  · cases site <;> simp only [ThreadD.coll, reduceCtorEq, Option.some.injEq] at hs
    subst hs
    obtain ⟨inst, leader, rfl⟩ := hm
    obtain ⟨hl, hw⟩ := sched_elect_len hpre hX hg hσ rfl
    have := role_elect_event hpre hX hg (j := j) he (by omega)
    omega
  · simp [ThreadD.coll] at hs

/-- **A thread's events before its collective site.** -/
theorem coll_before_fact (hg : g < L.threads) (hnu : ∀ k pc f, X.get (g, k) ≠ some ⟨pc, .ub f⟩)
    {d : ThreadD} {s : CollSite}
    (hσ : V5.Frame.stateAt (code L) X g (X.tr g).length = some (some d)) (hs : d.coll =
      some s) : s.Before X g := by
  rcases d with ⟨site, w⟩ | (l | ⟨site, w', q, fp, ap, cp, r, x⟩ | ⟨site, ap, cp, r, x⟩ | c)
  · cases site <;> simp only [ThreadD.coll, reduceCtorEq, Option.some.injEq] at hs <;> subst hs
    · have := (pro_end hpre hX hg le_rfl hσ).1
      simp only [Prologue.index] at this
      exact List.eq_nil_of_length_eq_zero this
    · have := (pro_end hpre hX hg le_rfl hσ).1
      simp only [Prologue.index] at this
      obtain ⟨x, hx⟩ := List.length_eq_one_iff.mp this
      refine ⟨x, hx, ?_⟩
      have h0 := first_event hpre hX hg (e := x) (by change (X.tr g)[0]? = _; rw [hx]; rfl)
      rw [h0]
      rfl
    · obtain ⟨hl, hw0⟩ := wb_end hpre hX hg hσ
      have hja : index L g ⟨.alloc, 0⟩ + 1 ≤ wbIdx L g := by
        simp only [Prologue.index, wbIdx]
        split_ifs <;> omega
      obtain ⟨da, hda⟩ := V5.Frame.stateAt_live (tracked hpre hX) hg hσ (k :=
        index L g ⟨.alloc, 0⟩) (by omega)
      obtain ⟨qa, rfl⟩ : ∃ qa, da = .inl qa := by
        rcases da with qa | r
        · exact ⟨qa, rfl⟩
        · have := (onPath_all hpre hX hg _ (by omega)).2 r hda
          have h2 := wbIdx_lt_wait (L := L) (g := g)
          rw [hw0] at this
          omega
      obtain ⟨h1, h2, hc⟩ := pro_end hpre hX hg (by omega) hda
      have hapos : 0 < index L g ⟨.alloc, 0⟩ := by
        simp only [Prologue.index]
        split_ifs <;> omega
      have hq0 : qa.site ≠ .shfl → qa.w = 0 := fun _ => (h2 hapos).trans hw0
      have hsa := w0_alloc_site hq0 hc h1.symm
      obtain ⟨ea, hea⟩ : ∃ e, (X.tr g)[index L g ⟨.alloc, 0⟩]? = some e :=
        ⟨_, List.getElem?_eq_getElem (by omega)⟩
      obtain ⟨d1, hd1⟩ := V5.Frame.stateAt_live (tracked hpre hX) hg hσ
        (k := index L g ⟨.alloc, 0⟩ + 1) (by omega)
      have hn := stateAt_succ_inl hea hda
      rw [hd1] at hn
      obtain ⟨site, wa⟩ := qa
      simp only at hsa
      subst hsa
      have hops := (tmem_ops_fact hpre hX hg hnu hda).1
      simp only [ThreadD.tmemOps] at hops
      -- the allocation's event is a resource operation, after which the state is a prologue one
      have hk : ∃ grp dst n, ea.kind = .tc (.resource grp dst (.alloc n)) := by
        simp only [Prologue.next] at hn
        split at hn
        · rename_i grp dst n hk
          exact ⟨grp, dst, n, hk⟩
        · cases hn
      obtain ⟨grp, dst, n, hk⟩ := hk
      obtain ⟨q1, rfl⟩ : ∃ q1, d1 = .inl q1 := by
        simp only [Prologue.next, hk] at hn
        split_ifs at hn <;> exact ⟨_, Option.some.inj (Option.some.inj hn)⟩
      refine ⟨index L g ⟨.alloc, 0⟩, ea.pc, grp, dst, .alloc n, ?_, hops, ?_⟩
      · change (X.tr g)[_]? = _
        rw [hea, ← hk]
      · rcases alloc_cases hn.symm with ⟨hl0, rfl⟩ | ⟨hl0, rfl⟩
        · have hf := first_of_warp_lane hw0 hl0
          right
          refine ⟨by simp [hl, Prologue.index, wbIdx, hf], ?_⟩
          obtain ⟨e1, he1⟩ : ∃ e, (X.tr g)[index L g ⟨.alloc, 0⟩ + 1]? = some e :=
            ⟨_, List.getElem?_eq_getElem (by rw [hl]; simp [Prologue.index, wbIdx, hf])⟩
          obtain ⟨t, ins, o, hat, -, hc1, hf1⟩ :=
            V5.Frame.fired_site (fun _ => sound hpre) hX he1 hd1 (.inl rfl)
          change kernel.code[Prologue.Site.allocWrite.pc]? = some ins at hc1
          obtain rfl := Option.some.inj (hc1.symm.trans Cert.Shard0.code_tc_0)
          have hsub : t.sub = 1 := by rw [hat.2.1]; simp [Prologue.sub]
          obtain ⟨a, bs, he⟩ := fires_tcAlloc_wr hsub hf1
            (fun f h => hnu _ _ f (by change (X.tr g)[_]? = _; rw [he1, h]))
          exact ⟨_, a, bs, by change (X.tr g)[_]? = _; rw [he1, he]⟩
        · have hf : first L g = false := by
            cases h : first L g
            · rfl
            · exact absurd (laneOf_of_first h) hl0
          left
          rw [hl]
          simp [Prologue.index, wbIdx, hf]
    · obtain ⟨hl, hw11⟩ := roleElect_end hpre hX hg hσ
      refine ⟨by omega, ?_⟩
      rw [hl]
      exact role_before hpre hX hg (by omega) (by omega) (by omega)
  · simp [ThreadD.coll] at hs
  · cases site <;> simp only [ThreadD.coll, reduceCtorEq, Option.some.injEq] at hs
    subst hs
    obtain ⟨hl, hw, -⟩ := mma_elect_len hpre hX hg hσ rfl
    refine ⟨by omega, ?_⟩
    rw [hl]
    exact role_before hpre hX hg (by omega) (by omega) (by omega)
  · cases site <;> simp only [ThreadD.coll, reduceCtorEq, Option.some.injEq] at hs
    subst hs
    obtain ⟨hl, hw⟩ := sched_elect_len hpre hX hg hσ rfl
    refine ⟨by omega, ?_⟩
    rw [hl]
    exact role_before hpre hX hg (by omega) (by omega) (by omega)
  · simp [ThreadD.coll] at hs
end
end
end PTX.Kernels.Fp16Gemm8192.Proof

/-! ## WarpPeers -/
namespace PTX.Kernels.Fp16Gemm8192.Proof
open PTX PTX.Proof PTX.V5 PTX.V5.Core PTX.V5.Domain Prologue
noncomputable section
variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution} {g : Nat}
section
variable (hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X)
include hpre hX

/-- A role warp's lane with an election has made its full-mask role election at event 6. -/
theorem role_lane_event {h j pc' mask inst leader : Nat} (hh : h < L.threads)
    (hel : X.Elect (h, j) pc' mask inst leader) {d : ThreadD} {s : CollSite}
    (h6 : V5.Frame.stateAt (code L) X h 6 = some (some d)) (hs : d.coll = some s) (hw0 :
      warpOf L h ≠
      0) :
    ∃ e, X.get (h, 6) = some e ∧ s.Matches e := by
  obtain ⟨rfl, hlt⟩ := role_elect_event hpre hX hh hel hw0
  obtain ⟨e, he⟩ : ∃ e, (X.tr h)[6]? = some e := ⟨_, List.getElem?_eq_getElem hlt⟩
  refine ⟨e, he, ?_⟩
  obtain ⟨t, ins, o, hat, -, hc, hf⟩ :=
    V5.Frame.fired_site (fun _ => sound hpre) hX he h6 (.inl rfl)
  rcases d with ⟨site, w⟩ | (l | ⟨site, w', q, fp, ap, cp, r, x⟩ | ⟨site, ap, cp, r, x⟩ | c)
  · cases site <;> simp only [ThreadD.coll, reduceCtorEq, Option.some.injEq] at hs <;> subst hs
    · obtain ⟨-, -, hc'⟩ := pro_end hpre hX hh hlt.le h6
      have := (pro_end hpre hX hh hlt.le h6).1
      simp [Prologue.index] at this
    · have := (pro_end hpre hX hh hlt.le h6).1
      simp [Prologue.index] at this
    · obtain ⟨-, h2, hc'⟩ := pro_end hpre hX hh hlt.le h6
      have := hc'.1 (.inr (.inr rfl))
      have := h2 (by omega)
      omega
    · change kernel.code[Prologue.Site.roleElect.pc]? = some ins at hc
      obtain rfl := Option.some.inj (hc.symm.trans Cert.Shard0.code_elect_1)
      have hm : readBits L h t 32 (.reg 649) = .ok (BitVec.ofNat 64 4294967295) := by
        have hreg : Prologue.regRoleElectMask = 649 := by decide +kernel
        have h649 : t.regs 649 = some (Core.b32 4294967295) := by
          rw [← hreg]; exact hat.2.2.2.2.2.2.2.2.2.2.2
        exact readBits_b32 h649 (by decide)
      obtain ⟨inst', leader', rfl⟩ := fires_elect_full hm (by decide) hf
      exact ⟨inst', leader', rfl⟩
  · simp [ThreadD.coll] at hs
  · cases site <;> simp only [ThreadD.coll, reduceCtorEq, Option.some.injEq] at hs
    subst hs
    change kernel.code[Mma.Site.elect.pc]? = some ins at hc
    obtain rfl := Option.some.inj (hc.symm.trans Cert.Shard3.code_elect_3)
    have hm : readBits L h t 32 (.reg 836) = .ok (BitVec.ofNat 64 4294967295) :=
      readBits_b32 hat.2.2.2.2.2.2 (by decide)
    obtain ⟨inst', leader', rfl⟩ := fires_elect_full hm (by decide) hf
    exact ⟨inst', leader', rfl⟩
  · cases site <;> simp only [ThreadD.coll, reduceCtorEq, Option.some.injEq] at hs
    subst hs
    change kernel.code[Scheduler.Site.elect.pc]? = some ins at hc
    obtain rfl := Option.some.inj (hc.symm.trans Cert.Shard2.code_elect_2)
    have hm : readBits L h t 32 (.reg 630) = .ok (BitVec.ofNat 64 4294967295) :=
      readBits_b32 hat.2.2.2.2.2.1 (by decide)
    obtain ⟨inst', leader', rfl⟩ := fires_elect_full hm (by decide) hf
    exact ⟨inst', leader', rfl⟩
  · simp [ThreadD.coll] at hs

/-- **Where a lane of the warp stands**, for a thread at a collective site. -/
theorem coll_lane_fact (hg : g < L.threads) {d : ThreadD} {s : CollSite}
    (hσ : V5.Frame.stateAt (code L) X g (X.tr g).length = some (some d)) (hs : d.coll =
      some s) {h : Nat}
    (hwh : SameWarp L g h) (hnu : ∀ k pc f, X.get (h, k) ≠ some ⟨pc, .ub f⟩) :
    (∃ j e, X.get (h, j) = some e ∧ s.Matches e) ∨
    (V5.Frame.stateAt (code L) X h (X.tr h).length = none ∧
      (∀ pc, (X.tr h).getLast? ≠ some ⟨pc, .exit⟩) ∧
      s ≠ .shfl) ∨
    ∃ d', V5.Frame.stateAt (code L) X h (X.tr h).length = some (some d') ∧
      (d'.coll = some s ∨ (d'.exitOff = none ∧ d'.vtime L h (X.tr h) + 2 ≤ d.vtime L g (X.tr g))) :=
        by
  have hh : h < L.threads := hwh.1.2.1
  have hwarp : warpOf L h = warpOf L g := hwh.2.symm
  rcases d with ⟨site, w⟩ | (l | ⟨site, w', q, fp, ap, cp, r, x⟩ | ⟨site, ap, cp, r, x⟩ | c)
  · cases site <;> simp only [ThreadD.coll, reduceCtorEq, Option.some.injEq] at hs <;> subst hs
    · -- the shuffle: a lane has made its shuffle, or is at its first state
      by_cases h0 : X.tr h = []
      · right; right
        refine ⟨.inl ⟨.shfl, 0⟩, ?_, .inl rfl⟩
        rw [h0]
        exact stateAt_zero L X h
      · left
        obtain ⟨x, xs, hx⟩ := List.exists_cons_of_ne_nil h0
        have he : X.get (h, 0) = some x := by change (X.tr h)[0]? = _; rw [hx]; rfl
        rw [first_event hpre hX hh he] at he
        exact ⟨0, _, he, _, _, _, _, _, _, _, rfl⟩
    · -- warp 0's election
      have hl := (pro_end hpre hX hg le_rfl hσ).1
      simp only [Prologue.index] at hl
      have hw0 : warpOf L g = 0 := by
        rw [← (pro_end hpre hX hg le_rfl hσ).2.1 (by omega)]
        exact (pro_end hpre hX hg le_rfl hσ).2.2.1 (.inl rfl)
      have hvg : (ThreadD.vtime L g (X.tr g) (.inl ⟨.elect, w⟩)) = 2 := rfl
      rcases Nat.lt_trichotomy (X.tr h).length 1 with hlt | heq | hgt
      · right; right
        refine ⟨.inl ⟨.shfl, 0⟩, ?_, .inr ⟨rfl, ?_⟩⟩
        · rw [show (X.tr h).length = 0 by omega]
          exact stateAt_zero L X h
        · rw [hvg]; rfl
      · right; right
        have h1 := stateAt_one hpre hX hh (by omega)
        rw [hwarp, hw0, heq] at *
        refine ⟨_, h1, .inl ?_⟩
        rfl
      · left
        obtain ⟨inst, leader, he⟩ := elect_event hpre hX hh (by omega) hgt
        exact ⟨1, _, he, inst, leader, rfl⟩
    · -- warp 0's warp barrier
      obtain ⟨hl, hw0⟩ := wb_end hpre hX hg hσ
      have hw0h : warpOf L h = 0 := hwarp.trans hw0
      have hvg : (ThreadD.vtime L g (X.tr g) (.inl ⟨.warpBar, w⟩)) = 44 := rfl
      by_cases hlt : wbIdx L h < (X.tr h).length
      · left
        obtain ⟨inst, he⟩ := warpBar_event hpre hX hh hw0h hnu hlt
        exact ⟨_, _, he, _, inst, rfl⟩
      · cases hσh : V5.Frame.stateAt (code L) X h (X.tr h).length with
        | none =>
          right; left
          refine ⟨rfl, not_exit_before_wait hpre hX hh ?_, by simp⟩
          have := wbIdx_lt_wait (L := L) (g := h)
          rw [hw0h]
          omega
        | some σ =>
          cases σ with
          | none => exact absurd hσh (tracked hpre hX h _ hh)
          | some d' =>
            right; right
            refine ⟨d', rfl, ?_⟩
            rcases d' with q | r
            · obtain ⟨h1, h2, hc⟩ := pro_end hpre hX hh le_rfl hσh
              have hq0 : q.site ≠ .shfl → q.w = 0 := fun hq =>
                (h2 (by have := Prologue.index_pos (L := L) (g := h) hq; omega)).trans hw0h
              obtain ⟨hat, hbefore⟩ := w0_site hq0 hc (by omega)
              rcases Nat.lt_or_ge (index L h q) (wbIdx L h) with hlt' | hge
              · refine .inr ⟨rfl, ?_⟩
                rw [hvg]
                exact hbefore hlt'
              · have hsite := hat (by omega)
                obtain ⟨site, w2⟩ := q
                simp only at hsite
                subst hsite
                exact .inl rfl
            · exfalso
              have := (onPath_all hpre hX hh _ le_rfl).2 r hσh
              have h2 := wbIdx_lt_wait (L := L) (g := h)
              rw [hw0h] at this
              omega
    · -- warp 11's role election
      obtain ⟨hl, hw11⟩ := roleElect_end hpre hX hg hσ
      have hw11h : warpOf L h = 11 := hwarp.trans hw11
      have hvg : (ThreadD.vtime L g (X.tr g) (.inl ⟨.roleElect, w⟩)) = 56 := rfl
      by_cases hel : ∃ j pc' mask inst leader, X.Elect (h, j) pc' mask inst leader
      · left
        obtain ⟨j, pc', mask, inst, leader, hj⟩ := hel
        have h6 := (role_elect_event hpre hX hh hj (by omega)).2
        obtain ⟨e, he, hm⟩ := role_lane_event hpre hX hh hj
          (loaderPath6 hpre hX hh hw11h (by omega)) rfl (by omega)
        exact ⟨6, e, he, hm⟩
      · push Not at hel
        obtain ⟨d', hσh, ⟨q, rfl⟩, hx, hv⟩ := loader_unelected_thm hpre hX hh hw11h hel
        right; right
        refine ⟨_, hσh, ?_⟩
        by_cases hq : q.site = .roleElect
        · obtain ⟨site, w2⟩ := q
          simp only at hq
          subst hq
          exact .inl rfl
        · refine .inr ⟨hx, ?_⟩
          rw [hvg]
          have := Prologue.Site.vtime_le_of_ne q.site hq
          change q.site.vtime + 2 ≤ 56
          omega
  · simp [ThreadD.coll] at hs
  · cases site <;> simp only [ThreadD.coll, reduceCtorEq, Option.some.injEq] at hs
    subst hs
    obtain ⟨hl, hw89, hlead⟩ := mma_elect_len hpre hX hg hσ rfl
    have hw89h : warpOf L h = 8 ∨ warpOf L h = 9 := by rw [hwarp]; exact hw89
    have hleadh : h / L.block % 2 = 0 := by rw [← hwh.1.2.2]; exact hlead
    have hvg : (ThreadD.vtime L g (X.tr g) (.inr (.mma ⟨.elect, w', q, fp, ap, cp, r, x⟩))) = 58 :=
      rfl
    by_cases hel : ∃ j pc' mask inst leader, X.Elect (h, j) pc' mask inst leader
    · left
      obtain ⟨j, pc', mask, inst, leader, hj⟩ := hel
      have h6 := (role_elect_event hpre hX hh hj (by omega)).2
      have hs6 := mmaPath6 hpre hX hh hw89h (by omega)
      have hld : Loader.leader L h = true := by simp [Loader.leader, hleadh]
      obtain ⟨e, he, hm⟩ := role_lane_event (s := .mmaElect) hpre hX hh hj hs6
        (by simp [ThreadD.coll, mmaStart, hld]) (by omega)
      exact ⟨6, e, he, hm⟩
    · push Not at hel
      obtain ⟨d', hσh, hx, hv⟩ := mma_unelected_thm hpre hX hh hleadh hw89h hel
      right; right
      refine ⟨_, hσh, ?_⟩
      rcases d' with q' | r'
      · refine .inr ⟨hx, ?_⟩
        rw [hvg]
        have := Prologue.Site.vtime_le q'.site
        change q'.site.vtime + 2 ≤ 58
        omega
      · have hrw := role_warp hpre hX hh _ le_rfl _ hσh
        cases r' with
        | loader l' => simp only [roleWarp] at hrw; omega
        | sched s' => simp only [roleWarp] at hrw; omega
        | cons c' => simp only [roleWarp] at hrw; omega
        | mma m' =>
          by_cases hm' : m'.site = .elect
          · obtain ⟨site, w2, q2, fp2, ap2, cp2, r2, x2⟩ := m'
            simp only at hm'
            subst hm'
            exact .inl rfl
          · exfalso
            have := Mma.vtime_ge (D := mmaCount L h (X.tr h)) hx hm'
            change Mma.vtime (mmaCount L h (X.tr h)) m' ≤ 58 at hv
            omega
  · cases site <;> simp only [ThreadD.coll, reduceCtorEq, Option.some.injEq] at hs
    subst hs
    obtain ⟨hl, hw10⟩ := sched_elect_len hpre hX hg hσ rfl
    have hw10h : warpOf L h = 10 := hwarp.trans hw10
    have hvg : (ThreadD.vtime L g (X.tr g) (.inr (.sched ⟨.elect, ap, cp, r, x⟩))) = 58 := rfl
    by_cases hel : ∃ j pc' mask inst leader, X.Elect (h, j) pc' mask inst leader
    · left
      obtain ⟨j, pc', mask, inst, leader, hj⟩ := hel
      have h6 := (role_elect_event hpre hX hh hj (by omega)).2
      obtain ⟨e, he, hm⟩ := role_lane_event hpre hX hh hj
        (schedPath6 hpre hX hh hw10h (by omega)) rfl (by omega)
      exact ⟨6, e, he, hm⟩
    · push Not at hel
      obtain ⟨d', hσh, hcase, hx, hv⟩ := sched_unelected_thm hpre hX hh hw10h hel
      right; right
      refine ⟨_, hσh, ?_⟩
      rcases hcase with ⟨q', rfl⟩ | rfl
      · refine .inr ⟨hx, ?_⟩
        rw [hvg]
        have := Prologue.Site.vtime_le q'.site
        change q'.site.vtime + 2 ≤ 58
        omega
      · exact .inl rfl
  · simp [ThreadD.coll] at hs
end
end
end PTX.Kernels.Fp16Gemm8192.Proof
