-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.FlashMlaSparseDecodeH64.Assumptions
public import Lemmas.V5.Machine
import Lemmas.V5.Core.Tmpl
import Kernels.FlashMlaSparseDecodeH64.Proof.Cert.Shard7
import Kernels.FlashMlaSparseDecodeH64.Proof.Cert.Shard5
import Lemmas.V5.Cert.SymExec
import Lemmas.V5.SiteStep.Sync
import Lemmas.V5.SiteStep.Tma

public section

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.DequantV5
open PTX PTX.V5 PTX.V5.Cert

variable {L : Launch} {g : Nat} {t : TState} {ins : Instr} {e : Event} {o : Option TState}

/-- The dequantizer acquires its 208-register allocation. -/
theorem acquireCode : kernel.code[2606]? = some ⟨none, .setMaxReg true 208⟩ :=
  Shard5.code_setMaxReg_2

theorem acquire (hc : kernel.code[2606]? = some ins)
    (hf : Fires 2606 (eventTmpl Assumptions.all L g t ins.op) e o) :
    ∃ inst, e = ⟨2606, .setMaxReg true 208 inst⟩ ∧ o = some (PTX.next t) :=
  site_set_max_reg hc acquireCode rfl hf

abbrev sharedFence : ProxyFence := .async (some (.shared .cta))

theorem fenceCode : kernel.code[3595]? = some ⟨none, .fence (.proxy sharedFence none none)⟩ :=
  Shard7.code_fence_6

/-- The fence publishes the shared stores before the dequant-ready arrival. -/
theorem fence (hc : kernel.code[3595]? = some ins)
    (hf : Fires 3595 (eventTmpl Assumptions.all L g t ins.op) e o) :
    e = ⟨3595, .fenceProxy sharedFence none⟩ ∧ o = some (PTX.next t) :=
  site_fence_proxy hc fenceCode hf

theorem closingBarSite :
    ∃ i, kernel.code[3610]? = some i ∧ i.op.isLocal = false ∧ i.guard = none :=
  ⟨Shard7.instr_bar_15, Shard7.code_bar_15, rfl, rfl⟩

/-- The last site before return meets the other roles at named barrier 12. -/
theorem closingBar (hc : kernel.code[3610]? = some ins)
    (hid : t.regs 2878 = some (.bits 32 12)) (hn : t.regs 2879 = some (.bits 32 384))
    (hf : Fires 3610 (eventTmpl Assumptions.all L g t ins.op) e o) :
    e = ⟨3610, .bar 12 (if 384 = L.block then none else some 384) .sync⟩ ∧
      o = some (PTX.next t) := by
  have h := site_bar_sync_n (id := 12) (n := 384) hc Shard7.code_bar_15
    (by simp only [readBits, readReg, hid]; rfl) (by decide)
    (by simp only [readBits, readReg, hn]; rfl) (by decide) hf
  change e = ⟨3610, .bar 12 (if 384 = 0 ∨ 384 = L.block then none else some 384) .sync⟩ ∧
    o = some (PTX.next t) at h
  simpa only [Nat.reduceEqDiff, false_or] using h

theorem readyArriveCode :
    kernel.code[3597]? = some ⟨none, .mbarArrive 2783 0 (.imm 0) (.imm 1) false true .cta none⟩ :=
  Shard7.code_mbarArrive_8

theorem freeArriveCode :
    kernel.code[3599]? = some ⟨none, .mbarArrive 2784 0 (.imm 0) (.imm 1) false true .cta none⟩ :=
  Shard7.code_mbarArrive_9

private theorem arrive {pc base : Nat} {u : TState}
    (hc : kernel.code[pc]? = some ⟨none, .mbarArrive base 0 (.imm 0) (.imm 1) false true .cta none⟩)
    (hf : Fires pc (eventTmpl Assumptions.all L g t
      (.mbarArrive base 0 (.imm 0) (.imm 1) false true .cta none)) e (some u)) :
    u = PTX.next t := by
  cases h : mbarLoc L g t base 0 with
  | error f =>
    have htmpl : eventTmpl Assumptions.all L g t
        (.mbarArrive base 0 (.imm 0) (.imm 1) false true .cta none) = .ub f := by
      simp [eventTmpl, tmaTmpl, h, ofExec, widenMbarScope, bind, Except.bind]
    rw [htmpl] at hf
    cases hf.2
  | ok m =>
    obtain ⟨_, _, hu⟩ :=
      site_mbar_arrive_at (bytes := 0) (n := 1) hc hc h rfl rfl hf
    exact Option.some.inj hu

theorem readyArriveNext {u : TState}
    (hf : Fires 3597 (eventTmpl Assumptions.all L g t
      (.mbarArrive 2783 0 (.imm 0) (.imm 1) false true .cta none)) e (some u)) :
    u = PTX.next t :=
  arrive readyArriveCode hf

theorem freeArriveNext {u : TState}
    (hf : Fires 3599 (eventTmpl Assumptions.all L g t
      (.mbarArrive 2784 0 (.imm 0) (.imm 1) false true .cta none)) e (some u)) :
    u = PTX.next t :=
  arrive freeArriveCode hf

/-- Register state after the certified address computation preceding the ready arrival. -/
@[expose]
def readyState (t : TState) (base : BitVec 64) : TState :=
  PTX.next (setReg t 2783 (.bits 32 (truncBits 32
    (truncBits 32 base + truncBits 32 (BitVec.ofInt 64 222792)))))

/-- Prepare the ready arrival's shared address with one certified local instruction. -/
theorem readySetup {base : BitVec 64} (hp : t.pc = 3596) (hf : t.fault = none)
    (hr : t.regs 2788 = some (.bits 32 base)) :
    Core.run kernel Assumptions.all L g 1 t = some (readyState t base) := by
  apply runPath_generic Paths7.path_fence_6_to_mbarArrive_8_ok
  refine execPath_step hp (execInstr_unguarded hf rfl ?_) rfl
  let i := IntInstr.mk .add (.int .s 32) false [some 2783] [.reg 2788, .imm 222792]
  change execLocalA Assumptions.all L g t (.int i) = _
  have he : execLocalA Assumptions.all L g t (.int i) = execInt L g t i := by
    obtain ⟨pc, _, _, _, _, _⟩ := t
    change pc = 3596 at hp
    subst pc
    rfl
  rw [he]
  simp only [i, execInt, readValue, readBits, readReg, hr, bind, Except.bind,
    pure, Except.pure, DType.width]
  rfl

/-- State after computing whether the parity bit differs from the ring slot. -/
@[expose]
def parityState (t : TState) (slot parity : Bool) : TState :=
  let w := Value.bits 16 (if slot then 1 else 0)
  let u := PTX.next (setReg t 449 w)
  let v := PTX.next (setReg u 450 w)
  PTX.next (setReg v 136 (.pred (parity != slot)))

/-- The first three instructions after the free arrival compute the next parity predicate. -/
theorem paritySetup {slot parity : Bool} (hp : t.pc = 3600) (hf : t.fault = none)
    (hs : t.regs 2988 = some (.bits 32 (if slot then 1 else 0)))
    (hb : t.regs 351 = some (.bits 16 (if parity then 1 else 0))) :
    Core.run kernel Assumptions.all L g 3 t = some (parityState t slot parity) := by
  have hcode : checkCodeTable kernel (Paths7.path_mbarArrive_9_branch.take 3) :=
    congrArg (List.take 3) Paths7.path_mbarArrive_9_branch_ok
  apply runPath_generic hcode
  let w := Value.bits 16 (if slot then 1 else 0)
  let u := PTX.next (setReg t 449 w)
  let v := PTX.next (setReg u 450 w)
  refine execPath_step (t1 := u) hp (execInstr_unguarded hf rfl ?_) ?_
  · let i : CvtInstr :=
      { dst := .int .u 16, src := .int .u 32, d := 449, srcs := [.reg 2988] }
    change execLocalA Assumptions.all L g t (.cvt i) = _
    have he : execLocalA Assumptions.all L g t (.cvt i) = execCvt L g t i := by
      obtain ⟨pc, _, _, _, _, _⟩ := t
      change pc = 3600 at hp
      subst pc
      rfl
    rw [he]
    cases slot <;> simp [i, u, w, execCvt, readBits, readValue, readReg, hs, bind, Except.bind,
      pure, Except.pure] <;> rfl
  have hup : u.pc = 3601 := by simp [u, PTX.next, setReg, hp]
  refine execPath_step (t1 := v) hup (execInstr_unguarded hf rfl ?_) ?_
  · let i := IntInstr.mk .and (.int .b 16) false [some 450] [.reg 449, .imm 255]
    change execLocalA Assumptions.all L g u (.int i) = _
    have he : execLocalA Assumptions.all L g u (.int i) = execInt L g u i := by
      generalize h : u = z at hup ⊢
      obtain ⟨pc, _, _, _, _, _⟩ := z
      change pc = 3601 at hup
      subst pc
      rfl
    rw [he]
    have hr : u.regs 449 = some w := by simp [u, PTX.next, setReg]
    cases slot <;> simp [i, v, w, execInt, readBits, readReg, hr, bind, Except.bind,
      pure, Except.pure, DType.width] <;> rfl
  have hvp : v.pc = 3602 := by simp [v, u, PTX.next, setReg, hp]
  refine execPath_step hvp (execInstr_unguarded hf rfl ?_) rfl
  let i := IntInstr.mk (.setp .ne none) (.int .b 16) false [some 136] [.reg 351, .reg 450]
  change execLocalA Assumptions.all L g v (.int i) = .ok (parityState t slot parity)
  have he : execLocalA Assumptions.all L g v (.int i) = execInt L g v i := by
    generalize h : v = z at hvp ⊢
    obtain ⟨pc, _, _, _, _, _⟩ := z
    change pc = 3602 at hvp
    subst pc
    rfl
  rw [he]
  have h1 : v.regs 351 = some (.bits 16 (if parity then 1 else 0)) := by
    simpa [v, u, PTX.next, setReg, Function.update_apply] using hb
  have h2 : v.regs 450 = some w := by simp [v, PTX.next, setReg]
  cases slot <;> cases parity <;>
    simp [i, w, execInt, readBits, readReg, h1, h2, bind, Except.bind,
      pure, Except.pure, DType.width, parityState] <;> rfl

abbrev nextCount (cnt : BitVec 64) : BitVec 64 :=
  truncBits 32 (truncBits 32 cnt + truncBits 32 (BitVec.ofInt 64 1))

/-- State just before the loop's branch after updating parity, slot, and counter. -/
@[expose]
def advanceState (t : TState) (slot parity : Bool) (cnt : BitVec 64) : TState :=
  let n := nextCount cnt
  let u := PTX.next (setReg t 457 (.bits 16 (if parity then 1 else 0)))
  let v := PTX.next (setReg u 2988 (.bits 32 (if slot then 0 else 1)))
  let w := PTX.next (setReg v 2987 (.bits 32 n))
  PTX.next (setReg w 137 (.pred (PTX.compare .ne .b 32 (truncBits 32 n) 0)))

/-- The certified ring update preserves the loop's carried registers. -/
theorem advanceSetup {slot parity : Bool} {cnt : BitVec 64}
    (hp : t.pc = 3603) (hf : t.fault = none)
    (hs : t.regs 2789 = some (.bits 32 (if slot then 4294967294 else 4294967295)))
    (hb : t.regs 136 = some (.pred parity)) (hn : t.regs 2987 = some (.bits 32 cnt)) :
    Core.run kernel Assumptions.all L g 4 t = some (advanceState t slot parity cnt) := by
  have hcode : checkCodeTable kernel ((Paths7.path_mbarArrive_9_branch.drop 3).take 4) :=
    congrArg (fun (entries : List (Option Instr)) => (entries.drop 3).take 4)
      Paths7.path_mbarArrive_9_branch_ok
  apply runPath_generic hcode
  let u := PTX.next (setReg t 457 (.bits 16 (if parity then 1 else 0)))
  let v := PTX.next (setReg u 2988 (.bits 32 (if slot then 0 else 1)))
  let w := PTX.next (setReg v 2987 (.bits 32 (nextCount cnt)))
  refine execPath_step (t1 := u) hp (execInstr_unguarded hf rfl ?_) ?_
  · let i := IntInstr.mk .selp (.int .b 16) false [some 457] [.imm 1, .imm 0, .reg 136]
    change execLocalA Assumptions.all L g t (.int i) = .ok u
    have he : execLocalA Assumptions.all L g t (.int i) = execMove L g t (.int i) := by
      obtain ⟨pc, _, _, _, _, _⟩ := t
      change pc = 3603 at hp
      subst pc
      rfl
    rw [he]
    cases parity <;> simp [i, u, execMove, readValue, readBits, readReg, hb,
      bind, Except.bind, pure, Except.pure, Value.bytes, DType.width] <;> rfl
  have hup : u.pc = 3604 := by simp [u, PTX.next, setReg, hp]
  refine execPath_step (t1 := v) hup (execInstr_unguarded hf rfl ?_) ?_
  · let i := IntInstr.mk .and (.int .b 32) false [some 2988] [.reg 2789, .imm 1]
    change execLocalA Assumptions.all L g u (.int i) = .ok v
    have he : execLocalA Assumptions.all L g u (.int i) = execInt L g u i := by
      generalize h : u = z at hup ⊢
      obtain ⟨pc, _, _, _, _, _⟩ := z
      change pc = 3604 at hup
      subst pc
      rfl
    rw [he]
    have hr : u.regs 2789 = t.regs 2789 := by simp [u, PTX.next, setReg]
    cases slot <;> simp [i, v, execInt, readBits, readReg, hr, hs, bind, Except.bind,
      pure, Except.pure, DType.width] <;> rfl
  have hvp : v.pc = 3605 := by simp [v, u, PTX.next, setReg, hp]
  refine execPath_step (t1 := w) hvp (execInstr_unguarded hf rfl ?_) ?_
  · let i := IntInstr.mk .add (.int .s 32) false [some 2987] [.reg 2987, .imm 1]
    change execLocalA Assumptions.all L g v (.int i) = .ok w
    have he : execLocalA Assumptions.all L g v (.int i) = execInt L g v i := by
      generalize h : v = z at hvp ⊢
      obtain ⟨pc, _, _, _, _, _⟩ := z
      change pc = 3605 at hvp
      subst pc
      rfl
    rw [he]
    have hr : v.regs 2987 = some (.bits 32 cnt) := by
      simpa [v, u, PTX.next, setReg, Function.update_apply] using hn
    simp only [i, w, nextCount, execInt, readValue, readBits, readReg, hr, DType.width,
      bind, Except.bind, pure, Except.pure]
  have hwp : w.pc = 3606 := by simp [w, v, u, PTX.next, setReg, hp]
  refine execPath_step hwp (execInstr_unguarded hf rfl ?_) rfl
  let i := IntInstr.mk (.setp .ne none) (.int .b 32) false [some 137] [.reg 2987, .imm 0]
  change execLocalA Assumptions.all L g w (.int i) = .ok (advanceState t slot parity cnt)
  have he : execLocalA Assumptions.all L g w (.int i) = execInt L g w i := by
    generalize h : w = z at hwp ⊢
    obtain ⟨pc, _, _, _, _, _⟩ := z
    change pc = 3606 at hwp
    subst pc
    rfl
  rw [he]
  have hr : w.regs 2987 = some (.bits 32 (nextCount cnt)) := by simp [w, PTX.next, setReg]
  simp only [i, advanceState, execInt, readBits, readReg, hr, DType.width,
    bind, Except.bind, pure, Except.pure]
  rfl

/-- A scalar store starts its certified continuation with the register file intact. -/
theorem storeStep {C : SiteMachine .inline kernel Assumptions.all L g} {d : C.D}
    {a : MemAccess} (hc : kernel.code[C.pc d]? = some ⟨none, .mem a⟩)
    (hk : a.kind = .store) (hlen : a.srcs.length = 1)
    (hsub : ∀ {t}, C.AtD d t → t.sub = 0)
    (hnext : ∀ {t} loc bs, C.AtD d t → C.inv d →
      ∃ d' u, C.next d ⟨C.pc d, .wr loc bs⟩ = some (some d') ∧
        Relation.ReflTransGen (Tau kernel Assumptions.all L g)
          {t with pc := t.pc + 1, sub := 0} u ∧ C.AtD d' u ∧ C.inv d') :
    C.StepFor d e := by
  intro t u i ha hi hc' hf
  obtain rfl := Option.some.inj (hc'.symm.trans hc)
  obtain ⟨loc, bs, rfl, rfl⟩ := Core.fires_st hk hf
  have hcont := hnext loc bs ha hi
  simp only [afterStore, hsub ha, hlen, Nat.zero_add, Nat.lt_irrefl, ite_false]
  exact .inl (.inr hcont)

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.DequantV5
