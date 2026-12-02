-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.FlashMlaSparseDecodeH64.Assumptions
public import Lemmas.V5.Core.Exec
import Kernels.FlashMlaSparseDecodeH64.Proof.Cert.Shard0
import Kernels.FlashMlaSparseDecodeH64.Proof.Cert.Shard1
import Lemmas.V5.Cert.SymExec
import Lemmas.V5.SiteStep.Sync
import Lemmas.V5.SiteStep.Tma

public section

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0V5
open PTX PTX.V5 PTX.V5.Cert

variable {L : Launch} {g : Nat} {t : TState} {ins : Instr} {e : Event} {o : Option TState}

theorem acquireCode : kernel.code[103]? = some ⟨none, .setMaxReg true 224⟩ :=
  Shard0.code_setMaxReg_0

/-- Warpgroup 0 acquires registers before reading its parameters. -/
theorem acquire (hc : kernel.code[103]? = some ins)
    (hf : Fires 103 (eventTmpl Assumptions.all L g t ins.op) e o) :
    ∃ inst, e = ⟨103, .setMaxReg true 224 inst⟩ ∧ o = some (PTX.next t) :=
  site_set_max_reg hc acquireCode rfl hf

theorem acquireNext {u : TState}
    (hf : Fires 103 (eventTmpl Assumptions.all L g t (.setMaxReg true 224)) e (some u)) :
    u = PTX.next t := by
  obtain ⟨_, _, hu⟩ := acquire acquireCode hf
  exact Option.some.inj hu

theorem waitCode : kernel.code[198]? = some ⟨none, .bulkWait .read 0⟩ :=
  Shard0.code_bulkCopy_0

/-- The last-store barrier is reached after the bulk-group read wait. -/
theorem waitLastStore (hc : kernel.code[198]? = some ins)
    (hf : Fires 198 (eventTmpl Assumptions.all L g t ins.op) e o) :
    e = ⟨198, .bulkWait .read 0⟩ ∧ o = some (PTX.next t) :=
  site_bulk_wait hc waitCode hf

theorem waitNext {u : TState}
    (hf : Fires 198 (eventTmpl Assumptions.all L g t (.bulkWait .read 0)) e (some u)) :
    u = PTX.next t :=
  Option.some.inj (waitLastStore waitCode hf).2

theorem arriveCode :
    kernel.code[200]? = some ⟨none, .mbarArrive 938 0 (.imm 0) (.imm 1) false true .cta none⟩ :=
  Shard0.code_mbarArrive_0

theorem arriveNext {u : TState}
    (hf : Fires 200 (eventTmpl Assumptions.all L g t
      (.mbarArrive 938 0 (.imm 0) (.imm 1) false true .cta none)) e (some u)) :
    u = PTX.next t := by
  cases h : mbarLoc L g t 938 0 with
  | error f =>
    have htmpl : eventTmpl Assumptions.all L g t
        (.mbarArrive 938 0 (.imm 0) (.imm 1) false true .cta none) = .ub f := by
      simp [eventTmpl, tmaTmpl, h, ofExec, widenMbarScope, bind, Except.bind]
    rw [htmpl] at hf
    cases hf.2
  | ok m =>
    obtain ⟨_, _, hu⟩ := site_mbar_arrive_at (bytes := 0) (n := 1)
      arriveCode arriveCode h rfl rfl hf
    exact Option.some.inj hu

/-- Compute the barrier address in the one local instruction after the bulk wait. -/
theorem arriveSetup {base : BitVec 64} (hp : t.pc = 199) (hf : t.fault = none)
    (hr : t.regs 940 = some (.bits 32 base)) :
    Core.run kernel Assumptions.all L g 1 t =
      some (PTX.next (setReg t 938 (.bits 32 (truncBits 32
        (truncBits 32 base + truncBits 32 (BitVec.ofInt 64 222768)))))) := by
  apply runPath_generic Paths0.path_bulkCopy_0_to_mbarArrive_0_ok
  refine execPath_step hp (execInstr_unguarded hf rfl ?_) rfl
  let i := IntInstr.mk .add (.int .s 32) false [some 938] [.reg 940, .imm 222768]
  change execLocalA Assumptions.all L g t (.int i) = _
  have he : execLocalA Assumptions.all L g t (.int i) = execInt L g t i := by
    obtain ⟨pc, _, _, _, _, _⟩ := t
    change pc = 199 at hp
    subst pc
    rfl
  rw [he]
  simp only [i, execInt, readValue, readBits, readReg, hr, bind, Except.bind,
    pure, Except.pure, DType.width]

theorem voteCode : kernel.code[578]? = some
    ⟨none, .warp ⟨.vote .any false, some .pred, [some 1], [.reg 109], some (.reg 1112)⟩⟩ :=
  Shard1.code_vote_0

private theorem voteOutcome (hc : kernel.code[578]? = some ins) {bits : BitVec 64}
    (hm : readBits L g t 32 (.reg 1112) = .ok bits)
    (hf : Fires 578 (eventTmpl Assumptions.all L g t ins.op) e o) :
    (∃ p r, e = ⟨578, .voteMode .any bits.toNat p r⟩ ∧
      o = some (PTX.next (setReg t 1 (.pred r)))) ∨
      ∃ f, e.kind = .ub f ∧ o = none := by
  obtain rfl := Option.some.inj (hc.symm.trans voteCode)
  change Fires _ (voteModeTmpl L g t .any 1 109 false (.reg 1112)) e o at hf
  by_cases hmem : electMember bits.toNat (laneOf L g)
  · by_cases hw : maskInWarp L g bits.toNat
    · cases hp : readPred L g t (.reg 109) with
      | ok p =>
        obtain ⟨r, he, hu⟩ := site_vote_any (A := Assumptions.all)
          voteCode voteCode hm hp hmem hw hf
        exact .inl ⟨_, r, he, hu⟩
      | error f =>
        simp only [voteModeTmpl, hm, hp] at hf
        exact .inr ⟨f, congrArg Event.kind hf.1, hf.2⟩
    · cases hp : readPred L g t (.reg 109) <;>
        simp only [voteModeTmpl, hm, hp, hmem, hw, ↓reduceIte] at hf <;>
        exact .inr ⟨_, congrArg Event.kind hf.1, hf.2⟩
  · cases hp : readPred L g t (.reg 109) <;>
      simp only [voteModeTmpl, hm, hp, hmem, ↓reduceIte] at hf <;>
      exact .inr ⟨_, congrArg Event.kind hf.1, hf.2⟩

/-- The softmax vote preserves the mask on success and reports an invalid operand as UB. -/
theorem vote (hc : kernel.code[578]? = some ins) {bits : BitVec 64}
    (hm : readBits L g t 32 (.reg 1112) = .ok bits)
    (hf : Fires 578 (eventTmpl Assumptions.all L g t ins.op) e o) :
    (∃ p r, e.kind = .voteMode .any bits.toNat p r) ∨ ∃ f, e.kind = .ub f := by
  rcases voteOutcome hc hm hf with ⟨p, r, he, -⟩ | ⟨f, he, -⟩
  · exact .inl ⟨p, r, congrArg Event.kind he⟩
  · exact .inr ⟨f, he⟩

/-- A continuing vote writes its result before the rescale branch. -/
theorem voteNext {u : TState} (hc : kernel.code[578]? = some ins)
    (hf : Fires 578 (eventTmpl Assumptions.all L g t ins.op) e (some u)) :
    ∃ m p r, e = ⟨578, .voteMode .any m p r⟩ ∧ u = PTX.next (setReg t 1 (.pred r)) := by
  cases hm : readBits L g t 32 (.reg 1112) with
  | error f =>
    obtain rfl := Option.some.inj (hc.symm.trans voteCode)
    change Fires _ (voteModeTmpl L g t .any 1 109 false (.reg 1112)) e (some u) at hf
    simp only [voteModeTmpl, hm] at hf
    cases hf.2
  | ok bits =>
    rcases voteOutcome hc hm hf with ⟨p, r, he, hu⟩ | ⟨_, _, hu⟩
    · exact ⟨bits.toNat, p, r, he, Option.some.inj hu⟩
    · cases hu

/-- Seed the rescale factor and negate the vote before the branch at the end of the path. -/
theorem prepareVoteBranch {r : Bool} (hp : t.pc = 579) (hf : t.fault = none)
    (hr : t.regs 1 = some (.pred r)) :
    Core.run kernel Assumptions.all L g 2 t =
      some (PTX.next (setReg (PTX.next (setReg t 2951 (.bits 32 1065353216))) 110
        (.pred (!r)))) := by
  have hc : checkCodeTable kernel (Paths1.path_vote_0_branch.take 2) := by
    exact congrArg (List.take 2) Paths1.path_vote_0_branch_ok
  apply runPath_generic hc
  let m : MoveInstr := ⟨.scalar, .int .b 32, [some 2951], [.f32imm 1065353216]⟩
  let i : IntInstr := ⟨.not, .pred, false, [some 110], [.reg 1]⟩
  let u := PTX.next (setReg t 2951 (.bits 32 1065353216))
  have hmove : execLocalA Assumptions.all L g t (.move m) = .ok u := by
    have he : execLocalA Assumptions.all L g t (.move m) = execMove L g t (.move m) := by
      obtain ⟨pc, _, _, _, _, _⟩ := t
      change pc = 579 at hp
      subst pc
      rfl
    rw [he]
    simp [u, m, execMove, readValue, readBits, DType.width, Value.bytes,
      bind, Except.bind, pure, Except.pure]
  have hup : u.pc = 580 := by simp [u, PTX.next, setReg, hp]
  have hur : u.regs 1 = some (.pred r) := by
    simpa [u, PTX.next, setReg, Function.update_apply] using hr
  have hnot : execLocalA Assumptions.all L g u (.int i) =
      .ok (PTX.next (setReg u 110 (.pred (!r)))) := by
    have he : execLocalA Assumptions.all L g u (.int i) = execInt L g u i := by
      generalize hu : u = v at hup ⊢
      obtain ⟨pc, _, _, _, _, _⟩ := v
      change pc = 580 at hup
      subst pc
      rfl
    rw [he]
    simp only [i, execInt, DType.width, ↓reduceIte, readPred, readReg, hur, bind, Except.bind,
      pure, Except.pure]
  exact execPath_step hp (execInstr_unguarded hf rfl hmove)
    (execPath_step hup (execInstr_unguarded hf rfl hnot) rfl)

theorem voteBranchCode :
    kernel.code[581]? = some ⟨some (110, false), .bra 586 false⟩ :=
  codeTable_getElem? Paths1.path_vote_0_branch_ok
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0V5
