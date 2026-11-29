-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.InklingRelDecode.Proof.Lib.BarOne
public import Kernels.InklingRelDecode.Assumptions
public import Lemmas.Flow.NotRegister
public import Kernels.InklingRelDecode.Proof.Lib.Slots
import Lemmas.Flow.NotBulk
import Lemmas.Flow.TmemOperands
import Kernels.InklingRelDecode.Proof.Cert.Code5

public section
namespace PTX.Kernels.InklingRelDecode.Proof.Lib
open PTX PTX.Flow

@[expose] def zeroSite (p : Nat) := decide (p ∈ BarRow.fullZeroSites++BarRow.halfZeroSites)

private def zeroOpcode : Op → Bool
  | .barSync (.imm 0) true | .barSyncN (.imm 0) (.imm 128) true => true
  | _ => false

private theorem opcodes : (BarRow.fullZeroSites++BarRow.halfZeroSites).all
    (fun p => (kernel.code[p]?).any (fun ins => zeroOpcode ins.op))=true := by decide +kernel

/-- For ordinary events the decoded pc counts exactly one barrier-zero
arrival at every listed site and nowhere else. -/
theorem zero_event {L m X i e} (hX : Consistent L kernel Assumptions.all m X) (hb : L.block=256)
    (get : X.get i=some e) (nu : ∀ f, e.kind≠.ub f) :
    Execution.isBarId 0 e=zeroSite e.pc := by
  cases test : zeroSite e.pc with
  | false =>
    cases bar : Execution.isBarId 0 e with
    | false => rfl
    | true =>
      obtain ⟨p,k⟩ := e
      cases k <;> simp [Execution.isBarId] at bar
      subst bar
      obtain ⟨_,one|full|half⟩ := recorded_bar hX hb get
      · cases one.1
      · exact (Bool.noConfusion (test.symm.trans
          (decide_eq_true (List.mem_append_left _ full.2.2))))
      · exact (Bool.noConfusion (test.symm.trans
          (decide_eq_true (List.mem_append_right _ half.2.2))))
  | true =>
    obtain ⟨f,bad⟩|⟨_,ins,_,_,code,fire⟩ := get_source hX get
    · exact (nu f bad).elim
    have hit := List.all_eq_true.mp opcodes e.pc (of_decide_eq_true test)
    rw [code] at hit
    change zeroOpcode ins.op=true at hit
    unfold zeroOpcode at hit
    split at hit <;> try contradiction
    · rename_i op
      rw [op] at fire
      have kind : e.kind=.bar 0 none .sync := congrArg Event.kind fire.1
      simp [Execution.isBarId,kind]
    · rename_i op
      rw [op] at fire
      have kind := fires_barSyncN_imm (id := 0) (n := 128) (by decide) (by decide)
        (by decide) (by decide) (by rw [hb]; decide) fire
      have shape := congrArg Event.kind kind
      simp [Execution.isBarId,shape]

end PTX.Kernels.InklingRelDecode.Proof.Lib
end

public section
namespace PTX.Kernels.InklingRelDecode.Proof.Lib
open PTX PTX.Flow

/-- The positions of the `setmaxnreg` instructions. -/
@[expose] def requestPcs : List Nat := [27,574,2333,2336,2337,2344,2420,2422,2555,2847]

/-- The direction and count of the `setmaxnreg` at a position. -/
@[expose] def requestAt (pc : Nat) : Option (Bool × Nat) :=
  match kernel.code[pc]? with
  | some ins => match ins.op with
    | .setMaxReg inc n => some (inc,n)
    | _ => none
  | none => none

@[expose] def reqCheckSite (x : Instr × Nat) : Bool :=
  match x.1.op with
  | .setMaxReg _ n => decide (x.2 ∈ requestPcs) && SetMaxNReg.validCount n
  | _ => !decide (x.2 ∈ requestPcs)

theorem reqChecked : kernel.code.zipIdx.all reqCheckSite = true := by decide +kernel

/-- A step fired at a position produces a request exactly at the listed positions, with the
direction and count of the instruction. -/
theorem request_fires {A L g t pc e o ins} (hc : kernel.code[pc]? = some ins)
    (hf : Fires pc (eventTmpl A L g t ins.op) e o) :
    SetMaxNReg.isRequest e = decide (pc ∈ requestPcs) ∧
      ∀ inc n inst, e.kind = .setMaxReg inc n inst → requestAt pc = some (inc,n) := by
  have h := List.all_eq_true.mp reqChecked (ins,pc) (List.mem_zipIdx_iff_getElem?.mpr hc)
  have key : requestAt pc = match ins.op with | .setMaxReg inc n => some (inc,n) | _ => none := by
    simp only [requestAt,hc]
    rfl
  simp only [reqCheckSite] at h
  cases hop : ins.op with
  | setMaxReg inc n =>
    rw [hop] at h hf
    simp only [Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨inst,rfl⟩ := fires_of_setMaxReg_op h.2 hf
    refine ⟨by simp [SetMaxNReg.isRequest,h.1],fun i m _ hk => ?_⟩
    simp only [Kind.setMaxReg.injEq] at hk
    obtain ⟨rfl,rfl,-⟩ := hk
    simp [key,hop]
  | _ =>
    have none_ : ∀ inc n inst, e.kind ≠ .setMaxReg inc n inst := fun inc n inst hk => by
      have := fires_setMaxReg_op hf hk
      rw [hop] at this
      cases this
    have not_ : pc ∉ requestPcs := by
      rw [hop] at h
      simpa using h
    refine ⟨?_,fun inc n inst hk => (none_ inc n inst hk).elim⟩
    obtain ⟨p,k⟩ := e
    cases k <;> simp [SetMaxNReg.isRequest,not_]
    rename_i inc n inst
    exact none_ inc n inst rfl

end PTX.Kernels.InklingRelDecode.Proof.Lib
end

public section
namespace PTX.Kernels.InklingRelDecode.Proof.Lib

/-- What an event at position `p` with `c` barrier-1 events and `r` register requests before it
satisfies: the position of each request fixes `c` and `r` (the dispatch loop's, up to the round),
a barrier-1 event after zero or two barrier-1 events follows one or two requests, and an exit
follows three barrier-1 events. -/
@[expose] def ledgerOk (p c r : Nat) : Bool :=
  (!decide (p ∈ requestPcs) ||
    (p == 27 && c == 0 && r == 0) || (p == 574 && c == 1 && r == 1) ||
    (p == 2847 && c == 3 && r == 2) || (p == 2337 && r % 3 == 0) ||
    ((p == 2333 || p == 2344 || p == 2422) && c == 1 && r == 1) ||
    ((p == 2336 || p == 2420 || p == 2555) && c == 3 && r == 2)) &&
  (!decide (p ∈ barOneSites) ||
    ((c != 0 || decide (1 ≤ r)) && (c != 2 || decide (2 ≤ r)))) &&
  (p != 2855 || decide (3 ≤ c))

/-- The requests of the default partition. -/
@[expose] def dataReq (p : Nat) : Bool := p == 27 || p == 574 || p == 2847

/-- The requests of the worker warps. -/
@[expose] def workerReq (p : Nat) : Bool := [2333,2336,2337,2344,2420,2422,2555].contains p

end PTX.Kernels.InklingRelDecode.Proof.Lib
end

public section

/-! # The clocks of the generations of the whole-CTA barrier

Barrier 1 has four generations in a launch: the publication of the roles (281), the setup of
the loop (289), the end of the loop (`finish + 276`) and the second dispatch round
(`finish + 288`). Every role's state at a rendezvous of the barrier is at the clock of its
generation, and its other states with `n` earlier rendezvous are earlier than generation `n`. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Lib

/-- The half-CTA rendezvous of the Softmax loop. -/
@[expose] def loopBarPcs : List Nat := [999, 1012, 2241, 2251, 2326]

/-- The clock of generation `n` of barrier 1. -/
@[expose] def barCap (n : Nat) : Nat :=
  if n = 0 then Slots.publish else if n = 1 then Slots.reuse
  else if n = 2 then Slots.finish + 276 else Slots.finish + 288

theorem barCap_lt {a b : Nat} (h : a < b) (hb : b ≤ 3) : barCap a < barCap b := by
  unfold barCap Slots.publish Slots.reuse Slots.finish Slots.frame Slots.stride
  split_ifs <;> omega

theorem barCap_le {a b : Nat} (h : a ≤ b) (hb : b ≤ 3) : barCap a ≤ barCap b := by
  rcases Nat.lt_or_ge a b with h | h'
  · exact (barCap_lt h hb).le
  · rw [Nat.le_antisymm h h']

/-- **What a role says about its states' clocks against barrier 1**: a state with `n ≤ 3`
earlier rendezvous is at or before generation `n`, strictly unless it stands at a rendezvous,
where it is exactly at it. -/
@[expose] def BarCapAt (time pc phase : Nat) : Prop :=
  (pc ∈ barOneSites → phase ≤ 3) ∧ (phase ≤ 3 → time ≤ barCap phase ∧
    (pc ∈ barOneSites → time = barCap phase) ∧ (pc ∉ barOneSites → time < barCap phase))

/-- **The lower clock of a state after `phase` rendezvous of barrier 1**: it is later than the
generation it has passed. -/
@[expose] def BarLow (time phase : Nat) : Prop := 1 ≤ phase → phase ≤ 4 → barCap (phase - 1) < time

end PTX.Kernels.InklingRelDecode.Proof.Lib
end
