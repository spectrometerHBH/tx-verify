-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.InklingRelDecode.Proof.Contracts
public import Kernels.InklingRelDecode.Assumptions
public import Kernels.InklingRelDecode.Spec
public import Lemmas.V5.Core.Values
import Tactics.KernelRfl
public import Lemmas.V5.Machine
public import Lemmas.V5.Domain.Trace
public import Lemmas.Hw.CtaBarrier.CtaBarrierIdSourceCount
public import Lemmas.Hw.Tmem.PairProtocol
public import Kernels.InklingRelDecode.Proof.Ref.Startup

/-! ## Startup.Machine -/

section

public section

namespace PTX.Kernels.InklingRelDecode.Proof.Startup
open PTX.V5.Core (b32 b64)

noncomputable section
/-- The warp index of a thread of the CTA. -/
abbrev warpOf (L : Launch) (g : Nat) : Nat := g % L.block / 32

/-- The shared base as `mov.b32` gives it. -/
@[expose] def baseW (L : Launch) : BitVec 64 := truncBits 32 (BitVec.ofNat 64 (L.sharedBase + 0))

/-- Payload of the seven parameter loads between the shuffle and the prologue. -/
@[expose] def exitValue (L : Launch) (Q : Params) (r : Nat) : Value :=
  match r with
  | 525 => .bits 32 (truncBits 32 ((L.params (param "15")).getD 0))
  | 526 => .bits 32 (truncBits 32 (BitVec.ofNat 64 Q.strideQ))
  | 527 => .bits 32 (truncBits 32 (BitVec.ofNat 64 Q.strideRel))
  | 2018 => .bits 64 (truncBits 64 (BitVec.ofNat 64 Q.qBase))
  | 2019 => .bits 64 (truncBits 64 (BitVec.ofNat 64 Q.relBase))
  | 2021 => .bits 64 (truncBits 64 (BitVec.ofNat 64 Q.seqBase))
  | 2022 => .bits 64 (truncBits 64 (BitVec.ofNat 64 Q.cuBase))
  | _ => b32 0

@[expose] def SharedOk (L : Launch) : Prop :=
  L.sharedBase % 1024 = 0 ∧ L.sharedBase + 213340 ≤ 2 ^ 18

theorem sharedOk_of_pre {P : Params} {mem0 : Mem0} (hpre : Pre P L mem0) : SharedOk L :=
  ⟨hpre.sharedAlignment, hpre.sharedRange⟩

/-- Registers defined or inherited by the startup at the allocation and shuffle sites. -/
@[expose] def tableRegisters : List Nat :=
  [Ref.Startup.regP3, Ref.Startup.regTid, Ref.Startup.regTmem, Ref.Startup.regWarp,
    Ref.Startup.regRecv, Ref.Startup.regStrideBt, Ref.Startup.regPageRows,
    Ref.Startup.regHeadRows, Ref.Startup.regHeadCols, Ref.Startup.regSplits,
    Ref.Startup.regSmem, Ref.Startup.regKvDesc, Ref.Startup.regBt]

theorem tableRegisters_eq :
    tableRegisters = [3, 462, 463, 464, 465, 528, 529, 530, 531, 532, 534, 1949, 2020] := by
  kernel_rfl

/-- Values at the allocation and shuffle sites, in the order of `tableRegisters`. -/
@[expose] def table (L : Launch) (g : Nat) (Q : Params) (w : Value) : List (Nat × Value) :=
  List.zip tableRegisters
    [.pred (decide (g % L.block < 32)), b32 (g % L.block), w,
      b32 (warpOf L g), b32 (warpOf L g), b32 (Q.strideBt % 2 ^ 32),
      b32 (Q.pageRows % 2 ^ 32), b32 (Q.headRows % 2 ^ 32), b32 (Q.headCols % 2 ^ 32),
      b32 (Q.splits % 2 ^ 32), .bits 32 (baseW L), .ptr 64 true (.param (param "1")) 0,
      b64 Q.btBase]

/-- Registers available at the entry and the parameter loads on the path to pc 27. -/
@[expose] def preValueOf (L : Launch) (g : Nat) (Q : Params) (w : Value) (r : Nat) : Value :=
  ((table L g Q w).lookup r).getD
    (exitValue L Q r)

/-- The shared base as the register `%r73` (`mov.b32 %r73, global_smem`) holds it. -/
theorem sb_toNat {L : Launch} (hS : SharedOk L) :
    (BitVec.ofNat 64 (L.sharedBase + 0)).toNat % 2 ^ 32 = L.sharedBase := by
  have := hS.2
  simp only [BitVec.toNat_ofNat]
  omega

/-- The kernel parameters the code up to pc 12 reads, with their values. -/
@[expose] def startParams (Q : Params) : List (String × Nat) :=
  [(param "18", Q.strideBt), (param "21", Q.pageRows), (param "22", Q.headRows),
   (param "23", Q.headCols), (param "24", Q.splits), (param "7", Q.btBase)]

theorem trunc32 (x : Nat) : truncBits 32 (BitVec.ofNat 64 x) = BitVec.ofNat 64 (x % 2 ^ 32) := by
  apply BitVec.eq_of_toNat_eq
  simp only [truncBits, BitVec.toNat_ofNat]
  have h : (2 : Nat) ^ 32 ∣ 2 ^ 64 := Nat.pow_dvd_pow 2 (by decide)
  rw [Nat.mod_mod_of_dvd _ h]

theorem trunc64 (x : Nat) : truncBits 64 (BitVec.ofNat 64 x) = BitVec.ofNat 64 x := by
  apply BitVec.eq_of_toNat_eq
  simp [truncBits, BitVec.toNat_ofNat]

/-- In a launch whose CTA is `(block, 1, 1)`, `%tid.x` is the thread's index in the CTA. -/
theorem tidOf_x {L : Launch} (hn : L.ntid = ⟨L.block, 1, 1⟩) (g : Nat) :
    ((L.tidOf g).get .x) = g % L.block := by
  simp only [Launch.tidOf, Dim3.coord, hn, Nat.mod_mod, Nat.mod_one, Nat.mul_one]
  rcases Nat.eq_zero_or_pos L.block with h0 | hpos
  · simp [h0, Dim3.get]
  · simp [Dim3.get]



end

end PTX.Kernels.InklingRelDecode.Proof.Startup
end

public section

/-! # The startup of every thread as a site machine

Every thread of the CTA runs the same code from its first instruction to the branch on the warp
index (pc 19). The ABI prefix (pc 0 to 10: parameter words, `%tid.x`, `%p3 = tid < 32`, the shared
base) has no event. Then:

* pc 11: `@%p3 tcgen05.alloc.cta_group::1 [global_smem], 512` (warp 0; lane 0 also stores the
  allocated address, the instruction's second sub-step);
* pc 12: `bar.sync 0`; pc 13: `ld.shared.b32 %r2, [global_smem]` (the Tensor Memory base word);
  pc 14: `bar.sync 0`; pc 15: `@%p3 tcgen05.relinquish_alloc_permit`;
* pc 17: `shfl.sync.idx.b32 %r4, %r3, 0, 31, -1` (the warp index from lane 0), then
  `setp.lt.u32 %p4, %r4, 4` and `@!%p4 bra` (pc 18, 19).

On `%p4` the thread runs the parameter loads of pc 20 to 26 and reaches pc 27 (`enter .dp`, the
default partition's first event, `setmaxnreg.inc`); otherwise it runs pc 2331, 2332 and reaches
pc 2337 (`enter .worker`, the worker dispatch loop's head).

The machine follows every value an event returns (plan rule M1): the base word is recorded as
the number `tm` when it is a 32-bit word (`word32`), the received word as `x` when it
is a 32-bit word; the base word register holds the value the load returned whatever its kind
(`w`; a word of another kind, four bytes stored whole as a float or a pointer, records `tm = 0`),
and the roles are entered with it. Bytes that rebuild to no value are a death (`none`: Core's load
faults). So no state of the startup stops on what the load returned, and the threads are
followed through it with no source of the base word (`Common/Staged/Early.lean`). A
received word of another kind stops the machine (`some none`). The branch is the code's
comparison on `x`. The states `enter r` are the fragment's exits; the glue
(`Proof/Common/Roles.lean`) replaces each by its role's first state.

The register table is the common start's (`Startup.table`, which mirrors the code), with
`%r2` the recorded word, `%r4` the received word and `%r5 = num_splits << 7` (pc 2331); the
registers the parameter loads of pc 20 to 26 write are the prologue's first values
(`exitValue`). -/

namespace PTX.Kernels.InklingRelDecode.Proof.Startup
open PTX.V5.Core (b32 b64)
open PTX.Kernels.InklingRelDecode

noncomputable section

export Ref.Startup (Entry.pc Site.pc Site.sub D word32 entryOf succ Inv init live_site)

/-- The registers the startup computes, as functions of the recorded words. -/
@[expose] def values (Q : Params) (L : Launch) (g : Nat) (d : D) : List (Nat × Value) :=
  (465, .bits 32 d.x) ::
    (466, .bits 32 (truncBits 32 (truncBits 32 (BitVec.ofNat 64 (Q.splits % 2 ^ 32)) <<< 7))) ::
    Startup.table L g Q d.w

/-- The value of register `r` at state `d`: the table's, else the prologue's first value. -/
@[expose] def valueOf (Q : Params) (L : Launch) (g : Nat) (d : D) (r : Nat) : Value :=
  ((values Q L g d).lookup r).getD
    (exitValue L Q r)


end
end PTX.Kernels.InklingRelDecode.Proof.Startup
end

end

/-! ## Startup.Shape -/

section

public section

/-! # The startup's ledger, resource count, measure and invariant step

The startup's events are `Ref.Startup.Ev` (`Ref.Startup.shape`); along them the barrier count,
the tensor-memory resource count and the measure move as the glue expects. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Startup
open PTX PTX.Proof PTX.V5
open PTX.Kernels.InklingRelDecode

export Ref.Startup (Ev)

@[expose] def barriers : Site → Nat
  | .alloc | .allocWr | .bar0 => 0
  | .ld0 | .bar1 => 1
  | _ => 2

@[expose] def Quiet (ev : Event) : Prop :=
  ev.pc<27 ∧ (∀ l, arrivesOn l ev=false) ∧ (∀ l, issuesTo l ev=false) ∧
    Execution.isBarId 1 ev=false

theorem startup_ledger {L g d dn ev} (shape : Ev L g d ev)
    (move : succ L g d ev=some (some dn)) :
    Quiet ev ∧ barriers dn.site=barriers d.site+(Execution.isBarId 0 ev).toNat := by
  obtain ⟨s,tm,x,w⟩ := d
  cases s
  all_goals simp only [Ev] at shape
  case enter => cases move
  case' allocWr => obtain ⟨_,_,rfl⟩ := shape
  case' ld0 => obtain ⟨_,_,rfl,_,_,_⟩ := shape
  case' shfl => obtain ⟨_,_,rfl⟩ := shape
  all_goals try subst ev
  all_goals simp only [succ] at move
  all_goals repeat' split at move
  all_goals cases move
  all_goals constructor
  all_goals first | rfl | exact ⟨by dsimp; decide,fun _ => rfl,fun _ => rfl,rfl⟩

end PTX.Kernels.InklingRelDecode.Proof.Startup
end

public section
namespace PTX.Kernels.InklingRelDecode.Proof.Startup
open PTX PTX.Tmem.Pair

@[expose] def resourceCount (t : Nat) (s : Site) : Nat :=
  if 32≤t then 0 else match s with
  | .alloc => 0
  | .shfl | .enter _ => 2
  | _ => 1

theorem resource_init (L : Launch) (g : Nat) : resourceCount (g%L.block) (init L g).site=0 := by
  unfold init
  split <;> simp_all [resourceCount]

theorem resource_next {L g d sn ev} (inv : Inv L g d) (shape : Ev L g d ev)
    (step : succ L g d ev=some (some sn)) :
    resourceCount (g%L.block) sn.site = resourceCount (g%L.block) d.site+(isTmemOp ev).toNat := by
  obtain ⟨s,t,x,w⟩ := d
  cases s
  case enter => cases step
  case' allocWr => obtain ⟨_,_,rfl⟩ := shape
  case' ld0 => obtain ⟨_,_,rfl,_⟩ := shape
  case' shfl => obtain ⟨_,_,rfl⟩ := shape
  all_goals try subst ev
  all_goals simp only [succ] at step
  all_goals repeat' split at step
  all_goals cases step
  all_goals by_cases low : g%L.block<32
  all_goals simp_all [Inv,resourceCount,isTmemOp]
  rw [ite_eq_right (by omega),ite_eq_right (by omega)]

end PTX.Kernels.InklingRelDecode.Proof.Startup
end

public section
namespace PTX.Kernels.InklingRelDecode.Proof.Startup

@[expose] def measure (s : Site) : Nat :=
  match s with
  | .alloc => 7 | .allocWr => 6 | .bar0 => 5 | .ld0 => 4
  | .bar1 => 3 | .relinq => 2 | .shfl => 1 | .enter _ => 0

theorem measure_next {L g d dn ev} (next : succ L g d ev=some (some dn)) :
    measure dn.site < measure d.site := by
  obtain ⟨s,tm,x,w⟩ := d
  cases s <;> simp only [succ] at next
  all_goals repeat' split at next
  all_goals cases next
  all_goals simp [measure]

end PTX.Kernels.InklingRelDecode.Proof.Startup
end

public section
namespace PTX.Kernels.InklingRelDecode.Proof.Startup
open PTX PTX.Proof

theorem inv_next {L g d dn ev} (hi : Inv L g d) (step : succ L g d ev=some (some dn)) :
    Inv L g dn := by
  obtain ⟨s,tm,x,w⟩ := d
  cases s <;> simp only [succ] at step
  all_goals repeat' split at step
  all_goals cases step
  all_goals simp_all [Inv]

end PTX.Kernels.InklingRelDecode.Proof.Startup
end

end
