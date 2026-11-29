-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.InklingRelDecode.Assumptions
public import Kernels.InklingRelDecode.Spec
public import Kernels.InklingRelDecode.Proof.Iface.Regions
public import Lemmas.Snoc.PlainAsyncExtend
public import Lemmas.Order.Order
public import Kernels.InklingRelDecode.Proof.Lib.RegionTop
import Kernels.InklingRelDecode.Proof.Lib.NoEvents
import Lemmas.Flow.NotBulk
import Lemmas.Flow.NotRmw
import Lemmas.Flow.OpPcsFast
import Lemmas.Flow.WriteSpace
import Lemmas.Flow.AccessLocal
import Lemmas.Step.CommitOrderExtend
import Kernels.InklingRelDecode.Proof.Cert.Code5

public section
namespace PTX.Kernels.InklingRelDecode.Proof.Lib
open PTX PTX.Flow

private theorem noAtomic_1 : kernel.code.all (fun ins => !atomicOp ins.op) = true := by
  decide +kernel

/-- **Every read intent, pending or performed, is a thread load, an MMA operand read or a
byte of a tensor load's source.** The kernel has no read-modify-write, copy, tensor store,
tensor prefetch or bulk prefetch. -/
theorem read_intents {L m X ref a} (hX : Consistent L kernel Assumptions.all m X)
    (hr : X.Intent ref a false) :
    (∃ i pc bs, ref=.thread i ∧ X.get i=some ⟨pc,.rd a bs⟩) ∨
    (∃ i isB j, ref=.async i (.mmaRead isB j) ∧ X.MmaFootprint i isB j a.loc) ∨
    ∃ i x y z addr sp, ref=.async i (.read (.load x y z)) ∧ X.TensorIssue i addr sp ∧
      TensorCopy.readLoc sp x y z=some a.loc ∧ a.size=1 := by
  rcases ref with i|⟨i,part⟩
  · rcases hr with ⟨bs,⟨pc,get⟩,_⟩|⟨_,_,bad⟩|⟨old,new,pc,get⟩
    · exact .inl ⟨_,_,_,rfl,get⟩
    · cases bad
    · exact (no_kind_of_code hX atomicOp (fun k => ∃ dst o n, k=.rmw dst o n)
        (fun _ ⟨_,_,_,eq⟩ => by cases eq) (fun hf ⟨_,_,_,eq⟩ => fires_rmw_op hf eq)
        noAtomic_1 get ⟨_,_,_,rfl⟩).elim
  · obtain ⟨direction,foot⟩ := hr
    rcases part with slot | slot | slot | _ | _ | _ | _ | _ | ⟨isB,j⟩ | _ | _
    · cases slot with
      | load x y z =>
        obtain ⟨sp,addr,he,loc,sz⟩ := foot
        exact .inr (.inr ⟨i,x,y,z,addr,sp,rfl,he,loc,sz⟩)
      | copy =>
        rcases foot with ⟨_,⟨_,get⟩,_⟩|⟨_,get⟩
        · exact (no_copy hX get).elim
        · exact (no_bulkPrefetch hX get).elim
      | elem => exact foot.elim
      | store =>
        obtain ⟨_,_,⟨_,get⟩,_⟩ := foot
        exact (no_tensorStore hX get).elim
      | cta => exact foot.elim
      | prefetch =>
        obtain ⟨_,_,⟨_,get⟩,_⟩ := foot
        exact (no_tensorPrefetch hX get).elim
    · exact Bool.noConfusion direction
    · cases slot with
      | store =>
        obtain ⟨_,_,⟨_,get⟩,_⟩ := foot
        exact (no_tensorStore hX get).elim
      | elem =>
        obtain ⟨_,_,⟨_,get⟩,_⟩ := foot
        exact (no_copy hX get).elim
      | _ => exact foot.elim
    all_goals try exact foot.elim
    exact .inr (.inl ⟨i,isB,j,rfl,foot.2⟩)

end PTX.Kernels.InklingRelDecode.Proof.Lib
end

public section
namespace PTX.Kernels.InklingRelDecode.Proof.Lib
open PTX PTX.Flow

private theorem noAtomic_2 : kernel.code.all (fun ins => !atomicOp ins.op) = true := by
  decide +kernel

/-- Every memory writer in a consistent execution is a thread store or a byte of
a tensor load. This includes all asynchronous slots and read-modify-write events. -/
theorem write_kinds {L m X ref a bs} (hX : Consistent L kernel Assumptions.all m X)
    (hw : X.MemWrites ref a bs) :
    (∃ i pc, ref=.thread i ∧ X.get i=some ⟨pc,.wr a bs⟩) ∨
    ∃ i x y z addr sp, ref=.async i (.write (.load x y z)) ∧ X.TensorIssue i addr sp ∧
      TensorCopy.writeLoc sp x y z=some a.loc ∧ a.size=1 := by
  rcases ref with i|⟨i,part⟩
  · rcases hw with ⟨pc,get⟩|⟨old,pc,get⟩
    · exact .inl ⟨_,_,rfl,get⟩
    · exact (no_kind_of_code hX atomicOp (fun k => ∃ dst o n, k=.rmw dst o n)
        (fun _ ⟨_,_,_,eq⟩ => by cases eq) (fun hf ⟨_,_,_,eq⟩ => fires_rmw_op hf eq)
        noAtomic_2 get ⟨_,_,_,rfl⟩).elim
  · rcases part with sl | sl | sl | _ | _ | _ | _ | _ | _ | _ | _
    all_goals try exact hw.elim

    cases sl with
    | load x y z =>
      obtain ⟨o,addr,_,_,issue,loc,_,size,_⟩ := hw
      exact .inr ⟨_,_,_,_,addr,o.spec,rfl,issue,loc,size⟩
    | copy | elem =>
      obtain ⟨_,⟨_,get⟩,_⟩ := hw
      exact (no_copy hX get).elim
    | store =>
      obtain ⟨_,_,_,_,⟨_,get⟩,_⟩ := hw
      exact (no_tensorStore hX get).elim
    | cta =>
      obtain ⟨_,_,⟨_,get⟩,_⟩ := hw
      exact (no_clc hX get).elim
    | prefetch => exact hw.elim

/-- Pending writes have the same possible sites as performed writes. A tensor
destination is fixed by the issue even before the asynchronous byte is present. -/
theorem write_intents {L m X ref a} (hX : Consistent L kernel Assumptions.all m X)
    (hw : X.Intent ref a true) :
    (∃ i pc bs, ref=.thread i ∧ X.get i=some ⟨pc,.wr a bs⟩) ∨
    ∃ i x y z addr sp, ref=.async i (.write (.load x y z)) ∧ X.TensorIssue i addr sp ∧
      TensorCopy.writeLoc sp x y z=some a.loc ∧ a.size=1 := by
  rcases ref with i|⟨i,part⟩
  · rcases hw with ⟨_,_,bad⟩|⟨bs,⟨pc,get⟩,_⟩|⟨old,new,pc,get⟩
    · cases bad
    · exact .inl ⟨_,_,_,rfl,get⟩
    · exact (no_kind_of_code hX atomicOp (fun k => ∃ dst o n, k=.rmw dst o n)
        (fun _ ⟨_,_,_,eq⟩ => by cases eq) (fun hf ⟨_,_,_,eq⟩ => fires_rmw_op hf eq)
        noAtomic_2 get ⟨_,_,_,rfl⟩).elim
  · obtain ⟨direction,foot⟩ := hw
    rcases part with slot | slot | slot | _ | _ | _ | _ | _ | _ | _ | _
    all_goals try exact Bool.noConfusion direction

    cases slot with
    | copy | elem =>
      obtain ⟨_,⟨_,get⟩,_⟩ := foot
      exact (no_copy hX get).elim
    | store =>
      obtain ⟨_,_,⟨_,get⟩,_⟩ := foot
      exact (no_tensorStore hX get).elim
    | cta =>
      obtain ⟨_,_,⟨_,get⟩,_⟩ := foot
      exact (no_clc hX get).elim
    | prefetch => exact foot.elim
    | load x y z =>
      obtain ⟨sp,addr,he,loc,sz⟩ := foot
      exact .inr ⟨i,x,y,z,addr,sp,rfl,he,loc,sz⟩

end PTX.Kernels.InklingRelDecode.Proof.Lib
end

public section
namespace PTX.Kernels.InklingRelDecode.Proof.Lib
open PTX PTX.Flow

/-- Thread writes in shared space can only allocate TMEM, fill the query tile,
publish the worker inputs, or reuse the published words. -/
@[expose] def sharedStores : List Nat :=
  [11,526,532,538,544,550,556,562,568,570,571,2250,2848]

private def sharedWrite (op : Op) : Bool :=
  storeSpace op == some .shared || (dynamicAccess op && writeOp op)

private theorem checked : OpPcsFast kernel.code sharedWrite sharedStores = true := by
  decide +kernel

theorem shared_write_site {L m X i pc a bs} (hX : Consistent L kernel Assumptions.all m X)
    (he : X.get i = some ⟨pc,.wr a bs⟩) (hsp : a.loc.space=.shared) : pc ∈ sharedStores := by
  obtain ⟨_,bad⟩ | ⟨_,_,_,_,code,fire⟩ := get_source hX he
  · cases bad
  apply OpPcsFast.mem checked code
  rcases fires_write_space fire rfl with h | h
  · simp [sharedWrite,h,hsp]
  · simp [sharedWrite,h,fires_write_op fire rfl]

end PTX.Kernels.InklingRelDecode.Proof.Lib
end

public section
namespace PTX.Kernels.InklingRelDecode.Proof.Lib
open PTX PTX.Flow

private def localLoad (op : Op) : Bool :=
  loadSpace op == some .local || loadSpace op == some .const || (dynamicAccess op && readOp op)

private theorem load_sites : OpPcsFast kernel.code localLoad [13,2340,2345,2423] = true := by
  decide +kernel

/-- A thread load of the local or constant space is one of the four generic loads. -/
theorem load_off_space {L m X g k pc a bs} (hX : Consistent L kernel Assumptions.all m X)
    (get : X.get (g,k) = some ⟨pc,.rd a bs⟩)
    (sp : a.loc.space = .local ∨ a.loc.space = .const) : pc ∈ [13,2340,2345,2423] := by
  obtain ⟨_,bad⟩ | ⟨_,_,_,_,code,fire⟩ := get_source hX get
  · cases bad
  apply OpPcsFast.mem load_sites code
  rcases fires_read_loc fire rfl with ⟨h,_⟩ | dyn
  · rcases sp with sp | sp <;> simp [localLoad,h,sp]
  · simp [localLoad,dyn,fires_read_op fire rfl]

end PTX.Kernels.InklingRelDecode.Proof.Lib
end

public section
namespace PTX.Kernels.InklingRelDecode.Proof.Lib
open PTX

variable {L : Launch} {mem0 : Mem0}

/-- **The output arrays are fixed by the launch**: two parameter sets of one launch have the same
output bases and sizes (`param_10`, `param_11`, `param_24`, `param_25`). -/
theorem out_pinned {P P' : Params} (h : Pre P L mem0) (h' : Pre P' L mem0) :
    P'.oBase = P.oBase ∧ P'.lseBase = P.lseBase ∧ oBytes P' = oBytes P ∧
      lseBytes P' = lseBytes P := by
  have key : ∀ {x y : Nat}, x < 2 ^ 64 → y < 2 ^ 64 →
      (some (BitVec.ofNat 64 x) : Option (BitVec 64)) = some (BitVec.ofNat 64 y) → x = y := by
    intro x y hx hy he
    have := congrArg BitVec.toNat (Option.some.inj he)
    simp only [BitVec.toNat_ofNat] at this
    rwa [Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at this
  have hs : P'.splits = P.splits := key (by have := h'.splitsRange; omega)
    (by have := h.splitsRange; omega) (h'.paramSplits.symm.trans h.paramSplits)
  have hn : P'.nTok = P.nTok := key (by have := h'.nTokRange; omega)
    (by have := h.nTokRange; omega) (h'.paramNTok.symm.trans h.paramNTok)
  have hob : oBytes P' = oBytes P := by simp only [oBytes, hs, hn]
  have hlb : lseBytes P' = lseBytes P := by simp only [lseBytes, hs, hn]
  have hpo : ∀ {R : Params}, Pre R L mem0 → 0 < oBytes R ∧ 0 < lseBytes R := by
    intro R hR
    have := hR.splitsPos
    have := hR.nTokPos
    unfold oBytes lseBytes heads headDim
    constructor <;> positivity
  have hoB : ∀ {R : Params}, Pre R L mem0 → R.oBase < 2 ^ 64 := fun hR => by
    have := hR.oRange; have := (hpo hR).1; omega
  have hlB : ∀ {R : Params}, Pre R L mem0 → R.lseBase < 2 ^ 64 := fun hR => by
    have := hR.lseRange; have := (hpo hR).2; omega
  exact ⟨key (hoB h') (hoB h) (h'.paramO.symm.trans h.paramO),
    key (hlB h') (hlB h) (h'.paramLse.symm.trans h.paramLse), hob, hlb⟩

end PTX.Kernels.InklingRelDecode.Proof.Lib
end

public section

/-! # A read of input bytes keeps the assumptions' constraints

A plain read that is appended to an execution reads each byte from a covering write of the
execution, or from the launch content. At one of the read-only input sites the constraint
`Assumptions.inputReadOnly` asks the launch content; it holds when no write of the execution
covers a byte of the read, which is so when the read is of input bytes and no operation writes
an input byte (the assumption's own `ub`). -/

namespace PTX.Kernels.InklingRelDecode.Proof.Lib
open PTX

/-- No write of the execution covers a byte of an input access. -/
theorem input_fresh {Q L m X a} (hp : Pre Q L m) (nub : ¬ Assumptions.inputReadOnly.ub L m X)
    (inp : Iface.InputAcc Q a) {k : Nat} (hk : k < a.size) {w a' bs'}
    (hw : X.MemWrites w a' bs') : ¬ a'.Covers (a.loc.at k) := by
  intro cov
  obtain ⟨sp, c0, rd⟩ := inp
  exact nub ⟨Q, w, a', a.loc.at k, hp, hw.intent, cov, by simp [Loc.at, sp], by simp [Loc.at, c0],
    by simpa [Loc.at] using rd k hk⟩

/-- **A read whose bytes have sources keeps the assumptions' constraints**, at an address that is
an input when the pc is one of the sites. -/
theorem wf_snoc_read {Q L m X g pc a bs r} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (nub : ¬ Assumptions.inputReadOnly.ub L m X)
    (inp : Assumptions.inputReadSites.contains pc = true → Iface.InputAcc Q a)
    (hr : NewRead L m X g ⟨pc, .rd a bs⟩ r a bs) :
    ∀ q ∈ Assumptions.all, q.wf L m (X.snoc g ⟨pc, .rd a bs⟩ r) := by
  intro q hq
  have hold := hX.asm q hq
  simp only [Assumptions.all, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try first
    | exact hold
    | exact Assumption.commitPerformedAt_extend (fun _ _ => rfl) hold hX.tcCommit le_snoc
        (Execution.notifiedInOrder_of_eq (sel := fun _ => true) rfl)
  intro f pc' acc bs' he hs
  rw [snoc_get] at he
  split_ifs at he
  · simp only [Option.some.injEq, Event.mk.injEq, Kind.rd.injEq] at he
    obtain ⟨rfl, rfl, rfl⟩ := he
    intro k hk c hc
    have hsrc := hr.src k hk
    cases hrk : r k with
    | none =>
      rw [hrk] at hsrc
      simpa [Execution.initialByte] using hsrc _ hc
    | some w =>
      rw [hrk] at hsrc
      obtain ⟨a'', bs'', hw, hcov, -⟩ := hsrc
      exact absurd hcov (input_fresh hp nub (inp hs) hk hw)
  · exact hold f pc' acc bs' he hs

end PTX.Kernels.InklingRelDecode.Proof.Lib
end

public section

/-! # The epilogue is never left

The instruction before position 2565 is a move, so no event is at 2564; from 2565 on every jump
lands from 2565 on (`LoClosed` with the bound of the epilogue). -/

namespace PTX.Kernels.InklingRelDecode.Proof.Lib
open PTX PTX.Proof PTX.Flow

set_option maxRecDepth 100000

variable {L : Launch}

theorem jumps_2565 : JumpsUp 2565 := by unfold JumpsUp; decide +kernel

/-- **No local step and no event continuation of the kernel leaves the positions from 2565 on.** -/
theorem loClosed_epi : LoClosed kernel Assumptions.all L 2565 :=
  loClosed_of jumps_2565 fun _ t _ _ h hs => by
    obtain ⟨ins, hc, hnl, -⟩ := EventFrame.estep_event_source hs
    have h64 : t.pc = 2564 := by omega
    rw [h64, (show kernel.code[2564]? = _ from Flow.code_2564)] at hc
    cases hc
    exact absurd hnl (by decide +kernel)

end PTX.Kernels.InklingRelDecode.Proof.Lib
end
