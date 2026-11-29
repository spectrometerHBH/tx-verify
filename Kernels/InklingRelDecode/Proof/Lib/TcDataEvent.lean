-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.InklingRelDecode.Assumptions
public import Lemmas.Kernel.PlainStep
public import Lemmas.Tmem.PairProtocol
public import Lemmas.Flow.NotTcData
public import Lemmas.Flow.OpPcsFast
public import Kernels.InklingRelDecode.Spec
public import Lemmas.Flow.Resource
public import Lemmas.Flow.NotClc
import Lemmas.Flow.NotBulk
import Lemmas.Flow.TcDataKind
import Lemmas.Flow.Next
import Lemmas.Flow.NotTensor

public section
namespace PTX.Kernels.InklingRelDecode.Proof.Lib
open PTX PTX.Flow PTX.Tmem.Pair

/-- The positions of the program's `tcgen05.ld`, `tcgen05.st` and their waits: the Softmax
loop's eight and the epilogue's two. -/
@[expose] def dataPcs : List Nat := [1265,1298,2260,2261,2328,2329,1009,1010,2607,2608]

private theorem hooks : dataPcs.all (fun p => !Assumptions.all.any (·.tcLdWait p) &&
    !Assumptions.all.any (·.tcStWaitLd p)) = true := by decide +kernel

private theorem shapes : dataPcs.all (fun p => (kernel.code[p]?).any (fun ins =>
    tcDataOp ins.op)) = true := by decide +kernel

private theorem only : kernel.code.zipIdx.all
    (fun x => !tcDataOp x.1.op || decide (x.2 ∈ dataPcs)) = true := by decide +kernel

/-- **A data event without undefined behaviour is at a data position, and the other way round.** -/
theorem tcdata_event {L m X i e} (hX : Consistent L kernel Assumptions.all m X)
    (get : X.get i = some e) (nu : ∀ f, e.kind ≠ .ub f) :
    isTcData e = decide (e.pc ∈ dataPcs) := by
  obtain ⟨f,bad⟩|⟨t,ins,o,tpc,code,fire⟩ := get_source hX get
  · exact (nu f bad).elim
  cases test : decide (e.pc ∈ dataPcs) with
  | false =>
    cases s : isTcData e with
    | false => rfl
    | true =>
      have op := fires_tcData_op fire s
      have h := List.all_eq_true.mp only (ins,e.pc) (List.mem_zipIdx_iff_getElem?.mpr code)
      simp only [op,Bool.not_true,Bool.false_or] at h
      exact absurd (of_decide_eq_true h) (of_decide_eq_false test)
  | true =>
    have hit := List.all_eq_true.mp shapes e.pc (of_decide_eq_true test)
    rw [code] at hit
    have hk := List.all_eq_true.mp hooks e.pc (of_decide_eq_true test)
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hk
    simp only [Option.any_some] at hit
    rcases fires_tcData_of_op fire hit (by rw [tpc]; exact hk.1) (by rw [tpc]; exact hk.2)
      with yes|⟨f,bad⟩
    · exact yes
    · exact (nu f bad).elim

/-- **A warp-collective `tcgen05` event without undefined behaviour is a resource operation or at
a data position.** -/
theorem tcColl_event {L m X i e} (hX : Consistent L kernel Assumptions.all m X)
    (get : X.get i = some e) (nu : ∀ f, e.kind ≠ .ub f) :
    isTcColl e = (isTmemOp e || decide (e.pc ∈ dataPcs)) := by
  rw [← tcdata_event hX get nu]
  obtain ⟨pc, k⟩ := e
  cases k <;> simp only [isTcColl, isTmemOp, isTcData, Bool.false_or]
  rename_i k
  cases k <;> simp only [Bool.false_or, Bool.true_or]

end PTX.Kernels.InklingRelDecode.Proof.Lib
end

public section

/-! # The counts of the data positions before a `tcgen05` event

`tcVec pc i R e` is the list of the numbers of earlier events at the positions of `dataPcs`, in
that order, for a lane about to make a collective `tcgen05` event at `pc`: in round `i` of the
Softmax loop with `R` visits of the optional rendezvous (pc 2326) counted; in the epilogue
(`i` is the launch's loop count); at the deallocation (pc 2851) with `e` the number of the
epilogue's loads. Startup events have no earlier data event. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Lib

@[expose] def tcVec (pc i R e : Nat) : List Nat :=
  if pc = 1265 then [i,i,R,R,R,R,i,i,0,0]
  else if pc = 1298 then [i+1,i,R,R,R,R,i,i,0,0]
  else if pc = 2260 then [i+1,i+1,R,R,R,R,i,i,0,0]
  else if pc = 2261 then [i+1,i+1,R+1,R,R,R,i,i,0,0]
  else if pc = 2328 then [i+1,i+1,R,R,R-1,R-1,i,i,0,0]
  else if pc = 2329 then [i+1,i+1,R,R,R,R-1,i,i,0,0]
  else if pc = 1009 then [i+1,i+1,R,R,R,R,i,i,0,0]
  else if pc = 1010 then [i+1,i+1,R,R,R,R,i+1,i,0,0]
  else if pc = 2607 then [i,i,R,R,R,R,i,i,0,0]
  else if pc = 2608 then [i,i,R,R,R,R,i,i,1,0]
  else if pc = 2851 then [i,i,R,R,R,R,i,i,e,e]
  else [0,0,0,0,0,0,0,0,0,0]

/-- The positions of the collective `tcgen05` events that have earlier data events. -/
@[expose] def tcVecPcs : List Nat := dataPcs ++ [2851]

theorem tcVec_off {pc i R e : Nat} (h : pc ∉ tcVecPcs) :
    tcVec pc i R e = [0,0,0,0,0,0,0,0,0,0] := by
  simp only [tcVecPcs,dataPcs,List.mem_append,List.mem_cons,List.not_mem_nil,or_false,
    not_or] at h
  unfold tcVec
  obtain ⟨⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10⟩,h11⟩ := h
  simp only [h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,↓reduceIte]

/-- The loop's collective positions. -/
@[expose] def loopTcPcs : List Nat := [1265,1298,2260,2261,2328,2329,1009,1010]

/-- The mandatory rendezvous passed before a Tensor Memory collective of the loop, beyond four per
earlier round and less the two the first round omits: the score load sits before the round's first
one (after both omitted ones in round zero), the accumulator load and store before the third, the
probability store before the last. -/
@[expose] def softPos (pc i : Nat) : Nat :=
  if pc = 1265 then (if i = 0 then 2 else 0) else if pc = 1009 then 3 else 2

end PTX.Kernels.InklingRelDecode.Proof.Lib
end

public section
namespace PTX.Kernels.InklingRelDecode.Proof.Lib
open PTX PTX.Flow

@[expose] def preloadPcs : List Nat := [211,217,226,231,253,259,268,273,295,301,310,315]

private def workerPcs : List Nat := [2389,2391,2394,2396,2404,2406,2410,2412]

private theorem all_sites : OpPcsFast kernel.code tensorOp (preloadPcs++workerPcs)=true := by
  decide +kernel

theorem tensor_issue_site {L m X g k pc addr sp}
    (hX : Consistent L kernel Assumptions.all m X)
    (event : X.get (g,k)=some ⟨pc,.tensorIssue addr sp⟩) :
    pc ∈ preloadPcs ∨ pc ∈ [2389,2391,2394,2396,2404,2406,2410,2412] := by
  obtain ⟨_,bad⟩|⟨_,ins,_,_,code,fire⟩ := get_source hX event
  · cases bad
  have op : tensorOp ins.op=true := by
    cases test : tensorOp ins.op with
    | true => rfl
    | false => exact (fires_notTensor (eventTmpl_notTensor test) fire addr sp rfl).elim
  exact List.mem_append.mp (OpPcsFast.mem all_sites code op)

end PTX.Kernels.InklingRelDecode.Proof.Lib
end

public section

namespace PTX.Kernels.InklingRelDecode.Proof.Lib

/-- The program counter of the `j`-th QK issue of the MMA warp. -/
@[expose] def qkIssue (j : Fin 8) : Nat := [2483,2486,2488,2490,2492,2494,2496,2498].getD j.val 0

/-- The program counter of the `j`-th PV issue of the MMA warp. -/
@[expose] def pvIssue (j : Fin 8) : Nat := [2530,2533,2535,2537,2539,2541,2543,2545].getD j.val 0

end PTX.Kernels.InklingRelDecode.Proof.Lib
end

public section

namespace PTX.Kernels.InklingRelDecode.Proof.Lib
open PTX

open PTX.Flow

@[expose] def resPcs : List Nat := [11, 15, 2851, 2854]

/-- **The kernel's paired Tensor Memory instructions are at four positions.** -/
theorem kernel_res_pcs : OpPcsFast kernel.code tmemOp resPcs = true := by decide +kernel

/-- A `ret` or `exit` instruction. -/
@[expose] def isRet : Op → Bool
  | .ret => true
  | .exit => true
  | _ => false

/-- The position of the kernel's return. -/
@[expose] def retPcs : List Nat := [2855]

/-- **The kernel's only return is at pc 2855.** -/
theorem kernel_ret_pcs : OpPcsFast kernel.code isRet retPcs = true := by decide +kernel

/-- The positions of both lists. -/
@[expose] def specialPcs : List Nat := resPcs ++ retPcs

/-- A resource event's instruction is at a position of `resPcs`. -/
theorem res_pc' {g : Nat} {t : TState} {pc : Nat} {ins : Instr} {e : Event} {o : Option TState}
    (hc : kernel.code[pc]? = some ins)
    (hf : Fires pc (eventTmpl Assumptions.all L g t ins.op) e o) {grp : CtaGroup}
    {dst : Option Loc} {act : Tmem.Request} (hk : e.kind = .tc (.resource grp dst act)) :
    pc ∈ resPcs :=
  OpPcsFast.mem kernel_res_pcs hc (fires_resource_op hf hk)

/-- A resource event's instruction is at a special position. -/
theorem res_pc {g : Nat} {t : TState} {pc : Nat} {ins : Instr} {e : Event} {o : Option TState}
    (hc : kernel.code[pc]? = some ins)
    (hf : Fires pc (eventTmpl Assumptions.all L g t ins.op) e o) {grp : CtaGroup}
    {dst : Option Loc} {act : Tmem.Request} (hk : e.kind = .tc (.resource grp dst act)) :
    pc ∈ specialPcs :=
  List.mem_append_left _ (res_pc' hc hf hk)

/-- An exit event's instruction is the return. -/
theorem ret_pc' {g : Nat} {t : TState} {pc : Nat} {ins : Instr} {e : Event} {o : Option TState}
    (hc : kernel.code[pc]? = some ins)
    (hf : Fires pc (eventTmpl Assumptions.all L g t ins.op) e o) (hk : e.kind = .exit) :
    pc ∈ retPcs := by
  refine OpPcsFast.mem kernel_ret_pcs hc ?_
  rcases fires_exit_op hf hk with h | h <;> rw [h] <;> rfl

/-- An exit event's instruction is at a special position. -/
theorem ret_pc {g : Nat} {t : TState} {pc : Nat} {ins : Instr} {e : Event} {o : Option TState}
    (hc : kernel.code[pc]? = some ins)
    (hf : Fires pc (eventTmpl Assumptions.all L g t ins.op) e o) (hk : e.kind = .exit) :
    pc ∈ specialPcs :=
  List.mem_append_right _ (ret_pc' hc hf hk)

end PTX.Kernels.InklingRelDecode.Proof.Lib
end
