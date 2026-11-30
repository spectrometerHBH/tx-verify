-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.Fp16Gemm8192.Proof.Contracts
public import Kernels.Fp16Gemm8192.Proof.Protocol.InputRing.Ring
public import Kernels.Fp16Gemm8192.Proof.Ref.ClcTrace
public import Kernels.Fp16Gemm8192.Proof.Ref.CodeInst
public import Kernels.Fp16Gemm8192.Proof.Ref.Machine
public import Kernels.Fp16Gemm8192.Proof.Ref.SchedulerTrace
public import Kernels.Fp16Gemm8192.Proof.Rings
public import Kernels.Fp16Gemm8192.Proof.Support
public import Lemmas.V5.Frame
import Kernels.Fp16Gemm8192.Proof.Cert.Shard0
import Kernels.Fp16Gemm8192.Proof.Cert.Shard4
import Kernels.Fp16Gemm8192.Proof.Ref.ConsumerOut
import Kernels.Fp16Gemm8192.Proof.Ref.LoaderTasks
import Kernels.Fp16Gemm8192.Proof.Ref.MmaCounts
import Kernels.Fp16Gemm8192.Proof.Ref.PrologueTrace
import Kernels.Fp16Gemm8192.Proof.Ref.RingTrace

public section

/-! ## ClusterOps -/
namespace PTX.Kernels.Fp16Gemm8192.Proof
open PTX PTX.Proof PTX.V5 PTX.V5.Core PTX.V5.Domain
noncomputable section
set_option maxRecDepth 100000
variable {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat}
/-- Whether an instruction is a cluster barrier operation. -/
@[expose]
def clOpOp : Op → Bool
  | .cluster _ => true
  | _ => false

/-- The kernel's cluster barrier operations are the prologue's and the exit's arrival and wait
(decided on the code). -/
theorem kernel_clOp_pcs : OpPcs kernel.code clOpOp
    [Prologue.Site.arrive.pc, Prologue.Site.wait.pc,
      Loader.Site.exitArrive.pc, Loader.Site.exitWait.pc] = true :=
  OpPcsFast.opPcs (by decide +kernel)

/-- A cluster barrier operation fires at one of the four cluster sites. -/
theorem clOp_site {d : ThreadD} {t : TState} {ins : Instr} {e : Event} {o : Option TState}
    (hc : kernel.code[(code L g).pc d]? = some ins)
    (hf : Fires ((code L g).pc d) (eventTmpl Prod L g t ins.op) e o) (h : isCluster e = true) :
    (code L g).pc d = Prologue.Site.arrive.pc ∨ (code L g).pc d = Prologue.Site.wait.pc ∨
      (code L g).pc d = Loader.Site.exitArrive.pc ∨ (code L g).pc d = Loader.Site.exitWait.pc := by
  unfold isCluster at h
  split at h
  · rename_i cop hk
    have hop := fires_cluster_op hf hk
    have hpc := OpPcs.mem kernel_clOp_pcs hc (by rw [hop]; rfl)
    simpa using hpc
  · cases h

/-- An element of an array none of whose elements, nor the default, is a cluster site, is no
cluster site. -/
theorem getD_not_cluster {A : Array Nat} {j : Nat}
    (hA : ∀ x ∈ A.toList, ¬ (x = Prologue.Site.arrive.pc ∨ x = Prologue.Site.wait.pc ∨
      x = Loader.Site.exitArrive.pc ∨ x = Loader.Site.exitWait.pc))
    (h : A.getD j 0 = Prologue.Site.arrive.pc ∨ A.getD j 0 = Prologue.Site.wait.pc ∨
      A.getD j 0 = Loader.Site.exitArrive.pc ∨ A.getD j 0 = Loader.Site.exitWait.pc) : False := by
  unfold Array.getD at h
  split at h
  · exact hA _ (Array.getElem_mem_toList _) h
  · revert h
    decide

/-- At a cluster site, the state's count of cluster operations names that site. -/
theorem clEvent_pc {d : ThreadD}
    (hp : (code L g).pc d = Prologue.Site.arrive.pc ∨ (code L g).pc d = Prologue.Site.wait.pc ∨
      (code L g).pc d = Loader.Site.exitArrive.pc ∨ (code L g).pc d = Loader.Site.exitWait.pc) :
    (code L g).pc d = (clEvent d.clOps).pc ∧ d.AtCluster := by
  rcases d with ⟨site, w⟩ | (⟨site, m, n, q, cp, r, x⟩ | ⟨site, w, q, fp, ap, cp, r, x⟩ |
      ⟨site, ap, cp, r, x⟩ | ⟨site, mm, n, m', n', cp, ap, resp, x, acc, base⟩)
  all_goals change site.pc = _ ∨ site.pc = _ ∨ site.pc = _ ∨ site.pc = _ at hp
  all_goals (cases site <;> first
    | (exact ⟨rfl, by simp [ThreadD.AtCluster]⟩)
    | (exfalso; clear * - hp; revert hp; decide +revert))

/-- A cluster barrier operation is the state's count's operation. -/
theorem clOp_event {d : ThreadD} {t : TState} {ins : Instr} {e : Event} {o : Option TState}
    (hc : kernel.code[(code L g).pc d]? = some ins)
    (hf : Fires ((code L g).pc d) (eventTmpl Prod L g t ins.op) e o) (h : isCluster e = true) :
    e = clEvent d.clOps ∧ d.AtCluster := by
  obtain ⟨cop, hk⟩ : ∃ cop, e.kind = .cluster cop := by
    unfold isCluster at h
    split at h
    · exact ⟨_, ‹_›⟩
    · cases h
  have hop := fires_cluster_op hf hk
  have he : e = ⟨(code L g).pc d, .cluster cop⟩ := by
    rw [hop] at hf
    simp only [eventTmpl, Fires] at hf
    exact hf.1
  obtain ⟨hpc, hat⟩ := clEvent_pc (clOp_site hc hf h)
  refine ⟨?_, hat⟩
  rw [hpc] at hc he
  rw [he]
  generalize d.clOps = n at hc ⊢
  rcases n with _ | _ | _ | n
  · obtain rfl := Option.some.inj (hc.symm.trans Cert.Shard0.code_bar_1)
    simp only [Cert.Shard0.instr_bar_1, Op.cluster.injEq] at hop
    subst hop
    rfl
  · obtain rfl := Option.some.inj (hc.symm.trans Cert.Shard0.code_bar_2)
    simp only [Cert.Shard0.instr_bar_2, Op.cluster.injEq] at hop
    subst hop
    rfl
  · obtain rfl := Option.some.inj (hc.symm.trans Cert.Shard4.code_bar_20)
    simp only [Cert.Shard4.instr_bar_20, Op.cluster.injEq] at hop
    subst hop
    rfl
  · obtain rfl := Option.some.inj (hc.symm.trans Cert.Shard4.code_bar_21)
    simp only [Cert.Shard4.instr_bar_21, Op.cluster.injEq] at hop
    subst hop
    rfl

/-- The consumer's cluster operation counts one more. -/
theorem clOp_fire_cons {c : Consumer.D} {d' : ThreadD} {t : TState} {ins : Instr} {e : Event}
    {o : Option TState} (hc : kernel.code[(code L g).pc (.inr (.cons c))]? = some ins)
    (hf : Fires ((code L g).pc (.inr (.cons c))) (eventTmpl Prod L g t ins.op) e o)
    (hn : (code L g).next (.inr (.cons c)) e = some (some d')) (ha : isCluster e = true) :
    d'.clOps = ThreadD.clOps (.inr (.cons c)) + 1 := by
  have hat := (clOp_event hc hf ha).2
  obtain ⟨d'', hn', rfl⟩ := next_of_cons hn
  obtain ⟨site, mm, n, m', n', cp, ap, resp, x, acc, base⟩ := c
  simp only [ThreadD.AtCluster] at hat
  rcases hat with rfl | rfl
  all_goals simp only [Consumer.next, Option.some.injEq] at hn'
  all_goals clc_sweep hn'
  all_goals simp [ThreadD.clOps]
end
end PTX.Kernels.Fp16Gemm8192.Proof

/-! ## ClusterOpsKeep -/
namespace PTX.Kernels.Fp16Gemm8192.Proof
open PTX PTX.Proof PTX.V5 PTX.V5.Core PTX.V5.Domain
noncomputable section
set_option maxRecDepth 100000
variable {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat}
set_option hygiene false in
/-- One role's step on an event that is no cluster operation, for `clOp_step`: its next state
`d''` (from `nextOf`) keeps the count; `fl` unfolds the role's `next` (with hygiene off, the names
are those of the caller). -/
macro "cl_ops_keep " nextOf:ident " [" fl:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic| (
  obtain ⟨d'', hn', rfl⟩ := $nextOf hn
  change kernel.code[site.pc]? = some ins at hc
  cases site
  case exitArrive =>
    exfalso
    obtain rfl := Option.some.inj (hc.symm.trans Cert.Shard4.code_bar_20)
    simp [isCluster, hcl _ rfl] at ha
  case exitWait =>
    exfalso
    obtain rfl := Option.some.inj (hc.symm.trans Cert.Shard4.code_bar_21)
    simp [isCluster, hcl _ rfl] at ha
  all_goals simp only [$fl,*] at hn'
  all_goals clear hc hf hcl
  clc_sweep hn'
  all_goals simp only [ThreadD.clOps]))

set_option hygiene false in
/-- One role's cluster operation step, for `clOp_step`: an event that is no cluster operation
keeps the count (`cl_ops_keep`), and a cluster operation, at the role's exit arrival or wait,
counts one more. -/
macro "cl_ops_role " nextOf:ident " [" fl:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic| (
  cases ha : isCluster e
  · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
    cl_ops_keep $nextOf [$fl,*]
  · simp only [↓reduceIte]
    have hat := (clOp_event hc hf ha).2
    obtain ⟨d'', hn', rfl⟩ := $nextOf hn
    simp only [ThreadD.AtCluster] at hat
    rcases hat with rfl | rfl
    all_goals simp only [$fl,*, Option.some.injEq] at hn'
    all_goals clc_sweep hn'
    all_goals simp [ThreadD.clOps]))

/-- The consumer's event that is no cluster operation keeps the count. -/
theorem clOp_keep_cons {c : Consumer.D} {d' : ThreadD} {t : TState} {ins : Instr} {e : Event}
    {o : Option TState} (hc : kernel.code[(code L g).pc (.inr (.cons c))]? = some ins)
    (hf : Fires ((code L g).pc (.inr (.cons c))) (eventTmpl Prod L g t ins.op) e o)
    (hn : (code L g).next (.inr (.cons c)) e = some (some d')) (ha : isCluster e = false) :
    d'.clOps = ThreadD.clOps (.inr (.cons c)) := by
  have hcl : ∀ (cop : ClusterOp), ins.op = .cluster cop → e.kind = .cluster cop := by
    intro cop hop
    rw [hop] at hf
    simp only [eventTmpl, Fires] at hf
    rw [hf.1]
  obtain ⟨site, mm, n, m', n', cp, ap, resp, x, acc, base⟩ := c
  symm
  cl_ops_keep next_of_cons [Consumer.next]
end
end PTX.Kernels.Fp16Gemm8192.Proof

/-! ## ClusterOpsStep -/
namespace PTX.Kernels.Fp16Gemm8192.Proof
open PTX PTX.Proof PTX.V5 PTX.V5.Core PTX.V5.Domain
noncomputable section
set_option maxRecDepth 100000
variable {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat}
/-- The loader's step counts the cluster operations. -/
theorem clOp_step_loader {x : Loader.D} {d' : ThreadD} {t : TState} {ins : Instr} {e : Event}
    {o : Option TState} {pre : List Event}
    (hc : kernel.code[(code L g).pc (.inr (.loader x))]? = some ins)
    (hf : Fires ((code L g).pc (.inr (.loader x))) (eventTmpl Prod L g t ins.op) e o)
    (hn : (code L g).next (.inr (.loader x)) e = some (some d'))
    (hq : clOps pre = ThreadD.clOps (.inr (.loader x))) :
    clOps (pre ++ [e]) = d'.clOps := by
  have hsnoc : clOps (pre ++ [e]) = clOps pre + (if isCluster e then 1 else 0) := by
    simp [clOps, List.countP_append]
  rw [hsnoc, hq]
  have hcl : ∀ (cop : ClusterOp), ins.op = .cluster cop → e.kind = .cluster cop := by
    intro cop hop
    rw [hop] at hf
    simp only [eventTmpl, Fires] at hf
    rw [hf.1]
  obtain ⟨site, m, n, q, cp, r, x⟩ := x
  cl_ops_role next_of_loader [Loader.next, Loader.endOfTrip]

/-- The MMA thread's step counts the cluster operations. -/
theorem clOp_step_mma {x : Mma.D} {d' : ThreadD} {t : TState} {ins : Instr} {e : Event}
    {o : Option TState} {pre : List Event}
    (hc : kernel.code[(code L g).pc (.inr (.mma x))]? = some ins)
    (hf : Fires ((code L g).pc (.inr (.mma x))) (eventTmpl Prod L g t ins.op) e o)
    (hn : (code L g).next (.inr (.mma x)) e = some (some d'))
    (hq : clOps pre = ThreadD.clOps (.inr (.mma x))) :
    clOps (pre ++ [e]) = d'.clOps := by
  have hsnoc : clOps (pre ++ [e]) = clOps pre + (if isCluster e then 1 else 0) := by
    simp [clOps, List.countP_append]
  rw [hsnoc, hq]
  have hcl : ∀ (cop : ClusterOp), ins.op = .cluster cop → e.kind = .cluster cop := by
    intro cop hop
    rw [hop] at hf
    simp only [eventTmpl, Fires] at hf
    rw [hf.1]
  obtain ⟨site, w, q, fp, ap, cp, r, x⟩ := x
  cl_ops_role next_of_mma [Mma.next, Mma.endOfTrip]

/-- The scheduler's step counts the cluster operations. -/
theorem clOp_step_sched {x : Scheduler.D} {d' : ThreadD} {t : TState} {ins : Instr} {e : Event}
    {o : Option TState} {pre : List Event}
    (hc : kernel.code[(code L g).pc (.inr (.sched x))]? = some ins)
    (hf : Fires ((code L g).pc (.inr (.sched x))) (eventTmpl Prod L g t ins.op) e o)
    (hn : (code L g).next (.inr (.sched x)) e = some (some d'))
    (hq : clOps pre = ThreadD.clOps (.inr (.sched x))) :
    clOps (pre ++ [e]) = d'.clOps := by
  have hsnoc : clOps (pre ++ [e]) = clOps pre + (if isCluster e then 1 else 0) := by
    simp [clOps, List.countP_append]
  rw [hsnoc, hq]
  have hcl : ∀ (cop : ClusterOp), ins.op = .cluster cop → e.kind = .cluster cop := by
    intro cop hop
    rw [hop] at hf
    simp only [eventTmpl, Fires] at hf
    rw [hf.1]
  obtain ⟨site, ap, cp, r, x⟩ := x
  cl_ops_role next_of_sched [Scheduler.next, Scheduler.loopHead]

/-- **A step counts the cluster operations.** -/
theorem clOp_step {d d' : ThreadD} {t : TState} {ins : Instr} {e : Event} {o : Option TState}
    {pre : List Event} (hc : kernel.code[(code L g).pc d]? = some ins)
    (hf : Fires ((code L g).pc d) (eventTmpl Prod L g t ins.op) e o)
    (hn : (code L g).next d e = some (some d')) (hq : clOps pre = d.clOps) :
    clOps (pre ++ [e]) = d'.clOps := by
  rcases d with ⟨site, w⟩ | (l | m | s | c)
  rotate_left
  · exact clOp_step_loader hc hf hn hq
  · exact clOp_step_mma hc hf hn hq
  · exact clOp_step_sched hc hf hn hq
  · have hsnoc : clOps (pre ++ [e]) = clOps pre + (if isCluster e then 1 else 0) := by
      simp [clOps, List.countP_append]
    rw [hsnoc, hq]
    cases ha : isCluster e
    · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      exact (clOp_keep_cons hc hf hn ha).symm
    · simp only [↓reduceIte]
      exact (clOp_fire_cons hc hf hn ha).symm
  have hA := clOp_site hc hf
  have hsnoc : clOps (pre ++ [e]) = clOps pre + (if isCluster e then 1 else 0) := by
    simp [clOps, List.countP_append]
  rw [hsnoc, hq]
  have hcl : ∀ (cop : ClusterOp), ins.op = .cluster cop → e.kind = .cluster cop := by
    intro cop hop
    rw [hop] at hf
    simp only [eventTmpl, Fires] at hf
    rw [hf.1]
  change Prologue.next L g ⟨site, w⟩ e = some (some d') at hn
  change kernel.code[site.pc]? = some ins at hc
  change isCluster e = true → (site.pc = Cert.Shard0.pc_bar_1 ∨ site.pc = Cert.Shard0.pc_bar_2 ∨
    site.pc = Cert.Shard4.pc_bar_20 ∨ site.pc = Cert.Shard4.pc_bar_21) at hA
  cases ha : isCluster e
  · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
    cases site
    case arrive =>
      exfalso
      obtain rfl := Option.some.inj (hc.symm.trans Cert.Shard0.code_bar_1)
      simp [isCluster, hcl _ rfl] at ha
    case wait =>
      exfalso
      obtain rfl := Option.some.inj (hc.symm.trans Cert.Shard0.code_bar_2)
      simp [isCluster, hcl _ rfl] at ha
    all_goals simp only [Prologue.next, Prologue.afterInits, Prologue.afterElect,
      Prologue.schedStart, Prologue.mmaStart, Prologue.loaderStart, Prologue.loaderIdle] at hn
    all_goals clear hc hf hcl hA
    clc_sweep hn
    all_goals simp only [ThreadD.clOps] at hq ⊢
  · have hp := hA ha
    cases site
    case arrive =>
      simp only [Prologue.next, Option.some.injEq] at hn
      subst hn
      simp [ThreadD.clOps] at hq ⊢
    case wait =>
      simp only [Prologue.next, Prologue.consStart] at hn
      clc_sweep hn
      all_goals simp [ThreadD.clOps] at hq ⊢
    all_goals exfalso
    all_goals clear * - hp
    all_goals revert hp
    all_goals simp only [Prologue.Site.pc]
    all_goals decide +revert
end
end PTX.Kernels.Fp16Gemm8192.Proof

/-! ## ClusterCount -/
namespace PTX.Kernels.Fp16Gemm8192.Proof
open PTX PTX.Proof PTX.V5 PTX.V5.Core PTX.V5.Domain
noncomputable section
set_option maxRecDepth 100000
/-- Whether an instruction arrives on the cluster barrier. -/
@[expose]
def clArriveOp : Op → Bool
  | .cluster (.arrive ..) => true
  | _ => false

/-- The kernel's cluster arrivals are at its two cluster arrival sites (decided on the code). -/
theorem kernel_clArrive_pcs :
    OpPcs kernel.code clArriveOp [Prologue.Site.arrive.pc, Loader.Site.exitArrive.pc] = true :=
  OpPcsFast.opPcs (by decide +kernel)

variable {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat}
/-- A cluster arrival fires at the prologue's arrival or a role's exit arrival. -/
theorem clArrive_site {d : ThreadD} {t : TState} {ins : Instr} {e : Event} {o : Option TState}
    (hc : kernel.code[(code L g).pc d]? = some ins)
    (hf : Fires ((code L g).pc d) (eventTmpl Prod L g t ins.op) e o) (h : isClArrive e = true) :
    (code L g).pc d = Prologue.Site.arrive.pc ∨ (code L g).pc d = Loader.Site.exitArrive.pc := by
  unfold isClArrive at h
  split at h
  · rename_i rel al hk
    have hop := fires_cluster_op hf hk
    have hpc := OpPcs.mem kernel_clArrive_pcs hc (by rw [hop]; rfl)
    simpa using hpc
  · cases h

set_option hygiene false in
/-- One role's cluster phase step, for `cluster_step`: its next state `d''` (from `nextOf`) keeps
the phase at a non-arrival, and an arrival steps it by one. `fl` and `tl` unfold the role's `next`
at a non-arrival and at an arrival, and `pcs` is the role's site pc (with hygiene off, the names
are those of `cluster_step`). -/
macro "cl_phase_role " nextOf:ident " [" fl:Lean.Parser.Tactic.simpLemma,*
  "]" " [" tl:Lean.Parser.Tactic.simpLemma,* "]" pcs:Lean.Parser.Tactic.simpLemma : tactic =>
  `(tactic| (
  obtain ⟨d'', hn', rfl⟩ := $nextOf hn
  change kernel.code[site.pc]? = some ins at hc
  change isClArrive e = true →
    site.pc = Cert.Shard0.pc_bar_1 ∨ site.pc = Cert.Shard4.pc_bar_20 at hA
  cases ha : isClArrive e
  · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
    cases site
    case exitArrive =>
      exfalso
      obtain rfl := Option.some.inj (hc.symm.trans Cert.Shard4.code_bar_20)
      simp [isClArrive, harr _ rfl] at ha
    all_goals simp only [$fl,*] at hn'
    all_goals clear hc hf harr hA
    clc_sweep hn'
    all_goals simp only [ThreadD.clPhase] at hq ⊢
  · have hp := hA ha
    cases site
    case exitArrive =>
      obtain rfl := Option.some.inj (hc.symm.trans Cert.Shard4.code_bar_20)
      simp only [$tl,*] at hn'
      subst hn'
      simp [ThreadD.clPhase] at hq ⊢
    all_goals exfalso
    all_goals clear * - hp
    all_goals revert hp
    all_goals simp only [$pcs]
    all_goals decide +revert))

theorem cluster_step {d d' : ThreadD} {t : TState} {ins : Instr} {e : Event} {o : Option TState}
    {pre : List Event} (hc : kernel.code[(code L g).pc d]? = some ins)
    (hf : Fires ((code L g).pc d) (eventTmpl Prod L g t ins.op) e o)
    (hn : (code L g).next d e = some (some d')) (hq : clArrives pre = d.clPhase) :
    clArrives (pre ++ [e]) = d'.clPhase := by
  have hA := clArrive_site hc hf
  have hsnoc : clArrives (pre ++ [e]) = clArrives pre + (if isClArrive e then 1 else 0) := by
    simp [clArrives, List.countP_append]
  rw [hsnoc, hq]
  -- at an arrival site the event is the arrival
  have harr : ∀ (cop : ClusterOp), ins.op = .cluster cop → e.kind = .cluster cop := by
    intro cop hop
    rw [hop] at hf
    simp only [eventTmpl, Fires] at hf
    rw [hf.1]
  rcases d with ⟨site, w⟩ | (⟨site, m, n, q, cp, r, x⟩ | ⟨site, w, q, fp, ap, cp, r, x⟩ |
      ⟨site, ap, cp, r, x⟩ | ⟨site, mm, n, m', n', cp, ap, resp, x, acc, base⟩)
  · change Prologue.next L g ⟨site, w⟩ e = some (some d') at hn
    change kernel.code[site.pc]? = some ins at hc
    change isClArrive e = true →
      site.pc = Cert.Shard0.pc_bar_1 ∨ site.pc = Cert.Shard4.pc_bar_20 at hA
    cases ha : isClArrive e
    · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      cases site
      case arrive =>
        exfalso
        obtain rfl := Option.some.inj (hc.symm.trans Cert.Shard0.code_bar_1)
        simp [isClArrive, harr _ rfl] at ha
      all_goals simp only [Prologue.next, Prologue.afterInits, Prologue.afterElect,
        Prologue.consStart, Prologue.schedStart, Prologue.mmaStart, Prologue.loaderStart,
        Prologue.loaderIdle] at hn
      all_goals clear hc hf harr hA
      clc_sweep hn
      all_goals simp only [ThreadD.clPhase] at hq ⊢
    · have hp := hA ha
      cases site
      case arrive =>
        obtain rfl := Option.some.inj (hc.symm.trans Cert.Shard0.code_bar_1)
        simp only [Prologue.next, Option.some.injEq] at hn
        subst hn
        simp [ThreadD.clPhase] at hq ⊢
      all_goals exfalso
      all_goals clear * - hp
      all_goals revert hp
      all_goals simp only [Prologue.Site.pc]
      all_goals decide +revert
  · cl_phase_role next_of_loader [Loader.next, Loader.endOfTrip] [Loader.next,
    Option.some.injEq] Loader.Site.pc
  · cl_phase_role next_of_mma [Mma.next, Mma.endOfTrip] [Mma.next, Option.some.injEq] Mma.Site.pc
  · cl_phase_role next_of_sched [Scheduler.next, Scheduler.loopHead] [Scheduler.next,
    Option.some.injEq] Scheduler.Site.pc
  · cl_phase_role next_of_cons [Consumer.next] [Consumer.next, Option.some.injEq] Consumer.Site.pc

theorem ExitWaited.snoc {es : List Event} (h : ExitWaited es) (e : Event) :
    ExitWaited (es ++ [e]) := by
  obtain ⟨j, pc, al, hj, hc⟩ := h
  have hl : j < es.length := (List.getElem?_eq_some_iff.mp hj).1
  refine ⟨j, pc, al, by rw [List.getElem?_append_left hl]; exact hj, ?_⟩
  rw [List.take_append_of_le_length hl.le]
  exact hc

set_option hygiene false in
/-- One role's exit wait step, for `waited_step`: its next state `d''` (from `nextOf`) is an exit
only after the role's exit wait, and `fl` unfolds the role's `next` at the other sites. -/
macro "wt_role " nextOf:ident " [" fl:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic| (
  obtain ⟨d'', hn', rfl⟩ := $nextOf hn
  change kernel.code[site.pc]? = some ins at hc
  cases site
  case exitWait =>
    obtain rfl := Option.some.inj (hc.symm.trans Cert.Shard4.code_bar_21)
    exact hwait _ rfl rfl
  all_goals exfalso
  all_goals clear hc hf hwait hw hq
  all_goals simp only [$fl,*] at hn'
  clc_sweep hn'
  all_goals simp_all [ThreadD.afterWait]))

theorem waited_step {d d' : ThreadD} {t : TState} {ins : Instr} {e : Event} {o : Option TState}
    {pre : List Event} (hc : kernel.code[(code L g).pc d]? = some ins)
    (hf : Fires ((code L g).pc d) (eventTmpl Prod L g t ins.op) e o)
    (hn : (code L g).next d e = some (some d')) (hq : clArrives pre = d.clPhase)
    (hw : d.afterWait → ExitWaited pre) : d'.afterWait → ExitWaited (pre ++ [e]) := by
  intro hd'
  have hwait : ∀ (al : Bool), ins.op = .cluster (.wait al) → d.clPhase = 2 →
      ExitWaited (pre ++ [e]) := by
    intro al hop hph
    rw [hop] at hf
    simp only [eventTmpl, Fires] at hf
    refine ⟨pre.length, e.pc, al, ?_, ?_⟩
    · rw [List.getElem?_append_right (le_refl _), Nat.sub_self, hf.1]
      rfl
    · rw [List.take_left' rfl, hq, hph]
  by_cases hp : d.afterWait
  · exact (hw hp).snoc e
  rcases d with ⟨site, w⟩ | (⟨site, m, n, q, cp, r, x⟩ | ⟨site, w, q, fp, ap, cp, r, x⟩ |
      ⟨site, ap, cp, r, x⟩ | ⟨site, mm, n, m', n', cp, ap, resp, x, acc, base⟩)
  · change Prologue.next L g ⟨site, w⟩ e = some (some d') at hn
    exfalso
    clear hc hf hwait hw hq hp
    rcases d' with p' | (l' | m' | s' | c')
    · exact hd'
    · rcases Prologue.next_loader hn with rfl | rfl <;>
        simp [ThreadD.afterWait, Prologue.loaderStart, Prologue.loaderIdle] at hd'
    · rcases Prologue.next_mma hn with h | h <;> simp [ThreadD.afterWait, h] at hd'
    · rw [Prologue.next_sched hn] at hd'
      simp [ThreadD.afterWait, Prologue.schedStart] at hd'
    · rw [Prologue.next_cons hn] at hd'
      simp [ThreadD.afterWait, Prologue.consStart] at hd'
  · wt_role next_of_loader [Loader.next, Loader.endOfTrip]
  · wt_role next_of_mma [Mma.next, Mma.endOfTrip]
  · wt_role next_of_sched [Scheduler.next, Scheduler.loopHead]
  · wt_role next_of_cons [Consumer.next]

/-- A cluster arrival releases, at the prologue's arrival or a role's exit arrival. -/
theorem arrive_facts {d : ThreadD} {t : TState} {ins : Instr} {e : Event} {o : Option TState}
    (hc : kernel.code[(code L g).pc d]? = some ins)
    (hf : Fires ((code L g).pc d) (eventTmpl Prod L g t ins.op) e o) {rel al : Bool}
    (hk : e.kind = .cluster (.arrive rel al)) : rel = true ∧ d.clPhase ≤ 1 := by
  have hp := clArrive_site hc hf (by simp [isClArrive, hk])
  have hop := fires_cluster_op hf hk
  refine ⟨?_, ?_⟩
  · rcases hp with hp | hp <;> rw [hp] at hc
    · obtain rfl := Option.some.inj (hc.symm.trans Cert.Shard0.code_bar_1)
      simp only [Cert.Shard0.instr_bar_1, Op.cluster.injEq, ClusterOp.arrive.injEq] at hop
      exact hop.1.symm
    · obtain rfl := Option.some.inj (hc.symm.trans Cert.Shard4.code_bar_20)
      simp only [Cert.Shard4.instr_bar_20, Op.cluster.injEq, ClusterOp.arrive.injEq] at hop
      exact hop.1.symm
  · clear hc hf hk hop
    rcases d with ⟨site, w⟩ | (⟨site, m, n, q, cp, r, x⟩ | ⟨site, w, q, fp, ap, cp, r, x⟩ |
        ⟨site, ap, cp, r, x⟩ | ⟨site, mm, n, m', n', cp, ap, resp, x, acc, base⟩)
    all_goals change site.pc = _ ∨ site.pc = _ at hp
    all_goals (cases site <;> first
      | (simp [ThreadD.clPhase]; done)
      | (exfalso; clear * - hp; revert hp; decide +revert))

/-- An exit is at a role's exit site, after its exit wait. -/
theorem exit_facts {d : ThreadD} {t : TState} {ins : Instr} {e : Event} {o : Option TState}
    (hc : kernel.code[(code L g).pc d]? = some ins)
    (hf : Fires ((code L g).pc d) (eventTmpl Prod L g t ins.op) e o) (hk : e.kind = .exit) :
    d.clPhase = 2 ∧ d.afterWait := by
  have hp := ret_pc hc (fires_exit_op hf hk)
  clear hc hf hk
  rcases d with ⟨site, w⟩ | (⟨site, m, n, q, cp, r, x⟩ | ⟨site, w, q, fp, ap, cp, r, x⟩ |
      ⟨site, ap, cp, r, x⟩ | ⟨site, mm, n, m', n', cp, ap, resp, x, acc, base⟩)
  all_goals change site.pc ∈ _ at hp
  all_goals (cases site <;> first
    | (simp [ThreadD.clPhase, ThreadD.afterWait]; done)
    | (exfalso; clear * - hp; revert hp; decide +revert))

/-- The cluster counts, the register requests and the paired Tensor Memory operations along a
thread's run (`w0`: whether the thread is in warp 0). -/
@[expose]
def ClInv (w0 : Bool) (d : ThreadD) (es : List Event) : Prop :=
  clArrives es = d.clPhase ∧ (d.afterWait → ExitWaited es) ∧ clOps es = d.clOps ∧
    regOps es = d.regOps ∧ TmemInv w0 d es

theorem clusterInv (hpre : Pre P L mem0) (hg : g < L.threads) {es : List Event}
    (htr : (code L g).toMachine.Trace (some (code L g).init) es) :
    ∀ j d, (code L g).toMachine.after (some (code L g).init) (es.take j) = some (some d) →
      ClInv (decide (g % L.block / 32 = 0)) d (es.take j) := by
  refine SiteMachine.run_inv (sound hpre hg) htr (ClInv (decide (g % L.block / 32 = 0)))
    ⟨rfl, fun h => h.elim, rfl, rfl, fun _ => rfl, fun _ => rfl⟩ ?_ (.inl rfl)
  intro d d' pre e t ins o hq hat hinv hc hf hn
  exact ⟨cluster_step hc hf hn hq.1, waited_step hc hf hn hq.1 hq.2.1, clOp_step hc hf hn hq.2.2.1,
    reg_step hc hf hn hq.2.2.2.1, tmem_step hat hc hf hn hq.2.2.2.2⟩

/-- A thread's register requests along an execution count its state's. -/
theorem reg_ops_facts {X : Execution} (hpre : Pre P L mem0)
    (hX : Consistent L kernel Prod mem0 X) (hg : g < L.threads) {k : Nat} {d : ThreadD}
    (hσ : (code L g).toMachine.after (some (code L g).init) ((X.tr g).take k) = some (some d)) :
    regOps ((X.tr g).take k) = d.regOps :=
  (clusterInv hpre hg (V5.Frame.trace (fun _ => sound hpre) hX hg) k _ hσ).2.2.2.1

/-- A thread's cluster barrier events along an execution: its arrivals so far count its state's
phase; an arrival releases and is its first or second; an exit follows its exit wait, after its
second arrival. -/
theorem cluster_facts {X : Execution} (hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X)
    (hg : g < L.threads) {k : Nat} {e : Event} (he : X.get (g, k) = some e) {d : ThreadD}
    (hσ : (code L g).toMachine.after (some (code L g).init) ((X.tr g).take k) = some (some d)) :
    clArrives ((X.tr g).take k) = d.clPhase ∧
    (∀ rel al, e.kind = .cluster (.arrive rel al) → rel = true ∧ d.clPhase ≤ 1) ∧
    (e.kind = .exit → d.clPhase = 2 ∧ ExitWaited ((X.tr g).take k)) := by
  have htr := V5.Frame.trace (fun _ => sound hpre) hX hg
  obtain ⟨t, ins, o, -, -, hc, hfire⟩ :=
    V5.Frame.fired_site (fun _ => sound hpre) hX he hσ (.inl rfl)
  have hi := clusterInv hpre hg htr k _ hσ
  refine ⟨hi.1, fun rel al hk => arrive_facts hc hfire hk, fun hk => ?_⟩
  obtain ⟨h1, h2⟩ := exit_facts hc hfire hk
  exact ⟨h1, hi.2.1 h2⟩

/-- A state after its exit wait has made all four cluster operations. -/
theorem afterWait_clOps {d : ThreadD} (h : d.afterWait) : d.clOps = 4 := by
  rcases d with ⟨site, w⟩ | (⟨site, m, n, q, cp, r, x⟩ | ⟨site, w, q, fp, ap, cp, r, x⟩ |
      ⟨site, ap, cp, r, x⟩ | ⟨site, mm, n, m', n', cp, ap, resp, x, acc, base⟩)
  all_goals (cases site <;> simp_all [ThreadD.afterWait, ThreadD.clOps])

/-- A state at a cluster operation is at that operation's site. -/
theorem pc_of_atCluster {d : ThreadD} (h : d.AtCluster) :
    (code L g).pc d = (clEvent d.clOps).pc := by
  rcases d with ⟨site, w⟩ | (⟨site, m, n, q, cp, r, x⟩ | ⟨site, w, q, fp, ap, cp, r, x⟩ |
      ⟨site, ap, cp, r, x⟩ | ⟨site, mm, n, m', n', cp, ap, resp, x, acc, base⟩)
  all_goals simp only [ThreadD.AtCluster] at h
  all_goals rcases h with rfl | rfl <;> rfl

/-- The `n`-th cluster operation is the operation at its site. -/
theorem code_clEvent (n : Nat) : ∃ op, clEvent n = ⟨(clEvent n).pc, .cluster op⟩ ∧
    kernel.code[(clEvent n).pc]? = some ⟨none, .cluster op⟩ := by
  rcases n with _ | _ | _ | n
  · exact ⟨_, rfl, Cert.Shard0.code_bar_1⟩
  · exact ⟨_, rfl, Cert.Shard0.code_bar_2⟩
  · exact ⟨_, rfl, Cert.Shard4.code_bar_20⟩
  · exact ⟨_, rfl, Cert.Shard4.code_bar_21⟩

/-- **A thread at a cluster operation can perform it.** -/
theorem cluster_fire (hpre : Pre P L mem0) (hg : g < L.threads) {es : List Event} {d : ThreadD}
    {t : TState} (hσ : (code L g).toMachine.after (some (code L g).init) es = some (some d))
    (hat : d.AtCluster) (hr : Run kernel Prod L g {} es (some t)) :
    ∃ t1 u, Relation.ReflTransGen (Tau kernel Prod L g) t t1 ∧
      EStep kernel Prod L g t1 (clEvent d.clOps) (some u) := by
  obtain ⟨t1, hl, hgood⟩ := SiteMachine.end_good (sound hpre hg) hr hσ
  have hout := SiteMachine.out_eq_of (sound hpre hg) hgood
  obtain ⟨op, hev, hc⟩ := code_clEvent d.clOps
  have hpc := pc_of_atCluster (L := L) (g := g) hat
  rw [SiteMachine.tmpl, hpc, hc] at hout
  dsimp only at hout
  have htpc : t1.pc = (clEvent d.clOps).pc := ((code L g).atD_pc hgood.1).trans hpc
  refine ⟨t1, next t1, hl, _, hout, ?_⟩
  rw [htpc, hev]
  exact ⟨rfl, rfl⟩

/-- A thread's cluster operations along an execution: they count its state's operations; an
operation is the state's count's operation, at a cluster site; an exit follows all four. -/
theorem clOps_facts {X : Execution} (hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X)
    (hg : g < L.threads) {k : Nat} {d : ThreadD}
    (hσ : (code L g).toMachine.after (some (code L g).init) ((X.tr g).take k) = some (some d)) :
    clOps ((X.tr g).take k) = d.clOps ∧ ∀ e, X.get (g, k) = some e →
      (isCluster e = true → e = clEvent d.clOps ∧ d.AtCluster) ∧ (e.kind = .exit → d.clOps = 4) :=
        by
  have htr := V5.Frame.trace (fun _ => sound hpre) hX hg
  refine ⟨(clusterInv hpre hg htr k _ hσ).2.2.1, fun e he => ?_⟩
  obtain ⟨t, ins, o, -, -, hc, hfire⟩ :=
    V5.Frame.fired_site (fun _ => sound hpre) hX he hσ (.inl rfl)
  exact ⟨fun h => clOp_event hc hfire h, fun hk => afterWait_clOps (exit_facts hc hfire hk).2⟩
end
end PTX.Kernels.Fp16Gemm8192.Proof

/-! ## AccExit -/
namespace PTX.Kernels.Fp16Gemm8192.Proof
open PTX PTX.Proof PTX.V5 PTX.V5.Core PTX.V5.Domain
noncomputable section
set_option maxRecDepth 100000
/-- A thread's cluster arrivals at the end of its trace are its state's cluster phase. -/
theorem cl_phase_of {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}
    (hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X) {g : Nat} {d : ThreadD}
    (hg : g < L.threads) (hσ : V5.Frame.stateAt (code L) X g (X.tr g).length = some (some d)) :
    clArrives (X.tr g) = d.clPhase := by
  have htr := V5.Frame.trace (fun _ => sound hpre) hX hg
  have h := clusterInv hpre hg htr (X.tr g).length d hσ
  rw [List.take_length] at h
  exact h.1

/-- Every exit-stage site of a consumer is doomed. -/
theorem doomed_of_exitOff {c : Consumer.D} (hx : Consumer.exitOff c ≠ none) : c.doomed := by
  unfold Consumer.exitOff at hx
  unfold Consumer.D.doomed
  cases hs : c.site <;> simp_all

/-- **A consumer in its exit stage has read a response that claims no CTA**, after a successful
poll of its CTA's response barrier (the footprint is the one `AllResponsesAgree` names). -/
theorem cons_exit_read {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}
    (hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X) {g : Nat} {c : Consumer.D}
    (hg : g < L.threads)
    (hσ : V5.Frame.stateAt (code L) X g (X.tr g).length = some (some (.inr (.cons c))))
    (hx : Consumer.exitOff c ≠ none) :
    ∃ j pc p acq sc pcr, ∃ src : Acc, ∃ bs rr,
      (X.tr g)[j]? = some ⟨pc, .wait (Bar.loc L (g / L.block) ⟨.clc, 0, true⟩) p true acq sc⟩ ∧
      (X.tr g)[j + 1]? = some ⟨pcr, .rd src bs⟩ ∧
      src.SameFootprint ⟨⟨.shared, g / L.block, L.sharedBase + 144⟩, 16, false, false, .cta, 0,
          false⟩ ∧
      responseOf bs = some rr ∧ ¬ Loader.claims rr := by
  have htr := V5.Frame.trace (fun _ => sound hpre) hX hg
  have h := consInv hpre hg htr (X.tr g).length (.inr (.cons c)) hσ
  rw [List.take_length] at h
  obtain ⟨j, pc, p, acq, sc, pcr, src, bs, rr, hw, hr, h1, h2, h3, h4⟩ :=
    h.2.2.1 (doomed_of_exitOff hx)
  exact ⟨j, pc, p, acq, sc, pcr, src, bs, rr, hw, hr, ⟨h1, h2⟩, h3, h4⟩
end
end PTX.Kernels.Fp16Gemm8192.Proof

/-! ## ExitTasks -/
namespace PTX.Kernels.Fp16Gemm8192.Proof
open PTX PTX.Proof PTX.V5 PTX.V5.Core PTX.V5.Domain
noncomputable section
set_option maxRecDepth 100000
variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}
/-- An event of a prefix `take k` is the trace's event. -/
theorem take_get {es : List Event} {k j : Nat} {e : Event} (h : (es.take k)[j]? = some e) :
    j < k ∧ es[j]? = some e := by
  have hj : j < (es.take k).length := (List.getElem?_eq_some_iff.mp h).1
  simp only [List.length_take] at hj
  rw [List.getElem?_take_of_lt (by omega)] at h
  exact ⟨by omega, h⟩

/-- **A loader at a load.** Its successful empty polls on each slot are at most 32 per task up to
the current one, and each response poll before is followed by a read of a response that claims a
CTA. -/
theorem loader_load_tasks_fact (hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X)
    {g k : Nat} {l : Loader.D} {b : Fin 8} {j : Fin 3} (hg : g < L.threads)
    (hσ : V5.Frame.stateAt (code L) X g k = some (some (.inr (.loader l)))) (hs : l.site =
      .load b j) :
    (∀ s : Fin 4, okPolls (Loader.emptyOf L g s) ((X.tr g).take k) ≤
      32 * okPolls (Bar.loc L (g / L.block) ⟨.clc, 0, true⟩) ((X.tr g).take k) + 32) ∧
    ∀ j' pc p acq sc, j' < k →
      X.get (g, j') =
        some ⟨pc, .wait (Bar.loc L (g / L.block) ⟨.clc, 0, true⟩) p true acq sc⟩ →
      ∃ pcr, ∃ src : Acc, ∃ bs rr, X.get (g, j' + 1) = some ⟨pcr, .rd src bs⟩ ∧
        src.SameFootprint
          ⟨⟨.shared, g / L.block, L.sharedBase + 144⟩, 16, false, false, .cta, 0, false⟩ ∧
        responseOf bs = some rr ∧ Loader.claims rr := by
  have htr := V5.Frame.trace (fun _ => sound hpre) hX hg
  have c : LoaderTasks.Counts L g l ((X.tr g).take k) := LoaderTasks.run hpre hg htr k _ hσ
  refine ⟨fun s => ?_, ?_⟩
  · have hr := c.rank s
    have hR := c.resp
    unfold LoaderTasks.CountOK at hR
    rw [hs] at hR
    change okPolls (clcResp L g) _ = _ at hR
    change _ ≤ 32 * okPolls (clcResp L g) _ + 32
    have := s.isLt
    omega
  · intro j' pc p acq sc hj hw
    have hw' : ((X.tr g).take k)[j']? = some ⟨pc, .wait (clcResp L g) p true acq sc⟩ := by
      rw [List.getElem?_take_of_lt hj]; exact hw
    have hj1 : j' + 1 < ((X.tr g).take k).length := by
      have hlt := (List.getElem?_eq_some_iff.mp hw').1
      by_contra hcon
      have hlast : ((X.tr g).take k).getLast? =
          some ⟨pc, .wait (clcResp L g) p true acq sc⟩ := by
        rw [List.getLast?_eq_getElem?, show ((X.tr g).take k).length - 1 = j' by omega]
        exact hw'
      have hcl := c.rel.2 pc p acq sc hlast
      rw [hs] at hcl
      cases hcl
    have hLive : LoaderTasks.Live l := by
      unfold LoaderTasks.Live
      rw [hs]
      trivial
    obtain ⟨pcr, src, bs, rr, hr, h1, h2, h3, h4⟩ := c.rel.1 j' pc p acq sc hj1 hw' hLive
    obtain ⟨-, hr'⟩ := take_get hr
    exact ⟨pcr, src, bs, rr, hr', ⟨h1, h2⟩, h3, h4⟩

/-- **An MMA thread at its exit arrival.** Its successful polls of each slot's full barrier are 32
per successful response poll; after a response poll, its latest one is followed by a read of a
response that claims no CTA; without one, it is not on a leader CTA or lost its warp's election;
its commits to each slot's empty barrier are its full polls. -/
theorem mma_exit_tasks_fact (hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X)
    {g k : Nat} {m : Mma.D} (hg : g < L.threads)
    (hσ : V5.Frame.stateAt (code L) X g k = some (some (.inr (.mma m)))) (hs : m.site =
      .exitArrive) :
    (∀ s : Fin 4,
      okPolls ⟨.shared, g / L.block, L.sharedBase + 8 + 8 * s.val⟩ ((X.tr g).take k) =
      32 * okPolls (Bar.loc L (g / L.block) ⟨.clc, 0, true⟩) ((X.tr g).take k)) ∧
    (0 < okPolls (Bar.loc L (g / L.block) ⟨.clc, 0, true⟩) ((X.tr g).take k) →
      ∃ j pc p acq sc pcr, ∃ a : Acc, ∃ bs rr, j + 1 < k ∧
        X.get (g, j) =
          some ⟨pc, .wait (Bar.loc L (g / L.block) ⟨.clc, 0, true⟩) p true acq sc⟩ ∧
        X.get (g, j + 1) = some ⟨pcr, .rd a bs⟩ ∧
        a.SameFootprint
          ⟨⟨.shared, g / L.block, L.sharedBase + 144⟩, 16, false, false, .cta, 0, false⟩ ∧
        responseOf bs = some rr ∧ ¬ Loader.claims rr ∧
        okPolls (Bar.loc L (g / L.block) ⟨.clc, 0, true⟩) ((X.tr g).take j) + 1 =
          okPolls (Bar.loc L (g / L.block) ⟨.clc, 0, true⟩) ((X.tr g).take k)) ∧
    (okPolls (Bar.loc L (g / L.block) ⟨.clc, 0, true⟩) ((X.tr g).take k) = 0 →
      Loader.leader L g = false ∨
        ∃ j pc mask inst lane, j < k ∧ X.Elect (g, j) pc mask inst lane ∧
          lane ≠ laneOf L g) ∧
    (∀ s : Fin 4, ((X.tr g).take k).countP
        (commitsTo ⟨.shared, g / L.block, L.sharedBase + 40 + 8 * s.val⟩) =
      okPolls ⟨.shared, g / L.block, L.sharedBase + 8 + 8 * s.val⟩ ((X.tr g).take k)) := by
  have htr := V5.Frame.trace (fun _ => sound hpre) hX hg
  have c : Mma.Counts L g m ((X.tr g).take k) := threadCounts_run hpre hg htr k _ hσ
  have hdone : m.site.done = true := by rw [hs]; rfl
  refine ⟨fun s => ?_, fun hpos => ?_, fun hzero => ?_, fun s => ?_⟩
  · have hc := c.commit s
    have hr := c.rank s
    have ht := c.task
    have hp : Mma.pendingCommit m s = false := by simp [Mma.pendingCommit, hs]
    rw [hp] at hc
    simp only [Mma.taskPos, Mma.taskStarted, hs] at ht
    simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hc
    change okPolls (Mma.fullOf L g s) _ = 32 * okPolls (Mma.respBar L g) _
    have := s.isLt
    omega
  · obtain ⟨rr, -, hheld, hx, hxn⟩ := c.held (by rw [hs]; decide) hpos
    obtain ⟨j, pc, p, acq, sc, pcr, a, bs, h1, h2, ha, hsz, hresp, hcnt⟩ := hheld
    have hx' := hx (by rw [hs]; decide) (by rw [hs]; decide)
    have hxn' := hxn hdone
    obtain ⟨hj1, h2'⟩ := take_get h2
    obtain ⟨-, h1'⟩ := take_get h1
    refine ⟨j, pc, p, acq, sc, pcr, a, bs, rr, hj1, h1', h2', ⟨ha, hsz⟩, hresp, ?_, ?_⟩
    · intro hcl
      apply hcl
      change Mma.firstOf rr = Loader.none32
      rw [← hx', hxn']
    · rw [List.take_take, Nat.min_eq_left (by omega)] at hcnt
      exact hcnt
  · rcases c.exitPoll hdone with h | h | ⟨e, he, mask, inst, lane, hk, hne⟩
    · change 0 < okPolls (Mma.respBar L g) _ at h
      change okPolls (Mma.respBar L g) _ = 0 at hzero
      omega
    · exact .inl h
    · obtain ⟨j, hj⟩ := List.getElem?_of_mem he
      obtain ⟨hjk, hj'⟩ := take_get hj
      obtain ⟨pc, kind⟩ := e
      simp only at hk
      subst hk
      exact .inr ⟨j, pc, mask, inst, lane, hjk, hj', hne⟩
  · have hc := c.commit s
    have hp : Mma.pendingCommit m s = false := by simp [Mma.pendingCommit, hs]
    rw [hp] at hc
    simpa using hc

/-- **An MMA thread's reads claim.** At an MMA state, a successful response poll that is not the
thread's latest is followed by a read of a response that claims a CTA (`Mma.Counts.claimsBefore`).
-/
theorem mma_reads_claim (hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X)
    {g k : Nat} {m : Mma.D} (hg : g < L.threads)
    (hσ : V5.Frame.stateAt (code L) X g k = some (some (.inr (.mma m)))) :
    ∀ j pc p acq sc, X.get (g, j) =
        some ⟨pc, .wait (Bar.loc L (g / L.block) ⟨.clc, 0, true⟩) p true acq sc⟩ →
      okPolls (Bar.loc L (g / L.block) ⟨.clc, 0, true⟩) ((X.tr g).take j) + 1 <
        okPolls (Bar.loc L (g / L.block) ⟨.clc, 0, true⟩) ((X.tr g).take k) →
      ∃ pcr, ∃ a : Acc, ∃ bs rr, X.get (g, j + 1) = some ⟨pcr, .rd a bs⟩ ∧
        a.SameFootprint ⟨⟨.shared, g / L.block, L.sharedBase + 144⟩, 16, false, false, .cta, 0,
            false⟩ ∧
        responseOf bs = some rr ∧ Loader.claims rr := by
  intro j pc p acq sc hj hcnt
  have htr := V5.Frame.trace (fun _ => sound hpre) hX hg
  have c : Mma.Counts L g m ((X.tr g).take k) := threadCounts_run hpre hg htr k _ hσ
  have hjk : j < k := by
    by_contra hge
    have := ((List.take_prefix_take_left (l := X.tr g) (show k ≤ j by omega)).sublist).countP_le
      (p := okPoll (Mma.respBar L g))
    change okPolls _ _ ≤ okPolls _ _ at this
    change okPolls (Mma.respBar L g) _ + 1 < okPolls (Mma.respBar L g) _ at hcnt
    omega
  have hj' : ((X.tr g).take k)[j]? =
      some ⟨pc, .wait (Mma.respBar L g) p true acq sc⟩ := by
    rw [List.getElem?_take_of_lt hjk]; exact hj
  have hcnt' : okPolls (Mma.respBar L g) (((X.tr g).take k).take j) + 1 <
      okPolls (Mma.respBar L g) ((X.tr g).take k) := by
    rw [List.take_take, Nat.min_eq_left hjk.le]; exact hcnt
  obtain ⟨pcr, a, bs, rr, h1, h2, h3, h4, h5⟩ := c.claimsBefore j pc p acq sc hj' hcnt'
  obtain ⟨-, h1'⟩ := take_get h1
  exact ⟨pcr, a, bs, rr, h1', ⟨h2, h3⟩, h4, h5⟩

/-- **An MMA thread at its exit arrival: its reads and accumulator commits.** Its accumulator
commits are its successful response polls, and a response poll that is not its latest is followed
by a read of a response that claims a CTA. -/
theorem mma_exit_reads_fact (hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X)
    {g k : Nat} {m : Mma.D} (hg : g < L.threads) (hk : k ≤ (X.tr g).length)
    (hσ : V5.Frame.stateAt (code L) X g k = some (some (.inr (.mma m)))) (hs : m.site =
      .exitArrive) :
    ((X.tr g).take k).countP
        (commitsTo (Bar.loc L (g / L.block) ⟨.acc, g % L.block / 32 % 2, true⟩)) =
      okPolls (Bar.loc L (g / L.block) ⟨.clc, 0, true⟩) ((X.tr g).take k) ∧
    ∀ j pc p acq sc, X.get (g, j) =
        some ⟨pc, .wait (Bar.loc L (g / L.block) ⟨.clc, 0, true⟩) p true acq sc⟩ →
      okPolls (Bar.loc L (g / L.block) ⟨.clc, 0, true⟩) ((X.tr g).take j) + 1 <
        okPolls (Bar.loc L (g / L.block) ⟨.clc, 0, true⟩) ((X.tr g).take k) →
      ∃ pcr, ∃ a : Acc, ∃ bs rr, X.get (g, j + 1) = some ⟨pcr, .rd a bs⟩ ∧
        a.SameFootprint ⟨⟨.shared, g / L.block, L.sharedBase + 144⟩, 16, false, false, .cta, 0,
            false⟩ ∧
        responseOf bs = some rr ∧ Loader.claims rr := by
  have htr := V5.Frame.trace (fun _ => sound hpre) hX hg
  have c : Mma.Counts L g m ((X.tr g).take k) := threadCounts_run hpre hg htr k _ hσ
  have hrw := role_warp hpre hX hg k hk _ hσ
  simp only [roleWarp, Prologue.warpOf] at hrw
  refine ⟨?_, mma_reads_claim hpre hX hg hσ⟩
  · have hacc := c.accRound
    have ht := c.task
    rw [hs] at hacc
    simp only [Mma.taskPos, Mma.taskStarted, hs] at ht
    simp only [show Mma.Site.exitArrive ≠ Mma.Site.accCommit from by simp, ↓reduceIte,
      add_zero] at hacc
    rw [hrw.1] at hacc
    change _ = okPolls (Mma.respBar L g) _
    change _ = mcount L g _ / 128 at hacc
    change 128 * okPolls (Mma.respBar L g) _ + 0 = mcount L g _ + 128 * 0 at ht
    rw [show Bar.loc L (g / L.block) ⟨.acc, g % L.block / 32 % 2, true⟩ =
      Mma.accBar L g (g % L.block / 32 % 2) true from rfl, hacc]
    rw [Nat.add_zero, Nat.mul_zero, Nat.add_zero] at ht
    rw [← ht, Nat.mul_div_cancel_left _ (by decide)]

/-- The trace of a thread that ended with its exit: the exit is its last event, and the trace
before it has the same successful polls. -/
theorem exit_split {g pc : Nat} (hlast : (X.tr g).getLast? = some ⟨pc, .exit⟩) :
    ∃ ys, X.tr g = ys ++ [⟨pc, .exit⟩] ∧ X.get (g, ys.length) = some ⟨pc, .exit⟩ ∧
      (X.tr g).take ys.length = ys ∧ ∀ m, okPolls m (X.tr g) = okPolls m ys := by
  obtain ⟨ys, hys⟩ := List.getLast?_eq_some_iff.mp hlast
  refine ⟨ys, hys, ?_, ?_, fun m => ?_⟩
  · change (X.tr g)[ys.length]? = _
    rw [hys]
    simp
  · rw [hys, List.take_left' rfl]
  · rw [hys, okPolls_snoc]
    simp [okPoll, sourceWaitSuccess]

/-- An event of the trace before a thread's exit is the trace's event. -/
theorem exit_get_lt {g pc : Nat} {ys : List Event} (hys : X.tr g = ys ++ [⟨pc, .exit⟩])
    {j : Nat} {e : Event} (h : ys[j]? = some e) : X.get (g, j) = some e := by
  change (X.tr g)[j]? = _
  rw [hys, List.getElem?_append_left (List.getElem?_eq_some_iff.mp h).1]
  exact h

/-- **An elected loader that exited.** It polled the response; its successful empty polls on each
slot are 32 per successful response poll, plus the drain's one; its latest successful response
poll is followed by a read of a response that claims no CTA. -/
theorem loader_exit_drain_fact (hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X)
    {g pc : Nat} (hg : g < L.threads) (hw : g % L.block / 32 = 11)
    (hel : ∃ j pce mask inst, X.Elect (g, j) pce mask inst (laneOf L g))
    (hlast : (X.tr g).getLast? = some ⟨pc, .exit⟩) :
    0 < okPolls (Bar.loc L (g / L.block) ⟨.clc, 0, true⟩) (X.tr g) ∧
    (∀ s : Fin 4, okPolls (InputRing.emptyLoc L (g / L.block) s) (X.tr g) =
      32 * okPolls (Bar.loc L (g / L.block) ⟨.clc, 0, true⟩) (X.tr g) + 1) ∧
    ∃ j pcw p acq sc pcr, ∃ a : Acc, ∃ bs rr,
      X.get (g, j) = some ⟨pcw, .wait (Bar.loc L (g / L.block) ⟨.clc, 0, true⟩) p true acq sc⟩ ∧
      X.get (g, j + 1) = some ⟨pcr, .rd a bs⟩ ∧
      a.SameFootprint ⟨⟨.shared, g / L.block, L.sharedBase + 144⟩, 16, false, false, .cta, 0,
          false⟩ ∧
      responseOf bs = some rr ∧ ¬ Loader.claims rr ∧
      okPolls (Bar.loc L (g / L.block) ⟨.clc, 0, true⟩) ((X.tr g).take j) + 1 =
        okPolls (Bar.loc L (g / L.block) ⟨.clc, 0, true⟩) (X.tr g) := by
  obtain ⟨ys, hys, hget, htake, hok⟩ := exit_split hlast
  obtain ⟨d, hσd, hoff⟩ := exit_event_state' hpre hX hg hget
  have hyl : ys.length ≤ (X.tr g).length := by rw [hys]; simp
  obtain ⟨l, rfl⟩ : ∃ l, d = .inr (.loader l) := by
    rcases d with p | (l | m | sd | c)
    · simp [ThreadD.exitOff] at hoff
    all_goals have hrw := role_warp hpre hX hg ys.length hyl _ hσd
    all_goals simp only [roleWarp, Prologue.warpOf] at hrw
    · exact ⟨l, rfl⟩
    all_goals omega
  have hd : l.site.done = true := by
    simp only [ThreadD.exitOff, Loader.exitOff] at hoff
    revert hoff
    cases l.site <;> simp [Loader.Site.done]
  have htr := V5.Frame.trace (fun _ => sound hpre) hX hg
  have c : LoaderTasks.Counts L g l ((X.tr g).take ys.length) :=
    LoaderTasks.run hpre hg htr ys.length _ hσd
  rw [htake] at c
  have hpos := loader_elected_polled hpre hX hg hel hσd hd
  rw [htake] at hpos
  obtain ⟨hL, hR⟩ := hpos
  have hT := c.exitTasks hd hL
  have hleave : l.site.leaving = true := by
    revert hd
    cases l.site <;> simp [Loader.Site.done, Loader.Site.leaving]
  obtain ⟨rr, hrr, hx⟩ := c.heldX (Or.inr (Or.inr hleave)) hR
  have hnone := c.leaveX hleave hR
  obtain ⟨j, pcw, p, acq, sc, pcr, a, bs, h1, h2, ha, hsz, hr, hcnt⟩ := hrr
  simp only [hok]
  refine ⟨hR, fun s => ?_, j, pcw, p, acq, sc, pcr, a, bs, rr, exit_get_lt hys h1,
    exit_get_lt hys h2, ⟨ha, hsz⟩, hr, ?_, ?_⟩
  · have hr := c.rank s
    change okPolls (InputRing.emptyLoc L (g / L.block) s) ys = _ at hr
    change _ = 32 * okPolls (clcResp L g) ys + 1
    have := s.isLt
    omega
  · intro hcl
    have hfo : LoaderTasks.firstOfL rr = Loader.none32 := by rw [← hx]; exact hnone
    unfold LoaderTasks.firstOfL at hfo
    exact hcl hfo
  · have hjl : j ≤ ys.length := by
      have := (List.getElem?_eq_some_iff.mp h1).1
      omega
    rw [hys, List.take_append_of_le_length hjl]
    exact hcnt

/-- **A consumer in its exit stage.** Its successful polls of its accumulator's full barrier are its
successful response polls, and its latest successful response poll is followed by a read of a
response that claims no CTA. -/
theorem cons_exit_stage_fact (hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X)
    {g k : Nat} {c : Consumer.D} (hg : g < L.threads) (hk : k ≤ (X.tr g).length)
    (hσ : V5.Frame.stateAt (code L) X g k = some (some (.inr (.cons c))))
    (hx : Consumer.exitOff c ≠ none) :
    okPolls (Bar.loc L (g / L.block) ⟨.acc, g % L.block / 32 / 4, true⟩) ((X.tr g).take k) =
      okPolls (Bar.loc L (g / L.block) ⟨.clc, 0, true⟩) ((X.tr g).take k) ∧
    ∃ j pcw p acq sc pcr, ∃ a : Acc, ∃ bs rr,
      X.get (g, j) = some ⟨pcw, .wait (Bar.loc L (g / L.block) ⟨.clc, 0, true⟩) p true acq sc⟩ ∧
      X.get (g, j + 1) = some ⟨pcr, .rd a bs⟩ ∧
      a.SameFootprint ⟨⟨.shared, g / L.block, L.sharedBase + 144⟩, 16, false, false, .cta, 0,
          false⟩ ∧
      responseOf bs = some rr ∧ ¬ Loader.claims rr ∧
      okPolls (Bar.loc L (g / L.block) ⟨.clc, 0, true⟩) ((X.tr g).take j) + 1 =
        okPolls (Bar.loc L (g / L.block) ⟨.clc, 0, true⟩) ((X.tr g).take k) := by
  have htr := V5.Frame.trace (fun _ => sound hpre) hX hg
  have hT := clcPoll_inv hpre hg htr k _ hσ
  have hA := Consumer.accInv hpre hg htr k _ hσ
  have hI := consInv hpre hg htr k _ hσ
  have hRd := Consumer.readInv_of hpre hX hg hσ
  obtain ⟨-, hT2, -⟩ := hT
  obtain ⟨hC, -, -⟩ := hA
  have hopen : Consumer.tileOpen c = 0 ∧ Consumer.holds c = 0 := by
    unfold Consumer.exitOff at hx
    unfold Consumer.tileOpen Consumer.holds
    cases hs : c.site <;> simp_all
  have hw := role_warp hpre hX hg k hk _ hσ
  simp only [roleWarp, Prologue.warpOf] at hw
  have hacc : Consumer.accIdx L g < 2 := by
    simp only [Consumer.accIdx, Consumer.tidOf]
    omega
  have hC1 := hC (Consumer.accIdx L g) hacc
  simp only [↓reduceIte] at hC1
  obtain ⟨j, pcw, p, acq, sc, pcr, a, bs, rr, h1, h2, ha, hsz, hr, hnc⟩ :=
    hI.2.2.1 (doomed_of_exitOff hx)
  have hlat := (hRd.1.1 j pcw p acq sc pcr a bs rr h1 h2 ha hsz hr hnc).1
  obtain ⟨hjk, h1'⟩ := take_get h1
  obtain ⟨-, h2'⟩ := take_get h2
  refine ⟨?_, j, pcw, p, acq, sc, pcr, a, bs, rr, h1', h2', ⟨ha, hsz⟩, hr, hnc, ?_⟩
  · change okPolls (Consumer.accFull L g (Consumer.accIdx L g)) _ = okPolls (clcResp L g) _
    omega
  · rw [List.take_take, Nat.min_eq_left hjk.le] at hlat
    exact hlat

/-- **A consumer that exited.** Its successful polls of its accumulator's full barrier are its
successful response polls, and its latest successful response poll is followed by a read of a
response that claims no CTA. -/
theorem cons_exit_tiles_fact (hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X)
    {g pc : Nat} (hg : g < L.threads) (hw : g % L.block / 32 < 8)
    (hlast : (X.tr g).getLast? = some ⟨pc, .exit⟩) :
    okPolls (Bar.loc L (g / L.block) ⟨.acc, g % L.block / 32 / 4, true⟩) (X.tr g) =
      okPolls (Bar.loc L (g / L.block) ⟨.clc, 0, true⟩) (X.tr g) ∧
    ∃ j pcw p acq sc pcr, ∃ a : Acc, ∃ bs rr,
      X.get (g, j) = some ⟨pcw, .wait (Bar.loc L (g / L.block) ⟨.clc, 0, true⟩) p true acq sc⟩ ∧
      X.get (g, j + 1) = some ⟨pcr, .rd a bs⟩ ∧
      a.SameFootprint ⟨⟨.shared, g / L.block, L.sharedBase + 144⟩, 16, false, false, .cta, 0,
          false⟩ ∧
      responseOf bs = some rr ∧ ¬ Loader.claims rr ∧
      okPolls (Bar.loc L (g / L.block) ⟨.clc, 0, true⟩) ((X.tr g).take j) + 1 =
        okPolls (Bar.loc L (g / L.block) ⟨.clc, 0, true⟩) (X.tr g) := by
  obtain ⟨ys, hys, hget, htake, hok⟩ := exit_split hlast
  obtain ⟨d, hσ, hoff⟩ := exit_event_state' hpre hX hg hget
  have hyl : ys.length ≤ (X.tr g).length := by rw [hys]; simp
  obtain ⟨c, rfl⟩ : ∃ c, d = .inr (.cons c) := by
    rcases d with p | (l | m | sd | c)
    · simp [ThreadD.exitOff] at hoff
    all_goals have hrw := role_warp hpre hX hg ys.length hyl _ hσ
    all_goals simp only [roleWarp, Prologue.warpOf] at hrw
    · omega
    · omega
    · omega
    · exact ⟨c, rfl⟩
  have h := cons_exit_stage_fact hpre hX hg hyl hσ hoff
  rw [htake, ← hok, ← hok] at h
  exact h

/-- **A consumer's TMA stores along its run** (`Consumer.TmaRel`). -/
theorem cons_tmas_fact (hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X) {g k : Nat}
    {c : Consumer.D} (hg : g < L.threads) (hσ : V5.Frame.stateAt (code L) X g k =
      some (some (.inr (.cons c)))) :
    Consumer.TmaRel L g c ((X.tr g).take k) :=
  (consInv hpre hg (V5.Frame.trace (fun _ => sound hpre) hX hg) k _ hσ).2.2.2.2.2.2.2.2.2.2.1

/-- **A group's first consumer thread that exited** issued, on a trace without undefined behaviour,
eight TMA stores per successful response poll: one per slice of each of its tiles. -/
theorem cons_exit_tmas_fact (hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X)
    {g pc : Nat} (hg : g < L.threads) (hw : g % L.block / 32 < 8) (hf : Consumer.first L g = true)
    (hub : ∀ k pc f, X.get (g, k) ≠ some ⟨pc, .ub f⟩)
    (hlast : (X.tr g).getLast? = some ⟨pc, .exit⟩) :
    storeIssues (X.tr g) = 8 * okPolls (Bar.loc L (g / L.block) ⟨.clc, 0, true⟩) (X.tr g) := by
  obtain ⟨ys, hys, hget, htake, hok⟩ := exit_split hlast
  obtain ⟨d, hσ, hoff⟩ := exit_event_state' hpre hX hg hget
  have hyl : ys.length ≤ (X.tr g).length := by rw [hys]; simp
  obtain ⟨c, rfl⟩ : ∃ c, d = .inr (.cons c) := by
    rcases d with p | (l | m | sd | c)
    · simp [ThreadD.exitOff] at hoff
    all_goals have hrw := role_warp hpre hX hg ys.length hyl _ hσ
    all_goals simp only [roleWarp, Prologue.warpOf] at hrw
    · omega
    · omega
    · omega
    · exact ⟨c, rfl⟩
  have htr := V5.Frame.trace (fun _ => sound hpre) hX hg
  have hI := consInv hpre hg htr ys.length _ hσ
  have hT := clcPoll_inv hpre hg htr ys.length _ hσ
  rw [htake] at hI hT
  obtain ⟨⟨-, hO⟩, -, -, -, -, ⟨hT1, -⟩, -, -, -, -, ⟨-, hM⟩, -⟩ := hI
  obtain ⟨-, hP, -⟩ := hT
  have hnu : ∀ e ∈ ys, ∀ f, e.kind ≠ .ub f := by
    intro e he f hk
    obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp he
    have hjl : j < ys.length := (List.getElem?_eq_some_iff.mp hj).1
    apply hub j e.pc f
    change (X.tr g)[j]? = _
    rw [hys, List.getElem?_append_left hjl, hj, ← hk]
  have hM2 := hM hnu
  simp only [hf, ↓reduceIte] at hM2
  have hz : c.outLag = 0 ∧ c.inEpi = 0 ∧ c.outPhase = 0 ∧ c.tmaPend = 0 ∧
      Consumer.tileOpen c = 0 := by
    change Consumer.exitOff c ≠ none at hoff
    unfold Consumer.exitOff at hoff
    unfold Consumer.D.outLag Consumer.D.inEpi Consumer.D.outPhase Consumer.D.tmaPend
      Consumer.tileOpen
    cases hs : c.site <;> simp_all
  have hst : storeIssues (X.tr g) = storeIssues ys := by
    rw [hys, storeIssues_snoc]
    simp [isTensorStore]
  rw [hst, hok]
  change storeIssues ys = 8 * okPolls (clcResp L g) ys
  omega
end
end PTX.Kernels.Fp16Gemm8192.Proof

/-! ## RegFacts -/
namespace PTX.Kernels.Fp16Gemm8192.Proof
open PTX PTX.Proof PTX.V5 PTX.V5.Core PTX.V5.Domain
noncomputable section
set_option maxRecDepth 100000
variable {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat}
/-- Before its request a state is early in the rank table: it is outside the exit stage, and at
most at the consumer's first site (a consumer state), or the prologue's. -/
theorem regStage_le {es : List Event} {d : ThreadD} {w : Nat}
    (hrole : ∀ c, d = .inr (.cons c) → w < 8) (h0 : d.regOps = 0) :
    d.exitOff = none ∧ d.vtime L g es ≤ regEarly w := by
  rcases d with ⟨site, w'⟩ | (l | m | s | c)
  · refine ⟨rfl, ?_⟩
    cases site <;> simp [ThreadD.regOps, ThreadD.vtime, Prologue.Site.vtime, regEarly] at h0 ⊢ <;>
      (try (rename_i i; have := i.isLt)) <;> first | omega | (split_ifs <;> omega)
  · simp [ThreadD.regOps] at h0
  · simp [ThreadD.regOps] at h0
  · simp [ThreadD.regOps] at h0
  · have hs : c.site = .setMaxReg := by
      by_contra h
      simp [ThreadD.regOps, h] at h0
    have hw := hrole c rfl
    simp [ThreadD.exitOff, Consumer.exitOff, ThreadD.vtime, Consumer.vtime, hs, regEarly, hw]

/-- After its request a state is late in the rank table: in the exit stage, or at least at its
warp's first site after it. -/
theorem regStage_ge {es : List Event} {d : ThreadD} {w : Nat}
    (hrole : ∀ r, d = .inr r → roleWarp w r)
    (hel : ∀ p : Prologue.D, d = .inl p → p.site = .roleElect → 8 ≤ w)
    (h1 : d.regOps ≠ 0) :
    d.exitOff.isSome ∨ regLate w ≤ d.vtime L g es := by
  rcases d with ⟨site, w'⟩ | (⟨site, m, n, q, cp, r, x⟩ | ⟨site, w', q, fp, ap, cp, r, x⟩ |
      ⟨site, ap, cp, r, x⟩ | ⟨site, mm, n, m', n', cp, ap, resp, x, acc, base⟩)
  · have hs : site = .roleElect := by
      by_contra h
      simp [ThreadD.regOps, h] at h1
    subst hs
    have := hel _ rfl rfl
    right
    simp only [ThreadD.vtime, Prologue.Site.vtime, regLate]
    split <;> omega
  · have hw := hrole _ rfl
    simp only [roleWarp] at hw
    subst hw
    cases site <;> simp [ThreadD.exitOff, Loader.exitOff, ThreadD.vtime, Loader.vtime, ringAt,
      blockAt, blockSpan, regLate] <;> omega
  · have hw := hrole _ rfl
    simp only [roleWarp] at hw
    have h8 : 8 ≤ w := by omega
    cases site <;> simp [ThreadD.exitOff, Mma.exitOff, ThreadD.vtime, Mma.vtime, ringAt,
      blockAt, blockSpan, regLate, show ¬ w < 8 by omega] <;> omega
  · have hw := hrole _ rfl
    simp only [roleWarp] at hw
    have h8 : 8 ≤ w := by omega
    cases site <;> simp [ThreadD.exitOff, Scheduler.exitOff, ThreadD.vtime, Scheduler.vtime,
      blockAt, blockSpan, regLate, show ¬ w < 8 by omega] <;> omega
  · have hw := hrole _ rfl
    simp only [roleWarp] at hw
    have hs : site ≠ .setMaxReg := by
      intro h
      simp [ThreadD.regOps, h] at h1
    cases site <;> simp_all [ThreadD.exitOff, Consumer.exitOff, ThreadD.vtime, Consumer.vtime,
      blockAt, blockSpan, regLate] <;> omega

/-- **A thread's register requests at a prefix of its trace count its state's.** -/
theorem reg_ops_fact {X : Execution} (hpre : Pre P L mem0)
    (hX : Consistent L kernel Prod mem0 X) (hg : g < L.threads) {k : Nat} {d : ThreadD}
    (hσ : V5.Frame.stateAt (code L) X g k = some (some d)) : regOps ((X.tr g).take k) = d.regOps :=
  reg_ops_facts hpre hX hg hσ

/-- **A thread's register request is its warp's and its first**, and its state after it exists. -/
theorem reg_event_fact {X : Execution} (hpre : Pre P L mem0)
    (hX : Consistent L kernel Prod mem0 X) (hg : g < L.threads) {k pc : Nat} {inc : Bool}
    {n inst : Nat} (he : X.get (g, k) = some ⟨pc, .setMaxReg inc n inst⟩) :
    (pc, inc, n) = regRequest (g % L.block / 32) ∧ regOps ((X.tr g).take k) = 0 ∧
      ∃ d, V5.Frame.stateAt (code L) X g (k + 1) = some (some d) := by
  have hlen : k < (X.tr g).length := len_of_get he
  have he' : (X.tr g)[k]? = some ⟨pc, .setMaxReg inc n inst⟩ := he
  obtain ⟨σ, hσ⟩ : ∃ σ, V5.Frame.stateAt (code L) X g k = some σ := by
    rcases (V5.Frame.trace (fun _ => sound hpre) hX hg).fired he with ⟨τ, -, ha, -⟩ | ⟨-, hub⟩
    · exact ⟨τ, ha⟩
    · obtain ⟨pc', f, h⟩ := hub
      cases h
  obtain ⟨d, rfl⟩ : ∃ d, σ = some d := by
    cases σ with
    | none => exact absurd hσ (tracked hpre hX g k hg)
    | some d => exact ⟨d, rfl⟩
  have htr := V5.Frame.trace (fun _ => sound hpre) hX hg
  obtain ⟨t, ins, o, -, -, hc, hfire⟩ :=
    V5.Frame.fired_site (fun _ => sound hpre) hX he hσ (.inl rfl)
  have hat := reg_site hc hfire (e := ⟨pc, .setMaxReg inc n inst⟩) rfl
  obtain ⟨inst', hev⟩ := reg_fire hat hc hfire
  simp only [Event.mk.injEq, Kind.setMaxReg.injEq] at hev
  obtain ⟨hpc, hinc, hn, -⟩ := hev
  have hops := reg_ops_fact hpre hX hg hσ
  have hk : k ≤ (X.tr g).length := hlen.le
  rcases d with ⟨site, w⟩ | (l | m | s | c)
  · change site = .setMaxReg at hat
    subst hat
    obtain ⟨hki, hw, hcanon⟩ := (onPath_all hpre hX hg k hk).1 _ hσ
    have h4 : w / 4 = 2 := hcanon.2.2.2.1 rfl
    have hpos : 0 < k := by
      have := Prologue.fenceIdx_pos L g w
      rw [hki]
      simp only [Prologue.index]
      omega
    have hww : w = g % L.block / 32 := hw hpos
    refine ⟨?_, by simpa [ThreadD.regOps] using hops, ?_⟩
    · rw [← hww]
      simp only [ThreadD.regRequest] at hpc hinc hn
      subst hpc hinc hn
      simp [regRequest, show ¬ w < 8 by omega]
    · rw [stateAt_succ_inl he' hσ]
      simp only [Prologue.next]
      split_ifs <;> first | exact ⟨_, rfl⟩ | (exfalso; omega)
  · exact hat.elim
  · exact hat.elim
  · exact hat.elim
  · change c.site = .setMaxReg at hat
    have hrw := role_warp hpre hX hg k hk _ hσ
    simp only [roleWarp, Prologue.warpOf] at hrw
    refine ⟨?_, by simpa [ThreadD.regOps, hat] using hops, ?_⟩
    · simp only [ThreadD.regRequest] at hpc hinc hn
      subst hpc hinc hn
      simp [regRequest, hrw]
    · let c' : Consumer.D := { c with site := .clcWait, m := Loader.claimM (g / L.block),
                                      n := Loader.claimN (g / L.block), cp := 0, ap := 0 }
      have hc' : Consumer.next L g c ⟨pc, .setMaxReg inc n inst⟩ = some (some c') := by
        simp [c', Consumer.next, hat]
      refine ⟨.inr (.cons c'), ?_⟩
      rw [V5.Frame.stateAt_succ he', hσ]
      simp [SiteMachine.toMachine, code, hc']

/-- **A thread's time in the rank table is early before its request and late after it.** -/
theorem reg_stage_fact {X : Execution} (hpre : Pre P L mem0)
    (hX : Consistent L kernel Prod mem0 X) (hg : g < L.threads) {d : ThreadD}
    (hσ : V5.Frame.stateAt (code L) X g (X.tr g).length = some (some d)) :
    (regOps (X.tr g) = 0 → d.exitOff = none ∧
      d.vtime L g (X.tr g) ≤ regEarly (g % L.block / 32)) ∧
    (regOps (X.tr g) ≠ 0 → d.exitOff.isSome ∨
      regLate (g % L.block / 32) ≤ d.vtime L g (X.tr g)) := by
  have hops : regOps (X.tr g) = d.regOps := by
    have := reg_ops_fact hpre hX hg hσ
    rwa [List.take_length] at this
  have hrole : ∀ r, d = .inr r → roleWarp (g % L.block / 32) r := by
    rintro r rfl
    exact role_warp hpre hX hg _ le_rfl r hσ
  refine ⟨fun h0 => ?_, fun h1 => ?_⟩
  · refine regStage_le (fun c hc => ?_) (hops ▸ h0)
    have := hrole _ hc
    simpa [roleWarp] using this
  · refine regStage_ge hrole (fun p hp hs => ?_) (hops ▸ h1)
    subst hp
    obtain ⟨hk, hw, hcanon⟩ := (onPath_all hpre hX hg _ le_rfl).1 p hσ
    have h11 := hcanon.2.2.2.2 hs
    have hpos : 0 < (X.tr g).length := by
      have := Prologue.fenceIdx_pos L g p.w
      rw [hk]
      simp only [Prologue.index, hs]
      omega
    have := hw hpos
    simp only [Prologue.warpOf] at this
    omega

/-- A state at its request site is at the request's instruction. -/
theorem reg_site_code {d : ThreadD} (hat : d.AtSetMaxReg) :
    (code L g).pc d = d.regRequest.1 ∧
      kernel.code[d.regRequest.1]? = some ⟨none, .setMaxReg d.regRequest.2.1 d.regRequest.2.2⟩ := by
  rcases d with ⟨site, w⟩ | (l | m | s | c)
  · change site = .setMaxReg at hat
    subst hat
    exact ⟨rfl, Cert.Shard0.code_setMaxReg_0⟩
  · exact hat.elim
  · exact hat.elim
  · exact hat.elim
  · change c.site = .setMaxReg at hat
    exact ⟨by show c.site.pc = Cert.Shard4.pc_setMaxReg_1; rw [hat]; rfl,
      Cert.Shard4.code_setMaxReg_1⟩

/-- **A thread at its register request can issue it.** -/
theorem reg_fire_fact (hpre : Pre P L mem0) (hg : g < L.threads) {es : List Event} {d : ThreadD}
    {t : TState}
    (hσ : (code L g).toMachine.after (some (code L g).init) es = some (some d))
    (hat : d.AtSetMaxReg) (hr : Run kernel Prod L g {} es (some t)) :
    ∃ t1 u, Relation.ReflTransGen (Tau kernel Prod L g) t t1 ∧ ∀ inst,
      EStep kernel Prod L g t1
        ⟨d.regRequest.1, .setMaxReg d.regRequest.2.1 d.regRequest.2.2 inst⟩ (some u) := by
  obtain ⟨t1, hl, hgood⟩ := SiteMachine.end_good (sound hpre hg) hr hσ
  have hout := SiteMachine.out_eq_of (sound hpre hg) hgood
  obtain ⟨hpc, hc⟩ := reg_site_code (L := L) (g := g) hat
  have htpc : t1.pc = d.regRequest.1 := ((code L g).atD_pc hgood.1).trans hpc
  rw [SiteMachine.tmpl, hpc, hc] at hout
  dsimp only at hout
  refine ⟨t1, next t1, hl, fun inst => ⟨_, hout, ?_⟩⟩
  rw [htpc]
  rcases d with ⟨site, w⟩ | (l | m | s | c)
  · change site = .setMaxReg at hat
    subst hat
    simp [eventTmpl, SetMaxNReg.tmpl, SetMaxNReg.validCount, Fires, ThreadD.regRequest]
  · exact hat.elim
  · exact hat.elim
  · exact hat.elim
  · simp [eventTmpl, SetMaxNReg.tmpl, SetMaxNReg.validCount, Fires, ThreadD.regRequest]

/-- Only the prologue's cluster wait leads to a request site. -/
theorem Prologue.next_wait_of_atSetMaxReg {p : Prologue.D} {e : Event} {d' : ThreadD}
    (hn : Prologue.next L g p e = some (some d')) (hat : d'.AtSetMaxReg) : p.site = .wait := by
  obtain ⟨site, w⟩ := p
  cases site
  case wait => rfl
  all_goals
    simp only [Prologue.next] at hn
    repeat' split at hn
  all_goals first
    | (cases hn; done)
    | (cases hn; simp_all [ThreadD.AtSetMaxReg, Prologue.afterInits, Prologue.afterElect]; done)
    | (cases hn; simp only [ThreadD.AtSetMaxReg, Prologue.afterInits, Prologue.afterElect] at hat
       split_ifs at hat)

/-- **A thread at its request site has just made its cluster wait.** -/
theorem reg_prev_fact {X : Execution} (hpre : Pre P L mem0)
    (hX : Consistent L kernel Prod mem0 X) (hg : g < L.threads) {d : ThreadD}
    (hσ : V5.Frame.stateAt (code L) X g (X.tr g).length = some (some d)) (hat : d.AtSetMaxReg) :
    ∃ pc, X.get (g, (X.tr g).length - 1) = some ⟨pc, .cluster (.wait true)⟩ := by
  have hlen : 0 < (X.tr g).length := by
    by_contra h0
    have h0' : (X.tr g).length = 0 := by omega
    rw [h0', stateAt_zero] at hσ
    cases hσ
    exact absurd hat (by simp [ThreadD.AtSetMaxReg])
  obtain ⟨e, he⟩ : ∃ e, (X.tr g)[(X.tr g).length - 1]? = some e :=
    ⟨_, List.getElem?_eq_getElem (by omega)⟩
  have hget : X.get (g, (X.tr g).length - 1) = some e := he
  have htr := V5.Frame.trace (fun _ => sound hpre) hX hg
  have hk1 := V5.Frame.stateAt_succ (C := code L) (X := X) (g := g) he
  rw [Nat.sub_add_cancel hlen, hσ] at hk1
  cases hσk : V5.Frame.stateAt (code L) X g ((X.tr g).length - 1) with
  | none => rw [hσk] at hk1; simp at hk1
  | some σ =>
    cases σ with
    | none => exact absurd hσk (tracked hpre hX g _ hg)
    | some dk =>
      rcases dk with p | r
      · have hn := stateAt_succ_inl he hσk
        rw [Nat.sub_add_cancel hlen, hσ] at hn
        have hw := Prologue.next_wait_of_atSetMaxReg hn.symm hat
        obtain ⟨t, ins, o, -, -, hc, hfire⟩ :=
          V5.Frame.fired_site (fun _ => sound hpre) hX hget hσk (.inl rfl)
        obtain ⟨site, w⟩ := p
        change site = .wait at hw
        subst hw
        change kernel.code[Cert.Shard0.pc_bar_2]? = some ins at hc
        obtain rfl := Option.some.inj (hc.symm.trans Cert.Shard0.code_bar_2)
        simp only [eventTmpl, Fires] at hfire
        exact ⟨_, by rw [hget, hfire.1]⟩
      · rw [hσk] at hk1
        have hn : (code L g).next (.inr r) e = some (some d) := hk1.symm
        cases r with
        | loader l =>
          obtain ⟨l', -, rfl⟩ := next_of_loader hn
          exact hat.elim
        | mma m =>
          obtain ⟨m', -, rfl⟩ := next_of_mma hn
          exact hat.elim
        | sched s =>
          obtain ⟨s', -, rfl⟩ := next_of_sched hn
          exact hat.elim
        | cons c =>
          obtain ⟨c', hn', rfl⟩ := next_of_cons hn
          exact (Consumer.next_site_ne hn' hat).elim
end
end PTX.Kernels.Fp16Gemm8192.Proof

/-! ## TmemFacts -/
namespace PTX.Kernels.Fp16Gemm8192.Proof
open PTX PTX.Proof PTX.V5 PTX.V5.Core PTX.V5.Domain
noncomputable section
set_option maxRecDepth 100000
variable {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat} {X : Execution}
/-- A thread's trace without undefined behaviour has prefixes without it. -/
theorem noUb_take (hnu : ∀ k pc f, X.get (g, k) ≠ some ⟨pc, .ub f⟩) (k : Nat) :
    NoUb ((X.tr g).take k) := by
  intro e he f hk
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp (List.mem_of_mem_take he)
  exact hnu j e.pc f (by rw [← hk]; exact hj)

/-- **A thread's paired Tensor Memory operations count its state's.** -/
theorem tmem_ops_fact (hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X)
    (hg : g < L.threads) (hnu : ∀ k pc f, X.get (g, k) ≠ some ⟨pc, .ub f⟩) {k : Nat} {d : ThreadD}
    (hσ : V5.Frame.stateAt (code L) X g k = some (some d)) :
    tmemOps ((X.tr g).take k) = d.tmemOps (decide (g % L.block / 32 = 0)) ∧
      d.TmemWarp (decide (g % L.block / 32 = 0)) := by
  have hi := (clusterInv hpre hg (V5.Frame.trace (fun _ => sound hpre) hX hg) k _ hσ).2.2.2.2
  exact ⟨hi.1 (noUb_take hnu k), hi.2⟩

/-- A prologue state past the shuffle holds the thread's warp index. -/
theorem prologue_w (hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X)
    (hg : g < L.threads) {k : Nat} (hk : k ≤ (X.tr g).length) {p : Prologue.D}
    (hσ : V5.Frame.stateAt (code L) X g k = some (some (.inl p))) (hs : p.site ≠ .shfl) :
    p.w = g % L.block / 32 := by
  obtain ⟨hki, hw, -⟩ := (onPath_all hpre hX hg k hk).1 p hσ
  apply hw
  rw [hki]
  obtain ⟨site, w⟩ := p
  cases site <;> simp only [Prologue.index, Prologue.fenceIdx] at hs ⊢
  all_goals first | exact absurd rfl hs | omega | (split_ifs <;> omega)

/-- The column count register at the allocation holds 512. -/
theorem alloc_cols {d : Prologue.D} {t : TState} (hat : Prologue.AtD L g d t)
    (hs : d.site = .alloc) : readBits L g t 32 (.reg 91) =
      .ok (truncBits 32 (BitVec.ofNat 64 512)) := by
  obtain ⟨s, w⟩ := d; simp only at hs hat; subst hs
  have hr : t.regs 91 = some (PTX.V5.Core.b32 512) := by
    have hreg : Prologue.regTcCols = 91 := by
      simp [Prologue.regTcCols, Prologue.tcAllocColsAt, Ref.refPcs,
        Cert.Shard0.code_tc_0, Cert.Shard0.instr_tc_0]
    rw [← hreg]
    exact hat.2.2.2.2.2.2.2.2.2.2.2
  simp [readBits, readReg, hr, PTX.V5.Core.b32, bind, Except.bind, pure, Except.pure]

/-- The column count register at the deallocation holds 512. -/
theorem dealloc_cols {d : Consumer.D} {t : TState} (hat : Consumer.AtD L g d t)
    (hs : d.site = .dealloc) :
    readBits L g t 32 (.reg 875) = .ok (truncBits 32 (BitVec.ofNat 64 512)) := by
  obtain ⟨site, _, _, _, _, _, _, _, _, _, _⟩ := d; simp only at hs hat; subst hs
  have hr : t.regs 875 = some (PTX.V5.Core.b32 512) := by
    have hreg : Consumer.rDeallocCols = 875 := by
      simp [Consumer.rDeallocCols, Consumer.regAt, Consumer.tcDeallocColsReg,
        Consumer.opndReg, Ref.refPcs, Cert.Shard4.code_tc_39, Cert.Shard4.instr_tc_39]
    rw [← hreg]
    exact hat.2.2.2.2.2.2
  simp [readBits, readReg, hr, PTX.V5.Core.b32, bind, Except.bind, pure, Except.pure]

theorem toNat_512 : (truncBits 32 (BitVec.ofNat 64 512)).toNat = 512 := by
  simp [truncBits]

/-- **A paired Tensor Memory operation** is made by warp 0, in group two; it is the thread's
`n`-th, at the `n`-th operation's site and of its shape, and the state after it is the `n`-th
operation's successor. -/
theorem tmem_event_fact (hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X)
    (hg : g < L.threads) (hnu : ∀ k pc f, X.get (g, k) ≠ some ⟨pc, .ub f⟩) {k pc : Nat}
    {grp : CtaGroup} {dst : Option Loc} {act : Tmem.Request}
    (he : X.get (g, k) = some ⟨pc, .tc (.resource grp dst act)⟩) :
    g % L.block / 32 = 0 ∧ grp = .two ∧ pc = tmemPc (tmemOps ((X.tr g).take k)) ∧
      TmemShape (tmemOps ((X.tr g).take k)) act ∧
      ∃ d, V5.Frame.stateAt (code L) X g (k + 1) = some (some d) ∧
        TmemAfter (tmemOps ((X.tr g).take k)) d := by
  have hlen : k < (X.tr g).length := len_of_get he
  have he' : (X.tr g)[k]? = some ⟨pc, .tc (.resource grp dst act)⟩ := he
  have htr := V5.Frame.trace (fun _ => sound hpre) hX hg
  obtain ⟨σ, hσ⟩ : ∃ σ, V5.Frame.stateAt (code L) X g k = some σ := by
    rcases htr.fired he with ⟨τ, -, ha, -⟩ | ⟨-, hub⟩
    · exact ⟨τ, ha⟩
    · obtain ⟨pc', f, h⟩ := hub
      cases h
  obtain ⟨d, rfl⟩ : ∃ d, σ = some d := by
    cases σ with
    | none => exact absurd hσ (tracked hpre hX g k hg)
    | some d => exact ⟨d, rfl⟩
  obtain ⟨t, ins, o, hat, -, hc, hfire⟩ :=
    V5.Frame.fired_site (fun _ => sound hpre) hX he hσ (.inl rfl)
  have hsite := tmem_site hat hc hfire (e := ⟨pc, .tc (.resource grp dst act)⟩) rfl
  have hpc : pc = (code L g).pc d := by
    rcases fires_tmemTmpl (tmem_tmpl hat hsite hc) hfire with ⟨f, h⟩ | ⟨dst', act', h⟩ <;>
      simp only [Event.mk.injEq] at h <;> exact h.1
  obtain ⟨hops, hw⟩ := tmem_ops_fact hpre hX hg hnu hσ
  rw [hops]
  rcases d with ⟨site, w⟩ | (l | m | s | c)
  · change site = .alloc at hsite
    subst hsite
    have hw0 : w = 0 := hw (.inl rfl)
    have hW : w = g % L.block / 32 := prologue_w hpre hX hg hlen.le hσ (by simp)
    change kernel.code[Cert.Shard0.pc_tc_0]? = some ins at hc
    obtain rfl := Option.some.inj (hc.symm.trans Cert.Shard0.code_tc_0)
    obtain ⟨-, hgrp, n, hn, hact⟩ := fires_tcAlloc_resource hfire rfl
    rw [alloc_cols hat rfl] at hn
    obtain rfl := (Except.ok.inj hn).symm
    show g % L.block / 32 = 0 ∧ grp = .two ∧ pc = tmemPc 0 ∧ TmemShape 0 act ∧
      ∃ d, V5.Frame.stateAt (code L) X g (k + 1) = some (some d) ∧ TmemAfter 0 d
    subst hact
    refine ⟨by omega, hgrp, hpc, by rw [toNat_512]; rfl, ?_⟩
    rw [stateAt_succ_inl he' hσ]
    simp only [Prologue.next]
    split_ifs
    · refine ⟨_, rfl, ?_⟩
      exact ⟨_, rfl, .inl rfl⟩
    · refine ⟨_, rfl, ?_⟩
      exact ⟨_, rfl, .inr rfl⟩
  · exact hsite.elim
  · exact hsite.elim
  · exact hsite.elim
  · obtain ⟨site, m, n, m', n', cp, ap, resp, x, acc, base⟩ := c
    have hsucc : V5.Frame.stateAt (code L) X g (k + 1) =
      (Consumer.next L g ⟨site, m, n, m', n', cp, ap, resp, x,
        acc, base⟩ ⟨pc, .tc (.resource grp dst act)⟩).map (Option.map (.inr ∘ .cons)) := by
      rw [V5.Frame.stateAt_succ he', hσ]
      rfl
    rcases hsite with h | h <;> simp only at h <;> subst h
    · have hw0 : decide (g % L.block / 32 = 0) = true := hw (by simp)
      have h0 : g % L.block / 32 = 0 := by simpa using hw0
      rw [hw0]
      change kernel.code[Cert.Shard4.pc_tc_38]? = some ins at hc
      obtain rfl := Option.some.inj (hc.symm.trans Cert.Shard4.code_tc_38)
      obtain ⟨hgrp, -, hact⟩ := fires_tcRelinquish_resource hfire rfl
      show g % L.block / 32 = 0 ∧ grp = .two ∧ pc = tmemPc 1 ∧ TmemShape 1 act ∧
        ∃ d, V5.Frame.stateAt (code L) X g (k + 1) = some (some d) ∧ TmemAfter 1 d
      refine ⟨h0, hgrp, hpc, hact, ?_⟩
      rw [hsucc]
      exact ⟨_, rfl, _, rfl, rfl⟩
    · have hw0 : decide (g % L.block / 32 = 0) = true := hw (by simp)
      have h0 : g % L.block / 32 = 0 := by simpa using hw0
      rw [hw0]
      change kernel.code[Cert.Shard4.pc_tc_39]? = some ins at hc
      obtain rfl := Option.some.inj (hc.symm.trans Cert.Shard4.code_tc_39)
      obtain ⟨hgrp, -, n'', a, hn, hact⟩ := fires_tcDealloc_resource hfire rfl
      rw [dealloc_cols hat rfl] at hn
      obtain rfl := (Except.ok.inj hn).symm
      show g % L.block / 32 = 0 ∧ grp = .two ∧ pc = tmemPc 2 ∧ TmemShape 2 act ∧
        ∃ d, V5.Frame.stateAt (code L) X g (k + 1) = some (some d) ∧ TmemAfter 2 d
      refine ⟨h0, hgrp, hpc, ⟨a, by rw [hact, toNat_512]⟩, ?_⟩
      rw [hsucc]
      exact ⟨_, rfl, _, rfl, rfl⟩

/-- **A thread of warp 0 is in the rank table before its next operation.** -/
theorem tmem_stage_fact (hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X)
    (hg : g < L.threads) (hnu : ∀ k pc f, X.get (g, k) ≠ some ⟨pc, .ub f⟩)
    (h0 : g % L.block / 32 = 0) {d : ThreadD}
    (hσ : V5.Frame.stateAt (code L) X g (X.tr g).length =
      some (some d)) : TmemStage (tmemOps (X.tr g)) d := by
  obtain ⟨hops, hw⟩ := tmem_ops_fact hpre hX hg hnu hσ
  rw [List.take_length] at hops
  rw [hops]
  have hw0 : decide (g % L.block / 32 = 0) = true := by simpa using h0
  rw [hw0]
  rcases d with ⟨site, w⟩ | (l | m | s | c)
  · cases site
    case shfl | elect | alloc =>
      simp [ThreadD.tmemOps, TmemStage, Prologue.Site.vtime]
    case init i =>
      have := i.isLt
      simp [ThreadD.tmemOps, TmemStage, Prologue.Site.vtime]
      omega
    case allocWrite | warpBar => simp [ThreadD.tmemOps, TmemStage, ThreadD.exitOff]
    all_goals
      have hW := prologue_w hpre hX hg le_rfl hσ (by simp)
      simp only at hW
      simp [ThreadD.tmemOps, TmemStage, ThreadD.exitOff, hW, h0]
  · have := role_warp hpre hX hg _ le_rfl _ hσ
    simp [roleWarp, Prologue.warpOf] at this
    omega
  · have := role_warp hpre hX hg _ le_rfl _ hσ
    simp [roleWarp, Prologue.warpOf] at this
    omega
  · have := role_warp hpre hX hg _ le_rfl _ hσ
    simp [roleWarp, Prologue.warpOf] at this
    omega
  · obtain ⟨site, m, n, m', n', cp, ap, resp, x, acc, base⟩ := c
    cases site <;> simp [ThreadD.tmemOps, TmemStage, ThreadD.exitOff, Consumer.exitOff]

/-- **A thread of warp 0 exits after its three operations.** -/
theorem tmem_exit_fact (hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X)
    (hg : g < L.threads) (hnu : ∀ k pc f, X.get (g, k) ≠ some ⟨pc, .ub f⟩)
    (h0 : g % L.block / 32 = 0) {k pc : Nat} (he : X.get (g, k) = some ⟨pc, .exit⟩) :
    tmemOps ((X.tr g).take k) = 3 := by
  have hlen : k < (X.tr g).length := len_of_get he
  have htr := V5.Frame.trace (fun _ => sound hpre) hX hg
  obtain ⟨d, hσ, -⟩ := exit_event_state' hpre hX hg he
  obtain ⟨t, ins, o, -, -, hc, hfire⟩ :=
    V5.Frame.fired_site (fun _ => sound hpre) hX he hσ (.inl rfl)
  have hp := ret_pc hc (fires_exit_op hfire rfl)
  obtain ⟨hops, -⟩ := tmem_ops_fact hpre hX hg hnu hσ
  rw [hops]
  have hw0 : decide (g % L.block / 32 = 0) = true := by simpa using h0
  rw [hw0]
  rcases d with ⟨site, w⟩ | (l | m | s | c)
  · change site.pc ∈ _ at hp
    exfalso
    cases site <;> (clear * - hp; revert hp; decide +revert)
  · have := role_warp hpre hX hg _ hlen.le _ hσ
    simp [roleWarp, Prologue.warpOf] at this
    omega
  · have := role_warp hpre hX hg _ hlen.le _ hσ
    simp [roleWarp, Prologue.warpOf] at this
    omega
  · have := role_warp hpre hX hg _ hlen.le _ hσ
    simp [roleWarp, Prologue.warpOf] at this
    omega
  · obtain ⟨site, m, n, m', n', cp, ap, resp, x, acc, base⟩ := c
    change site.pc ∈ _ at hp
    cases site
    case exit => rfl
    all_goals (exfalso; clear * - hp; revert hp; decide +revert)

/-- **A thread at a paired Tensor Memory site fires the operation or undefined behaviour.** -/
theorem tmem_fire_fact (hpre : Pre P L mem0) (hg : g < L.threads) {d : ThreadD} {t : TState}
    (hσ : V5.Frame.stateAt (code L) X g (X.tr g).length = some (some d))
    (hat : d.AtTmem) (hr : Run kernel Prod L g {} (X.tr g) (some t)) :
    ∃ t1 m, Relation.ReflTransGen (Tau kernel Prod L g) t t1 ∧ out kernel Prod L g t1 = .ev m ∧
      TmemTmpl .two m := by
  have hσ' : (code L g).toMachine.after (some (code L g).init) (X.tr g) = some (some d) := by
    have h := hσ
    simp only [V5.Frame.stateAt, List.take_length] at h
    exact h
  obtain ⟨t1, hl, hgood⟩ := SiteMachine.end_good (sound hpre hg) hr hσ'
  have hout := SiteMachine.out_eq_of (sound hpre hg) hgood
  obtain ⟨ins, hc, -, -⟩ := ((sound hpre hg).steps d).site hgood.2
  simp only [SiteMachine.tmpl, hc] at hout
  exact ⟨t1, _, hl, hout, tmem_tmpl hgood.1 hat hc⟩
end
end PTX.Kernels.Fp16Gemm8192.Proof
