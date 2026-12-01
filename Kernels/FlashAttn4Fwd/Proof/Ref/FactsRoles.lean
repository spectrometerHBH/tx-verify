-- SPDX-License-Identifier: Apache-2.0
module

import Kernels.FlashAttn4Fwd.Proof.Cert.Shard0
import Kernels.FlashAttn4Fwd.Proof.Cert.Shard1
import Kernels.FlashAttn4Fwd.Proof.Cert.Shard2
import Kernels.FlashAttn4Fwd.Proof.Cert.Shard3
import Kernels.FlashAttn4Fwd.Proof.Cert.Shard4
import Kernels.FlashAttn4Fwd.Proof.Cert.Shard5
import Kernels.FlashAttn4Fwd.Proof.Cert.Shard6
import Kernels.FlashAttn4Fwd.Proof.Cert.Shard7
import Kernels.FlashAttn4Fwd.Proof.Cert.Shard8
import Kernels.FlashAttn4Fwd.Proof.Cert.Shard9
import Kernels.FlashAttn4Fwd.Proof.Ref.PrologueV5
import Kernels.FlashAttn4Fwd.Proof.Ref.StoreV5
import Kernels.FlashAttn4Fwd.Proof.Ref.CorrectionV5
import Kernels.FlashAttn4Fwd.Proof.Ref.LoaderV5
import Kernels.FlashAttn4Fwd.Proof.Ref.MmaV5
import Kernels.FlashAttn4Fwd.Proof.Ref.SoftmaxV5
public import Kernels.FlashAttn4Fwd.Proof.Interface.Steps
public import Kernels.FlashAttn4Fwd.Proof.Interface.StepsPolls
public import Kernels.FlashAttn4Fwd.Proof.Interface.Thread
public import Kernels.FlashAttn4Fwd.Proof.Ref.FactsBase
public import Kernels.FlashAttn4Fwd.Proof.Ref.Follow
public import Kernels.FlashAttn4Fwd.Proof.Ref.Sites
public import Kernels.FlashAttn4Fwd.Proof.Ref.Thread
public import Kernels.FlashAttn4Fwd.Proof.Ref.TileDef
public import Kernels.FlashAttn4Fwd.Proof.Support
public import Lemmas.Step.ExitLast
public import Lemmas.Tensor.BoxWrite
public import Lemmas.TensorStore.StoreWrite
public import Lemmas.V5.Progress.Sched
public import Mathlib.Tactic.FinCases

public section

-- ===== from FactsOrigin =====
/-! # The origin of a continuing event

`event_origin` gives the state an event fires from, with an unknown successor. An event that
neither ends the thread (`Ends`: an exit or undefined behaviour) nor is the thread's last fires
with a successor state (`event_cont`, `prior_cont`), which is what the roles' site lemmas
(`Softmax.site_event`, `Correction.site_event`) take to name the event of a site (`Ev`). The
role of a state follows from the thread's warp (`role_of_warp`). -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof.Cross
open PTX PTX.Proof PTX.Flow PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}

/-- **An event that does not end its thread fires from its state and continues.** -/
theorem event_cont (hpre : Pre P L mem0) (hX : Consistent L kernel asms mem0 X)
    (ht : V5.Frame.Tracked (code L) X) {J : Nat → ThreadD → List Event → Prop}
    (hJ : ∀ g < L.threads, RunInv L g (J g)) {g k : Nat} {e : Event}
    (he : X.get (g, k) = some e) (hend : ¬ EventEnds e) :
    ∃ d t ins u, V5.Frame.stateAt (code L) X g k = some (some d) ∧ J g d ((X.tr g).take k) ∧
      (code L g).AtD d t ∧ (code L g).inv d ∧ kernel.code[(code L g).pc d]? = some ins ∧
      Fires ((code L g).pc d) (eventTmpl asms L g t ins.op) e (some u) := by
  obtain ⟨d, t, ins, o, hσ, hJ', hat, hi, hc, hf⟩ :=
    event_origin hpre hX ht hJ he (fun pc f h => hend (.inl ⟨f, by rw [h]⟩))
  cases o with
  | none => exact absurd (fires_none_ends hf) hend
  | some u => exact ⟨d, t, ins, u, hσ, hJ', hat, hi, hc, hf⟩

/-- **An event followed by another fires from its state and continues.** -/
theorem prior_cont (hpre : Pre P L mem0) (hX : Consistent L kernel asms mem0 X)
    (ht : V5.Frame.Tracked (code L) X) {J : Nat → ThreadD → List Event → Prop}
    (hJ : ∀ g < L.threads, RunInv L g (J g)) {g j : Nat} {e : Event}
    (he : X.get (g, j) = some e) (hl : j + 1 < (X.tr g).length) :
    ∃ d t ins u, V5.Frame.stateAt (code L) X g j = some (some d) ∧ J g d ((X.tr g).take j) ∧
      (code L g).AtD d t ∧ (code L g).inv d ∧ kernel.code[(code L g).pc d]? = some ins ∧
      Fires ((code L g).pc d) (eventTmpl asms L g t ins.op) e (some u) := by
  have hC : ∀ g < L.threads, (code L g).Sound := fun _ hg => sound hpre hg
  have hg := V5.Frame.lt_of_get hX he
  obtain ⟨τ, u, ha, hf⟩ := (V5.Frame.trace (C := code L) hC hX hg).fired_some he hl
  cases τ with
  | none => exact absurd ha (ht g j hg)
  | some d =>
    obtain ⟨t, ins, hat, hi, hc, hfi⟩ := V5.Frame.fired_site_of (C := code L) hC hg hf (.inl rfl)
    exact ⟨d, t, ins, u, ha, RunInv.holds hpre hX hg (hJ g hg) (by omega) ha, hat, hi, hc, hfi⟩

/-- An event before a later event of its thread does not end the thread. -/
theorem not_ends_of_lt {g j k : Nat} {e e' : Event} (hX : Consistent L kernel asms mem0 X)
    (he : X.get (g, j) = some e) (he' : X.get (g, k) = some e') (hjk : j < k) : ¬ EventEnds e := by
  intro hend
  have hg := V5.Frame.lt_of_get hX he
  obtain ⟨o, hr⟩ := hX.thr g hg
  have h1 := run_end_last hr he hend
  have h2 : k < (X.tr g).length := (List.getElem?_eq_some_iff.mp he').1
  omega

/-- A thread's role state is the role of its warp. -/
theorem role_of_state (hpre : Pre P L mem0) (hX : Consistent L kernel asms mem0 X) {g k : Nat}
    {r : Role} (hg : g < L.threads)
    (hσ : V5.Frame.stateAt (code L) X g k = some (some (.inr r))) : r.kind.Warp (warpOf L g) :=
  role_warp_run hpre hg (V5.Frame.trace (C := code L) (fun _ hg => sound hpre hg) hX hg) k r hσ

/-- The run invariant that holds everywhere. -/
theorem trueJ_run (L : Launch) (g : Nat) : RunInv L g (fun _ _ => True) where
  init := trivial
  step := fun _ _ _ _ _ _ => trivial

end
end PTX.Kernels.FlashAttn4Fwd.Proof.Cross

-- ===== from FactsAccess =====
/-! # The threads' memory accesses and polls (fields of `AsyncFacts`, `OlderFacts`, `ExitFacts`)

These facts need only that every event fires from its site's instruction (`event_origin`):

* a poll is on an mbarrier of its thread's CTA (`fires_wait_local`: the kernel's polls use no
  cluster addressing; `ExitFacts_wait_own`);
* the kernel's generic loads and stores all name shared memory (`kernel_no_global`), so every
  access of a thread is shared (`OlderFacts_access_shared`) and, its address computed without
  cluster addressing, of the thread's own CTA (`AsyncFacts_access_own`). -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof.Cross
open PTX PTX.Proof PTX.Flow PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}

/-- **A poll names a barrier of its thread's CTA.** -/
theorem _root_.PTX.Kernels.FlashAttn4Fwd.Proof.ExitFacts_wait_own
    (hpre : Pre P L mem0) (hX : Consistent L kernel asms mem0 X)
    (ht : V5.Frame.Tracked (code L) X) :
    ∀ {g k pc p : Nat} {m : Loc} {ok acq : Bool} {sc : MbarScope}, g < L.threads →
      X.get (g, k) = some ⟨pc, .wait m p ok acq sc⟩ → m.cta = ctaOf L g := by
  intro g k pc p m ok acq sc _ he
  obtain ⟨d, t, ins, o, -, -, -, -, -, hf⟩ :=
    event_origin hpre hX ht (J := fun _ _ _ => True) (fun g _ => trueJ_run L g) he nofun
  exact (fires_wait_local hf rfl).2

/-- The kernel has no generic load or store of global memory. -/
theorem kernel_no_global : OpPcsFast kernel.code globalMemOp [] = true := by
  decide +kernel

/-- The kernel has no atomic memory instruction. -/
theorem access_noAtomic : kernel.code.all (fun ins => !rmwOp ins.op) = true := by
  decide +kernel

/-- **A thread's access is a read or a write**: the kernel has no atomic read-modify-write. -/
theorem access_rw (hX : Consistent L kernel asms mem0 X) {e : EvId} {a : Acc} {w : Bool}
    (h : X.Access e a w) :
    (∃ bs, X.Reads e a bs ∧ w = false) ∨ (∃ bs, X.Writes e a bs ∧ w = true) :=
  (Execution.access_iff_of_not_rmw fun _ _ _ _ he => no_kind_of_code hX rmwOp
    (fun k => ∃ a o n, k = .rmw a o n) (fun _ ⟨_, _, _, h⟩ => by cases h)
    (fun hf ⟨_, _, _, hk⟩ => fires_rmw_op hf hk) access_noAtomic he ⟨_, _, _, rfl⟩).mp h

/-- **A thread's access is in shared memory, of its own CTA.** -/
theorem access_local (hpre : Pre P L mem0) (hX : Consistent L kernel asms mem0 X)
    (ht : V5.Frame.Tracked (code L) X) {g k : Nat} {a : Acc} {w : Bool}
    (h : X.Access (g, k) a w) : a.loc.space = .shared ∧ a.loc.cta = ctaOf L g := by
  have hglob : ∀ {pc : Nat} {ins : Instr}, kernel.code[pc]? = some ins →
      globalMemOp ins.op = false := by
    intro pc ins hc
    by_contra hne
    simpa using OpPcsFast.mem kernel_no_global hc (by simpa using hne)
  rcases access_rw hX h with ⟨bs, ⟨pc, he⟩, -⟩ | ⟨bs, ⟨pc, he⟩, -⟩
  · obtain ⟨d, t, ins, o, -, -, -, -, hc, hf⟩ :=
      event_origin hpre hX ht (J := fun _ _ _ => True) (fun g _ => trueJ_run L g) he nofun
    rcases fires_read_loc hf rfl with ⟨h1, h2⟩ | hd
    · have hs := globalMemOp_space (hglob hc) (.inl h1)
      exact ⟨hs, h2 hs⟩
    · simp [globalMemOp_dynamic (hglob hc)] at hd
  · obtain ⟨d, t, ins, o, -, -, -, -, hc, hf⟩ :=
      event_origin hpre hX ht (J := fun _ _ _ => True) (fun g _ => trueJ_run L g) he nofun
    rcases fires_write_loc hf rfl with ⟨h1, h2⟩ | hd
    · have hs := globalMemOp_space (hglob hc) (.inr h1)
      exact ⟨hs, h2 hs⟩
    · simp [globalMemOp_dynamic (hglob hc)] at hd

/-- **A thread's memory access is of shared memory.** -/
theorem _root_.PTX.Kernels.FlashAttn4Fwd.Proof.OlderFacts_access_shared
    (hpre : Pre P L mem0) (hX : Consistent L kernel asms mem0 X)
    (ht : V5.Frame.Tracked (code L) X) :
    ∀ {g k : Nat} {a : Acc} {w : Bool}, X.Access (g, k) a w → a.loc.space = .shared :=
  fun h => (access_local hpre hX ht h).1

/-- **A thread's shared accesses are of its own CTA.** -/
theorem _root_.PTX.Kernels.FlashAttn4Fwd.Proof.AsyncFacts_access_own
    (hpre : Pre P L mem0) (hX : Consistent L kernel asms mem0 X)
    (ht : V5.Frame.Tracked (code L) X) :
    ∀ {g k : Nat} {a : Acc} {w : Bool}, X.Access (g, k) a w → a.loc.space = .shared →
      a.loc.cta = ctaOf L g :=
  fun h _ => (access_local hpre hX ht h).2

end
end PTX.Kernels.FlashAttn4Fwd.Proof.Cross

-- ===== from FactsCluster =====
/-! # The cluster start, from the prologue's run invariant

`ClusterFacts`, `ThreadFacts.init_site`, `ThreadFacts.cluster_ops` and the initialization fields
of `RingFacts` and `TcFacts`, from the thread's machine:

* no role site is a cluster-barrier operation (`Role.noClusterSite`, decided on the sites), so
  every cluster-barrier operation fires at a prologue state, at the arrival or the wait site;
* the thread's first cluster-barrier operation fires at the arrival site (`cl_arrive_state`):
  a role state follows a cluster-barrier operation (`role_cluster`) and the wait site follows
  one (`Prologue.Run.clusters`); the next state is the wait site (`cl_wait_state`), whose event
  is the second and last one;
* an event of a kind the prologue does not fire is a role state's, after the wait;
* an initialization fires at an initialization site of warp 0 or 12 (`Prologue.Inv`), before
  the arrival (the site has passed no cluster-barrier operation), and the fences of the
  initializations before it number fewer than the two at the arrival (`Prologue.Run.fenced`,
  `Prologue.Run.fences`).

Each fact takes the machine's tracking of every thread (`V5.Frame.Tracked`). -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof
open PTX PTX.Proof PTX.Flow PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section
set_option maxRecDepth 100000

/-! ### No role site is a cluster-barrier operation -/

/-- The positions of the cluster-barrier operations. -/
abbrev clusterPcs : List Nat := [Ref.Sites.clusterArrive_0, Ref.Sites.clusterWait_0]

theorem kernel_cluster_pcs : OpPcsFast kernel.code clusterOp clusterPcs = true := by
  decide +kernel

theorem Loader.site_not_cluster (s : Loader.Site) : s.pc ∉ clusterPcs := by
  cases s <;> site_decide

theorem Store.site_not_cluster (s : Store.Site) : s.pc ∉ clusterPcs := by
  cases s <;> site_decide

theorem Idle.site_not_cluster (s : Idle.Site) : s.pc ∉ clusterPcs := by
  cases s <;> site_decide

theorem Correction.site_not_cluster (s : Correction.Site) : s.pc ∉ clusterPcs := by
  cases s <;> site_decide

theorem Softmax.site_not_cluster (s : Softmax.Site) : s.pc ∉ clusterPcs := by
  cases s <;> site_decide

theorem Mma.site_not_cluster (s : Mma.Site) : s.pc ∉ clusterPcs := by
  cases s <;> site_decide

/-- No site of a composed role is a cluster-barrier operation. -/
@[expose] def Role.NoClusterSite (L : Launch) : Prop :=
  ∀ g (r : Role) ins, kernel.code[(code L g).pc (.inr r)]? = some ins → clusterOp ins.op = false

/-- **No role site is a cluster-barrier operation.** -/
theorem Role.noClusterSite (L : Launch) : Role.NoClusterSite L := by
  intro g r ins hc
  by_contra hop
  have hpc := OpPcsFast.mem kernel_cluster_pcs hc (by simpa using hop)
  cases r with
  | idle s => exact Idle.site_not_cluster s.site hpc
  | loader d => exact Loader.site_not_cluster d.site hpc
  | mma d => exact Mma.site_not_cluster d.site hpc
  | store d => exact Store.site_not_cluster d.site hpc
  | softmax d => exact Softmax.site_not_cluster d.site hpc
  | corr d => exact Correction.site_not_cluster d.site hpc

/-! ### Counting along prefixes -/

theorem countP_take_succ {α : Type} (p : α → Bool) {l : List α} {j : Nat} (hj : j < l.length) :
    (l.take (j + 1)).countP p = (l.take j).countP p + if p l[j] then 1 else 0 := by
  rw [List.take_add_one, List.getElem?_eq_getElem hj, Option.toList_some, List.countP_append,
    List.countP_singleton]

theorem countP_take_mono {α : Type} (p : α → Bool) {l : List α} {i j : Nat} (h : i ≤ j) :
    (l.take i).countP p ≤ (l.take j).countP p :=
  (List.take_sublist_take_left h).countP_le

/-- A count that grows between two prefixes has an element in between. -/
theorem exists_of_countP_take_lt {α : Type} (p : α → Bool) {l : List α} {a c : Nat}
    (h : (l.take a).countP p < (l.take c).countP p) :
    ∃ f, a ≤ f ∧ f < c ∧ ∃ hf : f < l.length, p l[f] = true := by
  induction c with
  | zero => simp at h
  | succ c ih =>
    by_cases hlt : (l.take a).countP p < (l.take c).countP p
    · obtain ⟨f, h1, h2, hf, hp⟩ := ih hlt
      exact ⟨f, h1, by omega, hf, hp⟩
    · by_cases hc : c < l.length
      · have hac : a ≤ c := by
          by_contra hn
          have := countP_take_mono p (l := l) (show c + 1 ≤ a by omega)
          omega
        rw [countP_take_succ p hc] at h
        split_ifs at h with hp
        · exact ⟨c, hac, by omega, hc, hp⟩
        · omega
      · rw [List.take_of_length_le (by omega : l.length ≤ c + 1)] at h
        rw [List.take_of_length_le (by omega : l.length ≤ c)] at hlt
        omega

/-- At most two elements satisfy `p` when only positions `a` and `a + 1` may. -/
theorem countP_le_two {α : Type} (p : α → Bool) (l : List α) (a : Nat)
    (h : ∀ i (hi : i < l.length), p l[i] = true → i = a ∨ i = a + 1) : l.countP p ≤ 2 := by
  have key : ∀ n,
      (l.take n).countP p ≤ (if a < n then 1 else 0) + (if a + 1 < n then 1 else 0) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      by_cases hn : n < l.length
      · rw [countP_take_succ p hn]
        by_cases hp : p l[n] = true
        · simp only [hp, ↓reduceIte]
          rcases h n hn hp with rfl | rfl <;> split_ifs at ih ⊢ <;> omega
        · simp only [hp, Bool.false_eq_true, ↓reduceIte]
          split_ifs at ih ⊢ <;> omega
      · rw [List.take_of_length_le (by omega : l.length ≤ n + 1)]
        rw [List.take_of_length_le (by omega : l.length ≤ n)] at ih
        split_ifs at ih ⊢ <;> omega
  have := key l.length
  rw [List.take_length] at this
  split_ifs at this <;> omega

/-! ### The cluster arrival and wait -/

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}

/-- No event before the first cluster-barrier operation is one. -/
theorem cl_none {g : Nat} :
    ∀ x ∈ (X.tr g).take (clFirst X g), Prologue.isCluster x.kind = false := by
  intro x hx
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
  have hj' : j < clFirst X g := by simp at hj; omega
  rw [List.getElem_take, ← isCluster_kind]
  exact List.not_of_lt_findIdx hj'

/-- The first cluster-barrier operation. -/
theorem cl_kind {g : Nat} (hcl : clFirst X g < (X.tr g).length) :
    ∃ op, ((X.tr g)[clFirst X g]).kind = .cluster op := by
  have hfirst : PTX.isCluster (X.tr g)[clFirst X g] = true := List.findIdx_getElem (w := hcl)
  rw [isCluster_kind] at hfirst
  revert hfirst
  cases ((X.tr g)[clFirst X g]).kind <;> simp [Prologue.isCluster]

variable (hpre : Pre P L mem0) (hX : Consistent L kernel asms mem0 X)
    (ht : V5.Frame.Tracked (code L) X)
include hpre hX ht

/-- **The first cluster-barrier operation fires at the arrival site.** -/
theorem cl_arrive_state {g : Nat} (hg : g < L.threads) (hcl : clFirst X g < (X.tr g).length) :
    V5.Frame.stateAt (code L) X g (clFirst X g) = some (some (.inl ⟨.clArrive⟩)) := by
  have hC : ∀ g < L.threads, (code L g).Sound := fun _ hg => sound hpre hg
  have htr := V5.Frame.trace hC hX hg
  have he : X.get (g, clFirst X g) = some (X.tr g)[clFirst X g] := List.getElem?_eq_getElem hcl
  obtain ⟨op, hop⟩ := cl_kind hcl
  obtain ⟨d, hσ⟩ := V5.Frame.event_state hC hX ht he (fun _ f h => by rw [h] at hop; cases hop)
  rcases d with p | r
  · have hev := pro_event hpre hX he hσ (fun f h => by rw [hop] at h; cases h)
    rw [hop] at hev
    have hR := Prologue.run hpre hg htr (clFirst X g) p hσ
    rcases hev.cluster_site with h | h
    · obtain ⟨s⟩ := p
      simp only at h
      subst h
      exact hσ
    · have h0 := hR.clusters
      rw [List.countP_eq_zero.mpr fun x hx => by simp [cl_none x hx], h] at h0
      cases h0
  · obtain ⟨x, hx, hxc⟩ := role_cluster hpre hg htr (clFirst X g) r hσ
    rw [cl_none x hx] at hxc
    cases hxc

/-- The state after the arrival is the wait site. -/
theorem cl_wait_state {g : Nat} (hg : g < L.threads) (hcl : clFirst X g < (X.tr g).length) :
    V5.Frame.stateAt (code L) X g (clFirst X g + 1) = some (some (.inl ⟨.clWait⟩)) := by
  have he : (X.tr g)[clFirst X g]? = some (X.tr g)[clFirst X g] := List.getElem?_eq_getElem hcl
  rw [V5.Frame.stateAt_succ he, cl_arrive_state hpre hX ht hg hcl]
  rfl

/-- **The first cluster-barrier operation is the relaxed, unaligned arrival.** -/
theorem ClusterFacts_arrive :
    ∀ {g : Nat}, g < L.threads → clFirst X g < (X.tr g).length →
      ∃ pc, X.get (g, clFirst X g) = some ⟨pc, .cluster (.arrive false false)⟩ := by
  intro g hg hcl
  have hC : ∀ g < L.threads, (code L g).Sound := fun _ hg => sound hpre hg
  have he : X.get (g, clFirst X g) = some (X.tr g)[clFirst X g] := List.getElem?_eq_getElem hcl
  obtain ⟨t, ins, o, -, -, hc, hf⟩ :=
    V5.Frame.fired_site hC hX he (cl_arrive_state hpre hX ht hg hcl) (.inl rfl)
  obtain rfl := Option.some.inj (hc.symm.trans Cert.Shard0.code_bar_0)
  exact ⟨_, by rw [he, hf.1]⟩

/-- **The next event is the unaligned wait.** -/
theorem ClusterFacts_wait :
    ∀ {g : Nat}, g < L.threads → clFirst X g + 1 < (X.tr g).length →
      ∃ pc, X.get (g, clFirst X g + 1) = some ⟨pc, .cluster (.wait false)⟩ := by
  intro g hg hcl
  have hC : ∀ g < L.threads, (code L g).Sound := fun _ hg => sound hpre hg
  have he : X.get (g, clFirst X g + 1) = some (X.tr g)[clFirst X g + 1] :=
    List.getElem?_eq_getElem hcl
  obtain ⟨t, ins, o, -, -, hc, hf⟩ :=
    V5.Frame.fired_site hC hX he (cl_wait_state hpre hX ht hg (by omega)) (.inl rfl)
  obtain rfl := Option.some.inj (hc.symm.trans Cert.Shard0.code_bar_1)
  exact ⟨_, by rw [he, hf.1]⟩

/-- **A thread that reaches the arrival shuffled first.** -/
theorem ClusterFacts_shfl0 :
    ∀ {g : Nat}, g < L.threads → clFirst X g < (X.tr g).length →
      0 < clFirst X g ∧ ∃ pc md a b c r o, X.get (g, 0) = some ⟨pc, .shfl md a b c r o⟩ := by
  intro g hg hcl
  have hσc := cl_arrive_state hpre hX ht hg hcl
  have hc0 : 0 < clFirst X g := by
    by_contra h0
    rw [show clFirst X g = 0 by omega, V5.Frame.stateAt_zero] at hσc
    cases hσc
  refine ⟨hc0, ?_⟩
  have he0 : (X.tr g)[0]? = some (X.tr g)[0] := List.getElem?_eq_getElem (by omega)
  obtain ⟨d1, hσ1⟩ := V5.Frame.stateAt_live ht hg hσc (show 1 ≤ clFirst X g by omega)
  rw [V5.Frame.stateAt_succ he0, V5.Frame.stateAt_zero] at hσ1
  change X.get (g, 0) = some (X.tr g)[0] at he0
  generalize (X.tr g)[0] = x at hσ1 he0
  obtain ⟨pc0, k0⟩ := x
  change (Prologue.next L g ⟨.shfl0⟩ ⟨pc0, k0⟩).map (Option.bind · (handoff L g)) =
    some (some d1) at hσ1
  cases k0 with
  | shfl md a b c r o => exact ⟨pc0, md, a, b, c, r, o, he0⟩
  | _ => simp [Prologue.next] at hσ1

/-- A cluster-barrier operation fires at the arrival or the wait site. -/
theorem cluster_state {g k pc : Nat} {op : ClusterOp} (he : X.get (g, k) = some ⟨pc, .cluster op⟩) :
    ∃ p : Prologue.D, V5.Frame.stateAt (code L) X g k = some (some (.inl p)) ∧
      (p.site = .clArrive ∨ p.site = .clWait) := by
  have hC : ∀ g < L.threads, (code L g).Sound := fun _ hg => sound hpre hg
  obtain ⟨d, hσ⟩ := V5.Frame.event_state hC hX ht he (fun _ _ h => by cases h)
  rcases d with p | r
  · exact ⟨p, hσ, (pro_event hpre hX he hσ (fun f h => by cases h)).cluster_site⟩
  · obtain ⟨t, ins, o, -, -, hc, hf⟩ := V5.Frame.fired_site hC hX he hσ (.inl rfl)
    have h := fires_cluster_op hf rfl
    have hn := Role.noClusterSite L g r ins hc
    rw [h] at hn
    cases hn

/-- **The thread's only cluster-barrier operations are the arrival and the wait.** -/
theorem ClusterFacts_cl_only :
    ∀ {g k pc : Nat} {op : ClusterOp}, g < L.threads →
      X.get (g, k) = some ⟨pc, .cluster op⟩ → k = clFirst X g ∨ k = clFirst X g + 1 := by
  intro g k pc op hg he
  have hC : ∀ g < L.threads, (code L g).Sound := fun _ hg => sound hpre hg
  have htr := V5.Frame.trace hC hX hg
  have hk : k < (X.tr g).length := (List.getElem?_eq_some_iff.mp he).1
  have hkc : Prologue.isCluster ((X.tr g)[k]).kind = true := by
    have h : (X.tr g)[k] = ⟨pc, .cluster op⟩ := (List.getElem?_eq_some_iff.mp he).2
    rw [h]
    rfl
  obtain ⟨p, hσ, hs⟩ := cluster_state hpre hX ht he
  have hR := Prologue.run hpre hg htr k p hσ
  -- No cluster-barrier operation before `k` puts the first one at or after `k`.
  have hle : clFirst X g ≤ k := by
    by_contra hlt
    exact absurd (List.not_of_lt_findIdx (show k < clFirst X g by omega))
      (by rw [isCluster_kind]; simp [hkc])
  have hcl : clFirst X g < (X.tr g).length := by omega
  rcases hs with hs | hs
  · -- At the arrival site no operation precedes, so `k` is the first.
    left
    by_contra hne
    have hlt : clFirst X g < k := by omega
    have h0 := hR.clusters
    rw [hs] at h0
    have h1 : 0 < ((X.tr g).take k).countP (fun e => Prologue.isCluster e.kind) := by
      refine List.countP_pos_iff.mpr ⟨(X.tr g)[clFirst X g], ?_, ?_⟩
      · exact List.mem_iff_getElem.mpr ⟨clFirst X g, by simp; omega, by simp⟩
      · obtain ⟨op', hop⟩ := cl_kind hcl
        rw [hop]
        rfl
    simp only [Prologue.Site.clusters] at h0
    omega
  · -- At the wait site one operation precedes; the arrival's state is not the wait site.
    right
    have hne : k ≠ clFirst X g := by
      intro hkc'
      rw [hkc', cl_arrive_state hpre hX ht hg hcl] at hσ
      simp only [Option.some.injEq, Sum.inl.injEq] at hσ
      rw [← hσ] at hs
      cases hs
    by_contra hne'
    have hlt : clFirst X g + 1 < k := by omega
    have hσw := cl_wait_state hpre hX ht hg hcl
    have hew : X.get (g, clFirst X g + 1) = some (X.tr g)[clFirst X g + 1] :=
      List.getElem?_eq_getElem (show clFirst X g + 1 < (X.tr g).length by omega)
    have hevw := pro_event hpre hX hew hσw (fun f h => by
      have := (show Prologue.EvOk L g .clWait ((X.tr g)[clFirst X g + 1]).kind from by
        obtain ⟨t, ins, o, hat, -, hc, hf⟩ := V5.Frame.fired_site hC hX hew hσw (.inl rfl)
        obtain rfl := Option.some.inj (hc.symm.trans Cert.Shard0.code_bar_1)
        exact ⟨_, by rw [hf.1]⟩)
      obtain ⟨op', h'⟩ := this
      rw [h] at h'
      cases h')
    obtain ⟨op', hop'⟩ := hevw
    obtain ⟨op0, hop0⟩ := cl_kind hcl
    have h2 : 2 ≤ ((X.tr g).take k).countP (fun e => Prologue.isCluster e.kind) := by
      have m1 := countP_take_mono (fun e : Event => Prologue.isCluster e.kind) (l := X.tr g)
        (show clFirst X g + 2 ≤ k by omega)
      have i1 : Prologue.isCluster ((X.tr g)[clFirst X g]).kind = true := by rw [hop0]; rfl
      have i2 : Prologue.isCluster ((X.tr g)[clFirst X g + 1]).kind = true := by rw [hop']; rfl
      rw [countP_take_succ _ (by omega), countP_take_succ _ hcl] at m1
      simp only [i1, i2, ↓reduceIte] at m1
      omega
    have h0 := hR.clusters
    rw [hs] at h0
    simp only [Prologue.Site.clusters] at h0
    omega

/-- **Every event of a kind the prologue does not fire follows the wait.** -/
theorem ClusterFacts_post :
    ∀ {g j : Nat} {ev : Event}, g < L.threads → X.get (g, j) = some ev →
      ¬ PreKind ev.kind → (∀ f, ev.kind ≠ .ub f) → clFirst X g + 1 < j := by
  intro g j ev hg he hk hub
  have hC : ∀ g < L.threads, (code L g).Sound := fun _ hg => sound hpre hg
  have htr := V5.Frame.trace hC hX hg
  have hj : j < (X.tr g).length := (List.getElem?_eq_some_iff.mp he).1
  obtain ⟨d, hσ⟩ := V5.Frame.event_state hC hX ht he (fun pc f h => hub f (by rw [h]))
  rcases d with p | r
  · have hev := pro_event hpre hX he hσ hub
    exfalso
    apply hk
    have := hev.proKind
    revert this
    cases ev.kind <;> simp [Prologue.ProKind, PreKind]
  · obtain ⟨x, hx, hxc⟩ := role_cluster hpre hg htr j r hσ
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
    have hi' : i < j := by simp at hi; omega
    have hci : clFirst X g ≤ i := by
      by_contra hlt
      have h1 := List.not_of_lt_findIdx (show i < clFirst X g by omega)
      rw [isCluster_kind] at h1
      rw [List.getElem_take, h1] at hxc
      cases hxc
    have hcl : clFirst X g < (X.tr g).length := by omega
    by_contra hle
    have hj' : j = clFirst X g + 1 := by omega
    rw [hj', cl_wait_state hpre hX ht hg hcl] at hσ
    cases hσ

/-- **An initialization is followed by a fence before the arrival**, in a thread that reaches
the arrival. -/
theorem ClusterFacts_fence_of_arrive :
    ∀ {g a pc c : Nat} {m : Loc}, g < L.threads → clFirst X g < (X.tr g).length →
      X.get (g, a) = some ⟨pc, .mbInit m c⟩ →
      ∃ f pcf, a < f ∧ f < clFirst X g ∧ X.get (g, f) = some ⟨pcf, .fenceMbarInit⟩ := by
  intro g a pc c m hg hcl he
  have hC : ∀ g < L.threads, (code L g).Sound := fun _ hg => sound hpre hg
  have htr := V5.Frame.trace hC hX hg
  have ha : a < (X.tr g).length := (List.getElem?_eq_some_iff.mp he).1
  have hea : (X.tr g)[a] = ⟨pc, .mbInit m c⟩ := (List.getElem?_eq_some_iff.mp he).2
  obtain ⟨p, hσ, hled, -, -⟩ := init_state hpre hX ht (Role.noInitSite L) he
  have hRa := Prologue.run hpre hg htr a p hσ
  -- The initialization site has passed no cluster-barrier operation: `a` is before the arrival.
  have hpcl : p.site.clusters = 0 := by
    obtain ⟨s⟩ := p
    cases s <;> simp_all [Prologue.Site.led, Prologue.Site.clusters]
  have hac : a < clFirst X g := by
    by_contra hge
    have h1 : 0 < ((X.tr g).take a).countP (fun e => Prologue.isCluster e.kind) := by
      by_cases hca : clFirst X g = a
      · exfalso
        obtain ⟨op, hop⟩ := cl_kind hcl
        simp [hca, hea] at hop
      · refine List.countP_pos_iff.mpr ⟨(X.tr g)[clFirst X g], ?_, ?_⟩
        · exact List.mem_iff_getElem.mpr ⟨clFirst X g, by simp; omega, by simp⟩
        · obtain ⟨op, hop⟩ := cl_kind hcl
          rw [hop]
          rfl
    have h0 := hRa.clusters
    omega
  -- The fences: fewer than two before `a`, two before the arrival.
  have hRc := Prologue.run hpre hg htr (clFirst X g) _ (cl_arrive_state hpre hX ht hg hcl)
  have hfa := hRc.fenced a (by simp; omega) (by rw [List.getElem_take, hea]; rfl)
  rw [List.take_take, Nat.min_eq_left (Nat.le_of_lt hac)] at hfa
  have hfc := hRc.fences
  simp only [Prologue.Site.fences] at hfc
  have hlt : ((X.tr g).take a).countP (fun e : Event => Prologue.isFence e.kind) <
      ((X.tr g).take (clFirst X g)).countP (fun e : Event => Prologue.isFence e.kind) := by
    rw [hfc]
    exact hfa
  obtain ⟨f, hf1, hf2, hf, hp⟩ := exists_of_countP_take_lt _ hlt
  have hfa' : f ≠ a := by
    rintro rfl
    rw [hea] at hp
    cases hp
  refine ⟨f, ((X.tr g)[f]).pc, by omega, hf2, ?_⟩
  have hk : ((X.tr g)[f]).kind = .fenceMbarInit := by
    revert hp
    cases ((X.tr g)[f]).kind <;> simp [Prologue.isFence]
  exact get_kind (List.getElem?_eq_getElem hf) hk

/-- `ClusterFacts.fence`: `ClusterFacts_fence_of_arrive`. -/
theorem ClusterFacts_fence :
    ∀ {g a pc c : Nat} {m : Loc}, g < L.threads → clFirst X g < (X.tr g).length →
      X.get (g, a) = some ⟨pc, .mbInit m c⟩ →
      ∃ f pcf, a < f ∧ f < clFirst X g ∧ X.get (g, f) = some ⟨pcf, .fenceMbarInit⟩ :=
  ClusterFacts_fence_of_arrive hpre hX ht

/-- **Every initialization is of a table barrier of the thread's CTA, with its count**: warp
12's of the handshake barrier, warp 0's of the others. -/
theorem ClusterFacts_init_site :
    ∀ {g k pc c : Nat} {m : Loc}, g < L.threads →
      X.get (g, k) = some ⟨pc, .mbInit m c⟩ →
        ∃ b : FBar, m = b.loc L (ctaOf L g) ∧ c = b.count ∧
          (b = .dealloc → warpOf L g = 12) ∧ (b ≠ .dealloc → warpOf L g = 0) := by
  intro g k pc c m hg he
  have hC : ∀ g < L.threads, (code L g).Sound := fun _ hg => sound hpre hg
  obtain ⟨p, hσ, -, -, -⟩ := init_state hpre hX ht (Role.noInitSite L) he
  have hev := pro_event hpre hX he hσ (fun f h => by cases h)
  obtain ⟨t, ins, o, -, hinv, -, -⟩ := V5.Frame.fired_site hC hX he hσ (.inl rfl)
  have hinv : Prologue.Inv L g p := hinv
  rcases hev.init rfl with ⟨j, hs, hk⟩ | ⟨hs, hk⟩
  · injection hk with h1 h2
    exact ⟨FBar.ofInit j, h1, h2, fun h => absurd h (FBar.ofInit_ne_dealloc j),
      fun _ => hinv.warp0 (.inr ⟨j, hs⟩)⟩
  · injection hk with h1 h2
    exact ⟨.dealloc, h1, h2, fun _ => hinv.warp12 (.inr hs), fun h => absurd rfl h⟩

/-- `ThreadFacts.init_site`: `ClusterFacts.init_site`. -/
theorem ThreadFacts_init_site :
    ∀ {g k pc : Nat} {m : Loc} {c : Nat}, g < L.threads →
      X.get (g, k) = some ⟨pc, .mbInit m c⟩ →
        ∃ b : FBar, m = b.loc L (ctaOf L g) ∧ c = b.count ∧
          (b = .dealloc → warpOf L g = 12) ∧ (b ≠ .dealloc → warpOf L g = 0) :=
  fun hg he => ClusterFacts_init_site hpre hX ht hg he

/-- **A thread has at most two cluster-barrier operations.** -/
theorem ThreadFacts_cluster_ops :
    ∀ {g : Nat}, g < L.threads →
      ((X.tr g).filter (fun e => Prologue.isCluster e.kind)).length ≤ 2 := by
  intro g hg
  rw [← List.countP_eq_length_filter]
  refine countP_le_two _ _ (clFirst X g) fun i hi hc => ?_
  have he : X.get (g, i) = some (X.tr g)[i] := List.getElem?_eq_getElem hi
  obtain ⟨op, hop⟩ : ∃ op, ((X.tr g)[i]).kind = .cluster op := by
    revert hc
    cases ((X.tr g)[i]).kind <;> simp [Prologue.isCluster]
  exact ClusterFacts_cl_only hpre hX ht hg (get_kind he hop)

/-! ### The initialization fields of the ring and Tensor Core facts -/

omit hpre hX ht in
theorem FBar.ring_ne_dealloc : ∀ b : FBar, b.ring = true → b ≠ .dealloc := by
  intro b hb
  cases b <;> simp_all [FBar.ring]

/-- **An initialization of a ring barrier is an elected lane's, its thread's only one of the
barrier.** -/
theorem RingFacts_init :
    ∀ {g k pc c n : Nat} {b : FBar}, g < L.threads →
      X.get (g, k) = some ⟨pc, .mbInit (b.loc L c) n⟩ → b.ring →
        LeadAt L X g k ∧
          ∀ k' pc' n', X.get (g, k') = some ⟨pc', .mbInit (b.loc L c) n'⟩ → k' = k :=
  fun hg he _ => init_lead hpre hX ht (Role.noInitSite L) hg he

/-- **A thread of warp 0 that reaches its arrival initialized every ring barrier**, unless an
election returned another lane. -/
theorem RingFacts_init_done :
    ∀ {g : Nat}, g < L.threads → warpOf L g = 0 → clFirst X g < (X.tr g).length →
      (∀ b : FBar, b.ring → ∃ k < clFirst X g, ∃ pc n,
        X.get (g, k) = some ⟨pc, .mbInit (b.loc L (ctaOf L g)) n⟩) ∨
      ∃ k < clFirst X g, ∃ pc inst l, X.Elect (g, k) pc 4294967295 inst l ∧ l ≠ laneOf L g := by
  intro g hg hw hcl
  rcases init_done hpre hX ht hg hcl with h | h
  · exact .inl fun b hb => h b (by simp [FBar.initWarp, FBar.ring_ne_dealloc b hb, hw])
  · exact .inr h

/-- **A thread of warp 0 that reaches its arrival initialized every barrier but the handshake
barrier**, unless an election returned another lane. -/
theorem TcFacts_init_done :
    ∀ {g : Nat}, g < L.threads → warpOf L g = 0 → clFirst X g < (X.tr g).length →
      (∀ b : FBar, b ≠ .dealloc → ∃ k < clFirst X g, ∃ pc n,
        X.get (g, k) = some ⟨pc, .mbInit (b.loc L (ctaOf L g)) n⟩) ∨
      ∃ k < clFirst X g, ∃ pc inst l, X.Elect (g, k) pc 4294967295 inst l ∧ l ≠ laneOf L g := by
  intro g hg hw hcl
  rcases init_done hpre hX ht hg hcl with h | h
  · exact .inl fun b hb => h b (by simp [FBar.initWarp, hb, hw])
  · exact .inr h

end
end PTX.Kernels.FlashAttn4Fwd.Proof

-- ===== from FactsLoader =====
/-! # The loader's thread facts: where its events come from

An event of a thread of warp 14 that is not of the prologue's kinds fires from a loader state,
with the loader's run invariant (`Loader.Counts`) over the thread's earlier events
(`Loader.origin`). The event has its site's shape (`Loader.site_event`): only the poll sites
fire polls (`poll_site`), only the arrival sites arrivals (`arrive_site`), each with the barrier,
parity, bytes and count of the shape.

Every tensor copy of the kernel is the loader's: no other role has a site at a tensor-load
instruction (`kernel_tensor_pcs`), so a copy fires from a loader state at a copy site, of the
copy `CopyIs` of that site's use and item (`copy_origin`, from the shape and the copy counts,
`copy_fact`). Every election of the thread returned its lane (`Counts.elect` at the
copy site and the warp's election dichotomy, `Static.elect_dichotomy_take`), so the copies
before it on its barrier number `CopyId.before`. -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof
open PTX PTX.Proof PTX.Flow PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section
set_option maxRecDepth 100000

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}

namespace Loader

/-! ### The positions of the polls, arrivals and copies -/

/-- The loader's ten tensor loads (the code's other `tensorCopy` sites are the store warp's
tensor stores). -/
abbrev tensorPcs : List Nat := [Ref.Sites.tensorCopy_0, Ref.Sites.tensorCopy_1,
  Ref.Sites.tensorCopy_2,
  Ref.Sites.tensorCopy_3, Ref.Sites.tensorCopy_4, Ref.Sites.tensorCopy_5, Ref.Sites.tensorCopy_6,
    Ref.Sites.tensorCopy_7,
  Ref.Sites.tensorCopy_8, Ref.Sites.tensorCopy_9]

theorem kernel_tensor_pcs : OpPcsFast kernel.code tensorOp tensorPcs = true := by
  decide +kernel

/-- A tensor copy fires at a tensor-load instruction. -/
theorem tensorOp_of {A : List Assumption} {g : Nat} {t : TState} {op : Op} {pc : Nat}
    {e : Event} {o : Option TState} {a : Nat} {sp : TensorCopy.Spec}
    (hf : Fires pc (eventTmpl A L g t op) e o) (hk : e.kind = .tensorIssue a sp) :
    tensorOp op = true := by
  by_contra hne
  exact fires_notTensor (eventTmpl_notTensor (by simpa using hne)) hf a sp hk

/-! ### The sites of the loader's events -/

theorem site_copy (s : Site) (h : s.pc ∈ tensorPcs) : ∃ u j, s = .copy u j := by
  cases s
  case copy u j => exact ⟨u, j, rfl⟩
  all_goals (exfalso; revert h; site_decide)

theorem site_ret (s : Site) (h : s.pc ∈ [Ref.Sites.exit_0]) : s = .exit := by
  cases s
  case exit => rfl
  all_goals (exfalso; revert h; site_decide)

/-- No site of another role, nor of the prologue, is a tensor load. -/
theorem prologue_not_tensor (s : Prologue.Site) : s.pc ∉ tensorPcs := by
  cases s <;> site_decide

theorem idle_not_tensor (s : Idle.Site) : s.pc ∉ tensorPcs := by
  cases s <;> site_decide

theorem store_not_tensor (s : Store.Site) : s.pc ∉ tensorPcs := by
  cases s <;> site_decide

theorem corr_not_tensor (s : Correction.Site) : s.pc ∉ tensorPcs := by
  cases s <;> site_decide

theorem softmax_not_tensor (s : Softmax.Site) : s.pc ∉ tensorPcs := by
  cases s <;> site_decide

theorem mma_not_tensor (s : Mma.Site) : s.pc ∉ tensorPcs := by
  cases s <;> site_decide

/-! ### The copy of a copy site -/

/-- At a copy site, the event is the copy of the site's use, of the state's item and trip. -/
theorem copy_fact_at (hpre : Pre P L mem0) {g : Nat} (hg : g < L.threads) {d : D} {u : UseK}
    {j : Fin 2} {pre : List Event} {e : Event} {t : TState} {ins : Instr} {o : Option TState}
    (hs : d.site = .copy u j) (hJ : Counts L g d pre) (hi : Inv L g d)
    (h : AtD L g d t) (hc : kernel.code[d.site.pc]? = some ins)
    (hf : Fires d.site.pc (eventTmpl asms L g t ins.op) e o) :
    CopyFactOf L g pre e ⟨u, j, d.i, d.t⟩ :=
  copy_fact hpre hJ.toLedger hi (site_event hpre hg h hi hc hf) hs

/-! ### The loader's polls -/

/-- The barrier a poll site polls, from the use `B` of the ring registers and the Q parity
count `Q`: the KV slot of the site's use, or the Q stage. -/
@[expose] def waitBar (s : Site) (B : Nat) : FBar :=
  match s with
  | .wait .q0 => .qEmpty 0
  | .wait .q1 | .drainQ => .qEmpty 1
  | .wait .v0 | .wait .v => .kvEmpty ⟨(B + 1) % 6, Nat.mod_lt _ (by decide)⟩
  | .drain k => .kvEmpty ⟨(B + k.val) % 6, Nat.mod_lt _ (by decide)⟩
  | _ => .kvEmpty ⟨B % 6, Nat.mod_lt _ (by decide)⟩

/-- The parity a poll site polls with. -/
@[expose] def waitPar (s : Site) (B Q : Nat) : Nat :=
  match s with
  | .wait .q0 | .wait .q1 | .drainQ => Q % 2
  | .wait .v0 | .wait .v => ((B + 1) / 6 + 1) % 2
  | .drain k => ((B + k.val) / 6 + 1) % 2
  | _ => (B / 6 + 1) % 2

/-- The drain's polls are of cluster-scope sites. -/
theorem drain_cluster (k : Fin 6) : (Site.drain k).pc ∈ Assumptions.clusterMbarSites := by
  revert k; decide

/-- **A loader poll** is of an empty barrier of its CTA, with the parity of the thread's earlier
successful polls of it plus the barrier's poll offset; barrier and parity are those of the site
and the state's ring use (`waitBar`, `waitPar`). -/
theorem wait_fact (hpre : Pre P L mem0) {g : Nat} (hg : g < L.threads) {d : D} {pre : List Event}
    {e : Event} {t : TState} {ins : Instr} {o : Option TState} (hJ : Counts L g d pre)
    (hi : Inv L g d) (h : AtD L g d t) (hc : kernel.code[d.site.pc]? = some ins)
    (hf : Fires d.site.pc (eventTmpl asms L g t ins.op) e o) {m : Loc} {p : Nat}
    {ok acq : Bool} {sc : MbarScope} (hk : e.kind = .wait m p ok acq sc) :
    ∃ b : FBar, b.isEmpty ∧ m = b.loc L (ctaOf L g) ∧
      p % 2 = (okPolls m pre + b.pollOffset) % 2 ∧ e.pc ∈ Assumptions.clusterMbarSites ∧
      b = waitBar d.site (kvB L g d) ∧ p % 2 = waitPar d.site (kvB L g d) (qB L g d) := by
  have hev := site_event hpre hg h hi hc hf
  have hpc := fires_pc hf
  have hR := hJ.ring
  have hkp := hJ.kvPoll
  have hqp' := hJ.qPoll
  obtain ⟨epc, ek⟩ := e
  simp only at hk hpc
  subst hk hpc
  obtain ⟨site, i, tt, s, ph, qp⟩ := d
  have hs6 : s < 6 := hi.s
  have hsn := snext_lt hs6
  have hA := sAfter_lt hs6
  cases site <;> (try cases ‹UseK›) <;>
    simp only [Ev, PollIs, ArriveIs, reduceCtorEq, exists_false, false_and] at hev
  all_goals obtain ⟨ok', acq', sc', hk'⟩ := hev
  all_goals simp only [Kind.wait.injEq] at hk'
  all_goals obtain ⟨rfl, rfl, -⟩ := hk'
  all_goals simp only [kvB, qB] at hR
  all_goals have hN := ring_after hR.1 hR.2.1
  all_goals first
    | refine ⟨.kvEmpty ⟨s, hs6⟩, rfl, rfl, ?_, ?_, ?_, ?_⟩
    | refine ⟨.kvEmpty ⟨snext s, hsn⟩, rfl, rfl, ?_, ?_, ?_, ?_⟩
    | refine ⟨.qEmpty 0, rfl, rfl, ?_, ?_, ?_, ?_⟩
    | refine ⟨.qEmpty 1, rfl, rfl, ?_, ?_, ?_, ?_⟩
    | refine ⟨.kvEmpty ⟨sAfter _ s, hA _⟩, rfl, rfl, ?_, ?_, ?_, ?_⟩
  all_goals first
    | (dsimp only; decide)
    | exact drain_cluster _
    | (have hN1 := hN 1; have hN2 := hN 2; have hN3 := hN 3; have hN4 := hN 4; have hN5 := hN 5
       have hNx := ring_next hR.1 hR.2.1
       try have hNk := hN (Fin.val ‹Fin 6›)
       try first
         | erw [hkp ⟨s, hs6⟩]
         | erw [hkp ⟨snext s, hsn⟩]
         | erw [hqp' 0]
         | erw [hqp' 1]
         | erw [hkp ⟨sAfter _ s, hA _⟩]
       all_goals simp only [waitBar, waitPar, kvPolled, qPolled, slotCount, FBar.pollOffset, kvB,
         qB, FBar.kvEmpty.injEq, Fin.ext_iff, Fin.isValue] at hN1 ⊢
       all_goals (try split_ifs at hN1 ⊢)
       all_goals omega)

/-! ### The loader's arrivals -/

/-- Only the arrival sites fire arrivals. -/
theorem arrive_site {g : Nat} {d : D} {e : Event} (hev : Ev L g d e) {m : Loc} {tx c : Nat}
    {rel : Bool} {sc : MbarScope} (hk : e.kind = .arrive m tx c rel sc) :
    (∃ u, d.site = .arrive u) ∨ d.site = .arriveTail := by
  obtain ⟨epc, ek⟩ := e
  simp only at hk
  subst hk
  obtain ⟨site, i, tt, s, ph, qp⟩ := d
  cases site <;> (try cases ‹UseK›) <;>
    simp only [Ev, PollIs, ArriveIs, reduceCtorEq, exists_false, false_and] at hev
  all_goals first | exact .inl ⟨_, rfl⟩ | exact .inr rfl

/-- **A loader arrival** is the leader CTA's, on a full barrier of its CTA, of one unit
expecting the use's bytes, after the last election returned the lane; along a trace whose
elections all returned the lane, it follows more polls of the partner empty barrier than its
earlier arrivals on the full barrier. -/
theorem arrive_fact (hpre : Pre P L mem0) {g : Nat} (hg : g < L.threads) {d : D}
    {pre : List Event} {e : Event} {t : TState} {ins : Instr} {o : Option TState}
    (hJ : Counts L g d pre) (hi : Inv L g d) (h : AtD L g d t)
    (hc : kernel.code[d.site.pc]? = some ins)
    (hf : Fires d.site.pc (eventTmpl asms L g t ins.op) e o) {m : Loc} {tx cnt : Nat}
    {rel : Bool} {sc : MbarScope} (hk : e.kind = .arrive m tx cnt rel sc) :
    ∃ b : FBar, b.isFull ∧ m = b.loc L (ctaOf L g) ∧ tx = b.useBytes ∧ cnt = 1 ∧
      ctaOf L g % 2 = 0 ∧ ¬ ElectNonLead L g pre ∧
      (ElectLead L g pre → arrivals m pre + 1 ≤ okPolls (b.partner.loc L (ctaOf L g)) pre) := by
  have hev := site_event hpre hg h hi hc hf
  have hw := arrive_site hev hk
  have hel : ¬ ElectNonLead L g pre := hJ.elect (by
    rcases hw with ⟨u, hu⟩ | hu
    · exact .inl ⟨u, hu⟩
    · exact .inr (.inr hu))
  have hr0 : Work.rank L g = 0 := hi.lead (by rcases hw with ⟨u, hu⟩ | hu <;> rw [hu] <;> rfl)
  have hA : ∀ m', arrivesOn m' e = decide (m = m') := fun _ =>
    arrivesOn_arrive (show e = ⟨e.pc, .arrive m tx cnt rel sc⟩ by rw [← hk])
  have hne : ∀ mask inst ld, e.kind ≠ .elect mask inst ld := by intro _ _ _ h; rw [hk] at h; cases h
  -- the state after the arrival, and its counts
  obtain ⟨d', hn, hkv, hq⟩ : ∃ d', next L g d e = some (some d') ∧
      kvArrived L g d' ≤ kvPolled L g d ∧ ∀ st, qArrived L g d' st ≤ qPolled L g d st := by
    obtain ⟨site, i, tt, s, ph, qp⟩ := d
    simp only at hw
    rcases hw with ⟨u, rfl⟩ | rfl
    · refine ⟨⟨.elC u 0, i, tt, s, ph, qp⟩, by simp only [next, hk], ?_, fun st => ?_⟩ <;>
        cases u <;> simp [kvArrived, kvPolled, qArrived, qPolled]
    · exact ⟨⟨.exit, i, tt, s, ph, qp⟩, by simp only [next, hk], by simp [kvArrived, kvPolled],
        fun st => by simp [qArrived, qPolled]⟩
  have hJ' := counts_ev hpre hJ hi hev hc hf hn
  -- the arrival's count
  have hcnt : cnt = 1 := by
    obtain ⟨epc, ek⟩ := e
    obtain ⟨site, i, tt, s, ph, qp⟩ := d
    simp only at hw hk
    subst hk
    rcases hw with ⟨u, rfl⟩ | rfl <;> (try cases u) <;> simp only [Ev, ArriveIs] at hev <;>
      obtain ⟨rel', sc', hk'⟩ := hev <;> simp only [Kind.arrive.injEq] at hk' <;> exact hk'.2.2.1
  have hlead : ElectLead L g pre → ElectLead L g (pre ++ [e]) :=
    fun hl => (electLead_snoc_of_ne hne).mpr hl
  rcases hJ'.arrTx e (List.mem_append_right _ (List.mem_singleton_self e)) m tx cnt rel sc hk
    with ⟨rfl, s, rfl⟩ | ⟨rfl, st, rfl⟩
  · refine ⟨.kvFull s, rfl, rfl, (FBar.useBytes_kv s).symm, hcnt, hr0, hel, fun hl => ?_⟩
    have h1 := hJ.kvArr hl s
    have h2 := hJ'.kvArr (hlead hl) s
    have h3 := hJ.kvPoll s
    rw [arrivals_snoc, hA, decide_eq_true rfl] at h2
    simp only [FBar.partner]
    rw [h1, h3]
    have := hkv
    simp only [hr0, ↓reduceIte, slotCount] at h1 h2 ⊢
    omega
  · refine ⟨.qFull st, rfl, rfl, (FBar.useBytes_q st).symm, hcnt, hr0, hel, fun hl => ?_⟩
    have h1 := hJ.qArr hl st
    have h2 := hJ'.qArr (hlead hl) st
    have h3 := hJ.qPoll st
    rw [arrivals_snoc, hA, decide_eq_true rfl] at h2
    simp only [FBar.partner]
    rw [h1, h3]
    have := hq st
    simp only [hr0, ↓reduceIte] at h1 h2 ⊢
    omega

/-! ### The origin of the loader's events -/

variable (hpre : Pre P L mem0) (hX : Consistent L kernel asms mem0 X)
  (ht : V5.Frame.Tracked (Proof.code L) X)
include hpre hX ht

/-- **An event of the loader's warp** that is not of the prologue's kinds fires from a loader
state, with the loader's counts over the thread's earlier events. -/
theorem origin {g k : Nat} {e : Event} (he : X.get (g, k) = some e)
    (hub : ∀ pc f, e ≠ ⟨pc, .ub f⟩) (hnp : ¬ Prologue.ProKind e.kind) (hw : warpOf L g = 14) :
    ∃ d t ins o, V5.Frame.stateAt (Proof.code L) X g k = some (some (.inr (.loader d))) ∧
      Counts L g d ((X.tr g).take k) ∧ AtD L g d t ∧ Inv L g d ∧
      kernel.code[d.site.pc]? = some ins ∧ Fires d.site.pc (eventTmpl asms L g t ins.op) e o := by
  obtain ⟨d, t, ins, o, hσ, hJ, hat, hi, hc, hf⟩ :=
    event_origin hpre hX ht (fun g hg => roleJ_run hpre hg) he hub
  have hg := V5.Frame.lt_of_get hX he
  rcases d with p | r
  · exact absurd (pro_event hpre hX he hσ fun f hf' => hub e.pc f (by rw [← hf'])).proKind hnp
  · have hw' := role_warp_run hpre hg
      (V5.Frame.trace (C := Proof.code L) (fun _ hg => sound hpre hg) hX hg) k r hσ
    cases r with
    | loader l =>
      exact ⟨l, t, ins, o, hσ, hJ, hat, hi,
        hc, hf⟩
    | _ => simp only [Role.kind, RoleKind.Warp] at hw'; omega

/-- **Every tensor copy is the loader's**: it fires from a loader state at a copy site, of the
copy of the site's use, and the copies before it on its barrier number `CopyId.before`. -/
theorem copy_origin {g k pc a : Nat} {sp : TensorCopy.Spec}
    (he : X.get (g, k) = some ⟨pc, .tensorIssue a sp⟩) :
    ∃ d : D, warpOf L g = 14 ∧
      V5.Frame.stateAt (Proof.code L) X g k = some (some (.inr (.loader d))) ∧
      Counts L g d ((X.tr g).take k) ∧ Inv L g d ∧ LeadAt L X g k ∧ ∃ u j, d.site = .copy u j ∧
        CopyIs L g ⟨u, j, d.i, d.t⟩ a sp ∧
        ((X.tr g).take k).countP (issuesTo sp.mbar) = CopyId.before L ⟨u, j, d.i, d.t⟩ := by
  obtain ⟨d, t, ins, o, hσ, hJ, hat, hi, hc, hf⟩ :=
    event_origin hpre hX ht (fun g hg => roleJ_run hpre hg) he nofun
  have hg := V5.Frame.lt_of_get hX he
  have hpc := OpPcsFast.mem kernel_tensor_pcs hc (tensorOp_of hf rfl)
  rcases d with p | r
  · exact absurd hpc (prologue_not_tensor p.site)
  cases r with
  | idle s => exact absurd hpc (idle_not_tensor s.site)
  | store s => exact absurd hpc (store_not_tensor s.site)
  | softmax s => exact absurd hpc (softmax_not_tensor s.site)
  | corr c => exact absurd hpc (corr_not_tensor c.site)
  | mma m => exact absurd hpc (mma_not_tensor m.site)
  | loader l =>
    have hw' := role_warp_run hpre hg
      (V5.Frame.trace (C := Proof.code L) (fun _ hg => sound hpre hg) hX hg) k (.loader l) hσ
    obtain ⟨u, j, hs⟩ := site_copy l.site hpc
    have hcf := copy_fact_at hpre hg hs hJ hi
      hat hc hf a sp rfl
    have hn := hJ.elect (.inr (.inl ⟨u, j, hs⟩))
    have hl : ElectLead L g ((X.tr g).take k) :=
      (Static.elect_dichotomy_take hX g k).resolve_right hn
    exact ⟨l, hw', hσ, hJ, hi, Static.leadAt_of_not_nonLead hX hn, u, j, hs, hcf.1, hcf.2 hl⟩

omit hpre hX ht in
/-- A full-mask election that returned the lane before event `k`: not every election before it
returned another lane. -/
theorem not_nonLead_of_leadAt {g k : Nat} (h : LeadAt L X g k) :
    ¬ ElectNonLead L g ((X.tr g).take k) := by
  obtain ⟨j, hj, pc, inst, hE⟩ := h
  have hE' : (X.tr g)[j]? = some ⟨pc, .elect 4294967295 inst (laneOf L g)⟩ := hE
  have hmem : (⟨pc, .elect 4294967295 inst (laneOf L g)⟩ : Event) ∈ (X.tr g).take k :=
    List.mem_of_getElem? (by rw [List.getElem?_take_of_lt hj]; exact hE')
  exact fun hn => hn _ hmem _ _ _ rfl rfl

/-- **The loader's exit**: at its exit state, with the exit the thread's last event. -/
theorem exit_state {g k pc : Nat} (he : X.get (g, k) = some ⟨pc, .exit⟩) (hw : warpOf L g = 14) :
    ∃ d : D, d.site = .exit ∧ Counts L g d ((X.tr g).take k) ∧
      X.tr g = (X.tr g).take k ++ [⟨pc, .exit⟩] := by
  obtain ⟨d, t, ins, o, -, hJ, -, -, hc, hf⟩ :=
    origin hpre hX ht he nofun (by simp [Prologue.ProKind]) hw
  have hret : retOp ins.op = true := retOp_of_fires hf rfl
  have hs := site_ret d.site (OpPcsFast.mem kernel_ret_pcs hc hret)
  have hg := V5.Frame.lt_of_get hX he
  have hlen := Execution.exit_last hX hg he
  refine ⟨d, hs, hJ, ?_⟩
  conv_lhs => rw [← List.take_of_length_le (show (X.tr g).length ≤ k + 1 by omega)]
  rw [List.take_add_one]
  have he' : (X.tr g)[k]? = some ⟨pc, .exit⟩ := he
  rw [he']
  rfl

end Loader

variable (hpre : Pre P L mem0) (hX : Consistent L kernel asms mem0 X)
  (ht : V5.Frame.Tracked (code L) X)
include hpre hX ht

/-- **`RingFacts.poll`, the loader's part**: a poll of a ring barrier by a thread of warp 14 is
of an empty barrier of its CTA, with the parity of its earlier successful polls plus the poll
offset, acquiring at cluster scope. -/
theorem RingFacts_poll_loader : ∀ {g k pc p c : Nat} {b : FBar} {ok acq : Bool}
    {sc : MbarScope}, g < L.threads → warpOf L g = 14 →
    X.get (g, k) = some ⟨pc, .wait (b.loc L c) p ok acq sc⟩ → b.ring →
      c = ctaOf L g ∧ (b.isFull → warpOf L g = 12 ∧ ctaOf L g % 2 = 0) ∧
      (b.isEmpty → warpOf L g = 14) ∧
      p % 2 = (okPolls (b.loc L c) ((X.tr g).take k) + b.pollOffset) % 2 ∧
      (ok = true → acq = true ∧ sc = .cluster) := by
  intro g k pc p c b ok acq sc _ hw he _
  obtain ⟨d, t, ins, o, -, hJ, h, hi, hc, hf⟩ :=
    Loader.origin hpre hX ht he nofun (by simp [Prologue.ProKind]) hw
  obtain ⟨b', hemp, hm, hp, hpc, -⟩ :=
    Loader.wait_fact hpre (V5.Frame.lt_of_get hX he) hJ hi h hc hf rfl
  obtain ⟨rfl, rfl⟩ := FBar.loc_inj hm
  obtain ⟨hacq, hsc⟩ := Static.wait_attr hX he
  refine ⟨rfl, fun hfull => ?_, fun _ => hw, hp, fun _ => ⟨hacq, hsc hpc⟩⟩
  cases b <;> simp [FBar.isEmpty, FBar.isFull] at hemp hfull

/-- **`RingFacts.arrive`, the loader's part**: an arrival of a thread of warp 14 on a ring
barrier is the leader CTA's elected lane's, on a full barrier of its CTA, of one unit expecting
the use's bytes, after more polls of the partner empty barrier than earlier arrivals. -/
theorem RingFacts_arrive_loader : ∀ {g k pc tx cnt c : Nat} {b : FBar} {rel : Bool}
    {sc : MbarScope}, g < L.threads → warpOf L g = 14 →
    X.get (g, k) = some ⟨pc, .arrive (b.loc L c) tx cnt rel sc⟩ → b.ring →
      b.isFull ∧ c = ctaOf L g ∧ ctaOf L g % 2 = 0 ∧ warpOf L g = 14 ∧ LeadAt L X g k ∧
      tx = b.useBytes ∧ cnt = 1 ∧
      arrivals (b.loc L c) ((X.tr g).take k) + 1 ≤
        okPolls (b.partner.loc L c) ((X.tr g).take k) := by
  intro g k pc tx cnt c b rel sc hg hw he _
  obtain ⟨d, t, ins, o, -, hJ, h, hi, hc, hf⟩ :=
    Loader.origin hpre hX ht he nofun (by simp [Prologue.ProKind]) hw
  obtain ⟨b', hfull, hm, htx, hcnt, hcta, hel, hle⟩ :=
    Loader.arrive_fact hpre hg hJ hi h hc hf rfl
  obtain ⟨rfl, rfl⟩ := FBar.loc_inj hm
  exact ⟨hfull, rfl, hcta, hw, Static.leadAt_of_not_nonLead hX hel, htx, hcnt,
    hle ((Static.elect_dichotomy_take hX g k).resolve_right hel)⟩

/-- **`RingFacts.drain`**: at its exit an elected loader lane has polled every ring empty
barrier but Q stage 0's once more than its uses of the partner full barrier. -/
theorem RingFacts_drain : ∀ {g k pc : Nat} {b : FBar}, g < L.threads →
    X.get (g, k) = some ⟨pc, .exit⟩ → warpOf L g = 14 → LeadAt L X g k → b.isFull →
    b ≠ .qFull 0 →
      (X.tr g).countP (issuesTo (b.loc L (pairBase L g))) + b.copies =
        b.copies * okPolls (b.partner.loc L (ctaOf L g)) (X.tr g) := by
  intro g k pc b _ he hw hlead hb hb0
  obtain ⟨d, hs, hJ, htr⟩ := Loader.exit_state hpre hX ht he hw
  have hl := (Static.elect_dichotomy_take hX g k).resolve_right
    (Loader.not_nonLead_of_leadAt hlead)
  rw [htr, List.countP_append, okPolls_snoc]
  simp only [issuesTo, okPoll, List.countP_singleton]
  obtain ⟨site, i, tt, s, ph, qp⟩ := d
  simp only at hs
  subst hs
  cases b <;> simp only [FBar.isFull, Bool.false_eq_true] at hb
  case qFull st =>
    have hst : st = 1 := by
      rcases Store.fin2_cases st with rfl | rfl
      · exact absurd rfl hb0
      · rfl
    subst hst
    have h1 := hJ.qIss hl 1
    have h2 := hJ.qPoll 1
    simp only [Loader.qIssued, Loader.qPolled] at h1 h2
    simp only [pairBase, FBar.partner, FBar.copies, h1, h2]
    simp [sourceWaitSuccess]
    omega
  case kvFull s' =>
    have h1 := hJ.kvIss hl s'
    have h2 := hJ.kvPoll s'
    simp only [Loader.kvIssued, Loader.kvDone, Loader.kvPart, Loader.kvPolled,
      Loader.slotCount, reduceCtorEq, or_self, ↓reduceIte, ite_self, Nat.add_zero] at h1 h2
    simp only [pairBase, FBar.partner, FBar.copies, h1, h2]
    simp [sourceWaitSuccess]
    split_ifs <;> omega

/-- **`ExitFacts.loader_q`**: at its exit an elected loader lane has polled its CTA's
`qEmpty 1` once more than its `qEmpty 0`. -/
theorem ExitFacts_loader_q : ∀ {g k pc : Nat}, g < L.threads → warpOf L g = 14 →
    LeadAt L X g k → X.get (g, k) = some ⟨pc, .exit⟩ →
      okPolls (FBar.loc L (ctaOf L g) (.qEmpty 1)) (X.tr g) =
        okPolls (FBar.loc L (ctaOf L g) (.qEmpty 0)) (X.tr g) + 1 := by
  intro g k pc _ hw _ he
  obtain ⟨d, hs, hJ, htr⟩ := Loader.exit_state hpre hX ht he hw
  rw [htr, okPolls_snoc, okPolls_snoc, hJ.qPoll 1, hJ.qPoll 0]
  simp [okPoll, sourceWaitSuccess, Loader.qPolled, hs]

/-- **The loader's part of `Cross.SyncNamed`**: an arrival or a poll of a thread of warp 14
names a ring barrier of its CTA. -/
theorem Cross.SyncNamed_loader : ∀ {g k pc : Nat} {m : Loc} {kd : Kind}, g < L.threads →
    warpOf L g = 14 → X.get (g, k) = some ⟨pc, kd⟩ →
    ((∃ tx c rel sc, kd = .arrive m tx c rel sc) ∨
      (∃ p ok acq sc, kd = .wait m p ok acq sc)) →
    ∃ (b : FBar) (c : Nat), m = b.loc L c ∧ c / 2 = ctaOf L g / 2 ∧ ∀ i st, b ≠ .spare i st := by
  intro g k pc m kd hg hw he hk
  rcases hk with ⟨tx, c, rel, sc, rfl⟩ | ⟨p, ok, acq, sc, rfl⟩
  · obtain ⟨d, t, ins, o, -, hJ, h, hi, hc, hf⟩ :=
      Loader.origin hpre hX ht he nofun (by simp [Prologue.ProKind]) hw
    obtain ⟨b, hb, hm, -⟩ := Loader.arrive_fact hpre hg hJ hi h hc hf rfl
    refine ⟨b, _, hm, rfl, fun i st h => ?_⟩
    subst h
    simp [FBar.isFull] at hb
  · obtain ⟨d, t, ins, o, -, hJ, h, hi, hc, hf⟩ :=
      Loader.origin hpre hX ht he nofun (by simp [Prologue.ProKind]) hw
    obtain ⟨b, hb, hm, -⟩ := Loader.wait_fact hpre (V5.Frame.lt_of_get hX he) hJ hi h hc hf rfl
    refine ⟨b, _, hm, rfl, fun i st h => ?_⟩
    subst h
    simp [FBar.isEmpty] at hb

/-- **The loader's part of `Cross.PeerBar2High`**: a thread of warp 14 makes no use of the other
CTA: its arrivals name barriers of its own CTA, and it makes no commit. -/
theorem Cross.PeerBar2High_loader : ∀ {g k : Nat} {ev : Event}, g < L.threads →
    warpOf L g = 14 → X.get (g, k) = some ev → ¬ PeerEvent L g ev := by
  intro g k ev hg hw he hp
  rcases hp with ⟨m, tx, cnt, rel, sc, hk, hne, -⟩ | ⟨sp, hk⟩
  · obtain ⟨pc, kd⟩ := ev
    simp only at hk
    subst hk
    obtain ⟨d, t, ins, o, -, hJ, h, hi, hc, hf⟩ :=
      Loader.origin hpre hX ht he nofun (by simp [Prologue.ProKind]) hw
    obtain ⟨b, -, rfl, -⟩ := Loader.arrive_fact hpre hg hJ hi h hc hf rfl
    exact hne rfl
  · obtain ⟨pc, kd⟩ := ev
    simp only at hk
    subst hk
    obtain ⟨d, t, ins, o, -, -, -, -, hc, hf⟩ :=
      Loader.origin hpre hX ht he nofun (by simp [Prologue.ProKind]) hw
    have hop : commitOp ins.op = true := by
      by_contra hne
      exact fires_notCommit (eventTmpl_notCommit (commitOp_ne (by simpa using hne))) hf sp rfl
    exact (Loader.site_not d.site).1 (OpPcsFast.mem kernel_commit_pcs hc hop)


end
end PTX.Kernels.FlashAttn4Fwd.Proof

-- ===== from FactsLoaderRing =====
/-! # The loader's thread facts: its copies on the ring

A tensor copy is the loader's copy `j` of the use of a copy site (`Loader.copy_origin`). Its
barrier is the use's full barrier in the even CTA of the pair, a ring barrier
(`Loader.bar_isFull`), and the copies before it there number `copies` per earlier round plus
`j < copies` (`CopyId.before`). At the copy site the loader has polled the partner empty barrier
once per round up to the copy's (`Loader.copy_round`, from `Counts.kvPoll`/`qPoll`), and the
copy's round names the item the loader is at (`Loader.use_item`): the facts `RingFacts.issue`,
`RingFacts.issue_use` and `AsyncFacts.copy_started` follow. -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof
open PTX PTX.Proof PTX.Flow Work PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}

namespace Loader

theorem bar_isFull (L : Launch) (c : CopyId) : (c.bar L).isFull = true := by
  obtain ⟨u, j, i, t⟩ := c
  cases u <;> rfl

theorem bar_ring (L : Launch) (c : CopyId) : (c.bar L).ring = true := by
  obtain ⟨u, j, i, t⟩ := c
  cases u <;> rfl

/-- **At a copy site** the loader has polled the copy's partner empty barrier once more than
the copy's round, and the copy's index is below its barrier's copies per use. -/
theorem copy_round {g : Nat} {d : D} {u : UseK} {j : Fin 2} {pre : List Event}
    (hs : d.site = .copy u j) (hJ : Counts L g d pre) (hi : Inv L g d) :
    CopyId.round L ⟨u, j, d.i, d.t⟩ + 1 =
        okPolls ((CopyId.bar L ⟨u, j, d.i, d.t⟩).partner.loc L (ctaOf L g)) pre ∧
      j.val < (CopyId.bar L ⟨u, j, d.i, d.t⟩).copies := by
  obtain ⟨site, i, tt, s, ph, qp⟩ := d
  simp only at hs
  subst hs
  have hj := hi.one u j (.inr rfl)
  have hev := uB_even L i
  cases u <;> simp only [UseK.copies] at hj <;>
    simp only [CopyId.round, CopyId.bar, CopyId.use, FBar.partner, FBar.copies]
  all_goals first
    | (rw [hJ.kvPoll]; simp only [kvPolled]
       exact ⟨by unfold slotCount; omega, by split_ifs <;> omega⟩)
    | (rw [hJ.qPoll]; simp only [qPolled]; exact ⟨by simp, by omega⟩)

/-- The copies before a copy over its barrier's copies per use: its round. -/
theorem before_div {c : CopyId} (hj : c.j.val < (c.bar L).copies) :
    c.before L / (c.bar L).copies = c.round L ∧ c.before L % (c.bar L).copies = c.j.val := by
  have hpos : 0 < (c.bar L).copies := by omega
  unfold CopyId.before
  refine ⟨?_, ?_⟩
  · rw [Nat.mul_add_div hpos, Nat.div_eq_of_lt hj, Nat.add_zero]
  · rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hj]

/-- `kvBlocks` is the loader's tile count. -/
theorem kvBlocks_eq (hpre : Pre P L mem0) : kvBlocks P = n L := by
  unfold kvBlocks n sk
  rw [skOf_eq hpre]

/-- A use of an item, after its first `r < 2 n`, over the item's uses: the item. -/
theorem uB_div {i r : Nat} (hr : r < 2 * n L) : (uB L i + r) / (2 * n L) = i ∧
    (uB L i + r) % (2 * n L) = r := by
  have hpos : 0 < 2 * n L := by omega
  unfold uB
  rw [Nat.mul_comm (2 * n L) i, Nat.add_comm, Nat.add_mul_div_right _ _ hpos,
    Nat.div_eq_of_lt hr, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr]
  exact ⟨by omega, rfl⟩

/-- **The item and the block of a copy's round**: the state's item, and for a KV copy its
block. -/
theorem use_item (hpre : Pre P L mem0) {g : Nat} {d : D} {u : UseK} {j : Fin 2}
    (hs : d.site = .copy u j) (hi : Inv L g d) :
    useItem P (CopyId.bar L ⟨u, j, d.i, d.t⟩) (CopyId.round L ⟨u, j, d.i, d.t⟩) = d.i ∧
      (∀ s, CopyId.bar L ⟨u, j, d.i, d.t⟩ = .kvFull s →
        useBlock P (CopyId.bar L ⟨u, j, d.i, d.t⟩) (CopyId.round L ⟨u, j, d.i, d.t⟩) =
          CopyId.block L ⟨u, j, d.i, d.t⟩) := by
  have hn1 := (shape hpre).2.2.2.2.2.1
  obtain ⟨site, i, tt, s, ph, qp⟩ := d
  simp only at hs
  subst hs
  have hsix : ∀ U, 6 * (U / 6) + U % 6 = U := fun U => by omega
  cases u <;>
    simp only [CopyId.round, CopyId.bar, CopyId.use, CopyId.block, useItem, useBlock, hsix,
      reduceCtorEq, false_imp_iff, imp_true_iff, and_true, kvBlocks_eq hpre]
  · have := uB_div (L := L) (i := i) (r := 0) (by omega)
    simp only [Nat.add_zero] at this
    exact ⟨this.1, fun _ _ => by rw [this.2]; omega⟩
  · have := uB_div (L := L) (i := i) (r := 1) (by omega)
    exact ⟨this.1, fun _ _ => by rw [this.2]; omega⟩
  · have ht := hi.trip rfl
    have := uB_div (L := L) (i := i) (r := 2 + 2 * tt) (by simp at ht; omega)
    rw [← Nat.add_assoc] at this
    exact ⟨this.1, fun _ _ => by rw [this.2]; omega⟩
  · have ht := hi.trip rfl
    have := uB_div (L := L) (i := i) (r := 3 + 2 * tt) (by simp at ht; omega)
    rw [← Nat.add_assoc] at this
    exact ⟨this.1, fun _ _ => by rw [this.2]; omega⟩

end Loader

variable (hpre : Pre P L mem0) (hX : Consistent L kernel asms mem0 X)
  (ht : V5.Frame.Tracked (code L) X)
include hpre hX ht

/-- **`RingFacts.issue`**: a copy on a ring barrier is an elected loader lane's, on a full
barrier of the pair's even CTA, of the barrier's copy bytes, within the copies its polls of the
partner empty barrier allow. -/
theorem RingFacts_issue : ∀ {g k pc a c : Nat} {b : FBar} {sp : TensorCopy.Spec}, g < L.threads →
    X.get (g, k) = some ⟨pc, .tensorIssue a sp⟩ → sp.mbar = b.loc L c → b.ring →
      b.isFull ∧ c = pairBase L g ∧ warpOf L g = 14 ∧ LeadAt L X g k ∧
      TensorTransfer.bytes sp.descriptor = b.copyBytes ∧
      ((X.tr g).take k).countP (issuesTo (b.loc L c)) + 1 ≤
        b.copies * okPolls (b.partner.loc L (ctaOf L g)) ((X.tr g).take k) := by
  intro g k pc a c b sp _ he hm _
  obtain ⟨d, hw, -, hJ, hi, hlead, u, j, hs, hci, hcnt⟩ := Loader.copy_origin hpre hX ht he
  obtain ⟨hb, hc⟩ := FBar.loc_inj (hm.symm.trans hci.mbar)
  subst hb hc
  obtain ⟨hr, hj⟩ := Loader.copy_round hs hJ hi
  rw [← hm, hcnt, ← hr]
  refine ⟨Loader.bar_isFull L _, rfl, hw, hlead, hci.bytes, ?_⟩
  simp only [Loader.CopyId.before] at hj ⊢
  rw [Nat.mul_succ]
  omega

/-- **`RingFacts.issue_use`**: a copy is of the use of its loader's last poll of the partner
empty barrier. -/
theorem RingFacts_issue_use : ∀ {g k pc a c : Nat} {b : FBar} {sp : TensorCopy.Spec},
    g < L.threads → X.get (g, k) = some ⟨pc, .tensorIssue a sp⟩ → sp.mbar = b.loc L c → b.ring →
      ((X.tr g).take k).countP (issuesTo (b.loc L c)) / b.copies + 1 =
        okPolls (b.partner.loc L (ctaOf L g)) ((X.tr g).take k) := by
  intro g k pc a c b sp _ he hm _
  obtain ⟨d, -, -, hJ, hi, -, u, j, hs, hci, hcnt⟩ := Loader.copy_origin hpre hX ht he
  obtain ⟨hb, hc⟩ := FBar.loc_inj (hm.symm.trans hci.mbar)
  subst hb hc
  obtain ⟨hr, hj⟩ := Loader.copy_round hs hJ hi
  rw [← hm, hcnt, (Loader.before_div hj).1, hr]

/-- **`AsyncFacts.copy_started`**: a copy loads for an item its loader started. -/
theorem AsyncFacts_copy_started : ∀ {g k pc a c : Nat} {b : FBar} {sp : TensorCopy.Spec},
    g < L.threads → X.get (g, k) = some ⟨pc, .tensorIssue a sp⟩ → sp.mbar = b.loc L c →
      b.isFull →
      workOf L g (useItem P b (((X.tr g).take k).countP (issuesTo (b.loc L c)) / b.copies)) <
        totOf L := by
  intro g k pc a c b sp _ he hm _
  obtain ⟨d, -, -, hJ, hi, -, u, j, hs, hci, hcnt⟩ := Loader.copy_origin hpre hX ht he
  obtain ⟨hb, hc⟩ := FBar.loc_inj (hm.symm.trans hci.mbar)
  subst hb hc
  obtain ⟨-, hj⟩ := Loader.copy_round hs hJ hi
  rw [← hm, hcnt, (Loader.before_div hj).1, (Loader.use_item hpre hs hi).1, totOf_eq' hpre]
  exact (Work.lt_T_iff hpre).mp (hi.item (by rw [hs]; rfl))

end
end PTX.Kernels.FlashAttn4Fwd.Proof

-- ===== from FactsLoaderCopy =====
/-! # The loader's thread facts: what its copies are and where they complete

Every tensor copy is the loader's copy of a use (`Loader.copy_origin`), completing on the
use's ring full barrier (`AsyncFacts.copy_ring`), so on no other barrier of the table: no
handshake, P-ready, S-full, O-full, credit, staged or free barrier (`Loader.copy_mbar_ne`).

A copy on a ring full barrier is `copySpec` of its earlier copies there (`RingCopies.copy`):
its map is the launch's map of its use's kind (`Pre.mapQ`, `mapK`, `mapV` at the parameter the
copy reads, `Loader.copy_desc`), its coordinates are those of its use's item and block
(`Loader.use_item`), its destination is box `j` of the barrier's region, it completes on the
even CTA's barrier, and it is a tile-mode `cta_group::2` copy through a `.shared::cluster`
barrier address (`CopyIs`).

A copy writes its box (64 FP16 columns per row, 128-byte swizzle) at its destination
(`TensorCopy.box_writeLoc`, `writeLoc_bounds`): box `j` of the barrier's region, `copyBytes`
long, inside the region (`RingFacts.write`). -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof
open PTX PTX.Proof PTX.Flow PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section
set_option maxRecDepth 100000

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}

namespace Loader

/-- The descriptor of a copy is the launch's map of its use's kind. -/
theorem copy_desc (hpre : Pre P L mem0) {c : CopyId} {a : Nat}
    {desc : TensorDescriptor.Descriptor 3} (hmap : ∃ decl, L.paramObjects c.map = some (decl, a))
    (hd : L.tensorMaps a = some ⟨3, desc⟩) : desc = copyMap P (c.bar L) := by
  obtain ⟨decl, hdecl⟩ := hmap
  have key : ∀ {pa : Nat} {dd : TensorDescriptor.Descriptor 3},
      L.tensorMaps pa = some ⟨3, dd⟩ → pa = a → desc = dd := by
    intro pa dd h1 h2
    subst h2
    rw [h1] at hd
    exact eq_of_heq (Sigma.mk.inj (Option.some.inj hd)).2.symm
  obtain ⟨u, j, i, t⟩ := c
  have hev := uB_even L i
  cases u <;> simp only [CopyId.map, CopyId.bar, CopyId.use, copyMap] at hdecl ⊢
  · rw [hpre.paramK] at hdecl
    split_ifs with hh
    · exact key hpre.mapK (Prod.mk.inj (Option.some.inj hdecl)).2
    · exfalso; omega
  · rw [hpre.paramQ] at hdecl
    exact key hpre.mapQ (Prod.mk.inj (Option.some.inj hdecl)).2
  · rw [hpre.paramQ] at hdecl
    exact key hpre.mapQ (Prod.mk.inj (Option.some.inj hdecl)).2
  · rw [hpre.paramV] at hdecl
    split_ifs with hh
    · exfalso; omega
    · exact key hpre.mapV (Prod.mk.inj (Option.some.inj hdecl)).2
  · rw [hpre.paramK] at hdecl
    split_ifs with hh
    · exact key hpre.mapK (Prod.mk.inj (Option.some.inj hdecl)).2
    · exfalso; omega
  · rw [hpre.paramV] at hdecl
    split_ifs with hh
    · exfalso; omega
    · exact key hpre.mapV (Prod.mk.inj (Option.some.inj hdecl)).2

/-- The box of a copy's map: 64 FP16 columns per row, `copyBytes / 128` rows, 128-byte swizzle. -/
theorem copyMap_box (c : CopyId) :
    TensorTile.count (copyMap P (c.bar L)).box 0 = 64 ∧
      TensorTile.rows (copyMap P (c.bar L)).box = (c.bar L).copyBytes / 128 ∧
      (copyMap P (c.bar L)).format = .f16 ∧ (copyMap P (c.bar L)).swizzle = .b128 := by
  obtain ⟨u, j, i, t⟩ := c
  have hev := uB_even L i
  cases u <;> simp only [CopyId.bar, CopyId.use, copyMap, FBar.copyBytes] <;>
    (try split_ifs) <;>
    simp [mapQ, mapK, mapV, encodeTiled, TensorTile.count, TensorTile.step, TensorTile.rows,
      TensorTile.rowsOf]

variable (hpre : Pre P L mem0) (hX : Consistent L kernel asms mem0 X)
  (ht : V5.Frame.Tracked (Proof.code L) X)
include hpre hX ht

/-- **A copy completes on no barrier but a ring full barrier.** -/
theorem copy_mbar_ne {i : EvId} {pc a : Nat} {sp : TensorCopy.Spec}
    (he : X.get i = some ⟨pc, .tensorIssue a sp⟩) {b : FBar} (hb : b.isFull = false) (c : Nat) :
    sp.mbar ≠ b.loc L c := by
  obtain ⟨g, k⟩ := i
  obtain ⟨d, -, -, -, -, -, u, j, -, hci, -⟩ := copy_origin hpre hX ht he
  intro h
  have hbb := (FBar.loc_inj (hci.mbar.symm.trans h)).1
  rw [← hbb, bar_isFull] at hb
  cases hb

end Loader

/-- Four coordinates as a list and as a vector. -/
theorem vec_getD {a b c d a' b' c' d' : Nat} (ha : a = a') (hb : b = b') (hc : c = c')
    (hd : d = d') (x : Fin 4) :
    (([a, b, c, d].getD x.val 0 : Nat) : Int) = ![(a' : Int), (b' : Int), (c' : Int), (d' : Int)] x
    := by
  subst ha hb hc hd
  fin_cases x <;> rfl

variable (hpre : Pre P L mem0) (hX : Consistent L kernel asms mem0 X)
  (ht : V5.Frame.Tracked (code L) X)
include hpre hX ht

/-- **`AsyncFacts.copy_ring`**: every tensor copy completes on a ring barrier. -/
theorem AsyncFacts_copy_ring : ∀ {i : EvId} {pc a : Nat} {sp : TensorCopy.Spec},
    X.get i = some ⟨pc, .tensorIssue a sp⟩ → ∃ (b : FBar) (c : Nat), b.ring ∧ sp.mbar = b.loc L c :=
    by
  rintro ⟨g, k⟩ pc a sp he
  obtain ⟨d, -, -, -, -, -, u, j, -, hci, -⟩ := Loader.copy_origin hpre hX ht he
  exact ⟨_, _, Loader.bar_ring L _, hci.mbar⟩

/-- **`TmemFacts.hs_tensor`**: no tensor copy completes on a handshake barrier. -/
theorem TmemFacts_hs_tensor : ∀ {i : EvId} {pc a cta : Nat} {sp : TensorCopy.Spec},
    X.get i = some ⟨pc, .tensorIssue a sp⟩ → sp.mbar ≠ FBar.loc L cta .dealloc :=
  fun he => Loader.copy_mbar_ne hpre hX ht he (b := .dealloc) rfl _

/-- **`PReadyFacts.p_tensor`**: no tensor copy completes on a P-ready object. -/
theorem PReadyFacts_p_tensor : ∀ {i : EvId} {pc a c st : Nat} {sp : TensorCopy.Spec}, st < 2 →
    X.get i = some ⟨pc, .tensorIssue a sp⟩ → sp.mbar ≠ pReadyBar L c st :=
  fun hst he => Loader.copy_mbar_ne hpre hX ht he (b := .pReady ⟨_, hst⟩) rfl _

/-- **`SFullFacts.s_tensor`**: no tensor copy completes on an S-full object. -/
theorem SFullFacts_s_tensor : ∀ {i : EvId} {pc a c st : Nat} {sp : TensorCopy.Spec}, st < 2 →
    X.get i = some ⟨pc, .tensorIssue a sp⟩ → sp.mbar ≠ sFullBar L c st :=
  fun hst he => Loader.copy_mbar_ne hpre hX ht he (b := .sFull ⟨_, hst⟩) rfl _

/-- **`OFullFacts.o_tensor`**: no tensor copy completes on an O-full object. -/
theorem OFullFacts_o_tensor : ∀ {i : EvId} {pc a c st : Nat} {sp : TensorCopy.Spec}, st < 2 →
    X.get i = some ⟨pc, .tensorIssue a sp⟩ → sp.mbar ≠ oFullBar L c st :=
  fun hst he => Loader.copy_mbar_ne hpre hX ht he (b := .oFull ⟨_, hst⟩) rfl _

/-- **`P2Facts.p2_tensor`**: no tensor copy completes on a second P-ready object. -/
theorem P2Facts_p2_tensor : ∀ {i : EvId} {pc a c st : Nat} {sp : TensorCopy.Spec}, st < 2 →
    X.get i = some ⟨pc, .tensorIssue a sp⟩ → sp.mbar ≠ pReady2Bar L c st :=
  fun hst he => Loader.copy_mbar_ne hpre hX ht he (b := .pReady2 ⟨_, hst⟩) rfl _

/-- **`StatsFacts.credit_tensor`**: no tensor copy completes on a credit barrier. -/
theorem StatsFacts_credit_tensor : ∀ {i : EvId} {pc a c st : Nat} {sp : TensorCopy.Spec},
    st < 2 → X.get i = some ⟨pc, .tensorIssue a sp⟩ → sp.mbar ≠ statsBar L c st :=
  fun hst he => Loader.copy_mbar_ne hpre hX ht he (b := .stats ⟨_, hst⟩) rfl _

/-- **`OutputFacts.stage_tensor`**: no tensor copy completes on a staged or free barrier. -/
theorem OutputFacts_stage_tensor : ∀ {i : EvId} {pc a c st : Nat} {sp : TensorCopy.Spec},
    st < 2 → X.get i = some ⟨pc, .tensorIssue a sp⟩ →
      sp.mbar ≠ stagedBar L c st ∧ sp.mbar ≠ freeBar L c st :=
  fun hst he => ⟨Loader.copy_mbar_ne hpre hX ht he (b := .oStaged ⟨_, hst⟩) rfl _,
    Loader.copy_mbar_ne hpre hX ht he (b := .oFree ⟨_, hst⟩) rfl _⟩

/-- **`RingCopies.copy`**: a copy on a ring full barrier is `copySpec` of its thread and its
earlier copies there. -/
theorem RingCopies_copy : ∀ {g k pc a c : Nat} {b : FBar} {sp : TensorCopy.Spec},
    g < L.threads → X.get (g, k) = some ⟨pc, .tensorIssue a sp⟩ → sp.mbar = b.loc L c →
      b.isFull → sp = copySpec P L g b (((X.tr g).take k).countP (issuesTo (b.loc L c))) := by
  intro g k pc a c b sp _ he hm _
  obtain ⟨d, -, -, hJ, hi, -, u, j, hs, hci, hcnt⟩ := Loader.copy_origin hpre hX ht he
  obtain ⟨hb, hc⟩ := FBar.loc_inj (hm.symm.trans hci.mbar)
  subst hb hc
  obtain ⟨-, hj⟩ := Loader.copy_round hs hJ hi
  obtain ⟨hdiv, hmod⟩ := Loader.before_div (c := ⟨u, j, d.i, d.t⟩) hj
  obtain ⟨hitem, hblock⟩ := Loader.use_item hpre hs hi
  rw [← hm, hcnt]
  obtain ⟨⟨outer, desc, origin, sb, rows⟩, mbar, ca, grp⟩ := sp
  obtain ⟨hmap, hout, horig, hdst, hmb, -, hdesc, hrows, hca, hgrp⟩ := hci
  simp only at hout hrows hca hgrp hdst hmb hdesc horig
  subst hout hrows hca hgrp hdst hmb
  have hD := Loader.copy_desc hpre hmap hdesc
  subst hD
  simp only [copySpec, hdiv, hmod, TensorCopy.Spec.mk.injEq, TensorBox.mk.injEq, heq_eq_eq,
    true_and, and_true]
  have hone := hi.one u j (.inr hs)
  obtain ⟨site, i, tt, s, ph, qp⟩ := d
  simp only at hs
  subst hs
  have hev := Loader.uB_even L i
  have hrk : Work.rank L g = ctaOf L g % 2 := rfl
  refine ⟨⟨funext fun x => ?_, ?_⟩, rfl⟩
  all_goals try rw [horig x]
  all_goals simp only [copyOrigin, hitem]
  all_goals cases u <;> simp only [Loader.UseK.copies] at hone
  · have hb := hblock _ rfl
    simp only [Loader.CopyId.bar, Loader.CopyId.use, Loader.CopyId.block] at hb ⊢
    rw [ite_eq_left_of_eq_true _ _ (eq_true (by omega))]
    refine vec_getD ?_ ?_ rfl rfl x <;> (try rw [hb]) <;> rfl
  · refine vec_getD rfl ?_ rfl rfl x
    simp [Loader.CopyId.stage, hrk]
  · refine vec_getD rfl ?_ rfl rfl x
    simp [Loader.CopyId.stage, hrk]; omega
  · have hb := hblock _ rfl
    simp only [Loader.CopyId.bar, Loader.CopyId.use, Loader.CopyId.block] at hb ⊢
    rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega))]
    refine vec_getD ?_ ?_ rfl rfl x <;> (try rw [hb]) <;> rfl
  · have hb := hblock _ rfl
    simp only [Loader.CopyId.bar, Loader.CopyId.use, Loader.CopyId.block] at hb ⊢
    rw [ite_eq_left_of_eq_true _ _ (eq_true (by omega))]
    refine vec_getD ?_ ?_ rfl rfl x <;> (try rw [hb]) <;> rfl
  · have hb := hblock _ rfl
    simp only [Loader.CopyId.bar, Loader.CopyId.use, Loader.CopyId.block] at hb ⊢
    rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega))]
    refine vec_getD ?_ ?_ rfl rfl x <;> (try rw [hb]) <;> rfl
  all_goals
    simp only [Loader.CopyId.dst, Loader.CopyId.bar, Loader.CopyId.use, Loader.CopyId.stage,
      FBar.regionOff, FBar.copyBytes, Loc.mk.injEq, true_and, reduceCtorEq, ↓reduceIte,
      Fin.isValue, Fin.val_zero, Fin.val_one]
    (try split_ifs) <;> omega

/-- **`RingFacts.write`**: a tensor write is a copy's on a ring full barrier of the pair's even
CTA, into that barrier's region of its own CTA. -/
theorem RingFacts_write : ∀ {g k x y z : Nat} {l : Loc},
    AsyncCovers X (g, k) (.write (.load x y z)) l →
      ∃ pc a sp, ∃ b : FBar, X.get (g, k) = some ⟨pc, .tensorIssue a sp⟩ ∧ b.isFull ∧
        sp.mbar = b.loc L (pairBase L g) ∧ InRegion L (ctaOf L g) b l := by
  rintro g k x y z l ⟨acc, w, ⟨-, sp, a, ⟨pc, he⟩, hloc, hsz⟩, hcov⟩
  obtain ⟨d, -, -, -, hi, -, u, j, hs, hci, -⟩ := Loader.copy_origin hpre hX ht he
  refine ⟨pc, a, sp, _, he, Loader.bar_isFull L _, hci.mbar, ?_⟩
  have hl := Acc.loc_of_one hcov hsz
  subst hl
  have hone := hi.one u j (.inr hs)
  obtain ⟨⟨outer, desc, origin, sb, rows⟩, mbar, ca, grp⟩ := sp
  obtain ⟨hmap, hout, -, hdst, -, -, hdesc, -, -, -⟩ := hci
  simp only at hout hdst hdesc
  subst hout hdst
  have hD := Loader.copy_desc hpre hmap hdesc
  subst hD
  obtain ⟨h0, hR, hfm, hsw⟩ := Loader.copyMap_box (P := P) (L := L) ⟨u, j, d.i, d.t⟩
  obtain ⟨hx, hy, hb⟩ := TensorCopy.writeLoc_bounds hloc
  simp only at hx hy hb
  rw [h0] at hx
  rw [hR] at hy
  rw [hfm] at hb
  rw [TensorCopy.box_writeLoc h0 hR hfm hsw (by omega) (by omega) hb] at hloc
  have hoff := TensorCopy.box_offset_lt
    (base := L.sharedBase + Loader.CopyId.dst L ⟨u, j, d.i, d.t⟩) (by omega) hy hb
  simp only [Option.some.injEq] at hloc
  rw [← hloc]
  have hev := Loader.uB_even L d.i
  refine ⟨rfl, rfl, ?_, ?_⟩ <;> simp only at hoff ⊢ <;>
    cases u <;> simp only [Loader.UseK.copies] at hone <;>
    simp only [Loader.CopyId.dst, Loader.CopyId.bar, Loader.CopyId.use, Loader.CopyId.stage,
      FBar.regionOff, FBar.regionSize, FBar.copyBytes, reduceCtorEq, ↓reduceIte] at hoff ⊢ <;>
    (try split_ifs at hoff ⊢) <;> omega

end
end PTX.Kernels.FlashAttn4Fwd.Proof

-- ===== from FactsAccessRoles =====
/-! # Which roles access memory and name barriers (`OlderFacts`, `AsyncFacts`, `SpareUnused`)

* **Accesses.** The kernel's loads and stores are at the sites of the softmax, correction and MMA
  roles only (`kernel_mem_pcs`; no prologue, loader, store or idle site is one), so every access
  is a thread's of warps 0-12 (`access_warp13`). The ranges of those roles' accesses are their
  packages' facts (`LowAccessLow`, `BaseFree`, `MmaBaseWrite`, `MmaBaseRead`); with them the
  region fields follow (`OlderFacts_access_low`, `OlderFacts_base_write`, `OlderFacts_base_read`).
* **Barriers.** The kernel has no bulk copy and no invalidation (`kernel_no_bulk`,
  `kernel_no_inval`), so an mbarrier is used by an arrival, a poll or a commit. A commit's
  targets are ring empty, S-full or O-full barriers of the issuer's pair (the fields
  `ExitFacts.commit_target` and `InitFacts.commit_cluster`, premises `CommitTargets` and
  `CommitCluster`); arrivals and polls name table barriers that are not spare, of the issuer's
  pair, by each role's sites (`SyncNamed`). So every use names a table barrier of the pair
  (`AsyncFacts_mbar_pair`) and none a spare one (`SpareUnused_holds`, the statement of
  `Safety.SpareUnused`). -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof.Cross
open PTX PTX.Proof PTX.Flow PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section
set_option maxRecDepth 100000

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}

/-! ### Accesses come from warps 0-12 -/

/-- The positions of the `ld.param` loads. They are local steps, so no site is among them. -/
abbrev paramLoadPcs : List Nat := [0, 5, 6, 7, 8, 9, 10, 193, 540, 1129, 1205, 1241, 2709, 3753]

/-- The positions of the loads and stores (allocations store the Tensor Memory address). -/
abbrev memPcs : List Nat :=
  Ref.Sites.load.toList ++ Ref.Sites.store.toList ++ Ref.Sites.tmemAlloc.toList ++ paramLoadPcs

/-- Every load and store of the kernel is listed. -/
theorem kernel_mem_pcs : OpPcsFast kernel.code (fun op => readOp op || writeOp op) memPcs =
    true := by
  decide +kernel

theorem Prologue.site_not_mem (s : Prologue.Site) : s.pc ∉ memPcs := by
  cases s <;> site_decide

theorem Loader.site_not_mem (s : Loader.Site) : s.pc ∉ memPcs := by
  cases s <;> site_decide

theorem Store.site_not_mem (s : Store.Site) : s.pc ∉ memPcs := by
  cases s <;> site_decide

theorem Idle.site_not_mem (s : Idle.Site) : s.pc ∉ memPcs := by
  cases s <;> site_decide

/-- **Every access is a thread's of warps 0-12.** -/
theorem access_warp13 (hpre : Pre P L mem0) (hX : Consistent L kernel asms mem0 X)
    (ht : V5.Frame.Tracked (code L) X) {g k : Nat} {a : Acc} {w : Bool}
    (h : X.Access (g, k) a w) : warpOf L g < 13 := by
  obtain ⟨e, he, hop⟩ : ∃ e, X.get (g, k) = some e ∧ ∀ {A L g t op pc o},
      Fires pc (eventTmpl A L g t op) e o → (readOp op || writeOp op) = true := by
    rcases access_rw hX h with ⟨bs, ⟨pc, he⟩, -⟩ | ⟨bs, ⟨pc, he⟩, -⟩
    · refine ⟨_, he, fun {A L g t op pc o} hf => ?_⟩
      obtain ⟨k', hm⟩ := fires_read_tmpl hf
      cases hq : readOp op
      · have hn := eventTmpl_notRead (A := A) (L := L) (g := g) (t := t) hq
        rw [hm] at hn
        exact hn.elim
      · rfl
    · exact ⟨_, he, fun hf => by rw [fires_write_op hf rfl]; simp⟩
  have hg := V5.Frame.lt_of_get hX he
  obtain ⟨d, t, ins, o, hσ, -, -, -, hc, hf⟩ :=
    event_origin hpre hX ht (J := fun _ _ _ => True) (fun g _ => trueJ_run L g) he
      (by rintro pc f rfl; rcases access_rw hX h with ⟨bs, ⟨_, he'⟩, -⟩ | ⟨bs, ⟨_, he'⟩, -⟩ <;>
        rw [he] at he' <;> cases he')
  have hpc := OpPcsFast.mem kernel_mem_pcs hc (hop hf)
  rcases d with p | r
  · exact absurd hpc (Prologue.site_not_mem p.site)
  have hk := role_of_state hpre hX hg hσ
  cases r with
  | idle s => exact absurd hpc (Idle.site_not_mem s.site)
  | loader l => exact absurd hpc (Loader.site_not_mem l.site)
  | store s => exact absurd hpc (Store.site_not_mem s.site)
  | _ => simp only [Role.kind, RoleKind.Warp] at hk; omega

/-- The accesses of warps 0-12 lie below the ring regions (per role: the softmax statistics
words, the correction warps' statistics loads and staging stores, warp 12's base word). -/
@[expose] def LowAccessLow (L : Launch) (X : Execution) : Prop :=
  ∀ {g k : Nat} {a : Acc} {w : Bool} {l : Loc}, warpOf L g < 13 → X.Access (g, k) a w →
    a.Covers l → l.addr < L.sharedBase + 68608

/-- **A thread's access lies below the ring regions.** -/
theorem _root_.PTX.Kernels.FlashAttn4Fwd.Proof.OlderFacts_access_low (hpre : Pre P L mem0)
    (hX : Consistent L kernel asms mem0 X) (ht : V5.Frame.Tracked (code L) X)
    (hlow : LowAccessLow L X) :
    ∀ {g k : Nat} {a : Acc} {w : Bool} {l : Loc}, X.Access (g, k) a w → a.Covers l →
      l.addr < L.sharedBase + 68608 :=
  fun h hc => hlow (access_warp13 hpre hX ht h) h hc

/-- The softmax and correction warps' accesses do not cover the base word (per role: the
statistics words start at `+332`, the staging buffers above them). -/
@[expose] def BaseFree (L : Launch) (X : Execution) : Prop :=
  ∀ {g k : Nat} {a : Acc} {w : Bool} {l : Loc}, warpOf L g < 12 → X.Access (g, k) a w →
    a.Covers l → L.sharedBase + 328 ≤ l.addr → l.addr < L.sharedBase + 332 → False

/-- Warp 12's part of `base_write` (MMA package: its writes are lane 0's allocation store). -/
@[expose] def MmaBaseWrite (L : Launch) (X : Execution) : Prop :=
  ∀ {g k : Nat} {a : Acc} {bs : List Byte} {l : Loc}, warpOf L g = 12 → X.Writes (g, k) a bs →
    a.Covers l → L.sharedBase + 328 ≤ l.addr → l.addr < L.sharedBase + 332 →
      g % L.block = 384 ∧ a.loc = baseLoc L (ctaOf L g) ∧ a.size = 4 ∧ bs.length = 4 ∧
        barOrd X g k 2 = 0 ∧
        ∃ j pc grp dst n, k = j + 1 ∧
          X.get (g, j) = some ⟨pc, .tc (.resource grp dst (.alloc n))⟩

/-- Warp 12's part of `base_read` (MMA package: its reads of the base word follow its start
barrier). -/
@[expose] def MmaBaseRead (L : Launch) (X : Execution) : Prop :=
  ∀ {g k : Nat} {a : Acc} {bs : List (Option Byte)} {l : Loc}, warpOf L g = 12 →
    X.Reads (g, k) a bs → a.Covers l → L.sharedBase + 328 ≤ l.addr →
    l.addr < L.sharedBase + 332 → ∃ b < k, Bar2Sync X g b 0

/-- **A write of a base-word byte is lane 0 of warp 12's allocation store.** -/
theorem _root_.PTX.Kernels.FlashAttn4Fwd.Proof.OlderFacts_base_write (hpre : Pre P L mem0)
    (hX : Consistent L kernel asms mem0 X) (ht : V5.Frame.Tracked (code L) X)
    (hfree : BaseFree L X) (hmma : MmaBaseWrite L X) :
    ∀ {g k : Nat} {a : Acc} {bs : List Byte} {l : Loc}, X.Writes (g, k) a bs →
      a.Covers l → L.sharedBase + 328 ≤ l.addr → l.addr < L.sharedBase + 332 →
        g % L.block = 384 ∧ a.loc = baseLoc L (ctaOf L g) ∧ a.size = 4 ∧ bs.length = 4 ∧
          barOrd X g k 2 = 0 ∧
          ∃ j pc grp dst n, k = j + 1 ∧
            X.get (g, j) = some ⟨pc, .tc (.resource grp dst (.alloc n))⟩ := by
  intro g k a bs l hw hc h1 h2
  have hA : X.Access (g, k) a true := .inr (.inl ⟨bs, hw, rfl⟩)
  have h13 := access_warp13 hpre hX ht hA
  by_cases h12 : warpOf L g = 12
  · exact hmma h12 hw hc h1 h2
  · exact (hfree (by omega) hA hc h1 h2).elim

/-- **A read of a base-word byte is warp 12's, after its start barrier.** -/
theorem _root_.PTX.Kernels.FlashAttn4Fwd.Proof.OlderFacts_base_read (hpre : Pre P L mem0)
    (hX : Consistent L kernel asms mem0 X) (ht : V5.Frame.Tracked (code L) X)
    (hfree : BaseFree L X) (hmma : MmaBaseRead L X) :
    ∀ {g k : Nat} {a : Acc} {bs : List (Option Byte)} {l : Loc}, X.Reads (g, k) a bs →
      a.Covers l → L.sharedBase + 328 ≤ l.addr → l.addr < L.sharedBase + 332 →
        warpOf L g = 12 ∧ ∃ b < k, Bar2Sync X g b 0 := by
  intro g k a bs l hr hc h1 h2
  have hA : X.Access (g, k) a false := .inl ⟨bs, hr, rfl⟩
  have h13 := access_warp13 hpre hX ht hA
  by_cases h12 : warpOf L g = 12
  · exact ⟨h12, hmma h12 hr hc h1 h2⟩
  · exact (hfree (by omega) hA hc h1 h2).elim

/-! ### The barriers the threads name -/

/-- The kernel has no bulk copy. -/
theorem kernel_no_bulk : OpPcsFast kernel.code bulkOp [] = true := by
  decide +kernel

/-- The kernel has no invalidation. -/
theorem kernel_no_inval : OpPcsFast kernel.code invalOp [] = true := by
  decide +kernel

/-- Every arrival and every poll names a table barrier that is not spare, of a CTA of the
issuer's pair (per role: the barrier operands of the arrival and poll sites, the roles' `Ev`). -/
@[expose] def SyncNamed (L : Launch) (X : Execution) : Prop :=
  ∀ {g k pc : Nat} {m : Loc} {kd : Kind}, g < L.threads → X.get (g, k) = some ⟨pc, kd⟩ →
    ((∃ tx c rel sc, kd = .arrive m tx c rel sc) ∨
      (∃ p ok acq sc, kd = .wait m p ok acq sc)) →
    ∃ (b : FBar) (c : Nat), m = b.loc L c ∧ c / 2 = ctaOf L g / 2 ∧
      ∀ i st, b ≠ .spare i st

/-- The field `ExitFacts.commit_target` (MMA package). -/
@[expose] def CommitTargets (L : Launch) (X : Execution) : Prop :=
  ∀ {g k pc : Nat} {sp : TcCommit.Spec} {r : Fin 16} {m : Loc}, g < L.threads →
    X.get (g, k) = some ⟨pc, .tc (.commit sp)⟩ → TcCommit.target sp r = some m →
      ∃ (b : FBar) (c : Nat), m = b.loc L c ∧
        (b.isEmpty ∨ ∃ st, b = .sFull st ∨ b = .oFull st)

/-- The field `InitFacts.commit_cluster` (`initFacts`). -/
@[expose] def CommitCluster (L : Launch) (X : Execution) : Prop :=
  ∀ {i : EvId} {pc : Nat} {sp : TcCommit.Spec} {r : Fin 16} {m : Loc},
    X.get i = some ⟨pc, .tc (.commit sp)⟩ → TcCommit.target sp r = some m →
      m.cta / 2 = ctaOf L i.1 / 2

/-- The kernel issues no cancellation request. -/
theorem uses_no_clc : OpPcsFast kernel.code V5.Cert.Scan.clcOp [] = true := by
  decide +kernel

/-- The kernel has no `cp.async.mbarrier.arrive`. -/
theorem uses_no_asyncArrive : OpPcsFast kernel.code asyncArriveOp [] = true := by
  decide +kernel

/-- An mbarrier use is an arrival, a poll, a commit's target, a tensor copy's barrier or an
initialization. -/
theorem uses_cases (hpre : Pre P L mem0) (hX : Consistent L kernel asms mem0 X)
    (ht : V5.Frame.Tracked (code L) X) {e : EvId} {m : Loc} (h : X.UsesMbar e m) :
    (∃ pc kd, X.get e = some ⟨pc, kd⟩ ∧
      ((∃ tx c rel sc, kd = .arrive m tx c rel sc) ∨
        (∃ p ok acq sc, kd = .wait m p ok acq sc))) ∨
    (∃ pc sp r, X.get e = some ⟨pc, .tc (.commit sp)⟩ ∧ TcCommit.target sp r = some m) ∨
    (∃ address s, X.TensorIssue e address s ∧ s.mbar = m) ∨ (∃ count, X.MbInit e m count) := by
  obtain ⟨g, k⟩ := e
  have none_of : ∀ {pc : Nat} {kd : Kind} {p : Op → Bool},
      X.get (g, k) = some ⟨pc, kd⟩ → (∀ f, kd ≠ .ub f) →
      OpPcsFast kernel.code p [] = true →
      (∀ {A L g t op q o}, Fires q (eventTmpl A L g t op) ⟨pc, kd⟩ o → p op = true) →
      False := by
    intro pc kd p he hub hk hop
    obtain ⟨d, t, ins, o, -, -, -, -, hc, hf⟩ :=
      event_origin hpre hX ht (J := fun _ _ _ => True) (fun g _ => trueJ_run L g) he
        (fun pc' f h => hub f (by cases h; rfl))
    exact absurd (OpPcsFast.mem hk hc (hop hf)) (List.not_mem_nil)
  rcases h with ⟨tx, c, rel, sc, pc, he⟩ | ⟨s, ⟨pc, he⟩, -⟩ | ⟨noinc, pc, he⟩ |
      ⟨sp, r, ⟨pc, he⟩, ht'⟩ | ⟨pc, q, ok, acq, sc, he⟩ | ⟨pc, he⟩ | ⟨address, s, hti, hs⟩ |
      ⟨s, targets, c, ⟨pc, he⟩, -⟩ | ⟨count, hin⟩
  · exact .inl ⟨pc, _, he, .inl ⟨tx, c, rel, sc, rfl⟩⟩
  · exact (none_of he (fun _ h => by cases h) kernel_no_bulk fun hf => fires_bulk_op hf rfl).elim
  · exact (none_of he (fun _ h => by cases h) uses_no_asyncArrive
      fun hf => fires_asyncArrive_op hf rfl).elim
  · exact .inr (.inl ⟨pc, sp, r, he, ht'⟩)
  · exact .inl ⟨pc, _, he, .inr ⟨q, ok, acq, sc, rfl⟩⟩
  · exact (none_of he (fun _ h => by cases h) kernel_no_inval
      fun hf => fires_mbInval_op hf rfl).elim
  · exact .inr (.inr (.inl ⟨address, s, hti, hs⟩))
  · exact (none_of he (fun _ h => by cases h) uses_no_clc
      fun hf => fires_clcIssue_op hf rfl).elim
  · exact .inr (.inr (.inr ⟨count, hin⟩))

/-- **Every mbarrier operation names a table barrier of a CTA of its issuer's pair.** -/
theorem _root_.PTX.Kernels.FlashAttn4Fwd.Proof.AsyncFacts_mbar_pair (hpre : Pre P L mem0)
    (hX : Consistent L kernel asms mem0 X) (ht : V5.Frame.Tracked (code L) X)
    (hsync : SyncNamed L X) (hct : CommitTargets L X) (hcc : CommitCluster L X) :
    ∀ {e : EvId} {m : Loc}, X.UsesMbar e m →
      ∃ (b : FBar) (c : Nat), m = b.loc L c ∧ c / 2 = ctaOf L e.1 / 2 := by
  intro e m h
  obtain ⟨g, k⟩ := e
  rcases uses_cases hpre hX ht h with ⟨pc, kd, he, hk⟩ | ⟨pc, sp, r, he, htg⟩ |
      ⟨address, s, ⟨pc, he⟩, hs⟩ | ⟨count, pc, he⟩
  · obtain ⟨b, c, hm, hc, -⟩ := hsync (V5.Frame.lt_of_get hX he) he hk
    exact ⟨b, c, hm, hc⟩
  · obtain ⟨b, c, hm, -⟩ := hct (V5.Frame.lt_of_get hX he) he htg
    have h2 := hcc he htg
    rw [hm] at h2
    exact ⟨b, c, hm, h2⟩
  · -- a tensor copy completes on a ring barrier of the even CTA of the pair
    obtain ⟨d, -, -, -, -, -, u, j, -, hci, -⟩ := Loader.copy_origin hpre hX ht he
    refine ⟨_, Loader.evenCta L g, by rw [← hs]; exact hci.mbar, ?_⟩
    show 2 * (ctaOf L g / 2) / 2 = ctaOf L g / 2
    omega
  · -- an initialization is of a table barrier of the thread's CTA
    obtain ⟨b, hm, -⟩ := ClusterFacts_init_site hpre hX ht (V5.Frame.lt_of_get hX he) he
    exact ⟨b, ctaOf L g, hm, rfl⟩

theorem FBar.target_not_spare :
    ∀ b : FBar, (b.isEmpty ∨ ∃ st, b = .sFull st ∨ b = .oFull st) →
    ∀ i st, b ≠ .spare i st := by
  intro b hb i st
  cases b <;> simp_all [FBar.isEmpty]

/-- **No operation but an initialization names a spare barrier.** -/
theorem _root_.PTX.Kernels.FlashAttn4Fwd.Proof.SpareUnused_holds (hpre : Pre P L mem0)
    (hX : Consistent L kernel asms mem0 X) (ht : V5.Frame.Tracked (code L) X)
    (hsync : SyncNamed L X) (hct : CommitTargets L X) :
    ∀ {e : EvId} {m : Loc}, X.UsesMbar e m → (¬ ∃ count, X.MbInit e m count) →
      ∀ k st c, m ≠ (FBar.spare k st).loc L c := by
  intro e m h hni i st c hm
  obtain ⟨g, k⟩ := e
  rcases uses_cases hpre hX ht h with ⟨pc, kd, he, hk⟩ | ⟨pc, sp, r, he, htg⟩ |
      ⟨address, s, ⟨pc, he⟩, hs⟩ | hin
  · obtain ⟨b, c', hb, -, hns⟩ := hsync (V5.Frame.lt_of_get hX he) he hk
    exact hns i st (FBar.loc_inj (hb.symm.trans hm)).1
  · obtain ⟨b, c', hb, hcls⟩ := hct (V5.Frame.lt_of_get hX he) he htg
    exact FBar.target_not_spare b hcls i st (FBar.loc_inj (hb.symm.trans hm)).1
  · exact Loader.copy_mbar_ne hpre hX ht he (b := .spare i st) rfl c (hs.trans hm)
  · exact hni hin

end
end PTX.Kernels.FlashAttn4Fwd.Proof.Cross

-- ===== from FactsBar2 =====
/-! # Barrier 2 (fields of `TmemLifeFacts` and `ExitFacts`)

Barrier 2 is used by the start and end barriers of warps 0-12. The facts here:

* **Who.** Every named-barrier instruction of the kernel is at a site of the softmax, correction
  or MMA role (`kernel_bar_pcs`; no prologue, loader, store or idle site is one), so an event on
  any named barrier, barrier 2 included, is a thread's of warps 0-12 (`bar_warp13`,
  `TmemLifeFacts_bar2_warp`, `ExitFacts_bar2_warp`).
* **Shape.** A softmax or correction thread's events with barrier id 2 are its `bar.sync 2, 416`
  and its `bar.arrive 2, 416` (`bar2_split`): its other named barriers have ids `k + 3 + 4 st`
  (its `Ev`). So the barrier-2 ordinal of such a thread is the sum of the role's `bar2` counts
  (`barOrd_split`): `bar2Sync` (`1` after the start barrier) and `bar2Arrive` (`1` at the exit).
* **When.** At its exit such a thread has made both events (`exit_bar2`); a Tensor Memory load or
  store follows its start barrier, which is its first barrier-2 event (`tc_sync`); every event
  other than the exit has at most one barrier-2 event before it (`soft_barOrd_le`), which gives
  `wait_bar2` and the softmax and correction part of `peer_bar2`.

The MMA warp's part (its two `bar.sync 2, 416` and its uses of the peer CTA before the second)
and the loader and store warps' part of `peer_bar2` are premises here, to be supplied by the
role packages' run invariants (`MmaExitBar2`, `PeerBar2High`). -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof.Cross
open PTX PTX.Proof PTX.Flow PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section
set_option maxRecDepth 100000

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}

/-! ### Named-barrier sites -/

/-- The positions of the named-barrier instructions. -/
abbrev barPcs : List Nat := Ref.Sites.bar.toList ++ Ref.Sites.barArrive.toList

/-- Every named-barrier instruction of the kernel is listed. -/
theorem kernel_bar_pcs : OpPcsFast kernel.code barOp barPcs = true := by
  decide +kernel

theorem Prologue.site_not_bar (s : Prologue.Site) : s.pc ∉ barPcs := by
  cases s <;> site_decide

theorem Loader.site_not_bar (s : Loader.Site) : s.pc ∉ barPcs := by
  cases s <;> site_decide

theorem Store.site_not_bar (s : Store.Site) : s.pc ∉ barPcs := by
  cases s <;> site_decide

theorem Idle.site_not_bar (s : Idle.Site) : s.pc ∉ barPcs := by
  cases s <;> site_decide

/-- **A named-barrier event is a thread's of a softmax, correction or MMA state.** -/
theorem bar_state (hpre : Pre P L mem0) (hX : Consistent L kernel asms mem0 X)
    (ht : V5.Frame.Tracked (code L) X) {g i pc id : Nat} {cnt : Option Nat} {m : BarMode}
    (he : X.get (g, i) = some ⟨pc, .bar id cnt m⟩) :
    ∃ r, V5.Frame.stateAt (code L) X g i = some (some (.inr r)) ∧
      (r.kind = .softmax ∨ r.kind = .corr ∨ r.kind = .mma) := by
  obtain ⟨d, t, ins, o, hσ, -, -, -, hc, hf⟩ :=
    event_origin hpre hX ht (J := fun _ _ _ => True) (fun g _ => trueJ_run L g) he nofun
  have hpc := OpPcsFast.mem kernel_bar_pcs hc (fires_bar_op hf rfl)
  rcases d with p | r
  · exact absurd hpc (Prologue.site_not_bar p.site)
  refine ⟨r, hσ, ?_⟩
  cases r with
  | idle s => exact absurd hpc (Idle.site_not_bar s.site)
  | loader l => exact absurd hpc (Loader.site_not_bar l.site)
  | store s => exact absurd hpc (Store.site_not_bar s.site)
  | softmax _ => exact .inl rfl
  | corr _ => exact .inr (.inl rfl)
  | mma _ => exact .inr (.inr rfl)

/-- **A named-barrier event is a thread's of warps 0-12.** -/
theorem bar_warp13 (hpre : Pre P L mem0) (hX : Consistent L kernel asms mem0 X)
    (ht : V5.Frame.Tracked (code L) X) {g i pc id : Nat} {cnt : Option Nat} {m : BarMode}
    (he : X.get (g, i) = some ⟨pc, .bar id cnt m⟩) : warpOf L g < 13 := by
  obtain ⟨r, hσ, hk⟩ := bar_state hpre hX ht he
  have hw := role_of_state hpre hX (V5.Frame.lt_of_get hX he) hσ
  rcases hk with hk | hk | hk <;> rw [hk] at hw <;> simp only [RoleKind.Warp] at hw <;> omega

theorem _root_.PTX.Kernels.FlashAttn4Fwd.Proof.TmemLifeFacts_bar2_warp
    (hpre : Pre P L mem0) (hX : Consistent L kernel asms mem0 X)
    (ht : V5.Frame.Tracked (code L) X) :
    ∀ {g i pc : Nat} {cnt : Option Nat} {m : BarMode}, g < L.threads →
      X.get (g, i) = some ⟨pc, .bar 2 cnt m⟩ → warpOf L g < 13 :=
  fun _ he => bar_warp13 hpre hX ht he

theorem _root_.PTX.Kernels.FlashAttn4Fwd.Proof.ExitFacts_bar2_warp
    (hpre : Pre P L mem0) (hX : Consistent L kernel asms mem0 X)
    (ht : V5.Frame.Tracked (code L) X) :
    ∀ {g i pc : Nat} {cnt : Option Nat} {m : BarMode}, g < L.threads →
      X.get (g, i) = some ⟨pc, .bar 2 cnt m⟩ → warpOf L g < 13 :=
  fun _ he => bar_warp13 hpre hX ht he

/-! ### The barrier-2 events of the softmax and correction warps -/

/-- An event of barrier id 2 is a `bar.sync 2, 416` or a `bar.arrive 2, 416`. -/
@[expose] def Bar2Kind (x : Event) : Prop :=
  Execution.isBarId 2 x = (barIs 2 416 .sync x || barIs 2 416 .arrive x)

theorem bar2Kind_of_kind {x : Event} {id : Nat} {c : Option Nat} {md : BarMode}
    (hk : x.kind = .bar id c md) (h : id ≠ 2) : Bar2Kind x := by
  obtain ⟨pc, k⟩ := x
  simp only at hk
  subst hk
  cases c <;> simp [Bar2Kind, Execution.isBarId, barIs, h]

theorem bar2Kind_sync {x : Event} (hk : x.kind = .bar 2 (some 416) .sync) : Bar2Kind x := by
  obtain ⟨pc, k⟩ := x
  simp only at hk
  subst hk
  simp [Bar2Kind, Execution.isBarId, barIs]

theorem bar2Kind_arrive {x : Event} (hk : x.kind = .bar 2 (some 416) .arrive) : Bar2Kind x := by
  obtain ⟨pc, k⟩ := x
  simp only at hk
  subst hk
  simp [Bar2Kind, Execution.isBarId, barIs]

theorem Softmax.bar2Kind {L : Launch} {g : Nat} {d : Softmax.D} {x : Event}
    (hev : Softmax.Ev L g d x) (hpc : d.site.pc ∈ barPcs) : Bar2Kind x := by
  have hne : Softmax.kOf L g + 3 + 4 * Softmax.stOf L g ≠ 2 := by omega
  unfold Softmax.Ev at hev
  cases hs : d.site <;> simp only [hs] at hev hpc
  case bar0 => exact bar2Kind_sync hev
  case barEnd => exact bar2Kind_arrive hev
  case gen => exact bar2Kind_of_kind hev hne
  all_goals (exfalso; clear hev hs; revert hpc; site_decide)

theorem Correction.bar2Kind {L : Launch} {g : Nat} {d : Correction.D} {x : Event}
    (hev : Correction.Ev L g d x) (hpc : d.site.pc ∈ barPcs) : Bar2Kind x := by
  have hne : ∀ st : Fin 2, Correction.kOf L g + 3 + 4 * st.val ≠ 2 := fun _ => by omega
  obtain ⟨-, hev⟩ := hev
  cases hs : d.site <;> simp only [hs] at hev hpc
  case bar0 => exact bar2Kind_sync hev
  case barEnd => exact bar2Kind_arrive hev
  case sync st _ => exact bar2Kind_of_kind hev (hne st)
  all_goals (exfalso; clear hev hs; revert hpc; site_decide)

/-- **A softmax or correction thread's events of barrier id 2** are its `bar.sync 2, 416` and
`bar.arrive 2, 416`. -/
theorem bar2_split (hpre : Pre P L mem0) (hX : Consistent L kernel asms mem0 X)
    (ht : V5.Frame.Tracked (code L) X) {g j : Nat} {x : Event} (hw : warpOf L g < 12)
    (hx : X.get (g, j) = some x) (hl : j + 1 < (X.tr g).length) : Bar2Kind x := by
  obtain ⟨xpc, xk⟩ := x
  cases xk
  case bar id cnt md =>
    have hg := V5.Frame.lt_of_get hX hx
    obtain ⟨d, t, ins, u, hσ, -, hat, hi, hc, hf⟩ :=
      prior_cont hpre hX ht (J := fun _ _ _ => True) (fun g _ => trueJ_run L g) hx hl
    have hpc := OpPcsFast.mem kernel_bar_pcs hc (fires_bar_op hf rfl)
    rcases d with p | r
    · exact absurd hpc (Prologue.site_not_bar p.site)
    have hk := role_of_state hpre hX hg hσ
    cases r with
    | softmax s => exact Softmax.bar2Kind (Softmax.site_event hpre hg hat hi hc hf) hpc
    | corr c => exact Correction.bar2Kind (Correction.site_event hpre hg hat hi hc hf) hpc
    | _ => simp only [Role.kind, RoleKind.Warp] at hk; omega
  all_goals simp [Bar2Kind, Execution.isBarId, barIs]

/-- **The barrier-2 ordinal of a softmax or correction thread** is the sum of its counts of
`bar.sync 2, 416` and `bar.arrive 2, 416`. -/
theorem barOrd_split (hpre : Pre P L mem0) (hX : Consistent L kernel asms mem0 X)
    (ht : V5.Frame.Tracked (code L) X) {g k : Nat} (hw : warpOf L g < 12)
    (hk : k < (X.tr g).length) :
    barOrd X g k 2 = barEvents 2 416 .sync ((X.tr g).take k) +
      barEvents 2 416 .arrive ((X.tr g).take k) := by
  unfold barOrd barEvents
  refine countP_split (fun x hx => ?_) (fun x _ => ?_)
  · obtain ⟨j, hj, hget⟩ := get_of_mem_take hx
    exact bar2_split hpre hX ht hw hget (by omega)
  · obtain ⟨pc, k⟩ := x
    cases k with
    | bar id c md => cases c <;> cases md <;> simp [barIs]
    | _ => simp [barIs]

/-! ### When the barrier-2 events come -/

/-- A softmax or correction state of a thread's event, with its counts and the event of its
site. -/
theorem sc_state (hpre : Pre P L mem0) (hX : Consistent L kernel asms mem0 X)
    (ht : V5.Frame.Tracked (code L) X) {g k : Nat} {e : Event} (hw : warpOf L g < 12)
    (he : X.get (g, k) = some e) (hend : ¬ EventEnds e) :
    (∃ p, V5.Frame.stateAt (code L) X g k = some (some (.inl p)) ∧
      (∀ x ∈ (X.tr g).take k, Prologue.ProKind x.kind) ∧ Prologue.ProKind e.kind) ∨
    (∃ d, V5.Frame.stateAt (code L) X g k = some (some (.inr (.softmax d))) ∧
      Softmax.Counts L g d ((X.tr g).take k) ∧ Softmax.Ev L g d e) ∨
    (∃ d, V5.Frame.stateAt (code L) X g k = some (some (.inr (.corr d))) ∧
      Correction.Counts L g d ((X.tr g).take k) ∧ Correction.Ev L g d e) := by
  have hg := V5.Frame.lt_of_get hX he
  obtain ⟨d, t, ins, u, hσ, hJ, hat, hi, hc, hf⟩ :=
    event_cont hpre hX ht (fun g hg => roleJ_run hpre hg) he hend
  rcases d with p | r
  · have hat' : Prologue.AtD L g p t :=
      hat
    rcases Prologue.event_cases hpre hat' hc hf with h | ⟨⟨f, hf'⟩, -⟩
    · exact .inl ⟨p, hσ, hJ.1, h.proKind⟩
    · exact absurd (.inl ⟨f, hf'⟩) hend
  have hk := role_of_state hpre hX hg hσ
  cases r with
  | softmax s => exact .inr (.inl ⟨s, hσ, hJ, Softmax.site_event hpre hg hat hi hc hf⟩)
  | corr c => exact .inr (.inr ⟨c, hσ, hJ, Correction.site_event hpre hg hat hi hc hf⟩)
  | _ => simp only [Role.kind, RoleKind.Warp] at hk; omega

theorem Softmax.bar2_of_ev {L : Launch} {g : Nat} {d : Softmax.D} {e : Event}
    (hev : Softmax.Ev L g d e) (h1 : ∀ inc n inst, e.kind ≠ .setMaxReg inc n inst)
    (h2 : e.kind ≠ .bar 2 (some 416) .sync) (h3 : e.kind ≠ .exit) :
    Softmax.bar2Sync d = 1 ∧ Softmax.bar2Arrive d = 0 := by
  unfold Softmax.Ev at hev
  unfold Softmax.bar2Sync Softmax.bar2Arrive
  cases hs : d.site <;> simp only [hs] at hev ⊢
  case setMaxReg => obtain ⟨inst, h⟩ := hev; exact absurd h (h1 _ _ inst)
  case bar0 => exact absurd hev h2
  case exit => exact absurd hev h3
  all_goals simp

theorem Correction.bar2_of_ev {L : Launch} {g : Nat} {d : Correction.D} {e : Event}
    (hev : Correction.Ev L g d e) (h1 : ∀ inc n inst, e.kind ≠ .setMaxReg inc n inst)
    (h2 : e.kind ≠ .bar 2 (some 416) .sync) (h3 : e.kind ≠ .exit) :
    Correction.bar2Sync d = 1 ∧ Correction.bar2Arrive d = 0 := by
  obtain ⟨-, hev⟩ := hev
  unfold Correction.bar2Sync Correction.bar2Arrive
  cases hs : d.site <;> simp only [hs] at hev ⊢
  case setMaxReg => obtain ⟨inst, h⟩ := hev; exact absurd h (h1 _ _ inst)
  case bar0 => exact absurd hev h2
  case exit => exact absurd hev h3
  all_goals simp

theorem Softmax.bar2Sync_le (d : Softmax.D) : Softmax.bar2Sync d ≤ 1 := by
  unfold Softmax.bar2Sync; split <;> simp

theorem Correction.bar2Sync_le (d : Correction.D) : Correction.bar2Sync d ≤ 1 := by
  unfold Correction.bar2Sync; split <;> simp

/-- The prologue's kinds make no named-barrier event. -/
theorem barEvents_pro {es : List Event} (h : ∀ x ∈ es, Prologue.ProKind x.kind) (id c : Nat)
    (m : BarMode) : barEvents id c m es = 0 := by
  unfold barEvents
  refine List.countP_eq_zero.mpr fun x hx => ?_
  have hk := h x hx
  obtain ⟨pc, k⟩ := x
  cases k <;> simp only [Prologue.ProKind] at hk <;> simp [barIs]

variable (hpre : Pre P L mem0) (hX : Consistent L kernel asms mem0 X)
    (ht : V5.Frame.Tracked (code L) X)
include hpre hX ht

/-- **Before an event other than its exit**, a softmax or correction thread has made at most
one barrier-2 event, and none that is a `bar.arrive`. -/
theorem soft_bar2_le {g k : Nat} {e : Event} (hw : warpOf L g < 12) (he : X.get (g, k) = some e)
    (hend : ¬ EventEnds e) :
    barEvents 2 416 .sync ((X.tr g).take k) ≤ 1 ∧
      barEvents 2 416 .arrive ((X.tr g).take k) = 0 := by
  have hx : e.kind ≠ .exit := fun h => hend (.inr h)
  rcases sc_state hpre hX ht hw he hend with ⟨p, -, hJ, -⟩ | ⟨d, -, hJ, hev⟩ |
      ⟨d, -, hJ, hev⟩
  · simp [barEvents_pro hJ]
  · refine ⟨hJ.bar2.1 ▸ Softmax.bar2Sync_le d, hJ.bar2.2.trans ?_⟩
    unfold Softmax.Ev at hev
    unfold Softmax.bar2Arrive
    cases hs : d.site <;> simp only [hs] at hev ⊢
    exact absurd hev hx
  · refine ⟨hJ.bar2.1 ▸ Correction.bar2Sync_le d, hJ.bar2.2.trans ?_⟩
    obtain ⟨-, hev⟩ := hev
    unfold Correction.bar2Arrive
    cases hs : d.site <;> simp only [hs] at hev ⊢
    exact absurd hev hx

/-- **Every event of a softmax or correction thread but its exit has at most one barrier-2 event
before it.** -/
theorem soft_barOrd_le {g k : Nat} {e : Event} (hw : warpOf L g < 12) (he : X.get (g, k) = some e)
    (hend : ¬ EventEnds e) : barOrd X g k 2 ≤ 1 := by
  have hk : k < (X.tr g).length := (List.getElem?_eq_some_iff.mp he).1
  rw [barOrd_split hpre hX ht hw hk]
  have := soft_bar2_le hpre hX ht hw he hend
  omega

theorem _root_.PTX.Kernels.FlashAttn4Fwd.Proof.TmemLifeFacts_wait_bar2 :
    ∀ {h k pc : Nat} {wk : TcKind}, h < L.threads → warpOf L h < 12 →
      X.get (h, k) = some ⟨pc, .tc wk⟩ → barOrd X h k 2 ≤ 1 := by
  intro h k pc wk _ hw he
  exact soft_barOrd_le hpre hX ht hw he (by rintro (⟨f, hf⟩ | hf) <;> cases hf)

/-- **A softmax or correction Tensor Memory load or store follows the thread's start barrier**,
its `bar.sync 2, 416` of ordinal 0. -/
theorem _root_.PTX.Kernels.FlashAttn4Fwd.Proof.TmemLifeFacts_tc_sync :
    ∀ {h k a : Nat} {vals : List Value}, h < L.threads → warpOf L h < 12 →
      (X.TLd (h, k) a vals .s32x32b ∨ X.TSt (h, k) a vals .s32x32b) → ∃ b < k,
        Bar2Sync X h b 0 := by
  intro h k a vals _ hw htc
  obtain ⟨pc, tk, he, htk⟩ : ∃ pc tk, X.get (h, k) = some ⟨pc, .tc tk⟩ ∧
      (tk = .ld a vals .s32x32b ∨ tk = .st a vals .s32x32b) := by
    rcases htc with ⟨pc, he⟩ | ⟨pc, he⟩
    · exact ⟨pc, _, he, .inl rfl⟩
    · exact ⟨pc, _, he, .inr rfl⟩
  have hend : ¬ EventEnds ⟨pc, .tc tk⟩ := by rintro (⟨f, hf⟩ | hf) <;> cases hf
  have hk : k < (X.tr h).length := (List.getElem?_eq_some_iff.mp he).1
  -- the start barrier has been passed, and no `bar.arrive 2, 416` made
  have hsync : barEvents 2 416 .sync ((X.tr h).take k) = 1 ∧
      barEvents 2 416 .arrive ((X.tr h).take k) = 0 := by
    have h1 : ∀ inc n inst, Kind.tc tk ≠ .setMaxReg inc n inst := fun _ _ _ h => by cases h
    have h2 : Kind.tc tk ≠ .bar 2 (some 416) .sync := fun h => by cases h
    have h3 : Kind.tc tk ≠ .exit := fun h => by cases h
    rcases sc_state hpre hX ht hw he hend with ⟨p, -, -, hk⟩ | ⟨d, -, hJ, hev⟩ |
        ⟨d, -, hJ, hev⟩
    · simp only [Prologue.ProKind] at hk
    · rw [hJ.bar2.1, hJ.bar2.2]; exact Softmax.bar2_of_ev hev h1 h2 h3
    · rw [hJ.bar2.1, hJ.bar2.2]; exact Correction.bar2_of_ev hev h1 h2 h3
  obtain ⟨b, hb, x, hx, hp, hc⟩ := first_countP (p := barIs 2 416 .sync) (l := X.tr h) (k := k)
    (by unfold barEvents at hsync; omega)
  have hxb : X.get (h, b) = some x := hx
  have hkind : x.kind = .bar 2 (some 416) .sync := by
    obtain ⟨xpc, xk⟩ := x
    cases xk with
    | bar id c md =>
      cases c with
      | none => simp [barIs] at hp
      | some c => simp only [barIs, decide_eq_true_eq] at hp; simp [hp]
    | _ => simp [barIs] at hp
  refine ⟨b, hb, x.pc, by rw [hxb, ← hkind], ?_⟩
  rw [barOrd_split hpre hX ht hw (by omega)]
  have hle : barEvents 2 416 .arrive ((X.tr h).take b) ≤
      barEvents 2 416 .arrive ((X.tr h).take k) :=
    (List.take_sublist_take_left (by omega)).countP_le
  unfold barEvents at hle hsync ⊢
  omega

omit hpre hX ht in
theorem Softmax.site_exit (s : Softmax.Site) : s.pc = Ref.Sites.exit_0 → s = .exit := by
  cases s <;> site_decide

omit hpre hX ht in
theorem Correction.site_exit (s : Correction.Site) : s.pc = Ref.Sites.exit_0 → s = .exit := by
  cases s with
  | exit => intro _; rfl
  | _ => intro h; exact absurd h (by site_decide)

/-- **A softmax or correction thread exits after its two barrier-2 events.** -/
theorem soft_exit_bar2 {g k pc : Nat} (hw : warpOf L g < 12) (he : X.get (g, k) = some ⟨pc, .exit⟩)
    : 2 ≤ barOrd X g k 2 := by
  have hg := V5.Frame.lt_of_get hX he
  obtain ⟨d, t, ins, o, hσ, hJ, hat, hi, hc, hf⟩ :=
    event_origin hpre hX ht (fun g hg => roleJ_run hpre hg) he nofun
  have hret : retOp ins.op = true := retOp_of_fires hf rfl
  have hpc := OpPcsFast.mem kernel_ret_pcs hc hret
  simp only [List.mem_singleton] at hpc
  have hk : k < (X.tr g).length := (List.getElem?_eq_some_iff.mp he).1
  rw [barOrd_split hpre hX ht hw hk]
  rcases d with p | r
  · exact absurd hpc (Prologue.site_ne_exit p.site)
  have hk := role_of_state hpre hX hg hσ
  cases r with
  | softmax s =>
    have hs := Softmax.site_exit s.site hpc
    have hb := hJ.bar2
    simp only [Softmax.bar2Sync, Softmax.bar2Arrive, hs] at hb
    omega
  | corr c =>
    have hs := Correction.site_exit c.site hpc
    have hb := hJ.bar2
    simp only [Correction.bar2Sync, Correction.bar2Arrive, hs] at hb
    omega
  | _ => simp only [Role.kind, RoleKind.Warp] at hk; omega

omit hpre hX ht in
/-- The MMA warp's part of `exit_bar2`, a fact of its run invariant (WP4: a barrier-2 count of
`Mma.Counts`). -/
@[expose] def MmaExitBar2 (L : Launch) (X : Execution) : Prop :=
  ∀ {g k pc : Nat}, g < L.threads → warpOf L g = 12 → X.get (g, k) = some ⟨pc, .exit⟩ →
    2 ≤ barOrd X g k 2

theorem _root_.PTX.Kernels.FlashAttn4Fwd.Proof.TmemLifeFacts_exit_bar2 (hmma : MmaExitBar2 L X) :
    ∀ {g k pc : Nat}, g < L.threads → warpOf L g < 13 →
      X.get (g, k) = some ⟨pc, .exit⟩ → 2 ≤ barOrd X g k 2 := by
  intro g k pc hg hw he
  by_cases h12 : warpOf L g = 12
  · exact hmma hg h12 he
  · exact soft_exit_bar2 hpre hX ht (by omega) he

theorem _root_.PTX.Kernels.FlashAttn4Fwd.Proof.ExitFacts_bar2_exit (hmma : MmaExitBar2 L X) :
    ∀ {g k pc : Nat}, g < L.threads → warpOf L g < 13 →
      X.get (g, k) = some ⟨pc, .exit⟩ → 2 ≤ barOrd X g k 2 :=
  TmemLifeFacts_exit_bar2 hpre hX ht hmma

omit hpre hX ht in
/-- The part of `peer_bar2` for warps 12-15, a fact of the MMA warp's run invariant (WP4: its
commits and its arrivals on the peer CTA come before its second barrier-2 event) and of the
loader's and the store warp's events (WP2, WP1: they use only barriers of their own CTA, and
make no commit). -/
@[expose] def PeerBar2High (L : Launch) (X : Execution) : Prop :=
  ∀ {g k : Nat} {ev : Event}, g < L.threads → 12 ≤ warpOf L g → X.get (g, k) = some ev →
    PeerEvent L g ev → warpOf L g = 12 ∧ barOrd X g k 2 ≤ 1

/-- **A use of the other CTA but the handshake arrival comes before the thread's second
barrier-2 event.** -/
theorem _root_.PTX.Kernels.FlashAttn4Fwd.Proof.ExitFacts_peer_bar2 (hhigh : PeerBar2High L X) :
    ∀ {g k : Nat} {ev : Event}, g < L.threads → X.get (g, k) = some ev →
      PeerEvent L g ev → warpOf L g < 13 ∧ barOrd X g k 2 ≤ 1 := by
  intro g k ev hg he hp
  by_cases hw : 12 ≤ warpOf L g
  · obtain ⟨h12, hb⟩ := hhigh hg hw he hp
    exact ⟨by omega, hb⟩
  · refine ⟨by omega, soft_barOrd_le hpre hX ht (by omega) he ?_⟩
    rintro (⟨f, hf⟩ | hf) <;>
      rcases hp with ⟨m, tx, cnt, rel, sc, hk, -⟩ | ⟨sp, hk⟩ <;> rw [hk] at hf <;> cases hf

end
end PTX.Kernels.FlashAttn4Fwd.Proof.Cross

-- ===== from FactsCollSched =====
/-! # Collective schedules and the waits at the collectives

A collective (the events `p` selects: warp-collective `tcgen05` events, paired Tensor Memory
operations, the events on one named barrier, the warp collectives) is scheduled for a group of
threads by a function `S` of the group's key and the ordinal (`CollSched`): a state whose event
is the thread's `n`-th collective has time `S key n`, a state whose event is not a collective is
earlier than the thread's next collective, a state at the trace's end is no later than it, and
`S` increases with the ordinal. The functions are the roles' site-time tables at the collective
sites (`Thread/Roles.lean`): a thread's time follows its program order, and the lanes (or, for the
paired operations, the warps 12 of a pair) reach their `n`-th collective at one site, item and
trip. A named barrier's schedule is per participant warp (`BarSchedW`): the participants'
`n`-th events are at different times (arrivals before waits), and a waiting `bar.sync` is no
earlier than the other participants' events of its ordinal.

From a schedule, a thread that has made at most `n` collectives is no later (`endTime`) than the
time of the `n`-th (`V5.Progress.threadTime_le_sched`), its machine stopped or not. This gives the
lag fields of `TcWaitFacts`, `TmemWaitFacts` and `BarWaitFacts`, and, with the warp collectives'
schedule and its strictness clauses (`WarpSched`), the lag of `WarpCollFacts`. -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof.Cross
open PTX PTX.Proof PTX.Flow Tmem.Pair PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}

/-! ### The fields -/

/-- The warp-collective `tcgen05` schedule of each warp (per role: the MMA warp's allocation,
relinquishment and deallocation, the softmax and correction warps' loads, stores and waits). -/
@[expose] def TcSched (L : Launch) (X : Execution) : Prop :=
  ∃ S, V5.Progress.CollSched (timed L) X isTcColl (warpKey L) (fun _ => True) S

/-- **A lane of the warp that has made at most `k` warp-collective `tcgen05` events is no later
than the thread's state before its `k`-th.** -/
theorem _root_.PTX.Kernels.FlashAttn4Fwd.Proof.TcWaitFacts_lag (hs : TcSched L X) :
    ∀ {g h j k : Nat} {d : ThreadD}, g < L.threads → h < L.threads → SameWarp L g h →
      X.TcK (g, j) k → St L X g j = some (some d) → (X.tr h).countP isTcColl ≤ k →
      endTime L X h ≤ stateTime L g d := by
  intro g h j k d hg hh hw hK hσ hc
  obtain ⟨S, hS⟩ := hs
  obtain ⟨⟨e, he, hp⟩, hk⟩ := hK
  exact V5.Progress.lag_of_sched hS hg hh trivial trivial (warpKey_eq hw).symm hσ he hp (hk ▸ hc)

/-- The paired Tensor Memory operations' schedule of the warps 12 of a pair (MMA package). -/
@[expose] def TmemSched (L : Launch) (X : Execution) : Prop :=
  ∃ S, V5.Progress.CollSched (timed L) X isTmemOp (fun g => ctaOf L g / 2)
    (fun g => warpOf L g = 12) S

/-- **A lane of warp 12 of the pair that has made at most `n` operations is no later than the
state of `g` before its `n`-th.** -/
theorem _root_.PTX.Kernels.FlashAttn4Fwd.Proof.TmemWaitFacts_lag (hs : TmemSched L X)
    (hwarp : ∀ {g j pc grp dst act}, g < L.threads →
      X.get (g, j) = some ⟨pc, .tc (.resource grp dst act)⟩ → warpOf L g = 12) :
    ∀ {g h j n : Nat} {d : ThreadD}, g < L.threads → h < L.threads →
      warpOf L h = 12 → ctaOf L h / 2 = ctaOf L g / 2 →
      (∃ pc grp dst act, X.get (g, j) = some ⟨pc, .tc (.resource grp dst act)⟩) →
      tmemOps ((X.tr g).take j) = n → St L X g j = some (some d) →
      tmemOps (X.tr h) ≤ n → endTime L X h ≤ stateTime L g d := by
  intro g h j n d hg hh hwh hcta ⟨pc, grp, dst, act, he⟩ hn hσ hc
  obtain ⟨S, hS⟩ := hs
  exact V5.Progress.lag_of_sched hS hg hh (hwarp hg he) hwh hcta hσ he rfl
    (by unfold tmemOps at hn hc; omega)

/-- **The schedule of named barrier `id`**, per participant warp: exact at each warp's own
events (the warp is the key), and at a thread's `n`-th event, when it is a `bar.sync`, every
participant warp of the CTA has its `n`-th event no later (the arrivals are scheduled before the
waits: the softmax and correction warps' end arrival before the MMA warp's second `bar.sync`, a
softmax warp's statistics arrival before the correction warp's sync of the same ordinal). -/
structure BarSchedW (L : Launch) (X : Execution) (id : Nat) (S : Nat × Nat → Nat → Nat) :
    Prop where
  /-- Each participant warp's events on the barrier are at its schedule's times. -/
  sched : V5.Progress.CollSched (timed L) X (Execution.isBarId id) (warpKey L)
    (fun g => BarGroup id (warpOf L g)) S
  /-- At a thread's `bar.sync`, every participant warp of the CTA has its event of the same
  ordinal no later. -/
  sync : ∀ {g y j pc : Nat} {cnt : Option Nat} {d : ThreadD}, g < L.threads → y < L.threads →
    y / L.block = g / L.block → BarGroup id (warpOf L y) →
    X.get (g, j) = some ⟨pc, .bar id cnt .sync⟩ → St L X g j = some (some d) →
    S (warpKey L y) (barOrd X g j id) ≤ S (warpKey L g) (barOrd X g j id)

/-- The schedules of every named barrier (per role: the softmax, correction and MMA warps'
barrier sites). -/
@[expose] def BarSched (L : Launch) (X : Execution) : Prop := ∀ id, ∃ S, BarSchedW L X id S

/-- A thread's event on named barrier `id` is a participant warp's (per role: the barrier ids
of each role's sites; barrier 2's part is `bar_warp13`). -/
@[expose] def BarMember (L : Launch) (X : Execution) : Prop :=
  ∀ {g j pc id : Nat} {cnt : Option Nat} {m : BarMode}, g < L.threads →
    X.get (g, j) = some ⟨pc, .bar id cnt m⟩ → BarGroup id (warpOf L g)

/-- A participant lane of the CTA that has made no more events on a barrier than a thread before
its event there has not exited (per role: a lane exits after all its barrier events). -/
@[expose] def BarNoExit (L : Launch) (X : Execution) : Prop :=
  ∀ {g y j pc id : Nat} {cnt : Option Nat} {m : BarMode}, g < L.threads → y < L.threads →
    y / L.block = g / L.block → BarGroup id (warpOf L y) →
    X.get (g, j) = some ⟨pc, .bar id cnt m⟩ →
    (X.tr y).countP (Execution.isBarId id) ≤ barOrd X g j id →
    ∀ k pc', X.get (y, k) ≠ some ⟨pc', .exit⟩

theorem isBarId_bar {pc id : Nat} {cnt : Option Nat} {m : BarMode} :
    Execution.isBarId id ⟨pc, .bar id cnt m⟩ = true := by
  simp [Execution.isBarId]

/-- **`BarWaitFacts.lag_sync`.** -/
theorem _root_.PTX.Kernels.FlashAttn4Fwd.Proof.BarWaitFacts_lag_sync (hs : BarSched L X)
    (hmem : BarMember L X) (hne : BarNoExit L X) :
    ∀ {g y j pc id : Nat} {cnt : Option Nat} {d : ThreadD},
      g < L.threads → y < L.threads → y / L.block = g / L.block → BarGroup id (warpOf L y) →
      X.get (g, j) = some ⟨pc, .bar id cnt .sync⟩ → St L X g j = some (some d) →
      (X.tr y).countP (Execution.isBarId id) ≤ barOrd X g j id →
        (∀ k pc', X.get (y, k) ≠ some ⟨pc', .exit⟩) ∧ endTime L X y ≤ stateTime L g d := by
  intro g y j pc id cnt d hg hy hc hG he hσ hcnt
  obtain ⟨S, hS⟩ := hs id
  refine ⟨hne hg hy hc hG he hcnt, ?_⟩
  rw [show stateTime L g d = _ from hS.sched.atEv hg (hmem hg he) hσ he isBarId_bar]
  exact (V5.Progress.threadTime_le_sched hS.sched hy hG).trans
    ((V5.Progress.sched_le hS.sched.mono _ hcnt).trans (hS.sync hg hy hc hG he hσ))

/-- **`BarWaitFacts.lag_warp`.** -/
theorem _root_.PTX.Kernels.FlashAttn4Fwd.Proof.BarWaitFacts_lag_warp (hs : BarSched L X)
    (hmem : BarMember L X) (hne : BarNoExit L X) :
    ∀ {g y j pc id : Nat} {cnt : Option Nat} {m : BarMode} {d : ThreadD},
      g < L.threads → y < L.threads → SameWarp L g y →
      X.get (g, j) = some ⟨pc, .bar id cnt m⟩ → St L X g j = some (some d) →
      (X.tr y).countP (Execution.isBarId id) ≤ barOrd X g j id →
        (∀ k pc', X.get (y, k) ≠ some ⟨pc', .exit⟩) ∧ endTime L X y ≤ stateTime L g d := by
  intro g y j pc id cnt m d hg hy hw he hσ hcnt
  obtain ⟨S, hS⟩ := hs id
  have hG := hmem hg he
  have hwe : warpOf L y = warpOf L g := hw.2.symm
  have hc : y / L.block = g / L.block := hw.1.2.2.symm
  have hGy : BarGroup id (warpOf L y) := hwe ▸ hG
  exact ⟨hne hg hy hc hGy he hcnt,
    V5.Progress.lag_of_sched hS.sched hg hy hG hGy (warpKey_eq hw).symm hσ he isBarId_bar hcnt⟩

/-- After a warp-collective `tcgen05` event the machine continues at a later state or has stopped
(per role: the site after each such site is timed later; the correction stops at a load's wait
whose chunk its products reject). -/
@[expose] def TcStepUp (L : Launch) (X : Execution) : Prop :=
  ∀ {g j k : Nat} {d : ThreadD}, g < L.threads → X.TcK (g, j) k →
    St L X g j = some (some d) →
      (∃ d', St L X g (j + 1) = some (some d') ∧ stateTime L g d < stateTime L g d') ∨
        St L X g (j + 1) = none

/-- After a named-barrier event the machine continues at a later state or has stopped (per role;
the softmax after `gen` may stop). -/
@[expose] def BarStepUp (L : Launch) (X : Execution) : Prop :=
  ∀ {g j pc id : Nat} {cnt : Option Nat} {m : BarMode} {d : ThreadD}, g < L.threads →
    X.get (g, j) = some ⟨pc, .bar id cnt m⟩ → St L X g j = some (some d) →
      (∃ d', St L X g (j + 1) = some (some d') ∧ stateTime L g d < stateTime L g d') ∨
        St L X g (j + 1) = none

/-- **`TcWaitFacts`** from the schedule and the step's time. -/
theorem _root_.PTX.Kernels.FlashAttn4Fwd.Proof.tcWaitFacts (hs : TcSched L X)
    (hu : TcStepUp L X) : TcWaitFacts L X where
  lag := TcWaitFacts_lag hs
  after := hu

/-- **`TmemWaitFacts`** from the schedule. -/
theorem _root_.PTX.Kernels.FlashAttn4Fwd.Proof.tmemWaitFacts (hs : TmemSched L X)
    (hwarp : ∀ {g j pc grp dst act}, g < L.threads →
      X.get (g, j) = some ⟨pc, .tc (.resource grp dst act)⟩ → warpOf L g = 12) :
    TmemWaitFacts L X where
  lag := TmemWaitFacts_lag hs hwarp

/-- **`BarWaitFacts`** from the schedules, the participants and the steps' times. -/
theorem _root_.PTX.Kernels.FlashAttn4Fwd.Proof.barWaitFacts (hs : BarSched L X)
    (hmem : BarMember L X) (hne : BarNoExit L X) (hu : BarStepUp L X) : BarWaitFacts L X where
  after := hu
  lag_warp := BarWaitFacts_lag_warp hs hmem hne
  lag_sync := BarWaitFacts_lag_sync hs hmem hne

end
end PTX.Kernels.FlashAttn4Fwd.Proof.Cross

-- ===== from FactsMachine =====
/-! # Where the machines stop (fields `ub_stop`, `stop_cause` of `TcFacts`)

* **Undefined behaviour.** An undefined-behaviour event fires only from an undefined-behaviour
  template (`fires_ub`), so when no site of a thread's machine has one (`Code.TmplOk`), every such
  event comes after the machine stopped (`ub_after_stop`). `TcFacts_ub_stop` takes that fact of
  each role's sites as its premise (`SitesTmplOk`).
* **Stops.** In a followed execution (`V5.Frame.Tracked`) the state after an event is never
  `some none`; it is `none` only when the role's successor function rejects the event at a
  followed state. `TcFacts_stop_cause` reduces the field to that fact of each role's successor
  function (`NextStopsAtExitOrBadRead`): every event the machine rejects is the thread's exit or
  comes after a read the machine does not follow.

Both premises are per-site facts of the role machines (one per role package); they are
stated here as the functions' facts and listed in the assembly. -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof.Cross
open PTX PTX.Proof PTX.Flow PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}

/-- No site of any thread's machine has an undefined-behaviour template (per role: the
prologue's, the loader's, the MMA warp's, the store warp's, the softmax and correction warps'
and the idle warp's sites). -/
@[expose] def SitesTmplOk (L : Launch) : Prop := ∀ g < L.threads, (code L g).TmplOk

/-- **Undefined behaviour fires only after the thread's machine stopped.** -/
theorem _root_.PTX.Kernels.FlashAttn4Fwd.Proof.TcFacts_ub_stop (hpre : Pre P L mem0)
    (hX : Consistent L kernel asms mem0 X) (_ht : V5.Frame.Tracked (code L) X)
    (hok : SitesTmplOk L) :
    ∀ {g k pc : Nat} {f : Fault}, g < L.threads → X.get (g, k) = some ⟨pc, .ub f⟩ →
      St L X g k = none ∨ St L X g k = some none := by
  intro g k pc f hg he
  exact .inl (ub_after_stop (fun _ hg => sound hpre hg) hX _ht (hok g hg) he)

/-- The role machines' successor functions reject an event at a followed state only when it is
the thread's exit or comes after a read the machine does not follow. -/
@[expose] def NextStopsAtExitOrBadRead (L : Launch) (X : Execution) : Prop :=
  ∀ {g i : Nat} {d : ThreadD} {e : Event}, g < L.threads → St L X g i = some (some d) →
    X.get (g, i) = some e → (code L g).next d e = none →
      (∃ pc, e = ⟨pc, .exit⟩) ∨ ∃ j ≤ i, BadRead L X g j

/-- **A machine stops only at its exit or after a read it does not follow.** -/
theorem _root_.PTX.Kernels.FlashAttn4Fwd.Proof.TcFacts_stop_cause (_hpre : Pre P L mem0)
    (_hX : Consistent L kernel asms mem0 X) (ht : V5.Frame.Tracked (code L) X)
    (hnext : NextStopsAtExitOrBadRead L X) :
    ∀ {g i : Nat} {d : ThreadD}, g < L.threads → St L X g i = some (some d) →
      (St L X g (i + 1) = none ∨ St L X g (i + 1) = some none) →
      (∃ pc, X.get (g, i) = some ⟨pc, .exit⟩) ∨ ∃ j ≤ i, BadRead L X g j := by
  intro g i d hg hσ hst
  rcases hst with hst | hst
  · cases he : (X.tr g)[i]? with
    | none =>
      have hle : (X.tr g).length ≤ i := by
        by_contra h
        rw [List.getElem?_eq_getElem (by omega)] at he
        cases he
      have h1 : St L X g (i + 1) = St L X g i := by
        unfold St
        rw [V5.Frame.stateAt_of_le (by omega), V5.Frame.stateAt_of_le hle]
      rw [h1, hσ] at hst
      cases hst
    | some e =>
      have hσ' : V5.Frame.stateAt (code L) X g i = some (some d) := hσ
      have h1 : St L X g (i + 1) = (code L g).next d e := by
        unfold St
        rw [V5.Frame.stateAt_succ he, hσ']
        rfl
      rcases hnext hg hσ he (h1 ▸ hst) with ⟨pc, rfl⟩ | hb
      · exact .inl ⟨pc, he⟩
      · exact .inr hb
  · exact absurd hst (ht g (i + 1) hg)

end
end PTX.Kernels.FlashAttn4Fwd.Proof.Cross

-- ===== from FactsFire =====
/-! # A thread fires the event of its site's kind (`NextFacts.fire`)

The instruction at each site is one its kind accepts (`kindOp`, decided site by site for every
role: `site_kindOp`). A thread whose run ends in a state of its machine reaches, by local steps, a
concrete state of it whose template is the event of the instruction at its site (`V5.Frame.end_at`):
undefined behaviour or an event of the instruction's class (`eventTmpl_opTmpl`, with the
`tcgen05.st` and `tcgen05.wait::st` templates here), so of the site's kind (`kindTmpl_of`). The
allocation instruction fires the request at the MMA warp's allocation site (sub-step 0) and the
store of its address at the write site (sub-step 1) (`alloc_site`). -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof.Cross
open PTX PTX.Proof PTX.Flow PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section
set_option maxRecDepth 100000

/-- Decide a fact of each site with the kernel, its parameters reverted. -/
macro "site_decide_k" : tactic => `(tactic| (
  all_goals (try cases ‹Loader.UseK›)
  all_goals (try cases ‹Correction.Gen›)
  all_goals (repeat' (first | revert ‹Fin _› | revert ‹Bool›))
  all_goals decide +kernel))

/-- The instructions at a site of each kind. -/
@[expose] def kindOp : NextKind → Op → Bool
  | .wait, .mbarWait .. => true
  | .warp, .warp ⟨.shfl _, _, _, _, _⟩ | .warp, .warp ⟨.elect, _, _, _, _⟩
  | .warp, .warp ⟨.barWarp, _, _, _, _⟩ | .warp, .warp ⟨.vote .ballot _, _, _, _, _⟩ => true
  | .cluster, .cluster _ => true
  | .bar, .barSync .. | .bar, .barSyncN .. | .bar, .barArrive .. => true
  | .reg, .setMaxReg .. => true
  | .tmem, .tcAlloc .. | .tmem, .tcDealloc .. | .tmem, .tcRelinquish .. => true
  | .init, .mbarInit .. => true
  | .arrive, .mbarArrive .. => true
  | .tensorLoad, .cpTensor .. => true
  | .tensorStore, .cpTensorStore .. => true
  | .mma, .tcMma .. => true
  | .commit, .tcCommit .. => true
  | .bulkWait, .bulkWait .. => true
  | .tcLoad, .tcLd .. | .tcLoad, .tcWaitLd => true
  | .tcStore, .tcSt .. | .tcStore, .tcWaitSt => true
  | .read, .mem a => a.kind == .load && a.space != some .param && !a.nc &&
      (a.sem == .weak || a.sem == .acquire)
  | .quiet, .fence (.proxy (.async (some (.shared .cta))) none none) | .quiet, .fenceMbarInit
  | .quiet, .bulkCommit => true
  | .store, .mem a => a.kind == .store && a.sem == .weak
  | .allocStore, .tcAlloc .. => true
  | .exit, .ret | .exit, .exit => true
  | _, _ => false

/-- Whether the instruction at `pc` is one kind `k` accepts. -/
@[expose] def siteOk (k : NextKind) (pc : Nat) : Bool :=
  (kernel.code[pc]?).any fun ins => kindOp k ins.op

theorem prologue_sites (s : Prologue.Site) : siteOk (prologueKind s) s.pc = true := by
  cases s <;> site_decide_k

theorem idle_sites (s : Idle.Site) : siteOk (idleKind s) s.pc = true := by
  cases s <;> site_decide_k

theorem loader_sites (s : Loader.Site) : siteOk (loaderKind s) s.pc = true := by
  cases s <;> site_decide_k

theorem mma_sites (s : Mma.Site) : siteOk (mmaKind s) s.pc = true := by
  cases s <;> site_decide_k

theorem store_sites (s : Store.Site) : siteOk (storeKind s) s.pc = true := by
  cases s <;> site_decide_k

theorem softmax_sites (s : Softmax.Site) : siteOk (softmaxKind s) s.pc = true := by
  cases s <;> site_decide_k

private theorem corr_sites_fst_0 (j : Fin 8) (h : Fin 2) (el : Fin 4) :
    siteOk (corrKind (.fst 0 j h el)) (Correction.Site.fst 0 j h el).pc = true := by
  site_decide_k

private theorem corr_sites_fst_1 (j : Fin 8) (h : Fin 2) (el : Fin 4) :
    siteOk (corrKind (.fst 1 j h el)) (Correction.Site.fst 1 j h el).pc = true := by
  site_decide_k

theorem corr_sites (s : Correction.Site) : siteOk (corrKind s) s.pc = true := by
  cases s with
  | fst st j h el =>
    fin_cases st
    · exact corr_sites_fst_0 j h el
    · exact corr_sites_fst_1 j h el
  | _ => site_decide_k

/-- **The instruction at a state's site is one its kind accepts.** -/
theorem site_kindOp {L : Launch} {g : Nat} (d : ThreadD) {ins : Instr}
    (hc : kernel.code[(code L g).pc d]? = some ins) : kindOp (nextKind d) ins.op = true := by
  have h : siteOk (nextKind d) ((code L g).pc d) = true := by
    rcases d with p | (s | l | m | s | s | c)
    · exact prologue_sites p.site
    · exact idle_sites s.site
    · exact loader_sites l.site
    · exact mma_sites m.site
    · exact store_sites s.site
    · exact softmax_sites s.site
    · exact corr_sites c.site
  simpa [siteOk, hc] using h

/-- The allocation instruction. -/
@[expose] def allocOp : Op → Bool
  | .tcAlloc .. => true
  | _ => false

theorem not_alloc_of {k : NextKind} {op : Op} (hk : kindOp k op = true)
    (hne : k ≠ .tmem) (hne' : k ≠ .allocStore) : allocOp op = false := by
  cases k <;> cases op <;> simp_all [kindOp, allocOp]

/-- **The allocation instruction is at the MMA warp's allocation and write sites only.** -/
theorem alloc_site {L : Launch} {g : Nat} {d : ThreadD} {ins : Instr}
    (hc : kernel.code[(code L g).pc d]? = some ins) (ha : allocOp ins.op = true) :
    ∃ m : Mma.D, d = .inr (.mma m) ∧ (m.site = .alloc ∨ m.site = .allocWrite) := by
  have hk := site_kindOp d hc
  have hkind : nextKind d = .tmem ∨ nextKind d = .allocStore := by
    by_contra h
    push Not at h
    rw [not_alloc_of hk h.1 h.2] at ha
    cases ha
  rcases d with p | (s | l | m | s | s | c)
  · obtain ⟨s⟩ := p
    cases s <;> simp [nextKind, prologueKind] at hkind
  · obtain ⟨s⟩ := s
    cases s <;> simp [nextKind, idleKind] at hkind
  · cases hs : l.site <;> simp [nextKind, loaderKind, hs] at hkind
  · -- relinquish and deallocation sites are `tcRelinquish` and `tcDealloc`
    refine ⟨m, rfl, ?_⟩
    have hc' : kernel.code[m.site.pc]? = some ins := hc
    cases hs : m.site <;> simp [nextKind, mmaKind, hs] at hkind
    all_goals (try simp)
    · have hx : (kernel.code[Ref.Sites.tmemRelinquish_0]?).all (fun i => !allocOp i.op) = true := by
        decide +kernel
      simp [hs, Mma.Site.pc] at hc'
      simp [hc', ha] at hx
    · have hx : (kernel.code[Ref.Sites.tmemDealloc_0]?).all (fun i => !allocOp i.op) = true := by
        decide +kernel
      simp [hs, Mma.Site.pc] at hc'
      simp [hc', ha] at hx
  · cases hs : s.site <;> simp [nextKind, storeKind, hs] at hkind
  · cases hs : s.site <;> simp [nextKind, softmaxKind, hs] at hkind
  · cases hs : c.site <;> simp [nextKind, corrKind, hs] at hkind

/-- The `tcgen05.st` template: undefined behaviour or the store. -/
theorem eventTmpl_tcSt {A : List Assumption} {L : Launch} {g : Nat} {t : TState} {ta : Nat}
    {ss : List Opnd} {sh : TcShape} (hwait : A.any (·.tcStWaitLd t.pc) = false := by v5_hooks_off) :
    (∃ f, eventTmpl A L g t (.tcSt ta ss sh) = .ub f) ∨
      ∃ a vs u, eventTmpl A L g t (.tcSt ta ss sh) = .tc (.st a vs sh) u := by
  rw [eventTmpl_tcSt_noWait hwait]
  simp only [tcTmpl, bind, Except.bind, pure, Except.pure, throw, throwThe,
    MonadExceptOf.throw]
  repeat' (first | split | simp [ofExec] | simp_all)

/-- The `tcgen05.wait::st` template: undefined behaviour or the wait. -/
theorem eventTmpl_tcWaitSt {A : List Assumption} {L : Launch} {g : Nat} {t : TState} :
    (∃ f, eventTmpl A L g t .tcWaitSt = .ub f) ∨
      ∃ u, eventTmpl A L g t .tcWaitSt = .tc .waitSt u := by
  simp only [eventTmpl, tcTmpl, bind, Except.bind, pure, Except.pure, throw, throwThe,
    MonadExceptOf.throw]
  repeat' (first | split | simp [ofExec])

/-- The fence a quiet site accepts is `fence.proxy.async.shared::cta`. -/
theorem kindOp_quiet_fence {f : FenceInstr} (h : kindOp .quiet (.fence f) = true) :
    f = .proxy (.async (some (.shared .cta))) none none := by
  revert h
  unfold kindOp
  split <;> simp_all

/-- **The template at a concrete state of a machine state is undefined behaviour or of the
state's kind.** -/
theorem tmpl_kind {L : Launch} {g : Nat} {d : ThreadD} {t1 : TState} {ins : Instr}
    (hat : (code L g).AtD d t1) (hc : kernel.code[(code L g).pc d]? = some ins) :
    (∃ f, eventTmpl asms L g t1 ins.op = .ub f) ∨
      KindTmpl (nextKind d) (eventTmpl asms L g t1 ins.op) := by
  have hk := site_kindOp d hc
  generalize hop : ins.op = op at hk
  by_cases ha : allocOp op = true
  · obtain ⟨m, rfl, hs⟩ := alloc_site hc (hop ▸ ha)
    cases op <;> simp only [allocOp, Bool.false_eq_true] at ha
    rename_i grp b o nc
    have hsub : t1.sub = m.site.sub := hat.2.1
    rcases hs with hs | hs
    · have h := tmemTmpl_alloc (A := asms) (L := L) (g := g) (group := grp) (base := b) (off := o)
        (nc := nc) (t := t1) (by rw [hsub, hs]; rfl)
      rcases eventTmpl_opTmpl (A := asms) (L := L) (g := g) (t := t1)
        (.tcAlloc grp b o nc) with hub | hev
      · exact .inl hub
      · right
        simp only [nextKind, mmaKind, hs]
        rcases hev with ⟨grp', dst, n, u, hm⟩ | ⟨dst, u, hm⟩
        · exact ⟨grp', some dst, .alloc n, u, hm⟩
        · rw [hm] at h; exact h.elim
    · rcases eventTmpl_opTmpl (A := asms) (L := L) (g := g) (t := t1)
        (.tcAlloc grp b o nc) with hub | hev
      · exact .inl hub
      · right
        simp only [nextKind, mmaKind, hs]
        rcases hev with ⟨grp', dst, n, u, hm⟩ | ⟨dst, u, hm⟩
        · exact absurd rfl (eventTmpl_alloc_sub (A := asms) (L := L) (g := g) (t := t1)
            (group := grp) (base := b) (off := o) (nc := nc) (by rw [hsub, hs]; decide)
            (pc := 0) (e := ⟨0, .tc (.resource grp' (some dst) (.alloc n))⟩) (o := some u)
            (by rw [hm]; simp [Fires]) grp' (some dst) (.alloc n))
        · exact ⟨dst, u, hm⟩
  · rcases eventTmpl_opTmpl (A := asms) (L := L) (g := g) (t := t1) op with hub | hev
    · exact .inl hub
    generalize nextKind d = k at hk ⊢
    cases k <;> cases op <;> simp only [kindOp, allocOp, Bool.false_eq_true] at hk ha
    case tcStore.tcSt ta ss sh =>
      rcases eventTmpl_tcSt (A := asms) (L := L) (g := g) (t := t1) (ta := ta) (ss := ss)
        (sh := sh) with h | ⟨a, vs, u, h⟩
      · exact .inl h
      · exact .inr (.inl ⟨a, vs, sh, u, h⟩)
    case tcStore.tcWaitSt =>
      rcases eventTmpl_tcWaitSt (A := asms) (L := L) (g := g) (t := t1) with h | ⟨u, h⟩
      · exact .inl h
      · exact .inr (.inr ⟨u, h⟩)
    case read.mem a =>
      simp only [Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, Bool.not_eq_eq_eq_not,
        Bool.not_true] at hk
      obtain ⟨⟨⟨hk1, -⟩, hnc⟩, hsem⟩ := hk
      simp only [OpEv, hk1, hnc] at hev
      rcases hsem with hs | hs <;> simp only [hs] at hev
      · obtain ⟨r, k, h, -⟩ := hev
        exact .inr ⟨r, k, h⟩
      · exact .inr hev
    case store.mem a =>
      simp only [Bool.and_eq_true, beq_iff_eq] at hk
      simp only [OpEv, hk.1, hk.2] at hev
      exact .inr hev
    case warp.warp w =>
      rcases w with ⟨kind, ty, dsts, srcs, mask⟩
      cases kind <;> (try cases ‹VoteMode›) <;> simp only [Bool.false_eq_true] at hk <;>
        simp only [OpEv] at hev
      · exact .inr (.inl hev)
      · exact .inr (.inr (.inr (.inr hev)))
      · exact .inr (.inr (.inl hev))
      · exact .inr (.inr (.inr (.inl hev)))
    case tmem.tcDealloc =>
      obtain ⟨grp, act, u, h, -⟩ := hev
      exact .inr ⟨grp, none, act, u, h⟩
    case tmem.tcRelinquish =>
      obtain ⟨grp, act, u, h, -⟩ := hev
      exact .inr ⟨grp, none, act, u, h⟩
    case bar.barSync =>
      obtain ⟨id, u, c, h⟩ := hev
      exact .inr ⟨id, u, c, _, h⟩
    case bar.barSyncN =>
      obtain ⟨id, u, c, h⟩ := hev
      exact .inr ⟨id, u, c, _, h⟩
    case bar.barArrive =>
      obtain ⟨id, u, c, h⟩ := hev
      exact .inr ⟨id, u, c, _, h⟩
    case quiet.fence f =>
      obtain rfl := kindOp_quiet_fence hk
      exact .inr (.inl (by simpa [OpEv] using hev))
    case tmem.tcAlloc => exact absurd ha (by simp)
    case allocStore.tcAlloc => exact absurd ha (by simp)
    all_goals right
    all_goals simp only [KindTmpl]
    all_goals first
      | exact hev
      | exact .inr hev
      | exact .inr (.inl hev)
      | exact .inr (.inr hev)
      | exact ⟨_, hev⟩

/-- **A thread whose run ends in a machine state fires the event of its site's kind.** -/
theorem _root_.PTX.Kernels.FlashAttn4Fwd.Proof.NextFacts_fire {P : Params} {L : Launch}
    {mem0 : Mem0} {X : Execution} (hpre : Pre P L mem0) :
    ∀ {g : Nat} {d : ThreadD} {t : TState}, g < L.threads →
      V5.Frame.stateAt (code L) X g (X.tr g).length = some (some d) →
      Run kernel asms L g {} (X.tr g) (some t) → ∃ t1 m,
        Relation.ReflTransGen (Tau kernel asms L g) t t1 ∧ (code L g).AtD d t1 ∧
        out kernel asms L g t1 = .ev m ∧ ((∃ f, m = .ub f) ∨ KindTmpl (nextKind d) m) := by
  intro g d t hg hσ hr
  obtain ⟨t1, ins, hl, hat, -, hc, hout⟩ :=
    V5.Frame.end_at (C := code L) (fun _ hg => sound hpre hg) hg hr hσ (.inl rfl)
  exact ⟨t1, _, hl, hat, hout, tmpl_kind hat hc⟩

end
end PTX.Kernels.FlashAttn4Fwd.Proof.Cross

-- ===== from FactsScheduleRoles =====
/-! # The item count of the roles

Every role walks its cluster's items `0, 1, …` while they are below the item count `Work.T L g`
(`items` of the softmax and correction warps, the loop test `work … < totOf` of the MMA warp are
the same count): an item below the count passes the loop test (`Work.workOf_lt`,
`Work.mma_work_lt`). -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof
open PTX PTX.Proof PTX.Flow PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section

variable {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat}

/-! ### The item count -/

/-- Every item below the count passed the loop test. -/
theorem Work.workOf_lt (hpre : Pre P L mem0) {i : Nat} (h : i < Work.T L g) :
    workOf L g i < totOf L := by
  rw [Work.totOf_eq' hpre]
  exact (Work.lt_T_iff hpre).mp h

/-- The MMA warp's loop test is the count. -/
theorem Work.mma_work_lt (hpre : Pre P L mem0) {i : Nat} :
    Mma.work L g i < totOf L ↔ i < Work.T L g := by
  rw [Work.totOf_eq' hpre, Work.lt_T_iff hpre]
  rfl

theorem Correction.items_eq (L : Launch) (g : Nat) : Correction.items L g = Work.T L g := rfl

end
end PTX.Kernels.FlashAttn4Fwd.Proof

-- ===== from FactsSchedule =====
/-! # The exit sites of the roles

A role state at the exit's position is its role's exit site. -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof
open PTX PTX.Proof PTX.Flow PTX.V5 PTX.V5.Core PTX.V5.Domain

theorem Facts.store_site_ret (s : Store.Site) (h : s.pc ∈ [Ref.Sites.exit_0]) : s = .exit := by
  cases s <;> first | rfl | (exfalso; revert h; site_decide)

theorem Facts.mma_site_ret (s : Mma.Site) (h : s.pc ∈ [Ref.Sites.exit_0]) : s = .exit := by
  cases s <;> first | rfl | (exfalso; revert h; site_decide)

theorem Facts.soft_site_ret (s : Softmax.Site) (h : s.pc ∈ [Ref.Sites.exit_0]) : s = .exit := by
  cases s <;> first | rfl | (exfalso; revert h; site_decide)

theorem Facts.corr_site_ret (s : Correction.Site) (h : s.pc ∈ [Ref.Sites.exit_0]) : s = .exit := by
  cases s <;> first | rfl | (exfalso; revert h; site_decide)

end PTX.Kernels.FlashAttn4Fwd.Proof

-- ===== from FactsLags =====
/-! # Producer lag: from a state bound to `Lags`

A producer `y` lags a waiter `g` (`Lags`) when it has not exited and its current time is earlier
than the waiter's state. Both follow from one bound on the producer's states: every state with
the producer's run invariant (`roleJ`), its machine's invariant and fewer than `N` producing
events before it is no later than `B` and is not at the exit (`lags_of`). The exit is fired from
a state at the exit's position, with the producing events before it; the current time is the
time of the state at the trace's end, or one more than that of the state before the last event
when the machine stopped there.

The state at the trace's end has the run invariant and the machine's invariant (`end_state`) when
the execution has no undefined behaviour: the thread's run then continues after its last event
(an exit leaves no state: every role stops at its exit, `next_exit_pc`), so the last event was
fired from a followed state and the run ends at a concrete state of the end state.

Without that premise the bound does not reach the end state: a correction thread whose credit
arrival is undefined behaviour ends its run there, and its machine, which moves past a credit
site on any event, is at the next site (`afterTrip`), later than the softmax poll waiting for
that credit. `Lags` therefore assumes `¬ HasUb X`; `lags_of` proves its conclusion
(`LagsOk`) under it. -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof
open PTX PTX.Proof PTX.Flow PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section
set_option maxRecDepth 100000

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}

namespace Lag

/-- The conclusion of `Lags` in an execution without undefined behaviour. -/
abbrev LagsOk (L : Launch) (X : Execution) (y g : Nat) (d : ThreadD) : Prop :=
  (∀ k pc, X.get (y, k) ≠ some ⟨pc, .exit⟩) ∧ endTime L X y < stateTime L g d

/-- **Every machine stops at its exit**: a state at the exit's position has no successor. -/
theorem next_exit_pc {g : Nat} {d : ThreadD} {e : Event} (h : (code L g).pc d = Ref.Sites.exit_0) :
    (code L g).next d e = none := by
  rcases d with p | r
  · exact absurd h (Prologue.site_ne_exit p.site)
  · cases r with
    | idle s =>
      obtain ⟨site⟩ := s
      cases site
      · exfalso
        change Idle.Site.pc .setMaxReg = Ref.Sites.exit_0 at h
        revert h; site_decide
      · rfl
    | loader l =>
      have hs := Loader.site_exit l.site h
      cases l; simp only at hs; subst hs; rfl
    | mma m =>
      have hs := Mma.site_exit m.site h
      cases m; simp only at hs; subst hs; rfl
    | store s =>
      have hs := Facts.store_site_ret s.site (List.mem_singleton.mpr h)
      cases s; simp only at hs; subst hs; rfl
    | softmax s =>
      have hs := Facts.soft_site_ret s.site (List.mem_singleton.mpr h)
      cases s; simp only at hs; subst hs; rfl
    | corr c =>
      have hs := Facts.corr_site_ret c.site (List.mem_singleton.mpr h)
      cases c; simp only at hs; subst hs; rfl

theorem fin6_cases (x : Fin 6) : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 := by
  fin_cases x <;> simp

/-- A count of `m` per item plus a position is below another such count, whose position is at
most `m`, when its item is earlier, or the same with an earlier position. -/
theorem mul_add_lt {m a b x y : Nat} (hy : y ≤ m) (h : m * a + x < m * b + y) :
    a < b ∨ a = b ∧ x < y := by
  rcases Nat.lt_trichotomy a b with h1 | rfl | h1
  · exact .inl h1
  · exact .inr ⟨rfl, by omega⟩
  · exfalso
    have : m * (b + 1) ≤ m * a := Nat.mul_le_mul_left _ h1
    rw [Nat.mul_succ] at this
    omega

/-! ### The order of the slot times -/

open Progress in
/-- A time in an earlier item, an earlier slot, or at an offset no later is no later. -/
theorem slotTime_le {n i s o i' s' o' : Nat} (hs : s ≤ n) (ho : o < Time.span)
    (h : i < i' ∨ i = i' ∧ (s < s' ∨ s = s' ∧ o ≤ o')) :
    Time.slotTime n i s o ≤ Time.slotTime n i' s' o' := by
  unfold Time.slotTime Time.gslot
  rcases h with h | ⟨rfl, h⟩
  · have h1 : (i + 1) * (n + 1) ≤ i' * (n + 1) := Nat.mul_le_mul_right _ h
    rw [Nat.succ_mul] at h1
    have h2 : Time.span * (i * (n + 1) + s + 1) ≤ Time.span * (i' * (n + 1) + s') :=
      Nat.mul_le_mul_left _ (by omega)
    rw [Nat.mul_succ] at h2
    omega
  · simp only [Time.span] at ho ⊢
    omega

open Progress in
/-- One more than a time in an earlier item, an earlier slot, or at an earlier offset is no
later. -/
theorem slotTime_succ_le {n i s o i' s' o' : Nat} (hs : s ≤ n) (ho : o + 1 < Time.span)
    (h : i < i' ∨ i = i' ∧ (s < s' ∨ s = s' ∧ o + 1 ≤ o')) :
    Time.slotTime n i s o + 1 ≤ Time.slotTime n i' s' o' :=
  slotTime_le (o := o + 1) hs ho h

open Progress in
theorem slotTime_add (n i s o k : Nat) :
    Time.slotTime n i s (o + k) = Time.slotTime n i s o + k := by
  unfold Time.slotTime; omega

open Progress in
/-- One more than a time is earlier than a time in a later item, a later slot, or at least two
offsets later. -/
theorem slotTime_lt {n i s o i' s' o' : Nat} (hs : s ≤ n) (ho : o + 2 < Time.span)
    (h : i < i' ∨ i = i' ∧ (s < s' ∨ s = s' ∧ o + 2 ≤ o')) :
    Time.slotTime n i s o + 1 < Time.slotTime n i' s' o' := by
  have := slotTime_le (o := o + 2) hs ho h
  rw [slotTime_add] at this
  omega

open Progress in
theorem le_slotTime_of {x n i s o : Nat} (h : x ≤ Time.base + o) : x ≤ Time.slotTime n i s o := by
  unfold Time.slotTime; omega

open Progress in
/-- Every fixed time is before every slot. -/
theorem fixed_le_slotTime {x n i s o : Nat} (h : x ≤ Time.base) : x ≤ Time.slotTime n i s o := by
  unfold Time.slotTime; omega

variable (hpre : Pre P L mem0) (hX : Consistent L kernel asms mem0 X)
  (ht : V5.Frame.Tracked (code L) X)
include hpre hX ht

omit ht in
/-- An exit event fires from a state at the exit's position. -/
theorem exit_pc {g k pc : Nat} {d : ThreadD} (he : X.get (g, k) = some ⟨pc, .exit⟩)
    (hσ : St L X g k = some (some d)) : (code L g).pc d = Ref.Sites.exit_0 := by
  obtain ⟨t, ins, o, -, -, hc, hf⟩ :=
    V5.Frame.fired_site (C := code L) (fun _ hg => sound hpre hg) hX he hσ (.inl rfl)
  have hret : retOp ins.op = true := retOp_of_fires hf rfl
  exact List.mem_singleton.mp (OpPcsFast.mem kernel_ret_pcs hc hret)

/-- **The state at the trace's end** of a thread of an execution without undefined behaviour has
the roles' run invariant and the machine's invariant. -/
theorem end_state (hub : ¬ HasUb X) {g : Nat} {d : ThreadD} (hg : g < L.threads)
    (hσ : St L X g (X.tr g).length = some (some d)) :
    roleJ L g d (X.tr g) ∧ (code L g).inv d := by
  have hC : ∀ g < L.threads, (code L g).Sound := fun _ hg => sound hpre hg
  -- the last event, if any, continues the run
  have hlast : ∀ (hl : 0 < (X.tr g).length), ∃ d0 t ins u,
      St L X g ((X.tr g).length - 1) = some (some d0) ∧ (code L g).AtD d0 t ∧
      (code L g).inv d0 ∧ kernel.code[(code L g).pc d0]? = some ins ∧
      Fires ((code L g).pc d0) (eventTmpl asms L g t ins.op) (X.tr g)[(X.tr g).length - 1]
        (some u) ∧ (code L g).next d0 (X.tr g)[(X.tr g).length - 1] = some (some d) := by
    intro hl
    have hk : (X.tr g).length - 1 < (X.tr g).length := by omega
    have hget : X.get (g, (X.tr g).length - 1) = some (X.tr g)[(X.tr g).length - 1] :=
      List.getElem?_eq_getElem hk
    obtain ⟨d0, hσ0⟩ := V5.Frame.stateAt_live (C := code L) ht hg hσ (Nat.sub_le _ 1)
    have hsucc := V5.Frame.stateAt_succ (C := code L) (X := X) (g := g) (k := (X.tr g).length - 1)
      hget
    rw [Nat.sub_add_cancel hl, hσ0] at hsucc
    change St L X g (X.tr g).length = (code L g).next d0 _ at hsucc
    rw [hσ] at hsucc
    obtain ⟨t, ins, o, hat, hinv, hc, hf⟩ := V5.Frame.fired_site hC hX hget hσ0 (.inl rfl)
    cases o with
    | some u => exact ⟨d0, t, ins, u, hσ0, hat, hinv, hc, hf, hsucc.symm⟩
    | none =>
      exfalso
      rcases fires_none_ends hf with ⟨f, hk'⟩ | hk'
      · apply hub
        refine ⟨(g, (X.tr g).length - 1), (X.tr g)[(X.tr g).length - 1].pc, f, ?_⟩
        rw [hget, ← hk']
      · have hget' : X.get (g, (X.tr g).length - 1) =
            some ⟨(X.tr g)[(X.tr g).length - 1].pc, .exit⟩ := by rw [hget, ← hk']
        rw [next_exit_pc (exit_pc hpre hX hget' hσ0)] at hsucc
        cases hsucc
  refine ⟨?_, ?_⟩
  · by_cases hl : (X.tr g).length = 0
    · have h0 : X.tr g = [] := List.length_eq_zero_iff.mp hl
      have hi : St L X g (X.tr g).length = some (some (code L g).init) := by
        rw [hl]; exact V5.Frame.stateAt_zero
      rw [hσ] at hi
      cases hi
      rw [h0]
      exact (roleJ_run hpre hg).init
    · obtain ⟨d0, t, ins, u, hσ0, hat, hinv, hc, hf, hn⟩ := hlast (by omega)
      have hJ := RunInv.holds hpre hX hg (roleJ_run hpre hg) (by omega) hσ0
      have h := (roleJ_run hpre hg).step hJ hat hinv hc hf hn
      rwa [← List.take_succ_eq_append_getElem (by omega), Nat.sub_add_cancel (by omega),
        List.take_length] at h
  · obtain ⟨o, hr⟩ := hX.thr g hg
    cases o with
    | some u =>
      obtain ⟨t', -, -, hinv⟩ := SiteMachine.end_site (hC g hg) hr
        (by rw [← V5.Frame.stateAt_end]; exact hσ) (.inl rfl)
      exact hinv
    | none =>
      exfalso
      obtain ⟨e, he, hk⟩ := run_ended_last hr
      have hl : 0 < (X.tr g).length := by
        cases h : X.tr g with
        | nil => rw [h] at he; cases he
        | cons _ _ => simp
      have hge : (X.tr g)[(X.tr g).length - 1] = e := by
        rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at he
        exact Option.some.inj he
      have hget : X.get (g, (X.tr g).length - 1) = some e := by
        rw [← hge]; exact List.getElem?_eq_getElem (Nat.sub_lt hl Nat.one_pos)
      obtain ⟨d0, t, ins, u, hσ0, -, -, -, -, hn⟩ := hlast hl
      rw [hge] at hn
      obtain ⟨pc, k⟩ := e
      rcases hk with ⟨f, hk⟩ | hk <;> simp only at hk <;> subst hk
      · exact hub ⟨_, pc, f, hget⟩
      · rw [next_exit_pc (exit_pc hpre hX hget hσ0)] at hn
        cases hn

/-- **Lag from a bound on the producer's states.** A producer `y` of an execution without
undefined behaviour with fewer than `N` events `p` lags `g` at `dg` when every state of `y`'s
machine (with the roles' run invariant, the machine's invariant and its warp's role) with fewer
than `N` events `p` before it is no later than `B`, below `stateTime L g dg - 1`, and not at the
exit's position. -/
theorem lags_of (hub : ¬ HasUb X) {y g : Nat} {dg : ThreadD} (hy : y < L.threads)
    (p : Event → Bool) (N B : Nat)
    (hb : ∀ d es, (∃ k, es = (X.tr y).take k) → roleJ L y d es → (code L y).inv d →
      (∀ r, d = .inr r → r.kind.Warp (warpOf L y)) → es.countP p < N →
        stateTime L y d ≤ B ∧ (code L y).pc d ≠ Ref.Sites.exit_0)
    (hlt : (X.tr y).countP p < N) (hB : B + 1 < stateTime L g dg) :
    LagsOk L X y g dg := by
  have hC : ∀ g < L.threads, (code L g).Sound := fun _ hg => sound hpre hg
  have htr := V5.Frame.trace (C := code L) hC hX hy
  have hwarp : ∀ k d, St L X y k = some (some d) →
      ∀ r, d = .inr r → r.kind.Warp (warpOf L y) := by
    intro k d hσ r hr
    subst hr
    exact role_warp_run hpre hy htr k r hσ
  have hpre_le : ∀ k, ((X.tr y).take k).countP p ≤ (X.tr y).countP p :=
    fun k => (List.take_sublist _ _).countP_le
  -- a state before an event
  have hbefore : ∀ k d, k < (X.tr y).length → St L X y k = some (some d) →
      stateTime L y d ≤ B ∧ (code L y).pc d ≠ Ref.Sites.exit_0 := by
    intro k d hk hσ
    have hget : X.get (y, k) = some (X.tr y)[k] := List.getElem?_eq_getElem hk
    obtain ⟨t, ins, o, -, hinv, -, -⟩ := V5.Frame.fired_site hC hX hget hσ (.inl rfl)
    exact hb d _ ⟨k, rfl⟩ (RunInv.holds hpre hX hy (roleJ_run hpre hy) hk hσ) hinv (hwarp k d hσ)
      (lt_of_le_of_lt (hpre_le k) hlt)
  refine ⟨fun k pc he => ?_, ?_⟩
  · obtain ⟨d, hσ⟩ := V5.Frame.event_state hC hX ht he (fun _ _ h => by cases h)
    have hk : k < (X.tr y).length := (List.getElem?_eq_some_iff.mp he).1
    exact (hbefore k d hk hσ).2 (exit_pc hpre hX he hσ)
  · unfold V5.Progress.threadTime; dsimp only [timed]
    split
    · rename_i d hσ
      obtain ⟨hJ, hinv⟩ := end_state hpre hX ht hub hy hσ
      have := (hb d _ ⟨_, List.take_length.symm⟩ hJ hinv (hwarp _ d hσ) hlt).1
      omega
    · omega
    · rename_i hσ
      split
      · rename_i d0 hσ0
        have hl : 0 < (X.tr y).length := by
          by_contra h0
          have h1 : V5.Frame.stateAt (code L) X y (X.tr y).length =
              some (some (code L y).init) := by
            rw [show (X.tr y).length = 0 by omega]; exact V5.Frame.stateAt_zero
          rw [h1] at hσ
          cases hσ
        have := (hbefore _ d0 (by omega) hσ0).1
        omega
      · omega

/-! ### Per producer role -/

omit hpre hX ht in
open Progress in
/-- A prologue state is before every bound at or above the slots' start, and not at the
exit. -/
theorem prologue_bound {y B : Nat} (p : Prologue.D) (hB : Time.base ≤ B) :
    stateTime L y (.inl p) ≤ B ∧ (code L y).pc (.inl p) ≠ Ref.Sites.exit_0 := by
  refine ⟨le_trans ?_ hB, Prologue.site_ne_exit p.site⟩
  show Time.prologue p.site ≤ Time.base
  cases p.site with
  | elect e =>
    have := (Prologue.groupStart e).isLt
    have := e.isLt
    simp only [Time.prologue, Time.base]
    split_ifs <;> omega
  | init j =>
    have := (Prologue.groupOf j).isLt
    have := j.isLt
    simp only [Time.prologue, Time.base]
    split_ifs <;> omega
  | _ => simp [Time.prologue, Time.base, Time.clArriveT, Time.clWaitT]

open Progress in
/-- **Lag of a correction thread**, from a bound on its states. -/
theorem lags_corr (hub : ¬ HasUb X) {y g : Nat} {dg : ThreadD} (hy : y < L.threads)
    (hw : 8 ≤ warpOf L y ∧ warpOf L y < 12) (p : Event → Bool) (N B : Nat) (hB0 : Time.base ≤ B)
    (hb : ∀ c es, (∃ k, es = (X.tr y).take k) →
      Correction.Counts L y c es → Correction.Inv L y c → es.countP p < N →
      Time.correction (Work.n L) (Work.T L y) c ≤ B ∧ c.site ≠ .exit)
    (hlt : (X.tr y).countP p < N) (hB : B + 1 < stateTime L g dg) :
    LagsOk L X y g dg := by
  refine lags_of hpre hX ht hub hy p N B (fun d es hk0 hJ hinv hk hc => ?_) hlt hB
  rcases d with q | r
  · exact prologue_bound q hB0
  · have hk' := hk r rfl
    cases r with
    | corr c =>
      obtain ⟨h1, h2⟩ := hb c es hk0 hJ hinv hc
      exact ⟨h1, fun h => h2 (Facts.corr_site_ret c.site (List.mem_singleton.mpr h))⟩
    | _ => simp only [Role.kind, RoleKind.Warp] at hk'; omega

open Progress in
/-- **Lag of a store thread**, from a bound on its states. -/
theorem lags_store (hub : ¬ HasUb X) {y g : Nat} {dg : ThreadD} (hy : y < L.threads)
    (hw : warpOf L y = 13) (p : Event → Bool) (N B : Nat) (hB0 : Time.base ≤ B)
    (hb : ∀ c es, (∃ k, es = (X.tr y).take k) →
      Store.Counts L y c es → (c.site = .setMaxReg ∨ Store.Inv L y c) →
      es.countP p < N → Time.store (Work.n L) (Work.T L y) c ≤ B ∧ c.site ≠ .exit)
    (hlt : (X.tr y).countP p < N) (hB : B + 1 < stateTime L g dg) :
    LagsOk L X y g dg := by
  refine lags_of hpre hX ht hub hy p N B (fun d es hk0 hJ hinv hk hc => ?_) hlt hB
  rcases d with q | r
  · exact prologue_bound q hB0
  · have hk' := hk r rfl
    cases r with
    | store c =>
      obtain ⟨h1, h2⟩ := hb c es hk0 hJ hinv hc
      exact ⟨h1, fun h => h2 (Facts.store_site_ret c.site (List.mem_singleton.mpr h))⟩
    | _ => simp only [Role.kind, RoleKind.Warp] at hk'; omega

open Progress in
/-- **Lag of a softmax thread**, from a bound on its states. -/
theorem lags_soft (hub : ¬ HasUb X) {y g : Nat} {dg : ThreadD} (hy : y < L.threads)
    (hw : warpOf L y < 8) (p : Event → Bool) (N B : Nat) (hB0 : Time.base ≤ B)
    (hb : ∀ c es, (∃ k, es = (X.tr y).take k) →
      Softmax.Counts L y c es → Softmax.Inv L y c → es.countP p < N →
      Time.softmax (Work.n L) (Work.T L y) (Softmax.stOf L y) c ≤ B ∧ c.site ≠ .exit)
    (hlt : (X.tr y).countP p < N) (hB : B + 1 < stateTime L g dg) :
    LagsOk L X y g dg := by
  refine lags_of hpre hX ht hub hy p N B (fun d es hk0 hJ hinv hk hc => ?_) hlt hB
  rcases d with q | r
  · exact prologue_bound q hB0
  · have hk' := hk r rfl
    cases r with
    | softmax c =>
      obtain ⟨h1, h2⟩ := hb c es hk0 hJ hinv hc
      exact ⟨h1, fun h => h2 (Facts.soft_site_ret c.site (List.mem_singleton.mpr h))⟩
    | _ => simp only [Role.kind, RoleKind.Warp] at hk'; omega

open Progress in
/-- **Lag of an MMA thread**, from a bound on its states. -/
theorem lags_mma (hub : ¬ HasUb X) {y g : Nat} {dg : ThreadD} (hy : y < L.threads)
    (hw : warpOf L y = 12) (p : Event → Bool) (N B : Nat) (hB0 : Time.base ≤ B)
    (hb : ∀ c es, (∃ k, es = (X.tr y).take k) →
      Mma.Counts L y c es → Mma.Inv L y c → es.countP p < N →
      Time.mma (Work.n L) (Work.T L y) c ≤ B ∧ c.site ≠ .exit)
    (hlt : (X.tr y).countP p < N) (hB : B + 1 < stateTime L g dg) :
    LagsOk L X y g dg := by
  refine lags_of hpre hX ht hub hy p N B (fun d es hk0 hJ hinv hk hc => ?_) hlt hB
  rcases d with q | r
  · exact prologue_bound q hB0
  · have hk' := hk r rfl
    cases r with
    | mma c =>
      obtain ⟨h1, h2⟩ := hb c es hk0 hJ hinv.1 hc
      exact ⟨h1, fun h => h2 (Mma.site_exit c.site h)⟩
    | _ => simp only [Role.kind, RoleKind.Warp] at hk'; omega

open Progress in
/-- **Lag of a loader thread**, from a bound on its states. -/
theorem lags_loader (hub : ¬ HasUb X) {y g : Nat} {dg : ThreadD} (hy : y < L.threads)
    (hw : warpOf L y = 14) (p : Event → Bool) (N B : Nat) (hB0 : Time.base ≤ B)
    (hb : ∀ c es, (∃ k, es = (X.tr y).take k) →
      Loader.Counts L y c es → Loader.Inv L y c → es.countP p < N →
      Time.loader (Work.n L) (Work.T L y) c ≤ B ∧ c.site ≠ .exit)
    (hlt : (X.tr y).countP p < N) (hB : B + 1 < stateTime L g dg) :
    LagsOk L X y g dg := by
  refine lags_of hpre hX ht hub hy p N B (fun d es hk0 hJ hinv hk hc => ?_) hlt hB
  rcases d with q | r
  · exact prologue_bound q hB0
  · have hk' := hk r rfl
    cases r with
    | loader c =>
      obtain ⟨h1, h2⟩ := hb c es hk0 hJ hinv hc
      exact ⟨h1, fun h => h2 (Loader.site_exit c.site h)⟩
    | _ => simp only [Role.kind, RoleKind.Warp] at hk'; omega

end Lag
end
end PTX.Kernels.FlashAttn4Fwd.Proof
