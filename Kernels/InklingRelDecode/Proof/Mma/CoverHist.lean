-- SPDX-License-Identifier: Apache-2.0
-- domain: consistent
module

public import Kernels.InklingRelDecode.Proof.Mma.Machine
public import Lemmas.V5.Machine
public import Kernels.InklingRelDecode.Proof.Iface.Objects
import Lemmas.V5.NotEvent
import Kernels.InklingRelDecode.Proof.Cert.Shard0
import Kernels.InklingRelDecode.Proof.Cert.Shard1
import Kernels.InklingRelDecode.Proof.Cert.Shard2
import Kernels.InklingRelDecode.Proof.Cert.Shard3
import Kernels.InklingRelDecode.Proof.Cert.Shard4
import Kernels.InklingRelDecode.Proof.Cert.Shard5
public import Kernels.InklingRelDecode.Proof.Lib.WarpVisits
public import Kernels.InklingRelDecode.Proof.Lib.Strict5
public import Kernels.InklingRelDecode.Proof.Lib.Frame5
public import Kernels.InklingRelDecode.Proof.Common.LaunchLane
public import Lemmas.V5.Core.Exec
public import Kernels.InklingRelDecode.Proof.Common.Staged.Early
import Kernels.InklingRelDecode.Proof.Common.RoleView.Loader
public import Kernels.InklingRelDecode.Proof.Lib.TcOperands
public import Kernels.InklingRelDecode.Proof.Common.WorkerBalance
import Kernels.InklingRelDecode.Proof.Common.Export.V5Ops
import Lemmas.Step.ExitLast
public import Kernels.InklingRelDecode.Proof.Common.Time
public import Kernels.InklingRelDecode.Proof.Lib.RescaleSkip
import Lemmas.Cluster.Unit
public import Kernels.InklingRelDecode.Proof.Common.BarPhasedW

/-! ## Mma.CoverHist -/

section

public section
namespace PTX.Kernels.InklingRelDecode.Proof.Mma
open PTX
open PTX.V5.Core (b32)

/-- The QK half's sites. -/
@[expose] def qkS : Site → Bool
  | .qkBar | .kvWait | .qkShfl | .qkBar2 | .qkElect | .qk _ | .qkCommit => true
  | _ => false

/-- The PV half's sites up to its first commit. -/
@[expose] def pvS : Site → Bool
  | .pvBar | .pWait | .pvShfl | .pvBar2 | .pvElect | .pv _ | .pvCommit1 => true
  | _ => false

/-- The QK steps done of the current iteration. -/
@[expose] def kd : Site → Nat
  | .qk j => j.val
  | .qkCommit | .pvBar | .pWait | .pvShfl | .pvBar2 | .pvElect | .pv _ | .pvCommit1
  | .pvCommit2 => 8
  | _ => 0

/-- The PV steps done of the current iteration. -/
@[expose] def vd : Site → Nat
  | .pv j => j.val
  | .pvCommit1 => 8
  | _ => 0

/-- The sites of the final notification. -/
@[expose] def finS : Site → Bool
  | .finBar | .finElect | .finCommit => true
  | _ => false

/-- The lane issued QK step `j` at a position below `k`, as its `t`-th ready poll's block. -/
@[expose] def QKE (X : Execution) (g t : Nat) (j : Fin 8) (k : Nat) : Prop :=
  ∃ kR < k, ∃ dst sp acc mask, X.get (g,kR) = some ⟨qkPc j,.tc (.mma dst sp acc mask)⟩ ∧
    V5.pollRound 2462 ((X.tr g).take kR) = t ∧ V5.pollRound 2510 ((X.tr g).take kR) = t-2

/-- The lane issued PV step `j` at a position below `k`, after `t` PV polls. -/
@[expose] def PVE (X : Execution) (g t : Nat) (j : Fin 8) (k : Nat) : Prop :=
  ∃ kR < k, ∃ dst sp acc mask, X.get (g,kR) = some ⟨pvPc j,.tc (.mma dst sp acc mask)⟩ ∧
    V5.pollRound 2510 ((X.tr g).take kR) = t

theorem QKE.mono {X g t j k k'} (h : QKE X g t j k) (le : k ≤ k') : QKE X g t j k' := by
  obtain ⟨kR,lt,rest⟩ := h
  exact ⟨kR,by omega,rest⟩

theorem PVE.mono {X g t j k k'} (h : PVE X g t j k) (le : k ≤ k') : PVE X g t j k' := by
  obtain ⟨kR,lt,rest⟩ := h
  exact ⟨kR,by omega,rest⟩

/-- **The history of the lane at a state**: the QK steps of the previous iteration, of the
current one and the PV steps of the current one that precede position `k`. No half is skipped. -/
@[expose] def Hist (X : Execution) (g : Nat) (d : D) (k : Nat) : Prop :=
  d.site ≠ .qkSkip ∧ d.site ≠ .pvSkip ∧
  ((qkS d.site = true ∨ pvS d.site = true) → 1 ≤ d.i → ∀ j, QKE X g d.i j k) ∧
  (∀ j : Fin 8, j.val < kd d.site → (qkS d.site = true ∨ d.i < d.limit) →
    QKE X g (d.i+1) j k) ∧
  (∀ j : Fin 8, j.val < vd d.site → PVE X g d.i j k) ∧
  ((qkS d.site = true ∨ pvS d.site = true) → 2 ≤ d.i → PVE X g (d.i-1) 7 k) ∧
  (d.site = .pvCommit2 → PVE X g d.i 7 k) ∧
  (finS d.site = true → (1 ≤ d.i → PVE X g (d.i-1) 7 k) ∧
    (d.i = 0 → d.limit = 0 ∨ 2147483646 < d.limit))

theorem Hist.nq {X g d k} (h : Hist X g d k) : d.site ≠ .qkSkip := by
  obtain ⟨x,_,_,_,_,_,_,_⟩ := h
  exact x

theorem Hist.np {X g d k} (h : Hist X g d k) : d.site ≠ .pvSkip := by
  obtain ⟨_,x,_,_,_,_,_,_⟩ := h
  exact x

theorem Hist.prev {X g d k} (h : Hist X g d k) :
    (qkS d.site = true ∨ pvS d.site = true) → 1 ≤ d.i → ∀ j, QKE X g d.i j k := by
  obtain ⟨_,_,x,_,_,_,_,_⟩ := h
  exact x

theorem Hist.cur {X g d k} (h : Hist X g d k) :
    ∀ j : Fin 8, j.val < kd d.site → (qkS d.site = true ∨ d.i < d.limit) →
      QKE X g (d.i+1) j k := by
  obtain ⟨_,_,_,x,_,_,_,_⟩ := h
  exact x

theorem Hist.done {X g d k} (h : Hist X g d k) :
    ∀ j : Fin 8, j.val < vd d.site → PVE X g d.i j k := by
  obtain ⟨_,_,_,_,x,_,_,_⟩ := h
  exact x

theorem Hist.last {X g d k} (h : Hist X g d k) :
    (qkS d.site = true ∨ pvS d.site = true) → 2 ≤ d.i → PVE X g (d.i-1) 7 k := by
  obtain ⟨_,_,_,_,_,x,_,_⟩ := h
  exact x

theorem Hist.commit2 {X g d k} (h : Hist X g d k) :
    d.site = .pvCommit2 → PVE X g d.i 7 k := by
  obtain ⟨_,_,_,_,_,_,x,_⟩ := h
  exact x

theorem Hist.fin {X g d k} (h : Hist X g d k) :
    finS d.site = true → (1 ≤ d.i → PVE X g (d.i-1) 7 k) ∧
      (d.i = 0 → d.limit = 0 ∨ 2147483646 < d.limit) := by
  obtain ⟨_,_,_,_,_,_,_,x⟩ := h
  exact x

theorem Hist.mono {X g d k k'} (h : Hist X g d k) (le : k ≤ k') : Hist X g d k' :=
  ⟨h.nq,h.np,fun a b j => (h.prev a b j).mono le,fun j a b => (h.cur j a b).mono le,
    fun j a => (h.done j a).mono le,fun a b => (h.last a b).mono le,
    fun a => (h.commit2 a).mono le,fun a => ⟨fun b => ((h.fin a).1 b).mono le,(h.fin a).2⟩⟩

theorem hist_init {X g k} : Hist X g {} k := by
  refine ⟨by decide,by decide,fun h => ?_,fun j h => ?_,fun j h => ?_,fun h => ?_,fun h => ?_,
    fun h => ?_⟩
  · change (qkS .setMaxReg = true ∨ pvS .setMaxReg = true) at h
    simp [qkS,pvS] at h
  · simp [kd] at h
  · simp [vd] at h
  · change (qkS .setMaxReg = true ∨ pvS .setMaxReg = true) at h
    simp [qkS,pvS] at h
  · cases h
  · cases h

variable {L : Launch} {g : Nat} {X : Execution}

theorem hist_quiet {X g s i w k} (n1 : qkS s = false) (n2 : pvS s = false) (n3 : kd s = 0)
    (n4 : vd s = 0) (n5 : s ≠ .qkSkip) (n6 : s ≠ .pvSkip)
    (n7 : s ≠ .pvCommit2 := by decide) (n8 : finS s = false := by decide) :
    Hist X g ⟨s,i,w⟩ k := by
  refine ⟨n5,n6,fun h => ?_,fun j h => ?_,fun j h => ?_,fun h => ?_,fun h => ?_,
    fun h => ?_⟩
  · simp [n1,n2] at h
  · simp [n3] at h
  · simp [n4] at h
  · simp [n1,n2] at h
  · exact absurd h n7
  · rw [n8] at h
    cases h

theorem hist_fin {X g s i w k} (hs : finS s = true)
    (h : (1 ≤ i → PVE X g (i-1) 7 k) ∧
      (i = 0 → D.limit ⟨s,i,w⟩ = 0 ∨ 2147483646 < D.limit ⟨s,i,w⟩)) :
    Hist X g ⟨s,i,w⟩ k := by
  have n1 : qkS s = false := by cases s <;> simp_all [finS,qkS]
  have n2 : pvS s = false := by cases s <;> simp_all [finS,pvS]
  have n3 : kd s = 0 := by cases s <;> simp_all [finS,kd]
  have n4 : vd s = 0 := by cases s <;> simp_all [finS,vd]
  refine ⟨by cases s <;> simp_all [finS],by cases s <;> simp_all [finS],fun h => ?_,fun j h => ?_,
    fun j h => ?_,fun h => ?_,fun h => ?_,fun _ => h⟩
  · simp [n1,n2] at h
  · simp [n3] at h
  · simp [n4] at h
  · simp [n1,n2] at h
  · cases s <;> simp_all [finS]

private theorem mma_code (j : Fin 8) :
    (∃ i m, kernel.code[qkPc j]? = some ⟨i,.tcMma m⟩) ∧
    (∃ i m, kernel.code[pvPc j]? = some ⟨i,.tcMma m⟩) := by
  fin_cases j
  · exact ⟨⟨_,_,(code_at% 2483)⟩,⟨_,_,(code_at% 2530)⟩⟩
  · exact ⟨⟨_,_,(code_at% 2486)⟩,⟨_,_,(code_at% 2533)⟩⟩
  · exact ⟨⟨_,_,(code_at% 2488)⟩,⟨_,_,(code_at% 2535)⟩⟩
  · exact ⟨⟨_,_,(code_at% 2490)⟩,⟨_,_,(code_at% 2537)⟩⟩
  · exact ⟨⟨_,_,(code_at% 2492)⟩,⟨_,_,(code_at% 2539)⟩⟩
  · exact ⟨⟨_,_,(code_at% 2494)⟩,⟨_,_,(code_at% 2541)⟩⟩
  · exact ⟨⟨_,_,(code_at% 2496)⟩,⟨_,_,(code_at% 2543)⟩⟩
  · exact ⟨⟨_,_,(code_at% 2498)⟩,⟨_,_,(code_at% 2545)⟩⟩

private theorem mma_kind {pc : Nat} {e : Event} {t ins o}
    (hcode : ∃ i m, kernel.code[pc]? = some ⟨i,.tcMma m⟩) (hc : kernel.code[pc]? = some ins)
    (ff : Fires pc (eventTmpl Assumptions.all L g t ins.op) e o)
    (clean : ∀ f, e.kind ≠ .ub f) (hpc : e.pc = pc) :
    ∃ dst sp acc mask, e = ⟨pc,.tc (.mma dst sp acc mask)⟩ := by
  obtain ⟨i,m,hm⟩ := hcode
  obtain rfl := Option.some.inj (hc.symm.trans hm)
  obtain ⟨ep, ek⟩ := e
  change ep = pc at hpc
  subst ep
  have kind : V5.EventInClass .tcMma ek := V5.fires_eventClass ff
  cases ek <;> simp [V5.EventInClass] at kind
  case ub f => exact (clean f rfl).elim
  case tc k =>
    cases k <;> simp at kind
    exact ⟨_, _, _, _, rfl⟩

set_option hygiene false in
local macro "hsame" : tactic => `(tactic| (
  simp only [Hist,kd,vd,qkS,pvS,finS,D.limit] at h ⊢
  simpa using h))

theorem hist_step {k d d' e} (hlead : ElectLead L g (X.tr g))
    (seven : ∀ k pc md a b c recv ok, X.get (g,k) = some ⟨pc,.shfl md a b c recv ok⟩ →
      (pc = 2464 ∨ pc = 2512) → recv = b32 7)
    (get : X.get (g,k) = some e) (clean : ∀ f, e.kind ≠ .ub f) (pc : e.pc = d.site.pc)
    (inv : Inv d)
    (q : V5.pollRound 2462 ((X.tr g).take k) = (polls d).1)
    (p : V5.pollRound 2510 ((X.tr g).take k) = (polls d).2)
    (fires : ∃ t ins o, kernel.code[d.site.pc]? = some ins ∧
      Fires d.site.pc (eventTmpl Assumptions.all L g t ins.op) e o)
    (h : Hist X g d k) (move : next L g d e = some (some d')) : Hist X g d' (k+1) := by
  have h := h.mono (Nat.le_succ k)
  obtain ⟨t,ins,o,hc,ff⟩ := fires
  obtain ⟨s,i,v⟩ := d
  cases s with
  | setMaxReg =>
    simp only [next] at move
    obtain rfl := Option.some.inj (Option.some.inj move)
    exact hist_quiet rfl rfl rfl rfl (by decide) (by decide)
  | ldNum =>
    simp only [next] at move
    split at move
    · rename_i bs _
      cases hw : Except.toOption (rebuild 3 bs) with
      | none => simp only [hw] at move; exact absurd move (by simp)
      | some v' =>
        simp only [hw] at move
        obtain rfl := Option.some.inj (Option.some.inj move)
        exact hist_quiet rfl rfl rfl rfl (by simp) (by simp)
    · exact absurd move (by simp)
  | bar0 =>
    simp only [next] at move
    obtain rfl := Option.some.inj (Option.some.inj move)
    have i0 : i = 0 := inv
    subst i0
    simp only [startSite]
    split
    · rename_i hc
      exact hist_fin rfl ⟨fun h => absurd h (by omega),fun _ => hc⟩
    · refine ⟨by simp,by simp,fun _ h => by simp at h,fun j h => ?_,fun j h => ?_,
        fun _ h => by simp at h,fun h => by simp at h,fun h => by simp [finS] at h⟩
      · simp [kd] at h
      · simp [vd] at h
  | qkBar =>
    simp only [next] at move
    obtain rfl := Option.some.inj (Option.some.inj move)
    simp only [Hist,kd,vd,qkS,pvS,finS,D.limit] at h ⊢
    simpa using h
  | kvWait =>
    simp only [next] at move
    split at move
    · split at move
      · obtain rfl := Option.some.inj (Option.some.inj move)
        hsame
      · obtain rfl := Option.some.inj (Option.some.inj move)
        exact h
    · exact absurd move (by simp)
  | qkShfl =>
    simp only [next] at move
    split at move
    · rename_i md a b c recv ok heq
      have ev : e = ⟨e.pc,.shfl md a b c recv ok⟩ := by
        cases e; simp only at heq ⊢; rw [heq]
      rw [ev] at get
      have r7 := seven k e.pc md a b c recv ok get (.inl (pc.trans rfl))
      subst r7
      obtain rfl := Option.some.inj (Option.some.inj move)
      have : low (b32 7) = 7 := by decide
      simp only [this,↓reduceIte]
      hsame
    · exact absurd move (by simp)
  | qkBar2 =>
    simp only [next] at move
    obtain rfl := Option.some.inj (Option.some.inj move)
    hsame
  | qkSkip => exact absurd rfl h.nq
  | qkElect =>
    simp only [next] at move
    split at move
    · rename_i mask inst lead heq
      have win := hlead _ (List.mem_of_getElem? get) mask inst lead heq
      split at move
      · obtain rfl := Option.some.inj (Option.some.inj move)
        hsame
      · rename_i no
        exact absurd win.symm no
    · exact absurd move (by simp)
  | qk j =>
    have ev := (mma_kind (mma_code j).1 (hc : kernel.code[qkPc j]? = some ins) ff clean pc)
    obtain ⟨dst,sp,acc,mask,rfl⟩ := ev
    change V5.pollRound 2462 _ = i+1 at q
    change V5.pollRound 2510 _ = i-1 at p
    have new : QKE X g (i+1) j (k+1) := ⟨k,by omega,dst,sp,acc,mask,get,q,by omega⟩
    have old := h.cur
    have c1 := h.prev
    have c5 := h.last
    simp only [next,issueNext] at move
    have step : ∀ (s' : Site) (_ : s' ≠ .qkSkip) (_ : s' ≠ .pvSkip) (_ : qkS s' = true)
        (_ : kd s' = j.val+1) (_ : pvS s' = false), vd s' = 0 → finS s' = false →
        Hist X g ⟨s',i,v⟩ (k+1) := by
      intro s' n1 n2 hq hk hp hv hfn
      refine ⟨n1,n2,fun _ hi => c1 (.inl rfl) hi,fun j' hj' _ => ?_,fun j' hj' => ?_,
        fun _ hi => c5 (.inl rfl) hi,fun hs => by
          have hs : s' = .pvCommit2 := hs
          subst hs; simp [qkS] at hq,fun hf => by simp [hfn] at hf⟩
      · rw [hk] at hj'
        rcases Nat.lt_or_ge j'.val j.val with lt | ge
        · exact old j' lt (.inl rfl)
        · obtain rfl : j' = j := Fin.ext (by omega)
          exact new
      · simp [hv] at hj'
    split at move
    · obtain rfl := Option.some.inj (Option.some.inj move)
      exact step _ (by simp) (by simp) rfl (by simp [kd]) rfl rfl rfl
    · obtain rfl := Option.some.inj (Option.some.inj move)
      refine step _ (by simp) (by simp) rfl ?_ rfl rfl rfl
      simp only [kd]
      omega
  | qkCommit =>
    simp only [next,afterQk,iterNext] at move
    have inv' : i < low v ∧ low v ≤ 2147483646 := inv
    have c1 := h.prev
    have c2 := h.cur
    have c5 := h.last
    split at move
    · rename_i i0
      subst i0
      split at move
      · rename_i e0
        exfalso
        simp only [D.limit] at e0
        omega
      · rename_i ne
        split at move
        · obtain rfl := Option.some.inj (Option.some.inj move)
          refine ⟨by simp,by simp,fun _ _ j => c2 j (by simp [kd]) (.inl rfl),fun j hj => ?_,
            fun j hj => ?_,fun _ h => by simp at h,fun h => by simp at h,
            fun h => by simp [finS] at h⟩
          · simp [kd] at hj
          · simp [vd] at hj
        · rename_i big
          obtain rfl := Option.some.inj (Option.some.inj move)
          refine ⟨by simp,by simp,fun _ _ j => c2 j (by simp [kd]) (.inl rfl),fun j hj cond => ?_,
            fun j hj => ?_,fun _ h => by simp at h,fun h => by simp at h,
            fun h => by simp [finS] at h⟩
          · exfalso
            simp only [D.limit,qkS] at cond
            rcases cond with c|c
            · simp at c
            · exact big c
          · simp [vd] at hj
    · rename_i i0
      obtain rfl := Option.some.inj (Option.some.inj move)
      refine ⟨by simp,by simp,fun _ hi j => c1 (.inl rfl) hi j,fun j hj _ => ?_,fun j hj => ?_,
        fun _ hi => c5 (.inl rfl) hi,fun h => by simp at h,fun h => by simp [finS] at h⟩
      · exact c2 j (by simp [kd]) (.inl rfl)
      · simp [vd] at hj
  | pvBar =>
    simp only [next] at move
    obtain rfl := Option.some.inj (Option.some.inj move)
    hsame
  | pWait =>
    simp only [next] at move
    split at move
    · split at move
      · obtain rfl := Option.some.inj (Option.some.inj move)
        hsame
      · obtain rfl := Option.some.inj (Option.some.inj move)
        exact h
    · exact absurd move (by simp)
  | pvShfl =>
    simp only [next] at move
    split at move
    · rename_i md a b c recv ok heq
      have ev : e = ⟨e.pc,.shfl md a b c recv ok⟩ := by
        cases e; simp only at heq ⊢; rw [heq]
      rw [ev] at get
      have r7 := seven k e.pc md a b c recv ok get (.inr (pc.trans rfl))
      subst r7
      obtain rfl := Option.some.inj (Option.some.inj move)
      have : low (b32 7) = 7 := by decide
      simp only [this,↓reduceIte]
      hsame
    · exact absurd move (by simp)
  | pvBar2 =>
    simp only [next] at move
    obtain rfl := Option.some.inj (Option.some.inj move)
    hsame
  | pvSkip => exact absurd rfl h.np
  | pvElect =>
    simp only [next] at move
    split at move
    · rename_i mask inst lead heq
      have win := hlead _ (List.mem_of_getElem? get) mask inst lead heq
      split at move
      · obtain rfl := Option.some.inj (Option.some.inj move)
        hsame
      · rename_i no
        exact absurd win.symm no
    · exact absurd move (by simp)
  | pv j =>
    have ev := (mma_kind (mma_code j).2 (hc : kernel.code[pvPc j]? = some ins) ff clean pc)
    obtain ⟨dst,sp,acc,mask,rfl⟩ := ev
    change V5.pollRound 2510 _ = i at p
    have new : PVE X g i j (k+1) := ⟨k,by omega,dst,sp,acc,mask,get,p⟩
    have c1 := h.prev
    have c2 := h.cur
    have c3 := h.done
    have c5 := h.last
    simp only [next,issueNext] at move
    have step : ∀ (s' : Site) (_ : s' ≠ .qkSkip) (_ : s' ≠ .pvSkip) (_ : pvS s' = true)
        (_ : qkS s' = false) (_ : kd s' = 8), vd s' = j.val+1 → finS s' = false →
        Hist X g ⟨s',i,v⟩ (k+1) := by
      intro s' n1 n2 hq hk hp hv hfn
      refine ⟨n1,n2,fun _ hi => c1 (.inr rfl) hi,fun j' hj' cond => ?_,fun j' hj' => ?_,
        fun _ hi => c5 (.inr rfl) hi,fun hs => by
          have hs : s' = .pvCommit2 := hs
          subst hs; simp [pvS] at hq,fun hf => by simp [hfn] at hf⟩
      · simp only [hk] at cond ⊢
        exact c2 j' (by simp [kd]) cond
      · rw [hv] at hj'
        rcases Nat.lt_or_ge j'.val j.val with lt | ge
        · exact c3 j' lt
        · obtain rfl : j' = j := Fin.ext (by omega)
          exact new
    split at move
    · obtain rfl := Option.some.inj (Option.some.inj move)
      exact step _ (by simp) (by simp) rfl rfl rfl (by simp [vd]) rfl
    · obtain rfl := Option.some.inj (Option.some.inj move)
      refine step _ (by simp) (by simp) rfl rfl rfl ?_ rfl
      simp only [vd]
      omega
  | pvCommit1 =>
    simp only [next] at move
    obtain rfl := Option.some.inj (Option.some.inj move)
    refine ⟨by simp,by simp,fun hh => by simp [qkS,pvS] at hh,fun j hj cond => ?_,
      fun j hj => by simp [vd] at hj,fun hh => by simp [qkS,pvS] at hh,
      fun _ => h.done 7 (by simp [vd]),fun hh => by simp [finS] at hh⟩
    exact h.cur j (by simp [kd]) (by
      simp only [qkS,D.limit,Bool.false_eq_true,false_or] at cond ⊢
      exact cond)
  | pvCommit2 =>
    simp only [next,iterNext] at move
    have inv' : 0 < i ∧ i ≤ low v ∧ low v ≤ 2147483646 := inv
    have c2 := h.cur
    have c6 := h.commit2 rfl
    split at move
    · obtain rfl := Option.some.inj (Option.some.inj move)
      exact hist_fin rfl ⟨fun _ => by simpa using c6,fun h => by omega⟩
    · rename_i ne
      have lt : i < low v := by
        have : i ≠ low v := ne
        omega
      split at move
      · obtain rfl := Option.some.inj (Option.some.inj move)
        refine ⟨by simp,by simp,fun _ _ j => c2 j (by simp [kd]) (by simp [qkS,D.limit,lt]),
          fun j hj => ?_,fun j hj => ?_,fun _ h => ?_,fun h => by simp at h,
          fun h => by simp [finS] at h⟩
        · simp [kd] at hj
        · simp [vd] at hj
        · simpa using c6
      · rename_i big
        obtain rfl := Option.some.inj (Option.some.inj move)
        refine ⟨by simp,by simp,fun _ _ j => c2 j (by simp [kd]) (by simp [qkS,D.limit,lt]),
          fun j hj cond => ?_,fun j hj => ?_,fun _ h => by simpa using c6,
          fun h => by simp at h,fun h => by simp [finS] at h⟩
        · exfalso
          simp only [D.limit,qkS] at cond
          rcases cond with c|c
          · simp at c
          · exact big c
        · simp [vd] at hj
  | finBar =>
    simp only [next] at move
    obtain rfl := Option.some.inj (Option.some.inj move)
    exact hist_fin rfl (h.fin rfl)
  | finElect =>
    simp only [next] at move
    split at move
    · split at move
      · obtain rfl := Option.some.inj (Option.some.inj move)
        exact hist_fin rfl (h.fin rfl)
      · obtain rfl := Option.some.inj (Option.some.inj move)
        exact hist_quiet rfl rfl rfl rfl (by simp) (by simp)
    · exact absurd move (by simp)
  | finCommit =>
    simp only [next] at move
    obtain rfl := Option.some.inj (Option.some.inj move)
    exact hist_quiet rfl rfl rfl rfl (by simp) (by simp)
  | bar1 =>
    simp only [next] at move
    obtain rfl := Option.some.inj (Option.some.inj move)
    exact hist_quiet rfl rfl rfl rfl (by simp) (by simp)
  | setMaxRegInc =>
    simp only [next] at move
    obtain rfl := Option.some.inj (Option.some.inj move)
    exact hist_quiet rfl rfl rfl rfl (by simp) (by simp)
  | dispatch =>
    simp only [next] at move
    exact absurd move (by simp)

end PTX.Kernels.InklingRelDecode.Proof.Mma

end
end

/-! ## Mma.Export.BarCap -/

section

public section
namespace PTX.Kernels.InklingRelDecode.Proof.Mma.Export
open PTX

private theorem site_hit (s : Site) : s.pc ∈ Lib.barOneSites ↔ s = .bar0 ∨ s = .bar1 := by
  cases s <;> repeat' first | decide +kernel | (rename_i j; revert j)

private theorem cap2 : Lib.barCap 2 = Lib.Slots.finish + 276 := by simp [Lib.barCap]

private theorem cap3 : Lib.barCap 3 = Lib.Slots.finish + 288 := by simp [Lib.barCap]

private theorem cap1 : Lib.barCap 1 = 289 := by simp [Lib.barCap, Lib.Slots.reuse]

private theorem pos_le (s : Site) : s.position ≤ 28 := by
  cases s <;> simp only [Site.position] <;> omega

/-- **An Mma state's clock against the generations of barrier 1.** -/
public theorem bar_cap {d : D} (hi : Inv d) :
    Lib.BarCapAt (time d) d.site.pc (publicationPhase d.site) := by
  refine ⟨fun hb => ?_, fun h3 => ?_⟩
  · rw [site_hit] at hb
    rcases hb with h | h <;> rw [h] <;> decide
  rw [site_hit]
  have pb := pos_le d.site
  obtain ⟨s, i, v⟩ := d
  have lim := low_lt v
  cases s
  case setMaxReg => simp [time, publicationPhase, cap1, Lib.Slots.enter]
  case ldNum => simp [time, publicationPhase, cap1]
  case bar0 => simp [time, publicationPhase, cap1, Lib.Slots.reuse]
  case bar1 => simp [time, publicationPhase, cap2, Lib.Slots.finish]
  case setMaxRegInc => simp [time, publicationPhase, cap3, Lib.Slots.finish]
  case dispatch => simp [time, publicationPhase, cap3, Lib.Slots.finish]
  case finBar => simp [time, publicationPhase, cap2, Lib.Slots.finish]; omega
  case finElect => simp [time, publicationPhase, cap2, Lib.Slots.finish]; omega
  case finCommit => simp [time, publicationPhase, cap2, Lib.Slots.finish]; omega
  all_goals
    simp only [Inv, D.limit] at hi
    simp only [time, slotTime, Lib.Slots.mma, Lib.Slots.frame, Lib.Slots.finish,
      Lib.Slots.stride, publicationPhase, cap2, Site.position] at pb ⊢
    refine ⟨by omega, by simp, fun _ => by omega⟩

/-- **An Mma state is later than the generation it has passed.** -/
public theorem bar_low (d : D) : Lib.BarLow (time d) (publicationPhase d.site) := by
  intro h1 h4
  obtain ⟨s, i, v⟩ := d
  cases s <;> simp (config := {decide := true}) [time, slotTime, publicationPhase, Site.position,
    Lib.barCap, Lib.Slots.publish, Lib.Slots.reuse, Lib.Slots.enter, Lib.Slots.finish,
    Lib.Slots.mma, Lib.Slots.frame, Lib.Slots.stride] at * <;> omega

end PTX.Kernels.InklingRelDecode.Proof.Mma.Export

end
end

/-! ## Mma.Export.RegBand -/

section

public section
namespace PTX.Kernels.InklingRelDecode.Proof.Mma.Export
open PTX

private theorem mma_hit (s : Mma.Site) : s.pc ∈ Lib.requestPcs ↔
    s = .setMaxReg ∨ s = .setMaxRegInc ∨ s = .dispatch := by
  cases s <;> repeat' first | decide +kernel | (rename_i j; revert j)

public theorem regBand (d) (inv : Mma.Inv d) :
    (Mma.requestPhase d.site = 1 → Mma.time d = 285) ∧
    (Mma.requestPhase d.site = 2 → 285 < Mma.time d ∧ Mma.time d ≤ Lib.Slots.finish + 280) ∧
    (Mma.requestPhase d.site = 3 → Mma.time d = Lib.Slots.finish + 284) ∧
    (d.site.pc ∈ Lib.requestPcs → Mma.time d =
      [0, 285, Lib.Slots.finish + 280, Lib.Slots.finish + 284].getD
        (Mma.requestPhase d.site) 0) ∧
    (Mma.requestPhase d.site = 2 → d.site.pc ∉ Lib.requestPcs →
      Mma.time d < Lib.Slots.finish + 280) ∧
    (Mma.requestPhase d.site ≠ 2 → d.site.pc ∈ Lib.requestPcs) := by
  obtain ⟨s,i,v⟩ := d
  simp only [Mma.requestPhase, Mma.time, Mma.slotTime, Lib.Slots.finish, Lib.Slots.frame,
    Lib.Slots.stride, Lib.Slots.enter, Lib.Slots.reuse, Lib.Slots.mma, Mma.Inv, mma_hit] at *
  cases s <;> simp_all [Mma.Site.position] <;> omega

end PTX.Kernels.InklingRelDecode.Proof.Mma.Export

end
end

/-! ## Mma.FinCount -/

section

public section

/-! # The counter at the final sites

The loop's counter is the number of blocks plus one at the final sites: they are reached from the
iteration step of the last block (`iterNext`), or at zero from the start. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Mma
open PTX PTX.V5.Frame PTX.Kernels.InklingRelDecode.Proof.Frame5

/-- The counter at a final site. -/
@[expose] def FinCount (d : D) : Prop := finS d.site = true → d.i = d.limit + 1 ∨ d.i = 0

private theorem issue_qk (j : Fin 8) : finS (issueNext Site.qk Site.qkCommit j) = false := by
  unfold issueNext; split_ifs <;> rfl

private theorem issue_pv_FinCount (j : Fin 8)
    : finS (issueNext Site.pv Site.pvCommit1 j) = false := by
  unfold issueNext; split_ifs <;> rfl

local macro "fin_goal" : tactic =>
  `(tactic| first | (simp [finS]; done) | (intro h; simp [issue_qk, issue_pv_FinCount] at h))

/-- The steps of the machine: the next state keeps the counter, or is one of the loop's two
advances, or reads the loop bound at the start. -/
private theorem next_shape {L g d d' e} (move : next L g d e = some (some d')) :
    (∃ s, d' = { d with site := s } ∧ (finS s = true → finS d.site = true ∨ d.site = .bar0)) ∨
      d' = iterNext d ∨ d' = afterQk d ∨
      ∃ v, d' = { d with site := .bar0, word := v } := by
  obtain ⟨s, i, v⟩ := d
  cases s <;> simp only [next] at move <;>
    try (obtain rfl := Option.some.inj (Option.some.inj move);
         first | exact Or.inl ⟨_, rfl, by fin_goal⟩ | simp)
  all_goals
    obtain ⟨pc, k⟩ := e
    cases k <;> (try simp only at move) <;> (try split at move) <;>
      try first
        | (obtain rfl := Option.some.inj (Option.some.inj move);
           first | exact Or.inl ⟨_, rfl, by fin_goal⟩ | simp)
        | (simp at move; done)
  all_goals
    rename_i bs
    cases hh : Except.toOption (rebuild 3 bs) <;> simp [hh] at move
    obtain rfl := move
    simp

private theorem finCount_next {L g d d' e} (inv : Inv d) (ih : FinCount d)
    (move : next L g d e = some (some d')) : FinCount d' := by
  have iter (x : D) : FinCount (iterNext x) := by
    unfold FinCount iterNext D.limit
    by_cases h : x.i = low x.word
    · simp [h, finS]
    · intro hf
      by_cases h2 : x.i + 1 < low x.word <;> simp [h, h2, finS] at hf
  rcases next_shape move with ⟨s, rfl, hfin⟩ | rfl | rfl | ⟨w, rfl⟩
  · intro hs
    rcases hfin hs with h | h
    · exact ih h
    · have h0 : d.i = 0 := by simpa only [Inv, h] using inv
      simp [h0]
  · exact iter d
  · unfold afterQk
    split_ifs
    · exact iter d
    · intro h
      simp [finS] at h
  · intro h
    simp [finS] at h

/-- **The counter of the lane at a final site**, from the history of its steps. -/
theorem mma_fin_count {Q L m X g k w x round d n} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X) (words : RoleBytes L X)
    (hk : k ≤ (X.tr g).length)
    (hs : V5.Frame.stateAt (thread Q L) X g k = some (some (workerState w x (.mma round) d n)))
    (zero : n .ub = 0) : FinCount d :=
  mma_history_at hp hX hf words (fun d _ => FinCount d) (fun _ _ => by simp [FinCount, finS])
    (fun _ _ _ _ _ _ _ _ _ inv _ _ _ ih move => finCount_next inv ih move) hk hs zero

end PTX.Kernels.InklingRelDecode.Proof.Mma

end
end

/-! ## Mma.PvBalance -/

section

set_option linter.unusedSimpArgs false

public section
namespace PTX.Kernels.InklingRelDecode.Proof.Mma
open PTX.V5.Core (b32)
open PTX PTX.Proof

/-- The PV steps the current iteration still owes: step `j` is pending at the sites between the
iteration's poll and its issue. -/
@[expose] def ppend (d : D) (j : Fin 8) : Nat :=
  match d.site with
  | .pvShfl | .pvBar2 | .pvElect => 1
  | .pv j' => if j'.val ≤ j.val then 1 else 0
  | _ => 0

/-- **The count of PV issues by step**: the issues of step `j` before the state, plus the one the
iteration still owes, are the ready polls of the PV loop. -/
@[expose] def PvCnt (d : D) (n : Cls → Nat) : Prop :=
  d.site ≠ .pvSkip ∧ ∀ j : Fin 8, n (.atPc (pvPc j)) + ppend d j = (polls d).2

theorem pvCnt_start {n : Cls → Nat} (h : QkZero n) : PvCnt {} n := by
  refine ⟨by decide, fun j => ?_⟩
  simp [ppend, polls, (h j).2]

private theorem pv_site (j : Fin 8) : ∀ s : Site, pvPc j = s.pc → s = .pv j := by
  fin_cases j <;> intro s <;> cases s <;>
    repeat' first | decide +kernel | (rename_i j'; revert j')

private theorem site_pc (s : Site) (j : Fin 8) : (s.pc == pvPc j) = decide (s = .pv j) := by
  by_cases h : s = .pv j
  · subst h; simp [Site.pc]
  · have : s.pc ≠ pvPc j := fun e => h (pv_site j s e.symm)
    simp [h, this]

private theorem seven_low_PvBalance : low (b32 7) = 7 := by decide

private theorem ppend_after (d : D) (j : Fin 8) : ppend (afterQk d) j = 0 := by
  unfold afterQk iterNext
  split_ifs <;> simp [ppend]

private theorem ne_after (d : D) : (afterQk d).site ≠ .pvSkip := by
  unfold afterQk iterNext
  split_ifs <;> simp

private theorem ppend_iter (d : D) (j : Fin 8) : ppend (iterNext d) j = 0 := by
  unfold iterNext
  split_ifs <;> simp [ppend]

private theorem ne_iter (d : D) : (iterNext d).site ≠ .pvSkip := by
  unfold iterNext
  split_ifs <;> simp

private theorem ppend_start (n i : Nat) (v : Value) (j : Fin 8) :
    ppend ⟨startSite n, i, v⟩ j = 0 := by
  unfold startSite
  split_ifs <;> simp [ppend]

private theorem ne_start (n : Nat) : startSite n ≠ .pvSkip := by
  unfold startSite
  split_ifs <;> simp

private theorem issue_pv_PvBalance (f : Fin 8 → Site) (c : Site) (j : Fin 8)
    (hf : ∀ j', f j' ≠ .pvSkip)
    (hc : c ≠ .pvSkip) : issueNext f c j ≠ .pvSkip := by
  unfold issueNext
  split_ifs
  · exact hf _
  · exact hc

set_option hygiene false in
local macro "mv" : tactic => `(tactic| obtain rfl := Option.some.inj (Option.some.inj move))

set_option hygiene false in
local macro "quiet" : tactic => `(tactic| (
  mv
  refine ⟨by first | exact ne_after _ | exact ne_iter _ | exact ne_start _ | simp,
    fun j => ?_⟩
  (try simp only [ppend_after, ppend_iter, ppend_start])
  simp [ppend, receipt]))

/-- **The pending PV steps move with the sites**: a step adds the issue it makes to the pending
steps of the next site, and the poll it takes to the count. -/
private theorem ppend_step {L : Launch} {g k : Nat} {X : Execution} {d d' : D} {e : Event}
    (hlead : ElectLead L g (X.tr g))
    (seven : ∀ k pc md a b c recv ok, X.get (g,k) = some ⟨pc,.shfl md a b c recv ok⟩ →
      (pc = 2464 ∨ pc = 2512) → recv = b32 7)
    (get : X.get (g,k) = some e) (pc : e.pc = d.site.pc) (hs : d.site ≠ .pvSkip)
    (move : next L g d e = some (some d')) :
    d'.site ≠ .pvSkip ∧ ∀ j : Fin 8,
      ppend d' j + (if d.site = .pv j then 1 else 0) = ppend d j + (receipt d.site e).2 := by
  obtain ⟨s,i,v⟩ := d
  cases s with
  | ldNum =>
    simp only [next] at move
    split at move
    · rename_i bs _
      cases hw : Except.toOption (rebuild 3 bs) with
      | none => simp only [hw] at move; exact absurd move (by simp)
      | some v' =>
        simp only [hw] at move
        mv
        simp [ppend, receipt]
    · exact absurd move (by simp)
  | kvWait =>
    simp only [next] at move
    split at move
    · rename_i x m pr ok ac sc heq
      split at move <;> (mv; simp [ppend, receipt, heq, *])
    · exact absurd move (by simp)
  | qkShfl =>
    simp only [next] at move
    split at move
    · split at move <;> quiet
    · exact absurd move (by simp)
  | qkElect =>
    simp only [next] at move
    split at move
    · split at move <;> quiet
    · exact absurd move (by simp)
  | qk j' =>
    simp only [next] at move
    mv
    refine ⟨issue_pv_PvBalance _ _ _ (fun _ => by simp) (by simp), fun j => ?_⟩
    unfold issueNext
    split_ifs <;> first | contradiction | simp [ppend, receipt]
  | pWait =>
    simp only [next] at move
    split at move
    · rename_i x m pr ok ac sc heq
      split at move <;> (mv; simp [ppend, receipt, heq, *])
    · exact absurd move (by simp)
  | pvShfl =>
    simp only [next] at move
    split at move
    · rename_i md a b c recv ok heq
      obtain ⟨p, kd⟩ := e
      simp only at heq pc
      subst heq
      have h7 := seven k p md a b c recv ok get (.inr (pc.trans rfl))
      simp only [h7, seven_low_PvBalance, ↓reduceIte] at move
      quiet
    · exact absurd move (by simp)
  | pvElect =>
    simp only [next] at move
    split at move
    · rename_i mask inst lead heq
      have win := hlead _ (List.mem_of_getElem? get) mask inst lead heq
      split at move
      · quiet
      · rename_i no
        exact absurd win.symm no
    · exact absurd move (by simp)
  | pv j' =>
    simp only [next] at move
    mv
    refine ⟨issue_pv_PvBalance _ _ _ (fun _ => by simp) (by simp), fun j => ?_⟩
    unfold issueNext
    rcases eq_or_ne j' j with rfl | hne
    · split_ifs <;> simp_all [ppend, receipt]
    · have h1 : ¬ (({ site := .pv j', i := i, word := v } : D).site = .pv j) := by
        simpa using hne
      have h2 := Fin.val_ne_of_ne hne
      simp only [h1, ite_false, Nat.add_zero, receipt]
      split_ifs <;> simp only [ppend, Fin.val_mk] <;> split_ifs <;> omega
  | finElect =>
    simp only [next] at move
    split at move
    · split at move <;> quiet
    · exact absurd move (by simp)
  | dispatch => simp [next] at move
  | pvSkip => exact absurd rfl hs
  | _ =>
    simp only [next] at move
    quiet

/-- **One step keeps the PV count**: the broadcast of the PV loop is a 7 and the elected lane is
the leader, so no iteration skips its issues. -/
theorem pvCnt_step {L : Launch} {g k : Nat} {X : Execution} {d d' : D} {e : Event} {n : Cls → Nat}
    (hlead : ElectLead L g (X.tr g))
    (seven : ∀ k pc md a b c recv ok, X.get (g,k) = some ⟨pc,.shfl md a b c recv ok⟩ →
      (pc = 2464 ∨ pc = 2512) → recv = b32 7)
    (get : X.get (g,k) = some e) (pc : e.pc = d.site.pc) (inv : Inv d) (h : PvCnt d n)
    (move : next L g d e = some (some d')) : PvCnt d' (V5.SiteMachine.bump cls n e) := by
  obtain ⟨hs, hc⟩ := h
  obtain ⟨hs', hq⟩ := ppend_step hlead seven get pc hs move
  have hp : (polls d').2 = (polls d).2 + (receipt d.site e).2 := by rw [polls_next inv move]; rfl
  refine ⟨hs', fun j => ?_⟩
  have bump : V5.SiteMachine.bump cls n e (.atPc (pvPc j)) =
      n (.atPc (pvPc j)) + if d.site = .pv j then 1 else 0 := by
    have := site_pc d.site j
    simp [V5.SiteMachine.bump, cls, pc, this]
  have h1 := hc j
  have h2 := hq j
  rw [bump, hp]
  omega

end PTX.Kernels.InklingRelDecode.Proof.Mma

end
end

/-! ## Mma.QkBalance -/

section

set_option linter.unusedSimpArgs false

public section
namespace PTX.Kernels.InklingRelDecode.Proof.Mma
open PTX.V5.Core (b32)
open PTX PTX.Proof

/-- The QK steps the current round still owes: step `j` is pending at the sites between the
round's poll and its issue. -/
@[expose] def qpend (d : D) (j : Fin 8) : Nat :=
  match d.site with
  | .qkShfl | .qkBar2 | .qkElect => 1
  | .qk j' => if j'.val ≤ j.val then 1 else 0
  | _ => 0

/-- **The count of QK issues by step**: the issues of step `j` before the state, plus the one the
round still owes, are the ready polls of the QK loop. -/
@[expose] def QkCnt (d : D) (n : Cls → Nat) : Prop :=
  d.site ≠ .qkSkip ∧ ∀ j : Fin 8, n (.atPc (qkPc j)) + qpend d j = (polls d).1

theorem qkCnt_start {n : Cls → Nat} (h : QkZero n) : QkCnt {} n := by
  refine ⟨by decide, fun j => ?_⟩
  simp [qpend, polls, h j]

private theorem seven_low_QkBalance : low (b32 7) = 7 := by decide

private theorem shfl_seven {X : Execution} {g k : Nat} {e : Event} {md a b c recv ok}
    (seven : ∀ k pc md a b c recv ok, X.get (g,k) = some ⟨pc,.shfl md a b c recv ok⟩ →
      (pc = 2464 ∨ pc = 2512) → recv = b32 7)
    (get : X.get (g,k) = some e) (heq : e.kind = .shfl md a b c recv ok)
    (site : e.pc = 2464 ∨ e.pc = 2512) : recv = b32 7 := by
  obtain ⟨pc, kd⟩ := e
  simp only at heq site
  subst heq
  exact seven k pc md a b c recv ok get site

private theorem pv_ne (a b : Fin 8) : pvPc a ≠ qkPc b := by revert a b; decide

private theorem bump_at (n : Cls → Nat) (e : Event) (p : Nat) :
    V5.SiteMachine.bump cls n e (.atPc p) = n (.atPc p) + (if e.pc == p then 1 else 0) := by
  simp [V5.SiteMachine.bump, cls]

set_option hygiene false in
local macro "quiet" : tactic => `(tactic| (
  have nq : ∀ j : Fin 8, (e.pc == qkPc j) = false := fun j => by
    rw [pc]; simp only [Site.pc]
    first | exact beq_false_of_ne (pv_ne _ j) | (fin_cases j <;> decide)
  refine ⟨by simp, fun j => ?_⟩
  have h1 := hc j
  simp only [bump_at, nq j, qpend, polls, D.limit] at h1 ⊢
  simpa using h1))

set_option hygiene false in
local macro "iterstep" : tactic => `(tactic| (
  have nq : ∀ j : Fin 8, (e.pc == qkPc j) = false := fun j => by
    rw [pc]; simp only [Site.pc]; fin_cases j <;> decide
  have inv' : 0 < i ∧ i ≤ low v ∧ low v ≤ 2147483646 := inv
  refine ⟨by simp [iterNext]; split_ifs <;> simp, fun j => ?_⟩
  have h1 := hc j
  simp only [bump_at, nq j, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at h1 ⊢
  by_cases h2 : i = low v <;> by_cases h3 : i + 1 < low v <;>
    simp [iterNext, h2, h3, qpend, polls, D.limit, runCount, inv'.2.2] at h1 ⊢ <;> omega))

/-- **One step keeps the QK count**: the broadcast of the QK loop is a 7 and the elected lane is
the leader, so no round skips its issues. -/
theorem qkCnt_step {L : Launch} {g k : Nat} {X : Execution} {d d' : D} {e : Event} {n : Cls → Nat}
    (hlead : ElectLead L g (X.tr g))
    (seven : ∀ k pc md a b c recv ok, X.get (g,k) = some ⟨pc,.shfl md a b c recv ok⟩ →
      (pc = 2464 ∨ pc = 2512) → recv = b32 7)
    (get : X.get (g,k) = some e) (pc : e.pc = d.site.pc) (inv : Inv d) (h : QkCnt d n)
    (move : next L g d e = some (some d')) : QkCnt d' (V5.SiteMachine.bump cls n e) := by
  obtain ⟨hs, hc⟩ := h
  obtain ⟨s,i,v⟩ := d
  cases s with
  | qkSkip => exact absurd rfl hs
  | setMaxReg =>
    simp only [next] at move
    obtain rfl := Option.some.inj (Option.some.inj move)
    quiet
  | ldNum =>
    simp only [next] at move
    split at move
    · rename_i bs _
      cases hw : Except.toOption (rebuild 3 bs) with
      | none => simp only [hw] at move; exact absurd move (by simp)
      | some v' =>
        simp only [hw] at move
        obtain rfl := Option.some.inj (Option.some.inj move)
        quiet
    · exact absurd move (by simp)
  | bar0 =>
    simp only [next] at move
    obtain rfl := Option.some.inj (Option.some.inj move)
    have nq : ∀ j : Fin 8, (e.pc == qkPc j) = false := fun j => by
      rw [pc]; simp only [Site.pc]; fin_cases j <;> decide
    have i0 : i = 0 := inv
    subst i0
    refine ⟨by simp [startSite]; split <;> simp, fun j => ?_⟩
    have h1 := hc j
    simp only [bump_at, nq j, qpend, polls, D.limit] at h1 ⊢
    by_cases hz : low v = 0 ∨ 2147483646 < low v
    · simp [startSite, hz, qpend, polls, D.limit, runCount] at h1 ⊢
      split_ifs <;> omega
    · simp [startSite, hz, qpend, polls, D.limit] at h1 ⊢
      omega
  | qkBar =>
    simp only [next] at move
    obtain rfl := Option.some.inj (Option.some.inj move)
    quiet
  | kvWait =>
    simp only [next] at move
    split at move
    · split at move
      · obtain rfl := Option.some.inj (Option.some.inj move)
        have nq : ∀ j : Fin 8, (e.pc == qkPc j) = false := fun j => by
          rw [pc]; simp only [Site.pc]; fin_cases j <;> decide
        refine ⟨by simp, fun j => ?_⟩
        have h1 := hc j
        simp only [bump_at, nq j, qpend, polls, D.limit, Bool.false_eq_true, ↓reduceIte,
          Nat.add_zero] at h1 ⊢
        omega
      · obtain rfl := Option.some.inj (Option.some.inj move)
        exact ⟨hs, fun j => by
          have h1 := hc j
          have nq : (e.pc == qkPc j) = false := by
            rw [pc]; simp only [Site.pc]; fin_cases j <;> decide
          simpa [bump_at, nq] using h1⟩
    · exact absurd move (by simp)
  | qkShfl =>
    simp only [next] at move
    split at move
    · rename_i md a b c recv ok heq
      obtain rfl := shfl_seven seven get heq (.inl (pc.trans rfl))
      obtain rfl := Option.some.inj (Option.some.inj move)
      simp only [seven_low_QkBalance, ↓reduceIte]
      quiet
    · exact absurd move (by simp)
  | qkBar2 =>
    simp only [next] at move
    obtain rfl := Option.some.inj (Option.some.inj move)
    quiet
  | qkElect =>
    simp only [next] at move
    split at move
    · rename_i mask inst lead heq
      have win := hlead _ (List.mem_of_getElem? get) mask inst lead heq
      split at move
      · obtain rfl := Option.some.inj (Option.some.inj move)
        quiet
      · rename_i no
        exact absurd win.symm no
    · exact absurd move (by simp)
  | qk j' =>
    simp only [next, issueNext] at move
    have same : ∀ a b : Fin 8, qkPc a = qkPc b → a = b := by decide
    have eq : ∀ j : Fin 8, (e.pc == qkPc j) = decide (j = j') := fun j => by
      rw [pc]; simp only [Site.pc]
      by_cases hj : j = j'
      · subst hj; simp
      · simp only [hj, decide_false, beq_eq_false_iff_ne]
        exact fun h => hj (same _ _ h.symm)
    split at move
    all_goals
      obtain rfl := Option.some.inj (Option.some.inj move)
      refine ⟨by simp, fun j => ?_⟩
      have h1 := hc j
      simp only [bump_at, eq j, qpend, polls, D.limit, Fin.val_mk] at h1 ⊢
      split_ifs at h1 ⊢ <;> simp_all <;> omega
  | qkCommit =>
    simp only [next] at move
    obtain rfl := Option.some.inj (Option.some.inj move)
    have inv' : i < low v ∧ low v ≤ 2147483646 := inv
    have nq : ∀ j : Fin 8, (e.pc == qkPc j) = false := fun j => by
      rw [pc]; simp only [Site.pc]; fin_cases j <;> decide
    refine ⟨by simp [afterQk, iterNext]; split_ifs <;> simp, fun j => ?_⟩
    have h1 := hc j
    have hlt : i ≠ low v := by omega
    simp only [bump_at, nq j, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at h1 ⊢
    rcases Nat.eq_zero_or_pos i with h0 | h0
    · subst h0
      have hlt0 : 0 ≠ low v := hlt
      by_cases h3 : 1 < low v <;>
        simp [afterQk, iterNext, hlt0, h3, qpend, polls, D.limit] at h1 ⊢ <;> omega
    · have h0' : i ≠ 0 := by omega
      by_cases h3 : i + 1 < low v <;>
        simp [afterQk, iterNext, hlt, h0', h3, qpend, polls, D.limit] at h1 ⊢ <;> omega
  | pvBar =>
    simp only [next] at move
    obtain rfl := Option.some.inj (Option.some.inj move)
    quiet
  | pWait =>
    simp only [next] at move
    split at move
    · split at move
      · obtain rfl := Option.some.inj (Option.some.inj move)
        quiet
      · obtain rfl := Option.some.inj (Option.some.inj move)
        quiet
    · exact absurd move (by simp)
  | pvShfl =>
    simp only [next] at move
    split at move
    · rename_i md a b c recv ok heq
      obtain rfl := shfl_seven seven get heq (.inr (pc.trans rfl))
      obtain rfl := Option.some.inj (Option.some.inj move)
      simp only [seven_low_QkBalance, ↓reduceIte]
      quiet
    · exact absurd move (by simp)
  | pvBar2 =>
    simp only [next] at move
    obtain rfl := Option.some.inj (Option.some.inj move)
    quiet
  | pvSkip =>
    simp only [next] at move
    obtain rfl := Option.some.inj (Option.some.inj move)
    iterstep
  | pvElect =>
    simp only [next] at move
    split at move
    · rename_i mask inst lead heq
      split at move
      · obtain rfl := Option.some.inj (Option.some.inj move)
        quiet
      · obtain rfl := Option.some.inj (Option.some.inj move)
        iterstep
    · exact absurd move (by simp)
  | pv j' =>
    simp only [next, issueNext] at move
    split at move <;> (obtain rfl := Option.some.inj (Option.some.inj move); quiet)
  | pvCommit1 =>
    simp only [next] at move
    obtain rfl := Option.some.inj (Option.some.inj move)
    quiet
  | pvCommit2 =>
    simp only [next] at move
    obtain rfl := Option.some.inj (Option.some.inj move)
    iterstep
  | finBar =>
    simp only [next] at move
    obtain rfl := Option.some.inj (Option.some.inj move)
    quiet
  | finElect =>
    simp only [next] at move
    split at move
    · rename_i mask inst lead heq
      split at move <;> (obtain rfl := Option.some.inj (Option.some.inj move); quiet)
    · exact absurd move (by simp)
  | finCommit =>
    simp only [next] at move
    obtain rfl := Option.some.inj (Option.some.inj move)
    quiet
  | bar1 =>
    simp only [next] at move
    obtain rfl := Option.some.inj (Option.some.inj move)
    quiet
  | setMaxRegInc =>
    simp only [next] at move
    obtain rfl := Option.some.inj (Option.some.inj move)
    quiet
  | dispatch => simp [next] at move

end PTX.Kernels.InklingRelDecode.Proof.Mma

end
end

/-! ## Mma.Export.BlockCommits -/

section

/-! # The block of a QK or PV issue

A QK issue of block `b` follows `b + 1` ready polls and `b - 1` PV polls and writes the score
buffer `b % 2`; a PV issue of block `b - 1` follows `b` PV polls and writes the accumulator. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Mma.Export
open PTX PTX.V5.Frame PTX.Kernels.InklingRelDecode.Proof.Frame5

private def qkLits_BlockCommits : List Nat := [2483,2486,2488,2490,2492,2494,2496,2498]

private def pvLits_BlockCommits : List Nat := [2530,2533,2535,2537,2539,2541,2543,2545]

private theorem qk_site_BlockCommits (s : Site) (hit : s.pc ∈ qkLits_BlockCommits)
    : ∃ j, s = .qk j := by
  cases s <;> first | exact ⟨_,rfl⟩ | exact absurd hit (by decide +kernel) |
    (rename_i j; fin_cases j <;> exact absurd hit (by decide +kernel))

private theorem pv_site_BlockCommits (s : Site) (hit : s.pc ∈ pvLits_BlockCommits)
    : ∃ j, s = .pv j := by
  cases s <;> first | exact ⟨_,rfl⟩ | exact absurd hit (by decide +kernel) |
    (rename_i j; fin_cases j <;> exact absurd hit (by decide +kernel))

/-- **A QK issue**: of block `b`, writing the score buffer of its parity. -/
public theorem qk_block {Q L m X g k pc dst s acc mask} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X)
    (base : ∀ {g k a bs}, X.get (g, k) = some ⟨13, .rd a bs⟩ →
      a.loc = ⟨.shared, g / L.block, L.sharedBase⟩ → a.size = 4 →
      bs = (V5.Core.b32 0).toBytes.map some)
    (he : X.get (g,k) = some ⟨pc,.tc (.mma dst s acc mask)⟩)
    (qk : ∃ j : Fin 8, pc = Lib.qkIssue j) :
    ∃ b, dst = 128*(b%2) ∧ V5.pollRound 2462 ((X.tr g).take k) = b+1 ∧
      V5.pollRound 2510 ((X.tr g).take k) = b-1 ∧ g%L.block/32 = 7 ∧
      ∀ j : Fin 8, pc = Lib.qkIssue j → acc = decide (j.val ≠ 0) ∧
        s.a = ⟨((L.sharedBase + 196608) / 16 + (2 * (j.val % 4) + 512 * (j.val / 4))) * 16, 0,
          1024, 0, false, false, .b128⟩ ∧
        s.b = ⟨((L.sharedBase + 32768 * (b % 3)) / 16 + (2 * (j.val % 4) + 1024 * (j.val / 4))) *
          16, 0, 1024, 0, false, false, .b128⟩ := by
  have lits : pc ∈ qkLits_BlockCommits := by
    obtain ⟨j,rfl⟩ := qk
    fin_cases j <;> decide
  have range : ∀ p ∈ qkLits_BlockCommits, 2422 < p ∧ p < 2557 := by decide +kernel
  obtain ⟨d, hs, pcs, warp, -, -, qr, pr, -⟩ :=
    Common.RoleView.mma_state_view hp hX hf he (fun _ => nofun) (range _ lits).1 (range _ lits).2
  obtain ⟨-, R, t, ins, o, ht, hz, hc, ff⟩ :=
    Common.RoleView.atMma_fired_zero hp hX base hs he (fun _ => nofun)
  change pc = d.site.pc at pcs
  subst pcs
  obtain ⟨st,i,v⟩ := d
  obtain ⟨jj,rfl⟩ := qk_site_BlockCommits st lits
  obtain ⟨dstEq,-,hacc⟩ := q_dst hz jj ht hc ff
  change V5.pollRound 2462 _ = i+1 at qr
  change V5.pollRound 2510 _ = i-1 at pr
  refine ⟨i,dstEq,qr,pr,warp,fun j hj => ?_⟩
  have same : ∀ j jj : Fin 8, Lib.qkIssue j = qkPc jj → j = jj := by decide
  obtain rfl := same j jj hj.symm
  obtain ⟨-, -, ha, hb, -⟩ := q_operands hp j ht hc ff
  exact ⟨hacc, ha, hb⟩

private theorem pv_block' {Q L m X g k pc dst s acc mask} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X)
    (base : ∀ {g k a bs}, X.get (g, k) = some ⟨13, .rd a bs⟩ →
      a.loc = ⟨.shared, g / L.block, L.sharedBase⟩ → a.size = 4 →
      bs = (V5.Core.b32 0).toBytes.map some)
    (he : X.get (g,k) = some ⟨pc,.tc (.mma dst s acc mask)⟩)
    (pv : ∃ j : Fin 8, pc = Lib.pvIssue j) :
    ∃ b, dst = 256 ∧ V5.pollRound 2510 ((X.tr g).take k) = b ∧ 1 ≤ b ∧
      V5.pollRound 2462 ((X.tr g).take k) ≤ b+1 ∧
      (∃ j : Fin 8, s.aTmem = some (128*((b-1)%2)+8*j.val)) ∧ g%L.block/32 = 7 ∧
      (∀ j : Fin 8, pc = Lib.pvIssue j → acc = decide (j.val ≠ 0 ∨ 2 ≤ b)) ∧
      (∀ j : Fin 8, pc = Lib.pvIssue j → s.aTmem = some (128 * ((b - 1) % 2) + 8 * j.val)) ∧
      ∀ j : Fin 8, pc = Lib.pvIssue j →
        s.b = ⟨((L.sharedBase + 98304 + 32768 * ((b - 1) % 3)) / 16 + 128 * j.val) * 16, 16384,
          1024, 0, false, false, .b128⟩ := by
  have lits : pc ∈ pvLits_BlockCommits := by
    obtain ⟨j,rfl⟩ := pv
    fin_cases j <;> decide
  have range : ∀ p ∈ pvLits_BlockCommits, 2422 < p ∧ p < 2557 := by decide +kernel
  obtain ⟨d, hs, pcs, warp, loop, -, qr, pr, -⟩ :=
    Common.RoleView.mma_state_view hp hX hf he (fun _ => nofun) (range _ lits).1 (range _ lits).2
  obtain ⟨-, R, t, ins, o, ht, hz, hc, ff⟩ :=
    Common.RoleView.atMma_fired_zero hp hX base hs he (fun _ => nofun)
  change pc = d.site.pc at pcs
  subst pcs
  obtain ⟨st,i,v⟩ := d
  obtain ⟨jj,rfl⟩ := pv_site_BlockCommits st lits
  obtain ⟨dstEq,aEq,-,hacc⟩ := v_dst hz jj ht hc ff
  change V5.pollRound 2510 _ = i at pr
  change V5.pollRound 2462 _ = min (i+1) (low v) at qr
  change 0 < i ∧ _ at loop
  obtain ⟨-, -, -, hb, -⟩ := v_operands hp jj ht hc ff
  have same : ∀ j jj : Fin 8, Lib.pvIssue j = pvPc jj → j = jj := by decide
  refine ⟨i,dstEq,pr,loop.1,by omega,⟨jj,aEq⟩,warp,fun j hj => ?_,fun j hj => ?_,
    fun j hj => ?_⟩
  · obtain rfl := same j jj hj.symm
    have := loop.1
    by_cases h0 : j.val = 0
    · simp only [h0, ↓reduceIte] at hacc
      rw [hacc]
      simp only [h0, ne_eq, not_true_eq_false, false_or]
      by_cases h1 : i = 1 <;> simp [h1]; omega
    · simp only [h0, ↓reduceIte] at hacc
      simp [hacc, h0]
  · obtain rfl := same j jj hj.symm
    simpa using aEq
  · obtain rfl := same j jj hj.symm
    exact hb


/-- **A PV issue**: of block `b - 1`, writing the accumulator. -/
public theorem pv_block {Q L m X g k pc dst s acc mask} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X)
    (base : ∀ {g k a bs}, X.get (g, k) = some ⟨13, .rd a bs⟩ →
      a.loc = ⟨.shared, g / L.block, L.sharedBase⟩ → a.size = 4 →
      bs = (V5.Core.b32 0).toBytes.map some)
    (he : X.get (g,k) = some ⟨pc,.tc (.mma dst s acc mask)⟩)
    (pv : ∃ j : Fin 8, pc = Lib.pvIssue j) :
    ∃ b, dst = 256 ∧ V5.pollRound 2510 ((X.tr g).take k) = b ∧ 1 ≤ b ∧
      V5.pollRound 2462 ((X.tr g).take k) ≤ b+1 ∧
      (∃ j : Fin 8, s.aTmem = some (128*((b-1)%2)+8*j.val)) ∧ g%L.block/32 = 7 ∧
      ∀ j : Fin 8, pc = Lib.pvIssue j → acc = true → 1 ≤ j.val ∨ 2 ≤ b := by
  obtain ⟨b, d, p, o, r, a, w, h, -, -⟩ := pv_block' hp hX hf base he pv
  refine ⟨b, d, p, o, r, a, w, fun j hj ha => ?_⟩
  have := h j hj
  rw [ha] at this
  have h2 := (by simpa using this.symm : ¬ j = 0 ∨ 2 ≤ b)
  rcases h2 with h2 | h2
  · left
    have := Fin.val_ne_of_ne h2
    simp at this
    omega
  · exact .inr h2

/-- **The accumulate flag of a PV issue**: step `0` of ordinal `1` overwrites, every other step
accumulates. -/
public theorem pv_acc {Q L m X g k pc dst s acc mask} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X)
    (base : ∀ {g k a bs}, X.get (g, k) = some ⟨13, .rd a bs⟩ →
      a.loc = ⟨.shared, g / L.block, L.sharedBase⟩ → a.size = 4 →
      bs = (V5.Core.b32 0).toBytes.map some)
    (he : X.get (g,k) = some ⟨pc,.tc (.mma dst s acc mask)⟩)
    (pv : ∃ j : Fin 8, pc = Lib.pvIssue j) :
    ∃ b, V5.pollRound 2510 ((X.tr g).take k) = b ∧
      (∀ j : Fin 8, pc = Lib.pvIssue j → acc = decide (j.val ≠ 0 ∨ 2 ≤ b)) ∧
      ∀ j : Fin 8, pc = Lib.pvIssue j → s.aTmem = some (128 * ((b - 1) % 2) + 8 * j.val) := by
  obtain ⟨b, -, p, -, -, -, -, h, hA, -⟩ := pv_block' hp hX hf base he pv
  exact ⟨b, p, h, hA⟩

/-- **The V operand of a PV issue** of block `b - 1`: the descriptor of its step, in the V tile
of the slot `(b - 1) % 3`. -/
public theorem pv_desc {Q L m X g k pc dst s acc mask} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X)
    (base : ∀ {g k a bs}, X.get (g, k) = some ⟨13, .rd a bs⟩ →
      a.loc = ⟨.shared, g / L.block, L.sharedBase⟩ → a.size = 4 →
      bs = (V5.Core.b32 0).toBytes.map some)
    (he : X.get (g,k) = some ⟨pc,.tc (.mma dst s acc mask)⟩)
    (pv : ∃ j : Fin 8, pc = Lib.pvIssue j) :
    ∃ b, V5.pollRound 2510 ((X.tr g).take k) = b ∧ ∀ j : Fin 8, pc = Lib.pvIssue j →
      s.b = ⟨((L.sharedBase + 98304 + 32768 * ((b - 1) % 3)) / 16 + 128 * j.val) * 16, 16384,
        1024, 0, false, false, .b128⟩ := by
  obtain ⟨b, -, p, -, -, -, -, -, -, d⟩ := pv_block' hp hX hf base he pv
  exact ⟨b, p, d⟩

end PTX.Kernels.InklingRelDecode.Proof.Mma.Export

end

/-! ## Mma.Export.Coll -/

section

namespace PTX.Kernels.InklingRelDecode.Proof.Mma.Export
open PTX

/-- The shuffle ordinal before either wait, as a function of the poll's own round
and the split length. The first shuffle belongs to Startup. -/
public theorem poll_shuffles {Q L m X g k e} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X)
    (_hw : g%L.block/32=7) (he : X.get (g,k)=some e) (hu : ∀ f,e.kind≠.ub f)
    (pc : e.pc=2462 ∨ e.pc=2510) :
    let es := (X.tr g).take k
    let r := V5.pollRound e.pc es
    let c := L.ctaidOf (g/L.block)
    es.countP Execution.isShfl = if e.pc=2462 then 1+r+(r-1)
      else 1+min (r+2) (Q.numIters (c.get .z) (c.get .x))+r := by
  obtain ⟨⟨s, i, v⟩, -, eq, -, loop, ref, hq, hp', bal⟩ :=
    Common.RoleView.mma_state_view hp hX hf he hu (by omega) (by omega)
  have only (s : Site) : (s.pc=2462 → s=.kvWait) ∧ (s.pc=2510 → s=.pWait) := by
    cases s <;> first | decide | (rename_i j; revert j; decide +kernel)
  dsimp only
  rcases pc with pc | pc
  · obtain rfl := (only s).1 (eq ▸ pc)
    simp only [pc, ↓reduceIte]
    change V5.pollRound 2462 _ = i at hq
    change V5.pollRound 2510 _ = i - 1 at hp'
    change ((X.tr g).take k).countP Execution.isShfl + 0 = _ at bal
    omega
  · obtain rfl := (only s).2 (eq ▸ pc)
    simp only [pc, show (2510 = 2462) = False by decide, ↓reduceIte]
    have limit := ref_count ref rfl
    change low v = _ at limit
    have pos : 0 < i := loop.1
    change V5.pollRound 2462 _ = min (i + 1) (low v) at hq
    change V5.pollRound 2510 _ = i - 1 at hp'
    change ((X.tr g).take k).countP Execution.isShfl + 0 = _ at bal
    rw [limit] at hq
    change V5.pollRound 2462 _ = min (i + 1) (Q.numIters _ _) at hq
    omega

/-- A KV-empty commit is past the ready broadcast for each ready poll in its prefix. -/
public theorem empty_shuffles {Q L m X g k sp} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X)
    (_warp : g%L.block/32=7) (he : X.get (g,k)=some ⟨2546,.tc (.commit sp)⟩) :
    let es := (X.tr g).take k
    let r := V5.pollRound 2462 es
    1+r+(r-1) ≤ es.countP Execution.isShfl := by
  obtain ⟨⟨s, i, v⟩, -, pc, -, -, -, ready, prob, bal⟩ :=
    Common.RoleView.mma_state_view hp hX hf he (by simp)
      (by decide : 2422 < 2546) (by decide : 2546 < 2557)
  have only (s : Site) : 2546 = s.pc → s = .pvCommit1 := by
    cases s <;> repeat' first | decide +kernel | (rename_i j; revert j)
  obtain rfl := only s pc
  change V5.pollRound 2462 _ = min (i + 1) (low v) at ready
  change V5.pollRound 2510 _ = i at prob
  change ((X.tr g).take k).countP Execution.isShfl + 0 = _ at bal
  dsimp only
  omega

end PTX.Kernels.InklingRelDecode.Proof.Mma.Export

end

/-! ## Mma.Export.CollLast -/

section

public section

/-! # What follows a blocking event of the MMA warp

A blocking event of the MMA warp is followed by a state at no collective. The machine does not
stop after it. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Mma.Export
open PTX PTX.V5.Frame PTX.Kernels.InklingRelDecode.Proof.Frame5

private theorem blk_sites : ∀ s : Mma.Site, s ≠ .dispatch → s.pc ∈ Lib.blockPcs →
    s = .setMaxReg ∨ s = .bar0 ∨ s = .bar1 ∨ s = .setMaxRegInc := by
  intro s
  cases s <;> repeat' first | decide +kernel | (rename_i j; revert j)

private theorem next_block {L g} (d : Mma.D) (e : Event) (hx : d.site ≠ .dispatch)
    (hb : d.site.pc ∈ Lib.blockPcs) :
    ∃ d', Mma.next L g d e = some (some d') ∧
      (isWarpAt d'.site.pc = true → (d.site.pc, d'.site.pc) ∈ Lib.pairs) := by
  rcases blk_sites _ hx hb with h | h | h | h <;> simp only [Mma.next, h]
  all_goals first
    | exact ⟨_, rfl, by intro h; dsimp only at h ⊢; revert h; decide +kernel⟩
    | (try simp only [Mma.startSite]
       repeat' split
       all_goals exact ⟨_, rfl, by intro h; dsimp only at h ⊢; revert h; decide +kernel⟩)

public theorem block {Q L m X g k e} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X)
    (he : X.get (g, k) = some e) (hu : ∀ f, e.kind ≠ .ub f) (nu : NoUbBefore X g k)
    (hr : 2422 ≤ e.pc ∧ e.pc < 2557) (hb : e.pc ∈ Lib.blockPcs) :
    Lib.BlockFacts (thread Q L) (CollAt Q L) X g k e :=
  Common.RoleView.mma_block hp hX hf he hu nu hr hb
    (fun d hx hpc => next_block d e hx (hpc ▸ hb))

end PTX.Kernels.InklingRelDecode.Proof.Mma.Export

end
end

/-! ## Mma.Export.CommitNext -/

section

/-! # The notification after the last PV step

The event after the last PV step of an iteration, if it is observed and not a fault, is the
empty-slot commit of that iteration's ordinal. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Mma.Export
open PTX PTX.V5.Frame PTX.Kernels.InklingRelDecode.Proof.Frame5

private theorem pv_seven (s : Site) (h : s.pc = Lib.pvIssue 7) : s = .pv 7 := by
  cases s <;> first | exact absurd h (by decide) | (rename_i j; fin_cases j <;>
    first | rfl | exact absurd h (by decide))

/-- **The empty commit follows the last PV step**. -/
public theorem pv_commit_next {Q L m X g k pc dst s acc mask ev} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X)
    (he : X.get (g,k) = some ⟨pc,.tc (.mma dst s acc mask)⟩) (h7 : pc = Lib.pvIssue 7)
    (hn : X.get (g,k+1) = some ev) (hu : ∀ f, ev.kind ≠ .ub f) :
    ∃ sp, ev = ⟨2546,.tc (.commit sp)⟩ ∧
      V5.pollRound 2510 ((X.tr g).take (k+1)) = V5.pollRound 2510 ((X.tr g).take k) := by
  subst h7
  have hg := V5.Frame.lt_of_get hX he
  have nuk (f : Fault) : (⟨Lib.pvIssue 7,.tc (.mma dst s acc mask)⟩ : Event).kind ≠ .ub f := nofun
  obtain ⟨⟨st, i, v⟩, hs, pcs, -⟩ := Common.RoleView.mma_state_view hp hX hf he nuk
    (by change 2422 < Lib.pvIssue 7; decide) (by change Lib.pvIssue 7 < 2557; decide)
  obtain rfl := pv_seven st pcs.symm
  obtain ⟨d', hd, keep⟩ := Common.RoleView.atMma_succ hp hX hf hs he hn hu
  simp only [Mma.next, Mma.issueNext] at hd
  obtain rfl := Option.some.inj (Option.some.inj hd)
  have hs' := keep (by simp)
  obtain ⟨pc', R, t, ins, o, hat, hc, ff⟩ := Common.RoleView.atMma_fired hp hX hs' hn hu
  have kind := commit_shape (R := R) hp hg .empty hat hc ff
  obtain ⟨epc, ek⟩ := ev
  change epc = 2546 at pc'
  change ek = _ at kind
  subst pc' kind
  refine ⟨_, rfl, ?_⟩
  rw [List.take_add_one, show (X.tr g)[k]? = _ from he]
  simp [V5.pollRound, V5.okPollAt]

end PTX.Kernels.InklingRelDecode.Proof.Mma.Export

end

/-! ## Mma.Export.Count -/

section

namespace PTX.Kernels.InklingRelDecode.Proof.Mma.Export
open PTX

private abbrev pcs := [2499,2546,2548,2553]

private theorem commit_pcs :
    V5.Domain.OpPcsFast kernel.code (Export.OpClass.isClass .tcCommit) pcs = true := by
  decide +kernel

private theorem commits (s : Site) : s.pc ∈ pcs → ∃ a : CommitSite, s = a.site := by
  cases s with
  | qkCommit => exact fun _ => ⟨.qk,rfl⟩
  | pvCommit1 => exact fun _ => ⟨.empty,rfl⟩
  | pvCommit2 => exact fun _ => ⟨.done,rfl⟩
  | finCommit => exact fun _ => ⟨.final,rfl⟩
  | qk j | pv j => fin_cases j <;> exact fun h => absurd h (by decide)
  | _ => exact fun h => absurd h (by decide)

private theorem commit_site {L m X g k pc sp} (hX : Consistent L kernel Assumptions.all m X)
    (he : X.get (g,k) = some ⟨pc,.tc (.commit sp)⟩) : pc ∈ pcs := by
  obtain ⟨_,bad⟩ | ⟨t,ins,o,_,hc,fire⟩ := V5.Core.get_source hX he
  · contradiction
  exact V5.Domain.OpPcsFast.mem commit_pcs hc (Export.OpClass.tcCommit_of fire rfl)

private theorem region : ∀ r ∈ pcs, 2422 < r ∧ r < 2557 := by decide

/-- Every observed commit is issued by warp seven, even before a CTA exits. -/
public theorem commit_warp {Q L m X g k pc sp} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X)
    (he : X.get (g,k)=some ⟨pc,.tc (.commit sp)⟩) : g%L.block/32=7 := by
  have ⟨lo,hi⟩ := region _ (commit_site hX he)
  exact Common.RoleView.mma_warp_of_range hp hX hf he (by simp) lo hi

/-- Each commit targets rank zero of the issuing CTA. The ready/empty slot counts use
the successful polls that the warp has already made on that half of the loop. -/
public theorem commit (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (hF : Follow Q L X) {g k pc : Nat} {sp : TcCommit.Spec} (hw : g % L.block / 32 = 7)
    (he : X.get (g,k) = some ⟨pc, .tc (.commit sp)⟩) :
    let es := (X.tr g).take k
    let c := g / L.block
    ∃ off, sp = ⟨.one, ⟨.shared,c,L.sharedBase + off⟩, 1, c, 1⟩ ∧
      ((pc = 2499 ∧ off = Iface.sReady ⟨(V5.pollRound 2462 es - 1) % 2, by omega⟩) ∨
       (pc = 2546 ∧ off = Iface.kvEmpty ⟨(V5.pollRound 2510 es - 1) % 3, by omega⟩) ∨
       (pc = 2548 ∧ off = Iface.oDone) ∨ (pc = 2553 ∧ off = Iface.oFinal)) := by
  have hpcs := commit_site hX he
  obtain ⟨R,⟨s,i,v⟩,t,ins,o,hat,_,hpc,hc,fire,hq,hp'⟩ :=
    Common.RoleView.mma_event_view hp hX hF hw he (fun _ => nofun)
      (region _ hpcs).1 (region _ hpcs).2
  change pc = s.pc at hpc
  obtain ⟨a,rfl⟩ := commits s (hpc ▸ hpcs)
  have hs := commit_shape hp (V5.Frame.lt_of_get hX he) a hat hc fire
  have hspec := TcKind.commit.inj (Kind.tc.inj hs)
  refine ⟨a.offset i,hspec,?_⟩
  cases a with
  | qk =>
    change V5.pollRound 2462 _ = i+1 at hq
    exact .inl ⟨hpc, by simp [CommitSite.offset, Iface.sReady, hq]⟩
  | empty =>
    change V5.pollRound 2510 _ = i at hp'
    exact .inr (.inl ⟨hpc, by simp [CommitSite.offset, Iface.kvEmpty, hp']⟩)
  | done => exact .inr (.inr (.inl ⟨hpc,rfl⟩))
  | final => exact .inr (.inr (.inr ⟨hpc,rfl⟩))

end PTX.Kernels.InklingRelDecode.Proof.Mma.Export

end

/-! ## Mma.Export.DoneCredit -/

section

namespace PTX.Kernels.InklingRelDecode.Proof.Mma.Export
open PTX PTX.V5.Frame PTX.Kernels.InklingRelDecode.Proof.Frame5

private theorem done_visit {Q L m X g k sp} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X)
    (_warp : g%L.block/32=7) (he : X.get (g,k)=some ⟨2548,.tc (.commit sp)⟩) :
    let i := V5.pollRound 2510 ((X.tr g).take k)
    0 < i ∧ ((X.tr g).take k).countP Execution.isShfl =
        1+min (i+1) (Lib.blocksOf Q L (g/L.block))+i ∧
      ∃ d : Mma.D, Common.RoleView.AtMma Q L X g k d ∧
        Mma.measure d = 30*(Lib.blocksOf Q L (g/L.block)+1-i) := by
  obtain ⟨⟨s, i, v⟩, hs, pc, -, loop, ref, hq, hp', bal⟩ :=
    Common.RoleView.mma_state_view hp hX hf he (by simp)
      (by decide : 2422 < 2548) (by decide : 2548 < 2557)
  have only (site : Site) : 2548=site.pc → site=.pvCommit2 := by
    cases site <;> repeat' first | decide +kernel | (rename_i j; revert j)
  obtain rfl := only s pc
  have limit := ref_count ref rfl
  change low v=Lib.blocksOf Q L (g/L.block) at limit
  change V5.pollRound 2462 _=min (i+1) (low v) at hq
  change V5.pollRound 2510 _=i at hp'
  change 0 < i ∧ i ≤ low v ∧ _ at loop
  change ((X.tr g).take k).countP Execution.isShfl + 0 = _ at bal
  dsimp only
  rw [hp']
  refine ⟨loop.1, by rw [← limit]; omega, _, hs, ?_⟩
  change 30*(low v+1-i)+0=_
  rw [limit, Nat.add_zero]

/-- The broadcast for a P poll precedes the elected lane's done notification. -/
public theorem done_shuffles {Q L m X g k sp} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X)
    (warp : g%L.block/32=7) (he : X.get (g,k)=some ⟨2548,.tc (.commit sp)⟩) :
    let i := V5.pollRound 2510 ((X.tr g).take k)
    0 < i ∧ ((X.tr g).take k).countP Execution.isShfl =
      1+min (i+1) (Lib.blocksOf Q L (g/L.block))+i :=
  ⟨(done_visit hp hX hf warp he).1,(done_visit hp hX hf warp he).2.1⟩

/-- A thread notifies the output consumer at most once at each successful PV poll ordinal. -/
public theorem done_unique {Q L m X g j k a b} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X) (words : RoleBytes L X)
    (warp : g%L.block/32=7) (first : X.get (g,j)=some ⟨2548,.tc (.commit a)⟩)
    (last : X.get (g,k)=some ⟨2548,.tc (.commit b)⟩)
    (ord : V5.pollRound 2510 ((X.tr g).take j)=V5.pollRound 2510 ((X.tr g).take k)) : j=k := by
  obtain ⟨_,_,d,fst,rank⟩ := done_visit hp hX hf warp first
  obtain ⟨_,_,s,snd,rank'⟩ := done_visit hp hX hf warp last
  have eq : Mma.measure d=Mma.measure s := rank.trans (ord ▸ rank'.symm)
  rcases lt_trichotomy j k with lt|hjk|gt
  · exact (eq.not_gt (Common.RoleView.atMma_later_measure hp hX hf words first rfl fst snd lt
      (List.getElem?_eq_some_iff.mp last).1.le)).elim
  · exact hjk
  · exact (eq.not_lt (Common.RoleView.atMma_later_measure hp hX hf words last rfl snd fst gt
      (List.getElem?_eq_some_iff.mp first).1.le)).elim

private def pvLits_DoneCredit : List Nat := [2530,2533,2535,2537,2539,2541,2543,2545]

private theorem pv_site_DoneCredit (s : Site) (hit : s.pc ∈ pvLits_DoneCredit) : ∃ j, s = .pv j
    := by
  cases s <;> first | exact ⟨_,rfl⟩ | exact absurd hit (by decide +kernel) |
    (rename_i j; fin_cases j <;> exact absurd hit (by decide +kernel))

/-- The rank of a PV issue's state: its block's offset, and the PV poll ordinal it follows. -/
private theorem pv_issue_rank {Q L m X g k pc dst s acc mask} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X)
    (second : X.get (g,k)=some ⟨pc,.tc (.mma dst s acc mask)⟩) (pv : pc ∈ pvLits_DoneCredit) :
    ∃ i jj : Nat, jj < 8 ∧ V5.pollRound 2510 ((X.tr g).take k)=i ∧
      ∃ d : Mma.D, Common.RoleView.AtMma Q L X g k d ∧
        Mma.measure d = 30*(Lib.blocksOf Q L (g/L.block)+1-i)+(28-(19+jj)) := by
  have range : ∀ p ∈ pvLits_DoneCredit, 2422 < p ∧ p < 2557 := by decide +kernel
  obtain ⟨⟨st, i, v⟩, hs, pcs, -, -, ref, -, pvr, -⟩ :=
    Common.RoleView.mma_state_view hp hX hf second (fun _ => nofun) (range _ pv).1 (range _ pv).2
  obtain ⟨jj,rfl⟩ := pv_site_DoneCredit st (by change pc = st.pc at pcs; exact pcs ▸ pv)
  have limit : low v = Lib.blocksOf Q L (g/L.block) := ref_count ref rfl
  exact ⟨i, jj.val, jj.isLt, pvr, _, hs, by change 30*(low v+1-i)+_ = _; rw [limit]; rfl⟩

/-- **A done commit before a PV issue has an earlier PV-poll ordinal.** -/
public theorem done_commit_lt {Q L m X g j k sp pc dst s acc mask} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X) (words : RoleBytes L X)
    (warp : g%L.block/32=7) (first : X.get (g,j)=some ⟨2548,.tc (.commit sp)⟩) (lt : j<k)
    (second : X.get (g,k)=some ⟨pc,.tc (.mma dst s acc mask)⟩)
    (pv : pc ∈ [2530,2533,2535,2537,2539,2541,2543,2545]) :
    V5.pollRound 2510 ((X.tr g).take j) < V5.pollRound 2510 ((X.tr g).take k) := by
  obtain ⟨pos,_,d,fst,rank⟩ := done_visit hp hX hf warp first
  obtain ⟨i,jj,jb,pvr,e,hs,rk⟩ := pv_issue_rank hp hX hf second pv
  have lr := Common.RoleView.atMma_later_measure hp hX hf words first rfl fst hs lt
    (List.getElem?_eq_some_iff.mp second).1.le
  rw [rank,rk] at lr
  rw [pvr]
  omega

end PTX.Kernels.InklingRelDecode.Proof.Mma.Export

end

/-! ## Mma.Export.Election -/

section

namespace PTX.Kernels.InklingRelDecode.Proof.Mma.Export
open PTX

private def sites :=
  [2499,2546,2548,2553] ++ (List.finRange 8).map qkPc ++ (List.finRange 8).map pvPc

private theorem won_site (s : Site) (h : s.pc ∈ sites) : s.won = true := by
  cases s <;> first | rfl | exact absurd h (by decide +kernel)

private theorem core_Election {Q L m X g k e} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X)
    (he : X.get (g,k) = some e) (hu : ∀ f, e.kind ≠ .ub f) (pc : e.pc ∈ sites) :
    Elected ((X.tr g).take k) (laneOf L g) := by
  have range : ∀ pc ∈ sites, 2422 < pc ∧ pc < 2557 := by decide +kernel
  exact Common.RoleView.mma_elected_view hp hX hf he hu (range _ pc).1 (range _ pc).2
    (fun s h => won_site s (h ▸ pc)) predecessor_won

/-- Every ordinary event at a winning Mma instruction has a prior election of its lane. -/
public theorem elected {Q L m X g k e} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X)
    (he : X.get (g,k) = some e) (hu : ∀ f, e.kind ≠ .ub f)
    (pc : e.pc ∈ [2499,2546,2548,2553]) :
    Elected ((X.tr g).take k) (laneOf L g) :=
  core_Election hp hX hf he hu (by simp only [sites,List.mem_append]; exact .inl (.inl pc))

/-- The QK and PV issues are winner-only too: the issuing lane was elected before. -/
public theorem elected_issue {Q L m X g k pc dst s acc mask} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X)
    (he : X.get (g,k) = some ⟨pc,.tc (.mma dst s acc mask)⟩)
    (issue : pc ∈ [2483,2486,2488,2490,2492,2494,2496,2498,
      2530,2533,2535,2537,2539,2541,2543,2545]) :
    Elected ((X.tr g).take k) (laneOf L g) :=
  core_Election hp hX hf he (fun _ => nofun)
    (by
      have all : ∀ p ∈ [2483,2486,2488,2490,2492,2494,2496,2498,
          2530,2533,2535,2537,2539,2541,2543,2545], p ∈ sites := by decide +kernel
      exact all _ issue)

end PTX.Kernels.InklingRelDecode.Proof.Mma.Export

end

/-! ## Mma.Export.EmptyCredit -/

section

namespace PTX.Kernels.InklingRelDecode.Proof.Mma.Export
open PTX PTX.V5.Frame PTX.Kernels.InklingRelDecode.Proof.Frame5

private theorem empty_visit {Q L m X g k sp} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X)
    (_warp : g%L.block/32=7) (he : X.get (g,k)=some ⟨2546,.tc (.commit sp)⟩) :
    let i := V5.pollRound 2510 ((X.tr g).take k)
    0 < i ∧ i ≤ V5.pollRound 2462 ((X.tr g).take k) ∧
      ∃ d : Mma.D, Common.RoleView.AtMma Q L X g k d ∧
        Mma.measure d = 30*(Lib.blocksOf Q L (g/L.block)+1-i)+1 := by
  obtain ⟨⟨s, i, v⟩, hs, pc, -, loop, ref, rq, pv, -⟩ :=
    Common.RoleView.mma_state_view hp hX hf he (by simp)
      (by decide : 2422 < 2546) (by decide : 2546 < 2557)
  have only (site : Site) : 2546=site.pc → site=.pvCommit1 := by
    cases site <;> repeat' first | decide +kernel | (rename_i j; revert j)
  obtain rfl := only s pc
  have limit := ref_count ref rfl
  change low v=Lib.blocksOf Q L (g/L.block) at limit
  change V5.pollRound 2462 _=min (i+1) (low v) at rq
  change V5.pollRound 2510 _=i at pv
  change 0 < i ∧ i ≤ low v ∧ _ at loop
  dsimp only
  rw [pv, rq]
  refine ⟨loop.1, by omega, _, hs, ?_⟩
  change 30*(low v+1-i)+1=_
  rw [limit]

/-- Every empty notification spends a completed PV poll and a ready poll. -/
public theorem empty_poll_bounds {Q L m X g k sp} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X)
    (warp : g%L.block/32=7) (he : X.get (g,k)=some ⟨2546,.tc (.commit sp)⟩) :
    0<V5.pollRound 2510 ((X.tr g).take k) ∧
      V5.pollRound 2510 ((X.tr g).take k)≤V5.pollRound 2462 ((X.tr g).take k) := by
  obtain ⟨pos,ready,_⟩ := empty_visit hp hX hf warp he
  exact ⟨pos,ready⟩

/-- A thread returns the KV slot at most once at each successful PV poll ordinal. -/
public theorem empty_unique {Q L m X g j k a b} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X) (words : RoleBytes L X)
    (warp : g%L.block/32=7) (first : X.get (g,j)=some ⟨2546,.tc (.commit a)⟩)
    (last : X.get (g,k)=some ⟨2546,.tc (.commit b)⟩)
    (ord : V5.pollRound 2510 ((X.tr g).take j)=V5.pollRound 2510 ((X.tr g).take k)) : j=k := by
  obtain ⟨_,_,d,fst,rank⟩ := empty_visit hp hX hf warp first
  obtain ⟨_,_,s,snd,rank'⟩ := empty_visit hp hX hf warp last
  have eq : Mma.measure d=Mma.measure s := rank.trans (ord ▸ rank'.symm)
  rcases lt_trichotomy j k with lt|hjk|gt
  · exact (eq.not_gt (Common.RoleView.atMma_later_measure hp hX hf words first rfl fst snd lt
      (List.getElem?_eq_some_iff.mp last).1.le)).elim
  · exact hjk
  · exact (eq.not_lt (Common.RoleView.atMma_later_measure hp hX hf words last rfl snd fst gt
      (List.getElem?_eq_some_iff.mp first).1.le)).elim

private def pvLits_EmptyCredit : List Nat := [2530,2533,2535,2537,2539,2541,2543,2545]

private theorem pv_site_EmptyCredit (s : Site) (hit : s.pc ∈ pvLits_EmptyCredit) :
    ∃ j, s = .pv j := by
  cases s <;> first | exact ⟨_,rfl⟩ | exact absurd hit (by decide +kernel) |
    (rename_i j; fin_cases j <;> exact absurd hit (by decide +kernel))

/-- An empty commit before a PV issue has an earlier PV ordinal: the issue of ordinal `i`
precedes the commit of ordinal `i` in the lane's rank. -/
public theorem commit_ord_lt {Q L m X g j k sp pc dst s acc mask} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X) (words : RoleBytes L X)
    (warp : g%L.block/32=7) (first : X.get (g,j)=some ⟨2546,.tc (.commit sp)⟩) (lt : j<k)
    (second : X.get (g,k)=some ⟨pc,.tc (.mma dst s acc mask)⟩)
    (pv : pc ∈ [2530,2533,2535,2537,2539,2541,2543,2545]) :
    V5.pollRound 2510 ((X.tr g).take j) < V5.pollRound 2510 ((X.tr g).take k) := by
  obtain ⟨_,_,d,fst,rank⟩ := empty_visit hp hX hf warp first
  have range : ∀ p ∈ pvLits_EmptyCredit, 2422 < p ∧ p < 2557 := by decide +kernel
  obtain ⟨⟨st, i, v⟩, hs, pcs, -, loop, ref, -, pvr, -⟩ :=
    Common.RoleView.mma_state_view hp hX hf second (by simp) (range _ pv).1 (range _ pv).2
  change pc = st.pc at pcs
  obtain ⟨jj,rfl⟩ := pv_site_EmptyCredit st (pcs ▸ pv)
  have limit := ref_count ref rfl
  change low v = Lib.blocksOf Q L (g/L.block) at limit
  change V5.pollRound 2510 _ = i at pvr
  change 0 < i ∧ i ≤ low v ∧ _ at loop
  have lenk := (List.getElem?_eq_some_iff.mp second).1.le
  have lr := Common.RoleView.atMma_later_measure hp hX hf words first rfl fst hs lt lenk
  rw [rank] at lr
  change 30*(low v+1-i)+(28-(19+jj.val)) < _ at lr
  have jb := jj.isLt
  rw [limit] at lr
  rw [pvr]
  omega

end PTX.Kernels.InklingRelDecode.Proof.Mma.Export

end

/-! ## Mma.Export.FinalCount -/

section

namespace PTX.Kernels.InklingRelDecode.Proof.Mma.Export
open PTX PTX.V5.Frame PTX.Kernels.InklingRelDecode.Proof.Frame5

private theorem final_at {Q L m X g k sp} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X)
    (get : X.get (g,k)=some ⟨2553,.tc (.commit sp)⟩) :
    ∃ d : Mma.D, Common.RoleView.AtMma Q L X g k d ∧ Mma.measure d = 3 := by
  obtain ⟨⟨s, i, v⟩, hs, pc, -⟩ := Common.RoleView.mma_state_view hp hX hf get (by simp)
    (by decide : 2422 < 2553) (by decide : 2553 < 2557)
  have only (s : Site) : 2553 = s.pc → s = .finCommit := by
    cases s <;> repeat' first | decide +kernel | (rename_i j; revert j)
  obtain rfl := only s pc
  exact ⟨_, hs, rfl⟩

/-- The final commit is issued at most once by each lane on any consistent prefix. -/
public theorem final_first {Q L m X g k sp} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X) (words : RoleBytes L X)
    (get : X.get (g,k)=some ⟨2553,.tc (.commit sp)⟩) :
    ∀ j<k, ∀ a, X.get (g,j)≠some ⟨2553,.tc (.commit a)⟩ := by
  intro j before a first
  obtain ⟨d, hs, rank⟩ := final_at hp hX hf get
  obtain ⟨s, ls, rs⟩ := final_at hp hX hf first
  have strict := Common.RoleView.atMma_later_measure hp hX hf words first rfl ls hs before
    (List.getElem?_eq_some_iff.mp get).1.le
  omega

private theorem issue_site_FinalCount (s : Site)
    (h : s.pc ∈ [2483,2486,2488,2490,2492,2494,2496,2498,
      2530,2533,2535,2537,2539,2541,2543,2545]) :
    (∃ j, s = .qk j) ∨ ∃ j, s = .pv j := by
  cases s <;> first | exact .inl ⟨_,rfl⟩ | exact .inr ⟨_,rfl⟩ | exact absurd h (by decide +kernel)

/-- **Every MMA issue of a lane is before its final commit**: the final commit's state has the
least rank, below every issue site. -/
public theorem mma_before_final {Q L m X g k sp k' pc dst s acc mask} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X) (words : RoleBytes L X)
    (get : X.get (g,k)=some ⟨2553,.tc (.commit sp)⟩)
    (hx : X.get (g,k')=some ⟨pc,.tc (.mma dst s acc mask)⟩)
    (issue : pc ∈ [2483,2486,2488,2490,2492,2494,2496,2498,
      2530,2533,2535,2537,2539,2541,2543,2545]) : k' < k := by
  by_contra! le
  rcases Nat.eq_or_lt_of_le le with rfl | lt
  · rw [get] at hx
    cases hx
  obtain ⟨d, hs, rank⟩ := final_at hp hX hf get
  have range : 2422 < pc ∧ pc < 2557 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at issue
    omega
  obtain ⟨⟨st, i, v⟩, hs', pcs, -, inv, -⟩ :=
    Common.RoleView.mma_state_view hp hX hf hx (fun _ => nofun) range.1 range.2
  have lr := Common.RoleView.atMma_later_measure hp hX hf words get rfl hs hs' lt
    (List.getElem?_eq_some_iff.mp hx).1.le
  change pc = st.pc at pcs
  rw [rank] at lr
  rcases issue_site_FinalCount st (pcs ▸ issue) with ⟨j, rfl⟩ | ⟨j, rfl⟩ <;>
    simp only [Mma.measure, Mma.Site.position] at lr <;>
    simp only [Mma.Inv] at inv <;> omega

end PTX.Kernels.InklingRelDecode.Proof.Mma.Export

end

/-! ## Mma.Export.Mbar -/

section

namespace PTX.Kernels.InklingRelDecode.Proof.Mma.Export
open PTX

variable {Q : Params} {L : Launch} {m : Mem0} {X : Execution} {g k pc q : Nat}
  {l : Loc} {ok acq : Bool} {sc : MbarScope}

private theorem poll_pc (s : Site) :
    (s.pc = 2462 → s = .kvWait) ∧ (s.pc = 2510 → s = .pWait) := by
  cases s <;> first | decide | (rename_i j; fin_cases j <;> decide)

/-- Both MMA poll objects, including the parity fed to try_wait, are determined by
the successful polls preceding the observation on this lane. -/
public theorem poll (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (hf : Follow Q L X) (hw : g % L.block / 32 = 7) (hs : pc = 2462 ∨ pc = 2510)
    (he : Occurs L X g k ⟨pc, .wait l q ok acq sc⟩) :
    let n := V5.pollRound pc ((X.tr g).take k)
    acq = true ∧ sc = .cta ∧
      (pc = 2462 ∧ l = Iface.kvReadyLoc L (g / L.block) ⟨n % 3, by omega⟩ ∧ q = n / 3 % 2 ∨
       pc = 2510 ∧ l = ⟨.shared, g / L.block, L.sharedBase + Iface.pReady ⟨n % 2, by omega⟩⟩ ∧
         q = n / 2 % 2) := by
  obtain ⟨R,⟨s,i,v⟩,t,ins,o,hat,_,hpc,hc,fire,hq,hp'⟩ :=
    Common.RoleView.mma_occ_view hp hX hf hw he (fun _ => nofun) (by change 2422 < pc; omega)
      (by change pc < 2557; omega)
  change pc = s.pc at hpc
  rcases hs with rfl | rfl
  · obtain rfl := (poll_pc s).1 hpc.symm
    obtain ⟨_,hk⟩ := ready_poll hp hat hc fire
    obtain ⟨hl,hpar,_,ha,hsc⟩ := Kind.wait.inj hk
    change V5.pollRound 2462 _ = i at hq
    exact ⟨ha,hsc,.inl ⟨rfl,hq.symm ▸ hl,hq.symm ▸ hpar⟩⟩
  · obtain rfl := (poll_pc s).2 hpc.symm
    obtain ⟨_,hk⟩ := p_poll hp hat hc fire
    obtain ⟨hl,hpar,_,ha,hsc⟩ := Kind.wait.inj hk
    change V5.pollRound 2510 _ = i - 1 at hp'
    dsimp only
    simp only [Iface.kvReadyLoc, Iface.kvReady, Iface.pReady, hp']
    exact ⟨ha,hsc,.inr ⟨trivial,hl,hpar⟩⟩

end PTX.Kernels.InklingRelDecode.Proof.Mma.Export

end

/-! ## Mma.Export.PvOrdinal -/

section

/-! # A PV step has an ordinal of a block

A PV issue of a lane of the MMA warp is made at a PV site of the loop, after as many PV polls as
the loop's counter, which is at most the number of blocks. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Mma.Export
open PTX PTX.V5.Frame PTX.Kernels.InklingRelDecode.Proof.Frame5

private theorem pv_site' (j : Fin 8) : ∀ s : Site, pvPc j = s.pc → s = .pv j := by
  fin_cases j <;> intro s <;> cases s <;>
    repeat' first | decide +kernel | (rename_i j'; revert j')

/-- **The PV polls before a PV issue are at most the number of blocks.** -/
public theorem pv_ordinal_le {Q L m X g k d s acc mask} {j : Fin 8} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X)
    (_warp : g % L.block / 32 = 7)
    (he : X.get (g, k) = some ⟨Lib.pvIssue j, .tc (.mma d s acc mask)⟩) :
    V5.pollRound 2510 ((X.tr g).take k) ≤ Lib.blocksOf Q L (g / L.block) := by
  have pcs : Lib.pvIssue j = pvPc j := by fin_cases j <;> rfl
  have range : 2422 < pvPc j ∧ pvPc j < 2557 := by fin_cases j <;> decide
  obtain ⟨⟨st, i, v⟩, -, pc, -, loop, ref, -, pv, -⟩ :=
    Common.RoleView.mma_state_view hp hX hf he (by simp)
      (by rw [pcs]; exact range.1) (by rw [pcs]; exact range.2)
  obtain rfl := pv_site' j st (by rw [← pcs]; exact pc)
  have limit := ref_count ref rfl
  change low v = Lib.blocksOf Q L (g / L.block) at limit
  change V5.pollRound 2510 _ = i at pv
  change 0 < i ∧ i ≤ low v ∧ _ at loop
  rw [pv]
  omega

end PTX.Kernels.InklingRelDecode.Proof.Mma.Export

end

/-! ## Mma.Export.ScoreCredit -/

section

namespace PTX.Kernels.InklingRelDecode.Proof.Mma.Export
open PTX PTX.V5.Frame PTX.Kernels.InklingRelDecode.Proof.Frame5

private theorem score_visit {Q L m X g k sp} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X)
    (_warp : g%L.block/32=7) (he : X.get (g,k)=some ⟨2499,.tc (.commit sp)⟩) :
    let i := V5.pollRound 2462 ((X.tr g).take k)
    0 < i ∧ i ≤ Lib.blocksOf Q L (g/L.block) ∧
      V5.pollRound 2510 ((X.tr g).take k)=i-2 ∧
      ∃ d : Mma.D, Common.RoleView.AtMma Q L X g k d ∧
        Mma.measure d = 30*(Lib.blocksOf Q L (g/L.block)+1-(i-1))+15 := by
  obtain ⟨⟨s, i, v⟩, hs, pc, -, loop, ref, rq, pv, -⟩ :=
    Common.RoleView.mma_state_view hp hX hf he (by simp)
      (by decide : 2422 < 2499) (by decide : 2499 < 2557)
  have only (site : Site) : 2499=site.pc → site=.qkCommit := by
    cases site <;> repeat' first | decide +kernel | (rename_i j; revert j)
  obtain rfl := only s pc
  have limit := ref_count ref rfl
  change low v=Lib.blocksOf Q L (g/L.block) at limit
  change V5.pollRound 2462 _=i+1 at rq
  change V5.pollRound 2510 _=i-1 at pv
  change i<low v ∧ _ at loop
  dsimp only
  rw [pv, rq]
  refine ⟨by omega, by omega, by omega, _, hs, ?_⟩
  change 30*(low v+1-i)+15=_
  rw [limit]
  omega

/-- A score notification for block `r` is issued after `r+1` ready polls and `r-1` PV polls:
the PV polls trail the ready polls by two. -/
public theorem score_polls {Q L m X g k sp} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X)
    (warp : g%L.block/32=7) (he : X.get (g,k)=some ⟨2499,.tc (.commit sp)⟩) :
    0<V5.pollRound 2462 ((X.tr g).take k) ∧
      V5.pollRound 2462 ((X.tr g).take k)≤Lib.blocksOf Q L (g/L.block) ∧
      V5.pollRound 2510 ((X.tr g).take k)=V5.pollRound 2462 ((X.tr g).take k)-2 := by
  obtain ⟨a,b,c,_⟩ := score_visit hp hX hf warp he
  exact ⟨a,b,c⟩

/-- A thread notifies the score consumer at most once at each ready-poll ordinal. -/
public theorem score_unique {Q L m X g j k a b} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X) (words : RoleBytes L X)
    (warp : g%L.block/32=7) (first : X.get (g,j)=some ⟨2499,.tc (.commit a)⟩)
    (last : X.get (g,k)=some ⟨2499,.tc (.commit b)⟩)
    (ord : V5.pollRound 2462 ((X.tr g).take j)=V5.pollRound 2462 ((X.tr g).take k)) : j=k := by
  obtain ⟨_,_,pj,d,fst,rank⟩ := score_visit hp hX hf warp first
  obtain ⟨_,_,pk,s,snd,rank'⟩ := score_visit hp hX hf warp last
  have eq : Mma.measure d=Mma.measure s := by rw [rank, rank', ord]
  rcases lt_trichotomy j k with lt|eq'|gt
  · exact (eq.not_gt (Common.RoleView.atMma_later_measure hp hX hf words first rfl fst snd lt
      (List.getElem?_eq_some_iff.mp last).1.le)).elim
  · exact eq'
  · exact (eq.not_lt (Common.RoleView.atMma_later_measure hp hX hf words last rfl snd fst gt
      (List.getElem?_eq_some_iff.mp first).1.le)).elim

private def qkLits_ScoreCredit : List Nat := [2483,2486,2488,2490,2492,2494,2496,2498]

private theorem qk_site_ScoreCredit (s : Site) (hit : s.pc ∈ qkLits_ScoreCredit)
    : ∃ j, s = .qk j := by
  cases s <;> first | exact ⟨_,rfl⟩ | exact absurd hit (by decide +kernel) |
    (rename_i j; fin_cases j <;> exact absurd hit (by decide +kernel))

/-- **A score commit before a QK issue has an earlier ready-poll ordinal.** -/
public theorem score_commit_lt {Q L m X g j k sp pc dst s acc mask} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X) (words : RoleBytes L X)
    (warp : g%L.block/32=7) (first : X.get (g,j)=some ⟨2499,.tc (.commit sp)⟩) (lt : j<k)
    (second : X.get (g,k)=some ⟨pc,.tc (.mma dst s acc mask)⟩)
    (qk : pc ∈ [2483,2486,2488,2490,2492,2494,2496,2498]) :
    V5.pollRound 2462 ((X.tr g).take j) < V5.pollRound 2462 ((X.tr g).take k) := by
  obtain ⟨pos,_,_,d,fst,rank⟩ := score_visit hp hX hf warp first
  have range : ∀ p ∈ qkLits_ScoreCredit, 2422 < p ∧ p < 2557 := by decide +kernel
  obtain ⟨⟨st, i, v⟩, hs, pcs, -, -, ref, qr, -, -⟩ :=
    Common.RoleView.mma_state_view hp hX hf second (by simp) (range _ qk).1 (range _ qk).2
  change pc = st.pc at pcs
  obtain ⟨jj,rfl⟩ := qk_site_ScoreCredit st (pcs ▸ qk)
  have limit := ref_count ref rfl
  change low v = Lib.blocksOf Q L (g/L.block) at limit
  change V5.pollRound 2462 _ = i+1 at qr
  have lenk := (List.getElem?_eq_some_iff.mp second).1.le
  have lr := Common.RoleView.atMma_later_measure hp hX hf words first rfl fst hs lt lenk
  rw [rank] at lr
  change 30*(low v+1-i)+(28-(5+jj.val)) < _ at lr
  have jb := jj.isLt
  rw [limit] at lr
  rw [qr]
  omega

end PTX.Kernels.InklingRelDecode.Proof.Mma.Export

end

/-! ## Mma.Export.ShuffleTotal -/

section

namespace PTX.Kernels.InklingRelDecode.Proof.Mma.Export
open PTX PTX.V5.Progress PTX.V5.Frame PTX.Kernels.InklingRelDecode.Proof.Frame5
open PTX.V5.Core (countP_take_mono)

private theorem toward_dispatch {L g d e dn} (step : next L g d e=some (some dn))
    (ret : dn.site=.dispatch) : d.site=.setMaxRegInc := by
  obtain ⟨s,i,v⟩ := d
  cases s <;> try rfl
  all_goals simp only [next] at step
  all_goals repeat' split at step
  all_goals try contradiction
  all_goals try (rename_i bs _; cases h : (rebuild 3 bs).toOption <;> simp [h] at step)
  all_goals cases step
  all_goals simp only [afterQk,iterNext,issueNext,startSite] at ret
  all_goals repeat' split at ret
  all_goals contradiction

/-- Even a lane that loses every election executes both broadcasts for each block
before returning to dispatch. The startup broadcast contributes ordinal zero. -/
public theorem exited_shuffles {Q L m X g k pc} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X)
    (words : RoleBytes L X) (hu : NoUbLane X g) (warp : g%L.block/32=7)
    (exit : X.get (g,k)=some ⟨pc,.exit⟩) :
    1+2*Lib.blocksOf Q L (g/L.block)≤((X.tr g).take k).countP Execution.isShfl := by
  by_contra! short
  have hg := lt_of_get hX exit
  let cap := Lib.Slots.finish+285
  have no : threadTime (scheduleV Q L) X g≤cap ∧ ∀ u p, X.get (g,u)≠some ⟨p,.exit⟩ := by
    apply Common.RoleView.mma_deadline_view hp hX hf words hu hg warp
      (by decide : 284 < Lib.Slots.finish + 285) Inv rfl
      (fun d good => Nat.le_trans (time_bounds good).2 (by omega))
    intro d u e get nu good hs inv ref countQ countP bal
    refine ⟨fun eq => by have := (time_bounds good).2; omega,
      fun dn go => ⟨inv_next good go, fun back => ?_⟩⟩
    have lim := ref_count ref (by rw [toward_dispatch go back]; rfl)
    obtain ⟨s, i, v⟩ := d
    obtain rfl : s = .setMaxRegInc := toward_dispatch go back
    change low v = Lib.blocksOf Q L (g / L.block) at lim
    change V5.pollRound 2462 ((X.tr g).take u) = runCount (low v) at countQ
    change V5.pollRound 2510 ((X.tr g).take u) = runCount (low v) at countP
    change ((X.tr g).take u).countP Execution.isShfl + 0 = _ at bal
    have valid : Lib.blocksOf Q L (g / L.block) ≤ 2147483646 := Lib.iter_admitted hp hg
    simp only [lim, runCount, valid, ite_true] at countQ countP
    have moves : u ≤ k := by
      have len := (List.getElem?_eq_some_iff.mp get).1
      have done := Execution.exit_last hX hg exit
      change u < (X.tr g).length at len
      omega
    have mono := countP_take_mono Execution.isShfl (X.tr g) moves
    omega
  exact no.2 k pc exit

/-- **A lane of the MMA warp that exited polled `kv_ready` once per block**: a lane that loses
every election still polls (the poll count is the lane's, not the leader's). -/
public theorem exited_polls {Q L m X g k pc} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X)
    (words : RoleBytes L X) (hu : NoUbOutside L X) (warp : g%L.block/32=7)
    (exit : X.get (g,k)=some ⟨pc,.exit⟩) :
    Lib.blocksOf Q L (g/L.block)≤V5.pollRound 2462 ((X.tr g).take k) := by
  by_contra! short
  have hg := lt_of_get hX exit
  let cap := Lib.Slots.finish+285
  have no : threadTime (scheduleV Q L) X g≤cap ∧ ∀ u p, X.get (g,u)≠some ⟨p,.exit⟩ := by
    apply Common.RoleView.mma_deadline_view hp hX hf words (hu.worker (by omega)) hg warp
      (by decide : 284 < Lib.Slots.finish + 285) Inv rfl
      (fun d good => Nat.le_trans (time_bounds good).2 (by omega))
    intro d u e get nu good hs inv ref countQ countP bal
    refine ⟨fun eq => by have := (time_bounds good).2; omega,
      fun dn go => ⟨inv_next good go, fun back => ?_⟩⟩
    have lim := ref_count ref (by rw [toward_dispatch go back]; rfl)
    obtain ⟨s, i, v⟩ := d
    obtain rfl : s = .setMaxRegInc := toward_dispatch go back
    change low v = Lib.blocksOf Q L (g / L.block) at lim
    change V5.pollRound 2462 ((X.tr g).take u) = runCount (low v) at countQ
    have valid : Lib.blocksOf Q L (g / L.block) ≤ 2147483646 := Lib.iter_admitted hp hg
    simp only [lim, runCount, valid, ite_true] at countQ
    have moves : u ≤ k := by
      have len := (List.getElem?_eq_some_iff.mp get).1
      have done := Execution.exit_last hX hg exit
      change u < (X.tr g).length at len
      omega
    have mono : V5.pollRound 2462 ((X.tr g).take u) ≤ V5.pollRound 2462 ((X.tr g).take k) :=
      countP_take_mono (V5.okPollAt 2462) (X.tr g) moves
    omega
  exact no.2 k pc exit

end PTX.Kernels.InklingRelDecode.Proof.Mma.Export

end

/-! ## Mma.Export.Time -/

section

namespace PTX.Kernels.InklingRelDecode.Proof.Mma.Export
open PTX PTX.V5.Progress

/-- Both waits have an outstanding block. The PV consumes block r in iteration r+1. -/
public theorem wait_time {Q L m X g p l q ok ac sc} (hp : Pre Q L m) (hf : Follow Q L X)
    (hn : NextEv L kernel Assumptions.all m X g ⟨p,.wait l q ok ac sc⟩)
    (pcs : p=2462 ∨ p=2510) :
    let r := V5.pollRound p (X.tr g)
    r < Lib.blocksOf Q L (g/L.block) ∧ threadTime (scheduleV Q L) X g =
      (if p=2462 then Lib.Slots.readyWait r else Lib.Slots.probWait r) :=
  Common.RoleView.mma_next_wait_time hp hf hn pcs

end PTX.Kernels.InklingRelDecode.Proof.Mma.Export

end

/-! ## Mma.Export.CommitOrder -/

section

namespace PTX.Kernels.InklingRelDecode.Proof.Mma.Export
open PTX PTX.V5.Frame PTX.Kernels.InklingRelDecode.Proof.Frame5

private theorem pv_site_CommitOrder (s : Site) (pc : s.pc = 2546 ∨ s.pc = 2548) :
    s = .pvCommit1 ∨ s = .pvCommit2 := by
  cases s <;> first | exact .inl rfl | exact .inr rfl | exact absurd pc (by decide) |
    (rename_i i; fin_cases i <;> exact absurd pc (by decide))

private theorem exit_site {L m X g k pc} (hX : Consistent L kernel Assumptions.all m X)
    (he : X.get (g,k) = some ⟨pc,.exit⟩) : pc = 2855 := by
  obtain ⟨_,bad⟩ | ⟨_,_,_,_,hc,fire⟩ := V5.Core.get_source hX he
  · cases bad
  simpa [Lib.retPcs] using Lib.ret_pc' hc fire rfl

private theorem late_site (s : Site) (h : s.beforeFinal = true) :
    s.pc ≠ 2855 ∧ Lib.finalSync s.pc = false := by
  cases s <;> first | (exact absurd h (by decide)) | (constructor <;> decide) |
    (rename_i i; fin_cases i <;> (constructor <;> decide))

private theorem issue_site_CommitOrder (s : Site)
    (h : s.pc ∈ [2483,2486,2488,2490,2492,2494,2496,2498,
      2530,2533,2535,2537,2539,2541,2543,2545]) : s.beforeFinal = true := by
  cases s <;> first | rfl | exact absurd h (by decide)

/-- A lane of the MMA warp that wins its election and later reaches a final position (its
return, or its final rendezvous) has issued its final notification after every event of a
beforeFinal site. -/
private theorem later_core {Q L m X g k pc kd z pz kz} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X)
    (he : X.get (g,k) = some ⟨pc,kd⟩) (nuk : ∀ f, kd ≠ .ub f) (rlo : 2422 < pc) (rhi : pc < 2557)
    (ne : pc ≠ 2553) (live : ∀ s : Site, s.pc = pc → s.beforeFinal = true)
    (won : Elected ((X.tr g).take k) (laneOf L g))
    (lastGet : X.get (g,z) = some ⟨pz,kz⟩) (nuz : ∀ f, kz ≠ .ub f) (hk : k ≤ z)
    (late : pz = 2855 ∨ Lib.finalSync pz = true) :
    ∃ j > k, ∃ sp', X.get (g,j) = some ⟨2553,.tc (.commit sp')⟩ := by
  have hg := V5.Frame.lt_of_get hX he
  obtain ⟨d, hs, hpc, -⟩ := Common.RoleView.mma_state_view hp hX hf he nuk rlo rhi
  change pc = d.site.pc at hpc
  have hv := live d.site hpc.symm
  have wins := Lib.electLead_of_elected hX (show Elected (X.tr g) (laneOf L g) from
    let ⟨ev,hev,ew⟩ := won
    ⟨ev,(List.take_sublist k _).subset hev,ew⟩)
  have hz : z < (X.tr g).length := (List.getElem?_eq_some_iff.mp lastGet).1
  have ordinary {j ev} (hj : j ≤ z) (get : X.get (g,j) = some ev) : ∀ f, ev.kind ≠ .ub f := by
    rcases hj.lt_or_eq with h | rfl
    · exact Frame5.noUbBefore_of_get hX lastGet _ h _ get
    · obtain rfl := Option.some.inj (get.symm.trans lastGet)
      exact nuz
  by_contra! missing
  have alive (j : Nat) (lo : k ≤ j) (hi : j ≤ z) : ∃ s : Mma.D,
      Common.RoleView.AtMma Q L X g j s ∧ s.site.beforeFinal = true := by
    induction j,lo using Nat.le_induction with
    | base => exact ⟨_, hs, hv⟩
    | succ j lo ih =>
      obtain ⟨s, hst, live⟩ := ih (by omega)
      obtain ⟨ee,get⟩ : ∃ ev, X.get (g,j) = some ev :=
        ⟨_,List.getElem?_eq_getElem (by omega : j < (X.tr g).length)⟩
      have get' : ∃ ev, X.get (g,j+1) = some ev :=
        ⟨_,List.getElem?_eq_getElem (by omega : j+1 < (X.tr g).length)⟩
      obtain ⟨ev',nxt⟩ := get'
      have nf : s.site ≠ .finCommit := by
        rintro final
        obtain ⟨site,i,v⟩ := s
        change site = .finCommit at final
        subst site
        obtain ⟨pc', R, t, ins, o, hat, hc, fire⟩ :=
          Common.RoleView.atMma_fired hp hX hst get (ordinary (by omega) get)
        change ee.pc = 2553 at pc'
        have jl : k < j := by
          rcases lo.lt_or_eq with lt | rfl
          · exact lt
          · obtain rfl := Option.some.inj (get.symm.trans he)
            change pc = 2553 at pc'
            exact absurd pc' ne
        have kind := commit_shape (R := R) (i := i) (v := v)
          hp hg .final hat hc fire
        have eq : ee = ⟨2553,.tc (.commit (CommitSite.final.spec L g i))⟩ := by
          cases ee
          congr 1
        exact missing j jl _ (eq ▸ get)
      obtain ⟨s', hn, keep⟩ := Common.RoleView.atMma_succ hp hX hf hst get nxt (ordinary hi nxt)
      have live' := stays_before hn live nf (wins ee (List.mem_of_getElem? get))
      exact ⟨s', keep (fun h => by rw [h] at live'; cases live'), live'⟩
  obtain ⟨s, hst, hbf⟩ := alive z hk le_rfl
  have pc' := (Common.RoleView.atMma_fired hp hX hst lastGet nuz).1
  change pz = s.site.pc at pc'
  obtain ⟨no2855,nofin⟩ := late_site s.site hbf
  rcases late with h | h
  · exact no2855 (pc'.symm.trans h)
  · rw [pc'] at h
    rw [nofin] at h
    cases h

/-- In a CTA that exited, the winner of either selected PV commit also issues
its final notification. A finite prefix alone need not contain the final election. -/
private theorem later_of_exit {Q L m X g k pc sp} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X)
    (he : X.get (g,k) = some ⟨pc,.tc (.commit sp)⟩) (sel : pc = 2546 ∨ pc = 2548)
    (hex : ∃ pc, (X.tr g).getLast? = some ⟨pc,.exit⟩) :
    ∃ j > k, ∃ sp', X.get (g,j) = some ⟨2553,.tc (.commit sp')⟩ := by
  obtain ⟨pex,last⟩ := hex
  have lastGet : X.get (g,(X.tr g).length-1) = some ⟨pex,.exit⟩ := by
    change (X.tr g)[(X.tr g).length-1]? = _
    rwa [← List.getLast?_eq_getElem?]
  obtain rfl := exit_site hX lastGet
  have hl : k < (X.tr g).length := (List.getElem?_eq_some_iff.mp he).1
  obtain ⟨ev,hev,ew⟩ := elected hp hX hf he (fun _ => nofun)
    (by change pc ∈ _; rcases sel with rfl | rfl <;> decide)
  exact later_core hp hX hf he (fun _ => nofun) (by omega) (by omega) (by omega)
    (fun s h => by rcases pv_site_CommitOrder s (h ▸ sel) with rfl | rfl <;> rfl)
        ⟨ev,hev,ew⟩ lastGet
    (fun _ => nofun) (by omega) (.inl rfl)

/-- **A lane that issued an MMA and reaches its final rendezvous issued its final
notification after it.** -/
public theorem later_of_sync {Q L m X g k pc dst s acc mask z pz} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X)
    (he : X.get (g,k) = some ⟨pc,.tc (.mma dst s acc mask)⟩)
    (issue : pc ∈ [2483,2486,2488,2490,2492,2494,2496,2498,
      2530,2533,2535,2537,2539,2541,2543,2545])
    (hz : X.get (g,z) = some ⟨pz,.bar 0 none .sync⟩) (hk : k ≤ z)
    (fin : Lib.finalSync pz = true) :
    ∃ j > k, ∃ sp', X.get (g,j) = some ⟨2553,.tc (.commit sp')⟩ := by
  have arith := issue
  simp only [List.mem_cons, List.not_mem_nil, or_false] at arith
  exact later_core hp hX hf he (fun _ => nofun) (by omega) (by omega) (by omega)
    (fun st h => issue_site_CommitOrder st (h ▸ issue)) (elected_issue hp hX hf he issue) hz
    (fun _ => nofun) hk (.inr fin)

public theorem later_final {Q L m X g k pc sp} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X)
    (he : X.get (g,k) = some ⟨pc,.tc (.commit sp)⟩) (sel : pc = 2546 ∨ pc = 2548)
    (hex : CtaExited L X (g / L.block)) :
    ∃ j > k, ∃ sp', X.get (g,j) = some ⟨2553,.tc (.commit sp')⟩ :=
  later_of_exit hp hX hf he sel (hex g (V5.Frame.lt_of_get hX he) rfl)

public theorem commitAfterPV {Q L m X} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X) :
    Iface.CommitAfterPV L X := by
  intro hc g k pc sp he sel
  rcases hc.1 g (V5.Frame.lt_of_get hX he) with h | hx
  · have hm := List.mem_of_getElem? he
    rw [h.1] at hm
    cases hm
  · exact later_of_exit hp hX hf he sel hx

end PTX.Kernels.InklingRelDecode.Proof.Mma.Export

end

/-! ## Mma.Export.Operands -/

section

namespace PTX.Kernels.InklingRelDecode.Proof.Mma.Export
open PTX PTX.Proof
open PTX.V5.Core (countP_take_mono)

private def positions_Operands := (List.finRange 8).map qkPc ++ (List.finRange 8).map pvPc

private theorem checked_Operands :
    V5.Domain.OpPcsFast kernel.code (Export.OpClass.isClass .tcMma) positions_Operands=true := by
  decide +kernel

private theorem site_form_Operands (s : Site) (hit : s.pc ∈ positions_Operands) :
    (∃ j,s=.qk j) ∨ ∃ j,s=.pv j := by
  cases s <;> first | exact .inl ⟨_,rfl⟩ | exact .inr ⟨_,rfl⟩ | exact absurd hit (by decide +kernel)

private def InTile (L : Launch) (op : TcMma.Operand) (l : Loc) : Prop :=
  l.space=.shared ∧ match op with
    | .a => L.sharedBase+196608≤l.addr ∧ l.addr<L.sharedBase+212992
    | .b => L.sharedBase≤l.addr ∧ l.addr<L.sharedBase+196608

private theorem q_tile {Q L m i s} (hp : Pre Q L m) (j : Fin 8)
    (desc : s.descriptor=Lib.qkDesc) (atmem : s.aTmem=none)
    (a : s.a=⟨qWord L j*16,0,1024,0,false,false,.b128⟩)
    (b : s.b=⟨kWord L i j*16,0,1024,0,false,false,.b128⟩)
    {op idx l} (atByte : TcMma.OperandSpec.byteLoc s op idx=some l) :
    InTile L op l ∧ l.cta=s.lowCta ∧ (op=.b → Iface.InSlot L (i%3) l.addr) := by
  have align := hp.sharedAlignment
  have bound := j.isLt
  cases op with
  | a =>
    let base := L.sharedBase+196608+8192*(j.val/4)
    have start : qWord L j*16=base+32*(j.val%4) := by dsimp [qWord,qLo,base]; omega
    rw [start] at a
    obtain ⟨sp,cta,lo,hi⟩ := Lib.qk_a_foot desc (B := base) (by dsimp [base]; omega)
      (by omega) a atmem atByte
    exact ⟨⟨sp,by dsimp [base] at lo hi; exact ⟨by omega,by omega⟩⟩,cta,fun h => by cases h⟩
  | b =>
    let base := L.sharedBase+32768*(i%3)+16384*(j.val/4)
    have start : kWord L i j*16=base+32*(j.val%4) := by dsimp [kWord,kLo,base]; omega
    rw [start] at b
    obtain ⟨sp,cta,lo,hi⟩ := Lib.qk_b_foot desc (B := base) (by dsimp [base]; omega)
      (by omega) b atByte
    refine ⟨⟨sp,by dsimp [base] at lo hi; exact ⟨by omega,by omega⟩⟩,cta,fun _ => ?_⟩
    dsimp [base] at lo hi
    unfold Iface.InSlot
    omega

private theorem v_tile {Q L m i s} (hp : Pre Q L m) (j : Fin 8)
    (desc : s.descriptor=Lib.pvDesc) (atmem : ∃ a,s.aTmem=some a)
    (b : s.b=⟨vWord L i j*16,16384,1024,0,false,false,.b128⟩)
    {op idx l} (atByte : TcMma.OperandSpec.byteLoc s op idx=some l) :
    InTile L op l ∧ l.cta=s.lowCta ∧ (op=.b → Iface.InSlot L ((i-1)%3) l.addr) := by
  cases op with
  | a =>
    obtain ⟨a,eq⟩ := atmem
    rw [Lib.pv_a_none eq] at atByte
    cases atByte
  | b =>
    have align := hp.sharedAlignment
    let base := L.sharedBase+98304+32768*((i-1)%3)
    have start : vWord L i j*16=base+2048*j.val := by dsimp [vWord,vLo,base]; omega
    rw [start] at b
    obtain ⟨sp,cta,lo,hi⟩ := Lib.pv_b_foot desc (B := base) (by dsimp [base]; omega) j.isLt b atByte
    refine ⟨⟨sp,by dsimp [base] at lo hi; exact ⟨by omega,by omega⟩⟩,cta,fun _ => ?_⟩
    dsimp [base] at lo hi
    unfold Iface.InSlot
    omega

public theorem owner {Q L m g ctas lo hi} (hp : Pre Q L m) (hg : g<L.threads)
    (grp : L.ctaGroup (g/L.block) .one=some ctas) (first : ctas.head?=some lo)
    (last : ctas.getLast?=some hi) : lo=g/L.block ∧ hi=g/L.block := by
  have hs : ∀ k, (L.clusterPlaces k).shape=⟨1,1,1⟩ := by
    intro k
    rw [hp.clusterPlaces,hp.clusterNctaid]
    rfl
  have cta : g/L.block<L.grid := by
    rw [Launch.threads,hp.block] at hg
    rw [hp.block]
    omega
  have hc : g/L.block<L.nclusters := hp.nclusters ▸ cta
  rw [Launch.ctaGroup_one,Launch.rankOfCta_unit hs hc,Launch.peerCta_unit hs hc cta] at grp
  obtain rfl : ctas=[g/L.block] := by simpa using grp.symm
  simp only [List.head?_cons,List.getLast?_singleton,Option.some.injEq] at first last
  exact ⟨first.symm,last.symm⟩

/-- Each QK or PV issue decodes a single-CTA descriptor and sits among the MMA sites after the
second publication. Its operand bytes lie in the issuer's CTA: shared B operands in the KV
rings and any shared A operand in the query tile. -/
public theorem operands_all {Q L m X g k pc dst s acc mask} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X)
    (he : X.get (g,k)=some ⟨pc,.tc (.mma dst s acc mask)⟩) :
    (s.descriptor=Lib.qkDesc ∨ s.descriptor=Lib.pvDesc) ∧ (2462≤pc ∧ pc≤2553) ∧
    ∀ op idx l, s.byteLoc op idx=some l → l.space=.shared ∧ l.cta=g/L.block ∧
      (match op with
        | .a => L.sharedBase+196608≤l.addr ∧ l.addr<L.sharedBase+212992
        | .b => L.sharedBase≤l.addr ∧ l.addr<L.sharedBase+196608) := by
  obtain ⟨_,bad⟩|⟨_,_,_,_,code,fire⟩ := V5.Core.get_source hX he
  · cases bad
  have hit := V5.Domain.OpPcsFast.mem checked_Operands code (Export.OpClass.tcMma_of fire rfl)
  have range : ∀ p ∈ positions_Operands, 2422<p ∧ p<2557 := by decide +kernel
  have narrow : ∀ p ∈ positions_Operands, 2462≤p ∧ p≤2553 := by decide +kernel
  obtain ⟨d, hs, pcEq, -⟩ := Common.RoleView.mma_state_view hp hX hf he (fun _ => nofun)
    (range _ hit).1 (range _ hit).2
  obtain ⟨-, R, t, ins, o, ht, hc, ff⟩ :=
    Common.RoleView.atMma_fired hp hX hs he (fun _ => nofun)
  have hg := V5.Frame.lt_of_get hX he
  change pc=d.site.pc at pcEq
  subst pc
  obtain ⟨site,i,v⟩ := d
  change site.pc ∈ positions_Operands at hit
  suffices core : (s.descriptor=Lib.qkDesc ∨ s.descriptor=Lib.pvDesc) ∧
      ∀ op idx l, s.byteLoc op idx=some l → l.space=.shared ∧ l.cta=g/L.block ∧
        (match op with
          | .a => L.sharedBase+196608≤l.addr ∧ l.addr<L.sharedBase+212992
          | .b => L.sharedBase≤l.addr ∧ l.addr<L.sharedBase+196608) from
    ⟨core.1,narrow _ hit,core.2⟩
  rcases site_form_Operands site hit with ⟨j,rfl⟩|⟨j,rfl⟩
  · obtain ⟨desc,atmem,a,b,ctas,grp,lo,hi⟩ := q_operands hp j ht hc ff
    obtain ⟨own,_⟩ := owner hp hg grp lo hi
    refine ⟨.inl desc,fun _ _ _ hb => ?_⟩
    obtain ⟨⟨sp,tile⟩,cta,_⟩ := q_tile hp j desc atmem a b hb
    exact ⟨sp,cta.trans own,tile⟩
  · obtain ⟨desc,atmem,-,b,ctas,grp,lo,hi⟩ := v_operands hp j ht hc ff
    obtain ⟨own,_⟩ := owner hp hg grp lo hi
    refine ⟨.inr desc,fun _ _ _ hb => ?_⟩
    obtain ⟨⟨sp,tile⟩,cta,_⟩ := v_tile hp j desc atmem b hb
    exact ⟨sp,cta.trans own,tile⟩

/-- Each QK or PV issue decodes a single-CTA descriptor. Shared B operands
read the KV rings, and any shared A operand reads the query tile. -/
public theorem operands {Q L m X g k pc dst s acc mask} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X)
    (he : X.get (g,k)=some ⟨pc,.tc (.mma dst s acc mask)⟩) :
    (s.descriptor=Lib.qkDesc ∨ s.descriptor=Lib.pvDesc) ∧
    ∀ op idx l, s.byteLoc op idx=some l → l.space=.shared ∧
      (match op with
        | .a => L.sharedBase+196608≤l.addr ∧ l.addr<L.sharedBase+212992
        | .b => L.sharedBase≤l.addr ∧ l.addr<L.sharedBase+196608) := by
  obtain ⟨desc,_,tile⟩ := operands_all hp hX hf he
  exact ⟨desc,fun op idx l hb => by
    obtain ⟨sp,_,rng⟩ := tile op idx l hb
    exact ⟨sp,rng⟩⟩

/-- **The slot an MMA reads**: the B operand bytes of a QK or PV issue lie in one ring slot
`σ` of the issuer's CTA, whose ready polls exceed its empty commits. A commit of ordinal at most
`T` precedes the issue, and a ready poll of slot `σ` is made at the issue's position `m ≥ T`:
with the commits' distinct ordinals this gives the issue's commits `+ 1 ≤` polls. -/
public theorem read_slot {Q L m X g k pc dst s acc mask} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X) (words : RoleBytes L X)
    (he : X.get (g,k) = some ⟨pc,.tc (.mma dst s acc mask)⟩) :
    g%L.block/32 = 7 ∧ Elected ((X.tr g).take k) (laneOf L g) ∧ ∃ σ : Fin 3,
      (∀ idx l, s.byteLoc .b idx = some l → l.cta=g/L.block ∧ Iface.InSlot L σ.val l.addr) ∧
      ∃ T n, T ≤ n ∧ n < V5.pollRound 2462 ((X.tr g).take k) ∧ n%3 = σ.val ∧
        ∀ j, j<k → ∀ sp, X.get (g,j) = some ⟨2546,.tc (.commit sp)⟩ →
          V5.pollRound 2510 ((X.tr g).take j) ≤ T := by
  obtain ⟨_,bad⟩ | ⟨_,_,_,_,code,fire⟩ := V5.Core.get_source hX he
  · cases bad
  have hit := V5.Domain.OpPcsFast.mem checked_Operands code (Export.OpClass.tcMma_of fire rfl)
  have range : ∀ p ∈ positions_Operands, 2422<p ∧ p<2557 := by decide +kernel
  have hpc : 2422 < pc ∧ pc < 2557 := range _ hit
  have warp : g%L.block/32 = 7 :=
    Common.RoleView.mma_warp_of_range hp hX hf he (fun _ => nofun) hpc.1 hpc.2
  refine ⟨warp,elected_issue hp hX hf he (by
      have all : ∀ p ∈ positions_Operands, p ∈ [2483,2486,2488,2490,2492,2494,2496,2498,
          2530,2533,2535,2537,2539,2541,2543,2545] := by decide +kernel
      exact all _ hit),?_⟩
  obtain ⟨R,d,t,ins,o,ht,loop,pcEq,hc,ff,hq,hp'⟩ :=
    Common.RoleView.mma_event_view hp hX hf warp he
      (fun _ => nofun) (by change 2422 < pc; exact (range _ hit).1)
      (by change pc < 2557; exact (range _ hit).2)
  have hg := V5.Frame.lt_of_get hX he
  obtain ⟨site,i,v⟩ := d
  change pc = site.pc at pcEq
  subst pc
  change site.pc ∈ positions_Operands at hit
  have mono {T : Nat} (le : V5.pollRound 2510 ((X.tr g).take k) ≤ T) (j : Nat) (hj : j<k) :
      V5.pollRound 2510 ((X.tr g).take j) ≤ T :=
    (countP_take_mono (V5.okPollAt 2510) (X.tr g) hj.le).trans le
  rcases site_form_Operands site hit with ⟨j,rfl⟩|⟨j,rfl⟩
  · obtain ⟨desc,atmem,a,b,ctas,grp,lo,hi⟩ := q_operands hp j ht hc ff
    obtain ⟨own,_⟩ := owner hp hg grp lo hi
    change V5.pollRound 2462 _ = i+1 at hq
    change V5.pollRound 2510 _ = i-1 at hp'
    refine ⟨⟨i%3,Nat.mod_lt _ (by omega)⟩,fun idx l hb => ?_,i-1,i,by omega,by omega,rfl,
      fun j' hj' _ _ => mono hp'.le j' hj'⟩
    obtain ⟨_,cta,slot⟩ := q_tile hp j desc atmem a b hb
    exact ⟨cta.trans own,slot rfl⟩
  · obtain ⟨desc,atmem,-,b,ctas,grp,lo,hi⟩ := v_operands hp j ht hc ff
    obtain ⟨own,_⟩ := owner hp hg grp lo hi
    change V5.pollRound 2462 _ = min (i+1) (low v) at hq
    change V5.pollRound 2510 _ = i at hp'
    change 0 < i ∧ i ≤ low v ∧ _ at loop
    refine ⟨⟨(i-1)%3,Nat.mod_lt _ (by omega)⟩,fun idx l hb => ?_,i-1,i-1,le_rfl,by omega,rfl,
      fun j' hj' sp get => ?_⟩
    · obtain ⟨_,cta,slot⟩ := v_tile hp j desc atmem b hb
      exact ⟨cta.trans own,slot rfl⟩
    · have := Export.commit_ord_lt hp hX hf words warp get hj' he
        (by
          have all : ∀ j : Fin 8, pvPc j ∈ [2530,2533,2535,2537,2539,2541,2543,2545] := by
            decide +kernel
          exact all j)
      omega

end PTX.Kernels.InklingRelDecode.Proof.Mma.Export

end

/-! ## Mma.Export.Row -/

section

namespace PTX.Kernels.InklingRelDecode.Proof.Mma.Export
open PTX MbarRow RowCert

private theorem commit_use {Q L m X g k pc l sp} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X)
    (hw : g % L.block / 32 = 7) (he : X.get (g,k) = some ⟨pc,.tc (.commit sp)⟩)
    (hm : RowCert.MbarOf ⟨pc,.tc (.commit sp)⟩ l) :
    MmaUse L X g k ⟨pc,.tc (.commit sp)⟩ l := by
  obtain ⟨off,rfl,h⟩ := commit hp hX hf hw he
  obtain ⟨rank,ht⟩ := hm
  unfold TcCommit.target at ht
  split at ht <;> try contradiction
  rename_i hr
  have hz : rank.val = 0 := by have : rank.val < 1 := hr.1; omega
  have hl := (Option.some.inj ht).symm
  simp only [hz,Nat.add_zero] at hl
  subst l
  let sp : TcCommit.Spec := ⟨.one, loc L g off, 1, g / L.block, 1⟩
  have cm : Commit ⟨pc,.tc (.commit sp)⟩ (loc L g off) := ⟨_,rfl,rfl,rfl⟩
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact .sCommit rfl rfl cm
  · exact .emptyCommit rfl rfl cm
  · exact .doneCommit rfl rfl cm
  · exact .finalCommit rfl rfl cm

public theorem mbarRow {Q L m X} (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (hf : Follow Q L X) : MbarRow.Mma Q L X := by
  intro g k e l _ he hat hm
  obtain ⟨hw,lo,hi⟩ := hat
  obtain ⟨s,hs,hpc,t,ins,u,ht,_,hop,fire⟩ := region_source mma_sites hX he hm lo hi
  rw [← ht] at fire
  have kinds : ∀ a ∈ mmaSites, a.shape = .commit ∨
      ((a.pc = 2462 ∨ a.pc = 2510) ∧
        (a.shape = .wait (.reg 545) ∨ a.shape = .wait (.reg 558))) := by decide
  obtain ⟨pc,kd⟩ := e
  rcases kinds s hs with h | ⟨hsite,h⟩
  · obtain ⟨sp,rfl⟩ := emits_commit (h ▸ hop) fire
    exact commit_use hp hX hf hw he hm
  · have hk : ∃ m q ok acq sc, kd = .wait m q ok acq sc := by
      rcases h with h | h <;> exact emits_wait (h ▸ hop) fire
    obtain ⟨obj,q,ok,acq,sc,rfl⟩ := hk
    obtain rfl : l = obj := hm
    change s.pc = pc at hpc
    obtain ⟨rfl,rfl,hp'⟩ := poll hp hX hf hw (hpc ▸ hsite) (.inl he)
    rcases hp' with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
    · exact .readyWait rfl rfl ⟨ok,rfl⟩
    · exact .pWait rfl rfl ⟨ok,rfl⟩

end PTX.Kernels.InklingRelDecode.Proof.Mma.Export

end

/-! ## Mma.Export.Broadcast -/

section

namespace PTX.Kernels.InklingRelDecode.Proof.Mma.Export
open PTX.V5.Core (b32)
open PTX PTX.Proof PTX.V5.Frame PTX.Kernels.InklingRelDecode.Proof.Frame5

private theorem fires_shflTmpl {L : Launch} {g : Nat} {t : TState}
    {mode : ShflMode} {d : Nat} {p : Option Nat} {a b c mask : Opnd}
    {pc : Nat} {e : Event} {o : Option TState} {av : Value} {bv cv m : BitVec 64}
    (hm : readBits L g t 32 mask = .ok m) (ha : readValue L g t 32 a = .ok av)
    (hb : readBits L g t 32 b = .ok bv) (hc : readBits L g t 32 c = .ok cv)
    (hfull : m.toNat = 2 ^ 32 - 1) (hblk : L.block % 32 = 0) (hav : av.bytes = 4)
    (hf : Fires pc (shflTmpl L g t mode d p a b c mask) e o) :
    ∃ recv ok, e = ⟨pc, .shfl mode av bv.toNat cv.toNat recv ok⟩ := by
  simp only [shflTmpl, hm, ha, hb, hc, hfull, hblk, hav, and_self, ↓reduceIte, Fires] at hf
  obtain ⟨recv, ok, h, -⟩ := hf
  exact ⟨recv, ok, h⟩

private theorem sent {Q L m X g k pc md a b c recv ok} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X) (warp : g%L.block/32=7)
    (he : X.get (g,k)=some ⟨pc,.shfl md a b c recv ok⟩) (sites : pc=2464 ∨ pc=2512) :
    a=b32 7 := by
  obtain ⟨d, t, ins, o, reg, pos, hc, fire⟩ :=
    Common.RoleView.mma_event_warp_reg hp hX hf warp he (by simp)
      (by change 2422<pc; omega) (by change pc<2557; omega)
  have only (s : Site) : (s.pc=2464 → s=.qkShfl) ∧ (s.pc=2512 → s=.pvShfl) := by
    cases s <;> repeat' first | decide +kernel | (rename_i j; revert j)
  obtain ⟨s,i,v⟩ := d
  change pc=s.pc at pos
  have hb : L.block%32=0 := by rw [hp.block]
  rcases sites with rfl|rfl
  · obtain rfl := (only s).1 pos.symm
    obtain rfl := Option.some.inj (hc.symm.trans (code_at% 2464))
    rw [warp] at reg
    obtain ⟨_,_,eq⟩ := fires_shflTmpl (mode := .idx) (d := 546) (p := none)
      (a := .reg 464) (b := .imm 0) (c := .imm 31) (mask := .imm (-1))
      (g := g) (t := t) (av := b32 7) rfl
      (by simp [readValue,readReg,reg,pure,Except.pure]) rfl rfl rfl hb rfl fire
    exact (Kind.shfl.inj (congrArg Event.kind eq)).2.1
  · obtain rfl := (only s).2 pos.symm
    obtain rfl := Option.some.inj (hc.symm.trans (code_at% 2512))
    rw [warp] at reg
    obtain ⟨_,_,eq⟩ := fires_shflTmpl (mode := .idx) (d := 563) (p := none)
      (a := .reg 464) (b := .imm 0) (c := .imm 31) (mask := .imm (-1))
      (g := g) (t := t) (av := b32 7) rfl
      (by simp [readValue,readReg,reg,pure,Except.pure]) rfl rfl rfl hb rfl fire
    exact (Kind.shfl.inj (congrArg Event.kind eq)).2.1

private theorem ordinal {Q L m X g k pc md a b c recv ok} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X) (_warp : g%L.block/32=7)
    (he : X.get (g,k)=some ⟨pc,.shfl md a b c recv ok⟩) (site : pc=2464 ∨ pc=2512) :
    let ord := ((X.tr g).take k).countP Execution.isShfl
    0<ord ∧ ord<1+2*Lib.blocksOf Q L (g/L.block) := by
  obtain ⟨⟨s, i, v⟩, -, pcEq, -, loop, ref, q, p, bal⟩ :=
    Common.RoleView.mma_state_view hp hX hf he (by simp)
      (by change 2422 < pc; omega) (by change pc < 2557; omega)
  have only (s : Site) : (s.pc=2464 → s=.qkShfl) ∧ (s.pc=2512 → s=.pvShfl) := by
    cases s <;> repeat' first | decide +kernel | (rename_i j; revert j)
  change pc = s.pc at pcEq
  rcases site with rfl|rfl
  · obtain rfl := (only _).1 pcEq.symm
    change i<low v ∧ _ at loop
    change V5.pollRound 2462 _=i+1 at q
    change V5.pollRound 2510 _=i-1 at p
    have lim : low v=Lib.blocksOf Q L (g/L.block) := ref_count ref rfl
    change ((X.tr g).take k).countP Execution.isShfl + 1 = _ at bal
    dsimp only; omega
  · obtain rfl := (only _).2 pcEq.symm
    change 0 < i ∧ i ≤ low v ∧ _ at loop
    change V5.pollRound 2462 _=min (i+1) (low v) at q
    change V5.pollRound 2510 _=i at p
    have lim : low v=Lib.blocksOf Q L (g/L.block) := ref_count ref rfl
    change ((X.tr g).take k).countP Execution.isShfl + 1 = _ at bal
    dsimp only; omega

public theorem broadcast_seven {Q L m X g k pc md a b c recv ok} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X) (words : RoleBytes L X)
    (warp : g%L.block/32=7) (he : X.get (g,k)=some ⟨pc,.shfl md a b c recv ok⟩)
    (site : pc=2464 ∨ pc=2512) : recv=b32 7 := by
  let n := ((X.tr g).take k).countP Execution.isShfl
  have ⟨pos,lt⟩ := ordinal hp hX hf warp he site
  have hb : L.block%32=0 := by rw [hp.block]
  have src := Step.shflSource_lt md (show laneOf L g<32 from Nat.mod_lt _ (by decide)) b c
  obtain ⟨_,hw,cta,_,_⟩ := Proof.Export.V5Facts.lane_facts hb (lt_of_get hX he) warp src
  obtain ⟨_,hit|ex⟩ := hX.shfl _ _ n _ _ _ _ _ _ _ he ⟨⟨_,_,_,_,_,_,_,he⟩,rfl⟩
  · obtain ⟨j,p,b',c',r',o',rank,get⟩ := hit
    have pos' := rank.2
    apply sent hp hX hf hw get
    exact Common.RoleView.mma_shfl_region hp hX hf hw get (pos' ▸ pos)
  · obtain ⟨j,p,get,late⟩ := ex
    have total := exited_shuffles hp hX hf words (NoUbLane.of_exit hX get) hw get
    rw [cta] at total
    dsimp [n] at late
    omega

end PTX.Kernels.InklingRelDecode.Proof.Mma.Export

end

/-! ## Mma.Export.Columns -/

section

/-! # The Tensor Memory columns of an MMA issue

Every MMA of the kernel names its destination and its Tensor Memory A operand by the recorded
allocation word, which is zero (the recorded base word): a QK issue writes the score buffer of its
parity (`128 (b % 2)`), a PV issue writes the accumulator at column 256 and reads the P columns
`128 ((b - 1) % 2) + 8 j` of its parity; the lane masks are zero. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Mma.Export
open PTX PTX.Proof

private def positions_Columns := (List.finRange 8).map qkPc ++ (List.finRange 8).map pvPc

private theorem qk_eq (j : Fin 8) : qkPc j = Lib.qkIssue j := by
  fin_cases j <;> rfl

private theorem pv_eq (j : Fin 8) : pvPc j = Lib.pvIssue j := by
  fin_cases j <;> rfl

private theorem checked_Columns :
    V5.Domain.OpPcsFast kernel.code (Export.OpClass.isClass .tcMma) positions_Columns=true := by
  decide +kernel

private theorem site_form_Columns (s : Site) (hit : s.pc ∈ positions_Columns) :
    (∃ j,s=.qk j) ∨ ∃ j,s=.pv j := by
  cases s <;> first | exact .inl ⟨_,rfl⟩ | exact .inr ⟨_,rfl⟩ | exact absurd hit (by decide +kernel)

private theorem core_Columns {Q L m X g k pc dst s acc mask} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X)
    (base : ∀ {g k a bs}, X.get (g, k) = some ⟨13, .rd a bs⟩ →
      a.loc = ⟨.shared, g / L.block, L.sharedBase⟩ → a.size = 4 →
      bs = (V5.Core.b32 0).toBytes.map some)
    (he : X.get (g,k)=some ⟨pc,.tc (.mma dst s acc mask)⟩) :
    (mask=[0,0,0,0] ∧ s.lowCta=g/L.block ∧ s.highCta=g/L.block ∧
      ∃ b, (∃ j : Fin 8, pc=Lib.qkIssue j ∧ dst=128*(b%2) ∧ s.aTmem=none ∧
        s.descriptor=Lib.qkDesc) ∨
      ∃ j : Fin 8, pc=Lib.pvIssue j ∧ dst=256 ∧ s.aTmem=some (128*((b-1)%2)+8*j.val) ∧
        s.descriptor=Lib.pvDesc) ∧ TcMma.IssueShape L (g,k) dst s mask := by
  obtain ⟨_,bad⟩|⟨_,_,_,_,code,fire⟩ := V5.Core.get_source hX he
  · cases bad
  have hit := V5.Domain.OpPcsFast.mem checked_Columns code (Export.OpClass.tcMma_of fire rfl)
  have range : ∀ p ∈ positions_Columns, 2422<p ∧ p<2557 := by decide +kernel
  obtain ⟨d, hs, pcEq, -⟩ := Common.RoleView.mma_state_view hp hX hf he (fun _ => nofun)
    (range _ hit).1 (range _ hit).2
  have hg := V5.Frame.lt_of_get hX he
  obtain ⟨-, R, t, ins, o, ht, hz, hc, ff⟩ :=
    Common.RoleView.atMma_fired_zero hp hX base hs he (fun _ => nofun)
  change pc=d.site.pc at pcEq
  subst pc
  obtain ⟨site,i,v⟩ := d
  change site.pc ∈ positions_Columns at hit
  rcases site_form_Columns site hit with ⟨j,rfl⟩|⟨j,rfl⟩
  · obtain ⟨dstEq,ms,-⟩ := q_dst hz j ht hc ff
    obtain ⟨desc,atmem,sa,sb,ctas,grp,lo,hi⟩ := q_operands hp j ht hc ff
    obtain ⟨own,own'⟩ := owner hp hg grp lo hi
    have room := hp.sharedRange
    change L.sharedBase+213340≤2^18 at room
    have jq := j.isLt
    have qa : qWord L j * 16 < 2^18 := by dsimp [qWord,qLo]; omega
    have kb : kWord L i j * 16 < 2^18 := by dsimp [kWord,kLo]; omega
    have par : dst=0 ∨ dst=128 := by
      rw [dstEq]
      rcases Nat.mod_two_eq_zero_or_one i with h|h <;> simp [h]
    refine ⟨⟨ms,own,own',i,.inl ⟨j,qk_eq j,dstEq,atmem,desc⟩⟩,?_⟩
    refine Lib.qk_issueShape hg (by omega) (by omega) (by omega) (by omega) par ms desc atmem
      ?_ sa sb
    exact ⟨ctas,by simpa [desc,Lib.qkDesc] using grp,lo,hi⟩
  · obtain ⟨dstEq,aEq,ms,-⟩ := v_dst hz j ht hc ff
    obtain ⟨desc,-,same,sb,ctas,grp,lo,hi⟩ := v_operands hp j ht hc ff
    obtain ⟨own,own'⟩ := owner hp hg grp lo hi
    have room := hp.sharedRange
    change L.sharedBase+213340≤2^18 at room
    have jq := j.isLt
    have vb : vWord L i j * 16 < 2^18 := by dsimp [vWord,vLo]; omega
    have lt : 128*((i-1)%2)+8*j.val < 256 := by
      have := Nat.mod_lt (i-1) (show 0<2 by decide)
      omega
    refine ⟨⟨ms,own,own',i,.inr ⟨j,pv_eq j,dstEq,aEq,desc⟩⟩,?_⟩
    refine Lib.pv_issueShape hg (by omega) (by omega) dstEq ms desc aEq lt same ?_ sb
    exact ⟨ctas,by simpa [desc,Lib.pvDesc] using grp,lo,hi⟩

public theorem columns {Q L m X g k pc dst s acc mask} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X)
    (base : ∀ {g k a bs}, X.get (g, k) = some ⟨13, .rd a bs⟩ →
      a.loc = ⟨.shared, g / L.block, L.sharedBase⟩ → a.size = 4 →
      bs = (V5.Core.b32 0).toBytes.map some)
    (he : X.get (g,k)=some ⟨pc,.tc (.mma dst s acc mask)⟩) :
    mask=[0,0,0,0] ∧ s.lowCta=g/L.block ∧ s.highCta=g/L.block ∧
      ∃ b, (∃ j : Fin 8, pc=Lib.qkIssue j ∧ dst=128*(b%2) ∧ s.aTmem=none ∧
        s.descriptor=Lib.qkDesc) ∨
      ∃ j : Fin 8, pc=Lib.pvIssue j ∧ dst=256 ∧ s.aTmem=some (128*((b-1)%2)+8*j.val) ∧
        s.descriptor=Lib.pvDesc :=
  (core_Columns hp hX hf base he).1

/-- **Every MMA issue passes `TcMma.IssueShape`.** -/
public theorem issue_shape {Q L m X g k pc dst s acc mask} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X)
    (base : ∀ {g k a bs}, X.get (g, k) = some ⟨13, .rd a bs⟩ →
      a.loc = ⟨.shared, g / L.block, L.sharedBase⟩ → a.size = 4 →
      bs = (V5.Core.b32 0).toBytes.map some)
    (he : X.get (g,k)=some ⟨pc,.tc (.mma dst s acc mask)⟩) :
    TcMma.IssueShape L (g,k) dst s mask :=
  (core_Columns hp hX hf base he).2

end PTX.Kernels.InklingRelDecode.Proof.Mma.Export

end

/-! ## Mma.Export.Cover -/

section

namespace PTX.Kernels.InklingRelDecode.Proof.Mma.Export
open PTX.V5.Core (b32)
open PTX PTX.Proof PTX.V5.Frame PTX.Kernels.InklingRelDecode.Proof.Frame5

private theorem pvCommit_site (s : Site) : 2546 = s.pc → s = .pvCommit1 := by
  cases s <;> repeat' first | decide +kernel | (rename_i j; revert j)

/-- **The lane's history at an MMA-region event**: the state the event is fired from, and what the
lane issued before it. -/
private theorem hist_at {Q L m X g k e} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X) (words : RoleBytes L X)
    (hu : NoUbOutside L X) (he : X.get (g,k) = some e) (warp : g%L.block/32 = 7)
    (hlead : ElectLead L g (X.tr g)) (lo : 2422 < e.pc) (hi : e.pc < 2557) :
    ∃ w x round, ∃ (d : D), ∃ n, V5.Frame.stateAt (thread Q L) X g k =
      some (some (workerState w x (.mma round) d n)) ∧ e.pc = d.site.pc ∧ Hist X g d k := by
  have nuk (f : Fault) : e.kind ≠ .ub f := by
    cases e with | mk p kd => rintro rfl; exact (hu.worker (by omega)).kind he _ rfl
  obtain ⟨w,x,round,d,n,hs,pcEq⟩ := mma_state hp hX hf he nuk lo hi
  have nu := noUbBefore_of_get hX he
  have seven : ∀ k pc md a b c recv ok, X.get (g,k) = some ⟨pc,.shfl md a b c recv ok⟩ →
      (pc = 2464 ∨ pc = 2512) → recv = b32 7 := fun k pc md a b c recv ok get site =>
    broadcast_seven hp hX hf words warp get site
  have hk : k ≤ (X.tr g).length := (List.getElem?_eq_some_iff.mp he).1.le
  have hist := mma_history_at hp hX hf words (I := fun d n => Hist X g d (n .all))
    (fun n _ => hist_init) (fun k d n e d' get clean all pc inv q p fires h move => by
      have bump : V5.SiteMachine.bump cls n e .all = n .all + 1 := by simp [V5.SiteMachine.bump,cls]
      rw [bump,all]
      exact hist_step hlead seven get clean pc inv q p fires (all ▸ h) move)
    hk hs (prefix_ub_zero hs nu)
  have all : n .all = k := by
    have h := fcount hs .all
    have len : k < (X.tr g).length := (List.getElem?_eq_some_iff.mp he).1
    simp only [cls,List.countP_true,List.length_take] at h
    omega
  change Hist X g d (n .all) at hist
  rw [all] at hist
  exact ⟨w,x,round,d,n,hs,pcEq,hist⟩

/-- **The history before a score or an empty commit**: the state the commit is fired from. -/
private theorem commit_hist {Q L m X g jc pc sp} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X) (words : RoleBytes L X)
    (hu : NoUbOutside L X) (he : X.get (g,jc) = some ⟨pc,.tc (.commit sp)⟩)
    (hpc : pc = 2499 ∨ pc = 2546 ∨ pc = 2548 ∨ pc = 2553) :
    ∃ w x round d n, V5.Frame.stateAt (thread Q L) X g jc =
      some (some (workerState w x (.mma round) d n)) ∧ pc = d.site.pc ∧ Hist X g d jc := by
  have warp := commit_warp hp hX hf he
  have hlead : ElectLead L g (X.tr g) := by
    obtain ⟨ev,hev,ew⟩ := elected hp hX hf he (fun _ => nofun) (by simp; omega)
    exact Lib.electLead_of_elected hX ⟨ev,(List.take_sublist jc _).subset hev,ew⟩
  obtain ⟨w,x,round,d,n,hs,pcEq,hist⟩ := hist_at hp hX hf words hu he warp hlead
    (by change 2422 < pc; omega) (by change pc < 2557; omega)
  exact ⟨w,x,round,d,n,hs,pcEq,hist⟩

/-- **The history before an empty commit**: with `i` its PV ordinal, the lane issued each QK
step of iteration `i - 1` and each PV step of iteration `i` before it. -/
private theorem commit_history {Q L m X g jc sp} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X) (words : RoleBytes L X)
    (hu : NoUbOutside L X) (he : X.get (g,jc) = some ⟨2546,.tc (.commit sp)⟩) :
    1 ≤ V5.pollRound 2510 ((X.tr g).take jc) ∧
      (∀ j, QKE X g (V5.pollRound 2510 ((X.tr g).take jc)) j jc) ∧
      ∀ j, PVE X g (V5.pollRound 2510 ((X.tr g).take jc)) j jc := by
  have hg := V5.Frame.lt_of_get hX he
  have nu := noUbBefore_of_get hX he
  obtain ⟨w,x,round,d,n,hs,pcEq,hist⟩ := commit_hist hp hX hf words hu he (.inr (.inl rfl))
  obtain ⟨s,i,v⟩ := d
  change 2546 = s.pc at pcEq
  obtain rfl := pvCommit_site s pcEq
  obtain ⟨hi,_,ref,hq,hp',-⟩ := reached_table hf hg nu hs
  have loop : Inv ⟨.pvCommit1,i,v⟩ := hi.1
  have pv : V5.pollRound 2510 ((X.tr g).take jc) = i := by
    have := (fcount hs (.poll 2510)).symm.trans hp'
    exact this
  rw [pv]
  change 0 < i ∧ _ at loop
  refine ⟨loop.1,fun j => hist.prev (.inr rfl) loop.1 j,fun j => hist.done j (by simp [vd])⟩

private theorem qk_pce (j : Fin 8) : Lib.qkIssue j = qkPc j := by fin_cases j <;> rfl

private theorem pvCommit2_site (s : Site) : 2548 = s.pc → s = .pvCommit2 := by
  cases s <;> repeat' first | decide +kernel | (rename_i j; revert j)

private theorem qkCommit_site (s : Site) : 2499 = s.pc → s = .qkCommit := by
  cases s <;> repeat' first | decide +kernel | (rename_i j; revert j)

/-- **The history before a score commit**: the lane issued each QK step of its block before it. -/
public theorem score_history {Q L m X g jc sp} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X) (words : RoleBytes L X)
    (hu : NoUbOutside L X) (he : X.get (g,jc) = some ⟨2499,.tc (.commit sp)⟩) :
    ∀ j : Fin 8, ∃ kR < jc, ∃ dst s acc mask,
      X.get (g,kR) = some ⟨Lib.qkIssue j,.tc (.mma dst s acc mask)⟩ ∧
      V5.pollRound 2462 ((X.tr g).take kR) = V5.pollRound 2462 ((X.tr g).take jc) := by
  have hg := V5.Frame.lt_of_get hX he
  have nu := noUbBefore_of_get hX he
  obtain ⟨w,x,round,d,n,hs,pcEq,hist⟩ := commit_hist hp hX hf words hu he (.inl rfl)
  obtain ⟨s,i,v⟩ := d
  change 2499 = s.pc at pcEq
  obtain rfl := qkCommit_site s pcEq
  obtain ⟨hi,_,ref,hq,hp',-⟩ := reached_table hf hg nu hs
  have qr : V5.pollRound 2462 ((X.tr g).take jc) = i+1 := (fcount hs (.poll 2462)).symm.trans hq
  intro j
  obtain ⟨kR,lt,d',s',a',m',get,q,-⟩ := hist.cur j (by simp [kd]) (.inl rfl)
  exact ⟨kR,lt,d',s',a',m',by rw [qk_pce j]; exact get,by rw [q,qr]⟩

private theorem qk_site_Cover (j : Fin 8) : ∀ s : Site, qkPc j = s.pc → s = .qk j := by
  fin_cases j <;> intro s <;> cases s <;>
    repeat' first | decide +kernel | (rename_i j'; revert j')

private theorem pv_site_Cover (j : Fin 8) : ∀ s : Site, pvPc j = s.pc → s = .pv j := by
  fin_cases j <;> intro s <;> cases s <;>
    repeat' first | decide +kernel | (rename_i j'; revert j')

private theorem qk_spec {Q L m X g kR j dst sp acc mask} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X) (words : RoleBytes L X)
    (he : X.get (g,kR) = some ⟨qkPc j,.tc (.mma dst sp acc mask)⟩) :
    ∃ i, V5.pollRound 2462 ((X.tr g).take kR) = i+1 ∧ sp.descriptor = Lib.qkDesc ∧
      sp.b = ⟨kWord L i j*16,0,1024,0,false,false,.b128⟩ ∧ sp.lowCta = g/L.block := by
  have warp := (read_slot hp hX hf words he).1
  have range : 2422 < qkPc j ∧ qkPc j < 2557 := by fin_cases j <;> decide
  obtain ⟨w,x,d,t,ins,o,ht,loop,pcEq,hc,ff,hq,hp'⟩ := mma_event hp hX hf warp he
    (fun _ => nofun) range.1 range.2
  obtain ⟨s,i,v⟩ := d
  obtain rfl := qk_site_Cover j s pcEq
  obtain ⟨desc,atmem,a,b,ctas,grp,lo,hi⟩ := q_operands hp j ht hc ff
  obtain ⟨own,_⟩ := owner hp (V5.Frame.lt_of_get hX he) grp lo hi
  change V5.pollRound 2462 _ = i+1 at hq
  exact ⟨i,hq,desc,b,own⟩

private theorem pv_spec {Q L m X g kR j dst sp acc mask} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X) (words : RoleBytes L X)
    (he : X.get (g,kR) = some ⟨pvPc j,.tc (.mma dst sp acc mask)⟩) :
    ∃ i, V5.pollRound 2510 ((X.tr g).take kR) = i ∧ sp.descriptor = Lib.pvDesc ∧
      sp.b = ⟨vWord L i j*16,16384,1024,0,false,false,.b128⟩ ∧ sp.lowCta = g/L.block := by
  have warp := (read_slot hp hX hf words he).1
  have range : 2422 < pvPc j ∧ pvPc j < 2557 := by fin_cases j <;> decide
  obtain ⟨w,x,d,t,ins,o,ht,loop,pcEq,hc,ff,hq,hp'⟩ := mma_event hp hX hf warp he
    (fun _ => nofun) range.1 range.2
  obtain ⟨s,i,v⟩ := d
  obtain rfl := pv_site_Cover j s pcEq
  obtain ⟨desc,atmem,-,b,ctas,grp,lo,hi⟩ := v_operands hp j ht hc ff
  obtain ⟨own,_⟩ := owner hp (V5.Frame.lt_of_get hX he) grp lo hi
  change V5.pollRound 2510 _ = i at hp'
  exact ⟨i,hp',desc,b,own⟩

/-- **The MMA lane read every byte of both tiles of a slot before the slot's empty commit.**
For the empty commit at position `jc` of PV ordinal `P`, each byte of the K tile and of the V
tile of slot `(P - 1) % 3` is a B operand byte of an MMA the lane issued before the commit, whose
PV ordinal is at least `P - 2`. -/
public theorem commit_covers {Q L m X g jc sp} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X) (words : RoleBytes L X)
    (hu : NoUbOutside L X) (he : X.get (g,jc) = some ⟨2546,.tc (.commit sp)⟩) :
    ∀ base, (base = L.sharedBase+32768*((V5.pollRound 2510 ((X.tr g).take jc)-1)%3) ∨
        base = L.sharedBase+98304+32768*((V5.pollRound 2510 ((X.tr g).take jc)-1)%3)) →
      ∀ a, a<32768 → ∃ kR < jc, ∃ pc dst s acc mask idx,
        X.get (g,kR) = some ⟨pc,.tc (.mma dst s acc mask)⟩ ∧
        s.byteLoc .b idx = some ⟨.shared,g/L.block,base+a⟩ ∧
        V5.pollRound 2510 ((X.tr g).take jc) ≤ V5.pollRound 2510 ((X.tr g).take kR)+2 := by
  obtain ⟨pos,qk,pv⟩ := commit_history hp hX hf words hu he
  have align := hp.sharedAlignment
  intro base hb a ha
  rcases hb with rfl|rfl
  · obtain ⟨j,idx,cov⟩ := Lib.k_cover
      (B := L.sharedBase+32768*((V5.pollRound 2510 ((X.tr g).take jc)-1)%3)) (a := a) (by omega) ha
    obtain ⟨kR,lt,dst,sp',acc,mask,get,q,p⟩ := qk j
    obtain ⟨i,hi,desc,b,low⟩ := qk_spec hp hX hf words get
    refine ⟨kR,lt,_,dst,sp',acc,mask,idx,get,?_,by omega⟩
    have jb := j.isLt
    have iv : i = V5.pollRound 2510 ((X.tr g).take jc)-1 := by omega
    have eq : kWord L i j*16 = L.sharedBase+32768*((V5.pollRound 2510 ((X.tr g).take jc)-1)%3)
        + 16384*(j.val/4) + 32*(j.val%4) := by
      subst iv
      dsimp [kWord,kLo]
      omega
    have := cov sp' desc (by rw [b,eq])
    rw [this,low]
  · obtain ⟨j,idx,cov⟩ := Lib.v_cover
      (B := L.sharedBase+98304+32768*((V5.pollRound 2510 ((X.tr g).take jc)-1)%3)) (a := a)
      (by omega) ha
    obtain ⟨kR,lt,dst,sp',acc,mask,get,p⟩ := pv j
    obtain ⟨i,hi,desc,b,low⟩ := pv_spec hp hX hf words get
    refine ⟨kR,lt,_,dst,sp',acc,mask,idx,get,?_,by omega⟩
    have jb := j.isLt
    have iv : i = V5.pollRound 2510 ((X.tr g).take jc) := by omega
    have eq : vWord L i j*16 = L.sharedBase+98304+32768*((V5.pollRound 2510 ((X.tr g).take jc)-1)%3)
        + 2048*j.val := by
      subst iv
      dsimp [vWord,vLo]
      omega
    have := cov sp' desc (by rw [b,eq])
    rw [this,low]

private theorem pv_pce (j : Fin 8) : Lib.pvIssue j = pvPc j := by fin_cases j <;> rfl

/-- **The steps a PV issue follows in its lane**: with `b` its PV ordinal, the lane issued each QK
step of block `b - 1` and each earlier PV step of block `b` before it. -/
public theorem pv_prior {Q L m X g k pc dst s acc mask} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X) (words : RoleBytes L X)
    (hu : NoUbOutside L X) (he : X.get (g,k) = some ⟨pc,.tc (.mma dst s acc mask)⟩)
    {j : Fin 8} (hj : pc = Lib.pvIssue j) :
    1 ≤ V5.pollRound 2510 ((X.tr g).take k) ∧
      (∀ j' : Fin 8, ∃ kR < k, ∃ d' s' a' m',
        X.get (g,kR) = some ⟨Lib.qkIssue j',.tc (.mma d' s' a' m')⟩ ∧
        V5.pollRound 2462 ((X.tr g).take kR) = V5.pollRound 2510 ((X.tr g).take k)) ∧
      (∀ j' : Fin 8, j'.val < j.val → ∃ kR < k, ∃ d' s' a' m',
        X.get (g,kR) = some ⟨Lib.pvIssue j',.tc (.mma d' s' a' m')⟩ ∧
        V5.pollRound 2510 ((X.tr g).take kR) = V5.pollRound 2510 ((X.tr g).take k)) ∧
      (2 ≤ V5.pollRound 2510 ((X.tr g).take k) → ∃ kR < k, ∃ d' s' a' m',
        X.get (g,kR) = some ⟨Lib.pvIssue 7,.tc (.mma d' s' a' m')⟩ ∧
        V5.pollRound 2510 ((X.tr g).take kR) = V5.pollRound 2510 ((X.tr g).take k) - 1) := by
  have range : 2422 < pvPc j ∧ pvPc j < 2557 := by fin_cases j <;> decide
  have pce := pv_pce j
  have warp := (read_slot hp hX hf words he).1
  have hlead : ElectLead L g (X.tr g) := by
    obtain ⟨ev,hev,ew⟩ := elected_issue hp hX hf he (by
      subst hj
      fin_cases j <;> decide)
    exact Lib.electLead_of_elected hX ⟨ev,(List.take_sublist k _).subset hev,ew⟩
  have hg := V5.Frame.lt_of_get hX he
  have nu := noUbBefore_of_get hX he
  obtain ⟨w,x,round,d,n,hs,pcEq,hist⟩ := hist_at hp hX hf words hu he warp hlead
    (by subst hj; change 2422 < Lib.pvIssue j; rw [pce]; exact range.1)
    (by subst hj; change Lib.pvIssue j < 2557; rw [pce]; exact range.2)
  obtain ⟨st,i,v⟩ := d
  obtain rfl := pv_site_Cover j st ((pce.symm.trans hj.symm).trans pcEq)
  obtain ⟨hi,_,ref,hq,hp',-⟩ := reached_table hf hg nu hs
  have loop : Inv ⟨.pv j,i,v⟩ := hi.1
  have pv : V5.pollRound 2510 ((X.tr g).take k) = i := (fcount hs (.poll 2510)).symm.trans hp'
  change 0 < i ∧ _ at loop
  rw [pv]
  refine ⟨loop.1,fun j' => ?_,fun j' hj' => ?_,fun h2 => ?_⟩
  · obtain ⟨kR,lt,d',s',a',m',get,q,-⟩ := hist.prev (.inr rfl) loop.1 j'
    exact ⟨kR,lt,d',s',a',m',by rw [qk_pce j']; exact get,q⟩
  · obtain ⟨kR,lt,d',s',a',m',get,q⟩ := hist.done j' (by simpa [vd] using hj')
    exact ⟨kR,lt,d',s',a',m',by rw [pv_pce j']; exact get,q⟩
  · obtain ⟨kR,lt,d',s',a',m',get,q⟩ := hist.last (.inr rfl) h2
    exact ⟨kR,lt,d',s',a',m',by rw [pv_pce 7]; exact get,q⟩

/-- **The steps a QK issue follows in its lane**: the lane issued each earlier QK step of its
block before it. -/
private theorem qk_prior' {Q L m X g k pc dst s acc mask} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X) (words : RoleBytes L X)
    (hu : NoUbOutside L X) (he : X.get (g,k) = some ⟨pc,.tc (.mma dst s acc mask)⟩)
    {j : Fin 8} (hj : pc = Lib.qkIssue j) :
    (∀ j' : Fin 8, j'.val < j.val → ∃ kR < k, ∃ d' s' a' m',
      X.get (g,kR) = some ⟨Lib.qkIssue j',.tc (.mma d' s' a' m')⟩ ∧
      V5.pollRound 2462 ((X.tr g).take kR) = V5.pollRound 2462 ((X.tr g).take k)) ∧
    (3 ≤ V5.pollRound 2462 ((X.tr g).take k) → ∃ kR < k, ∃ d' s' a' m',
      X.get (g,kR) = some ⟨Lib.pvIssue 7,.tc (.mma d' s' a' m')⟩ ∧
      V5.pollRound 2510 ((X.tr g).take kR) = V5.pollRound 2462 ((X.tr g).take k) - 2) := by
  have range : 2422 < qkPc j ∧ qkPc j < 2557 := by fin_cases j <;> decide
  have pce := qk_pce j
  have warp := (read_slot hp hX hf words he).1
  have hlead : ElectLead L g (X.tr g) := by
    obtain ⟨ev,hev,ew⟩ := elected_issue hp hX hf he (by
      subst hj
      fin_cases j <;> decide)
    exact Lib.electLead_of_elected hX ⟨ev,(List.take_sublist k _).subset hev,ew⟩
  have hg := V5.Frame.lt_of_get hX he
  have nu := noUbBefore_of_get hX he
  obtain ⟨w,x,round,d,n,hs,pcEq,hist⟩ := hist_at hp hX hf words hu he warp hlead
    (by subst hj; change 2422 < Lib.qkIssue j; rw [pce]; exact range.1)
    (by subst hj; change Lib.qkIssue j < 2557; rw [pce]; exact range.2)
  obtain ⟨st,i,v⟩ := d
  obtain rfl := qk_site_Cover j st ((pce.symm.trans hj.symm).trans pcEq)
  obtain ⟨hi,_,ref,hq,hp',-⟩ := reached_table hf hg nu hs
  have qr : V5.pollRound 2462 ((X.tr g).take k) = i+1 := (fcount hs (.poll 2462)).symm.trans hq
  refine ⟨fun j' hj' => ?_,fun h3 => ?_⟩
  · obtain ⟨kR,lt,d',s',a',m',get,q,-⟩ := hist.cur j' (by simpa [kd] using hj') (.inl rfl)
    exact ⟨kR,lt,d',s',a',m',by rw [qk_pce j']; exact get,by rw [q,qr]⟩
  · rw [qr] at h3
    obtain ⟨kR,lt,d',s',a',m',get,q⟩ := hist.last (.inl rfl) (by change 2 ≤ i; omega)
    refine ⟨kR,lt,d',s',a',m',by rw [pv_pce 7]; exact get,?_⟩
    rw [q,qr]
    change i - 1 = i + 1 - 2
    omega

/-- **The steps a QK issue follows in its lane**: the lane issued each earlier QK step of its
block before it. -/
public theorem qk_prior {Q L m X g k pc dst s acc mask} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X) (words : RoleBytes L X)
    (hu : NoUbOutside L X) (he : X.get (g,k) = some ⟨pc,.tc (.mma dst s acc mask)⟩)
    {j : Fin 8} (hj : pc = Lib.qkIssue j) :
    ∀ j' : Fin 8, j'.val < j.val → ∃ kR < k, ∃ d' s' a' m',
      X.get (g,kR) = some ⟨Lib.qkIssue j',.tc (.mma d' s' a' m')⟩ ∧
      V5.pollRound 2462 ((X.tr g).take kR) = V5.pollRound 2462 ((X.tr g).take k) :=
  (qk_prior' hp hX hf words hu he hj).1

/-- **The last PV step before a QK issue**: from the third ready poll on, the lane issued the last
step of the PV of the block before the previous one. -/
public theorem qk_last {Q L m X g k pc dst s acc mask} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X) (words : RoleBytes L X)
    (hu : NoUbOutside L X) (he : X.get (g,k) = some ⟨pc,.tc (.mma dst s acc mask)⟩)
    {j : Fin 8} (hj : pc = Lib.qkIssue j) :
    3 ≤ V5.pollRound 2462 ((X.tr g).take k) → ∃ kR < k, ∃ d' s' a' m',
      X.get (g,kR) = some ⟨Lib.pvIssue 7,.tc (.mma d' s' a' m')⟩ ∧
      V5.pollRound 2510 ((X.tr g).take kR) = V5.pollRound 2462 ((X.tr g).take k) - 2 :=
  (qk_prior' hp hX hf words hu he hj).2

/-- **The QK issues of a step are counted by the rounds**: before the issue of step `j` the lane
issued it once per earlier ready poll of the QK loop. -/
public theorem qk_count {Q L m X g k pc dst s acc mask} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X) (words : RoleBytes L X)
    (he : X.get (g,k) = some ⟨pc,.tc (.mma dst s acc mask)⟩)
    {j : Fin 8} (hj : pc = Lib.qkIssue j) :
    ((X.tr g).take k).countP (fun e => e.pc == pc) + 1 = V5.pollRound 2462 ((X.tr g).take k) := by
  change ((X.tr g).take k).countP (cls (.atPc pc)) + 1 = _
  have range : 2422 < qkPc j ∧ qkPc j < 2557 := by fin_cases j <;> decide
  have pce := qk_pce j
  have warp := (read_slot hp hX hf words he).1
  have lead : ElectLead L g (X.tr g) := by
    obtain ⟨ev,hev,ew⟩ := elected_issue hp hX hf he (by
      subst hj
      fin_cases j <;> decide)
    exact Lib.electLead_of_elected hX ⟨ev,(List.take_sublist k _).subset hev,ew⟩
  have hg := V5.Frame.lt_of_get hX he
  have nu := noUbBefore_of_get hX he
  have pcs : pc = qkPc j := hj.trans pce
  have nuk (f : Fault) : (⟨pc,.tc (.mma dst s acc mask)⟩ : Event).kind ≠ .ub f := nofun
  obtain ⟨w,x,round,d,n,hs,pcEq⟩ := mma_state hp hX hf he nuk (by show 2422 < pc; omega)
    (by show pc < 2557; omega)
  have hk : k ≤ (X.tr g).length := (List.getElem?_eq_some_iff.mp he).1.le
  have cnt := mma_history_at hp hX hf words (I := QkCnt) (fun n z => qkCnt_start z)
    (fun k d n e d' get _ _ pc' inv _ _ _ h move => qkCnt_step lead
      (fun k pc md a b c recv ok get site => broadcast_seven hp hX hf words warp get site)
      get pc' inv h move) hk hs (prefix_ub_zero hs nu)
  obtain ⟨st,i,v⟩ := d
  obtain rfl := qk_site_Cover j st (pcs.symm.trans pcEq)
  obtain ⟨-,-,-,hq,-⟩ := reached_table hf hg nu hs
  have rounds : V5.pollRound 2462 ((X.tr g).take k) = i + 1 :=
  (fcount hs (.poll 2462)).symm.trans hq
  have atpc : n (.atPc (qkPc j)) = ((X.tr g).take k).countP (cls (.atPc (qkPc j))) :=
    fcount hs (.atPc (qkPc j))
  have c1 := cnt.2 j
  simp only [qpend, polls, le_refl, ↓reduceIte] at c1
  rw [pcs]
  omega

/-- **A step of the QK loop is issued once per round**: two issues of one step in a lane are in
different rounds. -/
public theorem qk_once {Q L m X g k1 k2 pc d1 s1 a1 m1 d2 s2 a2 m2} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X) (words : RoleBytes L X)
    (h1 : X.get (g,k1) = some ⟨pc,.tc (.mma d1 s1 a1 m1)⟩)
    (h2 : X.get (g,k2) = some ⟨pc,.tc (.mma d2 s2 a2 m2)⟩) {j : Fin 8}
    (hj : pc = Lib.qkIssue j) (lt : k1 < k2) :
    V5.pollRound 2462 ((X.tr g).take k1) < V5.pollRound 2462 ((X.tr g).take k2) := by
  have c1 := qk_count hp hX hf words h1 hj
  have c2 := qk_count hp hX hf words h2 hj
  have get1 : (X.tr g)[k1]? = some ⟨pc,.tc (.mma d1 s1 a1 m1)⟩ := h1
  have step : ((X.tr g).take (k1+1)).countP ((fun e => e.pc == pc)) =
      ((X.tr g).take k1).countP ((fun e => e.pc == pc)) + 1 := by
    rw [List.take_add_one, get1]
    simp [List.countP_append]
  have mono : ((X.tr g).take (k1+1)).countP ((fun e => e.pc == pc)) ≤
      ((X.tr g).take k2).countP ((fun e => e.pc == pc)) := by
    have := (List.take_sublist (k1+1) ((X.tr g).take k2)).countP_le (p := (fun e => e.pc == pc))
    rwa [List.take_take, Nat.min_eq_left (by omega)] at this
  omega

/-- **The PV issues of a step are counted by the polls**: before the issue of step `j` the lane
issued it once per earlier ready poll of the PV loop. -/
public theorem pv_count {Q L m X g k pc dst s acc mask} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X) (words : RoleBytes L X)
    (he : X.get (g,k) = some ⟨pc,.tc (.mma dst s acc mask)⟩)
    {j : Fin 8} (hj : pc = Lib.pvIssue j) :
    ((X.tr g).take k).countP (fun e => e.pc == pc) + 1 = V5.pollRound 2510 ((X.tr g).take k) := by
  change ((X.tr g).take k).countP (cls (.atPc pc)) + 1 = _
  have range : 2422 < pvPc j ∧ pvPc j < 2557 := by fin_cases j <;> decide
  have pcs : pc = pvPc j := hj.trans (pv_pce j)
  have warp := (read_slot hp hX hf words he).1
  have lead : ElectLead L g (X.tr g) := by
    obtain ⟨ev,hev,ew⟩ := elected_issue hp hX hf he (by
      subst hj
      fin_cases j <;> decide)
    exact Lib.electLead_of_elected hX ⟨ev,(List.take_sublist k _).subset hev,ew⟩
  have hg := V5.Frame.lt_of_get hX he
  have nu := noUbBefore_of_get hX he
  have nuk (f : Fault) : (⟨pc,.tc (.mma dst s acc mask)⟩ : Event).kind ≠ .ub f := nofun
  obtain ⟨w,x,round,d,n,hs,pcEq⟩ := mma_state hp hX hf he nuk (by show 2422 < pc; omega)
    (by show pc < 2557; omega)
  have hk : k ≤ (X.tr g).length := (List.getElem?_eq_some_iff.mp he).1.le
  have cnt := mma_history_at hp hX hf words (I := PvCnt) (fun n z => pvCnt_start z)
    (fun k d n e d' get _ _ pc' inv _ _ _ h move => pvCnt_step lead
      (fun k pc md a b c recv ok get site => broadcast_seven hp hX hf words warp get site)
      get pc' inv h move) hk hs (prefix_ub_zero hs nu)
  obtain ⟨st,i,v⟩ := d
  obtain rfl := pv_site_Cover j st (pcs.symm.trans pcEq)
  obtain ⟨-,-,-,-,hp',-⟩ := reached_table hf hg nu hs
  have rounds : V5.pollRound 2510 ((X.tr g).take k) = i := (fcount hs (.poll 2510)).symm.trans hp'
  have atpc : n (.atPc (pvPc j)) = ((X.tr g).take k).countP (cls (.atPc (pvPc j))) :=
    fcount hs (.atPc (pvPc j))
  have c1 := cnt.2 j
  simp only [ppend, polls, le_refl, ↓reduceIte] at c1
  rw [pcs]
  omega

/-- **A step of the PV loop is issued once per poll**: two issues of one step in a lane are
after different polls. -/
public theorem pv_once {Q L m X g k1 k2 pc d1 s1 a1 m1 d2 s2 a2 m2} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X) (words : RoleBytes L X)
    (h1 : X.get (g,k1) = some ⟨pc,.tc (.mma d1 s1 a1 m1)⟩)
    (h2 : X.get (g,k2) = some ⟨pc,.tc (.mma d2 s2 a2 m2)⟩) {j : Fin 8}
    (hj : pc = Lib.pvIssue j) (lt : k1 < k2) :
    V5.pollRound 2510 ((X.tr g).take k1) < V5.pollRound 2510 ((X.tr g).take k2) := by
  have c1 := pv_count hp hX hf words h1 hj
  have c2 := pv_count hp hX hf words h2 hj
  have get1 : (X.tr g)[k1]? = some ⟨pc,.tc (.mma d1 s1 a1 m1)⟩ := h1
  have step : ((X.tr g).take (k1+1)).countP ((fun e => e.pc == pc)) =
      ((X.tr g).take k1).countP ((fun e => e.pc == pc)) + 1 := by
    rw [List.take_add_one, get1]
    simp [List.countP_append]
  have mono := (List.take_sublist (k1+1) ((X.tr g).take k2)).countP_le (p := (fun e => e.pc == pc))
  rw [List.take_take, Nat.min_eq_left (by omega)] at mono
  omega

/-- **The history before a done commit**: the lane issued the last PV step of its block before
it. -/
public theorem done_history {Q L m X g jc sp} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X) (words : RoleBytes L X)
    (hu : NoUbOutside L X) (he : X.get (g,jc) = some ⟨2548,.tc (.commit sp)⟩) :
    ∃ kR < jc, ∃ dst s acc mask,
      X.get (g,kR) = some ⟨Lib.pvIssue 7,.tc (.mma dst s acc mask)⟩ ∧
      V5.pollRound 2510 ((X.tr g).take kR) = V5.pollRound 2510 ((X.tr g).take jc) := by
  have hg := V5.Frame.lt_of_get hX he
  have nu := noUbBefore_of_get hX he
  obtain ⟨w,x,round,d,n,hs,pcEq,hist⟩ := commit_hist hp hX hf words hu he (.inr (.inr (.inl rfl)))
  obtain ⟨s,i,v⟩ := d
  change 2548 = s.pc at pcEq
  obtain rfl := pvCommit2_site s pcEq
  obtain ⟨hi,_,ref,hq,hp',-⟩ := reached_table hf hg nu hs
  have pv : V5.pollRound 2510 ((X.tr g).take jc) = i := (fcount hs (.poll 2510)).symm.trans hp'
  obtain ⟨kR,lt,d',s',a',m',get,q⟩ := hist.commit2 rfl
  exact ⟨kR,lt,d',s',a',m',by rw [pv_pce 7]; exact get,by rw [q,pv]⟩

private theorem finCommit_site (s : Site) : 2553 = s.pc → s = .finCommit := by
  cases s <;> repeat' first | decide +kernel | (rename_i j; revert j)

/-- **The history before the final commit**: a lane whose CTA has blocks issued the last PV step of
its last block before it, the PV step of the ordinal of the last block. -/
public theorem final_history_ord {Q L m X g jc sp} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X) (words : RoleBytes L X)
    (hu : NoUbOutside L X) (he : X.get (g,jc) = some ⟨2553,.tc (.commit sp)⟩)
    (nz : Lib.blocksOf Q L (g/L.block) ≠ 0) :
    ∃ kR < jc, ∃ dst s acc mask,
      X.get (g,kR) = some ⟨Lib.pvIssue 7,.tc (.mma dst s acc mask)⟩ ∧
      V5.pollRound 2510 ((X.tr g).take kR) = Lib.blocksOf Q L (g/L.block) := by
  have hg := V5.Frame.lt_of_get hX he
  have nu := noUbBefore_of_get hX he
  obtain ⟨w,x,round,d,n,hs,pcEq,hist⟩ := commit_hist hp hX hf words hu he (.inr (.inr (.inr rfl)))
  have fc := mma_fin_count hp hX hf words (List.getElem?_eq_some_iff.mp he).1.le hs
    (prefix_ub_zero hs nu)
  obtain ⟨s,i,v⟩ := d
  change 2553 = s.pc at pcEq
  obtain rfl := finCommit_site s pcEq
  obtain ⟨hi,_,ref,-,-⟩ := reached_table hf hg nu hs
  have limit : low v = Lib.blocksOf Q L (g/L.block) := ref_count ref rfl
  have adm : Lib.blocksOf Q L (g/L.block) ≤ 2147483646 := Lib.iter_admitted hp hg
  obtain ⟨pv,lim0⟩ := hist.fin rfl
  have lim1 : i = 0 → low v = 0 ∨ 2147483646 < low v := lim0
  have pv1 : 1 ≤ i → PVE X g (i-1) 7 jc := pv
  have i1 : 1 ≤ i := by
    by_contra! z
    have := lim1 (by omega)
    omega
  obtain ⟨kR,lt,d',s',a',m',get,q⟩ := pv1 i1
  have hi : i = low v + 1 := ((fc : finS .finCommit = true → _) rfl).resolve_right (Nat.ne_of_gt i1)
  refine ⟨kR,lt,d',s',a',m',by rw [pv_pce 7]; exact get,?_⟩
  change V5.pollRound 2510 (List.take kR (X.tr g)) = i - 1 at q
  omega
/-- **The history before the final commit**: the last PV step of the last block. -/
public theorem final_history {Q L m X g jc sp} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X) (words : RoleBytes L X)
    (hu : NoUbOutside L X) (he : X.get (g,jc) = some ⟨2553,.tc (.commit sp)⟩)
    (nz : Lib.blocksOf Q L (g/L.block) ≠ 0) :
    ∃ kR < jc, ∃ dst s acc mask,
      X.get (g,kR) = some ⟨Lib.pvIssue 7,.tc (.mma dst s acc mask)⟩ := by
  obtain ⟨kR,lt,d,s,a,m',get,-⟩ := final_history_ord hp hX hf words hu he nz
  exact ⟨kR,lt,d,s,a,m',get⟩

end PTX.Kernels.InklingRelDecode.Proof.Mma.Export

end

/-! ## Mma.Export.Producer -/

section

namespace PTX.Kernels.InklingRelDecode.Proof.Mma.Export
open PTX PTX.Proof PTX.V5.Progress PTX.V5.Frame PTX.Kernels.InklingRelDecode.Proof.Frame5

/-- A commit from block r. The successful wait ordinal distinguishes successive
uses of the same barrier by this lane. -/
@[expose] public def Issued (X : Execution) (g pc wait r : Nat) (obj : Loc) : Prop :=
  ∃ k sp, X.get (g,k)=some ⟨pc,.tc (.commit sp)⟩ ∧ sp.mbar=obj ∧
    V5.pollRound wait ((X.tr g).take k)=r+1

private def waitPc : LoopIssue → Nat | .score => 2462 | .empty | .done => 2510

private theorem short {Q L m X g r} (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (hf : Follow Q L X) (words : RoleBytes L X) (hu : NoUbOutside L X) (hg : g<L.threads)
    (warp : g%L.block/32=7) (wins : ElectLead L g (X.tr g)) (hi : r<Lib.blocksOf Q L (g/L.block))
    (op : LoopIssue) (missing : ¬Issued X g op.commit.site.pc (waitPc op) r
      (op.commit.spec L g (op.iter r)).mbar) :
    threadTime (scheduleV Q L) X g≤op.slot r ∧ ∀ k pc, X.get (g,k)≠some ⟨pc,.exit⟩ := by
  have issue {d k e} (get : X.get (g,k)=some e) (hs : Common.RoleView.AtMma Q L X g k d)
      (q : V5.pollRound 2462 ((X.tr g).take k) = (Mma.polls d).1)
      (p : V5.pollRound 2510 ((X.tr g).take k) = (Mma.polls d).2)
      (site : d.site=op.commit.site) (atR : d.i=op.iter r) : False := by
    have nu (f : Fault) : e.kind≠.ub f := by
      cases e with | mk p kd => rintro rfl; exact (hu.worker (by omega)).kind get _ rfl
    obtain ⟨pc, R, t, ins, o, hat, hc, fire⟩ :=
      Common.RoleView.atMma_fired hp hX hs get nu
    obtain ⟨s,i,v⟩ := d
    obtain rfl : s=op.commit.site := site
    obtain rfl : i=op.iter r := atR
    have kd := commit_shape (R := R) (v := v) hp hg op.commit hat hc fire
    have eq : e=⟨op.commit.site.pc,.tc (.commit (op.commit.spec L g (op.iter r)))⟩ := by
      cases e; congr 1
    apply missing
    refine ⟨k,_,eq ▸ get,rfl,?_⟩
    cases op with
    | score => exact q
    | empty | done => exact p
  apply Common.RoleView.mma_deadline_view hp hX hf words (hu.worker (by omega)) hg warp
    (by unfold LoopIssue.slot slotTime Lib.Slots.mma Lib.Slots.frame; omega)
    (op.before r) trivial (fun _ h => (LoopIssue.cut h).1)
  intro d k e get nu old hs inv ref hq hp' _
  refine ⟨fun eq => ?_, fun dn go => ?_⟩
  · obtain ⟨site, atR⟩ := (LoopIssue.cut old).2 eq
    exact issue get hs hq hp' site atR
  · have next := LoopIssue.before_next go old (fun read => by
      rw [ref_count ref read]; exact ⟨hi, Lib.iter_admitted hp hg⟩)
      (fun m i ld kd => (wins e (List.mem_of_getElem? get) m i ld kd).symm)
      (fun md a b c v ok kd => by
        obtain ⟨src, _, _, ins, _, _, hc, fire⟩ :=
          Common.RoleView.atMma_fired hp hX hs get nu
        have sh : Execution.isShfl e = true := by cases e with | mk p k => cases kd; rfl
        have code := Lib.fires_shfl_op fire sh
        have enabled : Lib.canShuffle d.site.pc = true := by simp [Lib.canShuffle, hc, code]
        have pcs (s : Site) : Lib.canShuffle s.pc = true → s.pc = 2464 ∨ s.pc = 2512 := by
          cases s <;> repeat' first | decide +kernel | (rename_i j; revert j)
        cases e with | mk pc k =>
          cases kd
          change pc = d.site.pc at src
          rw [broadcast_seven hp hX hf words warp get (src ▸ pcs d.site enabled)]
          decide)
      (issue get hs hq hp') inv
    refine ⟨next, ?_⟩
    obtain ⟨s, i, v⟩ := dn
    rintro rfl
    exact next

public theorem score_short {Q L m X g r} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X) (words : RoleBytes L X)
    (hu : NoUbOutside L X)
    (hg : g<L.threads) (warp : g%L.block/32=7) (wins : ElectLead L g (X.tr g))
    (hi : r<Lib.blocksOf Q L (g/L.block))
    (missing : ¬Issued X g 2499 2462 r
      ⟨.shared,g/L.block,L.sharedBase+Iface.sReady ⟨r%2,by omega⟩⟩) :
    threadTime (scheduleV Q L) X g≤Lib.Slots.scoreCommit r ∧
      ∀ k pc, X.get (g,k)≠some ⟨pc,.exit⟩ :=
  short hp hX hf words hu hg warp wins hi .score missing

public theorem empty_short {Q L m X g r} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X) (words : RoleBytes L X)
    (hu : NoUbOutside L X)
    (hg : g<L.threads) (warp : g%L.block/32=7) (wins : ElectLead L g (X.tr g))
    (hi : r<Lib.blocksOf Q L (g/L.block))
    (missing : ¬Issued X g 2546 2510 r
      ⟨.shared,g/L.block,L.sharedBase+Iface.kvEmpty ⟨r%3,by omega⟩⟩) :
    threadTime (scheduleV Q L) X g≤Lib.Slots.emptyCommit r ∧
      ∀ k pc, X.get (g,k)≠some ⟨pc,.exit⟩ :=
  short hp hX hf words hu hg warp wins hi .empty missing

public theorem done_short {Q L m X g r} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X) (words : RoleBytes L X)
    (hu : NoUbOutside L X)
    (hg : g<L.threads) (warp : g%L.block/32=7) (wins : ElectLead L g (X.tr g))
    (hi : r<Lib.blocksOf Q L (g/L.block))
    (missing : ¬Issued X g 2548 2510 r
      ⟨.shared,g/L.block,L.sharedBase+Iface.oDone⟩) :
    threadTime (scheduleV Q L) X g≤Lib.Slots.doneCommit (r+1) ∧
      ∀ k pc, X.get (g,k)≠some ⟨pc,.exit⟩ :=
  short hp hX hf words hu hg warp wins hi .done missing

end PTX.Kernels.InklingRelDecode.Proof.Mma.Export

end

/-! ## Mma.Export.Skip -/

section

public section

/-! # No broadcast of the MMA loop is skipped

The thread machine counts the broadcasts that received no 7 (`Cls.skip`). Every broadcast of the
loop received one, so a lane's count is zero. -/

namespace PTX.Kernels.InklingRelDecode.Proof
open PTX.V5.Core (b32)
open PTX PTX.Proof

/-- **No broadcast of the loop is skipped**: every one received a 7. -/
theorem skip_zero {Q L m X g} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X) (words : RoleBytes L X)
    (warp : g%L.block/32=7) (k : Nat) : ((X.tr g).take k).countP (cls .skip) = 0 := by
  refine List.countP_eq_zero.mpr fun e he => ?_
  obtain ⟨j, get⟩ := List.mem_iff_getElem?.mp (List.mem_of_mem_take he)
  obtain ⟨pc, kd⟩ := e
  by_contra hs
  cases kd <;> try (simp [cls, Mma.skipEv] at hs; done)
  rename_i md a b c recv ok
  simp only [cls, Mma.skipEv, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hs
  have := Mma.Export.broadcast_seven hp hX hf words warp get hs.1
  subst this
  have := hs.2
  simp [Mma.low, Ref.Mma.low, Ref.Mma.wordBits, b32, truncBits] at this

end PTX.Kernels.InklingRelDecode.Proof

end
end
