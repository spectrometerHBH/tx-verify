-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.Fp16Gemm8192.Proof.Contracts
public import Kernels.Fp16Gemm8192.Proof.Protocol.ClcRing.Ring
public import Kernels.Fp16Gemm8192.Proof.Ref.CodeInst
public import Kernels.Fp16Gemm8192.Proof.Ref.Machine
public import Kernels.Fp16Gemm8192.Proof.Ref.Mma
public import Kernels.Fp16Gemm8192.Proof.Ref.Prologue
public import Kernels.Fp16Gemm8192.Proof.Rings
public import Kernels.Fp16Gemm8192.Proof.Support
public import Lemmas.Hw.Cluster.ClusterFirstPhase
public import Lemmas.V5.Cert.StaticSafe
public import Mathlib.Tactic.FinCases
import Kernels.Fp16Gemm8192.Proof.Cert.Shard0
import Kernels.Fp16Gemm8192.Proof.Ref.MmaV5
import Kernels.Fp16Gemm8192.Proof.Ref.PrologueV5
import Lemmas.V5.NotEvent

public section

/-! ## PrologueIndex -/
namespace PTX.Kernels.Fp16Gemm8192.Proof
open PTX PTX.Proof PTX.V5 PTX.V5.Core PTX.V5.Domain
noncomputable section
set_option maxRecDepth 100000
namespace Prologue
/-- The index of the fence site: thread 0 fences after its initializations and warp 0's
allocation (`first`), the other threads of warp 0 after the election, and the other warps
directly after the shuffle. -/
@[expose]
def fenceIdx (L : Launch) (g w : Nat) : Nat :=
  if w = 0 then (if first L g then 23 else 4) else 1

/-- The number of events the thread performs before the prologue state `p` on its path. -/
@[expose]
def index (L : Launch) (g : Nat) (p : D) : Nat :=
  match p.site with
  | .shfl => 0
  | .elect => 1
  | .init i => 2 + i.val
  | .alloc => if first L g then 20 else 2
  | .allocWrite => if first L g then 21 else 3
  | .warpBar => if first L g then 22 else 3
  | .fence => fenceIdx L g p.w
  | .fenceInit => fenceIdx L g p.w + 1
  | .arrive => fenceIdx L g p.w + 2
  | .wait => fenceIdx L g p.w + 3
  | .setMaxReg => fenceIdx L g p.w + 4
  | .roleElect => fenceIdx L g p.w + 5

/-- The facts of a prologue state that hold along a run: the sites of warp 0 after the election
carry `w = 0`, the barrier initializations and the Tensor Memory write occur only in thread 0
(`first`), only warps 8 to 11 reach the register reallocation, and only warp 11 the role
election. -/
@[expose]
def Canon (L : Launch) (g : Nat) (p : D) : Prop :=
  (p.site = .elect ∨ p.site = .alloc ∨ p.site = .warpBar → p.w = 0) ∧
    (∀ i, p.site = .init i → first L g = true) ∧ (p.site = .allocWrite → first L g = true) ∧
    (p.site = .setMaxReg → p.w / 4 = 2) ∧ (p.site = .roleElect → p.w = 11)

/-- The register that holds the mbarrier address of initialization `i`. -/
@[expose]
def initBase (i : Fin 18) : Nat := regInitAddr i

/-- The register that holds the arrival count of initialization `i`. -/
@[expose]
def initReg (i : Fin 18) : Nat := regInitCnt i

theorem warpOf_of_first {L : Launch} {g : Nat} (hf : first L g = true) : warpOf L g = 0 := by
  rw [first_iff] at hf
  simp [warpOf, hf]

theorem laneOf_of_first {L : Launch} {g : Nat} (hf : first L g = true) : laneOf L g = 0 := by
  rw [first_iff] at hf
  simp [laneOf, hf]

theorem first_of_warp_lane {L : Launch} {g : Nat} (hw : warpOf L g = 0)
    (hl : laneOf L g = 0) : first L g = true := by
  rw [first_iff]
  simp only [warpOf, laneOf] at hw hl
  generalize g % L.block = m at hw hl ⊢
  omega

theorem first_false_of_warp {L : Launch} {g : Nat} (hw : warpOf L g ≠ 0) :
    first L g = false := by
  cases h : first L g
  · rfl
  · exact absurd (warpOf_of_first h) hw

theorem fenceIdx_pos (L : Launch) (g w : Nat) : 1 ≤ fenceIdx L g w := by
  unfold fenceIdx
  split_ifs <;> omega

theorem site_ne_shfl {L : Launch} {g : Nat} {p : D} (h : 1 ≤ index L g p) :
    p.site ≠ .shfl := by
  intro hs
  simp [index, hs] at h

/-- Warp 0's Tensor Memory allocation: lane 0 goes on to its address store, the other lanes go
to the warp barrier. -/
theorem alloc_cases {L : Launch} {g w : Nat} {e : Event} {q : D}
    (hn : next L g ⟨.alloc, w⟩ e = some (some (.inl q))) :
    (laneOf L g = 0 ∧ q = ⟨.allocWrite, w⟩) ∨
      (laneOf L g ≠ 0 ∧ q = ⟨.warpBar, w⟩) := by
  simp only [next] at hn
  split at hn
  · split_ifs at hn with hl
    · left
      simp only [Option.some.injEq, Sum.inl.injEq] at hn
      exact ⟨hl, hn.symm⟩
    · right
      simp only [Option.some.injEq, Sum.inl.injEq] at hn
      exact ⟨hl, hn.symm⟩
  · simp at hn

/-- Warp 11's election never continues to a prologue state. -/
theorem roleElect_not_inl {L : Launch} {g w : Nat} {e : Event} {q : D}
    (hn : next L g ⟨.roleElect, w⟩ e = some (some (.inl q))) : False := by
  simp only [next] at hn
  split at hn
  all_goals (try split_ifs at hn)
  all_goals simp at hn

/-- The transitions along the path: a prologue state with the thread's warp index and canonical
facts continues to the state at the next index, with the same warp index. -/
theorem trans_of_next {L : Launch} {g : Nat} {p p' : D} {e : Event}
    (hw : p.w = warpOf L g) (hc : Canon L g p) (hs : p.site ≠ .shfl)
    (hn : next L g p e = some (some (.inl p'))) :
    index L g p' = index L g p + 1 ∧ p'.w = p.w ∧ Canon L g p' := by
  obtain ⟨s, w⟩ := p
  obtain ⟨hA, hB, hC, -, -⟩ := hc
  cases s with
  | shfl => exact (hs rfl).elim
  | elect =>
    simp only [next, Option.some.injEq, Sum.inl.injEq] at hn
    subst hn
    have hw0 : w = 0 := hA (Or.inl rfl)
    subst hw0
    cases hf : first L g <;> simp [index, Canon, afterElect, afterInits, hf]
  | init i =>
    simp only [next] at hn
    have hf : first L g = true := hB i rfl
    have hw0 : w = 0 := hw.trans (warpOf_of_first hf)
    subst hw0
    split at hn
    · simp only [Option.some.injEq, Sum.inl.injEq] at hn
      subst hn
      refine ⟨by simp only [index]; omega, rfl, ?_, fun _ _ => hf, ?_, ?_, ?_⟩
      all_goals (intro h1; simp at h1)
    · simp only [Option.some.injEq, Sum.inl.injEq] at hn
      subst hn
      have hi : i.val = 17 := by
        have := i.isLt
        omega
      refine ⟨by simp [index, afterInits, hf, hi], rfl, fun _ => rfl, fun _ _ => hf, ?_, ?_, ?_⟩
      all_goals (intro h1; simp [afterInits] at h1)
  | alloc =>
    have hw0 : w = 0 := hA (Or.inr (Or.inl rfl))
    subst hw0
    rcases alloc_cases hn with ⟨hl, rfl⟩ | ⟨hl, rfl⟩
    · have hf : first L g = true := first_of_warp_lane (by rw [← hw]) hl
      refine ⟨by simp [index, hf], rfl, ?_⟩
      simp [Canon, hf]
    · cases hf : first L g
      · refine ⟨by simp [index, hf], rfl, ?_⟩
        simp [Canon]
      · exact absurd (laneOf_of_first hf) hl
  | allocWrite =>
    simp only [next, Option.some.injEq, Sum.inl.injEq] at hn
    subst hn
    have hf : first L g = true := hC rfl
    refine ⟨by simp [index, hf], rfl, ?_⟩
    exact ⟨fun _ => hw.trans (warpOf_of_first hf), fun j h1 => by simp at h1, fun _ => hf,
      fun h1 => by simp at h1, fun h1 => by simp at h1⟩
  | warpBar =>
    simp only [next, Option.some.injEq, Sum.inl.injEq] at hn
    subst hn
    have hw0 : w = 0 := hA (Or.inr (Or.inr rfl))
    subst hw0
    refine ⟨?_, rfl, ?_⟩
    · cases hf : first L g <;> simp [index, fenceIdx, hf]
    · simp [Canon]
  | fence | fenceInit | arrive =>
    simp only [next, Option.some.injEq, Sum.inl.injEq] at hn
    subst hn
    refine ⟨by simp only [index], rfl, ?_⟩
    simp [Canon]
  | wait =>
    simp only [next] at hn
    split at hn
    · rename_i hw2
      simp only [Option.some.injEq, Sum.inl.injEq] at hn
      subst hn
      refine ⟨by simp only [index], rfl, ?_⟩
      simp [Canon, hw2]
    · split at hn <;> simp at hn
  | setMaxReg =>
    simp only [next] at hn
    split_ifs at hn with h11
    · simp only [Option.some.injEq, Sum.inl.injEq] at hn
      subst hn
      refine ⟨by simp only [index], rfl, ?_⟩
      simp [Canon, h11]
    all_goals simp at hn
  | roleElect => exact (roleElect_not_inl hn).elim

/-- A prologue state that continues to a role is the cluster wait or a later state. -/
theorem wait_le_of_role {L : Launch} {g : Nat} {p : D} {e : Event} {r : Role}
    (hn : next L g p e = some (some (.inr r))) :
    index L g ⟨.wait, p.w⟩ ≤ index L g p := by
  obtain ⟨s, w⟩ := p
  cases s
  case wait => exact le_rfl
  case setMaxReg => simp only [index]; omega
  case roleElect => simp only [index]; omega
  all_goals
    simp only [next] at hn
    repeat' split at hn
    all_goals simp_all
end Prologue

open Prologue
/-- The state before the shuffle, the first event of every thread. -/
theorem stateAt_zero (L : Launch) (X : Execution) (g : Nat) :
    V5.Frame.stateAt (code L) X g 0 = some (some (.inl ⟨.shfl, 0⟩)) := rfl

/-- A prologue state's successor, when the state before is a prologue state. -/
theorem stateAt_succ_inl {L : Launch} {X : Execution} {g k : Nat} {e : Event} {p : Prologue.D}
    (he : (X.tr g)[k]? = some e) (hs : V5.Frame.stateAt (code L) X g k = some (some (.inl p))) :
    V5.Frame.stateAt (code L) X g (k + 1) = Prologue.next L g p e := by
  rw [V5.Frame.stateAt_succ he, hs]
  rfl

/-- A role's successor, mapped into the role states, is never a prologue state. -/
private theorem map_inr_ne {β : Type} {f : β → Prologue.Role} {o : Option (Option β)}
    {q : Prologue.D} (h : Option.map (Option.map (Sum.inr ∘ f)) o = some (some (.inl q))) :
    False := by
  rcases o with _ | _ | b <;> simp at h

/-- A role state's successor is never a prologue state. -/
theorem roleNext_not_inl {L : Launch} {g : Nat} {r : Prologue.Role} {e : Event} {q : Prologue.D}
    (h : (code L g).toMachine.next (some (.inr r)) e = some (some (.inl q))) : False := by
  cases r with
  | loader l => exact map_inr_ne (f := Prologue.Role.loader) (o := Loader.next L g l e) h
  | mma m => exact map_inr_ne (f := Prologue.Role.mma) (o := Mma.next L g m e) h
  | sched s => exact map_inr_ne (f := Prologue.Role.sched) (o := Scheduler.next L g s e) h
  | cons c => exact map_inr_ne (f := Prologue.Role.cons) (o := Consumer.next L g c e) h

/-- The first event of the thread is the shuffle, and the state after it is the election (warp 0)
or the fence (the other warps), with the warp index. -/
theorem stateAt_one {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}
    (hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X) {g : Nat} (hg : g < L.threads)
    (h0 : 0 < (X.tr g).length) :
    V5.Frame.stateAt (code L) X g 1 = some (some (.inl ⟨if Prologue.warpOf L g = 0 then .elect
      else Prologue.afterElect L g (Prologue.warpOf L g), Prologue.warpOf L g⟩)) := by
  obtain ⟨e0, he0⟩ : ∃ e, (X.tr g)[0]? = some e := ⟨_, List.getElem?_eq_getElem h0⟩
  have hfirst := first_event hpre hX hg (show X.get (g, 0) = some e0 from he0)
  have hw12 := Prologue.warpOf_lt hpre g
  have hv : (BitVec.ofNat 64 (Prologue.warpOf L g)).toNat = Prologue.warpOf L g := by
    rw [BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by omega)
  have h1 : V5.Frame.stateAt (code L) X g 1 = Prologue.next L g ⟨.shfl, 0⟩ e0 :=
    stateAt_succ_inl he0 (stateAt_zero L X g)
  rw [h1, hfirst]
  simp [Prologue.next, PTX.V5.Core.b32, hv, hw12]

/-- What the run of thread `g` looks like before its `k`-th event: a prologue state is at index `k`
(with its canonical facts), and a role state is past the cluster arrive and wait. -/
@[expose]
def OnPath (L : Launch) (X : Execution) (g k : Nat) : Prop :=
  (∀ p, V5.Frame.stateAt (code L) X g k = some (some (.inl p)) →
      k = Prologue.index L g p ∧ (0 < k → p.w = Prologue.warpOf L g) ∧ Prologue.Canon L g p) ∧
  (∀ r, V5.Frame.stateAt (code L) X g k = some (some (.inr r)) →
      Prologue.index L g ⟨.wait, Prologue.warpOf L g⟩ < k)

theorem onPath_zero (L : Launch) (X : Execution) (g : Nat) : OnPath L X g 0 := by
  refine ⟨fun p hp => ?_, fun r hr => ?_⟩
  · rw [stateAt_zero] at hp
    simp only [Option.some.injEq, Sum.inl.injEq] at hp
    subst hp
    refine ⟨rfl, fun h => absurd h (lt_irrefl 0), ?_, ?_, ?_, ?_, ?_⟩ <;> simp
  · rw [stateAt_zero] at hr
    simp at hr

theorem onPath_one {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}
    (hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X) {g : Nat} (hg : g < L.threads)
    (h0 : 0 < (X.tr g).length) : OnPath L X g 1 := by
  refine ⟨fun p hp => ?_, fun r hr => ?_⟩
  · rw [stateAt_one hpre hX hg h0] at hp
    simp only [Option.some.injEq, Sum.inl.injEq] at hp
    subst hp
    by_cases hw : Prologue.warpOf L g = 0
    · simp [hw, Prologue.index, Prologue.Canon]
    · have hF := Prologue.first_false_of_warp hw
      simp [hw, Prologue.afterElect, Prologue.afterInits, hF, Prologue.index,
        Prologue.fenceIdx, Prologue.Canon]
  · rw [stateAt_one hpre hX hg h0] at hr
    simp at hr

theorem onPath_succ {L : Launch} {X : Execution} {g k : Nat} {e : Event}
    (hk : 1 ≤ k) (he : (X.tr g)[k]? = some e) (hO : OnPath L X g k) :
    OnPath L X g (k + 1) := by
  obtain ⟨hP, hR⟩ := hO
  refine ⟨fun p hp => ?_, fun r hr => ?_⟩
  · rw [V5.Frame.stateAt_succ he] at hp
    cases hs : V5.Frame.stateAt (code L) X g k with
    | none => rw [hs] at hp; simp at hp
    | some σ =>
      rw [hs] at hp
      cases σ with
      | none =>
        have h' : (some none : Option (Option ThreadD)) = some (some (.inl p)) := hp
        simp at h'
      | some d =>
        cases d with
        | inl q =>
          obtain ⟨hq, hqw, hqc⟩ := hP q hs
          have hn : Prologue.next L g q e = some (some (.inl p)) := hp
          have hk1 : 1 ≤ Prologue.index L g q := by omega
          have hw : q.w = Prologue.warpOf L g := hqw (by omega)
          obtain ⟨hidx, hwp, hcp⟩ :=
            Prologue.trans_of_next hw hqc (Prologue.site_ne_shfl hk1) hn
          exact ⟨by omega, fun _ => hwp.trans hw, hcp⟩
        | inr r' => exact (roleNext_not_inl hp).elim
  · rw [V5.Frame.stateAt_succ he] at hr
    cases hs : V5.Frame.stateAt (code L) X g k with
    | none => rw [hs] at hr; simp at hr
    | some σ =>
      rw [hs] at hr
      cases σ with
      | none =>
        have h' : (some none : Option (Option ThreadD)) = some (some (.inr r)) := hr
        simp at h'
      | some d =>
        cases d with
        | inl q =>
          obtain ⟨hq, hqw, hqc⟩ := hP q hs
          have hn : Prologue.next L g q e = some (some (.inr r)) := hr
          have hk1 : 1 ≤ Prologue.index L g q := by omega
          have hw : q.w = Prologue.warpOf L g := hqw (by omega)
          have h := Prologue.wait_le_of_role hn
          rw [hw] at h
          omega
        | inr r' =>
          have := hR r' hs
          omega

/-- Along the whole run, the path invariant holds before every event. -/
theorem onPath_all {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}
    (hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X) {g : Nat} (hg : g < L.threads) :
    ∀ k, k ≤ (X.tr g).length → OnPath L X g k := by
  intro k
  induction k with
  | zero => intro _; exact onPath_zero L X g
  | succ k ih =>
    intro hk
    obtain ⟨e, he⟩ : ∃ e, (X.tr g)[k]? = some e := ⟨_, List.getElem?_eq_getElem (by omega)⟩
    cases k with
    | zero => exact onPath_one hpre hX hg (by omega)
    | succ j => exact onPath_succ (by omega) he (ih (by omega))

/-- **The prologue's index.** A prologue state of thread `g` before its `k`-th event is at index
`k` (the number of events before it), and after the shuffle its warp index is the thread's. -/
theorem stateAt_prologue {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}
    (hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X) {g k : Nat} (hg : g < L.threads)
    (hk : k ≤ (X.tr g).length) {p : Prologue.D} (h : V5.Frame.stateAt (code L) X g k =
      some (some (.inl p))) :
    k = Prologue.index L g p ∧ (0 < k → p.w = Prologue.warpOf L g) := by
  obtain ⟨h1, h2, -⟩ := (onPath_all hpre hX hg k hk).1 p h
  exact ⟨h1, h2⟩

/-- The states of a thread whose first events are the shuffle, the election and the
initializations: with `first`, the state before event `2 + j` is initialization `j`. -/
theorem stateAt_init_chain {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}
    (hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X) {g : Nat} (hg : g < L.threads)
    (hf : first L g = true) :
    ∀ j (hj : j < 18), 2 + j < (X.tr g).length →
      V5.Frame.stateAt (code L) X g (2 + j) = some (some (.inl ⟨.init ⟨j, hj⟩, 0⟩)) := by
  have hW : Prologue.warpOf L g = 0 := warpOf_of_first hf
  intro j
  induction j with
  | zero =>
    intro hj hlen
    have h0 : 0 < (X.tr g).length := by omega
    obtain ⟨e1, he1⟩ : ∃ e, (X.tr g)[1]? = some e := ⟨_, List.getElem?_eq_getElem (by omega)⟩
    have s1 : V5.Frame.stateAt (code L) X g 1 = some (some (.inl ⟨.elect, 0⟩)) := by
      rw [stateAt_one hpre hX hg h0, hW]
      simp
    have s2 : V5.Frame.stateAt (code L) X g 2 = some (some (.inl ⟨.init ⟨0, hj⟩, 0⟩)) := by
      show V5.Frame.stateAt (code L) X g (1 + 1) = _
      rw [stateAt_succ_inl he1 s1]
      simp [Prologue.next, Prologue.afterElect, hf]
    exact s2
  | succ j ih =>
    intro hj hlen
    obtain ⟨e, he⟩ : ∃ e, (X.tr g)[2 + j]? = some e :=
      ⟨_, List.getElem?_eq_getElem (by omega)⟩
    have hprev := ih (by omega) (by omega)
    show V5.Frame.stateAt (code L) X g (2 + j + 1) = _
    rw [stateAt_succ_inl he hprev]
    simp [Prologue.next, hj]

/-- The initializations' offsets and arrival counts fit the bounds of an mbarrier address and
count. -/
theorem initOff_facts : ∀ i : Fin 18,
    Prologue.initOff i ≤ 168 ∧ Prologue.initOff i % 8 = 0 ∧
      0 < Prologue.initCount i ∧ Prologue.initCount i < 2 ^ 20 := by
  decide

/-- Initialization `i` is the instruction `mbarrier.init [base], reg`. -/
theorem code_init_op (i : Fin 18) :
    kernel.code[(Prologue.Site.init i).pc]? =
      some ⟨none, .mbarInit (Prologue.initBase i) 0 (.reg (Prologue.initReg i))⟩ :=
  Prologue.code_init i

/-- **Initialization events.** On a CTA's thread 0, event `2 + i` is initialization `i`: it
initializes the mbarrier at offset `initOff i` of the CTA's shared memory, with the arrival count
`initCount i`. -/
theorem init_event {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}
    (hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X) {g : Nat} (hg : g < L.threads)
    (hf : g % L.block = 0) (i : Fin 18) {e : Event} (he : X.get (g, 2 + i.val) = some e) :
    e.kind = .mbInit (Prologue.initLoc L g i) (Prologue.initCount i) := by
  have he' : (X.tr g)[2 + i.val]? = some e := he
  have hlen : 2 + i.val < (X.tr g).length := by
    obtain ⟨h, -⟩ := List.getElem?_eq_some_iff.mp he'
    exact h
  have hs := stateAt_init_chain hpre hX hg ((first_iff L g).2 hf) i.val i.isLt hlen
  obtain ⟨t, ins, o, hat, -, hc, hfire⟩ :=
    V5.Frame.fired_site (fun _ => sound hpre) hX he' hs (.inl rfl)
  rw [(Prologue.event_init hpre i rfl hat hc hfire).1]

/-- **The cluster barrier before the role.** A role state is reached after the cluster arrive
and the cluster wait of the thread. -/
theorem cluster_before_role {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}
    (hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X) {g k : Nat} (hg : g < L.threads)
    (hk : k ≤ (X.tr g).length) {r : Prologue.Role}
    (h : V5.Frame.stateAt (code L) X g k = some (some (.inr r))) :
    Prologue.index L g ⟨.arrive, Prologue.warpOf L g⟩ + 1 < k := by
  have h' := (onPath_all hpre hX hg k hk).2 r h
  simp only [Prologue.index] at h' ⊢
  omega
end
end PTX.Kernels.Fp16Gemm8192.Proof

/-! ## PrologueCluster -/
namespace PTX.Kernels.Fp16Gemm8192.Proof
private theorem op_of_eventClass {op : Op}
    (h : PTX.V5.opEventClass op = .exit ∨ PTX.V5.opEventClass op = .cluster) :
    (op = .ret ∨ op = .exit) ∨ ∃ cop, op = .cluster cop := by
  cases op <;> simp [PTX.V5.opEventClass] at h ⊢
  case mem a => cases hk : a.kind <;> simp [hk] at h
  case warp w =>
    cases hk : w.kind <;> simp [hk] at h
    cases ‹VoteMode› <;> simp_all
  case fence f => cases f <;> simp at h

theorem fires_exit_op {A : List Assumption} {L : Launch} {g pc : Nat}
    {t : TState} {op : Op} {e : Event} {o : Option TState}
    (hf : Fires pc (eventTmpl A L g t op) e o) (hk : e.kind = .exit) :
    op = .ret ∨ op = .exit := by
  have hc := PTX.V5.fires_eventClass hf
  rw [hk] at hc
  have hcls : PTX.V5.opEventClass op = .exit := by
    cases h : PTX.V5.opEventClass op <;> simp [h, PTX.V5.EventInClass] at hc
    rfl
  rcases op_of_eventClass (.inl hcls) with h | ⟨cop, rfl⟩
  · exact h
  · cases hcls

theorem fires_cluster_op {A : List Assumption} {L : Launch} {g pc : Nat}
    {t : TState} {op : Op} {e : Event} {o : Option TState} {cop : ClusterOp}
    (hf : Fires pc (eventTmpl A L g t op) e o) (hk : e.kind = .cluster cop) :
    op = .cluster cop := by
  have hc := PTX.V5.fires_eventClass hf
  rw [hk] at hc
  have hcls : PTX.V5.opEventClass op = .cluster := by
    cases h : PTX.V5.opEventClass op <;> simp [h, PTX.V5.EventInClass] at hc
    rfl
  rcases op_of_eventClass (.inr hcls) with (rfl | rfl) | ⟨cop', rfl⟩
  · cases hcls
  · cases hcls
  · change Fires pc (.cluster cop' (PTX.next t)) e o at hf
    obtain ⟨rfl, -⟩ := hf
    cases hk
    rfl

open PTX PTX.Proof PTX.V5 PTX.V5.Core PTX.V5.Domain
noncomputable section
set_option maxRecDepth 100000
namespace Prologue
/-- The index of thread `g`'s first cluster event, its cluster arrive. -/
@[expose]
def clusterIndex (L : Launch) (g : Nat) : Nat := index L g ⟨.arrive, warpOf L g⟩

theorem clusterIndex_eq (L : Launch) (g : Nat) :
    clusterIndex L g = fenceIdx L g (warpOf L g) + 2 := rfl

theorem clusterIndex_pos (L : Launch) (g : Nat) : 0 < clusterIndex L g := by
  rw [clusterIndex_eq]
  have := fenceIdx_pos L g (warpOf L g)
  omega

theorem clusterIndex_first {L : Launch} {g : Nat} (hf : first L g = true) :
    clusterIndex L g = 25 := by
  have hw := warpOf_of_first hf
  simp [clusterIndex_eq, fenceIdx, hw, hf]

theorem clusterIndex_cases (L : Launch) (g : Nat) :
    (first L g = true ∧ clusterIndex L g = 25) ∨
      (first L g = false ∧ warpOf L g = 0 ∧ clusterIndex L g = 6) ∨
      (warpOf L g ≠ 0 ∧ clusterIndex L g = 3) := by
  by_cases hw : warpOf L g = 0
  · cases hf : first L g
    · exact .inr (.inl ⟨rfl, hw, by simp [clusterIndex_eq, fenceIdx, hw, hf]⟩)
    · exact .inl ⟨rfl, by simp [clusterIndex_eq, fenceIdx, hw, hf]⟩
  · exact .inr (.inr ⟨hw, by simp [clusterIndex_eq, fenceIdx, hw]⟩)

/-- Before the arrive, a prologue state is never a wait, a register request or a role
election. -/
theorem site_ne_of_lt {L : Launch} {g : Nat} {p : D} (hw : p.w = warpOf L g)
    (h : index L g p < clusterIndex L g) :
    p.site ≠ .arrive ∧ p.site ≠ .wait ∧ p.site ≠ .setMaxReg ∧ p.site ≠ .roleElect := by
  obtain ⟨s, w⟩ := p
  simp only at hw h ⊢
  subst hw
  rw [clusterIndex_eq] at h
  cases s <;> simp only [index] at h <;> simp <;> omega

/-- The state at the cluster arrive index is the arrive. -/
theorem site_of_clusterIndex {L : Launch} {g : Nat} {p : D} (hc : Canon L g p)
    (hw : p.w = warpOf L g) (hi : index L g p = clusterIndex L g) : p.site = .arrive := by
  obtain ⟨s, w⟩ := p
  obtain ⟨hA, hB, hC, -, -⟩ := hc
  simp only at hw hi hA hB hC ⊢
  rcases clusterIndex_cases L g with ⟨hf, h25⟩ | ⟨hf, hw0, h6⟩ | ⟨hw0, h3⟩
  · have hw' : w = 0 := hw.trans (warpOf_of_first hf)
    subst hw'
    clear hw
    rw [h25] at hi
    cases s <;> simp_all [index, fenceIdx]
    omega
  · have hw' : w = 0 := hw.trans hw0
    subst hw'
    clear hw hw0
    rw [h6] at hi
    cases s <;> simp_all [index, fenceIdx]
  · have hw' : w ≠ 0 := by rw [hw]; exact hw0
    have hf' : first L g = false := first_false_of_warp hw0
    clear hw hw0
    rw [h3] at hi
    cases s <;> simp_all [index, fenceIdx]

/-- The successor of a prologue state at a site other than the shuffle, the tensor
allocation and the cluster and role sites is a prologue state. -/
theorem next_inl_site (L : Launch) (g : Nat) (p : D) (e : Event)
    (h1 : p.site ≠ .shfl) (h2 : p.site ≠ .alloc) (h3 : p.site ≠ .arrive) (h4 : p.site ≠ .wait)
    (h5 : p.site ≠ .setMaxReg) (h6 : p.site ≠ .roleElect) :
    ∃ p', next L g p e = some (some (.inl p')) := by
  obtain ⟨s, w⟩ := p
  cases s with
  | init i =>
    by_cases hl : i.val + 1 < 18
    · exact ⟨{ site := .init ⟨i.val + 1, hl⟩, w := w }, by simp [next, hl]⟩
    · exact ⟨{ site := afterInits w, w := w }, by simp [next, hl]⟩
  | elect | allocWrite | warpBar | fence | fenceInit => exact ⟨_, rfl⟩
  | shfl => exact absurd rfl h1
  | alloc => exact absurd rfl h2
  | arrive => exact absurd rfl h3
  | wait => exact absurd rfl h4
  | setMaxReg => exact absurd rfl h5
  | roleElect => exact absurd rfl h6

/-- A trace: an event followed by another event fires from the concrete state reached after
the events before it, with a continuing successor. -/
private theorem trace_fired_some {K : Kernel} {A : List Assumption} {L : Launch} {g : Nat}
    {M : Machine K A L g} {σ : M.St} {es : List Event} (h : M.Trace σ es) :
    ∀ {j : Nat} {e : Event}, es[j]? = some e → j + 1 < es.length →
      ∃ τ u, M.after σ (es.take j) = some τ ∧ M.Fired τ e (some u) := by
  induction h with
  | nil σ => intro j e hj; simp at hj
  | step hf hn rest ih =>
    intro j e hj hlen
    cases j with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hj
      subst hj
      exact ⟨_, _, by simp, hf⟩
    | succ j =>
      simp only [List.take_succ_cons, Machine.after_cons, hn, Option.bind_some]
      exact ih (by simpa using hj) (by simp only [List.length_cons] at hlen; omega)
  | last hf =>
    intro j e hj hlen
    simp only [List.length_singleton] at hlen
    omega
  | dead hf hn hlen' hub =>
    intro j e hj hlen
    cases j with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hj
      subst hj
      exact ⟨_, _, by simp, hf⟩
    | succ j =>
      simp only [List.length_cons] at hlen
      omega

/-- The Tensor Memory allocation of a prologue state, when the thread continues past it, is
the allocation event (lane 0 of warp 0 writes the column next), and the state continues. -/
theorem next_alloc_inl {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}
    (hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X) {g : Nat} (hg : g < L.threads)
    {k : Nat} {e : Event} (he : (X.tr g)[k]? = some e) (hk : k + 1 < (X.tr g).length)
    {p : Prologue.D} (hp : V5.Frame.stateAt (code L) X g k = some (some (.inl p))) (ha : p.site =
      .alloc) :
    ∃ p', next L g p e = some (some (.inl p')) := by
  have htr := V5.Frame.trace (fun _ => sound hpre) hX hg
  obtain ⟨τ, u, hτ, hf⟩ := trace_fired_some htr he hk
  have hτ' : V5.Frame.stateAt (code L) X g k = some τ := hτ
  have hτe : τ = some (.inl p) := Option.some.inj (hτ'.symm.trans hp)
  subst hτe
  obtain ⟨t, ins, hat, -, hc, hfire⟩ := SiteMachine.fired_site (sound hpre hg) hf (.inl rfl)
  rw [(Prologue.event_alloc hpre ha hat hc hfire).1]
  obtain ⟨s, w⟩ := p
  simp only at ha
  subst ha
  by_cases hl : laneOf L g = 0
  · exact ⟨{ site := .allocWrite, w := w }, by simp [Prologue.next, hl]⟩
  · exact ⟨{ site := .warpBar, w := w }, by simp [Prologue.next, hl]⟩

/-- The thread stays in the prologue from its shuffle up to its cluster arrive: every state
before that index is a prologue state. -/
theorem prologue_state {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}
    (hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X) {g : Nat} (hg : g < L.threads) :
    ∀ k, 1 ≤ k → k ≤ clusterIndex L g → k < (X.tr g).length →
      ∃ p, V5.Frame.stateAt (code L) X g k = some (some (.inl p)) := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base =>
    intro _ hlen
    exact ⟨_, stateAt_one hpre hX hg (by omega)⟩
  | succ k hk ih =>
    intro hle hlen
    obtain ⟨p, hp⟩ := ih (by omega) (by omega)
    obtain ⟨e, he⟩ : ∃ e, (X.tr g)[k]? = some e :=
      ⟨_, List.getElem?_eq_getElem (by omega)⟩
    obtain ⟨hidx, hwp, -⟩ := (onPath_all hpre hX hg k (by omega)).1 p hp
    have hw : p.w = warpOf L g := hwp (by omega)
    have hlt : index L g p < clusterIndex L g := by omega
    have hsites := site_ne_of_lt hw hlt
    have hpos : 1 ≤ index L g p := by omega
    have h1 : p.site ≠ .shfl := site_ne_shfl hpos
    obtain ⟨p', hn⟩ : ∃ p', next L g p e = some (some (.inl p')) := by
      by_cases ha : p.site = .alloc
      · exact next_alloc_inl hpre hX hg he hlen hp ha
      · exact next_inl_site L g p e h1 ha hsites.1 hsites.2.1 hsites.2.2.1 hsites.2.2.2
    exact ⟨p', by rw [stateAt_succ_inl he hp]; exact hn⟩

/-- A prologue state whose instruction is neither a cluster operation nor `ret` fires an event
that is neither a cluster operation nor an exit. -/
theorem fired_neither {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}
    (hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X) {g : Nat}
    {k : Nat} {e : Event} (he : (X.tr g)[k]? = some e) {p : D}
    (hs : V5.Frame.stateAt (code L) X g k = some (some (.inl p))) {ins : Instr}
    (hc : kernel.code[p.site.pc]? = some ins) (hcl : PTX.V5.Cert.Scan.clusterOp ins.op = false)
    (hr : ins.op ≠ .ret) : (∀ op : ClusterOp, e.kind ≠ .cluster op) ∧ e.kind ≠ .exit := by
  obtain ⟨t, ins', o, -, -, hc', hf⟩ :=
    V5.Frame.fired_site (fun _ => sound hpre) hX he hs (.inl rfl)
  obtain rfl := Option.some.inj (hc'.symm.trans hc)
  refine ⟨fun cop hk => ?_, fun hk => (fires_exit_op hf hk).elim hr (not_exit hc)⟩
  rw [fires_cluster_op hf hk] at hcl
  cases hcl

/-- A cluster instruction fires the event of its cluster operation at its position. -/
theorem fires_cluster_event {L : Launch} {g : Nat} {t : TState} {cop : ClusterOp} {pc : Nat}
    {e : Event} {o : Option TState} (hf : Fires pc (eventTmpl Prod L g t (.cluster cop)) e o) :
    e = ⟨pc, .cluster cop⟩ := by
  simp only [eventTmpl, Fires] at hf
  exact hf.1

/-- **The cluster barrier before the arrive.** Every event of a thread before its cluster
arrive is neither a cluster operation nor an exit. -/
theorem cluster_before {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}
    (hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X) :
    ∀ g < L.threads, ∀ j < clusterIndex L g, ∀ ev, X.get (g, j) = some ev →
      (∀ op : ClusterOp, ev.kind ≠ .cluster op) ∧ ev.kind ≠ .exit := by
  intro g hg j hj ev hev
  have hlen : j < (X.tr g).length := len_of_get hev
  rcases Nat.eq_zero_or_pos j with rfl | hj1
  · have h0 := first_event hpre hX hg hev
    subst h0
    exact ⟨fun op => by simp, by simp⟩
  · obtain ⟨p, hp⟩ := prologue_state hpre hX hg j hj1 hj.le hlen
    obtain ⟨hidx, hwp, hcp⟩ := (onPath_all hpre hX hg j hlen.le).1 p hp
    have hw : p.w = warpOf L g := hwp hj1
    have hsites := site_ne_of_lt hw (by omega)
    obtain ⟨s, w⟩ := p
    obtain ⟨-, hB, -⟩ := hcp
    cases s with
    | shfl => simp [index] at hidx; omega
    | elect =>
      exact fired_neither hpre hX hev hp Cert.Shard0.code_elect_0 rfl (by intro h; cases h)
    | init i =>
      have hf0 : g % L.block = 0 := (first_iff L g).1 (hB i rfl)
      simp only [index] at hidx
      subst hidx
      rw [init_event hpre hX hg hf0 i hev]
      exact ⟨fun op => by simp, by simp⟩
    | alloc =>
      exact fired_neither hpre hX hev hp Cert.Shard0.code_tc_0 rfl (by intro h; cases h)
    | allocWrite =>
      exact fired_neither hpre hX hev hp Cert.Shard0.code_tc_0 rfl (by intro h; cases h)
    | warpBar =>
      exact fired_neither hpre hX hev hp Cert.Shard0.code_bar_0 rfl (by intro h; cases h)
    | fence =>
      exact fired_neither hpre hX hev hp Cert.Shard0.code_fence_0 rfl (by intro h; cases h)
    | fenceInit =>
      exact fired_neither hpre hX hev hp Cert.Shard0.code_fence_1 rfl (by intro h; cases h)
    | arrive => exact (hsites.1 rfl).elim
    | wait => exact (hsites.2.1 rfl).elim
    | setMaxReg => exact (hsites.2.2.1 rfl).elim
    | roleElect => exact (hsites.2.2.2 rfl).elim

/-- **The cluster arrive.** A thread whose trace reaches its arrive index performs a cluster
arrive there. -/
theorem cluster_arrive {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}
    (hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X) :
    ∀ g < L.threads, clusterIndex L g < (X.tr g).length →
      ∃ pc, X.get (g, clusterIndex L g) = some ⟨pc, .cluster (.arrive true true)⟩ := by
  intro g hg hlen
  obtain ⟨p, hp⟩ := prologue_state hpre hX hg (clusterIndex L g) (clusterIndex_pos L g)
    le_rfl hlen
  obtain ⟨hidx, hwp, hcp⟩ := (onPath_all hpre hX hg _ hlen.le).1 p hp
  have hw : p.w = warpOf L g := hwp (clusterIndex_pos L g)
  have hsite := site_of_clusterIndex hcp hw hidx.symm
  obtain ⟨e, he⟩ : ∃ e, (X.tr g)[clusterIndex L g]? = some e :=
    ⟨_, List.getElem?_eq_getElem hlen⟩
  obtain ⟨s, w⟩ := p
  simp only at hsite
  subst hsite
  obtain ⟨t, ins, o, -, -, hc, hf⟩ := V5.Frame.fired_site (fun _ => sound hpre) hX he hp (.inl rfl)
  have hpc := (Prologue.event_arrive (d := ⟨.arrive, w⟩) rfl hc hf).1
  exact ⟨Ref.refPcs.proPc .arrive, by show (X.tr g)[clusterIndex L g]? = _; rw [he, hpc]⟩

/-- **The cluster wait.** A thread whose trace reaches the index after its arrive performs a
cluster wait there. -/
theorem cluster_wait {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}
    (hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X) :
    ∀ g < L.threads, clusterIndex L g + 1 < (X.tr g).length →
      ∃ pc, X.get (g, clusterIndex L g + 1) = some ⟨pc, .cluster (.wait true)⟩ := by
  intro g hg hlen
  have hA : clusterIndex L g < (X.tr g).length := by omega
  obtain ⟨p, hp⟩ := prologue_state hpre hX hg (clusterIndex L g) (clusterIndex_pos L g)
    le_rfl hA
  obtain ⟨hidx, hwp, hcp⟩ := (onPath_all hpre hX hg _ hA.le).1 p hp
  have hw : p.w = warpOf L g := hwp (clusterIndex_pos L g)
  have hsite := site_of_clusterIndex hcp hw hidx.symm
  obtain ⟨e, he⟩ : ∃ e, (X.tr g)[clusterIndex L g]? = some e :=
    ⟨_, List.getElem?_eq_getElem hA⟩
  obtain ⟨s, w⟩ := p
  simp only at hsite
  subst hsite
  have hs' : V5.Frame.stateAt (code L) X g (clusterIndex L g + 1) = some (some (.inl ⟨.wait, w⟩)) :=
    (stateAt_succ_inl he hp).trans rfl
  obtain ⟨e', he'⟩ : ∃ e, (X.tr g)[clusterIndex L g + 1]? = some e :=
    ⟨_, List.getElem?_eq_getElem hlen⟩
  obtain ⟨t, ins, o, -, -, hc, hf⟩ :=
    V5.Frame.fired_site (fun _ => sound hpre) hX he' hs' (.inl rfl)
  have hpc := (Prologue.event_wait (d := ⟨.wait, w⟩) rfl hc hf).1
  exact ⟨Ref.refPcs.proPc .wait, by show (X.tr g)[clusterIndex L g + 1]? = _; rw [he', hpc]⟩

/-- **The post-cluster bound.** A role state is reached only after the cluster arrive and its
wait: its index is past the wait. -/
theorem post_cluster {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}
    (hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X) {g k : Nat}
    (hk : k ≤ (X.tr g).length) {r : Role} (h : V5.Frame.stateAt (code L) X g k =
      some (some (.inr r))) :
    clusterIndex L g + 1 < k := by
  by_cases hg : g < L.threads
  · have hlt := cluster_before_role hpre hX hg hk h
    exact hlt
  · have hnil : X.tr g = [] := hX.outside g (by omega)
    rw [hnil, List.length_nil] at hk
    have hk0 : k = 0 := by omega
    subst hk0
    rw [stateAt_zero] at h
    simp at h
end Prologue
end
end PTX.Kernels.Fp16Gemm8192.Proof

/-! ## RoleWarp -/
namespace PTX.Kernels.Fp16Gemm8192.Proof
open PTX PTX.Proof PTX.V5 PTX.V5.Core PTX.V5.Domain
noncomputable section
set_option maxRecDepth 100000
/-- The prologue enters a role by its own warp index. -/
theorem Prologue.next_role {L : Launch} {g : Nat} {p : Prologue.D} {e : Event} {r : Prologue.Role}
    (hn : Prologue.next L g p e = some (some (.inr r))) : roleWarp p.w r := by
  obtain ⟨s, w⟩ := p
  unfold Prologue.next at hn
  repeat' (first | split_ifs at hn | split at hn)
  all_goals (try simp only [Option.some.injEq, reduceCtorEq, Sum.inr.injEq] at hn)
  all_goals (try subst hn)
  all_goals simp_all [roleWarp, Prologue.mmaStart]
  all_goals omega

/-- An MMA step keeps the thread's warp. -/
theorem Mma.next_w {L : Launch} {g : Nat} {m m' : Mma.D} {e : Event}
    (hn : Mma.next L g m e = some (some m')) : m'.w = m.w := by
  unfold Mma.next at hn
  repeat' (first | split_ifs at hn | split at hn)
  all_goals (try simp only [Option.some.injEq, reduceCtorEq] at hn)
  all_goals (try (simp only [Option.map_eq_some_iff, Option.some.injEq] at hn; obtain ⟨_, -, rfl⟩ :=
    hn))
  all_goals (try subst hn)
  all_goals (try rfl)
  all_goals (unfold Mma.endOfTrip; split_ifs <;> rfl)

/-- A role's successor has the same role. -/
theorem role_next {L : Launch} {g : Nat} {r r' : Prologue.Role} {e : Event}
    (hn : (code L g).toMachine.next (some (.inr r)) e = some (some (.inr r'))) (w : Nat) :
    roleWarp w r → roleWarp w r' := by
  cases r with
  | loader l =>
    change (Loader.next L g l e).map (Option.map (fun l' =>
      (Sum.inr (Prologue.Role.loader l') : ThreadD))) =
      some (some (.inr r')) at hn
    cases h : Loader.next L g l e with
    | none => rw [h] at hn; cases hn
    | some o => rw [h] at hn; cases o <;> simp at hn; subst hn; exact id
  | mma m =>
    change (Mma.next L g m e).map (Option.map (fun m' =>
      (Sum.inr (Prologue.Role.mma m') : ThreadD))) =
      some (some (.inr r')) at hn
    cases h : Mma.next L g m e with
    | none => rw [h] at hn; cases hn
    | some o =>
      rw [h] at hn
      cases o <;> simp at hn
      subst hn
      rename_i m'
      simp only [roleWarp, Mma.next_w h]
      exact id
  | sched s =>
    change (Scheduler.next L g s e).map (Option.map (fun s' =>
      (Sum.inr (Prologue.Role.sched s') : ThreadD))) =
      some (some (.inr r')) at hn
    cases h : Scheduler.next L g s e with
    | none => rw [h] at hn; cases hn
    | some o => rw [h] at hn; cases o <;> simp at hn; subst hn; exact id
  | cons c =>
    change (Consumer.next L g c e).map (Option.map (fun c' =>
      (Sum.inr (Prologue.Role.cons c') : ThreadD))) =
      some (some (.inr r')) at hn
    cases h : Consumer.next L g c e with
    | none => rw [h] at hn; cases hn
    | some o => rw [h] at hn; cases o <;> simp at hn; subst hn; exact id

/-- In an execution, a thread in a role state runs on that role's warp. -/
theorem role_warp {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}
    (hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X) {g : Nat} (hg : g < L.threads) :
    ∀ k, k ≤ (X.tr g).length → ∀ r, V5.Frame.stateAt (code L) X g k = some (some (.inr r)) →
      roleWarp (Prologue.warpOf L g) r := by
  intro k
  induction k with
  | zero =>
    intro _ r h
    have h0 : V5.Frame.stateAt (code L) X g 0 = some (some (.inl ⟨.shfl, 0⟩)) := rfl
    rw [h0] at h
    cases h
  | succ k ih =>
    intro hk r h
    obtain ⟨e, he⟩ : ∃ e, (X.tr g)[k]? = some e := ⟨_, List.getElem?_eq_getElem (by omega)⟩
    rw [V5.Frame.stateAt_succ he] at h
    cases hs : V5.Frame.stateAt (code L) X g k with
    | none => rw [hs] at h; cases h
    | some σ =>
      rw [hs] at h
      simp only [Option.bind_some] at h
      cases σ with
      | none => cases h
      | some τ =>
        cases τ with
        | inl p =>
          have hn : Prologue.next L g p e = some (some (.inr r)) := h
          have hr := Prologue.next_role hn
          rcases Nat.eq_zero_or_pos k with rfl | hpos
          · have h0 : V5.Frame.stateAt (code L) X g 0 = some (some (.inl ⟨.shfl, 0⟩)) := rfl
            rw [h0] at hs
            cases hs
            simp only [Prologue.next] at hn
            split at hn <;> (try split_ifs at hn) <;> simp_all
          · rw [(stateAt_prologue hpre hX hg (by omega) hs).2 hpos] at hr
            exact hr
        | inr r0 => exact role_next h _ (ih (by omega) r0 hs)
end
end PTX.Kernels.Fp16Gemm8192.Proof

/-! ## Tracked -/
namespace PTX.Kernels.Fp16Gemm8192.Proof
open PTX PTX.Proof PTX.V5 PTX.V5.Core PTX.V5.Domain
noncomputable section
theorem Loader.next_ne (L : Launch) (g : Nat) (d : Loader.D) (e : Event) :
    Loader.next L g d e ≠ some none := by
  intro h
  unfold Loader.next at h
  repeat' split at h
  all_goals simp_all

theorem Mma.next_ne (L : Launch) (g : Nat) (d : Mma.D) (e : Event) :
    Mma.next L g d e ≠ some none := by
  intro h
  unfold Mma.next at h
  repeat' split at h
  all_goals simp_all

theorem Scheduler.next_ne (L : Launch) (g : Nat) (d : Scheduler.D) (e : Event) :
    Scheduler.next L g d e ≠ some none := by
  intro h
  unfold Scheduler.next at h
  repeat' split at h
  all_goals simp_all

theorem Consumer.next_ne (L : Launch) (g : Nat) (d : Consumer.D) (e : Event) :
    Consumer.next L g d e ≠ some none := by
  intro h
  unfold Consumer.next at h
  repeat' split at h
  all_goals simp_all

/-- A prologue state on the thread's path continues or ends: its warp index is the thread's
after the shuffle, and the shuffle returns that index. -/
theorem Prologue.next_ne {L : Launch} {g : Nat} {p : Prologue.D} {e : Event}
    (hlt : Prologue.warpOf L g < 12) (hw : p.site ≠ .shfl → p.w = Prologue.warpOf L g)
    (hc : Prologue.Canon L g p)
    (hshfl : p.site = .shfl → ∃ pc, e =
      ⟨pc, .shfl .idx (PTX.V5.Core.b32 (Prologue.warpOf L g)) 0 31
        (PTX.V5.Core.b32 (Prologue.warpOf L g)) true⟩) :
    Prologue.next L g p e ≠ some none := by
  obtain ⟨s, w⟩ := p
  obtain ⟨-, -, -, hD, hE⟩ := hc
  simp only at hw hD hE hshfl
  intro h
  cases s with
  | shfl =>
    obtain ⟨pc, rfl⟩ := hshfl rfl
    have hm : (BitVec.ofNat 64 (Prologue.warpOf L g)).toNat = Prologue.warpOf L g := by
      rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
    simp [Prologue.next, PTX.V5.Core.b32, hm, hlt] at h
  | wait =>
    have hw' := hw (by simp)
    subst hw'
    simp only [Prologue.next] at h
    split_ifs at h with h1 h2
    · simp at h
    · simp at h
    · apply h2
      exact ⟨by omega, trivial⟩
  | setMaxReg =>
    have hd := hD rfl
    simp only [Prologue.next] at h
    split_ifs at h with h1 h2 h3
    all_goals first | (simp at h; done) | omega
  | roleElect =>
    have he := hE rfl
    subst he
    simp only [Prologue.next] at h
    split at h <;> simp at h
  | _ =>
    simp only [Prologue.next] at h
    repeat' split at h
    all_goals simp at h

/-- A role's successor, mapped into the thread's states, is not `some none` when the role's own
successor is not. -/
theorem map_next_ne {α β : Type} (o : Option (Option α)) (F : α → β) (h : o ≠ some none) :
    o.map (Option.map F) ≠ some none := by
  rcases o with _ | _ | a
  · simp
  · exact absurd rfl h
  · simp

/-- The machine of a thread's code never gives up from a state the thread reaches. -/
theorem code_next_ne {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}
    (hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X) {g k : Nat} (hg : g < L.threads)
    (hk : k < (X.tr g).length) {e : Event} (he : (X.tr g)[k]? = some e) {d : ThreadD}
    (hs : V5.Frame.stateAt (code L) X g k = some (some d)) : (code L g).next d e ≠ some none := by
  cases d with
  | inr r =>
    cases r with
    | loader l => exact map_next_ne _ _ (Loader.next_ne L g l e)
    | mma m => exact map_next_ne _ _ (Mma.next_ne L g m e)
    | sched s => exact map_next_ne _ _ (Scheduler.next_ne L g s e)
    | cons c => exact map_next_ne _ _ (Consumer.next_ne L g c e)
  | inl p =>
    obtain ⟨hidx, hw, hcanon⟩ := (onPath_all hpre hX hg k hk.le).1 p hs
    refine Prologue.next_ne (Prologue.warpOf_lt hpre g) (fun hsh => hw ?_) hcanon (fun hsh => ?_)
    · rw [hidx]
      obtain ⟨s, w⟩ := p
      have := Prologue.fenceIdx_pos L g w
      cases s <;> simp only [Prologue.index] at hsh ⊢ <;> (try split_ifs) <;>
        first | omega | simp at hsh
    · have hk0 : k = 0 := by rw [hidx]; simp [Prologue.index, hsh]
      subst hk0
      exact ⟨_, first_event hpre hX hg he⟩

/-- **Every thread is followed by its machine** at each of its events. -/
theorem tracked {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}
    (hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X) : V5.Frame.Tracked (code L) X :=
  V5.Frame.tracked_of fun _ _ _ _ hg he hs =>
    code_next_ne hpre hX hg (List.getElem?_eq_some_iff.mp he).1 he hs
end
end PTX.Kernels.Fp16Gemm8192.Proof

/-! ## MmaUnelected -/
namespace PTX.Kernels.Fp16Gemm8192.Proof
open PTX PTX.Proof PTX.V5 PTX.V5.Core PTX.V5.Domain
noncomputable section
variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}
/-- A full-mask election fires an election event: its mask reads as the full mask, which holds
every lane below 32, so the election's template does not fault. -/
theorem fires_elect_full {A : List Assumption} {g : Nat} {t : TState}
    {dst : Option Nat} {p : Nat} {mask : Opnd} {pc : Nat} {e : Event} {o : Option TState}
    {bits : BitVec 64} (hm : readBits L g t 32 mask = .ok bits) (hb : bits.toNat = 4294967295)
    (hf : Fires pc (eventTmpl A L g t (.warp ⟨.elect, none, [dst, some p], [], some mask⟩)) e o) :
    ∃ inst leader, e = ⟨pc, .elect 4294967295 inst leader⟩ := by
  have hlane : laneOf L g < 32 := by
    unfold laneOf
    exact Nat.mod_lt _ (by norm_num)
  have hmem : electMember bits.toNat (laneOf L g) := by
    unfold electMember
    refine ⟨hlane, ?_⟩
    have h32 : (4294967295 : Nat) = 2 ^ 32 - 1 := by norm_num
    rw [hb, h32, Nat.testBit_two_pow_sub_one]
    exact decide_eq_true hlane
  simp only [eventTmpl, warpTmpl_elect, electTmpl, hm] at hf
  rw [ite_eq_left hmem] at hf
  obtain ⟨inst, leader, rfl, -⟩ := hf
  exact ⟨inst, leader, by rw [hb]⟩

/-- The shuffle returns the warp index, which is neither zero nor the first warp's, so the
thread's first event leaves it at its fence. -/
theorem mmaPath1 (hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X) {g : Nat}
    (hg : g < L.threads) (hw0 : Prologue.warpOf L g ≠ 0)
    (h0 : 0 < (X.tr g).length) :
    V5.Frame.stateAt (code L) X g 1 = some (some (.inl ⟨.fence, Prologue.warpOf L g⟩)) := by
  rw [stateAt_one hpre hX hg h0, ite_eq_right hw0]
  simp [Prologue.afterElect, Prologue.afterInits, Prologue.first_false_of_warp hw0, hw0]

/-- The fence is followed by the fence after the initialization. -/
theorem mmaPath2 (hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X) {g : Nat}
    (hg : g < L.threads) (hw0 : Prologue.warpOf L g ≠ 0)
    (h1 : 1 < (X.tr g).length) :
    V5.Frame.stateAt (code L) X g 2 = some (some (.inl ⟨.fenceInit, Prologue.warpOf L g⟩)) := by
  obtain ⟨e, he⟩ : ∃ e, (X.tr g)[1]? = some e := ⟨_, List.getElem?_eq_getElem h1⟩
  show V5.Frame.stateAt (code L) X g (1 + 1) = _
  rw [stateAt_succ_inl he (mmaPath1 hpre hX hg hw0 (by omega))]
  simp [Prologue.next]

/-- The fence after the initialization is followed by the cluster arrive. -/
theorem mmaPath3 (hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X) {g : Nat}
    (hg : g < L.threads) (hw0 : Prologue.warpOf L g ≠ 0)
    (h2 : 2 < (X.tr g).length) :
    V5.Frame.stateAt (code L) X g 3 = some (some (.inl ⟨.arrive, Prologue.warpOf L g⟩)) := by
  obtain ⟨e, he⟩ : ∃ e, (X.tr g)[2]? = some e := ⟨_, List.getElem?_eq_getElem h2⟩
  show V5.Frame.stateAt (code L) X g (2 + 1) = _
  rw [stateAt_succ_inl he (mmaPath2 hpre hX hg hw0 (by omega))]
  simp [Prologue.next]

/-- The cluster arrive is followed by the cluster wait. -/
theorem mmaPath4 (hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X) {g : Nat}
    (hg : g < L.threads) (hw0 : Prologue.warpOf L g ≠ 0)
    (h3 : 3 < (X.tr g).length) :
    V5.Frame.stateAt (code L) X g 4 = some (some (.inl ⟨.wait, Prologue.warpOf L g⟩)) := by
  obtain ⟨e, he⟩ : ∃ e, (X.tr g)[3]? = some e := ⟨_, List.getElem?_eq_getElem h3⟩
  show V5.Frame.stateAt (code L) X g (3 + 1) = _
  rw [stateAt_succ_inl he (mmaPath3 hpre hX hg hw0 (by omega))]
  simp [Prologue.next]

/-- The cluster wait of warps 8 and 9 (`w / 4 = 2`) is followed by the register count. -/
theorem mmaPath5 (hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X) {g : Nat}
    (hg : g < L.threads) (hw0 : Prologue.warpOf L g ≠ 0) (hq : Prologue.warpOf L g / 4 = 2)
    (h4 : 4 < (X.tr g).length) :
    V5.Frame.stateAt (code L) X g 5 = some (some (.inl ⟨.setMaxReg, Prologue.warpOf L g⟩)) := by
  obtain ⟨e, he⟩ : ∃ e, (X.tr g)[4]? = some e := ⟨_, List.getElem?_eq_getElem h4⟩
  show V5.Frame.stateAt (code L) X g (4 + 1) = _
  rw [stateAt_succ_inl he (mmaPath4 hpre hX hg hw0 (by omega))]
  simp [Prologue.next, hq]

/-- The register count of warps 8 and 9 is followed by their MMA state. -/
theorem mmaPath6 (hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X) {g : Nat}
    (hg : g < L.threads) (hw : Prologue.warpOf L g = 8 ∨ Prologue.warpOf L g = 9)
    (h5 : 5 < (X.tr g).length) :
    V5.Frame.stateAt (code L) X g 6 =
      some (some (.inr (.mma (Prologue.mmaStart L g (Prologue.warpOf L g))))) := by
  obtain ⟨e, he⟩ : ∃ e, (X.tr g)[5]? = some e := ⟨_, List.getElem?_eq_getElem h5⟩
  show V5.Frame.stateAt (code L) X g (5 + 1) = _
  rw [stateAt_succ_inl he (mmaPath5 hpre hX hg (by omega) (by omega) (by omega))]
  have h11 : Prologue.warpOf L g ≠ 11 := by omega
  have h10 : Prologue.warpOf L g ≠ 10 := by omega
  simp [Prologue.next, h11, h10, hw]

/-- **An MMA thread without an election is before its election.** A thread of warp 8 or 9 on a
leader CTA with no election event has at most six events, and its final state is a prologue
state (no exit, time at most 56) or its MMA election state (no exit, time 58). -/
theorem mma_unelected_thm (hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X) :
    ∀ {g : Nat}, g < L.threads → g / L.block % 2 = 0 →
    (g % L.block / 32 = 8 ∨ g % L.block / 32 = 9) →
    (∀ j pc mask inst leader, ¬ X.Elect (g, j) pc mask inst leader) →
    ∃ d, V5.Frame.stateAt (code L) X g (X.tr g).length = some (some d) ∧ d.exitOff = none ∧
      d.vtime L g (X.tr g) ≤ 58 := by
  intro g hg hlead hw hnoel
  have hw89 : Prologue.warpOf L g = 8 ∨ Prologue.warpOf L g = 9 := hw
  have hleader : Loader.leader L g = true := by simp [Loader.leader, hlead]
  -- A seventh event would be the election, which the full mask makes an election event.
  have hn6 : (X.tr g).length ≤ 6 := by
    by_contra hlt
    obtain ⟨e6, he6⟩ : ∃ e, (X.tr g)[6]? = some e := ⟨_, List.getElem?_eq_getElem (by omega)⟩
    have hs6 := mmaPath6 hpre hX hg hw89 (by omega)
    obtain ⟨m0, hm0s, hm0⟩ : ∃ m0 : Mma.D, m0.site = .elect ∧
        V5.Frame.stateAt (code L) X g 6 = some (some (.inr (.mma m0))) :=
      ⟨Prologue.mmaStart L g (Prologue.warpOf L g), by simp [Prologue.mmaStart, hleader], hs6⟩
    obtain ⟨t, ins, _, hat, -, hc, hfire⟩ :=
      V5.Frame.fired_site (fun _ => sound hpre) hX he6 hm0 (.inl rfl)
    obtain ⟨inst, leader, rfl⟩ := Mma.elect_event hm0s hat hc hfire
    exact hnoel 6 _ (2 ^ 32 - 1) inst leader he6
  rcases (show (X.tr g).length = 0 ∨ (X.tr g).length = 1 ∨ (X.tr g).length = 2 ∨
      (X.tr g).length = 3 ∨ (X.tr g).length = 4 ∨ (X.tr g).length = 5 ∨
      (X.tr g).length = 6 by omega) with h | h | h | h | h | h | h
  · refine ⟨.inl ⟨.shfl, 0⟩, ?_, rfl, ?_⟩
    · rw [h]
      exact stateAt_zero L X g
    · simp [ThreadD.vtime, Prologue.Site.vtime]
  · refine ⟨.inl ⟨.fence, Prologue.warpOf L g⟩, ?_, rfl, ?_⟩
    · rw [h]
      exact mmaPath1 hpre hX hg (by omega) (by omega)
    · simp [ThreadD.vtime, Prologue.Site.vtime]
  · refine ⟨.inl ⟨.fenceInit, Prologue.warpOf L g⟩, ?_, rfl, ?_⟩
    · rw [h]
      exact mmaPath2 hpre hX hg (by omega) (by omega)
    · simp [ThreadD.vtime, Prologue.Site.vtime]
  · refine ⟨.inl ⟨.arrive, Prologue.warpOf L g⟩, ?_, rfl, ?_⟩
    · rw [h]
      exact mmaPath3 hpre hX hg (by omega) (by omega)
    · simp [ThreadD.vtime, Prologue.Site.vtime]
  · refine ⟨.inl ⟨.wait, Prologue.warpOf L g⟩, ?_, rfl, ?_⟩
    · rw [h]
      exact mmaPath4 hpre hX hg (by omega) (by omega)
    · simp [ThreadD.vtime, Prologue.Site.vtime]
  · refine ⟨.inl ⟨.setMaxReg, Prologue.warpOf L g⟩, ?_, rfl, ?_⟩
    · rw [h]
      exact mmaPath5 hpre hX hg (by omega) (by omega) (by omega)
    · simp [ThreadD.vtime, Prologue.Site.vtime]
  · refine ⟨.inr (.mma (Prologue.mmaStart L g (Prologue.warpOf L g))), ?_, ?_, ?_⟩
    · rw [h]
      exact mmaPath6 hpre hX hg hw89 (by omega)
    · simp [ThreadD.exitOff, Mma.exitOff, Prologue.mmaStart, hleader]
    · simp [ThreadD.vtime, Mma.vtime, Prologue.mmaStart, hleader]
end
end PTX.Kernels.Fp16Gemm8192.Proof

/-! ## LoaderUnelected -/
namespace PTX.Kernels.Fp16Gemm8192.Proof
open PTX PTX.Proof PTX.V5 PTX.V5.Core PTX.V5.Domain
noncomputable section
variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}
/-- The register count of warp 11 is followed by its role election. -/
theorem loaderPath6 (hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X) {g : Nat}
    (hg : g < L.threads) (hw : Prologue.warpOf L g = 11) (h5 : 5 < (X.tr g).length) :
    V5.Frame.stateAt (code L) X g 6 = some (some (.inl ⟨.roleElect, Prologue.warpOf L g⟩)) := by
  obtain ⟨e, he⟩ : ∃ e, (X.tr g)[5]? = some e := ⟨_, List.getElem?_eq_getElem h5⟩
  show V5.Frame.stateAt (code L) X g (5 + 1) = _
  rw [stateAt_succ_inl he (mmaPath5 hpre hX hg (by omega) (by omega) (by omega))]
  simp [Prologue.next, hw]

/-- **A warp-11 thread without an election is before its role election.** Its trace has at most six
events, and its final state is a prologue state with no exit and time at most 56. -/
theorem loader_unelected_thm (hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X) :
    ∀ {g : Nat}, g < L.threads → g % L.block / 32 = 11 →
    (∀ j pc mask inst leader, ¬ X.Elect (g, j) pc mask inst leader) →
    ∃ d, V5.Frame.stateAt (code L) X g (X.tr g).length = some (some d) ∧ (∃ p, d = .inl p) ∧
      d.exitOff = none ∧
      d.vtime L g (X.tr g) ≤ 56 := by
  intro g hg hw hnoel
  have hw11 : Prologue.warpOf L g = 11 := hw
  -- A seventh event would fire the role election's template, which the full mask makes an election.
  have hn6 : (X.tr g).length ≤ 6 := by
    by_contra hlt
    obtain ⟨e6, he6⟩ : ∃ e, (X.tr g)[6]? = some e := ⟨_, List.getElem?_eq_getElem (by omega)⟩
    have hm6 := loaderPath6 hpre hX hg hw11 (by omega)
    obtain ⟨t, ins, _, hat, -, hc, hfire⟩ :=
      V5.Frame.fired_site (fun _ => sound hpre) hX he6 hm6 (.inl rfl)
    obtain rfl := Option.some.inj (hc.symm.trans Cert.Shard0.code_elect_1)
    have hmask : readBits L g t 32 (.reg 649) = .ok (BitVec.ofNat 64 4294967295) := by
      have hr : Prologue.regRoleElectMask = 649 := by decide +kernel
      have hreg : t.regs 649 = some (PTX.V5.Core.b32 4294967295) := by
        rw [← hr]; exact hat.2.2.2.2.2.2.2.2.2.2.2
      exact readBits_b32 hreg (by decide)
    obtain ⟨inst, leader, rfl⟩ := fires_elect_full hmask (by decide) hfire
    exact hnoel 6 _ 4294967295 inst leader he6
  rcases (show (X.tr g).length = 0 ∨ (X.tr g).length = 1 ∨ (X.tr g).length = 2 ∨
      (X.tr g).length = 3 ∨ (X.tr g).length = 4 ∨ (X.tr g).length = 5 ∨
      (X.tr g).length = 6 by omega) with h | h | h | h | h | h | h
  · refine ⟨.inl ⟨.shfl, 0⟩, ?_, ⟨_, rfl⟩, rfl, ?_⟩
    · rw [h]
      exact stateAt_zero L X g
    · simp [ThreadD.vtime, Prologue.Site.vtime]
  · refine ⟨.inl ⟨.fence, Prologue.warpOf L g⟩, ?_, ⟨_, rfl⟩, rfl, ?_⟩
    · rw [h]
      exact mmaPath1 hpre hX hg (by omega) (by omega)
    · simp [ThreadD.vtime, Prologue.Site.vtime]
  · refine ⟨.inl ⟨.fenceInit, Prologue.warpOf L g⟩, ?_, ⟨_, rfl⟩, rfl, ?_⟩
    · rw [h]
      exact mmaPath2 hpre hX hg (by omega) (by omega)
    · simp [ThreadD.vtime, Prologue.Site.vtime]
  · refine ⟨.inl ⟨.arrive, Prologue.warpOf L g⟩, ?_, ⟨_, rfl⟩, rfl, ?_⟩
    · rw [h]
      exact mmaPath3 hpre hX hg (by omega) (by omega)
    · simp [ThreadD.vtime, Prologue.Site.vtime]
  · refine ⟨.inl ⟨.wait, Prologue.warpOf L g⟩, ?_, ⟨_, rfl⟩, rfl, ?_⟩
    · rw [h]
      exact mmaPath4 hpre hX hg (by omega) (by omega)
    · simp [ThreadD.vtime, Prologue.Site.vtime]
  · refine ⟨.inl ⟨.setMaxReg, Prologue.warpOf L g⟩, ?_, ⟨_, rfl⟩, rfl, ?_⟩
    · rw [h]
      exact mmaPath5 hpre hX hg (by omega) (by omega) (by omega)
    · simp [ThreadD.vtime, Prologue.Site.vtime]
  · refine ⟨.inl ⟨.roleElect, Prologue.warpOf L g⟩, ?_, ⟨_, rfl⟩, rfl, ?_⟩
    · rw [h]
      exact loaderPath6 hpre hX hg hw11 (by omega)
    · simp [ThreadD.vtime, Prologue.Site.vtime]
end
end PTX.Kernels.Fp16Gemm8192.Proof
