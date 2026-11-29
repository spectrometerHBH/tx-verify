-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.TmaCopy.Spec
public import Lemmas.Kernel.Goals

@[expose] public section

/-! # Pure-PCC v5.2 contracts for `tma_copy`

State-free, PC-free, register-free, AST-free interface between the thread refinement layer (`Ref/`)
and all upper layers (`Protocol/`, `Safety/`, `Progress/`, `Result/`, `Bound`, `Values`,
`MemoryFacts`). -/

namespace PTX.Kernels.TmaCopy.Proof
open PTX

noncomputable section

/-- The mbarrier object, `buf`, and the global footprints. -/
def mbar (S : Nat) : Loc := ⟨.shared, 0, S + 16⟩
def buf (S : Nat) : Loc := ⟨.shared, 0, S⟩
def gA (A : Nat) : Loc := ⟨.global, 0, A⟩
def gB (B : Nat) : Loc := ⟨.global, 0, B⟩

/-- The abstract event sites of a thread. -/
inductive Site where
  | init | fence | arrive | bulk | wait | load
  | store (v : Value)
  | exit

/-- Abstract PC table for the eight event sites, instantiated from `Cert.lean` in `Ref/`. -/
structure SitePcs where
  init : Nat
  fence : Nat
  arrive : Nat
  bulk : Nat
  wait : Nat
  load : Nat
  store : Nat
  exit : Nat

def SitePcs.pc (P : SitePcs) : Site → Nat
  | .init => P.init | .fence => P.fence | .arrive => P.arrive | .bulk => P.bulk
  | .wait => P.wait | .load => P.load | .store _ => P.store | .exit => P.exit

/-! ### The events of the sites -/

def initE (P : SitePcs) (S : Nat) : Event := ⟨P.init, .mbInit (mbar S) 1⟩
def fenceE (P : SitePcs) : Event := ⟨P.fence, .fenceProxy (.async (some (.shared .cta))) none⟩
def arriveE (P : SitePcs) (S : Nat) : Event := ⟨P.arrive, .arrive (mbar S) 16⟩
/-- The bulk copy of the 16 bytes at `A` to `buf`, completing through `mbar`. -/
def copySpec (A S : Nat) : AsyncCopy.Spec :=
  bulkSpec { loc := gA A, size := 16 } { loc := buf S, size := 16 } (.mbarrier (mbar S)) .whole none
def bulkE (P : SitePcs) (A S : Nat) : Event := ⟨P.bulk, .copy (copySpec A S)⟩
def waitE (P : SitePcs) (S : Nat) (ok : Bool) : Event := ⟨P.wait, .wait (mbar S) 0 ok⟩
def rdE (P : SitePcs) (S : Nat) (bs : List (Option Byte)) : Event :=
  ⟨P.load, .rd { loc := buf S, size := 4 } bs⟩
def wrE (P : SitePcs) (B : Nat) (v : Value) : Event :=
  ⟨P.store, .wr { loc := gB B, size := 4 } v.toBytes⟩
def exE (P : SitePcs) : Event := ⟨P.exit, .exit⟩

/-- Thread 0's first four events: the initialization, the fence, the arrival and the copy. -/
def issue (P : SitePcs) (A S : Nat) : List Event :=
  [initE P S, fenceE P, arriveE P S, bulkE P A S]

/-- The event a site performs. -/
def SiteEvent (P : SitePcs) (L : Launch) (A B : Nat) : Site → Event → Prop
  | .init, e => e = initE P L.sharedBase
  | .fence, e => e = fenceE P
  | .arrive, e => e = arriveE P L.sharedBase
  | .bulk, e => e = bulkE P A L.sharedBase
  | .wait, e => ∃ ok, e = waitE P L.sharedBase ok
  | .load, e => ∃ bs, e = rdE P L.sharedBase bs
  | .store v, e =>
      (v.bytes = 4 ∧ e = wrE P B v) ∨ (v.bytes ≠ 4 ∧ ∃ f, e = ⟨P.store, .ub f⟩)
  | .exit, e => e = exE P

/-- The events of thread `g` before it is at a site: the run invariant. -/
def Along (P : SitePcs) (L : Launch) (A B g : Nat) : Site → List Event → Prop
  | .init, pre => g = 0 ∧ pre = []
  | .fence, pre => g = 0 ∧ pre = [initE P L.sharedBase]
  | .arrive, pre => g = 0 ∧ pre = [initE P L.sharedBase, fenceE P]
  | .bulk, pre => g = 0 ∧ pre = [initE P L.sharedBase, fenceE P, arriveE P L.sharedBase]
  | .wait, pre => g = 0 ∧ ∃ n, pre = issue P A L.sharedBase ++
      List.replicate n (waitE P L.sharedBase false)
  | .load, pre => g = 0 ∧ ∃ n, pre = issue P A L.sharedBase ++
      List.replicate n (waitE P L.sharedBase false) ++ [waitE P L.sharedBase true]
  | .store v, pre => g = 0 ∧ ∃ n bs, pre = issue P A L.sharedBase ++
      List.replicate n (waitE P L.sharedBase false) ++
        [waitE P L.sharedBase true, rdE P L.sharedBase bs] ∧
      rebuild 3 bs = .ok v ∧ bs.length = 4
  | .exit, pre => (g ≠ 0 ∧ pre = []) ∨ (g = 0 ∧ ∃ n bs v, pre = issue P A L.sharedBase ++
      List.replicate n (waitE P L.sharedBase false) ++
        [waitE P L.sharedBase true, rdE P L.sharedBase bs, wrE P B v] ∧
      rebuild 3 bs = .ok v ∧ v.bytes = 4)

/-- The template a site's instruction makes. -/
def SiteTmpl (L : Launch) (A B : Nat) : Site → Tmpl → Prop
  | .init, m => ∃ u, m = .mbInit (mbar L.sharedBase) 1 u
  | .fence, m => ∃ u, m = .fenceProxy (.async (some (.shared .cta))) none u
  | .arrive, m => ∃ u, m = .arrive (mbar L.sharedBase) 16 u
  | .bulk, m => ∃ u, m = .copy (copySpec A L.sharedBase) u
  | .wait, m => ∃ k, m = .wait (mbar L.sharedBase) 0 k
  | .load, m => ∃ k, m = .read { loc := buf L.sharedBase, size := 4 } k
  | .store v, m => (v.bytes = 4 ∧ ∃ u, m = .write { loc := gB B, size := 4 } v.toBytes u) ∨
      (v.bytes ≠ 4 ∧ ∃ f, m = .ub f)
  | .exit, m => m = .exit

/-- Per-thread refinement contract for an execution, parameterized by abstract site PCs. -/
structure ThreadFacts (P : SitePcs) (L : Launch) (A B : Nat) (X : Execution) where
  /-- The abstract state of thread `g` before its `k`-th event. -/
  stateAt : Nat → Nat → Option (Option Site)
  /-- The kernel's poll is a canonical spin. -/
  spin : ∃ exit, kernel.CanonicalSpin P.wait exit
  /-- Every launched thread is followed at every index. -/
  tracked : ∀ g k, g < L.threads → stateAt g k ≠ some none
  /-- Every event fires from a followed state or after the machine stopped. -/
  state_cases : ∀ {g k : Nat} {e : Event}, X.get (g, k) = some e →
    (∃ s, stateAt g k = some (some s)) ∨ stateAt g k = none
  /-- An event of a followed thread is its state's event. -/
  event : ∀ {g k : Nat} {e : Event} {s : Site}, g < L.threads → X.get (g, k) = some e →
    stateAt g k = some (some s) → SiteEvent P L A B s e
  /-- Before a followed state, the thread has made the events of `Along`. -/
  along : ∀ {g k : Nat} {s : Site}, g < L.threads → k ≤ (X.tr g).length →
    stateAt g k = some (some s) → Along P L A B g s ((X.tr g).take k)
  /-- An event after the machine stopped is undefined behaviour right after a read whose bytes
  are not one 4-byte value. -/
  dead : ∀ {g k : Nat} {e : Event}, g < L.threads → X.get (g, k) = some e →
    stateAt g k = none → ∃ pc f bs, e = ⟨pc, .ub f⟩ ∧ 0 < k ∧
      X.get (g, k - 1) = some (rdE P L.sharedBase bs) ∧ ∀ v, rebuild 3 bs = .ok v → v.bytes ≠ 4
  /-- A pending thread whose machine stopped reaches undefined behaviour by local steps. -/
  end_dead : ∀ {g : Nat} {t : TState}, g < L.threads →
    Run kernel [] L g {} (X.tr g) (some t) → stateAt g (X.tr g).length = none →
    X.tr g ≠ [] ∧ ∃ t1 f, Relation.ReflTransGen (Tau kernel [] L g) t t1 ∧
      out kernel [] L g t1 = .ev (.ub f)
  /-- A thread whose run has not ended, at the state after its last event, reaches by local
  steps a concrete state whose template is its site's. -/
  fire : ∀ {g : Nat} {s : Site} {t : TState}, g < L.threads →
    stateAt g (X.tr g).length = some (some s) → Run kernel [] L g {} (X.tr g) (some t) →
    ∃ t1 m, Relation.ReflTransGen (Tau kernel [] L g) t t1 ∧ t1.pc = P.pc s ∧
      out kernel [] L g t1 = .ev m ∧ SiteTmpl L A B s m
  /-- Every thread performs at most 10 counted events. -/
  count_le : ∀ g < L.threads, (X.tr g).countP Event.counts ≤ 10

end

end PTX.Kernels.TmaCopy.Proof
