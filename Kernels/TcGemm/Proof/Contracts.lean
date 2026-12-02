-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.TcGemm.Spec
public import Lemmas.Kernel.Goals
public import Lemmas.Hw.Tcgen05.TcCommit
public import Lemmas.Exec.Execution.NoBarArrive
public import Lemmas.V5.SafetyKit

@[expose] public section

/-! # Pure-PCC v5.3 contracts for `tc_gemm`

State-free, PC-free, register-free, AST-free interface between the thread refinement layer (`Ref/`)
and all upper layers (`Protocol/`, `Safety/`, `Progress/`, `Result/`, `Bound`, `Values`,
`MemoryFacts`). -/

namespace PTX.Kernels.TcGemm.Proof
open PTX PTX.Proof PTX.V5.Core

noncomputable section

/-! ### Locations, descriptors, and the MMA -/

def tslot (S : Nat) : Loc := ⟨.shared, 0, S + 4368⟩
def bar0 (S : Nat) : Loc := ⟨.shared, 0, S + 4352⟩
def bar1 (S : Nat) : Loc := ⟨.shared, 0, S + 4360⟩
def sA (S : Nat) : Loc := ⟨.shared, 0, S⟩
def sB (S : Nat) : Loc := ⟨.shared, 0, S + 4096⟩
def gA (A : Nat) : Loc := ⟨.global, 0, A⟩
def gB (B : Nat) : Loc := ⟨.global, 0, B⟩
/-- Row `g` of `D`. -/
def gD (D g : Nat) : Loc := ⟨.global, 0, D + 32 * g⟩

/-- The K-major, unswizzled shared descriptors of `A` and `B`. -/
def descA (S : Nat) : TcShared.Descriptor := ⟨S, 128, 256, 0, false, false, .none⟩
def descB (S : Nat) : TcShared.Descriptor := ⟨S + 4096, 128, 256, 0, false, false, .none⟩
/-- `tcgen05.mma.cta_group::1.kind::i8`, signed, 128 x 8. -/
def mmaDesc : TcMma.Descriptor :=
  ⟨.one, .i8 true true false, 128, 8, false, false, false, false, false⟩
def mmaSpec (S : Nat) : TcMma.OperandSpec :=
  { descriptor := mmaDesc, a := descA S, b := descB S, lowCta := 0, highCta := 0, aTmem := none }
def mmaMask : List Nat := [0, 0, 0, 0]
/-- The unmasked group-1 commit of the single-CTA cluster targets `bar1` only. -/
def commitSpec (S : Nat) : TcCommit.Spec := TcCommit.unicast (bar1 S)

/-- The Tensor Memory address thread `g`'s warp loads from, for an allocation at column `c`. -/
def taddr (g c : Nat) : Nat := c + g / 32 * 2097152

/-- Word `j` of a load. -/
def word (vals : List Value) (j : Nat) : Value := vals.getD j (b32 0)

/-- A 32-bit store of `v` writes: `storeValue` accepts it. -/
def StoreOk (v : Value) : Prop := ∃ v', storeValue 32 v = .ok v'

/-- The bytes a 32-bit store of `v` writes (none when it faults). -/
def stBytes (v : Value) : List Byte :=
  match storeValue 32 v with
  | .ok v' => v'.toBytes
  | .error _ => []

theorem storeOk_of_bytes {v : Value} (h : v.bytes = 4) : StoreOk v :=
  ⟨v, storeValue_of_bytes (by rw [h])⟩

theorem stBytes_of_bytes {v : Value} (h : v.bytes = 4) : stBytes v = v.toBytes := by
  rw [stBytes, storeValue_of_bytes (by rw [h])]

/-- The bits an integer instruction reads from a register holding `v`, before truncation. -/
def wordOf : Value → Option (BitVec 64)
  | .bits _ x => some x
  | .ptr .. => none
  | v => v.bitPattern.map (BitVec.ofNat 64)

/-- The low 16 bits of a 32-bit word (what `and.b32` computes). -/
def mask16 (x : BitVec 64) : BitVec 64 := truncBits 32 x &&& truncBits 32 (BitVec.ofInt 64 65535)

/-- The column a read of the address gives, if its bytes are one word. -/
def rdCol (bs : List (Option Byte)) : Option Nat :=
  match rebuild 3 bs with
  | .ok v => (wordOf v).map fun x => (mask16 x).toNat
  | .error _ => none

/-- The access of store `j` of row `g`: element `j % 4` of the vector store at `16 (j / 4)`. -/
def stAcc (D g j : Nat) : Acc :=
  { loc := ⟨.global, 0, D + 32 * g + 4 * j⟩, size := 4, elem := j % 4 }

/-! ### Abstract sites and PC table -/

/-- The event sites of a thread. -/
inductive Site where
  | alloc | allocSt | init0 | init1 | fence | arrive | bulkA | bulkB
  /-- The first barrier; `z`: the thread holds thread 0's issue registers. -/
  | bar0 (z : Bool)
  /-- The read of the address; `z` as for `bar0`. -/
  | load (z : Bool)
  | wait0 | mma | commit | wait1 | fence1 | ld | waitLd
  /-- Store `j` of the eight words of the row. -/
  | st (j : Nat)
  | fenceB | bar1 | fence2 | dealloc | exit
  deriving DecidableEq

/-- The sub-step of a site inside its instruction: the address store of the allocation, and the
elements of the vector stores. -/
def Site.sub : Site → Nat
  | .allocSt => 1
  | .st j => j % 4
  | _ => 0

/-- An abstract state: the site, the column `c` kept from the address (once read) and the words
`vals` loaded from Tensor Memory (once loaded). -/
structure ThreadD where
  site : Site
  c : Nat
  vals : List Value

/-- Abstract PC table and static kernel properties, instantiated from `Cert.lean` in `Ref/`. -/
structure SitePcs where
  alloc : Nat
  init0 : Nat
  init1 : Nat
  fence : Nat
  arrive : Nat
  bulkA : Nat
  bulkB : Nat
  bar0 : Nat
  load : Nat
  wait0 : Nat
  mma : Nat
  commit : Nat
  wait1 : Nat
  fence1 : Nat
  ld : Nat
  waitLd : Nat
  store0 : Nat
  store1 : Nat
  fenceB : Nat
  bar1 : Nat
  fence2 : Nat
  dealloc : Nat
  exit : Nat
  spin0 : ∃ exit, kernel.CanonicalSpin wait0 exit
  spin1 : ∃ exit, kernel.CanonicalSpin wait1 exit
  noBarArrive : kernel.NoBarArrive
  bar_ne : bar0 ≠ bar1
  bar0_aligned : kernel.alignedAt bar0 = true
  bar1_aligned : kernel.alignedAt bar1 = true

def SitePcs.pc (P : SitePcs) : Site → Nat
  | .alloc | .allocSt => P.alloc
  | .init0 => P.init0 | .init1 => P.init1 | .fence => P.fence
  | .arrive => P.arrive | .bulkA => P.bulkA | .bulkB => P.bulkB
  | .bar0 _ => P.bar0 | .load _ => P.load | .wait0 => P.wait0
  | .mma => P.mma | .commit => P.commit | .wait1 => P.wait1
  | .fence1 => P.fence1 | .ld => P.ld | .waitLd => P.waitLd
  | .st j => if j < 4 then P.store0 else P.store1
  | .fenceB => P.fenceB | .bar1 => P.bar1 | .fence2 => P.fence2
  | .dealloc => P.dealloc | .exit => P.exit

/-! ### Pure abstract transition machine (state-free, PC-free) -/

/-- The initial abstract state of thread `g`. -/
def initD (g : Nat) : ThreadD :=
  { site := if g / 32 = 0 then .alloc else .bar0 false, c := 0, vals := [] }

/-- The successor after event `e`. A read whose bytes give no column and a store of a word that is
not four bytes stop the machine; nothing follows the exit. -/
def next (g : Nat) (d : ThreadD) (e : Event) : Option (Option ThreadD) :=
  match d.site with
  | .alloc => some (some { d with site := if g = 0 then .allocSt else .bar0 false })
  | .allocSt => some (some { d with site := .init0 })
  | .init0 => some (some { d with site := .init1 })
  | .init1 => some (some { d with site := .fence })
  | .fence => some (some { d with site := .arrive })
  | .arrive => some (some { d with site := .bulkA })
  | .bulkA => some (some { d with site := .bulkB })
  | .bulkB => some (some { d with site := .bar0 true })
  | .bar0 z => some (some { d with site := .load z })
  | .load z => match e.kind with
    | .rd _ bs => (rdCol bs).map fun c => some { d with site := if z then .wait0 else .wait1, c }
    | _ => none
  | .wait0 => match e.kind with
    | .wait _ _ ok _ _ => some (some { d with site := if ok then .mma else .wait0 })
    | _ => none
  | .mma => some (some { d with site := .commit })
  | .commit => some (some { d with site := .wait1 })
  | .wait1 => match e.kind with
    | .wait _ _ ok _ _ => some (some { d with site := if ok then .fence1 else .wait1 })
    | _ => none
  | .fence1 => some (some { d with site := .ld })
  | .ld => match e.kind with
    | .tc (.ld _ vals _) => some (some { d with site := .waitLd, vals })
    | _ => none
  | .waitLd => some (some { d with site := .st 0 })
  | .st j => match e.kind with
    | .wr .. => some (some { d with site := if j < 7 then .st (j + 1) else .fenceB })
    | _ => none
  | .fenceB => some (some { d with site := .bar1 })
  | .bar1 => some (some { d with site := .fence2 })
  | .fence2 => some (some { d with site := if g / 32 = 0 then .dealloc else .exit })
  | .dealloc => some (some { d with site := .exit })
  | .exit => none

/-- Step the optional abstract state along one event. -/
def stepOpt (g : Nat) (σ : Option (Option ThreadD)) (e : Event) : Option (Option ThreadD) :=
  σ.bind fun s => s.bind fun d => next g d e

/-- Pure abstract state of thread `g` before its `k`-th event. -/
def stateAt (X : Execution) (g k : Nat) : Option (Option ThreadD) :=
  ((X.tr g).take k).foldl (stepOpt g) (some (some (initD g)))

theorem stateAt_zero {X : Execution} {g : Nat} : stateAt X g 0 = some (some (initD g)) := rfl

theorem stateAt_succ {X : Execution} {g k : Nat} {e : Event} (he : X.get (g, k) = some e) :
    stateAt X g (k + 1) = stepOpt g (stateAt X g k) e := by
  unfold stateAt
  rw [List.take_add_one, show (X.tr g)[k]? = some e from he, Option.toList_some,
    List.foldl_append, List.foldl_cons, List.foldl_nil]

theorem stateAt_of_le {X : Execution} {g k : Nat} (hk : (X.tr g).length ≤ k) :
    stateAt X g k = stateAt X g (X.tr g).length := by
  unfold stateAt
  rw [List.take_of_length_le hk, List.take_length]

private theorem foldl_stepOpt_none {g : Nat} (es : List Event) :
    es.foldl (stepOpt g) none = none := by
  induction es with
  | nil => rfl
  | cons _ _ ih => exact ih

theorem stateAt_none_mono {X : Execution} {g m n : Nat} (h : stateAt X g m = none) (hmn : m ≤ n) :
    stateAt X g n = none := by
  unfold stateAt at h ⊢
  have : (X.tr g).take n = (X.tr g).take m ++ ((X.tr g).drop m).take (n - m) := by
    rw [← List.take_append_drop m ((X.tr g).take n), List.take_take, Nat.min_eq_left hmn,
      List.drop_take]
  rw [this, List.foldl_append, h, foldl_stepOpt_none]

theorem next_ne_some_none (g : Nat) (d : ThreadD) (e : Event) : next g d e ≠ some none := by
  obtain ⟨s, c, vals⟩ := d
  obtain ⟨pc, k⟩ := e
  cases s with
  | load z =>
    cases k with
    | rd _ bs => simp only [next]; cases rdCol bs <;> simp
    | _ => simp [next]
  | wait0 => simp only [next]; split <;> simp
  | wait1 => simp only [next]; split <;> simp
  | ld => simp only [next]; split <;> simp
  | st j => simp only [next]; split <;> simp
  | _ => simp [next]

theorem stateAt_ne_some_none (X : Execution) (g k : Nat) : stateAt X g k ≠ some none := by
  induction k with
  | zero => simp [stateAt_zero]
  | succ k ih =>
    by_cases hk : k < (X.tr g).length
    · obtain ⟨e, he⟩ : ∃ e, X.get (g, k) = some e := ⟨_, List.getElem?_eq_getElem hk⟩
      rw [stateAt_succ he]
      cases hs : stateAt X g k with
      | none => simp [stepOpt]
      | some σ =>
        cases σ with
        | none => exact absurd hs ih
        | some d => simpa [stepOpt] using next_ne_some_none g d e
    · rw [stateAt_of_le (by omega), ← stateAt_of_le (k := k) (by omega)]
      exact ih

theorem first_stop {X : Execution} {g k : Nat} (hσ : stateAt X g k = none) :
    ∃ i d, i < k ∧ i < (X.tr g).length ∧ stateAt X g i = some (some d) ∧
      stateAt X g (i + 1) = none := by
  classical
  have hex : ∃ n, stateAt X g n = none := ⟨k, hσ⟩
  have hn : stateAt X g (Nat.find hex) = none := Nat.find_spec hex
  have hnk : Nat.find hex ≤ k := Nat.find_min' hex hσ
  cases hne : Nat.find hex with
  | zero => rw [hne, stateAt_zero] at hn; cases hn
  | succ i =>
    rw [hne] at hn hnk
    have hi : stateAt X g i ≠ none := Nat.find_min hex (by rw [hne]; exact Nat.lt_succ_self i)
    cases hsi : stateAt X g i with
    | none => exact absurd hsi hi
    | some σ =>
      cases σ with
      | none => exact absurd hsi (stateAt_ne_some_none X g i)
      | some d =>
        have hilt : i < (X.tr g).length := by
          by_contra hge
          have h1 : stateAt X g (i + 1) = stateAt X g i := by
            rw [stateAt_of_le (by omega), stateAt_of_le (k := i) (by omega)]
          rw [h1, hsi] at hn; cases hn
        exact ⟨i, d, by omega, hilt, hsi, hn⟩

/-! ### The events of the sites -/

def allocE (P : SitePcs) (S : Nat) : Event :=
  ⟨P.alloc, .tc (.resource .one (some (tslot S)) (.alloc 32))⟩
def tslotE (P : SitePcs) (S col : Nat) : Event :=
  ⟨P.alloc, .wr { loc := tslot S, size := 4 } (Value.bits 32 (BitVec.ofNat 64 col)).toBytes⟩
def init0E (P : SitePcs) (S : Nat) : Event := ⟨P.init0, .mbInit (bar0 S) 1⟩
def init1E (P : SitePcs) (S : Nat) : Event := ⟨P.init1, .mbInit (bar1 S) 1⟩
def fenceE (P : SitePcs) : Event := ⟨P.fence, .fenceProxy (.async (some (.shared .cta))) none⟩
def arriveE (P : SitePcs) (S : Nat) : Event := ⟨P.arrive, .arrive (bar0 S) 4352⟩
/-- The bulk copy of the 4096 bytes of `A` to `sA`, completing through `bar0`. -/
def specA (A S : Nat) : AsyncCopy.Spec :=
  bulkSpec { loc := gA A, size := 4096 } { loc := sA S, size := 4096 } (.mbarrier (bar0 S)) .whole
    none
/-- The bulk copy of the 256 bytes of `B` to `sB`, completing through `bar0`. -/
def specB (B S : Nat) : AsyncCopy.Spec :=
  bulkSpec { loc := gB B, size := 256 } { loc := sB S, size := 256 } (.mbarrier (bar0 S)) .whole
    none
def bulkAE (P : SitePcs) (A S : Nat) : Event := ⟨P.bulkA, .copy (specA A S)⟩
def bulkBE (P : SitePcs) (B S : Nat) : Event := ⟨P.bulkB, .copy (specB B S)⟩
def bar0E (P : SitePcs) : Event := ⟨P.bar0, .bar 0⟩
def rdE (P : SitePcs) (S : Nat) (bs : List (Option Byte)) : Event :=
  ⟨P.load, .rd { loc := tslot S, size := 4 } bs⟩
def wait0E (P : SitePcs) (S : Nat) (ok : Bool) : Event := ⟨P.wait0, .wait (bar0 S) 0 ok⟩
def mmaE (P : SitePcs) (S c : Nat) : Event := ⟨P.mma, .tc (.mma c (mmaSpec S) false mmaMask)⟩
def commitE (P : SitePcs) (S : Nat) : Event := ⟨P.commit, .tc (.commit (commitSpec S))⟩
def wait1E (P : SitePcs) (S : Nat) (ok : Bool) : Event := ⟨P.wait1, .wait (bar1 S) 0 ok⟩
def fa1E (P : SitePcs) : Event := ⟨P.fence1, .tc .fenceAfter⟩
def ldE (P : SitePcs) (g c : Nat) (vals : List Value) : Event :=
  ⟨P.ld, .tc (.ld (taddr g c) vals .s32x32b)⟩
def wldE (P : SitePcs) : Event := ⟨P.waitLd, .tc .waitLd⟩
/-- Store `j` of row `g`: word `j` of the load. -/
def stE (P : SitePcs) (D g : Nat) (vals : List Value) (j : Nat) : Event :=
  ⟨P.pc (.st j), .wr (stAcc D g j) (stBytes (word vals j))⟩
def fbE (P : SitePcs) : Event := ⟨P.fenceB, .tc .fenceBefore⟩
def bar1E (P : SitePcs) : Event := ⟨P.bar1, .bar 0⟩
def fa2E (P : SitePcs) : Event := ⟨P.fence2, .tc .fenceAfter⟩
def deallocE (P : SitePcs) (c : Nat) : Event :=
  ⟨P.dealloc, .tc (.resource .one none (.dealloc c 32))⟩
def exitE (P : SitePcs) : Event := ⟨P.exit, .exit⟩

/-! ### The trace of a thread -/

/-- The events before the first barrier: thread 0's allocation and issue, the allocation of the
other lanes of warp 0, nothing for the other warps. -/
def headE (P : SitePcs) (A B S g col : Nat) : List Event :=
  if g = 0 then
    [allocE P S, tslotE P S col, init0E P S, init1E P S, fenceE P, arriveE P S,
     bulkAE P A S, bulkBE P B S]
  else if g / 32 = 0 then [allocE P S] else []

/-- Thread 0 after the address read: failed polls of `bar0`, the successful one, the MMA and the
commit. -/
def midE (P : SitePcs) (S c n : Nat) : List Event :=
  List.replicate n (wait0E P S false) ++ [wait0E P S true, mmaE P S c, commitE P S]

/-- The events up to the polls of `bar1`. -/
def preW1 (P : SitePcs) (A B S g col : Nat) (bs : List (Option Byte)) (c n0 : Nat) : List Event :=
  headE P A B S g col ++ [bar0E P, rdE P S bs] ++ (if g = 0 then midE P S c n0 else [])

/-- The stores of the first `j` words of the row. -/
def storesE (P : SitePcs) (D g : Nat) (vals : List Value) (j : Nat) : List Event :=
  (List.range j).map (stE P D g vals)

/-- From the successful poll of `bar1` to the exit. -/
def lastE (P : SitePcs) (D S g c : Nat) (vals : List Value) : List Event :=
  [wait1E P S true, fa1E P, ldE P g c vals, wldE P] ++ storesE P D g vals 8 ++
    [fbE P, bar1E P, fa2E P] ++ (if g / 32 = 0 then [deallocE P c] else []) ++ [exitE P]

/-- The loaded words that are stored are words. -/
def Words (vals : List Value) (j : Nat) : Prop := ∀ i < j, StoreOk (word vals i)

/-- Thread 0 between its address read and its commit, before `midE`'s `k`-th event. -/
def Mid (P : SitePcs) (L : Launch) (A B g : Nat) (d : ThreadD) (k : Nat) (pre : List Event) :
    Prop :=
  g = 0 ∧ ∃ col bs n, col < 2 ^ 16 ∧ bs.length = 4 ∧ rdCol bs = some d.c ∧
    pre = headE P A B L.sharedBase 0 col ++ [bar0E P, rdE P L.sharedBase bs] ++
      List.replicate n (wait0E P L.sharedBase false) ++
        [wait0E P L.sharedBase true, mmaE P L.sharedBase d.c].take k

/-- A thread past its address read and thread 0's commit, before `lastE`'s `k`-th event. -/
def After (P : SitePcs) (L : Launch) (A B D g : Nat) (d : ThreadD) (k : Nat) (pre : List Event) :
    Prop :=
  ∃ col bs n0 n, col < 2 ^ 16 ∧ bs.length = 4 ∧ rdCol bs = some d.c ∧
    pre = preW1 P A B L.sharedBase g col bs d.c n0 ++
      List.replicate n (wait1E P L.sharedBase false) ++
      (lastE P D L.sharedBase g d.c d.vals).take k

/-- The events of thread `g` before it is at a state: the run invariant. -/
def Along (P : SitePcs) (L : Launch) (A B D g : Nat) (d : ThreadD) (pre : List Event) : Prop :=
  match d.site with
  | .alloc => g / 32 = 0 ∧ pre = []
  | .allocSt => g = 0 ∧ pre = [allocE P L.sharedBase]
  | .init0 => g = 0 ∧ ∃ col < 2 ^ 16, pre = (headE P A B L.sharedBase 0 col).take 2
  | .init1 => g = 0 ∧ ∃ col < 2 ^ 16, pre = (headE P A B L.sharedBase 0 col).take 3
  | .fence => g = 0 ∧ ∃ col < 2 ^ 16, pre = (headE P A B L.sharedBase 0 col).take 4
  | .arrive => g = 0 ∧ ∃ col < 2 ^ 16, pre = (headE P A B L.sharedBase 0 col).take 5
  | .bulkA => g = 0 ∧ ∃ col < 2 ^ 16, pre = (headE P A B L.sharedBase 0 col).take 6
  | .bulkB => g = 0 ∧ ∃ col < 2 ^ 16, pre = (headE P A B L.sharedBase 0 col).take 7
  | .bar0 z => z = decide (g = 0) ∧ ∃ col < 2 ^ 16, pre = headE P A B L.sharedBase g col
  | .load z =>
    z = decide (g = 0) ∧ ∃ col < 2 ^ 16, pre = headE P A B L.sharedBase g col ++ [bar0E P]
  | .wait0 => Mid P L A B g d 0 pre
  | .mma => Mid P L A B g d 1 pre
  | .commit => Mid P L A B g d 2 pre
  | .wait1 => After P L A B D g d 0 pre
  | .fence1 => After P L A B D g d 1 pre
  | .ld => After P L A B D g d 2 pre
  | .waitLd => After P L A B D g d 3 pre ∧ d.vals.length = 8
  | .st j => After P L A B D g d (4 + j) pre ∧ d.vals.length = 8 ∧ j < 8 ∧ Words d.vals j
  | .fenceB => After P L A B D g d 12 pre ∧ d.vals.length = 8 ∧ Words d.vals 8
  | .bar1 => After P L A B D g d 13 pre ∧ d.vals.length = 8 ∧ Words d.vals 8
  | .fence2 => After P L A B D g d 14 pre ∧ d.vals.length = 8 ∧ Words d.vals 8
  | .dealloc => g / 32 = 0 ∧ After P L A B D g d 15 pre ∧ d.vals.length = 8 ∧ Words d.vals 8
  | .exit => After P L A B D g d (if g / 32 = 0 then 16 else 15) pre ∧ d.vals.length = 8 ∧
      Words d.vals 8

/-- The event a site performs. -/
def SiteEvent (P : SitePcs) (L : Launch) (A B D g : Nat) (d : ThreadD) (e : Event) : Prop :=
  match d.site with
  | .alloc => e = allocE P L.sharedBase
  | .allocSt => ∃ col < 2 ^ 16, e = tslotE P L.sharedBase col
  | .init0 => e = init0E P L.sharedBase
  | .init1 => e = init1E P L.sharedBase
  | .fence => e = fenceE P
  | .arrive => e = arriveE P L.sharedBase
  | .bulkA => e = bulkAE P A L.sharedBase
  | .bulkB => e = bulkBE P B L.sharedBase
  | .bar0 _ => e = bar0E P
  | .load _ => ∃ bs, bs.length = 4 ∧ e = rdE P L.sharedBase bs
  | .wait0 => ∃ ok, e = wait0E P L.sharedBase ok
  | .mma => e = mmaE P L.sharedBase d.c
  | .commit => e = commitE P L.sharedBase
  | .wait1 => ∃ ok, e = wait1E P L.sharedBase ok
  | .fence1 => e = fa1E P
  | .ld => ∃ vals, vals.length = 8 ∧ e = ldE P g d.c vals
  | .waitLd => e = wldE P
  | .st j => (StoreOk (word d.vals j) ∧ e = stE P D g d.vals j) ∨
      (¬ StoreOk (word d.vals j) ∧ ∃ f, e = ⟨P.pc (.st j), .ub f⟩)
  | .fenceB => e = fbE P
  | .bar1 => e = bar1E P
  | .fence2 => e = fa2E P
  | .dealloc => e = deallocE P d.c
  | .exit => e = exitE P

/-- The template a site's instruction makes. -/
def SiteTmpl (L : Launch) (A B D g : Nat) (d : ThreadD) (m : Tmpl) : Prop :=
  match d.site with
  | .alloc => ∃ u, m = .tc (.resource .one (some (tslot L.sharedBase)) (.alloc 32)) u
  | .allocSt => ∃ u, m = .tcAllocStore (tslot L.sharedBase) u
  | .init0 => ∃ u, m = .mbInit (bar0 L.sharedBase) 1 u
  | .init1 => ∃ u, m = .mbInit (bar1 L.sharedBase) 1 u
  | .fence => ∃ u, m = .fenceProxy (.async (some (.shared .cta))) none u
  | .arrive => ∃ u, m = .arrive (bar0 L.sharedBase) 4352 u
  | .bulkA => ∃ u, m = .copy (specA A L.sharedBase) u
  | .bulkB => ∃ u, m = .copy (specB B L.sharedBase) u
  | .bar0 _ => ∃ u, m = .bar 0 u
  | .load _ => ∃ k, m = .read { loc := tslot L.sharedBase, size := 4 } k
  | .wait0 => ∃ k, m = .wait (bar0 L.sharedBase) 0 k
  | .mma => ∃ u, m = .tc (.mma d.c (mmaSpec L.sharedBase) false mmaMask) u
  | .commit => ∃ u, m = .tc (.commit (commitSpec L.sharedBase)) u
  | .wait1 => ∃ k, m = .wait (bar1 L.sharedBase) 0 k
  | .fence1 => ∃ u, m = .tc .fenceAfter u
  | .ld => ∃ k, m = .tcLd (taddr g d.c) 8 .s32x32b k
  | .waitLd => ∃ u, m = .tc .waitLd u
  | .st j => (StoreOk (word d.vals j) ∧
        ∃ u, m = .write (stAcc D g j) (stBytes (word d.vals j)) u) ∨
      (¬ StoreOk (word d.vals j) ∧ ∃ f, m = .ub f)
  | .fenceB => ∃ u, m = .tc .fenceBefore u
  | .bar1 => ∃ u, m = .bar 0 u
  | .fence2 => ∃ u, m = .tc .fenceAfter u
  | .dealloc => ∃ u, m = .tc (.resource .one none (.dealloc d.c 32)) u
  | .exit => m = .exit

/-- Per-thread refinement contract for an execution, parameterized by abstract site PCs. -/
structure ThreadFacts (P : SitePcs) (L : Launch) (A B D : Nat) (X : Execution) : Prop where
  /-- Every event of a UB-free execution fires from a followed state. -/
  state_of_noUb : ∀ {g k : Nat} {e : Event}, ¬ HasUb X → X.get (g, k) = some e →
    ∃ d, stateAt X g k = some (some d)
  /-- An event of a followed thread is its state's event. -/
  event : ∀ {g k : Nat} {e : Event} {d : ThreadD}, g < L.threads → X.get (g, k) = some e →
    stateAt X g k = some (some d) → SiteEvent P L A B D g d e
  /-- Before a followed state, the thread has made the events of `Along`. -/
  along : ∀ {g k : Nat} {d : ThreadD}, g < L.threads → k ≤ (X.tr g).length →
    stateAt X g k = some (some d) → Along P L A B D g d ((X.tr g).take k)
  /-- An event after the machine stopped is undefined behaviour right after a read whose bytes
  give no column. -/
  dead : ∀ {g k : Nat} {e : Event}, g < L.threads → X.get (g, k) = some e →
    stateAt X g k = none → ∃ pc f bs, e = ⟨pc, .ub f⟩ ∧ 0 < k ∧
      X.get (g, k - 1) = some (rdE P L.sharedBase bs) ∧ rdCol bs = none
  /-- A pending thread whose machine stopped reaches undefined behaviour by local steps. -/
  end_dead : ∀ {g : Nat} {t : TState}, g < L.threads →
    Run kernel [] L g {} (X.tr g) (some t) → stateAt X g (X.tr g).length = none →
    X.tr g ≠ [] ∧ ∃ t1 f, Relation.ReflTransGen (Tau kernel [] L g) t t1 ∧
      out kernel [] L g t1 = .ev (.ub f)
  /-- A thread whose run has not ended, at the state after its last event, reaches by local
  steps a concrete state whose template is its site's. -/
  fire : ∀ {g : Nat} {d : ThreadD} {t : TState}, g < L.threads →
    stateAt X g (X.tr g).length = some (some d) → Run kernel [] L g {} (X.tr g) (some t) →
    ∃ t1 m, Relation.ReflTransGen (Tau kernel [] L g) t t1 ∧ t1.pc = P.pc d.site ∧
      t1.sub = d.site.sub ∧ out kernel [] L g t1 = .ev m ∧ SiteTmpl L A B D g d m
  /-- Every thread performs at most 32 counted events. -/
  count_le : ∀ g < L.threads, (X.tr g).countP Event.counts ≤ 32
  /-- An event that ends its thread (`.ub` or `.exit`) is its last. -/
  end_last : ∀ {g i : Nat} {e : Event}, X.get (g, i) = some e →
    ((∃ f, e.kind = .ub f) ∨ e.kind = .exit) → i + 1 = (X.tr g).length

/-! ### Launch facts -/

section
variable {L : Launch} {A B D : Nat} {a b : Nat → Nat → Int} {mem0 : Mem0} {g : Nat}

theorem threads_eq (hpre : Pre L A B D a b mem0) : L.threads = 128 := by
  unfold Launch.threads; rw [hpre.grid, hpre.block]

theorem lt_block (hpre : Pre L A B D a b mem0) (hg : g < L.threads) : g < 128 := by
  rw [threads_eq hpre] at hg; exact hg

/-- Every thread is in CTA `0`. -/
theorem cta_zero (hpre : Pre L A B D a b mem0) (hg : g < 128) : g / L.block = 0 := by
  rw [hpre.block]; omega

/-- The launch's clusters are of one CTA. -/
theorem clusterSize_eq (hpre : Pre L A B D a b mem0) : L.clusterSize.val = 1 := by
  have h := hpre.oneDimLaunch
  unfold Launch.oneDimLaunch at h
  rw [hpre.grid] at h
  exact Nat.le_antisymm (Nat.le_of_dvd Nat.one_pos (Nat.dvd_of_mod_eq_zero h.2)) L.clusterSize.pos

end

end

end PTX.Kernels.TcGemm.Proof
