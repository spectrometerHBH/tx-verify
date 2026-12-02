-- SPDX-License-Identifier: Apache-2.0
module

import Kernels.FlashKdaFwd.Proof.Ref.Thread_Sound
public import Lemmas.V5.Domain.Ops
public import Kernels.FlashKdaFwd.Proof.Ref.Thread_DataLib
public import Kernels.FlashKdaFwd.Spec
public import Lemmas.V5.Cert.StaticSafe
public import Kernels.FlashKdaFwd.Proof.Ref.Chain
import Kernels.FlashKdaFwd.Proof.Ref.ParamBridge
public import Kernels.FlashKdaFwd.Proof.Protocol.Layout
import Lemmas.V5.Core.Tmpl
public import Lemmas.Hw.CtaBarrier.CtaBarrierIdSourceCount
public import Lemmas.V5.Domain.Trace

section

public section

/-! # What an instruction of each kind can fire

The generic half of `Ref/Kinds.lean` (read its header first): nothing here names the kernel.

* `SiteKind`: the kinds of event sites of the thread machine, one per constructor of
  `Thread.Site` (`Kinds/Table.lean` defines `Site.kind`).
* `firedAt k κ`: whether an event of kind `k` can be fired at a site of kind `κ`. An undefined
  behaviour event (`.ub`) can be fired anywhere.
* `opKind sub op`: the kind of the site at which a thread stands when it is about to execute
  the instruction `op` at sub-step `sub` (the sub-step is nonzero only between the events of
  one instruction: the second event of an `ldmatrix` or `stmatrix`, elements 1 to 3 of a
  vector load); `none` for an instruction that is no event site of this kernel.
* `fires_opKind`: **an event fired by an instruction of kind `κ` is of a kind that `κ` can
  fire.** For every instruction except the warp matrix ones this is the library's
  classification of templates (`V5.Domain.eventTmpl_opTmpl`). For `ldmatrix` and `stmatrix` the
  sub-step decides which of the two events it is (`fires_matrix`).
* `opKind_matrixLoad`, `opKind_matrixStore`, `opKind_load`: the kind of an instruction at a
  later sub-step, from its kind at sub-step 0 (so that the table needs one scan only).

The loads counted as `load` exclude the loads of the parameter space, which are local steps and
no event sites. A matrix load is classified only when every lane supplies a row
(`32 ≤ num * rows`, the `x4.m8n8` forms): only then is its first event always the read. -/

namespace PTX.Kernels.FlashKdaFwd.Proof.Ref
open PTX PTX.PCC

/-- The kinds of event sites: the constructors of `Thread.Site`. `matrixLoadMx` and
`matrixStoreWr` are the second events of an `ldmatrix` and a `stmatrix`; `loadEl1` to `loadEl3`
are the later elements of a vector load. -/
inductive SiteKind where
  | elect | shfl | mbarInit | fenceMbarInit | bar | load | mbarArrive | tensorCopy | mbarWait
  | fenceProxy | store | trap | matrixLoad | warpMma | matrixMove | matrixStore | bulkCommit
  | bulkWait | exit | matrixLoadMx | matrixStoreWr | loadEl1 | loadEl2 | loadEl3
  deriving Repr
@[expose] section
deriving instance DecidableEq for SiteKind
end

/-- **Whether an event of kind `k` can be fired at a site of kind `κ`.** Undefined behaviour
can be fired at every site; a kind of event that no site of the kernel fires (an atomic
read-modify-write, a linear copy, a Tensor Core event, …) at none. -/
@[expose]
def firedAt : PTX.Kind → SiteKind → Bool
  | .ub _, _ => true
  | .elect .., .elect => true
  | .shfl .., .shfl => true
  | .mbInit .., .mbarInit => true
  | .fenceMbarInit, .fenceMbarInit => true
  | .bar .., .bar => true
  | .rd .., .load | .rd .., .loadEl1 | .rd .., .loadEl2 | .rd .., .loadEl3
  | .rd .., .matrixLoad => true
  | .arrive .., .mbarArrive => true
  | .tensorIssue .., .tensorCopy | .tensorStore .., .tensorCopy => true
  | .wait .., .mbarWait => true
  | .fenceProxy .., .fenceProxy => true
  | .wr .., .store | .wr .., .matrixStoreWr => true
  | .matrix .., .matrixLoadMx | .matrix .., .warpMma | .matrix .., .matrixMove
  | .matrix .., .matrixStore => true
  | .bulkCommit, .bulkCommit => true
  | .bulkWait .., .bulkWait => true
  | .exit, .exit => true
  | _, _ => false

theorem firedAt_ub (f : Fault) (κ : SiteKind) : firedAt (.ub f) κ = true := by
  cases κ <;> rfl

/-- **The site kind of an instruction at a sub-step**, `none` if it is no event site of the
kernel. -/
@[expose]
def opKind (sub : Nat) : Op → Option SiteKind
  | .warp w => match w.kind with
    | .elect => some .elect
    | .shfl _ => some .shfl
    | _ => none
  | .mbarInit .. => some .mbarInit
  | .fenceMbarInit => some .fenceMbarInit
  | .barSync .. | .barSyncN .. => some .bar
  | .mem a => match a.kind, a.sem, a.nc, a.space with
    | .load, .weak, false, some .param => none
    | .load, .weak, false, _ => some (match sub with
      | 0 => .load
      | 1 => .loadEl1
      | 2 => .loadEl2
      | _ => .loadEl3)
    | .store, .weak, _, _ => some .store
    | _, _, _, _ => none
  | .mbarArrive .. => some .mbarArrive
  | .cpTensor .. | .cpTensorStore .. => some .tensorCopy
  | .mbarWait .. => some .mbarWait
  | .fence (.proxy ..) => some .fenceProxy
  | .trap => some .trap
  | .matrix i => match i.op with
    | .move m =>
      if m.store then some (if sub = 0 then .matrixStore else .matrixStoreWr)
      else if 32 ≤ m.num * m.rows then some (if sub = 0 then .matrixLoad else .matrixLoadMx)
      else none
    | .mma _ => some .warpMma
    | .transpose => some .matrixMove
  | .bulkCommit => some .bulkCommit
  | .bulkWait .. => some .bulkWait
  | .ret | .exit => some .exit
  | _ => none

set_option hygiene false in
/-- Close a goal whose hypothesis `h` says that an instruction of another class has a given
kind. -/
local macro "other_kind" : tactic => `(tactic| first
  | cases h
  | (simp only [opKind] at h
     first
       | cases h
       | (split at h <;> first | cases h | (split at h <;> first | cases h | simp at h))))

/-- A matrix load at a later sub-step is at its second event. -/
theorem opKind_matrixLoad {op : Op} {sub : Nat} (h : opKind 0 op = some .matrixLoad)
    (hs : sub ≠ 0) : opKind sub op = some .matrixLoadMx := by
  cases op
  case matrix i =>
    simp only [opKind] at h ⊢
    split at h
    · rename_i m hop
      split at h
      · simp at h
      · rename_i hst
        split at h
        · rename_i h32
          simp only [hst, Bool.false_eq_true, ↓reduceIte, h32, hs]
        · cases h
    · cases h
    · cases h
  case fence f => cases f <;> cases h
  all_goals other_kind

/-- A matrix store at a later sub-step is at its second event. -/
theorem opKind_matrixStore {op : Op} {sub : Nat} (h : opKind 0 op = some .matrixStore)
    (hs : sub ≠ 0) : opKind sub op = some .matrixStoreWr := by
  cases op
  case matrix i =>
    simp only [opKind] at h ⊢
    split at h
    · rename_i m hop
      split at h
      · rename_i hst
        simp only [hst, ↓reduceIte, hs]
      · split at h
        · simp at h
        · cases h
    · cases h
    · cases h
  case fence f => cases f <;> cases h
  all_goals other_kind

/-- A load at sub-step `k` is at element `k` of a vector load. -/
theorem opKind_load {op : Op} (h : opKind 0 op = some .load) :
    opKind 1 op = some .loadEl1 ∧ opKind 2 op = some .loadEl2 ∧ opKind 3 op = some .loadEl3 := by
  cases op
  case mem a =>
    simp only [opKind] at h ⊢
    split at h
    · cases h
    · exact ⟨rfl, rfl, rfl⟩
    · cases h
    · cases h
  case fence f => cases f <;> cases h
  all_goals other_kind

variable {A : List Assumption} {L : Launch} {g : Nat} {t : TState} {pc : Nat} {e : Event}
  {o : Option TState} {κ : SiteKind}

/-- **The events of a warp matrix instruction by sub-step.** A `stmatrix` first contributes
(a matrix event) and then writes; an `ldmatrix` of which every lane supplies a row first reads
and then receives (a matrix event); `mma` and `movmatrix` have one matrix event. -/
theorem fires_matrix {i : MatrixInstr} (hκ : opKind t.sub (.matrix i) = some κ)
    (hf : Fires pc (matrixTmpl L g t i) e o) : firedAt e.kind κ = true := by
  have hlane : laneOf L g < 32 := Nat.mod_lt _ (by decide)
  unfold matrixTmpl at hf
  split at hf
  · split at hf
    · -- a matrix load or store
      rename_i m hrule hop
      simp only [opKind, hop] at hκ
      unfold matrixMoveTmpl at hf
      dsimp only at hf
      split at hf
      · -- `stmatrix`
        rename_i hst
        simp only [hst, ↓reduceIte, Option.some.injEq] at hκ
        split at hf
        · rename_i hs
          simp only [hs, ↓reduceIte] at hκ
          subst hκ
          split at hf
          · obtain ⟨rfl, -⟩ := hf; rfl
          · obtain ⟨recv, rfl, -⟩ := hf; rfl
        · rename_i hs
          simp only [hs, ↓reduceIte] at hκ
          subst hκ
          split at hf
          · obtain ⟨rfl, -⟩ := hf; rfl
          · obtain ⟨rfl, -⟩ := hf; rfl
      · -- `ldmatrix`
        rename_i hst
        simp only [hst, Bool.false_eq_true, ↓reduceIte] at hκ
        split at hκ
        · rename_i h32
          simp only [Option.some.injEq] at hκ
          split at hf
          · rename_i hs
            simp only [hs.2, ↓reduceIte] at hκ
            subst hκ
            split at hf
            · obtain ⟨rfl, -⟩ := hf; rfl
            · obtain ⟨bs, -, rfl, -⟩ := hf; rfl
          · rename_i hs
            have hs0 : t.sub ≠ 0 := fun h0 => hs ⟨by omega, h0⟩
            simp only [hs0, ↓reduceIte] at hκ
            subst hκ
            obtain ⟨recv, rfl, -⟩ := hf
            rfl
        · cases hκ
    · -- `movmatrix`
      rename_i d a hrule hop hd hs
      simp only [opKind, hop, Option.some.injEq] at hκ
      subst hκ
      split at hf
      · obtain ⟨rfl, -⟩ := hf; rfl
      · obtain ⟨recv, rfl, -⟩ := hf; rfl
    · -- `mma`
      rename_i s hrule hop
      simp only [opKind, hop, Option.some.injEq] at hκ
      subst hκ
      split at hf
      · obtain ⟨rfl, -⟩ := hf; rfl
      · obtain ⟨recv, rfl, -⟩ := hf; rfl
    · obtain ⟨rfl, -⟩ := hf
      exact firedAt_ub _ _
  · obtain ⟨rfl, -⟩ := hf
    exact firedAt_ub _ _

/-- **An event fired by an instruction of kind `κ` is of a kind that `κ` can fire.** -/
theorem fires_opKind {op : Op} (hκ : opKind t.sub op = some κ)
    (hf : Fires pc (eventTmpl A L g t op) e o) : firedAt e.kind κ = true := by
  rcases V5.Domain.eventTmpl_opTmpl (A := A) (L := L) (g := g) (t := t) op with
    ⟨f, hm⟩ | hev
  · rw [hm] at hf
    obtain ⟨rfl, -⟩ := hf
    exact firedAt_ub _ _
  cases op
  case matrix i => exact fires_matrix hκ hf
  case trap =>
    obtain ⟨rfl, -⟩ := hf
    exact firedAt_ub _ _
  case warp w =>
    simp only [opKind] at hκ
    simp only [V5.Domain.OpEv] at hev
    split at hκ
    · rename_i hk
      rw [hk] at hev
      obtain ⟨mask, k, hm⟩ := hev
      rw [hm] at hf
      obtain ⟨inst, leader, rfl, -⟩ := hf
      cases hκ
      rfl
    · rename_i md hk
      rw [hk] at hev
      obtain ⟨md', a, b, c, k, hm⟩ := hev
      rw [hm] at hf
      obtain ⟨recv, ok, rfl, -⟩ := hf
      cases hκ
      rfl
    · cases hκ
  case mem a =>
    simp only [opKind] at hκ
    simp only [V5.Domain.OpEv] at hev
    split at hκ
    · cases hκ
    · rename_i hk hs hn _
      rw [hk, hs, hn] at hev
      obtain ⟨r, k, hm, -⟩ := hev
      rw [hm] at hf
      obtain ⟨bs, -, rfl, -⟩ := hf
      simp only [Option.some.injEq] at hκ
      subst hκ
      split <;> rfl
    · rename_i hk hs
      rw [hk, hs] at hev
      obtain ⟨r, bs, u, hm, -⟩ := hev
      rw [hm] at hf
      obtain ⟨rfl, -⟩ := hf
      cases hκ
      rfl
    · cases hκ
  case mbarInit =>
    obtain ⟨l, c, u, hm⟩ := hev
    rw [hm] at hf
    obtain ⟨rfl, -⟩ := hf
    cases hκ
    rfl
  case fenceMbarInit =>
    obtain ⟨u, hm⟩ := hev
    rw [hm] at hf
    obtain ⟨rfl, -⟩ := hf
    cases hκ
    rfl
  case barSync =>
    obtain ⟨id, u, c, hm⟩ := hev
    rw [hm] at hf
    obtain ⟨rfl, -⟩ := hf
    cases hκ
    rfl
  case barSyncN =>
    obtain ⟨id, u, c, hm⟩ := hev
    rw [hm] at hf
    obtain ⟨rfl, -⟩ := hf
    cases hκ
    rfl
  case mbarArrive =>
    obtain ⟨l, tx, u, c, r, s, hm⟩ := hev
    rw [hm] at hf
    obtain ⟨rfl, -⟩ := hf
    cases hκ
    rfl
  case cpTensor =>
    obtain ⟨a, s, u, hm⟩ := hev
    rw [hm] at hf
    obtain ⟨rfl, -⟩ := hf
    cases hκ
    rfl
  case cpTensorStore =>
    obtain ⟨a, s, u, hm⟩ := hev
    rw [hm] at hf
    obtain ⟨rfl, -⟩ := hf
    cases hκ
    rfl
  case mbarWait =>
    obtain ⟨l, p, k, a, s, hm⟩ := hev
    rw [hm] at hf
    obtain ⟨ok, rfl, -⟩ := hf
    cases hκ
    rfl
  case fence f =>
    cases f with
    | thread _ _ => cases hκ
    | proxy k ord a =>
      obtain ⟨u, hm⟩ := hev
      rw [hm] at hf
      obtain ⟨rfl, -⟩ := hf
      cases hκ
      rfl
  case bulkCommit =>
    obtain ⟨u, hm⟩ := hev
    rw [hm] at hf
    obtain ⟨rfl, -⟩ := hf
    cases hκ
    rfl
  case bulkWait =>
    obtain ⟨md, n, u, hm⟩ := hev
    rw [hm] at hf
    obtain ⟨rfl, -⟩ := hf
    cases hκ
    rfl
  case ret =>
    rw [show eventTmpl A L g t .ret = .exit from hev] at hf
    obtain ⟨rfl, -⟩ := hf
    cases hκ
    rfl
  case exit =>
    rw [show eventTmpl A L g t .exit = .exit from hev] at hf
    obtain ⟨rfl, -⟩ := hf
    cases hκ
    rfl
  all_goals cases hκ

end PTX.Kernels.FlashKdaFwd.Proof.Ref

end
end

section

public section

/-! # The kind of the instruction at each site (one evaluated scan of the program)

The table half of `Ref/Kinds.lean` (read its header first). A site of the thread machine is
named by a kind and an ordinal (`Site.bar j` is the `j`-th `bar.sync` of the program); the
program counter of a site (`Site.pc`) is an entry of a generated list. This file proves that
the instruction at that program counter is of the site's kind:

    theorem site_kind (s : Site) : kindAt s.sub s.pc = some s.kind

where `kindAt sub pc` is `opKind sub` (`Kinds/Fires.lean`) of the instruction `kernel.code[pc]`,
and `s.sub` is the sub-step of the site (`Site.sub`: 1 at the second event of an `ldmatrix` or
`stmatrix`, `k` at element `k` of the vector load). `site_op` is the same for a given
instruction.

**How it is checked.** One pass over the 3,836 decoded instructions lists the event
instructions with their kinds (`scanAll`). The theorem `scan`, evaluated by the kernel
(`decide +kernel`), says that for each of the 24 kinds the instructions of the kind (`pcsOf κ`)
are at the program counters of the kind's sites, in order
(`sitePcs κ`, e.g. `(List.finRange 10).map fun j => (Site.bar j).pc`). So the sites of a kind
are exactly the instructions of the kind (`pcsOf_eq`); `site_kind` uses one direction. The
second events and the later elements of the vector load are at sub-steps other than 0; their
kind follows from the kind at sub-step 0 (`opKind_matrixLoad`, `opKind_matrixStore`,
`opKind_load`), without another scan.

**Cost** (measured, one core): `scan` checks in about 6 s (the file in 11 s with the two scans
of the tensor copies; peak memory 3.5 GB). The alternatives were slower: one
scan per kind, 23 scans of about 1 s each (27 s for the file); a lookup `kernel.code[pc]?` per
site (`∀ j : Fin 258, kindAt 0 (Site.tensorCopy j).pc = some .tensorCopy` by `decide +kernel`),
10 s for the 178 loads and 40 s for the 258 tensor copies alone, because each lookup walks the
list of instructions. In the single scan the kernel evaluates the pass once and reuses it for
every kind.

**Tensor copies.** The sites `tensorCopy j` are the loads into shared memory for
`j < firstStoreCopy` (226 of them) and the stores to global memory from there on (32). Two
more scans, `pcs_tensorLoad` and `pcs_tensorStore`, give the instruction class of each
(`tensorCopy_load`, `tensorCopy_store`). -/

namespace PTX.Kernels.FlashKdaFwd.Proof
open PTX PTX.PCC
open PTX.Kernels.FlashKdaFwd PTX.Kernels.FlashKdaFwd.Proof.Thread
open PTX.Kernels.FlashKdaFwd.Proof.Ref

/-- **The kind of a site**: its constructor. -/
@[expose]
def Thread.Site.kind : Site → SiteKind
  | .elect _ => .elect
  | .shfl _ => .shfl
  | .mbarInit _ => .mbarInit
  | .fenceMbarInit _ => .fenceMbarInit
  | .bar _ => .bar
  | .load _ => .load
  | .mbarArrive _ => .mbarArrive
  | .tensorCopy _ => .tensorCopy
  | .mbarWait _ => .mbarWait
  | .fenceProxy _ => .fenceProxy
  | .store _ => .store
  | .trap _ => .trap
  | .matrixLoad _ => .matrixLoad
  | .warpMma _ => .warpMma
  | .matrixMove _ => .matrixMove
  | .matrixStore _ => .matrixStore
  | .bulkCommit _ => .bulkCommit
  | .bulkWait _ => .bulkWait
  | .exit _ => .exit
  | .matrixLoadMx _ _ => .matrixLoadMx
  | .matrixStoreWr _ _ => .matrixStoreWr
  | .loadEl1 _ _ => .loadEl1
  | .loadEl2 _ _ _ => .loadEl2
  | .loadEl3 _ _ _ _ => .loadEl3

namespace Ref

/-- The site kind of the instruction at index `pc` when it is at sub-step `sub`. -/
@[expose]
def kindAt (sub pc : Nat) : Option SiteKind :=
  (kernel.code[pc]?).bind fun ins => opKind sub ins.op

/-- The indices of the instructions whose operation satisfies `q`, in program order. -/
@[expose]
def pcsWhere (q : Op → Bool) : List Nat :=
  (kernel.code.zipIdx.filter fun p => q p.1.op).map (·.2)

theorem mem_pcsWhere {q : Op → Bool} {pc : Nat} :
    pc ∈ pcsWhere q ↔ ∃ ins, kernel.code[pc]? = some ins ∧ q ins.op = true := by
  unfold pcsWhere
  simp only [List.mem_map, List.mem_filter, Prod.exists]
  constructor
  · rintro ⟨ins, i, ⟨hm, hq⟩, rfl⟩
    exact ⟨ins, List.mem_zipIdx_iff_getElem?.mp hm, hq⟩
  · rintro ⟨ins, hc, hq⟩
    exact ⟨ins, pc, ⟨List.mem_zipIdx_iff_getElem?.mpr hc, hq⟩, rfl⟩

/-! ### The scan -/

/-- **The event instructions of the program**, each with its kind (at sub-step 0) and its
index, in program order: one pass over the decoded instructions. -/
@[expose]
def scanAll : List (SiteKind × Nat) :=
  kernel.code.zipIdx.filterMap fun p => (opKind 0 p.1.op).map (·, p.2)

/-- The indices of the instructions of kind `κ`, in program order. -/
@[expose]
def pcsOf (κ : SiteKind) : List Nat := (scanAll.filter fun q => q.1 == κ).map (·.2)

theorem mem_pcsOf {κ : SiteKind} {pc : Nat} : pc ∈ pcsOf κ ↔ kindAt 0 pc = some κ := by
  unfold pcsOf scanAll kindAt
  simp only [List.mem_map, List.mem_filter, List.mem_filterMap, Prod.exists, Option.map_eq_some_iff,
    Prod.mk.injEq, beq_iff_eq, Option.bind_eq_some_iff]
  constructor
  · rintro ⟨κ', pc', ⟨⟨ins, i, hm, κ'', hk, rfl, rfl⟩, rfl⟩, rfl⟩
    exact ⟨ins, List.mem_zipIdx_iff_getElem?.mp hm, hk⟩
  · rintro ⟨ins, hc, hk⟩
    exact ⟨κ, pc, ⟨⟨ins, pc, List.mem_zipIdx_iff_getElem?.mpr hc, κ, hk, rfl, rfl⟩, rfl⟩, rfl⟩

/-- **The program counters of the sites of a kind**, by the generated `Site.pc`, in the order
of the ordinals. The second events of the matrix loads and stores and the later elements of the
vector load are at sub-steps other than 0 and have no entry. -/
@[expose]
def sitePcs : SiteKind → List Nat
  | .elect => (List.finRange 5).map fun j => (Site.elect j).pc
  | .shfl => (List.finRange 3).map fun j => (Site.shfl j).pc
  | .mbarInit => (List.finRange 11).map fun j => (Site.mbarInit j).pc
  | .fenceMbarInit => (List.finRange 3).map fun j => (Site.fenceMbarInit j).pc
  | .bar => (List.finRange 10).map fun j => (Site.bar j).pc
  | .load => (List.finRange 178).map fun j => (Site.load j).pc
  | .mbarArrive => (List.finRange 7).map fun j => (Site.mbarArrive j).pc
  | .tensorCopy => (List.finRange 258).map fun j => (Site.tensorCopy j).pc
  | .mbarWait => (List.finRange 10).map fun j => (Site.mbarWait j).pc
  | .fenceProxy => (List.finRange 4).map fun j => (Site.fenceProxy j).pc
  | .store => (List.finRange 146).map fun j => (Site.store j).pc
  | .trap => (List.finRange 14).map fun j => (Site.trap j).pc
  | .matrixLoad => (List.finRange 44).map fun j => (Site.matrixLoad j).pc
  | .warpMma => (List.finRange 104).map fun j => (Site.warpMma j).pc
  | .matrixMove => (List.finRange 16).map fun j => (Site.matrixMove j).pc
  | .matrixStore => (List.finRange 18).map fun j => (Site.matrixStore j).pc
  | .bulkCommit => (List.finRange 2).map fun j => (Site.bulkCommit j).pc
  | .bulkWait => (List.finRange 2).map fun j => (Site.bulkWait j).pc
  | .exit => (List.finRange 1).map fun j => (Site.exit j).pc
  | .matrixLoadMx | .matrixStoreWr | .loadEl1 | .loadEl2 | .loadEl3 => []

/-- The 24 kinds. -/
@[expose]
def allKinds : List SiteKind :=
  [.elect, .shfl, .mbarInit, .fenceMbarInit, .bar, .load, .mbarArrive, .tensorCopy, .mbarWait,
    .fenceProxy, .store, .trap, .matrixLoad, .warpMma, .matrixMove, .matrixStore, .bulkCommit,
    .bulkWait, .exit, .matrixLoadMx, .matrixStoreWr, .loadEl1, .loadEl2, .loadEl3]

/-- **The scan, evaluated**: for every kind, the instructions of the kind are at the program
counters of the kind's sites, in order. -/
theorem scan : allKinds.all (fun κ => pcsOf κ == sitePcs κ) = true := by
  decide +kernel

/-- **The sites of a kind are exactly the instructions of the kind.** -/
theorem pcsOf_eq (κ : SiteKind) : pcsOf κ = sitePcs κ := by
  have h := List.all_eq_true.mp scan κ (by cases κ <;> decide)
  simpa using h

/-- A site of a scanned kind: the instruction at its program counter is of the kind. -/
theorem kindAt_of_scan {κ : SiteKind} {n : Nat} {f : Fin n → Nat}
    (h : pcsOf κ = (List.finRange n).map f) (j : Fin n) : kindAt 0 (f j) = some κ := by
  apply mem_pcsOf.mp
  rw [h]
  exact List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩

/-- The instruction at a site of sub-step 0 is of the site's kind. -/
theorem site_kind0 (s : Site) (hs : s.sub = 0) : kindAt 0 s.pc = some s.kind := by
  cases s with
  | elect j => exact kindAt_of_scan (pcsOf_eq .elect) j
  | shfl j => exact kindAt_of_scan (pcsOf_eq .shfl) j
  | mbarInit j => exact kindAt_of_scan (pcsOf_eq .mbarInit) j
  | fenceMbarInit j => exact kindAt_of_scan (pcsOf_eq .fenceMbarInit) j
  | bar j => exact kindAt_of_scan (pcsOf_eq .bar) j
  | load j => exact kindAt_of_scan (pcsOf_eq .load) j
  | mbarArrive j => exact kindAt_of_scan (pcsOf_eq .mbarArrive) j
  | tensorCopy j => exact kindAt_of_scan (pcsOf_eq .tensorCopy) j
  | mbarWait j => exact kindAt_of_scan (pcsOf_eq .mbarWait) j
  | fenceProxy j => exact kindAt_of_scan (pcsOf_eq .fenceProxy) j
  | store j => exact kindAt_of_scan (pcsOf_eq .store) j
  | trap j => exact kindAt_of_scan (pcsOf_eq .trap) j
  | matrixLoad j => exact kindAt_of_scan (pcsOf_eq .matrixLoad) j
  | warpMma j => exact kindAt_of_scan (pcsOf_eq .warpMma) j
  | matrixMove j => exact kindAt_of_scan (pcsOf_eq .matrixMove) j
  | matrixStore j => exact kindAt_of_scan (pcsOf_eq .matrixStore) j
  | bulkCommit j => exact kindAt_of_scan (pcsOf_eq .bulkCommit) j
  | bulkWait j => exact kindAt_of_scan (pcsOf_eq .bulkWait) j
  | exit j => exact kindAt_of_scan (pcsOf_eq .exit) j
  | matrixLoadMx j row => cases hs
  | matrixStoreWr j row => cases hs
  | loadEl1 j v0 => cases hs
  | loadEl2 j v0 v1 => cases hs
  | loadEl3 j v0 v1 v2 => cases hs

/-- The one vector load is the last of the 178 loads. -/
theorem loadEl_pc (j : Fin 1) : [3020].getD j.val 0 = (Site.load 177).pc := by
  revert j
  decide

/-- **The instruction at a site's program counter is of the site's kind**, at the site's
sub-step. -/
theorem site_kind (s : Site) : kindAt s.sub s.pc = some s.kind := by
  have key : ∀ {pc : Nat} {κ κ' : SiteKind} {sub : Nat}, kindAt 0 pc = some κ →
      (∀ op, opKind 0 op = some κ → opKind sub op = some κ') → kindAt sub pc = some κ' := by
    intro pc κ κ' sub h hop
    unfold kindAt at h ⊢
    cases hc : kernel.code[pc]? with
    | none => rw [hc] at h; cases h
    | some ins =>
      rw [hc] at h
      exact hop ins.op h
  have hv : ∀ j : Fin 1, kindAt 0 ([3020].getD j.val 0) = some .load := fun j => by
    rw [loadEl_pc j]
    exact site_kind0 (.load 177) rfl
  cases s with
  | matrixLoadMx j row =>
    exact key (site_kind0 (.matrixLoad j) rfl) fun op h => opKind_matrixLoad h Nat.one_ne_zero
  | matrixStoreWr j row =>
    exact key (site_kind0 (.matrixStore j) rfl) fun op h => opKind_matrixStore h Nat.one_ne_zero
  | loadEl1 j v0 => exact key (hv j) fun op h => (opKind_load h).1
  | loadEl2 j v0 v1 => exact key (hv j) fun op h => (opKind_load h).2.1
  | loadEl3 j v0 v1 v2 => exact key (hv j) fun op h => (opKind_load h).2.2
  | _ => exact site_kind0 _ rfl

/-- The instruction at a site, with its kind. -/
theorem site_op (s : Site) {ins : Instr} (hc : kernel.code[s.pc]? = some ins) :
    opKind s.sub ins.op = some s.kind := by
  have h := site_kind s
  unfold kindAt at h
  rwa [hc] at h

/-! ### Tensor loads and tensor stores among the tensor copies -/

/-- The ordinal of the first tensor store among the tensor copies: `tensorCopy j` is a load
into shared memory for `j < 226` and a store to global memory for `226 ≤ j`. -/
@[expose]
def firstStoreCopy : Nat := 226

theorem pcs_tensorLoad :
    pcsWhere V5.Cert.Scan.tensorOp =
      ((List.finRange 258).filter fun j => j.val < firstStoreCopy).map fun j =>
        (Site.tensorCopy j).pc := by
  decide +kernel

theorem pcs_tensorStore :
    pcsWhere V5.Domain.tensorStoreOp =
      ((List.finRange 258).filter fun j => firstStoreCopy ≤ j.val).map fun j =>
        (Site.tensorCopy j).pc := by
  decide +kernel

/-- A tensor copy before `firstStoreCopy` is a tensor load instruction. -/
theorem tensorCopy_load {j : Fin 258} (hj : j.val < firstStoreCopy) {ins : Instr}
    (hc : kernel.code[(Site.tensorCopy j).pc]? = some ins) :
    V5.Cert.Scan.tensorOp ins.op = true := by
  have hm : (Site.tensorCopy j).pc ∈ pcsWhere V5.Cert.Scan.tensorOp := by
    rw [pcs_tensorLoad]
    exact List.mem_map.mpr ⟨j, List.mem_filter.mpr ⟨List.mem_finRange j, by simpa using hj⟩, rfl⟩
  obtain ⟨ins', hc', hq⟩ := mem_pcsWhere.mp hm
  rw [hc] at hc'
  cases hc'
  exact hq

/-- A tensor copy from `firstStoreCopy` on is a tensor store instruction. -/
theorem tensorCopy_store {j : Fin 258} (hj : firstStoreCopy ≤ j.val) {ins : Instr}
    (hc : kernel.code[(Site.tensorCopy j).pc]? = some ins) :
    V5.Domain.tensorStoreOp ins.op = true := by
  have hm : (Site.tensorCopy j).pc ∈ pcsWhere V5.Domain.tensorStoreOp := by
    rw [pcs_tensorStore]
    exact List.mem_map.mpr ⟨j, List.mem_filter.mpr ⟨List.mem_finRange j, by simpa using hj⟩, rfl⟩
  obtain ⟨ins', hc', hq⟩ := mem_pcsWhere.mp hm
  rw [hc] at hc'
  cases hc'
  exact hq

end Ref

end PTX.Kernels.FlashKdaFwd.Proof

end
end

section

public section

/-! # The kind of an event gives the kind of the site it was fired at

Part of `Ref/Kinds.lean` (read its header first). Throughout, `e` is the event of thread `g` at
trace position `k` (`he : X.get (g, k) = some e`) and `d` is the state of the thread machine
before it (`hσ : Frame.stateAt (code L) X g k = some (some d)`: a *followed* state); `hC` says
that the machines are sound (`sounds hpre` gives it from the precondition) and `hX` that the
execution is consistent. Tracking (`Frame.Tracked`) is not used.

* `site_fires`: `firedAt e.kind d.site.kind = true` — the one general fact; everything else is
  read off it by the table `firedAt` (`Kinds/Fires.lean`).
* One lemma per kind of event, concluding with the site: `bar_site` (`∃ j, d.site = .bar j`),
  `wait_site`, `arrive_site`, `mbInit_site`, `fenceMbarInit_site`, `tensorIssue_site`,
  `tensorStore_site` (these two also say on which side of `firstStoreCopy` the ordinal is),
  `shfl_site`, `elect_site`, `exit_site`, `fenceProxy_site`, `bulkCommit_site`,
  `bulkWait_site`; and for the kinds fired at several kinds of sites a disjunction and an
  elimination form (`matrix_site`, `matrix_site_ind`, `rd_site`, `rd_site_ind`, `wr_site`,
  `wr_site_ind`): to prove `P d.site`, prove `P` of each kind of site that can fire the event.
* `bar0_event`: at one of the nine `bar.sync 0` the event is exactly `.bar 0 none .sync` (no
  undefined behaviour); `isBarId_bar0` evaluates the class "arrival at barrier `id`" there.
* The other direction, for the tensor copies: `tensorCopy_load_event` (a load site fires no
  tensor store), `tensorCopy_store_event` (a store site fires no tensor load issue).
* Statements in the exact shape of their first consumers: `shfl_sites` (the startup phase's
  `ShflSites`), `bar_site_pc` (a barrier event is fired at a `bar` site, at sub-step 0, at one
  of the nine `bar.sync 0` of `Protocol.bar0Pcs` or at instruction 2913, the named barrier of
  the tile loop), `exit_site_pc` (instruction 3835).

An undefined-behaviour event (`.ub`) can be fired at any site and has no lemma. -/

namespace PTX.Kernels.FlashKdaFwd.Proof.Ref
open PTX PTX.Proof PTX.PCC
open PTX.Kernels.FlashKdaFwd PTX.Kernels.FlashKdaFwd.Proof.Thread

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution} {g k : Nat} {e : Event} {d : D}

/-- The machines of all launched threads are sound under the precondition: the hypothesis `hC`
of this layer, from `Thread.sound`. -/
theorem sounds (hpre : Pre P L mem0) : ∀ g < L.threads, (code L g).Sound :=
  fun _ hg => Thread.sound hpre hg

/-- **The kind of an event is one that the kind of its site can fire.** -/
theorem site_fires (hC : ∀ g < L.threads, (code L g).Sound)
    (hX : Consistent L kernel Assumptions.all mem0 X) (he : X.get (g, k) = some e)
    (hσ : Frame.stateAt (code L) X g k = some (some d)) :
    firedAt e.kind d.site.kind = true := by
  obtain ⟨t, ins, o, hat, -, hc, hf⟩ := Frame.fired_site hC hX he hσ
  have hsub : t.sub = d.site.sub := hat.2.1
  have hk := site_op d.site hc
  rw [← hsub] at hk
  exact fires_opKind hk hf

/-! ### Sites of a kind -/

theorem site_of_elect {s : Site} (h : s.kind = .elect) : ∃ j, s = .elect j := by
  cases s <;> first | exact ⟨_, rfl⟩ | cases h

theorem site_of_shfl {s : Site} (h : s.kind = .shfl) : ∃ j, s = .shfl j := by
  cases s <;> first | exact ⟨_, rfl⟩ | cases h

theorem site_of_mbarInit {s : Site} (h : s.kind = .mbarInit) : ∃ j, s = .mbarInit j := by
  cases s <;> first | exact ⟨_, rfl⟩ | cases h

theorem site_of_fenceMbarInit {s : Site} (h : s.kind = .fenceMbarInit) :
    ∃ j, s = .fenceMbarInit j := by
  cases s <;> first | exact ⟨_, rfl⟩ | cases h

theorem site_of_bar {s : Site} (h : s.kind = .bar) : ∃ j, s = .bar j := by
  cases s <;> first | exact ⟨_, rfl⟩ | cases h

theorem site_of_mbarArrive {s : Site} (h : s.kind = .mbarArrive) : ∃ j, s = .mbarArrive j := by
  cases s <;> first | exact ⟨_, rfl⟩ | cases h

theorem site_of_tensorCopy {s : Site} (h : s.kind = .tensorCopy) : ∃ j, s = .tensorCopy j := by
  cases s <;> first | exact ⟨_, rfl⟩ | cases h

theorem site_of_mbarWait {s : Site} (h : s.kind = .mbarWait) : ∃ j, s = .mbarWait j := by
  cases s <;> first | exact ⟨_, rfl⟩ | cases h

theorem site_of_fenceProxy {s : Site} (h : s.kind = .fenceProxy) : ∃ j, s = .fenceProxy j := by
  cases s <;> first | exact ⟨_, rfl⟩ | cases h

theorem site_of_bulkCommit {s : Site} (h : s.kind = .bulkCommit) : ∃ j, s = .bulkCommit j := by
  cases s <;> first | exact ⟨_, rfl⟩ | cases h

theorem site_of_bulkWait {s : Site} (h : s.kind = .bulkWait) : ∃ j, s = .bulkWait j := by
  cases s <;> first | exact ⟨_, rfl⟩ | cases h

theorem site_of_exit {s : Site} (h : s.kind = .exit) : ∃ j, s = .exit j := by
  cases s <;> first | exact ⟨_, rfl⟩ | cases h

/-- The ten `bar.sync` of the program: the nine `bar.sync 0` (`Protocol.bar0Pcs`) and the named
barrier of the tile loop at instruction 2913 (the site `bar 6`). -/
theorem bar_pc (j : Fin 10) : (Site.bar j).pc ∈ Protocol.bar0Pcs ∨ (Site.bar j).pc = 2913 := by
  revert j
  decide

/-- Whether an instruction is `bar.sync 0`. -/
@[expose]
def isBarSync0 : Op → Bool
  | .barSync (.imm i) _ => i == 0
  | _ => false

/-- **The `bar.sync 0` instructions of the program are those at `Protocol.bar0Pcs`** (one
evaluated scan of the code). -/
theorem pcs_barSync0 : pcsWhere isBarSync0 = Protocol.bar0Pcs := by
  decide +kernel

/-! ### One lemma per kind of event -/

section
variable (hC : ∀ g < L.threads, (code L g).Sound)
  (hX : Consistent L kernel Assumptions.all mem0 X) (he : X.get (g, k) = some e)
  (hσ : Frame.stateAt (code L) X g k = some (some d))
include hC hX he hσ

/-- The kind of the site, from the kind of the event: `κ` is the only kind of site that fires
an event of the kind of `e`. -/
theorem kind_of_fired {κ : SiteKind} (h : ∀ κ', firedAt e.kind κ' = true → κ' = κ) :
    d.site.kind = κ :=
  h _ (site_fires hC hX he hσ)

/-- **A barrier event** (`bar.sync`) is fired at a `bar` site. -/
theorem bar_site {id : Nat} {c : Option Nat} {m : BarMode} (hk : e.kind = .bar id c m) :
    ∃ j, d.site = .bar j :=
  site_of_bar (kind_of_fired hC hX he hσ fun κ h => by
    rw [hk] at h; cases κ <;> first | rfl | cases h)

/-- **A poll** (`mbarrier.try_wait`) is fired at an `mbarWait` site. -/
theorem wait_site {m : Loc} {p : Nat} {ok acq : Bool} {sc : MbarScope}
    (hk : e.kind = .wait m p ok acq sc) : ∃ j, d.site = .mbarWait j :=
  site_of_mbarWait (kind_of_fired hC hX he hσ fun κ h => by
    rw [hk] at h; cases κ <;> first | rfl | cases h)

/-- **An arrival** (`mbarrier.arrive`) is fired at an `mbarArrive` site. -/
theorem arrive_site {m : Loc} {tx c : Nat} {rel : Bool} {sc : MbarScope}
    (hk : e.kind = .arrive m tx c rel sc) : ∃ j, d.site = .mbarArrive j :=
  site_of_mbarArrive (kind_of_fired hC hX he hσ fun κ h => by
    rw [hk] at h; cases κ <;> first | rfl | cases h)

/-- **An mbarrier initialization** is fired at an `mbarInit` site. -/
theorem mbInit_site {m : Loc} {c : Nat} (hk : e.kind = .mbInit m c) :
    ∃ j, d.site = .mbarInit j :=
  site_of_mbarInit (kind_of_fired hC hX he hσ fun κ h => by
    rw [hk] at h; cases κ <;> first | rfl | cases h)

/-- **The release of mbarrier initializations** (`fence.mbarrier_init`) is fired at a
`fenceMbarInit` site. -/
theorem fenceMbarInit_site (hk : e.kind = .fenceMbarInit) : ∃ j, d.site = .fenceMbarInit j :=
  site_of_fenceMbarInit (kind_of_fired hC hX he hσ fun κ h => by
    rw [hk] at h; cases κ <;> first | rfl | cases h)

/-- **A shuffle** is fired at a `shfl` site. -/
theorem shfl_site {md : ShflMode} {a v : Value} {b c : Nat} {ok : Bool}
    (hk : e.kind = .shfl md a b c v ok) : ∃ j, d.site = .shfl j :=
  site_of_shfl (kind_of_fired hC hX he hσ fun κ h => by
    rw [hk] at h; cases κ <;> first | rfl | cases h)

/-- **An election** is fired at an `elect` site. -/
theorem elect_site {mask inst ld : Nat} (hk : e.kind = .elect mask inst ld) :
    ∃ j, d.site = .elect j :=
  site_of_elect (kind_of_fired hC hX he hσ fun κ h => by
    rw [hk] at h; cases κ <;> first | rfl | cases h)

/-- **The exit** is fired at the `exit` site. -/
theorem exit_site (hk : e.kind = .exit) : ∃ j, d.site = .exit j :=
  site_of_exit (kind_of_fired hC hX he hσ fun κ h => by
    rw [hk] at h; cases κ <;> first | rfl | cases h)

/-- **A proxy fence** is fired at a `fenceProxy` site. -/
theorem fenceProxy_site {pk : ProxyFence} {sc : Option MbarScope}
    (hk : e.kind = .fenceProxy pk sc) : ∃ j, d.site = .fenceProxy j :=
  site_of_fenceProxy (kind_of_fired hC hX he hσ fun κ h => by
    rw [hk] at h; cases κ <;> first | rfl | cases h)

/-- **A bulk-group commit** is fired at a `bulkCommit` site. -/
theorem bulkCommit_site (hk : e.kind = .bulkCommit) : ∃ j, d.site = .bulkCommit j :=
  site_of_bulkCommit (kind_of_fired hC hX he hσ fun κ h => by
    rw [hk] at h; cases κ <;> first | rfl | cases h)

/-- **A bulk-group wait** is fired at a `bulkWait` site. -/
theorem bulkWait_site {md : BulkGroup.WaitMode} {n : Nat} (hk : e.kind = .bulkWait md n) :
    ∃ j, d.site = .bulkWait j :=
  site_of_bulkWait (kind_of_fired hC hX he hσ fun κ h => by
    rw [hk] at h; cases κ <;> first | rfl | cases h)

/-- **A matrix event** is fired at one of the four kinds of matrix sites: prove `P` of each to
have it of the event's site. -/
theorem matrix_site_ind {op : MatrixOp} {own recv : List (Option Byte)}
    (hk : e.kind = .matrix op own recv) {P : Site → Prop}
    (hMx : ∀ j row, P (.matrixLoadMx j row)) (hMma : ∀ j, P (.warpMma j))
    (hMove : ∀ j, P (.matrixMove j)) (hSt : ∀ j, P (.matrixStore j)) : P d.site := by
  have h := site_fires hC hX he hσ
  rw [hk] at h
  cases hs : d.site <;> rw [hs] at h <;> first
    | exact hMx _ _
    | exact hMma _
    | exact hMove _
    | exact hSt _
    | cases h

/-- **A matrix event** is fired at the second event of an `ldmatrix`, at an `mma`, at a
`movmatrix` or at the first event of a `stmatrix`. -/
theorem matrix_site {op : MatrixOp} {own recv : List (Option Byte)}
    (hk : e.kind = .matrix op own recv) :
    (∃ j row, d.site = .matrixLoadMx j row) ∨ (∃ j, d.site = .warpMma j) ∨
      (∃ j, d.site = .matrixMove j) ∨ ∃ j, d.site = .matrixStore j :=
  matrix_site_ind hC hX he hσ hk
    (P := fun s => (∃ j row, s = .matrixLoadMx j row) ∨ (∃ j, s = .warpMma j) ∨
      (∃ j, s = .matrixMove j) ∨ ∃ j, s = .matrixStore j)
    (fun j row => .inl ⟨j, row, rfl⟩) (fun j => .inr (.inl ⟨j, rfl⟩))
    (fun j => .inr (.inr (.inl ⟨j, rfl⟩))) (fun j => .inr (.inr (.inr ⟨j, rfl⟩)))

/-- **A memory read** is fired at a load, at a later element of the vector load or at the first
event of an `ldmatrix`: prove `P` of each to have it of the event's site. -/
theorem rd_site_ind {a : Acc} {bs : List (Option Byte)} (hk : e.kind = .rd a bs)
    {P : Site → Prop} (hLd : ∀ j, P (.load j)) (hEl1 : ∀ j v0, P (.loadEl1 j v0))
    (hEl2 : ∀ j v0 v1, P (.loadEl2 j v0 v1)) (hEl3 : ∀ j v0 v1 v2, P (.loadEl3 j v0 v1 v2))
    (hMx : ∀ j, P (.matrixLoad j)) : P d.site := by
  have h := site_fires hC hX he hσ
  rw [hk] at h
  cases hs : d.site <;> rw [hs] at h <;> first
    | exact hLd _
    | exact hEl1 _ _
    | exact hEl2 _ _ _
    | exact hEl3 _ _ _ _
    | exact hMx _
    | cases h

/-- **A memory read** is fired at a load, at a later element of the vector load or at the first
event of an `ldmatrix`. -/
theorem rd_site {a : Acc} {bs : List (Option Byte)} (hk : e.kind = .rd a bs) :
    (∃ j, d.site = .load j) ∨ (∃ j v0, d.site = .loadEl1 j v0) ∨
      (∃ j v0 v1, d.site = .loadEl2 j v0 v1) ∨ (∃ j v0 v1 v2, d.site = .loadEl3 j v0 v1 v2) ∨
      ∃ j, d.site = .matrixLoad j :=
  rd_site_ind hC hX he hσ hk
    (P := fun s => (∃ j, s = .load j) ∨ (∃ j v0, s = .loadEl1 j v0) ∨
      (∃ j v0 v1, s = .loadEl2 j v0 v1) ∨ (∃ j v0 v1 v2, s = .loadEl3 j v0 v1 v2) ∨
      ∃ j, s = .matrixLoad j)
    (fun j => .inl ⟨j, rfl⟩) (fun j v0 => .inr (.inl ⟨j, v0, rfl⟩))
    (fun j v0 v1 => .inr (.inr (.inl ⟨j, v0, v1, rfl⟩)))
    (fun j v0 v1 v2 => .inr (.inr (.inr (.inl ⟨j, v0, v1, v2, rfl⟩))))
    (fun j => .inr (.inr (.inr (.inr ⟨j, rfl⟩))))

/-- **A memory write** is fired at a store or at the second event of a `stmatrix`: prove `P`
of each to have it of the event's site. -/
theorem wr_site_ind {a : Acc} {bs : List Byte} (hk : e.kind = .wr a bs) {P : Site → Prop}
    (hSt : ∀ j, P (.store j)) (hWr : ∀ j row, P (.matrixStoreWr j row)) : P d.site := by
  have h := site_fires hC hX he hσ
  rw [hk] at h
  cases hs : d.site <;> rw [hs] at h <;> first
    | exact hSt _
    | exact hWr _ _
    | cases h

/-- **A memory write** is fired at a store or at the second event of a `stmatrix`. -/
theorem wr_site {a : Acc} {bs : List Byte} (hk : e.kind = .wr a bs) :
    (∃ j, d.site = .store j) ∨ ∃ j row, d.site = .matrixStoreWr j row :=
  wr_site_ind hC hX he hσ hk
    (P := fun s => (∃ j, s = .store j) ∨ ∃ j row, s = .matrixStoreWr j row)
    (fun j => .inl ⟨j, rfl⟩) (fun j row => .inr ⟨j, row, rfl⟩)

/-! ### Tensor loads and tensor stores -/

/-- **A tensor copy before `firstStoreCopy` fires no tensor store**: its instruction is a load
into shared memory. -/
theorem tensorCopy_load_event {j : Fin 258} (hs : d.site = .tensorCopy j)
    (hj : j.val < firstStoreCopy) (a : Nat) (sp : TensorStore.Spec) :
    e.kind ≠ .tensorStore a sp := by
  intro hk
  obtain ⟨t, ins, o, -, -, hc, hf⟩ := Frame.fired_site hC hX he hσ
  have hc' : kernel.code[(Site.tensorCopy j).pc]? = some ins := by rw [← hs]; exact hc
  have h1 := tensorCopy_load hj hc'
  have h2 := V5.Domain.fires_tensorStore_op hf hk
  cases hop : ins.op <;> simp [hop, V5.Cert.Scan.tensorOp, V5.Domain.tensorStoreOp] at h1 h2

/-- **A tensor copy from `firstStoreCopy` on fires no tensor load issue**: its instruction is a
store to global memory. -/
theorem tensorCopy_store_event {j : Fin 258} (hs : d.site = .tensorCopy j)
    (hj : firstStoreCopy ≤ j.val) (a : Nat) (sp : TensorCopy.Spec) :
    e.kind ≠ .tensorIssue a sp := by
  obtain ⟨t, ins, o, -, -, hc, hf⟩ := Frame.fired_site hC hX he hσ
  have hc' : kernel.code[(Site.tensorCopy j).pc]? = some ins := by rw [← hs]; exact hc
  have h1 := tensorCopy_store hj hc'
  intro hk
  have hclass := hk ▸ V5.fires_eventClass hf
  have hop : V5.opEventClass ins.op = .tensorStore := by
    cases h : ins.op <;> simp [h, V5.Domain.tensorStoreOp] at h1
    rfl
  rw [hop] at hclass
  exact hclass

/-- **A tensor load issue** is fired at a tensor copy before `firstStoreCopy`. -/
theorem tensorIssue_site {a : Nat} {sp : TensorCopy.Spec} (hk : e.kind = .tensorIssue a sp) :
    ∃ j : Fin 258, d.site = .tensorCopy j ∧ j.val < firstStoreCopy := by
  obtain ⟨j, hs⟩ := site_of_tensorCopy (kind_of_fired hC hX he hσ fun κ h => by
    rw [hk] at h; cases κ <;> first | rfl | cases h)
  refine ⟨j, hs, ?_⟩
  by_contra hj
  exact tensorCopy_store_event hC hX he hσ hs (by omega) a sp hk

/-- **A tensor store** is fired at a tensor copy from `firstStoreCopy` on. -/
theorem tensorStore_site {a : Nat} {sp : TensorStore.Spec} (hk : e.kind = .tensorStore a sp) :
    ∃ j : Fin 258, d.site = .tensorCopy j ∧ firstStoreCopy ≤ j.val := by
  obtain ⟨j, hs⟩ := site_of_tensorCopy (kind_of_fired hC hX he hσ fun κ h => by
    rw [hk] at h; cases κ <;> first | rfl | cases h)
  refine ⟨j, hs, ?_⟩
  by_contra hj
  exact tensorCopy_load_event hC hX he hσ hs (by omega) a sp hk

/-! ### Program counters of the barrier and exit sites -/

/-- **At one of the nine `bar.sync 0` the event is the arrival at barrier 0** with no thread
count, and never undefined behaviour: the barrier is an immediate operand. (The tenth barrier,
at instruction 2913, takes its barrier and its count from registers: its event is a matter of
the phase's invariant.) -/
theorem bar0_event (hpc : d.site.pc ∈ Protocol.bar0Pcs) :
    e = ⟨d.site.pc, .bar 0 none .sync⟩ := by
  obtain ⟨t, ins, o, -, -, hc, hf⟩ := Frame.fired_site hC hX he hσ
  rw [← pcs_barSync0] at hpc
  obtain ⟨ins', hc', hq⟩ := mem_pcsWhere.mp hpc
  have hc0 : kernel.code[d.site.pc]? = some ins := hc
  obtain rfl : ins' = ins := Option.some.inj (hc'.symm.trans hc0)
  have hf0 : Fires d.site.pc (eventTmpl Assumptions.all L g t ins'.op) e o := hf
  cases hop : ins'.op <;> rw [hop] at hq hf0 <;> try cases hq
  rename_i a al
  cases a <;> try cases hq
  rename_i i
  obtain rfl : i = 0 := by simpa [isBarSync0] using hq
  exact hf0.1

/-- At a `bar.sync 0` the event is an arrival at barrier `id` exactly when `id = 0`. -/
theorem isBarId_bar0 (hpc : d.site.pc ∈ Protocol.bar0Pcs) (id : Nat) :
    Execution.isBarId id e = (0 == id) := by
  rw [bar0_event hC hX he hσ hpc]
  rfl

/-- **A barrier event is fired at a `bar` site, at sub-step 0, at one of the nine `bar.sync 0`
or at instruction 2913** (the named barrier of the tile loop). -/
theorem bar_site_pc {id : Nat} {c : Option Nat} {m : BarMode} (hk : e.kind = .bar id c m) :
    (∃ j, d.site = .bar j) ∧ d.site.sub = 0 ∧
      (d.site.pc ∈ Protocol.bar0Pcs ∨ d.site.pc = 2913) := by
  obtain ⟨j, hs⟩ := bar_site hC hX he hσ hk
  rw [hs]
  exact ⟨⟨j, rfl⟩, rfl, bar_pc j⟩

/-- **The exit is fired at the `exit` site, instruction 3835.** -/
theorem exit_site_pc (hk : e.kind = .exit) : d.site = .exit 0 ∧ d.site.pc = 3835 := by
  obtain ⟨j, hs⟩ := exit_site hC hX he hσ hk
  obtain rfl : j = 0 := Subsingleton.elim _ _
  rw [hs]
  exact ⟨rfl, rfl⟩

end

/-! ### In the shape of the first consumers -/

/-- **An event of kind shuffle is fired only at a shuffle site**: the statement `ShflSites L X`
of `Ref/Startup/Shfl.lean`, under the precondition. -/
theorem shfl_sites (hpre : Pre P L mem0) (hX : Consistent L kernel Assumptions.all mem0 X) :
    ∀ g k s pc md a b c v ok, g < L.threads →
      Frame.stateAt (code L) X g k = some (some s) →
      X.get (g, k) = some ⟨pc, .shfl md a b c v ok⟩ → ∃ j, s.site = .shfl j :=
  fun _ _ _ _ _ _ _ _ _ _ _ hσ he => shfl_site (sounds hpre) hX he hσ rfl

end PTX.Kernels.FlashKdaFwd.Proof.Ref

end
end

section

public section

/-! # Counts of a class of events do not change where no site can fire the class

Part of `Ref/Kinds.lean` (read its header first). A *class* of events is a Boolean predicate
`c : Event → Bool`; a contract counts it along a thread's trace as
`((X.tr g).take k).countP c` (the events of class `c` among the thread's first `k`).

* `FiredOnly c K`: events of class `c` are fired only at sites whose kind is in the list `K`.
  Proved for the classes the contracts count (`firedOnly_isBar`, `firedOnly_isBarId`,
  `firedOnly_okPoll`, `firedOnly_arrivesOn`, `firedOnly_issuesTo`, `firedOnly_isMatrix`,
  `firedOnly_isShfl`, `firedOnly_isTensorStore`, `firedOnly_isCommit`, `firedOnly_isExit`); for
  a class of your own, defined by a `match e.kind with`, the tactic `fired_only` proves it.
* `count_transport`: **the count of class `c` is the same at positions `j ≤ k` if, at every
  position `i` in between, the state before the thread's event `i` is followed and either the
  kind of its site is not in `K` or the event fired there is not of class `c`.** The second
  alternative is what a phase proves from its closed-form event shapes (the poll at this site
  is on another mbarrier; the tensor copy at this site completes on another mbarrier).
  `count_transport_of_state` is the same when a later state is known to be followed, which
  makes every earlier one followed (`followed_of_le`; no tracking hypothesis);
  `count_zero_of_state` is the case `j = 0`.
* The specializations, one per class: `count_isBar`, `count_isBarId`, `count_bar0Before`
  (the protocol layer's `bar0Before`), `count_okPoll`,
  `count_arrivesOn`, `count_issuesTo`, `count_isMatrix`, `count_isShfl`,
  `count_isTensorStore`, `count_isCommit`, `count_isExit`.
* For the second alternative: `okPoll_other`, `arrivesOn_other`, `issuesTo_other` (an event on
  mbarrier `m₁` is not of the class of another mbarrier `m₂`), `isTensorStore_load`,
  `issuesTo_store` (a tensor copy on the load side fires no tensor store, one on the store
  side no load issue, whatever the phase knows).
* `first_exit`: from a phase invariant in the form `phase_inv` gives it ("the invariant holds,
  or the exit condition held at an earlier position"), the first position at which the exit
  condition holds, with the invariant at every position before it. This is how "the state
  at every position in between is at a site of the phase" is obtained. -/

namespace PTX.Kernels.FlashKdaFwd.Proof.Ref
open PTX.V5.Domain (isCommit isTensorStore)
open PTX.V5 (okPoll arrivesOn arrivals)
open PTX PTX.Proof PTX.PCC
open PTX.Kernels.FlashKdaFwd PTX.Kernels.FlashKdaFwd.Proof.Thread

/-! ### Followed states, without tracking -/

section Frame
variable {K : Kernel} {A : List Assumption} {L : Launch} {C : (g : Nat) → PCC.Code K A L g}
  {X : Execution} {g k n : Nat}

/-- A machine that gave up has given up at every later position. -/
theorem stateAt_giveUp_mono (h : Frame.stateAt C X g k = some none) (hkn : k ≤ n) :
    Frame.stateAt C X g n = some none := by
  induction n with
  | zero => rwa [show k = 0 by omega] at h
  | succ n ih =>
    rcases Nat.eq_or_lt_of_le hkn with heq | hlt
    · rwa [← heq]
    have ih' := ih (by omega)
    by_cases hn : n < (X.tr g).length
    · obtain ⟨e, he⟩ : ∃ e, (X.tr g)[n]? = some e := ⟨_, List.getElem?_eq_getElem hn⟩
      rw [Frame.stateAt_succ he, ih']
      rfl
    · rw [Frame.stateAt_of_le (by omega)]
      rwa [Frame.stateAt_of_le (by omega)] at ih'

/-- **Before a followed state the machine is at a state**: a machine that stopped or gave up
stays so. No tracking hypothesis. -/
theorem followed_of_le {d : (C g).D} (hσ : Frame.stateAt C X g n = some (some d))
    (hk : k ≤ n) : ∃ d', Frame.stateAt C X g k = some (some d') := by
  cases h : Frame.stateAt C X g k with
  | none => rw [Frame.stateAt_none_mono h hk] at hσ; cases hσ
  | some σ =>
    cases σ with
    | none => rw [stateAt_giveUp_mono h hk] at hσ; cases hσ
    | some d' => exact ⟨d', rfl⟩

open Classical in
/-- **The first exit of a phase.** A phase invariant in the form of `phase_inv` (`I` holds, or
the exit condition `E` held at an earlier position) gives, at a followed state: `I` holds, or
`E` holds at a first position `j`, before which `I` holds at every followed state. -/
theorem first_exit {I E : Nat → (C g).D → Prop}
    (hinv : ∀ k s, k < (X.tr g).length → Frame.stateAt C X g k = some (some s) →
      I k s ∨ ∃ j ≤ k, ∃ s0, Frame.stateAt C X g j = some (some s0) ∧ E j s0)
    {s : (C g).D} (hk : k < (X.tr g).length) (hσ : Frame.stateAt C X g k = some (some s)) :
    I k s ∨ ∃ j ≤ k, ∃ s0, Frame.stateAt C X g j = some (some s0) ∧ E j s0 ∧
      ∀ i < j, ∀ si, Frame.stateAt C X g i = some (some si) → I i si := by
  rcases hinv k s hk hσ with h | hex
  · exact .inl h
  · have hex' : ∃ j, j ≤ k ∧ ∃ s0, Frame.stateAt C X g j = some (some s0) ∧ E j s0 := hex
    refine .inr ⟨Nat.find hex', (Nat.find_spec hex').1, ?_⟩
    obtain ⟨s0, h1, h2⟩ := (Nat.find_spec hex').2
    refine ⟨s0, h1, h2, fun i hi si hsi => ?_⟩
    have hjk := (Nat.find_spec hex').1
    rcases hinv i si (by omega) hsi with h | ⟨j', hj', s', h1', h2'⟩
    · exact h
    · exact absurd ⟨by omega, s', h1', h2'⟩ (Nat.find_min hex' (show j' < Nat.find hex' by omega))

end Frame

/-! ### Counts along a trace -/

/-- The count of a class over two prefixes of a list is the same if no element in between is
of the class. -/
theorem countP_take_eq (c : Event → Bool) {l : List Event} {j k : Nat} (hjk : j ≤ k)
    (h : ∀ i e, j ≤ i → i < k → l[i]? = some e → c e = false) :
    (l.take k).countP c = (l.take j).countP c := by
  induction k, hjk using Nat.le_induction with
  | base => rfl
  | succ k hk ih =>
    rw [← ih fun i e h1 h2 he => h i e h1 (by omega) he]
    cases he : l[k]? with
    | none =>
      have hl : l.length ≤ k := List.getElem?_eq_none_iff.mp he
      rw [List.take_of_length_le (by omega), List.take_of_length_le hl]
    | some e =>
      rw [Frame.countP_take_succ_ite c he, h k e hk (by omega) he]
      simp

/-- **Events of class `c` are fired only at sites whose kind is in `K`**: a kind of site that
can fire an event of the class is in the list. -/
@[expose]
def FiredOnly (c : Event → Bool) (K : List SiteKind) : Prop :=
  ∀ e κ, c e = true → firedAt e.kind κ = true → κ ∈ K

/-- `fired_only`: prove `FiredOnly c K` for a class `c` that is defined by a `match e.kind with`
(pass the names to unfold: `fired_only [isInit]`). It tries every kind of event and, for those
in the class, every kind of site. -/
syntax "fired_only" (" [" Lean.Parser.Tactic.simpLemma,* "]")? : tactic

macro_rules
  | `(tactic| fired_only) => `(tactic| fired_only [])
  | `(tactic| fired_only [$ls,*]) => `(tactic| (
      rintro ⟨pc, k⟩ κ hc hf
      cases k <;> first
        | (exfalso; revert hc; simp [$ls,*]; done)
        | (cases κ <;> first
            | (exfalso; revert hf; simp [PTX.Kernels.FlashKdaFwd.Proof.Ref.firedAt]; done)
            | decide)))

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution} {g : Nat}

section
variable (hC : ∀ g < L.threads, (code L g).Sound)
  (hX : Consistent L kernel Assumptions.all mem0 X)
include hC hX

/-- At a site whose kind cannot fire the class, the event is not of the class. -/
theorem not_class_of_kind {c : Event → Bool} {K : List SiteKind} (hK : FiredOnly c K)
    {k : Nat} {e : Event} {d : D} (he : X.get (g, k) = some e)
    (hσ : Frame.stateAt (code L) X g k = some (some d)) (hκ : d.site.kind ∉ K) :
    c e = false := by
  cases hc : c e
  · rfl
  · exact absurd (hK e _ hc (site_fires hC hX he hσ)) hκ

/-- **Count transport.** The number of events of class `c` among the thread's first `k` events
is the number among its first `j ≤ k` if, at every position `i` in between, the state before
the event is followed and either the kind of its site is not in `K` (the kinds of sites that
fire the class) or the event fired there is not of class `c`. -/
theorem count_transport {c : Event → Bool} {K : List SiteKind} (hK : FiredOnly c K)
    {j k : Nat} (hjk : j ≤ k)
    (h : ∀ i, j ≤ i → i < k → i < (X.tr g).length →
      ∃ d, Frame.stateAt (code L) X g i = some (some d) ∧
        (d.site.kind ∉ K ∨ ∀ e, X.get (g, i) = some e → c e = false)) :
    ((X.tr g).take k).countP c = ((X.tr g).take j).countP c := by
  refine countP_take_eq c hjk fun i e hji hik he => ?_
  obtain ⟨d, hσ, hd⟩ := h i hji hik (List.getElem?_eq_some_iff.mp he).1
  rcases hd with hκ | hc
  · exact not_class_of_kind hC hX hK he hσ hκ
  · exact hc e he

/-- **Count transport below a followed state.** As `count_transport`, when the state before
some event `n` with `k ≤ n + 1` is followed: every state before it is then followed, and the
condition is asked of the states. Typical uses: `n = k` (the state at the end of the stretch is
known), and `n + 1 = k` (the stretch ends with the thread's last event). -/
theorem count_transport_of_state {c : Event → Bool} {K : List SiteKind} (hK : FiredOnly c K)
    {j k n : Nat} {dn : D} (hjk : j ≤ k) (hn : Frame.stateAt (code L) X g n = some (some dn))
    (hkn : k ≤ n + 1)
    (h : ∀ i d, j ≤ i → i < k → Frame.stateAt (code L) X g i = some (some d) →
      d.site.kind ∉ K ∨ ∀ e, X.get (g, i) = some e → c e = false) :
    ((X.tr g).take k).countP c = ((X.tr g).take j).countP c := by
  refine count_transport hC hX hK hjk fun i hji hik _ => ?_
  obtain ⟨d, hσ⟩ := followed_of_le hn (show i ≤ n by omega)
  exact ⟨d, hσ, h i d hji hik hσ⟩

/-- **No event of the class before a followed state**: `count_transport_of_state` from the
start of the trace. -/
theorem count_zero_of_state {c : Event → Bool} {K : List SiteKind} (hK : FiredOnly c K)
    {k n : Nat} {dn : D} (hn : Frame.stateAt (code L) X g n = some (some dn)) (hkn : k ≤ n + 1)
    (h : ∀ i d, i < k → Frame.stateAt (code L) X g i = some (some d) →
      d.site.kind ∉ K ∨ ∀ e, X.get (g, i) = some e → c e = false) :
    ((X.tr g).take k).countP c = 0 := by
  rw [count_transport_of_state hC hX hK (Nat.zero_le k) hn hkn fun i d _ => h i d]
  rfl

end

/-! ### The classes the contracts count -/

/-- Whether an event is a thread's exit. -/
@[expose]
def isExit (e : Event) : Bool := match e.kind with
  | .exit => true
  | _ => false

/-- The kinds of sites that fire a matrix event: the second event of an `ldmatrix`, an `mma`, a
`movmatrix`, the first event of a `stmatrix`. -/
@[expose]
def matrixKinds : List SiteKind := [.matrixLoadMx, .warpMma, .matrixMove, .matrixStore]

/-- The kinds of sites that fire a memory read. -/
@[expose]
def readKinds : List SiteKind := [.load, .loadEl1, .loadEl2, .loadEl3, .matrixLoad]

/-- The kinds of sites that fire a memory write. -/
@[expose]
def writeKinds : List SiteKind := [.store, .matrixStoreWr]

theorem firedOnly_isBar : FiredOnly Execution.isBar [.bar] := by
  fired_only [Execution.isBar]

theorem firedOnly_isBarId (id : Nat) : FiredOnly (Execution.isBarId id) [.bar] := by
  fired_only [Execution.isBarId]

theorem firedOnly_okPoll (m : Loc) : FiredOnly (okPoll m) [.mbarWait] := by
  fired_only [okPoll, sourceWaitSuccess]

theorem firedOnly_arrivesOn (m : Loc) : FiredOnly (arrivesOn m) [.mbarArrive] := by
  fired_only [arrivesOn, sourceArrive]

theorem firedOnly_issuesTo (m : Loc) : FiredOnly (V5.Domain.issuesTo m) [.tensorCopy] := by
  fired_only [V5.Domain.issuesTo]

theorem firedOnly_isMatrix : FiredOnly isMatrix matrixKinds := by
  fired_only [isMatrix]

theorem firedOnly_isShfl : FiredOnly Execution.isShfl [.shfl] := by
  fired_only [Execution.isShfl]

theorem firedOnly_isTensorStore : FiredOnly isTensorStore [.tensorCopy] := by
  fired_only [isTensorStore]

theorem firedOnly_isCommit : FiredOnly isCommit [.bulkCommit] := by
  fired_only [isCommit]

theorem firedOnly_isExit : FiredOnly isExit [.exit] := by
  fired_only [isExit]

section
variable (hC : ∀ g < L.threads, (code L g).Sound)
  (hX : Consistent L kernel Assumptions.all mem0 X) {j k n : Nat} {dn : D} (hjk : j ≤ k)
  (hn : Frame.stateAt (code L) X g n = some (some dn)) (hkn : k ≤ n + 1)
include hC hX hjk hn hkn

/-- The barrier arrivals of a thread do not change where it is at no `bar` site. -/
theorem count_isBar
    (h : ∀ i d, j ≤ i → i < k → Frame.stateAt (code L) X g i = some (some d) →
      d.site.kind ∉ [SiteKind.bar] ∨ ∀ e, X.get (g, i) = some e → Execution.isBar e = false) :
    ((X.tr g).take k).countP Execution.isBar = ((X.tr g).take j).countP Execution.isBar :=
  count_transport_of_state hC hX firedOnly_isBar hjk hn hkn h

/-- The arrivals of a thread at barrier `id` do not change where it is at no `bar` site, or at
`bar` sites of another barrier. -/
theorem count_isBarId (id : Nat)
    (h : ∀ i d, j ≤ i → i < k → Frame.stateAt (code L) X g i = some (some d) →
      d.site.kind ∉ [SiteKind.bar] ∨
        ∀ e, X.get (g, i) = some e → Execution.isBarId id e = false) :
    ((X.tr g).take k).countP (Execution.isBarId id) =
      ((X.tr g).take j).countP (Execution.isBarId id) :=
  count_transport_of_state hC hX (firedOnly_isBarId id) hjk hn hkn h

/-- The same for the protocol layer's count of `bar.sync 0` (`Protocol.bar0Before`). At a
`bar.sync 0` site the class is decided by `isBarId_bar0`. -/
theorem count_bar0Before
    (h : ∀ i d, j ≤ i → i < k → Frame.stateAt (code L) X g i = some (some d) →
      d.site.kind ∉ [SiteKind.bar] ∨
        ∀ e, X.get (g, i) = some e → Execution.isBarId 0 e = false) :
    Protocol.bar0Before X (g, k) = Protocol.bar0Before X (g, j) :=
  count_transport_of_state hC hX (firedOnly_isBarId 0) hjk hn hkn h

/-- The successful polls of mbarrier `m` do not change where the thread is at no `mbarWait`
site, or at polls of another mbarrier. -/
theorem count_okPoll (m : Loc)
    (h : ∀ i d, j ≤ i → i < k → Frame.stateAt (code L) X g i = some (some d) →
      d.site.kind ∉ [SiteKind.mbarWait] ∨ ∀ e, X.get (g, i) = some e → okPoll m e = false) :
    okPolls m ((X.tr g).take k) = okPolls m ((X.tr g).take j) :=
  count_transport_of_state hC hX (firedOnly_okPoll m) hjk hn hkn h

/-- The arrivals on mbarrier `m` do not change where the thread is at no `mbarArrive` site, or
at arrivals on another mbarrier. -/
theorem count_arrivesOn (m : Loc)
    (h : ∀ i d, j ≤ i → i < k → Frame.stateAt (code L) X g i = some (some d) →
      d.site.kind ∉ [SiteKind.mbarArrive] ∨
        ∀ e, X.get (g, i) = some e → arrivesOn m e = false) :
    arrivals m ((X.tr g).take k) = arrivals m ((X.tr g).take j) :=
  count_transport_of_state hC hX (firedOnly_arrivesOn m) hjk hn hkn h

/-- The tensor loads that complete on mbarrier `m` do not change where the thread is at no
`tensorCopy` site, or at copies that complete elsewhere. -/
theorem count_issuesTo (m : Loc)
    (h : ∀ i d, j ≤ i → i < k → Frame.stateAt (code L) X g i = some (some d) →
      d.site.kind ∉ [SiteKind.tensorCopy] ∨
        ∀ e, X.get (g, i) = some e → V5.Domain.issuesTo m e = false) :
    ((X.tr g).take k).countP (V5.Domain.issuesTo m) =
      ((X.tr g).take j).countP (V5.Domain.issuesTo m) :=
  count_transport_of_state hC hX (firedOnly_issuesTo m) hjk hn hkn h

/-- The matrix events of a thread do not change where it is at no matrix site. -/
theorem count_isMatrix
    (h : ∀ i d, j ≤ i → i < k → Frame.stateAt (code L) X g i = some (some d) →
      d.site.kind ∉ matrixKinds ∨ ∀ e, X.get (g, i) = some e → isMatrix e = false) :
    ((X.tr g).take k).countP isMatrix = ((X.tr g).take j).countP isMatrix :=
  count_transport_of_state hC hX firedOnly_isMatrix hjk hn hkn h

/-- The shuffles of a thread do not change where it is at no `shfl` site. -/
theorem count_isShfl
    (h : ∀ i d, j ≤ i → i < k → Frame.stateAt (code L) X g i = some (some d) →
      d.site.kind ∉ [SiteKind.shfl] ∨ ∀ e, X.get (g, i) = some e → Execution.isShfl e = false) :
    ((X.tr g).take k).countP Execution.isShfl = ((X.tr g).take j).countP Execution.isShfl :=
  count_transport_of_state hC hX firedOnly_isShfl hjk hn hkn h

/-- The tensor stores of a thread do not change where it is at no `tensorCopy` site, or at
tensor loads. -/
theorem count_isTensorStore
    (h : ∀ i d, j ≤ i → i < k → Frame.stateAt (code L) X g i = some (some d) →
      d.site.kind ∉ [SiteKind.tensorCopy] ∨
        ∀ e, X.get (g, i) = some e → isTensorStore e = false) :
    ((X.tr g).take k).countP isTensorStore = ((X.tr g).take j).countP isTensorStore :=
  count_transport_of_state hC hX firedOnly_isTensorStore hjk hn hkn h

/-- The bulk-group commits of a thread do not change where it is at no `bulkCommit` site. -/
theorem count_isCommit
    (h : ∀ i d, j ≤ i → i < k → Frame.stateAt (code L) X g i = some (some d) →
      d.site.kind ∉ [SiteKind.bulkCommit] ∨ ∀ e, X.get (g, i) = some e → isCommit e = false) :
    ((X.tr g).take k).countP isCommit = ((X.tr g).take j).countP isCommit :=
  count_transport_of_state hC hX firedOnly_isCommit hjk hn hkn h

/-- A thread does not exit where it is not at the `exit` site. -/
theorem count_isExit
    (h : ∀ i d, j ≤ i → i < k → Frame.stateAt (code L) X g i = some (some d) →
      d.site.kind ∉ [SiteKind.exit] ∨ ∀ e, X.get (g, i) = some e → isExit e = false) :
    ((X.tr g).take k).countP isExit = ((X.tr g).take j).countP isExit :=
  count_transport_of_state hC hX firedOnly_isExit hjk hn hkn h

end

/-! ### Finer than the kind: the object an event names -/

/-- A poll of mbarrier `m₁` is no successful poll of another mbarrier. -/
theorem okPoll_other {e : Event} {m₁ m₂ : Loc} {p : Nat} {ok acq : Bool} {sc : MbarScope}
    (hk : e.kind = .wait m₁ p ok acq sc) (hne : m₁ ≠ m₂) : okPoll m₂ e = false := by
  obtain ⟨pc, kd⟩ := e
  obtain rfl : kd = .wait m₁ p ok acq sc := hk
  rw [V5.okPoll_wait rfl]
  simp [hne]

/-- An arrival on mbarrier `m₁` is no arrival on another mbarrier. -/
theorem arrivesOn_other {e : Event} {m₁ m₂ : Loc} {tx c : Nat} {rel : Bool} {sc : MbarScope}
    (hk : e.kind = .arrive m₁ tx c rel sc) (hne : m₁ ≠ m₂) : arrivesOn m₂ e = false := by
  obtain ⟨pc, kd⟩ := e
  obtain rfl : kd = .arrive m₁ tx c rel sc := hk
  rw [V5.arrivesOn_arrive rfl]
  simp [hne]

/-- A tensor load that completes on mbarrier `m₁` is no tensor load of another mbarrier. -/
theorem issuesTo_other {e : Event} {m : Loc} {a : Nat} {sp : TensorCopy.Spec}
    (hk : e.kind = .tensorIssue a sp) (hne : sp.mbar ≠ m) : V5.Domain.issuesTo m e = false := by
  obtain ⟨pc, kd⟩ := e
  obtain rfl : kd = .tensorIssue a sp := hk
  rw [V5.Domain.issuesTo_tensorIssue]
  simp [hne]

section
variable (hC : ∀ g < L.threads, (code L g).Sound)
  (hX : Consistent L kernel Assumptions.all mem0 X) {k : Nat} {e : Event} {d : D}
  (he : X.get (g, k) = some e) (hσ : Frame.stateAt (code L) X g k = some (some d))
include hC hX he hσ

/-- A tensor copy on the load side (before `firstStoreCopy`) fires no tensor store. -/
theorem isTensorStore_load {j : Fin 258} (hs : d.site = .tensorCopy j)
    (hj : j.val < firstStoreCopy) : isTensorStore e = false := by
  have h := tensorCopy_load_event hC hX he hσ hs hj
  obtain ⟨pc, kd⟩ := e
  cases kd <;> first | rfl | exact absurd rfl (h _ _)

/-- A tensor copy on the store side (from `firstStoreCopy` on) fires no tensor load issue. -/
theorem issuesTo_store {j : Fin 258} (hs : d.site = .tensorCopy j)
    (hj : firstStoreCopy ≤ j.val) (m : Loc) : V5.Domain.issuesTo m e = false := by
  have hn := tensorCopy_store_event hC hX he hσ hs hj
  cases e with
  | mk pc kind =>
    cases kind <;> first | rfl | exact (hn _ _ rfl).elim

end

end PTX.Kernels.FlashKdaFwd.Proof.Ref

end
end

section

public section

/-! # The class of an event is determined by the kind of the site it was fired at

The phases of the reference layer (`Proof/Ref/<Phase>/`) are written independently, each with
its own ledger: the classes of events it counts along a thread's trace. Joining two phases
needs facts about classes that a phase never counted ("the startup phase makes no matrix
event", "the epilogue makes no arrival"), and the layers above need to know at which site an
event of a given kind was fired. Both come from one fact, proved here once for the whole
program, and from nothing a phase has to prove:

    theorem site_fires (hC : ∀ g < L.threads, (code L g).Sound)
        (hX : Consistent L kernel Assumptions.all mem0 X) (he : X.get (g, k) = some e)
        (hσ : Frame.stateAt (code L) X g k = some (some d)) :
        firedAt e.kind d.site.kind = true

**Words.** A *site* is an instruction that fires an event; the thread machine (`Proof/Thread`)
names it `Site.bar j`, `Site.tensorCopy j`, … (`j` is the ordinal among the sites of its kind,
in program order). The *kind* of a site (`Site.kind : Site → SiteKind`) is that constructor
name. A state `d` of the machine is at the site `d.site`; `Frame.stateAt (code L) X g k` is the
state before the `k`-th event of thread `g`, and it is *followed* when it is `some (some d)`.
The *kind* of an event is the constructor of `e.kind` (`.bar`, `.wait`, `.rd`, …,
`Core/Data/Types.lean`). `firedAt k κ` is the table "an event of kind `k` can be fired at a
site of kind `κ`". A *class* of events is a Boolean predicate `c : Event → Bool` that a
contract counts as `((X.tr g).take k).countP c`, the events of the class among the first `k`
events of thread `g`. An *mbarrier* is a memory barrier object (`mbarrier.*` instructions); a
*poll* is an `mbarrier.try_wait`; *undefined behaviour* is an event of kind `.ub`, which any
site can fire and which is a thread's last event.

**The table `firedAt`** (`Kinds/Fires.lean`):

| kind of event | kinds of sites that fire it |
|---|---|
| `.bar` (a `bar.sync`) | `bar` |
| `.wait` (a poll) | `mbarWait` |
| `.arrive` | `mbarArrive` |
| `.mbInit` | `mbarInit` |
| `.fenceMbarInit` | `fenceMbarInit` |
| `.tensorIssue` (a tensor load) | `tensorCopy` (ordinal below `firstStoreCopy` = 226) |
| `.tensorStore` | `tensorCopy` (ordinal from 226 on) |
| `.matrix` | `matrixLoadMx`, `warpMma`, `matrixMove`, `matrixStore` |
| `.shfl`, `.elect`, `.exit` | `shfl`, `elect`, `exit` |
| `.fenceProxy`, `.bulkCommit`, `.bulkWait` | `fenceProxy`, `bulkCommit`, `bulkWait` |
| `.rd` (a memory read) | `load`, `loadEl1`, `loadEl2`, `loadEl3`, `matrixLoad` |
| `.wr` (a memory write) | `store`, `matrixStoreWr` |
| `.ub` | every kind (a `trap` site fires nothing else) |
| any other kind | none: the program fires no such event at a followed state |

An `ldmatrix` fires two events, the read of its row (site `matrixLoad j`) and then the matrix
event (site `matrixLoadMx j row`); a `stmatrix` the matrix event (`matrixStore j`) and then the
write (`matrixStoreWr j row`).

**Files.**

* `Kinds/Fires.lean` (generic, 3 s): `SiteKind`, `firedAt`, `opKind` (the kind of an
  instruction at a sub-step), `fires_opKind` (an event fired by an instruction of kind `κ` is
  of a kind that `κ` can fire; from the library's classification of event templates,
  `Lemmas/V5/Domain/Trace.lean`, and for the warp matrix instructions from their definition).
* `Kinds/Table.lean` (11 s): `Site.kind`, and `site_kind : kindAt s.sub s.pc = some s.kind`
  — the instruction at the program counter of every site is of the site's kind. One evaluated
  scan of the 3,836 instructions (`scan`), not a lookup per site.
* `Kinds/Event.lean` (2 s): `site_fires` and one lemma per kind of event.
* `Kinds/Count.lean` (4 s): the count transport.
* `Kinds/Examples.lean`: the worked examples below, against the startup phase.

## How to use it

Hypotheses everywhere: `hC : ∀ g < L.threads, (code L g).Sound` (under the precondition:
`sounds hpre`) and `hX : Consistent L kernel Assumptions.all mem0 X`. Tracking
(`Frame.Tracked`) is never assumed; where a state is needed it is a hypothesis
`hσ : Frame.stateAt (code L) X g k = some (some d)`.

**1. From an event to its site** (`Kinds/Event.lean`). With `he : X.get (g, k) = some e` and
`hσ`, and `hk` the kind of the event (`rfl` when the event is written out):

    bar_site hC hX he hσ hk          : ∃ j, d.site = .bar j
    bar_site_pc hC hX he hσ hk       : (∃ j, d.site = .bar j) ∧ d.site.sub = 0 ∧
                                         (d.site.pc ∈ Protocol.bar0Pcs ∨ d.site.pc = 2913)
    exit_site_pc hC hX he hσ hk      : d.site = .exit 0 ∧ d.site.pc = 3835
    bar0_event hC hX he hσ hpc       : e = ⟨d.site.pc, .bar 0 none .sync⟩
                                         (hpc : d.site.pc ∈ Protocol.bar0Pcs; the other way round)
    wait_site, arrive_site, mbInit_site, fenceMbarInit_site, shfl_site, elect_site,
    fenceProxy_site, bulkCommit_site, bulkWait_site                 (same shape)
    tensorIssue_site hC hX he hσ hk  : ∃ j : Fin 258, d.site = .tensorCopy j ∧ j.val < 226
    tensorStore_site hC hX he hσ hk  : ∃ j : Fin 258, d.site = .tensorCopy j ∧ 226 ≤ j.val
    matrix_site, rd_site, wr_site    : a disjunction over the kinds of the table
    matrix_site_ind hC hX he hσ hk (P := P) h1 h2 h3 h4 : P d.site

The `_ind` forms prove any property of the site from its four (five, two) cases; for a
classification of sites defined elsewhere this is one line, for example
`matrix_site_ind hC hX he hσ hk (P := fun s => siteCls s = .matrix) (fun _ _ => rfl)
(fun _ => rfl) (fun _ => rfl) (fun _ => rfl)`. `shfl_sites hpre hX` is the statement
`ShflSites L X` of the startup phase.

**2. A count that a phase did not put in its ledger** (`Kinds/Count.lean`). The count of a
class is the same at trace positions `j ≤ k` when no state in between is at a site that can
fire the class:

    count_isMatrix hC hX (hjk : j ≤ k) (hn : Frame.stateAt (code L) X g n = some (some dn))
        (hkn : k ≤ n + 1)
        (h : ∀ i d, j ≤ i → i < k → Frame.stateAt (code L) X g i = some (some d) →
          d.site.kind ∉ matrixKinds ∨ ∀ e, X.get (g, i) = some e → isMatrix e = false) :
        ((X.tr g).take k).countP isMatrix = ((X.tr g).take j).countP isMatrix

`hn` is a followed state at or after the stretch (usually `n = k`: the state at which the next
phase starts); it makes every earlier state followed (`followed_of_le`). The same for
`count_isBar`, `count_isBarId id`, `count_bar0Before`, `count_okPoll m`, `count_arrivesOn m`,
`count_issuesTo m`, `count_isShfl`, `count_isTensorStore`, `count_isCommit`, `count_isExit`;
for any class,
`count_transport_of_state hC hX hK …` with `hK : FiredOnly c K` (the tactic `fired_only [c]`
proves it for a class defined by a `match e.kind with`), `count_zero_of_state` from the start
of the trace, and `count_transport` when the states in between are given one by one.

A phase proves the premise `h` from its invariant in two steps (worked in
`Kinds/Examples.lean`, for the startup phase and matrix events):

    theorem pos_not_matrix (pos : Pos) : pos.site.kind ∉ matrixKinds := by
      cases pos <;> simp [Pos.site, Site.kind, matrixKinds]

    theorem startup_no_matrix … (hσ : Frame.stateAt (code L) X g k = some (some s))
        (hin : ∀ i < k, ∀ si, Frame.stateAt (code L) X g i = some (some si) → Inv P X g i si) :
        ((X.tr g).take k).countP isMatrix = 0 :=
      count_zero_of_state hC hX firedOnly_isMatrix hσ (Nat.le_succ k) fun i d hik hd => by
        obtain ⟨pos, hr, -⟩ := hin i hik d hd
        left
        rw [hr.site]
        exact pos_not_matrix pos

and the premise `hin` ("the states before `k` are in the phase") is what `first_exit` gives
from the phase's theorem at its first exit position: `first_exit (fun _ _ => <phase>_inv …) hk
hσ : I k s ∨ ∃ j ≤ k, ∃ s0, stateAt … j = some (some s0) ∧ E j s0 ∧ ∀ i < j, ∀ si, … → I i si`.

**3. Finer than the kind: counts per object.** An arrival, a poll or a tensor load names an
mbarrier, and a phase's closed-form event shape says which. Give the premise `h` in its second
form at those sites: the event fired there is not of the class. `okPoll_other`,
`arrivesOn_other`, `issuesTo_other` turn "the event is on mbarrier `m₁`" and `m₁ ≠ m₂` into
"it is not of the class of `m₂`"; `not_class_of_kind` settles the other sites. Example ("the
startup phase makes no successful poll of `Bar.loadEmpty st`", its one poll being on the state
barrier):

    count_zero_of_state (sounds hpre) hX (firedOnly_okPoll _) hσ (Nat.le_succ k)
      fun i d hik hd => .inr fun e he => by
        obtain ⟨pos, hr, hshape⟩ := hev i hik d e hd he   -- the phase's event shape
        by_cases hp : pos = .wait
        · subst hp
          obtain ⟨ok, rfl⟩ := hshape
          refine okPoll_other rfl fun h => ?_             -- two different offsets
          simp only [Bar.loc, Bar.off, hpre.sharedBase, Loc.mk.injEq, true_and] at h
          omega
        · refine not_class_of_kind (sounds hpre) hX (firedOnly_okPoll _) he hd ?_
          rw [hr.site]
          cases pos <;> simp [Pos.site, Site.kind] at hp ⊢

Free of any phase, from the code alone: a tensor copy on the load side fires no tensor store
and one on the store side no load issue (`isTensorStore_load`, `issuesTo_store`, by the ordinal
of the site); the event of each of the nine `bar.sync 0` is the arrival at barrier 0
(`bar0_event`), so `isBarId_bar0 hC hX he hσ hpc id : Execution.isBarId id e = (0 == id)` decides
the class "arrival at barrier `id`" there (the tenth barrier, at instruction 2913, has register
operands and is the business of its phase).

**For the assembly.** The count of a class at the end of a thread's trace is the sum over the
phases that count it; for every other phase use the transport between the phase's entry and
exit positions. With tracking and no undefined behaviour every position has a followed state
(`Frame.state_of_noUb`), so `count_transport` applies to any stretch. -/

end
end
