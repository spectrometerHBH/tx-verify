-- SPDX-License-Identifier: Apache-2.0
module

public import Lemmas.V5.Machine
public import Lemmas.Hw.Register.RegisterFrame
public import Lemmas.V5.Cert.SymExec
import Lemmas.V5.Cert.ShardLookup
public import Kernels.InklingRelDecode.Assumptions
public import Kernels.InklingRelDecode.Proof.Contracts

/-! ## Ref.Startup -/

section

public section

/-! # The startup of every thread: states and concrete states (pure V5)

Every thread of the CTA runs the same code from its first instruction to the branch on the warp
index. The ABI prefix (pc 0 to 10: the parameter words, `%tid.x`, `%p3 = tid < 32`, the shared
base) has no event. Then pc 11 is the guarded `tcgen05.alloc` (warp 0; lane 0 also stores the
allocated address, the instruction's second sub-step), pc 12 and 14 are `bar.sync 0`, pc 13 loads
the Tensor Memory base word, pc 15 is the guarded `tcgen05.relinquish_alloc_permit` and pc 17 the
shuffle of the warp index from lane 0. The branch on the received word reaches pc 27 (`enter .dp`,
after the parameter loads of pc 20 to 26) or pc 2337 (`enter .worker`, through pc 2331, 2332).

The states, the successor `succ`, the invariant `Inv` and the first state `init` are the legacy
startup's (`Proof/Startup/Machine.lean`), so the transition system is the same. The concrete state
of a state is the semantic predicate `AtD`: the site's pc and sub-step and explicit register
equalities; the registers are named by the destinations of their defining instructions in the
decoded program (`dstRegAt`). -/

namespace PTX.Kernels.InklingRelDecode.Proof.Ref.Startup
open PTX PTX.V5.Core
open PTX.Kernels.InklingRelDecode
open PTX.Kernels.InklingRelDecode.Proof.Startup (Entry Site)

noncomputable section

/-- The program counter of a role's first instruction. -/
@[expose] def Entry.pc : Entry → Nat
  | .dp => 27
  | .worker => 2337

/-- The program counter of a site. -/
@[expose] def Site.pc : Site → Nat
  | .alloc => 11
  | .allocWr => 11
  | .bar0 => 12
  | .ld0 => 13
  | .bar1 => 14
  | .relinq => 15
  | .shfl => 17
  | .enter r => Entry.pc r

/-- The allocation's address store is its instruction's second sub-step. -/
@[expose] def Site.sub : Site → Nat
  | .allocWr => 1
  | _ => 0

/-- A state: the site, the base word's number (`tm`, 0 for a value that is no 32-bit word), the
word the shuffle returned (`x`) and the base word register's value as the load returned it
(`w`). -/
structure D where
  site : Site
  tm : Nat := 0
  x : BitVec 64 := 0
  w : Value := b32 0

/-- The number a 32-bit word value holds. -/
@[expose] def word32 : Value → Option Nat
  | .bits 32 x => if x.toNat < 2 ^ 32 then some x.toNat else none
  | _ => none

/-- The role the branch on the received word reaches (`setp.lt.u32 %p4, %r4, 4`). -/
@[expose] def entryOf (x : BitVec 64) : Entry :=
  if compare .lt .u 32 (truncBits 32 x) (truncBits 32 (BitVec.ofInt 64 4)) then .dp
  else .worker

/-- The successor after event `e`. -/
@[expose] def succ (L : Launch) (g : Nat) (d : D) (e : Event) : Option (Option D) :=
  match d.site with
  | .alloc => some (some (if laneOf L g = 0 then { d with site := .allocWr }
      else { d with site := .bar0 }))
  | .allocWr => some (some { d with site := .bar0 })
  | .bar0 => some (some { d with site := .ld0 })
  | .ld0 =>
    match e.kind with
    | .rd _ bs =>
      match rebuild 3 bs with
      | .ok v =>
        match word32 v with
        | some n => some (some { d with site := .bar1, tm := n, w := v })
        | none => some (some { d with site := .bar1, tm := 0, w := v })
      | .error _ => none
    | _ => none
  | .bar1 => some (some (if g % L.block < 32 then { d with site := .relinq }
      else { d with site := .shfl }))
  | .relinq => some (some { d with site := .shfl })
  | .shfl =>
    match e.kind with
    | .shfl _ _ _ _ v _ =>
      match v with
      | .bits 32 x => some (some { d with site := .enter (entryOf x), x := x })
      | _ => some none
    | _ => none
  | .enter _ => none

/-- The role a state hands the thread to: the exits of the startup. -/
@[expose] def exit (d : D) : Option Entry :=
  match d.site with
  | .enter r => some r
  | _ => none

/-- The states of the allocation and the relinquish are states of warp 0. -/
@[expose] def Inv (L : Launch) (g : Nat) (d : D) : Prop :=
  (d.site = .alloc ∨ d.site = .allocWr ∨ d.site = .relinq) → g % L.block < 32

/-- The first state: the allocation on warp 0, the first barrier on the other warps. -/
@[expose] def init (L : Launch) (g : Nat) : D :=
  if g % L.block < 32 then ⟨.alloc, 0, 0, b32 0⟩ else ⟨.bar0, 0, 0, b32 0⟩

/-- The event-shape table of the startup. -/
@[expose] def Ev (L : Launch) (g : Nat) (d : D) (e : Event) : Prop :=
  match d.site with
  | .alloc => e = ⟨11, .tc (.resource .one (some ⟨.shared, g / L.block, L.sharedBase⟩)
      (.alloc 512))⟩
  | .allocWr => ∃ col, col < 2 ^ 16 ∧ e = ⟨11, .wr
      { loc := ⟨.shared, g / L.block, L.sharedBase⟩, size := 4 } (b32 col).toBytes⟩
  | .bar0 => e = ⟨12, .bar 0 none .sync⟩
  | .bar1 => e = ⟨14, .bar 0 none .sync⟩
  | .ld0 => ∃ ac bs, e = ⟨13, .rd ac bs⟩ ∧
      ac.loc = ⟨.shared, g / L.block, L.sharedBase⟩ ∧ ac.size = 4 ∧ ac.elem = 0
  | .relinq => e = ⟨15, .tc (.resource .one none .relinquish)⟩
  | .shfl => ∃ recv ok, e = ⟨17, .shfl .idx (b32 (g % L.block / 32)) 0 31 recv ok⟩
  | .enter _ => True

/-! ### Register anchors -/

/-- The first destination register of the instruction at `pc` of the decoded program. -/
@[expose] def dstRegAt (pc : Nat) : Nat :=
  match Decoded.kernel.code[pc]? with
  | some ins =>
    match ins.op with
    | .move m => match m.dsts with | some r :: _ => r | _ => 0
    | .int i => match i.dsts with | some r :: _ => r | _ => 0
    | .warp w => match w.dsts with | some r :: _ => r | _ => 0
    | .mem m => match m.dsts with | some r :: _ => r | _ => 0
    | .addr (.cvta _ _ _ d _) => d
    | _ => 0
  | none => 0

/-- `num_splits` (`ld.param.b32`, pc 0). -/
abbrev regSplits : Nat := dstRegAt 0
/-- The head columns (pc 1). -/
abbrev regHeadCols : Nat := dstRegAt 1
/-- The head rows (pc 2). -/
abbrev regHeadRows : Nat := dstRegAt 2
/-- The page rows (pc 3). -/
abbrev regPageRows : Nat := dstRegAt 3
/-- The block-table stride (pc 4). -/
abbrev regStrideBt : Nat := dstRegAt 4
/-- The block-table base (pc 5). -/
abbrev regBt : Nat := dstRegAt 5
/-- The generic address of the tensor map parameter (`cvta.param`, pc 7). -/
abbrev regKvDesc : Nat := dstRegAt 7
/-- `%tid.x` (pc 8). -/
abbrev regTid : Nat := dstRegAt 8
/-- `%p3 = tid < 32` (pc 9). -/
abbrev regP3 : Nat := dstRegAt 9
/-- The shared base (`mov.b32 _, global_smem`, pc 10). -/
abbrev regSmem : Nat := dstRegAt 10
/-- The Tensor Memory base word (the load of pc 13). -/
abbrev regTmem : Nat := dstRegAt (Site.pc .ld0)
/-- The warp index (`shr.u32`, pc 16). -/
abbrev regWarp : Nat := dstRegAt (Site.pc .shfl - 1)
/-- The received warp index (the shuffle of pc 17). -/
abbrev regRecv : Nat := dstRegAt (Site.pc .shfl)
/-- The relative-logit stride (pc 20). -/
abbrev regStrideRel : Nat := dstRegAt (Entry.pc .dp - 7)
/-- The Q stride (pc 21). -/
abbrev regStrideQ : Nat := dstRegAt (Entry.pc .dp - 6)
/-- The softmax scale's bits (pc 22). -/
abbrev regScale : Nat := dstRegAt (Entry.pc .dp - 5)
/-- `cu_seqlens_q` (pc 23). -/
abbrev regCu : Nat := dstRegAt (Entry.pc .dp - 4)
/-- `seqlen_k` (pc 24). -/
abbrev regSeq : Nat := dstRegAt (Entry.pc .dp - 3)
/-- The relative logits' base (pc 25). -/
abbrev regRel : Nat := dstRegAt (Entry.pc .dp - 2)
/-- The Q base (pc 26). -/
abbrev regQ : Nat := dstRegAt (Entry.pc .dp - 1)
/-- `num_splits << 7` (`shl.b32`, pc 2331). -/
abbrev regSplits128 : Nat := dstRegAt (Entry.pc .worker - 6)

/-! ### Concrete states -/

/-- The registers every state after the ABI prefix holds: `%p3`, `%tid.x`, the parameter words
the prefix loads, the tensor map's generic address and the shared base. -/
@[expose] def Common (Q : Params) (L : Launch) (g : Nat) (t : TState) : Prop :=
  t.regs regP3 = some (.pred (decide (g % L.block < 32))) ∧
  t.regs regTid = some (b32 (g % L.block)) ∧
  t.regs regSplits = some (b32 Q.splits) ∧
  t.regs regHeadCols = some (b32 Q.headCols) ∧
  t.regs regHeadRows = some (b32 Q.headRows) ∧
  t.regs regPageRows = some (b32 Q.pageRows) ∧
  t.regs regStrideBt = some (b32 Q.strideBt) ∧
  t.regs regBt = some (b64 Q.btBase) ∧
  t.regs regKvDesc = some (.ptr 64 true (.param (param "1")) 0) ∧
  t.regs regSmem = some (b32 L.sharedBase)

/-- The registers the parameter loads of pc 20 to 26 write: the default partition's first
values. -/
@[expose] def DpParams (Q : Params) (L : Launch) (t : TState) : Prop :=
  t.regs regStrideRel = some (b32 Q.strideRel) ∧
  t.regs regStrideQ = some (b32 Q.strideQ) ∧
  t.regs regScale = some (.bits 32 (truncBits 32 ((L.params (param "15")).getD 0))) ∧
  t.regs regCu = some (b64 Q.cuBase) ∧
  t.regs regSeq = some (b64 Q.seqBase) ∧
  t.regs regRel = some (b64 Q.relBase) ∧
  t.regs regQ = some (b64 Q.qBase)

/-- The registers a state names beyond `Common`: the base word from the load on, the warp index
from the shuffle on, and at the exits the received word and the role's first values. -/
@[expose] def Regs (Q : Params) (L : Launch) (g : Nat) (d : D) (t : TState) : Prop :=
  match d.site with
  | .alloc | .allocWr | .bar0 | .ld0 => True
  | .bar1 | .relinq => t.regs regTmem = some d.w
  | .shfl => t.regs regTmem = some d.w ∧ t.regs regWarp = some (b32 (g % L.block / 32))
  | .enter .dp =>
    t.regs regTmem = some d.w ∧ t.regs regWarp = some (b32 (g % L.block / 32)) ∧
      t.regs regRecv = some (.bits 32 d.x) ∧ DpParams Q L t
  | .enter .worker =>
    t.regs regTmem = some d.w ∧ t.regs regWarp = some (b32 (g % L.block / 32)) ∧
      t.regs regRecv = some (.bits 32 d.x) ∧
      t.regs regSplits128 = some (b32 (Q.splits * 128 % 2 ^ 32))

/-- **The concrete states of a startup state**: the site's pc and sub-step, no pending
accumulation or fault, and the registers of `Common` and `Regs`. -/
@[expose] def AtD (Q : Params) (L : Launch) (g : Nat) (d : D) (t : TState) : Prop :=
  t.pc = Site.pc d.site ∧ t.sub = Site.sub d.site ∧ t.acc = [] ∧ t.fault = none ∧
    Common Q L g t ∧ Regs Q L g d t

/-! ### The machine -/

/-- **The startup as a deferred V5 site machine**: the states, successors and invariant of
`Ref/Startup.lean`, the concrete states `AtD`; the guarded allocation and relinquish are taken on
warp 0. -/
@[expose, reducible] def machine (Q : Params) (L : Launch) (g : Nat) :
    V5.SiteMachine .inline kernel Assumptions.all L g where
  D := D
  init := init L g
  pc d := Site.pc d.site
  sub d := Site.sub d.site
  AtD := AtD Q L g
  atD_pc h := h.1
  atD_fault h := h.2.2.2.1
  guardOk _ gd := gd = none ∨ (gd = some (regP3, false) ∧ g % L.block < 32)
  guardOk_sound := by
    intro d t gd h hg
    rcases hg with rfl | ⟨rfl, hl⟩
    · rfl
    · have h3 : t.regs regP3 = some (.pred (decide (g % L.block < 32))) := h.2.2.2.2.1.1
      simp [guardHolds, readReg, h3, hl, bind, Except.bind, pure, Except.pure]
  inv := Inv L g
  next := succ L g

theorem atD_pc {Q : Params} {L : Launch} {g : Nat} {d : D} {t : TState}
    (h : AtD Q L g d t) : t.pc = Site.pc d.site := h.1

theorem atD_sub {Q : Params} {L : Launch} {g : Nat} {d : D} {t : TState}
    (h : AtD Q L g d t) : t.sub = Site.sub d.site := h.2.1

theorem atD_acc {Q : Params} {L : Launch} {g : Nat} {d : D} {t : TState}
    (h : AtD Q L g d t) : t.acc = [] := h.2.2.1

theorem atD_fault {Q : Params} {L : Launch} {g : Nat} {d : D} {t : TState}
    (h : AtD Q L g d t) : t.fault = none := h.2.2.2.1

/-- **The startup does not die on an event that is no undefined behaviour**: the event has its
site's shape, and the base word's load read the zero word. -/
theorem live_site {L : Launch} {g : Nat} {d : D} {v : Event} (hx : ∀ r, d.site ≠ .enter r)
    (hev : Ev L g d v)
    (base : d.site = .ld0 → ∀ ac bs, v = ⟨13, .rd ac bs⟩ → ac.loc = ⟨.shared, g / L.block,
      L.sharedBase⟩ → ac.size = 4 → bs = (b32 0).toBytes.map some) :
    succ L g d v ≠ none := by
  obtain ⟨s, tm, x, bw⟩ := d
  cases s with
  | alloc => simp [succ]
  | allocWr => simp [succ]
  | bar0 => simp [succ]
  | bar1 => simp [succ]
  | relinq => simp [succ]
  | ld0 =>
    simp only [Ev] at hev
    obtain ⟨ac, bs, rfl, hl, hsz, -⟩ := hev
    have hb := base rfl ac bs rfl hl hsz
    subst hb
    simp [succ, rebuild_b32]
    cases word32 (b32 0) <;> simp
  | shfl =>
    simp only [Ev] at hev
    obtain ⟨recv, ok, rfl⟩ := hev
    simp only [succ]
    split <;> simp_all
  | enter r => exact absurd rfl (hx r)

end

end PTX.Kernels.InklingRelDecode.Proof.Ref.Startup

end

end
