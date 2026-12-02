-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.FlashMlaSparseDecodeH64.Proof.Contracts
public import Kernels.FlashMlaSparseDecodeH64.Proof.Lib.Static
public import Kernels.FlashMlaSparseDecodeH64.Proof.Iface.Sync
public import Kernels.FlashMlaSparseDecodeH64.Proof.Cert.Regs
public import Kernels.FlashMlaSparseDecodeH64.Assumptions
public import Lemmas.V5.Machine

public section

/-! # The startup of every thread as a site machine

Every thread runs pcs 0 to 102. The ABI prefix (parameter pointers and launch registers, no
event) ends at the first shuffle (pc 6). Two full-warp shuffles from lane 0 follow: the
warpgroup index `tid >> 7` (`sh 0`, recorded as `x1`) and the warp index `tid >> 5` (`sh 1`,
recorded as `x2`). On warp 0 (`x2 = 0`) a first election lets one lane prefetch the three
tensor-map descriptors, a second lets one lane initialize the 23 mbarriers (`init n`, the
family `initFam n` of `Iface/Sync.lean`) and fence them (`fence`); the warp allocates Tensor
Memory (`alloc`; lane 0's store of the address is the instruction's second step, `allocSt`),
reads the allocated address back (`ld`), traps on a nonzero word (`trap`) and relinquishes the
allocation permit (`relinq`). Every thread meets the others at the CTA barrier (`bar`), and the
dispatch on `x1` reaches the `setmaxnreg` of warpgroup 0 (pc 103), 1 (1842) or 2 (2606)
(`enter r`, the fragment's exits).

A control machine: it follows every value an event returns. A shuffle records the word it
returns (a value that is not a 32-bit word is a pending fault), an election goes to both
outcomes, and the read-back goes to the relinquishment on a zero word and to the `trap` on any
other word (`afterLd`, the word Core's comparison reads from any value with a bit pattern); `trap`,
and the comparison's fault on a value without one, are undefined behaviour, the thread's last
event, after which the machine has no successor (`none`: a followed thread is not followed past
it). The
registers are the entry table (`Lib/Entry.lean`) and the startup's own terms (`values`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Startup
open PTX PTX.Proof
open PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Word

noncomputable section

/-- The first instruction of each warpgroup's code: its `setmaxnreg`. -/
@[expose]
def Target.pc : Target → Nat
  | .wg0 => 103 | .wg1 => 1842 | .wg2 => 2606

/-- The pcs of the 23 initializations. -/
@[expose]
def initPc (n : Fin 23) : Nat :=
  [39, 42, 44, 46, 48, 50, 52, 54, 56, 58, 60, 62, 64, 66, 68, 71, 74, 76, 78, 80, 82, 84,
    86].getD n.val 0

/-- The mbarrier family initialization `n` initializes, in program order. -/
abbrev initFam (n : Fin 23) : MbarFam := MbarFam.ofInit n

@[expose]
def Site.pc : Site → Nat
  | .sh j => [6, 9].getD j.val 0
  | .elect j => [16, 31].getD j.val 0
  | .init n => initPc n
  | .fence => 87
  | .alloc | .allocSt => 91
  | .ld => 92
  | .trap => 95
  | .relinq => 96
  | .bar => 97
  | .enter r => r.pc

/-- Lane 0's address store is `tcgen05.alloc`'s second step. -/
@[expose]
def Site.sub : Site → Nat
  | .allocSt => 1
  | _ => 0

/-- A state: the site and the two words the shuffles returned. -/
structure D where
  site : Site
  x1 : BitVec 64 := 0
  x2 : BitVec 64 := 0

/-! ### Transitions -/

/-- Follow a 32-bit word. -/
@[expose]
def word32 (v : Value) (f : BitVec 64 → D) : Option (Option D) :=
  match v with
  | .bits 32 x => some (some (f x))
  | _ => some none

/-- The state after the barrier: the dispatch's entry, the code's comparisons on `x1`. -/
@[expose]
def enterOf (d : D) : D :=
  if scmpi .eq .b d.x1 1 then { d with site := .enter .wg1 }
  else if scmpi .ne .b d.x1 0 then { d with site := .enter .wg2 }
  else { d with site := .enter .wg0 }

/-- The site after initialization `n`. -/
@[expose]
def initSucc (n : Fin 23) : Site :=
  if h : n.val + 1 < 23 then .init ⟨n.val + 1, h⟩ else .fence

/-- The word the comparison `setp.eq.b32` at pc 93 reads from the value the read-back rebuilds
to, before truncation to 32 bits: Core's `readBits` of a register reads an integer's bits and any
other value's bit pattern, and faults (`none`) on a pointer, a cache policy and a value without a
bit pattern. -/
@[expose]
def ldWord : Value → Option (BitVec 64)
  | .bits _ x => some x
  | .ptr .. | .policy => none
  | v => v.bitPattern.map (BitVec.ofNat 64)

/-- After the read-back of the allocated address (pcs 93–94): a zero word continues to the
relinquishment, any other word to the `trap`; a value the comparison cannot read faults at pc
93, undefined behaviour after which the machine has no successor (`none`). -/
@[expose]
def afterLd (d : D) (v : Value) : Option (Option D) :=
  match ldWord v with
  | some w =>
    if scmpi .eq .b w 0 then some (some { d with site := .relinq })
    else some (some { d with site := .trap })
  | none => none

/-- The successor after event `e`. -/
@[expose]
def succ (L : Launch) (g : Nat) (d : D) (e : Event) : Option (Option D) :=
  match d.site with
  | .sh j =>
    match e.kind with
    | .shfl _ _ _ _ v _ => word32 v fun x =>
      match j with
      | 0 => { d with site := .sh 1, x1 := x }
      | 1 => if scmpi .ne .b x 0 then { d with site := .bar, x2 := x }
        else { d with site := .elect 0, x2 := x }
    | _ => none
  | .elect j =>
    match e.kind with
    | .elect _ _ ld =>
      match j with
      | 0 => some (some { d with site := .elect 1 })
      | 1 => some (some (if PTX.laneOf (L := L) g = ld then { d with site := .init 0 }
          else { d with site := .alloc }))
    | _ => none
  | .init n => some (some { d with site := initSucc n })
  | .fence => some (some { d with site := .alloc })
  | .alloc => some (some (if PTX.laneOf (L := L) g = 0 then { d with site := .allocSt }
      else { d with site := .ld }))
  | .allocSt => some (some { d with site := .ld })
  | .ld =>
    match e.kind with
    | .rd _ bs =>
      match rebuild 3 bs with
      | .ok v => afterLd d v
      | .error _ => none
    | _ => none
  | .trap => none
  | .relinq => some (some { d with site := .bar })
  | .bar => some (some (enterOf d))
  | .enter _ => none

/-! ### Register values -/

/-- The registers the startup computes beyond the entry table: the recorded words, the election
masks and the mbarrier addresses and counts. -/
@[expose]
def values (L : Launch) (d : D) : List (Nat × Value) :=
  [(Regs.reg_shfl_0_dst, w32 d.x1), (Regs.reg_shfl_1_dst, w32 d.x2),
   (521, w32 (i32 0)),
   (Regs.reg_elect_0_val, w32 (i32 (-1))),
   (524, w32 (i32 0)),
   (Regs.reg_elect_1_val, w32 (i32 (-1))),
   (526, w32 (i32 128)), (528, w32 (i32 1)), (543, w32 (i32 32)), (545, w32 (i32 129)),
   (553, sb L 0), (Regs.reg_tc_0_val, w32 (i32 512)), (2880, w32 (BitVec.ofNat 64 4286578688)),
   (Regs.reg_mbarInit_0_addr, sb L 222768), (Regs.reg_mbarInit_1_addr, sb L 222776),
   (Regs.reg_mbarInit_2_addr, sb L 222784), (Regs.reg_mbarInit_3_addr, sb L 222792),
   (Regs.reg_mbarInit_4_addr, sb L 222808), (Regs.reg_mbarInit_5_addr, sb L 222824),
   (Regs.reg_mbarInit_6_addr, sb L 222904), (Regs.reg_mbarInit_7_addr, sb L 222920),
   (Regs.reg_mbarInit_8_addr, sb L 222936), (Regs.reg_mbarInit_9_addr, sb L 222800),
   (Regs.reg_mbarInit_10_addr, sb L 222816), (Regs.reg_mbarInit_11_addr, sb L 222832),
   (Regs.reg_mbarInit_12_addr, sb L 222912), (Regs.reg_mbarInit_13_addr, sb L 222928),
   (Regs.reg_mbarInit_14_addr, sb L 222944), (Regs.reg_mbarInit_15_addr, sb L 222840),
   (Regs.reg_mbarInit_16_addr, sb L 222872), (Regs.reg_mbarInit_17_addr, sb L 222848),
   (Regs.reg_mbarInit_18_addr, sb L 222880), (Regs.reg_mbarInit_19_addr, sb L 222856),
   (Regs.reg_mbarInit_20_addr, sb L 222888), (Regs.reg_mbarInit_21_addr, sb L 222864),
   (Regs.reg_mbarInit_22_addr, sb L 222896), (Regs.reg_tc_0_addr, sb L 222752)]

/-- The value of register `r` at state `d`: the startup's term, else the entry table's. -/
@[expose]
def valueOf (L : Launch) (g : Nat) (d : D) (r : Nat) : Value :=
  ((values L d).lookup r).getD (entryVal L g r)

/-- Registers set by the ABI prefix and the two warp shuffles. -/
abbrev warpRegs : List Nat :=
  [459, 460, 461, Regs.reg_shfl_0_dst, 463, Regs.reg_shfl_1_val, Regs.reg_shfl_1_dst, 466]

/-- Register operands kept between initialization sites. The shared base in register 553 is
also carried to the next address setup. -/
@[expose] def initCarryRegs : Nat → List Nat
  | 39 => [Regs.reg_mbarInit_0_val, Regs.reg_mbarInit_0_addr, 553]
  | 42 => [Regs.reg_mbarInit_0_val, Regs.reg_mbarInit_1_val,
    Regs.reg_mbarInit_1_addr, 553]
  | 44 => [Regs.reg_mbarInit_0_val, Regs.reg_mbarInit_1_val,
    Regs.reg_mbarInit_2_addr, 553]
  | 46 => [Regs.reg_mbarInit_0_val, Regs.reg_mbarInit_1_val,
    Regs.reg_mbarInit_3_addr, 553]
  | 48 => [Regs.reg_mbarInit_0_val, Regs.reg_mbarInit_1_val,
    Regs.reg_mbarInit_4_addr, 553]
  | 50 => [Regs.reg_mbarInit_0_val, Regs.reg_mbarInit_1_val,
    Regs.reg_mbarInit_5_addr, 553]
  | 52 => [Regs.reg_mbarInit_0_val, Regs.reg_mbarInit_1_val,
    Regs.reg_mbarInit_6_addr, 553]
  | 54 => [Regs.reg_mbarInit_0_val, Regs.reg_mbarInit_1_val,
    Regs.reg_mbarInit_7_addr, 553]
  | 56 => [Regs.reg_mbarInit_0_val, Regs.reg_mbarInit_1_val,
    Regs.reg_mbarInit_8_addr, 553]
  | 58 => [Regs.reg_mbarInit_0_val, Regs.reg_mbarInit_1_val,
    Regs.reg_mbarInit_9_addr, 553]
  | 60 => [Regs.reg_mbarInit_0_val, Regs.reg_mbarInit_1_val,
    Regs.reg_mbarInit_10_addr, 553]
  | 62 => [Regs.reg_mbarInit_0_val, Regs.reg_mbarInit_1_val,
    Regs.reg_mbarInit_11_addr, 553]
  | 64 => [Regs.reg_mbarInit_0_val, Regs.reg_mbarInit_1_val,
    Regs.reg_mbarInit_12_addr, 553]
  | 66 => [Regs.reg_mbarInit_0_val, Regs.reg_mbarInit_1_val,
    Regs.reg_mbarInit_13_addr, 553]
  | 68 => [Regs.reg_mbarInit_14_val, Regs.reg_mbarInit_14_addr, 553]
  | 71 => [Regs.reg_mbarInit_15_val, Regs.reg_mbarInit_15_addr, 553]
  | 74 => [Regs.reg_mbarInit_15_val, Regs.reg_mbarInit_16_val,
    Regs.reg_mbarInit_16_addr, 553]
  | 76 => [Regs.reg_mbarInit_15_val, Regs.reg_mbarInit_16_val,
    Regs.reg_mbarInit_17_addr, 553]
  | 78 => [Regs.reg_mbarInit_15_val, Regs.reg_mbarInit_16_val,
    Regs.reg_mbarInit_18_addr, 553]
  | 80 => [Regs.reg_mbarInit_15_val, Regs.reg_mbarInit_16_val,
    Regs.reg_mbarInit_19_addr, 553]
  | 82 => [Regs.reg_mbarInit_15_val, Regs.reg_mbarInit_16_val,
    Regs.reg_mbarInit_20_addr, 553]
  | 84 => [Regs.reg_mbarInit_15_val, Regs.reg_mbarInit_16_val,
    Regs.reg_mbarInit_21_addr, 553]
  | 86 => [Regs.reg_mbarInit_22_val, Regs.reg_mbarInit_22_addr, 553]
  | _ => []

/-- Register facts at startup sites, local dispatch branches and the three role handoffs. -/
@[expose] def liveAt (pc : Nat) : List Nat :=
  if pc = 1842 then [459, 460, 461, Regs.reg_shfl_1_val, 466, 2990, 2991]
  else if pc = 2606 then [460, 461, 463, 2991]
  else match pc with
  | 6 => [459, 460, 461, Regs.reg_shfl_0_val, 2990, 2991]
  | 9 => [459, 460, 461, Regs.reg_shfl_0_dst, 463, Regs.reg_shfl_1_val, 2990, 2991]
  | 12 => 4 :: (warpRegs ++ [2990, 2991])
  | 16 => warpRegs ++ [521, Regs.reg_elect_0_val, 2990, 2991]
  | 31 => warpRegs ++ [524, Regs.reg_elect_1_val, 2990, 2991]
  | 91 => warpRegs ++ [Regs.reg_tc_0_addr, Regs.reg_tc_0_val, 2990, 2991]
  | 99 => 8 :: (warpRegs ++ [2990, 2991])
  | 102 => [9, 459, 460, 461, 463, Regs.reg_shfl_1_dst, 466, 2880, 2990, 2991]
  | 103 => [459, 460, 461, 463, Regs.reg_shfl_1_dst, 466, 2880, 2990, 2991]
  | _ => warpRegs ++ initCarryRegs pc ++ [2990, 2991]

/-- The startup's site predicate and event successor. -/
@[expose, reducible]
def siteMachine (L : Launch) (g : Nat) :
    V5.SiteMachine .inline kernel Assumptions.all L g where
  D := D
  init := ⟨.sh 0, 0, 0⟩
  pc := (·.site.pc)
  sub := (·.site.sub)
  AtD d t := t.pc = d.site.pc ∧ t.sub = d.site.sub ∧ t.acc = [] ∧
    t.fault = none ∧ ∀ r ∈ liveAt d.site.pc, t.regs r = some (valueOf L g d r)
  atD_pc := fun h => h.1
  atD_fault := fun h => h.2.2.2.1
  guardOk_sound := by intro d t gd _ h; cases h; rfl
  inv := fun _ => True
  next := succ L g

/-- The exits: the states at a warpgroup's first instruction. -/
@[expose]
def exitOf (d : D) : Option Target :=
  match d.site with
  | .enter r => some r
  | _ => none

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Startup
