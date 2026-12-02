-- SPDX-License-Identifier: Apache-2.0
module

import Mathlib.Tactic.IntervalCases
import Tactics.KernelRfl
import Kernels.FlashMlaSparseDecodeH64.Proof.Cert.Shard4

public import Kernels.FlashMlaSparseDecodeH64.Assumptions
import Kernels.FlashMlaSparseDecodeH64.Proof.Cert.Regs
public import Kernels.FlashMlaSparseDecodeH64.Proof.Lib.Launch
public import Kernels.FlashMlaSparseDecodeH64.Proof.Lib.Static
public import Kernels.FlashMlaSparseDecodeH64.Proof.Lib.Index
public import Kernels.FlashMlaSparseDecodeH64.Proof.Lib.SharedAccess
public import Kernels.FlashMlaSparseDecodeH64.Proof.Lib.BarrierAddr
public import Lemmas.V5.Machine
public import Kernels.FlashMlaSparseDecodeH64.Proof.Iface.Gather
public import Kernels.FlashMlaSparseDecodeH64.Proof.Lib.Seg
import Kernels.FlashMlaSparseDecodeH64.Proof.Lib.CertLookup
public import Kernels.FlashMlaSparseDecodeH64.Proof.Lib.ControlPath
public import Kernels.FlashMlaSparseDecodeH64.Proof.Iface.Sync
public import Kernels.FlashMlaSparseDecodeH64.Proof.Iface.MemRows
import Kernels.FlashMlaSparseDecodeH64.Proof.Ref.ReturnV5
public import Lemmas.Hw.Tensor.TensorMulticast
import Lemmas.V5.SiteStep.Sync
import Kernels.FlashMlaSparseDecodeH64.Proof.Lib.TensorIssue
public import Lemmas.V5.ThreadKit
import Lemmas.Hw.Register.EventRegFrame

section

section

public section

/-! # The TMA warp as a control machine

Warp 5 of warpgroup 1 enters the role at its election (pc 2165). The lanes that lose the election
walk through the idle code's local prefix (pcs 2587–2595) to its first event
(`leave (idleFirst P L g)`, `Lib/Idle.lean`), where they are handed back to warpgroup 1 with the
idle code's register table. The elected lane reads the batch and the two length budgets from
`param_0` and returns for a CTA beyond the batch (`exit`); otherwise it reads the row's two
lengths where their pointers are set (`loadTopk`, `loadExtra`, `ld.global.nc`), waits on
`bar_q_utccp` (`qWait`) and on `bar_last_store_done` (`storeWait`), and, for a padded total of at
least 64, runs one loop over the row's 64-token blocks. Per block:

* the wait on the coordinate ring's `valid_coord_ready[slot]` (`coordWait`) and on the raw tile's
  `raw_free[buf]` (`rawWait`);
* the 16 shared loads of the slot's coordinate quadruples (`coord0 k` … `coord3 k`, four `b32`
  elements each)
  and the 16 four-row TMA gathers of 2,304 bytes each (`gather k`) naming `raw_ready[buf]`; the
  load of quadruple `k + 1` comes before the gather of quadruple `k`;
* the arrival on `raw_ready[buf]` with `expect_tx 36864` (`rawArrive`) and on
  `valid_coord_free[slot]` (`coordFree`).

Then the CTA barrier `barrier.sync 12, 384` (`outBar`) and the `ret` (`exit`).

The machine follows every outcome of the code: a failed poll stays, every branch is the code's
test on the recorded words. A length load whose value is not one 32-bit word stops it. The
coordinate words are data: in the code they feed only the coordinate operands of the gathers (no
branch, address or mbarrier operand reads them), so a coordinate element continues on any payload
(`rdAny`) and the coordinate registers' words are kept (`cp`, `cq`); with a payload that
is not a 32-bit word the gather may fault, which the UB-tolerant obligations accept. A state
records the two length words (`l0`, `l1`), the loop's registers (negative block counter `neg`,
block counter `cnt`, tile slot `buf`, ring slot `slot`, the two parity words `pf`, `pr`) and the
elements of the coordinate load that already fired (`ac`). The value table mirrors the code: each
register's entry is the code's term over the launch, the parameters and these fields. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Tma
open PTX PTX.Proof
open PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Word

noncomputable section

/-! ### Sites -/

inductive Site where
  | elect
  | loadTopk
  | loadExtra
  | qWait
  | storeWait
  | coordWait
  | rawWait
  /-- The four elements of the load of coordinate quadruple `k`. -/
  | coord0 (k : Fin 16)
  | coord1 (k : Fin 16)
  | coord2 (k : Fin 16)
  | coord3 (k : Fin 16)
  | gather (k : Fin 16)
  | rawArrive
  | coordFree
  | outBar
  | exit
  /-- An unelected lane at an event of the idle code: handed back to warpgroup 1. -/
  | leave (s : IdleSite)
  deriving DecidableEq

/-- The pc of the load of coordinate quadruple `k`. -/
@[expose]
def coordPc (k : Fin 16) : Nat :=
  if k.val = 0 then 2250 else if k.val = 1 then 2254 else 2254 + 3 * k.val

@[expose]
def Site.pc : Site → Nat
  | .elect => 2165
  | .loadTopk => 2181
  | .loadExtra => 2191
  | .qWait => 2205
  | .storeWait => 2209
  | .coordWait => 2234
  | .rawWait => 2245
  | .coord0 k | .coord1 k | .coord2 k | .coord3 k => coordPc k
  | .gather k => if k.val = 15 then 2303 else 2259 + 3 * k.val
  | .rawArrive => 2305
  | .coordFree => 2308
  | .outBar => 2330
  | .exit => 3611
  | .leave s => s.pc

/-- An element of a coordinate load is its instruction's `e`-th step. -/
@[expose]
def Site.sub : Site → Nat
  | .coord1 _ => 1
  | .coord2 _ => 2
  | .coord3 _ => 3
  | _ => 0

/-- The four words of a coordinate quadruple (the elements of its load). -/
structure Quad where
  w0 : Value := .pred false
  w1 : Value := .pred false
  w2 : Value := .pred false
  w3 : Value := .pred false

/-- The words of a quadruple, in order. -/
@[expose]
def Quad.list (q : Quad) : List Value := [q.w0, q.w1, q.w2, q.w3]

/-- A state: the site, the two lengths, the loop's registers and a coordinate load's elements. -/
structure D where
  site : Site
  l0 : BitVec 64 := 0
  l1 : BitVec 64 := 0
  /-- The negative block counter (`%r2964`). -/
  neg : BitVec 64 := 0
  /-- The block counter (`%r2965`). -/
  cnt : BitVec 64 := 0
  /-- The raw tile's slot (`%r2966`). -/
  buf : BitVec 64 := 0
  /-- The coordinate ring's slot (`%r2967`). -/
  slot : BitVec 64 := 0
  /-- The raw tile's parity word (`%rs454`). -/
  pf : BitVec 64 := 0
  /-- The coordinate ring's parity word (`%rs455`). -/
  pr : BitVec 64 := 0
  /-- The elements of the coordinate load that already fired (`w0` .. `w2`). -/
  ac : Quad := {}
  /-- The words of the last quadruple but one that was loaded (live until its gather). -/
  cp : Quad := {}
  /-- The words of the last quadruple that was loaded. -/
  cq : Quad := {}

/-! ### The code's terms -/

/-- `and.b16` with an immediate. -/
abbrev andi16 (x : BitVec 64) (n : Int) : BitVec 64 := truncBits 16 x &&& i16 n

/-- The padded length arithmetic (pcs 2183–2200): `pad64 a` (`%r486`), `max(64, pad64 a)`
(`%r487`), the padded total (`%r488`), the block count (`%r2964`'s negation) and the main
blocks (`%r489`). -/
abbrev padA (a : BitVec 64) : BitVec 64 :=
  andi (add32 (addi a 63) (shru (shrs (addi a 63) 31) 26)) (-64)
abbrev maxA (a : BitVec 64) : BitVec 64 := max32 (padA a) (i32 64)
abbrev padB (b : BitVec 64) : BitVec 64 :=
  andi (add32 (addi b 63) (shru (shrs (addi b 63) 31) 26)) (-64)
abbrev tot (a b : BitVec 64) : BitVec 64 :=
  add32 (add32 (addi b 63) (maxA a)) (sub32 (padB b) (addi b 63))
abbrev nblk (a b : BitVec 64) : BitVec 64 :=
  shrs (add32 (tot a b) (shru (shrs (tot a b) 31) 26)) 6
abbrev nmain (a : BitVec 64) : BitVec 64 := shru (maxA a) 6

section
variable (L : Launch) (d : D)

/-- The coordinate ring slot's barrier base `wksp + 8 * slot` (`%r777`). -/
abbrev ringB : BitVec 64 := add32 (sbw L) (shl d.slot 3)
/-- The tile slot's barrier base `wksp + 8 * buf` (`%r780`). -/
abbrev tileB : BitVec 64 := add32 (sbw L) (shl d.buf 3)
/-- The coordinate quadruples' base (`%r782`). -/
abbrev crdB : BitVec 64 := mad32 d.slot (i32 248) (ringB L d)
/-- The raw tile's base (`%r783`). -/
abbrev rawB : BitVec 64 := mad32 d.buf (i32 36856) (tileB L d)
/-- The loop's test of the main cache (`%p52`). -/
abbrev isMain : Bool := scmp .lt .u d.cnt (nmain d.l0)
end

/-- The registers of quadruple `k`'s four words. -/
@[expose]
def ldRegs : Nat → List Nat
  | 0 => [692, 693, 694, 695]
  | 1 => [698, 699, 700, 701]
  | 2 => [703, 704, 705, 706]
  | 3 => [708, 709, 710, 711]
  | 4 => [713, 714, 715, 716]
  | 5 => [718, 719, 720, 721]
  | 6 => [723, 724, 725, 726]
  | 7 => [728, 729, 730, 731]
  | 8 => [733, 734, 735, 736]
  | 9 => [738, 739, 740, 741]
  | 10 => [743, 744, 745, 746]
  | 11 => [748, 749, 750, 751]
  | 12 => [753, 754, 755, 756]
  | 13 => [758, 759, 760, 761]
  | 14 => [763, 764, 765, 766]
  | 15 => [768, 769, 770, 771]
  | _ => []

/-- The registers of the 16 coordinate quadruples. -/
@[expose]
def crdRegs : List Nat := (List.range 16).flatMap ldRegs

/-- The registers whose values the facts at `pc` name: the live ones, the coordinate words
among them (at the pcs from the second quadruple's load to the last gather, 2254-2303). -/
@[expose]
def tmaLive (pc : Nat) : List Nat := Regs.liveBefore pc

/-- The destination addresses of the 16 gathers: the raw tile's base plus 2304 bytes per gather
(`%r690`, `%r697`, ...). -/
@[expose]
def dstVals (b : BitVec 64) : List (Nat × Value) :=
  [(690, w32 (addi b 131072)), (697, w32 (addi b 133376)), (702, w32 (addi b 135680)),
   (707, w32 (addi b 137984)), (712, w32 (addi b 140288)), (717, w32 (addi b 142592)),
   (722, w32 (addi b 144896)), (727, w32 (addi b 147200)), (732, w32 (addi b 149504)),
   (737, w32 (addi b 151808)), (742, w32 (addi b 154112)), (747, w32 (addi b 156416)),
   (752, w32 (addi b 158720)), (757, w32 (addi b 161024)), (762, w32 (addi b 163328)),
   (767, w32 (addi b 165632))]

/-! ### Transitions -/

/-- After the two lengths (pcs 2192–2204): the wait on `bar_q_utccp`. -/
@[expose]
def lensD (d : D) (a b : BitVec 64) : D := { d with site := .qWait, l0 := a, l1 := b }

/-- After the first length `a` (pcs 2182–2190): the second length's load if its pointer is
set. -/
@[expose]
def afterTopk (P : Params) (d : D) (a : BitVec 64) : D :=
  if eqz64 (pw8 (P.extraTopkLenBase.getD 0)) then lensD d a d.l1
  else { d with site := .loadExtra, l0 := a }

/-- The elected lane after its parameters (pcs 2166–2178): the return for a CTA beyond the
batch, else the length loads the set pointers ask for. -/
@[expose]
def leadNext (P : Params) (L : Launch) (g : Nat) (d : D) : D :=
  if scmp .ge .s (r2W L g) (pw P.b) then
    { d with site := .exit, l0 := pw P.topk, l1 := pw P.extra_topk }
  else if eqz64 (pw8 (P.topkLenBase.getD 0)) then
    afterTopk P { d with l1 := pw P.extra_topk } (pw P.topk)
  else { d with site := .loadTopk, l0 := pw P.topk, l1 := pw P.extra_topk }

/-- The loop's entry after the set-up waits (pcs 2212–2224): the CTA barrier for a total below
64, else the first block with the counters, slots and parities at zero. -/
@[expose]
def loopEntry (d : D) : D :=
  if scmpi .lt .s (tot d.l0 d.l1) 64 then { d with site := .outBar }
  else
    { d with
      site := .coordWait, neg := neg32 (nblk d.l0 d.l1), cnt := i32 0, buf := i32 0,
      slot := i32 0, pf := i16 0, pr := i16 0 }

/-- The raw tile's parity word after a block (pcs 2309–2312). -/
abbrev pfNext (d : D) : BitVec 64 :=
  sel (PTX.compare .ne .b 16 (truncBits 16 (andi16 d.pf 255))
    (truncBits 16 (andi16 (truncBits 16 (r32 d.buf)) 255))) (i16 1) (i16 0)
/-- The coordinate ring's parity word after a block (pcs 2314–2317). -/
abbrev prNext (d : D) : BitVec 64 :=
  sel (PTX.compare .ne .b 16 (truncBits 16 (andi16 d.pr 255))
    (truncBits 16 (sel (scmpi .eq .b d.slot 3) (i16 1) (i16 0)))) (i16 1) (i16 0)
/-- The coordinate ring's next slot (pcs 2318–2323). -/
abbrev slotNext (s : BitVec 64) : BitVec 64 :=
  sub32 (addi s 1) (andi (add32 (addi s 1) (shru (shrs (addi s 1) 31) 30)) (-4))

/-- The end of a block (pcs 2309–2327): the next block or the CTA barrier. -/
@[expose]
def loopEnd (d : D) : D :=
  let d' := { d with
    pf := pfNext d, buf := andi (not32 d.buf) 1, pr := prNext d, slot := slotNext d.slot,
    cnt := addi d.cnt 1, neg := addi d.neg 1 }
  if scmpi .ne .b (addi d.neg 1) 0 then { d' with site := .coordWait }
  else { d' with site := .outBar }

/-- The site after the load of quadruple `k`: the second quadruple's load after the first, else
the gather of the quadruple before. -/
@[expose]
def afterCoord (k : Fin 16) : Site :=
  if k.val = 0 then .coord0 1 else .gather ⟨k.val - 1, by omega⟩

/-- The state after the fourth word `v` of quadruple `k`: its words are the last loaded, the
ones before them the last but one. -/
@[expose]
def afterQuad (d : D) (k : Fin 16) (v : Value) : D :=
  { d with site := afterCoord k, cp := d.cq, cq := { d.ac with w3 := v } }

@[simp] theorem afterQuad_site (d : D) (k : Fin 16) (v : Value) :
    (afterQuad d k v).site = afterCoord k := rfl

/-- The site after gather `k`: the load of quadruple `k + 2`, the last gather, or the arrival on
the raw tile's barrier. -/
@[expose]
def afterGather (k : Fin 16) : Site :=
  if k.val = 15 then .rawArrive else if k.val = 14 then .gather 15 else .coord0 (k + 2)

/-- Follow a 32-bit word. -/
@[expose]
def word32 (v : Value) (f : BitVec 64 → D) : Option (Option D) :=
  match v with
  | .bits 32 x => some (some (f x))
  | _ => some none

/-- A length load: a 32-bit word continues, any other value stops the machine. -/
@[expose]
def ncWord (e : Event) (f : BitVec 64 → D) : Option (Option D) :=
  match e.kind with
  | .nc _ bs =>
    match rebuild 3 bs with
    | .ok v => word32 v f
    | .error _ => none
  | _ => none

/-- A coordinate element: any payload continues (a payload that does not rebuild faults the
thread; the machine goes on with the default value). -/
@[expose]
def rdAny (e : Event) (f : Value → D) : Option (Option D) :=
  match e.kind with
  | .rd _ bs => some (some (f ((rebuild 3 bs).toOption.getD (.pred false))))
  | _ => none

/-- A poll: the successful one continues to `d'`, the failed one stays. -/
@[expose]
def poll (d : D) (e : Event) (d' : D) : Option (Option D) :=
  match e.kind with
  | .wait _ _ ok _ _ => some (some (if ok then d' else d))
  | _ => none

/-- The election: the elected lane continues with its parameters, the others leave. -/
@[expose]
def electNext (P : Params) (L : Launch) (g : Nat) (d : D) (e : Event) : Option (Option D) :=
  match e.kind with
  | .elect _ _ ld =>
    some (some (if PTX.laneOf L g = ld then leadNext P L g d
      else { d with site := .leave (idleFirst P L g) }))
  | _ => none

/-- The successor after event `e`. -/
@[expose]
def succ (P : Params) (L : Launch) (g : Nat) (d : D) (e : Event) : Option (Option D) :=
  match d.site with
  | .qWait => poll d e { d with site := .storeWait }
  | .elect => electNext P L g d e
  | .loadTopk => ncWord e fun x => afterTopk P d x
  | .loadExtra => ncWord e fun x => lensD d d.l0 x
  | .storeWait => poll d e (loopEntry d)
  | .coordWait => poll d e { d with site := .rawWait }
  | .rawWait => poll d e { d with site := .coord0 0 }
  | .coord0 k => rdAny e fun v => { d with site := .coord1 k, ac := { d.ac with w0 := v } }
  | .coord1 k => rdAny e fun v => { d with site := .coord2 k, ac := { d.ac with w1 := v } }
  | .coord2 k => rdAny e fun v => { d with site := .coord3 k, ac := { d.ac with w2 := v } }
  | .coord3 k => rdAny e (afterQuad d k)
  | .gather k => some (some { d with site := afterGather k })
  | .rawArrive => some (some { d with site := .coordFree })
  | .coordFree => some (some (loopEnd d))
  | .outBar => some (some { d with site := .exit })
  | .exit => none
  | .leave _ => some none

/-! ### Register values -/

section
variable (P : Params) (L : Launch) (g : Nat) (d : D)

/-- The launch registers the role keeps: `%ctaid.y` and the parameter pointers. -/
@[expose]
def valuesLaunch : List (Nat × Value) :=
  [(460, w32 (r2W L g)), (Regs.param1Base, .ptr 64 false (.param (param "1")) 0),
   (Regs.param0Base, .ptr 64 false (.param (param "0")) 0)]

/-- The registers of the election, the lengths and the set-up waits (pcs 2165–2224). -/
@[expose]
def valuesPre : List (Nat × Value) :=
  [(662, w32 (i32 0)), (Regs.reg_elect_7_val, w32 (i32 (-1))),
   (2962, w32 d.l0), (2963, w32 d.l1),
   (3007, .bits 64 (pw8 (P.topkLenBase.getD 0))),
   (3008, .bits 64 (pw8 (P.extraTopkLenBase.getD 0))),
   (3045, .bits 64 (add64 (pw8 (P.topkLenBase.getD 0)) (mulWide .u (r2W L g) 4))),
   (3047, .bits 64 (add64 (pw8 (P.extraTopkLenBase.getD 0)) (mulWide .u (r2W L g) 4))),
   (486, w32 (padA d.l0)), (487, w32 (maxA d.l0)), (488, w32 (tot d.l0 d.l1)),
   (680, w32 (sbw L)), (669, w32 (addi (sbw L) 222784)), (670, w32 (i32 0)),
   (671, w32 (i32 10000000)), (672, w32 (addi (sbw L) 222768)),
   (790, w32 (i32 12)), (791, w32 (i32 384))]

/-- The loop's registers. -/
@[expose]
def valuesLoop : List (Nat × Value) :=
  [(2964, w32 d.neg), (2965, w32 d.cnt), (2966, w32 d.buf), (2967, w32 d.slot),
   (489, w32 (nmain d.l0)), (Regs.tmaIsMain, .pred (isMain d)), (454, .bits 16 d.pf),
   (455, .bits 16 d.pr), (146, .bits 16 (andi16 d.pr 255)),
   (686, w32 (andi (zext16 d.pr) 255)), (776, w32 (sbw L)), (777, w32 (ringB L d)),
   (685, w32 (addi (ringB L d) 222840)), (687, w32 (i32 10000000)),
   (147, .bits 16 (andi16 d.pf 255)), (689, w32 (andi (zext16w (xor16 d.pf)) 255)),
   (780, w32 (tileB L d)), (781, w32 (not32 d.buf)), (688, w32 (addi (tileB L d) 222824)),
   (782, w32 (crdB L d)), (3051, .bits 64 (sel (isMain d) 768 896)),
   (783, w32 (rawB L d)), (696, w32 (addi (tileB L d) 222808)), (691, w32 (i32 0)),
   (Regs.tmaParam1, .ptr 64 true (.param (param "1")) 0),
   (3049, .bits 64 (BitVec.ofNat 64 (P.param1Base + (sel (isMain d) 768 896).toNat))),
   (3050, .bits 64 1364590687093260288), (772, w32 (i32 36864)),
   (773, w32 (addi (mad32 d.slot (i32 (-248)) (crdB L d)) 222872))]

/-- The registers at state `d`. -/
@[expose]
def values : List (Nat × Value) :=
  match d.site with
  | .leave _ => idleVals P L g
  | _ => dstVals (rawB L d) ++ valuesLoop P L d ++ valuesPre P L g d
end

/-- The quadruple that quadruple `j`'s registers hold at `d`: the last loaded (`cq`), but for the
one before it while its gather is to come (`cp`). -/
@[expose]
def crdSrc (d : D) (j : Nat) : Quad :=
  match d.site with
  | .gather k => if j = k.val ∧ k.val < 15 then d.cp else d.cq
  | _ => d.cq

/-- The quadruple and element a coordinate register holds (`ldRegs`): quadruple `0` in `692` ..
`695`, quadruple `j` in `698 + 5 (j - 1)` ..  `+ 3`. -/
@[expose]
def crdSlot (r : Nat) : Option (Nat × Nat) :=
  if 692 ≤ r ∧ r < 696 then some (0, r - 692)
  else if 698 ≤ r ∧ r < 773 ∧ (r - 698) % 5 < 4 then some (1 + (r - 698) / 5, (r - 698) % 5)
  else none

/-- The coordinate word register `r` holds at `d`. -/
@[expose]
def crdWord (d : D) (r : Nat) : Value :=
  match crdSlot r with
  | some (j, i) => (crdSrc d j).list.getD i (.pred false)
  | none => .pred false

/-- The value of register `r` at state `d`: the tables', else the coordinate word it holds. -/
@[expose]
def valueOf (P : Params) (L : Launch) (g : Nat) (d : D) (r : Nat) : Value :=
  ((values P L g d).lookup r).getD (((valuesLaunch L g).lookup r).getD (crdWord d r))

abbrev facts (P : Params) (L : Launch) (g : Nat) (d : D) : List (Nat × Value) :=
  factsFrom (tmaLive d.site.pc) (valueOf P L g d)

/-- Read a register listed in the site's facts. -/
theorem registerFact {R : Nat → Option Value} {live : List Nat} {val : Nat → Value}
    (h : Holds R (factsFrom live val)) {r : Nat} (hr : r ∈ live) :
    R r = some (val r) :=
  holds_mem h (List.mem_map.mpr ⟨r, hr, rfl⟩)

/-- **The hand-back's facts are the idle code's** at each of its events. -/
theorem facts_leave (P : Params) (L : Launch) (g : Nat) (d : D) (s : IdleSite)
    (hs : d.site = .leave s) : facts P L g d = idleEnd P L g s := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := d
  subst hs
  cases s <;> kernel_rfl

/-- The elements of a coordinate load that already fired, in order. -/
@[expose]
def accOf (d : D) : List Value :=
  match d.site with
  | .coord1 _ => [d.ac.w0]
  | .coord2 _ => [d.ac.w0, d.ac.w1]
  | .coord3 _ => [d.ac.w0, d.ac.w1, d.ac.w2]
  | _ => []

/-- The first state: the election. -/
@[expose]
def init : D := { site := .elect }

/-- The TMA warp's concrete site predicate and event successor. -/
@[expose, reducible]
def sites (P : Params) (L : Launch) (g : Nat) :
    V5.SiteMachine .deferred kernel Assumptions.all L g where
  D := D
  init := init
  pc := (·.site.pc)
  sub := (·.site.sub)
  acc := accOf
  AtD d t := t.pc = d.site.pc ∧ t.sub = d.site.sub ∧ t.acc = accOf d ∧
    t.fault = none ∧ Holds t.regs (facts P L g d)
  atD_pc h := h.1
  atD_fault h := h.2.2.2.1
  guardOk d := V5.Cert.SiteGuardTrue (facts P L g d)
  guardOk_sound ha hg := V5.guardHolds_of_facts ha.2.2.2.2 hg
  inv := fun _ => True
  next := succ P L g

/-- Every firing of the instruction at this site satisfies the event property. -/
@[expose]
def SiteFires (P : Params) (L : Launch) (g : Nat) (d : D) (Q : Event → Prop) : Prop :=
  ∀ {t : TState} {ins : Instr} {e : Event} {o : Option TState},
    (sites P L g).AtD d t → (sites P L g).inv d → kernel.code[d.site.pc]? = some ins →
    Fires d.site.pc (eventTmpl Assumptions.all L g t ins.op) e o → Q e

end

set_option hygiene false in
/-- `tma_state d`: the fields of state `d`, its site `s`. -/
macro "tma_state " d:ident : tactic => `(tactic|
  obtain ⟨s, l0, l1, neg, cnt, buf, slot, pf, pr, ac, cp, cq⟩ := $d)

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Tma

end

section

public section

/-! # The TMA warp's ledger classes

The definitions of `Tma/Ledger.lean` apart from its step facts (the glued machine's classes `Cls`
import only these): the gathers on each mbarrier, the mbarrier arrivals and successful polls on
each object, the coordinate reads, the named-barrier arrivals, the elections and undefined
behaviour, each at a pc of the role's code (`inRole`, pcs 2165–2330). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Tma
open PTX PTX.Proof

noncomputable section

/-- The event classes of the TMA warp's ledger. -/
inductive Cnt where
  /-- Tensor gathers issued on an mbarrier. -/
  | gather (l : Loc)
  /-- mbarrier arrivals on an object. -/
  | arrive (l : Loc)
  /-- Successful polls of an object. -/
  | acq (l : Loc)
  /-- Elements of the coordinate loads. -/
  | rd
  /-- Named-barrier arrivals on an id. -/
  | bar (id : Nat)
  /-- Elections. -/
  | elect
  /-- Undefined behaviour. -/
  | ub
  deriving DecidableEq, Repr

/-- An event at a pc of the TMA code. -/
@[expose]
def inRole (e : Event) : Bool := decide (2165 ≤ e.pc ∧ e.pc ≤ 2330)

/-- The class of an event's kind, if any (a failed poll and a length read are in none). -/
@[expose]
def kindOf (e : Event) : Option Cnt :=
  match e.kind with
  | .tensorIssue _ s => some (.gather s.mbar)
  | .arrive m .. => some (.arrive m)
  | .wait m _ true .. => some (.acq m)
  | .rd .. => some .rd
  | .bar i .. => some (.bar i)
  | .elect .. => some .elect
  | .ub _ => some .ub
  | _ => none

/-- **An event's classes**: the class of its kind, when it is at a pc of the TMA code. -/
@[expose]
def cls (c : Cnt) (e : Event) : Bool := inRole e && decide (kindOf e = some c)

/-- No class holds an event at a pc outside the TMA code. -/
theorem cls_outside {e : Event} (h : inRole e = false) (c : Cnt) : cls c e = false := by
  simp [cls, h]


end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Tma

end

section

public section

/-! # The TMA warp's events by state: the table

The event a state of the TMA warp fires is the event of its site (`Ev`): the election (full
mask), the two `.nc` length reads, the polls of `bar_q_utccp` and `bar_last_store_done` with
parity 0, per block the poll of `valid_coord_ready[slot]` with the ring's parity word and of
`raw_free[buf]` with the tile's flipped parity word, the coordinate reads (element `j` of
quadruple `k`: the `b32` word at the quadruples' base plus `coordOff k + 4 j`), the gathers on
`raw_ready[buf]`, the `expect_tx 36864` arrival on `raw_ready[buf]` and the arrival on
`valid_coord_free[slot]`, the barrier `12` of the whole CTA and the exit. An address-reading
event may instead fault (`ub`). The objects are the shared words of the registers (`smLoc`),
multiples of 8 whatever the slots (`Lib/Mod8.lean`). The obligations are `Shape*.lean`. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Tma
open PTX PTX.Proof
open PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Word

noncomputable section

/-- The shared words of the role's mbarriers (`%r669`, `%r672`, and the loop's `%r685`, `%r688`,
`%r696`, `%r773` of the slots). -/
abbrev qUtW (L : Launch) : BitVec 64 := addi (sbw L) 222784
abbrev lastW (L : Launch) : BitVec 64 := addi (sbw L) 222768
abbrev readyW (L : Launch) (d : D) : BitVec 64 := addi (ringB L d) 222840
abbrev freeW (L : Launch) (d : D) : BitVec 64 := addi (tileB L d) 222824
abbrev rawW (L : Launch) (d : D) : BitVec 64 := addi (tileB L d) 222808
abbrev cfreeW (L : Launch) (d : D) : BitVec 64 :=
  addi (mad32 d.slot (i32 (-248)) (crdB L d)) 222872
/-- The parity words of the two polls of a block (`%r686`, `%r689`). -/
abbrev prW (d : D) : BitVec 64 := andi (zext16 d.pr) 255
abbrev pfW (d : D) : BitVec 64 := andi (zext16w (xor16 d.pf)) 255

/-- The offset of coordinate quadruple `k` from the quadruples' base (`%r782`). -/
abbrev coordOff (k : Fin 16) : Int := 221728 + 16 * (k.val : Int)

/-- A poll of the word `x` with the parity of the word `q`, or undefined behaviour. -/
@[expose]
def Poll (L : Launch) (g : Nat) (x q : BitVec 64) (e : Event) : Prop :=
  (∃ ok, e.kind = .wait (smLoc L g x 0) ((truncBits 32 q).toNat % 2) ok true .cta) ∨
    ∃ f, e.kind = .ub f

/-- The event kind of each site. -/
@[expose]
def EvK (L : Launch) (g : Nat) (d : D) (e : Event) : Prop :=
  match d.site with
  | .elect => (∃ inst ld, e.kind = .elect (2 ^ 32 - 1) inst ld) ∨ ∃ f, e.kind = .ub f
  | .loadTopk | .loadExtra => (∃ a bs, e.kind = .nc a bs) ∨ ∃ f, e.kind = .ub f
  | .qWait => Poll L g (qUtW L) (i32 0) e
  | .storeWait => Poll L g (lastW L) (i32 0) e
  | .coordWait => Poll L g (readyW L d) (prW d) e
  | .rawWait => Poll L g (freeW L d) (pfW d) e
  | .coord0 k => RdAt L g (crdB L d) (coordOff k) 4 0 e
  | .coord1 k => RdAt L g (crdB L d) (coordOff k) 4 1 e
  | .coord2 k => RdAt L g (crdB L d) (coordOff k) 4 2 e
  | .coord3 k => RdAt L g (crdB L d) (coordOff k) 4 3 e
  | .gather _ =>
      (∃ a s, e.kind = .tensorIssue a s ∧ s.mbar = smLoc L g (rawW L d) 0) ∨ ∃ f, e.kind = .ub f
  | .rawArrive => e.kind = .arrive (smLoc L g (rawW L d) 0) 36864 1 true .cta
  | .coordFree => e.kind = .arrive (smLoc L g (cfreeW L d) 0) 0 1 true .cta
  | .outBar => e.kind = .bar 12 none .sync
  | .exit => e.kind = .exit
  | .leave _ => True

/-- **The event-shape table of the TMA warp**: the site's pc and kind. -/
@[expose]
def Ev (L : Launch) (g : Nat) (d : D) (e : Event) : Prop := e.pc = d.site.pc ∧ EvK L g d e

variable {P : Params} {L : Launch} {m : Mem0} {g : Nat}

/-- The ring's and the tile's bases are multiples of 8. -/
theorem m8_ringB (hp : Pre P L m) (d : D) : M8 (ringB L d) := m8_add32 (m8_sbw hp) (m8_shl3 _)
theorem m8_tileB (hp : Pre P L m) (d : D) : M8 (tileB L d) := m8_add32 (m8_sbw hp) (m8_shl3 _)

/-- An mbarrier word `x` that is a multiple of 8, at offset 0. -/
theorem al8 {x : BitVec 64} (h : M8 x) :
    (truncBits 32 (truncBits 32 x + BitVec.ofInt 64 0)).toNat % 8 = 0 :=
  wrap_aligned8 h (by decide)

set_option hygiene false in
/-- Open the shape obligation of a concrete site: the facts `hF`, the pc `hpc`, the instruction
by its lookup, and the table's row. -/
macro "tma_open" : tactic => `(tactic| (
  intro t ins e o hat _ hc hf
  obtain ⟨hpc, -, -, -, hF⟩ := hat
  try dsimp only [sites, facts, Site.pc, coordPc, Fin.isValue, Fin.val_zero,
    Fin.val_one, Fin.val_two] at hpc hc hF ⊢
  try simp only [Nat.reduceMul, Nat.reduceAdd, ↓reduceIte, Nat.reduceLT, Nat.reduceEqDiff,
    Fin.isValue, Fin.val_ofNat, Nat.reduceMod] at hpc hc hF ⊢
  obtain rfl := Option.some.inj (hc.symm.trans (by cert_code))
  try simp only [EvK, Poll]))

set_option hygiene false in
/-- `tma_open` keeping the sub-step `hsub` (the element of a coordinate load). -/
macro "tma_openS" : tactic => `(tactic| (
  intro t ins e o hat _ hc hf
  obtain ⟨hpc, hsub, -, -, hF⟩ := hat
  try dsimp only [sites, facts, Site.pc, Site.sub, coordPc, Fin.isValue,
    Fin.val_zero, Fin.val_one, Fin.val_two] at hpc hsub hc hF ⊢
  try simp only [Nat.reduceMul, Nat.reduceAdd, ↓reduceIte, Nat.reduceLT, Nat.reduceEqDiff,
    Fin.isValue, Fin.val_ofNat, Nat.reduceMod] at hpc hc hF ⊢
  obtain rfl := Option.some.inj (hc.symm.trans (by cert_code))
  try simp only [EvK]))

set_option hygiene false in
/-- A register's fact at an opened site. -/
macro "rg " r:num : term => `(registerFact hF (r := $r) (by decide))

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Tma

end

end

section

open scoped PTX.Kernels.FlashMlaSparseDecodeH64.Proof.CertLookup

section

public section

/-! # The `rd` class of the TMA role

The role's class `rd` is the coordinate reads `tmaRd` (a read at a pc of the role). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Tma
open PTX

/-- The `rd` class of the role is the TMA coordinate reads. -/
theorem cls_rd (e : Event) : cls .rd e = tmaRd e := by
  obtain ⟨pc, kd⟩ := e
  cases kd with
  | wait l q ok a sc => cases ok <;> simp [cls, kindOf, inRole, tmaRd]
  | _ => simp [cls, kindOf, inRole, tmaRd]

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Tma

end

section

public section

/-! # The TMA warp's step tactics

The role's scalar continuations use checked paths (`tma_seg`),
and the trivial invariant and guards. The control paths use the decoded instruction
certificates and the predicate established at each branch. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Tma
open PTX PTX.Proof

/-- The TMA warp's segments, closed by the table's terms. -/
macro "tma_seg" : tactic => `(tactic| (intro t h; cert_path_frame h))

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Tma

end

section

public section

/-! # The TMA warp's obligations at the two length loads

The row's two lengths, read by `ld.global.nc` where their pointers are set: a 32-bit word
continues, any other value stops the machine. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Tma
open PTX PTX.Proof

noncomputable section
set_option maxRecDepth 100000

variable {P : Params} {L : Launch} {g : Nat}

private theorem loadWordAt {d : D} {dst : BitVec 64 → D} {a : MemAccess}
    {r base width : Nat} {sp : Space}
    (hc : kernel.code[d.site.pc]? = some ⟨none, .mem a⟩) (hl : (Op.mem a).isLocal = false)
    (hru : a.rule = some .threadAccess) (hloc : a.locSpace? = some sp)
    (hb : a.addr.base = .reg base width) (hk : a.kind = .load) (hsem : a.sem = .weak)
    (hnc : a.nc = true) (hr : a.regs = [r]) (hsub : d.site.sub = 0) (hacc : accOf d = [])
    (hn : ∀ x bs, succ P L g d ⟨d.site.pc, .nc x bs⟩ = ncWordNext dst bs)
    (hfree : ∀ q ∈ facts P L g d, q.1 ≠ r)
    (hsub' : ∀ x, (dst x).site.sub = 0) (hacc' : ∀ x, accOf (dst x) = [])
    (hpath : ∀ x, ∃ n, Seg kernel Assumptions.all L g n (d.site.pc + 1)
      ((r, .bits 32 x) :: facts P L g d) (dst x).site.pc (facts P L g (dst x))) :
    (sites P L g).toInline.StepAt d :=
  strictWordSite (C := (sites P L g).toInline) hc hl trivial hru hloc hb hk hsem hnc hr
    hn hfree
    (fun _ ht => ⟨ht.1, ht.2.1.trans hsub, ht.2.2.1.trans hacc, ht.2.2.2⟩)
    (fun y _ ht => ⟨ht.1, ht.2.1.trans (hsub' y).symm, ht.2.2.1.trans (hacc' y).symm, ht.2.2.2⟩)
    (fun _ => trivial) hpath

private theorem tmaNcWord (pc : Nat) (x : Acc) (bs : List (Option Byte)) (dst : BitVec 64 → D) :
    ncWord ⟨pc, .nc x bs⟩ dst = ncWordNext dst bs := by
  symm
  unfold ncWordNext ncWord word32
  dsimp only
  rcases h : rebuild 3 bs with _ | v
  · rfl
  · dsimp only
    rcases v with ⟨n, x⟩ | _ <;> try rfl
    all_goals
      by_cases hn : n = 32
      · subst hn; rfl
      · simp [hn]

private abbrev topkUnset (P : Params) := eqz64 (pw8 (P.topkLenBase.getD 0))
private abbrev extraUnset (P : Params) := eqz64 (pw8 (P.extraTopkLenBase.getD 0))

private abbrev extraLengthTestReg : Nat := 50

private abbrev tmaParam1Base : Value := .ptr 64 false (.param (param "1")) 0

private abbrev extraLengthPointer (P : Params) : Value :=
  .bits 64 (pw8 (P.extraTopkLenBase.getD 0))

private abbrev readExtraInputs (P : Params) (L : Launch) (g : Nat) (d : D) :
    List (Nat × Value) :=
  [(460, w32 (r2W L g)), (2963, w32 d.l1), (2990, tmaParam1Base),
    (3008, extraLengthPointer P)]

private abbrev explicitExtraFacts (P : Params) (L : Launch) (g : Nat) (d : D) :
    List (Nat × Value) :=
  [(extraLengthTestReg, .pred (extraUnset P)), (460, w32 (r2W L g)), (486, w32 (padA d.l0)),
    (2963, w32 d.l1), (Regs.param1Base, tmaParam1Base), (3008, extraLengthPointer P)]

private abbrev extraFacts (P : Params) (L : Launch) (g : Nat) (d : D) :=
  (extraLengthTestReg, Value.pred (extraUnset P)) ::
    factsFrom ((Regs.liveBefore 2188).erase extraLengthTestReg)
    (valueOf P L g { d with site := .loadTopk })

private theorem extraFacts_eq (d : D) : extraFacts P L g d = explicitExtraFacts P L g d := rfl

private abbrev extraGuardFacts (P : Params) (L : Launch) (g : Nat) (d : D) (x : BitVec 64) :=
  (extraLengthTestReg, Value.pred (extraUnset P)) :: (2962, .bits 32 x) :: readExtraInputs P L g d

private abbrev extraPadSum (P : Params) (L : Launch) (g : Nat) (d : D) (x : BitVec 64) :=
  (665, w32 (Word.addi x 63)) :: extraGuardFacts P L g d x

private abbrev extraPadBias (P : Params) (L : Launch) (g : Nat) (d : D) (x : BitVec 64) :=
  (667, w32 (Word.shru (Word.shrs (Word.addi x 63) 31) 26)) :: extraPadSum P L g d x

private theorem certifyExtraGuard (d : D) (x : BitVec 64) :
    Seg kernel Assumptions.all L g 1 2182 ((2962, .bits 32 x) :: readExtraInputs P L g d)
      2183 (extraGuardFacts P L g d x) := by
  intro t ht
  cert_path ht

private theorem extraPadAdd (d : D) (x : BitVec 64) :
    Seg kernel Assumptions.all L g 1 2183 (extraGuardFacts P L g d x)
      2184 (extraPadSum P L g d x) := by
  intro t ht
  cert_path ht

private theorem extraPadShift (d : D) (x : BitVec 64) :
    Seg kernel Assumptions.all L g 2 2184 (extraPadSum P L g d x)
      2186 (extraPadBias P L g d x) := by
  intro t ht
  cert_path ht

private theorem extraPadMask (d : D) (x : BitVec 64) :
    Seg kernel Assumptions.all L g 2 2186 (extraPadBias P L g d x)
      2188 (extraFacts P L g { d with l0 := x }) := by
  rw [extraFacts_eq]
  intro t ht
  cert_path ht

private theorem extraPad (d : D) (x : BitVec 64) :
    Seg kernel Assumptions.all L g 6 2182 ((2962, .bits 32 x) :: readExtraInputs P L g d)
      2188 (extraFacts P L g { d with l0 := x }) :=
  (certifyExtraGuard d x).comp
    ((extraPadAdd d x).comp ((extraPadShift d x).comp (extraPadMask d x)))

private theorem topkExtraTest (d : D) (x : BitVec 64) :
    Seg kernel Assumptions.all L g 6 2182
      ((2962, .bits 32 x) :: facts P L g { d with site := .loadTopk })
      2188 (extraFacts P L g { d with l0 := x }) := by
  apply (extraPad d x).weaken_start
  intro R hR
  obtain ⟨hx, h460, h2963, h2990, h3008, -⟩ := hR
  exact ⟨hx, h460, h2963, h2990, h3008, trivial⟩

private theorem extraTruePath (d : D) (h : extraUnset P = true) :
    Seg kernel Assumptions.all L g 14 2188 (extraFacts P L g d) 2205
      (facts P L g { d with site := .qWait }) := by
  have hmem : (extraLengthTestReg, Value.pred true) ∈ extraFacts P L g d := by
    rw [← h]
    exact List.mem_cons_self
  have htail : Seg kernel Assumptions.all L g 13 2192 (extraFacts P L g d) 2205
      (facts P L g { d with site := .qWait }) := by
    intro t ht
    cert_path ht
  exact (exactBranch true (mla_code% 2188) bra_rule noSegments.segFreePc hmem).comp htail

private theorem extraFalsePath (d : D) (h : extraUnset P = false) :
    Seg kernel Assumptions.all L g 3 2188 (extraFacts P L g d) 2191
      (facts P L g { d with site := .loadExtra }) := by
  have hmem : (extraLengthTestReg, Value.pred false) ∈ extraFacts P L g d := by
    rw [← h]
    exact List.mem_cons_self
  have htail : Seg kernel Assumptions.all L g 2 2189 (extraFacts P L g d) 2191
      (facts P L g { d with site := .loadExtra }) := by
    intro t ht
    cert_path ht
  exact (exactBranch false (mla_code% 2188) bra_rule noSegments.segFreePc hmem).comp htail

theorem stepAt_loadTopk (d : D) (hs : d.site = .loadTopk) : (sites P L g).toInline.StepAt d := by
  tma_state d
  simp only at hs
  subst hs
  let src : D := ⟨.loadTopk, l0, l1, neg, cnt, buf, slot, pf, pr, ac, cp, cq⟩
  refine loadWordAt (d := src) (dst := afterTopk P src) Shard4.code_load_17
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ?_ (by fresh_fact) ?_ ?_ ?_
  · intro x bs
    exact tmaNcWord 2181 x bs _
  · intro x
    simp only [afterTopk]
    split <;> rfl
  · intro x
    simp only [afterTopk]
    split <;> rfl
  · intro x
    unfold afterTopk
    split <;> rename_i h
    · exact ⟨20, (topkExtraTest src x).comp (extraTruePath { src with l0 := x } h)⟩
    · exact ⟨9, (topkExtraTest src x).comp
        (extraFalsePath { src with l0 := x } (Bool.eq_false_iff.mpr h))⟩

theorem stepAt_loadExtra (d : D) (hs : d.site = .loadExtra) : (sites P L g).toInline.StepAt d := by
  tma_state d
  simp only at hs
  subst hs
  let dst := lensD ⟨.loadExtra, l0, l1, neg, cnt, buf, slot, pf, pr, ac, cp, cq⟩ l0
  refine loadWordAt (dst := dst) Shard4.code_load_18
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ?_ (by fresh_fact) (fun _ => rfl) (fun _ => rfl) ?_
  · intro x bs
    exact tmaNcWord 2191 x bs dst
  · intro x
    refine ⟨13, ?_⟩
    tma_seg

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Tma

end

section

public section

/-! # The TMA warp's reference invariant

The role's events follow one fixed order: the election, the successful polls of `bar_q_utccp` and
of `bar_last_store_done` (the prologue, places `Site.pro`), then per block `r` the successful
polls of `valid_coord_ready[r % 4]` and `raw_free[r % 2]`, the 64 coordinate reads interleaved
with the 16 gathers, the arrival on `raw_ready[r % 2]` and the arrival on `valid_coord_free[r % 4]`
(a block's place: its stage `Site.stage` among the four mbarrier events, the reads `Site.rdN`
and the gathers `Site.gN` before it), and the CTA barrier `12`. The ledger's counts at a state
are the counts of that order up to the state's place (`cntAt`), with the ring's uses
`ringUses S b r` of slot `b` among the first `r` blocks (`S = 4` for the coordinate ring, `2` for
the raw tile).

The loop's registers are block `r`'s words (`LoopOk`): the block counter is `r`, the tile slot
`r % 2`, the ring slot `r % 4`, the tile's parity word `r / 2 % 2`, the ring's `r / 4 % 2` and the
negative counter `r - R` modulo `2 ^ 32`, for the block count `R` of the two lengths (`rounds`).
Before undefined behaviour the counts are `cntAt` at the state's place (`Ref`). The objects are a
parameter of the counts (`Objs`), so no count lemma compares two locations. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Tma
open PTX PTX.Proof
open PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Word

noncomputable section

/-! ### The objects -/

section
variable (L : Launch) (g : Nat)

@[expose, irreducible] def qUtL : Loc := smLoc L g (qUtW L) 0
@[expose, irreducible] def lastL : Loc := smLoc L g (lastW L) 0
@[expose, irreducible] def readyL (b : Nat) : Loc :=
  smLoc L g (addi (add32 (sbw L) (shl (W b) 3)) 222840) 0
@[expose, irreducible] def freeL (b : Nat) : Loc :=
  smLoc L g (addi (add32 (sbw L) (shl (W b) 3)) 222824) 0
@[expose, irreducible] def rawL (b : Nat) : Loc :=
  smLoc L g (addi (add32 (sbw L) (shl (W b) 3)) 222808) 0
@[expose, irreducible] def cfreeL (b : Nat) : Loc :=
  smLoc L g (addi (mad32 (W b) (i32 (-248)) (mad32 (W b) (i32 248)
    (add32 (sbw L) (shl (W b) 3)))) 222872) 0
end

/-- The role's objects as parameters of the counts. -/
structure Objs where
  qUt : Loc
  last : Loc
  ready : Nat → Loc
  free : Nat → Loc
  raw : Nat → Loc
  cfree : Nat → Loc

/-- The launch's objects. -/
@[expose]
def objs (L : Launch) (g : Nat) : Objs :=
  ⟨qUtL L g, lastL L g, readyL L g, freeL L g, rawL L g, cfreeL L g⟩

/-! ### Places -/

/-- `1` when `p` holds. -/
abbrev ind (p : Prop) [Decidable p] : Nat := if p then 1 else 0

/-- The place of a site in the prologue: the prologue's events before it. -/
@[expose]
def Site.pro : Site → Nat
  | .elect => 0
  | .loadTopk | .loadExtra | .qWait | .leave _ => 1
  | .storeWait => 2
  | _ => 3

/-- A block's mbarrier events before a site: the ring's poll, the tile's poll, the tile's
arrival. -/
@[expose]
def Site.stage : Site → Nat
  | .rawWait => 1
  | .coord0 _ | .coord1 _ | .coord2 _ | .coord3 _ | .gather _ | .rawArrive => 2
  | .coordFree => 3
  | _ => 0

/-- A block's coordinate reads before a site. -/
@[expose]
def Site.rdN : Site → Nat
  | .coord0 k => 4 * k.val
  | .coord1 k => 4 * k.val + 1
  | .coord2 k => 4 * k.val + 2
  | .coord3 k => 4 * k.val + 3
  | .gather k => if k.val = 15 then 64 else 4 * k.val + 8
  | .rawArrive | .coordFree => 64
  | _ => 0

/-- A block's gathers before a site. -/
@[expose]
def Site.gN : Site → Nat
  | .coord0 k | .coord1 k | .coord2 k | .coord3 k => k.val - 1
  | .gather k => k.val
  | .rawArrive | .coordFree => 16
  | _ => 0

section
variable (O : Objs)

/-- The prologue's counts before place `j`. -/
@[expose]
def proCnt (j : Nat) : Cnt → Nat
  | .acq l => ind (l = O.qUt ∧ 2 ≤ j) + ind (l = O.last ∧ 3 ≤ j)
  | .elect => ind (1 ≤ j)
  | _ => 0

/-- The uses of slot `b` of a ring of `S` among blocks before block `r` at stage `i`, counting
block `r`'s from stage `k`. -/
@[expose]
def useAt (S b r i k : Nat) : Nat := ringUses S b r + ind (r % S = b ∧ k ≤ i)

/-- The blocks' counts before stage `i`, read `rd` and gather `gs` of block `r`. -/
@[expose]
def loopCnt (r i rd gs : Nat) : Cnt → Nat
  | .acq l =>
    ind (l = O.ready 0) * useAt 4 0 r i 1 + ind (l = O.ready 1) * useAt 4 1 r i 1 +
      ind (l = O.ready 2) * useAt 4 2 r i 1 + ind (l = O.ready 3) * useAt 4 3 r i 1 +
      ind (l = O.free 0) * useAt 2 0 r i 2 + ind (l = O.free 1) * useAt 2 1 r i 2
  | .arrive l =>
    ind (l = O.raw 0) * useAt 2 0 r i 3 + ind (l = O.raw 1) * useAt 2 1 r i 3 +
      ind (l = O.cfree 0) * ringUses 4 0 r + ind (l = O.cfree 1) * ringUses 4 1 r +
      ind (l = O.cfree 2) * ringUses 4 2 r + ind (l = O.cfree 3) * ringUses 4 3 r
  | .gather l =>
    ind (l = O.raw 0) * (16 * ringUses 2 0 r + ind (r % 2 = 0) * gs) +
      ind (l = O.raw 1) * (16 * ringUses 2 1 r + ind (r % 2 = 1) * gs)
  | .rd => 64 * r + rd
  | _ => 0

/-- **The counts at a place**: prologue place `j`, block `r` at stage `i` after `rd` reads and
`gs` gathers, and the CTA barrier when `fin`. -/
@[expose]
def cntAt (j r i rd gs : Nat) (fin : Bool) (c : Cnt) : Nat :=
  proCnt O j c + loopCnt O r i rd gs c + if fin then ind (c = .bar 12) else 0
end

/-! ### The block loop -/

/-- The blocks the two lengths give (none for a total below 64). -/
@[expose]
def rounds (l0 l1 : BitVec 64) : Nat :=
  if scmpi .lt .s (tot l0 l1) 64 then 0 else (nblk l0 l1).toNat

/-- The loop registers are block `r`'s words. -/
@[expose]
def LoopOk (d : D) : Prop :=
  let R := rounds d.l0 d.l1
  let r := d.cnt.toNat
  scmpi .lt .s (tot d.l0 d.l1) 64 = false ∧ 1 ≤ R ∧ R < 2 ^ 26 ∧ r < R ∧ d.cnt = W r ∧
    d.buf = W (r % 2) ∧ d.slot = W (r % 4) ∧ d.pf = W (r / 2 % 2) ∧ d.pr = W (r / 4 % 2) ∧
    d.neg = W ((2 ^ 32 - R + r) % 2 ^ 32)

/-- A loop site. -/
@[expose]
def Site.inLoop : Site → Bool
  | .coordWait | .rawWait | .coord0 _ | .coord1 _ | .coord2 _ | .coord3 _ | .gather _
  | .rawArrive | .coordFree => true
  | _ => false

/-- The role's place facts and counts at a state, before undefined behaviour. -/
@[expose]
def RefCore (L : Launch) (g : Nat) (d : D) (n : Cnt → Nat) : Prop :=
  match d.site with
  | .exit =>
    (∀ c, c ≠ .ub → n c = cntAt (objs L g) 1 0 0 0 0 false c) ∨
      ∀ c, c ≠ .ub → n c = cntAt (objs L g) 3 (rounds d.l0 d.l1) 0 0 0 true c
  | .outBar => ∀ c, c ≠ .ub → n c = cntAt (objs L g) 3 (rounds d.l0 d.l1) 0 0 0 false c
  | s => if s.inLoop then
      LoopOk d ∧ ∀ c, c ≠ .ub → n c = cntAt (objs L g) 3 d.cnt.toNat s.stage s.rdN s.gN false c
    else ∀ c, c ≠ .ub → n c = cntAt (objs L g) s.pro 0 0 0 0 false c

/-- **The TMA warp's reference invariant**: before undefined behaviour, the place facts and
counts. -/
@[expose]
def Ref (L : Launch) (g : Nat) (d : D) (n : Cnt → Nat) : Prop := n .ub = 0 → RefCore L g d n

/-- **The sites' launch facts**: a length load's pointer is set, and the hand-back state is the
idle code's first event. -/
@[expose]
def SiteOk (P : Params) (L : Launch) (g : Nat) (d : D) : Prop :=
  (d.site = .loadTopk → eqz64 (pw8 (P.topkLenBase.getD 0)) = false) ∧
    (d.site = .loadExtra → eqz64 (pw8 (P.extraTopkLenBase.getD 0)) = false) ∧
    ∀ s, d.site = .leave s → s = idleFirst P L g

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Tma

end

section

public section

/-! # The TMA warp's mbarrier words as the named objects

The role's objects (`objs`, `Tma/Ref.lean`) are the mbarriers of the families of
`Iface/Sync.lean` in the thread's CTA (`MbarRow.loc`): `bar_q_utccp`, `bar_last_store_done`,
and per slot `b` (the word `W b`) the ring's `coordReady b`, `coordFree b` and the tile's
`rawReady b`, `rawFree b`. The free word of the ring cancels the quadruples' offset
(`mad32 (W b) (-248)` after `mad32 (W b) 248`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Tma
open PTX PTX.Proof
open PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Word

noncomputable section

variable {P : Params} {L : Launch} {m : Mem0} {g : Nat}

/-- A 32-bit word names the shared object at its number. -/
theorem smLoc_W {x : Nat} (hx : x < 2 ^ 32) :
    smLoc L g (W x) 0 = ⟨.shared, g / L.block, x⟩ := by
  simp only [smLoc, W, truncBits, BitVec.toNat_ofNat, BitVec.toNat_add, BitVec.toNat_ofInt,
    Loc.mk.injEq, true_and]
  omega

/-- The shared base word. -/
theorem sbw_W (hp : Pre P L m) : sbw L = W L.sharedBase := by
  have h3 := sharedBase_lt hp
  apply BitVec.eq_of_toNat_eq
  simp only [sbw, W, truncBits, BitVec.toNat_ofNat]
  omega

/-- A slot's base word. -/
theorem slotB_W (hp : Pre P L m) {b : Nat} (hb : b < 4) :
    add32 (sbw L) (shl (W b) 3) = W (L.sharedBase + 8 * b) := by
  have h3 := sharedBase_lt hp
  rw [sbw_W hp, show (3 : Int) = ((3 : Nat) : Int) from rfl,
    shl_W (k := 3) (by decide) (by omega), add32_W (by omega)]
  congr 1
  omega

/-- A slot's word `c` bytes above the slot's base names the object at offset `c + 8 b`. -/
theorem smLoc_slot (hp : Pre P L m) {b : Nat} (hb : b < 4) {c : Nat} (hc : c ≤ 222920) :
    smLoc L g (addi (add32 (sbw L) (shl (W b) 3)) c) 0 =
      ⟨.shared, g / L.block, L.sharedBase + (c + 8 * b)⟩ := by
  have h3 := sharedBase_lt hp
  rw [slotB_W hp hb, addi_W (by omega) (by omega), smLoc_W (by omega)]
  congr 1
  omega

/-- `mad.lo` by `-248` after `mad.lo` by `248` on one slot word cancels. -/
theorem mad_cancel {b y : Nat} (hb : b < 4) (hy : y + 248 * b < 2 ^ 32) :
    mad32 (W b) (i32 (-248)) (mad32 (W b) (i32 248) (W y)) = W y := by
  have hn : i32 (-248) = W 4294967048 := by decide
  rw [hn, show (248 : Int) = ((248 : Nat) : Int) from rfl, i32_W (n := 248) (by decide),
    mad32_W (by omega) (by decide) (by omega)]
  apply BitVec.eq_of_toNat_eq
  interval_cases b <;>
    simp only [mad32, r32, truncBits, W, BitVec.toNat_ofNat, BitVec.toNat_mul,
      BitVec.toNat_add, Nat.reducePow, Nat.reduceMod, Nat.reduceMul, Nat.zero_mod, Nat.zero_mul,
      Nat.zero_add] <;> omega

/-- The ring's free word: the quadruples' offset cancels. -/
theorem smLoc_cfree (hp : Pre P L m) {b : Nat} (hb : b < 4) :
    smLoc L g (addi (mad32 (W b) (i32 (-248)) (mad32 (W b) (i32 248)
      (add32 (sbw L) (shl (W b) 3)))) 222872) 0 =
      ⟨.shared, g / L.block, L.sharedBase + (222872 + 8 * b)⟩ := by
  have h3 := sharedBase_lt hp
  rw [slotB_W hp hb, mad_cancel hb (by omega),
    show (222872 : Int) = ((222872 : Nat) : Int) from rfl,
    addi_W (n := 222872) (by decide) (by omega), smLoc_W (by omega)]
  congr 1
  omega

/-- A word `c` bytes above the shared base names the object at offset `c`. -/
theorem smLoc_base (hp : Pre P L m) {c : Nat} (hc : c ≤ 222944) :
    smLoc L g (addi (sbw L) c) 0 = ⟨.shared, g / L.block, L.sharedBase + c⟩ := by
  have h3 := sharedBase_lt hp
  rw [sbw_W hp, addi_W (by omega) (by omega), smLoc_W (by omega)]

theorem qUt_loc (hp : Pre P L m) : (objs L g).qUt = MbarRow.loc L g .qUtccp := by
  simp only [objs, qUtL, qUtW, MbarRow.loc, mbarLoc, MbarFam.off]
  exact smLoc_base hp (c := 222784) (by decide)

theorem last_loc (hp : Pre P L m) : (objs L g).last = MbarRow.loc L g .lastStoreDone := by
  simp only [objs, lastL, lastW, MbarRow.loc, mbarLoc, MbarFam.off]
  exact smLoc_base hp (c := 222768) (by decide)

theorem qUtW_loc (hp : Pre P L m) : smLoc L g (qUtW L) 0 = MbarRow.loc L g .qUtccp := by
  have h := qUt_loc hp (g := g)
  simp only [objs, qUtL] at h
  exact h

theorem lastW_loc (hp : Pre P L m) : smLoc L g (lastW L) 0 = MbarRow.loc L g .lastStoreDone := by
  have h := last_loc hp (g := g)
  simp only [objs, lastL] at h
  exact h

theorem ready_loc (hp : Pre P L m) (b : Fin 4) :
    (objs L g).ready b.val = MbarRow.loc L g (.coordReady b) := by
  simp only [objs, readyL, MbarRow.loc, mbarLoc, MbarFam.off]
  exact smLoc_slot hp b.isLt (by decide)

theorem free_loc (hp : Pre P L m) (b : Fin 2) :
    (objs L g).free b.val = MbarRow.loc L g (.rawFree b) := by
  simp only [objs, freeL, MbarRow.loc, mbarLoc, MbarFam.off]
  exact smLoc_slot hp (by omega) (by decide)

theorem raw_loc (hp : Pre P L m) (b : Fin 2) :
    (objs L g).raw b.val = MbarRow.loc L g (.rawReady b) := by
  simp only [objs, rawL, MbarRow.loc, mbarLoc, MbarFam.off]
  exact smLoc_slot hp (by omega) (by decide)

theorem cfree_loc (hp : Pre P L m) (b : Fin 4) :
    (objs L g).cfree b.val = MbarRow.loc L g (.coordFree b) := by
  simp only [objs, cfreeL, MbarRow.loc, mbarLoc, MbarFam.off]
  exact smLoc_cfree hp b.isLt

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Tma

end

section

public section

/-! # The coordinate words' places

The word of coordinate quadruple `q` of the TMA lane's slot `b < 4` is the workspace byte
`221728 + 256 b + 16 q` (`crd_loc`): the slot word is `W b`, so the quadruples' base is the
workspace byte `256 b` above the table. Shared by the memory row (`Tma/Export/Mem.lean`) and the
reads' uses (`Tma/Export/Use.lean`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Tma
open PTX PTX.Proof
open PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Word

variable {P : Params} {L : Launch} {m : Mem0}

/-- The word of coordinate quadruple `q` of slot `b` is the workspace byte
`221728 + 256 b + 16 q`. -/
theorem crd_loc (hp : Pre P L m) {g : Nat} {d : D} {b : Nat} (hb : b < 4)
    (hs : d.slot = W b) (q : Fin 16) :
    smLoc L g (crdB L d) (coordOff q) =
      wsLoc L (g / L.block) (221728 + 256 * b + 16 * q.val) := by
  have h3 := sharedBase_lt hp
  have hq := q.isLt
  simp only [crdB, ringB, hs]
  rw [slotB_W hp hb, show (248 : Int) = ((248 : Nat) : Int) from rfl,
    i32_W (n := 248) (by decide), mad32_W (by omega) (by decide) (by omega)]
  simp only [smLoc, wsLoc, coordOff, W, truncBits, BitVec.toNat_ofNat, BitVec.toNat_add,
    BitVec.toNat_ofInt, Loc.mk.injEq, true_and]
  omega

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Tma

end

section

public section

/-! # The TMA warp's length loads read the row's words

-- domain: consistent

The event a TMA state at a length load fires (`Tma.Nc`'s `tma_topk`, `tma_extra`) is the `.nc` read
of the four bytes of the row's word (`topk_read`, `extra_read`): the address the machine's
continuation does not state. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Tma
open PTX PTX.Proof
open PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Word

noncomputable section

variable {P : Params} {L : Launch} {m : Mem0} {g : Nat}
  {d : D} {t : TState} {ins : Instr} {e : Event} {o : Option TState}

/-- **The top-k length load reads the row's word.** -/
theorem topk_read (hp : Pre P L m) {x : Nat} (hx : P.topkLenBase = some x)
    (hs : d.site = .loadTopk) (hat : (sites P L g).AtD d t)
    (hc : kernel.code[(sites P L g).pc d]? = some ins)
    (hf : Fires ((sites P L g).pc d) (eventTmpl Assumptions.all L g t ins.op) e o) :
    ∃ bs, ReadsLaunchWord e (x + 4 * ctaidY L g) bs := by
  obtain ⟨-, hal, hrange⟩ := hp.topkLenAddressable x hx
  obtain ⟨hpc, hsub, -, -, hF⟩ := hat
  have hpd : (sites P L g).pc d = 2181 := by simp [hs, Site.pc]
  change t.pc = (sites P L g).pc d at hpc
  rw [hpd] at hpc hc hf
  have hreg := registerFact hF (r := 3045) (by rw [hs]; decide)
  simp only [valueOf, values, hs, hx, Option.getD_some, dstVals,
    valuesLoop, valuesPre] at hreg
  obtain rfl := Option.some.inj (hc.symm.trans Shard4.code_load_17)
  have hs0 : t.sub = 0 := by rw [hsub]; simp [hs, Site.sub]
  exact len_read hp hrange hal hpc hs0 hreg (by decide) hf

/-- **The extra length load reads the row's word.** -/
theorem extra_read (hp : Pre P L m) {x : Nat} (hx : P.extraTopkLenBase = some x)
    (hs : d.site = .loadExtra) (hat : (sites P L g).AtD d t)
    (hc : kernel.code[(sites P L g).pc d]? = some ins)
    (hf : Fires ((sites P L g).pc d) (eventTmpl Assumptions.all L g t ins.op) e o) :
    ∃ bs, ReadsLaunchWord e (x + 4 * ctaidY L g) bs := by
  obtain ⟨-, hal, hrange⟩ := hp.extraTopkLenAddressable x hx
  obtain ⟨hpc, hsub, -, -, hF⟩ := hat
  have hpd : (sites P L g).pc d = 2191 := by simp [hs, Site.pc]
  change t.pc = (sites P L g).pc d at hpc
  rw [hpd] at hpc hc hf
  have hreg := registerFact hF (r := 3047) (by rw [hs]; decide)
  simp only [valueOf, values, hs, hx, Option.getD_some, dstVals,
    valuesLoop, valuesPre] at hreg
  obtain rfl := Option.some.inj (hc.symm.trans Shard4.code_load_18)
  have hs0 : t.sub = 0 := by rw [hsub]; simp [hs, Site.sub]
  exact len_read hp hrange hal hpc hs0 hreg (by decide) hf

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Tma

end

section

public section

/-! # The TMA warp's two length loads read the row's lengths

-- domain: consistent

At a length load whose pointer is set (`SiteOk`), the state's event is the `.nc` read of the row's
four bytes (`len_read`, `Lib/LenRead.lean`); in a consistent execution it returns the row's length
word (`rebuild_topk`, `rebuild_extra`), so the machine continues with that word (`tma_topk`,
`tma_extra`): it never stops at a length load. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Tma
open PTX PTX.Proof
open PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Word

noncomputable section

variable {P : Params} {L : Launch} {m : Mem0} {g : Nat}

section
variable {X : Execution} {i : EvId} {d : D} {t : TState} {ins : Instr} {e : Event}
  {o : Option TState}
  (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X) (hget : X.get i = some e)
  (hok : SiteOk P L g d) (hat : (sites P L g).AtD d t)
  (hc : kernel.code[(sites P L g).pc d]? = some ins)
  (hf : Fires ((sites P L g).pc d) (eventTmpl Assumptions.all L g t ins.op) e o)
include hp hX hget hok hat hc hf

/-- **The top-k length load continues with the row's length.** -/
theorem tma_topk (hs : d.site = .loadTopk) :
    succ P L g d e = some (some (afterTopk P d (W (P.topkLen (ctaidY L g))))) := by
  obtain ⟨x, hx⟩ := len_ptr (hok.1 hs)
  obtain ⟨bs, hk, hpcE⟩ := topk_read hp hx hs hat hc hf
  have hr := rebuild_topk hp hX (ctaid_lt hp g).2 hx hget ⟨hk, hpcE⟩
  simp [succ, hs, ncWord, hk, hr, word32, b32, W]

/-- **The extra length load continues with the row's length.** -/
theorem tma_extra (hs : d.site = .loadExtra) :
    succ P L g d e = some (some (lensD d d.l0 (W (P.extraTopkLen (ctaidY L g))))) := by
  obtain ⟨x, hx⟩ := len_ptr (hok.2.1 hs)
  obtain ⟨bs, hk, hpcE⟩ := extra_read hp hx hs hat hc hf
  have hr := rebuild_extra hp hX (ctaid_lt hp g).2 hx hget ⟨hk, hpcE⟩
  simp [succ, hs, ncWord, hk, hr, word32, b32, W]

end

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Tma

end

section

public section

/-! # The TMA warp's shape obligations: election, lengths, polls, barrier

One declaration per site: the election with the full mask, the two `.nc` length reads, the four
polls (parity 0 for the set-up waits; the ring's and the tile's parity words in a block), the CTA
barrier `12` of 384 threads, the exit and the hand-back. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Tma
open PTX PTX.Proof

noncomputable section
set_option maxRecDepth 100000

variable {P : Params} {L : Launch} {m : Mem0} {g : Nat}

private theorem elect_fired {t : TState} {ins : Instr} {e : Event} {o : Option TState}
    (hc : kernel.code[Shard4.pc_elect_7]? = some ins)
    (hr : t.regs Regs.reg_elect_7_val = some (w32 (Word.i32 (-1))))
    (hf : Fires Shard4.pc_elect_7 (eventTmpl Assumptions.all L g t ins.op) e o) :
    ∃ inst ld, e = ⟨Shard4.pc_elect_7, .elect 4294967295 inst ld⟩ ∧
      o = some (PTX.next (setReg
        (setReg t Regs.reg_elect_7_dst0 (.bits 32 (BitVec.ofNat 64 ld)))
        Regs.reg_elect_7_dst1 (.pred (PTX.laneOf L g == ld)))) := by
  have hm := PTX.V5.Core.readBits_b32 (L := L) (g := g) (a := 4294967295) hr (by decide)
  have hmem : electMember (BitVec.ofNat 64 4294967295).toNat (PTX.laneOf L g) :=
    PTX.V5.Core.electMember_full (Nat.mod_lt _ (by decide))
  exact PTX.V5.site_elect hc Shard4.code_elect_7 hm hmem hf

theorem shapeAt_elect (d : D) (hs : d.site = .elect) : SiteFires P L g d (EvK L g d) := by
  tma_state d
  cases hs
  intro t ins e o hat _ hc hf
  have hr := registerFact hat.2.2.2.2 (r := Regs.reg_elect_7_val)
    (show Regs.reg_elect_7_val ∈ tmaLive Shard4.pc_elect_7 by decide)
  obtain ⟨inst, ld, rfl, _⟩ := elect_fired hc hr hf
  exact .inl ⟨inst, ld, rfl⟩

theorem shapeAt_lens (d : D) (hs : d.site = .loadTopk ∨ d.site = .loadExtra) :
    SiteFires P L g d (EvK L g d) := by
  tma_state d
  rcases hs with hs | hs <;> cases hs <;> tma_open <;> exact ncLoad_event hf

theorem shapeAt_qWait (d : D) (hs : d.site = .qWait) : SiteFires P L g d (EvK L g d) := by
  tma_state d
  cases hs
  tma_open
  exact (pollAtWord (by rw [hpc]; decide) (rg 669) (rg 670) hf).imp id
    fun ⟨f, he, _⟩ => ⟨f, he⟩

theorem shapeAt_storeWait (d : D) (hs : d.site = .storeWait) :
    SiteFires P L g d (EvK L g d) := by
  tma_state d
  cases hs
  tma_open
  exact (pollAtWord (by rw [hpc]; decide) (rg 672) (rg 670) hf).imp id
    fun ⟨f, he, _⟩ => ⟨f, he⟩

theorem shapeAt_coordWait (d : D) (hs : d.site = .coordWait) :
    SiteFires P L g d (EvK L g d) := by
  tma_state d
  cases hs
  tma_open
  exact (pollAtWord (by rw [hpc]; decide) (rg 685) (rg 686) hf).imp id
    fun ⟨f, he, _⟩ => ⟨f, he⟩

theorem shapeAt_rawWait (d : D) (hs : d.site = .rawWait) : SiteFires P L g d (EvK L g d) := by
  tma_state d
  cases hs
  tma_open
  exact (pollAtWord (by rw [hpc]; decide) (rg 688) (rg 689) hf).imp id
    fun ⟨f, he, _⟩ => ⟨f, he⟩

theorem shapeAt_outBar (hp : Pre P L m) (d : D) (hs : d.site = .outBar) :
    SiteFires P L g d (EvK L g d) := by
  tma_state d
  cases hs
  intro t ins e o hat _ hc hf
  have hid : t.regs 790 = some (.bits 32 12) :=
    holds_mem hat.2.2.2.2 (mem_factsFrom (show 790 ∈ tmaLive 2330 by decide +kernel))
  have hn : t.regs 791 = some (.bits 32 384) :=
    holds_mem hat.2.2.2.2 (mem_factsFrom (show 791 ∈ tmaLive 2330 by decide +kernel))
  change e.kind = .bar 12 none .sync
  simpa [hp.block] using congrArg Event.kind (ReturnV5.tmaBar hc hid hn hf).1

theorem shapeAt_exit (d : D) (hs : d.site = .exit) : SiteFires P L g d (EvK L g d) := by
  intro t ins e o _ _ hc hf
  have hp : (sites P L g).pc d = 3611 := by
    change d.site.pc = 3611
    rw [hs]
    rfl
  simpa only [EvK, hs] using congrArg Event.kind (ReturnV5.fired hp hc hf).1

theorem shapeAt_leave (d : D) {s : IdleSite} (hs : d.site = .leave s) :
    SiteFires P L g d (EvK L g d) := fun _ _ _ _ => by simp only [EvK, hs]

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Tma

end

section

public section

/-! # The TMA warp's shape obligations in a block: reads, gathers, arrivals

The coordinate elements read their words (`fires_rd_at`) or fault; a gather issues on the raw
tile's `raw_ready` word or faults; the two arrivals are on `raw_ready` with `expect_tx 36864`
and on `valid_coord_free` (words that are multiples of 8 whatever the slots, `Lib/Mod8.lean`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Tma
open PTX PTX.Proof
open PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Word

noncomputable section
set_option maxRecDepth 100000

variable {P : Params} {L : Launch} {m : Mem0} {g : Nat}

theorem shapeAt_coord (d : D)
    (hs : ∃ k, d.site = .coord0 k ∨ d.site = .coord1 k ∨ d.site = .coord2 k ∨ d.site = .coord3 k) :
    SiteFires P L g d (EvK L g d) := by
  tma_state d
  obtain ⟨k, hs | hs | hs | hs⟩ := hs <;> cases hs <;> fin_cases k <;> tma_openS <;>
    change Fires _ (loadTmpl _ L g t .shared false _ _ _ _) e o at hf <;>
    exact fires_rd_at (rg 782) (by decide) rfl hsub hf

theorem shapeAt_gather (hp : Pre P L m) (d : D) (hs : ∃ k, d.site = .gather k) :
    SiteFires P L g d (EvK L g d) := by
  tma_state d
  obtain ⟨k, hs⟩ := hs
  cases hs
  fin_cases k <;> tma_open <;>
    exact tensorIssueAt (ca := false)
      (mbarLoc_word (rg 696) (al8 (m8_addi (m8_tileB hp _) (by decide)))) hf

theorem shapeAt_rawArrive (hp : Pre P L m) (d : D) (hs : d.site = .rawArrive) :
    SiteFires P L g d (EvK L g d) := by
  tma_state d
  cases hs
  tma_open
  exact arriveAt (by rw [hpc]; decide) (readWord32 (rg 772)) rfl
    (mbarLoc_word (rg 696) (al8 (m8_addi (m8_tileB hp _) (by decide)))) hf

theorem shapeAt_coordFree (hp : Pre P L m) (d : D) (hs : d.site = .coordFree) :
    SiteFires P L g d (EvK L g d) := by
  tma_state d
  cases hs
  tma_open
  exact arriveAt (by rw [hpc]; decide) rfl rfl
    (mbarLoc_word (rg 773) (al8 (m8_addi (m8_mad32 (m8_i32 (by decide))
      (m8_mad32 (m8_i32 (by decide)) (m8_ringB hp _))) (by decide)))) hf

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Tma

end

section

public section

/-! # The TMA warp's shape table

`shape`: the event a state of the TMA warp fires is its site's (`Ev.lean`), from the site
obligations (`ShapeA.lean`, `ShapeB.lean`), and the same for the counted machine
with the certified site facts. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Tma
open PTX PTX.Proof

noncomputable section

variable {P : Params} {L : Launch} {m : Mem0} {g : Nat}

/-- The event kind a state of the TMA warp fires is its site's. -/
theorem shapeK (hp : Pre P L m) : ∀ {d : D}, SiteFires P L g d (EvK L g d) := by
  intro d
  cases hs : d.site with
  | elect => exact shapeAt_elect d hs
  | loadTopk => exact shapeAt_lens d (.inl hs)
  | loadExtra => exact shapeAt_lens d (.inr hs)
  | qWait => exact shapeAt_qWait d hs
  | storeWait => exact shapeAt_storeWait d hs
  | coordWait => exact shapeAt_coordWait d hs
  | rawWait => exact shapeAt_rawWait d hs
  | coord0 k => exact shapeAt_coord d ⟨k, .inl hs⟩
  | coord1 k => exact shapeAt_coord d ⟨k, .inr (.inl hs)⟩
  | coord2 k => exact shapeAt_coord d ⟨k, .inr (.inr (.inl hs))⟩
  | coord3 k => exact shapeAt_coord d ⟨k, .inr (.inr (.inr hs))⟩
  | gather k => exact shapeAt_gather hp d ⟨k, hs⟩
  | rawArrive => exact shapeAt_rawArrive hp d hs
  | coordFree => exact shapeAt_coordFree hp d hs
  | outBar => exact shapeAt_outBar hp d hs
  | exit => exact shapeAt_exit d hs
  | leave s => exact shapeAt_leave d hs

/-- **The event a state of the TMA warp fires is the event of its site, at its pc.** -/
theorem shape (hp : Pre P L m) : ∀ {d : D}, SiteFires P L g d (Ev L g d) :=
  fun hat hi hc hf => ⟨PTX.Proof.fires_event_pc hf, shapeK hp hat hi hc hf⟩


end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Tma

end

section

public section

/-! # The landing at a block's first gather

The code before a block's first gather forms the generic pointer to `param_1` (pc 2255) and adds
the descriptor offset of the main or the extra cache (`%rd3051`, pc 2256): the kernel's
parameter-pointer reading turns it into the descriptor's numeric address (`run_paramAddReg`),
which the symbolic walk does not know. `land_g0` crosses these two instructions by hand and the
rest with a checked control path, from the second quadruple's last element to the first gather. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Tma
open PTX PTX.Proof
open PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Word

noncomputable section

set_option maxRecDepth 100000

variable {P : Params} {L : Launch} {m : Mem0} {g : Nat}

/-- A UB-tolerant segment of the TMA warp, closed by the table's terms. -/
macro "tma_segU" : tactic => `(tactic| (
  try simp only [facts, Site.pc, coordPc, afterCoord, afterGather, Fin.isValue,
    Fin.val_zero, Fin.val_one, Fin.val_two, Nat.reduceMul, Nat.reduceAdd, ↓reduceIte,
    Nat.reduceEqDiff, Fin.mk_one, Fin.zero_eta, Fin.reduceFinMk, Nat.reduceSub, Fin.reduceAdd,
    Fin.val_ofNat, Fin.coe_ofNat_eq_mod, Nat.reduceMod]
  ctl_seg using first | rfl | cert_close))

/-- **From the second quadruple's last element to the first gather.** -/
theorem land_g0 (hp : Pre P L m) (d : D) (_hs : d.site = .coord3 1) (v : Value) :
    SegU kernel Assumptions.all L g 2255
      (factsFrom (Regs.liveBefore 2255) (valueOf P L g (afterQuad d 1 v))) 2259
      (facts P L g (afterQuad d 1 v)) := by
  have h2 : Seg kernel Assumptions.all L g 1 2255
      (factsFrom (Regs.liveBefore 2255)
        (valueOf P L g (afterQuad d 1 v)))
      2256
      ((Regs.tmaParam1, .ptr 64 true (.param (param "1")) 0) ::
        factsFrom (Regs.liveBefore 2255)
          (valueOf P L g (afterQuad d 1 v))) :=
      fun t ht =>
    ⟨_, run_cvtaParam (pc := 2255) (mla_code% 2255) ht
      (holds_mem (atHolds ht) (r := 2990) (mem_factsFrom (by decide))),
      At.set ht (not_mem_factsFrom (by decide))⟩
  have h3 : Seg kernel Assumptions.all L g 1 2256
      ((Regs.tmaParam1, .ptr 64 true (.param (param "1")) 0) ::
        factsFrom (Regs.liveBefore 2255)
          (valueOf P L g (afterQuad d 1 v))) 2257
      ((3049, .bits 64
        (BitVec.ofNat 64 (P.param1Base + (sel (scmp .lt .u d.cnt (nmain d.l0)) 768 896).toNat))) ::
        (Regs.tmaParam1, .ptr 64 true (.param (param "1")) 0) ::
        factsFrom (Regs.liveBefore 2255)
          (valueOf P L g (afterQuad d 1 v))) :=
      fun t ht =>
    ⟨_, run_paramAddReg (pc := 2256) (mla_code% 2256) ht (by decide)
      (holds_mem (atHolds ht) (List.mem_cons_self ..))
      (holds_mem (atHolds ht) (r := 3051) (List.mem_cons_of_mem _ (mem_factsFrom (by decide))))
      hp.param1Object, At.set ht (by
        intro q hq
        rcases List.mem_cons.mp hq with rfl | hq
        · decide
        · exact not_mem_factsFrom (by decide) q hq)⟩
  have h4 : SegU kernel Assumptions.all L g 2257
      ((3049, .bits 64
        (BitVec.ofNat 64 (P.param1Base + (sel (scmp .lt .u d.cnt (nmain d.l0)) 768 896).toNat))) ::
        (Regs.tmaParam1, .ptr 64 true (.param (param "1")) 0) ::
        factsFrom (Regs.liveBefore 2255)
          (valueOf P L g (afterQuad d 1 v))) 2259
      (facts P L g (afterQuad d 1 v)) := by
    tma_segU
  exact (SegU.of_seg (h2.comp h3)).comp h4

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Tma

end

section

public section

/-! # The coordinate words in the facts

The facts after the fourth element of quadruple `k` (`afterQuad`) are the facts before it on the
registers that are not the quadruple's (`value_old`: the quadruple before it is `cp` then), and the
loaded words on the quadruple's (`value_new`); the registers live after the load are the quadruple's
or live before (`live_regs`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Tma
open PTX PTX.Proof

noncomputable section

variable {P : Params} {L : Launch} {g : Nat}

/-- A register live after the load of quadruple `k` is the quadruple's or live before. -/
theorem live_regs (k : Fin 16) :
    ∀ r ∈ Regs.liveBefore (coordPc k + 1), r ∈ ldRegs k ∨ r ∈ tmaLive (coordPc k) := by
  fin_cases k <;> decide +kernel

/-- A coordinate register live after the load of quadruple `k`, not its own, is the one before's. -/
theorem old_regs (k : Fin 16) : ∀ r ∈ Regs.liveBefore (coordPc k + 1), (crdSlot r).isSome = true →
    r ∉ ldRegs k → r ∈ ldRegs (k.val - 1) := by
  fin_cases k <;> decide +kernel

/-- A register that is no coordinate word holds the default. -/
theorem crdWord_none (d : D) {r : Nat} (h : (crdSlot r).isSome = false) :
    crdWord d r = .pred false := by
  unfold crdWord
  cases hs : crdSlot r <;> simp_all

/-- **The registers that are not the quadruple's keep their values** at its fourth element. -/
theorem value_old (k : Fin 16) (d : D) (hs : d.site = .coord3 k) (v : Value) :
    ∀ r ∈ Regs.liveBefore (coordPc k + 1), r ∉ ldRegs k →
      valueOf P L g (afterQuad d k v) r = valueOf P L g d r := by
  intro r hr hn
  tma_state d
  dsimp only at hs
  subst hs
  by_cases hc : (crdSlot r).isSome = true
  · have h1 := old_regs k r hr hc hn
    fin_cases k <;> simp only [ldRegs, List.mem_cons, List.not_mem_nil, or_false,
      Nat.reduceSub] at h1 <;> rcases h1 with rfl | rfl | rfl | rfl <;>
      first | rfl | exact absurd (by simp [ldRegs]) hn
  · have hc' : (crdSlot r).isSome = false := by simpa using hc
    have hv : ∀ j, values P L g (afterQuad ⟨.coord3 k, l0, l1, neg, cnt, buf, slot, pf, pr, ac,
        cp, cq⟩ k j) = values P L g ⟨.coord3 k, l0, l1, neg, cnt, buf, slot, pf, pr, ac, cp, cq⟩ :=
      fun _ => by fin_cases k <;> rfl
    unfold valueOf
    rw [hv, crdWord_none _ hc', crdWord_none _ hc']

/-- **The quadruple's registers hold its words** at its fourth element. -/
theorem value_new (k : Fin 16) (d : D) (hs : d.site = .coord3 k) (v : Value) :
    ∀ r ∈ Regs.liveBefore (coordPc k + 1), r ∈ ldRegs k →
      (r, valueOf P L g (afterQuad d k v) r) ∈
        (ldRegs k).zip (accOf d ++ [v]) := by
  intro r _ hin
  tma_state d
  dsimp only at hs
  subst hs
  have hc : (crdSlot r).isSome = true := by
    fin_cases k <;> simp only [ldRegs, List.mem_cons, List.not_mem_nil, or_false] at hin <;>
      rcases hin with rfl | rfl | rfl | rfl <;> decide
  unfold valueOf
  fin_cases k <;> simp only [ldRegs, List.mem_cons, List.not_mem_nil, or_false] at hin <;>
    rcases hin with rfl | rfl | rfl | rfl <;>
    first
    | exact List.mem_cons_self
    | exact List.mem_cons_of_mem _ List.mem_cons_self
    | exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
    | exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        List.mem_cons_self))

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Tma

end

section

public section

/-! # The TMA warp's obligations at its waits and arrivals

The waits on `bar_q_utccp` and `bar_last_store_done` and the loop's entry; per block the waits on
`valid_coord_ready` and `raw_free`, the arrivals on `raw_ready` and `valid_coord_free` and the
loop's end; then the CTA barrier and the `ret`. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Tma
open PTX PTX.Proof

noncomputable section
set_option maxRecDepth 100000

variable {P : Params} {L : Launch} {m : Mem0} {g : Nat}

/-- The native firing writes the poll predicate before the certified local branch. -/
private theorem tmaWaitStep {d : D} {dst : Bool → D} {p base : Nat} {off : Int}
    {par : Opnd} {acq : Bool} {sc : MbarScope}
    (hc : kernel.code[d.site.pc]? = some ⟨none, .mbarWait p base off par acq sc⟩)
    (hfree : ∀ q ∈ facts P L g d, q.1 ≠ p)
    (hsub : d.site.sub = 0) (hacc : accOf d = [])
    (hsub' : ∀ ok, (dst ok).site.sub = 0) (hacc' : ∀ ok, accOf (dst ok) = [])
    (hn : ∀ m q ok scope, succ P L g d ⟨d.site.pc, .wait m q ok acq scope⟩ =
      some (some (dst ok)))
    (hpath : ∀ ok, ∃ n, Seg kernel Assumptions.all L g n (d.site.pc + 1)
      ((p, .pred ok) :: facts P L g d) (dst ok).site.pc (facts P L g (dst ok))) :
    (sites P L g).toInline.StepAt d where
  site _ := ⟨_, hc, rfl, trivial⟩
  step := by
    intro t e u ins ht _ hcode hf
    obtain rfl := Option.some.inj (hcode.symm.trans hc)
    obtain ⟨m, q, ok, scope, rfl, rfl⟩ := pollFiring hf
    have hin : At t d.site.pc (facts P L g d) :=
     ⟨ht.1, ht.2.1.trans hsub, ht.2.2.1.trans hacc, ht.2.2.2.1, ht.2.2.2.2⟩
    obtain ⟨n, hseg⟩ := hpath ok
    obtain ⟨v, hr, hv⟩ := hseg _ (hin.set hfree)
    exact .inl (.inr ⟨dst ok, v, hn m q ok scope, V5.Core.run_rtg hr,
     ⟨hv.1, hv.2.1.trans (hsub' ok).symm, hv.2.2.1.trans (hacc' ok).symm, hv.2.2.2⟩,
      trivial⟩)

private theorem tmaWaitBranch {pc target stop : Nat} {F G : List (Nat × Value)}
    (h₁ : Seg kernel Assumptions.all L g 1 pc F target F)
    (h₂ : ∃ n, Seg kernel Assumptions.all L g n target F stop G) :
    ∃ n, Seg kernel Assumptions.all L g n pc F stop G :=
  certThen ⟨1, h₁⟩ h₂

set_option hygiene false in
local macro "tma_wait" checked:term:max " branch " target:num " to " dst:term
    " by " pass:tacticSeq : tactic => `(tactic| (
  tma_state d
  simp only at hs
  subst hs
  refine tmaWaitStep (dst := fun ok => if ok then $dst else _) $checked
    (by fresh_fact) rfl rfl ?_ ?_ (fun _ _ _ _ => rfl) ?_
  · intro ok
    cases ok <;> (try rfl) <;> simp only [loopEntry, eq_self_iff_true, ↓reduceIte] <;>
      split <;> rfl
  · intro ok
    cases ok <;> (try rfl) <;> simp only [loopEntry, eq_self_iff_true, ↓reduceIte] <;>
      split <;> rfl
  · intro ok
    cases ok
    · refine ⟨2, ?_⟩
      tma_seg
    · refine tmaWaitBranch (target := $target) (by tma_seg) ?_
      ($pass)))

theorem stepAt_qWait (d : D) (hs : d.site = .qWait) : (sites P L g).toInline.StepAt d := by
  tma_wait Shard4.code_mbarWait_7 branch 2208 to
    ⟨.storeWait, l0, l1, neg, cnt, buf, slot, pf, pr, ac, cp, cq⟩ by
    refine ⟨1, ?_⟩
    tma_seg

private abbrev storeWaitFacts (P : Params) (L : Launch) (g : Nat) (d : D) :=
  (4119, Value.pred true) :: facts P L g { d with site := .storeWait }

private abbrev blockTest (d : D) := Word.scmpi .lt .s (tot d.l0 d.l1) 64

private abbrev loopTestFacts (P : Params) (L : Launch) (g : Nat) (d : D) :=
  (51, Value.pred (blockTest d)) :: storeWaitFacts P L g d

private theorem loopTestStep (d : D) :
    Seg kernel Assumptions.all L g 1 2212 (storeWaitFacts P L g d) 2213
      (loopTestFacts P L g d) := by
  intro t h
  cert_path h

private theorem loopTestBranch {d : D} {b : Bool} (h : blockTest d = b) :
    Seg kernel Assumptions.all L g 1 2213 (loopTestFacts P L g d)
      (if b then 2328 else 2214) (loopTestFacts P L g d) := by
  have hmem : (51, Value.pred b) ∈ loopTestFacts P L g d := by
    rw [← h]
    exact List.mem_cons_self
  exact exactBranch b (mla_code% 2213) bra_rule noSegments.segFreePc hmem

private theorem storeWaitPath (d : D) :
    ∃ n, Seg kernel Assumptions.all L g n 2212 (storeWaitFacts P L g d)
      (loopEntry d).site.pc (facts P L g (loopEntry d)) := by
  unfold loopEntry
  split <;> rename_i h
  · refine certThen ⟨2, ((loopTestStep d).comp (loopTestBranch h))⟩ ⟨2, ?_⟩
    tma_seg
  · let dn : D := { d with
      site := .coordWait, neg := Word.neg32 (nblk d.l0 d.l1), cnt := Word.i32 0,
      buf := Word.i32 0, slot := Word.i32 0, pf := Word.i16 0, pr := Word.i16 0 }
    refine certThen ⟨2, ((loopTestStep d).comp
      (loopTestBranch (Bool.eq_false_iff.mpr h)))⟩ ?_
    refine certThen (q := 2225) (H := factsFrom (tmaLive 2225) (valueOf P L g dn))
      ⟨11, ?_⟩ ⟨9, ?_⟩
    · dsimp only [dn]
      tma_seg
    · dsimp only [dn]
      tma_seg

theorem stepAt_storeWait (d : D) (hs : d.site = .storeWait) : (sites P L g).toInline.StepAt d := by
  tma_wait Shard4.code_mbarWait_8 branch 2212 to
    loopEntry ⟨.storeWait, l0, l1, neg, cnt, buf, slot, pf, pr, ac, cp, cq⟩ by
    exact storeWaitPath ⟨.storeWait, l0, l1, neg, cnt, buf, slot, pf, pr, ac, cp, cq⟩

theorem stepAt_coordWait (d : D) (hs : d.site = .coordWait) : (sites P L g).toInline.StepAt d := by
  tma_wait Shard4.code_mbarWait_9 branch 2237 to
    ⟨.rawWait, l0, l1, neg, cnt, buf, slot, pf, pr, ac, cp, cq⟩ by
    refine ⟨8, ?_⟩
    tma_seg

theorem stepAt_rawWait (d : D) (hs : d.site = .rawWait) : (sites P L g).toInline.StepAt d := by
  tma_wait Shard4.code_mbarWait_10 branch 2248 to
    ⟨.coord0 0, l0, l1, neg, cnt, buf, slot, pf, pr, ac, cp, cq⟩ by
    refine ⟨2, ?_⟩
    intro t h
    cert_path h

theorem stepAt_rawArrive (d : D) (hs : d.site = .rawArrive) : (sites P L g).toInline.StepAt d := by
  tma_state d
  simp only at hs
  subst hs
  refine ⟨fun _ => ⟨_, Shard4.code_mbarArrive_4, rfl, trivial⟩, ?_⟩
  intro t e u ins ht _ hc hf
  obtain rfl := Option.some.inj (hc.symm.trans Shard4.code_mbarArrive_4)
  have hs : u = PTX.next t := mbarArriveContinues hf
  subst u
  let src : D := ⟨.rawArrive, l0, l1, neg, cnt, buf, slot, pf, pr, ac, cp, cq⟩
  let dest : D := { src with site := .coordFree }
  have hAt : At (PTX.next t) 2306 (facts P L g src) := At.next ht
  have hs : Seg kernel Assumptions.all L g 2 2306 (facts P L g src) 2308 (facts P L g dest) := by
    tma_seg
  obtain ⟨v, hr, hv⟩ := hs _ hAt
  exact .inl (.inr ⟨dest, v, rfl, V5.Core.run_rtg hr, hv, trivial⟩)

private def coordFreeRawParity (d : D) : D :=
  { d with site := .coordFree, pf := pfNext d }

private def coordFreeParity (d : D) : D :=
  { coordFreeRawParity d with buf := Word.andi (Word.not32 d.buf) 1, pr := prNext d }

private def coordFreeSlot (d : D) : D :=
  { coordFreeParity d with slot := slotNext d.slot }

private def coordFreeCounters (d : D) : D :=
  { coordFreeSlot d with cnt := Word.addi d.cnt 1, neg := Word.addi d.neg 1 }

private abbrev coordFreeLoopReg : Nat := 56

private def coordFreeLoop (d : D) : Bool :=
  Word.scmpi .ne .b (Word.addi d.neg 1) 0

private abbrev coordFreeRawFacts (P : Params) (L : Launch) (g : Nat) (d : D) :=
  (150, Value.bits 16 (andi16 (truncBits 16 (Word.r32 d.buf)) 255)) ::
    factsFrom ((tmaLive 2311).erase 150) (valueOf P L g { d with site := .coordFree })

private theorem coordFreeRawMask (d : D) :
    Seg kernel Assumptions.all L g 2 2309 (facts P L g { d with site := .coordFree })
      2311 (coordFreeRawFacts P L g d) := by
  intro t h
  cert_path h

private theorem coordFreeRawSelect (d : D) :
    Seg kernel Assumptions.all L g 2 2311 (coordFreeRawFacts P L g d)
      2313 (factsFrom (tmaLive 2313) (valueOf P L g (coordFreeRawParity d))) := by
  intro t h
  cert_path h

private theorem coordFreeRawSegment (d : D) :
    Seg kernel Assumptions.all L g 4 2309 (facts P L g { d with site := .coordFree })
      2313 (factsFrom (tmaLive 2313) (valueOf P L g (coordFreeRawParity d))) :=
  (coordFreeRawMask d).comp (coordFreeRawSelect d)

private abbrev coordFreeSlotWrap (d : D) := Word.scmpi .eq .b d.slot 3

private abbrev coordFreeParityCarry (P : Params) (L : Launch) (g : Nat) (d : D) :=
  (2966, w32 (Word.andi (Word.not32 d.buf) 1)) ::
    factsFrom [146, 454, 489, 2964, 2965, 2967, 2990] (valueOf P L g (coordFreeRawParity d))

private abbrev coordFreeAtWrap (P : Params) (L : Launch) (g : Nat) (d : D) :=
  (54, Value.pred (coordFreeSlotWrap d)) :: coordFreeParityCarry P L g d

private abbrev coordFreeAtCompare (P : Params) (L : Launch) (g : Nat) (d : D) :=
  (151, Value.bits 16 (Word.sel (coordFreeSlotWrap d) (Word.i16 1) (Word.i16 0))) ::
    coordFreeParityCarry P L g d

private abbrev coordFreeAtUpdate (P : Params) (L : Launch) (g : Nat) (d : D) :=
  (55, Value.pred (PTX.compare .ne .b 16 (truncBits 16 (andi16 d.pr 255))
    (truncBits 16 (Word.sel (coordFreeSlotWrap d) (Word.i16 1) (Word.i16 0))))) ::
    coordFreeParityCarry P L g d

private theorem coordFreeMaskSlot (d : D) :
    Seg kernel Assumptions.all L g 1 2313
      (factsFrom (tmaLive 2313) (valueOf P L g (coordFreeRawParity d)))
      2314 (coordFreeParityCarry P L g d) := by
  tma_seg

private theorem coordFreeCompareSlot (d : D) :
    Seg kernel Assumptions.all L g 1 2314 (coordFreeParityCarry P L g d)
      2315 (coordFreeAtWrap P L g d) := by
  tma_seg

private theorem coordFreePickSlot (d : D) :
    Seg kernel Assumptions.all L g 1 2315 (coordFreeAtWrap P L g d)
      2316 (coordFreeAtCompare P L g d) := by
  tma_seg

private theorem coordFreeCompareParity (d : D) :
    Seg kernel Assumptions.all L g 1 2316 (coordFreeAtCompare P L g d)
      2317 (coordFreeAtUpdate P L g d) := by
  tma_seg

private theorem coordFreeWriteParity (d : D) :
    Seg kernel Assumptions.all L g 1 2317 (coordFreeAtUpdate P L g d)
      2318 ((455, .bits 16 (prNext d)) :: coordFreeParityCarry P L g d) := by
  tma_seg

private theorem coordFreeEndFacts (d : D) :
    factsFrom (tmaLive 2318) (valueOf P L g (coordFreeParity d)) =
      [(454, .bits 16 (pfNext d)), (455, .bits 16 (prNext d)), (489, w32 (nmain d.l0)),
        (2964, w32 d.neg), (2965, w32 d.cnt), (2966, w32 (Word.andi (Word.not32 d.buf) 1)),
        (2967, w32 d.slot), (Regs.param1Base, tmaParam1Base)] := by
  rw [show tmaLive 2318 = [454, 455, 489, 2964, 2965, 2966, 2967, 2990] by decide +kernel]
  rfl

private theorem coordFreePickParity (d : D) :
    Seg kernel Assumptions.all L g 1 2317 (coordFreeAtUpdate P L g d)
      2318 (factsFrom (tmaLive 2318) (valueOf P L g (coordFreeParity d))) := by
  rw [coordFreeEndFacts]
  apply (coordFreeWriteParity d).weaken_end
  intro R h
  obtain ⟨h455, h2966, -, h454, h489, h2964, h2965, h2967, h2990, -⟩ := h
  exact ⟨h454, h455, h489, h2964, h2965, h2966, h2967, h2990, trivial⟩

private theorem coordFreeParitySegment (d : D) :
    ∃ n, Seg kernel Assumptions.all L g n 2313
      (factsFrom (tmaLive 2313) (valueOf P L g (coordFreeRawParity d)))
      2318 (factsFrom (tmaLive 2318) (valueOf P L g (coordFreeParity d))) :=
  ⟨5, (coordFreeMaskSlot d).comp ((coordFreeCompareSlot d).comp ((coordFreePickSlot d).comp
    ((coordFreeCompareParity d).comp (coordFreePickParity d))))⟩

private abbrev coordFreeSlotFacts (P : Params) (L : Launch) (g : Nat) (d : D)
    (slot bias : BitVec 64) :=
  factsFrom (tmaLive 2321) fun r =>
    if r = 785 then w32 slot
    else if r = 787 then w32 bias
    else valueOf P L g (coordFreeParity d) r

private theorem coordFreeSlotPrefix (d : D) :
    Seg kernel Assumptions.all L g 3 2318
      (factsFrom (tmaLive 2318) (valueOf P L g (coordFreeParity d)))
      2321 (coordFreeSlotFacts P L g d (Word.addi d.slot 1)
        (Word.shru (Word.shrs (Word.addi d.slot 1) 31) 30)) := by
  intro t h
  cert_path h

private abbrev coordFreeSlotMasked (P : Params) (L : Launch) (g : Nat) (d : D)
    (slot mask : BitVec 64) :=
  factsFrom (tmaLive 2323) fun r =>
    if r = 785 then w32 slot
    else if r = 789 then w32 mask
    else valueOf P L g (coordFreeParity d) r

private theorem coordFreeSlotMask (d : D) (slot bias : BitVec 64) :
    Seg kernel Assumptions.all L g 2 2321 (coordFreeSlotFacts P L g d slot bias)
      2323 (coordFreeSlotMasked P L g d slot (Word.andi (Word.add32 slot bias) (-4))) := by
  intro t h
  cert_path h

private theorem coordFreeSlotWrite (d : D) (slot mask : BitVec 64) :
    Seg kernel Assumptions.all L g 1 2323 (coordFreeSlotMasked P L g d slot mask)
      2324 (factsFrom (tmaLive 2324) (valueOf P L g
        { coordFreeParity d with slot := Word.sub32 slot mask })) := by
  tma_seg

private theorem coordFreeSlotSegment (d : D) :
    ∃ n, Seg kernel Assumptions.all L g n 2318
      (factsFrom (tmaLive 2318) (valueOf P L g (coordFreeParity d)))
      2324 (factsFrom (tmaLive 2324) (valueOf P L g (coordFreeSlot d))) :=
  let slot := Word.addi d.slot 1
  let bias := Word.shru (Word.shrs slot 31) 30
  ⟨6, (coordFreeSlotPrefix d).comp
    ((coordFreeSlotMask d slot bias).comp
      (coordFreeSlotWrite d slot (Word.andi (Word.add32 slot bias) (-4))))⟩

private abbrev coordFreeBranchFacts (P : Params) (L : Launch) (g : Nat) (d : D) :=
  (coordFreeLoopReg, Value.pred (coordFreeLoop d)) ::
    factsFrom (tmaLive 2318) (valueOf P L g (coordFreeCounters d))

private theorem coordFreeCountSegment (d : D) :
    Seg kernel Assumptions.all L g 3 2324
      (factsFrom (tmaLive 2324) (valueOf P L g (coordFreeSlot d)))
      2327 (coordFreeBranchFacts P L g d) := by
  intro t h
  cert_path h

private theorem coordFreeTail (d : D) :
    ∃ n, Seg kernel Assumptions.all L g n 2327 (coordFreeBranchFacts P L g d)
      (loopEnd d).site.pc (facts P L g (loopEnd d)) := by
  by_cases h : coordFreeLoop d = true
  · have hdst : loopEnd d = { coordFreeCounters d with site := .coordWait } := by
      have h' : Word.scmpi .ne .b (Word.addi d.neg 1) 0 = true := h
      simp [loopEnd, h', coordFreeCounters, coordFreeSlot, coordFreeParity, coordFreeRawParity]
    rw [hdst]
    have hmem : (coordFreeLoopReg, Value.pred true) ∈ coordFreeBranchFacts P L g d := by
      rw [← h]
      exact List.mem_cons_self
    refine certThen (q := 2225) ⟨1, exactBranch true (mla_code% 2327)
      bra_rule noSegments.segFreePc hmem⟩ ⟨9, ?_⟩
    dsimp only [facts, Site.pc, coordFreeBranchFacts, coordFreeLoop, coordFreeCounters,
      coordFreeSlot, coordFreeParity, coordFreeRawParity]
    tma_seg
  · have hdst : loopEnd d = { coordFreeCounters d with site := .outBar } := by
      have h' : ¬ Word.scmpi .ne .b (Word.addi d.neg 1) 0 = true := h
      simp [loopEnd, h', coordFreeCounters, coordFreeSlot, coordFreeParity, coordFreeRawParity]
    rw [hdst]
    have hmem : (coordFreeLoopReg, Value.pred false) ∈ coordFreeBranchFacts P L g d := by
      rw [← Bool.eq_false_iff.mpr h]
      exact List.mem_cons_self
    refine certThen (q := 2328) ⟨1, exactBranch false (mla_code% 2327)
      bra_rule noSegments.segFreePc hmem⟩ ⟨2, ?_⟩
    dsimp only [facts, Site.pc, coordFreeBranchFacts, coordFreeLoop, coordFreeCounters,
      coordFreeSlot, coordFreeParity, coordFreeRawParity]
    tma_seg

theorem stepAt_coordFree (d : D) (hs : d.site = .coordFree) : (sites P L g).toInline.StepAt d := by
  tma_state d
  simp only at hs
  subst hs
  let src : D := ⟨.coordFree, l0, l1, neg, cnt, buf, slot, pf, pr, ac, cp, cq⟩
  refine ⟨fun _ => ⟨_, Shard4.code_mbarArrive_5, rfl, trivial⟩, ?_⟩
  intro t e u ins ht _ hc hf
  obtain rfl := Option.some.inj (hc.symm.trans Shard4.code_mbarArrive_5)
  obtain rfl := mbarArriveContinues hf
  have hAt : At (PTX.next t) 2309 (facts P L g src) := At.next ht
  obtain ⟨n, hp⟩ := certThen ⟨4, (coordFreeRawSegment src)⟩
    (certThen (coordFreeParitySegment src) (certThen (coordFreeSlotSegment src)
      (certThen ⟨3, (coordFreeCountSegment src)⟩ (coordFreeTail src))))
  obtain ⟨v, hr, hv⟩ := hp _ hAt
  exact .inl (.inr ⟨loopEnd src, v, rfl, V5.Core.run_rtg hr,
    ⟨hv.1, hv.2.1.trans (by unfold loopEnd; split <;> rfl),
      hv.2.2.1.trans (by unfold loopEnd; split <;> rfl), hv.2.2.2⟩, trivial⟩)

theorem stepAt_outBar (d : D) (hs : d.site = .outBar) : (sites P L g).toInline.StepAt d := by
  tma_state d
  simp only at hs
  subst hs
  refine ⟨?_, ?_⟩
  · intro _
    obtain ⟨ins, hc, hl, hg⟩ := ReturnV5.tmaBarSite
    exact ⟨ins, hc, hl, hg ▸ trivial⟩
  · intro t e u ins hat _ hc hf
    have hid : t.regs 790 = some (.bits 32 12) :=
      holds_mem (hat.2.2.2.2) (mem_factsFrom (show 790 ∈ tmaLive 2330 by decide +kernel))
    have hn : t.regs 791 = some (.bits 32 384) :=
      holds_mem (hat.2.2.2.2) (mem_factsFrom (show 791 ∈ tmaLive 2330 by decide +kernel))
    obtain ⟨_, hu⟩ := ReturnV5.tmaBar hc hid hn hf
    cases hu
    have hpc : (PTX.next t).pc = 2331 := congrArg (· + 1) hat.1
    refine .inl (.inr ⟨⟨.exit, l0, l1, neg, cnt, buf, slot, pf, pr, ac, cp, cq⟩,
      { PTX.next t with pc := 3611 }, rfl,
      ReturnV5.fromTmaBar hpc hat.2.2.2.1, ?_, trivial⟩)
    exact ⟨rfl, hat.2.1, hat.2.2.1, hat.2.2.2.1, trivial⟩

theorem stepAt_exit (d : D) (hs : d.site = .exit) : (sites P L g).toInline.StepAt d := by
  have hp : (sites P L g).pc d = 3611 := by
    change d.site.pc = 3611
    rw [hs]
    rfl
  refine ⟨fun _ => ⟨⟨none, .ret⟩, ReturnV5.code hp, rfl, trivial⟩, ?_⟩
  intro t e u ins _ _ hc hf
  exact (ReturnV5.noContinuation hp hc hf).elim

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Tma

end

section

public section

/-! # The TMA warp's counts on the named objects

The reference invariant's counts (`cntAt`, `Tma/Ref.lean`) at a block's place on the named
mbarriers of `Iface/Sync.lean` (`MbarRow.loc`): the ring's and the tile's polls, arrivals and
gathers per slot, and the prologue's polls. For the role's exports (`Tma/Export/{Mbar,Count}`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Tma
open PTX PTX.Proof MbarRow

noncomputable section

variable {P : Params} {L : Launch} {m : Mem0}

theorem loc_eq_iff {g : Nat} {f f' : MbarFam} : loc L g f = loc L g f' ↔ f = f' := by
  constructor
  · intro h
    simp only [loc, mbarLoc, Loc.mk.injEq, Nat.add_left_cancel_iff, true_and] at h
    exact MbarFam.off_inj h
  · rintro rfl
    rfl

/-- A CTA's object named by the lane's own name is the lane's CTA's, of the same family. -/
theorem loc_fam {g c : Nat} {f f' : MbarFam} (h : mbarLoc L c f = loc L g f') :
    c = g / L.block ∧ f = f' := by
  simp only [loc, mbarLoc, Loc.mk.injEq, Nat.add_left_cancel_iff, true_and] at h
  exact ⟨h.1, MbarFam.off_inj h.2⟩

section
variable {g : Nat} (hp : Pre P L m)
include hp

theorem o_qUt : (objs L g).qUt = loc L g .qUtccp := qUt_loc hp
theorem o_last : (objs L g).last = loc L g .lastStoreDone := last_loc hp
theorem o_ready {b : Nat} (hb : b < 4) :
    (objs L g).ready b = loc L g (.coordReady ⟨b, hb⟩) := ready_loc hp ⟨b, hb⟩
theorem o_free {b : Nat} (hb : b < 2) :
    (objs L g).free b = loc L g (.rawFree ⟨b, hb⟩) := free_loc hp ⟨b, hb⟩
theorem o_raw {b : Nat} (hb : b < 2) :
    (objs L g).raw b = loc L g (.rawReady ⟨b, hb⟩) := raw_loc hp ⟨b, hb⟩
theorem o_cfree {b : Nat} (hb : b < 4) :
    (objs L g).cfree b = loc L g (.coordFree ⟨b, hb⟩) := cfree_loc hp ⟨b, hb⟩

/-! The counts of a block's place on the ring's and the tile's objects. -/

theorem tcnt_ready (r i rd gs : Nat) (b : Fin 4) :
    cntAt (objs L g) 3 r i rd gs false (.acq (loc L g (.coordReady b))) =
      useAt 4 b r i 1 := by
  fin_cases b <;>
    simp [cntAt, proCnt, loopCnt, o_qUt hp, o_last hp, o_ready hp, o_free hp,
      loc_eq_iff, ind]

theorem tcnt_free (r i rd gs : Nat) (b : Fin 2) :
    cntAt (objs L g) 3 r i rd gs false (.acq (loc L g (.rawFree b))) =
      useAt 2 b r i 2 := by
  fin_cases b <;>
    simp [cntAt, proCnt, loopCnt, o_qUt hp, o_last hp, o_ready hp, o_free hp,
      loc_eq_iff, ind]

theorem tcnt_raw (r i rd gs : Nat) (b : Fin 2) :
    cntAt (objs L g) 3 r i rd gs false (.arrive (loc L g (.rawReady b))) =
      useAt 2 b r i 3 := by
  fin_cases b <;>
    simp [cntAt, proCnt, loopCnt, o_raw hp, o_cfree hp, loc_eq_iff, ind]

theorem tcnt_cfree (r i rd gs : Nat) (b : Fin 4) :
    cntAt (objs L g) 3 r i rd gs false (.arrive (loc L g (.coordFree b))) =
      ringUses 4 b r := by
  fin_cases b <;>
    simp [cntAt, proCnt, loopCnt, o_raw hp, o_cfree hp, loc_eq_iff, ind]

/-- The prologue's counts on the two set-up objects at places 1 and 2. -/
theorem tcnt_pro0 :
    cntAt (objs L g) 1 0 0 0 0 false (.acq (loc L g .qUtccp)) = 0 := by
  simp [cntAt, proCnt, loopCnt, useAt, ringUses, o_qUt hp, o_last hp,
    o_ready hp, o_free hp, loc_eq_iff, ind]

theorem tcnt_pro1 :
    cntAt (objs L g) 2 0 0 0 0 false (.acq (loc L g .lastStoreDone)) = 0 := by
  simp [cntAt, proCnt, loopCnt, useAt, ringUses, o_qUt hp, o_last hp,
    o_ready hp, o_free hp, loc_eq_iff, ind]

theorem tcnt_gather (r i rd gs : Nat) (b : Fin 2) :
    cntAt (objs L g) 3 r i rd gs false (.gather (loc L g (.rawReady b))) =
      16 * ringUses 2 b r + ind (r % 2 = b.val) * gs := by
  fin_cases b <;>
    simp [cntAt, proCnt, loopCnt, o_raw hp, loc_eq_iff, ind]
end

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Tma

end

section

public section

/-! # The TMA warp's block words

The block count of a padded total of at least 64 (`blocks_pos`) and the words of the loop's end
(`block_end`): the counter, the two slots, the two parity words and the negative counter after
block `r` are block `r + 1`'s, and the loop goes on exactly when `r + 1` is below the block count.
The slots and parities are decided on the four values of `r % 4` (`slot_step`, `tile_step`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Tma
open PTX PTX.Proof
open PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Word

noncomputable section

/-- The quotient by 64 of a word between 64 and `2 ^ 31`, as the code computes it. -/
theorem div64_word (x : Nat) (h1 : 64 ≤ x) (h2 : x < 2 ^ 31) :
    shrs (add32 (W x) (shru (shrs (W x) 31) 26)) 6 = W (x / 64) := by
  w32_norm

/-- A 32-bit word whose signed value is at least 64 lies between 64 and `2 ^ 31`. -/
theorem word_ge64 {x : BitVec 64} (hx : x.toNat < 2 ^ 32) (h : scmpi .lt .s x 64 = false) :
    64 ≤ x.toNat ∧ x.toNat < 2 ^ 31 := by
  simp only [scmpi, PTX.compare, r32, truncBits, i32, toSigned, BitVec.toNat_ofNat,
    BitVec.toNat_ofInt, decide_eq_false_iff_not] at h
  split_ifs at h <;> omega

/-- **The block count**: a padded total of at least 64 gives between 1 and `2 ^ 25` blocks, and
the negative counter's first word. -/
theorem blocks_pos {l0 l1 : BitVec 64} (h : scmpi .lt .s (tot l0 l1) 64 = false) :
    1 ≤ rounds l0 l1 ∧ rounds l0 l1 < 2 ^ 26 ∧
      neg32 (nblk l0 l1) = W ((2 ^ 32 - rounds l0 l1) % 2 ^ 32) := by
  have hx : (tot l0 l1).toNat < 2 ^ 32 := by
    simp only [tot, add32, truncBits, BitVec.toNat_ofNat]; omega
  have hb := word_ge64 hx h
  have hq := div64_word _ hb.1 hb.2
  rw [← eq_W] at hq
  have hn : nblk l0 l1 = W ((tot l0 l1).toNat / 64) := hq
  have hR : rounds l0 l1 = (tot l0 l1).toNat / 64 := by
    simp only [rounds, h, Bool.false_eq_true, ↓reduceIte, hn]
    exact toNat_W (by omega)
  rw [hR, hn]
  refine ⟨by omega, by omega, BitVec.eq_of_toNat_eq ?_⟩
  simp only [neg32, r32, truncBits, W, BitVec.toNat_ofNat, BitVec.toNat_neg]
  omega

/-- The ring's slot and parity after a block, on slot `a` and parity `q`. -/
theorem slot_step (a q : Nat) (ha : a < 4) (hq : q < 2) :
    slotNext (W a) = W ((a + 1) % 4) ∧
      sel (PTX.compare .ne .b 16 (truncBits 16 (andi16 (W q) 255))
        (truncBits 16 (sel (scmpi .eq .b (W a) 3) (i16 1) (i16 0)))) (i16 1) (i16 0) =
        W (if a = 3 then 1 - q else q) := by
  interval_cases a <;> interval_cases q <;> decide

/-- The tile's slot and parity after a block, on block `a` of four. -/
theorem tile_step (a : Nat) (ha : a < 4) :
    andi (not32 (W (a % 2))) 1 = W ((a + 1) % 2) ∧
      sel (PTX.compare .ne .b 16 (truncBits 16 (andi16 (W (a / 2)) 255))
        (truncBits 16 (andi16 (truncBits 16 (r32 (W (a % 2)))) 255))) (i16 1) (i16 0) =
        W ((a + 1) / 2 % 2) := by
  interval_cases a <;> decide

/-- **The words after block `r`** of `R`: block `r + 1`'s, and the loop's test. -/
theorem block_end {d : D} {r R : Nat} (hr : r < R) (hR : R < 2 ^ 26) (hc : d.cnt = W r)
    (hb : d.buf = W (r % 2)) (hs : d.slot = W (r % 4)) (hf : d.pf = W (r / 2 % 2))
    (hq : d.pr = W (r / 4 % 2)) (hn : d.neg = W ((2 ^ 32 - R + r) % 2 ^ 32)) :
    addi d.cnt 1 = W (r + 1) ∧ andi (not32 d.buf) 1 = W ((r + 1) % 2) ∧
      slotNext d.slot = W ((r + 1) % 4) ∧ pfNext d = W ((r + 1) / 2 % 2) ∧
      prNext d = W ((r + 1) / 4 % 2) ∧ addi d.neg 1 = W ((2 ^ 32 - R + (r + 1)) % 2 ^ 32) ∧
      scmpi .ne .b (addi d.neg 1) 0 = decide (r + 1 ≠ R) := by
  have h4 : r % 4 < 4 := Nat.mod_lt _ (by omega)
  obtain ⟨hs1, hs2⟩ := slot_step (r % 4) (r / 4 % 2) h4 (Nat.mod_lt _ (by omega))
  obtain ⟨ht1, ht2⟩ := tile_step (r % 4) h4
  have e2 : r % 2 = r % 4 % 2 := by omega
  have e3 : r / 2 % 2 = r % 4 / 2 := by omega
  have hneg : addi d.neg 1 = W ((2 ^ 32 - R + (r + 1)) % 2 ^ 32) := by
    rw [hn, addi_Wm (by omega) (by omega)]
    congr 1
    simp only [Int.toNat_one]
    omega
  refine ⟨?_, ?_, ?_, ?_, ?_, hneg, ?_⟩
  · rw [hc, show ((1 : Int)) = ((1 : Nat) : Int) from rfl, addi_W (by omega) (by omega)]
  · rw [hb, e2, ht1]; congr 1; omega
  · rw [hs, hs1]; congr 1; omega
  · unfold pfNext
    rw [hf, hb, e2, e3, ht2]; congr 1; omega
  · unfold prNext
    rw [hq, hs, hs2]; congr 1; split_ifs <;> omega
  · rw [hneg, scmpi_ne_b_W (by omega) (by omega) (by omega)]
    simp only [Int.toNat_zero, decide_eq_decide]
    omega

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Tma

end

section

public section

/-! # The TMA warp's counts along its order

An event at a pc of the role bumps exactly its kind's class (`bump_kind`), and the counts at each
place of the role's order plus the class of the event there are the counts at the next place
(`pro_*` in the prologue, `blk_*` in a block, `fin_bar`). The objects are a parameter
`O : Objs` (`Ref.lean`): the unfolding never compares two object locations. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Tma
open PTX PTX.Proof

noncomputable section
set_option linter.unusedSimpArgs false

variable {O : Objs}

/-- The counts `A` after an event of class `X` (`none`: of no class). -/
@[expose]
def plus (A : Cnt → Nat) (X : Option Cnt) (c : Cnt) : Nat :=
  A c + (X.map fun x => ind (c = x)).getD 0

/-- **The counts after a step**: from counts `A` at the state, those after the event. -/
theorem bump_kind {n A B : Cnt → Nat} {e : Event} (hpc : inRole e = true)
    (hn : ∀ c, c ≠ .ub → n c = A c)
    (h : ∀ c, c ≠ .ub → plus A (kindOf e) c = B c) :
    ∀ c, c ≠ .ub → V5.SiteMachine.bump cls n e c = B c := by
  intro c hc
  rw [← h c hc, V5.SiteMachine.bump, hn c hc, plus]
  congr 1
  unfold cls
  rw [hpc, Bool.true_and]
  rcases kindOf e with _ | x
  · simp
  · by_cases hx : c = x
    · subst hx; simp
    · simp [hx, Ne.symm hx]

/-- Undefined behaviour is in no class but its own. -/
theorem bump_ub0 {n : Cnt → Nat} {e : Event} (hub : ∀ f, e.kind ≠ .ub f) (h : n .ub = 0) :
    V5.SiteMachine.bump cls n e .ub = 0 := by
  have hk : kindOf e ≠ some .ub := by
    unfold kindOf
    split <;> simp_all
  simp [V5.SiteMachine.bump, h, cls, hk]

/-- An event of no class keeps the counts. -/
theorem plus_none' (A : Cnt → Nat) : plus A none = A := by
  funext c
  simp [plus]

/-- The counts' unfolding: the objects' indicators stay atoms. -/
macro "tcnt_simp" : tactic => `(tactic| simp only [plus, Option.map_some, Option.getD_some,
    Option.map_none, Option.getD_none, cntAt, proCnt, loopCnt, ind, useAt, reduceCtorEq,
    Cnt.acq.injEq, Cnt.arrive.injEq, Cnt.gather.injEq, Cnt.bar.injEq,
    ↓reduceIte, Bool.false_eq_true, and_true,
    and_false, true_and, false_and, Nat.reduceLeDiff, Nat.reduceAdd, Nat.reduceSub,
    Nat.reduceMul, Nat.le_refl, Nat.mul_add, Nat.mul_one, Nat.add_zero, Nat.zero_add])

/-- `tcnt_step`: per class, the counts unfolded, the facts in the context applied. -/
macro "tcnt_step" : tactic => `(tactic| (intro c; cases c <;> tcnt_simp <;>
    (try simp only [*, and_false, false_and, and_true, true_and, ↓reduceIte, Nat.reduceEqDiff,
      Nat.reduceLeDiff, Nat.mul_add, Nat.mul_one, Nat.mul_zero, Nat.add_zero]) <;> omega))

/-! ### The prologue -/

theorem pro_elect :
    ∀ c, plus (cntAt O 0 0 0 0 0 false) (some .elect) c = cntAt O 1 0 0 0 0 false c := by
  tcnt_step

theorem pro_acqU :
    ∀ c, plus (cntAt O 1 0 0 0 0 false) (some (.acq O.qUt)) c = cntAt O 2 0 0 0 0 false c := by
  tcnt_step

theorem pro_acqL :
    ∀ c, plus (cntAt O 2 0 0 0 0 false) (some (.acq O.last)) c = cntAt O 3 0 0 0 0 false c := by
  tcnt_step

/-! ### A block -/

/-- The four values of `r % 4`, with `r % 2`. -/
theorem mod4_cases (r : Nat) :
    (r % 4 = 0 ∧ r % 2 = 0) ∨ (r % 4 = 1 ∧ r % 2 = 1) ∨ (r % 4 = 2 ∧ r % 2 = 0) ∨
      (r % 4 = 3 ∧ r % 2 = 1) := by omega

theorem blk_ready (r : Nat) :
    ∀ c, plus (cntAt O 3 r 0 0 0 false) (some (.acq (O.ready (r % 4)))) c =
      cntAt O 3 r 1 0 0 false c := by
  rcases mod4_cases r with ⟨h4, h2⟩ | ⟨h4, h2⟩ | ⟨h4, h2⟩ | ⟨h4, h2⟩ <;> rw [h4] <;> tcnt_step

theorem blk_free (r : Nat) :
    ∀ c, plus (cntAt O 3 r 1 0 0 false) (some (.acq (O.free (r % 2)))) c =
      cntAt O 3 r 2 0 0 false c := by
  rcases mod4_cases r with ⟨h4, h2⟩ | ⟨h4, h2⟩ | ⟨h4, h2⟩ | ⟨h4, h2⟩ <;> rw [h2] <;> tcnt_step

theorem blk_rd (r i rd gs : Nat) :
    ∀ c, plus (cntAt O 3 r i rd gs false) (some .rd) c = cntAt O 3 r i (rd + 1) gs false c := by
  intro c; cases c <;> (tcnt_simp; try omega)

theorem blk_gather (r i rd gs : Nat) :
    ∀ c, plus (cntAt O 3 r i rd gs false) (some (.gather (O.raw (r % 2)))) c =
      cntAt O 3 r i rd (gs + 1) false c := by
  rcases mod4_cases r with ⟨h4, h2⟩ | ⟨h4, h2⟩ | ⟨h4, h2⟩ | ⟨h4, h2⟩ <;> rw [h2] <;> tcnt_step

theorem blk_raw (r : Nat) :
    ∀ c, plus (cntAt O 3 r 2 64 16 false) (some (.arrive (O.raw (r % 2)))) c =
      cntAt O 3 r 3 64 16 false c := by
  rcases mod4_cases r with ⟨h4, h2⟩ | ⟨h4, h2⟩ | ⟨h4, h2⟩ | ⟨h4, h2⟩ <;> rw [h2] <;> tcnt_step

/-- **The block's end**: the arrival on `valid_coord_free[r % 4]` starts block `r + 1`. -/
theorem blk_end (r : Nat) :
    ∀ c, plus (cntAt O 3 r 3 64 16 false) (some (.arrive (O.cfree (r % 4)))) c =
      cntAt O 3 (r + 1) 0 0 0 false c := by
  have a0 := ringUses_succ (S := 4) (s := 0) (by decide) r
  have a1 := ringUses_succ (S := 4) (s := 1) (by decide) r
  have a2 := ringUses_succ (S := 4) (s := 2) (by decide) r
  have a3 := ringUses_succ (S := 4) (s := 3) (by decide) r
  have b0 := ringUses_succ (S := 2) (s := 0) (by decide) r
  have b1 := ringUses_succ (S := 2) (s := 1) (by decide) r
  rcases mod4_cases r with ⟨h4, h2⟩ | ⟨h4, h2⟩ | ⟨h4, h2⟩ | ⟨h4, h2⟩ <;> rw [h4] <;> tcnt_step

/-- **The CTA barrier.** -/
theorem fin_bar {R : Nat} (c : Cnt) :
    plus (cntAt O 3 R 0 0 0 false) (some (.bar 12)) c = cntAt O 3 R 0 0 0 true c := by
  simp [plus, cntAt]

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Tma

end

section

public section

/-! # The TMA warp's gathers move 2304 bytes

A gather4 load reads its map from `%rd3049`, the main cache's descriptor slot of `param_1`
(`+ 768`) while the block is a main one (`isMain`), else the extra cache's (`+ 896`). Both are
`encodeKv` maps (`Pre.mapKVBind`, `Pre.mapExtraKvBind` when the extra cache is on), whose four-row
box moves `4 * 144` words of 4 bytes (`gather_bytes_of`, `gather_bytes`). A block with an extra
length word of zero is a main one (`isMain_of`): the block count is the main blocks'. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Tma
open PTX PTX.Proof
open PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Word

noncomputable section

variable {P : Params} {L : Launch} {m : Mem0} {g : Nat}

/-- **A gather4 load on a cache map moves 2304 bytes.** -/
theorem gather_bytes_of (hp : Pre P L m) {t : TState} {dst : Nat} {cs : List Opnd}
    {pol : Option Opnd} {pc : Nat} {e : Event} {o : Option TState} {x : Nat}
    (hf : Fires pc (eventTmpl Assumptions.all L g t
      (.cpTensor false false dst 0 (.reg 3049) cs 696 0 none .fourRows pol)) e o)
    (hm : t.regs 3049 = some (.bits 64 (BitVec.ofNat 64 (P.param1Base + x))))
    (hx : x = 768 ∨ (x = 896 ∧ P.extra_topk ≠ 0)) {a : Nat} {s : TensorCopy.Spec}
    (hk : e.kind = .tensorIssue a s) : TensorTransfer.bytes s.descriptor = 2304 := by
  obtain ⟨hma, -, d, hd, -, hdesc, -⟩ := tensorLoadCopy_ok (tensorIssueCopy hf hk)
  rw [tensorMapAddress_regBits hm] at hma
  obtain rfl := (Except.ok.inj hma).symm
  have h64 : (BitVec.ofNat 64 (P.param1Base + x)).toNat = P.param1Base + x := by
    have := hp.param1Range
    simp only [BitVec.toNat_ofNat]
    omega
  rw [h64] at hd
  rw [hdesc]
  rcases hx with rfl | ⟨rfl, hx⟩
  · rw [hp.mapKVBind] at hd
    have hb' := congrArg (fun y : (n : Nat) × TensorDescriptor.Descriptor n =>
      TensorTransfer.bytes (TensorMode.fourRows.transfer y.2)) (Option.some.inj hd)
    simp only at hb'
    refine hb'.symm.trans ?_
    simp [mapKv, encodeKv, TensorTransfer.bytes, TensorDescriptor.Descriptor.fourRows,
      TensorTile.rows, TensorTile.rowsOf, TensorTile.count, TensorTile.step,
      TensorDescriptor.Format.bytes]
  · rcases hp.mapExtraKvBind with h0 | hb
    · exact absurd h0 hx
    rw [hb] at hd
    have hb' := congrArg (fun y : (n : Nat) × TensorDescriptor.Descriptor n =>
      TensorTransfer.bytes (TensorMode.fourRows.transfer y.2)) (Option.some.inj hd)
    simp only at hb'
    refine hb'.symm.trans ?_
    simp [mapExtraKv, encodeKv, TensorTransfer.bytes, TensorDescriptor.Descriptor.fourRows,
      TensorTile.rows, TensorTile.rowsOf, TensorTile.count, TensorTile.step,
      TensorDescriptor.Format.bytes]

/-- The padded extra length of zero. -/
theorem padB0 : padB 0 = 0 := by
  apply BitVec.eq_of_toNat_eq
  simp [padB, andi, add32, addi, shru, shrs, r32, i32, truncBits, toSigned]
/-- With an extra length of zero the padded total is the main one. -/
theorem tot0_of (x : Nat) (hM : x < 2 ^ 32) :
    add32 (add32 (addi 0 63) (W x)) (sub32 (padB 0) (addi 0 63)) = W x := by
  rw [padB0, show (0 : BitVec 64) = W 0 from rfl, addi_Wm (by decide) (by decide), sub32_Wm,
    add32_Wm, add32_Wm]
  refine congrArg W ?_
  simp only [Int.reduceToNat]
  omega
/-- The main padded length is a 32-bit word. -/
theorem maxA_lt (a : BitVec 64) : (maxA a).toNat < 2 ^ 32 := by
  unfold maxA max32; split <;> simp [r32, truncBits]; omega
/-- **A block with an extra length word of zero is a main one.** -/
theorem isMain_of {d : D} (h : LoopOk d) (h1 : d.l1 = 0) : isMain d = true := by
  obtain ⟨hlt, -, hR, hr, hc, -⟩ := h
  have hA := maxA_lt d.l0
  have ht : tot d.l0 d.l1 = maxA d.l0 := by
    rw [h1]
    have h := tot0_of _ hA
    rwa [← eq_W] at h
  have hx : (tot d.l0 d.l1).toNat < 2 ^ 32 := by rw [ht]; exact hA
  have hb := word_ge64 hx hlt
  have hq := div64_word _ hb.1 hb.2
  rw [← eq_W] at hq
  have hRe : rounds d.l0 d.l1 = (tot d.l0 d.l1).toNat / 64 := by
    simp only [rounds, hlt, Bool.false_eq_true, ↓reduceIte]
    rw [show nblk d.l0 d.l1 = _ from hq]
    exact toNat_W (by omega)
  have hn : nmain d.l0 = W ((maxA d.l0).toNat / 64) := by
    have h := shru_int (n := 6) hA (by decide) (by decide)
    rw [← eq_W] at h
    exact h
  rw [ht] at hRe
  have hcn : d.cnt.toNat < 2 ^ 32 := by rw [hc]; simp [W]; omega
  simp only [isMain, hn, scmp]
  rw [eq_W d.cnt, r32_W hcn, r32_W (by omega)]
  simp only [PTX.compare, toNat_W (show d.cnt.toNat < 2 ^ 64 by omega),
    toNat_W (show (maxA d.l0).toNat / 64 < 2 ^ 64 by omega)]
  simp only [decide_eq_true_eq]
  omega

set_option linter.unusedSimpArgs false in
/-- **A gather moves 2304 bytes** when its block is a main one or the extra cache is on. -/
theorem gather_bytes (hp : Pre P L m) {d : D} {k : Fin 16} {t : TState} {ins : Instr}
    {e : Event} {o : Option TState} (hat : (sites P L g).AtD d t) (hs : d.site = .gather k)
    (hc : kernel.code[(sites P L g).pc d]? = some ins)
    (hf : Fires ((sites P L g).pc d) (eventTmpl Assumptions.all L g t ins.op) e o)
    (hmain : isMain d = true ∨ P.extra_topk ≠ 0) {a : Nat} {s : TensorCopy.Spec}
    (hk : e.kind = .tensorIssue a s) : TensorTransfer.bytes s.descriptor = 2304 := by
  have hx : (sel (isMain d) 768 896).toNat = 768 ∨
      ((sel (isMain d) 768 896).toNat = 896 ∧ P.extra_topk ≠ 0) := by
    cases hm : isMain d
    · rw [hm] at hmain
      exact .inr ⟨by simp [sel], hmain.resolve_left (by decide)⟩
    · exact .inl (by simp [sel])
  tma_state d
  obtain ⟨hpc, -, -, -, hF⟩ := hat
  simp only at hs
  subst hs
  fin_cases k <;>
  · try dsimp only [sites, facts, Site.pc, coordPc, Fin.isValue, Fin.val_zero, Fin.val_one,
      Fin.val_two] at hpc hc hf hF ⊢
    try simp only [Nat.reduceMul, Nat.reduceAdd, ↓reduceIte, Nat.reduceEqDiff,
      Fin.val_ofNat, Nat.reduceMod] at hpc hc hf hF ⊢
    have hreg := registerFact hF (r := 3049) (by decide)
    simp only [valueOf, values, dstVals, valuesLoop, valuesPre,
      List.lookup, List.cons_append, List.nil_append, Option.getD_some] at hreg
    obtain rfl := Option.some.inj (hc.symm.trans (by cert_code))
    exact gather_bytes_of hp hf hreg hx hk

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Tma

end

section

public section

/-! # The TMA warp's obligations at the coordinate loads and the gathers

The 16 shared loads of a block's coordinate quadruples, four `b32` elements each, continue on any
payload. An element stays at the load one sub-step on and keeps its value in `ac`;
the fourth continues at the next quadruple (after the first) or at the gather of the quadruple
before. The 16 four-row gathers continue at the next instruction (`advanceSite`). The
coordinate words are not facts, so these obligations are UB-tolerant (`StepAtU`): the segments
after them are `SegU`s (`tma_segU`), and a gather whose coordinates are not 32-bit words faults. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Tma
open PTX PTX.Proof

noncomputable section
set_option maxRecDepth 100000

variable {P : Params} {L : Launch} {m : Mem0} {g : Nat}

/-- The decoded load of quadruple `k`: four `b32` elements into the quadruple's registers. -/
theorem coord_code (k : Fin 16) : ∃ a : MemAccess,
    kernel.code[coordPc k]? = some ⟨none, .mem a⟩ ∧ (Op.mem a).isLocal = false ∧
      a.kind = .load ∧ a.nc = false ∧ a.ext = .same ∧ a.regs = ldRegs k := by
  fin_cases k
  all_goals exact ⟨_, by simp only [coordPc]; cert_code, rfl, rfl, rfl, rfl, rfl⟩

theorem ldRegs_nodup (k : Fin 16) : (ldRegs k).Nodup := by
  fin_cases k <;> decide

/-- The loaded values are in their registers. -/
theorem coordRegFacts : ∀ (t : TState) (ds : List Nat) (vs : List Value), ds.Nodup →
    Holds (setRegs t ds vs).regs (ds.zip vs)
  | _, [], _, _ => trivial
  | _, _ :: _, [], _ => trivial
  | t, d :: ds, v :: vs, hnd => by
    have hnd' := List.nodup_cons.mp hnd
    refine ⟨?_, coordRegFacts (setReg t d v) ds vs hnd'.2⟩
    show (setRegs (setReg t d v) ds vs).regs d = some v
    rw [PTX.EventFrame.setRegs_regs_of_not_mem hnd'.1]; simp [setReg]

/-- An element of a vector load into registers the facts do not name before it; the last element
adds the loaded words to the facts the segment after it starts from. -/
private theorem coordLoad {d : D} {dok : Value → D} {dbad : D} {a : MemAccess} {live : List Nat}
    {val : Nat → Value}
    (hc0 : kernel.code[(sites P L g).pc d]? = some ⟨none, .mem a⟩) (hl : (Op.mem a).isLocal = false)
    (hk : a.kind = .load) (hnc : a.nc = false) (he : a.ext = .same)
    (hok : ∀ x bs v, rebuild 3 bs = .ok v →
      (sites P L g).next d ⟨(sites P L g).pc d, .rd x bs⟩ = some (some (dok v)))
    (herr : ∀ x bs f, rebuild 3 bs = .error f →
      (sites P L g).next d ⟨(sites P L g).pc d, .rd x bs⟩ = some (some dbad))
    (mid : (sites P L g).sub d + 1 < a.regs.length → ∀ v,
      (sites P L g).pc (dok v) = (sites P L g).pc d ∧
      (sites P L g).sub (dok v) = (sites P L g).sub d + 1 ∧
      (sites P L g).acc (dok v) = (sites P L g).acc d ++ [v] ∧
      facts P L g (dok v) = facts P L g d ∧ (sites P L g).inv (dok v))
    (hF : facts P L g d = factsFrom live val)
    (hnd : a.regs.Nodup) {live' : List Nat} {val' : Value → Nat → Value}
    (hlive : ∀ r ∈ live', r ∈ a.regs ∨ r ∈ live)
    (hold : ∀ v, ∀ r ∈ live', r ∉ a.regs → val' v r = val r)
    (hnew : ∀ v, ∀ r ∈ live', r ∈ a.regs → (r, val' v r) ∈ a.regs.zip ((sites P L g).acc d ++ [v]))
    (last : ¬ (sites P L g).sub d + 1 < a.regs.length → ∀ v,
      (sites P L g).sub (dok v) = 0 ∧ (sites P L g).acc (dok v) = [] ∧
      (sites P L g).inv (dok v) ∧ SegU kernel Assumptions.all L g ((sites P L g).pc d + 1)
        (factsFrom live' (val' v))
        ((sites P L g).pc (dok v)) (facts P L g (dok v))) :
    (sites P L g).StepAt d where
  site := fun _ => ⟨_, hc0, hl, trivial⟩
  step := by
    intro t e u ins h hi hc hf
    obtain rfl := Option.some.inj (hc.symm.trans hc0)
    obtain ⟨x, bs, rfl, rfl⟩ := readFiring hk hnc hf he
    obtain ⟨hP, hS0, hA, hFl, hR⟩ := h
    cases hv : rebuild 3 bs with
    | error f =>
      have hd := V5.Core.Machine.dead_of_fault (K := kernel) (A := Assumptions.all)
        (L := L) (g := g) (f := f) (u := afterLoad t a.regs bs) (by simp [afterLoad, hv])
      obtain ⟨s, f', hr, hf⟩ := hd
      exact .inl (.inr ⟨dbad, s, herr x bs f hv, hr, .inr ⟨f', hf⟩⟩)
    | ok v =>
      by_cases hm : (sites P L g).sub d + 1 < a.regs.length
      · obtain ⟨hpc, hs, ha, hF', hinv⟩ := mid hm v
        have hm' : t.sub + 1 < a.regs.length := by rw [hS0]; exact hm
        have hu : afterLoad t a.regs bs = { t with sub := t.sub + 1, acc := t.acc ++ [v] } := by
          simp [afterLoad, hv, hm']
        rw [hu]
        refine .inl (.inr ⟨dok v, _, hok x bs v hv, .refl,
          .inl ⟨⟨?_, ?_, ?_, hFl, ?_⟩, hinv⟩⟩)
        · exact hP.trans hpc.symm
        · show t.sub + 1 = (sites P L g).sub (dok v)
          rw [hS0, hs]
        · show t.acc ++ [v] = (sites P L g).acc (dok v)
          rw [hA, ha]
        · rw [hF']; exact hR
      · obtain ⟨hs0, ha0, hinv, seg⟩ := last hm v
        have hm' : ¬ t.sub + 1 < a.regs.length := by rw [hS0]; exact hm
        have hu : afterLoad t a.regs bs =
            { setRegs t a.regs (t.acc ++ [v]) with pc := t.pc + 1, sub := 0, acc := [] } := by
          simp [afterLoad, hv, hm']
        rw [hu]
        obtain ⟨-, -, -, hskF⟩ := setRegsPreservesControl t a.regs (t.acc ++ [v])
        have hreg := hR
        rw [hF] at hreg
        have hz := coordRegFacts t a.regs (t.acc ++ [v]) hnd
        have hp : At { setRegs t a.regs (t.acc ++ [v]) with pc := t.pc + 1, sub := 0, acc := [] }
            ((sites P L g).pc d + 1) (factsFrom live' (val' v)) :=
          ⟨by show t.pc + 1 = _; rw [hP], rfl, rfl,
            by show (setRegs t a.regs (t.acc ++ [v])).fault = none; rw [hskF]; exact hFl,
            by
              refine holds_of_mem fun r w hm => ?_
              obtain ⟨r', hr', hw⟩ := List.mem_map.mp hm
              simp only [Prod.mk.injEq] at hw
              obtain ⟨rfl, rfl⟩ := hw
              have hz' : Holds (setRegs t a.regs (t.acc ++ [v])).regs
                  (a.regs.zip (accOf d ++ [v])) := by rw [← hA]; exact hz
              by_cases hin : r' ∈ a.regs
              · exact holds_mem hz' (hnew v r' hr' hin)
              · have hl : r' ∈ live := (hlive r' hr').resolve_left hin
                rw [hold v r' hr' hin]
                show (setRegs t a.regs (t.acc ++ [v])).regs r' = _
                rw [PTX.EventFrame.setRegs_regs_of_not_mem hin]
                exact holds_mem hreg (mem_factsFrom hl)⟩
        rcases seg _ hp with ⟨s, hr, hpc, hsub, hacc, hf, hF⟩ | ⟨s, f, hr, hf⟩
        · exact .inl (.inr ⟨dok v, s, hok x bs v hv, hr,
            .inl ⟨⟨hpc, hsub.trans hs0.symm, hacc.trans ha0.symm, hf, hF⟩, hinv⟩⟩)
        · exact .inl (.inr ⟨dok v, s, hok x bs v hv, hr, .inr ⟨f, hf⟩⟩)

/-- **An element of the load of quadruple `k`**, given the segment after its fourth. -/
theorem coord_step (k : Fin 16) (d : D)
    (hs : d.site = .coord0 k ∨ d.site = .coord1 k ∨ d.site = .coord2 k ∨ d.site = .coord3 k)
    (seg : ∀ d : D, d.site = .coord3 k → ∀ v, SegU kernel Assumptions.all L g (coordPc k + 1)
      (factsFrom (Regs.liveBefore (coordPc k + 1)) (valueOf P L g (afterQuad d k v)))
      (afterCoord k).pc (facts P L g (afterQuad d k v))) :
    (sites P L g).StepAt d := by
  obtain ⟨a, hc, hl, hk, hnc, he, hreg⟩ := coord_code k
  have hlen : a.regs.length = 4 := by rw [hreg]; fin_cases k <;> rfl
  have hnd : a.regs.Nodup := by rw [hreg]; exact ldRegs_nodup k
  tma_state d
  dsimp only at hs
  rcases hs with rfl | rfl | rfl | rfl
  · exact coordLoad (dok := fun v => ⟨.coord1 k, l0, l1, neg, cnt, buf, slot,
      pf, pr, { ac with w0 := v }, cp, cq⟩)
      (dbad := ⟨.coord1 k, l0, l1, neg, cnt, buf, slot, pf, pr, { ac with w0 := .pred false },
        cp, cq⟩)
      hc hl hk hnc he (fun x bs v hv => by simp [sites, succ, rdAny, hv, Except.toOption])
      (fun x bs f hf => by simp [sites, succ, rdAny, hf, Except.toOption])
      (fun _ _ => ⟨rfl, rfl, rfl, rfl, trivial⟩)
      rfl hnd (live' := []) (val' := fun _ _ => .pred false) (fun _ hr => nomatch hr)
      (fun _ _ hr => nomatch hr) (fun _ _ hr => nomatch hr)
      (fun hm => absurd (by simp [Site.sub, hlen]) hm)
  · exact coordLoad (dok := fun v => ⟨.coord2 k, l0, l1, neg, cnt, buf, slot,
      pf, pr, { ac with w1 := v }, cp, cq⟩)
      (dbad := ⟨.coord2 k, l0, l1, neg, cnt, buf, slot, pf, pr, { ac with w1 := .pred false },
        cp, cq⟩)
      hc hl hk hnc he (fun x bs v hv => by simp [sites, succ, rdAny, hv, Except.toOption])
      (fun x bs f hf => by simp [sites, succ, rdAny, hf, Except.toOption])
      (fun _ _ => ⟨rfl, rfl, rfl, rfl, trivial⟩)
      rfl hnd (live' := []) (val' := fun _ _ => .pred false) (fun _ hr => nomatch hr)
      (fun _ _ hr => nomatch hr) (fun _ _ hr => nomatch hr)
      (fun hm => absurd (by simp [Site.sub, hlen]) hm)
  · exact coordLoad (dok := fun v => ⟨.coord3 k, l0, l1, neg, cnt, buf, slot,
      pf, pr, { ac with w2 := v }, cp, cq⟩)
      (dbad := ⟨.coord3 k, l0, l1, neg, cnt, buf, slot, pf, pr, { ac with w2 := .pred false },
        cp, cq⟩)
      hc hl hk hnc he (fun x bs v hv => by simp [sites, succ, rdAny, hv, Except.toOption])
      (fun x bs f hf => by simp [sites, succ, rdAny, hf, Except.toOption])
      (fun _ _ => ⟨rfl, rfl, rfl, rfl, trivial⟩)
      rfl hnd (live' := []) (val' := fun _ _ => .pred false) (fun _ hr => nomatch hr)
      (fun _ _ hr => nomatch hr) (fun _ _ hr => nomatch hr)
      (fun hm => absurd (by simp [Site.sub, hlen]) hm)
  · have hn : ∀ x : D, x.site = afterCoord k → x.site.sub = 0 ∧ accOf x = [] := by
      intro x hx; rw [accOf, hx]; unfold afterCoord; split <;> exact ⟨rfl, rfl⟩
    refine coordLoad (dok := afterQuad ⟨.coord3 k, l0, l1, neg, cnt, buf,
      slot, pf, pr, ac, cp, cq⟩ k)
      (dbad := afterQuad ⟨.coord3 k, l0, l1, neg, cnt, buf, slot, pf, pr, ac, cp, cq⟩ k
        (.pred false))
      hc hl hk hnc he (fun x bs v hv => by simp [sites, succ, rdAny, hv, Except.toOption])
      (fun x bs f hf => by simp [sites, succ, rdAny, hf, Except.toOption])
      (fun hm => absurd hm (by simp [Site.sub, hlen]))
      rfl hnd (live' := Regs.liveBefore (coordPc k + 1))
      (val' := fun v => valueOf P L g
        (afterQuad ⟨.coord3 k, l0, l1, neg, cnt, buf, slot, pf, pr, ac, cp, cq⟩ k v))
      ?_ ?_ ?_ (fun _ v => ⟨(hn _ rfl).1, (hn _ rfl).2, trivial,
        seg ⟨.coord3 k, l0, l1, neg, cnt, buf, slot, pf, pr, ac, cp, cq⟩ rfl v⟩)
    · rw [hreg]; exact live_regs k
    · intro v r hr hn
      rw [hreg] at hn
      exact value_old k _ rfl v r hr hn
    · intro v r hr hin
      rw [hreg] at hin ⊢
      exact value_new k _ rfl v r hr hin

/-- The decoded gather `k`: its firing continues at the next instruction. -/
theorem gather_code (k : Fin 16) : ∃ op, kernel.code[(Site.gather k).pc]? = some ⟨none, op⟩ ∧
    op.isLocal = false ∧ ∀ {t u : TState} {e : Event},
      Fires (Site.gather k).pc (eventTmpl Assumptions.all L g t op) e (some u) →
        u = PTX.next t := by
  fin_cases k
  all_goals exact ⟨_, by simp only [Site.pc]; cert_code, rfl,
    fun hf => tensorIssueNext hf⟩

/-- The native gather step advances along its certified register path. -/
theorem gather_step (k : Fin 16) (d : D) (hs : d.site = .gather k)
    (seg : SegU kernel Assumptions.all L g ((Site.gather k).pc + 1) (facts P L g d)
      (afterGather k).pc (facts P L g { d with site := afterGather k })) :
    (sites P L g).StepAt d := by
  obtain ⟨op, hc, hl, ha⟩ := gather_code (L := L) (g := g) k
  have hsub : d.site.sub = 0 := by rw [hs]; rfl
  have hacc : accOf d = [] := by rw [accOf, hs]
  have hn : (afterGather k).sub = 0 := by unfold afterGather; split_ifs <;> rfl
  have hn' : accOf { d with site := afterGather k } = [] := by
    rw [accOf]; unfold afterGather; split_ifs <;> rfl
  apply advanceSite (C := sites P L g) (dn := { d with site := afterGather k })
    (by show kernel.code[d.site.pc]? = _; rw [hs]; exact hc) hl trivial
    (fun _ hf => ha (by rw [← hs]; exact hf)) (fun _ => by simp [sites, succ, hs])
    (fun _ ht => ⟨ht.1, ht.2.1.trans hsub, ht.2.2.1.trans hacc, ht.2.2.2⟩)
    (fun _ ht => ⟨ht.1, ht.2.1.trans hn.symm, ht.2.2.1.trans hn'.symm, ht.2.2.2⟩)
    trivial
  show SegU _ _ _ _ (d.site.pc + 1) _ _ _
  rw [hs]
  exact seg

/-- The segment after the load of quadruple `k`, from the facts with its four words. -/
theorem coord_seg (hp : Pre P L m) (k : Fin 16) (d : D) (hs : d.site = .coord3 k) (v : Value) :
    SegU kernel Assumptions.all L g (coordPc k + 1)
      (factsFrom (Regs.liveBefore (coordPc k + 1)) (valueOf P L g (afterQuad d k v)))
      (afterCoord k).pc (facts P L g (afterQuad d k v)) := by
  tma_state d
  dsimp only at hs
  subst hs
  fin_cases k
  · tma_segU
  · exact land_g0 hp _ rfl v
  all_goals tma_segU

/-- The segment after gather `k`. -/
theorem gather_seg (k : Fin 16) (d : D) (hs : d.site = .gather k) :
    SegU kernel Assumptions.all L g ((Site.gather k).pc + 1) (facts P L g d)
      (afterGather k).pc (facts P L g { d with site := afterGather k }) := by
  tma_state d
  dsimp only at hs
  subst hs
  fin_cases k <;> tma_segU

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Tma

end

section

public section

/-! # The TMA warp's election in its ledger

After the election every count of the reference invariant holds one election (`elect_one`), and
the only site whose event is an election is the election site, at pc 2165 with the full mask
(`ev_elect`; a hand-back fires no event of its own). A step from a site after the election
stays after it and is no hand-back (`succ_post`); a losing lane's election step is the
hand-back (`succ_lose`). For the proof that the role's lane won its election
(`Common/TmaWon.lean`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Tma
open PTX PTX.Proof

noncomputable section

variable {P : Params} {L : Launch} {g : Nat}

/-- **After the election the ledger holds one election.** -/
theorem elect_one {d : D} {n : Cnt → Nat} (hc : RefCore L g d n) (hs : d.site ≠ .elect) :
    n .elect = 1 := by
  tma_state d
  unfold RefCore at hc
  cases s <;> simp only [Site.inLoop, Bool.false_eq_true, ↓reduceIte] at hc
  case elect => exact absurd rfl hs
  case exit =>
    rcases hc with hc | hc <;> rw [hc .elect (by simp)] <;> simp [cntAt, proCnt, loopCnt]
  case outBar => rw [hc .elect (by simp)]; simp [cntAt, proCnt, loopCnt]
  all_goals first
    | (rw [hc.2 .elect (by simp)]; simp [cntAt, proCnt, loopCnt])
    | (rw [hc .elect (by simp)]; simp [cntAt, proCnt, loopCnt, Site.pro])

/-- **An election event is the election site's**, at pc 2165 with the full mask. -/
theorem ev_elect {d : D} {pc mk inst ld : Nat} (hl : ∀ s, d.site ≠ .leave s)
    (hev : Ev L g d ⟨pc, .elect mk inst ld⟩) :
    d.site = .elect ∧ pc = 2165 ∧ mk = 2 ^ 32 - 1 := by
  obtain ⟨hpc, hk⟩ := hev
  tma_state d
  simp only at hpc hk
  cases s <;> simp [EvK, Poll, RdAt] at hk
  case elect => exact ⟨rfl, hpc, by omega⟩
  case leave s => exact absurd rfl (hl s)

/-- A site after the election that is no hand-back. -/
@[expose]
def Post (s : Site) : Prop := s ≠ .elect ∧ ∀ i, s ≠ .leave i

/-- **A step from a site after the election stays after it.** -/
theorem succ_post {d d' : D} {f : Event} (hs : Post d.site)
    (h : succ P L g d f = some (some d')) : Post d'.site := by
  obtain ⟨hs, hl⟩ := hs
  tma_state d
  cases s <;> simp only [succ, ncWord, rdAny, word32, poll, afterQuad] at h
  case elect => exact absurd rfl hs
  case leave i => exact absurd rfl (hl i)
  all_goals ((repeat' split at h) <;> simp only [Option.some.injEq, reduceCtorEq] at h <;> subst h)
  all_goals simp [Post, afterTopk, lensD, loopEntry, loopEnd, afterCoord, afterGather]
  all_goals (split_ifs <;> simp)

/-- **A losing lane's election step is the hand-back.** -/
theorem succ_lose {d d' : D} (hs : d.site = .elect) {pc mk inst ld : Nat}
    (hld : PTX.laneOf L g ≠ ld) (h : succ P L g d ⟨pc, .elect mk inst ld⟩ = some (some d')) :
    d' = { d with site := .leave (idleFirst P L g) } := by
  tma_state d
  simp only at hs
  subst hs
  simp only [succ, electNext, hld, ↓reduceIte, Option.some.injEq] at h
  exact h.symm

/-- **The elected lane's first state after the election** is after it, with the extra length
word of the parameters. -/
theorem lead_post (d : D) :
    Post (leadNext P L g d).site ∧ (leadNext P L g d).l1 = pw P.extra_topk := by
  unfold leadNext afterTopk lensD
  split_ifs <;> simp [Post]

/-- **A step keeps the extra length word** except at the election and the extra length load. -/
theorem l1_step {d a : D} {f : Event} (he : d.site ≠ .elect) (hx : d.site ≠ .loadExtra)
    (h : succ P L g d f = some (some a)) : a.l1 = d.l1 := by
  tma_state d
  cases s <;> simp only [succ, ncWord, rdAny, word32, poll, afterQuad] at h
  case elect => exact absurd rfl he
  case loadExtra => exact absurd rfl hx
  all_goals ((repeat' split at h) <;> simp only [Option.some.injEq, reduceCtorEq] at h <;> subst h)
  all_goals simp [afterTopk, lensD, loopEntry, loopEnd]
  all_goals (split_ifs <;> simp)

/-- **Only a gather issues a tensor load.** -/
theorem ev_gather {d : D} {e : Event} {a : Nat} {s : TensorCopy.Spec}
    (hl : ∀ i, d.site ≠ .leave i) (hev : Ev L g d e) (hk : e.kind = .tensorIssue a s) :
    ∃ k, d.site = .gather k := by
  obtain ⟨-, hK⟩ := hev
  tma_state d
  cases s <;> simp [EvK, Poll, RdAt, hk] at hK
  case gather k => exact ⟨k, rfl⟩
  case leave i => exact absurd rfl (hl i)

/-- **Only the two arrival sites arrive.** -/
theorem ev_arrive {d : D} {e : Event} {l : Loc} {tx c : Nat} {r : Bool} {sc : MbarScope}
    (hl : ∀ i, d.site ≠ .leave i) (hev : Ev L g d e) (hk : e.kind = .arrive l tx c r sc) :
    d.site = .rawArrive ∨ d.site = .coordFree := by
  obtain ⟨-, hK⟩ := hev
  tma_state d
  cases s <;> simp [EvK, Poll, RdAt, hk] at hK
  case rawArrive => exact .inl rfl
  case coordFree => exact .inr rfl
  case leave i => exact absurd rfl (hl i)

/-- **A step keeps both length words** off the election and the two length loads, and never
returns to a length load. -/
theorem words_step {d a : D} {f : Event} (he : d.site ≠ .elect) (ht : d.site ≠ .loadTopk)
    (hx : d.site ≠ .loadExtra) (h : succ P L g d f = some (some a)) :
    a.l0 = d.l0 ∧ a.l1 = d.l1 ∧ a.site ≠ .loadTopk ∧ a.site ≠ .loadExtra := by
  tma_state d
  cases s <;> simp only [succ, ncWord, rdAny, word32, poll, afterQuad] at h
  case elect => exact absurd rfl he
  case loadTopk => exact absurd rfl ht
  case loadExtra => exact absurd rfl hx
  all_goals ((repeat' split at h) <;> simp only [Option.some.injEq, reduceCtorEq] at h <;> subst h)
  all_goals simp [loopEntry, loopEnd, afterCoord, afterGather]
  all_goals (split_ifs <;> simp)

/-- **Only the CTA barrier steps to the exit** after the election. -/
theorem succ_exit {d a : D} {f : Event} (hs : Post d.site) (h : succ P L g d f = some (some a))
    (hx : a.site = .exit) : d.site = .outBar := by
  obtain ⟨hs, hl⟩ := hs
  tma_state d
  cases s <;> simp only [succ, ncWord, rdAny, word32, poll, afterQuad] at h
  case elect => exact absurd rfl hs
  case leave i => exact absurd rfl (hl i)
  case outBar => rfl
  all_goals ((repeat' split at h) <;> simp only [Option.some.injEq, reduceCtorEq] at h <;> subst h)
  all_goals simp [afterTopk, lensD, loopEntry, loopEnd, afterCoord, afterGather] at hx
  all_goals split_ifs at hx

/-- **Only the exit site exits.** -/
theorem ev_exit {d : D} {e : Event} (hl : ∀ i, d.site ≠ .leave i) (hev : Ev L g d e)
    (hk : e.kind = .exit) : d.site = .exit := by
  obtain ⟨-, hK⟩ := hev
  tma_state d
  cases s <;> simp [EvK, Poll, RdAt, hk] at hK
  case exit => rfl
  case leave i => exact absurd rfl (hl i)

/-- **The elected lane of a CTA inside the batch** goes to a length load or the wait on
`bar_q_utccp`. -/
theorem lead_site (d : D) (hb : Word.scmp .ge .s (r2W L g) (pw P.b) = false) :
    (leadNext P L g d).site = .loadTopk ∨ (leadNext P L g d).site = .loadExtra ∨
      (leadNext P L g d).site = .qWait := by
  unfold leadNext afterTopk lensD
  simp only [hb, Bool.false_eq_true, ite_false]
  split_ifs <;> simp

/-- The elected lane of a CTA inside the batch does not exit at once. -/
theorem lead_ne_exit (d : D) (hb : Word.scmp .ge .s (r2W L g) (pw P.b) = false) :
    (leadNext P L g d).site ≠ .exit := by
  rcases lead_site d hb with h | h | h <;> rw [h] <;> simp

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Tma

end

section

public section

/-! # The TMA warp's reference invariant across one step: the tools

`RefCore` at a prologue site and at a loop site (`core_pro`, `core_loop`); the objects of the event
table as the launch's objects for the block's slots (`ready_of`, `free_of`, …); a step from a
prologue or loop place to the next (`pro_to`, `loop_to`), a poll's two outcomes (`pro_wait`,
`loop_wait`), and an event of a state with a successor is at a pc of the role (`inRole_next`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Tma
open PTX PTX.Proof
open PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Word

noncomputable section

variable {P : Params} {L : Launch} {g : Nat}

/-- A prologue site: neither in the loop nor the barrier or the exit. -/
@[expose]
def ProSite (s : Site) : Prop := s.inLoop = false ∧ s ≠ .exit ∧ s ≠ .outBar

theorem core_pro {d : D} {n : Cnt → Nat} (h : ProSite d.site) :
    RefCore L g d n ↔ ∀ c, c ≠ .ub → n c = cntAt (objs L g) d.site.pro 0 0 0 0 false c := by
  obtain ⟨h1, h2, h3⟩ := h
  unfold RefCore
  split
  · contradiction
  · contradiction
  · simp only [h1, Bool.false_eq_true, ↓reduceIte]

theorem core_loop {d : D} {n : Cnt → Nat} (h : d.site.inLoop = true) :
    RefCore L g d n ↔ LoopOk d ∧
      ∀ c, c ≠ .ub →
        n c = cntAt (objs L g) 3 d.cnt.toNat d.site.stage d.site.rdN d.site.gN false c := by
  unfold RefCore
  split
  · rename_i hs; rw [hs] at h; cases h
  · rename_i hs; rw [hs] at h; cases h
  · simp only [h, ↓reduceIte]

/-! ### The objects -/

theorem qUt_eq : (objs L g).qUt = smLoc L g (qUtW L) 0 := by unfold objs qUtL; rfl
theorem last_eq : (objs L g).last = smLoc L g (lastW L) 0 := by unfold objs lastL; rfl

section
variable {d : D} {b : Nat}

theorem ready_of (h : d.slot = W b) : smLoc L g (readyW L d) 0 = (objs L g).ready b := by
  unfold objs readyL; dsimp only; rw [← h]
theorem cfree_of (h : d.slot = W b) : smLoc L g (cfreeW L d) 0 = (objs L g).cfree b := by
  unfold objs cfreeL; dsimp only; rw [← h]
theorem free_of (h : d.buf = W b) : smLoc L g (freeW L d) 0 = (objs L g).free b := by
  unfold objs freeL; dsimp only; rw [← h]
theorem raw_of (h : d.buf = W b) : smLoc L g (rawW L d) 0 = (objs L g).raw b := by
  unfold objs rawL; dsimp only; rw [← h]
end

/-! ### Steps -/

/-- A prologue step to a prologue site. -/
theorem pro_to {d d' : D} {n : Cnt → Nat} {e : Event} {X : Option Cnt}
    (hpc : inRole e = true) (hk : kindOf e = X) (hd : ProSite d.site) (hd' : ProSite d'.site)
    (hJ : RefCore L g d n)
    (hc : ∀ c, plus (cntAt (objs L g) d.site.pro 0 0 0 0 false) X c =
      cntAt (objs L g) d'.site.pro 0 0 0 0 false c) :
    RefCore L g d' (V5.SiteMachine.bump cls n e) :=
  (core_pro hd').2 (bump_kind hpc ((core_pro hd).1 hJ) fun c _ => hk ▸ hc c)

/-- A step inside a block that keeps the loop's words. -/
theorem loop_to {d d' : D} {n : Cnt → Nat} {e : Event} {X : Option Cnt}
    (hpc : inRole e = true) (hk : kindOf e = X) (hd : d.site.inLoop = true)
    (hd' : d'.site.inLoop = true) (hw : LoopOk d → LoopOk d') (hcnt : d'.cnt = d.cnt)
    (hJ : RefCore L g d n)
    (hc : ∀ c, plus (cntAt (objs L g) 3 d.cnt.toNat d.site.stage d.site.rdN d.site.gN false) X c =
      cntAt (objs L g) 3 d.cnt.toNat d'.site.stage d'.site.rdN d'.site.gN false c) :
    RefCore L g d' (V5.SiteMachine.bump cls n e) := by
  obtain ⟨hL, hn⟩ := (core_loop hd).1 hJ
  refine (core_loop hd').2 ⟨hw hL, ?_⟩
  rw [hcnt]
  exact bump_kind hpc hn fun c _ => hk ▸ hc c

/-- The class of a poll: its object's when it succeeds, none when it fails. -/
theorem kindOf_poll {e : Event} {l : Loc} {q : Nat} {ok : Bool} {sc : MbarScope}
    (h : e.kind = .wait l q ok true sc) : kindOf e = if ok then some (.acq l) else none := by
  cases ok <;> simp [kindOf, h]

/-- A poll's successor: its site when it succeeds, the state when it fails. -/
theorem poll_eq {d d' e} {d₁ : D} {l : Loc} {q : Nat} {ok : Bool} {sc : MbarScope}
    (hk : e.kind = .wait l q ok true sc) (h : poll d e d₁ = some (some d')) :
    d' = if ok then d₁ else d := by
  simp only [poll, hk, Option.some.injEq] at h
  exact h.symm

/-- A poll at a prologue site to a prologue site. -/
theorem pro_wait {d d' d₁ : D} {n : Cnt → Nat} {e : Event} {l : Loc} {q : Nat} {ok : Bool}
    {sc : MbarScope} (hpc : inRole e = true) (hk : e.kind = .wait l q ok true sc)
    (hd : ProSite d.site) (h₁ : ProSite d₁.site) (hJ : RefCore L g d n)
    (hn : poll d e d₁ = some (some d'))
    (hc : ∀ c, plus (cntAt (objs L g) d.site.pro 0 0 0 0 false) (some (.acq l)) c =
      cntAt (objs L g) d₁.site.pro 0 0 0 0 false c) :
    RefCore L g d' (V5.SiteMachine.bump cls n e) := by
  rw [poll_eq hk hn]
  have hK := kindOf_poll hk
  cases ok
  · exact pro_to hpc hK hd hd hJ fun c => by simp [plus_none']
  · exact pro_to hpc hK hd h₁ hJ hc

/-- A poll at a loop site to a loop site with the same words. -/
theorem loop_wait {d d' : D} {s : Site} {n : Cnt → Nat} {e : Event} {l : Loc} {q : Nat}
    {ok : Bool} {sc : MbarScope} (hpc : inRole e = true) (hk : e.kind = .wait l q ok true sc)
    (hd : d.site.inLoop = true) (hs : s.inLoop = true) (hJ : RefCore L g d n)
    (hn : poll d e { d with site := s } = some (some d'))
    (hc : ∀ c, plus (cntAt (objs L g) 3 d.cnt.toNat d.site.stage d.site.rdN d.site.gN false)
      (some (.acq l)) c = cntAt (objs L g) 3 d.cnt.toNat s.stage s.rdN s.gN false c) :
    RefCore L g d' (V5.SiteMachine.bump cls n e) := by
  rw [poll_eq hk hn]
  have hK := kindOf_poll hk
  cases ok
  · exact loop_to hpc hK hd hd id rfl hJ fun c => by simp [plus_none']
  · exact loop_to (d' := { d with site := s }) hpc hK hd hs id rfl hJ hc

/-- The sites but the exit and the hand-back are at pcs of the role. -/
theorem site_inRole {s : Site} (h1 : s ≠ .exit) (h2 : ∀ i, s ≠ .leave i) :
    2165 ≤ s.pc ∧ s.pc ≤ 2330 := by
  cases s with
  | exit => exact absurd rfl h1
  | leave i => exact absurd rfl (h2 i)
  | coord0 k | coord1 k | coord2 k | coord3 k =>
    have := k.isLt; simp only [Site.pc, coordPc]; split_ifs <;> omega
  | gather k => have := k.isLt; simp only [Site.pc]; split_ifs <;> omega
  | _ => decide

/-- **An event a state follows is at a pc of the role.** -/
theorem inRole_next {d d' : D} {e : Event} (hpc : e.pc = d.site.pc)
    (hn : succ P L g d e = some (some d')) : inRole e = true := by
  have h1 : d.site ≠ .exit := fun h => by simp [succ, h] at hn
  have h2 : ∀ i, d.site ≠ .leave i := fun i h => by simp [succ, h] at hn
  have := site_inRole h1 h2
  simp only [inRole, hpc, decide_eq_true_eq]
  exact this

/-- A length load's successor is the transition at the word. -/
theorem word_next {e : Event} {f : BitVec 64 → D} {d' : D}
    (h : ncWord e f = some (some d')) : ∃ x, d' = f x := by
  unfold ncWord at h
  split at h
  · split at h
    · unfold word32 at h
      split at h
      · exact ⟨_, (Option.some.inj (Option.some.inj h)).symm⟩
      · cases h
    · cases h
  · cases h

/-- A coordinate element's successor is the transition at some value. -/
theorem rd_next {e : Event} {f : Value → D} {d' : D}
    (h : rdAny e f = some (some d')) : ∃ v, d' = f v := by
  unfold rdAny at h
  split at h
  · exact ⟨_, (Option.some.inj (Option.some.inj h)).symm⟩
  · cases h

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Tma

end

section

public section

/-! # The TMA warp's obligation at the election

The lanes that lose the election walk to the idle code's first event (`lose_walk`); the elected
lane's walk is cut at pc 2177 (`lead_head`, `LeadParams.lean`), after which the branches on the
length pointers reach the first length load, the second or the wait on `bar_q_utccp`, each one
declaration (`lead_topk`, `lead_extra`, `lead_q`). -/

/-! # The elected lane's parameter reads

After the election the elected lane reads the batch (pc 2170) and, inside the batch, the two
length pointers and the two length budgets from `param_0` (pcs 2173–2176). Each read is a step of
`seg_ldParam0`; the symbolic walk takes the code between them. `lead_head` is the elected lane's
walk from the election to pc 2177 inside the batch, `lead_exit` its return beyond it. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Tma
open PTX PTX.Proof

noncomputable section
set_option maxRecDepth 100000

variable {P : Params} {L : Launch} {m : Mem0} {g : Nat}

abbrev electRegs (ld : Nat) (F : List (Nat × Value)) : List (Nat × Value) :=
  (Regs.reg_elect_7_dst0, .bits 32 (BitVec.ofNat 64 ld)) :: F

/-- The facts after the batch read (pc 2171). -/
noncomputable abbrev F2171 (P : Params) (L : Launch) (g : Nat) (d : D) : List (Nat × Value) :=
  (664, .bits 32 (BitVec.ofNat 64 (leNat P.b 0 (32 / 8)))) ::
    factsFrom (Regs.liveBefore 2170) (valueOf P L g { d with site := .elect })

/-- The facts at pc 2173, inside the batch. -/
noncomputable abbrev F2173 (P : Params) (L : Launch) (g : Nat) (d : D) : List (Nat × Value) :=
  factsFrom (Regs.liveBefore 2173) (valueOf P L g { d with site := .elect })

/-- The facts after the four parameter reads (pc 2177). -/
noncomputable abbrev F2177 (P : Params) (L : Launch) (g : Nat) (d : D) : List (Nat × Value) :=
  (2963, .bits 32 (BitVec.ofNat 64 (leNat P.extra_topk 0 (32 / 8)))) ::
    (3008, .bits 64 (BitVec.ofNat 64 (leNat (P.extraTopkLenBase.getD 0) 0 (64 / 8)))) ::
    (2962, .bits 32 (BitVec.ofNat 64 (leNat P.topk 0 (32 / 8)))) ::
    (3007, .bits 64 (BitVec.ofNat 64 (leNat (P.topkLenBase.getD 0) 0 (64 / 8)))) ::
    F2173 P L g d

/-- The elected lane from the election to the batch read. -/
theorem lead_b (hp : Pre P L m) (d : D) (ld : Nat) :
    ∃ n, Seg kernel Assumptions.all L g n 2166 ((Regs.reg_elect_7_dst1, Value.pred true) ::
      electRegs ld (facts P L g { d with site := .elect })) 2171
      (F2171 P L g d) := by
  dsimp only [electRegs]
  refine certThen (q := 2170) (H := factsFrom (Regs.liveBefore 2170)
    (valueOf P L g { d with site := .elect })) ?_ ⟨1, ?_⟩
  · cert_span using (intro t h; cert_path h)
  · exact seg_ldParam0 (g := g) (pc := 2170) (w := 32) (off := 0) (d := 664) (x := P.b)
      (ty := .int .b 32) hp
      (by rw [show kernel.code[2170]? = _ from (mla_code% 2170)]; rfl) (by simp [p0fields])
      (mem_factsFrom (r := 2991) (by decide)) (by fresh_fact) (by decide) (by decide)
      (by decide) (by decide) (by decide) rfl rfl

/-- The four parameter reads (pcs 2173–2176). -/
theorem lead_params (hp : Pre P L m) (d : D) :
    ∃ n, Seg kernel Assumptions.all L g n 2173 (F2173 P L g d) 2177 (F2177 P L g d) := by
  have h0 : (2991, Value.ptr 64 false (.param (param "0")) 0) ∈ F2173 P L g d :=
    mem_factsFrom (r := 2991) (by decide)
  refine ⟨_, (seg_ldParam0 (g := g) (pc := 2173) (w := 64) (off := 80) (d := 3007)
    (x := P.topkLenBase.getD 0) (ty := .int .b 64) hp
      (by rw [show kernel.code[2173]? = _ from (mla_code% 2173)]; rfl)
    (by simp [p0fields]) h0 (by fresh_fact) (by decide) (by decide) (by decide) (by decide)
    (by decide) rfl rfl).comp ((seg_ldParam0 (g := g) (pc := 2174) (w := 32) (off := 40)
    (d := 2962) (x := P.topk) (ty := .int .b 32) hp
      (by rw [show kernel.code[2174]? = _ from (mla_code% 2174)]; rfl)
    (by simp [p0fields]) (List.mem_cons_of_mem _ h0)
    (List.forall_mem_cons.mpr ⟨by simp, by fresh_fact⟩)
    (by decide) (by decide) (by decide) (by decide) (by decide) rfl rfl).comp
    ((seg_ldParam0 (g := g) (pc := 2175) (w := 64) (off := 144) (d := 3008)
    (x := P.extraTopkLenBase.getD 0) (ty := .int .b 64) hp
      (by rw [show kernel.code[2175]? = _ from (mla_code% 2175)]; rfl)
    (by simp [p0fields]) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h0))
    (List.forall_mem_cons.mpr ⟨by simp, List.forall_mem_cons.mpr ⟨by simp, by fresh_fact⟩⟩)
    (by decide) (by decide) (by decide) (by decide) (by decide) rfl rfl).comp
    (seg_ldParam0 (g := g) (pc := 2176) (w := 32) (off := 120) (d := 2963)
    (x := P.extra_topk) (ty := .int .b 32) hp
      (by rw [show kernel.code[2176]? = _ from (mla_code% 2176)]; rfl)
    (by simp [p0fields])
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h0)))
    (List.forall_mem_cons.mpr ⟨by simp, List.forall_mem_cons.mpr ⟨by simp,
      List.forall_mem_cons.mpr ⟨by simp, by fresh_fact⟩⟩⟩)
    (by decide) (by decide) (by decide) (by decide) (by decide) rfl rfl)))⟩

private abbrev batchTest (P : Params) (L : Launch) (g : Nat) :=
  Word.scmp .ge .s (r2W L g) (pw P.b)

private abbrev batchFacts (P : Params) (L : Launch) (g : Nat) (d : D) :=
  (48, Value.pred (batchTest P L g)) :: F2171 P L g d

private theorem batchTestStep (d : D) :
    Seg kernel Assumptions.all L g 1 2171 (F2171 P L g d) 2172 (batchFacts P L g d) := by
  intro t ht
  cert_path ht

private theorem batchBranch (d : D) (b : Bool) (hb : batchTest P L g = b) :
    Seg kernel Assumptions.all L g 2 2171 (F2171 P L g d)
      (if b then 3611 else 2173) (batchFacts P L g d) := by
  refine (batchTestStep d).comp (exactBranch b (mla_code% 2172)
    bra_rule noSegments.segFreePc ?_)
  rw [← hb]
  exact List.mem_cons_self

/-- **The elected lane inside the batch**, from the election to pc 2177. -/
theorem lead_head (hp : Pre P L m) (d : D) (ld : Nat)
    (hb : ¬ Word.scmp Cmp.ge IType.s (r2W L g) (pw P.b) = true) :
    ∃ n, Seg kernel Assumptions.all L g n 2166 ((4117, Value.pred true) ::
      electRegs ld (facts P L g { d with site := .elect })) 2177
      (F2177 P L g d) := by
  refine certThen (lead_b hp d ld) (certThen (q := 2173) (H := F2173 P L g d) ?_
    (lead_params hp d))
  refine ⟨2, (batchBranch d false (Bool.eq_false_iff.mpr hb)).weaken_end ?_⟩
  intro R hR
  refine holds_factsFrom_mono hR.2.2 ?_
  decide +kernel

/-- **The elected lane beyond the batch** returns. -/
theorem lead_exit (hp : Pre P L m) (d : D) (ld : Nat)
    (hb : Word.scmp Cmp.ge IType.s (r2W L g) (pw P.b) = true) :
    ∃ n, Seg kernel Assumptions.all L g n 2166 ((4117, Value.pred true) ::
      electRegs ld (facts P L g { d with site := .elect })) 3611
      (factsFrom (Regs.liveBefore 3611) (valueOf P L g
        { d with site := .exit, l0 := pw P.topk, l1 := pw P.extra_topk })) := by
  refine certThen (lead_b hp d ld) ?_
  refine ⟨2, (batchBranch d true hb).weaken_end ?_⟩
  intro R _
  change Holds R []
  exact trivial

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Tma

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Tma
open PTX PTX.Proof

noncomputable section
set_option maxRecDepth 100000

variable {P : Params} {L : Launch} {m : Mem0} {g : Nat}

private abbrev mainFacts (P : Params) (L : Launch) (g : Nat) (d : D) :=
  (49, Value.pred (topkUnset P)) :: F2177 P L g d

private theorem leadMainTest (d : D) :
    Seg kernel Assumptions.all L g 1 2177 (F2177 P L g d) 2178 (mainFacts P L g d) := by
  intro t ht
  cert_path ht

private theorem leadParamsForExtra (d : D) {R : Nat → Option Value}
    (h : Holds R (mainFacts P L g d)) :
    Holds R ((2962, .bits 32 (pw P.topk)) ::
      readExtraInputs P L g { d with l1 := pw P.extra_topk }) := by
  exact ⟨h.2.2.2.1, registerFact (r := 460) h.2.2.2.2.2 (by cert_reg_mem),
    h.2.1, registerFact (r := 2990) h.2.2.2.2.2 (by cert_reg_mem), h.2.2.1, trivial⟩

private theorem leadExtraTest (d : D) (h : topkUnset P = true) :
    Seg kernel Assumptions.all L g 8 2177 (F2177 P L g d) 2188
      (extraFacts P L g { d with l0 := pw P.topk, l1 := pw P.extra_topk }) := by
  have hmem : (49, Value.pred true) ∈ mainFacts P L g d := by
    rw [← h]
    exact List.mem_cons_self
  exact ((leadMainTest d).comp (exactBranch true (mla_code% 2178)
    bra_rule noSegments.segFreePc hmem)).comp
    ((extraPad { d with l0 := pw P.topk, l1 := pw P.extra_topk } (pw P.topk)).weaken_start
      fun _ hR => leadParamsForExtra d hR)

set_option hygiene false in
theorem lead_q (d : D) (h1 : eqz64 (pw8 (P.topkLenBase.getD 0)) = true)
    (h2 : eqz64 (pw8 (P.extraTopkLenBase.getD 0)) = true) :
    ∃ n, Seg kernel Assumptions.all L g n 2177 (F2177 P L g d) 2205
      (factsFrom (Regs.liveBefore 2205) (valueOf P L g
        { d with site := .qWait, l0 := pw P.topk, l1 := pw P.extra_topk })) := by
  exact ⟨22, (leadExtraTest d h1).comp
    (extraTruePath { d with l0 := pw P.topk, l1 := pw P.extra_topk } h2)⟩

set_option hygiene false in
theorem lead_extra (d : D) (h1 : eqz64 (pw8 (P.topkLenBase.getD 0)) = true)
    (h2 : ¬ eqz64 (pw8 (P.extraTopkLenBase.getD 0)) = true) :
    ∃ n, Seg kernel Assumptions.all L g n 2177 (F2177 P L g d) 2191
      (factsFrom (Regs.liveBefore 2191) (valueOf P L g
        { d with site := .loadExtra, l0 := pw P.topk, l1 := pw P.extra_topk })) := by
  exact ⟨11, (leadExtraTest d h1).comp
    (extraFalsePath { d with l0 := pw P.topk, l1 := pw P.extra_topk }
      (Bool.eq_false_iff.mpr h2))⟩

private abbrev leadTopkInputs (P : Params) (L : Launch) (g : Nat) : List (Nat × Value) :=
  [(460, w32 (r2W L g)), (2963, w32 (pw P.extra_topk)), (2990, tmaParam1Base),
    (3007, .bits 64 (pw8 (P.topkLenBase.getD 0))), (3008, extraLengthPointer P)]

private abbrev leadTopkWide (P : Params) (L : Launch) (g : Nat) :=
  (3046, Value.bits 64 (Word.mulWide .u (r2W L g) 4)) :: leadTopkInputs P L g

private theorem leadTopkMul :
    Seg kernel Assumptions.all L g 1 2179 (leadTopkInputs P L g) 2180 (leadTopkWide P L g) := by
  intro t ht
  cert_path ht

private abbrev leadTopkAfter (P : Params) (L : Launch) (g : Nat) : List (Nat × Value) :=
  [(460, w32 (r2W L g)), (2963, w32 (pw P.extra_topk)), (Regs.param1Base, tmaParam1Base),
    (3008, extraLengthPointer P),
    (3045, .bits 64 (Word.add64 (pw8 (P.topkLenBase.getD 0)) (Word.mulWide .u (r2W L g) 4)))]

private theorem leadTopkFacts_eq (d : D) :
    facts P L g { d with site := .loadTopk, l0 := pw P.topk, l1 := pw P.extra_topk } =
      leadTopkAfter P L g := rfl

private theorem leadTopkAdd (d : D) :
    Seg kernel Assumptions.all L g 1 2180 (leadTopkWide P L g) 2181
      (facts P L g { d with site := .loadTopk, l0 := pw P.topk, l1 := pw P.extra_topk }) := by
  rw [leadTopkFacts_eq]
  intro t ht
  cert_path ht

private theorem leadParamsForTopk (d : D) {R : Nat → Option Value}
    (h : Holds R (mainFacts P L g d)) : Holds R (leadTopkInputs P L g) := by
  exact ⟨registerFact (r := 460) h.2.2.2.2.2 (by cert_reg_mem), h.2.1,
    registerFact (r := 2990) h.2.2.2.2.2 (by cert_reg_mem), h.2.2.2.2.1, h.2.2.1, trivial⟩

set_option hygiene false in
theorem lead_topk (d : D) (h1 : ¬ eqz64 (pw8 (P.topkLenBase.getD 0)) = true) :
    ∃ n, Seg kernel Assumptions.all L g n 2177 (F2177 P L g d) 2181
      (factsFrom (Regs.liveBefore 2181) (valueOf P L g
        { d with site := .loadTopk, l0 := pw P.topk, l1 := pw P.extra_topk })) := by
  have hmem : (49, Value.pred false) ∈ mainFacts P L g d := by
    rw [← Bool.eq_false_iff.mpr h1]
    exact List.mem_cons_self
  exact ⟨4, ((leadMainTest d).comp (exactBranch false (mla_code% 2178)
    bra_rule noSegments.segFreePc hmem)).comp
    ((leadTopkMul.comp (leadTopkAdd d)).weaken_start fun _ hR => leadParamsForTopk d hR)⟩

/-- **A lane that loses the election** walks the idle code's local prefix to its first event. -/
theorem lose_walk (hp : Pre P L m) (d : D) (ld : Nat) :
    ∃ n, Seg kernel Assumptions.all L g n 2166 ((Regs.reg_elect_7_dst1, Value.pred false) ::
      electRegs ld (facts P L g { d with site := .elect }))
      (idleFirst P L g).pc (idleEnd P L g (idleFirst P L g)) := by
  refine certThen (q := 2587) (H := idleWk0 L g) ?_ (IdleWalk.walk hp)
  dsimp only [electRegs]
  cert_span using (intro t h; cert_path h)

private theorem leadWalk (hp : Pre P L m) (d : D) (ld : Nat) :
    ∃ n, Seg kernel Assumptions.all L g n 2166 ((Regs.reg_elect_7_dst1, .pred true) ::
        electRegs ld (facts P L g { d with site := .elect }))
      (leadNext P L g { d with site := .elect }).site.pc
      (facts P L g (leadNext P L g { d with site := .elect })) := by
  by_cases hb : Word.scmp Cmp.ge IType.s (r2W L g) (pw P.b) = true
  · simp only [leadNext, hb, ite_true]
    exact lead_exit hp d ld hb
  · refine certThen (lead_head hp d ld hb) ?_
    simp only [leadNext, hb, Bool.false_eq_true, ↓reduceIte, afterTopk, lensD]
    split_ifs with h1 h2
    · exact lead_q d h1 h2
    · exact lead_extra d h1 h2
    · exact lead_topk d h1

/-- The election assigns the leader and certifies both paths out of the site. -/
theorem stepAt_elect (hp : Pre P L m) (d : D) (hs : d.site = .elect) :
    (sites P L g).toInline.StepAt d := by
  have hd : d = { d with site := .elect } := by cases d; cases hs; rfl
  rw [hd]
  let src := { d with site := .elect }
  refine ⟨fun _ => ⟨_, Shard4.code_elect_7, rfl, trivial⟩, ?_⟩
  intro t e u ins hat _ hc hf
  have hr := holds_mem hat.2.2.2.2
    (mem_factsFrom (show Regs.reg_elect_7_val ∈ tmaLive Shard4.pc_elect_7 by decide))
  obtain ⟨inst, ld, rfl, hu⟩ := elect_fired hc hr hf
  obtain rfl := Option.some.inj hu
  have hAt : At t 2165 (facts P L g src) := hat
  have hLeader : At (setReg t Regs.reg_elect_7_dst0 (.bits 32 (BitVec.ofNat 64 ld)))
      2165 (electRegs ld (facts P L g src)) :=
    ⟨hAt.1, hAt.2.1, hAt.2.2.1, hAt.2.2.2.1,
      by simp [setReg], holds_update hAt.2.2.2.2 (by fresh_fact)⟩
  have hPred : ∀ r ∈ electRegs ld (facts P L g src), r.1 ≠ Regs.reg_elect_7_dst1 := by
    intro r hr
    rcases List.mem_cons.mp hr with rfl | hr
    · change Regs.reg_elect_7_dst0 ≠ Regs.reg_elect_7_dst1
      decide
    · exact (show ∀ q ∈ facts P L g src, q.1 ≠ Regs.reg_elect_7_dst1 by fresh_fact) r hr
  have hNext := hLeader.set (v := .pred (PTX.laneOf L g == ld)) hPred
  by_cases hld : PTX.laneOf L g = ld
  · rw [beq_iff_eq.mpr hld] at hNext ⊢
    obtain ⟨n, hseg⟩ := leadWalk hp d ld
    obtain ⟨v, hrun, hv⟩ := hseg _ hNext
    let dst := leadNext P L g src
    have hsub : dst.site.sub = 0 := by unfold dst leadNext afterTopk lensD; split_ifs <;> rfl
    have hacc : accOf dst = [] := by unfold dst leadNext afterTopk lensD; split_ifs <;> rfl
    exact .inl (.inr ⟨dst, v, by simp [sites, src, dst, succ, electNext, hld],
      V5.Core.run_rtg hrun,
      ⟨hv.1, hv.2.1.trans hsub.symm, hv.2.2.1.trans hacc.symm, hv.2.2.2⟩, trivial⟩)
  · rw [beq_eq_false_iff_ne.mpr hld] at hNext ⊢
    obtain ⟨n, hseg⟩ := lose_walk (g := g) hp d ld
    obtain ⟨v, hrun, hv⟩ := hseg _ hNext
    let dst := { d with site := .leave (idleFirst P L g) }
    rw [← facts_leave P L g dst (idleFirst P L g) rfl] at hv
    exact .inl (.inr ⟨dst, v, by simp [sites, dst, succ, electNext, hld],
      V5.Core.run_rtg hrun, hv, trivial⟩)

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Tma

end

section

public section

/-! # The TMA warp's reference invariant is kept by every step

`ref_next`: from a state with `Ref`, an event of the state's shape that the machine follows leads
to a state with `Ref` for the bumped counts (an undefined-behaviour event bumps the class `ub`,
after which `Ref` asks nothing); `ref_init`: the first state has it with no event counted.
`siteOk_step`: every state the machine reaches has its launch facts (`SiteOk`). -/

/-! # The TMA warp's reference invariant across a step of the block loop

One declaration per loop site: the objects of the events are the block's slots (`LoopOk`: the
ring's slot word is `r % 4`, the tile's `r % 2`), the counts advance by `blk_*`; the block's end
(`ok_coordFree`) moves to block `r + 1` with its words (`block_end`) or to the CTA barrier, whose
step reaches the exit (`ok_outBar`). -/

/-! # The TMA warp's reference invariant across a prologue step

`StepOk P L g s`: from a state at site `s` with `RefCore`, an event of the site's kind that is not
undefined behaviour, at a pc of the role, leads to a state with `RefCore` for the bumped counts.
One declaration per prologue site; the successful poll of `bar_last_store_done` enters the block
loop (`ok_storeWait`, by `blocks_pos`) or, for a total below 64, the CTA barrier. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Tma
open PTX PTX.Proof
open PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Word

noncomputable section

variable {P : Params} {L : Launch} {g : Nat}

/-- The step obligation of the reference invariant at site `s`. -/
@[expose]
def StepOk (P : Params) (L : Launch) (g : Nat) (s : Site) : Prop :=
  ∀ (d d' : D) (n : Cnt → Nat) (e : Event), d.site = s → inRole e = true →
    (∀ f, e.kind ≠ .ub f) → RefCore L g d n → EvK L g d e → succ P L g d e = some (some d') →
    RefCore L g d' (V5.SiteMachine.bump cls n e)

/-- A prologue site. -/
macro "pro_ok" : term => `((by refine ⟨rfl, ?_, ?_⟩ <;> simp))

/-- A state after the election's place: the exit, or a prologue site of place `1`. -/
theorem core_place1 {d : D} {m : Cnt → Nat}
    (hs : d.site = .exit ∨ ProSite d.site ∧ d.site.pro = 1)
    (hB : ∀ c, c ≠ .ub → m c = cntAt (objs L g) 1 0 0 0 0 false c) : RefCore L g d m := by
  rcases hs with hs | ⟨hs, h1⟩
  · unfold RefCore
    rw [hs]
    exact Or.inl hB
  · exact (core_pro hs).2 (h1 ▸ hB)

/-- The counts at place `1` after an event of no class at a site of place `1`. -/
theorem bump_place1 {d : D} {n : Cnt → Nat} {e : Event} (hpc : inRole e = true)
    (hk : kindOf e = none) (hd : ProSite d.site) (h1 : d.site.pro = 1) (hJ : RefCore L g d n) :
    ∀ c, c ≠ .ub → V5.SiteMachine.bump cls n e c = cntAt (objs L g) 1 0 0 0 0 false c :=
  bump_kind hpc ((core_pro hd).1 hJ) fun c _ => by rw [hk, plus_none', h1]

theorem ok_elect : StepOk P L g .elect := by
  intro d d' n e hs hpc hu hJ hev hn
  simp only [EvK, hs] at hev
  obtain ⟨inst, ld, hk⟩ | ⟨f, hf⟩ := hev
  swap; exact absurd hf (hu f)
  have hK : kindOf e = some .elect := by simp [kindOf, hk]
  have hd : ProSite d.site := by rw [hs]; exact pro_ok
  have hB := bump_kind (B := cntAt (objs L g) 1 0 0 0 0 false) hpc ((core_pro hd).1 hJ)
    fun c _ => by rw [hK, hs]; exact pro_elect c
  simp only [succ, hs, electNext, hk, Option.some.injEq] at hn
  subst hn
  refine core_place1 ?_ hB
  split_ifs
  · unfold leadNext afterTopk lensD
    split_ifs <;> first | exact .inl rfl | exact .inr ⟨pro_ok, rfl⟩
  · exact .inr ⟨pro_ok, rfl⟩

theorem ok_loadTopk : StepOk P L g .loadTopk := by
  intro d d' n e hs hpc hu hJ hev hn
  simp only [EvK, hs] at hev
  obtain ⟨a, bs, hk⟩ | ⟨f, hf⟩ := hev
  swap; exact absurd hf (hu f)
  have hd : ProSite d.site := by rw [hs]; exact pro_ok
  have hB := bump_place1 hpc (by simp [kindOf, hk]) hd (by rw [hs]; rfl) hJ
  simp only [succ, hs] at hn
  obtain ⟨x, rfl⟩ := word_next hn
  refine core_place1 ?_ hB
  unfold afterTopk lensD
  split_ifs <;> exact .inr ⟨pro_ok, rfl⟩

theorem ok_loadExtra : StepOk P L g .loadExtra := by
  intro d d' n e hs hpc hu hJ hev hn
  simp only [EvK, hs] at hev
  obtain ⟨a, bs, hk⟩ | ⟨f, hf⟩ := hev
  swap; exact absurd hf (hu f)
  have hd : ProSite d.site := by rw [hs]; exact pro_ok
  have hB := bump_place1 hpc (by simp [kindOf, hk]) hd (by rw [hs]; rfl) hJ
  simp only [succ, hs] at hn
  obtain ⟨x, rfl⟩ := word_next hn
  unfold lensD
  exact core_place1 (.inr ⟨pro_ok, rfl⟩) hB

theorem ok_qWait : StepOk P L g .qWait := by
  intro d d' n e hs hpc hu hJ hev hn
  simp only [EvK, Poll, hs] at hev
  obtain ⟨ok, hk⟩ | ⟨f, hf⟩ := hev
  swap; exact absurd hf (hu f)
  rw [← qUt_eq] at hk
  simp only [succ, hs] at hn
  have hd : ProSite d.site := by rw [hs]; exact pro_ok
  refine pro_wait hpc hk hd pro_ok hJ hn ?_
  rw [hs]
  exact pro_acqU

/-- **The loop's entry**: block `0` with its words, or the barrier for a total below 64. -/
theorem ok_storeWait : StepOk P L g .storeWait := by
  intro d d' n e hs hpc hu hJ hev hn
  simp only [EvK, Poll, hs] at hev
  obtain ⟨ok, hk⟩ | ⟨f, hf⟩ := hev
  swap; exact absurd hf (hu f)
  rw [← last_eq] at hk
  simp only [succ, hs] at hn
  have hd : ProSite d.site := by rw [hs]; exact pro_ok
  rw [poll_eq hk hn]
  cases ok
  · exact pro_to hpc (kindOf_poll hk) hd hd hJ fun c => by simp [plus_none']
  have hB := bump_kind (B := cntAt (objs L g) 3 0 0 0 0 false) hpc ((core_pro hd).1 hJ)
    fun c _ => by rw [kindOf_poll hk, hs]; exact pro_acqL c
  simp only [↓reduceIte]
  unfold loopEntry
  split_ifs with h
  · unfold RefCore
    simp only [rounds, h, ↓reduceIte]
    exact hB
  · have h' : scmpi .lt .s (tot d.l0 d.l1) 64 = false := by simpa using h
    obtain ⟨h1, h2, hneg⟩ := blocks_pos h'
    have h0 : (i32 0).toNat = 0 := by decide
    refine (core_loop rfl).2 ⟨⟨h', h1, h2, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩ <;>
      simp only [h0, Nat.zero_mod, Nat.zero_div, Nat.add_zero]
    · omega
    · decide
    · decide
    · decide
    · decide
    · decide
    · exact hneg
    · exact hB

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Tma

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Tma
open PTX PTX.Proof
open PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Word

noncomputable section

variable {P : Params} {L : Launch} {g : Nat}

/-- The loop words of a loop state. -/
theorem words_of {d : D} {n : Cnt → Nat} (hs : d.site.inLoop = true) (hJ : RefCore L g d n) :
    LoopOk d :=
  ((core_loop hs).1 hJ).1

/-- A read advances the block's reads. -/
theorem blk_rd_to {O : Objs} {r i i' rd rd' gs gs' : Nat} (hi : i' = i) (hrd : rd' = rd + 1)
    (hg : gs' = gs) :
    ∀ c, plus (cntAt O 3 r i rd gs false) (some .rd) c = cntAt O 3 r i' rd' gs' false c := by
  rw [hi, hrd, hg]; exact blk_rd r i rd gs

/-- A gather advances the block's gathers. -/
theorem blk_gather_to {O : Objs} {r i i' rd rd' gs gs' : Nat} (hi : i' = i) (hrd : rd' = rd)
    (hg : gs' = gs + 1) :
    ∀ c, plus (cntAt O 3 r i rd gs false) (some (.gather (O.raw (r % 2)))) c =
      cntAt O 3 r i' rd' gs' false c := by
  rw [hi, hrd, hg]; exact blk_gather r i rd gs

/-- The place after the last element of quadruple `k`. -/
theorem coord_places (k : Fin 16) : (afterCoord k).stage = 2 ∧
    (afterCoord k).rdN = 4 * k.val + 3 + 1 ∧ (afterCoord k).gN = k.val - 1 := by
  fin_cases k <;> decide

/-- The place after gather `k`. -/
theorem gather_places (k : Fin 16) : (afterGather k).stage = 2 ∧
    (afterGather k).rdN = (Site.gather k).rdN ∧ (afterGather k).gN = k.val + 1 := by
  fin_cases k <;> decide

theorem ok_coordWait : StepOk P L g .coordWait := by
  intro d d' n e hs hpc hu hJ hev hn
  have hd : d.site.inLoop = true := by rw [hs]; rfl
  obtain ⟨-, -, -, -, -, -, hslot, -, -, -⟩ := words_of hd hJ
  simp only [EvK, Poll, hs] at hev
  obtain ⟨ok, hk⟩ | ⟨f, hf⟩ := hev
  swap; exact absurd hf (hu f)
  rw [ready_of hslot] at hk
  simp only [succ, hs] at hn
  refine loop_wait hpc hk hd rfl hJ hn ?_
  rw [hs]
  exact blk_ready _

theorem ok_rawWait : StepOk P L g .rawWait := by
  intro d d' n e hs hpc hu hJ hev hn
  have hd : d.site.inLoop = true := by rw [hs]; rfl
  obtain ⟨-, -, -, -, -, hbuf, -, -, -, -⟩ := words_of hd hJ
  simp only [EvK, Poll, hs] at hev
  obtain ⟨ok, hk⟩ | ⟨f, hf⟩ := hev
  swap; exact absurd hf (hu f)
  rw [free_of hbuf] at hk
  simp only [succ, hs] at hn
  refine loop_wait hpc hk hd rfl hJ hn ?_
  rw [hs]
  exact blk_free _

/-- A coordinate element: one more read. -/
theorem ok_coord {s : Site} (hs4 : ∃ k, s = .coord0 k ∨ s = .coord1 k ∨ s = .coord2 k ∨
    s = .coord3 k) : StepOk P L g s := by
  intro d d' n e hs hpc hu hJ hev hn
  obtain ⟨k, hk4⟩ := hs4
  have hk := k.isLt
  have hd : d.site.inLoop = true := by rw [hs]; rcases hk4 with rfl | rfl | rfl | rfl <;> rfl
  have hev' : (∃ a bs, e.kind = .rd a bs) ∨ ∃ f, e.kind = .ub f := by
    simp only [EvK, hs] at hev
    rcases hk4 with rfl | rfl | rfl | rfl <;> exact hev.imp (fun ⟨a, bs, h, _⟩ => ⟨a, bs, h⟩) id
  obtain ⟨a, bs, hkd⟩ | ⟨f, hf⟩ := hev'
  swap; exact absurd hf (hu f)
  have hK : kindOf e = some .rd := by simp [kindOf, hkd]
  rcases hk4 with rfl | rfl | rfl | rfl <;> simp only [succ, hs] at hn <;>
    obtain ⟨x, rfl⟩ := rd_next hn
  · exact loop_to hpc hK hd rfl id rfl hJ (blk_rd_to (by rw [hs]; rfl) (by rw [hs]; rfl)
      (by rw [hs]; rfl))
  · exact loop_to hpc hK hd rfl id rfl hJ (blk_rd_to (by rw [hs]; rfl) (by rw [hs]; rfl)
      (by rw [hs]; rfl))
  · exact loop_to hpc hK hd rfl id rfl hJ (blk_rd_to (by rw [hs]; rfl) (by rw [hs]; rfl)
      (by rw [hs]; rfl))
  · have hl : (afterCoord k).inLoop = true := by unfold afterCoord; split_ifs <;> rfl
    obtain ⟨p1, p2, p3⟩ := coord_places k
    refine loop_to hpc hK hd hl id rfl hJ (blk_rd_to ?_ ?_ ?_) <;>
      simp only [hs, p1, p2, p3, afterQuad_site] <;> rfl

theorem ok_gather (k : Fin 16) : StepOk P L g (.gather k) := by
  intro d d' n e hs hpc hu hJ hev hn
  have hk := k.isLt
  have hd : d.site.inLoop = true := by rw [hs]; rfl
  simp only [EvK, hs] at hev
  obtain ⟨a, s, hkd, hmb⟩ | ⟨f, hf⟩ := hev
  swap; exact absurd hf (hu f)
  obtain ⟨-, -, -, -, -, hbuf, -, -, -, -⟩ := words_of hd hJ
  rw [raw_of hbuf] at hmb
  have hK : kindOf e = some (.gather ((objs L g).raw (d.cnt.toNat % 2))) := by
    simp [kindOf, hkd, hmb]
  simp only [succ, hs, Option.some.injEq] at hn
  subst hn
  have hl : (afterGather k).inLoop = true := by unfold afterGather; split_ifs <;> rfl
  refine loop_to (d' := { d with site := afterGather k }) hpc hK hd hl id rfl hJ
    (blk_gather_to ?_ ?_ ?_) <;> simp only [hs, gather_places k] <;> rfl

theorem ok_rawArrive : StepOk P L g .rawArrive := by
  intro d d' n e hs hpc hu hJ hev hn
  have hd : d.site.inLoop = true := by rw [hs]; rfl
  obtain ⟨-, -, -, -, -, hbuf, -, -, -, -⟩ := words_of hd hJ
  have hk : e.kind = .arrive (smLoc L g (rawW L d) 0) 36864 1 true .cta := by
    simpa only [EvK, hs] using hev
  rw [raw_of hbuf] at hk
  have hK : kindOf e = some (.arrive ((objs L g).raw (d.cnt.toNat % 2))) := by simp [kindOf, hk]
  simp only [succ, hs, Option.some.injEq] at hn
  subst hn
  refine loop_to (d' := { d with site := .coordFree }) hpc hK hd rfl id rfl hJ ?_
  rw [hs]
  exact blk_raw _

/-- **The block's end**: block `r + 1` with its words, or the CTA barrier after the last block. -/
theorem ok_coordFree : StepOk P L g .coordFree := by
  intro d d' n e hs hpc hu hJ hev hn
  have hd : d.site.inLoop = true := by rw [hs]; rfl
  obtain ⟨hlt, h1R, hR, hr, hcnt, hbuf, hslot, hpf, hpr, hneg⟩ := words_of hd hJ
  have hk : e.kind = .arrive (smLoc L g (cfreeW L d) 0) 0 1 true .cta := by
    simpa only [EvK, hs] using hev
  rw [cfree_of hslot] at hk
  have hK : kindOf e = some (.arrive ((objs L g).cfree (d.cnt.toNat % 4))) := by
    simp [kindOf, hk]
  have hB := bump_kind (B := cntAt (objs L g) 3 (d.cnt.toNat + 1) 0 0 0 false) hpc
    ((core_loop hd).1 hJ).2 fun c _ => by rw [hK, hs]; exact blk_end _ c
  simp only [succ, hs, Option.some.injEq] at hn
  subst hn
  obtain ⟨e1, e2, e3, e4, e5, e6, e7⟩ := block_end hr hR hcnt hbuf hslot hpf hpr hneg
  rw [e6] at e7
  unfold loopEnd
  simp only [e1, e2, e3, e4, e5, e6, e7]
  have hw : (W (d.cnt.toNat + 1)).toNat = d.cnt.toNat + 1 := toNat_W (by omega)
  split_ifs with hc
  · have hr1 : d.cnt.toNat + 1 < rounds d.l0 d.l1 := by simp at hc; omega
    refine (core_loop rfl).2 ⟨⟨hlt, h1R, hR, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩ <;>
      simp only [hw]
    · exact hr1
    · exact hB
  · have hr1 : d.cnt.toNat + 1 = rounds d.l0 d.l1 := by simp at hc; omega
    unfold RefCore
    rw [← hr1]
    exact hB

theorem ok_outBar : StepOk P L g .outBar := by
  intro d d' n e hs hpc hu hJ hev hn
  have hk : e.kind = .bar 12 none .sync := by simpa only [EvK, hs] using hev
  have hK : kindOf e = some (.bar 12) := by simp [kindOf, hk]
  have hJ' : ∀ c, c ≠ .ub → n c = cntAt (objs L g) 3 (rounds d.l0 d.l1) 0 0 0 false c := by
    unfold RefCore at hJ; rw [hs] at hJ; exact hJ
  simp only [succ, hs, Option.some.injEq] at hn
  subst hn
  unfold RefCore
  exact .inr (bump_kind hpc hJ' fun c _ => hK ▸ fin_bar c)

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Tma

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Tma
open PTX PTX.Proof
open PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Word

noncomputable section

variable {P : Params} {L : Launch} {g : Nat}

/-- **`RefCore` is kept by every step** on an event of the state's kind that is not undefined
behaviour. -/
theorem core_next {d d' : D} {n : Cnt → Nat} {e : Event} (hpc : inRole e = true)
    (hu : ∀ f, e.kind ≠ .ub f) (hJ : RefCore L g d n) (hev : EvK L g d e)
    (hn : succ P L g d e = some (some d')) : RefCore L g d' (V5.SiteMachine.bump cls n e) := by
  have h : StepOk P L g d.site := by
    cases d.site with
    | elect => exact ok_elect
    | loadTopk => exact ok_loadTopk
    | loadExtra => exact ok_loadExtra
    | qWait => exact ok_qWait
    | storeWait => exact ok_storeWait
    | coordWait => exact ok_coordWait
    | rawWait => exact ok_rawWait
    | coord0 k => exact ok_coord ⟨k, .inl rfl⟩
    | coord1 k => exact ok_coord ⟨k, .inr (.inl rfl)⟩
    | coord2 k => exact ok_coord ⟨k, .inr (.inr (.inl rfl))⟩
    | coord3 k => exact ok_coord ⟨k, .inr (.inr (.inr rfl))⟩
    | gather k => exact ok_gather k
    | rawArrive => exact ok_rawArrive
    | coordFree => exact ok_coordFree
    | outBar => exact ok_outBar
    | exit | leave _ =>
      intro d₀ _ _ _ hs _ _ _ _ hn₀
      simp [succ, hs] at hn₀
  exact h d d' n e rfl hpc hu hJ hev hn

/-- **The reference invariant is kept by every step** the machine follows. -/
theorem ref_next {d d' : D} {n : Cnt → Nat} {e : Event} (hJ : Ref L g d n) (hev : Ev L g d e)
    (hn : succ P L g d e = some (some d')) : Ref L g d' (V5.SiteMachine.bump cls n e) := by
  intro h0
  have hpc := inRole_next hev.1 hn
  by_cases hu : ∃ f, e.kind = .ub f
  · obtain ⟨f, hf⟩ := hu
    simp [V5.SiteMachine.bump, cls, hpc, kindOf, hf] at h0
  · have hn0 : n .ub = 0 := by
      simp only [V5.SiteMachine.bump] at h0
      omega
    exact core_next hpc (fun f h => hu ⟨f, h⟩) (hJ hn0) hev.2 hn

/-- **The first state has the reference invariant** with no event counted. -/
theorem ref_init : Ref L g init fun _ => 0 := fun _ =>
  (core_pro (d := init) ⟨rfl, nofun, nofun⟩).2 fun c _ => by
    cases c <;> simp [cntAt, proCnt, loopCnt, init, Site.pro, useAt, ringUses]

/-! ### The sites' launch facts -/

/-- The sites that `SiteOk` asks nothing of. -/
@[expose]
def Site.free : Site → Bool
  | .loadTopk | .loadExtra | .leave _ => false
  | _ => true

theorem siteOk_free {d : D} (h : d.site.free = true) : SiteOk P L g d := by
  refine ⟨fun hs => ?_, fun hs => ?_, fun s hs => ?_⟩ <;> rw [hs] at h <;> cases h

/-- The elected lane's next state, or a length load's. -/
theorem siteOk_lead {d : D} (x : BitVec 64) :
    SiteOk P L g (leadNext P L g d) ∧ SiteOk P L g (afterTopk P d x) := by
  have ha : ∀ (d : D) x, SiteOk P L g (afterTopk P d x) := by
    intro d x
    unfold afterTopk lensD
    split_ifs with h
    · exact siteOk_free rfl
    · exact ⟨nofun, fun _ => Bool.eq_false_iff.mpr h, nofun⟩
  refine ⟨?_, ha d x⟩
  unfold leadNext
  split_ifs with h1 h2
  · exact siteOk_free rfl
  · exact ha _ _
  · exact ⟨fun _ => Bool.eq_false_iff.mpr h2, nofun, nofun⟩

/-- A poll's successor is its site or the poll. -/
theorem free_poll {d d' d₁ : D} {e : Event} (hd : d.site.free = true) (h₁ : d₁.site.free = true)
    (hn : poll d e d₁ = some (some d')) : d'.site.free = true := by
  unfold poll at hn
  split at hn
  · simp only [Option.some.injEq] at hn
    subst hn
    split_ifs
    · exact h₁
    · exact hd
  · cases hn

/-- **Every state the machine reaches by a step has `SiteOk`.** -/
theorem siteOk_step {d d' : D} {e : Event} (hn : succ P L g d e = some (some d')) :
    SiteOk P L g d' := by
  cases hs : d.site with
  | elect =>
    simp only [succ, hs, electNext] at hn
    split at hn
    · simp only [Option.some.injEq] at hn
      subst hn
      split_ifs
      · exact (siteOk_lead 0).1
      · exact ⟨nofun, nofun, fun s h => by cases h; rfl⟩
    · cases hn
  | loadTopk =>
    simp only [succ, hs] at hn
    obtain ⟨x, rfl⟩ := word_next hn
    exact (siteOk_lead x).2
  | loadExtra =>
    simp only [succ, hs] at hn
    obtain ⟨x, rfl⟩ := word_next hn
    exact siteOk_free rfl
  | exit | leave _ => simp [succ, hs] at hn
  | qWait | storeWait | coordWait | rawWait =>
    simp only [succ, hs] at hn
    refine siteOk_free (free_poll (by rw [hs]; rfl) ?_ hn)
    first | rfl | (unfold loopEntry; split_ifs <;> rfl)
  | coord0 k | coord1 k | coord2 k | coord3 k =>
    simp only [succ, hs] at hn
    obtain ⟨x, rfl⟩ := rd_next hn
    refine siteOk_free ?_
    first | rfl | (show (afterCoord k).free = true; unfold afterCoord; split_ifs <;> rfl)
  | gather k | rawArrive | coordFree | outBar =>
    simp only [succ, hs, Option.some.injEq] at hn
    subst hn
    refine siteOk_free ?_
    first | rfl | (show (afterGather k).free = true; unfold afterGather; split_ifs <;> rfl) |
      (unfold loopEnd; split_ifs <;> rfl)

/-- The first state has `SiteOk`. -/
theorem siteOk_init : SiteOk P L g init := ⟨nofun, nofun, fun _ h => by cases h⟩

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Tma

end

end
