-- SPDX-License-Identifier: Apache-2.0
module

import Kernels.FlashMlaSparseDecodeH64.Proof.Cert.Shard1
import Kernels.FlashMlaSparseDecodeH64.Proof.Cert.Shard2
import Kernels.FlashMlaSparseDecodeH64.Proof.Cert.Shard3

import Kernels.FlashMlaSparseDecodeH64.Proof.Cert.Regs
public import Kernels.FlashMlaSparseDecodeH64.Proof.Lib.Launch
public import Kernels.FlashMlaSparseDecodeH64.Assumptions
public import Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Sites
public import Kernels.FlashMlaSparseDecodeH64.Proof.Lib.Static
public import Kernels.FlashMlaSparseDecodeH64.Proof.Lib.Seg
public import Kernels.FlashMlaSparseDecodeH64.Proof.Lib.ControlPath
public import Lemmas.V5.ThreadKit
import Lemmas.V5.Arith
import Lemmas.V5.SiteStep.Sync
import Kernels.FlashMlaSparseDecodeH64.Proof.Lib.CertLookup
import Kernels.FlashMlaSparseDecodeH64.Proof.Cert.Shard0

section

section

public section

/-! # The control registers of warpgroup 0

The control machine states facts for its control registers only: `ctlLive pc` is the generated
liveness (`Regs.liveBefore`) without the data registers. The data registers (`dataRanges`, ids) are
the closure, under the role's local instructions, of the destinations of its score loads from Tensor
Memory, its reads from shared memory and its sink load, and of the floating-point constants it
moves into registers, together with the scale word and the two registers no instruction
writes. The eight generic staging pointers and their computation (pcs 104–145: `cvta.shared` and
the SW128 swizzle on the pointer) are control registers: the staging stores' addresses are
stated.
Read from the PTX: no branch reads a data register but the row-sum test at pc 1191 (its two sides
meet at pc 1197 and write only data registers), and no event other than a store's payload or the
vote's predicate reads one. The data plane (their values) is the `Data` machine's. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Control
open PTX

/-- The data registers of warpgroup 0 (ranges of register ids). -/
@[expose]
def dataRanges : List (Nat × Nat) :=
  [(77, 109), (119, 120), (138, 138), (155, 185), (467, 467), (479, 482), (932, 932), (950, 950),
   (1002, 1111), (1114, 1262), (1264, 1391), (1393, 1520), (1522, 1649), (1651, 1716),
   (1727, 1728), (1730, 1733), (1741, 1808), (1810, 1905), (1916, 1979), (1981, 2076),
   (2086, 2149), (2151, 2246), (2255, 2318), (2320, 2415), (2880, 2880), (2885, 2951),
   (2955, 2956), (3145, 3243), (3245, 3565), (3575, 3831),
   (4031, 4038)]

/-- The sink word `%r2422` (id 2880): `-inf` from the start-up (pc 101) until the sink's load at
pc 156 can overwrite it (pc 157). Up to there the control machine states it, so the data machine
starts its chain with it; later it is a data register (the loop carries it). -/
@[expose]
def sinkReg : Nat := 2880
@[expose]
def sinkPc : Nat := 156

/-- A control register: not a data register. -/
@[expose]
def ctl (r : Nat) : Bool := !dataRanges.any fun (a, b) => Nat.ble a r && Nat.ble r b

/-- The control registers live at program counter `pc`. -/
@[expose]
noncomputable def ctlLive (pc : Nat) : List Nat :=
  (Regs.liveBefore pc).filter fun r =>
    ctl r || (r == sinkReg && Nat.blt pc sinkPc)

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Control

end

section

public section

/-! # Warpgroup 0 as a control machine

One machine for the whole role (pcs 103–1841 and the `ret`), from its first event, the
`setmaxnreg` at pc 103. A state carries what decides control flow and the shapes of events:

* the site and the element of a vector access (`el`; the first element of a two-element shared
  read is the access's accumulator `a0`, a value the machine does not otherwise use);
* the two length words (`l0`, `l1`: `%r2423`, `%r2424`), loaded by `ld.global.nc` where their
  pointers are set, else the parameters;
* the block loop's registers: the negative block counter `cnt` (`%r2426`, from `1 - blocks` to
  `1`), the block number from one `bi` (`%r2425`), the valid-mask ring's slot and parity (`vs`,
  `%r2494`; `pv`, `%rs312`), the score ring's slot and parity (`sl`, `%r2495`; `ps`, `%rs313`) and
  the vote's result (`vt`, `%p1`).

The warp word `%r7` (the startup's second shuffle) is a parameter of the machine (`w`): the
startup records it, and the glue passes it.

Everything else is havocked: the data registers (`Live.lean`) are not stated, so the score words,
the peer reads, the row maxima and sums, the sink and the output words are free. The data loads
continue on any payload (bytes that do not rebuild fault in the concrete continuation, which the
machine's deferred safety); the length loads decide control and are followed on
their word. The one data branch (pc 1191: a zero row sum skips the normalization; both sides meet
at pc 1197 and write only data registers) is not a transition: the epilogue's segment over it is
a joined havoc segment.

The value table states each control register as the code's term over the launch, the
parameters, `w` and the fields. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Control
open PTX PTX.Proof
open PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Word

noncomputable section

/-- A state. -/
structure D where
  site : Site
  el : Nat := 0
  a0 : Value := .pred false
  l0 : BitVec 64 := 0
  l1 : BitVec 64 := 0
  cnt : BitVec 64 := 0
  bi : BitVec 64 := 0
  vs : BitVec 64 := 0
  pv : BitVec 64 := 0
  sl : BitVec 64 := 0
  ps : BitVec 64 := 0
  vt : Bool := false

/-! ### The code's terms -/

/-- The padded length `pad64 a` (pcs 171–175, 189–193). -/
abbrev pad (a : BitVec 64) : BitVec 64 :=
  andi (add32 (addi a 63) (shru (shrs (addi a 63) 31) 26)) (-64)
/-- `%r15`, the padded total, as the code computes it (pcs 189–197). -/
abbrev r15 (a b : BitVec 64) : BitVec 64 :=
  add32 (add32 (addi b 63) (max32 (pad a) (i32 64))) (sub32 (pad b) (addi b 63))
/-- `%r512`, the block count (pcs 236–239). -/
abbrev nblk (a b : BitVec 64) : BitVec 64 :=
  shrs (add32 (r15 a b) (shru (shrs (r15 a b) 31) 26)) 6

/-- `%r5`, `%r8`, `%r10`: the thread's index in its warpgroup, its lane, its head. -/
abbrev r5W (L : Launch) (g : Nat) : BitVec 64 := andi (tw L g) 127
abbrev r8W (L : Launch) (g : Nat) : BitVec 64 := andi (tw L g) 31
abbrev r10W (L : Launch) (g : Nat) : BitVec 64 := andi (tw L g) 63
/-- `%r13`, `%r14`: the thread's word of the row-exchange buffer and its partner's. -/
abbrev r13W (L : Launch) (g : Nat) : BitVec 64 := add32 (sbw L) (shl (r5W L g) 2)
abbrev r14W (L : Launch) (g : Nat) : BitVec 64 := add32 (sbw L) (xor32 (shl (r5W L g) 2) (i32 256))
/-- `%r16`: the thread's P-tile store base (pcs 211–221). -/
abbrev r16W (L : Launch) (g : Nat) (w : BitVec 64) : BitVec 64 :=
  add32 (sbw L) (or32 (andi (shl (add32 w (shru w 31)) 11) (-4096))
    (or32 (shl (r8W L g) 4) (andi (shl w 9) 512)))
/-- `%r507`: the partner warp's P-tile base (pcs 222–225), `%r17` the thread's own (234–235). -/
abbrev r507W (L : Launch) (g : Nat) (w : BitVec 64) : BitVec 64 :=
  add32 (add32 (sbw L) (xor32 (shl w 12) (i32 8192))) (shl (r8W L g) 4)
abbrev r17W (L : Launch) (g : Nat) (w : BitVec 64) : BitVec 64 :=
  add32 (add32 (sbw L) (shl w 12)) (shl (r8W L g) 4)
/-- `%r18`: the valid-mask word's offset of the warp pair (pcs 243–244). -/
abbrev r18W (w : BitVec 64) : BitVec 64 := sel (scmpi .gt .s w 1) (i32 4) (i32 0)
/-- `%r25`: the warp's staging tile (pcs 1343–1345). -/
abbrev r25W (L : Launch) (w : BitVec 64) : BitVec 64 := add32 (sbw L) (shl w 14)
/-- `%r19`, `%r20`: the two rings' slot words (pcs 259–261, 269–270). -/
abbrev r19W (L : Launch) (d : D) : BitVec 64 := add32 (sbw L) (shl d.vs 3)
abbrev r20W (L : Launch) (d : D) : BitVec 64 := add32 (sbw L) (shl d.sl 3)
/-- The low byte of a 16-bit parity word, as a 32-bit word (`cvt.u32.u16`, `and 255`). -/
abbrev parW (p : BitVec 64) : BitVec 64 := andi (zext16w (truncBits 16 p)) 255

/-- The LSE address's row term (`%rd579`, pc 1170) and head-block term (`%rd580`, pc 1172). -/
abbrev lseRow (P : Params) (L : Launch) (g : Nat) : BitVec 64 :=
  mulWideR .s (pw (P.s_q * 64)) (r2W L g)
abbrev lseBlk (L : Launch) (g : Nat) : BitVec 64 :=
  mulWideR .s (pw 64) (BitVec.ofNat 64 (ctaidX L g))
/-- The LSE element index (`%rd583`, pcs 1173–1175). -/
abbrev lseIdx (P : Params) (L : Launch) (g : Nat) : BitVec 64 :=
  add64 (add64 (lseRow P L g) (zext (r5W L g))) (lseBlk L g)
/-- **The LSE address** (`%rd585`, pcs 1167–1177). -/
abbrev lseAddr (P : Params) (L : Launch) (g : Nat) : BitVec 64 :=
  add64 (r64 (pw8 P.lseBase)) (shl64 (lseIdx P L g) 2)

/-! ### The staging pointers (pcs 104–145) -/

/-- `%r472`: the thread's row word of the staging tile (pcs 104–111). -/
abbrev stRow (L : Launch) (g : Nat) : BitVec 64 :=
  or32 (andi (shl (tw L g) 6) 4032) (andi (shl (tw L g) 7) 8192)
/-- `%rd123`: the row's byte offset in the tile (pc 112). -/
abbrev stQuad (L : Launch) (g : Nat) : BitVec 64 := mulWide .u (stRow L g) 2
/-- The unswizzled byte of the thread's staging chunk `k` (`%rd125`, `%rd128`, ..., `%rd146`): the
shared base, the row's offset, the region's `65536` and the chunk's 16 bytes. -/
@[expose]
def stP (L : Launch) (g : Nat) (k : Nat) : Nat :=
  L.sharedBase + (stQuad L g).toNat + (65536 + 16 * k)
/-- The swizzle's mask of chunk `k` (`(address / 8) & 112`, pcs 115–116, ...). -/
@[expose]
def stM (L : Launch) (g : Nat) (k : Nat) : Nat := stP L g k / 8 &&& 112
/-- The swizzled byte of chunk `k`: the byte of the staging pointer `%rd3 + k`. -/
@[expose]
def stW (L : Launch) (g : Nat) (k : Nat) : Nat := stM L g k ^^^ stP L g k
/-- A generic pointer to byte `x` of the thread's CTA's shared memory. -/
abbrev shP (L : Launch) (g : Nat) (x : Nat) : Value :=
  .ptr 64 true (.shared (g / L.block) (g / L.block)) (BitVec.ofNat 64 x)

/-! ### The loop's advance (pcs 1123–1144) -/

/-- `(vs + 1) % 4` as the code computes it (pcs 1137–1142). -/
abbrev nvs (vs : BitVec 64) : BitVec 64 :=
  sub32 (addi vs 1) (andi (add32 (addi vs 1) (shru (shrs (addi vs 1) 31) 30)) (-4))
/-- The valid-mask ring's parity test (`%p116`, pc 1135): the parity's low byte against the
wrap of the slot (`%p115`, `vs = 3`). -/
abbrev pvc (vs pv : BitVec 64) : Bool :=
  PTX.compare .ne .b 16 (truncBits 16 (truncBits 16 pv &&& i16 255))
    (truncBits 16 (sel (scmpi .eq .b vs 3) (i16 1) (i16 0)))
/-- The valid-mask ring's next parity (pcs 1132–1136). -/
abbrev npv (vs pv : BitVec 64) : BitVec 64 := sel (pvc vs pv) (i16 1) (i16 0)
/-- The score ring's parity test (`%p114`, pc 1129). -/
abbrev psc (sl ps : BitVec 64) : Bool :=
  PTX.compare .ne .b 16 (truncBits 16 (truncBits 16 ps &&& i16 255))
    (truncBits 16 (truncBits 16 (truncBits 16 (r32 sl)) &&& i16 255))
/-- The score ring's next parity (pcs 1126–1130). -/
abbrev nps (sl ps : BitVec 64) : BitVec 64 := sel (psc sl ps) (i16 1) (i16 0)

/-- The loop's registers after a block: the counters advance, and the rings unless the block is
the last (`%r2426 = 0`, pc 1123). -/
@[expose]
def advance (d : D) : D :=
  let d1 : D := { d with cnt := addi d.cnt 1, bi := addi d.bi 1 }
  if scmpi .eq .b d.cnt 0 then d1
  else { d1 with sl := andi (not32 d.sl) 1, ps := nps d.sl d.ps, vs := nvs d.vs,
                 pv := npv d.vs d.pv }

/-! ### Transitions -/

section
variable (P : Params) (L : Launch) (g : Nat) (w : BitVec 64)

/-- The end of the warpgroup (pcs 1836–1837): warp 0 deallocates, the others return. -/
@[expose]
def finish (d : D) : D :=
  if scmpi .ne .b w 0 then { d with site := .exit } else { d with site := .dealloc }

/-- After the block loop's set-up (pcs 201–255): the epilogue when there is no block, else the
first block with the rings at zero. -/
@[expose]
def loopEntry (d : D) : D :=
  if scmpi .lt .s (r15 d.l0 d.l1) 64 then { d with site := .ebar0, sl := i32 0, ps := i16 0 }
  else { d with site := .bar0, cnt := sub32 (i32 1) (nblk d.l0 d.l1), bi := i32 1,
                vs := i32 0, pv := i16 0, sl := i32 0, ps := i16 0 }

/-- After the first length: the second length's load if its pointer is set, else the bulk wait. -/
@[expose]
def afterA (d : D) : D :=
  if eqz64 (pw8 (P.extraTopkLenBase.getD 0)) then { d with site := .bwait, l1 := pw P.extra_topk }
  else { d with site := .lenB }

/-- After the sink (pcs 158–165): the end for a CTA beyond the batch, else the length loads the
set pointers ask for. -/
@[expose]
def afterSink (d : D) : D :=
  if scmp .ge .s (r2W L g) (pw P.b) then finish w d
  else if eqz64 (pw8 (P.topkLenBase.getD 0)) then afterA P { d with l0 := pw P.topk }
  else { d with site := .lenA }

/-- After `setmaxnreg` (pcs 146–153): the sink's load when its pointer is set and the head is
below the heads. -/
@[expose]
def afterSmr (d : D) : D :=
  if eqz64 (pw8 (P.sinkBase.getD 0)) || scmp .ge .s (r10W L g) (pw 64) then afterSink P L g w d
  else { d with site := .sink }

/-- The next chunk of the output after chunk `k`. -/
@[expose]
def nextChunk (k : Fin 4) (d : D) : D :=
  { d with site := [.old 1, .old 2, .old 3, .commit].getD k.val .commit }

/-- After an output chunk's named barrier: warps 2 and 3 go on, warps 0 and 1 elect. -/
@[expose]
def afterObar (k : Fin 4) (d : D) : D :=
  if scmpi .gt .s w 1 then nextChunk k d else { d with site := .oel k }

/-- After the epilogue's row-sum read: the LSE store unless the head is beyond the heads. -/
@[expose]
def afterEld (d : D) : D :=
  if scmp .ge .s (r5W L g) (pw 64) then { d with site := .wsv } else { d with site := .lse }
end

/-- The next element of a vector access of `n` elements, or the site after it. -/
@[expose]
def elemNext (d : D) (n : Nat) (s : Site) : D :=
  if d.el + 1 < n then { d with el := d.el + 1 } else { d with site := s, el := 0 }

/-- A length load: a 32-bit word continues, another value stops the machine. -/
@[expose]
def ncWord (e : Event) (f : BitVec 64 → D) : Option (Option D) :=
  match e.kind with
  | .nc _ bs =>
    match rebuild 3 bs with
    | .ok (.bits 32 x) => some (some (f x))
    | .ok _ => some none
    | .error _ => none
  | _ => none

/-- A data read: any payload continues. -/
@[expose]
def dataRd (e : Event) (d : D) : Option (Option D) :=
  match e.kind with
  | .nc _ _ | .rd _ _ => some (some d)
  | _ => none

/-- A poll: on success the next site, else the poll again. -/
@[expose]
def poll (e : Event) (d : D) (s : Site) : Option (Option D) :=
  match e.kind with
  | .wait _ _ ok _ _ => some (some (if ok then { d with site := s } else d))
  | _ => none

/-- A Tensor Memory load: any words continue. -/
@[expose]
def tcLoad (e : Event) (d : D) (s : Site) : Option (Option D) :=
  match e.kind with
  | .tc (.ld ..) => some (some { d with site := s })
  | _ => none

/-- After the P stores of the block: the rescale arm unless the block is the first or the vote
is false (pcs 708–710). -/
@[expose]
def afterOst (d : D) : Site :=
  if scmpi .eq .b d.bi 1 || !d.vt then .fpx else .rsf

/-- **The successor after event `e`.** -/
@[expose]
def succ (P : Params) (L : Launch) (g : Nat) (w : BitVec 64) (d : D) (e : Event) :
    Option (Option D) :=
  match d.site with
  | .smr => some (some (afterSmr P L g w d))
  | .sink => dataRd e (afterSink P L g w d)
  | .lenA => ncWord e fun x => afterA P { d with l0 := x }
  | .lenB => ncWord e fun x => { d with site := .bwait, l1 := x }
  | .bwait => some (some { d with site := .arrL })
  | .arrL => some (some (loopEntry d))
  | .bar0 => some (some { d with site := .wv })
  | .wv => poll e d .wq
  | .wq => poll e d .tcfa
  | .tcfa => some (some { d with site := .sld (scmpi .gt .s w 1) 0 })
  | .sld a 0 => tcLoad e d (.sld a 1)
  | .sld _ _ => tcLoad e d .sldw
  | .sldw => some (some { d with site := .tcfb })
  | .tcfb => some (some { d with site := .vm })
  | .vm => dataRd e { d with site := .pst 0 }
  | .pst k => some (some { d with site :=
      [.pst 1, .pst 2, .pst 3, .pst 4, .pst 5, .pst 6, .pst 7].getD k.val .bar1 })
  | .bar1 => some (some { d with site := .pld 0, el := 0 })
  | .pld k =>
    match e.kind with
    | .rd _ bs =>
      if d.el = 0 then
        some (some { d with el := 1, a0 := (rebuild 3 bs).toOption.getD (.bits 64 0) })
      else some (some { d with el := 0, a0 := .pred false, site :=
        [.pld 1, .pld 2, .pld 3, .pld 4, .pld 5, .pld 6, .pld 7].getD k.val .mst })
    | _ => none
  | .mst => some (some { d with site := .bar2 })
  | .bar2 => some (some { d with site := .arrV })
  | .arrV => some (some { d with site := .mld })
  | .mld => dataRd e { d with site := .vote }
  | .vote =>
    match e.kind with
    | .voteMode _ _ _ r => some (some { d with site := .ost 0, el := 0, vt := r })
    | _ => none
  | .ost k => some (some (elemNext d 4 ([.ost 1, .ost 2, .ost 3].getD k.val (afterOst d))))
  | .rsf => some (some { d with site := .rld 0 })
  | .rld k => tcLoad e d (.rldw k)
  | .rldw k => some (some { d with site := .rst k })
  | .rst k => some (some { d with site := .rstw k })
  | .rstw k => some (some { d with site := [.rld 1, .rld 2, .rld 3].getD k.val .rsfb })
  | .rsfb => some (some { d with site := .fpx })
  | .fpx => some (some { d with site := .arrS })
  | .arrS =>
    let d' := advance d
    if scmpi .ne .b d'.cnt 1 then some (some { d' with site := .bar0 })
    else some (some { d' with site := .ebar0 })
  | .ebar0 => some (some { d with site := .est })
  | .est => some (some { d with site := .ebar1 })
  | .ebar1 => some (some { d with site := .eld })
  | .eld => dataRd e (afterEld L g d)
  | .lse => some (some { d with site := .wsv })
  | .wsv => poll e d .efa
  | .efa => some (some { d with site := .old 0 })
  | .old k => tcLoad e d (.oldw k)
  | .oldw k => some (some { d with site := .ost2 k 0, el := 0 })
  | .ost2 k j => some (some (elemNext d 4
      ([.ost2 k 1, .ost2 k 2, .ost2 k 3, .ost2 k 4, .ost2 k 5, .ost2 k 6, .ost2 k 7].getD j.val
        (.ofpx k))))
  | .ofpx k => some (some { d with site := .obar k })
  | .obar k => some (some (afterObar w k d))
  | .oel k =>
    match e.kind with
    | .elect _ _ ld =>
      some (some (if PTX.laneOf L g = ld then { d with site := .otma k } else nextChunk k d))
    | _ => none
  | .otma k => some (some (nextChunk k d))
  | .commit => some (some { d with site := .ebar })
  | .ebar => some (some (finish w d))
  | .dealloc => some (some { d with site := .exit })
  | .exit => none

/-- The number of elements of a site's access. -/
@[expose]
def elems : Site → Nat
  | .pld _ => 2
  | .ost _ | .ost2 _ _ => 4
  | _ => 1

/-! ### The control registers' values -/

section
variable (P : Params) (L : Launch) (g : Nat) (w : BitVec 64) (d : D)

/-- The launch's and the startup's registers. -/
@[expose]
def valuesLaunch : List (Nat × Value) :=
  [(459, w32 (BitVec.ofNat 64 (ctaidX L g))), (460, w32 (r2W L g)), (461, w32 (tw L g)),
   (463, w32 (r5W L g)), (465, w32 w), (466, w32 (r8W L g)),
   (Regs.param1Base, .ptr 64 false (.param (param "1")) 0), (Regs.param0Base, .ptr 64 false
       (.param (param "0")) 0) ]

/-- The registers that read the lengths or the vote: the words (`%r2423`, `%r2424`), the first
padded (`%r12`), the padded total (`%r15`), the vote (`%p1`) and its negation (`%p110`), the
no-block test (`%p74`). -/
@[expose]
def valuesLen : List (Nat × Value) :=
  [(2881, w32 d.l0), (2882, w32 d.l1), (470, w32 (pad d.l0)), (473, w32 (r15 d.l0 d.l1)),
   (1, .pred d.vt), (Regs.w0VoteFalse, .pred (!d.vt)), (Regs.w0NoBlock, .pred
       (scmpi .lt .s (r15 d.l0 d.l1) 64)) ]

/-- The set-up's registers: parameter pointers and their tests, the exchange and P-tile
addresses, the named-barrier word, the TMA stores' sources and coordinates. -/
@[expose]
def valuesSetup : List (Nat × Value) :=
  [(469, w32 (shl w 1)), (2880, w32 (BitVec.ofNat 64 4286578688)),
   (940, w32 (sbw L)), (981, w32 (sbw L)), (938, w32 (addi (sbw L) 222768)),
   (471, w32 (r13W L g)), (472, w32 (r14W L g)),
   (474, w32 (r16W L g w)), (475, w32 (r17W L g w)), (476, w32 (r18W w)),
   (988, w32 (addi (r507W L g w) 204800)), (989, w32 (addi (r507W L g w) 205312)),
   (990, w32 (addi (r507W L g w) 205824)), (991, w32 (addi (r507W L g w) 206336)),
   (992, w32 (addi (r507W L g w) 206848)), (993, w32 (addi (r507W L g w) 207360)),
   (994, w32 (addi (r507W L g w) 207872)), (995, w32 (addi (r507W L g w) 208384)),
   (996, w32 (or32 (andi w 1) (i32 10))),
   (Regs.w0ScoreWarp, .pred (scmpi .gt .s w 1)), (Regs.w0OutWarp0, .pred (scmpi .gt .s w 1)),
   (Regs.w0OutWarp1, .pred (scmpi .gt .s w 1)), (Regs.w0OutWarp2, .pred (scmpi .gt .s w 1)),
   (Regs.w0OutWarp3, .pred (scmpi .gt .s w 1)),
   (3000, .bits 64 (pw8 (P.sinkBase.getD 0))), (Regs.w0NoSink, .pred
       (eqz64 (pw8 (P.sinkBase.getD 0)))),
   (468, w32 (r10W L g)), (Regs.w0SinkRowOut, .pred (scmp .ge .s (r10W L g) (pw 64))),
   (Regs.w0PastBatch, .pred (scmp .ge .s (r2W L g) (pw P.b))),
   (3002, .bits 64 (pw8 (P.topkLenBase.getD 0))),
   (Regs.w0NoMainLen, .pred (eqz64 (pw8 (P.topkLenBase.getD 0)))),
   (3003, .bits 64 (pw8 (P.extraTopkLenBase.getD 0))),
   (Regs.w0NoExtraLen, .pred (eqz64 (pw8 (P.extraTopkLenBase.getD 0)))),
   (3138, .bits 64 (add64 (pw8 (P.sinkBase.getD 0)) (mulWide .u (r10W L g) 4))),
   (3140, .bits 64 (add64 (pw8 (P.topkLenBase.getD 0)) (mulWide .u (r2W L g) 4))),
   (3142, .bits 64 (add64 (pw8 (P.extraTopkLenBase.getD 0)) (mulWide .u (r2W L g) 4))),
   (Regs.wg0Param1, .ptr 64 true (.param (param "1")) 0),
   (483, w32 (r25W L w)),
   (1913, w32 (addi (r25W L w) 65536)), (1914, w32 (shl w 7)),
   (2082, w32 (addi (r25W L w) 73728)), (2083, w32 (addi (shl (shl w 1) 6) 64)),
   (2251, w32 (addi (r25W L w) 98304)), (2252, w32 (addi (shl (shl w 1) 6) 256)),
   (2421, w32 (addi (r25W L w) 106496)), (2422, w32 (addi (shl (shl w 1) 6) 320)),
   (3832, .bits 64 (BitVec.ofNat 64 (P.param1Base + 512))),
   (3566, .bits 64 (pw8 P.lseBase)), (3567, .bits 64 (r64 (pw8 P.lseBase))),
   (1734, w32 (pw (P.s_q * 64))), (1735, w32 (pw 64)), (3568, .bits 64 (lseRow P L g)),
   (3569, .bits 64 (lseBlk L g)), (3570, .bits 64 (zext (r5W L g))),
   (3571, .bits 64 (add64 (lseRow P L g) (zext (r5W L g)))), (3572, .bits 64 (lseIdx P L g)),
   (3573, .bits 64 (shl64 (lseIdx P L g) 2)),
   (3574, .bits 64 (lseAddr P L g)), (Regs.w0LseRowOut, .pred (scmp .ge .s (r5W L g) (pw 64))),
   (Regs.w0StageWarp, .pred (scmpi .gt .s w 1)), (Regs.w0NotWarp0, .pred (scmpi .ne .b w 0))]

/-- The constants moved into registers before an event: barrier ids and counts, the polls'
suspend bound, Tensor Memory columns, the elections' masks and flags, the TMA coordinates. -/
@[expose]
def valuesConst : List (Nat × Value) :=
  [(972, w32 (i32 9)), (973, w32 (i32 128)), (997, w32 (i32 64)), (998, w32 (i32 9)),
   (999, w32 (i32 128)), (1725, w32 (i32 9)), (1726, w32 (i32 128)), (1906, w32 (i32 9)),
   (1907, w32 (i32 128)), (2077, w32 (i32 9)), (2078, w32 (i32 128)), (2247, w32 (i32 9)),
   (2416, w32 (i32 9)), (2417, w32 (i32 128)), (2425, w32 (i32 12)), (2426, w32 (i32 384)),
   (2427, w32 (i32 0)), (2428, w32 (i32 512)),
   (976, w32 (i32 10000000)), (1737, w32 (i32 10000000)), (1112, w32 (i32 (-1))),
   (984, w32 (i32 400)), (985, w32 (i32 432)), (986, w32 (i32 400)), (987, w32 (i32 432)),
   (1263, w32 (i32 0)), (1392, w32 (i32 64)), (1521, w32 (i32 128)), (1650, w32 (i32 192)),
   (1809, w32 (i32 0)), (1980, w32 (i32 64)), (2150, w32 (i32 128)), (2319, w32 (i32 192)),
   (1911, w32 (i32 0)), (1912, w32 (i32 (-1))), (1915, w32 (i32 0)),
   (2080, w32 (i32 0)), (2081, w32 (i32 (-1))), (2084, w32 (i32 0)),
   (2249, w32 (i32 0)), (2250, w32 (i32 (-1))), (2253, w32 (i32 0)),
   (2419, w32 (i32 0)), (2420, w32 (i32 (-1))), (2423, w32 (i32 0))]

/-- The block loop's registers. -/
@[expose]
def valuesLoop : List (Nat × Value) :=
  [(2883, w32 d.bi), (2884, w32 d.cnt), (2952, w32 d.vs), (2953, w32 d.sl),
   (451, .bits 16 d.pv), (452, .bits 16 d.ps),
   (477, w32 (r19W L d)), (478, w32 (r20W L d)),
   (974, w32 (addi (r19W L d) 222840)), (975, w32 (parW d.pv)),
   (977, w32 (addi (r20W L d) 222904)), (978, w32 (parW d.ps)),
   (1001, w32 (add32 (r19W L d) (r18W w))), (1000, w32 (addi (r19W L d) 222872)),
   (1717, w32 (addi (r20W L d) 222920)),
   (2954, w32 (parW d.ps)), (1736, w32 (addi (r20W L d) 222936)),
   (Regs.w0FirstBlock, .pred (scmpi .eq .b d.cnt 0)), (Regs.w0MoreBlocks, .pred
       (scmpi .ne .b d.cnt 1)),
   (1718, w32 (not32 d.sl)), (Regs.w0ScoreFlip, .pred (psc d.sl d.ps)), (Regs.w0LastVSlot, .pred
       (scmpi .eq .b d.vs 3)) ]

/-- The staging pointers (`%rd3`–`%rd10`, ids 2992–2999) and their computation: the row words
(925–930), the base word and its generic pointer (3110, 3111), the row's offset and its pointer
(3112, 3113), and per chunk `k` its unswizzled pointer, eighth and mask (`3114 + 3 k`, `+ 1`,
`+ 2`). -/
@[expose]
def valuesStage : List (Nat × Value) :=
  [(2992, shP L g (stW L g 0)), (2993, shP L g (stW L g 1)), (2994, shP L g (stW L g 2)),
   (2995, shP L g (stW L g 3)), (2996, shP L g (stW L g 4)), (2997, shP L g (stW L g 5)),
   (2998, shP L g (stW L g 6)), (2999, shP L g (stW L g 7)),
   (925, w32 (shl (tw L g) 6)), (926, w32 (andi (shl (tw L g) 6) 4032)),
   (927, w32 (shl (tw L g) 7)), (928, w32 (andi (shl (tw L g) 7) 8192)), (929, w32 (sbw L)),
   (930, w32 (stRow L g)), (3110, .bits 64 (zext (sbw L))), (3111, shP L g L.sharedBase),
   (3112, .bits 64 (stQuad L g)), (3113, shP L g (L.sharedBase + (stQuad L g).toNat)),
   (3114, shP L g (stP L g 0)), (3115, .bits 64 (BitVec.ofNat 64 (stP L g 0 / 8))),
   (3116, .bits 64 (BitVec.ofNat 64 (stM L g 0))),
   (3117, shP L g (stP L g 1)), (3118, .bits 64 (BitVec.ofNat 64 (stP L g 1 / 8))),
   (3119, .bits 64 (BitVec.ofNat 64 (stM L g 1))),
   (3120, shP L g (stP L g 2)), (3121, .bits 64 (BitVec.ofNat 64 (stP L g 2 / 8))),
   (3122, .bits 64 (BitVec.ofNat 64 (stM L g 2))),
   (3123, shP L g (stP L g 3)), (3124, .bits 64 (BitVec.ofNat 64 (stP L g 3 / 8))),
   (3125, .bits 64 (BitVec.ofNat 64 (stM L g 3))),
   (3126, shP L g (stP L g 4)), (3127, .bits 64 (BitVec.ofNat 64 (stP L g 4 / 8))),
   (3128, .bits 64 (BitVec.ofNat 64 (stM L g 4))),
   (3129, shP L g (stP L g 5)), (3130, .bits 64 (BitVec.ofNat 64 (stP L g 5 / 8))),
   (3131, .bits 64 (BitVec.ofNat 64 (stM L g 5))),
   (3132, shP L g (stP L g 6)), (3133, .bits 64 (BitVec.ofNat 64 (stP L g 6 / 8))),
   (3134, .bits 64 (BitVec.ofNat 64 (stM L g 6))),
   (3135, shP L g (stP L g 7)), (3136, .bits 64 (BitVec.ofNat 64 (stP L g 7 / 8))),
   (3137, .bits 64 (BitVec.ofNat 64 (stM L g 7)))]

/-- **The value table.** -/
@[expose]
def values : List (Nat × Value) :=
  valuesLen d ++ valuesLoop L w d ++ valuesConst ++ valuesSetup P L g w ++ valuesLaunch L g w ++
    valuesStage L g

/-- The value of register `r` at state `d`. -/
@[expose]
def valueOf (r : Nat) : Value := ((values P L g w d).lookup r).getD (.pred false)

/-- The facts at state `d`: the control registers live at its pc. -/
abbrev facts : List (Nat × Value) := factsFrom (ctlLive d.site.pc) (valueOf P L g w d)
end

/-- The element sub-step and the accumulator of a vector access. -/
@[expose]
def D.acc (d : D) : List Value := if d.el = 0 then [] else
  match d.site with
  | .pld _ => [d.a0]
  | _ => []

end
/-- Warpgroup 0's site machine follows its vector substeps and control words. -/
@[expose, reducible]
noncomputable def sites (P : Params) (L : Launch) (g : Nat) (w : BitVec 64) :
    V5.SiteMachine .deferred kernel Assumptions.all L g where
  D := D
  init := { site := .smr }
  pc d := d.site.pc
  sub d := d.el
  acc := D.acc
  AtD d t := t.pc = d.site.pc ∧ t.sub = d.el ∧ t.acc = d.acc ∧ t.fault = none ∧
    Holds t.regs (facts P L g w d)
  atD_pc h := h.1
  atD_fault h := h.2.2.2.1
  guardOk d := V5.Cert.SiteGuardTrue (facts P L g w d)
  guardOk_sound ha hg := V5.guardHolds_of_facts ha.2.2.2.2 hg
  inv d := d.el < elems d.site
  next := succ P L g w

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Control

end

end

section

open scoped PTX.Kernels.FlashMlaSparseDecodeH64.Proof.CertLookup

section

-- domain: consistent
public section

/-! # The control machine never goes back, except from the softmax-ready arrival

A step of warpgroup 0's control machine from a site other than `arrS` goes to a site of at least
the same pc (`succ_pc_mono`): the only backward step is the loop's, at the arrival. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Control
open PTX PTX.Proof

noncomputable section

set_option maxRecDepth 4000

variable {P : Params} {L : Launch} {g : Nat} {w : BitVec 64}

theorem site_finish (d : D) : (finish w d).site = .exit ∨ (finish w d).site = .dealloc := by
  unfold finish; split <;> simp

theorem site_afterA (d : D) : (afterA P d).site = .bwait ∨ (afterA P d).site = .lenB := by
  unfold afterA; split <;> simp

theorem site_afterSink (d : D) :
    (afterSink P L g w d).site = .exit ∨ (afterSink P L g w d).site = .dealloc ∨
      (afterSink P L g w d).site = .bwait ∨ (afterSink P L g w d).site = .lenB ∨
      (afterSink P L g w d).site = .lenA := by
  unfold afterSink; split
  · rcases site_finish (w := w) d with h | h <;> simp [h]
  · split
    · rcases site_afterA (P := P) { d with l0 := pw P.topk } with h | h <;> simp [h]
    · simp

theorem site_afterSmr (d : D) :
    (afterSmr P L g w d).site = .sink ∨ (afterSmr P L g w d).site = .exit ∨
      (afterSmr P L g w d).site = .dealloc ∨ (afterSmr P L g w d).site = .bwait ∨
      (afterSmr P L g w d).site = .lenB ∨ (afterSmr P L g w d).site = .lenA := by
  unfold afterSmr; split
  · rcases site_afterSink (P := P) (L := L) (g := g) (w := w) d with h | h | h | h | h <;> simp [h]
  · simp

theorem site_loopEntry (d : D) : (loopEntry d).site = .ebar0 ∨ (loopEntry d).site = .bar0 := by
  unfold loopEntry; split <;> simp

theorem site_afterEld (d : D) : (afterEld L g d).site = .wsv ∨ (afterEld L g d).site = .lse := by
  unfold afterEld; split <;> simp

theorem site_nextChunk (k : Fin 4) (d : D) :
    (nextChunk k d).site = [.old 1, .old 2, .old 3, .commit].getD k.val .commit := rfl

theorem site_afterObar (k : Fin 4) (d : D) :
    (afterObar w k d).site = .oel k ∨ (afterObar w k d).site = (nextChunk k d).site := by
  unfold afterObar; split <;> simp

theorem site_afterOst (d : D) : afterOst d = .fpx ∨ afterOst d = .rsf := by
  unfold afterOst; split <;> simp

/-- The pcs of a step: forward, and no jump over the exchange load (pc 572) but to the
epilogue (pc 1154, no block) or the end, none over the epilogue's (pc 1157) but to the end. -/
@[expose]
def PcStepN (p p' : Nat) : Prop :=
  p ≤ p' ∧ (p < 572 → p' ≤ 572 ∨ 1154 ≤ p') ∧ (p < 1157 → p' ≤ 1157 ∨ 1840 ≤ p')

abbrev PcStep (c c' : D) : Prop := PcStepN c.site.pc c'.site.pc

variable {c c' : D} {e : Event}

theorem pcm_d1
    (hs : c.site = .bar0 ∨ c.site = .bwait ∨ c.site = .sldw ∨ c.site = .tcfb
      ∨ c.site = .mst ∨ c.site = .bar2 ∨ c.site = .arrV ∨ c.site = .rsf ∨ c.site = .rsfb
      ∨ c.site = .fpx ∨ c.site = .bar1 ∨ c.site = .ebar0 ∨ c.site = .est ∨ c.site = .ebar1
      ∨ c.site = .lse ∨ c.site = .efa ∨ c.site = .commit ∨ c.site = .dealloc)
    (h : succ P L g w c e = some (some c')) : PcStep c c' := by
  rcases hs with hs | hs | hs | hs | hs | hs | hs | hs | hs | hs | hs | hs | hs | hs | hs | hs |
      hs | hs <;>
    simp only [succ, hs] at h <;> cases h <;> simp [hs, Site.pc, PcStep, PcStepN]

theorem pcm_tcfa (hs : c.site = .tcfa) (h : succ P L g w c e = some (some c')) :
    PcStep c c' := by
  simp only [succ, hs] at h
  cases h
  simp only [hs, Site.pc, PcStep, PcStepN]
  split <;> simp

theorem pcm_pst {k : Fin 8} (hs : c.site = .pst k) (h : succ P L g w c e = some (some c')) :
    PcStep c c' := by
  simp only [succ, hs] at h
  cases h
  fin_cases k <;> simp [hs, Site.pc, PcStep, PcStepN]

theorem pcm_k4 {k : Fin 4}
    (hs : c.site = .rldw k ∨ c.site = .rst k ∨ c.site = .rstw k ∨ c.site = .oldw k
      ∨ c.site = .ofpx k ∨ c.site = .otma k)
    (h : succ P L g w c e = some (some c')) : PcStep c c' := by
  rcases hs with hs | hs | hs | hs | hs | hs <;>
    simp only [succ, hs] at h <;> cases h <;> fin_cases k <;>
    simp [hs, Site.pc, nextChunk, ost2Base, PcStep, PcStepN]

theorem pcm_poll (hs : c.site = .wv ∨ c.site = .wq ∨ c.site = .wsv)
    (h : succ P L g w c e = some (some c')) : PcStep c c' := by
  rcases hs with hs | hs | hs <;> simp only [succ, hs, poll] at h <;> split at h <;>
    (try split at h) <;> cases h <;> simp [hs, Site.pc, PcStep, PcStepN]

theorem pcm_rd (hs : c.site = .vm ∨ c.site = .mld ∨ c.site = .eld)
    (h : succ P L g w c e = some (some c')) : PcStep c c' := by
  rcases hs with hs | hs | hs <;> simp only [succ, hs, dataRd] at h <;> split at h <;> cases h <;>
    (rcases site_afterEld (L := L) (g := g) c with h | h <;> simp [hs, h, Site.pc, PcStep, PcStepN])

theorem pcm_sink (hs : c.site = .sink) (h : succ P L g w c e = some (some c')) :
    PcStep c c' := by
  simp only [succ, hs, dataRd] at h
  split at h <;> cases h <;>
  rcases site_afterSink (P := P) (L := L) (g := g) (w := w) c with h | h | h | h | h <;>
    simp [hs, h, Site.pc, PcStep, PcStepN]

theorem pcStepN_afterA {p : Nat} (hp : p = 168) (d : D) : PcStepN p (afterA P d).site.pc := by
  rcases site_afterA (P := P) d with h | h <;> simp [h, hp, Site.pc, PcStepN]

theorem pcm_lenA (hs : c.site = .lenA) (h : succ P L g w c e = some (some c')) :
    PcStep c c' := by
  simp only [succ, hs] at h
  unfold ncWord at h
  split at h
  · generalize rebuild 3 _ = r at h
    split at h
    · have h' := Option.some.inj (Option.some.inj h)
      subst h'
      exact pcStepN_afterA (by simp [hs, Site.pc]) _
    · exact absurd h (by simp)
    · exact absurd h (by simp)
  · exact absurd h (by simp)

theorem pcm_lenB (hs : c.site = .lenB) (h : succ P L g w c e = some (some c')) :
    PcStep c c' := by
  simp only [succ, hs] at h
  unfold ncWord at h
  split at h
  · generalize rebuild 3 _ = r at h
    split at h
    · have h' := Option.some.inj (Option.some.inj h)
      subst h'
      simp [hs, Site.pc, PcStep, PcStepN]
    · exact absurd h (by simp)
    · exact absurd h (by simp)
  · exact absurd h (by simp)

theorem pcm_sld {a : Bool} {k : Fin 2} (hs : c.site = .sld a k)
    (h : succ P L g w c e = some (some c')) : PcStep c c' := by
  have hk : k = 0 ∨ k = 1 := by omega
  rcases hk with rfl | rfl <;> simp only [succ, hs, tcLoad] at h <;> split at h <;> cases h <;>
    cases a <;> simp [hs, Site.pc, PcStep, PcStepN]

theorem pcm_rld {k : Fin 4} (hs : c.site = .rld k) (h : succ P L g w c e = some (some c')) :
    PcStep c c' := by
  simp only [succ, hs, tcLoad] at h
  split at h <;> cases h
  fin_cases k <;> simp [hs, Site.pc, PcStep, PcStepN]

theorem pcm_old {k : Fin 4} (hs : c.site = .old k) (h : succ P L g w c e = some (some c')) :
    PcStep c c' := by
  simp only [succ, hs, tcLoad] at h
  split at h <;> cases h
  fin_cases k <;> simp [hs, Site.pc, PcStep, PcStepN]

theorem pcm_pld {k : Fin 8} (hs : c.site = .pld k) (h : succ P L g w c e = some (some c')) :
    PcStep c c' := by
  simp only [succ, hs] at h
  split at h
  · split at h <;> cases h <;> fin_cases k <;> simp [hs, Site.pc, PcStep, PcStepN]
  · cases h

theorem pcm_vote (hs : c.site = .vote) (h : succ P L g w c e = some (some c')) :
    PcStep c c' := by
  simp only [succ, hs] at h
  split at h <;> cases h
  simp [hs, Site.pc, PcStep, PcStepN]

theorem pcm_ost {k : Fin 4} (hs : c.site = .ost k) (h : succ P L g w c e = some (some c')) :
    PcStep c c' := by
  simp only [succ, hs, elemNext] at h
  split at h <;> cases h
  · have := k.isLt
    simp only [hs, Site.pc, PcStep, PcStepN]
    omega
  · rcases site_afterOst c with h | h <;> fin_cases k <;> simp [hs, h, Site.pc, PcStep, PcStepN]

theorem pcm_ost2 {k : Fin 4} {j : Fin 8} (hs : c.site = .ost2 k j)
    (h : succ P L g w c e = some (some c')) : PcStep c c' := by
  simp only [succ, hs, elemNext] at h
  split at h <;> cases h
  · have := k.isLt
    have := j.isLt
    simp only [hs, Site.pc, PcStep, PcStepN]
    fin_cases k <;> simp [ost2Base] <;> omega
  · fin_cases k <;> fin_cases j <;> simp [hs, Site.pc, ost2Base, PcStep, PcStepN]

theorem pcm_obar {k : Fin 4} (hs : c.site = .obar k) (h : succ P L g w c e = some (some c')) :
    PcStep c c' := by
  simp only [succ, hs] at h
  cases h
  have h1 := site_afterObar (w := w) k c
  have h2 := site_nextChunk k c
  fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at h1 h2 hs ⊢ <;>
    rcases h1 with h1 | h1 <;> simp [hs, h1, h2, Site.pc, PcStep, PcStepN]

theorem pcm_oel {k : Fin 4} (hs : c.site = .oel k) (h : succ P L g w c e = some (some c')) :
    PcStep c c' := by
  simp only [succ, hs] at h
  split at h
  · cases h
    split <;> fin_cases k <;> simp [hs, Site.pc, nextChunk, PcStep, PcStepN]
  · cases h

theorem pcm_smr (hs : c.site = .smr) (h : succ P L g w c e = some (some c')) :
    PcStep c c' := by
  simp only [succ, hs] at h
  have h' := Option.some.inj (Option.some.inj h)
  subst h'
  rcases site_afterSmr (P := P) (L := L) (g := g) (w := w) c with h | h | h | h | h | h <;>
    simp [hs, h, Site.pc, PcStep, PcStepN]

theorem pcm_arrL (hs : c.site = .arrL) (h : succ P L g w c e = some (some c')) :
    PcStep c c' := by
  simp only [succ, hs] at h
  have h' := Option.some.inj (Option.some.inj h)
  subst h'
  rcases site_loopEntry c with h | h <;> simp [hs, h, Site.pc, PcStep, PcStepN]

theorem pcm_ebar (hs : c.site = .ebar) (h : succ P L g w c e = some (some c')) :
    PcStep c c' := by
  simp only [succ, hs] at h
  have h' := Option.some.inj (Option.some.inj h)
  subst h'
  rcases site_finish (w := w) c with h | h <;> simp [hs, h, Site.pc, PcStep, PcStepN]

/-- **The control machine goes forward**: a step from a site other than the softmax-ready
arrival goes to a site of at least the same pc. -/
theorem succ_pc_step (h : succ P L g w c e = some (some c')) (hs : c.site ≠ .arrS) :
    PcStep c c' := by
  cases hc : c.site with
  | smr => exact pcm_smr hc h
  | sink => exact pcm_sink hc h
  | lenA => exact pcm_lenA hc h
  | lenB => exact pcm_lenB hc h
  | bwait => exact pcm_d1 (by simp [hc]) h
  | arrL => exact pcm_arrL hc h
  | bar0 => exact pcm_d1 (by simp [hc]) h
  | wv => exact pcm_poll (by simp [hc]) h
  | wq => exact pcm_poll (by simp [hc]) h
  | tcfa => exact pcm_tcfa hc h
  | sld a k => exact pcm_sld hc h
  | sldw => exact pcm_d1 (by simp [hc]) h
  | tcfb => exact pcm_d1 (by simp [hc]) h
  | vm => exact pcm_rd (by simp [hc]) h
  | pst k => exact pcm_pst hc h
  | bar1 => exact pcm_d1 (by simp [hc]) h
  | pld k => exact pcm_pld hc h
  | mst => exact pcm_d1 (by simp [hc]) h
  | bar2 => exact pcm_d1 (by simp [hc]) h
  | arrV => exact pcm_d1 (by simp [hc]) h
  | mld => exact pcm_rd (by simp [hc]) h
  | vote => exact pcm_vote hc h
  | ost k => exact pcm_ost hc h
  | rsf => exact pcm_d1 (by simp [hc]) h
  | rld k => exact pcm_rld hc h
  | rldw k => exact pcm_k4 (k := k) (by simp [hc]) h
  | rst k => exact pcm_k4 (k := k) (by simp [hc]) h
  | rstw k => exact pcm_k4 (k := k) (by simp [hc]) h
  | rsfb => exact pcm_d1 (by simp [hc]) h
  | fpx => exact pcm_d1 (by simp [hc]) h
  | arrS => exact absurd hc hs
  | ebar0 => exact pcm_d1 (by simp [hc]) h
  | est => exact pcm_d1 (by simp [hc]) h
  | ebar1 => exact pcm_d1 (by simp [hc]) h
  | eld => exact pcm_rd (by simp [hc]) h
  | lse => exact pcm_d1 (by simp [hc]) h
  | wsv => exact pcm_poll (by simp [hc]) h
  | efa => exact pcm_d1 (by simp [hc]) h
  | old k => exact pcm_old hc h
  | oldw k => exact pcm_k4 (k := k) (by simp [hc]) h
  | ost2 k j => exact pcm_ost2 hc h
  | ofpx k => exact pcm_k4 (k := k) (by simp [hc]) h
  | obar k => exact pcm_obar hc h
  | oel k => exact pcm_oel hc h
  | otma k => exact pcm_k4 (k := k) (by simp [hc]) h
  | commit => exact pcm_d1 (by simp [hc]) h
  | ebar => exact pcm_ebar hc h
  | dealloc => exact pcm_d1 (by simp [hc]) h
  | exit => simp only [succ, hc] at h; cases h

/-- **The loop's step goes to the block's head or to the epilogue.** -/
theorem succ_arrS (h : succ P L g w c e = some (some c')) (hs : c.site = .arrS) :
    c'.site = .bar0 ∨ c'.site = .ebar0 := by
  simp only [succ, hs] at h
  split at h
  · cases h; simp
  · cases h; simp

/-- **The control machine goes forward**: a step from a site other than the softmax-ready
arrival goes to a site of at least the same pc. -/
theorem succ_pc_mono (h : succ P L g w c e = some (some c')) (hs : c.site ≠ .arrS) :
    c.site.pc ≤ c'.site.pc := (succ_pc_step h hs).1

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Control

end

section

-- domain: consistent
public section

/-! # The block's sites stay in the block

A step of warpgroup 0's control machine from a site of the block (pc 566 to 1121) goes to a site of
pc at most 1122: the block ends at the softmax-ready arrival, never in the epilogue. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Control
open PTX PTX.Proof

noncomputable section

set_option maxRecDepth 4000

variable {P : Params} {L : Launch} {g : Nat} {w : BitVec 64} {c c' : D} {e : Event}

/-- **A step inside the block stays in the block** (pc at most 1122). -/
theorem succ_loop (h : succ P L g w c e = some (some c')) (h1 : 566 ≤ c.site.pc)
    (h2 : c.site.pc ≤ 1121) : c'.site.pc ≤ 1122 := by
  cases hs : c.site <;> simp only [hs, Site.pc] at h1 h2
  all_goals try (exfalso; omega)
  all_goals try (rename_i arm k; cases arm <;> fin_cases k <;> simp at h1; done)
  all_goals try (rename_i k; fin_cases k <;> simp at h2; done)
  all_goals try (rename_i cc k; fin_cases cc <;> simp [ost2Base] at h2 h1 <;> omega)
  case mst | bar2 | arrV | rsf | rsfb | fpx =>
    simp only [succ, hs] at h
    cases h
    simp [Site.pc]
  case mld =>
    simp only [succ, hs, dataRd] at h
    split at h <;> cases h <;> simp [Site.pc]
  case vote =>
    simp only [succ, hs] at h
    split at h <;> cases h
    simp [Site.pc]
  case ost k =>
    simp only [succ, hs, elemNext] at h
    split at h <;> cases h
    · have := k.isLt
      simp only [Site.pc]
      omega
    · rcases site_afterOst c with h | h <;> fin_cases k <;> simp [h, Site.pc]
  case rld k =>
    simp only [succ, hs, tcLoad] at h
    split at h <;> cases h
    fin_cases k <;> simp [Site.pc]
  case rldw k | rst k | rstw k =>
    simp only [succ, hs] at h
    cases h
    fin_cases k <;> simp [Site.pc]

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Control

end

section

public section

/-! # The strict control steps of warpgroup 0 -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Control
open PTX PTX.Proof

/-- Prove an exact local continuation from the checked instruction shards. -/
macro "wg0_cert_seg" : tactic => `(tactic| (
  intro t h
  cert_path h using cert_close))

set_option hygiene false in
macro "w0s_state " d:ident : tactic => `(tactic|
  obtain ⟨s, el, a0, l0, l1, cnt, bi, vs, pv, sl, ps, vt⟩ := $d)

/-- A scalar event advances to a certified local path of the native control machine. -/
theorem scalarAdvanceStep {P : Params} {L : Launch} {g : Nat} {w : BitVec 64}
    {d dn : D} {op : Op}
    (hc : kernel.code[d.site.pc]? = some ⟨none, op⟩) (hl : op.isLocal = false)
    (hfire : ∀ {t e u}, Fires d.site.pc (eventTmpl Assumptions.all L g t op) e (some u) →
      u = PTX.next t)
    (hn : ∀ e, succ P L g w d e = some (some dn))
    (hd : d.el = 0) (hdn : dn.el = 0) (hi : dn.el < elems dn.site)
    (hpath : ∃ n, Seg kernel Assumptions.all L g n (d.site.pc + 1)
      (facts P L g w d) dn.site.pc (facts P L g w dn)) :
    (sites P L g w).toInline.StepAt d where
  site _ := ⟨_, hc, hl, trivial⟩
  step := by
    intro t e u ins ht _ hcode hf
    obtain rfl := Option.some.inj (hcode.symm.trans hc)
    obtain rfl := hfire hf
    have ht' : At t d.site.pc (facts P L g w d) :=
      ⟨ht.1, ht.2.1.trans hd, ht.2.2.1.trans (by simp [D.acc, hd]), ht.2.2.2⟩
    obtain ⟨n, hseg⟩ := hpath
    obtain ⟨v, hr, hv⟩ := hseg _ ht'.next
    have hv' : (sites P L g w).AtD dn v :=
      ⟨hv.1, hv.2.1.trans hdn.symm, hv.2.2.1.trans (by simp [D.acc, hdn]), hv.2.2.2⟩
    exact .inl (.inr ⟨dn, v, hn e, V5.Core.run_rtg hr, hv', hi⟩)

theorem proxyContinues {A : List Assumption} {L : Launch} {g pc : Nat} {t u : TState}
    {k : ProxyFence} {ord : Option (FenceSem × MbarScope)} {e : Event}
    (hf : Fires pc (eventTmpl A L g t (.fence (.proxy k ord none))) e (some u)) :
    u = PTX.next t :=
  Option.some.inj hf.2

set_option hygiene false in
/-- Discharge a scalar step at a decoded site, checking the continuation on the code shards. -/
macro (name := w0sAdvance) doc:(docComment)? "w0s_advance " n:ident " : " site:term:max
    " by " event:term : command =>
  `($[$doc]? theorem $n (d : D) (hs : d.site = $site) (he : d.el = 0) :
      (sites P L g w).toInline.StepAt d := by
    w0s_state d
    simp only at hs he
    subst he hs
    have step : (sites P L g w).toInline.StepAt
      ⟨$site, 0, a0, l0, l1, cnt, bi, vs, pv, sl, ps, vt⟩ := by
      refine scalarAdvanceStep (by cert_code) rfl $event (fun _ => rfl) rfl rfl
        (by dsimp only [nextChunk, elems]; decide) ?_
      cert_span using wg0_cert_seg
    exact step)

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Control

end

section

public section

/-! # The staging pointers' bytes: bounds and the swizzle's normal form

The row's offset is below `2 ^ 15` (`stQuad_lt`), each chunk's unswizzled byte and the pointer's
swizzled byte are below `2 ^ 32` (`stP_lt`, `stW_lt`); the widened base word is the base
(`zext_sbw`); the swizzle's xor as the evaluation writes it (`stage_xor`, `st_norm`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Control
open PTX PTX.Proof
open PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Word

variable {P : Params} {L : Launch} {m : Mem0} {g : Nat}

/-- The row's byte offset is below `2 ^ 15`. -/
theorem stQuad_lt (L : Launch) (g : Nat) : (stQuad L g).toNat < 2 ^ 15 := by
  have htr : ∀ y : BitVec 64, (truncBits 32 y).toNat ≤ y.toNat := fun y => by
    simp only [truncBits, BitVec.toNat_ofNat]
    exact Nat.le_trans (Nat.mod_le _ _) (Nat.mod_le _ _)
  have hand : ∀ a b : BitVec 64, (a &&& b).toNat ≤ b.toNat := fun a b => by
    rw [BitVec.toNat_and]; exact Nat.and_le_right
  have ha : (r32 (andi (shl (tw L g) 6) 4032)).toNat < 2 ^ 14 :=
    Nat.lt_of_le_of_lt (htr _) (Nat.lt_of_le_of_lt (hand _ _) (by decide))
  have hb : (r32 (andi (shl (tw L g) 7) 8192)).toNat < 2 ^ 14 :=
    Nat.lt_of_le_of_lt (htr _) (Nat.lt_of_le_of_lt (hand _ _) (by decide))
  have hr : (r32 (stRow L g)).toNat < 2 ^ 14 := by
    refine Nat.lt_of_le_of_lt (htr _) ?_
    show (r32 (andi (shl (tw L g) 6) 4032) ||| r32 (andi (shl (tw L g) 7) 8192)).toNat < 2 ^ 14
    rw [BitVec.toNat_or]; exact Nat.or_lt_two_pow ha hb
  show (BitVec.ofNat 64 ((r32 (stRow L g)).toNat * (i32 2).toNat)).toNat < 2 ^ 15
  have h2 : (i32 2).toNat = 2 := by decide
  rw [BitVec.toNat_ofNat, h2]
  exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) (by omega)

/-- The unswizzled bytes are below `2 ^ 32`. -/
theorem stP_lt (hp : Pre P L m) (g : Nat) {k : Nat} (hk : k < 8) : stP L g k < 2 ^ 32 := by
  have := sharedBase_lt hp
  have := stQuad_lt L g
  unfold stP; omega

/-- The shared base word, widened, is the base's number. -/
theorem zext_sbw (hp : Pre P L m) : zext (sbw L) = BitVec.ofNat 64 L.sharedBase := by
  have := sharedBase_lt hp
  apply BitVec.eq_of_toNat_eq
  simp only [zext, sbw, r32, truncBits, BitVec.toNat_ofNat, Nat.add_zero]
  omega

/-- The swizzle's xor of a pointer below `2 ^ 32` with its masked eighth. -/
theorem stage_xor {A : Nat} (hA : A < 2 ^ 32) :
    BitVec.ofNat 64 ((A / 8 % 18446744073709551616 &&& 112) % 18446744073709551616) ^^^
      BitVec.ofNat 64 A = BitVec.ofNat 64 ((A / 8 &&& 112) ^^^ A) := by
  have h2 : A / 8 % 18446744073709551616 = A / 8 := Nat.mod_eq_of_lt (by omega)
  have h3 : (A / 8 &&& 112) % 18446744073709551616 = A / 8 &&& 112 :=
    Nat.mod_eq_of_lt (Nat.and_lt_two_pow _ (n := 64) (by decide))
  rw [h2, h3, V5.Arith.ofNat_xor]

/-- The pointer's bits as the swizzle's shift reads them. -/
theorem st_norm {A : Nat} (hA : A < 2 ^ 32) :
    (Int.ofNat (A % 18446744073709551616) % 18446744073709551616).toNat % 18446744073709551616
      = A := by
  have h : A % 18446744073709551616 = A := Nat.mod_eq_of_lt (by omega)
  rw [h, Int.ofNat_eq_natCast, Int.emod_eq_of_lt (Int.natCast_nonneg A) (by omega),
    Int.toNat_natCast, h]

/-- The swizzled bytes are below `2 ^ 32`. -/
theorem stW_lt (hp : Pre P L m) (g : Nat) {k : Nat} (hk : k < 8) : stW L g k < 2 ^ 32 := by
  have h1 := stP_lt hp g hk
  have h2 : stM L g k < 2 ^ 32 :=
    Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
  exact Nat.xor_lt_two_pow h2 h1

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Control

end

section

public section

/-! # Warpgroup 0's strict steps: kinds

`stepAt_tcLdS`: a Tensor Memory load into registers the control facts do not name continues to
the successor `dn` whatever it loads, the successor's facts being the state's (the load writes
data registers only), reached by the exact segment `hseg`. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Control
open PTX PTX.Proof

noncomputable section

variable {P : Params} {L : Launch} {g : Nat} {w : BitVec 64}

/-- **A Tensor Memory load**: the strict step. -/
theorem stepAt_tcLdS {d dn : D} {pc : Nat} {ds : List Nat} {ta : Nat} {sh : TcShape}
    (hpc : d.site.pc = pc) (hc : kernel.code[pc]? = some ⟨none, .tcLd ds ta sh⟩)
    (hsh : ∀ s, sh ≠ .packed16 s)
    (hn : ∀ a vals, (sites P L g w).next d ⟨pc, .tc (.ld a vals sh)⟩ = some (some dn))
    (hs : d.el = 0) (hs' : dn.el = 0) (hoff : ∀ r ∈ ctlLive pc, r ∉ ds)
    (hdn : dn.el < elems dn.site)
    (hseg : ∃ n, Seg kernel Assumptions.all L g n (d.site.pc + 1) (facts P L g w d)
      dn.site.pc (facts P L g w dn)) :
    (sites P L g w).toInline.StepAt d := by
  subst hpc
  refine ⟨fun _ => ⟨_, hc, rfl, trivial⟩, ?_⟩
  intro t e u ins hat _ hcode hf
  obtain rfl := Option.some.inj (hcode.symm.trans hc)
  have ht : At (PTX.next t) (d.site.pc + 1) (facts P L g w d) :=
    At.next ⟨hat.1, hat.2.1.trans hs, hat.2.2.1.trans (by simp [D.acc, hs]), hat.2.2.2⟩
  have hw : Assumptions.all.any (·.tcLdWait t.pc) = false := hat.1 ▸ noLdWait _
  obtain ⟨a, vals, _, rfl, rfl⟩ := V5.Core.fires_tcLd hsh hf hw
  obtain ⟨hp, hsb, ha, hft⟩ := setRegsState (PTX.next t) ds vals
  have hF := holds_setRegs_frame (ds := ds) (vals := vals) ht.2.2.2.2
    (fun r hr => ⟨hoff r hr, hr, rfl⟩)
  have hu : At _ (d.site.pc + 1) (facts P L g w d) :=
    ⟨hp.trans ht.1, hsb.trans ht.2.1, ha.trans ht.2.2.1, hft.trans ht.2.2.2.1, hF⟩
  obtain ⟨v, hv⟩ := strictPathTo (C := sites P L g w) (d := d) (dn := dn)
    (hn a vals) hu (fun _ h => ⟨h.1, h.2.1.trans hs'.symm,
      h.2.2.1.trans (by simp [D.acc, hs']), h.2.2.2⟩) hdn hseg
  exact .inl (.inr ⟨dn, v, hv⟩)

/-- A site that is no peer read has an empty accumulator. -/
theorem acc_nil_nopld {d : D} (hnp : ∀ k, d.site ≠ .pld k) : D.acc d = [] := by
  unfold D.acc
  split
  · rfl
  · split
    · rename_i k hk
      exact absurd hk (hnp k)
    · rfl

/-- **A vector store of `n` elements**: the first three elements stay at the instruction, the last
goes on to `s` by the exact segment `hseg`. -/
theorem stepAt_stS {d : D} {pc : Nat} {gd : Option (Nat × Bool)} {a : MemAccess} {s : Site}
    {n : Nat}
    (hpc : d.site.pc = pc) (hc : kernel.code[pc]? = some ⟨gd, .mem a⟩) (hk : a.kind = .store)
    (hl : (Op.mem a).isLocal = false) (hlen : a.srcs.length = n) (he : elems d.site = n)
    (hnp : ∀ k, d.site ≠ .pld k)
    (hg : V5.Cert.SiteGuardTrue (facts P L g w d) gd) (hs0 : 0 < elems s)
    (hsd : ∀ e, (sites P L g w).next d e = some (some (elemNext d n s)))
    (hseg : ∃ m, Seg kernel Assumptions.all L g m (pc + 1) (facts P L g w d)
      s.pc (facts P L g w { d with site := s, el := 0 })) :
    (sites P L g w).toInline.StepAt d := by
  subst hpc
  refine ⟨fun _ => ⟨_, hc, hl, hg⟩, ?_⟩
  intro t e u ins ht hi hcode hf
  by_cases h3 : d.el + 1 < n
  · obtain rfl := Option.some.inj (hcode.symm.trans hc)
    obtain ⟨_, _, _, rfl⟩ := V5.Core.fires_st hk hf
    have hb : t.sub + 1 < a.srcs.length := by rw [ht.2.1, hlen]; exact h3
    have hn := hsd e
    simp only [elemNext, h3, ↓reduceIte] at hn
    rw [afterStore, ite_eq_left hb]
    refine .inl (.inr ⟨{ d with el := d.el + 1 }, _, hn, .refl, ?_, ?_⟩)
    · refine ⟨ht.1, congrArg (· + 1) ht.2.1, ?_, ht.2.2.2⟩
      exact ht.2.2.1.trans ((acc_nil_nopld (d := d) hnp).trans
        (acc_nil_nopld (d := { d with el := d.el + 1 }) hnp).symm)
    · change d.el + 1 < elems d.site
      simpa only [he] using h3
  · let dst : D := { d with site := s, el := 0 }
    have hn : (sites P L g w).next d e = some (some dst) := by
      rw [hsd e]
      simp only [elemNext, h3, ↓reduceIte, dst]
    refine finishStoreFor (C := sites P L g w) (d := d) (dn := dst)
      hc hk hn ?_ (fun _ hv => hv) hs0 hseg ins ht hi hcode hf
    intro v hv
    exact ⟨hv.1, by rw [hv.2.1, hlen]; exact h3,
      hv.2.2.1.trans (acc_nil_nopld hnp), hv.2.2.2⟩

/-- **A Tensor Memory store** (no implicit wait): the strict step. -/
theorem stepAt_tcStS {d dn : D} {pc : Nat} {ta : Nat} {ss : List Opnd} {sh : TcShape}
    (hpc : d.site.pc = pc) (hc : kernel.code[pc]? = some ⟨none, .tcSt ta ss sh⟩)
    (hw : Assumptions.all.any (·.tcStWaitLd pc) = false)
    (hn : ∀ e, (sites P L g w).next d e = some (some dn)) (hs : d.el = 0) (hs' : dn.el = 0)
    (hdn : dn.el < elems dn.site)
    (hseg : ∃ n, Seg kernel Assumptions.all L g n (pc + 1) (facts P L g w d)
      dn.site.pc (facts P L g w dn)) :
    (sites P L g w).toInline.StepAt d := by
  subst hpc
  refine ⟨fun _ => ⟨_, hc, rfl, trivial⟩, ?_⟩
  intro t e u ins hat _ hcode hf
  obtain rfl := Option.some.inj (hcode.symm.trans hc)
  have hwait : Assumptions.all.any (·.tcStWaitLd t.pc) = false := hat.1 ▸ hw
  obtain rfl := tcStoreContinues hwait hf
  have hu : At (PTX.next t) (d.site.pc + 1) (facts P L g w d) :=
    At.next ⟨hat.1, hat.2.1.trans hs, hat.2.2.1.trans (by simp [D.acc, hs]), hat.2.2.2⟩
  obtain ⟨v, hv⟩ := strictPathTo (C := sites P L g w) (d := d) (dn := dn)
    (hn e) hu (fun _ h => ⟨h.1, h.2.1.trans hs'.symm,
      h.2.2.1.trans (by simp [D.acc, hs']), h.2.2.2⟩) hdn hseg
  exact .inl (.inr ⟨dn, v, hv⟩)

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Control

end

section

public section

/-! # Warpgroup 0's strict steps at the output chunks' sites -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Control
open PTX PTX.Proof
open PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Word

noncomputable section
set_option maxRecDepth 100000

variable {P : Params} {L : Launch} {g : Nat} {w : BitVec 64}

set_option hygiene false in
/-- Certify both local paths after an output barrier. -/
macro (name := w0sBranch) doc:(docComment)? "w0s_branch " n:ident " : " site:term:max
    " after " choose:term:max " at " branch:num " testing " predicate:num
    " reducing " rule:ident " with " test:term : command =>
  `($[$doc]? theorem $n (d : D) (hs : d.site = $site) (he : d.el = 0) :
      (sites P L g w).toInline.StepAt d := by
    w0s_state d
    simp only at hs he
    subst he hs
    let src : D := ⟨$site, 0, a0, l0, l1, cnt, bi, vs, pv, sl, ps, vt⟩
    have step : (sites P L g w).toInline.StepAt src := by
      refine scalarAdvanceStep (dn := $choose src) (by cert_code) rfl
        (fun hf => barSyncNext hf) (fun _ => rfl) rfl ?_ ?_ ?_
      · unfold $rule
        split <;> rfl
      · unfold $rule
        split <;> exact Nat.one_pos
      · cases hb : $test
        all_goals
          refine certThen (q := $branch) (H :=
            factsFrom (ctlLive $branch) (valueOf P L g w src)) ?_ ?_
          · cert_span using wg0_cert_seg
          · refine certThen ⟨1, exactBranch _ (mla_code% $branch)
              bra_rule noSegments.segFreePc (pred := $predicate)
              (mem_factsFrom_eq (by decide +kernel) (congrArg Value.pred hb))⟩ ?_
            unfold $rule
            simp only [hb, ↓reduceIte, Bool.false_eq_true, nextChunk]
            cert_span using wg0_cert_seg
    exact step)

private abbrev elected (L : Launch) (g : Nat) (k : Fin 4) (d : D) (ld : Nat) : D :=
  if PTX.laneOf L g = ld then { d with site := .otma k } else nextChunk k d

private theorem strictElection (k : Fin 4) {d : D} {r p mask : Nat}
    (hs : d.site = .oel k) (hd : d.el = 0)
    (hc : kernel.code[d.site.pc]? =
      some ⟨none, .warp ⟨.elect, none, [some r, some p], [], some (.reg mask)⟩⟩)
    (hm : (mask, w32 (i32 (-1))) ∈ facts P L g w d)
    (hr : ∀ q ∈ facts P L g w d, q.1 ≠ r)
    (hp : ∀ q ∈ facts P L g w d, q.1 ≠ p) (hrp : r ≠ p)
    (hpath : ∀ ld, ∃ n, Seg kernel Assumptions.all L g n (d.site.pc + 1)
      ((p, .pred (PTX.laneOf L g == ld)) ::
        (r, .bits 32 (BitVec.ofNat 64 ld)) :: facts P L g w d)
      (elected L g k d ld).site.pc (facts P L g w (elected L g k d ld))) :
    (sites P L g w).toInline.StepAt d where
  site _ := ⟨_, hc, rfl, trivial⟩
  step := by
    intro t e u ins hat _ hcode hf
    have hmask := V5.Core.readBits_b32 (L := L) (g := g) (a := 4294967295)
      (holds_mem hat.2.2.2.2 hm) (by decide)
    have hmem : electMember (BitVec.ofNat 64 4294967295).toNat (PTX.laneOf L g) :=
      V5.Core.electMember_full (Nat.mod_lt _ (by decide))
    obtain ⟨inst, ld, rfl, hu⟩ := V5.site_elect hcode hc hmask hmem hf
    obtain rfl := Option.some.inj hu
    have hAt : At t d.site.pc (facts P L g w d) :=
      ⟨hat.1, hat.2.1.trans hd, hat.2.2.1.trans (by simp [D.acc, hd]), hat.2.2.2⟩
    have hLeader : At (setReg t r (.bits 32 (BitVec.ofNat 64 ld))) d.site.pc
        ((r, .bits 32 (BitVec.ofNat 64 ld)) :: facts P L g w d) :=
      ⟨hAt.1, hAt.2.1, hAt.2.2.1, hAt.2.2.2.1, Function.update_self ..,
        holds_update hAt.2.2.2.2 hr⟩
    have hPred : ∀ q ∈ (r, Value.bits 32 (BitVec.ofNat 64 ld)) :: facts P L g w d, q.1 ≠ p :=
      List.forall_mem_cons.mpr ⟨hrp, hp⟩
    let dn := elected L g k d ld
    obtain ⟨n, hseg⟩ := hpath ld
    obtain ⟨v, hrun, hv⟩ := hseg _ (hLeader.set hPred)
    have hz : dn.el = 0 := by unfold dn elected nextChunk; split_ifs <;> exact hd
    exact .inl (.inr ⟨dn, v, by simp [sites, succ, hs, dn, elected],
      V5.Core.run_rtg hrun,
      ⟨hv.1, hv.2.1.trans hz.symm, hv.2.2.1.trans (by simp [D.acc, hz]), hv.2.2.2⟩,
      by change dn.el < elems dn.site; rw [hz]; cases dn.site <;> exact Nat.zero_lt_succ _⟩)

set_option hygiene false in
local macro "w0s_elect " n:ident " : " k:num " by " hc:term:max ", " mask:term:max
    ", " b:num ", " p:num : command =>
  `(theorem $n (d : D) (hs : d.site = .oel $k) (he : d.el = 0) :
      (sites P L g w).toInline.StepAt d := by
    w0s_state d
    simp only at hs he
    subst he hs
    let src : D := ⟨.oel $k, 0, a0, l0, l1, cnt, bi, vs, pv, sl, ps, vt⟩
    have step : (sites P L g w).toInline.StepAt src := by
      refine strictElection $k (d := src) rfl rfl $hc
        (mem_factsFrom_eq (r := $mask)
          (by change $mask ∈ ctlLive (Site.oel $k).pc; decide +kernel) rfl)
        (by fresh_fact) (by fresh_fact) (by decide) ?_
      intro ld
      by_cases hl : PTX.laneOf L g = ld
      · simp only [elected, hl, ↓reduceIte, beq_self_eq_true]
        refine certThen (q := $b) (H := ($p, .pred false) ::
          factsFrom ((ctlLive $b).erase $p) (valueOf P L g w src)) ?_ ?_
        · cert_span using wg0_cert_seg
        · refine certThen ⟨1, exactBranch false (mla_code% $b)
            bra_rule noSegments.segFreePc List.mem_cons_self⟩ ?_
          cert_span using wg0_cert_seg
      · rw [beq_eq_false_iff_ne.mpr hl]
        simp only [elected, hl, ↓reduceIte, nextChunk]
        refine certThen (q := $b) (H := ($p, .pred true) ::
          factsFrom ((ctlLive $b).erase $p) (valueOf P L g w src)) ?_ ?_
        · cert_span using wg0_cert_seg
        · refine certThen ⟨1, exactBranch true (mla_code% $b)
            bra_rule noSegments.segFreePc List.mem_cons_self⟩ ?_
          cert_span using wg0_cert_seg
    exact step)

/-- The output chunk's proxy fence 0. -/
w0s_advance stepAt_ofpx0S : (.ofpx 0) by proxyContinues

/-- The output chunk's barrier 0. -/
w0s_branch stepAt_obar0S : (.obar 0) after (afterObar w 0) at 1346 testing 121
  reducing afterObar with (scmpi .gt .s w 1)

w0s_elect stepAt_oel0S : 0 by Shard2.code_elect_2,
  Regs.reg_elect_2_val, 1354, 122

/-- The output chunk's TMA store 0. -/
w0s_advance stepAt_otma0S : (.otma 0) by tensorStoreContinues

/-- The output chunk's proxy fence 1. -/
w0s_advance stepAt_ofpx1S : (.ofpx 1) by proxyContinues

/-- The output chunk's barrier 1. -/
w0s_branch stepAt_obar1S : (.obar 1) after (afterObar w 1) at 1503 testing 123
  reducing afterObar with (scmpi .gt .s w 1)

w0s_elect stepAt_oel1S : 1 by Shard2.code_elect_3,
  Regs.reg_elect_3_val, 1511, 124

/-- The output chunk's TMA store 1. -/
w0s_advance stepAt_otma1S : (.otma 1) by tensorStoreContinues

/-- The output chunk's proxy fence 2. -/
w0s_advance stepAt_ofpx2S : (.ofpx 2) by proxyContinues

/-- The output chunk's barrier 2. -/
w0s_branch stepAt_obar2S : (.obar 2) after (afterObar w 2) at 1660 testing 125
  reducing afterObar with (scmpi .gt .s w 1)

w0s_elect stepAt_oel2S : 2 by Shard3.code_elect_4,
  Regs.reg_elect_4_val, 1668, 126

/-- The output chunk's TMA store 2. -/
w0s_advance stepAt_otma2S : (.otma 2) by tensorStoreContinues

/-- The output chunk's proxy fence 3. -/
w0s_advance stepAt_ofpx3S : (.ofpx 3) by proxyContinues

/-- The output chunk's barrier 3. -/
w0s_branch stepAt_obar3S : (.obar 3) after (afterObar w 3) at 1818 testing 127
  reducing afterObar with (scmpi .gt .s w 1)

w0s_elect stepAt_oel3S : 3 by Shard3.code_elect_5,
  Regs.reg_elect_5_val, 1826, 128

/-- The output chunk's TMA store 3. -/
w0s_advance stepAt_otma3S : (.otma 3) by tensorStoreContinues

theorem stepAt_ofpxS (c : Fin 4) (d : D) (hs : d.site = .ofpx c) (he : d.el = 0) :
    (sites P L g w).toInline.StepAt d := by
  fin_cases c
  · exact stepAt_ofpx0S d hs he
  · exact stepAt_ofpx1S d hs he
  · exact stepAt_ofpx2S d hs he
  · exact stepAt_ofpx3S d hs he

theorem stepAt_obarS (c : Fin 4) (d : D) (hs : d.site = .obar c) (he : d.el = 0) :
    (sites P L g w).toInline.StepAt d := by
  fin_cases c
  · exact stepAt_obar0S d hs he
  · exact stepAt_obar1S d hs he
  · exact stepAt_obar2S d hs he
  · exact stepAt_obar3S d hs he

theorem stepAt_oelS (c : Fin 4) (d : D) (hs : d.site = .oel c) (he : d.el = 0) :
    (sites P L g w).toInline.StepAt d := by
  fin_cases c
  · exact stepAt_oel0S d hs he
  · exact stepAt_oel1S d hs he
  · exact stepAt_oel2S d hs he
  · exact stepAt_oel3S d hs he

theorem stepAt_otmaS (c : Fin 4) (d : D) (hs : d.site = .otma c) (he : d.el = 0) :
    (sites P L g w).toInline.StepAt d := by
  fin_cases c
  · exact stepAt_otma0S d hs he
  · exact stepAt_otma1S d hs he
  · exact stepAt_otma2S d hs he
  · exact stepAt_otma3S d hs he

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Control

end

section

public section

/-! # Warpgroup 0's strict steps at the rescale stores -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Control
open PTX PTX.Proof
open PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Word

noncomputable section
set_option maxRecDepth 100000

variable {P : Params} {L : Launch} {g : Nat} {w : BitVec 64}

theorem stepAt_rst0S (d : D) (hs : d.site = .rst 0) (he : d.el = 0) :
    (sites P L g w).toInline.StepAt d := by
  w0s_state d
  simp only at hs he
  subst he hs
  refine stepAt_tcStS (pc := 814) (dn := ⟨.rstw 0, 0, a0, l0, l1, cnt, bi, vs, pv, sl, ps, vt⟩)
    rfl Shard1.code_tc_12 (by decide +kernel) (fun _ => rfl) rfl rfl Nat.one_pos ?_
  dsimp only [sites, facts, Site.pc]
  cert_span using wg0_cert_seg

w0s_advance stepAt_rstw0S : (.rstw 0) by tcStoreWaitContinues

theorem stepAt_rst1S (d : D) (hs : d.site = .rst 1) (he : d.el = 0) :
    (sites P L g w).toInline.StepAt d := by
  w0s_state d
  simp only at hs he
  subst he hs
  refine stepAt_tcStS (pc := 915) (dn := ⟨.rstw 1, 0, a0, l0, l1, cnt, bi, vs, pv, sl, ps, vt⟩)
    rfl Shard1.code_tc_16 (by decide +kernel) (fun _ => rfl) rfl rfl Nat.one_pos ?_
  dsimp only [sites, facts, Site.pc]
  cert_span using wg0_cert_seg

w0s_advance stepAt_rstw1S : (.rstw 1) by tcStoreWaitContinues

theorem stepAt_rst2S (d : D) (hs : d.site = .rst 2) (he : d.el = 0) :
    (sites P L g w).toInline.StepAt d := by
  w0s_state d
  simp only at hs he
  subst he hs
  refine stepAt_tcStS (pc := 1016) (dn := ⟨.rstw 2, 0, a0, l0, l1, cnt, bi, vs, pv, sl, ps, vt⟩)
    rfl Shard1.code_tc_20 (by decide +kernel) (fun _ => rfl) rfl rfl Nat.one_pos ?_
  dsimp only [sites, facts, Site.pc]
  cert_span using wg0_cert_seg

w0s_advance stepAt_rstw2S : (.rstw 2) by tcStoreWaitContinues

theorem stepAt_rst3S (d : D) (hs : d.site = .rst 3) (he : d.el = 0) :
    (sites P L g w).toInline.StepAt d := by
  w0s_state d
  simp only at hs he
  subst he hs
  refine stepAt_tcStS (pc := 1117) (dn := ⟨.rstw 3, 0, a0, l0, l1, cnt, bi, vs, pv, sl, ps, vt⟩)
    rfl Shard2.code_tc_24 (by decide +kernel) (fun _ => rfl) rfl rfl Nat.one_pos ?_
  dsimp only [sites, facts, Site.pc]
  cert_span using wg0_cert_seg

w0s_advance stepAt_rstw3S : (.rstw 3) by tcStoreWaitContinues

theorem stepAt_rstS (c : Fin 4) (d : D) (hs : d.site = .rst c) (he : d.el = 0) :
    (sites P L g w).toInline.StepAt d := by
  fin_cases c
  · exact stepAt_rst0S d hs he
  · exact stepAt_rst1S d hs he
  · exact stepAt_rst2S d hs he
  · exact stepAt_rst3S d hs he

theorem stepAt_rstwS (c : Fin 4) (d : D) (hs : d.site = .rstw c) (he : d.el = 0) :
    (sites P L g w).toInline.StepAt d := by
  fin_cases c
  · exact stepAt_rstw0S d hs he
  · exact stepAt_rstw1S d hs he
  · exact stepAt_rstw2S d hs he
  · exact stepAt_rstw3S d hs he

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Control

end

section

public section

/-! # Warpgroup 0's strict steps at the vector stores -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Control
open PTX PTX.Proof
open PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Word

noncomputable section
set_option maxRecDepth 100000

variable {P : Params} {L : Launch} {g : Nat} {w : BitVec 64}

set_option hygiene false in
/-- A vector-store site's strict step: `stepAt_stS` at `pc`, next site `s`. -/
local macro "stS_site " n:ident " : " site:term " => " pc:num s:term:max c:ident : command =>
  `(theorem $n (d : D) (hs : d.site = $site) : (sites P L g w).toInline.StepAt d := by
      w0s_state d
      simp only at hs
      subst hs
      refine stepAt_stS (pc := $pc) (s := $s) rfl $c rfl rfl rfl rfl
        (fun k h => by cases h) trivial (by decide) (fun e => rfl) ?_
      dsimp only [sites, facts, Site.pc]
      cert_span using wg0_cert_seg)

stS_site stepAt_ostK0S : .ost 0 => 704 (.ost 1) Shard1.code_store_9
stS_site stepAt_ostK1S : .ost 1 => 705 (.ost 2) Shard1.code_store_10
stS_site stepAt_ostK2S : .ost 2 => 706 (.ost 3) Shard1.code_store_11
stS_site stepAt_ost2_0_0S : .ost2 0 0 => 1331 (.ost2 0 1) Shard2.code_store_15
stS_site stepAt_ost2_0_1S : .ost2 0 1 => 1332 (.ost2 0 2) Shard2.code_store_16
stS_site stepAt_ost2_0_2S : .ost2 0 2 => 1333 (.ost2 0 3) Shard2.code_store_17
stS_site stepAt_ost2_0_3S : .ost2 0 3 => 1334 (.ost2 0 4) Shard2.code_store_18
stS_site stepAt_ost2_0_4S : .ost2 0 4 => 1335 (.ost2 0 5) Shard2.code_store_19
stS_site stepAt_ost2_0_5S : .ost2 0 5 => 1336 (.ost2 0 6) Shard2.code_store_20
stS_site stepAt_ost2_0_6S : .ost2 0 6 => 1337 (.ost2 0 7) Shard2.code_store_21
stS_site stepAt_ost2_0_7S : .ost2 0 7 => 1338 (.ofpx 0) Shard2.code_store_22
stS_site stepAt_ost2_1_0S : .ost2 1 0 => 1491 (.ost2 1 1) Shard2.code_store_23
stS_site stepAt_ost2_1_1S : .ost2 1 1 => 1492 (.ost2 1 2) Shard2.code_store_24
stS_site stepAt_ost2_1_2S : .ost2 1 2 => 1493 (.ost2 1 3) Shard2.code_store_25
stS_site stepAt_ost2_1_3S : .ost2 1 3 => 1494 (.ost2 1 4) Shard2.code_store_26
stS_site stepAt_ost2_1_4S : .ost2 1 4 => 1495 (.ost2 1 5) Shard2.code_store_27
stS_site stepAt_ost2_1_5S : .ost2 1 5 => 1496 (.ost2 1 6) Shard2.code_store_28
stS_site stepAt_ost2_1_6S : .ost2 1 6 => 1497 (.ost2 1 7) Shard2.code_store_29
stS_site stepAt_ost2_1_7S : .ost2 1 7 => 1498 (.ofpx 1) Shard2.code_store_30
stS_site stepAt_ost2_2_0S : .ost2 2 0 => 1649 (.ost2 2 1) Shard3.code_store_31
stS_site stepAt_ost2_2_1S : .ost2 2 1 => 1650 (.ost2 2 2) Shard3.code_store_32
stS_site stepAt_ost2_2_2S : .ost2 2 2 => 1651 (.ost2 2 3) Shard3.code_store_33
stS_site stepAt_ost2_2_3S : .ost2 2 3 => 1652 (.ost2 2 4) Shard3.code_store_34
stS_site stepAt_ost2_2_4S : .ost2 2 4 => 1653 (.ost2 2 5) Shard3.code_store_35
stS_site stepAt_ost2_2_5S : .ost2 2 5 => 1654 (.ost2 2 6) Shard3.code_store_36
stS_site stepAt_ost2_2_6S : .ost2 2 6 => 1655 (.ost2 2 7) Shard3.code_store_37
stS_site stepAt_ost2_2_7S : .ost2 2 7 => 1656 (.ofpx 2) Shard3.code_store_38
stS_site stepAt_ost2_3_0S : .ost2 3 0 => 1806 (.ost2 3 1) Shard3.code_store_39
stS_site stepAt_ost2_3_1S : .ost2 3 1 => 1807 (.ost2 3 2) Shard3.code_store_40
stS_site stepAt_ost2_3_2S : .ost2 3 2 => 1808 (.ost2 3 3) Shard3.code_store_41
stS_site stepAt_ost2_3_3S : .ost2 3 3 => 1809 (.ost2 3 4) Shard3.code_store_42
stS_site stepAt_ost2_3_4S : .ost2 3 4 => 1810 (.ost2 3 5) Shard3.code_store_43
stS_site stepAt_ost2_3_5S : .ost2 3 5 => 1811 (.ost2 3 6) Shard3.code_store_44
stS_site stepAt_ost2_3_6S : .ost2 3 6 => 1812 (.ost2 3 7) Shard3.code_store_45
stS_site stepAt_ost2_3_7S : .ost2 3 7 => 1813 (.ofpx 3) Shard3.code_store_46

theorem stepAt_ost2S (c : Fin 4) (k : Fin 8) (d : D) (hs : d.site = .ost2 c k) :
    (sites P L g w).toInline.StepAt d := by
  fin_cases c <;> fin_cases k
  · exact stepAt_ost2_0_0S d hs
  · exact stepAt_ost2_0_1S d hs
  · exact stepAt_ost2_0_2S d hs
  · exact stepAt_ost2_0_3S d hs
  · exact stepAt_ost2_0_4S d hs
  · exact stepAt_ost2_0_5S d hs
  · exact stepAt_ost2_0_6S d hs
  · exact stepAt_ost2_0_7S d hs
  · exact stepAt_ost2_1_0S d hs
  · exact stepAt_ost2_1_1S d hs
  · exact stepAt_ost2_1_2S d hs
  · exact stepAt_ost2_1_3S d hs
  · exact stepAt_ost2_1_4S d hs
  · exact stepAt_ost2_1_5S d hs
  · exact stepAt_ost2_1_6S d hs
  · exact stepAt_ost2_1_7S d hs
  · exact stepAt_ost2_2_0S d hs
  · exact stepAt_ost2_2_1S d hs
  · exact stepAt_ost2_2_2S d hs
  · exact stepAt_ost2_2_3S d hs
  · exact stepAt_ost2_2_4S d hs
  · exact stepAt_ost2_2_5S d hs
  · exact stepAt_ost2_2_6S d hs
  · exact stepAt_ost2_2_7S d hs
  · exact stepAt_ost2_3_0S d hs
  · exact stepAt_ost2_3_1S d hs
  · exact stepAt_ost2_3_2S d hs
  · exact stepAt_ost2_3_3S d hs
  · exact stepAt_ost2_3_4S d hs
  · exact stepAt_ost2_3_5S d hs
  · exact stepAt_ost2_3_6S d hs
  · exact stepAt_ost2_3_7S d hs

private abbrev outTest (d : D) := scmpi .eq .b d.bi 1 || !d.vt

private abbrev outFacts (P : Params) (L : Launch) (g : Nat) (w : BitVec 64) (d : D) :=
  factsFrom (ctlLive 711) (valueOf P L g w d)

private theorem outTestStep (d : D) :
    Seg kernel Assumptions.all L g 2 708 (factsFrom (ctlLive 707) (valueOf P L g w d))
      710 ((Regs.w0SkipScores, .pred (outTest d)) :: outFacts P L g w d) := by
  intro t ht
  cert_path_frame ht

private theorem outTestPath (d : D) {b : Bool} (hb : outTest d = b) :
    Seg kernel Assumptions.all L g 3 708 (factsFrom (ctlLive 707) (valueOf P L g w d))
      (if b then 1120 else 711) (outFacts P L g w d) := by
  have hmem : (Regs.w0SkipScores, Value.pred b) ∈
      (Regs.w0SkipScores, .pred (outTest d)) :: outFacts P L g w d := by
    rw [← hb]
    exact List.mem_cons_self
  have hbranch : Seg kernel Assumptions.all L g 1 710
      ((Regs.w0SkipScores, .pred (outTest d)) :: outFacts P L g w d)
      (if b then 1120 else 711) ((Regs.w0SkipScores, .pred (outTest d)) :: outFacts P L g w d) :=
    exactBranch b (mla_code% 710) bra_rule noSegments.segFreePc hmem
  exact (outTestStep d).comp (hbranch.weaken_end fun _ h => h.2)

private theorem outTestFinish (d : D) {b : Bool} (hb : outTest d = b) :
    ∃ n, Seg kernel Assumptions.all L g n 708
      (facts P L g w { d with site := .ost 3 })
      (if b then Site.fpx else Site.rsf).pc
      (facts P L g w { d with site := if b then .fpx else .rsf, el := 0 }) := by
  cases b
  · exact ⟨3, outTestPath d hb⟩
  · have hregs : ctlLive 1120 = ctlLive 711 := by decide +kernel
    change ∃ n, Seg kernel Assumptions.all L g n 708
      (factsFrom (ctlLive 707) (valueOf P L g w d)) 1120
      (factsFrom (ctlLive 1120) (valueOf P L g w d))
    rw [hregs]
    exact ⟨3, outTestPath d hb⟩

theorem stepAt_ostK3S (d : D) (hs : d.site = .ost 3) : (sites P L g w).toInline.StepAt d := by
  w0s_state d
  simp only at hs
  subst hs
  let src : D := ⟨.ost 3, el, a0, l0, l1, cnt, bi, vs, pv, sl, ps, vt⟩
  let dst := afterOst src
  refine stepAt_stS (d := src) (pc := 707) (s := dst) rfl Shard1.code_store_12 rfl rfl rfl rfl
    (fun _ h => by cases h) trivial ?_ (fun _ => rfl) ?_
  · rcases site_afterOst src with h | h <;> rw [show dst = _ from h] <;> decide
  · exact outTestFinish src rfl

theorem stepAt_ostS (k : Fin 4) (d : D) (hs : d.site = .ost k) :
    (sites P L g w).toInline.StepAt d := by
  fin_cases k
  · exact stepAt_ostK0S d hs
  · exact stepAt_ostK1S d hs
  · exact stepAt_ostK2S d hs
  · exact stepAt_ostK3S d hs

theorem stepAt_pst7S (d : D) (hs : d.site = .pst 7) (he : d.el = 0) :
    (sites P L g w).toInline.StepAt d := by
  w0s_state d
  simp only at hs he
  subst he hs
  refine stepAt_stS (pc := 473) (s := .bar1) rfl Shard0.code_store_7 rfl rfl rfl rfl
    (fun k h => by cases h) trivial (by decide) (fun e => rfl) ?_
  dsimp only [sites, facts, Site.pc]
  cert_span using wg0_cert_seg

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Control

end

end
