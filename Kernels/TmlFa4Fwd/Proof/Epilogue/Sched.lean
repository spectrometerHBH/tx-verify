-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.TmlFa4Fwd.Proof.Epilogue.Base

@[expose] public section

/-! # Persistent scheduler state and arithmetic shared across roles

The scan sites, state `D`, and 32-bit scheduler arithmetic shared by the output, MMA, loader,
softmax, and correction warps. Kept separate from `Epilogue.Machine` so edits to the output warp's
register table and transitions do not rebuild the other roles. -/

namespace PTX.Kernels.TmlFa4Fwd.Proof.Epilogue
open PTX PTX.Proof PTX.Flow

noncomputable section

/-- The tiles of 256 rows that a request of `dn - w` rows needs (rounded up). -/
def tilesOf (dn w : BitVec 64) : BitVec 64 :=
  let r := sub32 dn w
  let s := add32 r (shru (shrs r 31) 24)
  add32 (shrs s 8) (sel (scmpi .gt .s r (-1) && scmp .ne .b r (andi s (-256))) (i32 1) (i32 0))

/-- The partial sums of the five `up` steps: lane `l` adds the count of lane `l - 1`, then the
sums `2`, `4`, `8`, `16` lanes below. -/
abbrev ps1 (lane tl u : BitVec 64) : BitVec 64 := add32 (sel (scmpi .eq .b lane 0) (i32 0) u) tl
abbrev psk (lane s u : BitVec 64) (k : Int) : BitVec 64 :=
  add32 s (sel (scmpi .gt .u lane k) u (i32 0))

/-- The inclusive prefix sum of the tile counts that the five `up` shuffles build. -/
abbrev prefixOf (lane tl u1 u2 u4 u8 u16 : BitVec 64) : BitVec 64 :=
  psk lane (psk lane (psk lane (psk lane (ps1 lane tl u1) u2 1) u4 3) u8 7) u16 15

/-- A global address: a 64-bit base plus four times an unsigned (`wide.u32`) or signed
(`wide.s32`) 32-bit index. -/
abbrev addrU (base : Nat) (i : BitVec 64) : Value :=
  .bits 64 (truncBits 64 (truncBits 64 (BitVec.ofNat 64 base) +
    truncBits 64 (BitVec.ofNat 64 ((r32 i).toNat * (i32 4).toNat))))
abbrev addrS (base : Nat) (i : BitVec 64) : Value :=
  .bits 64 (truncBits 64 (truncBits 64 (BitVec.ofNat 64 base) +
    truncBits 64 (truncBits (2 * 32)
      (BitVec.ofInt 64 (toSigned 32 (r32 i) * toSigned 32 (i32 4))))))

/-! ### Sites -/

/-- The four scans of the scheduler: the first round and the loop rounds of each pass. -/
inductive Scan where
  | first | loop | second | loop2
  deriving DecidableEq

/-- The second pass. -/
def Scan.late : Scan → Bool
  | .second | .loop2 => true
  | _ => false

inductive Site where
  | start
  | word (k : Scan)
  | down (k : Scan)
  | up (k : Scan) (j : Fin 5)
  | total (k : Scan)
  | vote (late : Bool)
  | pre (late : Bool)
  | tiles (late : Bool)
  | q0 | q1
  | ready (st : Fin 2)
  | store (st : Fin 2) (b : Fin 4)
  | commit (st : Fin 2)
  | drain (st : Fin 2)
  | free (st : Fin 2)
  /-- The return, after the first pass (no tile) or the second. -/
  | exit (late : Bool)
  deriving DecidableEq

def Scan.word : Scan → Nat
  | .first => 2776 | .loop => 2835 | .second => 2989 | .loop2 => 3043

def Scan.down : Scan → Nat
  | .first => 2777 | .loop => 2837 | .second => 2990 | .loop2 => 3045

def Scan.up : Scan → Nat
  | .first => 2796 | .loop => 2858 | .second => 3009 | .loop2 => 3066

def Scan.total : Scan → Nat
  | .first => 2816 | .loop => 2873 | .second => 3024 | .loop2 => 3081

def Site.pc : Site → Nat
  | .start => 2769
  | .word k => k.word
  | .down k => k.down
  | .up .first j => 2796 + 4 * j.val
  | .up k j => k.up + 3 * j.val
  | .total k => k.total
  | .vote l => if l then 3092 else 2887
  | .pre l => if l then 3097 else 2894
  | .tiles l => if l then 3098 else 2898
  | .q0 => 2953
  | .q1 => 2954
  | .ready st => if st = 0 then 2958 else 2972
  | .store 0 b => [2963, 2965, 2967, 2969].getD b.val 0
  | .store _ b => 2976 + b.val
  | .commit st => if st = 0 then 2970 else 2980
  | .drain st => if st = 0 then 2981 else 2984
  | .free st => if st = 0 then 2983 else 2985
  | .exit _ => 9205

/-! ### States -/

/-- A state: the site, the words the warp's events returned in the current round, and the
scheduler's loop state. -/
structure D where
  site : Site
  /-- The lane's cumulative offset of the round. -/
  w : BitVec 64 := 0
  /-- The next lane's offset (`down`). -/
  dn : BitVec 64 := 0
  /-- The lane's tile count of the round. -/
  tl : BitVec 64 := 0
  /-- The five `up` shuffles. -/
  u1 : BitVec 64 := 0
  u2 : BitVec 64 := 0
  u4 : BitVec 64 := 0
  u8 : BitVec 64 := 0
  u16 : BitVec 64 := 0
  /-- Lane 31's prefix sum: the round's tile count. -/
  tot : BitVec 64 := 0
  /-- The first request of the round's group, before the round's step of 31. -/
  grp : BitVec 64 := 0
  /-- The tiles before the round's group. -/
  acc : BitVec 64 := 0
  /-- The last group's first request, and the tiles through it, when the scan stops. -/
  gx : BitVec 64 := 0
  cur : BitVec 64 := 0
  /-- The ballot, the chosen request's prefix (times the heads) and tile count. -/
  bal : BitVec 64 := 0
  pv : BitVec 64 := 0
  nt : BitVec 64 := 0
  /-- The chosen request's two offsets. -/
  c0 : BitVec 64 := 0
  c1 : BitVec 64 := 0

/-! ### Shared scheduler register helpers -/

/-- The lane index as `%laneid` reads it. -/
abbrev laneW (L : Launch) (g : Nat) : BitVec 64 := truncBits 32 (BitVec.ofNat 64 (laneOf L g))
/-- A 32-bit parameter word as `ld.param` reads it. -/
abbrev paramW (n : Nat) : BitVec 64 := truncBits 32 (BitVec.ofNat 64 n)

/-- The batch size as the scan of pass `late` reads it. -/
def batchOf (p : Params) (late : Bool) : BitVec 64 :=
  if late then paramW p.batch else BitVec.ofNat 64 p.batch

/-- The condition of skipping a lane's tile count: past the batch, or lane 31. -/
def skipFirst (p : Params) (L : Launch) (g : Nat) : Bool :=
  !(scmpi .ne .b (laneW L g) 31 && scmp .lt .s (laneW L g) (BitVec.ofNat 64 p.batch))

/-- The request a loop round's lane reads: the group's first request plus 31 plus the lane. -/
abbrev reqOf (L : Launch) (g : Nat) (grp : BitVec 64) : BitVec 64 :=
  add32 (addi grp 31) (laneW L g)

/-- The condition of skipping a loop round's tile count. -/
def skipLoop (p : Params) (L : Launch) (g : Nat) (late : Bool) (grp : BitVec 64) : Bool :=
  scmpi .eq .b (laneW L g) 31 || scmp .ge .s (reqOf L g grp) (batchOf p late)

/-- The tile count computed from the next lane's offset `x` in scan `k`. -/
def tlOf (p : Params) (L : Launch) (g : Nat) (k : Scan) (d : D) (x : BitVec 64) : BitVec 64 :=
  match k with
  | .first | .second => sel (skipFirst p L g) (i32 0) (tilesOf x d.w)
  | .loop => sel (skipLoop p L g false d.grp) (i32 0) (tilesOf x d.w)
  | .loop2 => sel (skipLoop p L g true d.grp) (i32 0) (tilesOf x d.w)

/-- The lane's prefix sum of the round. -/
abbrev prefixD (L : Launch) (g : Nat) (d : D) : BitVec 64 :=
  prefixOf (laneW L g) d.tl d.u1 d.u2 d.u4 d.u8 d.u16

/-- The heads as `ld.param` reads them. -/
abbrev headsW (p : Params) : BitVec 64 := paramW p.heads

/-- The lane predicates of a round's `up` steps (`> 15`, `> 7`, `> 3`, `> 1`, `= 0`) from
register `r`. -/
def lanePreds (L : Launch) (g r : Nat) : List (Nat × Value) :=
  [(r, .pred (scmpi .gt .u (laneW L g) 15)), (r + 1, .pred (scmpi .gt .u (laneW L g) 7)),
   (r + 2, .pred (scmpi .gt .u (laneW L g) 3)), (r + 3, .pred (scmpi .gt .u (laneW L g) 1)),
   (r + 4, .pred (scmpi .eq .b (laneW L g) 0))]

/-- The partial sums of a round's `up` steps, in registers `r`, `r + k`, `r + 2k`, `r + 3k`, and
the prefix sum in register `q`. -/
def partials (L : Launch) (g : Nat) (d : D) (r k q : Nat) : List (Nat × Value) :=
  let s1 := ps1 (laneW L g) d.tl d.u1
  let s2 := psk (laneW L g) s1 d.u2 1
  let s3 := psk (laneW L g) s2 d.u4 3
  let s4 := psk (laneW L g) s3 d.u8 7
  [(r, .bits 32 s1), (r + k, .bits 32 s2), (r + 2 * k, .bits 32 s3), (r + 3 * k, .bits 32 s4),
   (q, .bits 32 (psk (laneW L g) s4 d.u16 15))]

/-- The registers of a loop round of pass `late` (from register `r` on: the CTA's index plus
one, the lane's request, the tiles before the group, the group's capped end). -/
def loopRegs (p : Params) (L : Launch) (g : Nat) (late : Bool) (d : D) (r a m x : Nat) :
    List (Nat × Value) :=
  [(r, .bits 32 (addi (ctaW L g) 1)), (r + 2, .bits 32 (reqOf L g d.grp)), (a, .bits 32 d.acc),
   (m, .bits 32 (min32 (addi d.grp 31) (batchOf p late))), (x, addrS p.cuQBase (reqOf L g d.grp))]

/-- The chosen request's coordinates: the request's row base `2^30 - rows + 256 tile` and its
head (`r7226`, `r7227`), from the chosen request's tile count `nt` and the tiles before it; and
the operands of the code's two divisions. -/
structure Coords where
  row : BitVec 64
  head : BitVec 64
  n1 : BitVec 64
  d1 : BitVec 64
  n2 : BitVec 64
  d2 : BitVec 64

/-- The chosen request: the ballot's count past the group's first request. -/
abbrev chosen (d : D) : BitVec 64 := add32 (popc d.bal) d.gx

/-- The loop scan of pass `late`. -/
def loopOf (late : Bool) : Scan := if late then .loop2 else .loop

/-- The end of the scan of pass `late`, with the last group's capped first request `gx` and the
tiles `cur` through it: past the batch, the warp returns; else it votes. -/
def scanExit (p : Params) (late : Bool) (d : D) (gx cur : BitVec 64) : D :=
  if scmp .ge .s gx (batchOf p late) then { d with site := .exit late }
  else { d with site := .vote late, gx := gx, cur := cur }

/-- The loop head of pass `late` with group start `grp` and tiles `acc` before it: past the
batch the scan ends (with the CTA index plus one as its tiles, so the back edge is not taken),
else the lane reads its request's offset if the request exists. -/
def loopHead (p : Params) (L : Launch) (g : Nat) (late : Bool) (d : D) (grp acc : BitVec 64) :
    D :=
  if scmp .ge .s (addi grp 31) (batchOf p late) then
    scanExit p late d (min32 (addi grp 31) (batchOf p late)) (addi (ctaW L g) 1)
  else if scmp .gt .s (reqOf L g grp) (batchOf p late) then
    { d with site := .down (loopOf late), grp := grp, acc := acc, w := i32 0 }
  else { d with site := .word (loopOf late), grp := grp, acc := acc }

/-- After lane 31's prefix sum `x` of a round of scan `k`. -/
def afterTotal (p : Params) (L : Launch) (g : Nat) (k : Scan) (d : D) (x : BitVec 64) : D :=
  let d := { d with tot := x }
  match k with
  | .first | .second =>
    if scmp .gt .s (mul32 x (headsW p)) (ctaW L g) then
      scanExit p k.late d (i32 0) (mul32 x (headsW p))
    else loopHead p L g k.late d (i32 0) (mul32 x (headsW p))
  | .loop | .loop2 =>
    if scmp .le .s (mad32 x (headsW p) d.acc) (ctaW L g) then
      loopHead p L g k.late d (min32 (addi d.grp 31) (batchOf p k.late))
        (mad32 x (headsW p) d.acc)
    else scanExit p k.late d (min32 (addi d.grp 31) (batchOf p k.late))
      (mad32 x (headsW p) d.acc)

end
end PTX.Kernels.TmlFa4Fwd.Proof.Epilogue
