-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.TmlFa4Fwd.Proof.Epilogue.Sched

public section

/-! # The output warp as a site machine

Warp 13 runs from its `setmaxnreg` (PTX line 3265) to its `ret`. Its lanes pick the tile of
their CTA by the persistent scheduler's first pass: every lane reads one cumulative query
offset (`word`), the warp turns the offsets into tile counts (`down`) and their prefix sums
(`up`, five shuffles), and lane 31's sum (`total`) decides whether the CTA's tile lies in the
first 32 requests or a later group of 31 (the loop rounds). A ballot (`vote`), the prefix and
the count of the chosen request (`pre`, `tiles`) give the tile's coordinates. The warp then
reads the request's two offsets (`q0`, `q1`), and stores the output tile in two stages: a poll
of the stage's ready barrier (`ready`), four tensor stores (`store`), a bulk-group commit; then
it waits for the stores to read shared memory (`drain`) and frees each stage (`free`). The
scheduler's second pass repeats the search for the next tile, which never exists, and the warp
returns (`exit`).

The machine follows any value an event returns: a load or shuffle of a 32-bit word records the
word (`.bits 32 x`), and a value of another kind stops the machine (`some none`), as no b32
register of the warp ever holds one. The registers live at each site are a function of the
launch, the recorded words and the loop state (`values`); every comparison the code branches on
is the same expression in `succ`. -/

namespace PTX.Kernels.TmlFa4Fwd.Proof.Epilogue
open PTX PTX.Proof PTX.Flow

noncomputable section

/-! ### Register values -/

/-- The registers of the launch: the startup values the warp keeps throughout. -/
@[expose] def valuesStart (p : Params) (L : Launch) (g : Nat) : List (Nat × Value) :=
  [(1062, b32 13), (1072, .bits 32 (ctaW L g)), (1178, b32 (L.sharedBase + 68608)),
   (2390, b32 (L.sharedBase + 208)), (2535, b32 L.sharedBase), (6497, b32 (L.sharedBase + 224)),
   (7228, b32 p.batch), (7290, .ptr 64 false (.param (param 10)) 0),
   (7502, b64 p.cuQBase), (7506, b64 p.cuQBase), (1201, .bits 32 (laneW L g)),
   (268, .pred (skipFirst p L g)), (7138, .bits 32 (headsW p))]

/-- The registers of a scan round, in the registers of `k`. -/
@[expose] def valuesScan (p : Params) (L : Launch) (g : Nat) (d : D) : Scan → List (Nat × Value)
  | .first =>
    [(7863, addrU p.cuQBase (laneW L g)), (7217, .bits 32 d.w), (7220, .bits 32 d.tl)] ++
      partials L g d 2317 3 7221
  | .loop =>
    loopRegs p L g false d 1203 7218 7223 7865 ++
    [(280, .pred (scmpi .eq .b (laneW L g) 31)), (7219, .bits 32 d.w), (7220, .bits 32 d.tl)] ++
      lanePreds L g 286 ++ partials L g d 2338 3 7221
  | .second =>
    [(7873, addrU p.cuQBase (laneW L g)), (7229, .bits 32 d.w), (7232, .bits 32 d.tl),
     (7147, .bits 32 (paramW p.batch))] ++ lanePreds L g 311 ++ partials L g d 2410 3 7233
  | .loop2 =>
    loopRegs p L g true d 1210 7230 7235 7875 ++
    [(319, .pred (scmpi .eq .b (laneW L g) 31)), (7231, .bits 32 d.w), (7232, .bits 32 d.tl),
     (7147, .bits 32 (paramW p.batch))] ++ lanePreds L g 325 ++ partials L g d 2431 3 7233

@[expose] def coords (p : Params) (L : Launch) (g : Nat) (d : D) : Coords :=
  let heads := headsW p
  let k := paramW 800
  let r1207 := sub32 d.cur (mul32 d.tot heads)
  let r2357 := sub32 (ctaW L g) (add32 r1207 d.pv)
  let r2358 := shl d.nt 8
  let r2366 := sel (scmp .gt .s (shrs r2358 3) k) (sel (scmp .gt .s (shrs r2358 4) k)
    (sel (scmp .gt .s (shrs r2358 5) k) (sel (scmp .gt .s (shrs r2358 6) k) (i32 1) (i32 2))
      (i32 4)) (i32 8)) (i32 16)
  let r2367 := min32 r2366 heads
  let r2368 := mul32 r2367 d.nt
  let r2373 := fdiv r2357 r2368
  let r2375 := sub32 r2357 (mul32 r2373 r2368)
  let r2376 := mul32 r2373 r2367
  let r2379 := sel (scmp .gt .s (add32 r2376 r2367) heads) (sub32 heads r2376) r2367
  let r2384 := fdiv r2375 r2379
  ⟨addi (shl (add32 d.nt (not32 r2384)) 8) 1073741824,
   sub32 (add32 r2375 r2376) (mul32 r2384 r2379), r2357, r2368, r2375, r2379⟩

/-- The registers of the choice of a request, in the first pass. -/
@[expose] def valuesSelect (p : Params) (L : Launch) (g : Nat) (d : D) : List (Nat × Value) :=
  let r1207 := sub32 d.cur (mul32 d.tot (headsW p))
  [(293, .pred (scmp .le .s (mad32 (prefixD L g d) (headsW p) r1207) (ctaW L g))),
   (1207, .bits 32 r1207), (7223, .bits 32 d.gx), (7220, .bits 32 d.tl),
   (7221, .bits 32 (prefixD L g d)), (1208, .bits 32 (popc d.bal)),
   (2353, .bits 32 (addi (popc d.bal) (-1))), (7228, .bits 32 (chosen d)), (7225, .bits 32 d.pv),
   (7146, .bits 32 (paramW p.batch)), (7155, .bits 32 (paramW 800))]

/-- The registers of the output writeback. -/
@[expose] def valuesWrite (p : Params) (L : Launch) (g : Nat) (d : D) : List (Nat × Value) :=
  let c := coords p L g d
  let row := sub32 (add32 c.row d.c0) d.c1
  [(307, .pred (scmp .gt .s (laneW L g) (paramW p.batch))), (7147, .bits 32 (paramW p.batch)),
   (7226, .bits 32 c.row), (7227, .bits 32 c.head), (7867, addrS p.cuQBase (chosen d)),
   (2392, .bits 32 d.c0), (2393, .bits 32 d.c1), (2395, .bits 32 row), (7229, .bits 32 (i32 0)),
   (7868, .ptr 64 true (.param (param 10)) 0), (7869, .bits 64 (truncBits 64 (BitVec.ofInt 64 0))),
   (2396, .bits 32 (i32 32)), (2397, .bits 32 (i32 64)), (2398, .bits 32 (i32 96)),
   (2391, .bits 32 (addi (BitVec.ofNat 64 L.sharedBase) 216)), (2399, .bits 32 (addi row 128)),
   (2400, .bits 32 (i32 1))]

/-- The registers of the second pass's ballot. -/
@[expose] def valuesSelect2 (p : Params) (L : Launch) (g : Nat) (d : D) : List (Nat × Value) :=
  [(332, .pred (scmp .le .s (mad32 (prefixD L g d) (headsW p)
      (sub32 d.cur (mul32 d.tot (headsW p)))) (ctaW L g))),
   (7232, .bits 32 d.tl), (7233, .bits 32 (prefixD L g d)), (1214, .bits 32 (popc d.bal)),
   (2447, .bits 32 (addi (popc d.bal) (-1)))]

/-- The registers at state `d`. -/
@[expose] def values (p : Params) (L : Launch) (g : Nat) (d : D) : List (Nat × Value) :=
  match d.site with
  | .word k | .down k | .up k _ | .total k => valuesScan p L g d k
  | .vote false | .pre false | .tiles false => valuesSelect p L g d
  | .vote true | .pre true | .tiles true => valuesSelect2 p L g d
  | .start | .exit _ => []
  | _ => valuesWrite p L g d

/-- The value of register `r` at state `d`; `ent` gives the startup registers the warp never
reads. -/
@[expose]
def valueOf (p : Params) (L : Launch) (g : Nat) (ent : Nat → Value) (d : D) (r : Nat) : Value :=
  ((values p L g d).lookup r).getD (((valuesStart p L g).lookup r).getD (ent r))

abbrev facts (p : Params) (L : Launch) (g : Nat) (ent : Nat → Value) (d : D) :
    List (Nat × Value) :=
  Flow.factsFrom (Flow.live d.site.pc) (valueOf p L g ent d)

/-! ### Transitions -/

/-- Follow a 32-bit word. -/
@[expose] def word32 (v : Value) (f : BitVec 64 → D) : Option (Option D) :=
  match v with
  | .bits 32 x => some (some (f x))
  | _ => some none

/-- After the chosen request's tile count `x`: the coordinates, then the writeback if the
request exists. A division without a rule faults the thread. -/
@[expose] def afterTiles (p : Params) (L : Launch) (g : Nat) (d : D) (x : BitVec 64) : Option D :=
  let d := { d with nt := x }
  if divOk (coords p L g d).n1 (coords p L g d).d1 then
    if divOk (coords p L g d).n2 (coords p L g d).d2 then
      some (if scmp .lt .s (chosen d) (paramW p.batch) then { d with site := .q0 }
        else { d with site := .exit false })
    else none
  else none

/-- The next store of stage `st`, or its commit. -/
@[expose] def storeNext (st : Fin 2) : Fin 4 → Site
  | 0 => .store st 1
  | 1 => .store st 2
  | 2 => .store st 3
  | 3 => .commit st

/-- The successor after event `e`. -/
@[expose] def succ (p : Params) (L : Launch) (g : Nat) (d : D) (e : Event) : Option (Option D) :=
  match d.site with
  | .start =>
    some (some (if scmp .gt .s (laneW L g) (BitVec.ofNat 64 p.batch) then
      { d with site := .down .first, w := i32 0 } else { d with site := .word .first }))
  | .word k =>
    match e.kind with
    | .rd _ bs => match rebuild 3 bs with
      | .ok v => word32 v fun x => { d with site := .down k, w := x }
      | .error _ => none
    | _ => none
  | .down k =>
    match e.kind with
    | .shfl _ _ _ _ v _ => word32 v fun x =>
      { d with site := .up k 0, dn := x, tl := tlOf p L g k d x }
    | _ => none
  | .up k j =>
    match e.kind with
    | .shfl _ _ _ _ v _ => word32 v fun x =>
      match j with
      | 0 => { d with site := .up k 1, u1 := x }
      | 1 => { d with site := .up k 2, u2 := x }
      | 2 => { d with site := .up k 3, u4 := x }
      | 3 => { d with site := .up k 4, u8 := x }
      | 4 => { d with site := .total k, u16 := x }
    | _ => none
  | .total k =>
    match e.kind with
    | .shfl _ _ _ _ v _ => word32 v (afterTotal p L g k d)
    | _ => none
  | .vote late =>
    match e.kind with
    | .vote _ _ b =>
      let d := { d with bal := BitVec.ofNat 64 b.toNat }
      some (some (if scmpi .eq .b d.bal 0 then { d with site := .tiles late, pv := i32 0 }
        else { d with site := .pre late }))
    | _ => none
  | .pre late =>
    match e.kind with
    | .shfl _ _ _ _ v _ => word32 v fun x =>
      if late then { d with site := .tiles true }
      else { d with site := .tiles false, pv := mul32 x (headsW p) }
    | _ => none
  | .tiles late =>
    match e.kind with
    | .shfl _ _ _ _ v _ =>
      match v with
      | .bits 32 x => if late then some (some { d with site := .exit true })
        else (afterTiles p L g d x).map some
      | _ => some none
    | _ => none
  | .q0 =>
    match e.kind with
    | .rd _ bs => match rebuild 3 bs with
      | .ok v => word32 v fun x => { d with site := .q1, c0 := x }
      | .error _ => none
    | _ => none
  | .q1 =>
    match e.kind with
    | .rd _ bs => match rebuild 3 bs with
      | .ok v => word32 v fun x => { d with site := .ready 0, c1 := x }
      | .error _ => none
    | _ => none
  | .ready st =>
    match e.kind with
    | .wait _ _ ok _ _ => some (some (if ok then { d with site := .store st 0 } else d))
    | _ => none
  | .store st b => some (some { d with site := storeNext st b })
  | .commit 0 => some (some { d with site := .ready 1 })
  | .commit 1 => some (some { d with site := .drain 0 })
  | .drain st => some (some { d with site := .free st })
  | .free 0 => some (some { d with site := .drain 1 })
  | .free 1 =>
    some (some (if scmp .gt .s (laneW L g) (paramW p.batch) then
      { d with site := .down .second, w := i32 0 } else { d with site := .word .second }))
  | .exit _ => none

/-- The output warp as a code machine. -/
@[expose, reducible] def code (p : Params) (L : Launch) (g : Nat) (ent : Nat → Value) :
    Flow.Code kernel Assumptions.all L g where
  D := D
  init := ⟨.start, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩
  pc := (·.site.pc)
  facts := facts p L g ent
  inv := fun _ => True
  next := succ p L g


/-- The registers live at the `setmaxnreg` that the warp never reads, with their startup values:
two barrier addresses and three launch words. -/
@[expose] def ent (p : Params) (L : Launch) (r : Nat) : Value :=
  if r = 1069 then b32 (L.sharedBase + 192) else if r = 6495 then b32 (L.sharedBase + 144)
  else if r = 7500 then b64 p.lseBase else if r = 7501 then b64 p.lseStride
  else if r = 7503 then b64 p.usedKBase else .pred false

/-- The output warp's machine. -/
abbrev M (p : Params) (L : Launch) (g : Nat) : Flow.Code kernel Assumptions.all L g :=
  code p L g (ent p L)

theorem live_2769 : Flow.live 2769 = [1062, 1069, 1072, 1178, 2390, 2535, 6495, 6497, 7228,
    7290, 7500, 7501, 7502, 7503, 7506] := by
  rfl

end
end PTX.Kernels.TmlFa4Fwd.Proof.Epilogue
