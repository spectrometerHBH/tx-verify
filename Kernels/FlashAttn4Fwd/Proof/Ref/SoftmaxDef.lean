-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.FlashAttn4Fwd.Proof.Ref.SoftmaxVals
public import Lemmas.V5.Cert.CodeCert
public import Lemmas.V5.Machine

public section

/-! # The softmax warps as a V5 site machine

The concrete-state predicate of a softmax state (`AtD`) and the site machine (`machine`). At
each site a thread holds exactly the registers the code still reads there (the Flow layer's
live registers, with the four load destinations at the implicit wait after a load), at the
values of the Flow layer's register table:

* the prologue's hand-off (`baseTbl`: the warp index, the shared base, the leader rank, the
  sequence length, the cluster index and four barrier addresses; `totTbl`: the item count);
* the loop constants and the schedule registers of an item (`loopTbl`: the trip count, the
  leader's P-ready barriers, the cluster count, the named barrier, the scale, the item register
  and the parities of the statistics and score polls);
* per site, the addresses and values the site and its successors read (`siteTbl`);
* the floating families (`FamRegs`): the packs of the loaded words (`PackRegs`), the loaded
  words at the implicit wait (`WordRegs`), the selected halves after the first tile's maximum
  (`HalfRegs`), the probabilities (`ProbRegs`), the half-precision words a store writes
  (`StRegs`) and the packs they are split from (`CvtRegs`).

Register indices are named after the instructions that read or write them (`srcAt`, `dstAt`,
`mbarAt`, ... of the decoded kernel). -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof.Softmax
open PTX PTX.Proof PTX.V5.Core PTX.V5.Cert

noncomputable section

/-! ## Register names, read off the decoded instructions -/

/-- The instruction at `pc`. -/
abbrev instrAt (pc : Nat) : Instr := kernel.code[pc]?.getD ⟨none, .ret⟩

/-- The register the local instruction at `pc` writes. -/
abbrev dstAt (pc : Nat) : Nat := (instrWrites (instrAt pc)).headD 0

/-- The `k`-th register the local instruction at `pc` reads. -/
abbrev srcAt (pc k : Nat) : Nat := (instrReads (instrAt pc)).getD k 0

/-- The address register of the `mbarrier` instruction at `pc`. -/
abbrev mbarAt (pc : Nat) : Nat :=
  match (instrAt pc).op with
  | .mbarWait _ r _ _ _ _ => r
  | .mbarArrive r _ _ _ _ _ _ _ => r
  | _ => 0

/-- The parity register of the `mbarrier.try_wait` at `pc`. -/
abbrev parAt (pc : Nat) : Nat :=
  match (instrAt pc).op with
  | .mbarWait _ _ _ (.reg r) _ _ => r
  | _ => 0

/-- The arrival-count register of the `mbarrier.arrive` at `pc`. -/
abbrev cntAt (pc : Nat) : Nat :=
  match (instrAt pc).op with
  | .mbarArrive _ _ _ (.reg r) _ _ _ _ => r
  | _ => 0

/-- The barrier register of the `bar.arrive` at `pc`. -/
abbrev barIdAt (pc : Nat) : Nat :=
  match (instrAt pc).op with
  | .barArrive (.reg r) _ _ => r
  | _ => 0

/-- The address register and the `j`-th destination of the `tcgen05.ld` at `pc`. -/
abbrev tcLdAddrAt (pc : Nat) : Nat :=
  match (instrAt pc).op with
  | .tcLd _ ta _ _ => ta
  | _ => 0
abbrev tcLdDstAt (pc j : Nat) : Nat :=
  match (instrAt pc).op with
  | .tcLd ds _ _ _ => ds.getD j 0
  | _ => 0

/-- The address register and the `k`-th source of the `tcgen05.st` at `pc`. -/
abbrev tcStAddrAt (pc : Nat) : Nat :=
  match (instrAt pc).op with
  | .tcSt ta _ _ => ta
  | _ => 0
abbrev tcStSrcAt (pc k : Nat) : Nat :=
  match (instrAt pc).op with
  | .tcSt _ ss _ => match ss.getD k (.imm 0) with | .reg r => r | _ => 0
  | _ => 0

/-- The source of the unpack among the eight instructions from `a` that writes `r` first. -/
abbrev unpackSrcOf (a r : Nat) : Nat :=
  match (List.range 8).find? (fun i => dstAt (a + i) == r) with
  | some i => srcAt (a + i) 0
  | none => 0

/-! ### The prologue's hand-off -/

/-- The item count (loaded before the `setmaxnreg`), the warp index, the shared base, the
leader rank (the `mapa` target), the sequence length and the cluster index. -/
abbrev rTot : Nat := dstAt (Site.pc .setMaxReg - 1)
abbrev rWarp : Nat := srcAt (Site.pc .setMaxReg + 2) 0
abbrev rSmem : Nat := srcAt (Site.pc .setMaxReg + 19) 0
abbrev rLead : Nat := srcAt (Site.pc .setMaxReg + 29) 1
abbrev rSk : Nat := srcAt (Site.pc .setMaxReg + 8) 0
abbrev rCluster : Nat := srcAt (Site.pc .setMaxReg + 25) 0
/-- Barrier addresses the prologue computes at `+240`, `+256`, `+192` and `+272` (live through
the role, not read by it). -/
abbrev rB240 : Nat := dstAt (Ref.Sites.elect_12 - 2)
abbrev rB256 : Nat := dstAt (Ref.Sites.mbarInit_29 + 2)
abbrev rB192 : Nat := dstAt (Ref.Sites.mbarInit_22 + 1)
abbrev rB272 : Nat := dstAt (Ref.Sites.mbarInit_34 + 2)

/-! ### The loop constants and schedule registers -/

/-- `n - 1`, the leader's P-ready barriers (`mapa` pointers), the cluster count, the named
barrier, the scale and its pair, the item register and the parities of the statistics and
score polls. -/
abbrev rTripsM1 : Nat := dstAt (Site.pc .setMaxReg + 21)
abbrev rPLead : Nat := mbarAt (Site.pc (.pArr false))
abbrev rP2Lead : Nat := mbarAt (Site.pc (.p2Arr false))
abbrev rGrid : Nat := dstAt (Site.pc .setMaxReg + 34)
abbrev rNamed : Nat := barIdAt (Site.pc (.gen 0))
abbrev rScale : Nat := srcAt (Site.pc (.gen 0) + 1) 0
abbrev rScalePair : Nat := srcAt (Site.pc (.gen 0) + 6) 1
abbrev rWork : Nat := srcAt (Site.pc (.gen 2) + 1) 0
abbrev rStatsPar : Nat := parAt (Site.pc (.statsW 0))
abbrev rTilePar : Nat := parAt (Site.pc (.sW false))

/-! ### The site registers -/

/-- The first tile's polls: the statistics barrier, the stage's barrier base, the score
barrier. -/
abbrev rStats0Bar : Nat := mbarAt (Site.pc (.statsW 0))
abbrev rStage : Nat := srcAt (Site.pc (.statsW 0) - 1) 0
abbrev rScore0Bar : Nat := mbarAt (Site.pc (.sW false))
/-- The Tensor Memory addresses of load `c` and store `c` of the first tile (`false`) or of a
loop trip (`true`). -/
abbrev rLdAddr (lp : Bool) (c : Fin 4) : Nat := tcLdAddrAt (Site.pc (.ld lp c))
abbrev rStAddr (lp : Bool) (c : Fin 4) : Nat := tcStAddrAt (Site.pc (.pst lp c))
/-- The reference maximum (`%r3597`), the row sum (`%r3598`), the loop trip. -/
abbrev rMax : Nat := dstAt (Site.pc .lSt - 9)
abbrev rSum : Nat := srcAt (Site.pc .lSt) 1
abbrev rTrip : Nat := srcAt (Site.pc .lSt - 10) 0
/-- The first tile's maximum as the exponentials read it. -/
abbrev rMSel : Nat := srcAt (Site.pc (.gen 0) + 1) 1
/-- The arrival counts of the P-ready arrivals. -/
abbrev rPCnt (lp : Bool) : Nat := cntAt (Site.pc (.pArr lp))
abbrev rP2Cnt (lp : Bool) : Nat := cntAt (Site.pc (.p2Arr lp))
/-- The second statistics poll of an item: the test `n ≤ 1`, the barrier, the parity. -/
abbrev rNoLoop : Nat := dstAt (Site.pc (.statsW 1) - 7)
abbrev rStats1Bar : Nat := mbarAt (Site.pc (.statsW 1))
abbrev rStats1Par : Nat := parAt (Site.pc (.statsW 1))
/-- A loop trip's score poll: the barrier, the stage's row base, the thread index, the scale. -/
abbrev rScore1Bar : Nat := mbarAt (Site.pc (.sW true))
abbrev rRow0 : Nat := dstAt (Site.pc (.sW true) - 14)
abbrev rTid : Nat := dstAt (Site.pc (.sW true) - 13)
abbrev rScaleT : Nat := dstAt (Site.pc (.sW true) - 16)
/-- A loop trip's new maximum, rescale factor and exponent maximum, the store of `α`. -/
abbrev rMN : Nat := srcAt (Site.pc .lSt - 9) 0
abbrev rAlpha : Nat := srcAt (Site.pc .alphaSt) 1
abbrev rMExp : Nat := srcAt (Site.pc (.gen 1) + 1) 1
abbrev rAlphaAddr : Nat := srcAt (Site.pc .alphaSt) 0
/-- The loop trip's statistics barrier, the store of `l`, the tail's statistics barrier. -/
abbrev rStats2Bar : Nat := mbarAt (Site.pc (.statsW 2))
abbrev rLAddr : Nat := srcAt (Site.pc .lSt) 0
abbrev rStats3Bar : Nat := mbarAt (Site.pc (.statsW 3))

/-! ### The floating families -/

/-- The pack of the probabilities `2 m, 2 m + 1` in the row sum after the statistics poll ending
a tile (the first tile's, `false`, or a loop trip's). -/
@[expose] def probPackPc : Bool → Nat → Nat
  | false, m => Site.pc (.statsW 1) + 3 + (if m ≤ 4 then m else 2 * m - 4)
  | true, m =>
    Site.pc (.statsW 2) + 6 + (if m = 0 then 0 else if m ≤ 4 then m + 1 else 2 * m - 3)

/-- The probability of column `j`. -/
abbrev rProb (lp : Bool) (j : Nat) : Nat := srcAt (probPackPc lp (j / 2)) (j % 2)
/-- Pack `i` after load `c`: the words `32 c + 30 - 2 i`, `32 c + 31 - 2 i`. -/
abbrev rPack (lp : Bool) (c : Fin 4) (i : Nat) : Nat := dstAt (Site.pc (.ld lp c) + 1 + i)
/-- Destination `j` of load `c`. -/
abbrev rWord (lp : Bool) (c : Fin 4) (j : Nat) : Nat := tcLdDstAt (Site.pc (.ld lp c)) j
/-- The first tile's selected half of column `j` (read by the exponentials' packs). -/
abbrev rHalf (j : Nat) : Nat := srcAt (Site.pc (.gen 0) + 5 + 3 * (j / 2)) (j % 2)
/-- Source `k` of store `c`. -/
abbrev rSt (lp : Bool) (c : Fin 4) (k : Nat) : Nat := tcStSrcAt (Site.pc (.pst lp c)) k
/-- The first of the unpacks feeding store `c` (`c ≥ 1`). -/
@[expose] def unpackStart (lp : Bool) : Fin 4 → Nat
  | 1 => Site.pc (.pst lp 0) + 1
  | 2 => Site.pc (.pst lp 1) + 1
  | _ => Site.pc (.pArr lp) + 1
/-- The pack split into the sources `2 m`, `2 m + 1` of store `c`. -/
abbrev rCvt (lp : Bool) (c : Fin 4) (m : Nat) : Nat :=
  unpackSrcOf (unpackStart lp c) (rSt lp c (2 * m))

/-! ## Register values -/

/-- The probability of column `j` of the first tile (`false`) or a loop trip. -/
@[expose] def probV (L : Launch) : Bool → D → Nat → Value
  | false, d, j => p0V L d j
  | true, d, j => p1V L d j

/-- Pack `i` of load `c`'s words. -/
@[expose] def packV (w : Nat → Value) (c i : Nat) : Value :=
  joinValue (w (32 * c + 30 - 2 * i)) (w (32 * c + 31 - 2 * i))

/-- The half-precision pack of the probabilities `4 q … 4 q + 3`. -/
@[expose] def cvtPackV (L : Launch) (lp : Bool) (d : D) (q : Nat) : Value :=
  joinValue (cvtV (probV L lp d (4 * q + 1)) (probV L lp d (4 * q)))
    (cvtV (probV L lp d (4 * q + 3)) (probV L lp d (4 * q + 2)))

/-- Source `k` of store `c`: a half of the pack of its quad. -/
@[expose] def stV (L : Launch) (lp : Bool) (d : D) (c k : Nat) : Value :=
  if k % 2 = 0 then (splitValue 64 (cvtPackV L lp d (8 * c + k / 2))).1
  else (splitValue 64 (cvtPackV L lp d (8 * c + k / 2))).2

/-! ## The register tables -/

/-- The registers `t` holds: each listed register holds its listed value. -/
@[expose] def RegsHold (t : TState) : List (Nat × Value) → Prop
  | [] => True
  | (r, v) :: l => t.regs r = some v ∧ RegsHold t l

/-- The prologue's hand-off registers the role keeps. -/
@[expose] def baseTbl (L : Launch) (g : Nat) : List (Nat × Value) :=
  [(rWarp, b32 (warpOf L g)), (rSmem, Prologue.sb L 0), (rLead, b32 0),
    (rB240, Prologue.sb L 240), (rSk, b32 (skOf L)), (rB256, Prologue.sb L 256),
    (rB192, Prologue.sb L 192), (rB272, Prologue.sb L 272), (rCluster, b32 (clusterOf L g))]

/-- The item count. -/
@[expose] def totTbl (L : Launch) : List (Nat × Value) := [(rTot, b32 (totOf L))]

/-- The loop constants and the schedule registers of an item. -/
@[expose] def loopTbl (L : Launch) (g : Nat) (d : D) : List (Nat × Value) :=
  let st := stOf L g
  [(rTripsM1, b32 (trips L - 1)), (rPLead, leadPtr L g (144 + 8 * st)),
    (rP2Lead, leadPtr L g (160 + 8 * st)), (rGrid, .bits 32 (Work.GW L)),
    (rNamed, b32 (kOf L g + 3 + 4 * st)), (rScale, scaleV L),
    (rWork, .bits 32 (Work.workW L g d.i)), (rStatsPar, b32 (statsIdx L d % 2)),
    (rTilePar, b32 (tileIdx L d % 2)), (rScalePair, joinValue (scaleV L) (scaleV L))]

/-- The Tensor Memory addresses of the loads `c …` of a tile. -/
@[expose] def ldAddrTbl (L : Launch) (g : Nat) (lp : Bool) (c : Nat) : List (Nat × Value) :=
  (List.finRange 4).filterMap fun k =>
    if c ≤ k.val then some (rLdAddr lp k, b32 (tmem L g (32 * k.val))) else none

/-- The Tensor Memory addresses of the stores `c …` of a tile. -/
@[expose] def stAddrTbl (L : Launch) (g : Nat) (lp : Bool) (c : Nat) : List (Nat × Value) :=
  (List.finRange 4).filterMap fun k =>
    if c ≤ k.val then some (rStAddr lp k, b32 (tmem L g (64 + 16 * k.val))) else none

/-- A loop trip's registers up to its loads: the stage's row base, the thread index, the scale,
the trip, the reference maximum and the row sum. -/
@[expose] def tripLdTbl (L : Launch) (g : Nat) (d : D) : List (Nat × Value) :=
  [(rRow0, b32 (128 * stOf L g)), (rTid, b32 (tidOf L g)), (rScaleT, scaleV L),
    (rTrip, b32 d.t), (rMax, d.m), (rSum, d.l)]

/-- A loop trip's registers after its rescale: the trip, the row sum, the new maximum and the
rescale factor. -/
@[expose] def tripTbl (L : Launch) (d : D) : List (Nat × Value) :=
  [(rTrip, b32 d.t), (rSum, d.l), (rMN, mNV L d), (rAlpha, alphaV L d)]

/-- The registers of a tile's stores and arrivals besides the probabilities: the first tile's
reference maximum, a loop trip's `tripTbl`. -/
@[expose] def pTbl (L : Launch) (lp : Bool) (d : D) : List (Nat × Value) :=
  if lp then tripTbl L d else [(rMax, d.m)]

/-- The registers of a site inside the item loop, besides the loop's. -/
@[expose] def siteTbl (L : Launch) (g : Nat) (d : D) : List (Nat × Value) :=
  let st := stOf L g
  match d.site with
  | .statsW 0 => [(rStats0Bar, Prologue.sb L (240 + 8 * st)), (rStage, Prologue.sb L (8 * st))] ++
      ldAddrTbl L g false 0 ++ stAddrTbl L g false 0
  | .sW false => [(rScore0Bar, Prologue.sb L (128 + 8 * st))] ++ ldAddrTbl L g false 0 ++
      stAddrTbl L g false 0
  | .ld false c | .ldW false c => ldAddrTbl L g false c.val ++ stAddrTbl L g false 0
  | .gen 0 => [(rMax, d.m), (rMSel, mSel d.m)] ++ stAddrTbl L g false 0
  | .statsW 1 => [(rNoLoop, .pred (decide (trips L ≤ 1))),
      (rStats1Bar, Prologue.sb L (240 + 8 * st)), (rStats1Par, b32 ((statsIdx L d + 1) % 2)),
      (rMax, d.m)]
  | .sW true => [(rScore1Bar, Prologue.sb L (128 + 8 * st))] ++ tripLdTbl L g d ++
      ldAddrTbl L g true 0 ++ stAddrTbl L g true 0
  | .ld true c | .ldW true c => tripLdTbl L g d ++ ldAddrTbl L g true c.val ++
      stAddrTbl L g true 0
  | .alphaSt => [(rAlphaAddr, Prologue.sb L (4 * tidOf L g)), (rScaleT, scaleV L)] ++
      tripTbl L d ++ [(rMExp, mExpV L d)] ++ stAddrTbl L g true 0
  | .gen 1 => [(rScaleT, scaleV L)] ++ tripTbl L d ++ [(rMExp, mExpV L d)] ++
      stAddrTbl L g true 0
  | .pst lp c => pTbl L lp d ++ stAddrTbl L g lp c.val
  | .pwait lp 0 => pTbl L lp d ++ stAddrTbl L g lp 3
  | .pArr lp => pTbl L lp d ++ stAddrTbl L g lp 3 ++ [(rPCnt lp, b32 1)]
  | .pwait lp 1 | .warpBar lp | .el lp => pTbl L lp d
  | .p2Arr lp => pTbl L lp d ++ [(rP2Cnt lp, b32 1)]
  | .statsW 2 => [(rStats2Bar, Prologue.sb L (240 + 8 * st))] ++ tripTbl L d
  | .lSt => [(rLAddr, Prologue.sb L (4 * tidOf L g)), (rSum, d.l)]
  | _ => []

/-- The scalar registers of a state: before the items the hand-off and the item count, in the
item loop also the loop's and the site's registers, at the tail the hand-off (and the tail's
statistics barrier and parity at its poll), none at the exit. -/
@[expose] def regTbl (L : Launch) (g : Nat) (d : D) : List (Nat × Value) :=
  match d.site with
  | .setMaxReg | .bar0 => baseTbl L g ++ totTbl L
  | .statsW 3 => baseTbl L g ++
      [(rStats3Bar, Prologue.sb L (240 + 8 * stOf L g)), (rStatsPar, b32 (statsIdx L d % 2))]
  | .barEnd => baseTbl L g
  | .exit => []
  | _ => baseTbl L g ++ totTbl L ++ loopTbl L g d ++ siteTbl L g d

/-! ### The floating families -/

/-- The probabilities of the tile. -/
@[expose] def ProbRegs (L : Launch) (lp : Bool) (d : D) (t : TState) : Prop :=
  ∀ j : Fin 128, t.regs (rProb lp j.val) = some (probV L lp d j.val)

/-- The packs of the loads before load `c`. -/
@[expose] def PackRegs (lp : Bool) (c : Nat) (d : D) (t : TState) : Prop :=
  ∀ c' : Fin 4, c'.val < c → ∀ i : Fin 16,
    t.regs (rPack lp c' i.val) = some (packV d.w c'.val i.val)

/-- The words load `c` returned. -/
@[expose] def WordRegs (lp : Bool) (c : Fin 4) (d : D) (t : TState) : Prop :=
  ∀ j : Fin 32, t.regs (rWord lp c j.val) = some (d.w (32 * c.val + j.val))

/-- The first tile's selected halves. -/
@[expose] def HalfRegs (d : D) (t : TState) : Prop :=
  ∀ j : Fin 128, t.regs (rHalf j.val) = some (d.w j.val)

/-- The sources of store `c`. -/
@[expose] def StRegs (L : Launch) (lp : Bool) (c : Fin 4) (d : D) (t : TState) : Prop :=
  ∀ k : Fin 16, t.regs (rSt lp c k.val) = some (stV L lp d c.val k.val)

/-- The packs the stores after store `c` split. -/
@[expose] def CvtRegs (L : Launch) (lp : Bool) (c : Nat) (d : D) (t : TState) : Prop :=
  ∀ c' : Fin 4, c < c'.val → ∀ m : Fin 8,
    t.regs (rCvt lp c' m.val) = some (cvtPackV L lp d (8 * c'.val + m.val))

/-- The floating registers of a state. -/
@[expose] def FamRegs (L : Launch) (d : D) (t : TState) : Prop :=
  match d.site with
  | .statsW 1 => ProbRegs L false d t
  | .statsW 2 => ProbRegs L true d t
  | .ld lp c => PackRegs lp c.val d t
  | .ldW lp c => PackRegs lp c.val d t ∧ WordRegs lp c d t
  | .alphaSt | .gen 1 => PackRegs true 4 d t
  | .gen 0 => HalfRegs d t
  | .pst lp c => ProbRegs L lp d t ∧ StRegs L lp c d t ∧ CvtRegs L lp c.val d t
  | .pwait lp 0 | .pArr lp => ProbRegs L lp d t ∧ CvtRegs L lp 2 d t
  | .pwait lp 1 | .warpBar lp | .el lp | .p2Arr lp => ProbRegs L lp d t
  | _ => True

/-! ## The concrete states -/

/-- A concrete state of the softmax role at abstract state `d`: at its site and sub-step, with
no pending access, no fault, and the registers of the state. -/
@[expose] def AtD (L : Launch) (g : Nat) (d : D) (t : TState) : Prop :=
  t.pc = d.site.pc ∧ t.sub = d.site.sub ∧ t.acc = [] ∧ t.fault = none ∧
    RegsHold t (regTbl L g d) ∧ FamRegs L d t

theorem atD_pc {L : Launch} {g : Nat} {d : D} {t : TState} (h : AtD L g d t) :
    t.pc = d.site.pc := h.1

theorem atD_sub {L : Launch} {g : Nat} {d : D} {t : TState} (h : AtD L g d t) :
    t.sub = d.site.sub := h.2.1

theorem atD_acc {L : Launch} {g : Nat} {d : D} {t : TState} (h : AtD L g d t) :
    t.acc = [] := h.2.2.1

theorem atD_fault {L : Launch} {g : Nat} {d : D} {t : TState} (h : AtD L g d t) :
    t.fault = none := h.2.2.2.1

theorem atD_regs {L : Launch} {g : Nat} {d : D} {t : TState} (h : AtD L g d t) :
    RegsHold t (regTbl L g d) := h.2.2.2.2.1

theorem atD_fam {L : Launch} {g : Nat} {d : D} {t : TState} (h : AtD L g d t) :
    FamRegs L d t := h.2.2.2.2.2

/-- A listed register holds its value. -/
theorem RegsHold.mem {t : TState} : ∀ {l : List (Nat × Value)} {r : Nat} {v : Value},
    RegsHold t l → (r, v) ∈ l → t.regs r = some v
  | [], _, _, _, h => absurd h List.not_mem_nil
  | (r', v') :: l, r, v, ⟨h1, h2⟩, hm => by
    rcases List.mem_cons.mp hm with h | h
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      exact h1
    · exact RegsHold.mem h2 h

/-- The softmax role of thread `g` as a V5 site machine. -/
@[expose, reducible] def machine (L : Launch) (g : Nat) :
    PTX.V5.SiteMachine .inline kernel asms L g where
  D := D
  init := start
  pc := (·.site.pc)
  sub := (·.site.sub)
  AtD := AtD L g
  atD_pc := atD_pc
  atD_fault := atD_fault
  guardOk := fun d gd => ∀ t, AtD L g d t → guardHolds t gd = .ok true
  guardOk_sound := fun ha hg => hg _ ha
  inv := Inv L g
  next := next L g

/-! ## The events of the sites -/

/-- A location at offset `off` of the thread's CTA's shared memory. -/
abbrev ownLoc (L : Launch) (g off : Nat) : Loc := ⟨.shared, ctaOf L g, sb L + off⟩

/-- A location at offset `off` of the cluster's leader CTA's shared memory. -/
abbrev leadLoc (L : Launch) (g off : Nat) : Loc := ⟨.shared, 2 * (ctaOf L g / 2), sb L + off⟩

/-- The thread's statistics word (`α`, `l`). -/
abbrev statsWord (L : Launch) (g : Nat) : Loc := ownLoc L g (332 + 4 * tidOf L g)

/-- The event a site performs: its kind and object. -/
@[expose] def Ev (L : Launch) (g : Nat) (d : D) (e : Event) : Prop :=
  let st := stOf L g
  match d.site with
  | .setMaxReg => ∃ inst, e.kind = .setMaxReg true 176 inst
  | .bar0 => e.kind = .bar 2 (some 416) .sync
  | .statsW _ => ∃ p ok acq sc, e.kind = .wait (ownLoc L g (240 + 8 * st)) p ok acq sc
  | .sW _ => ∃ p ok acq sc, e.kind = .wait (ownLoc L g (128 + 8 * st)) p ok acq sc
  | .ld _ c => ∃ vals, e.kind = .tc (.ld (tmem L g (32 * c.val)) vals .s32x32b)
  | .ldW _ _ => e.kind = .tc .waitLd
  | .alphaSt | .lSt =>
    ∃ sz acq rel sc el rx bs, e.kind = .wr ⟨statsWord L g, sz, acq, rel, sc, el, rx⟩ bs
  | .gen _ => e.kind = .bar (kOf L g + 3 + 4 * st) (some 64) .arrive
  | .pst _ c => ∃ vals, e.kind = .tc (.st (tmem L g (64 + 16 * c.val)) vals .s32x32b)
  | .pwait _ _ => e.kind = .tc .waitSt
  | .pArr _ => ∃ tx c rel sc, e.kind = .arrive (leadLoc L g (144 + 8 * st)) tx c rel sc
  | .warpBar _ => ∃ m inst, e.kind = .warpBar m inst
  | .el _ => ∃ m inst ld, e.kind = .elect m inst ld
  | .p2Arr _ => ∃ tx c rel sc, e.kind = .arrive (leadLoc L g (160 + 8 * st)) tx c rel sc
  | .barEnd => e.kind = .bar 2 (some 416) .arrive
  | .exit => e.kind = .exit

end
end PTX.Kernels.FlashAttn4Fwd.Proof.Softmax
