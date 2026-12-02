-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.TmlFa4Fwd.Proof.Ref.Sound
public import Kernels.TmlFa4Fwd.Proof.Iface.Time
public import Lemmas.V5.Progress.Rank
public import Lemmas.V5.Progress.Shfl

public section

/-! # The time table of `TmlFa4Fwd`'s thread machine (`Ref/Time.lean`)

The progress descent ranks a pending thread by the time of its machine state
(`V5.Progress.Timed`, `V5.Progress.rank`). The machine here is the thread control machine
`Thread.ctl p L g` with a ghost count of **every** event class (`SiteMachine.counted` with
`κ := Event → Bool` and `cls := id`): before a thread's `k`-th event its state is the control
state and the function `f ↦ ((X.tr g).take k).countP f` (`stateAt_tm`). So a time may read any
count of the thread's prefix (the Iface counters `polls`, `arrs`, `commits`, `bars`, the warp
collectives, a role ledger's classes) without a register ledger; this is the old tree's "glued,
counted" machine, and the design's fallback for risk 2.

A CTA runs one tile, so its timeline is phase-major (DECISIONS "The time table (rank)", "Lane
1a", "Lane X2"; the old `Progress/{Clock,Time}.lean` and `<Role>/Export/Time.lean`, ported):

* the startup, at the pc of its site (`startTime`, below `scanBase`);
* the entry of every role (the register request) at `scanBase`, the first barrier just after;
* the first scan at `scanBase + 2 c` for its `c`-th warp collective, one less between
  collectives (`passTime`);
* the prime region (`primeBase p`): the request reads, the loader's first block;
* the pipeline, slot `s` and offset `o` at `clk p s o`, slots `span` wide, split into bands
  (MMA `[0, 512)`, softmax score parts `bandS`, correction parts `bandC`, softmax P parts
  `bandP`, the loader `bandL`); the slot of a state is a ghost count clamped to `bmax p`;
* the tail (`tailBase p`), the second scan (`endBase p`), the end (`doneBase p`). -/

namespace PTX.Kernels.TmlFa4Fwd.Proof.Time
open PTX PTX.V5 PTX.V5.Progress PTX.Kernels.TmlFa4Fwd.Proof.Thread

noncomputable section

/-! ## The counted thread machine -/

/-- The ghost counts of a state: the count of every event class before it. -/
abbrev Ghost : Type := (Event → Bool) → Nat

/-- **The timed thread machine**: the thread control machine counting every event class. -/
@[expose, reducible]
def tm (p : Params) (L : Launch) (g : Nat) : SiteMachine .deferred kernel Assumptions.all L g :=
  (ctl p L g).counted (κ := Event → Bool) id

/-- The counts of thread `g`'s first `k` events. -/
@[expose] def cnt (X : Execution) (g k : Nat) : Ghost := fun f => ((X.tr g).take k).countP f

theorem tm_sound {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    (hg : g < L.threads) : (tm p L g).Sound :=
  SiteMachine.counted_sound (ctl_sound hp hg)

/-- **The timed state before event `k`** is the control state with the counts of the prefix. -/
theorem stateAt_tm {p : Params} {L : Launch} {X : Execution} {g k : Nat} :
    Frame.stateAt (tm p L) X g k =
      (Frame.stateAt (ctl p L) X g k).map (Option.map fun σ => (σ, cnt X g k)) := by
  unfold Frame.stateAt
  have h := SiteMachine.counted_after_map (C := ctl p L g) (cls := (id : (Event → Bool) →
    Event → Bool)) ((X.tr g).take k) (some (ctl p L g).init) (fun _ => 0)
  simp only [Option.map_some, Nat.zero_add, id] at h
  exact h

theorem stateAt_tm_some {p : Params} {L : Launch} {X : Execution} {g k : Nat}
    {σ : (ctl p L g).D} (h : Frame.stateAt (ctl p L) X g k = some (some σ)) :
    Frame.stateAt (tm p L) X g k = some (some (σ, cnt X g k)) := by
  rw [stateAt_tm, h]; rfl

theorem stateAt_tm_none {p : Params} {L : Launch} {X : Execution} {g k : Nat}
    (h : Frame.stateAt (ctl p L) X g k = none) : Frame.stateAt (tm p L) X g k = none := by
  rw [stateAt_tm, h]; rfl

theorem cnt_length {X : Execution} {g : Nat} (f : Event → Bool) :
    cnt X g (X.tr g).length f = (X.tr g).countP f := by
  simp [cnt]

/-! ## The phases of the timeline (old `Progress/Clock.lean`) -/

/-- The largest K length of a request of the batch. -/
@[expose] def kMax (p : Params) : Nat := (Finset.range p.batch).sup p.kLength

/-- A bound on the K/V blocks of every tile. -/
@[expose] def bmax (p : Params) : Nat := kMax p / 128 + 1

/-- A bound on the warp collectives a first scan makes. -/
@[expose] def cmax (p : Params) : Nat := 7 * (p.batch + 3) + 6

/-- The width of a pipeline slot. -/
@[expose] def span : Nat := 4096

/-- The first scan's base, above every startup time. -/
@[expose] def scanBase : Nat := 256

/-- The prime region's base, above every first-scan time. -/
@[expose] def primeBase (p : Params) : Nat := scanBase + 2 * cmax p + 4

/-- The pipeline's base, after the prime region. -/
@[expose] def pipeBase (p : Params) : Nat := primeBase p + 1024

/-- Offset `o` of pipeline slot `s`. -/
@[expose] def clk (p : Params) (s o : Nat) : Nat := pipeBase p + span * s + o

/-- A slot read off a ghost count, clamped to the last slot before the tail. -/
@[expose] def slotOf (p : Params) (s : Nat) : Nat := min s (bmax p)

/-- Softmax stage `st`'s score part. -/
abbrev bandS (st : Nat) : Nat := 1024 + 512 * st
/-- The correction's part of stage `st`. -/
abbrev bandC (st : Nat) : Nat := 1280 + 512 * st
/-- Softmax stage `st`'s P part. -/
abbrev bandP (st : Nat) : Nat := 2048 + 256 * st
/-- The loader's band. -/
abbrev bandL : Nat := 3072

/-- The tail, after every slot of every tile. -/
@[expose] def tailBase (p : Params) : Nat := clk p (bmax p + 1) 0

/-- The second scan. -/
@[expose] def endBase (p : Params) : Nat := tailBase p + span

/-- The end, after the second scan. -/
@[expose] def doneBase (p : Params) : Nat := endBase p + 4 * cmax p + 8

/-- The time of the end's site `o` after the second pass, or after the first pass without a
tile, before the pipeline. -/
@[expose] def endT (p : Params) (late : Bool) (o : Nat) : Nat :=
  if late then doneBase p + o else primeBase p + 1000 + o

/-- A scan state with `c` warp collectives before it: at `base + 2 c` when its event is the
`c`-th collective, one earlier otherwise. -/
@[expose] def passTime (base c : Nat) (coll : Bool) : Nat :=
  if coll then base + 2 * c else base + 2 * c - 1

/-! ## Event classes the times read -/

/-- A full-mask ballot. -/
@[expose] def isVote (e : Event) : Bool :=
  match e.kind with | .vote m _ _ => decide (m = 2 ^ 32 - 1) | _ => false

/-- A `cp.async.commit_group`. -/
@[expose] def isCommitGroup (e : Event) : Bool :=
  match e.kind with | .asyncCommit => true | _ => false

/-! ## The output warp (old `Epilogue/Export/Time.lean`) -/

namespace Out

/-- The sites whose event is a warp collective. -/
@[expose] def coll (s : Epilogue.Site) : Bool := s.shfl || s.ballot

/-- The sites of the second pass. -/
@[expose] def late : Epilogue.Site → Bool
  | .word k | .down k | .up k _ | .total k => k.late
  | .vote l | .pre l | .tiles l | .exit l => l
  | _ => false

/-- The sites between the choice of the tile and the second pass. -/
@[expose] def tail : Epilogue.Site → Bool
  | .q0 | .q1 | .ready _ | .store _ _ | .commit _ | .drain _ | .free _ => true
  | _ => false

/-- The tail's offsets. -/
@[expose] def tailOff : Epilogue.Site → Nat
  | .q1 => 1
  | .ready st => 2 + 8 * st.val
  | .store st b => 3 + 8 * st.val + b.val
  | .commit st => 7 + 8 * st.val
  | .drain st => 8 + 8 * st.val
  | .free st => 9 + 8 * st.val
  | _ => 0

/-- The ballot of the pass before a site: at the two reads after it. -/
@[expose] def ballots (s : Epilogue.Site) : Nat :=
  match s with | .pre _ | .tiles _ => 1 | _ => 0

/-- **The time of an output-warp state** with ghost counts `n`. -/
@[expose] def time (p : Params) (d : Epilogue.D) (n : Ghost) : Nat :=
  if d.site = .start then scanBase
  else if tail d.site then tailBase p + tailOff d.site
  else passTime (if late d.site then endBase p else scanBase) (n Execution.isShfl + n isVote)
    (coll d.site)

end Out

/-! ## The MMA warp (old `Mma/Export/Time.lean`) -/

namespace Mm

/-- The sites whose event is a warp collective outside the pipeline. -/
@[expose] def coll : Mma.Site → Bool
  | .bcast | .down _ | .up _ _ | .total _ | .vote _ | .pre _ | .tiles _ => true
  | _ => false

/-- The pass's ballot before a site. -/
@[expose] def ballots : Mma.Site → Nat
  | .pre _ | .tiles _ => 1
  | _ => 0

/-- The round of a pipeline state at place `q`. -/
@[expose] def round (q : Nat) (v : Mma.V) : Nat :=
  if 38 ≤ q ∧ q < 60 then (v.ps - 9) / 6 else (v.ps - 3) / 6

/-- Pipeline place `q` with `r` rounds done. -/
@[expose] def pipeT (p : Params) (q r : Nat) : Nat :=
  clk p (if q < 20 then 0 else r + 1) (2 * q)

/-- The end: the permit's hand-back, barrier 2, the deallocation, the return. -/
@[expose] def endOff : Mma.Site → Option (Bool × Nat)
  | .relinq l => some (l, 0)
  | .bar2 l => some (l, 4)
  | .dealloc l => some (l, 6)
  | .exit l => some (l, 8)
  | _ => none

/-- The scheduler's collectives before a state. -/
@[expose] def scans (d : Mma.D) (n : Ghost) : Nat :=
  n Execution.isShfl - d.v.ps + ballots d.site

/-- The time of a state of the allocation prefix. -/
@[expose] def startT : Mma.Start → Nat
  | .set => scanBase
  | .alloc => scanBase + 1
  | _ => scanBase + 2

/-- **The time of an MMA-warp state** with ghost counts `n`. -/
@[expose] def time (p : Params) (d : Mma.D) (n : Ghost) : Nat :=
  if d.site.pipe then pipeT p d.site.ord (round d.site.ord d.v)
  else match endOff d.site with
    | some (l, o) => endT p l o
    | none =>
      if d.site = .bar1 then scanBase + 3
      else passTime (if d.site.late then endBase p else scanBase) (scans d n) (coll d.site)

end Mm

/-! ## The softmax warps (old `Softmax/Export/Time.lean`) -/

namespace Sm

/-- The stage of a softmax lane. -/
@[expose] def stage (L : Launch) (g : Nat) : Nat := if warp L g < 4 then 0 else 1

/-- The sites whose event is a warp collective of the scheduler. -/
@[expose] def coll : Softmax.Site → Bool
  | .down _ | .up _ _ | .total _ | .vote _ | .pre _ | .tiles _ => true
  | _ => false

/-- The pass's ballot before a site. -/
@[expose] def ballots : Softmax.Site → Nat
  | .pre _ | .tiles _ => 1
  | _ => 0

/-- The second pass's sites and the end after it. -/
@[expose] def late : Softmax.Site → Bool
  | .word k | .down k | .up k _ | .total k => k.late
  | .vote l | .pre l | .tiles l | .wend l | .barEnd l | .exit l => l
  | _ => false

/-- The request's reads and the first credit poll, in the prime region. -/
@[expose] def pre : Softmax.Site → Option Nat
  | .q0 => some 0
  | .q1 => some 1
  | .uk => some 2
  | .wq => some 3
  | _ => none

/-- A round site of stage `st`: its band, whether it is past the round's S-full poll, and its
offset. -/
@[expose] def place (st : Nat) : Softmax.Site → Option (Nat × Bool × Nat)
  | .ws _ => some (bandS st, false, 2)
  | .sld _ c => some (bandS st, true, 4 + 3 * c.val)
  | .sldw c => some (bandS st, true, 5 + 3 * c.val)
  | .wb _ => some (bandS st, true, 16)
  | .bld _ c => some (bandS st, true, 18 + c.val)
  | .fence _ => some (bandS st, true, 34)
  | .bsync _ => some (bandS st, true, 36)
  | .barr _ => some (bandS st, true, 38)
  | .stat _ => some (bandS st, true, 40)
  | .narr _ => some (bandS st, true, 42)
  | .pst _ q => some (bandP st, true, if q.val = 3 then 13 else 2 * q.val)
  | .pwst _ k => some (bandP st, true, 8 + 8 * k.val)
  | .parr _ => some (bandP st, true, 12)
  | .pws _ => some (bandP st, true, 18)
  | .pel _ => some (bandP st, true, 20)
  | .parr2 _ => some (bandP st, true, 22)
  | .pwend _ => if st = 0 then some (bandP 0, true, 24) else some (bandS 1, false, 0)
  | .fin k => if st = 0 then some (bandP 0, true, 26 + 2 * k.val)
      else some (bandS 1, false, 100 + 2 * k.val)
  | .finarr => if st = 0 then some (bandP 0, true, 30) else some (bandS 1, false, 104)
  | _ => none

/-- The sub-step of a P store: the store after its delayed wait. -/
@[expose] def subOff (d : Softmax.Control.D) : Nat :=
  match d.site with | .pst .first 0 | .pst .bias 0 => min d.k.val 1 | _ => 0

/-- The end: the poll for the last credit, barrier 2, the return. -/
@[expose] def endOff : Softmax.Site → Option (Bool × Nat)
  | .wend l => some (l, 2)
  | .barEnd l => some (l, 4)
  | .exit l => some (l, 6)
  | _ => none

/-- **The time of a softmax state** of lane `g` with ghost counts `n`: a round site in its band
of the slot of its round (the S-full polls so far). -/
@[expose] def time (p : Params) (L : Launch) (g : Nat) (d : Softmax.Control.D) (n : Ghost) :
    Nat :=
  match place (stage L g) d.site with
  | some (b, past, o) =>
    clk p (slotOf p (n (Softmax.cls L g (.acquire 80)) - if past then 1 else 0))
      (b + o + subOff d)
  | none =>
    match pre d.site with
    | some o => primeBase p + o
    | none =>
      match endOff d.site with
      | some (l, o) => endT p l o
      | none =>
        if d.site = .setmax then scanBase else if d.site = .bar1 then scanBase + 3
        else passTime (if late d.site then endBase p else scanBase)
          (n Execution.isShfl + ballots d.site) (coll d.site)

end Sm

/-! ## The correction warps (old `Correction/Export/Time.lean`) -/

namespace Cr

/-- The sites whose event is a warp collective of the scheduler. -/
@[expose] def coll : Correction.Site → Bool
  | .down _ | .up _ _ | .total _ | .vote _ | .pre _ | .tiles _ => true
  | _ => false

/-- The pass's ballot before a site. -/
@[expose] def ballots : Correction.Site → Nat
  | .pre _ | .tiles _ => 1
  | _ => 0

/-- The second pass's sites and the end after it. -/
@[expose] def late : Correction.Site → Bool
  | .word k | .down k | .up k _ | .total k => k.late
  | .vote l | .pre l | .tiles l | .wend l | .barEnd l | .exit l => l
  | _ => false

/-- The final stage's sites, with their offset in their band. -/
@[expose] def tailOff : Correction.Site → Option Nat
  | .farr0 => some 100
  | .fbar _ => some 102
  | .fsum _ => some 104
  | .fmax _ => some 106
  | .farr _ => some 108
  | .fw _ k => some (110 + 2 * k.val)
  | .fld _ j => some (114 + 8 * j.val)
  | .fwl _ j => some (116 + 8 * j.val)
  | .fst _ j h => some (118 + 8 * j.val + h.val)
  | .fence _ => some 242
  | .fdone _ k => some (244 + 2 * k.val)
  | .lse h => some (250 + 2 * h.val)
  | _ => none

/-- A rescale-round site's offset in its band. -/
@[expose] def roundOff : Correction.Site → Nat
  | .rscale _ => 2
  | .rvote _ => 4
  | .rld _ c => 6 + 6 * c.val
  | .rldw _ c => 8 + 6 * c.val
  | .rst _ c => 10 + 6 * c.val
  | .rwait _ => 56
  | .rarr _ k => 58 + 2 * k.val
  | .free => 62
  | _ => 0

/-- The stage part of a round or final site, and whether the site is past the part's sync. -/
@[expose] def part : Correction.Site → Option (Fin 2 × Bool)
  | .nb st | .rbar st | .fbar st => some (st, false)
  | .farr0 => some (0, false)
  | .free => some (0, true)
  | .rscale st | .rvote st | .rld st _ | .rldw st _ | .rst st _ | .rwait st | .rarr st _ =>
    some (st, true)
  | .fsum st | .fmax st | .farr st | .fw st _ | .fld st _ | .fwl st _ | .fst st _ _ | .fence st
  | .fdone st _ => some (st, true)
  | .lse _ => some (1, true)
  | _ => none

/-- The end: the poll for the output warp's copies, barrier 2, the return. -/
@[expose] def endOff : Correction.Site → Option (Bool × Nat)
  | .wend l => some (l, 2)
  | .barEnd l => some (l, 4)
  | .exit l => some (l, 6)
  | _ => none

/-- **The time of a correction state** of lane `g` with ghost counts `n`: a rescale round's or
the final stage's site in its stage's band of the slot of its generation (its syncs on the
stage's named barrier, less one past the part's sync). -/
@[expose] def time (p : Params) (L : Launch) (g : Nat) (d : Correction.Control.D) (n : Ghost) :
    Nat :=
  match part d.site with
  | some (st, past) =>
    clk p (slotOf p (n (Correction.cls L g (.nb st)) - if past then 1 else 0))
      (bandC st.val + (tailOff d.site).getD (roundOff d.site))
  | none =>
    match endOff d.site with
    | some (l, o) => endT p l o
    | none =>
      if d.site = .setmax then scanBase else if d.site = .bar1 then scanBase + 3
      else passTime (if late d.site then endBase p else scanBase)
        (n Execution.isShfl + ballots d.site) (coll d.site)

end Cr

/-! ## The loader warps (old `Loader/Export/Time.lean`) -/

namespace Ld

/-- The sites whose event is a warp collective of the scheduler. -/
@[expose] def coll : Loader.Site → Bool
  | .down _ | .up _ _ | .total _ | .vote _ | .pre _ | .tiles _ => true
  | _ => false

/-- The pass's ballot before a site. -/
@[expose] def ballots : Loader.Site → Nat
  | .pre _ | .tiles _ => 1
  | _ => 0

/-- The second pass's sites. -/
@[expose] def late : Loader.Site → Bool
  | .word k | .down k | .up k _ | .total k => k.late
  | .vote l | .pre l | .tiles l => l
  | _ => false

/-- A packet site's offset in its packet, in program order. -/
@[expose] def pkOff : Loader.Site → Nat
  | .pgLd _ it => 3 * it.val
  | .pgSt _ it => 1 + 3 * it.val
  | .rwSt _ it => 2 + 3 * it.val
  | .slot _ _ => 6
  | .ptP _ _ it => 8 + 3 * it.val
  | .ptR _ _ it => 9 + 3 * it.val
  | .ptS _ _ it => 10 + 3 * it.val
  | .lw _ _ h => 14 + 33 * h.val
  | .xl _ _ i => 16 + 4 * i.val + (if 8 ≤ i.val then 1 else 0)
  | .xh _ _ i => 17 + 4 * i.val + (if 8 ≤ i.val then 1 else 0)
  | .cp _ _ i c => 18 + 4 * i.val + (if 8 ≤ i.val then 1 else 0) + c.val
  | .commit _ _ => 84
  | .arrive _ _ => 86
  | _ => 0

/-- A TMA group site's offset in its group. -/
@[expose] def gOff : Loader.Site → Nat
  | .te _ e => 2 + 3 * e.val
  | .ta _ => 3
  | .tc _ c => 6 + 3 * c.val
  | _ => 0

/-- The packet a state is in: its commits so far, less one at the arrival. -/
@[expose] def idx (s : Loader.Site) (n : Ghost) : Nat :=
  n isCommitGroup - match s with | .arrive _ _ => 1 | _ => 0

/-- The slot of packet `k ≥ 2`. -/
@[expose] def slot (p : Params) (k : Nat) : Nat := slotOf p ((k - 2) / 2)

/-- **The time of a loader state** with ghost counts `n`. -/
@[expose] def time (p : Params) (d : Loader.D) (n : Ghost) : Nat :=
  match d.site with
  | .q0 => primeBase p
  | .q1 => primeBase p + 1
  | .uk => primeBase p + 2
  | .pgLd per _ | .pgSt per _ | .rwSt per _ =>
    match per with
    | .prime => primeBase p + 8 + pkOff d.site
    | _ => clk p (slot p (idx d.site n)) (bandL + 128 + pkOff d.site)
  | .slot per v | .ptP per v _ | .ptR per v _ | .ptS per v _ | .lw per v _ | .xl per v _
  | .xh per v _ | .cp per v _ _ | .commit per v | .arrive per v =>
    match per with
    | .prime => primeBase p + 8 + (if v then 256 else 0) + pkOff d.site
    | _ => clk p (slot p (idx d.site n)) (bandL + (if v then 512 else 128) + pkOff d.site)
  | .tw t | .te t _ | .ta t | .tc t _ =>
    if t.val < 4 then primeBase p + 136 + 16 * t.val + gOff d.site
    else if t.val < 6 then
      clk p (slot p (idx d.site n)) (bandL + 384 + 16 * (t.val - 4) + gOff d.site)
    else clk p (slot p (idx d.site n)) (bandL + gOff d.site)
  | .dw j => doneBase p + 2 * j.val
  | .dq => doneBase p + 6
  | .de => doneBase p + 8
  | .da => doneBase p + 10
  | .exit => doneBase p + 12
  | .setmax => scanBase
  | s => passTime (if late s then endBase p else scanBase)
      (n Execution.isShfl - 32 * n isCommitGroup + ballots s) (coll s)

end Ld

/-! ## The time table -/

/-- A startup state is at the pc of its site, except that the third shuffle (pc 35) is at 36, so
that consecutive startup collectives are more than one apart (`WarpSched.mono`). -/
@[expose] def startTime (s : Startup.D) : Nat := if s.site = .sh 2 then 36 else s.site.pc

/-- The time of a role's control state with ghost counts `n`; a stub has the first scan's
base. -/
@[expose] def roleTime (p : Params) (L : Launch) (g : Nat) :
    (i : Role) → (roleCtl p L g i).D → Ghost → Nat
  | .epilogue, d, n => Out.time p d n
  | .mma, .inl s, _ => Mm.startT s
  | .mma, .inr ⟨_, d⟩, n => Mm.time p d n
  | .correction, d, n => Cr.time p L g d n
  | .softmax, d, n => Sm.time p L g d n
  | .loader _, d, n => Ld.time p d n
  | .stub _, _, _ => scanBase

/-- **The time of a state of the timed thread machine.** -/
@[expose] def time (p : Params) (L : Launch) (g : Nat) : (tm p L g).D → Nat
  | (.inl s, _) => startTime s
  | (.inr ⟨i, d⟩, n) => roleTime p L g i d n

/-- **`TmlFa4Fwd`'s time table**: the timed thread machine and the time of its states. -/
@[expose] def timed (p : Params) (L : Launch) : Iface.Timed L := ⟨tm p L, time p L⟩

theorem timed_code {p : Params} {L : Launch} : (timed p L).code = tm p L := rfl

/-- The timed machines are sound. -/
theorem timed_sound {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) :
    ∀ g < L.threads, ((timed p L).code g).Sound :=
  fun _ hg => tm_sound hp hg

/-! ## Thread times through the control machine -/

/-- **The time of a thread whose control machine follows it at its trace's end.** -/
theorem threadTime_of {p : Params} {L : Launch} {X : Execution} {g : Nat} {σ : (ctl p L g).D}
    (h : Frame.stateAt (ctl p L) X g (X.tr g).length = some (some σ)) :
    threadTime (timed p L) X g = time p L g (σ, cnt X g (X.tr g).length) :=
  V5.Progress.threadTime_of (M := timed p L) (stateAt_tm_some h)

/-- **The time of a thread whose control machine stopped after its last event.** -/
theorem threadTime_stop {p : Params} {L : Launch} {X : Execution} {g : Nat}
    {σ : (ctl p L g).D}
    (hd : Frame.stateAt (ctl p L) X g ((X.tr g).length - 1) = some (some σ))
    (hσ : Frame.stateAt (ctl p L) X g (X.tr g).length = none) :
    threadTime (timed p L) X g = time p L g (σ, cnt X g ((X.tr g).length - 1)) + 1 :=
  V5.Progress.threadTime_stop (M := timed p L) (stateAt_tm_some hd) (stateAt_tm_none hσ)

/-! ## The order of the phases -/

theorem passTime_ge (b c : Nat) (coll : Bool) : b - 1 ≤ passTime b c coll := by
  unfold passTime; split_ifs <;> omega

theorem scanBase_le_primeBase (p : Params) : scanBase ≤ primeBase p := by
  unfold primeBase; omega

theorem primeBase_le_clk (p : Params) (s o : Nat) : primeBase p + 1024 ≤ clk p s o := by
  unfold clk pipeBase; omega

theorem scanBase_le_clk (p : Params) (s o : Nat) : scanBase ≤ clk p s o := by
  have := primeBase_le_clk p s o
  have := scanBase_le_primeBase p
  omega

theorem scanBase_le_tailBase (p : Params) : scanBase ≤ tailBase p := scanBase_le_clk _ _ _

theorem scanBase_le_endBase (p : Params) : scanBase ≤ endBase p := by
  have := scanBase_le_tailBase p
  unfold endBase; omega

theorem endT_ge (p : Params) (l : Bool) (o : Nat) : scanBase ≤ endT p l o := by
  have h1 := scanBase_le_endBase p
  have h2 := scanBase_le_primeBase p
  unfold endT doneBase
  split_ifs <;> omega

theorem pass_ge (p : Params) (late : Bool) (c : Nat) (coll : Bool) :
    scanBase - 1 ≤ passTime (if late then endBase p else scanBase) c coll := by
  have h1 := passTime_ge (if late then endBase p else scanBase) c coll
  have h2 := scanBase_le_endBase p
  split_ifs at h1 ⊢ <;> omega

/-- An earlier slot is earlier, at any offsets inside the slot. -/
theorem clk_lt_of_slot {p : Params} {s s' o o' : Nat} (hs : s < s') (ho : o < span) :
    clk p s o < clk p s' o' := by
  have : span * s + span ≤ span * s' := by
    rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hs
  unfold clk; omega

/-- Within a slot an earlier offset is earlier. -/
theorem clk_lt_of_off {p : Params} {s o o' : Nat} (ho : o < o') : clk p s o < clk p s o' := by
  unfold clk; omega

theorem slotOf_le {p : Params} {a b : Nat} (h : a ≤ b) : slotOf p a ≤ slotOf p b := by
  unfold slotOf; omega

theorem slotOf_le_bmax (p : Params) (a : Nat) : slotOf p a ≤ bmax p := by
  unfold slotOf; omega

/-- A clamped slot is before the tail. -/
theorem clk_lt_tail {p : Params} {a o : Nat} (ho : o < span) :
    clk p (slotOf p a) o < tailBase p :=
  clk_lt_of_slot (Nat.lt_succ_of_le (slotOf_le_bmax p a)) ho

/-- Every role state is no earlier than one before the first scan. -/
theorem roleTime_ge {p : Params} {L : Launch} {g : Nat} (i : Role) (d : (roleCtl p L g i).D)
    (n : Ghost) : scanBase - 1 ≤ roleTime p L g i d n := by
  have hs := scanBase_le_primeBase p
  have hc := fun s o => scanBase_le_clk p s o
  have he := fun l o => endT_ge p l o
  have ht := scanBase_le_tailBase p
  have hd : scanBase ≤ doneBase p := by
    have := scanBase_le_endBase p; unfold doneBase; omega
  have he2 := scanBase_le_endBase p
  have hpass : ∀ b c k, scanBase ≤ b → scanBase - 1 ≤ passTime b c k :=
    fun b c k h => (Nat.sub_le_sub_right h 1).trans (passTime_ge b c k)
  cases i with
  | epilogue =>
    simp only [roleTime, Out.time]
    split_ifs <;> first | omega | exact hpass _ _ _ (by omega)
  | mma =>
    rcases d with s | ⟨_, d⟩
    · cases s <;> simp only [roleTime, Mm.startT] <;> omega
    · simp only [roleTime, Mm.time, Mm.pipeT]
      split
      · have := hc (if d.site.ord < 20 then 0 else Mm.round d.site.ord d.v + 1)
          (2 * d.site.ord)
        omega
      · split
        · rename_i l o _; have := he l o; omega
        · split
          · omega
          · exact hpass _ _ _ (by split <;> omega)
  | correction =>
    simp only [roleTime, Cr.time]
    split
    · rename_i st past _; have := hc (slotOf p (n (Correction.cls L g (.nb st)) -
        if past = true then 1 else 0)) (bandC st.val + (Cr.tailOff d.site).getD
          (Cr.roundOff d.site)); omega
    · split
      · rename_i l o _; have := he l o; omega
      · split_ifs <;> first | omega | exact hpass _ _ _ (by omega)
  | softmax =>
    simp only [roleTime, Sm.time]
    split
    · rename_i b past o _; have := hc (slotOf p (n (Softmax.cls L g (.acquire 80)) -
        if past = true then 1 else 0)) (b + o + Sm.subOff d); omega
    · split
      · omega
      · split
        · rename_i l o _; have := he l o; omega
        · split_ifs <;> first | omega | exact hpass _ _ _ (by omega)
  | loader b =>
    simp only [roleTime, Ld.time]
    split <;> (try split) <;> (try split_ifs) <;>
      first
        | omega
        | (have := hc 0 0; exact le_trans (by omega) (hc _ _))
        | exact hpass _ _ _ (by omega)
  | stub r => simp [roleTime]

/-- Every state's time is at least the startup's first pc. -/
theorem startTime_ge (s : Startup.D) : 25 ≤ startTime s := by
  obtain ⟨site, _⟩ := s
  simp only [startTime]
  split_ifs
  · omega
  cases site with
  | sh j => fin_cases j <;> decide
  | elect j => fin_cases j <;> decide
  | init n => fin_cases n <;> decide
  | fence => decide
  | bar => decide
  | enter r => cases r <;> decide

/-- **Every state is at time at least 2** (`MbarLag.two` and `mbar_at_steps`). -/
theorem time_ge_two {p : Params} {L : Launch} {g : Nat} (d : (tm p L g).D) :
    2 ≤ time p L g d := by
  rcases d with ⟨s | ⟨i, d⟩, n⟩
  · have := startTime_ge s; simp only [time]; omega
  · have := roleTime_ge (p := p) (L := L) (g := g) i d n
    simp only [time, scanBase] at this ⊢; omega

/-- **A followed thread is at time at least 2.** -/
theorem threadTime_ge_two {p : Params} {L : Launch} {X : Execution} {g : Nat}
    {σ : (ctl p L g).D} (h : Frame.stateAt (ctl p L) X g (X.tr g).length = some (some σ)) :
    2 ≤ threadTime (timed p L) X g := by
  rw [threadTime_of h]; exact time_ge_two _

/-- **A stopped thread is at time at least 2.** -/
theorem threadTime_ge_two_stop {p : Params} {L : Launch} {X : Execution} {g : Nat}
    {σ : (ctl p L g).D}
    (hd : Frame.stateAt (ctl p L) X g ((X.tr g).length - 1) = some (some σ))
    (hσ : Frame.stateAt (ctl p L) X g (X.tr g).length = none) :
    2 ≤ threadTime (timed p L) X g := by
  rw [threadTime_stop hd hσ]
  have := time_ge_two (p := p) (L := L) (g := g) (σ, cnt X g ((X.tr g).length - 1))
  omega

/-! ## The three shapes of a thread time -/

/-- **A thread time** is its followed end state's time, one more than the state before a last
event that stopped the machine, or 0. -/
theorem threadTime_cases {p : Params} {L : Launch} {X : Execution} {g : Nat} :
    (∃ σ, Frame.stateAt (ctl p L) X g (X.tr g).length = some (some σ) ∧
      threadTime (timed p L) X g = time p L g (σ, cnt X g (X.tr g).length)) ∨
    (∃ σ, Frame.stateAt (ctl p L) X g ((X.tr g).length - 1) = some (some σ) ∧
      Frame.stateAt (ctl p L) X g (X.tr g).length = none ∧
      threadTime (timed p L) X g = time p L g (σ, cnt X g ((X.tr g).length - 1)) + 1) ∨
    threadTime (timed p L) X g = 0 := by
  rcases hσ : Frame.stateAt (ctl p L) X g (X.tr g).length with _ | _ | σ
  · have h1 : Frame.stateAt (timed p L).code X g (X.tr g).length = none := stateAt_tm_none hσ
    rcases hσ' : Frame.stateAt (ctl p L) X g ((X.tr g).length - 1) with _ | _ | σ'
    · have h2 : Frame.stateAt (timed p L).code X g ((X.tr g).length - 1) = none :=
        stateAt_tm_none hσ'
      right; right
      unfold threadTime
      rw [h1, h2]
    · have h2 : Frame.stateAt (timed p L).code X g ((X.tr g).length - 1) = some none := by
        show Frame.stateAt (tm p L) X g _ = _
        rw [stateAt_tm, hσ']; rfl
      right; right
      unfold threadTime
      rw [h1, h2]
    · exact .inr (.inl ⟨σ', rfl, rfl, threadTime_stop hσ' hσ⟩)
  · have h1 : Frame.stateAt (timed p L).code X g (X.tr g).length = some none := by
      show Frame.stateAt (tm p L) X g _ = _
      rw [stateAt_tm, hσ]; rfl
    right; right
    unfold threadTime
    rw [h1]
  · exact .inl ⟨σ, rfl, threadTime_of hσ⟩

/-! ## Lag contracts from state tables -/

/-- What `y` produced on `b` in its first `k` events (`Mb.produced` at a prefix). -/
@[expose] def prodAt (L : Launch) (X : Execution) (y k : Nat) (b : Iface.Mb) : Nat :=
  (if b.copiesPerArrive = 0 then Iface.arrs L X y k b
    else min (Iface.arrs L X y k b) (Iface.issues L X y k b / b.copiesPerArrive)) +
  Iface.commits L X y k b + Iface.arriveOns L X y k b

theorem prodAt_length {L : Launch} {X : Execution} {y : Nat} {b : Iface.Mb} :
    prodAt L X y (X.tr y).length b = b.produced L X y := rfl

theorem take_countP_mono {X : Execution} {y j k : Nat} (f : Event → Bool) (h : j ≤ k) :
    ((X.tr y).take j).countP f ≤ ((X.tr y).take k).countP f := by
  have hp : (X.tr y).take j <+: (X.tr y).take k := by
    rw [show (X.tr y).take j = ((X.tr y).take k).take j by
      rw [List.take_take, Nat.min_eq_left h]]
    exact List.take_prefix _ _
  exact hp.sublist.countP_le

theorem prodAt_mono {L : Launch} {X : Execution} {y j k : Nat} {b : Iface.Mb} (h : j ≤ k) :
    prodAt L X y j b ≤ prodAt L X y k b := by
  have ha := take_countP_mono (X := X) (y := y)
    (V5.arrivesOn (b.loc L (Iface.cta L y))) h
  have hi := take_countP_mono (X := X) (y := y) (V5.Domain.issuesTo (b.loc L (Iface.cta L y))) h
  have hc := take_countP_mono (X := X) (y := y) (V5.Domain.commitsTo (b.loc L (Iface.cta L y))) h
  have ho := take_countP_mono (X := X) (y := y)
    (PTX.MbarRing.arriveOnTo (b.loc L (Iface.cta L y))) h
  simp only [prodAt, Iface.arrs, Iface.issues, Iface.commits, Iface.arriveOns, Iface.pre,
    V5.arrivals] at ha hi hc ho ⊢
  have hd := Nat.div_le_div_right (c := b.copiesPerArrive) hi
  split_ifs <;> omega

/-- **`MbarLag.early` from a state table**: every followed state of a maker of `b` short of
the CTA's total is more than one before the bound of its next production. -/
theorem early_of_table {p : Params} {L : Launch} {X : Execution} {b : Iface.Mb}
    {τ : Nat → Nat → Nat} {total : Nat → Nat} (hmono : ∀ c, Monotone (τ c))
    (h2 : ∀ c, 2 ≤ τ c 0) (Mk : Nat → Prop)
    (htab : ∀ {y k : Nat} {σ : (ctl p L y).D}, y < L.threads → Mk y → k ≤ (X.tr y).length →
      Frame.stateAt (ctl p L) X y k = some (some σ) →
      prodAt L X y k b < total (Iface.cta L y) →
      time p L y (σ, cnt X y k) + 1 < τ (Iface.cta L y) (prodAt L X y k b + 1))
    {y k : Nat} (hy : y < L.threads) (hm : Mk y) (hk : b.produced L X y < k)
    (hkt : k ≤ total (Iface.cta L y)) :
    threadTime (timed p L) X y < τ (Iface.cta L y) k := by
  have hle : ∀ j ≤ (X.tr y).length,
      τ (Iface.cta L y) (prodAt L X y j b + 1) ≤ τ (Iface.cta L y) k ∧
      prodAt L X y j b < total (Iface.cta L y) := fun j hj => by
    have := prodAt_mono (L := L) (X := X) (y := y) (b := b) hj
    rw [prodAt_length] at this
    exact ⟨hmono _ (by omega), by omega⟩
  rcases threadTime_cases (p := p) (L := L) (X := X) (g := y) with
    ⟨σ, hσ, ht⟩ | ⟨σ, hσ, -, ht⟩ | ht
  · rw [ht]
    obtain ⟨h1, h2⟩ := hle _ le_rfl
    exact lt_of_lt_of_le (by have := htab hy hm le_rfl hσ h2; omega) h1
  · rw [ht]
    obtain ⟨h1, h2⟩ := hle _ (Nat.sub_le _ _)
    exact lt_of_lt_of_le (htab hy hm (Nat.sub_le _ _) hσ h2) h1
  · rw [ht]
    exact lt_of_lt_of_le (by have := h2 (Iface.cta L y); omega) (hmono _ (Nat.zero_le k))

/-- A wait event from a dead state is impossible. -/
theorem not_dead_wait {L : Launch} {g : Nat} {t t1 u : TState} {pc : Nat} {m : Loc}
    {par : Nat} {ok acq : Bool} {sc : MbarScope}
    (hd : V5.Core.Machine.Dead (K := kernel) (A := Assumptions.all) (L := L) (g := g) t)
    (hl : Relation.ReflTransGen (Tau kernel Assumptions.all L g) t t1)
    (he : EStep kernel Assumptions.all L g t1 ⟨pc, .wait m par ok acq sc⟩ (some u)) : False := by
  obtain ⟨tm, hout, hf⟩ := he
  obtain ⟨f, hf'⟩ := hd.all hl ⟨tm, hout⟩
  rw [hout] at hf'
  cases hf'
  obtain ⟨he, -⟩ := hf
  cases he

/-- **A pending thread whose next event polls is followed at its trace's end** (no undefined
behaviour, a tracked machine). -/
theorem followed_of_pollsOn {p : Params} {L : Launch} {m : Mem0} {X : Execution} {g : Nat}
    (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (ht : Frame.Tracked (ctl p L) X) (hub : ¬ HasUb X) (hpd : Frame.Pending L X g)
    {ml : Loc} {δ : Nat} (hpoll : PollsOn kernel Assumptions.all L X g ml δ) :
    ∃ σ, Frame.stateAt (ctl p L) X g (X.tr g).length = some (some σ) := by
  rcases hσ : Frame.stateAt (ctl p L) X g (X.tr g).length with _ | _ | σ
  · obtain ⟨t, hrun⟩ := Frame.run_some hX hub hpd
    have hd := Frame.end_dead (C := ctl p L) (fun g hg => ctl_sound hp hg) hpd.1 hrun hσ
    obtain ⟨pcw, par, -, hall⟩ := hpoll
    obtain ⟨t1, u, sc, hl, he⟩ := hall t hrun true
    exact (not_dead_wait hd hl he).elim
  · exact (ht g _ hpd.1 hσ).elim
  · exact ⟨σ, rfl⟩

/-- **The next poll of a pending thread fires from its end state**: the site's instruction
at a concrete state of the end state fires the wait on `m`. -/
theorem pending_fires {p : Params} {L : Launch} {m : Mem0} {X : Execution} {g : Nat}
    (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X) (hub : ¬ HasUb X)
    (hpd : Frame.Pending L X g) {σ : (ctl p L g).D}
    (hσ : Frame.stateAt (ctl p L) X g (X.tr g).length = some (some σ))
    {ml : Loc} {δ : Nat} (hpoll : PollsOn kernel Assumptions.all L X g ml δ) :
    ∃ t ins e o, (ctl p L g).AtD σ t ∧ (ctl p L g).inv σ ∧
      kernel.code[(ctl p L g).pc σ]? = some ins ∧
      Fires ((ctl p L g).pc σ) (eventTmpl Assumptions.all L g t ins.op) e o ∧
      ∃ par ok sc, e = ⟨e.pc, .wait ml par ok true sc⟩ := by
  obtain ⟨t, t1, hrun, hl, hk⟩ :=
    V5.Descent.site_next (C := ctl p L) (fun g hg => ctl_sound hp hg) hX hub hpd hσ
  obtain ⟨pcw, par, -, hall⟩ := hpoll
  obtain ⟨t2, u, sc, hl2, tm, hout2, hf2⟩ := hall t hrun false
  rcases hk with ⟨f, hout⟩ | ⟨hat, hinv, ins, hc, hout⟩
  · have := V5.Core.stop_unique hl hl2 ⟨_, hout⟩ ⟨_, hout2⟩
    subst this
    rw [hout] at hout2
    cases hout2
    obtain ⟨he, -⟩ := hf2
    cases he
  · have := V5.Core.stop_unique hl hl2 ⟨_, hout⟩ ⟨_, hout2⟩
    subst this
    rw [hout] at hout2
    cases hout2
    refine ⟨t1, ins, ⟨pcw, .wait ml par false true sc⟩, some u, hat, hinv, hc, ?_, par, false,
      sc, rfl⟩
    rw [← (ctl p L g).atD_pc hat]
    exact hf2

/-- **`MbarLag.wait` from a state table**: a followed end state of a pending poller whose next
event polls `b` is no earlier than its need's bound. -/
theorem wait_of_table {p : Params} {L : Launch} {m : Mem0} {X : Execution} {b : Iface.Mb}
    {τ : Nat → Nat → Nat} (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (ht : Frame.Tracked (ctl p L) X)
    (htab : ∀ {g : Nat} {σ : (ctl p L g).D}, g < L.threads → b.Poller L g →
      Frame.Pending L X g →
      PollsOn kernel Assumptions.all L X g (b.loc L (Iface.cta L g)) b.pollOffset →
      Frame.stateAt (ctl p L) X g (X.tr g).length = some (some σ) →
      τ (Iface.cta L g) (b.need (Iface.polls L X g (X.tr g).length b)) ≤
        time p L g (σ, cnt X g (X.tr g).length))
    {g : Nat} (hub : ¬ HasUb X) (hg : g < L.threads) (hb : b.Poller L g)
    (hpd : Frame.Pending L X g)
    (hpoll : PollsOn kernel Assumptions.all L X g (b.loc L (Iface.cta L g)) b.pollOffset) :
    τ (Iface.cta L g) (b.need (Iface.polls L X g (X.tr g).length b)) ≤
      threadTime (timed p L) X g := by
  obtain ⟨σ, hσ⟩ := followed_of_pollsOn hp hX ht hub hpd hpoll
  rw [threadTime_of hσ]
  exact htab hg hb hpd hpoll hσ

/-! ## The MMA warp's places and rounds (old `Mma/Export/Time.lean`) -/

namespace Mm

theorem shAt_lin (q r : Nat) : Mma.shAt q r = Mma.shAt q 0 + 6 * r := by
  simp only [Mma.shAt, Mma.pq]
  norm_num
  omega

theorem shAt_table : ∀ q < 100, 20 ≤ q → if 38 ≤ q ∧ q < 60 then
    9 ≤ Mma.shAt q 0 ∧ Mma.shAt q 0 < 15 else 3 ≤ Mma.shAt q 0 ∧ (q < 86 → Mma.shAt q 0 < 9) := by
  decide

/-- **The round of a pipeline state** is its rounds done. -/
theorem round_eq {q r : Nat} {v : Mma.V} (hq : 20 ≤ q) (hq' : q < 86)
    (hp : v.ps = Mma.shAt q r) : round q v = r := by
  have h := shAt_table q (by omega) hq
  rw [shAt_lin] at hp
  unfold round
  split_ifs at h ⊢ <;> omega

theorem pipeT_pre (p : Params) {q r : Nat} (h : q < 20) : pipeT p q r = clk p 0 (2 * q) := by
  simp [pipeT, h]

theorem pipeT_round (p : Params) {q r : Nat} (h : 20 ≤ q) :
    pipeT p q r = clk p (r + 1) (2 * q) := by
  simp [pipeT, show ¬ q < 20 by omega]

/-- Every place of slot `s` is before every offset from 512 on. -/
theorem pipeT_lt (p : Params) {q r s o : Nat} (hq : q ≤ 100)
    (hs : (if q < 20 then 0 else r + 1) ≤ s) (ho : 512 ≤ o) : pipeT p q r < clk p s o := by
  unfold pipeT
  rcases Nat.lt_or_eq_of_le hs with h | h
  · exact clk_lt_of_slot h (by unfold span; omega)
  · rw [h]; exact clk_lt_of_off (by omega)

/-- A state of an earlier slot is before every place of the MMA warp's loop and tail. -/
theorem clk_lt_pipeT (p : Params) {q r s o : Nat} (hq : 20 ≤ q) (hs : s ≤ r) (ho : o < span) :
    clk p s o < pipeT p q r := by
  rw [pipeT_round p hq]
  exact clk_lt_of_slot (by omega) ho

/-- **The ring index of a K/V poll**: its poll is after the start of slot `i / 2`. -/
theorem kv_time (p : Params) {q r : Nat} {v : Mma.V} (hq : q = 2 ∨ q = 20 ∨ q = 29 ∨ q = 64)
    (hp : v.ps = Mma.shAt q r) (hr : q < 20 → r = 0) :
    clk p (Mma.ringAcq q r / 2) 0 ≤ pipeT p q (round q v) := by
  unfold pipeT
  split_ifs with h
  · have := hr h
    subst this
    obtain rfl : q = 2 := by omega
    simp [Mma.ringAcq, Mma.pq, clk]
  · rw [round_eq (by omega) (by omega) hp]
    have hi : Mma.ringAcq q r / 2 ≤ r + 1 := by
      rcases hq with rfl | rfl | rfl | rfl <;> simp [Mma.ringAcq, Mma.pq] <;> omega
    have := Nat.mul_le_mul_left span hi
    unfold clk; omega

end Mm

/-! ## The loader's packets (old `Loader/Export/Time.lean`) -/

namespace Ld

/-- The loader's first block: its packets 0 and 1 and the TMA groups 0 to 3. -/
@[expose] def prime : Loader.Site → Bool
  | .pgLd .prime _ | .pgSt .prime _ | .rwSt .prime _ | .slot .prime _ | .ptP .prime _ _
  | .ptR .prime _ _ | .ptS .prime _ _ | .lw .prime _ _ | .xl .prime _ _ | .xh .prime _ _
  | .cp .prime _ _ _ | .commit .prime _ | .arrive .prime _ => true
  | .tw t | .te t _ | .ta t | .tc t _ => decide (t.val < 4)
  | _ => false

/-- The loader's pipeline sites: the warm and steady packets and the TMA groups 4 to 6. -/
@[expose] def pipe : Loader.Site → Bool
  | .pgLd per _ | .pgSt per _ | .rwSt per _ | .slot per _ | .ptP per _ _ | .ptR per _ _
  | .ptS per _ _ | .lw per _ _ | .xl per _ _ | .xh per _ _ | .cp per _ _ _ | .commit per _
  | .arrive per _ => per != .prime
  | .tw t | .te t _ | .ta t | .tc t _ => decide (4 ≤ t.val)
  | _ => false

/-- The time before which every loader state short of packet `i` is. -/
@[expose] def bound (p : Params) (i : Nat) : Nat :=
  if i < 2 then pipeBase p else clk p (slotOf p ((i - 2) / 2) + 1) 0

theorem pipeBase_le_bound (p : Params) (i : Nat) : pipeBase p ≤ bound p i := by
  unfold bound clk; split_ifs <;> omega

theorem bound_mono (p : Params) {i i' : Nat} (h : i ≤ i') : bound p i ≤ bound p i' := by
  unfold bound
  have hs := slotOf_le (p := p) (show (i - 2) / 2 ≤ (i' - 2) / 2 by omega)
  split_ifs
  · exact le_rfl
  · unfold clk; omega
  · omega
  · have := Nat.mul_le_mul_left span (Nat.succ_le_succ hs)
    unfold clk
    simp only [Nat.succ_eq_add_one] at this
    omega

theorem pkOff_lt (s : Loader.Site) : pkOff s < 128 := by
  cases s <;> simp only [pkOff] <;> (try split_ifs) <;> omega

theorem gOff_lt (s : Loader.Site) : gOff s < 16 := by
  cases s <;> simp only [gOff] <;> omega

/-- The loader's bound for ring index `i` is at most the start of slot `i / 2`. -/
theorem bound_le (p : Params) (i : Nat) : bound p i ≤ clk p (i / 2) 0 := by
  unfold bound
  split_ifs with h
  · unfold clk; omega
  · have : slotOf p ((i - 2) / 2) + 1 ≤ i / 2 := by
      have := slotOf_le_bmax p ((i - 2) / 2)
      unfold slotOf; omega
    unfold clk
    have := Nat.mul_le_mul_left span this
    omega

set_option linter.unusedSimpArgs false in
set_option linter.unusedTactic false in
set_option linter.unnecessarySeqFocus false in
/-- **A state of the loader's first block is more than one before the pipeline.** -/
theorem time_prime {p : Params} {d : Loader.D} {n : Ghost} (h : prime d.site = true) :
    time p d n + 1 < pipeBase p := by
  obtain ⟨site, v, k⟩ := d
  have h1 := pkOff_lt site
  have h2 := gOff_lt site
  unfold pipeBase
  cases site <;> simp only [prime, Bool.false_eq_true, decide_eq_true_eq] at h
  all_goals first
    | (rename_i per _; cases per <;> simp only [prime, Bool.false_eq_true] at h <;>
        simp only [time] <;> (try split_ifs) <;> omega)
    | (rename_i per _ _; cases per <;> simp only [prime, Bool.false_eq_true] at h <;>
        simp only [time] <;> split_ifs <;> omega)
    | (rename_i per _ _ _; cases per <;> simp only [prime, Bool.false_eq_true] at h <;>
        simp only [time] <;> split_ifs <;> omega)
    | (simp only [time]; split_ifs <;> omega)

set_option linter.unusedSimpArgs false in
/-- **A pipeline state of the loader in packet `k ≤ i` is more than one before `bound p i`.** -/
theorem time_pipe {p : Params} {d : Loader.D} {n : Ghost} {i : Nat}
    (h : pipe d.site = true) (hk : 2 ≤ idx d.site n) (hki : idx d.site n ≤ i) :
    time p d n + 1 < bound p i := by
  have hi : ¬ i < 2 := by omega
  have hs : slot p (idx d.site n) < slotOf p ((i - 2) / 2) + 1 :=
    Nat.lt_succ_of_le (slotOf_le (by omega))
  have h1 := pkOff_lt d.site
  have h2 := gOff_lt d.site
  have key : ∀ o, o + 1 < span → clk p (slot p (idx d.site n)) o + 1 <
      clk p (slotOf p ((i - 2) / 2) + 1) 0 := fun o ho => by
    have h := clk_lt_of_slot (p := p) (o' := 0) hs ho
    simp only [clk] at h ⊢
    omega
  simp only [bound, hi, ↓reduceIte]
  obtain ⟨site, v, k⟩ := d
  cases site <;> simp only [pipe, Bool.false_eq_true, decide_eq_true_eq] at h
  all_goals (try (rename_i per _; cases per <;> simp at h))
  all_goals simp only [time, bandL] at h1 h2 key ⊢
  all_goals (try split_ifs) <;>
    first
      | (with_reducible refine key _ ?_; simp only [span]; omega)
      | omega

end Ld

end
end PTX.Kernels.TmlFa4Fwd.Proof.Time
