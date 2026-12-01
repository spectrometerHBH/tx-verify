-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.FlashAttn4Fwd.Proof.Ref.CorrectionDef
public import Kernels.FlashAttn4Fwd.Proof.Ref.CorrectionV5Ops
import Kernels.FlashAttn4Fwd.Proof.Ref.CorrectionV5
public import Kernels.FlashAttn4Fwd.Proof.Support
import Kernels.FlashAttn4Fwd.Proof.Cert.Shard7
import Lemmas.V5.SiteStep.Mem
import Lemmas.V5.SiteStep.Sync
public import Mathlib.Tactic.FinCases

public section


-- ===== from CorrectionCounts =====
/-! # The run invariant of a correction thread

`Counts` is the one run invariant of the correction role: the exact number of each of its
synchronizing events in the thread's trace before the event of a state, as formulas in the
item `i`, the trip `t` and the site, with `n` the number of trips:

* named-barrier syncs of stage `st` (`bar.sync k + 3 + 4 st, 64`): `(n + 1) i + syncPos`;
* credits of the statistics barrier of stage `st` (`+240 + 8 st`): `(n + 1) i + creditPos`;
* O-free arrivals on the leader's P-ready barrier of stage `st` (`+144 + 8 st`): one at the start
  and `n` per item, `n i + freePos`;
* successful polls of the final-accumulator barrier (`+192 + 8 st`): `i + oPos`, of the
  staging-free barrier (`+272 + 8 st`): `i + fPos` (one more for `st = 1` after the tail
  wait), staged arrivals (`+256 + 8 st`): `i + stagedPos`;
* the start barrier `bar.sync 2, 416` once, the end barrier `bar.arrive 2, 416` once, last;
* Tensor Memory: per stage, the loads of the stage's output columns are eight per rescale (a
  vote of the stage with a nonzero ballot) and eight per item (the final part), the stores
  eight per rescale, and every rescale ends with one `tcgen05.wait::st`;
* the votes of stage `st`, whatever their ballots: one per loop trip, `(n - 1) i + votePos`;
* the data of the final part: the event that loaded a final chunk's values (`finLd`), the read
  of the statistics word whose word the state holds (`finSt`, `finA`), the staging stores
  done so far with their footprints (`wrote`), and the fence before a staged arrival
  (`fenced`); in a trip, the load that produced a rescale chunk's values (`rsLd`) and the read of
  `α` (`rsSt`).

The shape of each site's event (`Ev`: its kind, object and program counter) is all the
invariant's step needs; it is a fact of the site machine's step (`Fires` at the site). -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof.Correction
open PTX PTX.Proof PTX.Flow PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section

/-! ### Counted events -/

/-- Whether `e` is a vote at `pc` whose ballot is not zero. -/
@[expose] def nzVote (pc : Nat) (e : Event) : Bool :=
  match e.kind with
  | .vote _ _ b => decide (e.pc = pc ∧ b ≠ 0)
  | _ => false

/-- The output columns of stage `st` (Tensor Memory addresses of the warp's lanes). -/
abbrev oLo (L : Launch) (g : Nat) (st : Nat) : Nat := tmem L g (256 + 128 * st)
abbrev oHi (L : Launch) (g : Nat) (st : Nat) : Nat := tmem L g (384 + 128 * st)

/-! ### Positions inside an item -/

/-- Syncs of stage `st`'s named barrier in the current item before the site's event. -/
@[expose] def syncPos (L : Launch) (st : Nat) (d : D) : Nat :=
  let n := trips L
  match d.site with
  | .sync 0 .first => 0
  | .credit 0 | .sync 1 .first => if st = 0 then 1 else 0
  | .sync 0 .loop => 1 + d.t
  | .ldA 0 | .vote 0 | .rld 0 _ | .rldW 0 _ | .rst 0 _ | .rwait 0 | .oFree 0 false | .credit 1
  | .sync 1 .loop => if st = 0 then 2 + d.t else 1 + d.t
  | .ldA 1 | .vote 1 | .rld 1 _ | .rldW 1 _ | .rst 1 _ | .rwait 1 | .oFree 1 false
  | .credit 2 => 2 + d.t
  | .credit 3 | .sync 0 .last => n
  | .ldL 0 | .credit 4 | .oWait 0 | .fWait 0 | .fld 0 _ | .fldW 0 _ | .fst 0 _ _ _ | .fence 0
  | .oFree 0 true | .staged 0 | .sync 1 .last => if st = 0 then n + 1 else n
  | .ldL 1 | .credit 5 | .oWait 1 | .fWait 1 | .fld 1 _ | .fldW 1 _ | .fst 1 _ _ _ | .fence 1
  | .oFree 1 true | .staged 1 => n + 1
  | _ => 0

/-- Credits of stage `st`'s statistics barrier in the current item before the site's event. -/
@[expose] def creditPos (L : Launch) (st : Nat) (d : D) : Nat :=
  let n := trips L
  match d.site with
  | .sync 1 .first => if st = 0 then 1 else 0
  | .sync 0 .loop | .ldA 0 | .vote 0 | .rld 0 _ | .rldW 0 _ | .rst 0 _ | .rwait 0 | .oFree 0 false
  | .credit 1 => if st = 0 then 1 + d.t else d.t
  | .sync 1 .loop | .ldA 1 | .vote 1 | .rld 1 _ | .rldW 1 _ | .rst 1 _ | .rwait 1 | .oFree 1 false
  | .credit 2 => if st = 0 then 1 + d.t else d.t + 1
  | .credit 3 => if st = 0 then n else n - 1
  | .sync 0 .last | .ldL 0 | .credit 4 => n
  | .oWait 0 | .fWait 0 | .fld 0 _ | .fldW 0 _ | .fst 0 _ _ _ | .fence 0 | .oFree 0 true | .staged 0
  | .sync 1 .last | .ldL 1 | .credit 5 => if st = 0 then n + 1 else n
  | .oWait 1 | .fWait 1 | .fld 1 _ | .fldW 1 _ | .fst 1 _ _ _ | .fence 1 | .oFree 1 true
  | .staged 1 =>
    n + 1
  | _ => 0

/-- O-free arrivals on the leader's P-ready barrier of stage `st` before the site's event:
the first one, then those of the current item. -/
@[expose] def freePos (L : Launch) (st : Nat) (d : D) : Nat :=
  let n := trips L
  match d.site with
  | .setMaxReg | .bar0 | .free 0 => 0
  | .free 1 => if st = 0 then 1 else 0
  | .sync 0 .loop | .ldA 0 | .vote 0 | .rld 0 _ | .rldW 0 _ | .rst 0 _ | .rwait 0
  | .oFree 0 false =>
    1 + d.t
  | .credit 1 | .sync 1 .loop | .ldA 1 | .vote 1 | .rld 1 _ | .rldW 1 _ | .rst 1 _ | .rwait 1
  | .oFree 1 false => if st = 0 then 2 + d.t else 1 + d.t
  | .credit 2 => 2 + d.t
  | .credit 3 | .sync 0 .last | .ldL 0 | .credit 4 | .oWait 0 | .fWait 0 | .fld 0 _
  | .fldW 0 _
  | .fst 0 _ _ _ | .fence 0 | .oFree 0 true => n
  | .staged 0 | .sync 1 .last | .ldL 1 | .credit 5 | .oWait 1 | .fWait 1 | .fld 1 _
  | .fldW 1 _
  | .fst 1 _ _ _ | .fence 1 | .oFree 1 true => if st = 0 then n + 1 else n
  | .staged 1 => n + 1
  | _ => 1

/-- Successful polls of stage `st`'s final-accumulator barrier in the current item. -/
@[expose] def oPos (st : Nat) (d : D) : Nat :=
  match d.site with
  | .fWait 0 | .fld 0 _ | .fldW 0 _ | .fst 0 _ _ _ | .fence 0 | .oFree 0 true | .staged 0
  | .sync 1 .last
  | .ldL 1 | .credit 5 | .oWait 1 => if st = 0 then 1 else 0
  | .fWait 1 | .fld 1 _ | .fldW 1 _ | .fst 1 _ _ _ | .fence 1 | .oFree 1 true | .staged 1 => 1
  | _ => 0

/-- Successful polls of stage `st`'s staging-free barrier in the current item (stage 1: also
the tail's). -/
@[expose] def fPos (st : Nat) (d : D) : Nat :=
  match d.site with
  | .fld 0 _ | .fldW 0 _ | .fst 0 _ _ _ | .fence 0 | .oFree 0 true | .staged 0 | .sync 1 .last
  | .ldL 1 | .credit 5 | .oWait 1 | .fWait 1 => if st = 0 then 1 else 0
  | .fld 1 _ | .fldW 1 _ | .fst 1 _ _ _ | .fence 1 | .oFree 1 true | .staged 1 => 1
  | .barEnd | .exit => if st = 0 then 0 else 1
  | _ => 0

/-- Staged arrivals of stage `st` in the current item. -/
@[expose] def stagedPos (st : Nat) (d : D) : Nat :=
  match d.site with
  | .sync 1 .last | .ldL 1 | .credit 5 | .oWait 1 | .fWait 1 | .fld 1 _ | .fldW 1 _ | .fst 1 _ _ _
  | .fence 1 | .oFree 1 true | .staged 1 => if st = 0 then 1 else 0
  | _ => 0

/-- The start barrier is passed after `bar0`, the end barrier at the exit. -/
@[expose] def bar2Sync (d : D) : Nat :=
  match d.site with
  | .setMaxReg | .bar0 => 0
  | _ => 1

@[expose] def bar2Arrive (d : D) : Nat :=
  match d.site with
  | .exit => 1
  | _ => 0

/-- Loads of stage `st`'s rescale still to come in the current rescale. -/
@[expose] def ldLack (st : Nat) (d : D) : Nat :=
  match d.site with
  | .rld s j => if s.val = st then 8 - j.val else 0
  | .rldW s j | .rst s j => if s.val = st then 7 - j.val else 0
  | _ => 0

/-- Stores of stage `st`'s rescale still to come in the current rescale. -/
@[expose] def stLack (st : Nat) (d : D) : Nat :=
  match d.site with
  | .rld s j | .rldW s j | .rst s j => if s.val = st then 8 - j.val else 0
  | _ => 0

/-- The wait of the current rescale, still to come. -/
@[expose] def waitLack (d : D) : Nat :=
  match d.site with
  | .rld _ _ | .rldW _ _ | .rst _ _ | .rwait _ => 1
  | _ => 0

/-- Loads of stage `st`'s final part in the current item. -/
@[expose] def finPos (st : Nat) (d : D) : Nat :=
  match d.site with
  | .fld s j => if s.val = st then j.val else if s.val < st then 0 else 8
  | .fldW s j | .fst s j _ _ => if s.val = st then j.val + 1 else if s.val < st then 0 else 8
  | .fence 0 | .oFree 0 true | .staged 0 | .sync 1 .last | .ldL 1 | .credit 5 | .oWait 1
  | .fWait 1 => if st = 0 then 8 else 0
  | .fence 1 | .oFree 1 true | .staged 1 => 8
  | _ => 0

/-- The warp-collective `tcgen05` events of the current rescale still to come: per chunk a load,
its wait and a store, then the wait for the stores. -/
@[expose] def tcLack (d : D) : Nat :=
  match d.site with
  | .rld _ j => 25 - 3 * j.val
  | .rldW _ j => 24 - 3 * j.val
  | .rst _ j => 23 - 3 * j.val
  | .rwait _ => 1
  | _ => 0

/-- The warp-collective `tcgen05` events of the current item's final part before the site's
event: per stage and chunk a load and its wait. -/
@[expose] def finTc (d : D) : Nat :=
  match d.site with
  | .fld s j => 16 * s.val + 2 * j.val
  | .fldW s j => 16 * s.val + 2 * j.val + 1
  | .fst s j _ _ => 16 * s.val + 2 * j.val + 2
  | .fence 0 | .oFree 0 true | .staged 0 | .sync 1 .last | .ldL 1 | .credit 5 | .oWait 1
  | .fWait 1 => 16
  | .fence 1 | .oFree 1 true | .staged 1 => 32
  | _ => 0

/-- The vote of stage `st`. -/
abbrev votePc (st : Nat) : Nat := if st = 0 then Ref.Sites.vote_0 else Ref.Sites.vote_1

/-- Whether `e` is a ballot (`vote.sync.ballot.b32`). -/
@[expose] def isVote : Event → Bool
  | ⟨_, .vote ..⟩ => true
  | _ => false

/-- Whether `e` is a vote at `pc` (whatever its ballot). -/
@[expose] def isVoteAt (pc : Nat) (e : Event) : Bool :=
  match e.kind with
  | .vote _ _ _ => e.pc == pc
  | _ => false

/-- Votes of stage `st` in the current item before the site's event: one per loop trip. -/
@[expose] def votePos (L : Launch) (st : Nat) (d : D) : Nat :=
  match d.site with
  | .sync 0 .loop | .ldA 0 | .vote 0 => d.t
  | .rld 0 _ | .rldW 0 _ | .rst 0 _ | .rwait 0 | .oFree 0 false | .credit 1 | .sync 1 .loop
  | .ldA 1 | .vote 1 => if st = 0 then d.t + 1 else d.t
  | .rld 1 _ | .rldW 1 _ | .rst 1 _ | .rwait 1 | .oFree 1 false | .credit 2 => d.t + 1
  | .credit 3 | .sync 0 .last | .ldL 0 | .credit 4 | .oWait 0 | .fWait 0 | .fld 0 _ | .fldW 0 _
  | .fst 0 _ _ _ | .fence 0 | .oFree 0 true | .staged 0 | .sync 1 .last | .ldL 1 | .credit 5
  | .oWait 1 | .fWait 1 | .fld 1 _ | .fldW 1 _ | .fst 1 _ _ _ | .fence 1 | .oFree 1 true
  | .staged 1 => trips L - 1
  | _ => 0


/-! ### The data of the final part -/

/-- A final chunk's site after its load: the implicit wait or a store of the chunk. -/
@[expose] def finChunk (d : D) (st : Fin 2) (j : Fin 8) : Prop :=
  d.site = .fldW st j ∨ ∃ h el, d.site = .fst st j h el

/-- A site of stage `st`'s final part after the credit of its load of `l`: `1 / l'` is known. -/
@[expose] def finRecip (d : D) (st : Fin 2) : Prop :=
  d.site = .oWait st ∨ d.site = .fWait st ∨ (∃ j, d.site = .fld st j) ∨ ∃ j, finChunk d st j

/-- A site of stage `st`'s final part after its load of `l`. -/
@[expose] def finStat (d : D) (st : Fin 2) : Prop :=
  (st.val = 0 ∧ d.site = .credit 4) ∨ (st.val = 1 ∧ d.site = .credit 5) ∨ finRecip d st

/-- Element `el` of store `h` of final chunk `j` of stage `st` precedes the site in the item. -/
@[expose] def wDone (d : D) (st : Fin 2) (j : Fin 8) (h : Fin 2) (el : Fin 4) : Prop :=
  match d.site with
  | .fld s j' | .fldW s j' => s = st ∧ j.val < j'.val
  | .fst s j' h' el' =>
    s = st ∧ (j.val < j'.val ∨ (j = j' ∧ (h.val < h'.val ∨ (h = h' ∧ el.val < el'.val))))
  | .fence s | .oFree s true | .staged s => s = st
  | _ => False

/-- A rescale chunk's site after its load: the implicit wait or the store of the chunk. -/
@[expose] def rsChunk (d : D) (st : Fin 2) (j : Fin 8) : Prop :=
  d.site = .rldW st j ∨ d.site = .rst st j

/-- A site of stage `st`'s trip after its load of `α`: the vote and the rescale's chunks. -/
@[expose] def rsSite (d : D) (st : Fin 2) : Prop :=
  d.site = .vote st ∨ (∃ j, d.site = .rld st j) ∨ (∃ j, rsChunk d st j) ∨ d.site = .rwait st ∨
    d.site = .oFree st false

/-- A site of stage `st`'s trip after its vote. -/
@[expose] def rsAfterVote (d : D) (st : Fin 2) : Prop :=
  (∃ j, d.site = .rld st j) ∨ (∃ j, d.site = .rldW st j) ∨ (∃ j, d.site = .rst st j) ∨
    d.site = .rwait st ∨ d.site = .oFree st false

/-- The store of rescale chunk `j` of stage `st` precedes the site in the rescale. -/
@[expose] def rsStored (d : D) (st : Fin 2) (j : Fin 8) : Prop :=
  match d.site with
  | .rld s j' | .rldW s j' | .rst s j' => s = st ∧ j.val < j'.val
  | .rwait s => s = st
  | _ => False

/-- The prefix `es` has the store of rescale chunk `j` of stage `st` in the credit `q`. -/
@[expose]
def RsStoredIn (L : Launch) (g : Nat) (es : List Event) (st : Fin 2) (j : Fin 8) (q : Nat) :
    Prop :=
  ∃ r < es.length, ∃ pc vals,
    es[r]? = some ⟨pc, .tc (.st (tmem L g (256 + 128 * st.val + 16 * j.val)) vals .s32x32b)⟩ ∧
    arrivals (leadLoc L g (144 + 8 * st.val)) (es.take r) = q

/-- The predicate of the vote at a vote site (a fact of the site's instruction and registers,
beyond `Ev`): the comparison `α < 1` on the word read (`ltOne`). -/
@[expose] def VoteAt (d : D) (e : Event) : Prop :=
  ∀ st, d.site = .vote st → ∀ m a b, e.kind = .vote m a b → a = ltOne d.aw

/-- The staging address of element `el` of store `h` of final chunk `j` of stage `st`. -/
@[expose]
def fstLoc (L : Launch) (g : Nat) (st : Fin 2) (j : Fin 8) (h : Fin 2) (el : Fin 4) : Loc :=
  ⟨.shared, ctaOf L g,
    stage L g st.val (2 * (j.val % 4) + h.val) + 16384 * (j.val / 4) + 4 * el.val⟩

/-- The footprint of the write at a staging store site (a fact of the site's instruction and
registers, beyond `Ev`). -/
@[expose] def WrAt (L : Launch) (g : Nat) (d : D) (e : Event) : Prop :=
  ∀ st j h el, d.site = .fst st j h el → ∀ ac bs, e.kind = .wr ac bs →
    ac.loc = fstLoc L g st j h el ∧ ac.size = 4

/-! ### The invariant -/

/-- The run invariant of a correction thread with trace prefix `es` before the event of
state `d`. -/
structure Counts (L : Launch) (g : Nat) (d : D) (es : List Event) : Prop where
  sync : ∀ st < 2,
    barEvents (kOf L g + 3 + 4 * st) 64 .sync es = (trips L + 1) * d.i + syncPos L st d
  credit : ∀ st < 2,
    arrivals (ownLoc L g (240 + 8 * st)) es = (trips L + 1) * d.i + creditPos L st d
  free : ∀ st < 2,
    arrivals (leadLoc L g (144 + 8 * st)) es = trips L * d.i + freePos L st d
  oFull : ∀ st < 2, okPolls (ownLoc L g (192 + 8 * st)) es = d.i + oPos st d
  oFree : ∀ st < 2, okPolls (ownLoc L g (272 + 8 * st)) es = d.i + fPos st d
  staged : ∀ st < 2, arrivals (ownLoc L g (256 + 8 * st)) es = d.i + stagedPos st d
  bar2 : barEvents 2 416 .sync es = bar2Sync d ∧ barEvents 2 416 .arrive es = bar2Arrive d
  tcLd : ∀ st < 2, tcLdsIn (oLo L g st) (oHi L g st) es + ldLack st d =
    8 * es.countP (nzVote (votePc st)) + 8 * d.i + finPos st d
  tcSt : ∀ st < 2, tcStsIn (oLo L g st) (oHi L g st) es + stLack st d =
    8 * es.countP (nzVote (votePc st))
  waitSt : tcWaitSts es + waitLack d =
    es.countP (nzVote (votePc 0)) + es.countP (nzVote (votePc 1))
  /-- The votes of stage `st`, whatever their ballots: one per loop trip. -/
  votes : ∀ st < 2, es.countP (isVoteAt (votePc st)) = (trips L - 1) * d.i + votePos L st d
  /-- At a final chunk's wait or stores, its values are those of the chunk's load, made at the
  item's final credit of the stage. -/
  finLd : ∀ st j, finChunk d st j → ∃ r < es.length, ∃ pc,
    es[r]? = some ⟨pc, .tc (.ld (tmem L g (256 + 128 * st.val + 16 * j.val)) d.o .s32x32b)⟩ ∧
    arrivals (leadLoc L g (144 + 8 * st.val)) (es.take r) = trips L * d.i + trips L
  /-- At a final chunk's stores, the chunk's products and conversions did not fault. -/
  finOk : ∀ st j h el, d.site = .fst st j h el → finOk d.o (fcPair d) = true
  /-- In stage `st`'s final part, the word last read is the row's statistics word, read after
  the item's last sync of the stage. -/
  finSt : ∀ st, finStat d st → ∃ r < es.length, ∃ pc ac bs, es[r]? = some ⟨pc, .rd ac bs⟩ ∧
    ac.loc = ownLoc L g (332 + 512 * st.val + 4 * rowOf L g) ∧ rebuild 3 bs = .ok d.aw ∧
    barEvents (kOf L g + 3 + 4 * st.val) 64 .sync (es.take r) = (trips L + 1) * d.i + trips L + 1
  /-- After the credit of the load of `l`, its reciprocal did not fault, and the reading is the
  reciprocal's. -/
  finA : ∀ st, finRecip d st → ∃ r, recipE d.aw = .ok r ∧ d.a = rd32 r
  /-- The staging stores of the item done before the site, with their footprints. -/
  wrote : ∀ st j h el, wDone d st j h el → ∃ r < es.length, ∃ pc ac bs,
    es[r]? = some ⟨pc, .wr ac bs⟩ ∧ ac.loc = fstLoc L g st j h el ∧ ac.size = 4 ∧
    arrivals (ownLoc L g (256 + 8 * st.val)) (es.take r) = d.i
  /-- At a rescale chunk's wait or store, its values are those of the chunk's load, made at the
  trip's credit of the stage. -/
  rsLd : ∀ st j, rsChunk d st j → ∃ r < es.length, ∃ pc,
    es[r]? = some ⟨pc, .tc (.ld (tmem L g (256 + 128 * st.val + 16 * j.val)) d.o .s32x32b)⟩ ∧
    arrivals (leadLoc L g (144 + 8 * st.val)) (es.take r) = trips L * d.i + (1 + d.t)
  /-- In stage `st`'s trip after its load of `α`, the word is the row's statistics word, read
  after the trip's sync of the stage. -/
  rsSt : ∀ st, rsSite d st → ∃ r < es.length, ∃ pc ac bs, es[r]? = some ⟨pc, .rd ac bs⟩ ∧
    ac.loc = ownLoc L g (332 + 512 * st.val + 4 * rowOf L g) ∧ rebuild 3 bs = .ok d.aw ∧
    barEvents (kOf L g + 3 + 4 * st.val) 64 .sync (es.take r) = (trips L + 1) * d.i + (2 + d.t)
  /-- The rescale's stores done before the site, in the trip's credit. -/
  rsWrote : ∀ st j, rsStored d st j → RsStoredIn L g es st j (trips L * d.i + (1 + d.t))
  /-- After the vote of a trip: its event with the predicate `α < 1` (`ltOne`), the comparison
  not faulting, and, at the O-free arrival, the stores of every chunk when the ballot was not
  zero. -/
  rsVote : ∀ st, rsAfterVote d st → (∃ b, ltOneE d.aw = .ok b) ∧ ∃ v < es.length, ∃ m a b,
    es[v]? = some ⟨(Site.vote st).pc, .vote m a b⟩ ∧ a = ltOne d.aw ∧
    arrivals (leadLoc L g (144 + 8 * st.val)) (es.take v) = trips L * d.i + (1 + d.t) ∧
    (d.site = .oFree st false → b ≠ 0 → ∀ j, RsStoredIn L g es st j (trips L * d.i + (1 + d.t)))
  /-- The proxy fence and the O-free arrival right before a staged arrival. -/
  fenced : ∀ st : Fin 2,
    (d.site = .oFree st true →
      ∃ pc, es[es.length - 1]? = some ⟨pc, .fenceProxy (.async (some (.shared .cta))) none⟩) ∧
    (d.site = .staged st → ∃ pc pc' rel sc,
      es[es.length - 2]? = some ⟨pc, .fenceProxy (.async (some (.shared .cta))) none⟩ ∧
      es[es.length - 1]? = some ⟨pc', .arrive (leadLoc L g (144 + 8 * st.val)) 0 1 rel sc⟩)
  /-- All ballot events: one per stage and loop trip. -/
  voteN : es.countP isVote = 2 * (trips L - 1) * d.i + votePos L 0 d + votePos L 1 d
  /-- The warp-collective `tcgen05` events: twenty-five per rescale (a nonzero ballot), sixteen
  per stage of each item's final part. -/
  tcColl : es.countP isTcColl + tcLack d = 25 * es.countP isNzVote + 32 * d.i + finTc d
  /-- In a rescale, the last ballot event is nonzero. -/
  rsNz : 0 < tcLack d → ∃ v < es.length, ∃ pc m a b, es[v]? = some ⟨pc, .vote m a b⟩ ∧ b ≠ 0 ∧
    (es.take v).countP isVote + 1 = es.countP isVote


end
end PTX.Kernels.FlashAttn4Fwd.Proof.Correction


-- ===== from CorrectionCountsSync =====
namespace PTX.Kernels.FlashAttn4Fwd.Proof.Correction
open PTX PTX.Proof PTX.Flow PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section
set_option linter.unusedTactic false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unreachableTactic false

private theorem step_sync_g0 {L : Launch} {g : Nat} {d d' : D} {e : Event}
    {es : List Event} (hT : 1 ≤ trips L) (hi : Inv L g d) (hev : Ev L g d e)
    (hn : next L g d e = some (some d')) (st : Nat) (hst : st < 2)
    (h : barEvents (kOf L g + 3 + 4 * st) 64 .sync es = (trips L + 1) * d.i + syncPos L st d)
    (hsite : match d.site with
      | .setMaxReg | .bar0 | .free _ | .sync _ _ | .credit _ => True | _
        => False) :
    barEvents (kOf L g + 3 + 4 * st) 64 .sync (es ++ [e]) = (trips L + 1) * d'.i + syncPos L st
    d' := by
  rw [barEvents, List.countP_append, ← barEvents, h]
  obtain ⟨hpc, hk⟩ := hev
  rcases e with ⟨epc, ek⟩
  obtain ⟨site, i, t, aw, a, o⟩ := d
  have htr := hi.trip
  have hs0 := hi.start
  simp only at htr hs0 hsite
  rcases site with _ | _ | st0 | ⟨st0, gen⟩ | a0 | st0 | st0 | ⟨st0, j⟩ | ⟨st0, j⟩ | ⟨st0, j⟩ |
    st0 | ⟨st0, fin⟩ | st0 | st0 | st0 | ⟨st0, j⟩ | ⟨st0, j⟩ | ⟨st0, j, hh, el⟩ | st0 | st0 |
    _ | _ | _
  all_goals try exact False.elim hsite
  all_goals (try fin_cases st0)
  all_goals (try fin_cases a0)
  all_goals (try cases gen)
  all_goals (try cases fin)
  all_goals simp only at hk
  all_goals repeat' (first | (obtain rfl := hk) | (obtain ⟨_, hk⟩ := hk))
  all_goals (try simp only [next, nextItem, afterTrip] at hn)
  all_goals (try simp only [Site.inTrip] at htr hs0 ⊢)
  all_goals repeat' (first | split_ifs at hn | split at hn)
  all_goals (try simp only [Option.some.injEq, reduceCtorEq] at hn)
  all_goals (try subst hn)
  all_goals (try rcases (show st = 0 ∨ st = 1 by omega) with rfl | rfl)
  all_goals (try simp only [Nat.mul_add])
  all_goals simp [barIs, syncPos] at htr hs0 ⊢
  all_goals (try omega)

private theorem step_sync_g1 {L : Launch} {g : Nat} {d d' : D} {e : Event}
    {es : List Event} (hT : 1 ≤ trips L) (hi : Inv L g d) (hev : Ev L g d e)
    (hn : next L g d e = some (some d')) (st : Nat) (hst : st < 2)
    (h : barEvents (kOf L g + 3 + 4 * st) 64 .sync es = (trips L + 1) * d.i + syncPos L st d)
    (hsite : match d.site with
      | .ldA _ | .vote _ | .rld _ _ | .rldW _ _ | .rst _ _ => True | _
        => False) :
    barEvents (kOf L g + 3 + 4 * st) 64 .sync (es ++ [e]) = (trips L + 1) * d'.i + syncPos L st
    d' := by
  rw [barEvents, List.countP_append, ← barEvents, h]
  obtain ⟨hpc, hk⟩ := hev
  rcases e with ⟨epc, ek⟩
  obtain ⟨site, i, t, aw, a, o⟩ := d
  have htr := hi.trip
  have hs0 := hi.start
  simp only at htr hs0 hsite
  rcases site with _ | _ | st0 | ⟨st0, gen⟩ | a0 | st0 | st0 | ⟨st0, j⟩ | ⟨st0, j⟩ | ⟨st0, j⟩ |
    st0 | ⟨st0, fin⟩ | st0 | st0 | st0 | ⟨st0, j⟩ | ⟨st0, j⟩ | ⟨st0, j, hh, el⟩ | st0 | st0 |
    _ | _ | _
  all_goals try exact False.elim hsite
  all_goals (try fin_cases st0)
  all_goals (try fin_cases a0)
  all_goals (try cases gen)
  all_goals (try cases fin)
  all_goals simp only at hk
  all_goals repeat' (first | (obtain rfl := hk) | (obtain ⟨_, hk⟩ := hk))
  all_goals (try simp only [next, nextItem, afterTrip] at hn)
  all_goals (try simp only [Site.inTrip] at htr hs0 ⊢)
  all_goals repeat' (first | split_ifs at hn | split at hn)
  all_goals (try simp only [Option.some.injEq, reduceCtorEq] at hn)
  all_goals (try subst hn)
  all_goals (try rcases (show st = 0 ∨ st = 1 by omega) with rfl | rfl)
  all_goals (try simp only [Nat.mul_add])
  all_goals simp [barIs, syncPos] at htr hs0 ⊢
  all_goals (try omega)

private theorem step_sync_g2 {L : Launch} {g : Nat} {d d' : D} {e : Event}
    {es : List Event} (hT : 1 ≤ trips L) (hi : Inv L g d) (hev : Ev L g d e)
    (hn : next L g d e = some (some d')) (st : Nat) (hst : st < 2)
    (h : barEvents (kOf L g + 3 + 4 * st) 64 .sync es = (trips L + 1) * d.i + syncPos L st d)
    (hsite : match d.site with
      | .rwait _ | .oFree _ _
      | .ldL _ | .oWait _ | .fWait _ => True | _
        => False) :
    barEvents (kOf L g + 3 + 4 * st) 64 .sync (es ++ [e]) = (trips L + 1) * d'.i + syncPos L st
    d' := by
  rw [barEvents, List.countP_append, ← barEvents, h]
  obtain ⟨hpc, hk⟩ := hev
  rcases e with ⟨epc, ek⟩
  obtain ⟨site, i, t, aw, a, o⟩ := d
  have htr := hi.trip
  have hs0 := hi.start
  simp only at htr hs0 hsite
  rcases site with _ | _ | st0 | ⟨st0, gen⟩ | a0 | st0 | st0 | ⟨st0, j⟩ | ⟨st0, j⟩ | ⟨st0, j⟩ |
    st0 | ⟨st0, fin⟩ | st0 | st0 | st0 | ⟨st0, j⟩ | ⟨st0, j⟩ | ⟨st0, j, hh, el⟩ | st0 | st0 |
    _ | _ | _
  all_goals try exact False.elim hsite
  all_goals (try fin_cases st0)
  all_goals (try fin_cases a0)
  all_goals (try cases gen)
  all_goals (try cases fin)
  all_goals simp only at hk
  all_goals repeat' (first | (obtain rfl := hk) | (obtain ⟨_, hk⟩ := hk))
  all_goals (try simp only [next, nextItem, afterTrip] at hn)
  all_goals (try simp only [Site.inTrip] at htr hs0 ⊢)
  all_goals repeat' (first | split_ifs at hn | split at hn)
  all_goals (try simp only [Option.some.injEq, reduceCtorEq] at hn)
  all_goals (try subst hn)
  all_goals (try rcases (show st = 0 ∨ st = 1 by omega) with rfl | rfl)
  all_goals (try simp only [Nat.mul_add])
  all_goals simp [barIs, syncPos] at htr hs0 ⊢
  all_goals (try omega)

private theorem step_sync_g3 {L : Launch} {g : Nat} {d d' : D} {e : Event}
    {es : List Event} (hT : 1 ≤ trips L) (hi : Inv L g d) (hev : Ev L g d e)
    (hn : next L g d e = some (some d')) (st : Nat) (hst : st < 2)
    (h : barEvents (kOf L g + 3 + 4 * st) 64 .sync es = (trips L + 1) * d.i + syncPos L st d)
    (hsite : match d.site with
      | .fld _ _ | .fldW _ _ | .fst _ _ _ _ | .fence _ | .staged _ |
        .tailWait | .barEnd | .exit => True | _ => False) :
    barEvents (kOf L g + 3 + 4 * st) 64 .sync (es ++ [e]) = (trips L + 1) * d'.i + syncPos L st
    d' := by
  rw [barEvents, List.countP_append, ← barEvents, h]
  obtain ⟨hpc, hk⟩ := hev
  rcases e with ⟨epc, ek⟩
  obtain ⟨site, i, t, aw, a, o⟩ := d
  have htr := hi.trip
  have hs0 := hi.start
  simp only at htr hs0 hsite
  rcases site with _ | _ | st0 | ⟨st0, gen⟩ | a0 | st0 | st0 | ⟨st0, j⟩ | ⟨st0, j⟩ | ⟨st0, j⟩ |
    st0 | ⟨st0, fin⟩ | st0 | st0 | st0 | ⟨st0, j⟩ | ⟨st0, j⟩ | ⟨st0, j, hh, el⟩ | st0 | st0 |
    _ | _ | _
  all_goals try exact False.elim hsite
  all_goals (try fin_cases st0)
  all_goals (try fin_cases a0)
  all_goals (try cases gen)
  all_goals (try cases fin)
  all_goals simp only at hk
  all_goals repeat' (first | (obtain rfl := hk) | (obtain ⟨_, hk⟩ := hk))
  all_goals (try simp only [next, nextItem, afterTrip] at hn)
  all_goals (try simp only [Site.inTrip] at htr hs0 ⊢)
  all_goals repeat' (first | split_ifs at hn | split at hn)
  all_goals (try simp only [Option.some.injEq, reduceCtorEq] at hn)
  all_goals (try subst hn)
  all_goals (try rcases (show st = 0 ∨ st = 1 by omega) with rfl | rfl)
  all_goals (try simp only [Nat.mul_add])
  all_goals simp [barIs, syncPos] at htr hs0 ⊢
  all_goals (try omega)

theorem step_sync {L : Launch} {g : Nat} {d d' : D} {e : Event}
    {es : List Event} (hT : 1 ≤ trips L) (hi : Inv L g d) (hev : Ev L g d e)
    (hn : next L g d e = some (some d')) (st : Nat) (hst : st < 2)
    (h : barEvents (kOf L g + 3 + 4 * st) 64 .sync es = (trips L + 1) * d.i + syncPos L st d) :
    barEvents (kOf L g + 3 + 4 * st) 64 .sync (es ++ [e]) = (trips L + 1) * d'.i + syncPos L st
    d' := by
  cases hs : d.site
  all_goals first
    | exact step_sync_g0 hT hi hev hn st hst h (by rw [hs]; trivial)
    | exact step_sync_g1 hT hi hev hn st hst h (by rw [hs]; trivial)
    | exact step_sync_g2 hT hi hev hn st hst h (by rw [hs]; trivial)
    | exact step_sync_g3 hT hi hev hn st hst h (by rw [hs]; trivial)

end
end PTX.Kernels.FlashAttn4Fwd.Proof.Correction


-- ===== from CorrectionCountsCredit =====
namespace PTX.Kernels.FlashAttn4Fwd.Proof.Correction
open PTX PTX.Proof PTX.Flow PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section
set_option linter.unusedTactic false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unreachableTactic false

private theorem step_credit_g0 {L : Launch} {g : Nat} {d d' : D} {e : Event}
    {es : List Event} (hT : 1 ≤ trips L) (hi : Inv L g d) (hev : Ev L g d e)
    (hn : next L g d e = some (some d')) (st : Nat) (hst : st < 2)
    (h : arrivals (ownLoc L g (240 + 8 * st)) es = (trips L + 1) * d.i + creditPos L st d)
    (hsite : match d.site with
      | .setMaxReg | .bar0 | .free _ | .sync _ _ | .credit _ => True | _
        => False) :
    arrivals (ownLoc L g (240 + 8 * st)) (es ++ [e]) = (trips L + 1) * d'.i + creditPos L st d'
    := by
  rw [arrivals, List.countP_append, ← arrivals, h]
  obtain ⟨hpc, hk⟩ := hev
  rcases e with ⟨epc, ek⟩
  obtain ⟨site, i, t, aw, a, o⟩ := d
  have htr := hi.trip
  have hs0 := hi.start
  simp only at htr hs0 hsite
  rcases site with _ | _ | st0 | ⟨st0, gen⟩ | a0 | st0 | st0 | ⟨st0, j⟩ | ⟨st0, j⟩ | ⟨st0, j⟩ |
    st0 | ⟨st0, fin⟩ | st0 | st0 | st0 | ⟨st0, j⟩ | ⟨st0, j⟩ | ⟨st0, j, hh, el⟩ | st0 | st0 |
    _ | _ | _
  all_goals try exact False.elim hsite
  all_goals (try fin_cases st0)
  all_goals (try fin_cases a0)
  all_goals (try cases gen)
  all_goals (try cases fin)
  all_goals simp only at hk
  all_goals repeat' (first | (obtain rfl := hk) | (obtain ⟨_, hk⟩ := hk))
  all_goals (try simp only [next, nextItem, afterTrip] at hn)
  all_goals (try simp only [Site.inTrip] at htr hs0 ⊢)
  all_goals repeat' (first | split_ifs at hn | split at hn)
  all_goals (try simp only [Option.some.injEq, reduceCtorEq] at hn)
  all_goals (try subst hn)
  all_goals (try rcases (show st = 0 ∨ st = 1 by omega) with rfl | rfl)
  all_goals (try simp only [Nat.mul_add])
  all_goals simp [creditPos, arrivesOn, sourceArrive] at htr hs0 ⊢
  all_goals (try omega)

private theorem step_credit_g1 {L : Launch} {g : Nat} {d d' : D} {e : Event}
    {es : List Event} (hT : 1 ≤ trips L) (hi : Inv L g d) (hev : Ev L g d e)
    (hn : next L g d e = some (some d')) (st : Nat) (hst : st < 2)
    (h : arrivals (ownLoc L g (240 + 8 * st)) es = (trips L + 1) * d.i + creditPos L st d)
    (hsite : match d.site with
      | .ldA _ | .vote _ | .rld _ _ | .rldW _ _ | .rst _ _ => True | _
        => False) :
    arrivals (ownLoc L g (240 + 8 * st)) (es ++ [e]) = (trips L + 1) * d'.i + creditPos L st d'
    := by
  rw [arrivals, List.countP_append, ← arrivals, h]
  obtain ⟨hpc, hk⟩ := hev
  rcases e with ⟨epc, ek⟩
  obtain ⟨site, i, t, aw, a, o⟩ := d
  have htr := hi.trip
  have hs0 := hi.start
  simp only at htr hs0 hsite
  rcases site with _ | _ | st0 | ⟨st0, gen⟩ | a0 | st0 | st0 | ⟨st0, j⟩ | ⟨st0, j⟩ | ⟨st0, j⟩ |
    st0 | ⟨st0, fin⟩ | st0 | st0 | st0 | ⟨st0, j⟩ | ⟨st0, j⟩ | ⟨st0, j, hh, el⟩ | st0 | st0 |
    _ | _ | _
  all_goals try exact False.elim hsite
  all_goals (try fin_cases st0)
  all_goals (try fin_cases a0)
  all_goals (try cases gen)
  all_goals (try cases fin)
  all_goals simp only at hk
  all_goals repeat' (first | (obtain rfl := hk) | (obtain ⟨_, hk⟩ := hk))
  all_goals (try simp only [next, nextItem, afterTrip] at hn)
  all_goals (try simp only [Site.inTrip] at htr hs0 ⊢)
  all_goals repeat' (first | split_ifs at hn | split at hn)
  all_goals (try simp only [Option.some.injEq, reduceCtorEq] at hn)
  all_goals (try subst hn)
  all_goals (try rcases (show st = 0 ∨ st = 1 by omega) with rfl | rfl)
  all_goals (try simp only [Nat.mul_add])
  all_goals simp [creditPos, arrivesOn, sourceArrive] at htr hs0 ⊢
  all_goals (try omega)

private theorem step_credit_g2 {L : Launch} {g : Nat} {d d' : D} {e : Event}
    {es : List Event} (hT : 1 ≤ trips L) (hi : Inv L g d) (hev : Ev L g d e)
    (hn : next L g d e = some (some d')) (st : Nat) (hst : st < 2)
    (h : arrivals (ownLoc L g (240 + 8 * st)) es = (trips L + 1) * d.i + creditPos L st d)
    (hsite : match d.site with
      | .rwait _ | .oFree _ _
      | .ldL _ | .oWait _ | .fWait _ => True | _
        => False) :
    arrivals (ownLoc L g (240 + 8 * st)) (es ++ [e]) = (trips L + 1) * d'.i + creditPos L st d'
    := by
  rw [arrivals, List.countP_append, ← arrivals, h]
  obtain ⟨hpc, hk⟩ := hev
  rcases e with ⟨epc, ek⟩
  obtain ⟨site, i, t, aw, a, o⟩ := d
  have htr := hi.trip
  have hs0 := hi.start
  simp only at htr hs0 hsite
  rcases site with _ | _ | st0 | ⟨st0, gen⟩ | a0 | st0 | st0 | ⟨st0, j⟩ | ⟨st0, j⟩ | ⟨st0, j⟩ |
    st0 | ⟨st0, fin⟩ | st0 | st0 | st0 | ⟨st0, j⟩ | ⟨st0, j⟩ | ⟨st0, j, hh, el⟩ | st0 | st0 |
    _ | _ | _
  all_goals try exact False.elim hsite
  all_goals (try fin_cases st0)
  all_goals (try fin_cases a0)
  all_goals (try cases gen)
  all_goals (try cases fin)
  all_goals simp only at hk
  all_goals repeat' (first | (obtain rfl := hk) | (obtain ⟨_, hk⟩ := hk))
  all_goals (try simp only [next, nextItem, afterTrip] at hn)
  all_goals (try simp only [Site.inTrip] at htr hs0 ⊢)
  all_goals repeat' (first | split_ifs at hn | split at hn)
  all_goals (try simp only [Option.some.injEq, reduceCtorEq] at hn)
  all_goals (try subst hn)
  all_goals (try rcases (show st = 0 ∨ st = 1 by omega) with rfl | rfl)
  all_goals (try simp only [Nat.mul_add])
  all_goals simp [creditPos, arrivesOn, sourceArrive] at htr hs0 ⊢
  all_goals (try omega)

private theorem step_credit_g3 {L : Launch} {g : Nat} {d d' : D} {e : Event}
    {es : List Event} (hT : 1 ≤ trips L) (hi : Inv L g d) (hev : Ev L g d e)
    (hn : next L g d e = some (some d')) (st : Nat) (hst : st < 2)
    (h : arrivals (ownLoc L g (240 + 8 * st)) es = (trips L + 1) * d.i + creditPos L st d)
    (hsite : match d.site with
      | .fld _ _ | .fldW _ _ | .fst _ _ _ _ | .fence _ | .staged _ |
        .tailWait | .barEnd | .exit => True | _ => False) :
    arrivals (ownLoc L g (240 + 8 * st)) (es ++ [e]) = (trips L + 1) * d'.i + creditPos L st d'
    := by
  rw [arrivals, List.countP_append, ← arrivals, h]
  obtain ⟨hpc, hk⟩ := hev
  rcases e with ⟨epc, ek⟩
  obtain ⟨site, i, t, aw, a, o⟩ := d
  have htr := hi.trip
  have hs0 := hi.start
  simp only at htr hs0 hsite
  rcases site with _ | _ | st0 | ⟨st0, gen⟩ | a0 | st0 | st0 | ⟨st0, j⟩ | ⟨st0, j⟩ | ⟨st0, j⟩ |
    st0 | ⟨st0, fin⟩ | st0 | st0 | st0 | ⟨st0, j⟩ | ⟨st0, j⟩ | ⟨st0, j, hh, el⟩ | st0 | st0 |
    _ | _ | _
  all_goals try exact False.elim hsite
  all_goals (try fin_cases st0)
  all_goals (try fin_cases a0)
  all_goals (try cases gen)
  all_goals (try cases fin)
  all_goals simp only at hk
  all_goals repeat' (first | (obtain rfl := hk) | (obtain ⟨_, hk⟩ := hk))
  all_goals (try simp only [next, nextItem, afterTrip] at hn)
  all_goals (try simp only [Site.inTrip] at htr hs0 ⊢)
  all_goals repeat' (first | split_ifs at hn | split at hn)
  all_goals (try simp only [Option.some.injEq, reduceCtorEq] at hn)
  all_goals (try subst hn)
  all_goals (try rcases (show st = 0 ∨ st = 1 by omega) with rfl | rfl)
  all_goals (try simp only [Nat.mul_add])
  all_goals simp [creditPos, arrivesOn, sourceArrive] at htr hs0 ⊢
  all_goals (try omega)

theorem step_credit {L : Launch} {g : Nat} {d d' : D} {e : Event}
    {es : List Event} (hT : 1 ≤ trips L) (hi : Inv L g d) (hev : Ev L g d e)
    (hn : next L g d e = some (some d')) (st : Nat) (hst : st < 2)
    (h : arrivals (ownLoc L g (240 + 8 * st)) es = (trips L + 1) * d.i + creditPos L st d) :
    arrivals (ownLoc L g (240 + 8 * st)) (es ++ [e]) = (trips L + 1) * d'.i + creditPos L st d'
    := by
  cases hs : d.site
  all_goals first
    | exact step_credit_g0 hT hi hev hn st hst h (by rw [hs]; trivial)
    | exact step_credit_g1 hT hi hev hn st hst h (by rw [hs]; trivial)
    | exact step_credit_g2 hT hi hev hn st hst h (by rw [hs]; trivial)
    | exact step_credit_g3 hT hi hev hn st hst h (by rw [hs]; trivial)

end
end PTX.Kernels.FlashAttn4Fwd.Proof.Correction


-- ===== from CorrectionCountsFree =====
namespace PTX.Kernels.FlashAttn4Fwd.Proof.Correction
open PTX PTX.Proof PTX.Flow PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section
set_option linter.unusedTactic false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unreachableTactic false

private theorem step_free_g0 {L : Launch} {g : Nat} {d d' : D} {e : Event}
    {es : List Event} (hT : 1 ≤ trips L) (hi : Inv L g d) (hev : Ev L g d e)
    (hn : next L g d e = some (some d')) (st : Nat) (hst : st < 2)
    (h : arrivals (leadLoc L g (144 + 8 * st)) es = trips L * d.i + freePos L st d)
    (hsite : match d.site with
      | .setMaxReg | .bar0 | .free _ | .sync _ _ | .credit _ => True | _
        => False) :
    arrivals (leadLoc L g (144 + 8 * st)) (es ++ [e]) = trips L * d'.i + freePos L st d' := by
  rw [arrivals, List.countP_append, ← arrivals, h]
  obtain ⟨hpc, hk⟩ := hev
  rcases e with ⟨epc, ek⟩
  obtain ⟨site, i, t, aw, a, o⟩ := d
  have htr := hi.trip
  have hs0 := hi.start
  simp only at htr hs0 hsite
  rcases site with _ | _ | st0 | ⟨st0, gen⟩ | a0 | st0 | st0 | ⟨st0, j⟩ | ⟨st0, j⟩ | ⟨st0, j⟩ |
    st0 | ⟨st0, fin⟩ | st0 | st0 | st0 | ⟨st0, j⟩ | ⟨st0, j⟩ | ⟨st0, j, hh, el⟩ | st0 | st0 |
    _ | _ | _
  all_goals try exact False.elim hsite
  all_goals (try fin_cases st0)
  all_goals (try fin_cases a0)
  all_goals (try cases gen)
  all_goals (try cases fin)
  all_goals simp only at hk
  all_goals repeat' (first | (obtain rfl := hk) | (obtain ⟨_, hk⟩ := hk))
  all_goals (try simp only [next, nextItem, afterTrip] at hn)
  all_goals (try simp only [Site.inTrip] at htr hs0 ⊢)
  all_goals repeat' (first | split_ifs at hn | split at hn)
  all_goals (try simp only [Option.some.injEq, reduceCtorEq] at hn)
  all_goals (try subst hn)
  all_goals (try rcases (show st = 0 ∨ st = 1 by omega) with rfl | rfl)
  all_goals (try simp only [Nat.mul_add])
  all_goals simp [freePos, arrivesOn, sourceArrive] at htr hs0 ⊢
  all_goals (try omega)

private theorem step_free_g1 {L : Launch} {g : Nat} {d d' : D} {e : Event}
    {es : List Event} (hT : 1 ≤ trips L) (hi : Inv L g d) (hev : Ev L g d e)
    (hn : next L g d e = some (some d')) (st : Nat) (hst : st < 2)
    (h : arrivals (leadLoc L g (144 + 8 * st)) es = trips L * d.i + freePos L st d)
    (hsite : match d.site with
      | .ldA _ | .vote _ | .rld _ _ | .rldW _ _ | .rst _ _ => True | _
        => False) :
    arrivals (leadLoc L g (144 + 8 * st)) (es ++ [e]) = trips L * d'.i + freePos L st d' := by
  rw [arrivals, List.countP_append, ← arrivals, h]
  obtain ⟨hpc, hk⟩ := hev
  rcases e with ⟨epc, ek⟩
  obtain ⟨site, i, t, aw, a, o⟩ := d
  have htr := hi.trip
  have hs0 := hi.start
  simp only at htr hs0 hsite
  rcases site with _ | _ | st0 | ⟨st0, gen⟩ | a0 | st0 | st0 | ⟨st0, j⟩ | ⟨st0, j⟩ | ⟨st0, j⟩ |
    st0 | ⟨st0, fin⟩ | st0 | st0 | st0 | ⟨st0, j⟩ | ⟨st0, j⟩ | ⟨st0, j, hh, el⟩ | st0 | st0 |
    _ | _ | _
  all_goals try exact False.elim hsite
  all_goals (try fin_cases st0)
  all_goals (try fin_cases a0)
  all_goals (try cases gen)
  all_goals (try cases fin)
  all_goals simp only at hk
  all_goals repeat' (first | (obtain rfl := hk) | (obtain ⟨_, hk⟩ := hk))
  all_goals (try simp only [next, nextItem, afterTrip] at hn)
  all_goals (try simp only [Site.inTrip] at htr hs0 ⊢)
  all_goals repeat' (first | split_ifs at hn | split at hn)
  all_goals (try simp only [Option.some.injEq, reduceCtorEq] at hn)
  all_goals (try subst hn)
  all_goals (try rcases (show st = 0 ∨ st = 1 by omega) with rfl | rfl)
  all_goals (try simp only [Nat.mul_add])
  all_goals simp [freePos, arrivesOn, sourceArrive] at htr hs0 ⊢
  all_goals (try omega)

private theorem step_free_g2 {L : Launch} {g : Nat} {d d' : D} {e : Event}
    {es : List Event} (hT : 1 ≤ trips L) (hi : Inv L g d) (hev : Ev L g d e)
    (hn : next L g d e = some (some d')) (st : Nat) (hst : st < 2)
    (h : arrivals (leadLoc L g (144 + 8 * st)) es = trips L * d.i + freePos L st d)
    (hsite : match d.site with
      | .rwait _ | .oFree _ _
      | .ldL _ | .oWait _ | .fWait _ => True | _
        => False) :
    arrivals (leadLoc L g (144 + 8 * st)) (es ++ [e]) = trips L * d'.i + freePos L st d' := by
  rw [arrivals, List.countP_append, ← arrivals, h]
  obtain ⟨hpc, hk⟩ := hev
  rcases e with ⟨epc, ek⟩
  obtain ⟨site, i, t, aw, a, o⟩ := d
  have htr := hi.trip
  have hs0 := hi.start
  simp only at htr hs0 hsite
  rcases site with _ | _ | st0 | ⟨st0, gen⟩ | a0 | st0 | st0 | ⟨st0, j⟩ | ⟨st0, j⟩ | ⟨st0, j⟩ |
    st0 | ⟨st0, fin⟩ | st0 | st0 | st0 | ⟨st0, j⟩ | ⟨st0, j⟩ | ⟨st0, j, hh, el⟩ | st0 | st0 |
    _ | _ | _
  all_goals try exact False.elim hsite
  all_goals (try fin_cases st0)
  all_goals (try fin_cases a0)
  all_goals (try cases gen)
  all_goals (try cases fin)
  all_goals simp only at hk
  all_goals repeat' (first | (obtain rfl := hk) | (obtain ⟨_, hk⟩ := hk))
  all_goals (try simp only [next, nextItem, afterTrip] at hn)
  all_goals (try simp only [Site.inTrip] at htr hs0 ⊢)
  all_goals repeat' (first | split_ifs at hn | split at hn)
  all_goals (try simp only [Option.some.injEq, reduceCtorEq] at hn)
  all_goals (try subst hn)
  all_goals (try rcases (show st = 0 ∨ st = 1 by omega) with rfl | rfl)
  all_goals (try simp only [Nat.mul_add])
  all_goals simp [freePos, arrivesOn, sourceArrive] at htr hs0 ⊢
  all_goals (try omega)

private theorem step_free_g3 {L : Launch} {g : Nat} {d d' : D} {e : Event}
    {es : List Event} (hT : 1 ≤ trips L) (hi : Inv L g d) (hev : Ev L g d e)
    (hn : next L g d e = some (some d')) (st : Nat) (hst : st < 2)
    (h : arrivals (leadLoc L g (144 + 8 * st)) es = trips L * d.i + freePos L st d)
    (hsite : match d.site with
      | .fld _ _ | .fldW _ _ | .fst _ _ _ _ | .fence _ | .staged _ |
        .tailWait | .barEnd | .exit => True | _ => False) :
    arrivals (leadLoc L g (144 + 8 * st)) (es ++ [e]) = trips L * d'.i + freePos L st d' := by
  rw [arrivals, List.countP_append, ← arrivals, h]
  obtain ⟨hpc, hk⟩ := hev
  rcases e with ⟨epc, ek⟩
  obtain ⟨site, i, t, aw, a, o⟩ := d
  have htr := hi.trip
  have hs0 := hi.start
  simp only at htr hs0 hsite
  rcases site with _ | _ | st0 | ⟨st0, gen⟩ | a0 | st0 | st0 | ⟨st0, j⟩ | ⟨st0, j⟩ | ⟨st0, j⟩ |
    st0 | ⟨st0, fin⟩ | st0 | st0 | st0 | ⟨st0, j⟩ | ⟨st0, j⟩ | ⟨st0, j, hh, el⟩ | st0 | st0 |
    _ | _ | _
  all_goals try exact False.elim hsite
  all_goals (try fin_cases st0)
  all_goals (try fin_cases a0)
  all_goals (try cases gen)
  all_goals (try cases fin)
  all_goals simp only at hk
  all_goals repeat' (first | (obtain rfl := hk) | (obtain ⟨_, hk⟩ := hk))
  all_goals (try simp only [next, nextItem, afterTrip] at hn)
  all_goals (try simp only [Site.inTrip] at htr hs0 ⊢)
  all_goals repeat' (first | split_ifs at hn | split at hn)
  all_goals (try simp only [Option.some.injEq, reduceCtorEq] at hn)
  all_goals (try subst hn)
  all_goals (try rcases (show st = 0 ∨ st = 1 by omega) with rfl | rfl)
  all_goals (try simp only [Nat.mul_add])
  all_goals simp [freePos, arrivesOn, sourceArrive] at htr hs0 ⊢
  all_goals (try omega)

theorem step_free {L : Launch} {g : Nat} {d d' : D} {e : Event}
    {es : List Event} (hT : 1 ≤ trips L) (hi : Inv L g d) (hev : Ev L g d e)
    (hn : next L g d e = some (some d')) (st : Nat) (hst : st < 2)
    (h : arrivals (leadLoc L g (144 + 8 * st)) es = trips L * d.i + freePos L st d) :
    arrivals (leadLoc L g (144 + 8 * st)) (es ++ [e]) = trips L * d'.i + freePos L st d' := by
  cases hs : d.site
  all_goals first
    | exact step_free_g0 hT hi hev hn st hst h (by rw [hs]; trivial)
    | exact step_free_g1 hT hi hev hn st hst h (by rw [hs]; trivial)
    | exact step_free_g2 hT hi hev hn st hst h (by rw [hs]; trivial)
    | exact step_free_g3 hT hi hev hn st hst h (by rw [hs]; trivial)

end
end PTX.Kernels.FlashAttn4Fwd.Proof.Correction


-- ===== from CorrectionCountsOFull =====
/-! # `Counts`: the final-accumulator polls

A step adds one successful poll of stage stage final-accumulator barrier exactly at a successful
`oWait st`. -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof.Correction
open PTX PTX.Proof PTX.Flow PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section
set_option linter.unusedTactic false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unreachableTactic false

private theorem step_oFull_g0 {L : Launch} {g : Nat} {d d' : D} {e : Event}
    {es : List Event} (_hT : 1 ≤ trips L) (hi : Inv L g d) (hev : Ev L g d e)
    (hn : next L g d e = some (some d')) (st : Nat) (hst : st < 2)
    (h : okPolls (ownLoc L g (192 + 8 * st)) es = d.i + oPos st d)
    (hsite : match d.site with
      | .setMaxReg | .bar0 | .free _ | .sync _ _
      | .credit _ | .ldA _ | .vote _ => True | _ => False) :
    okPolls (ownLoc L g (192 + 8 * st)) (es ++ [e]) = d'.i + oPos st d' := by
  rw [okPolls, List.countP_append, ← okPolls, h]
  obtain ⟨hpc, hk⟩ := hev
  rcases e with ⟨epc, ek⟩
  obtain ⟨site, i, t, aw, a, o⟩ := d
  have htr := hi.trip
  have hs0 := hi.start
  simp only at htr hs0 hsite
  rcases site with _ | _ | st0 | ⟨st0, gen⟩ | a0 | st0 | st0 | ⟨st0, j⟩ | ⟨st0, j⟩ | ⟨st0, j⟩ |
    st0 | ⟨st0, fin⟩ | st0 | st0 | st0 | ⟨st0, j⟩ | ⟨st0, j⟩ | ⟨st0, j, hh, el⟩ | st0 | st0 |
    _ | _ | _
  all_goals try exact False.elim hsite
  all_goals (try fin_cases st0)
  all_goals (try fin_cases a0)
  all_goals (try cases gen)
  all_goals (try cases fin)
  all_goals simp only at hk
  all_goals repeat' (first | (obtain rfl := hk) | (obtain ⟨_, hk⟩ := hk))
  all_goals simp only [next, nextItem, afterTrip] at hn
  all_goals repeat' (first | split_ifs at hn | split at hn)
  all_goals (try simp only [Option.some.injEq, reduceCtorEq] at hn)
  all_goals (try subst hn)
  all_goals (try rcases (show st = 0 ∨ st = 1 by omega) with rfl | rfl)
  all_goals simp [Site.inTrip, oPos, okPoll, sourceWaitSuccess] at htr hs0 ⊢
  all_goals (first | omega | simp_all)


private theorem step_oFull_g1 {L : Launch} {g : Nat} {d d' : D} {e : Event}
    {es : List Event} (_hT : 1 ≤ trips L) (hi : Inv L g d) (hev : Ev L g d e)
    (hn : next L g d e = some (some d')) (st : Nat) (hst : st < 2)
    (h : okPolls (ownLoc L g (192 + 8 * st)) es = d.i + oPos st d)
    (hsite : match d.site with
      | .rld _ _ | .rldW _ _ | .rst _ _ | .rwait _ | .oFree _ _
      | .ldL _ | .oWait _ | .fWait _ => True | _ => False) :
    okPolls (ownLoc L g (192 + 8 * st)) (es ++ [e]) = d'.i + oPos st d' := by
  rw [okPolls, List.countP_append, ← okPolls, h]
  obtain ⟨hpc, hk⟩ := hev
  rcases e with ⟨epc, ek⟩
  obtain ⟨site, i, t, aw, a, o⟩ := d
  have htr := hi.trip
  have hs0 := hi.start
  simp only at htr hs0 hsite
  rcases site with _ | _ | st0 | ⟨st0, gen⟩ | a0 | st0 | st0 | ⟨st0, j⟩ | ⟨st0, j⟩ | ⟨st0, j⟩ |
    st0 | ⟨st0, fin⟩ | st0 | st0 | st0 | ⟨st0, j⟩ | ⟨st0, j⟩ | ⟨st0, j, hh, el⟩ | st0 | st0 |
    _ | _ | _
  all_goals try exact False.elim hsite
  all_goals (try fin_cases st0)
  all_goals (try fin_cases a0)
  all_goals (try cases gen)
  all_goals (try cases fin)
  all_goals simp only at hk
  all_goals repeat' (first | (obtain rfl := hk) | (obtain ⟨_, hk⟩ := hk))
  all_goals simp only [next, nextItem, afterTrip] at hn
  all_goals repeat' (first | split_ifs at hn | split at hn)
  all_goals (try simp only [Option.some.injEq, reduceCtorEq] at hn)
  all_goals (try subst hn)
  all_goals (try rcases (show st = 0 ∨ st = 1 by omega) with rfl | rfl)
  all_goals simp [Site.inTrip, oPos, okPoll, sourceWaitSuccess] at htr hs0 ⊢
  all_goals (first | omega | simp_all)


private theorem step_oFull_g2 {L : Launch} {g : Nat} {d d' : D} {e : Event}
    {es : List Event} (_hT : 1 ≤ trips L) (hi : Inv L g d) (hev : Ev L g d e)
    (hn : next L g d e = some (some d')) (st : Nat) (hst : st < 2)
    (h : okPolls (ownLoc L g (192 + 8 * st)) es = d.i + oPos st d)
    (hsite : match d.site with
      | .fld _ _ | .fldW _ _ | .fst _ _ _ _
      | .fence _ | .staged _ | .tailWait | .barEnd | .exit => True | _ => False) :
    okPolls (ownLoc L g (192 + 8 * st)) (es ++ [e]) = d'.i + oPos st d' := by
  rw [okPolls, List.countP_append, ← okPolls, h]
  obtain ⟨hpc, hk⟩ := hev
  rcases e with ⟨epc, ek⟩
  obtain ⟨site, i, t, aw, a, o⟩ := d
  have htr := hi.trip
  have hs0 := hi.start
  simp only at htr hs0 hsite
  rcases site with _ | _ | st0 | ⟨st0, gen⟩ | a0 | st0 | st0 | ⟨st0, j⟩ | ⟨st0, j⟩ | ⟨st0, j⟩ |
    st0 | ⟨st0, fin⟩ | st0 | st0 | st0 | ⟨st0, j⟩ | ⟨st0, j⟩ | ⟨st0, j, hh, el⟩ | st0 | st0 |
    _ | _ | _
  all_goals try exact False.elim hsite
  all_goals (try fin_cases st0)
  all_goals (try fin_cases a0)
  all_goals (try cases gen)
  all_goals (try cases fin)
  all_goals simp only at hk
  all_goals repeat' (first | (obtain rfl := hk) | (obtain ⟨_, hk⟩ := hk))
  all_goals simp only [next, nextItem, afterTrip] at hn
  all_goals repeat' (first | split_ifs at hn | split at hn)
  all_goals (try simp only [Option.some.injEq, reduceCtorEq] at hn)
  all_goals (try subst hn)
  all_goals (try rcases (show st = 0 ∨ st = 1 by omega) with rfl | rfl)
  all_goals simp [Site.inTrip, oPos, okPoll, sourceWaitSuccess] at htr hs0 ⊢
  all_goals (first | omega | simp_all)


theorem step_oFull {L : Launch} {g : Nat} {d d' : D} {e : Event}
    {es : List Event} (_hT : 1 ≤ trips L) (hi : Inv L g d) (hev : Ev L g d e)
    (hn : next L g d e = some (some d')) (st : Nat) (hst : st < 2)
    (h : okPolls (ownLoc L g (192 + 8 * st)) es = d.i + oPos st d) :
    okPolls (ownLoc L g (192 + 8 * st)) (es ++ [e]) = d'.i + oPos st d' := by
  cases hs : d.site
  all_goals first
    | exact step_oFull_g0 _hT hi hev hn st hst h (by rw [hs]; trivial)
    | exact step_oFull_g1 _hT hi hev hn st hst h (by rw [hs]; trivial)
    | exact step_oFull_g2 _hT hi hev hn st hst h (by rw [hs]; trivial)

end
end PTX.Kernels.FlashAttn4Fwd.Proof.Correction


-- ===== from CorrectionCountsOFree =====
/-! # `Counts`: the staging-free polls

A step adds one successful poll of stage stage staging-free barrier exactly at a successful `fWait
st` (or, for stage 1, the tail wait). -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof.Correction
open PTX PTX.Proof PTX.Flow PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section
set_option linter.unusedTactic false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unreachableTactic false

private theorem step_oFree_g0 {L : Launch} {g : Nat} {d d' : D} {e : Event}
    {es : List Event} (_hT : 1 ≤ trips L) (hi : Inv L g d) (hev : Ev L g d e)
    (hn : next L g d e = some (some d')) (st : Nat) (hst : st < 2)
    (h : okPolls (ownLoc L g (272 + 8 * st)) es = d.i + fPos st d)
    (hsite : match d.site with
      | .setMaxReg | .bar0 | .free _ | .sync _ _
      | .credit _ | .ldA _ | .vote _ => True | _ => False) :
    okPolls (ownLoc L g (272 + 8 * st)) (es ++ [e]) = d'.i + fPos st d' := by
  rw [okPolls, List.countP_append, ← okPolls, h]
  obtain ⟨hpc, hk⟩ := hev
  rcases e with ⟨epc, ek⟩
  obtain ⟨site, i, t, aw, a, o⟩ := d
  have htr := hi.trip
  have hs0 := hi.start
  simp only at htr hs0 hsite
  rcases site with _ | _ | st0 | ⟨st0, gen⟩ | a0 | st0 | st0 | ⟨st0, j⟩ | ⟨st0, j⟩ | ⟨st0, j⟩ |
    st0 | ⟨st0, fin⟩ | st0 | st0 | st0 | ⟨st0, j⟩ | ⟨st0, j⟩ | ⟨st0, j, hh, el⟩ | st0 | st0 |
    _ | _ | _
  all_goals try exact False.elim hsite
  all_goals (try fin_cases st0)
  all_goals (try fin_cases a0)
  all_goals (try cases gen)
  all_goals (try cases fin)
  all_goals simp only at hk
  all_goals repeat' (first | (obtain rfl := hk) | (obtain ⟨_, hk⟩ := hk))
  all_goals simp only [next, nextItem, afterTrip] at hn
  all_goals repeat' (first | split_ifs at hn | split at hn)
  all_goals (try simp only [Option.some.injEq, reduceCtorEq] at hn)
  all_goals (try subst hn)
  all_goals (try rcases (show st = 0 ∨ st = 1 by omega) with rfl | rfl)
  all_goals simp [Site.inTrip, fPos, okPoll, sourceWaitSuccess] at htr hs0 ⊢
  all_goals (first | omega | simp_all)


private theorem step_oFree_g1 {L : Launch} {g : Nat} {d d' : D} {e : Event}
    {es : List Event} (_hT : 1 ≤ trips L) (hi : Inv L g d) (hev : Ev L g d e)
    (hn : next L g d e = some (some d')) (st : Nat) (hst : st < 2)
    (h : okPolls (ownLoc L g (272 + 8 * st)) es = d.i + fPos st d)
    (hsite : match d.site with
      | .rld _ _ | .rldW _ _ | .rst _ _ | .rwait _ | .oFree _ _
      | .ldL _ | .oWait _ | .fWait _ => True | _ => False) :
    okPolls (ownLoc L g (272 + 8 * st)) (es ++ [e]) = d'.i + fPos st d' := by
  rw [okPolls, List.countP_append, ← okPolls, h]
  obtain ⟨hpc, hk⟩ := hev
  rcases e with ⟨epc, ek⟩
  obtain ⟨site, i, t, aw, a, o⟩ := d
  have htr := hi.trip
  have hs0 := hi.start
  simp only at htr hs0 hsite
  rcases site with _ | _ | st0 | ⟨st0, gen⟩ | a0 | st0 | st0 | ⟨st0, j⟩ | ⟨st0, j⟩ | ⟨st0, j⟩ |
    st0 | ⟨st0, fin⟩ | st0 | st0 | st0 | ⟨st0, j⟩ | ⟨st0, j⟩ | ⟨st0, j, hh, el⟩ | st0 | st0 |
    _ | _ | _
  all_goals try exact False.elim hsite
  all_goals (try fin_cases st0)
  all_goals (try fin_cases a0)
  all_goals (try cases gen)
  all_goals (try cases fin)
  all_goals simp only at hk
  all_goals repeat' (first | (obtain rfl := hk) | (obtain ⟨_, hk⟩ := hk))
  all_goals simp only [next, nextItem, afterTrip] at hn
  all_goals repeat' (first | split_ifs at hn | split at hn)
  all_goals (try simp only [Option.some.injEq, reduceCtorEq] at hn)
  all_goals (try subst hn)
  all_goals (try rcases (show st = 0 ∨ st = 1 by omega) with rfl | rfl)
  all_goals simp [Site.inTrip, fPos, okPoll, sourceWaitSuccess] at htr hs0 ⊢
  all_goals (first | omega | simp_all)


private theorem step_oFree_g2 {L : Launch} {g : Nat} {d d' : D} {e : Event}
    {es : List Event} (_hT : 1 ≤ trips L) (hi : Inv L g d) (hev : Ev L g d e)
    (hn : next L g d e = some (some d')) (st : Nat) (hst : st < 2)
    (h : okPolls (ownLoc L g (272 + 8 * st)) es = d.i + fPos st d)
    (hsite : match d.site with
      | .fld _ _ | .fldW _ _ | .fst _ _ _ _
      | .fence _ | .staged _ | .tailWait | .barEnd | .exit => True | _ => False) :
    okPolls (ownLoc L g (272 + 8 * st)) (es ++ [e]) = d'.i + fPos st d' := by
  rw [okPolls, List.countP_append, ← okPolls, h]
  obtain ⟨hpc, hk⟩ := hev
  rcases e with ⟨epc, ek⟩
  obtain ⟨site, i, t, aw, a, o⟩ := d
  have htr := hi.trip
  have hs0 := hi.start
  simp only at htr hs0 hsite
  rcases site with _ | _ | st0 | ⟨st0, gen⟩ | a0 | st0 | st0 | ⟨st0, j⟩ | ⟨st0, j⟩ | ⟨st0, j⟩ |
    st0 | ⟨st0, fin⟩ | st0 | st0 | st0 | ⟨st0, j⟩ | ⟨st0, j⟩ | ⟨st0, j, hh, el⟩ | st0 | st0 |
    _ | _ | _
  all_goals try exact False.elim hsite
  all_goals (try fin_cases st0)
  all_goals (try fin_cases a0)
  all_goals (try cases gen)
  all_goals (try cases fin)
  all_goals simp only at hk
  all_goals repeat' (first | (obtain rfl := hk) | (obtain ⟨_, hk⟩ := hk))
  all_goals simp only [next, nextItem, afterTrip] at hn
  all_goals repeat' (first | split_ifs at hn | split at hn)
  all_goals (try simp only [Option.some.injEq, reduceCtorEq] at hn)
  all_goals (try subst hn)
  all_goals (try rcases (show st = 0 ∨ st = 1 by omega) with rfl | rfl)
  all_goals simp [Site.inTrip, fPos, okPoll, sourceWaitSuccess] at htr hs0 ⊢
  all_goals (first | omega | simp_all)


theorem step_oFree {L : Launch} {g : Nat} {d d' : D} {e : Event}
    {es : List Event} (_hT : 1 ≤ trips L) (hi : Inv L g d) (hev : Ev L g d e)
    (hn : next L g d e = some (some d')) (st : Nat) (hst : st < 2)
    (h : okPolls (ownLoc L g (272 + 8 * st)) es = d.i + fPos st d) :
    okPolls (ownLoc L g (272 + 8 * st)) (es ++ [e]) = d'.i + fPos st d' := by
  cases hs : d.site
  all_goals first
    | exact step_oFree_g0 _hT hi hev hn st hst h (by rw [hs]; trivial)
    | exact step_oFree_g1 _hT hi hev hn st hst h (by rw [hs]; trivial)
    | exact step_oFree_g2 _hT hi hev hn st hst h (by rw [hs]; trivial)

end
end PTX.Kernels.FlashAttn4Fwd.Proof.Correction


-- ===== from CorrectionCountsStaged =====
/-! # `Counts`: the staged arrivals

A step adds one staged arrival of stage `st` exactly at `staged st`. -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof.Correction
open PTX PTX.Proof PTX.Flow PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section

theorem step_staged {L : Launch} {g : Nat} {d d' : D} {e : Event}
    {es : List Event} (_hT : 1 ≤ trips L) (hi : Inv L g d) (hev : Ev L g d e)
    (hn : next L g d e = some (some d')) (st : Nat) (hst : st < 2)
    (h : arrivals (ownLoc L g (256 + 8 * st)) es = d.i + stagedPos st d) :
    arrivals (ownLoc L g (256 + 8 * st)) (es ++ [e]) = d'.i + stagedPos st d' := by
  rw [arrivals, List.countP_append, ← arrivals, h]
  obtain ⟨hpc, hk⟩ := hev
  rcases e with ⟨epc, ek⟩
  obtain ⟨site, i, t, aw, a, o⟩ := d
  have htr := hi.trip
  have hs0 := hi.start
  simp only at htr hs0
  rcases site with _ | _ | st0 | ⟨st0, gen⟩ | a0 | st0 | st0 | ⟨st0, j⟩ | ⟨st0, j⟩ | ⟨st0, j⟩ |
    st0 | ⟨st0, fin⟩ | st0 | st0 | st0 | ⟨st0, j⟩ | ⟨st0, j⟩ | ⟨st0, j, hh, el⟩ | st0 | st0 |
    _ | _ | _
  all_goals (try fin_cases st0)
  all_goals (try fin_cases a0)
  all_goals (try cases gen)
  all_goals (try cases fin)
  all_goals simp only at hk
  all_goals repeat' (first | (obtain rfl := hk) | (obtain ⟨_, hk⟩ := hk))
  all_goals simp only [next, nextItem, afterTrip] at hn
  all_goals repeat' (first | split_ifs at hn | split at hn)
  all_goals (try simp only [Option.some.injEq, reduceCtorEq] at hn)
  all_goals (try subst hn)
  all_goals (try rcases (show st = 0 ∨ st = 1 by omega) with rfl | rfl)
  all_goals simp [Site.inTrip, stagedPos, arrivesOn, sourceArrive] at htr hs0 ⊢
  all_goals omega

end
end PTX.Kernels.FlashAttn4Fwd.Proof.Correction


-- ===== from CorrectionCountsBar2 =====
/-! # `Counts`: the start and end barriers

The start barrier (`bar.sync 2, 416`) is passed at `bar0`, the end barrier (`bar.arrive 2, 416`) at
`barEnd`; no other event of the role is on barrier 2. -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof.Correction
open PTX PTX.Proof PTX.Flow PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section

theorem step_bar2 {L : Launch} {g : Nat} {d d' : D} {e : Event}
    {es : List Event} (_hT : 1 ≤ trips L) (hi : Inv L g d) (hev : Ev L g d e)
    (hn : next L g d e = some (some d'))
    (h : barEvents 2 416 .sync es = bar2Sync d ∧ barEvents 2 416 .arrive es = bar2Arrive d) :
    barEvents 2 416 .sync (es ++ [e]) = bar2Sync d' ∧
      barEvents 2 416 .arrive (es ++ [e]) = bar2Arrive d' := by
  simp only [barEvents, List.countP_append] at h ⊢
  rw [h.1, h.2]
  obtain ⟨hpc, hk⟩ := hev
  rcases e with ⟨epc, ek⟩
  obtain ⟨site, i, t, aw, a, o⟩ := d
  have htr := hi.trip
  have hs0 := hi.start
  simp only at htr hs0
  rcases site with _ | _ | st0 | ⟨st0, gen⟩ | a0 | st0 | st0 | ⟨st0, j⟩ | ⟨st0, j⟩ | ⟨st0, j⟩ |
    st0 | ⟨st0, fin⟩ | st0 | st0 | st0 | ⟨st0, j⟩ | ⟨st0, j⟩ | ⟨st0, j, hh, el⟩ | st0 | st0 |
    _ | _ | _
  all_goals (try fin_cases st0)
  all_goals (try fin_cases a0)
  all_goals (try cases gen)
  all_goals (try cases fin)
  all_goals simp only at hk
  all_goals repeat' (first | (obtain rfl := hk) | (obtain ⟨_, hk⟩ := hk))
  all_goals simp only [next, nextItem, afterTrip] at hn
  all_goals repeat' (first | split_ifs at hn | split at hn)
  all_goals (try simp only [Option.some.injEq, reduceCtorEq] at hn)
  all_goals (try subst hn)
  all_goals simp [Site.inTrip, barIs, bar2Sync, bar2Arrive] at htr hs0 ⊢
end
end PTX.Kernels.FlashAttn4Fwd.Proof.Correction


-- ===== from CorrectionCountsTcLd =====
/-! # `Counts`: the Tensor Memory loads

Per stage, a rescale (a vote with a nonzero ballot) is followed by eight loads of the stage's output
columns, and the final part of each item by eight more. -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof.Correction
open PTX PTX.Proof PTX.Flow PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section

theorem step_tcLd {L : Launch} {g : Nat} {d d' : D} {e : Event}
    {es : List Event} (_hT : 1 ≤ trips L) (hi : Inv L g d) (hev : Ev L g d e)
    (hn : next L g d e = some (some d')) (st : Nat) (hst : st < 2)
    (h : tcLdsIn (oLo L g st) (oHi L g st) es + ldLack st d =
      8 * es.countP (nzVote (votePc st)) + 8 * d.i + finPos st d) :
    tcLdsIn (oLo L g st) (oHi L g st) (es ++ [e]) + ldLack st d' =
      8 * (es ++ [e]).countP (nzVote (votePc st)) + 8 * d'.i + finPos st d' := by
  simp only [tcLdsIn, List.countP_append] at h ⊢
  obtain ⟨hpc, hk⟩ := hev
  rcases e with ⟨epc, ek⟩
  obtain ⟨site, i, t, aw, a, o⟩ := d
  have htr := hi.trip
  have hs0 := hi.start
  simp only at htr hs0
  rcases site with _ | _ | st0 | ⟨st0, gen⟩ | a0 | st0 | st0 | ⟨st0, j⟩ | ⟨st0, j⟩ | ⟨st0, j⟩ |
    st0 | ⟨st0, fin⟩ | st0 | st0 | st0 | ⟨st0, j⟩ | ⟨st0, j⟩ | ⟨st0, j, hh, el⟩ | st0 | st0 |
    _ | _ | _
  all_goals (try fin_cases st0)
  all_goals (try fin_cases a0)
  all_goals (try cases gen)
  all_goals (try cases fin)
  all_goals simp only at hk
  all_goals simp only [Site.pc] at hpc
  all_goals subst hpc
  all_goals repeat' (first | (obtain rfl := hk) | (obtain ⟨_, hk⟩ := hk))
  all_goals simp only [next, nextItem, afterTrip] at hn
  all_goals repeat' (first | split_ifs at hn | split at hn)
  all_goals (try simp only [Option.some.injEq, reduceCtorEq] at hn)
  all_goals (try subst hn)
  all_goals (try rcases (show st = 0 ∨ st = 1 by omega) with rfl | rfl)
  all_goals simp [Site.inTrip, Nat.mul_add, tcLdAt, nzVote, ldLack, finPos] at htr hs0 h ⊢
  all_goals (first | omega | (split_ifs <;> omega) | (simp_all; done) | (simp_all; omega))
end
end PTX.Kernels.FlashAttn4Fwd.Proof.Correction


-- ===== from CorrectionCountsTcSt =====
/-! # `Counts`: the Tensor Memory stores

Per stage, a rescale is followed by eight stores to the stage's output columns; no other event of
the role stores to Tensor Memory. -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof.Correction
open PTX PTX.Proof PTX.Flow PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section

theorem step_tcSt {L : Launch} {g : Nat} {d d' : D} {e : Event}
    {es : List Event} (_hT : 1 ≤ trips L) (hi : Inv L g d) (hev : Ev L g d e)
    (hn : next L g d e = some (some d')) (st : Nat) (hst : st < 2)
    (h : tcStsIn (oLo L g st) (oHi L g st) es + stLack st d =
      8 * es.countP (nzVote (votePc st))) :
    tcStsIn (oLo L g st) (oHi L g st) (es ++ [e]) + stLack st d' =
      8 * (es ++ [e]).countP (nzVote (votePc st)) := by
  simp only [tcStsIn, List.countP_append] at h ⊢
  obtain ⟨hpc, hk⟩ := hev
  rcases e with ⟨epc, ek⟩
  obtain ⟨site, i, t, aw, a, o⟩ := d
  have htr := hi.trip
  have hs0 := hi.start
  simp only at htr hs0
  rcases site with _ | _ | st0 | ⟨st0, gen⟩ | a0 | st0 | st0 | ⟨st0, j⟩ | ⟨st0, j⟩ | ⟨st0, j⟩ |
    st0 | ⟨st0, fin⟩ | st0 | st0 | st0 | ⟨st0, j⟩ | ⟨st0, j⟩ | ⟨st0, j, hh, el⟩ | st0 | st0 |
    _ | _ | _
  all_goals (try fin_cases st0)
  all_goals (try fin_cases a0)
  all_goals (try cases gen)
  all_goals (try cases fin)
  all_goals simp only at hk
  all_goals simp only [Site.pc] at hpc
  all_goals subst hpc
  all_goals repeat' (first | (obtain rfl := hk) | (obtain ⟨_, hk⟩ := hk))
  all_goals simp only [next, nextItem, afterTrip] at hn
  all_goals repeat' (first | split_ifs at hn | split at hn)
  all_goals (try simp only [Option.some.injEq, reduceCtorEq] at hn)
  all_goals (try subst hn)
  all_goals (try rcases (show st = 0 ∨ st = 1 by omega) with rfl | rfl)
  all_goals simp [Site.inTrip, Nat.mul_add, tcStAt, nzVote, stLack] at htr hs0 h ⊢
  all_goals (first | omega | (split_ifs <;> omega) | simp_all)
end
end PTX.Kernels.FlashAttn4Fwd.Proof.Correction


-- ===== from CorrectionCountsWaitSt =====
/-! # `Counts`: the Tensor Memory store waits

Every rescale ends with one `tcgen05.wait::st`; no other event of the role waits for stores. -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof.Correction
open PTX PTX.Proof PTX.Flow PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section

theorem step_waitSt {L : Launch} {g : Nat} {d d' : D} {e : Event}
    {es : List Event} (_hT : 1 ≤ trips L) (hi : Inv L g d) (hev : Ev L g d e)
    (hn : next L g d e = some (some d'))
    (h : tcWaitSts es + waitLack d =
      es.countP (nzVote (votePc 0)) + es.countP (nzVote (votePc 1))) :
    tcWaitSts (es ++ [e]) + waitLack d' =
      (es ++ [e]).countP (nzVote (votePc 0)) + (es ++ [e]).countP (nzVote (votePc 1)) := by
  simp only [tcWaitSts, List.countP_append] at h ⊢
  obtain ⟨hpc, hk⟩ := hev
  rcases e with ⟨epc, ek⟩
  obtain ⟨site, i, t, aw, a, o⟩ := d
  have htr := hi.trip
  have hs0 := hi.start
  simp only at htr hs0
  rcases site with _ | _ | st0 | ⟨st0, gen⟩ | a0 | st0 | st0 | ⟨st0, j⟩ | ⟨st0, j⟩ | ⟨st0, j⟩ |
    st0 | ⟨st0, fin⟩ | st0 | st0 | st0 | ⟨st0, j⟩ | ⟨st0, j⟩ | ⟨st0, j, hh, el⟩ | st0 | st0 |
    _ | _ | _
  all_goals (try fin_cases st0)
  all_goals (try fin_cases a0)
  all_goals (try cases gen)
  all_goals (try cases fin)
  all_goals simp only at hk
  all_goals simp only [Site.pc] at hpc
  all_goals subst hpc
  all_goals repeat' (first | (obtain rfl := hk) | (obtain ⟨_, hk⟩ := hk))
  all_goals simp only [next, nextItem, afterTrip] at hn
  all_goals repeat' (first | split_ifs at hn | split at hn)
  all_goals (try simp only [Option.some.injEq, reduceCtorEq] at hn)
  all_goals (try subst hn)
  all_goals simp [Site.inTrip, nzVote, isWaitSt, waitLack] at htr hs0 h ⊢
  all_goals (first | omega | (split_ifs <;> omega) | (simp_all; done) | (simp_all; omega))
end
end PTX.Kernels.FlashAttn4Fwd.Proof.Correction


-- ===== from CorrectionCountsVotes =====
namespace PTX.Kernels.FlashAttn4Fwd.Proof.Correction
open PTX PTX.Proof PTX.Flow PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section
set_option linter.unusedTactic false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unreachableTactic false

private theorem step_votes_g0 {L : Launch} {g : Nat} {d d' : D} {e : Event}
    {es : List Event} (hT : 1 ≤ trips L) (hi : Inv L g d) (hev : Ev L g d e)
    (hn : next L g d e = some (some d')) (st : Nat) (hst : st < 2)
    (h : es.countP (isVoteAt (votePc st)) = (trips L - 1) * d.i + votePos L st d)
    (hsite : match d.site with
      | .setMaxReg | .bar0 | .free _ | .sync _ _ | .credit _ => True | _
        => False) :
    (es ++ [e]).countP (isVoteAt (votePc st)) = (trips L - 1) * d'.i + votePos L st d' := by
  rw [List.countP_append, h]
  obtain ⟨hpc, hk⟩ := hev
  rcases e with ⟨epc, ek⟩
  obtain ⟨site, i, t, aw, a, o⟩ := d
  have htr := hi.trip
  have hs0 := hi.start
  simp only at htr hs0 hsite
  rcases site with _ | _ | st0 | ⟨st0, gen⟩ | a0 | st0 | st0 | ⟨st0, j⟩ | ⟨st0, j⟩ | ⟨st0, j⟩ |
    st0 | ⟨st0, fin⟩ | st0 | st0 | st0 | ⟨st0, j⟩ | ⟨st0, j⟩ | ⟨st0, j, hh, el⟩ | st0 | st0 |
    _ | _ | _
  all_goals try exact False.elim hsite
  all_goals (try fin_cases st0)
  all_goals (try fin_cases a0)
  all_goals (try cases gen)
  all_goals (try cases fin)
  all_goals simp only at hk
  all_goals simp only [Site.pc] at hpc
  all_goals subst hpc
  all_goals repeat' (first | (obtain rfl := hk) | (obtain ⟨_, hk⟩ := hk))
  all_goals (try simp only [next, nextItem, afterTrip] at hn)
  all_goals (try simp only [Site.inTrip] at htr hs0 ⊢)
  all_goals repeat' (first | split_ifs at hn | split at hn)
  all_goals (try simp only [Option.some.injEq, reduceCtorEq] at hn)
  all_goals (try subst hn)
  all_goals (try rcases (show st = 0 ∨ st = 1 by omega) with rfl | rfl)
  all_goals (try simp only [Nat.mul_add])
  all_goals simp [isVoteAt, votePos] at htr hs0 ⊢
  all_goals (try omega)

private theorem step_votes_g1 {L : Launch} {g : Nat} {d d' : D} {e : Event}
    {es : List Event} (hT : 1 ≤ trips L) (hi : Inv L g d) (hev : Ev L g d e)
    (hn : next L g d e = some (some d')) (st : Nat) (hst : st < 2)
    (h : es.countP (isVoteAt (votePc st)) = (trips L - 1) * d.i + votePos L st d)
    (hsite : match d.site with
      | .ldA _ | .vote _ | .rld _ _ | .rldW _ _ | .rst _ _ => True | _
        => False) :
    (es ++ [e]).countP (isVoteAt (votePc st)) = (trips L - 1) * d'.i + votePos L st d' := by
  rw [List.countP_append, h]
  obtain ⟨hpc, hk⟩ := hev
  rcases e with ⟨epc, ek⟩
  obtain ⟨site, i, t, aw, a, o⟩ := d
  have htr := hi.trip
  have hs0 := hi.start
  simp only at htr hs0 hsite
  rcases site with _ | _ | st0 | ⟨st0, gen⟩ | a0 | st0 | st0 | ⟨st0, j⟩ | ⟨st0, j⟩ | ⟨st0, j⟩ |
    st0 | ⟨st0, fin⟩ | st0 | st0 | st0 | ⟨st0, j⟩ | ⟨st0, j⟩ | ⟨st0, j, hh, el⟩ | st0 | st0 |
    _ | _ | _
  all_goals try exact False.elim hsite
  all_goals (try fin_cases st0)
  all_goals (try fin_cases a0)
  all_goals (try cases gen)
  all_goals (try cases fin)
  all_goals simp only at hk
  all_goals simp only [Site.pc] at hpc
  all_goals subst hpc
  all_goals repeat' (first | (obtain rfl := hk) | (obtain ⟨_, hk⟩ := hk))
  all_goals (try simp only [next, nextItem, afterTrip] at hn)
  all_goals (try simp only [Site.inTrip] at htr hs0 ⊢)
  all_goals repeat' (first | split_ifs at hn | split at hn)
  all_goals (try simp only [Option.some.injEq, reduceCtorEq] at hn)
  all_goals (try subst hn)
  all_goals (try rcases (show st = 0 ∨ st = 1 by omega) with rfl | rfl)
  all_goals (try simp only [Nat.mul_add])
  all_goals simp [isVoteAt, votePos] at htr hs0 ⊢
  all_goals (try omega)

private theorem step_votes_g2 {L : Launch} {g : Nat} {d d' : D} {e : Event}
    {es : List Event} (hT : 1 ≤ trips L) (hi : Inv L g d) (hev : Ev L g d e)
    (hn : next L g d e = some (some d')) (st : Nat) (hst : st < 2)
    (h : es.countP (isVoteAt (votePc st)) = (trips L - 1) * d.i + votePos L st d)
    (hsite : match d.site with
      | .rwait _ | .oFree _ _
      | .ldL _ | .oWait _ | .fWait _ => True | _
        => False) :
    (es ++ [e]).countP (isVoteAt (votePc st)) = (trips L - 1) * d'.i + votePos L st d' := by
  rw [List.countP_append, h]
  obtain ⟨hpc, hk⟩ := hev
  rcases e with ⟨epc, ek⟩
  obtain ⟨site, i, t, aw, a, o⟩ := d
  have htr := hi.trip
  have hs0 := hi.start
  simp only at htr hs0 hsite
  rcases site with _ | _ | st0 | ⟨st0, gen⟩ | a0 | st0 | st0 | ⟨st0, j⟩ | ⟨st0, j⟩ | ⟨st0, j⟩ |
    st0 | ⟨st0, fin⟩ | st0 | st0 | st0 | ⟨st0, j⟩ | ⟨st0, j⟩ | ⟨st0, j, hh, el⟩ | st0 | st0 |
    _ | _ | _
  all_goals try exact False.elim hsite
  all_goals (try fin_cases st0)
  all_goals (try fin_cases a0)
  all_goals (try cases gen)
  all_goals (try cases fin)
  all_goals simp only at hk
  all_goals simp only [Site.pc] at hpc
  all_goals subst hpc
  all_goals repeat' (first | (obtain rfl := hk) | (obtain ⟨_, hk⟩ := hk))
  all_goals (try simp only [next, nextItem, afterTrip] at hn)
  all_goals (try simp only [Site.inTrip] at htr hs0 ⊢)
  all_goals repeat' (first | split_ifs at hn | split at hn)
  all_goals (try simp only [Option.some.injEq, reduceCtorEq] at hn)
  all_goals (try subst hn)
  all_goals (try rcases (show st = 0 ∨ st = 1 by omega) with rfl | rfl)
  all_goals (try simp only [Nat.mul_add])
  all_goals simp [isVoteAt, votePos] at htr hs0 ⊢
  all_goals (try omega)

private theorem step_votes_g3 {L : Launch} {g : Nat} {d d' : D} {e : Event}
    {es : List Event} (hT : 1 ≤ trips L) (hi : Inv L g d) (hev : Ev L g d e)
    (hn : next L g d e = some (some d')) (st : Nat) (hst : st < 2)
    (h : es.countP (isVoteAt (votePc st)) = (trips L - 1) * d.i + votePos L st d)
    (hsite : match d.site with
      | .fld _ _ | .fldW _ _ | .fst _ _ _ _ | .fence _ | .staged _ |
        .tailWait | .barEnd | .exit => True | _ => False) :
    (es ++ [e]).countP (isVoteAt (votePc st)) = (trips L - 1) * d'.i + votePos L st d' := by
  rw [List.countP_append, h]
  obtain ⟨hpc, hk⟩ := hev
  rcases e with ⟨epc, ek⟩
  obtain ⟨site, i, t, aw, a, o⟩ := d
  have htr := hi.trip
  have hs0 := hi.start
  simp only at htr hs0 hsite
  rcases site with _ | _ | st0 | ⟨st0, gen⟩ | a0 | st0 | st0 | ⟨st0, j⟩ | ⟨st0, j⟩ | ⟨st0, j⟩ |
    st0 | ⟨st0, fin⟩ | st0 | st0 | st0 | ⟨st0, j⟩ | ⟨st0, j⟩ | ⟨st0, j, hh, el⟩ | st0 | st0 |
    _ | _ | _
  all_goals try exact False.elim hsite
  all_goals (try fin_cases st0)
  all_goals (try fin_cases a0)
  all_goals (try cases gen)
  all_goals (try cases fin)
  all_goals simp only at hk
  all_goals simp only [Site.pc] at hpc
  all_goals subst hpc
  all_goals repeat' (first | (obtain rfl := hk) | (obtain ⟨_, hk⟩ := hk))
  all_goals (try simp only [next, nextItem, afterTrip] at hn)
  all_goals (try simp only [Site.inTrip] at htr hs0 ⊢)
  all_goals repeat' (first | split_ifs at hn | split at hn)
  all_goals (try simp only [Option.some.injEq, reduceCtorEq] at hn)
  all_goals (try subst hn)
  all_goals (try rcases (show st = 0 ∨ st = 1 by omega) with rfl | rfl)
  all_goals (try simp only [Nat.mul_add])
  all_goals simp [isVoteAt, votePos] at htr hs0 ⊢
  all_goals (try omega)

theorem step_votes {L : Launch} {g : Nat} {d d' : D} {e : Event}
    {es : List Event} (hT : 1 ≤ trips L) (hi : Inv L g d) (hev : Ev L g d e)
    (hn : next L g d e = some (some d')) (st : Nat) (hst : st < 2)
    (h : es.countP (isVoteAt (votePc st)) = (trips L - 1) * d.i + votePos L st d) :
    (es ++ [e]).countP (isVoteAt (votePc st)) = (trips L - 1) * d'.i + votePos L st d' := by
  cases hs : d.site
  all_goals first
    | exact step_votes_g0 hT hi hev hn st hst h (by rw [hs]; trivial)
    | exact step_votes_g1 hT hi hev hn st hst h (by rw [hs]; trivial)
    | exact step_votes_g2 hT hi hev hn st hst h (by rw [hs]; trivial)
    | exact step_votes_g3 hT hi hev hn st hst h (by rw [hs]; trivial)

end
end PTX.Kernels.FlashAttn4Fwd.Proof.Correction


-- ===== from CorrectionCountsVoteN =====
namespace PTX.Kernels.FlashAttn4Fwd.Proof.Correction
open PTX PTX.Proof PTX.Flow PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section
set_option linter.unusedTactic false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unreachableTactic false

private theorem step_voteN_g0 {L : Launch} {g : Nat} {d d' : D} {e : Event}
    {es : List Event} (hT : 1 ≤ trips L) (hi : Inv L g d) (hev : Ev L g d e)
    (hn : next L g d e = some (some d'))
    (h : es.countP isVote = 2 * (trips L - 1) * d.i + votePos L 0 d + votePos L 1 d)
    (hsite : match d.site with
      | .setMaxReg | .bar0 | .free _ | .sync _ _ | .credit _ => True | _
        => False) :
    (es ++ [e]).countP isVote = 2 * (trips L - 1) * d'.i + votePos L 0 d' + votePos L 1 d' := by
  rw [List.countP_append, h]
  obtain ⟨hpc, hk⟩ := hev
  rcases e with ⟨epc, ek⟩
  obtain ⟨site, i, t, aw, a, o⟩ := d
  have htr := hi.trip
  have hs0 := hi.start
  simp only at htr hs0 hsite
  rcases site with _ | _ | st0 | ⟨st0, gen⟩ | a0 | st0 | st0 | ⟨st0, j⟩ | ⟨st0, j⟩ | ⟨st0, j⟩ |
    st0 | ⟨st0, fin⟩ | st0 | st0 | st0 | ⟨st0, j⟩ | ⟨st0, j⟩ | ⟨st0, j, hh, el⟩ | st0 | st0 |
    _ | _ | _
  all_goals try exact False.elim hsite
  all_goals (try fin_cases st0)
  all_goals (try fin_cases a0)
  all_goals (try cases gen)
  all_goals (try cases fin)
  all_goals simp only at hk
  all_goals simp only [Site.pc] at hpc
  all_goals subst hpc
  all_goals repeat' (first | (obtain rfl := hk) | (obtain ⟨_, hk⟩ := hk))
  all_goals (try simp only [next, nextItem, afterTrip] at hn)
  all_goals (try simp only [Site.inTrip] at htr hs0 ⊢)
  all_goals repeat' (first | split_ifs at hn | split at hn)
  all_goals (try simp only [Option.some.injEq, reduceCtorEq] at hn)
  all_goals (try subst hn)
  all_goals (try simp only [Nat.mul_add])
  all_goals simp [isVote, votePos] at htr hs0 ⊢
  all_goals (try omega)

private theorem step_voteN_g1 {L : Launch} {g : Nat} {d d' : D} {e : Event}
    {es : List Event} (hT : 1 ≤ trips L) (hi : Inv L g d) (hev : Ev L g d e)
    (hn : next L g d e = some (some d'))
    (h : es.countP isVote = 2 * (trips L - 1) * d.i + votePos L 0 d + votePos L 1 d)
    (hsite : match d.site with
      | .ldA _ | .vote _ | .rld _ _ | .rldW _ _ | .rst _ _ => True | _
        => False) :
    (es ++ [e]).countP isVote = 2 * (trips L - 1) * d'.i + votePos L 0 d' + votePos L 1 d' := by
  rw [List.countP_append, h]
  obtain ⟨hpc, hk⟩ := hev
  rcases e with ⟨epc, ek⟩
  obtain ⟨site, i, t, aw, a, o⟩ := d
  have htr := hi.trip
  have hs0 := hi.start
  simp only at htr hs0 hsite
  rcases site with _ | _ | st0 | ⟨st0, gen⟩ | a0 | st0 | st0 | ⟨st0, j⟩ | ⟨st0, j⟩ | ⟨st0, j⟩ |
    st0 | ⟨st0, fin⟩ | st0 | st0 | st0 | ⟨st0, j⟩ | ⟨st0, j⟩ | ⟨st0, j, hh, el⟩ | st0 | st0 |
    _ | _ | _
  all_goals try exact False.elim hsite
  all_goals (try fin_cases st0)
  all_goals (try fin_cases a0)
  all_goals (try cases gen)
  all_goals (try cases fin)
  all_goals simp only at hk
  all_goals simp only [Site.pc] at hpc
  all_goals subst hpc
  all_goals repeat' (first | (obtain rfl := hk) | (obtain ⟨_, hk⟩ := hk))
  all_goals (try simp only [next, nextItem, afterTrip] at hn)
  all_goals (try simp only [Site.inTrip] at htr hs0 ⊢)
  all_goals repeat' (first | split_ifs at hn | split at hn)
  all_goals (try simp only [Option.some.injEq, reduceCtorEq] at hn)
  all_goals (try subst hn)
  all_goals (try simp only [Nat.mul_add])
  all_goals simp [isVote, votePos] at htr hs0 ⊢
  all_goals (try omega)

private theorem step_voteN_g2 {L : Launch} {g : Nat} {d d' : D} {e : Event}
    {es : List Event} (hT : 1 ≤ trips L) (hi : Inv L g d) (hev : Ev L g d e)
    (hn : next L g d e = some (some d'))
    (h : es.countP isVote = 2 * (trips L - 1) * d.i + votePos L 0 d + votePos L 1 d)
    (hsite : match d.site with
      | .rwait _ | .oFree _ _
      | .ldL _ | .oWait _ | .fWait _ => True | _
        => False) :
    (es ++ [e]).countP isVote = 2 * (trips L - 1) * d'.i + votePos L 0 d' + votePos L 1 d' := by
  rw [List.countP_append, h]
  obtain ⟨hpc, hk⟩ := hev
  rcases e with ⟨epc, ek⟩
  obtain ⟨site, i, t, aw, a, o⟩ := d
  have htr := hi.trip
  have hs0 := hi.start
  simp only at htr hs0 hsite
  rcases site with _ | _ | st0 | ⟨st0, gen⟩ | a0 | st0 | st0 | ⟨st0, j⟩ | ⟨st0, j⟩ | ⟨st0, j⟩ |
    st0 | ⟨st0, fin⟩ | st0 | st0 | st0 | ⟨st0, j⟩ | ⟨st0, j⟩ | ⟨st0, j, hh, el⟩ | st0 | st0 |
    _ | _ | _
  all_goals try exact False.elim hsite
  all_goals (try fin_cases st0)
  all_goals (try fin_cases a0)
  all_goals (try cases gen)
  all_goals (try cases fin)
  all_goals simp only at hk
  all_goals simp only [Site.pc] at hpc
  all_goals subst hpc
  all_goals repeat' (first | (obtain rfl := hk) | (obtain ⟨_, hk⟩ := hk))
  all_goals (try simp only [next, nextItem, afterTrip] at hn)
  all_goals (try simp only [Site.inTrip] at htr hs0 ⊢)
  all_goals repeat' (first | split_ifs at hn | split at hn)
  all_goals (try simp only [Option.some.injEq, reduceCtorEq] at hn)
  all_goals (try subst hn)
  all_goals (try simp only [Nat.mul_add])
  all_goals simp [isVote, votePos] at htr hs0 ⊢
  all_goals (try omega)

private theorem step_voteN_g3 {L : Launch} {g : Nat} {d d' : D} {e : Event}
    {es : List Event} (hT : 1 ≤ trips L) (hi : Inv L g d) (hev : Ev L g d e)
    (hn : next L g d e = some (some d'))
    (h : es.countP isVote = 2 * (trips L - 1) * d.i + votePos L 0 d + votePos L 1 d)
    (hsite : match d.site with
      | .fld _ _ | .fldW _ _ | .fst _ _ _ _ | .fence _ | .staged _ |
        .tailWait | .barEnd | .exit => True | _ => False) :
    (es ++ [e]).countP isVote = 2 * (trips L - 1) * d'.i + votePos L 0 d' + votePos L 1 d' := by
  rw [List.countP_append, h]
  obtain ⟨hpc, hk⟩ := hev
  rcases e with ⟨epc, ek⟩
  obtain ⟨site, i, t, aw, a, o⟩ := d
  have htr := hi.trip
  have hs0 := hi.start
  simp only at htr hs0 hsite
  rcases site with _ | _ | st0 | ⟨st0, gen⟩ | a0 | st0 | st0 | ⟨st0, j⟩ | ⟨st0, j⟩ | ⟨st0, j⟩ |
    st0 | ⟨st0, fin⟩ | st0 | st0 | st0 | ⟨st0, j⟩ | ⟨st0, j⟩ | ⟨st0, j, hh, el⟩ | st0 | st0 |
    _ | _ | _
  all_goals try exact False.elim hsite
  all_goals (try fin_cases st0)
  all_goals (try fin_cases a0)
  all_goals (try cases gen)
  all_goals (try cases fin)
  all_goals simp only at hk
  all_goals simp only [Site.pc] at hpc
  all_goals subst hpc
  all_goals repeat' (first | (obtain rfl := hk) | (obtain ⟨_, hk⟩ := hk))
  all_goals (try simp only [next, nextItem, afterTrip] at hn)
  all_goals (try simp only [Site.inTrip] at htr hs0 ⊢)
  all_goals repeat' (first | split_ifs at hn | split at hn)
  all_goals (try simp only [Option.some.injEq, reduceCtorEq] at hn)
  all_goals (try subst hn)
  all_goals (try simp only [Nat.mul_add])
  all_goals simp [isVote, votePos] at htr hs0 ⊢
  all_goals (try omega)

theorem step_voteN {L : Launch} {g : Nat} {d d' : D} {e : Event}
    {es : List Event} (hT : 1 ≤ trips L) (hi : Inv L g d) (hev : Ev L g d e)
    (hn : next L g d e = some (some d'))
    (h : es.countP isVote = 2 * (trips L - 1) * d.i + votePos L 0 d + votePos L 1 d) :
    (es ++ [e]).countP isVote = 2 * (trips L - 1) * d'.i + votePos L 0 d' + votePos L 1 d' := by
  cases hs : d.site
  all_goals first
    | exact step_voteN_g0 hT hi hev hn h (by rw [hs]; trivial)
    | exact step_voteN_g1 hT hi hev hn h (by rw [hs]; trivial)
    | exact step_voteN_g2 hT hi hev hn h (by rw [hs]; trivial)
    | exact step_voteN_g3 hT hi hev hn h (by rw [hs]; trivial)

end
end PTX.Kernels.FlashAttn4Fwd.Proof.Correction


-- ===== from CorrectionCountsTcColl =====
/-! # `Counts`: the warp-collective `tcgen05` events

A rescale (a vote with a nonzero ballot) is followed by twenty-five warp-collective `tcgen05`
events (per chunk a load, its wait and a store; then the wait for the stores), and each stage of
an item's final part by sixteen (per chunk a load and its wait). -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof.Correction
open PTX PTX.Proof PTX.Flow PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section

theorem step_tcColl {L : Launch} {g : Nat} {d d' : D} {e : Event}
    {es : List Event} (_hT : 1 ≤ trips L) (hi : Inv L g d) (hev : Ev L g d e)
    (hn : next L g d e = some (some d'))
    (h : es.countP isTcColl + tcLack d = 25 * es.countP isNzVote + 32 * d.i + finTc d) :
    (es ++ [e]).countP isTcColl + tcLack d' =
      25 * (es ++ [e]).countP isNzVote + 32 * d'.i + finTc d' := by
  simp only [List.countP_append] at h ⊢
  obtain ⟨hpc, hk⟩ := hev
  rcases e with ⟨epc, ek⟩
  obtain ⟨site, i, t, aw, a, o⟩ := d
  have htr := hi.trip
  have hs0 := hi.start
  simp only at htr hs0
  rcases site with _ | _ | st0 | ⟨st0, gen⟩ | a0 | st0 | st0 | ⟨st0, j⟩ | ⟨st0, j⟩ | ⟨st0, j⟩ |
    st0 | ⟨st0, fin⟩ | st0 | st0 | st0 | ⟨st0, j⟩ | ⟨st0, j⟩ | ⟨st0, j, hh, el⟩ | st0 | st0 |
    _ | _ | _
  all_goals (try fin_cases st0)
  all_goals (try fin_cases a0)
  all_goals (try cases gen)
  all_goals (try cases fin)
  all_goals simp only at hk
  all_goals simp only [Site.pc] at hpc
  all_goals subst hpc
  all_goals repeat' (first | (obtain rfl := hk) | (obtain ⟨_, hk⟩ := hk))
  all_goals simp only [next, nextItem, afterTrip] at hn
  all_goals repeat' (first | split_ifs at hn | split at hn)
  all_goals (try simp only [Option.some.injEq, reduceCtorEq] at hn)
  all_goals (try subst hn)
  all_goals simp [Site.inTrip, Nat.mul_add, isTcColl, isNzVote, tcLack, finTc] at htr hs0 h ⊢
  all_goals (first | omega | (split_ifs <;> omega) | (simp_all; done) | (simp_all; omega))
end
end PTX.Kernels.FlashAttn4Fwd.Proof.Correction


-- ===== from CorrectionCountsDataChunk =====
/-! # `Counts`: the data of the final part, the chunks

Which step leads into a site of the chunk conjuncts: a final chunk's wait follows its load (which
sets the chunk's values), its stores follow the wait (which checks the products) or an earlier
store; every other step keeps the values and the item (`pre_finChunk`, `pre_fst`). The tactic
`corr_cases` splits a step on the site and the transition. -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof.Correction
open PTX PTX.Proof PTX.Flow PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section

theorem snoc_take {es : List Event} {e : Event} {r : Nat} (h : r ≤ es.length) :
    (es ++ [e]).take r = es.take r := List.take_append_of_le_length h

theorem snoc_get {es : List Event} {e : Event} {r : Nat} (h : r < es.length) :
    (es ++ [e])[r]? = es[r]? := List.getElem?_append_left h

theorem snoc_last {es : List Event} {e : Event} : (es ++ [e])[es.length]? = some e := by simp

/-- Split a step on the site and the transition. -/
syntax "corr_cases" ident : tactic
set_option hygiene false in
macro_rules
  | `(tactic| corr_cases $hn) => `(tactic| (
      rcases site with _ | _ | st0 | ⟨st0, gen⟩ | a0 | st0 | st0 | ⟨st0, j0⟩ | ⟨st0, j0⟩ |
        ⟨st0, j0⟩ | st0 | ⟨st0, fin⟩ | st0 | st0 | st0 | ⟨st0, j0⟩ | ⟨st0, j0⟩ |
        ⟨st0, j0, h0, el0⟩ | st0 | st0 | _ | _ | _
      all_goals (try fin_cases st0)
      all_goals (try fin_cases a0)
      all_goals (try cases gen)
      all_goals (try cases fin)
      all_goals simp only [next, nextItem, afterTrip] at $hn:ident
      all_goals repeat' (first | split_ifs at $hn:ident | split at $hn:ident)
      all_goals (try simp only [Option.some.injEq, reduceCtorEq] at $hn:ident)
      all_goals (try subst $hn:ident)))

theorem pre_finChunk {L : Launch} {g : Nat} {d d' : D} {e : Event}
    (hn : next L g d e = some (some d')) {st : Fin 2} {j : Fin 8} (h : finChunk d' st j) :
    ((d.site = .fld st j ∧ ∃ a, e.kind = .tc (.ld a d'.o .s32x32b)) ∨
      (finChunk d st j ∧ d'.o = d.o)) ∧
      d'.i = d.i := by
  obtain ⟨site, i, t, aw, a, o⟩ := d
  unfold finChunk at h ⊢
  corr_cases hn
  all_goals (try (simp at h; done))
  all_goals first
    | (exfalso; simp_all; done)
    | simp_all

theorem pre_fst {L : Launch} {g : Nat} {d d' : D} {e : Event}
    (hn : next L g d e = some (some d')) {st : Fin 2} {j : Fin 8} {h : Fin 2} {el : Fin 4}
    (hs : d'.site = .fst st j h el) :
    ((d.site = .fldW st j ∧ finOk d.o (fcPair d) = true) ∨ ∃ h' el', d.site = .fst st j h' el') ∧
      d'.o = d.o ∧ d'.aw = d.aw := by
  obtain ⟨site, i, t, aw, a, o⟩ := d
  corr_cases hn
  all_goals (try (simp at hs; done))
  all_goals first
    | (exfalso; simp_all; done)
    | simp_all


theorem pre_fenced {L : Launch} {g : Nat} {d d' : D} {e : Event}
    (hn : next L g d e = some (some d')) (st : Fin 2) :
    (d'.site = .oFree st true → d.site = .fence st) ∧
      (d'.site = .staged st → d.site = .oFree st true) := by
  obtain ⟨site, i, t, aw, a, o⟩ := d
  corr_cases hn
  all_goals simp_all

end
end PTX.Kernels.FlashAttn4Fwd.Proof.Correction


-- ===== from CorrectionCountsDataNz =====
/-! # `Counts`: the ballot of a running rescale

A site of a rescale (one with warp-collective `tcgen05` events still to come) follows a vote
with a nonzero ballot (`pre_rsNz`), and its steps make no ballot event (`rs_not_vote`): the last
ballot event before such a site is nonzero (`step_rsNz`). -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof.Correction
open PTX PTX.Proof PTX.Flow PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section

theorem pre_rsNz {L : Launch} {g : Nat} {d d' : D} {e : Event}
    (hn : next L g d e = some (some d')) (h : 0 < tcLack d') :
    (∃ st, d.site = .vote st ∧ ∃ m a b, e.kind = .vote m a b ∧ b ≠ 0) ∨ 0 < tcLack d := by
  obtain ⟨site, i, t, aw, a, o⟩ := d
  corr_cases hn
  all_goals (try (simp [tcLack] at h; done))
  all_goals (try (right; simp [tcLack]; omega))
  all_goals simp_all

theorem rs_not_vote {L : Launch} {g : Nat} {d : D} {e : Event} (h : 0 < tcLack d)
    (hev : Ev L g d e) : isVote e = false := by
  obtain ⟨-, hk⟩ := hev
  obtain ⟨pc, k⟩ := e
  obtain ⟨site, i, t, aw, a, o⟩ := d
  cases site <;> simp only [tcLack, Nat.lt_irrefl] at h <;> simp only at hk
  all_goals first
    | (obtain ⟨_, hk⟩ := hk; subst hk; rfl)
    | (subst hk; rfl)

theorem step_rsNz {L : Launch} {g : Nat} {d d' : D} {e : Event} {es : List Event}
    (hev : Ev L g d e) (hn : next L g d e = some (some d'))
    (h : 0 < tcLack d → ∃ v < es.length, ∃ pc m a b, es[v]? = some ⟨pc, .vote m a b⟩ ∧ b ≠ 0 ∧
      (es.take v).countP isVote + 1 = es.countP isVote) :
    0 < tcLack d' → ∃ v < (es ++ [e]).length, ∃ pc m a b,
      (es ++ [e])[v]? = some ⟨pc, .vote m a b⟩ ∧ b ≠ 0 ∧
      ((es ++ [e]).take v).countP isVote + 1 = (es ++ [e]).countP isVote := by
  intro h'
  rcases pre_rsNz hn h' with ⟨st, -, m, a, b, hk, hb⟩ | hl
  · refine ⟨es.length, by simp, e.pc, m, a, b, ?_, hb, ?_⟩
    · rw [snoc_last]
      obtain ⟨epc, ek⟩ := e
      simp only at hk ⊢
      rw [hk]
    · rw [snoc_take le_rfl, List.take_length, List.countP_append]
      obtain ⟨epc, ek⟩ := e
      simp only at hk
      subst hk
      simp [isVote]
  · obtain ⟨v, hv, pc, m, a, b, hg, hb, hc⟩ := h hl
    refine ⟨v, by simp; omega, pc, m, a, b, by rw [snoc_get hv, hg], hb, ?_⟩
    rw [snoc_take hv.le, List.countP_append, hc]
    simp [rs_not_vote hl hev]

end
end PTX.Kernels.FlashAttn4Fwd.Proof.Correction


-- ===== from CorrectionCountsDataStat0 =====
/-! # `Counts`: the data of the final part, stage 0, the statistics word

The credit of the load of `l` follows that load (which sets the word); the sites after it follow
the credit (which sets `1 / l'`) or each other; every other step keeps the word, its reading and
the item (`pre_finStat`; the reading: `CorrectionCountsDataRecip`). -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof.Correction
open PTX PTX.Proof PTX.Flow PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section

theorem pre_finStat0 {L : Launch} {g : Nat} {d d' : D} {e : Event}
    (hn : next L g d e = some (some d')) {st : Fin 2} (hst : st = 0) (h : finStat d' st) :
    ((d.site = .ldL st ∧ ∃ ac bs, e.kind = .rd ac bs ∧ rebuild 3 bs = .ok d'.aw) ∨
      (finStat d st ∧ d'.aw = d.aw)) ∧ d'.i = d.i := by
  obtain ⟨site, i, t, aw, a, o⟩ := d
  unfold finStat finRecip finChunk at h ⊢
  subst hst
  corr_cases hn
  all_goals (try (simp at h; done))
  all_goals simp_all


end
end PTX.Kernels.FlashAttn4Fwd.Proof.Correction


-- ===== from CorrectionCountsDataStat1 =====
/-! # `Counts`: the data of the final part, stage 1, the statistics word

The credit of the load of `l` follows that load (which sets the word); the sites after it follow
the credit (which sets `1 / l'`) or each other; every other step keeps the word, its reading and
the item (`pre_finStat`; the reading: `CorrectionCountsDataRecip`). -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof.Correction
open PTX PTX.Proof PTX.Flow PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section

theorem pre_finStat1 {L : Launch} {g : Nat} {d d' : D} {e : Event}
    (hn : next L g d e = some (some d')) {st : Fin 2} (hst : st = 1) (h : finStat d' st) :
    ((d.site = .ldL st ∧ ∃ ac bs, e.kind = .rd ac bs ∧ rebuild 3 bs = .ok d'.aw) ∨
      (finStat d st ∧ d'.aw = d.aw)) ∧ d'.i = d.i := by
  obtain ⟨site, i, t, aw, a, o⟩ := d
  unfold finStat finRecip finChunk at h ⊢
  subst hst
  corr_cases hn
  all_goals (try (simp at h; done))
  all_goals simp_all


end
end PTX.Kernels.FlashAttn4Fwd.Proof.Correction


-- ===== from CorrectionCountsDataStat =====
/-! # `Counts`: the data of the final part, the statistics word

The credit of the load of `l` follows that load (which sets the word); the sites after it follow
the credit (which sets `1 / l'`) or each other; every other step keeps the word, its reading and
the item (`pre_finStat`; the reading: `CorrectionCountsDataRecip`). -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof.Correction
open PTX PTX.Proof PTX.Flow PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section

theorem pre_finStat {L : Launch} {g : Nat} {d d' : D} {e : Event}
    (hn : next L g d e = some (some d')) {st : Fin 2} (h : finStat d' st) :
    ((d.site = .ldL st ∧ ∃ ac bs, e.kind = .rd ac bs ∧ rebuild 3 bs = .ok d'.aw) ∨
      (finStat d st ∧ d'.aw = d.aw)) ∧ d'.i = d.i := by
  rcases (show st = 0 ∨ st = 1 by omega) with hst | hst
  · exact pre_finStat0 hn hst h
  · exact pre_finStat1 hn hst h

end
end PTX.Kernels.FlashAttn4Fwd.Proof.Correction


-- ===== from CorrectionCountsDataWrote =====
/-! # `Counts`: the data of the final part, the staging stores

A staging store is done before the sites after its step, and every step into such a site keeps
the item (`pre_wDone`). -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof.Correction
open PTX PTX.Proof PTX.Flow PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section

theorem pre_wDone {L : Launch} {g : Nat} {d d' : D} {e : Event}
    (hn : next L g d e = some (some d')) {st : Fin 2} {j : Fin 8} {h : Fin 2} {el : Fin 4}
    (hw : wDone d' st j h el) :
    (d.site = .fst st j h el ∨ wDone d st j h el) ∧ d'.i = d.i := by
  obtain ⟨site, i, t, aw, a, o⟩ := d
  unfold wDone at hw ⊢
  corr_cases hn
  all_goals (try (simp at hw; done))
  all_goals simp only [Fin.ext_iff, Site.fst.injEq, and_true] at hw ⊢
  all_goals omega

end
end PTX.Kernels.FlashAttn4Fwd.Proof.Correction


-- ===== from CorrectionCountsDataRecip0 =====
/-! # `Counts`: the data of the final part, stage 0, the reading of the statistics word

The credit of the load of `l` follows that load (which sets the word); the sites after it follow
the credit (which sets `1 / l'`) or each other; every other step keeps the word, its reading and
the item (`pre_finRecip`).
-/

namespace PTX.Kernels.FlashAttn4Fwd.Proof.Correction
open PTX PTX.Proof PTX.Flow PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section

theorem pre_finRecip0 {L : Launch} {g : Nat} {d d' : D} {e : Event}
    (hn : next L g d e = some (some d')) {st : Fin 2} (hst : st = 0) (h : finRecip d' st) :
    ((((st.val = 0 ∧ d.site = .credit 4) ∨ (st.val = 1 ∧ d.site = .credit 5)) ∧
      ∃ r, recipE d.aw = .ok r ∧ d'.a = rd32 r) ∨
      (finRecip d st ∧ d'.a = d.a)) ∧ d'.aw = d.aw := by
  obtain ⟨site, i, t, aw, a, o⟩ := d
  unfold finRecip finChunk at h ⊢
  subst hst
  corr_cases hn
  all_goals (try (simp at h; done))
  all_goals simp_all


end
end PTX.Kernels.FlashAttn4Fwd.Proof.Correction


-- ===== from CorrectionCountsDataRecip1 =====
/-! # `Counts`: the data of the final part, stage 1, the reading of the statistics word

The credit of the load of `l` follows that load (which sets the word); the sites after it follow
the credit (which sets `1 / l'`) or each other; every other step keeps the word, its reading and
the item (`pre_finRecip`).
-/

namespace PTX.Kernels.FlashAttn4Fwd.Proof.Correction
open PTX PTX.Proof PTX.Flow PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section

theorem pre_finRecip1 {L : Launch} {g : Nat} {d d' : D} {e : Event}
    (hn : next L g d e = some (some d')) {st : Fin 2} (hst : st = 1) (h : finRecip d' st) :
    ((((st.val = 0 ∧ d.site = .credit 4) ∨ (st.val = 1 ∧ d.site = .credit 5)) ∧
      ∃ r, recipE d.aw = .ok r ∧ d'.a = rd32 r) ∨
      (finRecip d st ∧ d'.a = d.a)) ∧ d'.aw = d.aw := by
  obtain ⟨site, i, t, aw, a, o⟩ := d
  unfold finRecip finChunk at h ⊢
  subst hst
  corr_cases hn
  all_goals (try (simp at h; done))
  all_goals simp_all


end
end PTX.Kernels.FlashAttn4Fwd.Proof.Correction


-- ===== from CorrectionCountsDataRecip =====
/-! # `Counts`: the data of the final part, the reading of the statistics word

The credit of the load of `l` follows that load (which sets the word); the sites after it follow
the credit (which sets `1 / l'`) or each other; every other step keeps the word, its reading and
the item (`pre_finRecip`).
-/

namespace PTX.Kernels.FlashAttn4Fwd.Proof.Correction
open PTX PTX.Proof PTX.Flow PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section

theorem pre_finRecip {L : Launch} {g : Nat} {d d' : D} {e : Event}
    (hn : next L g d e = some (some d')) {st : Fin 2} (h : finRecip d' st) :
    ((((st.val = 0 ∧ d.site = .credit 4) ∨ (st.val = 1 ∧ d.site = .credit 5)) ∧
      ∃ r, recipE d.aw = .ok r ∧ d'.a = rd32 r) ∨
      (finRecip d st ∧ d'.a = d.a)) ∧ d'.aw = d.aw := by
  rcases (show st = 0 ∨ st = 1 by omega) with hst | hst
  · exact pre_finRecip0 hn hst h
  · exact pre_finRecip1 hn hst h

end
end PTX.Kernels.FlashAttn4Fwd.Proof.Correction


-- ===== from CorrectionCountsDataTrip0 =====
/-! # `Counts`: the data of a trip, stage 0

A rescale chunk's wait follows its load (which sets the chunk's values) and its store the wait
(`pre_rsChunk0`); the vote follows the load of `α` (which sets the word) and the rescale's sites
follow the vote or each other (`pre_rsSite0`); every such step keeps the item and the trip. -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof.Correction
open PTX PTX.Proof PTX.Flow PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section

theorem pre_rsChunk0 {L : Launch} {g : Nat} {d d' : D} {e : Event}
    (hn : next L g d e = some (some d')) {st : Fin 2} (hst : st = 0) {j : Fin 8}
    (h : rsChunk d' st j) :
    ((d.site = .rld st j ∧ ∃ a, e.kind = .tc (.ld a d'.o .s32x32b)) ∨
      (rsChunk d st j ∧ d'.o = d.o)) ∧
      d'.i = d.i ∧ d'.t = d.t := by
  obtain ⟨site, i, t, aw, a, o⟩ := d
  unfold rsChunk at h ⊢
  subst hst
  corr_cases hn
  all_goals (try (simp at h; done))
  all_goals simp_all

theorem pre_rsSite0 {L : Launch} {g : Nat} {d d' : D} {e : Event}
    (hn : next L g d e = some (some d')) {st : Fin 2} (hst : st = 0) (h : rsSite d' st) :
    ((d.site = .ldA st ∧ ∃ ac bs, e.kind = .rd ac bs ∧ rebuild 3 bs = .ok d'.aw) ∨
      (rsSite d st ∧ d'.aw = d.aw)) ∧ d'.i = d.i ∧ d'.t = d.t := by
  obtain ⟨site, i, t, aw, a, o⟩ := d
  unfold rsSite rsChunk at h ⊢
  subst hst
  corr_cases hn
  all_goals (try (simp at h; done))
  all_goals simp_all

end
end PTX.Kernels.FlashAttn4Fwd.Proof.Correction


-- ===== from CorrectionCountsDataTrip1 =====
/-! # `Counts`: the data of a trip, stage 1

A rescale chunk's wait follows its load (which sets the chunk's values) and its store the wait
(`pre_rsChunk1`); the vote follows the load of `α` (which sets the word) and the rescale's sites
follow the vote or each other (`pre_rsSite1`); every such step keeps the item and the trip. -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof.Correction
open PTX PTX.Proof PTX.Flow PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section

theorem pre_rsChunk1 {L : Launch} {g : Nat} {d d' : D} {e : Event}
    (hn : next L g d e = some (some d')) {st : Fin 2} (hst : st = 1) {j : Fin 8}
    (h : rsChunk d' st j) :
    ((d.site = .rld st j ∧ ∃ a, e.kind = .tc (.ld a d'.o .s32x32b)) ∨
      (rsChunk d st j ∧ d'.o = d.o)) ∧
      d'.i = d.i ∧ d'.t = d.t := by
  obtain ⟨site, i, t, aw, a, o⟩ := d
  unfold rsChunk at h ⊢
  subst hst
  corr_cases hn
  all_goals (try (simp at h; done))
  all_goals simp_all

theorem pre_rsSite1 {L : Launch} {g : Nat} {d d' : D} {e : Event}
    (hn : next L g d e = some (some d')) {st : Fin 2} (hst : st = 1) (h : rsSite d' st) :
    ((d.site = .ldA st ∧ ∃ ac bs, e.kind = .rd ac bs ∧ rebuild 3 bs = .ok d'.aw) ∨
      (rsSite d st ∧ d'.aw = d.aw)) ∧ d'.i = d.i ∧ d'.t = d.t := by
  obtain ⟨site, i, t, aw, a, o⟩ := d
  unfold rsSite rsChunk at h ⊢
  subst hst
  corr_cases hn
  all_goals (try (simp at h; done))
  all_goals simp_all

end
end PTX.Kernels.FlashAttn4Fwd.Proof.Correction


-- ===== from CorrectionCountsDataVote0 =====
/-! # `Counts`: the data of a trip's rescale, stage 0

A rescale's store of chunk `j` is done before the sites after its step (`pre_rsStored0`); the
sites after the vote follow the vote (to the first chunk's load when the ballot is not zero, to
the O-free arrival otherwise) or each other, the O-free arrival after the rescale's wait
(`pre_rsAfterVote0`); every such step keeps the item, the trip, the word and its reading. -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof.Correction
open PTX PTX.Proof PTX.Flow PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section

theorem pre_rsStored0 {L : Launch} {g : Nat} {d d' : D} {e : Event}
    (hn : next L g d e = some (some d')) {st : Fin 2} (hst : st = 0) {j : Fin 8}
    (h : rsStored d' st j) :
    (d.site = .rst st j ∨ rsStored d st j) ∧ d'.i = d.i ∧ d'.t = d.t := by
  obtain ⟨site, i, t, aw, a, o⟩ := d
  unfold rsStored at h ⊢
  subst hst
  corr_cases hn
  all_goals (try (simp at h; done))
  all_goals simp only [Fin.ext_iff, Site.rst.injEq, and_true] at h ⊢
  all_goals omega

theorem pre_rsAfterVote0 {L : Launch} {g : Nat} {d d' : D} {e : Event}
    (hn : next L g d e = some (some d')) {st : Fin 2} (hst : st = 0) (h : rsAfterVote d' st) :
    ((d.site = .vote st ∧ ∃ m a b, e.kind = .vote m a b ∧
        ((d'.site = .rld st 0 ∧ b ≠ 0) ∨ (d'.site = .oFree st false ∧ b = 0))) ∨
      (rsAfterVote d st ∧ (d'.site = .oFree st false → d.site = .rwait st))) ∧
      d'.i = d.i ∧ d'.t = d.t ∧ d'.aw = d.aw ∧ d'.a = d.a := by
  obtain ⟨site, i, t, aw, a, o⟩ := d
  unfold rsAfterVote at h ⊢
  subst hst
  corr_cases hn
  all_goals (try (simp at h; done))
  all_goals simp_all

end
end PTX.Kernels.FlashAttn4Fwd.Proof.Correction


-- ===== from CorrectionCountsDataVote1 =====
/-! # `Counts`: the data of a trip's rescale, stage 1

A rescale's store of chunk `j` is done before the sites after its step (`pre_rsStored1`); the
sites after the vote follow the vote (to the first chunk's load when the ballot is not zero, to
the O-free arrival otherwise) or each other, the O-free arrival after the rescale's wait
(`pre_rsAfterVote1`); every such step keeps the item, the trip, the word and its reading. -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof.Correction
open PTX PTX.Proof PTX.Flow PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section

theorem pre_rsStored1 {L : Launch} {g : Nat} {d d' : D} {e : Event}
    (hn : next L g d e = some (some d')) {st : Fin 2} (hst : st = 1) {j : Fin 8}
    (h : rsStored d' st j) :
    (d.site = .rst st j ∨ rsStored d st j) ∧ d'.i = d.i ∧ d'.t = d.t := by
  obtain ⟨site, i, t, aw, a, o⟩ := d
  unfold rsStored at h ⊢
  subst hst
  corr_cases hn
  all_goals (try (simp at h; done))
  all_goals simp only [Fin.ext_iff, Site.rst.injEq, and_true] at h ⊢
  all_goals omega

theorem pre_rsAfterVote1 {L : Launch} {g : Nat} {d d' : D} {e : Event}
    (hn : next L g d e = some (some d')) {st : Fin 2} (hst : st = 1) (h : rsAfterVote d' st) :
    ((d.site = .vote st ∧ ∃ m a b, e.kind = .vote m a b ∧
        ((d'.site = .rld st 0 ∧ b ≠ 0) ∨ (d'.site = .oFree st false ∧ b = 0))) ∨
      (rsAfterVote d st ∧ (d'.site = .oFree st false → d.site = .rwait st))) ∧
      d'.i = d.i ∧ d'.t = d.t ∧ d'.aw = d.aw ∧ d'.a = d.a := by
  obtain ⟨site, i, t, aw, a, o⟩ := d
  unfold rsAfterVote at h ⊢
  subst hst
  corr_cases hn
  all_goals (try (simp at h; done))
  all_goals simp_all

end
end PTX.Kernels.FlashAttn4Fwd.Proof.Correction


-- ===== from CorrectionCountsData =====
/-! # `Counts`: the steps of the data of the final part

From the steps leading into each conjunct's sites (`pre_*`): a new event is the last of the
prefix, an old one keeps its index and its counts (`step_finLd`, `step_finOk`, `step_finSt`,
`step_finA`, `step_wrote`, `step_fenced`, `step_rsLd`, `step_rsSt`, `step_rsWrote`,
`step_rsVote`). -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof.Correction
open PTX PTX.Proof PTX.Flow PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section

/-! ### The steps -/

variable {L : Launch} {g : Nat} {d d' : D} {e : Event} {es : List Event}

theorem step_finLd (hev : Ev L g d e) (hn : next L g d e = some (some d'))
    (hc : Counts L g d es) :
    ∀ st j, finChunk d' st j → ∃ r < (es ++ [e]).length, ∃ pc,
      (es ++ [e])[r]? =
        some ⟨pc, .tc (.ld (tmem L g (256 + 128 * st.val + 16 * j.val)) d'.o .s32x32b)⟩ ∧
      arrivals (leadLoc L g (144 + 8 * st.val)) ((es ++ [e]).take r) =
        trips L * d'.i + trips L := by
  intro st j hf
  obtain ⟨hp | ⟨hold, ho⟩, hi⟩ := pre_finChunk hn hf
  · obtain ⟨hs, a, hk⟩ := hp
    obtain ⟨hpc, hk'⟩ := hev
    rw [hs] at hk'
    obtain ⟨vals, hv⟩ := hk'
    rw [hk] at hv
    injection hv with hv1
    injection hv1 with ha hvals
    refine ⟨es.length, by simp, e.pc, ?_, ?_⟩
    · rw [snoc_last]
      obtain ⟨epc, ek⟩ := e
      simp only at hk ⊢
      rw [hk, ha]
    · rw [snoc_take le_rfl, List.take_length, hc.free st.val st.isLt, hi]
      obtain ⟨site, i, t, aw, aa, o⟩ := d
      simp only at hs
      subst hs
      fin_cases st <;> simp [freePos]
  · obtain ⟨r, hr, pc, hget, hcnt⟩ := hc.finLd st j hold
    refine ⟨r, by simp; omega, pc, by rw [snoc_get hr, hget, ho], ?_⟩
    rw [snoc_take hr.le, hcnt, hi]

theorem step_finOk (hn : next L g d e = some (some d')) (hc : Counts L g d es) :
    ∀ st j h el, d'.site = .fst st j h el → finOk d'.o (fcPair d') = true := by
  intro st j h el hs
  obtain ⟨hp, ho, haw⟩ := pre_fst hn hs
  have hfc : fcPair d' = fcPair d := by simp only [fcPair, haw]
  rw [ho, hfc]
  rcases hp with ⟨-, hok⟩ | ⟨h', el', hs'⟩
  · exact hok
  · exact hc.finOk st j h' el' hs'

theorem step_finSt (hev : Ev L g d e) (hn : next L g d e = some (some d'))
    (hc : Counts L g d es) :
    ∀ st, finStat d' st → ∃ r < (es ++ [e]).length, ∃ pc ac bs,
      (es ++ [e])[r]? = some ⟨pc, .rd ac bs⟩ ∧
      ac.loc = ownLoc L g (332 + 512 * st.val + 4 * rowOf L g) ∧ rebuild 3 bs = .ok d'.aw ∧
      barEvents (kOf L g + 3 + 4 * st.val) 64 .sync ((es ++ [e]).take r) =
        (trips L + 1) * d'.i + trips L + 1 := by
  intro st hf
  obtain ⟨hp | ⟨hold, haw⟩, hi⟩ := pre_finStat hn hf
  · obtain ⟨hs, ac, bs, hk, hv⟩ := hp
    obtain ⟨hpc, hk'⟩ := hev
    rw [hs] at hk'
    obtain ⟨ac', bs', hk2, hloc⟩ := hk'
    rw [hk] at hk2
    injection hk2 with h1 h2
    subst h1 h2
    refine ⟨es.length, by simp, e.pc, ac, bs, ?_, hloc, hv, ?_⟩
    · rw [snoc_last]
      obtain ⟨epc, ek⟩ := e
      simp only at hk ⊢
      rw [hk]
    · rw [snoc_take le_rfl, List.take_length, hc.sync st.val st.isLt, hi]
      obtain ⟨site, i, t, aw, aa, o⟩ := d
      simp only at hs
      subst hs
      fin_cases st <;> simp [syncPos] <;> ring
  · obtain ⟨r, hr, pc, ac, bs, hget, hloc, hv, hcnt⟩ := hc.finSt st hold
    exact ⟨r, by simp; omega, pc, ac, bs, by rw [snoc_get hr, hget], hloc, by rw [haw]; exact hv,
      by rw [snoc_take hr.le, hcnt, hi]⟩

theorem step_finA (hn : next L g d e = some (some d')) (hc : Counts L g d es) :
    ∀ st, finRecip d' st → ∃ r, recipE d'.aw = .ok r ∧ d'.a = rd32 r := by
  intro st hf
  obtain ⟨⟨-, x, hx, ha⟩ | ⟨hold, ha⟩, haw⟩ := pre_finRecip hn hf
  · exact ⟨x, by rw [haw]; exact hx, ha⟩
  · obtain ⟨x, hx, ha'⟩ := hc.finA st hold
    exact ⟨x, by rw [haw]; exact hx, by rw [ha]; exact ha'⟩

theorem step_wrote (hw : WrAt L g d e) (hev : Ev L g d e) (hn : next L g d e = some (some d'))
    (hc : Counts L g d es) :
    ∀ st j h el, wDone d' st j h el → ∃ r < (es ++ [e]).length, ∃ pc ac bs,
      (es ++ [e])[r]? = some ⟨pc, .wr ac bs⟩ ∧ ac.loc = fstLoc L g st j h el ∧ ac.size = 4 ∧
      arrivals (ownLoc L g (256 + 8 * st.val)) ((es ++ [e]).take r) = d'.i := by
  intro st j h el hd
  obtain ⟨hs | hold, hi⟩ := pre_wDone hn hd
  · obtain ⟨hpc, hk⟩ := hev
    rw [hs] at hk
    obtain ⟨ac, bs, hk⟩ := hk
    obtain ⟨hloc, hsz⟩ := hw st j h el hs ac bs hk
    refine ⟨es.length, by simp, e.pc, ac, bs, ?_, hloc, hsz, ?_⟩
    · rw [snoc_last]
      obtain ⟨epc, ek⟩ := e
      simp only at hk ⊢
      rw [hk]
    · rw [snoc_take le_rfl, List.take_length, hc.staged st.val st.isLt, hi]
      obtain ⟨site, i, t, aw, aa, o⟩ := d
      simp only at hs
      subst hs
      fin_cases st <;> simp [stagedPos]
  · obtain ⟨r, hr, pc, ac, bs, hget, hloc, hsz, hcnt⟩ := hc.wrote st j h el hold
    exact ⟨r, by simp; omega, pc, ac, bs, by rw [snoc_get hr, hget], hloc, hsz,
      by rw [snoc_take hr.le, hcnt, hi]⟩

theorem step_fenced (hev : Ev L g d e) (hn : next L g d e = some (some d'))
    (hc : Counts L g d es) : ∀ st : Fin 2,
    (d'.site = .oFree st true → ∃ pc, (es ++ [e])[(es ++ [e]).length - 1]? =
      some ⟨pc, .fenceProxy (.async (some (.shared .cta))) none⟩) ∧
    (d'.site = .staged st → ∃ pc pc' rel sc,
      (es ++ [e])[(es ++ [e]).length - 2]? =
        some ⟨pc, .fenceProxy (.async (some (.shared .cta))) none⟩ ∧
      (es ++ [e])[(es ++ [e]).length - 1]? =
        some ⟨pc', .arrive (leadLoc L g (144 + 8 * st.val)) 0 1 rel sc⟩) := by
  intro st
  obtain ⟨h1, h2⟩ := pre_fenced hn st
  obtain ⟨hpc, hk⟩ := hev
  refine ⟨fun hs => ?_, fun hs => ?_⟩
  · have hd := h1 hs
    rw [hd] at hk
    refine ⟨e.pc, ?_⟩
    simp only [List.length_append, List.length_singleton, Nat.add_sub_cancel]
    rw [snoc_last]
    obtain ⟨epc, ek⟩ := e
    simp only at hk ⊢
    rw [hk]
  · have hd := h2 hs
    rw [hd] at hk
    obtain ⟨rel, sc, hk⟩ := hk
    obtain ⟨pc, hf⟩ := (hc.fenced st).1 hd
    have hl : 1 ≤ es.length := by
      by_contra h0
      simp only [not_le, Nat.lt_one_iff, List.length_eq_zero_iff] at h0
      subst h0
      simp at hf
    refine ⟨pc, e.pc, rel, sc, ?_, ?_⟩
    · simp only [List.length_append, List.length_singleton]
      rw [show es.length + 1 - 2 = es.length - 1 by omega, snoc_get (by omega), hf]
    · simp only [List.length_append, List.length_singleton, Nat.add_sub_cancel]
      rw [snoc_last]
      obtain ⟨epc, ek⟩ := e
      simp only at hk ⊢
      rw [hk]

theorem pre_rsChunk (hn : next L g d e = some (some d')) {st : Fin 2} {j : Fin 8}
    (h : rsChunk d' st j) :
    ((d.site = .rld st j ∧ ∃ a, e.kind = .tc (.ld a d'.o .s32x32b)) ∨
      (rsChunk d st j ∧ d'.o = d.o)) ∧
      d'.i = d.i ∧ d'.t = d.t := by
  rcases (show st = 0 ∨ st = 1 by omega) with hst | hst
  · exact pre_rsChunk0 hn hst h
  · exact pre_rsChunk1 hn hst h

theorem pre_rsSite (hn : next L g d e = some (some d')) {st : Fin 2} (h : rsSite d' st) :
    ((d.site = .ldA st ∧ ∃ ac bs, e.kind = .rd ac bs ∧ rebuild 3 bs = .ok d'.aw) ∨
      (rsSite d st ∧ d'.aw = d.aw)) ∧ d'.i = d.i ∧ d'.t = d.t := by
  rcases (show st = 0 ∨ st = 1 by omega) with hst | hst
  · exact pre_rsSite0 hn hst h
  · exact pre_rsSite1 hn hst h

theorem step_rsLd (hev : Ev L g d e) (hn : next L g d e = some (some d'))
    (hc : Counts L g d es) :
    ∀ st j, rsChunk d' st j → ∃ r < (es ++ [e]).length, ∃ pc,
      (es ++ [e])[r]? =
        some ⟨pc, .tc (.ld (tmem L g (256 + 128 * st.val + 16 * j.val)) d'.o .s32x32b)⟩ ∧
      arrivals (leadLoc L g (144 + 8 * st.val)) ((es ++ [e]).take r) =
        trips L * d'.i + (1 + d'.t) := by
  intro st j hf
  obtain ⟨hp | ⟨hold, ho⟩, hi, htt⟩ := pre_rsChunk hn hf
  · obtain ⟨hs, a, hk⟩ := hp
    obtain ⟨hpc, hk'⟩ := hev
    rw [hs] at hk'
    obtain ⟨vals, hv⟩ := hk'
    rw [hk] at hv
    injection hv with hv1
    injection hv1 with ha hvals
    refine ⟨es.length, by simp, e.pc, ?_, ?_⟩
    · rw [snoc_last]
      obtain ⟨epc, ek⟩ := e
      simp only at hk ⊢
      rw [hk, ha]
    · rw [snoc_take le_rfl, List.take_length, hc.free st.val st.isLt, hi, htt]
      obtain ⟨site, i, t, aw, aa, o⟩ := d
      simp only at hs
      subst hs
      fin_cases st <;> simp [freePos]
  · obtain ⟨r, hr, pc, hget, hcnt⟩ := hc.rsLd st j hold
    refine ⟨r, by simp; omega, pc, by rw [snoc_get hr, hget, ho], ?_⟩
    rw [snoc_take hr.le, hcnt, hi, htt]

theorem step_rsSt (hev : Ev L g d e) (hn : next L g d e = some (some d'))
    (hc : Counts L g d es) :
    ∀ st, rsSite d' st → ∃ r < (es ++ [e]).length, ∃ pc ac bs,
      (es ++ [e])[r]? = some ⟨pc, .rd ac bs⟩ ∧
      ac.loc = ownLoc L g (332 + 512 * st.val + 4 * rowOf L g) ∧ rebuild 3 bs = .ok d'.aw ∧
      barEvents (kOf L g + 3 + 4 * st.val) 64 .sync ((es ++ [e]).take r) =
        (trips L + 1) * d'.i + (2 + d'.t) := by
  intro st hf
  obtain ⟨hp | ⟨hold, haw⟩, hi, htt⟩ := pre_rsSite hn hf
  · obtain ⟨hs, ac, bs, hk, hv⟩ := hp
    obtain ⟨hpc, hk'⟩ := hev
    rw [hs] at hk'
    obtain ⟨ac', bs', hk2, hloc⟩ := hk'
    rw [hk] at hk2
    injection hk2 with h1 h2
    subst h1 h2
    refine ⟨es.length, by simp, e.pc, ac, bs, ?_, hloc, hv, ?_⟩
    · rw [snoc_last]
      obtain ⟨epc, ek⟩ := e
      simp only at hk ⊢
      rw [hk]
    · rw [snoc_take le_rfl, List.take_length, hc.sync st.val st.isLt, hi, htt]
      obtain ⟨site, i, t, aw, aa, o⟩ := d
      simp only at hs
      subst hs
      fin_cases st <;> simp [syncPos]
  · obtain ⟨r, hr, pc, ac, bs, hget, hloc, hv, hcnt⟩ := hc.rsSt st hold
    exact ⟨r, by simp; omega, pc, ac, bs, by rw [snoc_get hr, hget], hloc, by rw [haw]; exact hv,
      by rw [snoc_take hr.le, hcnt, hi, htt]⟩

theorem pre_rsStored (hn : next L g d e = some (some d')) {st : Fin 2} {j : Fin 8}
    (h : rsStored d' st j) : (d.site = .rst st j ∨ rsStored d st j) ∧ d'.i = d.i ∧ d'.t = d.t := by
  rcases (show st = 0 ∨ st = 1 by omega) with hst | hst
  · exact pre_rsStored0 hn hst h
  · exact pre_rsStored1 hn hst h

theorem pre_rsAfterVote (hn : next L g d e = some (some d')) {st : Fin 2}
    (h : rsAfterVote d' st) :
    ((d.site = .vote st ∧ ∃ m a b, e.kind = .vote m a b ∧
        ((d'.site = .rld st 0 ∧ b ≠ 0) ∨ (d'.site = .oFree st false ∧ b = 0))) ∨
      (rsAfterVote d st ∧ (d'.site = .oFree st false → d.site = .rwait st))) ∧
      d'.i = d.i ∧ d'.t = d.t ∧ d'.aw = d.aw ∧ d'.a = d.a := by
  rcases (show st = 0 ∨ st = 1 by omega) with hst | hst
  · exact pre_rsAfterVote0 hn hst h
  · exact pre_rsAfterVote1 hn hst h

theorem RsStoredIn.snoc {st : Fin 2} {j : Fin 8} {q : Nat} (h : RsStoredIn L g es st j q) :
    RsStoredIn L g (es ++ [e]) st j q := by
  obtain ⟨r, hr, pc, vals, hget, hcnt⟩ := h
  exact ⟨r, by simp; omega, pc, vals, by rw [snoc_get hr, hget], by rw [snoc_take hr.le, hcnt]⟩

theorem step_rsWrote (hev : Ev L g d e) (hn : next L g d e = some (some d'))
    (hc : Counts L g d es) :
    ∀ st j, rsStored d' st j → RsStoredIn L g (es ++ [e]) st j (trips L * d'.i + (1 + d'.t)) := by
  intro st j hd
  obtain ⟨hs | hold, hi, htt⟩ := pre_rsStored hn hd
  · obtain ⟨hpc, hk⟩ := hev
    rw [hs] at hk
    obtain ⟨vals, hk⟩ := hk
    refine ⟨es.length, by simp, e.pc, vals, ?_, ?_⟩
    · rw [snoc_last]
      obtain ⟨epc, ek⟩ := e
      simp only at hk ⊢
      rw [hk]
    · rw [snoc_take le_rfl, List.take_length, hc.free st.val st.isLt, hi, htt]
      obtain ⟨site, i, t, aw, aa, o⟩ := d
      simp only at hs
      subst hs
      fin_cases st <;> simp [freePos]
  · rw [hi, htt]
    exact (hc.rsWrote st j hold).snoc

theorem step_rsVote (hi : Inv L g d) (hev : Ev L g d e) (hv : VoteAt d e)
    (hn : next L g d e = some (some d')) (hc : Counts L g d es) :
    ∀ st, rsAfterVote d' st → (∃ b, ltOneE d'.aw = .ok b) ∧ ∃ v < (es ++ [e]).length, ∃ m a b,
      (es ++ [e])[v]? = some ⟨(Site.vote st).pc, .vote m a b⟩ ∧ a = ltOne d'.aw ∧
      arrivals (leadLoc L g (144 + 8 * st.val)) ((es ++ [e]).take v) =
        trips L * d'.i + (1 + d'.t) ∧
      (d'.site = .oFree st false → b ≠ 0 →
        ∀ j, RsStoredIn L g (es ++ [e]) st j (trips L * d'.i + (1 + d'.t))) := by
  intro st hf
  obtain ⟨hp | ⟨hold, hfree⟩, hii, htt, haw, ha⟩ := pre_rsAfterVote hn hf
  · obtain ⟨hs, m, a, b, hk, hb⟩ := hp
    obtain ⟨hpc, -⟩ := hev
    rw [hii, htt, haw]
    refine ⟨hi.alpha (by rw [hs]; rfl), es.length, by simp, m, a, b, ?_, hv st hs m a b hk, ?_,
      ?_⟩
    · rw [snoc_last]
      obtain ⟨epc, ek⟩ := e
      simp only at hk hpc ⊢
      rw [hk, hpc, hs]
    · rw [snoc_take le_rfl, List.take_length, hc.free st.val st.isLt]
      obtain ⟨site, i, t, aw, aa, o⟩ := d
      simp only at hs
      subst hs
      fin_cases st <;> simp [freePos]
    · intro hs' hb0
      rcases hb with ⟨hr, -⟩ | ⟨-, hb⟩
      · rw [hr] at hs'; cases hs'
      · exact absurd hb hb0
  · obtain ⟨hal, v, hv', m, a, b, hget, hpa, hcnt, himp⟩ := hc.rsVote st hold
    rw [hii, htt, haw]
    refine ⟨hal, v, by simp; omega, m, a, b, by rw [snoc_get hv', hget], hpa,
      by rw [snoc_take hv'.le, hcnt], fun hs hb j => ?_⟩
    have hrw := hfree hs
    exact (hc.rsWrote st j (by unfold rsStored; rw [hrw])).snoc

end
end PTX.Kernels.FlashAttn4Fwd.Proof.Correction


-- ===== from CorrectionCountsStep =====
/-! # `Counts` is a run invariant

It holds at the role's first state for a trace prefix with none of the counted events (the
prologue's), and every step of the machine keeps it (`counts_step`, from the step of each count). -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof.Correction
open PTX PTX.Proof PTX.Flow PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section

/-- A trace prefix with none of the events `Counts` counts. -/
structure Quiet (L : Launch) (g : Nat) (es : List Event) : Prop where
  sync : ∀ st < 2, barEvents (kOf L g + 3 + 4 * st) 64 .sync es = 0
  credit : ∀ st < 2, arrivals (ownLoc L g (240 + 8 * st)) es = 0
  free : ∀ st < 2, arrivals (leadLoc L g (144 + 8 * st)) es = 0
  oFull : ∀ st < 2, okPolls (ownLoc L g (192 + 8 * st)) es = 0
  oFree : ∀ st < 2, okPolls (ownLoc L g (272 + 8 * st)) es = 0
  staged : ∀ st < 2, arrivals (ownLoc L g (256 + 8 * st)) es = 0
  bar2 : barEvents 2 416 .sync es = 0 ∧ barEvents 2 416 .arrive es = 0
  tcLd : ∀ st < 2, tcLdsIn (oLo L g st) (oHi L g st) es = 0
  tcSt : ∀ st < 2, tcStsIn (oLo L g st) (oHi L g st) es = 0
  waitSt : tcWaitSts es = 0
  vote : ∀ st < 2, es.countP (nzVote (votePc st)) = 0
  voteAll : ∀ st < 2, es.countP (isVoteAt (votePc st)) = 0
  voteAny : es.countP isVote = 0
  nzAny : es.countP isNzVote = 0
  tcAll : es.countP isTcColl = 0

theorem counts_start {L : Launch} {g : Nat} {es : List Event} (h : Quiet L g es) :
    Counts L g start es where
  sync st hst := by rw [h.sync st hst]; rfl
  credit st hst := by rw [h.credit st hst]; rfl
  free st hst := by rw [h.free st hst]; rfl
  oFull st hst := by rw [h.oFull st hst]; rfl
  oFree st hst := by rw [h.oFree st hst]; rfl
  staged st hst := by rw [h.staged st hst]; rfl
  bar2 := by rw [h.bar2.1, h.bar2.2]; exact ⟨rfl, rfl⟩
  tcLd st hst := by rw [h.tcLd st hst, h.vote st hst]; rfl
  tcSt st hst := by rw [h.tcSt st hst, h.vote st hst]; rfl
  waitSt := by rw [h.waitSt, h.vote 0 (by decide), h.vote 1 (by decide)]; rfl
  votes st hst := by rw [h.voteAll st hst]; rfl
  voteN := by rw [h.voteAny]; rfl
  tcColl := by rw [h.tcAll, h.nzAny]; rfl
  rsNz h := by simp [tcLack] at h
  finLd st j hf := by simp [finChunk] at hf
  finOk st j h el hs := by simp at hs
  finSt st hf := by simp [finStat, finRecip, finChunk] at hf
  finA st hf := by simp [finRecip, finChunk] at hf
  wrote st j h el hd := by simp [wDone] at hd
  fenced st := ⟨fun hs => by simp at hs, fun hs => by simp at hs⟩
  rsLd st j hf := by simp [rsChunk] at hf
  rsSt st hf := by simp [rsSite, rsChunk] at hf
  rsWrote st j hd := by simp [rsStored] at hd
  rsVote st hf := by simp [rsAfterVote] at hf

/-- **`Counts` is kept by every step of the machine** whose event has the site's shape (and,
at a staging store, the store's footprint; at a vote, its predicate). -/
theorem counts_step {L : Launch} {g : Nat} {d d' : D} {e : Event} {es : List Event}
    (hT : 1 ≤ trips L) (hi : Inv L g d) (hev : Ev L g d e) (hw : WrAt L g d e)
    (hvote : VoteAt d e)
    (hn : next L g d e = some (some d')) (hc : Counts L g d es) :
    Counts L g d' (es ++ [e]) where
  sync st hst := step_sync hT hi hev hn st hst (hc.sync st hst)
  credit st hst := step_credit hT hi hev hn st hst (hc.credit st hst)
  free st hst := step_free hT hi hev hn st hst (hc.free st hst)
  oFull st hst := step_oFull hT hi hev hn st hst (hc.oFull st hst)
  oFree st hst := step_oFree hT hi hev hn st hst (hc.oFree st hst)
  staged st hst := step_staged hT hi hev hn st hst (hc.staged st hst)
  bar2 := step_bar2 hT hi hev hn hc.bar2
  tcLd st hst := step_tcLd hT hi hev hn st hst (hc.tcLd st hst)
  tcSt st hst := step_tcSt hT hi hev hn st hst (hc.tcSt st hst)
  waitSt := step_waitSt hT hi hev hn hc.waitSt
  votes st hst := step_votes hT hi hev hn st hst (hc.votes st hst)
  voteN := step_voteN hT hi hev hn hc.voteN
  tcColl := step_tcColl hT hi hev hn hc.tcColl
  rsNz := step_rsNz hev hn hc.rsNz
  finLd := step_finLd hev hn hc
  finOk := step_finOk hn hc
  finSt := step_finSt hev hn hc
  finA := step_finA hn hc
  wrote := step_wrote hw hev hn hc
  fenced := step_fenced hev hn hc
  rsLd := step_rsLd hev hn hc
  rsSt := step_rsSt hev hn hc
  rsWrote := step_rsWrote hev hn hc
  rsVote := step_rsVote hi hev hvote hn hc

end
end PTX.Kernels.FlashAttn4Fwd.Proof.Correction

/-! ### The facts of a site beyond its event shape (V5 `AtD`)

The implicit waits of the rescale's and the final part's loads (old `CorrectionAll`), the
footprint and bytes of a staging store (`fst_write`, `site_wr`) and the predicate of a vote
(`site_vote`), from the site's instruction and the registers of the V5 `AtD`. -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof.Correction
open PTX PTX.Proof PTX.V5 PTX.V5.Core PTX.V5.Cert

noncomputable section

/-- The loads of the rescale have the implicit wait. -/
theorem tcLdWait_rld (st : Fin 2) (j : Fin 8) :
    asms.any (·.tcLdWait (Site.rld st j).pc) = true :=
  ev_wait_rld st j

/-- The loads of the final normalization have the implicit wait. -/
theorem tcLdWait_fld (st : Fin 2) (j : Fin 8) :
    asms.any (·.tcLdWait (Site.fld st j).pc) = true :=
  ev_wait_fld st j

variable {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat} {d : D}

/-- **A staging write**: element `el` of store `h` of final chunk `j` of stage `st` writes the
word `fw d (4 h + el)` at its swizzled address. -/
theorem fst_write {t : TState} {e : Event} {ins : Instr} {o : Option TState}
    (hpre : Pre P L mem0) {st : Fin 2} {j : Fin 8} {h : Fin 2} {el : Fin 4}
    (hs : d.site = .fst st j h el) (hat : AtD L g d t) (hc : kernel.code[d.site.pc]? = some ins)
    (hf : Fires d.site.pc (eventTmpl asms L g t ins.op) e o) {acc : Acc} {bs : List Byte}
    (hk : e.kind = .wr acc bs) :
    acc.loc = ⟨.shared, ctaOf L g,
      stage L g st.val (2 * (j.val % 4) + h.val) + 16384 * (j.val / 4) + 4 * el.val⟩ ∧
      acc.size = 4 ∧ bs = (fw d (4 * h.val + el.val)).toBytes := by
  obtain ⟨s, i, tt, aw, a, ol⟩ := d
  simp only at hs
  subst hs
  have hpc : (Site.fst st j h el).pc = (Site.fst st j h 0).pc := rfl
  have hcode := stvAtB_spec (ev_code_fst st j h)
  rw [← hpc] at hcode
  have hbase := hpre.sharedRange
  have hal := hpre.sharedAlignment
  unfold sharedBytes at hbase
  have hk4 := kOf_lt L g
  have hln : lnOf L g < 32 := Nat.mod_lt _ (by decide)
  have hx : lnOf L g % 8 ^^^ (fstC j h).val < 2 ^ 3 :=
    Nat.xor_lt_two_pow (by omega) (by omega)
  have hreg := atD_reg hat (List.mem_append_left _ (List.mem_append_left _
    (ev_rStg_mem (L := L) (g := g) st (fstC j h))))
  have hq : (⟨(4 * h.val + el.val) / 4, by omega⟩ : Fin 2) = h := Fin.ext (by simp; omega)
  have hv := atD_reg hat (r := regAt (Site.fst st j h el).pc (1 + el.val))
    (v := fw ⟨.fst st j h el, i, tt, aw, a, ol⟩ (4 * h.val + el.val)) (by
      simp only [regsOf, innerRegs]
      apply List.mem_append_right
      refine List.mem_append_right _ (List.mem_map.mpr ⟨⟨4 * h.val + el.val, by omega⟩,
        List.mem_finRange _, ?_⟩)
      simp only [rFw, hq, Prod.mk.injEq, and_true]
      rw [hpc]
      congr 1
      omega)
  have hw32 : (DType.int IType.b 32).width = 32 := rfl
  have hx' : lnOf L g % 8 ^^^ (2 * j.val + h.val) % 8 < 2 ^ 3 := hx
  rcases site_store_shared_vec (off := fstOff j h) hc hcode rfl rfl rfl rfl rfl rfl rfl
    (by rw [hat.2.1]; simp [stvAcc, Site.sub, el.isLt])
    hreg (by unfold stage; simp only [sb, fstOff]; omega) (by simp [stvAcc, hw32])
    (by unfold stage; simp only [sb, fstOff, stvAcc, List.length_map, List.length_range, hw32]
        omega)
    hv hf with ⟨v', hsv, he, -⟩ | ⟨f, hsv, -, -⟩
  · rw [storeValue_of_bytes (by rw [ev_fw_bytes]; simp [stvAcc, hw32])] at hsv
    obtain rfl := (Except.ok.inj hsv).symm
    rw [he] at hk
    simp only [Kind.wr.injEq] at hk
    obtain ⟨rfl, rfl⟩ := hk
    have hsub : t.sub = el.val := by rw [hat.2.1]; rfl
    refine ⟨?_, by simp [stvAcc, hw32], rfl⟩
    simp only [stvAcc, hw32, hsub, fstC, fstOff, ctaOf, Loc.mk.injEq, true_and]
    have h1 : (2 * j.val + h.val) % 8 = 2 * (j.val % 4) + h.val := by omega
    have h2 : (2 * j.val + h.val) / 8 = j.val / 4 := by omega
    rw [h1, h2]
  · rw [storeValue_of_bytes (by rw [ev_fw_bytes]; simp [stvAcc, hw32])] at hsv
    cases hsv

/-- **The footprint of a staging store's write** (`WrAt`), from its site's instruction and
registers. -/
theorem site_wr {t : TState} {e : Event} {ins : Instr} {o : Option TState}
    (hpre : Pre P L mem0) (hat : AtD L g d t) (hc : kernel.code[d.site.pc]? = some ins)
    (hf : Fires d.site.pc (eventTmpl asms L g t ins.op) e o) : WrAt L g d e := by
  intro st j h el hs ac bs hk
  obtain ⟨h1, h2, -⟩ := fst_write hpre hs hat hc hf hk
  exact ⟨h1, h2⟩

/-- **The predicate of a vote** (`VoteAt`): whether `α < 1`, from its site's instruction and
registers. -/
theorem site_vote {t : TState} {e : Event} {ins : Instr} {o : Option TState}
    (hpre : Pre P L mem0) (hat : AtD L g d t) (hc : kernel.code[d.site.pc]? = some ins)
    (hf : Fires d.site.pc (eventTmpl asms L g t ins.op) e o) : VoteAt d e := by
  intro st hs m a b hk
  obtain ⟨s, i, tt, aw, a', ol⟩ := d
  simp only at hs
  subst hs
  have hb : L.block % 32 = 0 := by rw [hpre.block]
  obtain rfl | rfl := fin2_cases st
  · obtain ⟨b', he, -⟩ := PTX.V5.site_vote hc Cert.Shard7.code_vote_0 rfl (by decide) hb
      (regv hat (rLt 0) (.pred (ltOne aw))) hf
    rw [he] at hk
    simp only [Kind.vote.injEq] at hk
    rw [← hk.2.1]
    simp
  · obtain ⟨b', he, -⟩ := PTX.V5.site_vote hc Cert.Shard7.code_vote_1 rfl (by decide) hb
      (regv hat (rLt 1) (.pred (ltOne aw))) hf
    rw [he] at hk
    simp only [Kind.vote.injEq] at hk
    rw [← hk.2.1]
    simp

end
end PTX.Kernels.FlashAttn4Fwd.Proof.Correction
