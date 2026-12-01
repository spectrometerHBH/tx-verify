-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.FlashAttn4Fwd.Proof.Ref.Defs
public import Lemmas.V5.Machine
public import Lemmas.V5.Domain.Ops
public import Lemmas.V5.Step.OutRun
public import Lemmas.Arith.FastDivmod
public import Lemmas.V5.Cert.SymExec

public section

/-! # The correction warps as abstract states (V5)

Warps 8 to 11 of both CTAs (all lanes; warp `8 + k` serves rows `32 k … 32 k + 31` of both
stages, its thread's row is `ρ = tid % 128`) run lines 4519-5707 of the PTX. After the
register reduction and the start barrier (`bar.sync 2, 416`) a thread gives the leader CTA's
P-ready barriers of both stages (`+144`, `+152`) their first O-free arrival, then for each work
item `i` of its cluster:

* stage 0 and stage 1 synchronize generation 0 of their named barriers (`k + 3`, `k + 7`) with
  the softmax warps, and stage 0 credits its statistics barrier (`+240`);
* `n - 1` loop trips `t`: per stage, a barrier generation, the load of `α` (`+332 + 512 st`), a
  `vote.sync.ballot` of `α < 1` over the warp, and only when some lane voted, the rescale of
  the 128 output columns `256 + 128 st …` in eight chunks of sixteen (`tcgen05.ld`, products
  with `α`, `tcgen05.st`, `tcgen05.wait::st`); then the O-free arrival on the leader and the
  statistics credit of the other stage;
* per stage the last generation: the load of `l`, its credit, the waits for the final
  accumulator (`+192 + 8 st`) and the free staging buffer (`+272 + 8 st`), eight chunks of
  loads, products with `1 / l'`, half-precision packs and two swizzled `st.shared.v4` each, the
  proxy fence, the O-free arrival on the leader and the staged arrival (`+256 + 8 st`).

After its items the thread waits for the last staging buffer to drain (`+280`), arrives on the
end barrier (`bar.arrive 2, 416`) and leaves.

An abstract state is the next event with the item `i`, the loop trip `t`, the last word read
from the statistics slot (`aw`) with a real reading (`a`) and the sixteen values of the chunk
loaded last (`o`). The values are raw: the machine follows every word, with the outcomes of the
evaluator (`ltOneE`, `recipE`, `mulE`, `cvtPairE`) on the words read: the ideal reading of the
assumptions on numbers, the Core rule where it declines. Only a step that faults stops the
machine (`next` gives `none`).

The concrete state of an abstract one (`AtD`) is its site, and the registers the role still
needs there (`regsOf`): every register is named by the instruction operand it is read from
(`regAt`), and holds a value given by a function of the launch, the thread and the state. -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof.Correction
open PTX PTX.Proof PTX.V5.Core

noncomputable section

/-! ### Shape of the thread -/

/-- The shared-memory base address. -/
abbrev sb (L : Launch) : Nat := L.sharedBase
/-- The thread's index in the block. -/
abbrev tidOf (L : Launch) (g : Nat) : Nat := g % L.block
/-- The warp's index in the correction group (`w % 4`, `w - 8` for warps 8 to 11). -/
abbrev kOf (L : Launch) (g : Nat) : Nat := tidOf L g / 32 % 4
/-- The thread's lane. -/
abbrev lnOf (L : Launch) (g : Nat) : Nat := tidOf L g % 32
/-- The thread's row of the stage's 128-row tile (`tid & 127`). -/
abbrev rowOf (L : Launch) (g : Nat) : Nat := tidOf L g % 128
/-- The number of clusters (`%nclusterid.x`). -/
@[expose] def nClusters (L : Launch) : Nat := L.grid / L.clusterSize.val
/-- The number of key-value trips of an item: `ceil (sk / 128)`. -/
@[expose] def trips (L : Launch) : Nat := (skOf L + 127) / 128
/-- The number of work items of the thread's cluster. -/
@[expose] def items (L : Launch) (g : Nat) : Nat :=
  StaticSchedule.count (nClusters L) (totOf L) (clusterOf L g)
/-- Work item `i` of the thread's cluster. -/
@[expose] def work (L : Launch) (g : Nat) (i : Nat) : Nat := clusterOf L g + i * nClusters L

/-- A Tensor Memory address of the warp's lanes at column `col`. -/
abbrev tmem (L : Launch) (g : Nat) (col : Nat) : Nat := 2097152 * kOf L g + col

/-- The staging address of chunk `c` (sixteen bytes) of the thread's row in stage `st`'s
128-byte-swizzled staging tile, without the `+16384` of the second half. -/
@[expose, irreducible] def stage (L : Launch) (g : Nat) (st c : Nat) : Nat :=
  sb L + 3072 + 32768 * st + 4096 * kOf L g + 128 * lnOf L g + 16 * (lnOf L g % 8 ^^^ c)

/-- The `mapa` of a barrier at offset `off` of the cluster's leader CTA. -/
@[expose] def leadPtr (L : Launch) (g : Nat) (off : Nat) : Value :=
  .ptr 32 false (.shared (ctaOf L g) (2 * (ctaOf L g / 2))) (BitVec.ofNat 64 (sb L + off))

/-- The 32-bit word of the negative of `x`. -/
abbrev neg32 (x : Nat) : Nat := (2 ^ 32 - x % 2 ^ 32) % 2 ^ 32

/-- A barrier at offset `off` of the thread's CTA. -/
abbrev ownLoc (L : Launch) (g off : Nat) : Loc := ⟨.shared, ctaOf L g, sb L + off⟩
/-- A barrier at offset `off` of the cluster's leader CTA. -/
abbrev leadLoc (L : Launch) (g off : Nat) : Loc := ⟨.shared, 2 * (ctaOf L g / 2), sb L + off⟩

/-! ### Outcomes on the words read -/

/-- The `0f` constants `0f3F800000` (`1`) and `0f00000000` (`0`) as values. -/
abbrev one32 : Value := .bits 32 (BitVec.ofNat 64 1065353216)
abbrev zero32 : Value := .bits 32 (BitVec.ofNat 64 0)

/-- The value of an outcome, `dflt` where it faults. -/
@[expose] def okVal (dflt : Value) : Exec Value → Value
  | .ok v => v
  | .error _ => dflt

/-- The reading of a word as a real (`0` where it is no number). -/
@[expose] def rd32 (v : Value) : ℝ := (valFloat .f32 v).toOption.getD 0

/-- `setp.c.f32` (one lane, one destination, no Boolean operation). -/
abbrev setpI (c : FCmp) : FloatInstr :=
  { op := .setp c none, ty := ⟨.f32, 1⟩, dsts := [], srcs := [] }

/-- `mul.rn.f32x2`. -/
abbrev mul2I : FloatInstr :=
  { op := .mul, ty := ⟨.f32, 2⟩, rnd := some .rn, dsts := [], srcs := [] }

/-- `rcp.approx.ftz.f32`. -/
abbrev rcpI : FloatInstr :=
  { op := .rcp, ty := ⟨.f32, 1⟩, mode := .approx, ftz := true, dsts := [], srcs := [] }

/-- The value the Core rule (THREAD-FLOAT) writes for a one-destination floating instruction `f`
that is no comparison, from the values `vs` of its sources. -/
@[expose] def coreFloat (f : FloatInstr) (vs : List Value) : Exec Value := do
  let outs ← (List.range f.ty.lanes).mapM fun j => do
    let xs ← vs.mapM fun v => classify f.ty.fmt (floatLane f.ty v j)
    match f.lane xs with
    | some o => pure o
    | none => throw .noRule
  match outs with
  | [.val v] => pure (v.toValue f.ty.fmt)
  | [.val v0, .val v1] => pure (.pair (v0.toValue f.ty.fmt) (v1.toValue f.ty.fmt))
  | _ => throw .noRule

/-- The Boolean the Core rule of a one-lane comparison `f` writes from the values `va`, `vb`. -/
@[expose] def coreSetp (f : FloatInstr) (va vb : Value) : Exec Bool := do
  let xa ← classify f.ty.fmt va
  let xb ← classify f.ty.fmt vb
  match f.lane [xa, xb] with
  | some (.pred r) => pure r
  | _ => throw .noRule

/-- The ideal reading (ASM-IDEAL) of the comparison `cmp` of `va` and `vb`; `none` where it
declines (a NaN operand). -/
@[expose] def idealSetp (cmp : Cmp) (va vb : Value) : Option (Exec Bool) :=
  Assumption.bindRead (Assumption.readEReal .f32 va) fun x =>
    Assumption.bindRead (Assumption.readEReal .f32 vb) fun y =>
      some (pure (Assumption.erealCompare cmp x y))

/-- **The outcome of `setp.cmp.f32 p, a, b`** on the values of `a` and `b`. -/
@[expose] def setpE (cmp : Cmp) (va vb : Value) : Exec Bool :=
  match idealSetp cmp va vb with
  | some r => r
  | none => coreSetp (setpI (.ord cmp)) va vb

/-- The exact reciprocal (ASM-APPROX) of a finite operand, `none` where it is infinite or NaN. -/
@[expose] def rcpVal (va : Value) : Option (Exec Value) :=
  Assumption.bindRead (Assumption.readEReal .f32 va) fun x =>
    if x = ⊤ ∨ x = ⊥ then none
    else some (if x.toReal = 0 then throw .badValue else pure (.float .f32 (1 / x.toReal)))

/-- **The outcome of `rcp.approx.ftz.f32`** on the value of its source. -/
@[expose] def rcpE (va : Value) : Exec Value :=
  match rcpVal va with
  | some r => r
  | none => coreFloat rcpI [va]

/-- **The outcome of `mul.rn.f32x2`** on the values of its sources. -/
@[expose] def mulE (w c : Value) : Exec Value :=
  PTX.V5.Step.idealOr (PTX.V5.Step.idealPair Assumption.mulEReal w c) (coreFloat mul2I [w, c])

/-- The vote's comparison `setp.lt.f32 p, α, 0f3F800000` on the word `v` read as `α`. -/
@[expose] def ltOneE (v : Value) : Exec Bool := setpE .lt v one32

/-- Its Boolean (`false` where it faults). -/
@[expose] def ltOne (v : Value) : Bool :=
  match ltOneE v with
  | .ok b => b
  | .error _ => false

/-- The reciprocal of the word `v` read as `l`: `setp.ne.f32 p, l, 0f00000000`,
`selp.f32 s, l, 0f3F800000, p`, `rcp.approx.ftz.f32 r, s`. -/
@[expose] def recipE (v : Value) : Exec Value := do
  let p ← setpE .ne v zero32
  rcpE (if p then v else one32)

/-- Its value (`b32 0` where it faults). -/
@[expose] def recipV (v : Value) : Value := okVal (b32 0) (recipE v)

/-- The packed product of pair `q` of the chunk `o` with the pair `c`
(`mov.b64 w, {o[2q], o[2q+1]}`, `mul.rn.f32x2 p, w, c`). -/
@[expose] def prodV (o : List Value) (c : Value) (q : Nat) : Value :=
  okVal (b32 0) (mulE (joinValue (o.getD (2 * q) (b32 0)) (o.getD (2 * q + 1) (b32 0))) c)

/-- The sixteen values of a chunk and a pair the code multiplies them with: every pack and
every multiplication succeeds. -/
@[expose] def chunkOk (o : List Value) (c : Value) : Bool :=
  (List.range 8).all fun q =>
    (o.getD (2 * q) (b32 0)).bytes == 4 && (o.getD (2 * q + 1) (b32 0)).bytes == 4 &&
      (mulE (joinValue (o.getD (2 * q) (b32 0)) (o.getD (2 * q + 1) (b32 0))) c).toBool

/-- A final chunk: its products, and every conversion of a product to halves, succeed. -/
@[expose] def finOk (o : List Value) (c : Value) : Bool :=
  chunkOk o c && (List.range 8).all fun q =>
    (PTX.V5.Domain.cvtPairE (splitValue 64 (prodV o c q)).2
      (splitValue 64 (prodV o c q)).1).toBool

/-! ### Sites -/

/-- The three generations of a stage's named barrier in an item: the first, a loop trip's,
the last. -/
inductive Gen where
  | first | loop | last
  deriving DecidableEq

inductive Site where
  /-- The register reduction and the start barrier (`bar.sync 2, 416`). -/
  | setMaxReg | bar0
  /-- The first O-free arrival on the leader's P-ready barrier of stage `st`. -/
  | free (st : Fin 2)
  /-- Stage `st`'s named barrier (`k + 3 + 4 st`), generation `gen` of the item. -/
  | sync (st : Fin 2) (gen : Gen)
  /-- The credits of the statistics barriers (`+240` for even `a`, `+248` for odd `a`):
  after the first generation (`0`), in a trip (`1`, `2`), after the loop (`3`), after the
  loads of `l` (`4`, `5`). -/
  | credit (a : Fin 6)
  /-- A trip of stage `st`: the load of `α`, the vote, the chunks of the rescale, its wait. -/
  | ldA (st : Fin 2) | vote (st : Fin 2)
  | rld (st : Fin 2) (j : Fin 8) | rldW (st : Fin 2) (j : Fin 8) | rst (st : Fin 2) (j : Fin 8)
  | rwait (st : Fin 2)
  /-- The O-free arrival on the leader (after a trip, or after the final stores). -/
  | oFree (st : Fin 2) (fin : Bool)
  /-- The final part of stage `st`: the load of `l`, the waits for the accumulator and the
  staging buffer, the chunks (a load, two four-element stores), the fence, the staged
  arrival. -/
  | ldL (st : Fin 2) | oWait (st : Fin 2) | fWait (st : Fin 2)
  | fld (st : Fin 2) (j : Fin 8) | fldW (st : Fin 2) (j : Fin 8)
  | fst (st : Fin 2) (j : Fin 8) (h : Fin 2) (el : Fin 4)
  | fence (st : Fin 2) | staged (st : Fin 2)
  /-- The drain of the last staging buffer, the end barrier, the exit. -/
  | tailWait | barEnd | exit
  deriving DecidableEq

@[expose] def Site.pc : Site → Nat
  | .setMaxReg => Ref.Sites.setMaxReg_5 | .bar0 => Ref.Sites.bar_3
  | .free 0 => Ref.Sites.mbarArrive_14 | .free 1 => Ref.Sites.mbarArrive_15
  | .sync 0 .first => Ref.Sites.bar_4 | .sync 1 .first => Ref.Sites.bar_5
  | .sync 0 .loop => Ref.Sites.bar_6 | .sync 1 .loop => Ref.Sites.bar_7
  | .sync 0 .last => Ref.Sites.bar_8 | .sync 1 .last => Ref.Sites.bar_9
  | .credit 0 => Ref.Sites.mbarArrive_16 | .credit 1 => Ref.Sites.mbarArrive_18
  | .credit 2 => Ref.Sites.mbarArrive_20 | .credit 3 => Ref.Sites.mbarArrive_21
  | .credit 4 => Ref.Sites.mbarArrive_22 | .credit 5 => Ref.Sites.mbarArrive_25
  | .ldA 0 => Ref.Sites.load_1 | .ldA 1 => Ref.Sites.load_2
  | .vote 0 => Ref.Sites.vote_0 | .vote 1 => Ref.Sites.vote_1
  | .rld st j => Ref.Sites.tmemLoad.getD (8 + 8 * st.val + j.val) 0
  | .rldW st j => Ref.Sites.tmemLoad.getD (8 + 8 * st.val + j.val) 0
  | .rst st j => Ref.Sites.tmemStore.getD (8 + 8 * st.val + j.val) 0
  | .rwait 0 => Ref.Sites.tmemWait_4 | .rwait 1 => Ref.Sites.tmemWait_5
  | .oFree 0 false => Ref.Sites.mbarArrive_17 | .oFree 1 false => Ref.Sites.mbarArrive_19
  | .oFree 0 true => Ref.Sites.mbarArrive_23 | .oFree 1 true => Ref.Sites.mbarArrive_26
  | .ldL 0 => Ref.Sites.load_3 | .ldL 1 => Ref.Sites.load_4
  | .oWait 0 => Ref.Sites.mbarWait_36 | .oWait 1 => Ref.Sites.mbarWait_38
  | .fWait 0 => Ref.Sites.mbarWait_37 | .fWait 1 => Ref.Sites.mbarWait_39
  | .fld st j => Ref.Sites.tmemLoad.getD (24 + 8 * st.val + j.val) 0
  | .fldW st j => Ref.Sites.tmemLoad.getD (24 + 8 * st.val + j.val) 0
  | .fst st j h _ => Ref.Sites.store.getD (2 + 16 * st.val + 2 * j.val + h.val) 0
  | .fence 0 => Ref.Sites.fenceProxy_0 | .fence 1 => Ref.Sites.fenceProxy_1
  | .staged 0 => Ref.Sites.mbarArrive_24 | .staged 1 => Ref.Sites.mbarArrive_27
  | .tailWait => Ref.Sites.mbarWait_40 | .barEnd => Ref.Sites.barArrive_4
  | .exit => Ref.Sites.exit_0

/-- The sub-step of the instruction the thread is at: the element of a four-element store,
or `1` for the implicit `tcgen05.wait::ld` after a load (ASM-TCLD-DATAFLOW). -/
@[expose] def Site.sub : Site → Nat
  | .fst _ _ _ el => el.val
  | .rldW _ _ | .fldW _ _ => 1
  | _ => 0

/-- A correction state. -/
structure D where
  site : Site
  /-- The work item (the number of items finished at the start and at the tail). -/
  i : Nat := 0
  /-- The loop trip of the item. -/
  t : Nat := 0
  /-- The word last read from the statistics slot (`α` or `l`). -/
  aw : Value := b32 0
  /-- Its reading: `α` in a trip; `1 / l'` (`l' = l`, or `1` if `l = 0`) at the final part. -/
  a : ℝ := 0
  /-- The values of the chunk loaded last. -/
  o : List Value := []

/-! ### Values -/

/-- The pair the rescale multiplies with: `α` twice. -/
@[expose] def rcPair (d : D) : Value := joinValue d.aw d.aw

/-- The pair the final normalization multiplies with: the reciprocal of `l` twice. -/
@[expose] def fcPair (d : D) : Value := joinValue (recipV d.aw) (recipV d.aw)

/-- Half `h` of the product of pair `q` of the rescaled chunk. -/
@[expose] def rs (d : D) (q h : Nat) : Value :=
  if h = 0 then (splitValue 64 (prodV d.o (rcPair d) q)).1
  else (splitValue 64 (prodV d.o (rcPair d) q)).2

/-- The half-precision word of pair `q` of the normalized chunk (low product in the low half). -/
@[expose] def fw (d : D) (q : Nat) : Value :=
  PTX.V5.Domain.cvtPairV (splitValue 64 (prodV d.o (fcPair d) q)).2
    (splitValue 64 (prodV d.o (fcPair d) q)).1

/-! ### Transitions -/

/-- The item after item `i`, or the tail. -/
@[expose] def nextItem (L : Launch) (g : Nat) (d : D) : D :=
  if d.i + 1 < items L g then { d with site := .sync 0 .first, i := d.i + 1, t := 0 }
  else { d with site := .tailWait, i := d.i + 1, t := 0 }

/-- After a stage's trip: the other stage's credit, or the next trip, or the loop's end. -/
@[expose] def afterTrip (L : Launch) (d : D) : D :=
  if d.t + 2 < trips L then { d with site := .sync 0 .loop, t := d.t + 1 }
  else { d with site := .credit 3 }

@[expose] def next (L : Launch) (g : Nat) (d : D) (e : Event) : Option (Option D) :=
  match d.site with
  | .setMaxReg => some (some { d with site := .bar0 })
  | .bar0 => some (some { d with site := .free 0 })
  | .free 0 => some (some { d with site := .free 1 })
  | .free 1 =>
    if 0 < items L g then some (some { d with site := .sync 0 .first, i := 0, t := 0 })
    else some (some { d with site := .tailWait, i := 0, t := 0 })
  | .sync 0 .first => some (some { d with site := .credit 0 })
  | .credit 0 => some (some { d with site := .sync 1 .first })
  | .sync 1 .first =>
    if trips L ≤ 1 then some (some { d with site := .credit 3 })
    else some (some { d with site := .sync 0 .loop, t := 0 })
  | .sync 0 .loop => some (some { d with site := .ldA 0 })
  | .sync 1 .loop => some (some { d with site := .ldA 1 })
  | .ldA st => match e.kind with
    | .rd _ bs => match rebuild 3 bs with
      | .ok v => match ltOneE v with
        | .ok _ => some (some { d with site := .vote st, aw := v, a := rd32 v })
        | .error _ => none
      | .error _ => none
    | _ => none
  | .vote st => match e.kind with
    | .vote _ _ bal =>
      if bal = 0 then some (some { d with site := .oFree st false })
      else some (some { d with site := .rld st 0 })
    | _ => none
  | .rld st j => match e.kind with
    | .tc (.ld _ vals .s32x32b) => some (some { d with site := .rldW st j, o := vals })
    | _ => none
  | .rldW st j =>
    if d.aw.bytes = 4 ∧ chunkOk d.o (rcPair d) = true then
      some (some { d with site := .rst st j })
    else none
  | .rst st j =>
    if h : j.val + 1 < 8 then some (some { d with site := .rld st ⟨j.val + 1, h⟩ })
    else some (some { d with site := .rwait st })
  | .rwait st => some (some { d with site := .oFree st false })
  | .oFree 0 false => some (some { d with site := .credit 1 })
  | .credit 1 => some (some { d with site := .sync 1 .loop })
  | .oFree 1 false => some (some { d with site := .credit 2 })
  | .credit 2 => some (some (afterTrip L d))
  | .credit 3 => some (some { d with site := .sync 0 .last })
  | .sync 0 .last => some (some { d with site := .ldL 0 })
  | .sync 1 .last => some (some { d with site := .ldL 1 })
  | .ldL st => match e.kind with
    | .rd _ bs => match rebuild 3 bs with
      | .ok v => some (some { d with site := .credit ⟨4 + st.val, by omega⟩, aw := v })
      | .error _ => none
    | _ => none
  | .credit 4 => match recipE d.aw with
    | .ok r => some (some { d with site := .oWait 0, a := rd32 r })
    | .error _ => none
  | .credit 5 => match recipE d.aw with
    | .ok r => some (some { d with site := .oWait 1, a := rd32 r })
    | .error _ => none
  | .oWait st => match e.kind with
    | .wait _ _ ok _ _ => some (some { d with site := if ok then .fWait st else .oWait st })
    | _ => none
  | .fWait st => match e.kind with
    | .wait _ _ ok _ _ => some (some { d with site := if ok then .fld st 0 else .fWait st })
    | _ => none
  | .fld st j => match e.kind with
    | .tc (.ld _ vals .s32x32b) => some (some { d with site := .fldW st j, o := vals })
    | _ => none
  | .fldW st j =>
    if finOk d.o (fcPair d) = true then some (some { d with site := .fst st j 0 0 })
    else none
  | .fst st j h el =>
    if hel : el.val + 1 < 4 then some (some { d with site := .fst st j h ⟨el.val + 1, hel⟩ })
    else if h.val = 0 then some (some { d with site := .fst st j 1 0 })
    else if hj : j.val + 1 < 8 then some (some { d with site := .fld st ⟨j.val + 1, hj⟩ })
    else some (some { d with site := .fence st })
  | .fence st => some (some { d with site := .oFree st true })
  | .oFree 0 true => some (some { d with site := .staged 0 })
  | .oFree 1 true => some (some { d with site := .staged 1 })
  | .staged 0 => some (some { d with site := .sync 1 .last })
  | .staged 1 => some (some (nextItem L g d))
  | .tailWait => match e.kind with
    | .wait _ _ ok _ _ => some (some { d with site := if ok then .barEnd else .tailWait })
    | _ => none
  | .barEnd => some (some { d with site := .exit })
  | .exit => none

/-! ### The invariant of a state -/

/-- Sites inside an item. -/
@[expose] def Site.inItem : Site → Bool
  | .setMaxReg | .bar0 | .free _ | .tailWait | .barEnd | .exit => false
  | _ => true

/-- Sites inside a loop trip. -/
@[expose] def Site.inTrip : Site → Bool
  | .sync _ .loop | .ldA _ | .vote _ | .rld _ _ | .rldW _ _ | .rst _ _ | .rwait _
  | .oFree _ false
  | .credit 1 | .credit 2 => true
  | _ => false

/-- Sites where the statistics word read is the `α` the rescale multiplies with. -/
@[expose] def Site.rescale : Site → Bool
  | .vote _ | .rld _ _ | .rldW _ _ | .rst _ _ => true
  | _ => false

structure Inv (L : Launch) (g : Nat) (d : D) : Prop where
  /-- An item site is in an item of the cluster; the tail is after all of them. -/
  item : d.site.inItem = true → d.i < items L g
  tail : d.site.inItem = false → d.site ≠ .setMaxReg → d.site ≠ .bar0 →
    (∀ st, d.site ≠ .free st) → d.i = items L g
  start : d.site = .setMaxReg ∨ d.site = .bar0 ∨ (∃ st, d.site = .free st) → d.i = 0
  /-- A trip site is in one of the `n - 1` trips. -/
  trip : d.site.inTrip = true → d.t + 1 < trips L
  /-- The word read in a trip is one the vote's comparison reads. -/
  alpha : d.site.rescale = true → ∃ b, ltOneE d.aw = .ok b

/-! ### Registers

A register is named by the instruction operand it is read from or written by: operand `k` of
the instruction at `pc` (`regAt pc k`), the operands listed destinations first. -/

/-- The register operands of a list of operands. -/
@[expose] def opndRegs (os : List Opnd) : List Nat :=
  os.filterMap fun | .reg r => some r | _ => none

/-- The register operands of an instruction: destinations first, then address bases and
sources. -/
@[expose] def opRegs : Op → List Nat
  | .int i => i.dsts.filterMap id ++ opndRegs i.srcs
  | .move m => m.dsts.filterMap id ++ opndRegs m.srcs
  | .float f => f.dsts.filterMap id ++ opndRegs f.srcs
  | .cvt c => c.d :: opndRegs c.srcs
  | .mem a => a.dsts.filterMap id ++
      (match a.addr.base with | .reg r _ => [r] | _ => []) ++ opndRegs a.srcs
  | .addr (.mapa _ _ d a b) => d :: opndRegs [a, b]
  | .mbarArrive b _ tx c _ _ _ st => b :: opndRegs [tx, c] ++ st.toList
  | .mbarWait p b _ par _ _ => p :: b :: opndRegs [par]
  | .barSyncN a b _ => opndRegs [a, b]
  | .warp w => w.dsts.filterMap id ++ opndRegs w.srcs
  | .tcLd ds ta _ _ => ds ++ [ta]
  | .tcSt ta ss _ => ta :: opndRegs ss
  | _ => []

/-- Register operand `k` of the instruction at `pc`. -/
@[expose] def regAt (pc k : Nat) : Nat :=
  (((kernel.code[pc]?).map fun ins => opRegs ins.op).getD []).getD k 0

/-! #### The hand-off and the setup

The register numbers are those of the decoded instructions; `CorrectionV5` checks each against
its operand (`regAt`). -/

/-- The warp index (`%r1`), the shared base (`%r2`), the leader rank (`%r7`), the statistics
credit barrier `+240` (`%r8`), `seqlen_k`, the barriers `+256`, `+192`, `+272`, the item count
and the item register. -/
abbrev rWarp : Nat := 336
abbrev rSb : Nat := 337
abbrev rLead : Nat := 342
abbrev rB240 : Nat := 343
abbrev rSk : Nat := 665
abbrev rB256 : Nat := 970
abbrev rB192 : Nat := 3250
abbrev rB272 : Nat := 3251
abbrev rTot : Nat := 3907
abbrev rWork : Nat := 3936

/-- The group index `k`, `%tid.x`, the row, the leader's P-ready barriers (`mapa` of `+144`,
`+152`), the parity registers of the item (`%r3602`, `%r3604`). -/
abbrev rK : Nat := 2704
abbrev rTid : Nat := 618
abbrev rRow : Nat := 619
abbrev rLead144 : Nat := 620
abbrev rLead152 : Nat := 621
abbrev rPh0 : Nat := 3937
abbrev rPh1 : Nat := 3939

/-- The named barriers `k + 3`, `k + 7`, the statistics slot `+4 ρ`, the barriers `+248`,
`+264`, `+200`, `+280`, `-n`, `%nclusterid.x`, `n - 1`. -/
abbrev rBar0 : Nat := 622
abbrev rBar1 : Nat := 623
abbrev rStat : Nat := 627
abbrev rB248 : Nat := 628
abbrev rB264 : Nat := 661
abbrev rB200 : Nat := 3252
abbrev rB280 : Nat := 3900
abbrev rNegN : Nat := 659
abbrev rNclus : Nat := 660
abbrev rNm1 : Nat := 662

/-- The Tensor Memory address of chunk `j` of stage `st`'s output columns. -/
abbrev rTm (st : Fin 2) (j : Fin 8) : Nat :=
  if st.val = 0 then 630 + j.val else if j.val = 0 then 629 else 637 + j.val

/-- The staging address of chunk `c` of stage `st` (the swizzled sixteen bytes of the row). -/
abbrev rStg (st : Fin 2) (c : Fin 8) : Nat :=
  if c.val = 0 then 625 + st.val else 644 + 7 * st.val + c.val

/-! #### The item and its trips -/

/-- `n ≤ 1` (the loop is skipped), the count `1` of the first credit, the trip counter. -/
abbrev rFirst : Nat := 298
abbrev rOne0 : Nat := 2733
abbrev rCtr : Nat := 3938

/-- The word `α` of stage `st`, its comparison with `1`, and the pair `(α, α)`. -/
abbrev rAl (st : Fin 2) : Nat := 663 + st.val
abbrev rLt (st : Fin 2) : Nat := 299 + 2 * st.val
abbrev rCp (st : Fin 2) : Nat := if st.val = 0 then 4814 else 4944

/-- The values a rescale load writes, and the halves of the products a rescale store reads. -/
@[expose] def rLd (st : Fin 2) (j : Fin 8) (p : Fin 16) : Nat := regAt (Site.rld st j).pc p
@[expose] def rRs (st : Fin 2) (j : Fin 8) (q : Fin 8) (h : Fin 2) : Nat :=
  regAt (Site.rst st j).pc (1 + 2 * q.val + h.val)

/-- The count `1` of the arrivals after a trip of stage `st`. -/
abbrev rOneT (st : Fin 2) : Nat := if st.val = 0 then 2991 else 3249

/-! #### The final part -/

/-- The count `1` of the arrivals of the final part, the word `l` of stage `st`, its
reciprocal and the pair of the reciprocal. -/
abbrev rOneF : Nat := 3253
abbrev rL (st : Fin 2) : Nat := if st.val = 0 then 3254 else 3577
abbrev rRcp (st : Fin 2) : Nat := if st.val = 0 then 3256 else 3579
abbrev rFp (st : Fin 2) : Nat := if st.val = 0 then 5068 else 5199

/-- The values a final load writes, and the half-precision words the stores read. -/
@[expose] def rFld (st : Fin 2) (j : Fin 8) (p : Fin 16) : Nat := regAt (Site.fld st j).pc p
@[expose] def rFw (st : Fin 2) (j : Fin 8) (q : Fin 8) : Nat :=
  regAt (Site.fst st j ⟨q.val / 4, by omega⟩ 0).pc (1 + q.val % 4)

/-! #### The registers of a state -/

/-- The prologue's hand-off the role reads. -/
@[expose] def entryRegs (L : Launch) (g : Nat) : List (Nat × Value) :=
  [(rWarp, b32 (warpOf L g)), (rSb, b32 (sb L)), (rLead, b32 0), (rB240, b32 (sb L + 240)),
   (rSk, b32 (skOf L)), (rB256, b32 (sb L + 256)), (rB192, b32 (sb L + 192)),
   (rB272, b32 (sb L + 272)), (rTot, b32 (totOf L)), (rWork, b32 (work L g 0))]

/-- The thread's place and the leader's barrier of stage 0, computed after the start barrier. -/
@[expose] def headRegs (L : Launch) (g : Nat) : List (Nat × Value) :=
  [(rK, b32 (kOf L g)), (rTid, b32 (tidOf L g)), (rRow, b32 (rowOf L g)),
   (rLead144, leadPtr L g 144), (rPh1, b32 1)]

/-- The registers the setup computes for all items. -/
@[expose] def setupRegs (L : Launch) (g : Nat) : List (Nat × Value) :=
  [(rB240, b32 (sb L + 240)), (rB256, b32 (sb L + 256)), (rB192, b32 (sb L + 192)),
   (rB272, b32 (sb L + 272)), (rTot, b32 (totOf L)), (rLead144, leadPtr L g 144),
   (rLead152, leadPtr L g 152), (rBar0, b32 (kOf L g + 3)), (rBar1, b32 (kOf L g + 7)),
   (rStat, b32 (sb L + 4 * rowOf L g)), (rB248, b32 (sb L + 248)),
   (rB264, b32 (sb L + 264)), (rB200, b32 (sb L + 200)), (rB280, b32 (sb L + 280)),
   (rNegN, b32 (neg32 (trips L))), (rNclus, b32 (nClusters L)), (rNm1, b32 (trips L - 1)),
    (rTm 0 0, b32 (tmem L g 256)), (rTm 0 1, b32 (tmem L g 272)), (rTm 0 2, b32 (tmem L g 288)),
    (rTm 0 3, b32 (tmem L g 304)), (rTm 0 4, b32 (tmem L g 320)), (rTm 0 5, b32 (tmem L g 336)),
    (rTm 0 6, b32 (tmem L g 352)), (rTm 0 7, b32 (tmem L g 368)), (rTm 1 0, b32 (tmem L g 384)),
    (rTm 1 1, b32 (tmem L g 400)), (rTm 1 2, b32 (tmem L g 416)), (rTm 1 3, b32 (tmem L g 432)),
    (rTm 1 4, b32 (tmem L g 448)), (rTm 1 5, b32 (tmem L g 464)), (rTm 1 6, b32 (tmem L g 480)),
    (rTm 1 7, b32 (tmem L g 496)), (rStg 0 0, b32 (stage L g 0 0)),
    (rStg 0 1, b32 (stage L g 0 1)), (rStg 0 2, b32 (stage L g 0 2)),
    (rStg 0 3, b32 (stage L g 0 3)), (rStg 0 4, b32 (stage L g 0 4)),
    (rStg 0 5, b32 (stage L g 0 5)), (rStg 0 6, b32 (stage L g 0 6)),
    (rStg 0 7, b32 (stage L g 0 7)), (rStg 1 0, b32 (stage L g 1 0)),
    (rStg 1 1, b32 (stage L g 1 1)), (rStg 1 2, b32 (stage L g 1 2)),
    (rStg 1 3, b32 (stage L g 1 3)), (rStg 1 4, b32 (stage L g 1 4)),
    (rStg 1 5, b32 (stage L g 1 5)), (rStg 1 6, b32 (stage L g 1 6)),
    (rStg 1 7, b32 (stage L g 1 7))]

/-- The registers of item `i`: its work item and the parities of its waits. -/
@[expose] def itemRegs (L : Launch) (g : Nat) (i : Nat) : List (Nat × Value) :=
  [(rWork, b32 (work L g i)), (rPh0, b32 (i % 2)), (rPh1, b32 ((i + 1) % 2))]

/-- The trip counter of trip `t`. -/
@[expose] def tripRegs (L : Launch) (t : Nat) : List (Nat × Value) :=
  [(rCtr, b32 ((neg32 (trips L) + t) % 2 ^ 32))]

/-- The registers of a site inside an item, beyond the setup and the item's. -/
@[expose] def innerRegs (L : Launch) (d : D) : List (Nat × Value) :=
  match d.site with
  | .sync 0 .first | .sync 1 .first => [(rFirst, .pred (decide (trips L ≤ 1)))]
  | .credit 0 => [(rFirst, .pred (decide (trips L ≤ 1))), (rOne0, b32 1)]
  | .sync _ .loop | .ldA _ | .rwait _ => tripRegs L d.t
  | .vote st => tripRegs L d.t ++ [(rAl st, d.aw), (rLt st, .pred (ltOne d.aw))]
  | .rld st j => tripRegs L d.t ++ [(rAl st, d.aw)] ++
      (if j.val = 0 then [] else [(rCp st, rcPair d)])
  | .rldW st j => tripRegs L d.t ++ [(rAl st, d.aw)] ++
      (if j.val = 0 then [] else [(rCp st, rcPair d)]) ++
      (List.finRange 16).map fun p => (rLd st j p, d.o.getD p.val (b32 0))
  | .rst st j => tripRegs L d.t ++ [(rAl st, d.aw), (rCp st, rcPair d)] ++
      (List.finRange 8).flatMap fun q =>
        (List.finRange 2).map fun h => (rRs st j q h, rs d q.val h.val)
  | .oFree st false => tripRegs L d.t ++ [(rOneT st, b32 1)]
  | .credit 1 => tripRegs L d.t ++ [(rOneT 0, b32 1)]
  | .credit 2 => tripRegs L d.t ++ [(rOneT 1, b32 1)]
  | .credit 4 => [(rOneF, b32 1), (rL 0, d.aw)]
  | .credit 5 => [(rOneF, b32 1), (rL 1, d.aw)]
  | .oWait st | .fWait st => [(rOneF, b32 1), (rRcp st, recipV d.aw)]
  | .fld st _ => [(rOneF, b32 1), (rRcp st, recipV d.aw), (rFp st, fcPair d)]
  | .fldW st j => [(rOneF, b32 1), (rRcp st, recipV d.aw), (rFp st, fcPair d)] ++
      (List.finRange 16).map fun p => (rFld st j p, d.o.getD p.val (b32 0))
  | .fst st j _ _ => [(rOneF, b32 1), (rRcp st, recipV d.aw), (rFp st, fcPair d)] ++
      (List.finRange 8).map fun q => (rFw st j q, fw d q.val)
  | _ => [(rOneF, b32 1)]

/-- **The registers of a state**: the hand-off before the setup, then the setup's, the item's and
the site's; at the tail only the drain's barrier and parity. -/
@[expose] def regsOf (L : Launch) (g : Nat) (d : D) : List (Nat × Value) :=
  match d.site with
  | .setMaxReg | .bar0 => entryRegs L g
  | .free 0 => entryRegs L g ++ headRegs L g
  | .free 1 => entryRegs L g ++ headRegs L g ++ [(rLead152, leadPtr L g 152)]
  | .tailWait => [(rB280, b32 (sb L + 280)), (rPh1, b32 ((d.i + 1) % 2))]
  | .barEnd | .exit => []
  | _ => setupRegs L g ++ itemRegs L g d.i ++ innerRegs L d

/-- **A concrete state of an abstract state**: at its site and sub-step, with the registers of
`regsOf`. -/
@[expose] def AtD (L : Launch) (g : Nat) (d : D) (t : TState) : Prop :=
  t.pc = d.site.pc ∧ t.sub = d.site.sub ∧ t.acc = [] ∧ t.fault = none ∧
    PTX.V5.Cert.Holds t.regs (regsOf L g d)

theorem atD_pc {L : Launch} {g : Nat} {d : D} {t : TState} (h : AtD L g d t) :
    t.pc = d.site.pc := h.1
theorem atD_sub {L : Launch} {g : Nat} {d : D} {t : TState} (h : AtD L g d t) :
    t.sub = d.site.sub := h.2.1
theorem atD_acc {L : Launch} {g : Nat} {d : D} {t : TState} (h : AtD L g d t) :
    t.acc = [] := h.2.2.1
theorem atD_fault {L : Launch} {g : Nat} {d : D} {t : TState} (h : AtD L g d t) :
    t.fault = none := h.2.2.2.1

/-- The role's first state, at its `setmaxnreg`. -/
@[expose, reducible] def start : D := { site := .setMaxReg }

/-- **The correction role as a site machine.** -/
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

/-! ### The event of a site -/

/-- The event a site performs: its program counter, kind and object. -/
@[expose] def Ev (L : Launch) (g : Nat) (d : D) (e : Event) : Prop :=
  e.pc = d.site.pc ∧
  match d.site with
  | .setMaxReg => ∃ inst, e.kind = .setMaxReg false 88 inst
  | .bar0 => e.kind = .bar 2 (some 416) .sync
  | .free st => ∃ rel sc, e.kind = .arrive (leadLoc L g (144 + 8 * st.val)) 0 1 rel sc
  | .sync st _ => e.kind = .bar (kOf L g + 3 + 4 * st.val) (some 64) .sync
  | .credit a =>
    ∃ rel sc, e.kind = .arrive (ownLoc L g (240 + 8 * (a.val % 2))) 0 1 rel sc
  | .ldA st => ∃ ac bs, e.kind = .rd ac bs ∧
    ac.loc = ownLoc L g (332 + 512 * st.val + 4 * rowOf L g)
  | .ldL st => ∃ ac bs, e.kind = .rd ac bs ∧
    ac.loc = ownLoc L g (332 + 512 * st.val + 4 * rowOf L g)
  | .vote _ => ∃ mask p b, e.kind = .vote mask p b
  | .rld st j =>
    ∃ vals, e.kind = .tc (.ld (tmem L g (256 + 128 * st.val + 16 * j.val)) vals .s32x32b)
  | .rldW _ _ | .fldW _ _ => e.kind = .tc .waitLd
  | .rst st j =>
    ∃ vals, e.kind = .tc (.st (tmem L g (256 + 128 * st.val + 16 * j.val)) vals .s32x32b)
  | .rwait _ => e.kind = .tc .waitSt
  | .oFree st _ => ∃ rel sc, e.kind = .arrive (leadLoc L g (144 + 8 * st.val)) 0 1 rel sc
  | .oWait st =>
    ∃ ok acq sc, e.kind = .wait (ownLoc L g (192 + 8 * st.val)) (d.i % 2) ok acq sc
  | .fWait st =>
    ∃ ok acq sc, e.kind = .wait (ownLoc L g (272 + 8 * st.val)) ((d.i + 1) % 2) ok acq sc
  | .fld st j =>
    ∃ vals, e.kind = .tc (.ld (tmem L g (256 + 128 * st.val + 16 * j.val)) vals .s32x32b)
  | .fst _ _ _ _ => ∃ ac bs, e.kind = .wr ac bs
  | .fence _ => e.kind = .fenceProxy (.async (some (.shared .cta))) none
  | .staged st => ∃ rel sc, e.kind = .arrive (ownLoc L g (256 + 8 * st.val)) 0 1 rel sc
  | .tailWait => ∃ ok acq sc, e.kind = .wait (ownLoc L g 280) ((d.i + 1) % 2) ok acq sc
  | .barEnd => e.kind = .bar 2 (some 416) .arrive
  | .exit => e.kind = .exit

end
end PTX.Kernels.FlashAttn4Fwd.Proof.Correction
