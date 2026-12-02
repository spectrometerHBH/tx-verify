-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.InklingRelDecode.Proof.Lib.Word32
public import Kernels.InklingRelDecode.Proof.Contracts
public import Kernels.InklingRelDecode.Assumptions
public import Kernels.InklingRelDecode.Proof.Ref.SoftmaxV5Ev
public import Lemmas.V5.Core.Values
import Lemmas.V5.Arith

public section

namespace PTX.Kernels.InklingRelDecode.Proof.Loader
open PTX PTX.Proof

noncomputable section

-- Each election controls a pair of copies. Two pairs serve each page.
-- The pc of each site is the native machine's (`Ref.Loader.Site.pc`).
namespace Site
export Ref.Loader.Site (pc)
end Site

@[expose] def bits (v : Value) : BitVec 64 := Ref.Loader.bits v

@[expose] def finishPair (d : D) (p : Fin 4) : D :=
  match p.val with
  | 0 => {d with site := .warpBar 1}
  | 1 => {d with site := .page true}
  | 2 => {d with site := .warpBar 3}
  | _ =>
    let i := truncBits 32 (bits d.counter + 1)
    {d with counter := .bits 32 i, site := if i = bits d.limit then .endBar else .poll}

@[expose] def readResult (e : Event) (f : Value → D) : Option (Option D) := do
  let .rd _ bs := e.kind | none
  let v ← (rebuild 3 bs).toOption
  pure (some (f v))

/-- The two counter words and both page words are retained verbatim. If a local
instruction cannot consume a word, StepAtU admits the resulting terminal fault at
the crossing to the predicted site. -/
@[expose] def next (L : Launch) (g : Nat) (d : D) (e : Event) : Option (Option D) :=
  let go := fun s => some (some {d with site := s})
  match d.site with
  | .dec => go .first
  | .first => readResult e fun v => {d with counter := v, site := .second}
  | .second => readResult e fun v => {d with limit := v, site := .beginBar}
  | .beginBar => go (if toSigned 32 (bits d.limit) ≤ toSigned 32 (bits d.counter)
      then .endBar else .poll)
  | .poll => match e.kind with
    | .wait _ _ ok _ _ => go (if ok then .readyBar else .poll)
    | _ => none
  | .readyBar => go (if laneOf L g = 0 then .arrive else .page false)
  | .arrive => go (.page false)
  | .page false => readResult e fun v => {d with page0 := v, site := .warpBar 0}
  | .page true => readResult e fun v => {d with page1 := v, site := .warpBar 2}
  | .warpBar p => go (.elect p)
  | .elect p => match e.kind with
    | .elect _ _ lead =>
      if laneOf L g = lead then go (.copy p false) else some (some (finishPair d p))
    | _ => none
  | .copy p false => go (.copy p true)
  | .copy p true => some (some (finishPair d p))
  | .endBar => go .inc
  | .inc => go .dispatch
  | .dispatch => some none

open Word32

/-- The quotient of the signed counter by three as computed at 2365–2367. -/
@[expose] def quotient (i : BitVec 64) : BitVec 64 :=
  let hi := r32 (BitVec.ofInt 64 (toSigned 32 (r32 i) * 1431655766 / 2 ^ 32))
  add32 hi (shru hi 31)

@[expose] def wide (a c : BitVec 64) : BitVec 64 :=
  intBits 64 (intOf .s 32 (r32 a) * 4 + intOf .s 64 (truncBits 64 c))


end
end PTX.Kernels.InklingRelDecode.Proof.Loader
