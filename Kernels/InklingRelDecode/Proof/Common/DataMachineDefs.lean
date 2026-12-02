-- SPDX-License-Identifier: Apache-2.0
-- domain: consistent
module

public import Lemmas.V5.Progress.BarPhased
import Lemmas.Hw.Step.BarArrival
import Lemmas.Hw.Step.BulkWait
public import Kernels.InklingRelDecode.Proof.Prologue.Sites
public import Kernels.InklingRelDecode.Proof.Ref.Epilogue
public import Kernels.InklingRelDecode.Proof.Softmax.ControlStep

/-! ## Common.Data -/

section

public section
namespace PTX.Kernels.InklingRelDecode.Proof
open PTX.V5.Core (b32)
open PTX PTX.Proof Loader.Word32

noncomputable section

/-- The register values passed at pc 574. The signed quotient in 486 and
its nonnegative part in 487 remain distinct for arbitrary sequence words. -/
@[expose] def dataEntry (Q : Params) (L : Launch) (g : Nat) (w : Value) (d : Prologue.Control.D) :
    Softmax.Control.Entry :=
  let c := L.ctaidOf (g/L.block)
  let x := addi (Lib.word d.seq) 127
  let blocks := Prologue.Control.iters Q.splits (c.get .x) (Prologue.Control.div128 x)
  {base := w
   split := c.get .x
   qlen := (Prologue.Control.qlen d).toNat
   prior := Prologue.Control.subValue d.seq (Prologue.Control.subValue d.last d.first)
   nbias := (shru (Prologue.Control.positive (addi (Prologue.Control.past d) (-1023))) 7).toNat
   biasOffset := (andi (add32 x (shru (shrs x 31) 25)) (-128)).toNat
   blocks := blocks.toNat
   limit := (Prologue.Control.positive blocks).toNat
   head := c.get .y * 6
   firstWord := d.first
   stride := Q.strideRel
   splits := Q.splits
   tokens := Q.nTok
   rel := Q.relBase
   outBase := Q.oBase
   lseBase := Q.lseBase}

@[expose] def dataExit (Q : Params) (L : Launch) (g : Nat) (w : Value) (d : Prologue.Control.D) :=
  if d.site = .exit then some (dataEntry Q L g w d) else none

open Classical in
/-- The address numbers of the epilogue: those of the Softmax entry when it passed the handoff
checks (`Softmax.Control.Entry.Ok`), zeros otherwise. -/
@[expose] def epiAddr (e : Softmax.Control.Entry) : Epilogue.Control.Addr :=
  if h : (Ref.Mma.wordBits e.firstWord).isSome ∧ e.tokens * e.split + 11 < 2^31 then
    ⟨e.split,e.head,e.tokens,e.firstWord,e.outBase,e.lseBase,h⟩
  else ⟨0,0,0,b32 0,0,0,⟨rfl,by decide⟩⟩

@[expose] def epiEntry (e : Softmax.Control.Entry) (t : Nat) : Epilogue.Control.Entry :=
  ⟨e.base,decide (e.blocks=0 ∨ 2^31≤e.blocks),Softmax.Control.validRow e t,epiAddr e⟩

theorem epiEntry_eq' {e : Softmax.Control.Entry}
    (h : (Ref.Mma.wordBits e.firstWord).isSome ∧ e.tokens * e.split + 11 < 2^31) (t : Nat) :
    epiEntry e t = ⟨e.base,decide (e.blocks=0 ∨ 2^31≤e.blocks),Softmax.Control.validRow e t,
      ⟨e.split,e.head,e.tokens,e.firstWord,e.outBase,e.lseBase,h⟩⟩ := by
  simp only [epiEntry, epiAddr, h.1, h.2, and_self, ↓reduceDIte]

theorem epiEntry_eq {e : Softmax.Control.Entry} (ok : e.Ok) (t : Nat) :
    epiEntry e t = ⟨e.base,decide (e.blocks=0 ∨ 2^31≤e.blocks),Softmax.Control.validRow e t,
      ⟨e.split,e.head,e.tokens,e.firstWord,e.outBase,e.lseBase,
        ⟨ok.firstRegBits,ok.addrRange⟩⟩⟩ :=
  epiEntry_eq' ⟨ok.firstRegBits,ok.addrRange⟩ t

@[expose] def epiExit (d : Softmax.Control.D) : Option Unit :=
  if d.site = .epilogue then some () else none

end
end PTX.Kernels.InklingRelDecode.Proof

end
end

/-! ## Common.DataBounds -/

section

public section
namespace PTX.Kernels.InklingRelDecode.Proof
open PTX PTX.Proof Loader.Word32

private theorem limit_eq_DataBounds (b : BitVec 64) (hb : b.toNat<2^32) :
    (Prologue.Control.positive b).toNat = if b.toNat < 2^31 then b.toNat else 0 := by
  simp only [Prologue.Control.positive,scmpi,PTX.compare,r32,truncBits,BitVec.toNat_ofNat,
    toSigned,Int.reducePow]
  generalize b.toNat = z at hb ⊢
  split_ifs <;> simp_all <;> omega

private theorem toNat_andi_le (x : BitVec 64) (n : Int) :
    (andi x n).toNat ≤ (i32 n).toNat := by
  simp only [andi, BitVec.toNat_and]
  exact Nat.and_le_right

private theorem word_bound_DataBounds (v : BitVec 64) : (truncBits 32 v).toNat < 2^32 := by
  simp only [truncBits,BitVec.toNat_ofNat]; omega

theorem dataEntry_ok {Q L m g w d} (hp : Pre Q L m) (hg : g<L.threads)
    (words : Prologue.Control.Words d) : (dataEntry Q L g w d).Ok := by
  let split := (L.ctaidOf (g/L.block)).get .x
  let x := addi (Lib.word d.seq) 127
  let blocks := Prologue.Control.iters Q.splits split (Prologue.Control.div128 x)
  have hb : blocks.toNat < 2^32 := word_bound_DataBounds _
  refine ⟨hb,limit_eq_DataBounds blocks hb,words.1,word_bound_DataBounds _,?_,?_,
    Prologue.Control.key_range hp split (Lib.coordinate_bounds hp hg).1 x,?_⟩
  · change (shru _ 7).toNat < _
    change ((r32 _) >>> 7).toNat < _
    rw [BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow]
    unfold r32
    have := word_bound_DataBounds
        (Prologue.Control.positive (addi (Prologue.Control.past d) (-1023)))
    omega
  · change (andi _ (-128)).toNat < _
    exact lt_of_le_of_lt (toNat_andi_le ..) (by decide)
  · exact Lib.split_index_small hp (Lib.coordinate_bounds hp hg).1

theorem soft_initial_inv {Q L m g w d} (hp : Pre Q L m) (hg : g<L.threads)
    (words : Prologue.Control.Words d) :
    Softmax.Control.Inv (dataEntry Q L g w d) (g%L.block) {} := by
  refine ⟨dataEntry_ok hp hg words,?_,Nat.zero_le _,fun _ => rfl,?_,?_,?_,?_⟩
  · rw [hp.block]; omega
  · intro _ h; cases h
  · intro _ h; cases h
  · intro h; cases h
  · intro _ h; exact (h rfl).elim

end PTX.Kernels.InklingRelDecode.Proof

end
end
