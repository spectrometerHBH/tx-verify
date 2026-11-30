-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.Fp16Gemm8192.Proof.Contracts
import Kernels.Fp16Gemm8192.Proof.Ref.UbCons
public import Kernels.Fp16Gemm8192.Proof.Support.Addresses
import Kernels.Fp16Gemm8192.Proof.Ref.GlobalWrites
import Kernels.Fp16Gemm8192.Proof.Ref.UbLoader
import Kernels.Fp16Gemm8192.Proof.Ref.RingUsers
import Kernels.Fp16Gemm8192.Proof.Ref.InputOps
import Kernels.Fp16Gemm8192.Proof.Ref.LoaderV5
import Kernels.Fp16Gemm8192.Proof.Ref.ConsumerV5Epilogue
public import Kernels.Fp16Gemm8192.Proof.Ref.CodeInst

public section

/-! # The kernel's tensor copies stay inside their maps

A tensor load of the loader reads the A or B map's 64 x 128 box at coordinates that the loader's
tile and K block fix, and a TMA store of a consumer writes the output map's 32 x 128 box at its
tile's coordinates: every slot of the box is inside the 8192 x 8192 matrix (`Loader.load_bounds`,
`Consumer.tma_bounds`), whatever the map's allocation class. -/

namespace PTX.Kernels.Fp16Gemm8192.Proof

open PTX PTX.Proof PTX.V5 PTX.V5.Core PTX.V5.Domain TensorDescriptor

noncomputable section

variable {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat} {t : TState}

/-- The origin a two-coordinate tensor instruction records from 32-bit integer coordinates below
`2 ^ 31`. -/
theorem origin_b32 {x1 x2 : Nat} (h1 : x1 < 2 ^ 31) (h2 : x2 < 2 ^ 31) :
    (fun axis : Fin 2 => (BitVec.ofNat 32 ([truncBits 32 (BitVec.ofNat 64 x1),
      truncBits 32 (BitVec.ofNat 64 x2)].getD axis.val 0).toNat).toInt) = tensorOrigin x1 x2 := by
  have e : ∀ x : Nat, x < 2 ^ 31 →
      (BitVec.ofNat 32 (truncBits 32 (BitVec.ofNat 64 x)).toNat).toInt = x := by
    intro x hx
    have h64 : x < 18446744073709551616 := by omega
    have h32 : x < 4294967296 := by omega
    simp [truncBits, BitVec.toInt_eq_toNat_cond, Nat.mod_eq_of_lt h64, Nat.mod_eq_of_lt h32]
    omega
  funext axis
  fin_cases axis
  · exact e x1 h1
  · exact e x2 h2

/-- Every slot of a tiled FP16 box of an 8192 x 8192 matrix whose origin leaves room for the box is
inside the matrix. -/
theorem tile_in_bounds {base bi bo ox oy : Nat} {sw : TensorSwizzle.Mode} {cls : AllocationClass}
    (hx : ox + bi ≤ 8192) (hy : oy + bo ≤ 8192) :
    ¬ TensorHasOob (encodeTiled .f16 base 8192 8192 16384 bi bo sw cls) (tensorOrigin ox oy)
      none := by
  rintro ⟨slot, hn⟩
  apply hn
  have hcolumn : slot.1.val < bi := by
    simpa [encodeTiled, TensorTile.count, TensorTile.step] using slot.1.isLt
  have hrow : slot.2.1.val < bo := by
    simpa [encodeTiled, TensorTile.rows, TensorTile.rowsOf, TensorTile.count, TensorTile.step] using
      slot.2.1.isLt
  have hindex : TensorTransfer.index slot = (fun axis : Fin 2 =>
      if axis.val = 0 then slot.1.val else slot.2.1.val) := by
    funext axis
    fin_cases axis <;> rfl
  intro axis
  simp only [TensorTransfer.coord, hindex]
  fin_cases axis <;>
    simp [geometry, encodeTiled, TensorTile.coord, TensorTile.step, tensorOrigin]
  all_goals omega

namespace Loader

/-- **The loader's loads read their map's box inside the matrix.** -/
theorem load_bounds (hpre : Pre P L mem0) (hg : g < L.threads) {d : D} {ins : Instr} (b : Fin 8)
    (j : Fin 3) (hs : d.site = .load b j) (hi : Inv d) (h : AtD L g d t)
    (hc : kernel.code[Ref.refPcs.loaderPc d.site]? = some ins) {e : Event} {o : Option TState}
    (hf : Fires (Ref.refPcs.loaderPc d.site) (eventTmpl Prod L g t ins.op) e o)
    {a : Nat} {sp : TensorCopy.Spec}
    (hk : e.kind = .tensorIssue a sp) : ¬ TensorHasOob sp.descriptor sp.origin sp.rows := by
  obtain ⟨M, base, cls, -, -, htm⟩ := load_tmpl hpre hg hi b j hs h hc
  rw [htm] at hf
  obtain ⟨rfl, -⟩ := hf
  simp only [Kind.tensorIssue.injEq] at hk
  obtain ⟨-, rfl⟩ := hk
  dsimp only
  have hm := hi.m; have hn := hi.n; have hq := hi.q; have hq8 := hi.q8
  have hb8 := b.isLt; have hj3 := j.isLt
  have hr : g / L.block % 2 < 2 := Nat.mod_lt _ (by decide)
  have hrow : loadRow d.m d.n (g / L.block % 2) j.val + 128 ≤ 8192 := by
    unfold loadRow outputRow
    split_ifs <;> omega
  rw [origin_b32 (by omega) (by omega)]
  exact tile_in_bounds (by omega) hrow

end Loader

namespace Consumer

/-- **The epilogue's TMA stores write their map's box inside the matrix.** -/
theorem tma_bounds (hpre : Pre P L mem0) {d : D} {ins : Instr} (hi : Inv d) (htid : tidOf L g < 256)
    {k : Fin 8} (hs : d.site = .tma k) (hat : (code L g).AtD (.inr (.cons d)) t)
    (hc : kernel.code[Ref.refPcs.consPc d.site]? = some ins) {e : Event} {o : Option TState}
    (hf : Fires (Ref.refPcs.consPc d.site) (eventTmpl Prod L g t ins.op) e o)
    {a : Nat} {sp : TensorStore.Spec}
    (hk : e.kind = .tensorStore a sp) : ¬ TensorHasOob sp.descriptor sp.origin sp.rows := by
  rw [tmpl_tma k hpre hi htid hs hat hc] at hf
  obtain ⟨rfl, -⟩ := hf
  simp only [Kind.tensorStore.injEq] at hk
  obtain ⟨-, rfl⟩ := hk
  dsimp only
  have hm := hi.m; have hn := hi.n; have hk8 := k.isLt
  have hw : tidOf L g / 32 / 4 < 2 := by omega
  have hr : g / L.block % 2 < 2 := Nat.mod_lt _ (by decide)
  rw [origin_b32 (by omega) (by omega)]
  exact tile_in_bounds (by omega) (by omega)

end Consumer

variable {X : Execution}

/-- **A tensor load reads its map's box inside the matrix.** -/
theorem tensor_bounds_fact (hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X)
    {k : Nat} {e : Event} {d : ThreadD} {a : Nat} {sp : TensorCopy.Spec} (hg : g < L.threads)
    (he : X.get (g, k) = some e) (hσ : Frame.stateAt (code L) X g k = some (some d))
    (hk : e.kind = .tensorIssue a sp) : ¬ TensorHasOob sp.descriptor sp.origin sp.rows := by
  have htr := Frame.trace (fun _ => sound hpre) hX hg
  obtain ⟨t, ins, o, hat, hinv, hc, hfire⟩ :=
    Frame.fired_site (fun _ => sound hpre) hX he hσ (.inl rfl)
  have hop : tensorOp ins.op = true := by
    cases h : tensorOp ins.op
    · exact absurd hk (notTensor_of_tensorOp h hfire a sp)
    · rfl
  obtain ⟨l, b, j, rfl, hs⟩ := load_state (OpPcsFast.mem kernel_load_pcs hc hop)
  exact Loader.load_bounds hpre hg b j hs hinv.1 hat hc hfire hk

/-- **A tensor store writes its map's box inside the matrix.** -/
theorem store_bounds_fact (hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X)
    {k : Nat} {e : Event} {d : ThreadD} {a : Nat} {sp : TensorStore.Spec} (hg : g < L.threads)
    (he : X.get (g, k) = some e) (hσ : Frame.stateAt (code L) X g k = some (some d))
    (hk : e.kind = .tensorStore a sp) : ¬ TensorHasOob sp.descriptor sp.origin sp.rows := by
  have htr := Frame.trace (fun _ => sound hpre) hX hg
  obtain ⟨t, ins, o, hat, hinv, hc, hfire⟩ :=
    Frame.fired_site (fun _ => sound hpre) hX he hσ (.inl rfl)
  obtain ⟨c, s, rfl, hs⟩ := store_state
    (OpPcsFast.mem kernel_store_pcs hc (fires_tensorStore_op hfire hk))
  exact Consumer.tma_bounds hpre hinv.1 hinv.2.1 hs hat hc hfire hk

end

end PTX.Kernels.Fp16Gemm8192.Proof
