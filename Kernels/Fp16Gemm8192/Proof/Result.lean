-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.Fp16Gemm8192.Proof.Contracts
public import Lemmas.Hw.Tcgen05.MemFloat
public import Lemmas.Kernel.Memory
public import Lemmas.Hw.Tcgen05.MmaOperandObservations
import Kernels.Fp16Gemm8192.Proof.Support

public section

section
/-! # The memory after a complete execution

Byte `z` of output element `(i, j)` has one writer (`OutputWrites`), which writes the dot
product's byte (`OutputValues`), so the final memory holds it and the element reads as the dot
product (`memFloat_float`); a global byte outside `D` has no writer (`GlobalWrites`), so the final
memory holds its launch content (`post_of`). -/

namespace PTX.Kernels.Fp16Gemm8192.Proof

open PTX

noncomputable section

set_option linter.unusedSectionVars false
variable [CodeParams]

namespace Result

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}

/-- A global byte outside `D` has no writer. -/
theorem frame (hw : GlobalWrites P X) {l : Loc} (hs : l.space = .global)
    (hout : ¬ (l.cta = 0 ∧ P.dBase ≤ l.addr ∧ l.addr < P.dBase + matrixBytes)) :
    ∀ w a bs, X.MemWrites w a bs → ¬ a.Covers l := by
  intro w a bs hm hc
  obtain ⟨hsp, hcta, hlo, hhi⟩ := hc
  obtain ⟨h1, h2, h3, h4, -⟩ := hw w a bs hm (hsp ▸ hs)
  rw [h1] at hhi
  exact hout ⟨hcta.trans h2, by omega, by omega⟩

/-- The final memory of a complete execution holds byte `z` of every output element's ideal
value, from the element byte's only writer. -/
theorem output_bytes (ho : OutputWrites P L X) (hv : OutputValues P L X) {m : FinalMem}
    (hf : IsFinal L mem0 X m) {i j z : Nat} (hi : i < 8192) (hj : j < 8192) (hz : z < 2) :
    m ((elementLoc P.dBase i j).at z) = some (some ((Value.float .f16 (dot P i j)).byteAt z)) := by
  obtain ⟨g, k, pc, a, sp, c, s, x, y, o, b, he, hσ, hs', hx, hy, hrow, hcol, ho', hb, hm,
    hu⟩ := ho i hi j hj z hz
  have hval := hv g k pc a sp c s x y z o b he hσ hs' hx hy hz ho' hb
  rw [hrow, hcol] at hval
  let l := (elementLoc P.dBase i j).at z
  have hcov : ({ loc := l, size := 1, acquire := false, release := false, scope := .cta } :
      Acc).Covers l := ⟨rfl, rfl, Nat.le_refl _, Nat.lt_succ_self _⟩
  have hmem := hf.unique hm hcov hu
  change m l = _
  simp only [hmem, hval, wbyte, l, Nat.sub_self, List.getElem?_cons_zero]

/-- **The final memory of a complete execution is the specified output**, from its writes. -/
theorem post_of (hw : GlobalWrites P X) (ho : OutputWrites P L X) (hv : OutputValues P L X)
    {m : FinalMem} (hf : IsFinal L mem0 X m) : Post P mem0 m :=
  ⟨fun _ hi _ hj => memFloat_float fun _ hz => output_bytes ho hv hf hi hj hz,
    fun _ hs hout => hf.unwritten (frame hw hs hout)⟩

end Result

end

end PTX.Kernels.Fp16Gemm8192.Proof
end

section
/-! # One tile per task of a cluster

A thread of cluster `c` holds tile `(m, n)` as its task `E` (`TaskTile`) when its trace shows it
(`Consumer.TileAt`): the first task is the cluster's own tile, which both CTAs of the pair name
alike (`claim_pair`); a later task is the tile of the CTA the response read after the thread's
successful response poll numbered `E - 1` claims, and two readers of one cluster read the same
response there (`AllResponsesAgree`, the read after a poll being of the response buffer by
`ThreadFacts.poll_read`). So a task has one tile (`taskTile_agree`). -/

namespace PTX.Kernels.Fp16Gemm8192.Proof

open PTX PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section

set_option linter.unusedSectionVars false
variable [CodeParams]

namespace Result

variable {L : Launch} {X : Execution}

/-- Thread `g'` of cluster `c` shows tile `(m, n)` as its task `E`. -/
@[expose] def TaskTile (L : Launch) (X : Execution) (c E m n : Nat) : Prop :=
  ∃ g' k', g' < L.threads ∧ g' / L.block / 2 = c ∧ k' ≤ (X.tr g').length ∧
    Consumer.TileAt L g' ((X.tr g').take k') E m n

/-- The two CTAs of a pair claim the same tile. -/
theorem claim_pair {a b : Nat} (h : a / 2 = b / 2) :
    Loader.claimM a = Loader.claimM b ∧ Loader.claimN a = Loader.claimN b := by
  simp only [Loader.claimM, Loader.claimN]
  constructor <;> split_ifs <;> omega

/-- The read of a thread's response after its successful response poll numbered `E`. -/
theorem readClaim_read (ht : ThreadFacts L X) {g k E x : Nat} (hg : g < L.threads)
    (hk : k ≤ (X.tr g).length) (h : Consumer.ReadClaim L g ((X.tr g).take k) E x) :
    ∃ j pc p acq sc pcr src bs rr,
      X.get (g, j) = some ⟨pc, .wait (Bar.loc L (g / L.block) ⟨.clc, 0, true⟩) p true acq sc⟩ ∧
      okPolls (Bar.loc L (g / L.block) ⟨.clc, 0, true⟩) ((X.tr g).take j) = E ∧
      X.get (g, j + 1) = some ⟨pcr, .rd src bs⟩ ∧
      src.SameFootprint ⟨⟨.shared, g / L.block, L.sharedBase + 144⟩, 16, false, false, .cta, 0,
          false⟩ ∧
      responseOf bs = some rr ∧ x = (rr.firstCta.map fun c => c.1.toNat).getD Loader.none32 :=
        by
  obtain ⟨j, pc, p, acq, sc, pcr, a, bs, rr, hj, hc, hj1, hr, hx⟩ := h
  have hl1 : j + 1 < ((X.tr g).take k).length := (List.getElem?_eq_some_iff.mp hj1).1
  simp only [List.length_take] at hl1
  rw [List.getElem?_take_of_lt (by omega)] at hj hj1
  rw [List.take_take, Nat.min_eq_left (by omega)] at hc
  obtain ⟨pcr', src, bs', hrd, hfp⟩ := ht.poll_read hg hj (by omega)
  have hj1' : X.get (g, j + 1) = some ⟨pcr, .rd a bs⟩ := hj1
  rw [hj1'] at hrd
  simp only [Option.some.injEq, Event.mk.injEq, Kind.rd.injEq] at hrd
  obtain ⟨rfl, rfl, rfl⟩ := hrd
  exact ⟨j, pc, p, acq, sc, pcr, a, bs, rr, hj, hc, hj1', hfp, hr, hx⟩

/-- **A task of a cluster has one tile.** -/
theorem taskTile_agree (ht : ThreadFacts L X) (hag : AllResponsesAgree L X) {c E m n m' n' : Nat}
    (h1 : TaskTile L X c E m n) (h2 : TaskTile L X c E m' n') : m = m' ∧ n = n' := by
  obtain ⟨g1, k1, hg1, hc1, hk1, ht1⟩ := h1
  obtain ⟨g2, k2, hg2, hc2, hk2, ht2⟩ := h2
  rcases ht1 with ⟨hE, rfl, rfl⟩ | ⟨x1, hE1, hr1, hx1, rfl, rfl⟩ <;>
    rcases ht2 with ⟨hE', rfl, rfl⟩ | ⟨x2, hE2, hr2, hx2, rfl, rfl⟩
  · exact claim_pair (by omega)
  · omega
  · omega
  · obtain ⟨j1, pc1, p1, acq1, sc1, pcr1, src1, bs1, rr1, hw1, hc1', hd1, hf1, hrr1, hx1'⟩ :=
      readClaim_read ht hg1 hk1 hr1
    obtain ⟨j2, pc2, p2, acq2, sc2, pcr2, src2, bs2, rr2, hw2, hc2', hd2, hf2, hrr2, hx2'⟩ :=
      readClaim_read ht hg2 hk2 hr2
    have hbs := hag c g1 g2 j1 j2 pc1 pc2 p1 p2 pcr1 pcr2 acq1 acq2 sc1 sc2 src1 src2 bs1 bs2
      hc1 hc2 hw1 hw2 (hc1'.trans hc2'.symm) hd1 hf1 hd2 hf2
    subst hbs
    rw [hrr1] at hrr2
    obtain rfl := Option.some.inj hrr2
    rw [hx1', ← hx2']
    exact ⟨rfl, rfl⟩

end Result

end
end PTX.Kernels.Fp16Gemm8192.Proof
end

section
/-! # The values of the MMAs

An MMA of K step `j` at slot `s` of its task's block `M % 128` (its thread's commits `M`) is the
task's MMA number `4 (M % 128) + j`; its operands are the elements of the task's tile at K index
`64 (M % 128) + 16 j + kk` (`operand_value`): the copy its operand bytes come from
(`OperandValues`) is the loader's load of the same block of the same task
(`ThreadFacts.loader_block`, `ThreadFacts.tensor_issue` against `ThreadFacts.mma_block`), whose tile
is the task's (`taskTile_agree`). By induction along the thread, a completed MMA leaves at cell
`(row, col)` the prefix of the dot product over its task's MMAs so far (`mma_value`): the task's
first MMA overwrites, and an accumulating MMA adds its 16 terms to the previous MMA of its task, its
accumulator source (`MmaAccSources`, `ThreadFacts.mma_prev`). -/

namespace PTX.Kernels.Fp16Gemm8192.Proof

open PTX PTX.V5 PTX.V5.Core PTX.V5.Domain TcMma

noncomputable section

set_option linter.unusedSectionVars false
variable [CodeParams]

namespace Result


variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}

/-- The cells an MMA of a warp writes do not depend on its stage or K step. -/
theorem writeCell_step (L : Launch) (cta w sl j sl' j' d : Nat) (mask : List Nat) (row col : Nat) :
    writeCell (InputRing.mmaSpec L cta w sl j) d mask row col =
      writeCell (InputRing.mmaSpec L cta w sl' j') d mask row col := rfl

/-- The row of the output an MMA's accumulator row `row` is, in tile row `m`. -/
@[expose] def accRow (m w row : Nat) : Nat := outputRow m (row / 128) (w % 2) (row % 128)

/-- **An MMA's operand elements.** Element `(row, kk)` of an MMA of K step `jj` at block `M % 128`
of task `M / 128` with tile `(tm, tn)` is `A`'s element of row `accRow tm w row`, or `B`'s element
of row `256 tn + row`, at K index `64 (M % 128) + 16 jj + kk`. -/
theorem operand_value (hX : Consistent L kernel Prod mem0 X) (ht : ThreadFacts L X)
    (hov : OperandValues P L X) (hag : AllResponsesAgree L X) {g km pc dst : Nat}
    {sp : OperandSpec} {acc : Bool} {mask : List Nat} {m : Mma.D} {s jj : Fin 4}
    {ops : AsyncCopy.MmaOperands}
    (he : X.get (g, km) = some ⟨pc, .tc (.mma dst sp acc mask)⟩)
    (hσ : V5.Frame.stateAt (code L) X g km = some (some (.inr (.mma m)))) (hs : m.site = .mma s jj)
    (hops : X.async.mmaOperands (g, km) = some ops) {tm tn : Nat}
    (htile : TaskTile L X (g / L.block / 2) (mmaCount L g ((X.tr g).take km) / 128) tm tn)
    (isB : Bool) {row kk : Nat} (hrow : row < 256) (hkk : kk < 16) :
    Assumption.idealMmaElement (.f16 .f16 .f32) (if isB then .b else .a)
        (if isB then ops.b else ops.a) row kk =
      .ok ((if isB then P.b else P.a)
        (if isB then 256 * tn + row else accRow tm (g % L.block / 32) row)
        (64 * (mmaCount L g ((X.tr g).take km) % 128) + 16 * jj.val + kk)) := by
  have hg := V5.Frame.lt_of_get hX he
  obtain ⟨gw, kw, pcw, alw, spw, lw, bw, jw, hgw, hσw, hsw, hcta, hslot, hjw, hcnt, hval⟩ :=
    hov g km pc dst sp acc mask m s jj ops he hσ hs hops isB row kk hrow hkk
  have hgwl := V5.Frame.lt_of_get hX hgw
  obtain ⟨hlc, hq8, hq128, hrank, htw, hm16, hn32, horig, -⟩ := ht.loader_block hgwl hgw hσw hsw
  obtain ⟨l', b', j', hd', hs', -, ⟨base, cls, origin, hspw, -⟩, -, hic⟩ :=
    ht.tensor_issue hgwl hgw hσw rfl
  simp only [Sum.inr.injEq, Prologue.Role.loader.injEq] at hd'
  subst hd'
  rw [hsw] at hs'
  simp only [Loader.Site.load.injEq] at hs'
  obtain ⟨rfl, rfl⟩ := hs'
  obtain ⟨hMq, hq4, hcm, -, -⟩ := ht.mma_block hg he hσ hs
  have hcl : gw / L.block / 2 = g / L.block / 2 := by omega
  have hfull : Loader.fullOf L gw (InputRing.slotOf bw) = InputRing.fullLoc L (g / L.block / 2) s :=
    by
    simp only [Loader.fullOf, hcl, hslot]
  rw [hfull, hcnt, hcm] at hic
  simp only [Loader.emptyOf] at hic
  rw [hrank] at hic
  have hsb : (InputRing.slotOf bw).val = bw.val % 4 := rfl
  rw [hslot] at hsb
  have hb8 := bw.isLt
  have hs4 := s.isLt
  -- the load's block is the MMA's block
  have hM : mmaCount L g ((X.tr g).take km) =
      128 * okPolls (Bar.loc L (gw / L.block) ⟨.clc, 0, true⟩) ((X.tr gw).take kw) + lw.q +
        bw.val := by
    rw [hslot] at hic
    omega
  have hE : mmaCount L g ((X.tr g).take km) / 128 =
      okPolls (Bar.loc L (gw / L.block) ⟨.clc, 0, true⟩) ((X.tr gw).take kw) := by omega
  have hR : mmaCount L g ((X.tr g).take km) % 128 = lw.q + bw.val := by omega
  -- the load's tile is the task's
  have htw' : TaskTile L X (g / L.block / 2) (mmaCount L g ((X.tr g).take km) / 128) lw.m lw.n :=
    ⟨gw, kw, hgwl, hcl, (List.getElem?_eq_some_iff.mp hgw).1.le, by rw [hE]; exact htw⟩
  obtain ⟨rfl, rfl⟩ := taskTile_agree ht hag htw' htile
  -- the box's origin
  have hout : spw.outer = 1 := by rw [hspw]; rfl
  have ho0 := horig ⟨0, by omega⟩
  have ho1 := horig ⟨1, by omega⟩
  have h0 : (spw.origin 0).toNat = 64 * (lw.q + bw.val) := by
    have : (0 : Fin (spw.outer + 1)) = ⟨0, by omega⟩ := rfl
    rw [this, ho0]; simp only [↓reduceIte, Int.toNat_natCast]
  have h1 : (spw.origin 1).toNat = (if jw.val < 2 then outputRow lw.m (gw / L.block % 2) jw.val 0
      else 256 * lw.n + 128 * (gw / L.block % 2)) := by
    have : (1 : Fin (spw.outer + 1)) = ⟨1, by omega⟩ := Fin.ext (by simp [hout])
    rw [this, ho1]; simp only [one_ne_zero, ↓reduceIte, Int.toNat_natCast]
  rw [hval, h0, h1, hR]
  have hr : gw / L.block % 2 = row / 128 := by omega
  cases isB
  · simp only [Bool.false_eq_true, ↓reduceIte] at hjw ⊢
    simp only [hjw, show g % L.block / 32 % 2 < 2 from Nat.mod_lt _ (by decide), ↓reduceIte, hr,
      accRow, outputRow]
    congr 2
    omega
  · simp only [↓reduceIte] at hjw ⊢
    simp only [hjw, show ¬ (2 < 2) by omega, ↓reduceIte, hr]
    congr 2 <;> omega


/-- The kernel's profile evaluates its FP16 MMAs by the ideal-real rule. -/
theorem eval_prod {d : Descriptor} (hkind : d.kind = .f16 .f16 .f32) (acc : Bool)
    (a b : List (Option Byte)) (old : Option Value) (row col : Nat) :
    TcMma.eval Prod d acc a b old row col = Assumption.execIdealMma d acc a b old row col := by
  simp [TcMma.eval, hkind, Assumptions.idealArith, Assumption.idealReal]

/-- The operand byte counts of the kernel's MMA descriptor. -/
theorem mmaDescriptor_bytes' :
    (if InputRing.mmaDescriptor.ws = true ∧ InputRing.mmaDescriptor.m < 128 then 128
      else InputRing.mmaDescriptor.m) * InputRing.mmaDescriptor.kind.k *
      InputRing.mmaDescriptor.kind.width = InputRing.mmaDescriptor.m * 16 * 2 ∧
    InputRing.mmaDescriptor.n * InputRing.mmaDescriptor.kind.k *
      InputRing.mmaDescriptor.kind.width = InputRing.mmaDescriptor.n * 16 * 2 := by
  decide

/-- **A completed MMA's value**: at cell `(row, col)`, the prefix of the dot product of its task's
tile over its task's MMAs up to it. -/
theorem mma_value (hX : Consistent L kernel Prod mem0 X) (ht : ThreadFacts L X)
    (hov : OperandValues P L X) (hag : AllResponsesAgree L X) (hacs : MmaAccSources L X) :
    ∀ k g pc dst sp acc mask (m : Mma.D) (s jj : Fin 4),
      X.get (g, k) = some ⟨pc, .tc (.mma dst sp acc mask)⟩ →
      V5.Frame.stateAt (code L) X g k = some (some (.inr (.mma m))) → m.site = .mma s jj →
      X.async.mmaDone (g, k) = true → ∀ tm tn,
      TaskTile L X (g / L.block / 2) (mmaCount L g ((X.tr g).take k) / 128) tm tn →
      ∀ row col cell, row < 256 → col < 256 → writeCell sp dst mask row col = some cell →
      TcMma.Result L Prod X (g, k) cell (.float .f32 (prefixDot P (accRow tm (g % L.block / 32) row)
        (256 * tn + col) (16 * (4 * (mmaCount L g ((X.tr g).take k) % 128) + jj.val + 1)))) := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro g pc dst sp acc mask m s jj he hσ hs hd tm tn htile row col cell hr hc hpos
  have hg := V5.Frame.lt_of_get hX he
  obtain ⟨m', s', j', hd', hs', -, hsp, -⟩ := ht.mma_issue hg he hσ rfl
  simp only [Sum.inr.injEq, Prologue.Role.mma.injEq] at hd'
  subst hd'
  rw [hs] at hs'
  simp only [Mma.Site.mma.injEq] at hs'
  obtain ⟨rfl, rfl⟩ := hs'
  obtain ⟨hMq, hq4, -, -, hacc⟩ := ht.mma_block hg he hσ hs
  -- the operands
  have hst := hX.tma.2.1.2 (g, k) hd
  obtain ⟨ops, hops⟩ : ∃ ops, X.async.mmaOperands (g, k) = some ops := by
    cases h : X.async.mmaOperands (g, k) with
    | none => simp [AsyncCopy.Snapshot.mmaStarted, h] at hst
    | some ops => exact ⟨ops, rfl⟩
  obtain ⟨-, hla, hlb⟩ := hX.mma_observation_shape ⟨pc, he⟩ hops
  have hsd : sp.descriptor = InputRing.mmaDescriptor := by rw [hsp]; rfl
  rw [hsd] at hla hlb
  rw [mmaDescriptor_bytes'.1] at hla
  rw [mmaDescriptor_bytes'.2] at hlb
  set M := mmaCount L g ((X.tr g).take k) with hMdef
  have ha : ∀ kk < 16, Assumption.idealMmaElement (.f16 .f16 .f32) .a ops.a row kk =
      .ok (P.a (accRow tm (g % L.block / 32) row) (16 * (4 * (M % 128) + jj.val) + kk)) := by
    intro kk hkk
    have := operand_value hX ht hov hag he hσ hs hops htile false hr hkk
    simp only [Bool.false_eq_true, ↓reduceIte] at this
    rw [this]
    congr 2
    omega
  have hb : ∀ kk < 16, Assumption.idealMmaElement (.f16 .f16 .f32) .b ops.b col kk =
      .ok (P.b (256 * tn + col) (16 * (4 * (M % 128) + jj.val) + kk)) := by
    intro kk hkk
    have := operand_value hX ht hov hag he hσ hs hops htile true hc hkk
    simp only [↓reduceIte] at this
    rw [this]
    congr 2
    omega
  have hkind : sp.descriptor.kind = .f16 .f16 .f32 := by rw [hsd]; rfl
  have hv : TcMma.Valid sp.descriptor := by rw [hsd]; decide
  have hr' : row < sp.descriptor.m := by rw [hsd]; exact hr
  have hc' : col < sp.descriptor.n := by rw [hsd]; exact hc
  have hneg : sp.descriptor.negateA = false ∧ sp.descriptor.negateB = false := by
    rw [hsd]; exact ⟨rfl, rfl⟩
  have hws : sp.descriptor.ws = false := by rw [hsd]; rfl
  rw [← hsd] at hla hlb
  cases hacc' : acc
  · -- the task's first MMA overwrites
    have hfirst : M % 128 = 0 ∧ jj.val = 0 := by
      rw [hacc'] at hacc
      simp [Mma.accumulates] at hacc
      omega
    rw [hacc'] at he
    refine .overwrite ⟨pc, he⟩ hpos hops ?_
    rw [eval_prod hkind]
    have h := execIdealMma_segment (P := P) (globalRow := accRow tm (g % L.block / 32) row)
      (globalCol := 256 * tn + col) (first := 0) (old := none) (accumulate := false)
      hkind hv hr' hc' hla hlb hws hneg.1 hneg.2
      (fun kk hkk => by simpa [hfirst] using ha kk hkk)
      (fun kk hkk => by simpa [hfirst] using hb kk hkk)
      (show Assumption.idealMmaAccumulator .f32 false none = .ok 0 from rfl)
    rw [h]
    simp only [segmentDot_from_zero, add_zero, hfirst]
  · -- an accumulating MMA adds its terms to the previous MMA of its task
    rw [hacc'] at he hacc
    obtain ⟨k', hk', ⟨d', s', a', mask', hi'⟩, hd', hnb, hsrc⟩ :=
      hacs g k dst sp mask ⟨pc, he⟩ hd
    have hkl : k < (X.tr g).length := (List.getElem?_eq_some_iff.mp he).1
    obtain ⟨k'', m'', s'', j'', hk'', hσ'', hs'', ⟨pc'', d'', sp'', a'', mask'', he''⟩, hnb'',
      hKidx, hE⟩ := ht.mma_prev hg hkl hσ hs hacc.symm
    have hkk : k' = k'' := by
      rcases Nat.lt_trichotomy k' k'' with h1 | h1 | h1
      · exact absurd he'' (hnb k'' pc'' d'' sp'' a'' mask'' h1 hk'')
      · exact h1
      · obtain ⟨pci, hei⟩ := hi'
        exact absurd hei (hnb'' k' pci d' s' a' mask' h1 hk')
    subst hkk
    obtain ⟨pci, hei⟩ := hi'
    rw [hei] at he''
    simp only [Option.some.injEq, Event.mk.injEq, Kind.tc.injEq, TcKind.mma.injEq] at he''
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := he''
    obtain ⟨m3, s3, j3, hd3, hs3, -, hsp3, -⟩ := ht.mma_issue hg hei hσ'' rfl
    simp only [Sum.inr.injEq, Prologue.Role.mma.injEq] at hd3
    subst hd3
    rw [hs''] at hs3
    simp only [Mma.Site.mma.injEq] at hs3
    obtain ⟨rfl, rfl⟩ := hs3
    obtain ⟨hdst', hmask'⟩ := ht.mma_dst hg hei hσ'' rfl
    obtain ⟨hdst, hmask⟩ := ht.mma_dst hg he hσ rfl
    have hpos' : writeCell s' d' mask' row col = some cell := by
      rw [hsp3, hdst', hmask', ← hpos, hsp, hdst, hmask]
      exact writeCell_step L _ _ _ _ _ _ _ _ _ _
    have hIH := ih k' hk' g pci d' s' a' mask' m'' s'' j'' hei hσ'' hs'' hd' tm tn
      (by rw [hE]; exact htile) row col cell hr hc hpos'
    have hfirst : 16 * (4 * (mmaCount L g ((X.tr g).take k') % 128) + j''.val + 1) =
        16 * (4 * (M % 128) + jj.val) := by omega
    rw [hfirst] at hIH
    refine .accumulate ⟨pc, he⟩ hpos hops hIH (hsrc row col cell hpos) ?_
    rw [eval_prod hkind]
    have hp : Assumption.idealMmaAccumulator .f32 true
        (some (.float .f32 (prefixDot P (accRow tm (g % L.block / 32) row) (256 * tn + col)
          (16 * (4 * (M % 128) + jj.val))))) =
        .ok (prefixDot P (accRow tm (g % L.block / 32) row) (256 * tn + col)
          (16 * (4 * (M % 128) + jj.val))) := by
      simp [Assumption.idealMmaAccumulator, valFloat]
      rfl
    have h := execIdealMma_segment (P := P) (globalRow := accRow tm (g % L.block / 32) row)
      (globalCol := 256 * tn + col) (first := 16 * (4 * (M % 128) + jj.val))
      hkind hv hr' hc' hla hlb hws hneg.1 hneg.2 ha hb hp
    rw [h]
    have hadd : segmentDot P (accRow tm (g % L.block / 32) row) (256 * tn + col)
        (16 * (4 * (M % 128) + jj.val)) 16 +
        prefixDot P (accRow tm (g % L.block / 32) row) (256 * tn + col)
          (16 * (4 * (M % 128) + jj.val)) =
        prefixDot P (accRow tm (g % L.block / 32) row) (256 * tn + col)
          (16 * (4 * (M % 128) + jj.val + 1)) := by
      rw [add_comm, show 16 * (4 * (M % 128) + jj.val + 1) =
        16 * (4 * (M % 128) + jj.val) + 16 by ring, ← prefixDot_add]
    rw [hadd]

end Result

end
end PTX.Kernels.Fp16Gemm8192.Proof
end

section
/-! # The values the output's TMA stores write

A consumer's TMA store of slice `s` writes at slot `(x, y, z)` the byte it read there
(`TensorStore.CopyOk`), the byte its group's thread of row `y` wrote in the slice
(`StagingValues`): byte `z` of the half of accumulator entry `32 s + x` (`storeWord_byte`,
`ThreadFacts.cons_slice_values`), since the load of the entry's chunk returned single-precision
floats (`LoadWords`). That entry is a word of the thread's load of its tile, which
reads the producer's last MMA of the task of the tile (`LoadSources`,
`ThreadFacts.acc_commit_last`): the output barrier counts make the load's tile the TMA store's task
(`ThreadFacts.cons_tma_epoch`), whose tile the TMA store's thread holds (`ThreadFacts.store_tile`).
The last MMA of a task leaves the full dot product (`mma_value`), a single-precision float the load
returns as it is (`TcMma.LoadReadOk`), and its half is the half-precision dot product
(`output_values`). -/

namespace PTX.Kernels.Fp16Gemm8192.Proof

open PTX PTX.V5 PTX.V5.Core PTX.V5.Domain TcMma

noncomputable section

set_option linter.unusedSectionVars false
variable [CodeParams]

namespace Result

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}

/-- Byte `2 (x % 2) + z` of the word a staging store of element `(x / 8, x / 2 % 4)` of slice `s`
writes is byte `z` of the half of accumulator entry `32 s + x`, when that entry and the other one of
its pair are single-precision floats. -/
theorem storeWord_byte (acc : Nat → Value) (s : Nat) {x z : Nat} (hz : z < 2)
    (hf : ∀ i, i / 2 = x / 2 → ∃ r, acc (32 * s + i) = .float .f32 r) :
    (Consumer.storeWord acc s (x / 8) (x / 2 % 4)).toBytes[2 * (x % 2) + z]? =
      some ((half (acc (32 * s + x))).byteAt z) := by
  have hv : ∀ i, i / 2 = x / 2 → ∃ r, valFloat .f32 (acc (32 * s + i)) = .ok r := fun i hi => by
    obtain ⟨r, hr⟩ := hf i hi
    exact ⟨r, by rw [hr]; simp [valFloat, pure, Except.pure]⟩
  obtain ⟨r0, h0⟩ := hv (8 * (x / 8) + 2 * (x / 2 % 4)) (by omega)
  obtain ⟨r1, h1⟩ := hv (8 * (x / 8) + 2 * (x / 2 % 4) + 1) (by omega)
  have hw : Consumer.storeWord acc s (x / 8) (x / 2 % 4) =
      .pair (half (acc (32 * s + 8 * (x / 8) + 2 * (x / 2 % 4))))
        (half (acc (32 * s + 8 * (x / 8) + 2 * (x / 2 % 4) + 1))) := by
    rw [show 32 * s + (8 * (x / 8) + 2 * (x / 2 % 4)) =
      32 * s + 8 * (x / 8) + 2 * (x / 2 % 4) by omega] at h0
    rw [show 32 * s + (8 * (x / 8) + 2 * (x / 2 % 4) + 1) =
      32 * s + 8 * (x / 8) + 2 * (x / 2 % 4) + 1 by omega] at h1
    exact cvtPairV_of_valFloat h1 h0
  have h2 : ∀ v : Value, (half v).bytes = 2 := fun v => rfl
  have hlen : (Consumer.storeWord acc s (x / 8) (x / 2 % 4)).bytes = 4 := by
    rw [hw]; simp only [Value.bytes, h2]
  rw [Value.toBytes, List.getElem?_map, hlen, List.getElem?_range (by omega), hw]
  simp only [Option.map_some, Option.some.injEq, Value.byteAt, h2]
  rcases Nat.mod_two_eq_zero_or_one x with h | h <;> simp only [h] <;> split_ifs with hc
  · congr 3 <;> omega
  · omega
  · omega
  · congr 3 <;> omega

/-- A single-precision word contains only itself. -/
theorem word_f32 {r : ℝ} {w : Value} (h : WordContains (.float .f32 r) w) : w = .float .f32 r := by
  rcases h with ⟨-, h⟩ | ⟨h, -⟩
  · exact h
  · simp [Value.bytes, FloatFmt.bytes] at h

/-- **The output values.** Every byte a consumer's TMA store writes is its element's byte of the
half-precision dot product. -/
theorem output_values (hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X)
    (ht : ThreadFacts L X)
    (hub : ∀ g j pc f, X.get (g, j) ≠ some ⟨pc, .ub f⟩) (hsv : StagingValues L X)
    (hls : LoadSources L X) (hacs : MmaAccSources L X) (hov : OperandValues P L X)
    (hag : AllResponsesAgree L X) (hw : TmemWords L X) (hsg : SyncGuarded L kernel X)
    (hlw : LoadWords X) :
    OutputValues P L X := by
  intro h k pc a sp c s x y z o b he hσ hs hx hy hz ho hwb
  have hh := V5.Frame.lt_of_get hX he
  -- the store writes the byte it read
  obtain ⟨⟨addr, pci, hiss⟩, -, hcopy⟩ := hX.store (h, k) o ho
  have hosp : o.spec = sp := by
    have h1 := Option.some.inj (he.symm.trans hiss)
    simp only [Event.mk.injEq, Kind.tensorStore.injEq] at h1
    exact h1.2.2.symm
  obtain ⟨s0, hs0, -, hcm, hcn, -, hred, -, htile⟩ := ht.store_tile hh he hσ
  rw [hs] at hs0
  cases hs0
  have hrb : TensorStore.readByte o x y z = some b := by
    unfold TensorStore.writeByte at hwb
    unfold TensorStore.readByte
    obtain ⟨slot, hsl, hw'⟩ := Option.bind_eq_some_iff.mp hwb
    obtain ⟨-, src, hrd, hbs⟩ := hcopy.writes slot b hw'
    rw [hsl]
    simp only [Option.bind_some, hrd, hbs (by rw [hosp]; exact hred)]
  -- the staging store of the row's thread
  obtain ⟨g', i', c', pc', a', bs, hg', hi', hσ', hs', hob, hwr, hbyte⟩ :=
    hsv h k pc a sp c s x y z o b he hσ hs hx hy hz ho hrb
  have hg'l := V5.Frame.lt_of_get hX hwr
  obtain ⟨hbytes, hloads, hO'⟩ := ht.cons_slice_values hg'l (hub g') hi' hσ' hs'
  obtain ⟨pcw, aw, bsw, hwget, hbsw⟩ := hbytes (4 * (x / 8) + x / 2 % 4) (by omega)
  rw [hwr] at hwget
  simp only [Option.some.injEq, Event.mk.injEq, Kind.wr.injEq] at hwget
  obtain ⟨-, -, rfl⟩ := hwget
  -- the entry and the other one of its pair are words of the load of their chunk
  have hf : ∀ i, i / 2 = x / 2 → ∃ r, c'.acc (32 * s.val + i) = .float .f32 r := by
    intro i hi
    obtain ⟨_, pcl, vals, -, hld, hvals, -⟩ := hloads ((32 * s.val + x) / 16) (by omega)
    have hv := hvals ((32 * s.val + i) % 16) (by omega)
    rw [show 16 * ((32 * s.val + x) / 16) + (32 * s.val + i) % 16 = 32 * s.val + i by omega]
      at hv
    exact hlw _ _ _ _ ⟨pcl, hld⟩ _ (List.mem_of_getElem? hv)
  rw [hbsw, show (4 * (x / 8) + x / 2 % 4) / 4 = x / 8 by omega,
    show (4 * (x / 8) + x / 2 % 4) % 4 = x / 2 % 4 by omega, storeWord_byte _ _ hz hf] at hbyte
  obtain rfl := (Option.some.inj hbyte).symm
  -- the load of the entry's chunk
  obtain ⟨kl, pcl, vals, hkl, hld, hvals, harr⟩ := hloads ((32 * s.val + x) / 16) (by omega)
  have hw16 : (32 * s.val + x) % 16 < vals.length := by
    have := hvals ((32 * s.val + x) % 16) (by omega)
    exact (List.getElem?_eq_some_iff.mp this).1
  obtain ⟨g, jc, mm, pcm, dst, sp2, acc2, mask2, cell, value, hgl, hgc, hgw, hjc, hσc, hsc, hcnt,
    hem, hwc, hdone, hrs⟩ := hls g' kl _ vals .s32x32b _ ⟨pcl, hld⟩ hw16
  obtain ⟨hj2, ⟨m2, hσ2, hs2⟩, -, -, hMc⟩ := ht.acc_commit_last hgl hjc hσc hsc
  -- the load's tile is the TMA store's task
  obtain ⟨hOh, hPh⟩ := ht.cons_tma_epoch hh hσ hs
  have hblock := hpre.block
  simp only [Consumer.tidOf] at hO' harr hld hOh hPh hg' hwc
  have hcta : g' / L.block = h / L.block := by rw [hg', hblock]; omega
  have htid' : g' % L.block = 128 * (h % L.block / 32 / 4) + y := by
    rw [hg', hblock]; omega
  -- the task of the load's tile
  have hE : mmaCount L g ((X.tr g).take (jc - 2)) / 128 =
      okPolls (Bar.loc L (h / L.block) ⟨.clc, 0, true⟩) ((X.tr h).take k) - 1 ∧
      mmaCount L g ((X.tr g).take (jc - 2)) % 128 = 127 := by
    constructor <;> omega
  have htt : TaskTile L X (g / L.block / 2) (mmaCount L g ((X.tr g).take (jc - 2)) / 128)
      c.m c.n :=
    ⟨h, k, hh, by omega, (List.getElem?_eq_some_iff.mp he).1.le, by rw [hE.1]; exact htile⟩
  -- the last MMA's value
  have hcol : 256 * (g' % L.block / 32 / 4) + 16 * ((32 * s.val + x) / 16) -
      256 * (g' % L.block / 32 / 4) + (32 * s.val + x) % 16 = 32 * s.val + x := by omega
  rw [hcol] at hwc
  have hres := mma_value hX ht hov hag hacs (jc - 2) g pcm dst sp2 acc2 mask2 m2 3 3 hem hσ2 hs2
    hdone c.m c.n htt (128 * (g' / L.block % 2) + g' % L.block % 128) (32 * s.val + x) cell
    (by omega) (by omega) hwc
  have hrow' : accRow c.m (g % L.block / 32) (128 * (g' / L.block % 2) + g' % L.block % 128) =
      Consumer.outRow L h c y := by
    have hrw := ht.role_warp hh (List.getElem?_eq_some_iff.mp he).1.le hσ
    simp only [roleWarp] at hrw
    simp only [accRow, Consumer.outRow, Consumer.tidOf, outputRow]
    omega
  have hcol' : 256 * c.n + (32 * s.val + x) = Consumer.outCol c s x := by
    simp only [Consumer.outCol, outputCol]
    omega
  have hn : 16 * (4 * (mmaCount L g ((X.tr g).take (jc - 2)) % 128) + (3 : Fin 4).val + 1) =
      8192 := by
    rw [hE.2]; rfl
  rw [hrow', hcol', hn] at hres
  have hV := wrote_functional hX hsg hw.1 (.inl hres) hrs.2.2
  obtain ⟨word, hword, hcont⟩ := hX.tcRead.1 _ _ _ _ _ _ _ _ ⟨pcl, hld⟩ hrs.1 hrs.2.1 hrs.2.2
  rw [← hV] at hcont
  have hw1 := word_f32 hcont
  have hacc := hvals ((32 * s.val + x) % 16) (by omega)
  rw [hword, hw1] at hacc
  have hidx : 16 * ((32 * s.val + x) / 16) + (32 * s.val + x) % 16 = 32 * s.val + x := by omega
  rw [hidx] at hacc
  rw [← Option.some.inj hacc, half_of (x := prefixDot P _ _ _) rfl]
  rfl

end Result

end
end PTX.Kernels.Fp16Gemm8192.Proof
end

section
/-! # Every output byte has one writer

Byte `z` of element `(i, j)` of `D` is slot `(x, y, z)` of slice `s` of the rows of warp group `q`
of rank `r` of the tile of task `t` (`output_cover`). Some consumer's TMA store writes that slot
(`OutputCover`); a complete execution finished it, so it wrote every in-bounds slot (`store_write`).
Every other write of the byte is a tensor store's slot (`GlobalWrites`), which only that store's
slot writes (`OutputUnique`): `output_writes`. -/

namespace PTX.Kernels.Fp16Gemm8192.Proof

open PTX

noncomputable section

set_option linter.unusedSectionVars false
variable [CodeParams]

namespace Result

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}

/-- A one-byte footprint covers only its own location. -/
theorem loc_of_one {a : Acc} {l : Loc} (hc : a.Covers l) (hn : a.size = 1) : a.loc = l := by
  obtain ⟨⟨sp, cta, addr⟩, size, acq, rel, scope⟩ := a
  obtain ⟨sp', cta', addr'⟩ := l
  obtain ⟨h1, h2, h3, h4⟩ := hc
  simp only at h1 h2 h3 h4 hn ⊢
  subst h1 h2 hn
  congr 1
  omega

/-- **A finished tensor store wrote each of its in-bounds slots**: the write of the slot is one
byte, the store's recorded write. -/
theorem store_write (hX : Consistent L kernel Prod mem0 X) (hd : Complete L X) {i : EvId}
    {a : Nat} {sp : TensorStore.Spec} (hi : X.TensorStoreIssue i a sp) {x y z : Nat} {l : Loc}
    (hl : TensorStore.writeLoc sp x y z = some l) :
    ∃ o b, X.tensorStores i = some o ∧ TensorStore.writeByte o x y z = some b ∧
      X.MemWrites (.async i (.write (.store x y z))) ⟨l, 1, false, false, .cta, 0, false⟩ [b] := by
  obtain ⟨o, ho, hfull⟩ := ((asyncDrained_iff X).mp hd.2.1).2.2.2.2.2.1 i a sp hi
  obtain ⟨⟨addr, pc', he'⟩, -, hok⟩ := hX.store i o ho
  obtain ⟨pc, he⟩ := hi
  rw [he] at he'
  simp only [Option.some.injEq, Event.mk.injEq, Kind.tensorStore.injEq] at he'
  obtain ⟨-, -, hsp⟩ := he'
  subst hsp
  unfold TensorStore.writeLoc at hl
  obtain ⟨slot, hslot, hdest⟩ := Option.bind_eq_some_iff.mp hl
  obtain ⟨b, hb⟩ := (hok.complete hfull).2 slot l hdest
  have hwb : TensorStore.writeByte o x y z = some b := by
    unfold TensorStore.writeByte
    rw [hslot]
    exact hb
  exact ⟨o, b, ho, hwb, o, a, b, ho, ⟨pc, he⟩, hl, hwb, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **The output bytes' writers**, from the write structure: the tiles' stores, their distinct
slots and the global writes. -/
theorem output_writes (hX : Consistent L kernel Prod mem0 X) (hd : Complete L X)
    (hc : OutputCover P L X) (hu : OutputUnique X) (hw : GlobalWrites P X) :
    OutputWrites P L X := by
  intro i hi j hj z hz
  obtain ⟨t, r, q, y, s, x, ht, hr, hq, hy, hs, hx, hrow, hcol⟩ := output_cover hi hj
  obtain ⟨g, k, pc, a, sp, c, he, hσ, hsite, hm, hn, hrk, hgq, hloc⟩ := hc t ht r hr q hq ⟨s, hs⟩
  have hl := hloc x y z hx hy hz
  rw [hrow, hcol] at hl
  have hi' : X.TensorStoreIssue (g, k) a sp := ⟨pc, he⟩
  obtain ⟨o, b, ho, hwb, hmw⟩ := store_write hX hd hi' hl
  refine ⟨g, k, pc, a, sp, c, ⟨s, hs⟩, x, y, o, b, he, hσ, hsite, hx, hy, ?_, ?_, ho, hwb, hmw,
    fun w a' bs hm' hc' => ?_⟩
  · simp only [Consumer.outRow, hm, hrk, hgq, hrow]
  · simp only [Consumer.outCol, hn, hcol]
  · obtain ⟨hsz, -, -, -, i', x', y', z', rfl⟩ := hw w a' bs hm' (hc'.1.symm.trans rfl)
    obtain ⟨o', addr', b', -, hi'', hl', -⟩ := hm'
    rw [loc_of_one hc' hsz] at hl'
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hu i' (g, k) addr' a o'.spec sp x' y' z' x y z _ hi'' hi' hl' hl
    rfl

end Result

end

end PTX.Kernels.Fp16Gemm8192.Proof
end
