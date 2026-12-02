-- SPDX-License-Identifier: Apache-2.0
-- domain: consistent
module

import Tactics.KernelRfl
import Kernels.InklingRelDecode.Proof.Common.BiasEntry
import Kernels.InklingRelDecode.Proof.Common.LaunchRounds
import Kernels.InklingRelDecode.Proof.Common.SoftmaxEvent
public import Kernels.InklingRelDecode.Proof.Softmax.Data.SoftFired

/-! ## Softmax.BiasAt -/

section

namespace PTX.Kernels.InklingRelDecode.Proof.Softmax
open PTX.V5.Core (b32 b64)
open PTX PTX.Proof Control

public theorem bias_pre_load :
    ∀ j : Fin 64, Lib.globalLoad (680 + 2 * j.val) (2141 + j.val) 16 = true := by
  decide +kernel

public theorem bias_nxt_load : ∀ j : Fin 64,
    Lib.globalLoad (1124 + 2 * j.val) (2211 + j.val) 16 = true := by
  decide +kernel

private theorem pre_mem : ∀ j : Fin 64, Ref.SoftmaxVals.AA.pre j.val ∈
    Ref.SoftmaxVals.adAt (680 + 2 * j.val) ∧
    Ref.SoftmaxVals.AA.c1957 ∈ Ref.SoftmaxVals.adAt (680 + 2 * j.val) := by
  decide +kernel

private theorem nxt_mem : ∀ j : Fin 64, Ref.SoftmaxVals.AA.nxt j.val ∈
    Ref.SoftmaxVals.adAt (1124 + 2 * j.val) ∧
    Ref.SoftmaxVals.AA.c1957 ∈ Ref.SoftmaxVals.adAt (1124 + 2 * j.val) := by
  decide +kernel

private theorem pre_blk : ∀ j : Fin 64, Ref.SoftmaxVals.bkAt (680 + 2 * j.val) = [.k0] := by
  decide +kernel

private theorem nxt_blk : ∀ j : Fin 64, Ref.SoftmaxVals.BA.kn1 ∈
    Ref.SoftmaxVals.bkAt (1124 + 2 * j.val) := by
  decide +kernel

private theorem u32_inj {x y : Nat} (h : some (Ref.Softmax.u32 x) = some (Ref.Softmax.u32 y)) :
    x % 2 ^ 32 = y % 2 ^ 32 := by
  simp only [Ref.Softmax.u32, V5.Core.b32, Option.some.injEq, Value.bits.injEq, true_and] at h
  have := congrArg BitVec.toNat h
  simp only [BitVec.toNat_ofNat] at this
  omega

private theorem b64_inj {x y : Nat} (h : some (V5.Core.b64 x) = some (V5.Core.b64 y)) :
    x % 2 ^ 64 = y % 2 ^ 64 := by
  simp only [V5.Core.b64, Option.some.injEq, Value.bits.injEq, true_and] at h
  simpa only [BitVec.toNat_ofNat] using congrArg BitVec.toNat h

private theorem rsx_mod {x y : Nat} (h : x % 2 ^ 32 = y % 2 ^ 32) :
    Ref.Softmax.sx x = Lib.sx y := by
  unfold Ref.Softmax.sx Lib.sx
  rw [h]

/-- The native row pointer is the legacy one. -/
private theorem bb_eq {e : Entry} {t : Nat} (hfw : Ref.SoftmaxVals.fwN e % 2 ^ 32 =
    e.firstToken % 2 ^ 32) (hbo : e.biasOffset < 2 ^ 32) :
    Ref.SoftmaxVals.bbN e t % 2 ^ 64 = biasBase e t := by
  unfold Ref.SoftmaxVals.bbN Ref.SoftmaxVals.v2210 Ref.SoftmaxVals.v2209
    Ref.SoftmaxVals.v2208 Ref.SoftmaxVals.v2206 biasBase
  rw [rsx_mod (x := Ref.SoftmaxVals.fwN e + token t) (y := e.firstToken + token t) (by omega),
    rsx_mod (x := e.stride) (y := e.stride) rfl,
    rsx_mod (x := 1280 + 2 ^ 32 - e.biasOffset % 2 ^ 32) (y := 1280 + 2 ^ 32 - e.biasOffset)
      (by omega)]
  generalize Lib.sx (e.firstToken + token t) * Lib.sx e.stride = P
  omega

/-- The address register of a bias load from the native facts of its state. -/
private theorem addr_reg {e : Entry} {L : Launch} {g : Nat} {R : Nat → Option Value}
    {r c j : Nat} (hfw : Ref.SoftmaxVals.fwN e % 2 ^ 32 = e.firstToken % 2 ^ 32)
    (hbo : e.biasOffset < 2 ^ 32)
    (ha : ∃ x b, R c = some (Ref.Softmax.u32 x) ∧ R 1957 = some (V5.Core.b64 b) ∧
      R r = some (V5.Core.b64 (Ref.Softmax.sx x * 2 + b + 2 * j)))
    (hb : R 1957 = some (V5.Core.b64 (Ref.SoftmaxVals.bbN e (g % L.block)))) {B : Nat}
    (hc : R c = some (Ref.Softmax.u32 (B * 128))) :
    R r = some (b64 ((sx (B * 128) * 2 + biasBase e (g % L.block) + 2 * j) % 2 ^ 64)) := by
  obtain ⟨x, b, h1, h2, h3⟩ := ha
  rw [h3]
  have hx := rsx_mod (u32_inj (h1.symm.trans hc))
  have hbb := b64_inj (h2.symm.trans hb)
  rw [← bb_eq (t := g % L.block) hfw hbo] at ⊢
  simp only [V5.Core.b64, Option.some.injEq]
  change Value.bits 64 (BitVec.ofNat 64 _) = Value.bits 64 (BitVec.ofNat 64 _)
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofNat, hx]
  omega

private theorem mem_sites (s : Site) : s ∈ allSites := by
  cases s <;> simp [allSites]

private theorem site_inj {s s' : Site} (h : s.pc = s'.pc) : s = s' :=
  List.inj_on_of_nodup_map sites_nodup (mem_sites s) (mem_sites s') h

private theorem sx_offset {bo : Nat} (h : bo * 128 < 2 ^ 31) :
    sx (1280 + 2 ^ 32 - bo * 128) + bo * 128 = 1280 + 2 ^ 64 ∨
      (sx (1280 + 2 ^ 32 - bo * 128) + bo * 128 = 1280 ∧ bo * 128 ≤ 1280) := by
  unfold Lib.sx
  omega

private theorem head_small : ∀ t : Nat, t < 256 → headInGroup t < 6 := by decide +kernel

/-- **A bias byte is an input byte.** -/
private theorem bias_input {Q L m} (hp : Pre Q L m) {e : Entry} {t B j z y : Nat}
    (hz : z < Q.b) (hy : y < kvHeads) (ht : t < 256) (hfirst : e.firstToken = Q.qStart z)
    (hstride : e.stride = Q.strideRel) (hrel : e.rel = Q.relBase) (hhead : e.head = y * 6)
    (hoff : e.biasOffset = Q.blocks z * 128) (hnb : e.nbias = Q.nBias z)
    (hvalid : validRow e t = true) (hqlen : e.qlen = Q.qLen z) (hB : B < Q.blocks z)
    (hnbB : e.nbias ≤ B) (hj : j < 64) :
    token t < Q.qLen z ∧ y * 6 + headInGroup t < heads ∧
      B * 128 + 64 * (t / 16 % 2) + j + relPad - Q.blocks z * 128 < relPad ∧
      (sx (B * 128) * 2 + biasBase e t + 2 * j) % 2 ^ 64 = Q.relBase + 2 * ((Q.qStart z
        + token t) * Q.strideRel + (y * 6 + headInGroup t) * relPad + (B * 128 + 64 * (t / 16 % 2)
        + j + relPad - Q.blocks z * 128)) := by
  have tok : token t < Q.qLen z := by
    simp only [validRow, tokenFits, Bool.and_eq_true, decide_eq_true_eq] at hvalid
    have := hvalid.2.1
    omega
  have hig := head_small t ht
  have hsc := hp.scalarsRange
  have hrange := Lib.token_lt hp hz tok
  have hnt := hp.nTokRange
  have hseq := hp.seqRange z hz
  have hb := Lib.blocks_le_nBias (hp.qLenLe z hz) (hp.qLenSeq z hz)
  have hbl : Q.blocks z * 128 < 2 ^ 31 := by unfold Params.blocks; omega
  have hcol : Q.nBias z * 128 ≤ B * 128 + 64 * (t / 16 % 2) + j := by omega
  have hhd : y * 6 + headInGroup t < heads := by
    have : y < 2 := hy
    unfold heads; omega
  have hcr : B * 128 + 64 * (t / 16 % 2) + j + relPad - Q.blocks z * 128 < relPad := by
    unfold relPad; omega
  have hlt := hp.readsRange _ (.inr (.inl ⟨z, hz, token t, tok, y * 6 + headInGroup t, hhd,
    B * 128 + 64 * (t / 16 % 2) + j + relPad - Q.blocks z * 128, hcr, 1, by norm_num, rfl⟩))
  have key : (sx (B * 128) * 2 + biasBase e t + 2 * j) % 2 ^ 64 = Q.relBase + 2 * ((Q.qStart z
      + token t) * Q.strideRel + (y * 6 + headInGroup t) * relPad + (B * 128 + 64 * (t / 16 % 2)
      + j + relPad - Q.blocks z * 128)) := by
    unfold biasBase
    rw [hfirst, hstride, hrel, hhead, hoff, Lib.sx_small (by omega : B * 128 < 2 ^ 31),
      Lib.sx_small (by omega : Q.qStart z + token t < 2 ^ 31), Lib.sx_small hsc.2.1,
      Nat.mod_eq_of_lt (show (y * 6 + headInGroup t) * 1280 < 2 ^ 32 by
        have : y * 6 + headInGroup t < 12 := hhd
        omega)]
    have sxd := sx_offset hbl
    unfold relPad at hlt ⊢
    generalize (Q.qStart z + token t) * Q.strideRel = P at *
    generalize sx (1280 + 2 ^ 32 - Q.blocks z * 128) = S at *
    generalize Q.blocks z = nb at *
    generalize y * 6 + headInGroup t = hh at *
    rcases sxd with sxd | sxd <;> omega
  exact ⟨tok, hhd, hcr, key⟩

private theorem first_token {Q L m z} (hp : Pre Q L m) (hz : z < Q.b) :
    (Lib.word (b32 (Q.qStart z))).toNat = Q.qStart z := by
  have := Lib.qStart_mono hp (r := z) (r' := Q.b) hz.le le_rfl
  have := hp.cuEnd
  have := hp.nTokRange
  simp only [Lib.word, Ref.Mma.wordBits, b32, truncBits, Option.getD_some, BitVec.toNat_ofNat]
  omega

/-- **A bias load of the Softmax region reads the two bytes of an element of `Rel`**, the one of
the block `x + R * splits` (preloads, `R = 0`) or `x + (R + 1) * splits` (the loop's loads), `R`
the polls of `s_ready` before it. -/
public theorem bias_at {Q L m X g k pc a bs} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X)
    (he : Occurs L X g k ⟨pc,.rd a bs⟩)
    (site : (∃ j : Fin 64, pc = 680 + 2 * j.val) ∨ ∃ j : Fin 64, pc = 1124 + 2 * j.val) :
    ∃ z x y j B : Nat, z = (L.ctaidOf (g / L.block)).get .z ∧ x = (L.ctaidOf (g / L.block)).get .x ∧
      y = (L.ctaidOf (g / L.block)).get .y ∧ z < Q.b ∧ j < 64 ∧ B < Q.blocks z ∧
      Q.nBias z ≤ B ∧ token (g % L.block) < Q.qLen z ∧ y * 6 + headInGroup (g % L.block) < heads ∧
      B * 128 + 64 * (g % L.block / 16 % 2) + j + relPad - Q.blocks z * 128 < relPad ∧
      ((pc = 680 + 2 * j ∧ B = x + V5.pollRound 1257 ((X.tr g).take k) * Q.splits) ∨
        (pc = 1124 + 2 * j ∧ B = x + (V5.pollRound 1257 ((X.tr g).take k) + 1) * Q.splits)) ∧
      a.loc = ⟨.global, 0, Q.relBase + 2 * ((Q.qStart z + token (g % L.block)) * Q.strideRel +
        (y * 6 + headInGroup (g % L.block)) * relPad +
        (B * 128 + 64 * (g % L.block / 16 % 2) + j + relPad - Q.blocks z * 128))⟩ ∧
      a.size = 2 := by
  have hg := he.lt hX
  have hk : k ≤ (X.tr g).length := he.le
  have range : 574 < pc ∧ pc < 2331 := by
    rcases site with ⟨j, rfl⟩ | ⟨j, rfl⟩ <;> have := j.isLt <;> omega
  obtain ⟨ent, y, t, ins, u, ⟨w, n, hs⟩, ht, inv, pce, hc, fire, ref⟩ :=
    softmax_occ_state hp hX hf he (by simp) range.1 range.2
  have hA := Softmax.Data.adr_at ht rfl
  have hBk := softVal_blk ht
  obtain ⟨⟨R, -, -, ⟨⟨-, hsub, -, -, -, hCtl, -⟩, -⟩, -⟩, -⟩ := ht
  generalize y.c = d at *
  have nums := reached_numbers hp hX hg hk hs
  have words := reached_words hp hX hg hk hs
  have lim : ent.limit = Q.numIters ((L.ctaidOf (g/L.block)).get .z)
      ((L.ctaidOf (g/L.block)).get .x) := reached_limit hp hX hg hk hs
  obtain ⟨-, first, qlen⟩ := nums
  obtain ⟨d1, h1, seq, last⟩ := words
  have first' : d1.first = b32 (Q.qStart ((L.ctaidOf (g/L.block)).get .z)) := by
    rw [h1] at first; exact first
  obtain ⟨hnb, hoff⟩ := entry_nbias hp hg first' last seq
  rw [← h1] at hnb hoff
  obtain ⟨hx, hy, hz⟩ := Lib.coordinate_bounds hp hg
  have hsplit : ent.split = (L.ctaidOf (g/L.block)).get .x := by rw [h1]; rfl
  have hsplits : ent.splits = Q.splits := by rw [h1]; rfl
  have hhead : ent.head = (L.ctaidOf (g/L.block)).get .y * 6 := by rw [h1]; rfl
  have hstride : ent.stride = Q.strideRel := by rw [h1]; rfl
  have hrel : ent.rel = Q.relBase := by rw [h1]; rfl
  have hfirst : ent.firstToken = Q.qStart ((L.ctaidOf (g/L.block)).get .z) := by
    unfold Entry.firstToken
    rw [first]
    exact first_token hp hz
  have ok := inv.entry
  have hblocks : ent.blocks < 2 ^ 31 → ent.blocks = Q.numIters ((L.ctaidOf (g/L.block)).get .z)
      ((L.ctaidOf (g/L.block)).get .x) := by
    intro h
    rw [← lim, ok.limitEq]
    split_ifs
    · rfl
  have htid : g % L.block < 256 := by rw [hp.block]; exact Nat.mod_lt _ (by norm_num)
  have hfw : Ref.SoftmaxVals.fwN ent % 2 ^ 32 = ent.firstToken % 2 ^ 32 := by
    unfold Ref.SoftmaxVals.fwN
    rw [hfirst, first]
    simp only [Control.bitsOf]
    exact Nat.mod_mod_of_dvd _ (by decide)
  have hy2 : (L.ctaidOf (g/L.block)).get .y < kvHeads := hy
  have nu := he.noUb hX
  have sc := congrArg Softmax.Cnt.s ref.ledger
  change V5.pollRound 1257 ((X.tr g).take k) = d.i + d.site.afterS.toNat at sc
  rcases site with ⟨j, hj⟩ | ⟨j, hj⟩
  · have hsite : d.site = .pre j := site_inj (by rw [← pce]; exact hj)
    obtain ⟨hi0, hen⟩ := inv.pre j hsite
    simp only [preEnabled, Bool.and_eq_true, decide_eq_true_eq] at hen
    obtain ⟨hvalid, hpos, hlt31, hnbs⟩ := hen
    have pcs : d.site.pc = 680 + 2 * j.val := pce.symm.trans hj
    rw [Softmax.Data.site_pc_eq] at hBk
    rw [pcs] at hA hBk
    have h1912 := hBk .k0 (by rw [pre_blk j]; exact List.mem_singleton_self _)
    have reg := addr_reg (j := j.val) hfw ok.offsetWord (hA _ (pre_mem j).1)
      (hA _ (pre_mem j).2) (B := ent.split + d.i * ent.splits) (by
        rw [h1912.2.2, hi0]; simp)
    rw [pcs] at hc fire
    obtain ⟨loc, size⟩ := Lib.global_load_loc (base := 2141 + j.val) (w := 16) hc (bias_pre_load j)
      hsub reg (Nat.mod_lt _ (by norm_num)) fire rfl
    have hB : ent.split + d.i * ent.splits < Q.blocks ((L.ctaidOf (g/L.block)).get .z) := by
      have := Lib.blk_lt (r := (L.ctaidOf (g/L.block)).get .z)
        (s := (L.ctaidOf (g/L.block)).get .x) (i := d.i) hp.splitsPos
        (by rw [← hblocks hlt31]; omega)
      rw [hsplit, hsplits]
      exact this
    obtain ⟨tok, hh, hc, key⟩ := bias_input hp (e := ent) (t := g % L.block)
      (B := ent.split + d.i * ent.splits) (j := j.val) (z := (L.ctaidOf (g/L.block)).get .z)
      (y := (L.ctaidOf (g/L.block)).get .y) hz hy2 htid hfirst hstride hrel hhead
      hoff hnb hvalid qlen hB (by omega) j.isLt
    refine ⟨_, _, _, j.val, _, rfl, rfl, rfl, hz, j.isLt, hB, (by rw [← hnb]; omega), tok, hh, hc,
      .inl ⟨hj, ?_⟩, ?_, size⟩
    · rw [hsplit, hsplits, ← hsplits, sc, hsite, hi0]; simp [Site.afterS]
    · rw [loc, key]
  · have hsite : d.site = .nxt j := site_inj (by rw [← pce]; exact hj)
    have hen := inv.nxt j hsite
    simp only [nextEnabled, Bool.and_eq_true, decide_eq_true_eq] at hen
    obtain ⟨hvalid, hnext, hlt31, hnbs⟩ := hen
    have pcs : d.site.pc = 1124 + 2 * j.val := pce.symm.trans hj
    rw [Softmax.Data.site_pc_eq] at hBk
    rw [pcs] at hA hBk
    obtain ⟨x, h502, h503⟩ := hBk .kn1 (nxt_blk j)
    simp only [Ref.Softmax.Ctl, hsite] at hCtl
    have h502' := hCtl.2.2.2.2.2.2
    rw [show Ref.Softmax.rN1 = 502 by kernel_rfl, h502] at h502'
    have hx := u32_inj h502'
    have reg := addr_reg (j := j.val) hfw ok.offsetWord (hA _ (nxt_mem j).1)
      (hA _ (nxt_mem j).2) (B := ent.splits + (ent.split + d.i * ent.splits)) (by
        have hx128 : x * 128 % 2 ^ 32 =
            (ent.splits + (ent.split + d.i * ent.splits)) * 128 % 2 ^ 32 := by
          unfold Ref.Softmax.block at hx
          rw [Nat.mul_mod, hx, ← Nat.mul_mod]
          ring_nf
        rw [h503]
        simp only [Ref.Softmax.u32, hx128])
    rw [pcs] at hc fire
    obtain ⟨loc, size⟩ := Lib.global_load_loc (base := 2211 + j.val) (w := 16) hc (bias_nxt_load j)
      hsub reg (Nat.mod_lt _ (by norm_num)) fire rfl
    have hB : ent.splits + (ent.split + d.i * ent.splits) <
        Q.blocks ((L.ctaidOf (g/L.block)).get .z) := by
      have := Lib.blk_lt (r := (L.ctaidOf (g/L.block)).get .z)
        (s := (L.ctaidOf (g/L.block)).get .x) (i := d.i + 1) hp.splitsPos
        (by rw [← hblocks hlt31]; omega)
      rw [Nat.succ_mul] at this
      rw [hsplit, hsplits]
      omega
    obtain ⟨tok, hh, hc, key⟩ := bias_input hp (e := ent) (t := g % L.block)
      (B := ent.splits + (ent.split + d.i * ent.splits)) (j := j.val)
      (z := (L.ctaidOf (g/L.block)).get .z) (y := (L.ctaidOf (g/L.block)).get .y)
      hz hy2 htid hfirst hstride hrel hhead hoff hnb hvalid qlen hB (by omega) j.isLt
    refine ⟨_, _, _, j.val, _, rfl, rfl, rfl, hz, j.isLt, hB, (by rw [← hnb]; omega), tok, hh, hc,
      .inr ⟨hj, ?_⟩, ?_, size⟩
    · rw [hsplit, hsplits, sc, hsite]; simp [Site.afterS]; ring
    · rw [loc, key]

end PTX.Kernels.InklingRelDecode.Proof.Softmax

end

/-! ## Softmax.Export.BiasVal -/

section

namespace PTX.Kernels.InklingRelDecode.Proof.Softmax.Export
open PTX PTX.Proof Control

private theorem bias_sites :
    (∀ j : Fin 64, Assumptions.inputReadSites.contains (680 + 2 * j.val) = true) ∧
      ∀ j : Fin 64, Assumptions.inputReadSites.contains (1124 + 2 * j.val) = true := by
  decide +kernel

/-- **A bias load returns the element of the relative logits it reads**: the one of the block
`x + R * splits` (preloads) or `x + (R + 1) * splits` (the loop's loads), `R` the polls of
`s_ready` before it, at the column `j` of the lane's half, as a `bf16` number. -/
public theorem bias_val {Q L m X g k pc a bs} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X)
    (he : X.get (g, k) = some ⟨pc, .rd a bs⟩)
    (site : (∃ j : Fin 64, pc = 680 + 2 * j.val) ∨ ∃ j : Fin 64, pc = 1124 + 2 * j.val) :
    ∃ z x y j B : Nat, z = (L.ctaidOf (g / L.block)).get .z ∧ x = (L.ctaidOf (g / L.block)).get .x ∧
      y = (L.ctaidOf (g / L.block)).get .y ∧ j < 64 ∧ Q.nBias z ≤ B ∧
      ((pc = 680 + 2 * j ∧ B = x + V5.pollRound 1257 ((X.tr g).take k) * Q.splits) ∨
        (pc = 1124 + 2 * j ∧ B = x + (V5.pollRound 1257 ((X.tr g).take k) + 1) * Q.splits)) ∧
      rebuild 3 bs = .ok (Value.float .bf16 (Q.rel (Q.qStart z + token (g % L.block))
        (y * 6 + headInGroup (g % L.block))
        (B * 128 + 64 * (g % L.block / 16 % 2) + j + relPad - Q.blocks z * 128))) := by
  obtain ⟨z, x, y, j, B, hz, hx, hy, hzb, hj, hB, hn, ht, hh, hc, hsel, loc, size⟩ :=
    bias_at hp hX hf (.inl he) site
  have ro := LaunchReads.of_forall (hX.asm _ (show Assumptions.inputReadOnly ∈
    Assumptions.all by simp [Assumptions.all]))
  refine ⟨z, x, y, j, B, hz, hx, hy, hj, hn, hsel, LaunchReads.value hX ro he ?_
    (by rw [size]; rfl) (fun _ _ => trivial) (fun i hi => ?_) (by decide : 0 < 2) rfl⟩
  · rcases site with ⟨j, rfl⟩ | ⟨j, rfl⟩
    · exact bias_sites.1 j
    · exact bias_sites.2 j
  · rw [loc]
    exact hp.relInput z hzb _ ht _ hh _ hc i hi
end PTX.Kernels.InklingRelDecode.Proof.Softmax.Export

end

/-! ## Softmax.Export.BiasEv -/

section

namespace PTX.Kernels.InklingRelDecode.Proof.Softmax.Export
open PTX PTX.Proof Control

private theorem token_eq : ∀ r < 64, r * 43 / 256 = r / 6 := by decide

private theorem bias_key {Q : Params} {L : Launch} {g R B j : Nat}
    (hz : Q.nBias ((L.ctaidOf (g / L.block)).get .z) ≤ B)
    (hB : B * 128 = 128 * (Q.splits * R + (L.ctaidOf (g / L.block)).get .x)) :
    Lib.laneBias Q L g R j = Q.rel (Q.qStart ((L.ctaidOf (g / L.block)).get .z) +
      token (g % L.block)) ((L.ctaidOf (g / L.block)).get .y * 6 + headInGroup (g % L.block))
      (B * 128 + 64 * (g % L.block / 16 % 2) + j + relPad -
        Q.blocks ((L.ctaidOf (g / L.block)).get .z) * 128) := by
  have hr : Control.row (g % L.block) < 64 := by unfold Control.row; omega
  have ht : token (g % L.block) = Control.row (g % L.block) / 6 := by
    unfold token; exact token_eq _ hr
  have hh : headInGroup (g % L.block) = Control.row (g % L.block) % 6 := by
    unfold headInGroup; rw [ht]; omega
  have key : Lib.laneKey Q L g R j = B * 128 + 64 * (g % L.block / 16 % 2) + j := by
    unfold Lib.laneKey; omega
  have en : Q.nBias ((L.ctaidOf (g / L.block)).get .z) * 128 ≤ Lib.laneKey Q L g R j := by
    rw [key]; omega
  have sr : Lib.softRow (g % L.block) = Control.row (g % L.block) := rfl
  unfold Lib.laneBias bias
  rw [ite_eq_left_iff.mpr (fun h => absurd en h)]
  simp only [Lib.laneHead, sr, ht, hh, key, relCol]
  congr 2
  omega

/-- **A bias load returns the specification's bias of its key** (the lane's thread, column and
round). -/
public theorem bias_ev {Q L m X g} (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (hf : Follow Q L X) : Lib.BiasEv Q L g X := by
  intro k pc a bs j hj he
  constructor
  · intro hpc
    obtain ⟨z, x, y, j', B, rfl, rfl, rfl, hj', hn, hsel, hv⟩ :=
      bias_val hp hX hf he (.inl ⟨⟨j, hj⟩, hpc⟩)
    rcases hsel with ⟨h1, hB⟩ | ⟨h1, -⟩
    · have : j' = j := by omega
      subst this
      rw [hv, bias_key hn (by rw [hB]; ring)]
    · omega
  · intro hpc
    obtain ⟨z, x, y, j', B, rfl, rfl, rfl, hj', hn, hsel, hv⟩ :=
      bias_val hp hX hf he (.inr ⟨⟨j, hj⟩, hpc⟩)
    rcases hsel with ⟨h1, -⟩ | ⟨h1, hB⟩
    · omega
    · have : j' = j := by omega
      subst this
      rw [hv, bias_key hn (by rw [hB]; ring)]

end PTX.Kernels.InklingRelDecode.Proof.Softmax.Export

end

/-! ## Softmax.Export.BiasHalf -/

section

namespace PTX.Kernels.InklingRelDecode.Proof.Softmax.Export
open PTX PTX.Proof

/-- **A bias load returns a bf16 number**: the element of the relative logits it reads. -/
public theorem bias_half {Q L m X g k pc a bs} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X)
    (he : X.get (g,k) = some ⟨pc,.rd a bs⟩)
    (site : (∃ j : Fin 64, pc = 680 + 2 * j.val) ∨ ∃ j : Fin 64, pc = 1124 + 2 * j.val) :
    ∃ x, rebuild 3 bs = .ok (Value.float .bf16 x) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hv⟩ := bias_val hp hX hf he site
  exact ⟨_, hv⟩

end PTX.Kernels.InklingRelDecode.Proof.Softmax.Export

end
