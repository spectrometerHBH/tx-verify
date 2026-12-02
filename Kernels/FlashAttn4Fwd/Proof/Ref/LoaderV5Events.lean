-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.FlashAttn4Fwd.Proof.Ref.LoaderDef
public import Lemmas.V5.ThreadKit
import Kernels.FlashAttn4Fwd.Proof.Cert.Shard0
import Kernels.FlashAttn4Fwd.Proof.Cert.Shard1
import Kernels.FlashAttn4Fwd.Proof.Cert.Shard2
import Kernels.FlashAttn4Fwd.Proof.Cert.Shard7
import Kernels.FlashAttn4Fwd.Proof.Cert.Shard9
import Kernels.FlashAttn4Fwd.Proof.Cert.Paths0
import Kernels.FlashAttn4Fwd.Proof.Cert.Paths1
import Lemmas.V5.Cert.ShardLookup
import Lemmas.V5.SiteStep.Sync
import Lemmas.V5.SiteStep.Tma
import Lemmas.V5.Step.Combinators
import Tactics.PccClose
import Lemmas.V5.Domain.Trace
import Mathlib.Tactic.CasesM
import Lean

public section

/-! # Event shapes and template validity of the loader warp -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof.Loader
open PTX PTX.Proof PTX.V5 PTX.V5.Core PTX.V5.Cert PTX.V5.Step Work
open Prologue (sb)

noncomputable section
set_option maxRecDepth 16384

variable {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat}

section
open PTX.V5.Domain
variable {t : TState} {e : Event} {o : Option TState}

/-! ### Registers and barrier addresses -/

/-- A poll or arrival through a register holding `sb + k`: the thread's CTA's barrier. -/
theorem loc_b32 (hpre : Pre P L mem0) {r k : Nat} (hk : k < 512) (h8 : k % 8 = 0)
    (hr : t.regs r = some (sb L k)) :
    mbarLoc L g t r 0 = .ok ⟨.shared, ctaOf L g, L.sharedBase + k⟩ := by
  have hb := hpre.sharedRange
  have ha := hpre.sharedAlignment
  unfold sharedBytes at hb
  exact mbarLoc_b32 hr (by omega) (by omega)

/-- A barrier addressed by a register holding `sb + k` plus an offset `o`. -/
theorem loc_off (hpre : Pre P L mem0) {r k o : Nat} (hk : k + o < 512) (h8 : (k + o) % 8 = 0)
    (hr : t.regs r = some (sb L k)) :
    mbarLoc L g t r (o : Int) = .ok ⟨.shared, ctaOf L g, L.sharedBase + (k + o)⟩ := by
  have hb := hpre.sharedRange
  have ha := hpre.sharedAlignment
  unfold sharedBytes at hb
  have hv : (truncBits 32 (truncBits 32 (BitVec.ofNat 64 (L.sharedBase + k)) +
      BitVec.ofInt 64 (o : Int))).toNat = L.sharedBase + (k + o) := by
    simp only [truncBits, BitVec.toNat_ofNat, BitVec.toNat_add, BitVec.toNat_ofInt]
    omega
  have h8' : (L.sharedBase + (k + o)) % 8 = 0 := by omega
  simp only [mbarLoc, effAddr, sharedEffAddr, readReg, hr, sb, b32, readBits, hv, h8',
    bind, Except.bind, pure, Except.pure, ↓reduceIte, ctaOf]

/-- A copy's barrier through a register holding `peerV L g k`: the even CTA's barrier. -/
theorem loc_peer (hpre : Pre P L mem0) (hg : g < L.threads) {r k : Nat} (hk : k < 512)
    (h8 : k % 8 = 0) (hr : t.regs r = some (peerV L g k)) :
    mbarClusterLoc L g t r 0 = .ok ⟨.shared, 2 * (ctaOf L g / 2), L.sharedBase + k⟩ := by
  have hb := hpre.sharedRange
  have ha := hpre.sharedAlignment
  have hcta := cta_lt hg
  have hgr := hpre.grid
  have hcl := hpre.cluster
  unfold sharedBytes at hb
  unfold ctaOf at hcta
  refine mbarClusterLoc_ptr hr hg ?_ ?_ (by omega) (by omega)
  · unfold ctaOf; omega
  · simp only [Launch.oneDim_clusterOfCta hpre.oneDimLaunch.1, hcl, ctaOf]; omega

/-- A copy's destination through a register holding the CTA's window at `a`, plus `o`. -/
private theorem dst_win (hpre : Pre P L mem0) (hg : g < L.threads) {r a o : Nat} {off : Int}
    (hr : t.regs r = some (win L g a)) (ha : a + o ≤ 232448) (ho : off = o) :
    sharedEffAddr L g t true r off = .ok ⟨.shared, ctaOf L g, L.sharedBase + a + o⟩ := by
  subst ho
  have hb := hpre.sharedRange
  unfold sharedBytes at hb
  have hcta := cta_lt hg
  have h64 : L.sharedBase + a < 2 ^ 64 := by omega
  have hoff : (BitVec.ofNat 64 (L.sharedBase + a)).toNat < 2 ^ 32 := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h64]; omega
  have hl := readSharedAddress_ptr (gen := false) (cl := true) hr (.inl rfl) hg hcta rfl
    (.inl rfl) (.inr rfl) hoff
  have hv : (truncBits 32 (BitVec.ofNat 64 (L.sharedBase + a) + BitVec.ofInt 64 (o : Int))).toNat =
      L.sharedBase + a + o := by
    simp only [truncBits, BitVec.toNat_ofNat, BitVec.toNat_ofInt, BitVec.toNat_add]
    omega
  simp only [sharedEffAddr, readReg, hr, win, hl, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h64, bind,
    Except.bind, pure, Except.pure, hv, ctaOf]

/-! ### The copies' maps -/

theorem bytes_encodeTiled (base rows heads batch boxRows : Nat) (fill : TensorDescriptor.Fill)
    (cls : TensorDescriptor.AllocationClass) :
    TensorTransfer.bytes (encodeTiled base rows heads batch boxRows fill cls) =
      64 * boxRows * 2 := by
  simp [TensorTransfer.bytes, encodeTiled, TensorTile.count, TensorTile.step, TensorTile.rows,
    TensorTile.rowsOf, TensorDescriptor.Format.bytes]

/-- The map of a copy, read through its parameter: the launch's valid map of its parameter
object, of half-precision elements, whose box holds `bytes` bytes. -/
private theorem map_spec (hpre : Pre P L mem0) {rm bytes : Nat} {cs : List Opnd} {name : String}
    (hcs : cs.length = 4) (hr : t.regs rm = some (.ptr 64 true (.param name) 0))
    (hn : name = param "4" ∧ bytes = 16384 ∨ name = param "5" ∧ bytes = 8192 ∨
      name = param "6" ∧ bytes = 16384) :
    ∃ a d, tensorMap L g t (.reg rm) cs .tile = .ok (a, ⟨3, d⟩) ∧ d.format = .f16 ∧
      (∃ decl, L.paramObjects name = some (decl, a)) ∧ L.tensorMaps a = some ⟨3, d⟩ ∧
      TensorTransfer.bytes d = bytes := by
  have hal := hpre.mapAlignment
  have hra := hpre.mapRange
  have hta := hpre.tensorAlignment
  have hsq := hpre.sqRange
  have hsk := hpre.skRange
  have hsqp := hpre.sqPos
  have hskp := hpre.skPos
  have hst := hpre.strideRange
  have hbr := hpre.batchRange
  have hbp := hpre.bPos
  have hhp := hpre.hPos
  rcases hn with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have hv : TensorDescriptor.Valid (mapQ P.qBase P.sq P.h P.b P.qFill P.qClass) :=
      encodeTiled_valid hta.1 ⟨hsqp, by omega⟩ hhp ⟨hbp, hbr⟩ hst.1 ⟨by decide, by decide⟩
    refine ⟨P.qMap, mapQ P.qBase P.sq P.h P.b P.qFill P.qClass, ?_, rfl, ⟨_, hpre.paramQ⟩,
      hpre.mapQ, by rw [mapQ, bytes_encodeTiled]⟩
    exact tensorMap_of_address (tensorMapAddress_param_reg hr hpre.paramQ
      ⟨rfl, by decide, by decide, hal.1,
        by have := hra.1; simp only [mapParam, ParamObjectDecl.bytes]; omega⟩) hal.1
      hpre.mapQ (by rw [hcs]; rfl) hv (.inl rfl)
  · have hv : TensorDescriptor.Valid (mapK P.kBase P.sk P.h P.b P.kFill P.kClass) :=
      encodeTiled_valid hta.2.1 ⟨hskp, by omega⟩ hhp ⟨hbp, hbr⟩ hst.2 ⟨by decide, by decide⟩
    refine ⟨P.kMap, mapK P.kBase P.sk P.h P.b P.kFill P.kClass, ?_, rfl, ⟨_, hpre.paramK⟩,
      hpre.mapK, by rw [mapK, bytes_encodeTiled]⟩
    exact tensorMap_of_address (tensorMapAddress_param_reg hr hpre.paramK
      ⟨rfl, by decide, by decide, hal.2.1,
        by have := hra.2.1; simp only [mapParam, ParamObjectDecl.bytes]; omega⟩) hal.2.1
      hpre.mapK (by rw [hcs]; rfl) hv (.inl rfl)
  · have hv : TensorDescriptor.Valid (mapV P.vBase P.sk P.h P.b P.vFill P.vClass) :=
      encodeTiled_valid hta.2.2.1 ⟨hskp, by omega⟩ hhp ⟨hbp, hbr⟩ hst.2 ⟨by decide, by decide⟩
    refine ⟨P.vMap, mapV P.vBase P.sk P.h P.b P.vFill P.vClass, ?_, rfl, ⟨_, hpre.paramV⟩,
      hpre.mapV, by rw [mapV, bytes_encodeTiled]⟩
    exact tensorMap_of_address (tensorMapAddress_param_reg hr hpre.paramV
      ⟨rfl, by decide, by decide, hal.2.2.1,
        by have := hra.2.2.1; simp only [mapParam, ParamObjectDecl.bytes]; omega⟩)
      hal.2.2.1 hpre.mapV (by rw [hcs]; rfl) hv (.inl rfl)

/-- The map of a copy, read through its parameter, is the launch's valid map, of half-precision
elements. -/
theorem map_ok (hpre : Pre P L mem0) {rm : Nat} {cs : List Opnd} {name : String}
    (hcs : cs.length = 4) (hr : t.regs rm = some (.ptr 64 true (.param name) 0))
    (hn : name = param "4" ∨ name = param "5" ∨ name = param "6") :
    ∃ a d, tensorMap L g t (.reg rm) cs .tile = .ok (a, ⟨3, d⟩) ∧ d.format = .f16 := by
  rcases hn with h | h | h
  · obtain ⟨a, d, h1, h2, -⟩ := map_spec (g := g) (bytes := 16384) hpre hcs hr (.inl ⟨h, rfl⟩)
    exact ⟨a, d, h1, h2⟩
  · obtain ⟨a, d, h1, h2, -⟩ := map_spec (g := g) (bytes := 8192) hpre hcs hr (.inr (.inl ⟨h, rfl⟩))
    exact ⟨a, d, h1, h2⟩
  · obtain ⟨a, d, h1, h2, -⟩ := map_spec (g := g) (bytes := 16384) hpre hcs hr
      (.inr (.inr ⟨h, rfl⟩))
    exact ⟨a, d, h1, h2⟩

/-! ### The events of the instructions -/

/-- A poll through registers holding the barrier at `sb + k` and the parity `v`. -/
theorem wait_ev (hpre : Pre P L mem0) {pc x base par k v : Nat} {acq : Bool} {sc : MbarScope}
    (hb : t.regs base = some (sb L k)) (hk : k < 512) (h8 : k % 8 = 0)
    (hp : t.regs par = some (b32 v))
    (hf : Fires pc (eventTmpl asms L g t (.mbarWait x base 0 (.reg par) acq sc)) e o) :
    ∃ ok acq' sc', e.kind = .wait ⟨.shared, ctaOf L g, L.sharedBase + k⟩ (v % 2) ok acq' sc' := by
  have hq : readBits L g t 32 (.reg par) = .ok (truncBits 32 (BitVec.ofNat 64 v)) := by
    simp only [readBits, readReg, hp, b32, bind, Except.bind, pure, Except.pure]
  obtain ⟨ok, acq', sc', he, -⟩ := fires_wait_at (loc_b32 hpre hk h8 hb) hq hf
  refine ⟨ok, acq', sc', ?_⟩
  rw [he]
  simp only [truncBits, BitVec.toNat_ofNat]
  congr 1
  omega

/-- An arrival of one unit through a register holding `sb + k` plus `o`, with the byte count
`v`. -/
theorem arrive_ev (hpre : Pre P L mem0) {pc base k o k' tx v : Nat} {rel : Bool}
    {sc : MbarScope} {st : Option Nat} {o' : Option TState}
    (hb : t.regs base = some (sb L k))
    (hk : k + o < 512) (h8 : (k + o) % 8 = 0) (hko : k + o = k') (hp : t.regs tx = some (b32 v))
    (hv : v < 2 ^ 32)
    (hf : Fires pc (eventTmpl asms L g t (.mbarArrive base o (.reg tx) (.imm 1) false rel sc st))
      e o') :
    ∃ rel' sc', e.kind = .arrive ⟨.shared, ctaOf L g, L.sharedBase + k'⟩ v 1 rel' sc' := by
  subst hko
  have hm := loc_off (g := g) hpre hk h8 hb
  have hbt : readBits L g t 32 (.reg tx) = .ok (BitVec.ofNat 64 v) := readBits_b32 hp hv
  have hbc : readBits L g t 32 (.imm 1) = .ok (truncBits 32 (BitVec.ofInt 64 1)) := rfl
  simp only [eventTmpl, tmaTmpl, Bool.false_eq_true, ↓reduceIte, hm, hbt, hbc, bind,
    Except.bind, pure, Except.pure, ofExec] at hf
  have hv' : (BitVec.ofNat 64 v).toNat = v := by simp only [BitVec.toNat_ofNat]; omega
  have h1 : (truncBits 32 (BitVec.ofInt 64 1)).toNat = 1 := by decide
  cases rel <;> cases sc <;> simp only [widenMbarScope] at hf <;> split_ifs at hf <;>
  exact ⟨_, _, by rw [hf.1, hv', h1]⟩

/-- An election with the full mask. -/
theorem elect_ev {pc : Nat} {dst : Option Nat} {p : Nat}
    (hf : Fires pc (eventTmpl asms L g t (.warp ⟨.elect, none, [dst, some p], [],
      some (.imm (-1))⟩)) e o) : ∃ mask inst ld, e.kind = .elect mask inst ld := by
  have hm := electMember_full (Nat.mod_lt (g % L.block) (show 0 < 32 by decide))
  have hr : readBits L g t 32 (.imm (-1)) = .ok (truncBits 32 (BitVec.ofInt 64 (-1))) := rfl
  have h1 : (truncBits 32 (BitVec.ofInt 64 (-1))).toNat = 4294967295 := by decide
  simp only [eventTmpl, warpTmpl, WarpInstr.rule, electTmpl, hr, h1, laneOf, hm,
    ↓reduceIte] at hf
  obtain ⟨inst, ld, he, -⟩ := hf
  exact ⟨_, inst, ld, by rw [he]⟩

/-- **A firing of a loader copy instruction** issues a tensor copy: the copy `CopyAt` its
operand registers name (the map parameter, the destination in the CTA's window, the even CTA's
barrier, the four coordinate words). It is never undefined behaviour. -/
theorem copy_ev (hpre : Pre P L mem0) (hg : g < L.threads) {pc dst rm r0 r1 r2 r3 mb pr : Nat}
    {off : Int} {name : String} {kd o' dd k bytes : Nat} {w0 w1 w2 w3 : BitVec 64}
    (hf : Fires pc (eventTmpl asms L g t (.cpTensor true true dst off (.reg rm)
      [.reg r0, .reg r1, .reg r2, .reg r3] mb 0 none .tile (some (.reg pr)))) e o)
    (hm : t.regs rm = some (.ptr 64 true (.param name) 0))
    (hn : name = param "4" ∧ bytes = 16384 ∨ name = param "5" ∧ bytes = 8192 ∨
      name = param "6" ∧ bytes = 16384)
    (hd : t.regs dst = some (win L g kd)) (ho : off = o') (hdd : kd + o' = dd)
    (hb : kd + o' ≤ 232448) (h128 : (kd + o') % 128 = 0)
    (hbar : t.regs mb = some (peerV L g k)) (hk : k < 512)
    (h8 : k % 8 = 0) (hr0 : t.regs r0 = some (.bits 32 w0)) (hr1 : t.regs r1 = some (.bits 32 w1))
    (hr2 : t.regs r2 = some (.bits 32 w2)) (hr3 : t.regs r3 = some (.bits 32 w3))
    (hx0 : (truncBits 32 w0).toNat < 2 ^ 31) (hx8 : (truncBits 32 w0).toNat % 8 = 0)
    (hp : t.regs pr = some zero64) :
    ∃ a sp, e.kind = .tensorIssue a sp ∧
      CopyAt L g name [truncBits 32 w0, truncBits 32 w1, truncBits 32 w2, truncBits 32 w3]
        dd k bytes a sp := by
  subst hdd
  obtain ⟨a, d, hmap, hfmt, hpar, hdesc, hby⟩ :=
    map_spec (g := g) (cs := [.reg r0, .reg r1, .reg r2, .reg r3]) hpre rfl hm hn
  have hdl := dst_win hpre hg hd hb ho
  have hml := loc_peer hpre hg hk h8 hbar
  have hal := hpre.sharedAlignment
  have hcta := cta_lt hg
  have hgr := hpre.grid
  have hcl := hpre.cluster
  have hvs : [Opnd.reg r0, .reg r1, .reg r2, .reg r3].mapM (readBits L g t 32) =
      .ok [truncBits 32 w0, truncBits 32 w1, truncBits 32 w2, truncBits 32 w3] := by
    simp [readBits, readReg, hr0, hr1, hr2, hr3, bind, Except.bind, pure, Except.pure]
  have hbox : TensorDescriptor.BoxAligned (TensorMode.tile.transfer d) (fun axis =>
      (BitVec.ofNat 32 ([truncBits 32 w0, truncBits 32 w1, truncBits 32 w2,
        truncBits 32 w3].getD axis.val 0).toNat).toInt) := by
    simp only [TensorMode.transfer, TensorDescriptor.BoxAligned, hfmt,
      TensorDescriptor.Format.bytes, Fin.val_zero, List.getD_cons_zero]
    rw [toInt_ofNat_lt32 hx0]
    omega
  have hrt : TensorRoute L (g / L.block) true (if true = true then .two else .one)
      ⟨.shared, ctaOf L g, L.sharedBase + kd + o'⟩
      ⟨.shared, 2 * (ctaOf L g / 2), L.sharedBase + k⟩ := by
    have h1d := hpre.oneDimLaunch.1
    unfold ctaOf at hcta
    refine ⟨Launch.oneDimLaunch_clusterGridValid hpre.oneDimLaunch, ?_⟩
    simp only [CtaInCluster, SameCtaGroup, Launch.ctaGroupRanks, Launch.oneDim_clusterOfCta h1d,
      Launch.oneDim_rankOfCta h1d, hcl, hgr, CtaGroup.size, ctaOf, ↓reduceIte]
    and_intros <;> first | trivial | omega | (intro h; cases h) | simp
  have hpol : cachePolicyRead L g t (some (.reg pr)) = .ok () := by
    simp [cachePolicyRead, readBits, readReg, hp, zero64, bind, Except.bind, pure, Except.pure]
  have hsb : (L.sharedBase + kd + o') % 128 = 0 := by omega
  rw [cpTensor_tmpl_gen hmap hdl hsb hml hvs hbox hrt hpol] at hf
  obtain ⟨he, -⟩ := hf
  exact ⟨a, _, by rw [he], hpar, rfl, fun _ => rfl, by rw [Nat.add_assoc], rfl, hby, hdesc, rfl,
    rfl, rfl⟩

/-! ### The shape table -/

private theorem er_loop :
    rWarp = 336 ∧ rSmem = 337 ∧ rRank = 338 ∧ rTot = 3903 ∧ rNb = 666 ∧ rNbMul = 667 ∧
    rHeads = 668 ∧ rHMul = 669 ∧ rNbS1 = 344 ∧ rNbS2 = 345 ∧ rHS1 = 348 ∧ rHS2 = 349 ∧
    rN = 350 ∧ rNm1 = 351 ∧ rKLast = 352 ∧ rNm2 = 362 ∧ rQFull0 = 353 ∧ rQEmpty1 = 830 ∧
    rQFull1L = 354 ∧ rQFull1 = 355 ∧ rQEmpty0 = 756 ∧ rWin = 356 ∧ rWinQ 0 = 357 ∧
    rWinQ 1 = 358 ∧ rWinQ 2 = 359 ∧ rWinQ 3 = 360 ∧ rGrid = 361 ∧ rMapK = 3943 ∧
    rMapQ = 3944 ∧ rMapV = 3942 ∧ rNotLead = 52 := by decide +kernel

private theorem er_item :
    rWork = 3908 ∧ rBatch = 3909 ∧ rHead = 3910 ∧ rMblk = 3911 ∧ rTrip = 3912 ∧ rSlot = 3913 ∧
    rPar = 3914 ∧ rQPar = 3915 ∧ rKCol = 363 ∧ rQRow = 364 := by decide +kernel

private theorem er_use :
    rK0Bar = 365 ∧ rK0Wait = 739 ∧ rK0Tx = 749 ∧ rK0Row = 366 ∧ rK0Full = 367 ∧
    rK0Dst = 368 ∧ rQ0Tx = 758 ∧ rQ1Slot = 369 ∧ rQ1Par = 772 ∧ rQ1Tx = 766 ∧ rQ1Row = 370 ∧
    rV0Bar = 371 ∧ rV0Wait = 771 ∧ rV0Tx = 775 ∧ rV0Full = 779 ∧ rV0Dst = 780 ∧ rKBar = 372 ∧
    rKWait = 783 ∧ rKTx = 786 ∧ rKTile = 373 ∧ rKRow = 374 ∧ rKFull = 375 ∧
    rKDst = 376 ∧ rVSlot = 377 ∧ rVPar = 795 ∧ rVBar = 378 ∧ rVWait = 794 ∧ rVTx = 800 ∧
    rVFull = 804 ∧ rVDst = 805 ∧ rNotLead2 = 92 ∧ rTailTx = 859 := by decide +kernel

private theorem er_copy :
    rCol .k0 0 = 753 ∧ rCol .k0 1 = 755 ∧ rCol .q0 0 = 760 ∧ rCol .q0 1 = 762 ∧
    rCol .q1 0 = 768 ∧ rCol .q1 1 = 770 ∧ rCol .k 0 = 791 ∧ rCol .k 1 = 793 ∧
    rMap .k0 0 = 4073 ∧ rMap .k0 1 = 4075 ∧ rMap .q0 0 = 4078 ∧ rMap .q0 1 = 4080 ∧
    rMap .q1 0 = 4083 ∧ rMap .q1 1 = 4085 ∧ rMap .v0 0 = 4088 ∧ rMap .k 0 = 4091 ∧
    rMap .k 1 = 4093 ∧ rMap .v 0 = 4096 ∧
    rPol .k0 0 = 4074 ∧ rPol .k0 1 = 4076 ∧ rPol .q0 0 = 4079 ∧ rPol .q0 1 = 4081 ∧
    rPol .q1 0 = 4084 ∧ rPol .q1 1 = 4086 ∧ rPol .v0 0 = 4089 ∧ rPol .k 0 = 4092 ∧
    rPol .k 1 = 4094 ∧ rPol .v 0 = 4097 := by decide +kernel

private theorem er_drain :
    rDrainAddr 0 = 819 ∧ rDrainAddr 1 = 820 ∧ rDrainAddr 2 = 822 ∧ rDrainAddr 3 = 824 ∧
    rDrainAddr 4 = 826 ∧ rDrainAddr 5 = 828 ∧ rDrainPar 0 = 3914 ∧ rDrainPar 1 = 821 ∧
    rDrainPar 2 = 823 ∧ rDrainPar 3 = 825 ∧ rDrainPar 4 = 827 ∧ rDrainPar 5 = 829 := by
  decide +kernel

set_option hygiene false in
/-- The register facts of a state, one hypothesis per register (register indices as numbers),
and the instruction `ins` of its site from the code lookup `code`. -/
local macro "site_regs " code:term : tactic => `(tactic| (
  obtain rfl := Option.some.inj (hc.symm.trans $code)
  obtain ⟨-, -, -, -, hS⟩ := hat
  simp only [SiteRegs, BodyRegs, ItemRegs, LoopRegs, RingRegs, Ring1Regs, TripVRegs, DrainRegs,
    er_loop, er_item, er_use, er_copy, er_drain] at hS
  casesm* _ ∧ _))

set_option hygiene false in
/-- The common context of a site's event. -/
local macro "ev_ctx" : tactic => `(tactic| (
  intro hat hi hc hf
  have hs6 : s < 6 := hi.s
  have hsn := snext_lt hs6))

/-- A small coordinate word's value. -/
local macro "w32_ok" : tactic => `(tactic| (simp only [truncBits, BitVec.toNat_ofNat]; omega))

section
variable {ins : Instr}

private theorem ev_wait (hpre : Pre P L mem0) (u : UseK) (i tt s ph qp : Nat) :
    AtD L g ⟨.wait u, i, tt, s, ph, qp⟩ t → Inv L g ⟨.wait u, i, tt, s, ph, qp⟩ →
    kernel.code[(Site.wait u).pc]? = some ins →
    Fires (Site.wait u).pc (eventTmpl asms L g t ins.op) e o →
    Ev L g ⟨.wait u, i, tt, s, ph, qp⟩ e := by
  ev_ctx
  cases u <;> simp only [Ev, PollIs]
  · site_regs Cert.Shard0.code_mbarWait_0
    exact wait_ev hpre (by assumption) (by omega) (by omega) (by assumption) hf
  · site_regs Cert.Shard0.code_mbarWait_1
    exact wait_ev hpre (by assumption) (by omega) (by omega) (by assumption) hf
  · site_regs Cert.Shard0.code_mbarWait_2
    exact wait_ev hpre (by assumption) (by omega) (by omega) (by assumption) hf
  · site_regs Cert.Shard0.code_mbarWait_3
    exact wait_ev hpre (by assumption) (by omega) (by omega) (by assumption) hf
  · site_regs Cert.Shard0.code_mbarWait_4
    exact wait_ev hpre (by assumption) (by omega) (by omega) (by assumption) hf
  · site_regs Cert.Shard0.code_mbarWait_5
    exact wait_ev hpre (by assumption) (by omega) (by omega) (by assumption) hf

private theorem ev_drain (hpre : Pre P L mem0) (k : Fin 6) (i tt s ph qp : Nat) :
    AtD L g ⟨.drain k, i, tt, s, ph, qp⟩ t → Inv L g ⟨.drain k, i, tt, s, ph, qp⟩ →
    kernel.code[Site.pc (.drain k)]? = some ins →
    Fires (Site.pc (.drain k)) (eventTmpl asms L g t ins.op) e o →
    Ev L g ⟨.drain k, i, tt, s, ph, qp⟩ e := by
  ev_ctx
  have hA := sAfter_lt hs6
  simp only [Ev, PollIs]
  match k with
  | 0 =>
    have := hA ((0 : Fin 6).val)
    site_regs Cert.Shard0.code_mbarWait_6
    exact wait_ev hpre (by assumption) (by omega) (by omega) (by assumption) hf
  | 1 =>
    have := hA ((1 : Fin 6).val)
    site_regs Cert.Shard0.code_mbarWait_7
    exact wait_ev hpre (by assumption) (by omega) (by omega) (by assumption) hf
  | 2 =>
    have := hA ((2 : Fin 6).val)
    site_regs Cert.Shard0.code_mbarWait_8
    exact wait_ev hpre (by assumption) (by omega) (by omega) (by assumption) hf
  | 3 =>
    have := hA ((3 : Fin 6).val)
    site_regs Cert.Shard0.code_mbarWait_9
    exact wait_ev hpre (by assumption) (by omega) (by omega) (by assumption) hf
  | 4 =>
    have := hA ((4 : Fin 6).val)
    site_regs Cert.Shard1.code_mbarWait_10
    exact wait_ev hpre (by assumption) (by omega) (by omega) (by assumption) hf
  | 5 =>
    have := hA ((5 : Fin 6).val)
    site_regs Cert.Shard1.code_mbarWait_11
    exact wait_ev hpre (by assumption) (by omega) (by omega) (by assumption) hf

private theorem ev_drainQ (hpre : Pre P L mem0) (i tt s ph qp : Nat) :
    AtD L g ⟨.drainQ, i, tt, s, ph, qp⟩ t → Inv L g ⟨.drainQ, i, tt, s, ph, qp⟩ →
    kernel.code[Site.pc (.drainQ)]? = some ins →
    Fires (Site.pc (.drainQ)) (eventTmpl asms L g t ins.op) e o →
    Ev L g ⟨.drainQ, i, tt, s, ph, qp⟩ e := by
  ev_ctx
  simp only [Ev, PollIs]
  site_regs Cert.Shard1.code_mbarWait_12
  exact wait_ev hpre (by assumption) (by omega) (by omega) (by assumption) hf

private theorem ev_elA (u : UseK) (i tt s ph qp : Nat) :
    AtD L g ⟨.elA u, i, tt, s, ph, qp⟩ t → Inv L g ⟨.elA u, i, tt, s, ph, qp⟩ →
    kernel.code[Site.pc (.elA u)]? = some ins →
    Fires (Site.pc (.elA u)) (eventTmpl asms L g t ins.op) e o →
    Ev L g ⟨.elA u, i, tt, s, ph, qp⟩ e := by
  ev_ctx
  simp only [Ev]
  cases u
  · obtain rfl := Option.some.inj (hc.symm.trans Cert.Shard0.code_elect_15)
    exact elect_ev hf
  · obtain rfl := Option.some.inj (hc.symm.trans Cert.Shard0.code_elect_18)
    exact elect_ev hf
  · obtain rfl := Option.some.inj (hc.symm.trans Cert.Shard0.code_elect_21)
    exact elect_ev hf
  · obtain rfl := Option.some.inj (hc.symm.trans Cert.Shard0.code_elect_24)
    exact elect_ev hf
  · obtain rfl := Option.some.inj (hc.symm.trans Cert.Shard0.code_elect_26)
    exact elect_ev hf
  · obtain rfl := Option.some.inj (hc.symm.trans Cert.Shard0.code_elect_29)
    exact elect_ev hf

private theorem ev_elC (u : UseK) (j : Fin 2)
    (i tt s ph qp : Nat) :
    AtD L g ⟨.elC u j, i, tt, s, ph, qp⟩ t → Inv L g ⟨.elC u j, i, tt, s, ph, qp⟩ →
    kernel.code[Site.pc (.elC u j)]? = some ins →
    Fires (Site.pc (.elC u j)) (eventTmpl asms L g t ins.op) e o →
    Ev L g ⟨.elC u j, i, tt, s, ph, qp⟩ e := by
  ev_ctx
  simp only [Ev]
  cases u <;> obtain rfl | rfl := fin2_cases j
  · obtain rfl := Option.some.inj (hc.symm.trans Cert.Shard0.code_elect_16)
    exact elect_ev hf
  · obtain rfl := Option.some.inj (hc.symm.trans Cert.Shard0.code_elect_17)
    exact elect_ev hf
  · obtain rfl := Option.some.inj (hc.symm.trans Cert.Shard0.code_elect_19)
    exact elect_ev hf
  · obtain rfl := Option.some.inj (hc.symm.trans Cert.Shard0.code_elect_20)
    exact elect_ev hf
  · obtain rfl := Option.some.inj (hc.symm.trans Cert.Shard0.code_elect_22)
    exact elect_ev hf
  · obtain rfl := Option.some.inj (hc.symm.trans Cert.Shard0.code_elect_23)
    exact elect_ev hf
  · obtain rfl := Option.some.inj (hc.symm.trans Cert.Shard0.code_elect_25)
    exact elect_ev hf
  · obtain rfl := Option.some.inj (hc.symm.trans Cert.Shard0.code_elect_25)
    exact elect_ev hf
  · obtain rfl := Option.some.inj (hc.symm.trans Cert.Shard0.code_elect_27)
    exact elect_ev hf
  · obtain rfl := Option.some.inj (hc.symm.trans Cert.Shard0.code_elect_28)
    exact elect_ev hf
  · obtain rfl := Option.some.inj (hc.symm.trans Cert.Shard0.code_elect_30)
    exact elect_ev hf
  · obtain rfl := Option.some.inj (hc.symm.trans Cert.Shard0.code_elect_30)
    exact elect_ev hf

private theorem ev_elTail (i tt s ph qp : Nat) :
    AtD L g ⟨.elTail, i, tt, s, ph, qp⟩ t → Inv L g ⟨.elTail, i, tt, s, ph, qp⟩ →
    kernel.code[Site.pc (.elTail)]? = some ins →
    Fires (Site.pc (.elTail)) (eventTmpl asms L g t ins.op) e o →
    Ev L g ⟨.elTail, i, tt, s, ph, qp⟩ e := by
  ev_ctx
  simp only [Ev]
  obtain rfl := Option.some.inj (hc.symm.trans Cert.Shard1.code_elect_31)
  exact elect_ev hf

private theorem ev_arrive (hpre : Pre P L mem0) (u : UseK) (i tt s ph qp : Nat) :
    AtD L g ⟨.arrive u, i, tt, s, ph, qp⟩ t → Inv L g ⟨.arrive u, i, tt, s, ph, qp⟩ →
    kernel.code[Site.pc (.arrive u)]? = some ins →
    Fires (Site.pc (.arrive u)) (eventTmpl asms L g t ins.op) e o →
    Ev L g ⟨.arrive u, i, tt, s, ph, qp⟩ e := by
  ev_ctx
  simp only [Ev, ArriveIs]
  cases u
  · site_regs Cert.Shard0.code_mbarArrive_0
    exact arrive_ev hpre (k := 8 * s) (o := 32) (by assumption) (by omega) (by omega) (by omega)
      (by assumption) (by omega) hf
  · site_regs Cert.Shard0.code_mbarArrive_1
    exact arrive_ev hpre (k := 0) (o := 0) (by assumption) (by omega) (by omega) (by omega)
      (by assumption) (by omega) hf
  · site_regs Cert.Shard0.code_mbarArrive_2
    exact arrive_ev hpre (k := 8) (o := 0) (by assumption) (by omega) (by omega) (by omega)
      (by assumption) (by omega) hf
  · site_regs Cert.Shard0.code_mbarArrive_3
    exact arrive_ev hpre (k := 8 * snext s) (o := 32) (by assumption) (by omega) (by omega)
      (by omega) (by assumption) (by omega) hf
  · site_regs Cert.Shard0.code_mbarArrive_4
    exact arrive_ev hpre (k := 8 * s) (o := 32) (by assumption) (by omega) (by omega) (by omega)
      (by assumption) (by omega) hf
  · site_regs Cert.Shard0.code_mbarArrive_5
    exact arrive_ev hpre (k := 8 * snext s) (o := 32) (by assumption) (by omega) (by omega)
      (by omega) (by assumption) (by omega) hf

private theorem ev_arriveTail (hpre : Pre P L mem0) (i tt s ph qp : Nat) :
    AtD L g ⟨.arriveTail, i, tt, s, ph, qp⟩ t → Inv L g ⟨.arriveTail, i, tt, s, ph, qp⟩ →
    kernel.code[Site.pc (.arriveTail)]? = some ins →
    Fires (Site.pc (.arriveTail)) (eventTmpl asms L g t ins.op) e o →
    Ev L g ⟨.arriveTail, i, tt, s, ph, qp⟩ e := by
  ev_ctx
  simp only [Ev, ArriveIs]
  site_regs Cert.Shard1.code_mbarArrive_6
  exact arrive_ev hpre (k := 8) (o := 0) (by assumption) (by omega) (by omega) (by omega)
    (by assumption) (by omega) hf

private theorem ev_setMaxReg (i tt s ph qp : Nat) :
    AtD L g ⟨.setMaxReg, i, tt, s, ph, qp⟩ t → Inv L g ⟨.setMaxReg, i, tt, s, ph, qp⟩ →
    kernel.code[Site.pc (.setMaxReg)]? = some ins →
    Fires (Site.pc (.setMaxReg)) (eventTmpl asms L g t ins.op) e o →
    Ev L g ⟨.setMaxReg, i, tt, s, ph, qp⟩ e := by
  ev_ctx
  obtain ⟨inst, he, -⟩ := site_set_max_reg hc Cert.Shard0.code_setMaxReg_1 (by decide) hf
  exact ⟨_, _, inst, by rw [he]⟩

private theorem ev_head (hpre : Pre P L mem0) (i tt s ph qp : Nat) :
    AtD L g ⟨.head, i, tt, s, ph, qp⟩ t → Inv L g ⟨.head, i, tt, s, ph, qp⟩ →
    kernel.code[Site.pc (.head)]? = some ins →
    Fires (Site.pc (.head)) (eventTmpl asms L g t ins.op) e o →
    Ev L g ⟨.head, i, tt, s, ph, qp⟩ e := by
  ev_ctx
  site_regs Cert.Shard0.code_shfl_4
  obtain ⟨recv, ok, he, -⟩ := site_shfl (p := none) (av := b32 (rank L g)) hc
    Cert.Shard0.code_shfl_4 rfl (by decide)
    (by rw [hpre.block]) (by simp [readValue, readReg, *, pure, Except.pure]) rfl rfl rfl hf
  exact ⟨_, _, _, _, recv, ok, by rw [he]⟩

private theorem ev_exit (i tt s ph qp : Nat) :
    AtD L g ⟨.exit, i, tt, s, ph, qp⟩ t → Inv L g ⟨.exit, i, tt, s, ph, qp⟩ →
    kernel.code[Site.pc (.exit)]? = some ins →
    Fires (Site.pc (.exit)) (eventTmpl asms L g t ins.op) e o →
    Ev L g ⟨.exit, i, tt, s, ph, qp⟩ e := by
  ev_ctx
  obtain ⟨he, -⟩ := site_ret hc Cert.Shard9.code_exit_0 hf
  simp only [Ev]
  rw [he]

private theorem ev_copy_k0 (hpre : Pre P L mem0) (hg : g < L.threads) (j : Fin 2)
    (i tt s ph qp : Nat) :
    AtD L g ⟨.copy .k0 j, i, tt, s, ph, qp⟩ t → Inv L g ⟨.copy .k0 j, i, tt, s, ph, qp⟩ →
    kernel.code[Site.pc (.copy .k0 j)]? = some ins →
    Fires (Site.pc (.copy .k0 j)) (eventTmpl asms L g t ins.op) e o →
    Ev L g ⟨.copy .k0 j, i, tt, s, ph, qp⟩ e := by
  ev_ctx
  simp only [Ev, CopyOf, copyWords]
  obtain rfl | rfl := fin2_cases j
  · site_regs Cert.Shard0.code_bulkCopy_0
    exact copy_ev hpre hg hf (kd := 16384 * s) (o' := 134144)
      (by assumption) (.inr (.inl ⟨rfl, rfl⟩)) (by assumption) rfl
      (by omega) (by omega) (by omega) (by assumption) (by omega) (by omega) (by assumption)
      (by assumption) (by assumption) (by assumption) (by w32_ok)
      (by w32_ok) (by assumption)
  · site_regs Cert.Shard0.code_bulkCopy_1
    exact copy_ev hpre hg hf (kd := 16384 * s) (o' := 142336)
      (by assumption) (.inr (.inl ⟨rfl, rfl⟩)) (by assumption) rfl
      (by omega) (by omega) (by omega) (by assumption) (by omega) (by omega) (by assumption)
      (by assumption) (by assumption) (by assumption) (by w32_ok)
      (by w32_ok) (by assumption)

private theorem ev_copy_q0 (hpre : Pre P L mem0) (hg : g < L.threads) (j : Fin 2)
    (i tt s ph qp : Nat) :
    AtD L g ⟨.copy .q0 j, i, tt, s, ph, qp⟩ t → Inv L g ⟨.copy .q0 j, i, tt, s, ph, qp⟩ →
    kernel.code[Site.pc (.copy .q0 j)]? = some ins →
    Fires (Site.pc (.copy .q0 j)) (eventTmpl asms L g t ins.op) e o →
    Ev L g ⟨.copy .q0 j, i, tt, s, ph, qp⟩ e := by
  ev_ctx
  simp only [Ev, CopyOf, copyWords]
  obtain rfl | rfl := fin2_cases j
  · site_regs Cert.Shard0.code_bulkCopy_2
    exact copy_ev hpre hg hf (kd := 68608) (o' := 0)
      (by assumption) (.inl ⟨rfl, rfl⟩) (by assumption) rfl
      (by omega) (by omega) (by omega) (by assumption) (by omega) (by omega) (by assumption)
      (by assumption) (by assumption) (by assumption) (by w32_ok)
      (by w32_ok) (by assumption)
  · site_regs Cert.Shard0.code_bulkCopy_3
    exact copy_ev hpre hg hf (kd := 84992) (o' := 0)
      (by assumption) (.inl ⟨rfl, rfl⟩) (by assumption) rfl
      (by omega) (by omega) (by omega) (by assumption) (by omega) (by omega) (by assumption)
      (by assumption) (by assumption) (by assumption) (by w32_ok)
      (by w32_ok) (by assumption)

private theorem ev_copy_q1 (hpre : Pre P L mem0) (hg : g < L.threads) (j : Fin 2)
    (i tt s ph qp : Nat) :
    AtD L g ⟨.copy .q1 j, i, tt, s, ph, qp⟩ t → Inv L g ⟨.copy .q1 j, i, tt, s, ph, qp⟩ →
    kernel.code[Site.pc (.copy .q1 j)]? = some ins →
    Fires (Site.pc (.copy .q1 j)) (eventTmpl asms L g t ins.op) e o →
    Ev L g ⟨.copy .q1 j, i, tt, s, ph, qp⟩ e := by
  ev_ctx
  simp only [Ev, CopyOf, copyWords]
  obtain rfl | rfl := fin2_cases j
  · site_regs Cert.Shard0.code_bulkCopy_4
    exact copy_ev hpre hg hf (kd := 101376) (o' := 0)
      (by assumption) (.inl ⟨rfl, rfl⟩) (by assumption) rfl
      (by omega) (by omega) (by omega) (by assumption) (by omega) (by omega) (by assumption)
      (by assumption) (by assumption) (by assumption) (by w32_ok)
      (by w32_ok) (by assumption)
  · site_regs Cert.Shard0.code_bulkCopy_5
    exact copy_ev hpre hg hf (kd := 117760) (o' := 0)
      (by assumption) (.inl ⟨rfl, rfl⟩) (by assumption) rfl
      (by omega) (by omega) (by omega) (by assumption) (by omega) (by omega) (by assumption)
      (by assumption) (by assumption) (by assumption) (by w32_ok)
      (by w32_ok) (by assumption)

private theorem ev_copy_k (hpre : Pre P L mem0) (hg : g < L.threads) (j : Fin 2)
    (i tt s ph qp : Nat) :
    AtD L g ⟨.copy .k j, i, tt, s, ph, qp⟩ t → Inv L g ⟨.copy .k j, i, tt, s, ph, qp⟩ →
    kernel.code[Site.pc (.copy .k j)]? = some ins →
    Fires (Site.pc (.copy .k j)) (eventTmpl asms L g t ins.op) e o →
    Ev L g ⟨.copy .k j, i, tt, s, ph, qp⟩ e := by
  ev_ctx
  have htr : tt + 2 ≤ n L := hi.trip rfl
  have hn := (shape hpre).2.2.2.2.2.1
  simp only [Ev, CopyOf, copyWords]
  obtain rfl | rfl := fin2_cases j
  · site_regs Cert.Shard0.code_bulkCopy_7
    exact copy_ev hpre hg hf (kd := 16384 * s) (o' := 134144)
      (by assumption) (.inr (.inl ⟨rfl, rfl⟩)) (by assumption) rfl
      (by omega) (by omega) (by omega) (by assumption) (by omega) (by omega) (by assumption)
      (by assumption) (by assumption) (by assumption) (by w32_ok)
      (by w32_ok) (by assumption)
  · site_regs Cert.Shard0.code_bulkCopy_8
    exact copy_ev hpre hg hf (kd := 16384 * s) (o' := 142336)
      (by assumption) (.inr (.inl ⟨rfl, rfl⟩)) (by assumption) rfl
      (by omega) (by omega) (by omega) (by assumption) (by omega) (by omega) (by assumption)
      (by assumption) (by assumption) (by assumption) (by w32_ok)
      (by w32_ok) (by assumption)

private theorem ev_copy_v0 (hpre : Pre P L mem0) (hg : g < L.threads) (j : Fin 2)
    (i tt s ph qp : Nat) :
    AtD L g ⟨.copy .v0 j, i, tt, s, ph, qp⟩ t → Inv L g ⟨.copy .v0 j, i, tt, s, ph, qp⟩ →
    kernel.code[Site.pc (.copy .v0 j)]? = some ins →
    Fires (Site.pc (.copy .v0 j)) (eventTmpl asms L g t ins.op) e o →
    Ev L g ⟨.copy .v0 j, i, tt, s, ph, qp⟩ e := by
  ev_ctx
  have hrk : rank L g < 2 := Nat.mod_lt _ (by decide)
  simp only [Ev, CopyOf, copyWords]
  site_regs Cert.Shard0.code_bulkCopy_6
  exact copy_ev hpre hg hf (kd := 16384 * snext s) (o' := 134144)
      (by assumption) (.inr (.inr ⟨rfl, rfl⟩)) (by assumption) rfl
    (by omega) (by omega) (by omega) (by assumption) (by omega) (by omega) (by assumption)
    (by assumption) (by assumption) (by assumption) (by w32_ok)
    (by w32_ok) (by assumption)

private theorem ev_copy_v (hpre : Pre P L mem0) (hg : g < L.threads) (j : Fin 2)
    (i tt s ph qp : Nat) :
    AtD L g ⟨.copy .v j, i, tt, s, ph, qp⟩ t → Inv L g ⟨.copy .v j, i, tt, s, ph, qp⟩ →
    kernel.code[Site.pc (.copy .v j)]? = some ins →
    Fires (Site.pc (.copy .v j)) (eventTmpl asms L g t ins.op) e o →
    Ev L g ⟨.copy .v j, i, tt, s, ph, qp⟩ e := by
  ev_ctx
  have hrk : rank L g < 2 := Nat.mod_lt _ (by decide)
  simp only [Ev, CopyOf, copyWords]
  site_regs Cert.Shard0.code_bulkCopy_9
  exact copy_ev hpre hg hf (kd := 16384 * snext s) (o' := 134144)
      (by assumption) (.inr (.inr ⟨rfl, rfl⟩)) (by assumption) rfl
    (by omega) (by omega) (by omega) (by assumption) (by omega) (by omega) (by assumption)
    (by assumption) (by assumption) (by assumption) (by w32_ok)
    (by w32_ok) (by assumption)

end


/-- **The event a loader state fires is the event of its site.** -/
theorem site_event (hpre : Pre P L mem0) (hg : g < L.threads) :
    Shape (machine L g) (Ev L g) := by
  intro d t ins e o hat hi hc hf
  obtain ⟨site, i, tt, s, ph, qp⟩ := d
  cases site with
  | setMaxReg => exact ev_setMaxReg i tt s ph qp hat hi hc hf
  | head => exact ev_head hpre i tt s ph qp hat hi hc hf
  | wait u => exact ev_wait hpre u i tt s ph qp hat hi hc hf
  | elA u => exact ev_elA u i tt s ph qp hat hi hc hf
  | arrive u => exact ev_arrive hpre u i tt s ph qp hat hi hc hf
  | elC u j => exact ev_elC u j i tt s ph qp hat hi hc hf
  | copy u j =>
    cases u
    · exact ev_copy_k0 hpre hg j i tt s ph qp hat hi hc hf
    · exact ev_copy_q0 hpre hg j i tt s ph qp hat hi hc hf
    · exact ev_copy_q1 hpre hg j i tt s ph qp hat hi hc hf
    · exact ev_copy_v0 hpre hg j i tt s ph qp hat hi hc hf
    · exact ev_copy_k hpre hg j i tt s ph qp hat hi hc hf
    · exact ev_copy_v hpre hg j i tt s ph qp hat hi hc hf
  | drain k => exact ev_drain hpre k i tt s ph qp hat hi hc hf
  | drainQ => exact ev_drainQ hpre i tt s ph qp hat hi hc hf
  | elTail => exact ev_elTail i tt s ph qp hat hi hc hf
  | arriveTail => exact ev_arriveTail hpre i tt s ph qp hat hi hc hf
  | exit => exact ev_exit i tt s ph qp hat hi hc hf

/-- `site_event` in the argument order of the Flow-based tree, over the V5 `AtD`. -/
theorem site_event' (hpre : Pre P L mem0) (hg : g < L.threads) {d : D} {u : TState}
    {ins : Instr} (hi : Inv L g d) (h : AtD L g d t) (hc : kernel.code[d.site.pc]? = some ins)
    (hf : Fires d.site.pc (eventTmpl asms L g t ins.op) e (some u)) : Ev L g d e :=
  site_event hpre hg (d := d) h hi hc hf

/-- No site's event is undefined behaviour. -/
theorem ev_not_ub {d : D} {pc : Nat} {f : Fault} (h : Ev L g d ⟨pc, .ub f⟩) : False := by
  simp only [Ev] at h
  split at h <;> simp [PollIs, ArriveIs] at h

/-- **Every loader site has a template that excludes undefined behaviour.** -/
theorem tmplOk (hpre : Pre P L mem0) (hg : g < L.threads) : (machine L g).TmplOk :=
  fun d t _ hat hi hc f htm => ev_not_ub (site_event hpre hg (d := d) (o := none) hat hi hc
    (by rw [htm]; exact ⟨rfl, rfl⟩))

end

end
end PTX.Kernels.FlashAttn4Fwd.Proof.Loader
