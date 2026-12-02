-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.FlashAttn4Fwd.Proof.Ref.CorrectionV5Ops
public import Lemmas.V5.Step.Combinators
public import Lemmas.Arith.CeilDiv
public import Kernels.FlashAttn4Fwd.Proof.Ref.SoftmaxDef
import Kernels.FlashAttn4Fwd.Proof.Ref.SoftmaxV5Common
public import Kernels.FlashAttn4Fwd.Proof.Ref.ValueOpsRun
import Tactics.KernelRfl
import Kernels.FlashAttn4Fwd.Proof.Cert.Shard2
import Kernels.FlashAttn4Fwd.Proof.Cert.Shard3
import Kernels.FlashAttn4Fwd.Proof.Cert.Shard4
import Kernels.FlashAttn4Fwd.Proof.Cert.Shard5
import Kernels.FlashAttn4Fwd.Proof.Cert.Shard6
import Kernels.FlashAttn4Fwd.Proof.Cert.Shard7
import Lemmas.V5.Cert.ShardLookup
import Lemmas.V5.SiteStep.Sync
import Tactics.PccClose


public import Kernels.FlashAttn4Fwd.Proof.Ref.SoftmaxV5ArithCommon

public section

/-! # Integer continuations and row-sum runs -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof.Softmax
open PTX PTX.Proof PTX.V5 PTX.V5.Core PTX.V5.Cert PTX.V5.Step

noncomputable section
set_option maxRecDepth 100000

variable {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat}

namespace Arith

/-! ## 10. Integer pieces of paths (evaluated) -/

/-- The path through the given PCs, from the shards. -/
@[expose] def apath (pcs : List Nat) : List (Nat × Instr) :=
  pcs.map fun pc => (pc, (alook pc).getD ⟨none, .ret⟩)

open Lean Meta in
dsimproc_decl reduceAPath (apath _) := fun e => do
  if e.hasFVar || e.hasMVar then return .continue
  return .done (← withTransparency .all (reduce e))

theorem apath_table {pcs : List Nat} (h : (pcs.all fun pc => (alook pc).isSome) = true) :
    checkCodeTable kernel (apath pcs) := by
  induction pcs with
  | nil => rfl
  | cons pc pcs ih =>
    simp only [List.all_cons, Bool.and_eq_true] at h
    obtain ⟨ins, hi⟩ := Option.isSome_iff_exists.mp h.1
    simp only [apath, List.map_cons, checkCodeTable, List.cons.injEq, hi, Option.getD_some]
    exact ⟨alook_code hi, ih h.2⟩

/-- The registers the instructions at `pcs` write. -/
@[expose] def apathW (pcs : List Nat) : List Nat :=
  (apath pcs).flatMap fun p => instrWrites p.2

open Lean Meta in
dsimproc_decl reduceAPathW (apathW _) := fun e => do
  if e.hasFVar || e.hasMVar then return .continue
  return .done (← withTransparency .all (reduce e))

/-- A piece of a path between register facts. -/
@[expose] def ASeg (L : Launch) (g : Nat) (pc : Nat) (pcs : List Nat) (F : List (Nat × Value))
    (stop : Nat) (G : List (Nat × Value)) : Prop :=
  ∀ (regs : Nat → Option Value) (cf : Option Bool), Holds regs F → ∃ t',
    execPath asms L g (apath pcs) ⟨pc, regs, cf, 0, [], none⟩ = some t' ∧ t'.pc = stop ∧
      t'.sub = 0 ∧ t'.acc = [] ∧ t'.fault = none ∧ Holds t'.regs G ∧
      ∀ r, r ∉ apathW pcs → r ∉ F.map Prod.fst → t'.regs r = regs r

/-- Prove a piece by evaluation (`seg_run` of the softmax steps, over the shards). -/
macro "ar_seg_run" " [" ts:Lean.Parser.Tactic.simpLemma,* "]"
    " [" ns:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic| (
  intro regs cf hF
  rw [← toRegsOver_eq_of_holds hF]
  refine ⟨?tt, ?run, ?pc, ?sub, ?acc, ?flt, ?holds, ?frame⟩
  case run =>
    simp only [reduceAPath]
    pcc_unroll_run [$ts,*]
  case pc => rfl
  case sub => rfl
  case acc => rfl
  case flt => rfl
  case holds =>
    simp only [Holds, and_true]
    try and_intros
    all_goals (try dsimp only [TState.regs])
    all_goals sm_read [$ts,*]
    all_goals first | with_reducible rfl | sm_nf [$ns,*]
  case frame =>
    intro r hr hrF
    simp only [reduceAPathW, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
      or_false, not_or] at hr hrF
    try dsimp only [TState.regs]
    try simp only [PTX.next, PTX.V5.Cert.setReg_mk_toRegsOver, PTX.V5.Tactics.reduceInsReg,
      PTX.V5.Cert.next_mk, PTX.V5.Cert.skip_mk]
    all_goals simp only [PTX.V5.Cert.toRegsOver_cons, PTX.V5.Cert.toRegsOver_nil]
    all_goals simp (disch := omega) only [beq_eq_false_iff_ne.mpr, Bool.false_eq_true,
      ↓reduceIte]))

/-- A piece from a concrete state, as local steps. -/
theorem aseg_steps {pc stop : Nat} {pcs : List Nat} {F G : List (Nat × Value)}
    (h : ASeg L g pc pcs F stop G) (ht : (pcs.all fun pc => (alook pc).isSome) = true)
    {t : TState} (hpc : t.pc = pc) (hsub : t.sub = 0) (hacc : t.acc = []) (hf : t.fault = none)
    (hF : Holds t.regs F) : ∃ t', run kernel asms L g (apath pcs).length t = some t' ∧
      t'.pc = stop ∧ t'.sub = 0 ∧ t'.acc = [] ∧ t'.fault = none ∧ Holds t'.regs G ∧
      ∀ r, r ∉ apathW pcs → r ∉ F.map Prod.fst → t'.regs r = t.regs r := by
  obtain ⟨pc0, regs, cf, sub, acc, fault⟩ := t
  simp only at hpc hsub hacc hf hF
  subst hpc hsub hacc hf
  obtain ⟨t', e, h1⟩ := h regs cf hF
  exact ⟨t', runPath_generic (apath_table ht) e, h1⟩

theorem apath_append (a b : List Nat) : apath (a ++ b) = apath a ++ apath b :=
  List.map_append ..

theorem apathW_append (a b : List Nat) : apathW (a ++ b) = apathW a ++ apathW b := by
  simp [apathW, apath_append]

theorem ASeg.comp {pc mid stop : Nat} {p q : List Nat} {F G H : List (Nat × Value)}
    (h1 : ASeg L g pc p F mid G) (h2 : ASeg L g mid q G stop H)
    (hG : ∀ r ∈ G.map Prod.fst, r ∉ apathW p → r ∈ F.map Prod.fst) :
    ASeg L g pc (p ++ q) F stop H := by
  intro regs cf hF
  obtain ⟨t1, e1, hpc, hsub, hacc, hf, hG1, fr1⟩ := h1 regs cf hF
  obtain ⟨pc1, regs1, cf1, sub1, acc1, f1⟩ := t1
  simp only at hpc hsub hacc hf; subst hpc hsub hacc hf
  obtain ⟨t2, e2, hpc2, hsub2, hacc2, hf2, hH, fr2⟩ := h2 regs1 cf1 hG1
  refine ⟨t2, by rw [apath_append, execPath_append, e1, Option.bind_some, e2], hpc2, hsub2,
    hacc2, hf2, hH, fun r hr hrF => ?_⟩
  rw [apathW_append, List.mem_append, not_or] at hr
  have hrG : r ∉ G.map Prod.fst := fun hm => hrF (hG r hm hr.1)
  rw [fr2 r hr.2 hrG]; exact fr1 r hr.1 hrF

/-- A piece from more registers, to fewer. -/
theorem ASeg.mono {pc stop : Nat} {p : List Nat} {F F' G G' : List (Nat × Value)}
    (h : ASeg L g pc p F stop G) (hF : ∀ x ∈ F, x ∈ F') (hG : ∀ x ∈ G', x ∈ G) :
    ASeg L g pc p F' stop G' := by
  intro regs cf hF'
  obtain ⟨t', e, h1, h2, h3, h4, hG1, fr⟩ := h regs cf (holds_sub hF' hF)
  refine ⟨t', e, h1, h2, h3, h4, holds_sub hG1 hG, fun r hr hrF => fr r hr fun hm => hrF ?_⟩
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hm
  exact List.mem_map.mpr ⟨x, hF x hx, rfl⟩

/-- The registers of `G` are written by `p` or held in `F` (checked by the kernel). -/
@[expose] def akeysOk (p : List Nat) (F G : List (Nat × Value)) : Bool :=
  (G.map Prod.fst).all fun r => (apathW p).contains r || (F.map Prod.fst).contains r

theorem akeysOk_spec {p : List Nat} {F G : List (Nat × Value)} (h : akeysOk p F G = true) :
    ∀ r ∈ G.map Prod.fst, r ∉ apathW p → r ∈ F.map Prod.fst := by
  intro r hr hw
  have := List.all_eq_true.mp h r hr
  simp only [Bool.or_eq_true, List.contains_iff_mem] at this
  exact this.resolve_left hw

/-! ## Register names

The scalar registers the integer pieces below hold, named after the instructions that read or
write them (`SoftmaxDef`: `rTilePar`, `rTrip`, ...; `waitP`; checked by `aregs_eq`). The names
are local notations for the literals, so the pieces' statements keep the literal indices their
users (`SoftmaxV5Steps`) reduce by `omega`. -/

/-- The parities of the score and statistics polls, the trip, `n - 1`, the warp index. -/
local notation "aTilePar" => (3935 : Nat)
local notation "aStatsPar" => (3934 : Nat)
local notation "aTrip" => (3931 : Nat)
local notation "aTripsM1" => (404 : Nat)
local notation "aWarp" => (336 : Nat)
/-- The stage's row base and the thread index. -/
local notation "aRow0" => (2053 : Nat)
local notation "aTid" => (2054 : Nat)
/-- A loop trip's Tensor Memory addresses (loads `0 … 3`, stores `1`, `3`). -/
local notation "aLd0" => (2057 : Nat)
local notation "aLd1" => (2059 : Nat)
local notation "aLd2" => (2060 : Nat)
local notation "aLd3" => (2058 : Nat)
local notation "aSt1" => (2062 : Nat)
local notation "aSt3" => (2061 : Nat)
/-- The tests `n ≤ 1` (after the first tile) and `t + 2 < n` (after a loop tile). -/
local notation "aNoLoop" => (278 : Nat)
local notation "aLoopT" => (286 : Nat)
/-- The results of the statistics polls ending the first tile and a loop tile. -/
local notation "aStats1P" => (5568 : Nat)
local notation "aStats2P" => (5666 : Nat)

private theorem aregs_eq : rTilePar = aTilePar ∧ rStatsPar = aStatsPar ∧ rTrip = aTrip ∧
    rTripsM1 = aTripsM1 ∧ rWarp = aWarp ∧ rRow0 = aRow0 ∧ rTid = aTid ∧
    rLdAddr true 0 = aLd0 ∧ rLdAddr true 1 = aLd1 ∧ rLdAddr true 2 = aLd2 ∧
    rLdAddr true 3 = aLd3 ∧ rStAddr true 1 = aSt1 ∧ rStAddr true 3 = aSt3 ∧
    rNoLoop = aNoLoop ∧ dstAt (Site.pc .lSt - 10) = aLoopT ∧
    waitP (Site.pc (.statsW 1)) = aStats1P ∧ waitP (Site.pc (.statsW 2)) = aStats2P := by
  decide +kernel

theorem xor1 (a : Nat) : a % 2 ^^^ 1 = (a + 1) % 2 := by
  rcases Nat.mod_two_eq_zero_or_one a with h | h <;> rw [h]
  · have : (0 : Nat) ^^^ 1 = 1 := rfl
    omega
  · have : (1 : Nat) ^^^ 1 = 0 := rfl
    omega

theorem xor1' (a : Nat) : a % 2 % 18446744073709551616 ^^^ 1 = (a + 1) % 2 := by
  rw [Nat.mod_eq_of_lt (a := a % 2) (by omega)]
  exact xor1 a

theorem sw1_a : ASeg L g 2575 [2575] [(aStats1P, .pred true)] 2577 [(aStats1P, .pred true)] := by
  ar_seg_run [] []

theorem xor1'' (a : Nat) : a % 2 % 4294967296 ^^^ 1 = (a + 1) % 2 := by
  rw [Nat.mod_eq_of_lt (a := a % 2) (by omega)]
  exact xor1 a

theorem sw1_b (hT : ¬ trips L ≤ 1) (x : Nat) :
    ASeg L g 2706 [2706, 2707, 2708]
      [(aTilePar, b32 (x % 2)), (aNoLoop, .pred (decide (trips L ≤ 1)))]
      2709 [(aTilePar, b32 ((x + 1) % 2)), (aTrip, b32 0)] := by
  have hd : decide (trips L ≤ 1) = false := by simp [hT]
  simp only [hd]
  ar_seg_run [] [xor1, xor1', xor1'']

/-- One local instruction writing one register, as a piece. -/
theorem aseg_one {pc d : Nat} {op : Op} {F : List (Nat × Value)} {v : Value}
    (hc : alook pc = some ⟨none, op⟩) (hloc : op.isLocal = true)
    (hx : ∀ regs cf, Holds regs F → execLocalA asms L g ⟨pc, regs, cf, 0, [], none⟩ op =
      .ok (PTX.next (setReg ⟨pc, regs, cf, 0, [], none⟩ d v)))
    (hw : apathW [pc] = [d]) (hd : d ∉ F.map Prod.fst) :
    ASeg L g pc [pc] F (pc + 1) ((d, v) :: F) := by
  intro regs cf hF
  refine ⟨PTX.next (setReg ⟨pc, regs, cf, 0, [], none⟩ d v), ?_, rfl, rfl, rfl, rfl,
    ⟨?_, holds_frame hF fun r hr => ?_⟩, fun r hr _ => ?_⟩
  · simp only [apath, List.map, hc, Option.getD_some]
    exact execPath_step rfl (execInstr_unguarded rfl hloc (hx regs cf hF)) rfl
  · simp [PTX.next, setReg]
  · have : r ≠ d := fun h => hd (h ▸ hr)
    simp [PTX.next, setReg, this]
  · rw [hw] at hr
    have : r ≠ d := fun h => hr (by simp [h])
    simp [PTX.next, setReg, this]

/-- The load of the scale parameter, as a piece. -/
theorem aseg_scale (hpre : Pre P L mem0) {pc dd : Nat} {F : List (Nat × Value)} {a : MemAccess}
    (hc : alook pc = some ⟨none, .mem a⟩) (hloc : (Op.mem a).isLocal = true)
    (hb : a.addr.base = .param (param "8") false) (hr : a.regs = [dd]) (hwd : a.elem.width = 32)
    (he : a.ext = .same) (hrule : (Op.mem a).rule = some .threadMove)
    (hs : pc ∉ Correction.segPcs) (hw : apathW [pc] = [dd]) (hd : dd ∉ F.map Prod.fst) :
    ASeg L g pc [pc] F (pc + 1) ((dd, scaleV L) :: F) := by
  obtain ⟨bits, -, hp, -⟩ := hpre.paramScale
  refine aseg_one hc hloc (fun regs cf _ => ?_) hw hd
  rw [Correction.local_core hs rfl rfl]
  simp [execLocal, hrule, execMove, hb, hr, hwd, he, hp, scaleV, MemExt.extendBits, pure,
    Except.pure]

theorem sw_scale (hpre : Pre P L mem0) {F : List (Nat × Value)} (hd : 3902 ∉ F.map Prod.fst) :
    ASeg L g 2709 [2709] F 2710 ((3902, scaleV L) :: F) :=
  aseg_scale hpre (a := scaleLd 3902) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by decide)
    (by decide +kernel) hd

theorem sw1_t (hT : trips L ≤ 1) (x : Nat) :
    ASeg L g 2706 [2706, 2707] [(aTilePar, b32 (x % 2)), (aNoLoop, .pred (decide (trips L ≤ 1)))]
      3729 [(aTilePar, b32 ((x + 1) % 2))] := by
  have hd : decide (trips L ≤ 1) = true := by simp [hT]
  simp only [hd]
  ar_seg_run [] [xor1, xor1', xor1'']

/-- The loop trip's registers from the stage's row: the score barrier, the row base, the thread
index and the Tensor Memory addresses. -/
theorem loop_tail1 (hpre : Pre P L mem0) (hw : warpOf L g < 8) (h3 : 3 < warpOf L g) :
    ASeg L g 2710 (List.range' 2710 15) [(aWarp, b32 (warpOf L g)), (337, Prologue.sb L 0)] 2725
      [(1980, Prologue.sb L (128 + 8 * stOf L g)), (aRow0, b32 (128 * stOf L g)),
        (aTid, b32 (tidOf L g)), (aLd0, b32 (tmem L g 0)), (aLd3, b32 (tmem L g 96)),
        (aLd1, b32 (tmem L g 32)), (aLd2, b32 (tmem L g 64)), (aSt3, b32 (tmem L g 112)),
        (aSt1, b32 (tmem L g 80)), (aWarp, b32 (warpOf L g)), (337, Prologue.sb L 0)] := by
  have hbase := hpre.sharedRange
  unfold sharedBytes at hbase
  have hb := hpre.block
  have hs := setp_gt3 (w := warpOf L g) (by omega)
  have hwo : warpOf L g = g % 512 / 32 := by simp [warpOf, hb]
  ar_seg_run [Launch.oneDim_tidOf hpre.oneDimLaunch.1, hpre.oneDimLaunch.1.1, Dim3.get, hs, h3,
    decide_true, decide_false] [stOf, kOf, tmem, tidOf, h3, hb, ← hwo]

theorem loop_tail0 (hpre : Pre P L mem0) (hw : warpOf L g < 8) (h3 : ¬ 3 < warpOf L g) :
    ASeg L g 2710 (List.range' 2710 15) [(aWarp, b32 (warpOf L g)), (337, Prologue.sb L 0)] 2725
      [(1980, Prologue.sb L (128 + 8 * stOf L g)), (aRow0, b32 (128 * stOf L g)),
        (aTid, b32 (tidOf L g)), (aLd0, b32 (tmem L g 0)), (aLd3, b32 (tmem L g 96)),
        (aLd1, b32 (tmem L g 32)), (aLd2, b32 (tmem L g 64)), (aSt3, b32 (tmem L g 112)),
        (aSt1, b32 (tmem L g 80)), (aWarp, b32 (warpOf L g)), (337, Prologue.sb L 0)] := by
  have hbase := hpre.sharedRange
  unfold sharedBytes at hbase
  have hb := hpre.block
  have hs := setp_gt3 (w := warpOf L g) (by omega)
  have hwo : warpOf L g = g % 512 / 32 := by simp [warpOf, hb]
  ar_seg_run [Launch.oneDim_tidOf hpre.oneDimLaunch.1, hpre.oneDimLaunch.1.1, Dim3.get, hs, h3,
    decide_true, decide_false] [stOf, kOf, tmem, tidOf, h3, hb, ← hwo]

/-- The address of the thread's statistics word. -/
theorem lst1 (hpre : Pre P L mem0) (hw : warpOf L g < 8) (h3 : 3 < warpOf L g) :
    ASeg L g 3729 (List.range' 3729 7) [(aWarp, b32 (warpOf L g)), (337, Prologue.sb L 0)] 3736
      [(2699, Prologue.sb L (4 * tidOf L g)), (aWarp, b32 (warpOf L g)),
        (337, Prologue.sb L 0)] := by
  have hbase := hpre.sharedRange
  unfold sharedBytes at hbase
  have hb := hpre.block
  have hs := setp_gt3 (w := warpOf L g) (by omega)
  have hwo : warpOf L g = g % 512 / 32 := by simp [warpOf, hb]
  ar_seg_run [Launch.oneDim_tidOf hpre.oneDimLaunch.1, hpre.oneDimLaunch.1.1, Dim3.get, hs, h3,
    decide_true, decide_false] [stOf, kOf, tmem, tidOf, h3, hb, ← hwo]

theorem lst0 (hpre : Pre P L mem0) (hw : warpOf L g < 8) (h3 : ¬ 3 < warpOf L g) :
    ASeg L g 3729 (List.range' 3729 7) [(aWarp, b32 (warpOf L g)), (337, Prologue.sb L 0)] 3736
      [(2699, Prologue.sb L (4 * tidOf L g)), (aWarp, b32 (warpOf L g)),
        (337, Prologue.sb L 0)] := by
  have hbase := hpre.sharedRange
  unfold sharedBytes at hbase
  have hb := hpre.block
  have hs := setp_gt3 (w := warpOf L g) (by omega)
  have hwo : warpOf L g = g % 512 / 32 := by simp [warpOf, hb]
  ar_seg_run [Launch.oneDim_tidOf hpre.oneDimLaunch.1, hpre.oneDimLaunch.1.1, Dim3.get, hs, h3,
    decide_true, decide_false] [stOf, kOf, tmem, tidOf, h3, hb, ← hwo]

/-- A failed statistics poll returns to the poll. -/
theorem sw1_f :
    ASeg L g 2575 [2575, 2576] [(aStats1P, .pred false)] 2574 [(aStats1P, .pred false)] := by
  ar_seg_run [] []

theorem sw2_f :
    ASeg L g 3588 [3588, 3589] [(aStats2P, .pred false)] 3587 [(aStats2P, .pred false)] := by
  ar_seg_run [] []

theorem sw2_a : ASeg L g 3588 [3588] [(aStats2P, .pred true)] 3590 [(aStats2P, .pred true)] := by
  ar_seg_run [] []

/-- After a loop tile's row sum: the parities, the trip and the loop test. -/
theorem sw2_b (x y t n : Nat) (ht : t + 1 < n) (hn : n < 2 ^ 31) :
    ASeg L g 3723 (List.range' 3723 4)
      [(aStatsPar, b32 (x % 2)), (aTrip, b32 t), (aTilePar, b32 (y % 2)), (aTripsM1, b32 (n - 1))]
      3727 [(aStatsPar, b32 ((x + 1) % 2)), (aTrip, b32 (t + 1)),
        (aTilePar, b32 ((y + 1) % 2)), (aLoopT, .pred (decide (t + 2 < n)))] := by
  ar_seg_run [] [xor1, xor1', xor1'']

theorem sw2_c (hT : t + 2 < n) :
    ASeg L g 3728 [3728] [(aLoopT, .pred (decide (t + 2 < n)))] 2709 [] := by
  have hd : decide (t + 2 < n) = true := by simp [hT]
  simp only [hd]
  ar_seg_run [] []

theorem sw2_d (hT : ¬ t + 2 < n) :
    ASeg L g 3728 [3728] [(aLoopT, .pred (decide (t + 2 < n)))] 3729 [] := by
  have hd : decide (t + 2 < n) = false := by simp [hT]
  simp only [hd]
  ar_seg_run [] []

theorem ASeg.widen {pc stop : Nat} {p : List Nat} {F G : List (Nat × Value)}
    (h : ASeg L g pc p F stop G) (H : List (Nat × Value))
    (hH : ((H.map Prod.fst).all fun r => !(apathW p).contains r && !(F.map Prod.fst).contains r)
      = true) :
    ASeg L g pc p (F ++ H) stop (G ++ H) := by
  have hH' : ∀ r ∈ H.map Prod.fst, r ∉ apathW p ∧ r ∉ F.map Prod.fst := by
    intro r hr
    have := List.all_eq_true.mp hH r hr
    simp only [Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true, List.contains_eq_mem,
      decide_eq_false_iff_not] at this
    exact this
  intro regs cf hFH
  have hF : Holds regs F := holds_sub hFH fun x hx => List.mem_append_left _ hx
  have hH2 : Holds regs H := holds_sub hFH fun x hx => List.mem_append_right _ hx
  obtain ⟨t', e, h1, h2, h3, h4, hG1, fr⟩ := h regs cf hF
  refine ⟨t', e, h1, h2, h3, h4, ?_, fun r hr hrF => fr r hr fun hm => hrF ?_⟩
  · exact holds_append.mpr ⟨hG1, holds_frame hH2 fun r hr => fr r (hH' r hr).1 (hH' r hr).2⟩
  · simp only [List.map_append, List.mem_append]; exact .inl hm

/-- The statistics word's address with the stage's selection. -/
theorem lst (hpre : Pre P L mem0) (hw : warpOf L g < 8) :
    ASeg L g 3729 (List.range' 3729 7) [(aWarp, b32 (warpOf L g)), (337, Prologue.sb L 0)] 3736
      [(2699, Prologue.sb L (4 * tidOf L g)), (aWarp, b32 (warpOf L g)),
        (337, Prologue.sb L 0)] :=
  if h3 : 3 < warpOf L g then lst1 hpre hw h3 else lst0 hpre hw h3

theorem loop_tail (hpre : Pre P L mem0) (hw : warpOf L g < 8) :
    ASeg L g 2710 (List.range' 2710 15) [(aWarp, b32 (warpOf L g)), (337, Prologue.sb L 0)] 2725
      [(1980, Prologue.sb L (128 + 8 * stOf L g)), (aRow0, b32 (128 * stOf L g)),
        (aTid, b32 (tidOf L g)), (aLd0, b32 (tmem L g 0)), (aLd3, b32 (tmem L g 96)),
        (aLd1, b32 (tmem L g 32)), (aLd2, b32 (tmem L g 64)), (aSt3, b32 (tmem L g 112)),
        (aSt1, b32 (tmem L g 80)), (aWarp, b32 (warpOf L g)), (337, Prologue.sb L 0)] :=
  if h3 : 3 < warpOf L g then loop_tail1 hpre hw h3 else loop_tail0 hpre hw h3

/-- After the first tile's row sum, to the store of the row sum (`n ≤ 1`). -/
theorem sw1_lst (hpre : Pre P L mem0) (hw : warpOf L g < 8) (hT : trips L ≤ 1) (x : Nat) :
    ASeg L g 2706 ([2706, 2707] ++ List.range' 3729 7)
      ([(aTilePar, b32 (x % 2)), (aNoLoop, .pred (decide (trips L ≤ 1)))] ++
        [(aWarp, b32 (warpOf L g)), (337, Prologue.sb L 0)]) 3736
      ([(2699, Prologue.sb L (4 * tidOf L g)), (aWarp, b32 (warpOf L g)),
        (337, Prologue.sb L 0)] ++ [(aTilePar, b32 ((x + 1) % 2))]) :=
  ((sw1_t hT x).widen _ (by kernel_rfl)).comp
    (((lst hpre hw).widen [(aTilePar, b32 ((x + 1) % 2))] (by kernel_rfl)).mono
      (fun y hy => by simp only [List.mem_append, List.mem_cons] at hy ⊢; tauto) fun _ h => h)
    (akeysOk_spec (by kernel_rfl))

/-- After the first tile's row sum, to the first loop trip's score poll (`1 < n`). -/
theorem sw1_loop (hpre : Pre P L mem0) (hw : warpOf L g < 8) (hT : ¬ trips L ≤ 1) (x : Nat) :
    ASeg L g 2706 ([2706, 2707, 2708] ++ [2709] ++ List.range' 2710 15)
      ([(aTilePar, b32 (x % 2)), (aNoLoop, .pred (decide (trips L ≤ 1)))] ++
        [(aWarp, b32 (warpOf L g)), (337, Prologue.sb L 0)]) 2725
      ([(1980, Prologue.sb L (128 + 8 * stOf L g)), (aRow0, b32 (128 * stOf L g)),
        (aTid, b32 (tidOf L g)), (aLd0, b32 (tmem L g 0)), (aLd3, b32 (tmem L g 96)),
        (aLd1, b32 (tmem L g 32)), (aLd2, b32 (tmem L g 64)), (aSt3, b32 (tmem L g 112)),
        (aSt1, b32 (tmem L g 80)), (aWarp, b32 (warpOf L g)), (337, Prologue.sb L 0)] ++
        [(aTilePar, b32 ((x + 1) % 2)), (aTrip, b32 0), (3902, scaleV L)]) :=
  (((sw1_b hT x).widen _ (by kernel_rfl)).comp (sw_scale hpre (by simp))
    (akeysOk_spec (by kernel_rfl))).comp
    (((loop_tail hpre hw).widen [(aTilePar, b32 ((x + 1) % 2)), (aTrip, b32 0), (3902, scaleV L)]
      (by kernel_rfl)).mono
      (fun y hy => by simp only [List.mem_append, List.mem_cons] at hy ⊢; tauto) fun _ h => h)
    (akeysOk_spec (by kernel_rfl))

/-- After a loop tile's row sum and the move of the new maximum, to the next trip's score poll
(`t + 2 < n`). -/
theorem sw2_loop (hpre : Pre P L mem0) (hw : warpOf L g < 8) {t n : Nat} (hT : t + 2 < n)
    (x y : Nat) :
    ASeg L g 3728 ([3728] ++ [2709] ++ List.range' 2710 15)
      ([(aLoopT, .pred (decide (t + 2 < n)))] ++ [(aWarp, b32 (warpOf L g)), (337, Prologue.sb L 0),
        (aStatsPar, b32 x), (aTrip, b32 (t + 1)), (aTilePar, b32 y)]) 2725
      ([(1980, Prologue.sb L (128 + 8 * stOf L g)), (aRow0, b32 (128 * stOf L g)),
        (aTid, b32 (tidOf L g)), (aLd0, b32 (tmem L g 0)), (aLd3, b32 (tmem L g 96)),
        (aLd1, b32 (tmem L g 32)), (aLd2, b32 (tmem L g 64)), (aSt3, b32 (tmem L g 112)),
        (aSt1, b32 (tmem L g 80)), (aWarp, b32 (warpOf L g)), (337, Prologue.sb L 0)] ++
        [(aStatsPar, b32 x), (aTrip, b32 (t + 1)), (aTilePar, b32 y), (3902, scaleV L)]) :=
  (((sw2_c hT).widen _ (by kernel_rfl)).comp (sw_scale hpre (by simp))
    (akeysOk_spec (by kernel_rfl))).comp
    (((loop_tail hpre hw).widen [(aStatsPar, b32 x), (aTrip, b32 (t + 1)), (aTilePar, b32 y),
      (3902, scaleV L)] (by kernel_rfl)).mono
      (fun z hz => by simp only [List.mem_append, List.mem_cons] at hz ⊢; tauto) fun _ h => h)
    (akeysOk_spec (by kernel_rfl))

/-- After a loop tile's row sum and the move of the new maximum, to the store of the row sum
(the last trip). -/
theorem sw2_lst (hpre : Pre P L mem0) (hw : warpOf L g < 8) {t n : Nat} (hT : ¬ t + 2 < n)
    (x y : Nat) :
    ASeg L g 3728 ([3728] ++ List.range' 3729 7)
      ([(aLoopT, .pred (decide (t + 2 < n)))] ++ [(aWarp, b32 (warpOf L g)), (337, Prologue.sb L 0),
        (aStatsPar, b32 x), (aTrip, b32 (t + 1)), (aTilePar, b32 y)]) 3736
      ([(2699, Prologue.sb L (4 * tidOf L g)), (aWarp, b32 (warpOf L g)),
        (337, Prologue.sb L 0)] ++ [(aStatsPar, b32 x), (aTrip, b32 (t + 1)), (aTilePar, b32 y)]) :=
  ((sw2_d hT).widen _ (by kernel_rfl)).comp
    (((lst hpre hw).widen [(aStatsPar, b32 x), (aTrip, b32 (t + 1)), (aTilePar, b32 y)]
      (by kernel_rfl)).mono
      (fun z hz => by simp only [List.mem_append, List.mem_cons] at hz ⊢; tauto) fun _ h => h)
    (akeysOk_spec (by kernel_rfl))

/-! ## 11. The row sums' runs -/

theorem sum0_code : (List.range sum0Items.length).map (fun k => alook (2577 + k)) =
    sum0Items.map (fun it => some ⟨none, it.op⟩) := by
  kernel_rfl

theorem sum1_code : (List.range sum1Items.length).map (fun k => alook (3590 + k)) =
    sum1Items.map (fun it => some ⟨none, it.op⟩) := by
  kernel_rfl

theorem movM_code : (List.range movM.length).map (fun k => alook (3727 + k)) =
    movM.map (fun it => some ⟨none, it.op⟩) := by
  kernel_rfl

theorem sum_checks : runCheck 2577 (probRegs false) sum0Items = true ∧
    runCheck 3590 ([3933, 513] ++ probRegs true) sum1Items = true ∧
    runCheck 3727 [512] movM = true ∧ sum0Items.length = 129 ∧ sum1Items.length = 133 ∧
    (5568 :: 5666 :: oWrites sum0Items ++ oWrites sum1Items ++ oWrites movM).all
      (fun r => !(probRegs false).contains r && !(probRegs true).contains r) = true ∧
    (probRegs false).Nodup ∧ (probRegs true).Nodup := by
  decide +kernel

theorem sum0_vals (d : D) :
    (probRegs false).map (valueOf L g d) = (List.range 128).map (p0V L d) ∧
    oFinal (valueOf L g d) sum0Items 3933 = lsum0V L d :=
  ⟨by kernel_rfl, by kernel_rfl⟩

theorem sum1_vals (d : D) :
    (probRegs true).map (valueOf L g d) = (List.range 128).map (p1V L d) ∧
    oFinal (valueOf L g d) sum1Items 3933 = lsum1V L d ∧ valueOf L g d 3933 = d.l ∧
    valueOf L g d 513 = alphaV L d ∧ valueOf L g d 512 = mNV L d :=
  ⟨by kernel_rfl, by kernel_rfl, rfl, rfl, rfl⟩

/-- The paths of the integer pieces are in the shards. -/
theorem paths_ok : ([2575].all fun pc => (alook pc).isSome) = true ∧
    ([2575, 2576].all fun pc => (alook pc).isSome) = true ∧
    ([3588].all fun pc => (alook pc).isSome) = true ∧
    ([3588, 3589].all fun pc => (alook pc).isSome) = true ∧
    (([2706, 2707] ++ List.range' 3729 7).all fun pc => (alook pc).isSome) = true ∧
    (([2706, 2707, 2708] ++ [2709] ++ List.range' 2710 15).all fun pc => (alook pc).isSome) =
      true ∧
    ((List.range' 3723 4).all fun pc => (alook pc).isSome) = true ∧
    (([3728] ++ [2709] ++ List.range' 2710 15).all fun pc => (alook pc).isSome) = true ∧
    (([3728] ++ List.range' 3729 7).all fun pc => (alook pc).isSome) = true ∧
    apathW [2575] = [] ∧ apathW [2575, 2576] = [] ∧ apathW [3588] = [] ∧
    apathW [3588, 3589] = [] := by
  decide +kernel

/-- The registers the integer pieces write. -/
theorem apathW_vals :
    apathW ([2706, 2707] ++ List.range' 3729 7) =
      [3935, 287, 2694, 2695, 2696, 2697, 2698, 2699] ∧
    apathW ([2706, 2707, 2708] ++ [2709] ++ List.range' 2710 15) = [3935, 3931, 3902, 280, 2053,
      2054, 2055, 2056, 2057, 2058, 2059, 2060, 2061, 2062, 332, 2063, 2064, 1980] ∧
    apathW (List.range' 3723 4) = [3934, 3931, 3935, 286] ∧
    apathW ([3728] ++ [2709] ++ List.range' 2710 15) = [3902, 280, 2053, 2054, 2055, 2056, 2057,
      2058, 2059, 2060, 2061, 2062, 332, 2063, 2064, 1980] ∧
    apathW ([3728] ++ List.range' 3729 7) = [287, 2694, 2695, 2696, 2697, 2698, 2699] := by
  decide +kernel


/-- After a loop tile's row sum, keeping the trip count. -/
theorem sw2_b4 (x y t n : Nat) (ht : t + 1 < n) (hn : n < 2 ^ 31) :
    ASeg L g 3723 (List.range' 3723 4)
      [(aStatsPar, b32 (x % 2)), (aTrip, b32 t), (aTilePar, b32 (y % 2)), (aTripsM1, b32 (n - 1))]
      3727 [(aStatsPar, b32 ((x + 1) % 2)), (aTrip, b32 (t + 1)), (aTilePar, b32 ((y + 1) % 2)),
        (aLoopT, .pred (decide (t + 2 < n))), (aTripsM1, b32 (n - 1))] := by
  ar_seg_run [] [xor1, xor1', xor1'']

theorem trips_lt (hpre : Pre P L mem0) : trips L < 2 ^ 31 := by
  have := hpre.skRange
  have := skOf_eq hpre
  rw [trips_eq hpre]
  omega

theorem movM_vals (d : D) : oFinal (valueOf L g d) movM 3932 = mNV L d ∧
    valueOf L g d 512 = mNV L d := ⟨rfl, rfl⟩

theorem movM_checks : runCheck 3727 [512] movM = true ∧ oWrites movM = [3932] ∧
    ([3728] ++ [2709] ++ List.range' 2710 15).all (fun pc => (alook pc).isSome) = true := by
  decide +kernel

end Arith

end
end PTX.Kernels.FlashAttn4Fwd.Proof.Softmax
