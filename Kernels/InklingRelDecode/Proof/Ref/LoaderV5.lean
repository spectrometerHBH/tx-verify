-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.InklingRelDecode.Proof.Ref.SoftmaxV5Ev
public import Kernels.InklingRelDecode.Assumptions
public import Lemmas.V5.Machine
import Kernels.InklingRelDecode.Proof.Cert.Shard4
import Kernels.InklingRelDecode.Proof.Cert.Paths4
import Lemmas.V5.Cert.ShardLookup
import Lemmas.V5.SiteStep.Sync
import Lemmas.V5.SiteStep.Tma
import Lemmas.V5.SiteStep.Mem
import Lemmas.V5.Step.Combinators
import Tactics.PccClose
import Tactics.KernelRfl

public section

/-! # The loader as a pure-PCC V5 site machine (`Ref/LoaderV5.lean`)

`machine Q L g R0` is the loader of `Ref/Loader.lean` as a `.deferred` `SiteMachine` of the
kernel under `Assumptions.all`; `stepAt` proves its step obligation at every state. The site
proofs hold in either safety mode; only the loop test (pc 2347) on counter or limit words that
are no words and the page reads (pcs 2383, 2400) of values that are no words defer undefined
behaviour, so `stepFor` proves every step strict when those words are words. Local paths
are run against the code shard of pcs 2048 to 2559 under the empty assumption list: no assumption
of the kernel has a local or segment rule at the loader's pcs (`execPath_all`). -/

namespace PTX.Kernels.InklingRelDecode.Proof.Ref.Loader
open PTX PTX.V5 PTX.V5.Core PTX.V5.Cert

noncomputable section
-- The linter's traversal of the long symbolic-execution proofs exceeds the recursion limit.
set_option linter.constructorNameAsVariable false

/-! ## No assumption rules at the loader's local instructions -/

private def plainOp : Op → Bool
  | .float _ | .cvt _ => false
  | _ => true

private theorem segFree_all {L : Launch} {g : Nat} {t : TState}
    (hpc : Assumptions.emuSites.contains t.pc = false) :
    ∀ a ∈ Assumptions.all, a.segmentRule L g t = none := by
  intro a ha
  simp only [Assumptions.all, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first
    | rfl
    | (have hn : t.pc ∉ Assumptions.emuSites := by simpa using hpc
       simp [Assumptions.swExp2, hn])

private theorem localRule_all {L : Launch} {g : Nat} {t : TState} {op : Op}
    (hop : plainOp op = true) : ∀ a ∈ Assumptions.all, a.localRule L g t op = none := by
  have h1 : Assumption.FloatForm.ofOp op = none := by
    cases op <;> simp_all [plainOp, Assumption.FloatForm.ofOp]
  have h2 : Assumption.ApproxForm.ofOp op = none := by
    cases op <;> simp_all [plainOp, Assumption.ApproxForm.ofOp]
  intro a ha
  simp only [Assumptions.all, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp [Assumptions.idealArith, Assumption.idealReal, h1]
  · simp [Assumptions.approx, Assumption.approxExact, h2]
  · rfl
  · simp only [Assumptions.lg2Exact]; split_ifs
    · cases op <;> simp_all [plainOp]
    · rfl
  · simp only [Assumptions.divFullExact]; split_ifs
    · cases op <;> simp_all [plainOp]
    · rfl
  · simp only [Assumptions.negExact]; split_ifs
    · cases op <;> simp_all [plainOp]
    · rfl
  · simp only [Assumptions.bf16Exact]; cases op <;> simp_all [plainOp]
  all_goals rfl

private theorem execInstr_all {L : Launch} {g : Nat} {ins : Instr} {t : TState}
    (hpc : Assumptions.emuSites.contains t.pc = false) (hop : plainOp ins.op = true) :
    execInstr Assumptions.all L g ins t = execInstr [] L g ins t := by
  simp only [execInstr,
    Core.execLocalA_of_noSeg_noRule (segFree_all hpc) (localRule_all hop), Core.execLocalA_nil]

private def PlainPath (p : List (Nat × Instr)) : Bool :=
  p.all fun e => !(Assumptions.emuSites.contains e.1) && plainOp e.2.op

private theorem execPath_all {L : Launch} {g : Nat} :
    ∀ {p : List (Nat × Instr)} {t : TState}, PlainPath p = true →
      execPath Assumptions.all L g p t = execPath [] L g p t
  | [], _, _ => rfl
  | (pc, ins) :: rest, t, h => by
    simp only [PlainPath, List.all_cons, Bool.and_eq_true, Bool.not_eq_eq_eq_not,
      Bool.not_true] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    simp only [execPath]
    split_ifs with hpc
    · rw [execInstr_all (by rw [hpc]; exact h1) h2]
      congr 1
      funext t'
      exact execPath_all h3
    · rfl

/-! ## The code shard, register anchors and the write set -/

private theorem rCounter_eq : rCounter = 1905 := by kernel_rfl
private theorem rLimit_eq : rLimit = 467 := by kernel_rfl
private theorem rTid_eq : rTid = 462 := by kernel_rfl
private theorem rStrideBt_eq : rStrideBt = 528 := by kernel_rfl
private theorem rBt_eq : rBt = 2020 := by kernel_rfl
private theorem rHeadRows_eq : rHeadRows = 530 := by kernel_rfl
private theorem rHeadCols_eq : rHeadCols = 531 := by kernel_rfl
private theorem rSplits_eq : rSplits = 532 := by kernel_rfl
private theorem rPageRows_eq : rPageRows = 529 := by kernel_rfl
private theorem rSplits7_eq : rSplits7 = 466 := by kernel_rfl
private theorem rMap_eq : rMap = 1949 := by kernel_rfl
private theorem rLane0_eq : rLane0 = 20 := by kernel_rfl
private theorem rBtReq_eq : rBtReq = 1950 := by kernel_rfl
private theorem rRow_eq : rRow = 470 := by kernel_rfl
private theorem rCol_eq : rCol = 583 := by kernel_rfl
private theorem rCol64_eq : rCol64 = 586 := by kernel_rfl
private theorem rCol128_eq : rCol128 = 588 := by kernel_rfl
private theorem rCol192_eq : rCol192 = 590 := by kernel_rfl
private theorem rSh3_eq : rSh3 = 1904 := by kernel_rfl
private theorem rSh15_eq : rSh15 = 1903 := by kernel_rfl
private theorem rSlab_eq : rSlab = 1902 := by kernel_rfl
private theorem rQ_eq : rQ = 599 := by kernel_rfl
private theorem rBase_eq : rBase = 602 := by kernel_rfl
private theorem rBar_eq : rBar = 603 := by kernel_rfl
private theorem rEmpty_eq : rEmpty = 578 := by kernel_rfl
private theorem rPar_eq : rPar = 579 := by kernel_rfl
private theorem rFull_eq : rFull = 580 := by kernel_rfl
private theorem rAddr0_eq : rAddr0 = 2053 := by kernel_rfl
private theorem rAddr1_eq : rAddr1 = 2054 := by kernel_rfl
private theorem rRow0_eq : rRow0 = 584 := by kernel_rfl
private theorem rRow1_eq : rRow1 = 593 := by kernel_rfl
private theorem rTile_eq : rTile = 582 := by kernel_rfl

private theorem rDst_eq (p : Fin 4) (s : Bool) :
    rDst p s =
      [582, 585, 587, 589, 592, 594, 595, 596].getD (2 * p.val + (if s then 1 else 0)) 0 := by
  revert p s; decide +kernel

private theorem rElect_eq (p : Fin 4) : rElect p = [21, 22, 23, 24].getD p.val 0 := by
  revert p; decide +kernel

private theorem rDst_0f : rDst 0 false = 582 := by rw [rDst_eq]; rfl
private theorem rDst_0t : rDst 0 true = 585 := by rw [rDst_eq]; rfl
private theorem rDst_1f : rDst 1 false = 587 := by rw [rDst_eq]; rfl
private theorem rDst_1t : rDst 1 true = 589 := by rw [rDst_eq]; rfl
private theorem rDst_2f : rDst 2 false = 592 := by rw [rDst_eq]; rfl
private theorem rDst_2t : rDst 2 true = 594 := by rw [rDst_eq]; rfl
private theorem rDst_3f : rDst 3 false = 595 := by rw [rDst_eq]; rfl
private theorem rDst_3t : rDst 3 true = 596 := by rw [rDst_eq]; rfl
private theorem rElect_0 : rElect 0 = 21 := by rw [rElect_eq]; rfl
private theorem rElect_1 : rElect 1 = 22 := by rw [rElect_eq]; rfl
private theorem rElect_2 : rElect 2 = 23 := by rw [rElect_eq]; rfl
private theorem rElect_3 : rElect 3 = 24 := by rw [rElect_eq]; rfl
private theorem rElect_mk {k : Nat} (h : k < 4) : rElect ⟨k, h⟩ = [21, 22, 23, 24].getD k 0 :=
  rElect_eq _

private theorem loaderWrites_eq : loaderWrites =
    [1905, 467, 19, 468, 574, 575, 576, 1950, 469, 470, 583, 586, 588, 590, 1904, 1903, 577,
     1902, 20, 597, 598, 599, 600, 601, 602, 603, 578, 579, 2609, 580, 604, 2053, 581, 581, 584,
     605, 582, 587, 606, 21, 585, 607, 22, 589, 2054, 591, 591, 593, 592, 608, 23, 594, 595, 609,
     24, 596, 1905, 1904, 1903, 1902, 25] := by kernel_rfl

/-! ## Frames -/

private theorem frame_over {R0 : Nat → Option Value} {regs : Nat → Option Value}
    {m : List (Nat × Value)} (hF : ∀ r, r ∉ loaderWrites → regs r = R0 r)
    (hm : (m.map Prod.fst).all (fun k => decide (k ∈ loaderWrites)) = true) :
    ∀ r, r ∉ loaderWrites → toRegsOver m regs r = R0 r := by
  intro r hr
  rw [toRegsOver_of_fresh, hF r hr]
  rw [freshFrom_iff]
  intro hmem
  have := List.all_eq_true.mp hm r hmem
  simp only [decide_eq_true_eq] at this
  exact hr this

private theorem frame_setReg {R0 : Nat → Option Value} {t : TState} {r : Nat} {v : Value}
    (hF : Frame R0 t) (hr : r ∈ loaderWrites) : Frame R0 (setReg t r v) := by
  intro k hk
  have hne : k ≠ r := fun h => hk (h ▸ hr)
  simp only [setReg, Function.update, hne, ↓reduceDIte]
  exact hF k hk

private theorem sreg_ctaid (L : Launch) (g : Nat) (d : Dim) :
    sregValue L g ⟨.ctaid, some d⟩ = some ((L.ctaidOf (g / L.block)).get d) := rfl

/-! ## Reads of loaded words -/

private theorem readBits_word {L : Launch} {g : Nat} {t : TState} {r w : Nat} {v : Value}
    {x : BitVec 64} (hx : wordOf v = some x) (hr : t.regs r = some v) :
    readBits L g t w (.reg r) = .ok (truncBits w x) := by
  cases v with
  | bits w' y =>
    simp only [wordOf, Option.some.injEq] at hx
    subst hx
    simp [readBits, readReg, hr, bind, Except.bind, pure, Except.pure]
  | ptr => simp [wordOf] at hx
  | policy => simp [wordOf, Value.bitPattern] at hx
  | _ =>
    simp only [wordOf] at hx
    obtain ⟨n, hn, rfl⟩ := Option.map_eq_some_iff.mp hx
    simp only [readBits, readReg, hr, bind, Except.bind, pure, Except.pure]
    rw [hn]

private theorem readBits_wd {L : Launch} {g : Nat} {t : TState} {r w : Nat} {v : Value}
    (hx : (wordOf v).isSome) (hr : t.regs r = some v) :
    readBits L g t w (.reg r) = .ok (truncBits w (wordD v)) := by
  obtain ⟨x, hx'⟩ := Option.isSome_iff_exists.mp hx
  rw [readBits_word hx' hr, wordD, hx', Option.getD_some]

/-- A read of the freshly loaded head entry of an overlay. -/
private theorem readBits_head {L : Launch} {g : Nat} {pc r w : Nat} {v : Value}
    {m : List (Nat × Value)} {b : Nat → Option Value} {cf : Option Bool} {s : Nat}
    {a : List Value} {f : Option Fault} (hx : (wordOf v).isSome) :
    readBits L g ⟨pc, toRegsOver ((r, v) :: m) b, cf, s, a, f⟩ w (.reg r) =
      .ok (truncBits w (wordD v)) :=
  readBits_wd hx (by simp)

private theorem wordOf_bits (w : Nat) (x : BitVec 64) : wordOf (.bits w x) = some x := rfl

private theorem bits_fold (v : Value) : truncBits 32 (wordD v) = bits v := rfl

private theorem truncBits_bits (v : Value) : truncBits 32 (bits v) = bits v :=
  truncBits_idem 32 (wordD v)

private theorem bits_b32 (x : BitVec 64) : bits (.bits 32 x) = truncBits 32 x := rfl

private def readErr : Value → Fault
  | .ptr .. | .policy => .noRule
  | _ => .typeMismatch

private theorem readBits_err {L : Launch} {g : Nat} {t : TState} {r w : Nat} {v : Value}
    (hx : wordOf v = none) (hr : t.regs r = some v) :
    readBits L g t w (.reg r) = .error (readErr v) := by
  cases v with
  | bits => simp [wordOf] at hx
  | ptr => simp only [readBits, readReg, hr, bind, Except.bind]; rfl
  | policy => simp only [readBits, readReg, hr, bind, Except.bind]; rfl
  | _ =>
    simp only [wordOf, Option.map_eq_none_iff] at hx
    simp only [readBits, readReg, hr, bind, Except.bind, pure, Except.pure, hx]
    rfl

/-- `add.s32 d, r, k` on a register whose value has a bit pattern. -/
private theorem execInt_add_word {L : Launch} {g : Nat} {t : TState} {d r : Nat} {k : Int}
    {v : Value} (hw : (wordOf v).isSome) (hr : t.regs r = some v) :
    execInt L g t { op := .add, ty := .int .s 32, sat := false, dsts := [some d],
                    srcs := [.reg r, .imm k] } =
      .ok (PTX.next (setReg t d (.bits 32 (truncBits 32 (bits v +
        truncBits 32 (BitVec.ofInt 64 k)))))) := by
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp hw
  have hrb := readBits_word (L := L) (g := g) (w := 32) hx hr
  have hbits : bits v = truncBits 32 x := by simp [bits, wordD, hx]
  rw [hbits]
  cases v with
  | ptr => simp [wordOf] at hx
  | _ =>
    simp only [execInt, readValue, readReg, hr, DType.width, bind, Except.bind,
      pure, Except.pure, hrb]
    rfl

/-! ## Template shapes -/

private theorem widen_all (pc : Nat) (m : Tmpl) : widenMbarScope Assumptions.all pc m = m := by
  have h : Assumptions.all.any (·.clusterScopeMbar pc) = false := rfl
  simp [widenMbarScope, h]

private theorem wait_fires {L : Launch} {g : Nat} {t u : TState} {pc p base : Nat} {off : Int}
    {par : Opnd} {acq : Bool} {sc : MbarScope} {e : Event}
    (hf : Fires pc (eventTmpl Assumptions.all L g t (.mbarWait p base off par acq sc)) e
      (some u)) :
    ∃ m q ok acq' sc', e = ⟨pc, .wait m q ok acq' sc'⟩ ∧
      u = PTX.next (setReg t p (.pred ok)) := by
  simp only [eventTmpl, widen_all, tmaTmpl] at hf
  rcases hm : mbarLoc L g t base off with f | m
  · simp only [hm, ofExec, bind, Except.bind] at hf; exact absurd hf.2 (by simp)
  rcases hq : readBits L g t 32 par with f | q
  · simp only [hm, hq, ofExec, bind, Except.bind] at hf; exact absurd hf.2 (by simp)
  simp only [hm, hq, ofExec, bind, Except.bind, pure, Except.pure] at hf
  obtain ⟨ok, rfl, hu⟩ := hf
  exact ⟨_, _, ok, _, _, rfl, Option.some.inj hu⟩

private theorem arrive_fires {L : Launch} {g : Nat} {t u : TState} {pc base : Nat} {off : Int}
    {tx count : Opnd} {rel : Bool} {sc : MbarScope} {e : Event}
    (hf : Fires pc (eventTmpl Assumptions.all L g t (.mbarArrive base off tx count false rel sc
      none)) e (some u)) :
    (∃ m bytes n rel' sc', e = ⟨pc, .arrive m bytes n rel' sc'⟩) ∧ u = PTX.next t := by
  simp only [eventTmpl, widen_all, tmaTmpl, Bool.false_eq_true, ↓reduceIte] at hf
  rcases hm : mbarLoc L g t base off with f | m
  · simp only [hm, ofExec, bind, Except.bind] at hf; exact absurd hf.2 (by simp)
  rcases hb : readBits L g t 32 tx with f | x
  · simp only [hm, hb, ofExec, bind, Except.bind] at hf; exact absurd hf.2 (by simp)
  rcases hn : readBits L g t 32 count with f | y
  · simp only [hm, hb, hn, ofExec, bind, Except.bind] at hf; exact absurd hf.2 (by simp)
  simp only [hm, hb, hn, ofExec, bind, Except.bind, pure, Except.pure, mbarStateDest_none] at hf
  obtain ⟨rfl, hu⟩ := hf
  exact ⟨⟨_, _, _, _, _, rfl⟩, Option.some.inj hu⟩

private theorem copy_fires {L : Launch} {g : Nat} {t u : TState} {pc : Nat} {op : Op} {e : Event}
    (hop : ∃ dst off map cs mb moff lm, op = .cpTensor false false dst off map cs mb moff none lm)
    (hf : Fires pc (eventTmpl Assumptions.all L g t op) e (some u)) :
    (∃ a s, e = ⟨pc, .tensorIssue a s⟩) ∧ u = PTX.next t := by
  obtain ⟨dst, off, map, cs, mb, moff, lm, rfl⟩ := hop
  have hf' : Fires pc (tensorTmpl L g t (.cpTensor false false dst off map cs mb moff none lm)) e
      (some u) := hf
  rcases tensorTmpl_cpTensor_unicast (L := L) (g := g) (t := t) (ca := false) (grp := false)
    (dst := dst) (mb := mb) (off := off) (moff := moff) (map := map) (cs := cs) (lm := lm) with
    ⟨f, hT⟩ | ⟨a, s, hT⟩
  · rw [hT] at hf'; exact absurd hf'.2 (by simp)
  · rw [hT] at hf'; exact ⟨⟨a, s, hf'.1⟩, Option.some.inj hf'.2⟩

private theorem load_fires {L : Launch} {g : Nat} {t u : TState} {pc base w : Nat}
    {a : MemAccess} {e : Event} (hr : a.rule = some .threadAccess)
    (hl : a.locSpace? = some .global) (hb : a.addr.base = .reg base w) (hk : a.kind = .load)
    (hs : a.sem = .weak) (hnc : a.nc = false)
    (hf : Fires pc (eventTmpl Assumptions.all L g t (.mem a)) e (some u)) :
    ∃ acc bs, e = ⟨pc, .rd acc bs⟩ ∧ u = afterLoad t a.regs bs := by
  simp only [eventTmpl, memTmpl_direct_weakLoad hr hl hb hk hs, loadTmpl, hnc,
    Bool.false_eq_true, ↓reduceIte] at hf
  split at hf
  · exact absurd hf.2 (by simp)
  · obtain ⟨bs, -, rfl, hu⟩ := hf
    exact ⟨_, bs, rfl, Option.some.inj hu⟩

private theorem full_mask (k : Nat) (hk : k < 32) :
    electMember (truncBits 32 (BitVec.ofInt 64 (-1))).toNat k := by
  revert k; decide +kernel

private theorem lane_lt {L : Launch} {g : Nat} : laneOf L g < 32 := Nat.mod_lt _ (by decide)

/-! ## Post-event helpers -/

/-- The words a page read returns are 32-bit words. -/
@[expose] def PageTyped (e : Event) : Prop :=
  ∀ x bs v, e.kind = .rd x bs → rebuild 3 bs = .ok v → ∃ p, v = .bits 32 p

section Posts
variable {Q : Params} {L : Launch} {g : Nat} {R0 : Nat → Option Value}
variable {mode : SafetyMode}

local notation "LM" => SiteMachine.toMode (machine Q L g R0) mode

private theorem post_lands {d d' : D} {e : Event} {u : TState} (p : List (Nat × Instr))
    (hn : next L g d e = some (some d')) (hplain : PlainPath p = true)
    (htab : checkCodeTable kernel p)
    (h : ∃ t', execPath [] L g p u = some t' ∧ AtD Q L g R0 d' t')
    (hi : inv L g d') : Step.Post (LM) d e u := by
  obtain ⟨t', hx, ha⟩ := h
  exact Step.Post.lands hn htab ⟨t', (execPath_all hplain).trans hx, ha, hi⟩

private theorem post_lands2 {d d' : D} {e : Event} {u : TState} (p1 p2 : List (Nat × Instr))
    (hn : next L g d e = some (some d')) (hplain1 : PlainPath p1 = true)
    (hplain2 : PlainPath p2 = true) (htab1 : checkCodeTable kernel p1)
    (htab2 : checkCodeTable kernel p2) {t1 : TState} (h1 : execPath [] L g p1 u = some t1)
    (h : ∃ t', execPath [] L g p2 t1 = some t' ∧ AtD Q L g R0 d' t')
    (hi : inv L g d') : Step.Post (LM) d e u := by
  obtain ⟨t', hx, ha⟩ := h
  refine Step.Post.lands hn (Step.checkCodeTable_append htab1 htab2) ⟨t', ?_, ha, hi⟩
  rw [execPath_append, execPath_all hplain1, h1, Option.bind_some, execPath_all hplain2, hx]

private theorem post_here {d d' : D} {e : Event} {u : TState}
    (hn : next L g d e = some (some d')) (ha : AtD Q L g R0 d' u) (hi : inv L g d') :
    Step.Post (LM) d e u :=
  Step.Post.here hn ha hi

/-- A successor whose next event is undefined behaviour: only in the deferred mode. -/
private theorem post_ub {d d' : D} {e : Event} {u : TState} (hm : mode = .deferred)
    (hn : next L g d e = some (some d'))
    (hout : ∃ f, out kernel Assumptions.all L g u = .ev (.ub f)) :
    Step.Post (LM) d e u := by
  subst hm
  exact Step.Post.good (path := []) hn Step.checkCodeTable_nil rfl (.inr hout)

/-- A strict step from the inline post-condition of the event. -/
private theorem stepFor_of_post {d : D} {e : Event} {ins : Instr}
    (hcode : kernel.code[Site.pc d.site]? = some ins)
    (hpost : ∀ {t u}, AtD Q L g R0 d t → inv L g d →
      Fires (Site.pc d.site) (eventTmpl Assumptions.all L g t ins.op) e (some u) →
      Step.Post (SiteMachine.toMode (machine Q L g R0) .inline) d e u) :
    (machine Q L g R0).StepFor d e := by
  intro t u ins' ha hi hc hf
  obtain rfl : ins' = ins := Option.some.inj (hc.symm.trans hcode)
  rcases hpost ha hi hf with hn | ⟨d', path, t', hn, ht, hx, hg⟩ | hd
  · exact .inl (.inl hn)
  · exact .inl (.inr ⟨d', t', hn, run_rtg (runPath_generic ht hx), hg⟩)
  · exact .inr hd

private theorem post_fault {d : D} {e : Event} {u : TState} {f : Fault}
    (hn : next L g d e = none) (hf : u.fault = some f) : Step.Post (LM) d e u :=
  Step.Post.fault hn hf

end Posts

/-! ## The dispatch inputs -/

private theorem inputs {Q : Params} {L : Launch} {g : Nat} {R0 : Nat → Option Value}
    {regs : Nat → Option Value} (hR : Entry Q L g R0)
    (hF : ∀ r, r ∉ loaderWrites → regs r = R0 r) :
    regs 462 = some (b32 (g % L.block)) ∧ regs 466 = some (b32 (Q.splits * 128 % 2 ^ 32)) ∧
    regs 528 = some (b32 (Q.strideBt % 2 ^ 32)) ∧ regs 529 = some (b32 (Q.pageRows % 2 ^ 32)) ∧
    regs 530 = some (b32 (Q.headRows % 2 ^ 32)) ∧ regs 531 = some (b32 (Q.headCols % 2 ^ 32)) ∧
    regs 532 = some (b32 (Q.splits % 2 ^ 32)) ∧ regs 2020 = some (b64 Q.btBase) ∧
    regs 1949 = some (.ptr 64 true (.param (param "1")) 0) := by
  have hw : ∀ r ∈ [462, 466, 528, 529, 530, 531, 532, 2020, 1949], r ∉ loaderWrites := by
    rw [loaderWrites_eq]; decide
  have e1 := hR.tid; have e2 := hR.splits7; have e3 := hR.strideBt; have e4 := hR.pageRows
  have e5 := hR.headRows; have e6 := hR.headCols; have e7 := hR.splits; have e8 := hR.bt
  have e9 := hR.map
  rw [rTid_eq] at e1; rw [rSplits7_eq] at e2; rw [rStrideBt_eq] at e3; rw [rPageRows_eq] at e4
  rw [rHeadRows_eq] at e5; rw [rHeadCols_eq] at e6; rw [rSplits_eq] at e7; rw [rBt_eq] at e8
  rw [rMap_eq] at e9
  exact ⟨(hF _ (hw _ (by simp))).trans e1, (hF _ (hw _ (by simp))).trans e2,
    (hF _ (hw _ (by simp))).trans e3, (hF _ (hw _ (by simp))).trans e4,
    (hF _ (hw _ (by simp))).trans e5, (hF _ (hw _ (by simp))).trans e6,
    (hF _ (hw _ (by simp))).trans e7, (hF _ (hw _ (by simp))).trans e8,
    (hF _ (hw _ (by simp))).trans e9⟩

/-! ## Tactics -/

local macro "loader_lits" loc:(Lean.Parser.Tactic.location)? : tactic =>
  `(tactic| simp only [rCounter_eq, rLimit_eq, rTid_eq, rStrideBt_eq, rBt_eq, rHeadRows_eq,
    rHeadCols_eq, rSplits_eq, rPageRows_eq, rSplits7_eq, rMap_eq, rLane0_eq, rBtReq_eq, rRow_eq,
    rCol_eq, rCol64_eq, rCol128_eq, rCol192_eq, rSh3_eq, rSh15_eq, rSlab_eq, rQ_eq, rBase_eq,
    rBar_eq, rEmpty_eq, rPar_eq, rFull_eq, rAddr0_eq, rAddr1_eq, rRow0_eq, rRow1_eq, rTile_eq,
    rDst_0f, rDst_0t, rDst_1f, rDst_1t, rDst_2f, rDst_2t, rDst_3f, rDst_3t, rElect_0, rElect_1,
    rElect_2, rElect_3, rElect_mk, Fin.isValue, FullReg, List.getD_cons_zero, List.getD_cons_succ,
    Fin.val_zero, Fin.val_one, Fin.val_two, Nat.mul_zero, Nat.mul_one, Nat.add_zero, Nat.zero_add,
    Nat.reduceMul,
    Nat.reduceAdd, Bool.false_eq_true, ↓reduceIte] $[$loc]?)

local macro "loader_run" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| (
    (try simp only [Cert.Paths4.path_entry_285, Cert.Paths4.path_entry_286,
      Cert.Paths4.path_entry_287, Cert.Paths4.path_entry_288, Cert.Paths4.path_entry_289,
      Cert.Paths4.path_entry_290, Cert.Paths4.path_entry_291, Cert.Paths4.path_entry_292,
      Cert.Paths4.path_entry_293, Cert.Paths4.path_entry_294, Cert.Paths4.path_entry_295,
      Cert.Paths4.path_entry_296, Cert.Paths4.path_entry_297, Cert.Paths4.path_entry_298,
      Cert.Paths4.path_entry_299, Cert.Paths4.path_entry_300, Cert.Paths4.path_entry_301,
      Cert.Shard4.instr_bulkCopy_12, Cert.Shard4.instr_bulkCopy_13, Cert.Shard4.instr_bulkCopy_14,
      Cert.Shard4.instr_bulkCopy_15, Cert.Shard4.instr_bulkCopy_16, Cert.Shard4.instr_bulkCopy_17,
      Cert.Shard4.instr_bulkCopy_18, Cert.Shard4.instr_bulkCopy_19,
      Cert.Shard4.instr_mbarArrive_4, List.cons_append, List.nil_append])
    pcc_unroll_run [sreg_ctaid, PTX.intResult, PTX.DType.intLanes?, bits_fold, $ts,*]))

/-- Look a register up in a symbolic register overlay (no closing `rfl`). -/
local macro "loader_read" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| simp only [PTX.V5.Tactics.reduceToRegs, PTX.V5.Tactics.reduceToRegsOver,
      PTX.V5.Tactics.reduceToRegsSym, PTX.V5.Tactics.reduceToRegsOverSym, Nat.reduceBEq,
      Bool.false_eq_true, beq_self_eq_true, ↓reduceIte, $ts,*])

private theorem colK_0 {Q : Params} {L : Launch} {g : Nat} : colK Q L g 0 = colW Q L g := rfl
private theorem colK_64 {Q : Params} {L : Launch} {g : Nat} :
    colK Q L g 64 = addW (colW Q L g) (imm 64) := rfl
private theorem colK_128 {Q : Params} {L : Launch} {g : Nat} :
    colK Q L g 128 = addW (colW Q L g) (imm 128) := rfl
private theorem colK_192 {Q : Params} {L : Launch} {g : Nat} :
    colK Q L g 192 = addW (colW Q L g) (imm 192) := rfl
private theorem dst_0f {L : Launch} {i : W} : dstW L i 0 false = tileW L i := rfl
private theorem dst_0t {L : Launch} {i : W} :
    dstW L i 0 true = addW (tileW L i) (imm 16384) := rfl
private theorem dst_1f {L : Launch} {i : W} :
    dstW L i 1 false = addW (tileW L i) (imm 98304) := rfl
private theorem dst_1t {L : Launch} {i : W} :
    dstW L i 1 true = addW (tileW L i) (imm 114688) := rfl
private theorem dst_2f {L : Launch} {i : W} :
    dstW L i 2 false = addW (tileW L i) (imm 8192) := rfl
private theorem dst_2t {L : Launch} {i : W} :
    dstW L i 2 true = addW (tileW L i) (imm 24576) := rfl
private theorem dst_3f {L : Launch} {i : W} :
    dstW L i 3 false = addW (tileW L i) (imm 106496) := rfl
private theorem dst_3t {L : Launch} {i : W} :
    dstW L i 3 true = addW (tileW L i) (imm 122880) := rfl
private theorem fold_imm (k : Int) : truncBits 32 (BitVec.ofInt 64 k) = imm k := rfl
private theorem imm_idem (k : Int) : truncBits 32 (imm k) = imm k := truncBits_idem 32 _
private theorem imm_1 : (imm 1).toNat = 1 := rfl
private theorem imm_3 : (imm 3).toNat = 3 := rfl
private theorem imm_6 : (imm 6).toNat = 6 := rfl
private theorem imm_7 : (imm 7).toNat = 7 := rfl
private theorem imm_15 : (imm 15).toNat = 15 := rfl
private theorem imm_31 : (imm 31).toNat = 31 := rfl

/-- `x >>> k` of a 32-bit word stays a 32-bit word. -/
private theorem trunc_shr (x : BitVec 64) (k : Nat) :
    truncBits 32 (truncBits 32 x >>> k) = truncBits 32 x >>> k := by
  apply BitVec.eq_of_toNat_eq
  have h : (truncBits 32 x).toNat < 2 ^ 32 := by
    simp only [truncBits, BitVec.toNat_ofNat]; omega
  have h2 : (truncBits 32 x >>> k).toNat < 2 ^ 32 := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) h
  simp only [truncBits, BitVec.toNat_ofNat] at h2 ⊢
  omega

/-- Normalize both sides of a register-value equation to the `truncBits`/`imm` vocabulary. -/
local macro "loader_word" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| simp only [Option.some.injEq, Value.bits.injEq, Value.pred.injEq, true_and,
      b32, b64, fold_imm, imm_idem, imm_1, imm_3, imm_6, imm_7, imm_15, imm_31,
      sh3W, sh15W, slabW, shlW, madW, mulW, inW, ctaW, btReqW, madWideW, rowW, colW,
      addW, qW, mulHiW, shrUW, barW, emptyW, fullW, parW, andW, notW, baseW, addr0W, addr1W,
      shrSW, add64W, pageRowW, tileW, dst_0f, dst_0t, dst_1f, dst_1t, dst_2f, dst_2t, dst_3f,
      dst_3t, truncBits_idem, truncBits_bits, intBits,
      Nat.reduceLeDiff, ↓reduceIte, trunc_shr, bits_b32, colK_0, colK_64, colK_128, colK_192,
      $ts,*])

/-- Close `⟨pc, toRegsOver l rr, …⟩ = ⟨pc, toRegsOver l' rr, …⟩` value by value. -/
private theorem state_eq {pc : Nat} {rr : Nat → Option Value} {cf : Option Bool}
    {l l' : List (Nat × Value)} (h : l = l') :
    (⟨pc, toRegsOver l rr, cf, 0, [], none⟩ : TState) =
      ⟨pc, toRegsOver l' rr, cf, 0, [], none⟩ :=
  h ▸ rfl

local macro "seg_eq" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| (refine state_eq ?_; loader_word [List.cons.injEq, Prod.mk.injEq, and_true, $ts,*]))

local macro "loader_val" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| first
    | with_reducible rfl
    | (loader_read [$ts,*]; (try loader_word [$ts,*]); done))

local macro "loader_vals" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| ((try and_intros) <;> (try loader_val [$ts,*])))

/-! ## Event sites -/

private theorem c_dec : kernel.code[Site.pc .dec]? = some Cert.Shard4.instr_setMaxReg_5 :=
  Cert.Shard4.code_setMaxReg_5
private theorem c_first : kernel.code[Site.pc .first]? = some Cert.Shard4.instr_load_204 :=
  Cert.Shard4.code_load_204
private theorem c_second : kernel.code[Site.pc .second]? = some Cert.Shard4.instr_load_204 :=
  Cert.Shard4.code_load_204
private theorem c_beginBar : kernel.code[Site.pc .beginBar]? = some Cert.Shard4.instr_bar_28 :=
  Cert.Shard4.code_bar_28
private theorem c_poll : kernel.code[Site.pc .poll]? = some Cert.Shard4.instr_mbarWait_2 :=
  Cert.Shard4.code_mbarWait_2
private theorem c_readyBar : kernel.code[Site.pc .readyBar]? = some Cert.Shard4.instr_bar_29 :=
  Cert.Shard4.code_bar_29
private theorem c_arrive : kernel.code[Site.pc .arrive]? = some Cert.Shard4.instr_mbarArrive_4 :=
  Cert.Shard4.code_mbarArrive_4
private theorem c_page0 : kernel.code[Site.pc (.page false)]? = some Cert.Shard4.instr_load_205 :=
  Cert.Shard4.code_load_205
private theorem c_page1 : kernel.code[Site.pc (.page true)]? = some Cert.Shard4.instr_load_206 :=
  Cert.Shard4.code_load_206
private theorem c_endBar : kernel.code[Site.pc .endBar]? = some Cert.Shard4.instr_bar_34 :=
  Cert.Shard4.code_bar_34
private theorem c_inc : kernel.code[Site.pc .inc]? = some Cert.Shard4.instr_setMaxReg_6 :=
  Cert.Shard4.code_setMaxReg_6
private theorem c_dispatch : kernel.code[Site.pc .dispatch]? = some Cert.Shard4.instr_setMaxReg_4 :=
  Cert.Shard4.code_setMaxReg_4

/-- The four `bar.warp.sync -1` instructions of the pairs are the same instruction. -/
private theorem c_warpBar : ∀ p : Fin 4,
    kernel.code[Site.pc (.warpBar p)]? = some Cert.Shard4.instr_bar_30
  | 0 => Cert.Shard4.code_bar_30
  | 1 => Cert.Shard4.code_bar_31
  | 2 => Cert.Shard4.code_bar_32
  | 3 => Cert.Shard4.code_bar_33

/-- The tensor copy of pair `p`, half `s`. -/
private def copyIns : Fin 4 → Bool → Instr
  | 0, false => Cert.Shard4.instr_bulkCopy_12
  | 0, true => Cert.Shard4.instr_bulkCopy_13
  | 1, false => Cert.Shard4.instr_bulkCopy_14
  | 1, true => Cert.Shard4.instr_bulkCopy_15
  | 2, false => Cert.Shard4.instr_bulkCopy_16
  | 2, true => Cert.Shard4.instr_bulkCopy_17
  | 3, false => Cert.Shard4.instr_bulkCopy_18
  | 3, true => Cert.Shard4.instr_bulkCopy_19

private theorem c_copy : ∀ (p : Fin 4) (s : Bool),
    kernel.code[Site.pc (.copy p s)]? = some (copyIns p s)
  | 0, false => Cert.Shard4.code_bulkCopy_12
  | 0, true => Cert.Shard4.code_bulkCopy_13
  | 1, false => Cert.Shard4.code_bulkCopy_14
  | 1, true => Cert.Shard4.code_bulkCopy_15
  | 2, false => Cert.Shard4.code_bulkCopy_16
  | 2, true => Cert.Shard4.code_bulkCopy_17
  | 3, false => Cert.Shard4.code_bulkCopy_18
  | 3, true => Cert.Shard4.code_bulkCopy_19

private theorem copy_local : ∀ (p : Fin 4) (s : Bool), (copyIns p s).op.isLocal = false
  | 0, false | 0, true | 1, false | 1, true | 2, false | 2, true | 3, false | 3, true => rfl

/-- Every copy is a unicast, non-multicast `cp.async.bulk.tensor` without a cache policy. -/
private theorem copy_op : ∀ (p : Fin 4) (s : Bool), ∃ dst off map cs mb moff lm,
    (copyIns p s).op = .cpTensor false false dst off map cs mb moff none lm
  | 0, false | 0, true | 1, false | 1, true | 2, false | 2, true | 3, false | 3, true =>
    ⟨_, _, _, _, _, _, _, rfl⟩

private theorem guardOk_of' {d : D} {ins : Instr} (h : kernel.code[Site.pc d.site]? = some ins) :
    guardOk d ins.guard := by
  simp only [guardOk, instrAt, h, Option.getD_some]

/-! ## State helpers -/

private theorem next_over (pc : Nat) (regs : Nat → Option Value) (cf : Option Bool) (sub : Nat)
    (acc : List Value) :
    PTX.next ⟨pc, regs, cf, sub, acc, none⟩ =
      ⟨pc + 1, toRegsOver [] regs, cf, sub, acc, none⟩ :=
  rfl

private theorem over_update (r : Nat) (v : Value) (regs : Nat → Option Value) :
    Function.update regs r (some v) = toRegsOver [(r, v)] regs := by
  funext k; by_cases hk : k = r
  · subst hk; simp [toRegsOver_cons, Function.update]
  · simp [toRegsOver_cons, toRegsOver_nil, Function.update, hk, beq_false_of_ne hk]

private theorem next_setReg_over (pc r : Nat) (v : Value) (regs : Nat → Option Value)
    (cf : Option Bool) (sub : Nat) (acc : List Value) :
    PTX.next (setReg ⟨pc, regs, cf, sub, acc, none⟩ r v) =
      ⟨pc + 1, toRegsOver [(r, v)] regs, cf, sub, acc, none⟩ := by
  simp only [PTX.next, setReg, over_update]

private theorem next_setReg2_over (pc r1 r2 : Nat) (v1 v2 : Value) (regs : Nat → Option Value)
    (cf : Option Bool) (sub : Nat) (acc : List Value) :
    PTX.next (setReg (setReg ⟨pc, regs, cf, sub, acc, none⟩ r1 v1) r2 v2) =
      ⟨pc + 1, toRegsOver [(r2, v2)] (toRegsOver [(r1, v1)] regs), cf, sub, acc, none⟩ := by
  simp only [PTX.next, setReg, over_update]

private theorem over_over (r1 r2 : Nat) (v1 v2 : Value) (regs : Nat → Option Value) :
    toRegsOver [(r2, v2)] (toRegsOver [(r1, v1)] regs) = toRegsOver [(r2, v2), (r1, v1)] regs := by
  funext k; simp [toRegsOver_cons]

private theorem execLocalA_all {L : Launch} {g : Nat} {t : TState} {op : Op}
    (hpc : Assumptions.emuSites.contains t.pc = false) (hop : plainOp op = true) :
    execLocalA Assumptions.all L g t op = execLocal L g t op :=
  Core.execLocalA_of_noSeg_noRule (segFree_all hpc) (localRule_all hop)

private theorem and31 (x : Nat) : x &&& 31 = x % 32 := by
  have := Nat.and_two_pow_sub_one_eq_mod x 5
  simpa using this

/-- The loop head of a round: the counter registers and the loop-invariant words at pc 2365. -/
private def HeadPre (Q : Params) (L : Launch) (g : Nat) (R0 : Nat → Option Value) (d : D)
    (t : TState) : Prop :=
  t.pc = 2365 ∧ t.sub = 0 ∧ t.acc = [] ∧ t.fault = none ∧ Frame R0 t ∧ LoopRegs Q L g d t

set_option hygiene false in
local macro "loop_hyps" hl:term : tactic => `(tactic| (
  obtain ⟨hC, hN, hwc, hwn, h20, h1904, h1903, h1902, h1950, h470, h583, h586, h588, h590⟩ :=
    $hl
  loader_lits at hC hN h20 h1904 h1903 h1902 h1950 h470 h583 h586 h588 h590))

local macro "pair_regs" "at" h:(ppSpace colGt ident)+ : tactic => `(tactic|
  simp (config := { decide := true }) only [PairRegs, Page0Regs, Page1Regs, FullReg, PreElect,
    Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, Nat.reduceLT, ↓reduceIte, false_or]
    at $h*)

set_option hygiene false in
local macro "loader_frame" : tactic => `(tactic| first
  | exact frame_over hF (by rw [loaderWrites_eq]; kernel_rfl)
  | exact frame_over (frame_over hF (by rw [loaderWrites_eq]; kernel_rfl))
      (by rw [loaderWrites_eq]; kernel_rfl))

set_option hygiene false in
local macro "close_atd" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic| (
  refine ⟨rfl, rfl, rfl, rfl, by loader_frame, ?_⟩
  simp (config := { decide := true }) only [LoopRegs, HeadRegs, FullReg, Page0Regs, Page1Regs,
    CopyRegs, PairRegs, PreElect,
    Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, Nat.reduceLT, ↓reduceIte, true_or,
    false_or]
  loader_lits
  loader_vals [hC, hN, hwc, hwn, h20, h1904, h1903, h1902, h1950, h470, h583, h586, h588, h590,
    $ts,*]))

section Steps
variable {Q : Params} {L : Launch} {m : Mem0} {g : Nat} {R0 : Nat → Option Value}
variable {mode : SafetyMode}

local notation "LM" => SiteMachine.toMode (machine Q L g R0) mode

/-! ## Simple sites -/

private theorem step_dec (c n a b : Value) : (LM).StepAt ⟨.dec, c, n, a, b⟩ := by
  refine Step.stepAt_of_post c_dec rfl (guardOk_of' c_dec) ?_
  intro t e u ha _ hf
  rw [tmpl_set_max_reg c_dec c_dec (by decide)] at hf
  obtain ⟨_, -, hu⟩ := hf
  obtain rfl := Option.some.inj hu
  obtain ⟨hpc, hsub, hacc, hfl, hF, -⟩ := ha
  exact post_here (d' := ⟨.first, c, n, a, b⟩) rfl
    ⟨by simp [PTX.next, hpc, Site.pc], hsub, hacc, hfl, hF, trivial⟩ (by intro h; cases h)

private theorem step_endBar (c n a b : Value) :
    (LM).StepAt ⟨.endBar, c, n, a, b⟩ := by
  refine Step.stepAt_of_post c_endBar rfl (guardOk_of' c_endBar) ?_
  intro t e u ha _ hf
  rw [tmpl_bar_sync c_endBar c_endBar (readBits_imm (n := 1) (by decide)) (by decide)] at hf
  obtain ⟨-, hu⟩ := hf
  obtain rfl := Option.some.inj hu
  obtain ⟨hpc, hsub, hacc, hfl, hF, -⟩ := ha
  exact post_here (d' := ⟨.inc, c, n, a, b⟩) rfl
    ⟨by simp [PTX.next, hpc, Site.pc], hsub, hacc, hfl, hF, trivial⟩ (by intro h; cases h)

private theorem step_inc (c n a b : Value) : (LM).StepAt ⟨.inc, c, n, a, b⟩ := by
  refine Step.stepAt_of_post c_inc rfl (guardOk_of' c_inc) ?_
  intro t e u ha _ hf
  rw [tmpl_set_max_reg c_inc c_inc (by decide)] at hf
  obtain ⟨_, -, hu⟩ := hf
  obtain rfl := Option.some.inj hu
  obtain ⟨pc, regs, cf, sub, acc, fault⟩ := t
  obtain ⟨hpc, hsub, hacc, hfl, hF, -⟩ := ha
  obtain rfl : pc = 2420 := hpc
  obtain rfl : sub = 0 := hsub
  obtain rfl : acc = [] := hacc
  obtain rfl : fault = none := hfl
  refine post_lands Cert.Paths4.path_entry_301 rfl (by decide +kernel)
    Cert.Paths4.path_entry_301_ok ?_ (by intro h; cases h)
  rw [next_over]
  apply Exists.intro; constructor
  · loader_run []
  · exact ⟨rfl, rfl, rfl, rfl, hF, trivial⟩

private theorem step_dispatch (c n a b : Value) :
    (LM).StepAt ⟨.dispatch, c, n, a, b⟩ := by
  refine Step.stepAt_of_post c_dispatch rfl (guardOk_of' c_dispatch) ?_
  intro t e u _ _ _
  exact Step.Post.stop rfl

/-! ## The vector read of the counter words -/

private theorem wrap_base {L : Launch} (hs : L.sharedBase + 213340 ≤ 2 ^ 18) :
    wrapAddr 32 (BitVec.ofNat 64 (L.sharedBase + 0)) 212992 = L.sharedBase + 212992 := by
  have h : (BitVec.ofInt 64 212992 : BitVec 64) = BitVec.ofNat 64 212992 := by decide
  simp only [wrapAddr, truncBits, h, BitVec.toNat_ofNat, BitVec.toNat_add]
  omega

private theorem step_first (hp : Pre Q L m) (c n a b : Value) :
    (LM).StepAt ⟨.first, c, n, a, b⟩ := by
  have hs : L.sharedBase + 213340 ≤ 2 ^ 18 := hp.sharedRange
  have hal := hp.sharedAlignment
  refine Step.stepAt_of_post c_first rfl (guardOk_of' c_first) ?_
  intro t e u ha _ hf
  rw [tmpl_load_sharedSym_vec (A := Assumptions.all) (L := L) (g := g) (t := t) c_first c_first
    (addr := L.sharedBase + 212992) (haddr := wrap_base hs)
    (hal := by show (L.sharedBase + 212992) % (32 / 8 * 2) = 0; omega)] at hf
  obtain ⟨bs, -, rfl, hu⟩ := hf
  obtain ⟨hpc, hsub, hacc, hfl, hF, -⟩ := ha
  have hs0 : t.sub = 0 := hsub
  have ha0 : t.acc = [] := hacc
  rcases hrb : rebuild 3 bs with f | v
  · refine post_fault (f := f) (by simp [next, readResult, hrb, Except.toOption]) ?_
    rw [Option.some.inj hu]
    simp [afterAccessLoad, hrb, bind, Except.bind]
  · have hu' : u = { t with sub := 1, acc := [v] } := by
      rw [Option.some.inj hu]
      simp [afterAccessLoad, hrb, extendLoaded, hs0, ha0, bind, Except.bind, pure, Except.pure,
        MemAccess.regs]
    subst hu'
    refine post_here (d' := ⟨.second, v, n, a, b⟩)
      (by simp [next, readResult, hrb, Except.toOption]) ?_ (by intro h; cases h)
    exact ⟨by rw [hpc]; rfl, rfl, rfl, hfl, hF, trivial⟩

private theorem step_second (hp : Pre Q L m) (c n a b : Value) :
    (LM).StepAt ⟨.second, c, n, a, b⟩ := by
  have hs : L.sharedBase + 213340 ≤ 2 ^ 18 := hp.sharedRange
  have hal := hp.sharedAlignment
  refine Step.stepAt_of_post c_second rfl (guardOk_of' c_second) ?_
  intro t e u ha _ hf
  rw [tmpl_load_sharedSym_vec (A := Assumptions.all) (L := L) (g := g) (t := t) c_second c_second
    (addr := L.sharedBase + 212992) (haddr := wrap_base hs)
    (hal := by show (L.sharedBase + 212992) % (32 / 8 * 2) = 0; omega)] at hf
  obtain ⟨bs, -, rfl, hu⟩ := hf
  obtain ⟨hpc, hsub, hacc, hfl, hF, -⟩ := ha
  have hs1 : t.sub = 1 := hsub
  have ha1 : t.acc = [c] := hacc
  rcases hrb : rebuild 3 bs with f | v
  · refine post_fault (f := f) (by simp [next, readResult, hrb, Except.toOption]) ?_
    rw [Option.some.inj hu]
    simp [afterAccessLoad, hrb, bind, Except.bind]
  · have hu' : u = { setRegs t [1905, 467] [c, v] with pc := t.pc + 1, sub := 0, acc := [] } := by
      rw [Option.some.inj hu]
      simp [afterAccessLoad, hrb, extendLoaded, hs1, ha1, bind, Except.bind, pure, Except.pure,
        MemAccess.regs]
    subst hu'
    refine post_here (d' := ⟨.beginBar, c, v, a, b⟩)
      (by simp [next, readResult, hrb, Except.toOption]) ?_ (by intro h; cases h)
    have hw1 : (1905 : Nat) ∈ loaderWrites := by rw [loaderWrites_eq]; decide
    have hw2 : (467 : Nat) ∈ loaderWrites := by rw [loaderWrites_eq]; decide
    refine ⟨by simp [hpc, Site.pc], rfl, rfl, by simp [setRegs, setReg, hfl],
      frame_setReg (frame_setReg hF hw1) hw2, ?_, ?_⟩
    · simp [rCounter_eq, setRegs, setReg, Function.update]
    · simp [rLimit_eq, setRegs, setReg, Function.update]

/-! ## The loop head (pcs 2347 to 2373) -/

private theorem ub_2347 {L : Launch} {g : Nat} {regs : Nat → Option Value} {cf : Option Bool}
    {c n : Value} (hC : regs 1905 = some c) (hN : regs 467 = some n)
    (hw : ¬ ((wordOf c).isSome ∧ (wordOf n).isSome)) :
    ∃ f, out kernel Assumptions.all L g ⟨2347, regs, cf, 0, [], none⟩ = .ev (.ub f) := by
  let t0 : TState := ⟨2347, regs, cf, 0, [], none⟩
  have he : ∃ f, execLocal L g t0
      (.int { op := .setp .ge none, ty := .int .s 32, sat := false, dsts := [some 19],
              srcs := [.reg 1905, .reg 467] }) = .error f := by
    rw [execLocal_int rfl]
    by_cases hc0 : (wordOf c).isSome
    · have hn0 : wordOf n = none := by simpa [hc0] using hw
      refine ⟨readErr n, ?_⟩
      simp only [execInt, DType.width, bind, Except.bind,
        readBits_wd (L := L) (g := g) (w := 32) (t := t0) hc0 hC,
        readBits_err (L := L) (g := g) (w := 32) (t := t0) hn0 hN]
    · have hc0' : wordOf c = none := by simpa using hc0
      refine ⟨readErr c, ?_⟩
      simp only [execInt, DType.width, bind, Except.bind,
        readBits_err (L := L) (g := g) (w := 32) (t := t0) hc0' hC]
  obtain ⟨f, he⟩ := he
  exact ⟨f, out_ub rfl (codeTable_at Cert.Paths4.path_entry_285_ok (i := 0) rfl) rfl rfl
    ((execLocalA_all (show Assumptions.emuSites.contains 2347 = false by decide) rfl).trans he)⟩

private theorem setup_run (hp : Pre Q L m) (hR : Entry Q L g R0) {c n a b : Value}
    {regs : Nat → Option Value} {cf : Option Bool}
    (hF : ∀ r, r ∉ loaderWrites → regs r = R0 r)
    (hC : regs 1905 = some c) (hN : regs 467 = some n) (hwc : (wordOf c).isSome)
    (hwn : (wordOf n).isSome) (hlt : ¬ toSigned 32 (bits n) ≤ toSigned 32 (bits c)) :
    ∃ t', execPath [] L g (Cert.Paths4.path_entry_285 ++ Cert.Paths4.path_entry_286)
        ⟨2347, toRegsOver [] regs, cf, 0, [], none⟩ = some t' ∧
      HeadPre Q L g R0 ⟨.poll, c, n, a, b⟩ t' := by
  have hb := hp.block
  obtain ⟨i462, -, i528, -, i530, i531, i532, i2020, -⟩ := inputs (regs := regs) hR hF
  apply Exists.intro; constructor
  · loader_run [↓readBits_wd (v := c) hwc, ↓readBits_wd (v := n) hwn, hC, hN, hlt, i462, i528,
      i530, i531, i532, i2020]
  · refine ⟨rfl, rfl, rfl, rfl, frame_over hF (by rw [loaderWrites_eq]; kernel_rfl), ?_⟩
    simp only [LoopRegs]
    loader_lits
    refine ⟨?_, ?_, hwc, hwn, ?_, ?_⟩
    · loader_val [hC]
    · loader_val [hN]
    · pcc_read_eval []
      simp only [Option.some.injEq, Value.pred.injEq]
      simp [truncBits, BitVec.toNat_and, BitVec.toNat_ofNat, and31, laneOf, hb]
      omega
    · loader_vals []

/-- The quotient words of the ring head (pcs 2365 to 2368). -/
private theorem run_quot {L : Launch} {g : Nat} {rr : Nat → Option Value} {cf : Option Bool}
    {c : Value} (hwc : (wordOf c).isSome) (hC : rr 1905 = some c) :
    ∃ t', execPath [] L g (Cert.Paths4.path_entry_287.take 4)
        ⟨2365, rr, cf, 0, [], none⟩ = some t' ∧
      t' = ⟨2369, toRegsOver [(597, .bits 32 (mulHiW (bits c) (imm 1431655766))),
        (598, .bits 32 (shrUW (mulHiW (bits c) (imm 1431655766)) 31)),
        (599, .bits 32 (qW (bits c))), (600, .bits 32 (notW (qW (bits c))))] rr,
        cf, 0, [], none⟩ := by
  apply Exists.intro; constructor
  · change execPath [] L g _ ⟨2365, toRegsOver [] rr, cf, 0, [], none⟩ = _
    simp only [Cert.Paths4.path_entry_287, List.take_succ_cons, List.take_zero]
    pcc_unroll_run [bits_fold, ↓readBits_wd (v := c) hwc, hC]
  · seg_eq []

/-- The ring barrier words of the head (pcs 2369 to 2373). -/
private theorem run_bar {L : Launch} {g : Nat} {rr : Nat → Option Value} {cf : Option Bool}
    {i : BitVec 64} (h599 : rr 599 = some (.bits 32 (qW i)))
    (h600 : rr 600 = some (.bits 32 (notW (qW i))))
    (h1904 : rr 1904 = some (.bits 32 (sh3W i))) :
    ∃ t', execPath [] L g (Cert.Paths4.path_entry_287.drop 4)
        ⟨2369, rr, cf, 0, [], none⟩ = some t' ∧
      t' = ⟨2374, toRegsOver [(578, .bits 32 (emptyW L i)), (579, .bits 32 (parW i)),
        (601, .bits 32 (madW (qW i) (imm (-24)) (sh3W i))), (602, .bits 32 (baseW L)),
        (603, .bits 32 (barW L i))] rr, cf, 0, [], none⟩ := by
  apply Exists.intro; constructor
  · change execPath [] L g _ ⟨2369, toRegsOver [] rr, cf, 0, [], none⟩ = _
    simp only [Cert.Paths4.path_entry_287, List.drop_succ_cons, List.drop_zero]
    pcc_unroll_run [h599, h600, h1904]
  · seg_eq []

/-- The ring head (pcs 2365 to 2373) of a round with counter word `c`. -/
private theorem run_head {L : Launch} {g : Nat} {rr : Nat → Option Value} {cf : Option Bool}
    {c : Value} (hwc : (wordOf c).isSome) (hC : rr 1905 = some c)
    (h1904 : rr 1904 = some (.bits 32 (sh3W (bits c)))) :
    ∃ t', execPath [] L g Cert.Paths4.path_entry_287 ⟨2365, rr, cf, 0, [], none⟩ = some t' ∧
      t' = ⟨2374, toRegsOver [(578, .bits 32 (emptyW L (bits c))),
        (579, .bits 32 (parW (bits c))),
        (601, .bits 32 (madW (qW (bits c)) (imm (-24)) (sh3W (bits c)))),
        (602, .bits 32 (baseW L)), (603, .bits 32 (barW L (bits c)))]
        (toRegsOver [(597, .bits 32 (mulHiW (bits c) (imm 1431655766))),
          (598, .bits 32 (shrUW (mulHiW (bits c) (imm 1431655766)) 31)),
          (599, .bits 32 (qW (bits c))), (600, .bits 32 (notW (qW (bits c))))] rr),
        cf, 0, [], none⟩ := by
  obtain ⟨_, h1, rfl⟩ := run_quot (L := L) (g := g) (cf := cf) hwc hC
  obtain ⟨_, h2, rfl⟩ := run_bar (L := L) (g := g) (cf := cf) (i := bits c)
    (rr := toRegsOver [(597, .bits 32 (mulHiW (bits c) (imm 1431655766))),
          (598, .bits 32 (shrUW (mulHiW (bits c) (imm 1431655766)) 31)),
          (599, .bits 32 (qW (bits c))), (600, .bits 32 (notW (qW (bits c))))] rr)
    (by loader_read []) (by loader_read []) (by loader_read [h1904])
  refine ⟨_, ?_, rfl⟩
  rw [← List.take_append_drop 4 Cert.Paths4.path_entry_287, execPath_append, h1,
    Option.bind_some, h2]

private theorem head_run {d : D} {t : TState}
    (h : HeadPre Q L g R0 d t) :
    ∃ t', execPath [] L g Cert.Paths4.path_entry_287 t = some t' ∧
      AtD Q L g R0 {d with site := .poll} t' := by
  obtain ⟨pc, regs, cf, sub, acc, fault⟩ := t
  obtain ⟨hpc, hsub, hacc, hfl, hF, hl⟩ := h
  obtain rfl : pc = 2365 := hpc
  obtain rfl : sub = 0 := hsub
  obtain rfl : acc = [] := hacc
  obtain rfl : fault = none := hfl
  loop_hyps hl
  obtain ⟨_, hx, rfl⟩ := run_head (L := L) (g := g) (cf := cf) hwc hC h1904
  refine ⟨_, hx, ?_⟩
  close_atd []

private theorem step_beginBar (hp : Pre Q L m) (hR : Entry Q L g R0) (c n a b : Value)
    (hw0 : mode = .deferred ∨ ((wordOf c).isSome ∧ (wordOf n).isSome)) :
    (LM).StepAt ⟨.beginBar, c, n, a, b⟩ := by
  refine Step.stepAt_of_post c_beginBar rfl (guardOk_of' c_beginBar) ?_
  intro t e u ha _ hf
  rw [tmpl_bar_sync c_beginBar c_beginBar (readBits_imm (n := 1) (by decide)) (by decide)] at hf
  obtain ⟨rfl, hu⟩ := hf
  obtain rfl := Option.some.inj hu
  obtain ⟨pc, regs, cf, sub, acc, fault⟩ := t
  obtain ⟨hpc, hsub, hacc, hfl, hF, hC, hN⟩ := ha
  obtain rfl : pc = 2346 := hpc
  obtain rfl : sub = 0 := hsub
  obtain rfl : acc = [] := hacc
  obtain rfl : fault = none := hfl
  loader_lits at hC hN
  by_cases hw : (wordOf c).isSome ∧ (wordOf n).isSome
  · obtain ⟨hwc, hwn⟩ := hw
    by_cases hle : toSigned 32 (bits n) ≤ toSigned 32 (bits c)
    · refine post_lands (d' := ⟨.endBar, c, n, a, b⟩) Cert.Paths4.path_entry_285
        (by simp [next, hle]) (by decide +kernel) Cert.Paths4.path_entry_285_ok ?_
        (by intro h; cases h)
      rw [next_over]
      apply Exists.intro; constructor
      · loader_run [↓readBits_wd (v := c) hwc, ↓readBits_wd (v := n) hwn, hC, hN, hle]
      · exact ⟨rfl, rfl, rfl, rfl, frame_over hF (by rw [loaderWrites_eq]; kernel_rfl),
          trivial⟩
    · rw [next_over]
      obtain ⟨t1, h1, hh⟩ := setup_run (a := a) (b := b) (cf := cf) hp hR hF hC hN hwc hwn hle
      exact post_lands2 (d' := ⟨.poll, c, n, a, b⟩)
        (Cert.Paths4.path_entry_285 ++ Cert.Paths4.path_entry_286) Cert.Paths4.path_entry_287
        (by simp [next, hle]) (by decide +kernel) (by decide +kernel)
        (Step.checkCodeTable_append Cert.Paths4.path_entry_285_ok Cert.Paths4.path_entry_286_ok)
        Cert.Paths4.path_entry_287_ok h1 (head_run hh) (by intro h; cases h)
  · exact post_ub (hw0.resolve_right hw) (by simp only [next]; rfl) (ub_2347 hC hN hw)

/-! ## The ring wait and the `kv_ready` arrival -/

private theorem step_poll (c n a b : Value) :
    (LM).StepAt ⟨.poll, c, n, a, b⟩ := by
  refine Step.stepAt_of_post c_poll rfl (guardOk_of' c_poll) ?_
  intro t e u ha _ hf
  obtain ⟨m0, q, ok, acq, sc, rfl, rfl⟩ := wait_fires hf
  obtain ⟨pc, regs, cf, sub, acc, fault⟩ := t
  obtain ⟨hpc, hsub, hacc, hfl, hF, hl, ⟨hQ, hBase⟩, hBar, hEm, hPar⟩ := ha
  obtain rfl : pc = 2374 := hpc
  obtain rfl : sub = 0 := hsub
  obtain rfl : acc = [] := hacc
  obtain rfl : fault = none := hfl
  loop_hyps hl
  loader_lits at hQ hBase hBar hEm hPar
  rw [next_setReg_over]
  cases ok with
  | false =>
    refine post_lands (d' := ⟨.poll, c, n, a, b⟩) Cert.Paths4.path_entry_288 rfl
      (by decide +kernel) Cert.Paths4.path_entry_288_ok ?_ (by intro h; cases h)
    apply Exists.intro; constructor
    · loader_run []
    · close_atd [hQ, hBase, hBar, hEm, hPar]
  | true =>
    refine post_lands (d' := ⟨.readyBar, c, n, a, b⟩)
      (Cert.Paths4.path_entry_288 ++ Cert.Paths4.path_entry_289) rfl (by decide +kernel)
      (Step.checkCodeTable_append Cert.Paths4.path_entry_288_ok Cert.Paths4.path_entry_289_ok) ?_
      (by intro h; cases h)
    apply Exists.intro; constructor
    · loader_run [hBar]
    · close_atd [hQ, hBase, hBar]

private theorem step_readyBar (c n a b : Value) :
    (LM).StepAt ⟨.readyBar, c, n, a, b⟩ := by
  refine Step.stepAt_of_post c_readyBar rfl (guardOk_of' c_readyBar) ?_
  intro t e u ha _ hf
  rw [tmpl_warp_bar c_readyBar c_readyBar rfl (full_mask _ lane_lt)] at hf
  obtain ⟨_, rfl, hu⟩ := hf
  obtain rfl := Option.some.inj hu
  obtain ⟨pc, regs, cf, sub, acc, fault⟩ := t
  obtain ⟨hpc, hsub, hacc, hfl, hF, hl, ⟨hQ, hBase⟩, hFull⟩ := ha
  obtain rfl : pc = 2377 := hpc
  obtain rfl : sub = 0 := hsub
  obtain rfl : acc = [] := hacc
  obtain rfl : fault = none := hfl
  by_cases hl0 : laneOf L g = 0
  · exact post_here (d' := ⟨.arrive, c, n, a, b⟩) (by simp [next, hl0])
      ⟨rfl, rfl, rfl, rfl, hF, hl, ⟨hQ, hBase⟩, hFull, hl0⟩ (fun _ => hl0)
  · loop_hyps hl
    loader_lits at hQ hBase hFull
    refine post_lands (d' := ⟨.page false, c, n, a, b⟩)
      ((2378, Cert.Shard4.instr_mbarArrive_4) :: Cert.Paths4.path_entry_290)
      (by simp [next, hl0]) (by decide +kernel)
      (Step.checkCodeTable_cons Cert.Shard4.code_mbarArrive_4 Cert.Paths4.path_entry_290_ok) ?_
      (by intro h; cases h)
    rw [next_over]
    apply Exists.intro; constructor
    · loader_run [hl0, h20, h1902, h1950]
    · close_atd [hQ, hBase, hFull]

private theorem step_arrive (c n a b : Value) :
    (LM).StepAt ⟨.arrive, c, n, a, b⟩ := by
  refine Step.stepAt_of_post c_arrive rfl (guardOk_of' c_arrive) ?_
  intro t e u ha _ hf
  obtain ⟨-, rfl⟩ := arrive_fires hf
  obtain ⟨pc, regs, cf, sub, acc, fault⟩ := t
  obtain ⟨hpc, hsub, hacc, hfl, hF, hl, ⟨hQ, hBase⟩, hFull, -⟩ := ha
  obtain rfl : pc = 2378 := hpc
  obtain rfl : sub = 0 := hsub
  obtain rfl : acc = [] := hacc
  obtain rfl : fault = none := hfl
  loop_hyps hl
  loader_lits at hQ hBase hFull
  refine post_lands (d' := ⟨.page false, c, n, a, b⟩) Cert.Paths4.path_entry_290 rfl
    (by decide +kernel) Cert.Paths4.path_entry_290_ok ?_ (by intro h; cases h)
  rw [next_over]
  apply Exists.intro; constructor
  · loader_run [h1902, h1950]
  · close_atd [hQ, hBase, hFull]

/-! ## The block-table reads -/

private theorem ub_2383 {L : Launch} {g : Nat} {regs : Nat → Option Value} {cf : Option Bool}
    {v : Value} (hv : wordOf v = none) :
    ∃ f, out kernel Assumptions.all L g ⟨2383, toRegsOver [(581, v)] regs, cf, 0, [], none⟩ =
      .ev (.ub f) := by
  have hr : (⟨2383, toRegsOver [(581, v)] regs, cf, 0, [], none⟩ : TState).regs 581 = some v :=
    by
    simp [toRegsOver_cons]
  refine ⟨readErr v,
    out_ub rfl (codeTable_at Cert.Paths4.path_entry_291_ok (i := 0) rfl) rfl rfl ?_⟩
  rw [execLocalA_all (show Assumptions.emuSites.contains 2383 = false by decide) rfl,
    execLocal_int rfl]
  simp only [execInt, DType.width, bind, Except.bind, readBits_err hv hr]

private theorem ub_2400 {L : Launch} {g : Nat} {regs : Nat → Option Value} {cf : Option Bool}
    {v : Value} (hv : wordOf v = none) :
    ∃ f, out kernel Assumptions.all L g ⟨2400, toRegsOver [(591, v)] regs, cf, 0, [], none⟩ =
      .ev (.ub f) := by
  have hr : (⟨2400, toRegsOver [(591, v)] regs, cf, 0, [], none⟩ : TState).regs 591 = some v :=
    by
    simp [toRegsOver_cons]
  refine ⟨readErr v,
    out_ub rfl (codeTable_at Cert.Paths4.path_entry_295_ok (i := 0) rfl) rfl rfl ?_⟩
  rw [execLocalA_all (show Assumptions.emuSites.contains 2400 = false by decide) rfl,
    execLocal_int rfl]
  simp only [execInt, DType.width, bind, Except.bind, readBits_err hv hr]

private theorem post_page0 (hR : Entry Q L g R0) (c n a b : Value) {t u : TState} {e : Event}
    (hty : mode = .deferred ∨ PageTyped e) (ha : AtD Q L g R0 ⟨.page false, c, n, a, b⟩ t)
    (hf : Fires (Site.pc (.page false))
      (eventTmpl Assumptions.all L g t Cert.Shard4.instr_load_205.op) e (some u)) :
    Step.Post (LM) ⟨.page false, c, n, a, b⟩ e u := by
  obtain ⟨acc0, bs, rfl, hu⟩ := load_fires rfl rfl rfl rfl rfl rfl hf
  obtain ⟨pc, regs, cf, sub, acc, fault⟩ := t
  obtain ⟨hpc, hsub, hacc, hfl, hF, hl, ⟨hQ, hBase⟩, hFull, hA0⟩ := ha
  obtain rfl : pc = 2382 := hpc
  obtain rfl : sub = 0 := hsub
  obtain rfl : acc = [] := hacc
  obtain rfl : fault = none := hfl
  loop_hyps hl
  loader_lits at hQ hBase hFull hA0
  obtain ⟨-, -, -, i529, -⟩ := inputs (regs := regs) hR hF
  rcases hrb : rebuild 3 bs with f | v
  · exact post_fault (f := f) (by simp [next, readResult, hrb, Except.toOption])
      (by rw [hu]; simp [afterLoad, hrb])
  · have hu' : u = ⟨2383, toRegsOver [(581, v)] regs, cf, 0, [], none⟩ := by
      rw [hu]; simp [afterLoad, hrb, MemAccess.regs, setRegs, setReg, over_update]
    subst hu'
    by_cases hwv : (wordOf v).isSome
    · refine post_lands (d' := ⟨.warpBar 0, c, n, v, b⟩) Cert.Paths4.path_entry_291
        (by simp [next, readResult, hrb, Except.toOption]) (by decide +kernel)
        Cert.Paths4.path_entry_291_ok ?_ (by intro h; cases h)
      apply Exists.intro; constructor
      · loader_run [↓readBits_head (v := v) hwv, hQ, hBase, h1903, h470, i529]
      · close_atd [hQ, hBase, hFull, hA0, i529]
    · refine post_ub (d' := ⟨.warpBar 0, c, n, v, b⟩) (hty.resolve_right fun ht => ?_)
        (by simp [next, readResult, hrb, Except.toOption]) (ub_2383 (by simpa using hwv))
      obtain ⟨p, rfl⟩ := ht _ _ _ rfl hrb
      exact hwv rfl

private theorem step_page0 (hR : Entry Q L g R0) (c n a b : Value) (hm : mode = .deferred) :
    (LM).StepAt ⟨.page false, c, n, a, b⟩ :=
  Step.stepAt_of_post c_page0 rfl (guardOk_of' c_page0) fun ha _ hf =>
    post_page0 hR c n a b (.inl hm) ha hf

private theorem post_page1 (hR : Entry Q L g R0) (c n a b : Value) {t u : TState} {e : Event}
    (hty : mode = .deferred ∨ PageTyped e) (ha : AtD Q L g R0 ⟨.page true, c, n, a, b⟩ t)
    (hf : Fires (Site.pc (.page true))
      (eventTmpl Assumptions.all L g t Cert.Shard4.instr_load_206.op) e (some u)) :
    Step.Post (LM) ⟨.page true, c, n, a, b⟩ e u := by
  obtain ⟨acc0, bs, rfl, hu⟩ := load_fires rfl rfl rfl rfl rfl rfl hf
  obtain ⟨pc, regs, cf, sub, acc, fault⟩ := t
  obtain ⟨hpc, hsub, hacc, hfl, hF, hl, hFull, hA1, hTile⟩ := ha
  obtain rfl : pc = 2399 := hpc
  obtain rfl : sub = 0 := hsub
  obtain rfl : acc = [] := hacc
  obtain rfl : fault = none := hfl
  loop_hyps hl
  loader_lits at hFull hA1 hTile
  obtain ⟨-, -, -, i529, -⟩ := inputs (regs := regs) hR hF
  rcases hrb : rebuild 3 bs with f | v
  · exact post_fault (f := f) (by simp [next, readResult, hrb, Except.toOption])
      (by rw [hu]; simp [afterLoad, hrb])
  · have hu' : u = ⟨2400, toRegsOver [(591, v)] regs, cf, 0, [], none⟩ := by
      rw [hu]; simp [afterLoad, hrb, MemAccess.regs, setRegs, setReg, over_update]
    subst hu'
    by_cases hwv : (wordOf v).isSome
    · refine post_lands (d' := ⟨.warpBar 2, c, n, a, v⟩) Cert.Paths4.path_entry_295
        (by simp [next, readResult, hrb, Except.toOption]) (by decide +kernel)
        Cert.Paths4.path_entry_295_ok ?_ (by intro h; cases h)
      apply Exists.intro; constructor
      · loader_run [↓readBits_head (v := v) hwv, h470, i529]
      · close_atd [hFull, hTile, i529]
    · refine post_ub (d' := ⟨.warpBar 2, c, n, a, v⟩) (hty.resolve_right fun ht => ?_)
        (by simp [next, readResult, hrb, Except.toOption]) (ub_2400 (by simpa using hwv))
      obtain ⟨p, rfl⟩ := ht _ _ _ rfl hrb
      exact hwv rfl

private theorem step_page1 (hR : Entry Q L g R0) (c n a b : Value) (hm : mode = .deferred) :
    (LM).StepAt ⟨.page true, c, n, a, b⟩ :=
  Step.stepAt_of_post c_page1 rfl (guardOk_of' c_page1) fun ha _ hf =>
    post_page1 hR c n a b (.inl hm) ha hf

/-! ## Warp barriers and elections -/

private theorem step_warpBar (p : Fin 4) (c n a b : Value) :
    (LM).StepAt ⟨.warpBar p, c, n, a, b⟩ := by
  refine Step.stepAt_of_post (c_warpBar p) rfl (guardOk_of' (c_warpBar p)) ?_
  intro t e u ha _ hf
  rw [tmpl_warp_bar (c_warpBar p) (c_warpBar p) rfl (full_mask _ lane_lt)] at hf
  obtain ⟨_, rfl, hu⟩ := hf
  obtain rfl := Option.some.inj hu
  obtain ⟨pc, regs, cf, sub, acc, fault⟩ := t
  obtain ⟨hpc, hsub, hacc, hfl, hF, hl, hpr⟩ := ha
  obtain rfl : sub = 0 := hsub
  obtain rfl : acc = [] := hacc
  obtain rfl : fault = none := hfl
  fin_cases p
  · obtain rfl : pc = 2387 := hpc
    exact post_here (d' := ⟨.elect 0, c, n, a, b⟩) rfl
      ⟨rfl, rfl, rfl, rfl, hF, hl, hpr, Or.inl (by decide)⟩
      (by intro h; cases h)
  · obtain rfl : pc = 2392 := hpc
    exact post_here (d' := ⟨.elect 1, c, n, a, b⟩) rfl
      ⟨rfl, rfl, rfl, rfl, hF, hl, hpr, Or.inl (by decide)⟩
      (by intro h; cases h)
  · obtain rfl : pc = 2401 := hpc
    pair_regs at hpr
    obtain ⟨hFull, hRow1, hTile⟩ := hpr
    loop_hyps hl
    loader_lits at hFull hRow1 hTile
    refine post_lands (d' := ⟨.elect 2, c, n, a, b⟩) Cert.Paths4.path_entry_296 rfl
      (by decide +kernel) Cert.Paths4.path_entry_296_ok ?_ (by intro h; cases h)
    rw [next_over]
    apply Exists.intro; constructor
    · loader_run [hTile]
    · close_atd [hFull, hRow1, hTile]
  · obtain rfl : pc = 2407 := hpc
    pair_regs at hpr
    obtain ⟨hFull, hRow1, hTile⟩ := hpr
    loop_hyps hl
    loader_lits at hFull hRow1 hTile
    refine post_lands (d' := ⟨.elect 3, c, n, a, b⟩) Cert.Paths4.path_entry_298 rfl
      (by decide +kernel) Cert.Paths4.path_entry_298_ok ?_ (by intro h; cases h)
    rw [next_over]
    apply Exists.intro; constructor
    · loader_run [hTile]
    · close_atd [hFull, hRow1, hTile]

/-! ## The end of a round (pcs 2413 to 2418) -/

/-- The state at pc 2413, where the counter is incremented. -/
private def BackPre (Q : Params) (L : Launch) (g : Nat) (R0 : Nat → Option Value) (d : D)
    (t : TState) : Prop :=
  t.pc = 2413 ∧ t.sub = 0 ∧ t.acc = [] ∧ t.fault = none ∧ Frame R0 t ∧ LoopRegs Q L g d t

private theorem widen (x : W) : truncBits 32 x = (x.setWidth 32).setWidth 64 := by
  apply BitVec.eq_of_toNat_eq
  simp only [truncBits, BitVec.toNat_ofNat, BitVec.toNat_setWidth]

private theorem narrow (x : W) : (truncBits 32 x).setWidth 32 = x.setWidth 32 := by
  rw [widen, BitVec.setWidth_setWidth_of_le _ (by decide), BitVec.setWidth_eq]

private theorem eq_t32 {x y : W} (h : x.setWidth 32 = y.setWidth 32) :
    truncBits 32 x = truncBits 32 y :=
  (widen x).trans ((congrArg (BitVec.setWidth 64) h).trans (widen y).symm)

private theorem imm1_eq : truncBits 32 (BitVec.ofInt 64 1) = 1 := rfl
private theorem imm8_eq : truncBits 32 (BitVec.ofInt 64 8) = BitVec.ofNat 64 8 := rfl
private theorem imm32768_eq : truncBits 32 (BitVec.ofInt 64 32768) = BitVec.ofNat 64 32768 := rfl

private theorem sh3_succ (x : W) :
    truncBits 32 (truncBits 32 (sh3W x) + truncBits 32 (BitVec.ofInt 64 8)) =
      sh3W (truncBits 32 (x + 1)) := by
  rw [imm8_eq]
  apply BitVec.eq_of_toNat_eq
  have h1 : (1 : W).toNat = 1 := rfl
  simp only [sh3W, shlW, truncBits, BitVec.toNat_ofNat, BitVec.toNat_add, BitVec.toNat_shiftLeft,
    Nat.shiftLeft_eq, h1]
  have := x.isLt
  omega

private theorem sh15_succ (x : W) :
    truncBits 32 (truncBits 32 (sh15W x) + truncBits 32 (BitVec.ofInt 64 32768)) =
      sh15W (truncBits 32 (x + 1)) := by
  rw [imm32768_eq]
  apply BitVec.eq_of_toNat_eq
  have h1 : (1 : W).toNat = 1 := rfl
  simp only [sh15W, shlW, truncBits, BitVec.toNat_ofNat, BitVec.toNat_add, BitVec.toNat_shiftLeft,
    Nat.shiftLeft_eq, h1]
  have := x.isLt
  omega

private theorem stride_eq (s : Nat) :
    truncBits 32 (BitVec.ofNat 64 (s * 128 % 2 ^ 32)) = shlW (inW s) 7 := by
  apply BitVec.eq_of_toNat_eq
  simp only [shlW, inW, truncBits, BitVec.toNat_ofNat, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  omega

private theorem slab_succ (Q : Params) (L : Launch) (g : Nat) (x : W) :
    truncBits 32 (truncBits 32 (slabW Q L g x) +
      truncBits 32 (BitVec.ofNat 64 (Q.splits * 128 % 2 ^ 32))) =
      slabW Q L g (truncBits 32 (x + 1)) := by
  rw [stride_eq]
  have sh (v : W) : shlW v 7 = truncBits 32 (truncBits 32 v <<< 7) := rfl
  simp only [slabW, sh]
  apply eq_t32
  simp only [BitVec.setWidth_add _ _ (by decide : 32 ≤ 64), narrow,
    BitVec.setWidth_shiftLeft_of_le (by decide : 32 ≤ 64), madW,
    BitVec.setWidth_mul _ _ (by decide : 32 ≤ 64)]
  simp only [BitVec.shiftLeft_eq_mul_twoPow, BitVec.add_mul, BitVec.mul_add]
  simp
  ac_rfl

private theorem pred_ne (a b : W) :
    decide ((a.toNat : Int) ≠ (b.toNat : Int)) = decide (b ≠ a) := by
  apply decide_eq_decide.mpr
  constructor
  · intro h1 h2
    exact h1 (by rw [h2])
  · intro h1 h2
    exact h1 (BitVec.eq_of_toNat_eq (by exact_mod_cast h2)).symm

private abbrev continueReg : Nat := dstAt (Site.pc .endBar - 2) 0

private theorem continueReg_eq : continueReg = 25 := by kernel_rfl

/-- The counter increments of the round's tail (pcs 2413 to 2417). -/
private theorem run_back {Q : Params} {L : Launch} {g : Nat} {rr : Nat → Option Value}
    {cf : Option Bool} {c n : Value} (hwc : (wordOf c).isSome) (hwn : (wordOf n).isSome)
    (hC : rr 1905 = some c) (hN : rr 467 = some n)
    (h1904 : rr 1904 = some (.bits 32 (sh3W (bits c))))
    (h1903 : rr 1903 = some (.bits 32 (sh15W (bits c))))
    (h1902 : rr 1902 = some (.bits 32 (slabW Q L g (bits c))))
    (i466 : rr 466 = some (b32 (Q.splits * 128 % 2 ^ 32))) :
    ∃ t', execPath [] L g (Cert.Paths4.path_entry_300.take 5) ⟨2413, rr, cf, 0, [], none⟩ =
        some t' ∧
      t' = ⟨2418, toRegsOver
        [(continueReg, .pred (decide (truncBits 32 (bits c + 1) ≠ bits n))),
        (1902, .bits 32 (slabW Q L g (truncBits 32 (bits c + 1)))),
        (1903, .bits 32 (sh15W (truncBits 32 (bits c + 1)))),
        (1904, .bits 32 (sh3W (truncBits 32 (bits c + 1)))),
        (1905, .bits 32 (truncBits 32 (bits c + 1)))] rr, cf, 0, [], none⟩ := by
  rw [continueReg_eq]
  apply Exists.intro; constructor
  · change execPath [] L g _ ⟨2413, toRegsOver [] rr, cf, 0, [], none⟩ = _
    simp only [Cert.Paths4.path_entry_300, List.take_succ_cons, List.take_zero]
    pcc_unroll_run [bits_fold, ↓execInt_add_word (v := c) hwc, ↓readBits_wd (v := n) hwn, hC,
      hN, h1904, h1903, h1902, i466]
  · refine state_eq ?_
    simp only [List.cons.injEq, Prod.mk.injEq, true_and, and_true, Value.pred.injEq, imm1_eq,
      sh3_succ, sh15_succ, slab_succ]
    exact pred_ne _ _

private theorem back_run (hR : Entry Q L g R0) {d : D} {t : TState} (h : BackPre Q L g R0 d t) :
    ∃ t1, execPath [] L g Cert.Paths4.path_entry_300 t = some t1 ∧
      ((finishPair d 3).site = .endBar → AtD Q L g R0 (finishPair d 3) t1) ∧
      ((finishPair d 3).site = .poll → HeadPre Q L g R0 (finishPair d 3) t1) := by
  obtain ⟨pc, regs, cf, sub, acc, fault⟩ := t
  obtain ⟨hpc, hsub, hacc, hfl, hF, hl⟩ := h
  obtain rfl : pc = 2413 := hpc
  obtain rfl : sub = 0 := hsub
  obtain rfl : acc = [] := hacc
  obtain rfl : fault = none := hfl
  loop_hyps hl
  obtain ⟨-, i466, -⟩ := inputs (regs := regs) hR hF
  obtain ⟨_, h5, hs5⟩ := run_back (L := L) (g := g) (cf := cf) hwc hwn hC hN h1904 h1903 h1902
    i466
  rw [continueReg_eq] at hs5
  subst hs5
  have hfin : finishPair d 3 =
      { d with
        counter := Value.bits 32 (truncBits 32 (bits d.counter + 1))
        site := if truncBits 32 (bits d.counter + 1) = bits d.limit then .endBar else .poll } :=
    rfl
  rw [hfin]
  rw [← List.take_append_drop 5 Cert.Paths4.path_entry_300, execPath_append, h5,
    Option.bind_some]
  simp only [Cert.Paths4.path_entry_300, List.drop_succ_cons, List.drop_zero]
  by_cases hi : truncBits 32 (bits d.counter + 1) = bits d.limit
  · simp only [hi, ↓reduceIte]
    apply Exists.intro; refine ⟨?_, fun _ => ?_, fun h => absurd h (by decide)⟩
    · pcc_unroll_run [hi, ne_eq, not_true_eq_false, decide_false]
    · refine ⟨rfl, rfl, rfl, rfl, by loader_frame, trivial⟩
  · simp only [hi, ↓reduceIte]
    apply Exists.intro; refine ⟨?_, fun h => absurd h (by decide), fun _ => ?_⟩
    · pcc_unroll_run [hi, ne_eq, not_false_eq_true, decide_true]
    · close_atd [wordOf_bits, Option.isSome_some]

private theorem finish3 (hR : Entry Q L g R0) {d0 d : D} {e : Event} {u t0 : TState}
    {pre : List (Nat × Instr)} (hn : next L g d0 e = some (some (finishPair d 3)))
    (hplain : PlainPath pre = true) (htab : checkCodeTable kernel pre)
    (h0 : execPath [] L g pre u = some t0) (hb : BackPre Q L g R0 d t0) :
    Step.Post (LM) d0 e u := by
  obtain ⟨t1, h1, hend, hpoll⟩ := back_run hR hb
  have h01 : execPath [] L g (pre ++ Cert.Paths4.path_entry_300) u = some t1 := by
    rw [execPath_append, h0, Option.bind_some, h1]
  have hp1 : PlainPath (pre ++ Cert.Paths4.path_entry_300) = true := by
    simp only [PlainPath, List.all_append, Bool.and_eq_true]
    exact ⟨hplain, by decide +kernel⟩
  have ht1 := Step.checkCodeTable_append htab Cert.Paths4.path_entry_300_ok
  by_cases hi : truncBits 32 (bits d.counter + 1) = bits d.limit
  · have hs : (finishPair d 3).site = .endBar := by
      simp only [finishPair]; split <;> simp_all
    exact post_lands _ hn hp1 ht1 ⟨t1, h01, hend hs⟩ (by rw [inv, hs]; intro h; cases h)
  · have hs : (finishPair d 3).site = .poll := by
      simp only [finishPair]; split <;> simp_all
    obtain ⟨t2, h2, ha2⟩ := head_run (hpoll hs)
    have hd : { finishPair d 3 with site := .poll } = finishPair d 3 := by
      rw [← hs]
    rw [hd] at ha2
    exact post_lands2 _ _ hn hp1 (by decide +kernel) ht1 Cert.Paths4.path_entry_287_ok h01
      ⟨t2, h2, ha2⟩ (by rw [inv, hs]; intro h; cases h)

/-! ## Elections -/

private theorem step_elect0 (c n a b : Value) :
    (LM).StepAt ⟨.elect 0, c, n, a, b⟩ := by
  refine Step.stepAt_of_post Cert.Shard4.code_elect_24 rfl
    (guardOk_of' Cert.Shard4.code_elect_24) ?_
  intro t e u ha _ hf
  rw [tmpl_elect Cert.Shard4.code_elect_24 Cert.Shard4.code_elect_24 rfl
    (full_mask _ lane_lt)] at hf
  obtain ⟨inst, leader, rfl, hu⟩ := hf
  obtain rfl := Option.some.inj hu
  obtain ⟨pc, regs, cf, sub, acc, fault⟩ := t
  obtain ⟨hpc, hsub, hacc, hfl, hF, hl, hpr, -⟩ := ha
  obtain rfl : pc = 2388 := hpc
  obtain rfl : sub = 0 := hsub
  obtain rfl : acc = [] := hacc
  obtain rfl : fault = none := hfl
  dsimp only
  rw [next_setReg2_over, over_over]
  pair_regs at hpr
  obtain ⟨hFull, hA0, hRow0, hTile, hT98⟩ := hpr
  loop_hyps hl
  loader_lits at hFull hA0 hRow0 hTile hT98
  by_cases hld : laneOf L g = leader
  · refine post_here (d' := ⟨.copy 0 false, c, n, a, b⟩) (by simp [next, hld]) ?_
      (by intro h; cases h)
    close_atd [hFull, hA0, hRow0, hTile, hT98, hld]
  · have hb : (laneOf L g == leader) = false := by simpa using hld
    refine post_lands (d' := ⟨.warpBar 1, c, n, a, b⟩)
      ((2389, Cert.Shard4.instr_bulkCopy_12) ::
        (Cert.Paths4.path_entry_292 ++ [(2391, Cert.Shard4.instr_bulkCopy_13)]))
      (by simp [next, hld, finishPair]) (by decide +kernel)
      (Step.checkCodeTable_cons Cert.Shard4.code_bulkCopy_12
        (Step.checkCodeTable_append Cert.Paths4.path_entry_292_ok
          (Step.checkCodeTable_cons Cert.Shard4.code_bulkCopy_13 Step.checkCodeTable_nil))) ?_
      (by intro h; cases h)
    apply Exists.intro; constructor
    · loader_run [hb, hTile]
    · close_atd [hFull, hA0, hRow0, hTile, hT98]

private theorem step_elect1 (c n a b : Value) :
    (LM).StepAt ⟨.elect 1, c, n, a, b⟩ := by
  refine Step.stepAt_of_post Cert.Shard4.code_elect_25 rfl
    (guardOk_of' Cert.Shard4.code_elect_25) ?_
  intro t e u ha _ hf
  rw [tmpl_elect Cert.Shard4.code_elect_25 Cert.Shard4.code_elect_25 rfl
    (full_mask _ lane_lt)] at hf
  obtain ⟨inst, leader, rfl, hu⟩ := hf
  obtain rfl := Option.some.inj hu
  obtain ⟨pc, regs, cf, sub, acc, fault⟩ := t
  obtain ⟨hpc, hsub, hacc, hfl, hF, hl, hpr, -⟩ := ha
  obtain rfl : pc = 2393 := hpc
  obtain rfl : sub = 0 := hsub
  obtain rfl : acc = [] := hacc
  obtain rfl : fault = none := hfl
  dsimp only
  rw [next_setReg2_over, over_over]
  pair_regs at hpr
  obtain ⟨hFull, hA0, hRow0, hTile, hT98⟩ := hpr
  loop_hyps hl
  loader_lits at hFull hA0 hRow0 hTile hT98
  by_cases hld : laneOf L g = leader
  · refine post_here (d' := ⟨.copy 1 false, c, n, a, b⟩) (by simp [next, hld]) ?_
      (by intro h; cases h)
    close_atd [hFull, hA0, hRow0, hTile, hT98, hld]
  · have hb : (laneOf L g == leader) = false := by simpa using hld
    refine post_lands (d' := ⟨.page true, c, n, a, b⟩)
      ((2394, Cert.Shard4.instr_bulkCopy_14) ::
        (Cert.Paths4.path_entry_293 ++ (2396, Cert.Shard4.instr_bulkCopy_15) ::
          Cert.Paths4.path_entry_294))
      (by simp [next, hld, finishPair]) (by decide +kernel)
      (Step.checkCodeTable_cons Cert.Shard4.code_bulkCopy_14
        (Step.checkCodeTable_append Cert.Paths4.path_entry_293_ok
          (Step.checkCodeTable_cons Cert.Shard4.code_bulkCopy_15
            Cert.Paths4.path_entry_294_ok))) ?_
      (by intro h; cases h)
    apply Exists.intro; constructor
    · loader_run [hb, hTile, hA0]
    · close_atd [hFull, hTile, hA0]

private theorem step_elect2 (c n a b : Value) :
    (LM).StepAt ⟨.elect 2, c, n, a, b⟩ := by
  refine Step.stepAt_of_post Cert.Shard4.code_elect_26 rfl
    (guardOk_of' Cert.Shard4.code_elect_26) ?_
  intro t e u ha _ hf
  rw [tmpl_elect Cert.Shard4.code_elect_26 Cert.Shard4.code_elect_26 rfl
    (full_mask _ lane_lt)] at hf
  obtain ⟨inst, leader, rfl, hu⟩ := hf
  obtain rfl := Option.some.inj hu
  obtain ⟨pc, regs, cf, sub, acc, fault⟩ := t
  obtain ⟨hpc, hsub, hacc, hfl, hF, hl, hpr, hpre⟩ := ha
  obtain rfl : pc = 2403 := hpc
  obtain rfl : sub = 0 := hsub
  obtain rfl : acc = [] := hacc
  obtain rfl : fault = none := hfl
  dsimp only
  rw [next_setReg2_over, over_over]
  pair_regs at hpr hpre
  obtain ⟨hFull, hRow1, hTile⟩ := hpr
  loop_hyps hl
  loader_lits at hFull hRow1 hTile hpre
  by_cases hld : laneOf L g = leader
  · refine post_here (d' := ⟨.copy 2 false, c, n, a, b⟩) (by simp [next, hld]) ?_
      (by intro h; cases h)
    close_atd [hFull, hRow1, hTile, hpre, hld]
  · have hb : (laneOf L g == leader) = false := by simpa using hld
    refine post_lands (d' := ⟨.warpBar 3, c, n, a, b⟩)
      ((2404, Cert.Shard4.instr_bulkCopy_16) ::
        (Cert.Paths4.path_entry_297 ++ [(2406, Cert.Shard4.instr_bulkCopy_17)]))
      (by simp [next, hld, finishPair]) (by decide +kernel)
      (Step.checkCodeTable_cons Cert.Shard4.code_bulkCopy_16
        (Step.checkCodeTable_append Cert.Paths4.path_entry_297_ok
          (Step.checkCodeTable_cons Cert.Shard4.code_bulkCopy_17 Step.checkCodeTable_nil))) ?_
      (by intro h; cases h)
    apply Exists.intro; constructor
    · loader_run [hb, hTile]
    · close_atd [hFull, hRow1, hTile]

private theorem step_elect3 (hR : Entry Q L g R0) (c n a b : Value) :
    (LM).StepAt ⟨.elect 3, c, n, a, b⟩ := by
  refine Step.stepAt_of_post Cert.Shard4.code_elect_27 rfl
    (guardOk_of' Cert.Shard4.code_elect_27) ?_
  intro t e u ha _ hf
  rw [tmpl_elect Cert.Shard4.code_elect_27 Cert.Shard4.code_elect_27 rfl
    (full_mask _ lane_lt)] at hf
  obtain ⟨inst, leader, rfl, hu⟩ := hf
  obtain rfl := Option.some.inj hu
  obtain ⟨pc, regs, cf, sub, acc, fault⟩ := t
  obtain ⟨hpc, hsub, hacc, hfl, hF, hl, hpr, hpre⟩ := ha
  obtain rfl : pc = 2409 := hpc
  obtain rfl : sub = 0 := hsub
  obtain rfl : acc = [] := hacc
  obtain rfl : fault = none := hfl
  dsimp only
  rw [next_setReg2_over, over_over]
  pair_regs at hpr hpre
  obtain ⟨hFull, hRow1, hTile⟩ := hpr
  loop_hyps hl
  loader_lits at hFull hRow1 hTile hpre
  by_cases hld : laneOf L g = leader
  · refine post_here (d' := ⟨.copy 3 false, c, n, a, b⟩) (by simp [next, hld]) ?_
      (by intro h; cases h)
    close_atd [hFull, hRow1, hTile, hpre, hld]
  · have hb : (laneOf L g == leader) = false := by simpa using hld
    have hrun : ∃ t0, execPath [] L g ((2410, Cert.Shard4.instr_bulkCopy_18) ::
        (Cert.Paths4.path_entry_299 ++ [(2412, Cert.Shard4.instr_bulkCopy_19)]))
        ⟨2409 + 1, toRegsOver [(rElect 3, .pred (laneOf L g == leader)),
          (609, .bits 32 (BitVec.ofNat 64 leader))] regs, cf, 0, [], none⟩ = some t0 ∧
        BackPre Q L g R0 ⟨.elect 3, c, n, a, b⟩ t0 := by
      rw [rElect_3]
      apply Exists.intro; constructor
      · loader_run [hb, hTile]
      · refine ⟨rfl, rfl, rfl, rfl, frame_over (regs := regs) hF
          (by rw [loaderWrites_eq]; kernel_rfl), ?_⟩
        simp only [LoopRegs]
        loader_lits
        loader_vals [hC, hN, hwc, hwn, h20, h1904, h1903, h1902, h1950, h470, h583, h586, h588,
          h590]
    obtain ⟨t0, h0, hb0⟩ := hrun
    rw [rElect_3] at h0
    exact finish3 hR (by simp [next, hld]) (by decide +kernel)
      (Step.checkCodeTable_cons Cert.Shard4.code_bulkCopy_18
        (Step.checkCodeTable_append Cert.Paths4.path_entry_299_ok
          (Step.checkCodeTable_cons Cert.Shard4.code_bulkCopy_19 Step.checkCodeTable_nil)))
      h0 hb0

/-! ## Copies -/

private theorem step_copyF (p : Fin 4) (c n a b : Value) :
    (LM).StepAt ⟨.copy p false, c, n, a, b⟩ := by
  refine Step.stepAt_of_post (c_copy p false) (copy_local p false) (guardOk_of' (c_copy p false)) ?_
  intro t e u ha _ hf
  obtain ⟨-, rfl⟩ := copy_fires (copy_op p _) hf
  obtain ⟨pc, regs, cf, sub, acc, fault⟩ := t
  obtain ⟨hpc, hsub, hacc, hfl, hF, hl, hpr, hG, hD⟩ := ha
  obtain rfl : sub = 0 := hsub
  obtain rfl : acc = [] := hacc
  obtain rfl : fault = none := hfl
  loop_hyps hl
  fin_cases p
  · obtain rfl : pc = 2389 := hpc
    pair_regs at hpr
    obtain ⟨hFull, hA0, hRow0, hTile, hT98⟩ := hpr
    loader_lits at hFull hA0 hRow0 hTile hT98 hG hD
    refine post_lands (d' := ⟨.copy 0 true, c, n, a, b⟩) Cert.Paths4.path_entry_292 rfl
      (by decide +kernel) Cert.Paths4.path_entry_292_ok ?_ (by intro h; cases h)
    rw [next_over]
    apply Exists.intro; constructor
    · loader_run [hTile]
    · close_atd [hFull, hA0, hRow0, hTile, hT98, hG]
  · obtain rfl : pc = 2394 := hpc
    pair_regs at hpr
    obtain ⟨hFull, hA0, hRow0, hTile, hT98⟩ := hpr
    loader_lits at hFull hA0 hRow0 hTile hT98 hG hD
    refine post_lands (d' := ⟨.copy 1 true, c, n, a, b⟩) Cert.Paths4.path_entry_293 rfl
      (by decide +kernel) Cert.Paths4.path_entry_293_ok ?_ (by intro h; cases h)
    rw [next_over]
    apply Exists.intro; constructor
    · loader_run [hTile]
    · close_atd [hFull, hA0, hRow0, hTile, hT98, hG]
  · obtain rfl : pc = 2404 := hpc
    pair_regs at hpr
    obtain ⟨hFull, hRow1, hTile⟩ := hpr
    loader_lits at hFull hRow1 hTile hG hD
    refine post_lands (d' := ⟨.copy 2 true, c, n, a, b⟩) Cert.Paths4.path_entry_297 rfl
      (by decide +kernel) Cert.Paths4.path_entry_297_ok ?_ (by intro h; cases h)
    rw [next_over]
    apply Exists.intro; constructor
    · loader_run [hTile]
    · close_atd [hFull, hRow1, hTile, hG]
  · obtain rfl : pc = 2410 := hpc
    pair_regs at hpr
    obtain ⟨hFull, hRow1, hTile⟩ := hpr
    loader_lits at hFull hRow1 hTile hG hD
    refine post_lands (d' := ⟨.copy 3 true, c, n, a, b⟩) Cert.Paths4.path_entry_299 rfl
      (by decide +kernel) Cert.Paths4.path_entry_299_ok ?_ (by intro h; cases h)
    rw [next_over]
    apply Exists.intro; constructor
    · loader_run [hTile]
    · close_atd [hFull, hRow1, hTile, hG]

private theorem step_copyT (hR : Entry Q L g R0) (p : Fin 4) (c n a b : Value) :
    (LM).StepAt ⟨.copy p true, c, n, a, b⟩ := by
  refine Step.stepAt_of_post (c_copy p true) (copy_local p true) (guardOk_of' (c_copy p true)) ?_
  intro t e u ha _ hf
  obtain ⟨-, rfl⟩ := copy_fires (copy_op p _) hf
  obtain ⟨pc, regs, cf, sub, acc, fault⟩ := t
  obtain ⟨hpc, hsub, hacc, hfl, hF, hl, hpr, -⟩ := ha
  obtain rfl : sub = 0 := hsub
  obtain rfl : acc = [] := hacc
  obtain rfl : fault = none := hfl
  fin_cases p
  · obtain rfl : pc = 2391 := hpc
    exact post_here (d' := ⟨.warpBar 1, c, n, a, b⟩) rfl
      ⟨rfl, rfl, rfl, rfl, hF, hl, hpr⟩ (by intro h; cases h)
  · obtain rfl : pc = 2396 := hpc
    pair_regs at hpr
    obtain ⟨hFull, hA0, hRow0, hTile, hT98⟩ := hpr
    loop_hyps hl
    loader_lits at hFull hA0 hRow0 hTile hT98
    refine post_lands (d' := ⟨.page true, c, n, a, b⟩) Cert.Paths4.path_entry_294 rfl
      (by decide +kernel) Cert.Paths4.path_entry_294_ok ?_ (by intro h; cases h)
    rw [next_over]
    apply Exists.intro; constructor
    · loader_run [hA0]
    · close_atd [hFull, hTile, hA0]
  · obtain rfl : pc = 2406 := hpc
    exact post_here (d' := ⟨.warpBar 3, c, n, a, b⟩) rfl
      ⟨rfl, rfl, rfl, rfl, hF, hl, hpr⟩ (by intro h; cases h)
  · obtain rfl : pc = 2412 := hpc
    exact finish3 (d := ⟨.copy 3 true, c, n, a, b⟩) hR rfl (pre := []) rfl
      Step.checkCodeTable_nil rfl ⟨rfl, rfl, rfl, rfl, hF, hl⟩

end Steps

/-! ## The step obligation -/

/-- The inline obligation of a site is strict for every event. -/
private theorem stepFor_of_inline {Q : Params} {L : Launch} {g : Nat}
    {R0 : Nat → Option Value} {d : D} {e : Event}
    (h : (SiteMachine.toMode (machine Q L g R0) .inline).StepAt d) :
    (machine Q L g R0).StepFor d e :=
  fun ins ha hi hc hf => h.step ins ha hi hc hf

/-- **Every loader state meets the site-machine step obligation.** -/
theorem stepAt {Q : Params} {L : Launch} {m : Mem0} {g : Nat} {R0 : Nat → Option Value}
    (hp : Pre Q L m) (hR : Entry Q L g R0) (d : D) : (machine Q L g R0).StepAt d := by
  rcases d with ⟨s, c, n, a, b⟩
  cases s with
  | dec => exact step_dec (mode := .deferred) c n a b
  | first => exact step_first (mode := .deferred) hp c n a b
  | second => exact step_second (mode := .deferred) hp c n a b
  | beginBar => exact step_beginBar (mode := .deferred) hp hR c n a b (.inl rfl)
  | poll => exact step_poll (mode := .deferred) c n a b
  | readyBar => exact step_readyBar (mode := .deferred) c n a b
  | arrive => exact step_arrive (mode := .deferred) c n a b
  | page u =>
    cases u
    · exact step_page0 hR c n a b rfl
    · exact step_page1 hR c n a b rfl
  | warpBar p => exact step_warpBar (mode := .deferred) p c n a b
  | elect p =>
    fin_cases p
    · exact step_elect0 (mode := .deferred) c n a b
    · exact step_elect1 (mode := .deferred) c n a b
    · exact step_elect2 (mode := .deferred) c n a b
    · exact step_elect3 (mode := .deferred) hR c n a b
  | copy p s =>
    cases s
    · exact step_copyF (mode := .deferred) p c n a b
    · exact step_copyT (mode := .deferred) hR p c n a b
  | endBar => exact step_endBar (mode := .deferred) c n a b
  | inc => exact step_inc (mode := .deferred) c n a b
  | dispatch => exact step_dispatch (mode := .deferred) c n a b

/-- **Every loader step is strict** when the loop's counter and limit are words at the loop
test and the page words a read returns are words. -/
theorem stepFor {Q : Params} {L : Launch} {m : Mem0} {g : Nat} {R0 : Nat → Option Value}
    (hp : Pre Q L m) (hR : Entry Q L g R0) (d : D) (e : Event)
    (hw : d.site = .beginBar → (wordOf d.counter).isSome ∧ (wordOf d.limit).isSome)
    (hty : (∃ u, d.site = .page u) → PageTyped e) : (machine Q L g R0).StepFor d e := by
  rcases d with ⟨s, c, n, a, b⟩
  cases s with
  | dec => exact stepFor_of_inline (step_dec c n a b)
  | first => exact stepFor_of_inline (step_first hp c n a b)
  | second => exact stepFor_of_inline (step_second hp c n a b)
  | beginBar => exact stepFor_of_inline (step_beginBar hp hR c n a b (.inr (hw rfl)))
  | poll => exact stepFor_of_inline (step_poll c n a b)
  | readyBar => exact stepFor_of_inline (step_readyBar c n a b)
  | arrive => exact stepFor_of_inline (step_arrive c n a b)
  | page u =>
    cases u
    · have ht : PageTyped e := hty ⟨_, rfl⟩
      intro t u ins ha hi hc hf
      exact stepFor_of_post (Q := Q) (L := L) (g := g) (R0 := R0)
        (d := ⟨.page false, c, n, a, b⟩) (e := e) c_page0 (fun ha _ hf =>
        post_page0 (mode := .inline) hR c n a b (.inr ht) ha hf) ins ha hi hc hf
    · have ht : PageTyped e := hty ⟨_, rfl⟩
      intro t u ins ha hi hc hf
      exact stepFor_of_post (Q := Q) (L := L) (g := g) (R0 := R0)
        (d := ⟨.page true, c, n, a, b⟩) (e := e) c_page1 (fun ha _ hf =>
        post_page1 (mode := .inline) hR c n a b (.inr ht) ha hf) ins ha hi hc hf
  | warpBar p => exact stepFor_of_inline (step_warpBar p c n a b)
  | elect p =>
    fin_cases p
    · exact stepFor_of_inline (step_elect0 c n a b)
    · exact stepFor_of_inline (step_elect1 c n a b)
    · exact stepFor_of_inline (step_elect2 c n a b)
    · exact stepFor_of_inline (step_elect3 hR c n a b)
  | copy p s =>
    cases s
    · exact stepFor_of_inline (step_copyF p c n a b)
    · exact stepFor_of_inline (step_copyT hR p c n a b)
  | endBar => exact stepFor_of_inline (step_endBar c n a b)
  | inc => exact stepFor_of_inline (step_inc c n a b)
  | dispatch => exact stepFor_of_inline (step_dispatch c n a b)

/-- Site obligations are preserved when the entry register file is existential. -/
theorem stepAt_machineFor {Q : Params} {L : Launch} {m : Mem0} {g : Nat}
    {P : (Nat → Option Value) → Prop} (hp : Pre Q L m)
    (hEntry : ∀ R, P R → Entry Q L g R) (hP : ∃ R, P R) (d : D) :
    (machineFor Q L g P).StepAt d := by
  obtain ⟨R, hR⟩ := hP
  refine ⟨(stepAt hp (hEntry R hR) d).site, ?_⟩
  intro t e u ins ha hi hc hf
  obtain ⟨r, hr, hat⟩ := ha
  rcases (stepAt hp (hEntry r hr) d).step ins hat hi hc hf with
      (hn | ⟨d', t', hn, ht, hgood⟩) | ⟨hn, hd⟩
  · exact .inl (.inl hn)
  · refine .inl (.inr ⟨d', t', hn, ht, ?_⟩)
    rcases hgood with ⟨hat', hi'⟩ | hub
    · exact .inl ⟨⟨r, hr, hat'⟩, hi'⟩
    · exact .inr hub
  · exact .inr ⟨hn, hd⟩

/-- Strict steps are preserved when the entry register file is existential. -/
theorem stepFor_machineFor {Q : Params} {L : Launch} {m : Mem0} {g : Nat}
    {P : (Nat → Option Value) → Prop} (hp : Pre Q L m)
    (hEntry : ∀ R, P R → Entry Q L g R) (d : D) (e : Event)
    (hw : d.site = .beginBar → (wordOf d.counter).isSome ∧ (wordOf d.limit).isSome)
    (hty : (∃ u, d.site = .page u) → PageTyped e) : (machineFor Q L g P).StepFor d e := by
  intro t u ins ha hi hc hf
  obtain ⟨r, hr, hat⟩ := ha
  rcases stepFor hp (hEntry r hr) d e hw hty ins hat hi hc hf with
      (hn | ⟨d', t', hn, ht, hat', hi'⟩) | ⟨hn, hd⟩
  · exact .inl (.inl hn)
  · exact .inl (.inr ⟨d', t', hn, ht, ⟨r, hr, hat'⟩, hi'⟩)
  · exact .inr ⟨hn, hd⟩

/-! ## The hand-off to and from the dispatch -/

/-- **Entry hand-off**: a thread at the loader entry (pc 2344) with no pending access or fault
whose registers agree with `R0` outside `loaderWrites` is at the machine's initial state. -/
theorem atD_init {Q : Params} {L : Launch} {g : Nat} {R0 : Nat → Option Value} {t : TState}
    (hpc : t.pc = 2344) (hsub : t.sub = 0) (hacc : t.acc = []) (hf : t.fault = none)
    (hF : Frame R0 t) : (machine Q L g R0).AtD (machine Q L g R0).init t :=
  show AtD Q L g R0 init t from ⟨hpc, hsub, hacc, hf, hF, trivial⟩

/-- The entry hand-off for the register file the thread holds at pc 2344 (`R0 := t.regs`). -/
theorem atD_init_self {Q : Params} {L : Launch} {g : Nat} {t : TState} (hpc : t.pc = 2344)
    (hsub : t.sub = 0) (hacc : t.acc = []) (hf : t.fault = none) :
    (machine Q L g t.regs).AtD (machine Q L g t.regs).init t :=
  atD_init hpc hsub hacc hf fun _ _ => rfl

private theorem readResult_ne {e : Event} {f : Value → D} : readResult e f ≠ some none := by
  unfold readResult
  split
  · simp only [bind, pure]
    generalize Except.toOption _ = o
    cases o <;> simp
  · simp

/-- The machine stops following exactly at `.dispatch`. -/
theorem next_stop {L : Launch} {g : Nat} {d : D} {e : Event} (h : next L g d e = some none) :
    d.site = .dispatch := by
  obtain ⟨s, c, n, a, b⟩ := d
  cases s with
  | dispatch => rfl
  | first => exact absurd h readResult_ne
  | second => exact absurd h readResult_ne
  | page u => cases u <;> exact absurd h readResult_ne
  | poll => simp only [next] at h; split at h <;> simp_all
  | elect p => simp only [next] at h; split at h <;> (try split at h) <;> simp_all
  | copy p t => cases t <;> simp_all [next]
  | _ => simp_all [next]

/-- **Exit contract**: at `.dispatch` the thread is back at the dispatch head (pc 2337) with no
pending access or fault, and every register outside `loaderWrites` still holds its `R0` value. -/
theorem exit_contract {Q : Params} {L : Launch} {g : Nat} {R0 : Nat → Option Value} {d : D}
    {t : TState} (hd : d.site = .dispatch) (h : (machine Q L g R0).AtD d t) :
    t.pc = 2337 ∧ t.sub = 0 ∧ t.acc = [] ∧ t.fault = none ∧ Frame R0 t := by
  obtain ⟨hpc, hs, ha, hf, hF, -⟩ := (h : AtD Q L g R0 d t)
  refine ⟨by rw [hpc, hd]; rfl, by rw [hs, subOf, hd]; rfl, by rw [ha, accOf, hd]; rfl, hf, hF⟩

end
end PTX.Kernels.InklingRelDecode.Proof.Ref.Loader
