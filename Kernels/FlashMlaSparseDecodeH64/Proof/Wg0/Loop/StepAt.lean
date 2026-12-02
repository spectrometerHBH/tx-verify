-- SPDX-License-Identifier: Apache-2.0
module

import Kernels.FlashMlaSparseDecodeH64.Proof.Cert.Shard1
import Kernels.FlashMlaSparseDecodeH64.Proof.Cert.Shard2
import Kernels.FlashMlaSparseDecodeH64.Proof.Cert.Shard3

public import Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Control.SuccPc
public import Kernels.FlashMlaSparseDecodeH64.Proof.Lib.Static
public import Kernels.FlashMlaSparseDecodeH64.Proof.Lib.ControlPath
import Kernels.FlashMlaSparseDecodeH64.Proof.Lib.CertLookup
import Kernels.FlashMlaSparseDecodeH64.Proof.Cert.Shard0
import Lemmas.V5.SiteStep.Sync
import Lemmas.V5.Step.Combinators
import Lemmas.V5.Step.OutRun
import Kernels.FlashMlaSparseDecodeH64.Proof.Ref.Wg0V5

open scoped PTX.Kernels.FlashMlaSparseDecodeH64.Proof.CertLookup

open PTX.V5.Cert (codeTable_at codeSlice_at)

section

public section

/-! # Helpers for the control machine's step obligations

* `el0`: a site of one element is stepped at element 0 (at any other element the invariant is
  false and the obligation is void).
* `pollU`, `pld0U`/`pld1U`, `ostU`: the machine's polls, peer reads and P stores; the
  machine-independent one-step lemmas are in `Lemmas/Flow/CtlStepsU.lean` and
  `Proof/Lib/CtlSteps.lean`.
* Tactics `w0_site`, `w0_seg`, `w0_adv`, `w0_poll`. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Control
open PTX PTX.Proof

variable {P : Params} {L : Launch} {g : Nat} {w : BitVec 64}

/-- A site of one element: the obligation at element 0 is the obligation. -/
theorem el0 {d : D} (h1 : elems d.site = 1)
    (h : (sites P L g w).StepAt { d with el := 0 }) : (sites P L g w).StepAt d := by
  have key : (sites P L g w).inv d → d = { d with el := 0 } := by
    intro hi
    change d.el < elems d.site at hi
    cases d; simp only [D.mk.injEq]; simp_all
  exact ⟨fun hi => key hi ▸ h.site (by rw [← key hi]; exact hi),
    fun ins ht hi => key hi ▸ h.step ins (key hi ▸ ht) (key hi ▸ hi)⟩

/-- A site of two elements: the obligations at elements 0 and 1 are the obligation. -/
theorem el01 {d : D} (h2 : elems d.site = 2)
    (h0 : (sites P L g w).StepAt { d with el := 0 })
    (h1 : (sites P L g w).StepAt { d with el := 1 }) :
    (sites P L g w).StepAt d := by
  have key : (sites P L g w).inv d → d = { d with el := 0 } ∨ d = { d with el := 1 } := by
    intro hi
    change d.el < elems d.site at hi
    cases d; simp only [D.mk.injEq, and_true, true_and]; simp only [h2] at hi; omega
  refine ⟨fun hi => ?_, fun ins ht hi => ?_⟩
  · rcases key hi with he | he
    · exact he ▸ h0.site (by rw [← he]; exact hi)
    · exact he ▸ h1.site (by rw [← he]; exact hi)
  · rcases key hi with he | he
    · exact he ▸ h0.step ins (he ▸ ht) (he ▸ hi)
    · exact he ▸ h1.step ins (he ▸ ht) (he ▸ hi)

/-- A poll: on success the site `S`, else the poll again (its pc is the wait's). -/
theorem pollU {d : D} (S : Site) {r base pc : Nat} {off : Int} {par : Opnd} {acq : Bool}
    {sc : MbarScope} (hp : d.site.pc = pc)
    (hc : kernel.code[pc]? = some ⟨none, .mbarWait r base off par acq sc⟩)
    (hoff : r ∉ ctlLive pc)
    (hn : ∀ m q ok s, succ P L g w d ⟨d.site.pc, .wait m q ok acq s⟩ =
      some (some (if ok then { d with site := S } else d)))
    (he : d.el = 0) (hS : elems S = 1) (hd : elems d.site = 1)
    (segF : SegU kernel Assumptions.all L g (pc + 1) ((r, .pred false) :: facts P L g w d) pc
      (facts P L g w d))
    (segT : SegU kernel Assumptions.all L g (pc + 1) ((r, .pred true) :: facts P L g w d) S.pc
      (facts P L g w { d with site := S })) :
    (sites P L g w).StepAt d := by
  have ha : ∀ x : D, x.el = 0 → D.acc x = [] := fun x hx => by
    simp only [D.acc, hx, ↓reduceIte]
  refine waitSite (C := sites P L g w) (dst := fun ok => if ok then { d with site := S } else d)
    (facts := facts P L g w) (hp ▸ hc) trivial
    (by change _ ∉ (factsFrom _ _).map Prod.fst; rw [factsFrom_keys, hp]; exact hoff) hn ?_ ?_ ?_ ?_
  · intro t ht
    exact ⟨ht.1, ht.2.1.trans he, ht.2.2.1.trans (ha d he), ht.2.2.2⟩
  · intro ok t ht
    cases ok
    · exact ⟨ht.1, ht.2.1.trans he.symm, ht.2.2.1.trans (ha d he).symm, ht.2.2.2⟩
    · exact ⟨ht.1, ht.2.1.trans he.symm, ht.2.2.1.trans (ha { d with site := S } he).symm,
        ht.2.2.2⟩
  · intro ok
    cases ok
    · change d.el < elems d.site; omega
    · change d.el < elems S; omega
  · intro ok
    cases ok
    · change SegU _ _ _ _ (d.site.pc + 1) _ d.site.pc _; rw [hp]; exact segF
    · change SegU _ _ _ _ (d.site.pc + 1) _ S.pc _; rw [hp]; exact segT

set_option hygiene false in
/-- Open a one-element site's state `d` (hypothesis `hs` names its site) at element 0. -/
macro "w0_site" : tactic => `(tactic| (
  obtain ⟨s, el, a0, l0, l1, cnt, bi, vs, pv, sl, ps, vt⟩ := d
  dsimp only at hs; subst hs
  refine el0 rfl ?_))

set_option hygiene false in
/-- A control segment of warpgroup 0 between two states' facts. -/
macro "w0_seg" : tactic => `(tactic| (
  try dsimp only [sites, facts, Site.pc, Bool.not_true, Bool.not_false, ↓reduceIte]
  ctl_seg))

set_option hygiene false in
/-- An event that continues at the next instruction (`ev` proves it from `hf`). -/
macro "w0_adv " code:term:max " by " ev:tacticSeq : tactic => `(tactic| (
  refine advanceAtZeroSite (C := sites P L g w) (facts := facts P L g w)
    (fun _ _ => Iff.rfl) trivial $code rfl (fun hf => by $ev) (fun _ => rfl)
    rfl rfl rfl rfl (Nat.zero_lt_succ _) ?_))

set_option hygiene false in
/-- A poll at `cw` (branch `cb` on success, jump `cj` back) that goes on to the site `S`. -/
macro "w0_poll " S:term:max " via " cw:term:max ", " cb:term:max ", " cj:term:max : tactic =>
  `(tactic| (
  refine pollU $S (by rfl) $cw (by decide +kernel) (fun m q ok s => by cases ok <;> rfl) rfl rfl rfl
    (SegU.comp (branchLocal false $cb bra_rule noSegments.segFreePc)
      (branchU $cj))
    (SegU.comp (branchLocal true $cb bra_rule noSegments.segFreePc) ?_)
  w0_seg))

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Control


namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Control
open PTX PTX.Proof

variable {P : Params} {L : Launch} {g : Nat} {w : BitVec 64}

/-- The site after peer read `k`. -/
abbrev pldNext (k : Fin 8) : Site :=
  [.pld 1, .pld 2, .pld 3, .pld 4, .pld 5, .pld 6, .pld 7].getD k.val .mst

/-- The first element of a peer read: the value is kept as the accumulator. -/
theorem pld0U {d : D} {k : Fin 8} {a : MemAccess} {pc : Nat} (hsite : d.site = .pld k)
    (he : d.el = 0) (hp : d.site.pc = pc) (hc0 : kernel.code[pc]? = some ⟨none, .mem a⟩)
    (hl : (Op.mem a).isLocal = false) (hk : a.kind = .load) (hnc : a.nc = false)
    (hx : a.ext = .same) (hlen : a.regs.length = 2)
    (hoff : ∀ r ∈ ctlLive pc, r ∉ a.regs) :
    (sites P L g w).StepAt d := by
  refine vectorReadSite (C := sites P L g w) (facts := facts P L g w)
    (dok := fun v => { d with el := 1, a0 := v })
    (dbad := { d with el := 1, a0 := .bits 64 0 }) (fun _ _ => Iff.rfl) trivial
    (by rw [← hp] at hc0; exact hc0) hl hk hnc hx
    (fun x bs v hv => ?_) (fun x bs f hf => ?_) (fun _ v => ⟨rfl, ?_, ?_, rfl, ?_⟩) rfl
    (by rw [hp]; exact hoff) (fun h => absurd ?_ h)
  · simp only [succ, hsite, he, hv, ↓reduceIte]; rfl
  · simp only [succ, hsite, he, hf, ↓reduceIte]; rfl
  · show 1 = d.el + 1; rw [he]
  · show (if (1 : Nat) = 0 then [] else _) = (if d.el = 0 then [] else _) ++ [v]
    simp only [he, hsite, ↓reduceIte, one_ne_zero, List.nil_append]; rfl
  · show 1 < elems d.site; rw [hsite]; exact Nat.one_lt_two
  · show d.el + 1 < a.regs.length; rw [he, hlen]; decide

/-- The second element of a peer read: the pair is written to data registers and the machine
goes on to the site `S` by a segment. -/
theorem pld1U {d : D} {k : Fin 8} {a : MemAccess} {pc : Nat} (S : Site) (hsite : d.site = .pld k)
    (he : d.el = 1) (hp : d.site.pc = pc) (hc0 : kernel.code[pc]? = some ⟨none, .mem a⟩)
    (hl : (Op.mem a).isLocal = false) (hk : a.kind = .load) (hnc : a.nc = false)
    (hx : a.ext = .same) (hlen : a.regs.length = 2)
    (hS : pldNext k = S) (hoff : ∀ r ∈ ctlLive pc, r ∉ a.regs) (h1 : 0 < elems S)
    (seg : SegU kernel Assumptions.all L g (pc + 1) (facts P L g w d) S.pc
      (facts P L g w { d with el := 0, a0 := .pred false, site := S })) :
    (sites P L g w).StepAt d := by
  refine vectorReadSite (C := sites P L g w) (facts := facts P L g w)
    (dok := fun _ => { d with el := 0, a0 := .pred false, site := S })
    (dbad := { d with el := 0, a0 := .pred false, site := S }) (fun _ _ => Iff.rfl) trivial
    (by rw [← hp] at hc0; exact hc0)
    hl hk hnc hx (fun x bs v hv => ?_) (fun x bs f hf => ?_) (fun h => absurd h ?_) rfl
    (by rw [hp]; exact hoff) (fun _ _ => ⟨rfl, rfl, ?_, ?_⟩)
  · simp only [succ, hsite, he, one_ne_zero, ↓reduceIte, ← hS]
  · simp only [succ, hsite, he, one_ne_zero, ↓reduceIte, ← hS]
  · show ¬ d.el + 1 < a.regs.length; rw [he, hlen]; decide
  · exact h1
  · show SegU _ _ _ _ (d.site.pc + 1) _ S.pc _; rw [hp]; exact seg

/-- An element of a four-element vector store whose successor is `elemNext d 4 S`: the next
element, after the last the site `S` by a segment. -/
theorem vst4U {d : D} {a : MemAccess} (S : Site)
    (hacc : ∀ d' : D, d'.site = d.site → D.acc d' = []) (h4 : elems d.site = 4)
    (hc0 : kernel.code[d.site.pc]? = some ⟨none, .mem a⟩)
    (hl : (Op.mem a).isLocal = false) (hst : a.kind = .store) (hlen : a.srcs.length = 4)
    (hn : ∀ e, succ P L g w d e = some (some (elemNext d 4 S))) (h1 : 0 < elems S)
    (seg : SegU kernel Assumptions.all L g (d.site.pc + 1) (facts P L g w d) S.pc
      (facts P L g w { d with site := S, el := 0 })) :
    (sites P L g w).StepAt d := by
  refine vectorStoreSite (C := sites P L g w) (facts := facts P L g w) (dn := elemNext d 4 S)
    (fun _ _ => Iff.rfl) trivial hc0 hl hst hn (hacc d rfl)
    (fun hm => ?_) (fun hm => ?_)
  · rw [hlen] at hm
    have hm' : d.el + 1 < 4 := hm
    have he : elemNext d 4 S = { d with el := d.el + 1 } := by
      simp only [elemNext, hm', ↓reduceIte]
    rw [he]
    exact ⟨rfl, rfl, hacc { d with el := d.el + 1 } rfl, rfl,
      by show d.el + 1 < elems d.site; rw [h4]; exact hm'⟩
  · rw [hlen] at hm
    have hm' : ¬ d.el + 1 < 4 := hm
    have he : elemNext d 4 S = { d with site := S, el := 0 } := by
      simp only [elemNext, hm', ↓reduceIte]
    rw [he]
    exact ⟨rfl, rfl, h1, seg⟩

/-- An element of a P store (four elements): the next element, after the last the site `S`. -/
theorem ostU {d : D} {k : Fin 4} {a : MemAccess} {pc : Nat} (S : Site) (hsite : d.site = .ost k)
    (hp : d.site.pc = pc) (hc0 : kernel.code[pc]? = some ⟨none, .mem a⟩)
    (hl : (Op.mem a).isLocal = false) (hst : a.kind = .store) (hlen : a.srcs.length = 4)
    (hS : [Site.ost 1, .ost 2, .ost 3].getD k.val (afterOst d) = S) (h1 : 0 < elems S)
    (seg : SegU kernel Assumptions.all L g (pc + 1) (facts P L g w d) S.pc
      (facts P L g w { d with site := S, el := 0 })) :
    (sites P L g w).StepAt d :=
  vst4U S (fun d' h => by unfold D.acc; rw [h, hsite]; exact ite_self _) (by rw [hsite]; rfl)
    (hp ▸ hc0) hl hst hlen (fun e => by simp only [succ, hsite, ← hS]) h1 (hp ▸ seg)

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Control

end

section

public section

/-! # Warpgroup 0's obligations at the rescale arm and the proxy fence (pcs 711–1120)

The fence opening the arm (`rsf`), per 64-column chunk `c` the accumulator load, its wait, the
rescaled store and its wait (`rld c`, `rldw c`, `rst c`, `rstw c`), the closing fence (`rsfb`)
and the proxy fence before the softmax-ready arrival (`fpx`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Control
open PTX PTX.Proof

set_option maxRecDepth 100000

variable {P : Params} {L : Launch} {g : Nat} {w : BitVec 64}

theorem stepAt_rsf (d : D) (hs : d.site = .rsf) : (sites P L g w).StepAt d := by
  w0_site
  w0_adv Shard1.code_tc_9 by exact tcPlainContinues (.inl rfl) hf
  w0_seg

set_option hygiene false in
local macro "ld_at " pc:term:max code:term:max : tactic => `(tactic| (
  refine tcDiscardLoadSite (C := Control.sites P L g w) (facts := facts P L g w)
    (live := ctlLive $pc) (fun _ _ => Iff.rfl) trivial
    $code (fun _ h => by cases h) (noLdWait _) rfl
    (by decide +kernel) (fun _ _ => rfl) rfl rfl rfl rfl Nat.one_pos ?_
  w0_seg))

theorem stepAt_rld (d : D) (c : Fin 4) (hs : d.site = .rld c) : (sites P L g w).StepAt d := by
  w0_site
  fin_cases c
  · ld_at 716 Shard1.code_tc_10
  · ld_at 817 Shard1.code_tc_14
  · ld_at 918 Shard1.code_tc_18
  · ld_at 1019 Shard1.code_tc_22

set_option hygiene false in
local macro "wait_ld " code:term:max : tactic => `(tactic| (
  w0_adv $code by exact tcPlainContinues (.inr (.inr rfl)) hf
  w0_seg))

theorem stepAt_rldw (d : D) (c : Fin 4) (hs : d.site = .rldw c) : (sites P L g w).StepAt d := by
  w0_site
  fin_cases c
  · wait_ld Shard1.code_tc_11
  · wait_ld Shard1.code_tc_15
  · wait_ld Shard1.code_tc_19
  · wait_ld Shard1.code_tc_23

set_option hygiene false in
local macro "st_tc " code:term:max : tactic => `(tactic| (
  w0_adv $code by exact tcStoreContinues rfl hf
  w0_seg))

theorem stepAt_rst (d : D) (c : Fin 4) (hs : d.site = .rst c) : (sites P L g w).StepAt d := by
  w0_site
  fin_cases c
  · st_tc Shard1.code_tc_12
  · st_tc Shard1.code_tc_16
  · st_tc Shard1.code_tc_20
  · st_tc Shard2.code_tc_24

set_option hygiene false in
local macro "wait_st " code:term:max : tactic => `(tactic| (
  w0_adv $code by exact tcStoreWaitContinues hf
  w0_seg))

theorem stepAt_rstw (d : D) (c : Fin 4) (hs : d.site = .rstw c) : (sites P L g w).StepAt d := by
  w0_site
  fin_cases c
  · wait_st Shard1.code_tc_13
  · wait_st Shard1.code_tc_17
  · wait_st Shard1.code_tc_21
  · wait_st Shard2.code_tc_25

theorem stepAt_rsfb (d : D) (hs : d.site = .rsfb) : (sites P L g w).StepAt d := by
  w0_site
  w0_adv Shard2.code_tc_26 by exact tcPlainContinues (.inr (.inl rfl)) hf
  w0_seg

theorem stepAt_fpx (d : D) (hs : d.site = .fpx) : (sites P L g w).StepAt d := by
  w0_site
  w0_adv Shard2.code_fence_1 by
    exact Option.some.inj (V5.site_fence_proxy
      Shard2.code_fence_1 Shard2.code_fence_1 hf).2
  w0_seg

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Control

end

section

public section

/-! # Warpgroup 0's obligations at the peer exchange (pcs 403–572)

The eight 16-byte stores of the packed scores to the peer exchange buffer (`pst`; the peer-score
packs of `Assumptions.peerPack`, pcs 394–473, are local rules that `rulesFrame` covers, so the
segments between the stores are havoc segments), named barrier 10/11 (`bar1`), the eight
two-element peer reads (`pld`, element by element), the row-maximum store, barrier and read
(`mst`, `bar2`, `mld`) and the arrival that frees the valid-mask slot (`arrV`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Control
open PTX PTX.Proof

set_option maxRecDepth 100000

variable {P : Params} {L : Launch} {g : Nat} {w : BitVec 64}

set_option hygiene false in
local macro "st_at " code:term:max : tactic => `(tactic| (
  refine scalarStoreSite (C := sites P L g w) (facts := facts P L g w)
    (fun _ _ => Iff.rfl) trivial $code rfl rfl rfl (fun _ => rfl) rfl rfl rfl rfl Nat.one_pos ?_
  w0_seg))

/-- The eight stores to the peer exchange buffer. -/
theorem stepAt_pst (d : D) (k : Fin 8) (hs : d.site = .pst k) : (sites P L g w).StepAt d := by
  w0_site
  fin_cases k
  · st_at Shard0.code_store_0
  · st_at Shard0.code_store_1
  · st_at Shard0.code_store_2
  · st_at Shard0.code_store_3
  · st_at Shard0.code_store_4
  · st_at Shard0.code_store_5
  · st_at Shard0.code_store_6
  · st_at Shard0.code_store_7

theorem stepAt_bar1 (d : D) (hs : d.site = .bar1) : (sites P L g w).StepAt d := by
  w0_site
  w0_adv Shard0.code_bar_2 by exact barSyncNext hf
  w0_seg

set_option hygiene false in
local macro "rd0 " code:term:max : tactic => `(tactic| (
  exact pld0U rfl rfl (by rfl) $code rfl rfl rfl rfl rfl (by decide +kernel)))

set_option hygiene false in
local macro "rd1 " S:term:max code:term:max : tactic => `(tactic| (
  refine pld1U $S rfl rfl (by rfl) $code rfl rfl rfl rfl rfl rfl (by decide +kernel)
    (Nat.zero_lt_succ _) ?_
  w0_seg))

/-- The first elements of the eight peer reads. -/
theorem stepAt_pld_first (d : D) (k : Fin 8) (hs : d.site = .pld k) (he : d.el = 0) :
    (sites P L g w).StepAt d := by
  obtain ⟨s, el, a0, l0, l1, cnt, bi, vs, pv, sl, ps, vt⟩ := d
  dsimp only at hs he; subst hs he
  fin_cases k
  · rd0 Shard0.code_load_5
  · rd0 Shard0.code_load_6
  · rd0 Shard0.code_load_7
  · rd0 Shard0.code_load_8
  · rd0 Shard0.code_load_9
  · rd0 Shard0.code_load_10
  · rd0 Shard0.code_load_11
  · rd0 Shard1.code_load_12

/-- The second elements of the eight peer reads. -/
theorem stepAt_pld_second (d : D) (k : Fin 8) (hs : d.site = .pld k) (he : d.el = 1) :
    (sites P L g w).StepAt d := by
  obtain ⟨s, el, a0, l0, l1, cnt, bi, vs, pv, sl, ps, vt⟩ := d
  dsimp only at hs he; subst hs he
  fin_cases k
  · rd1 (.pld 1) Shard0.code_load_5
  · rd1 (.pld 2) Shard0.code_load_6
  · rd1 (.pld 3) Shard0.code_load_7
  · rd1 (.pld 4) Shard0.code_load_8
  · rd1 (.pld 5) Shard0.code_load_9
  · rd1 (.pld 6) Shard0.code_load_10
  · rd1 (.pld 7) Shard0.code_load_11
  · rd1 .mst Shard1.code_load_12

/-- The eight two-element peer reads. -/
theorem stepAt_pld (d : D) (k : Fin 8) (hs : d.site = .pld k) : (sites P L g w).StepAt d :=
  el01 (by rw [hs]; rfl) (stepAt_pld_first _ k hs rfl) (stepAt_pld_second _ k hs rfl)

theorem stepAt_mst (d : D) (hs : d.site = .mst) : (sites P L g w).StepAt d := by
  w0_site
  st_at Shard1.code_store_8

theorem stepAt_bar2 (d : D) (hs : d.site = .bar2) : (sites P L g w).StepAt d := by
  w0_site
  w0_adv Shard1.code_bar_3 by exact barSyncNext hf
  w0_seg

/-- The arrival that frees the valid-mask slot (no state register). -/
theorem stepAt_arrV (d : D) (hs : d.site = .arrV) : (sites P L g w).StepAt d := by
  w0_site
  w0_adv Shard1.code_mbarArrive_1 by exact mbarArriveContinues hf
  w0_seg

/-- The partner's row maximum: any payload continues to the vote. -/
theorem stepAt_mld (d : D) (hs : d.site = .mld) : (sites P L g w).StepAt d := by
  w0_site
  refine discardLoadSite (C := sites P L g w) (facts := facts P L g w)
    (fun _ _ => Iff.rfl) trivial Shard1.code_load_13 rfl rfl rfl rfl rfl rfl rfl rfl rfl
    (fun _ _ => rfl)
    Nat.one_pos (by
      change _ ∉ (factsFrom _ _).map Prod.fst; rw [factsFrom_keys]
      show _ ∉ ctlLive 572; decide +kernel) ?_
  w0_seg

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Control

end

section

public section

/-! # The staging pointers (pcs 104–145)

The eight generic staging pointers are formed exactly: the row words (pcs 104–109, 111–112,
`seg_ctl`), the `cvta.shared` of the base word (pc 110, `exec_cvtaShared_or`), the pointer
additions (pc 113 by a register, pcs 114, 118, …, 142 by an immediate via
`V5.Core.execLocal_add_genericSharedPtr`),
and the three certified instructions of each SW128 swizzle under `Assumptions.sharedBits`. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Control
open PTX PTX.Proof
open PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Word

set_option maxRecDepth 100000

variable {P : Params} {L : Launch} {m : Mem0} {g : Nat} {w : BitVec 64}

/-- The control facts at `pc` of the fields of `d`. -/
noncomputable abbrev vF (P : Params) (L : Launch) (g : Nat) (w : BitVec 64) (pc : Nat) (d : D) :
    List (Nat × Value) :=
  factsFrom (ctlLive pc) (valueOf P L g w d)

/-- A staging instruction sets its destination and preserves the other live registers. -/
theorem stageWrite {d : D} {pc dst : Nat} {op : Op}
    (hc : kernel.code[pc]? = some ⟨none, op⟩) (hl : op.isLocal = true)
    (hd : dst ∉ ctlLive pc) (hkeep : ∀ x ∈ ctlLive (pc + 1), x ∈ dst :: ctlLive pc)
    (hex : ∀ t, At t pc (vF P L g w pc d) →
      execLocalA Assumptions.all L g t op =
          .ok (PTX.next (setReg t dst (valueOf P L g w d dst))) ∨
        ∃ f, execLocalA Assumptions.all L g t op = .error f) :
    SegU kernel Assumptions.all L g pc (vF P L g w pc d) (pc + 1)
      (vF P L g w (pc + 1) d) := by
  intro t ht
  have hs := V5.Step.localStep_or_dead (L := L) (g := g) (A := Assumptions.all)
    hc ht.1 ht.2.2.2.1 hl
  rcases hex t ht with he | ⟨f, he⟩
  · rw [he] at hs
    have hu := At.set (v := valueOf P L g w d dst) ht (not_mem_factsFrom hd)
    refine .inl ⟨_, .single hs, At.mono hu (holds_of_pointwise fun r hr => ?_)⟩
    rcases List.mem_cons.mp (hkeep r hr) with rfl | hr'
    · exact holds_mem hu.2.2.2.2 List.mem_cons_self
    · exact holds_mem hu.2.2.2.2 (List.mem_cons_of_mem _ (mem_factsFrom hr'))
  · rw [he] at hs
    exact .inr hs

private theorem stagingPointer {t : TState} {dst src x : Nat}
    (hr : t.regs src = some (.bits 64 (BitVec.ofNat 64 x))) (hx : x < 2 ^ 32) :
    execLocalA Assumptions.all L g t (.addr (.cvta false (.shared .cta) 64 dst (.reg src))) =
        .ok (PTX.next (setReg t dst
          (.ptr 64 true (.shared (g / L.block) (g / L.block)) (BitVec.ofNat 64 x)))) ∨
      ∃ f, execLocalA Assumptions.all L g t
        (.addr (.cvta false (.shared .cta) 64 dst (.reg src))) = .error f := by
  rw [V5.Cert.execLocalA_of_noSeg_noRule noSegments.segFreeAt
    (localRule_none_addr t _)]
  by_cases hg : g < L.threads ∧ g / L.block < L.grid
  · exact .inl (V5.Core.execLocal_cvta_shared hr hx hg.1 hg.2)
  · refine .inr ⟨.badValue, ?_⟩
    rw [execLocal_cvta rfl, execCvta_shared]
    simp only [readSharedAddress, readValue, readReg, hr, V5.Core.exec_truncBits_64, bind,
      Except.bind, pure, Except.pure, or_true, and_true, hg,
      Bool.false_eq_true, ↓reduceIte, throw, throwThe, MonadExceptOf.throw]

set_option hygiene false in
/-- One pointer addition of the immediate `k` at `pc` (code lemma `c`) from register `r`. -/
macro "st_add " c:term:max r:term:max k:term:max : tactic => `(tactic| (
  refine stageWrite (d := d) (dst := $r) $c rfl
    (by decide +kernel)
    (by decide +kernel) fun t ht => .inl ?_
  obtain ⟨hpc, -, -, -, hR⟩ := ht
  rw [V5.Cert.execLocalA_of_noSeg_noRule noSegments.segFreeAt (fun a ha =>
    asms_localRule_int (by rw [hpc]; decide) (by rw [hpc]; decide)
      (by rw [hpc]; decide) (Assumptions.peerPackRule_of_none (by rw [hpc]; rfl)) a ha)]
  exact V5.Core.execLocal_add_genericSharedPtr (k := $k)
    (holds_mem hR (mem_factsFrom (by decide +kernel))) (by omega) (by decide) (by decide)))

private theorem stagingRule {L : Launch} {g : Nat} {t : TState} {i : IntInstr}
    (ha : t.pc ∉ paramAdds) (hp : t.pc ∉ prefetchTensorMapSites)
    (hs : Assumptions.sharedBitsSites.contains t.pc = true) :
    execLocalA Assumptions.all L g t (.int i) =
      let result := execInt L g t { i with srcs := i.srcs.map (Assumptions.sharedPtrBits t) }
      if Assumptions.sharedSwizzleXorSites.contains t.pc then
        result.map (Assumptions.keepSwizzleTag t i)
      else result := by
  rw [noSegments.exec]
  have hp' := paramPointers_localRule_none (L := L) (g := g) (op := .int i) ha hp
  have hi : Assumptions.idealArith.localRule L g t (.int i) = none :=
    Assumption.idealReal_localRule_none (fun f hf => by simp [Assumption.FloatForm.ofOp] at hf)
  have hq : Assumptions.approx.localRule L g t (.int i) = none :=
    Assumption.approxExact_localRule_none (fun f hf => by simp [Assumption.ApproxForm.ofOp] at hf)
  simp only [execLocalRule, Assumptions.all, List.findSome?_cons, hi, hq, Assumptions.mulBf16x2,
    Assumptions.cvtBf16x2, Assumptions.cvtUe8m0, Assumptions.lg2Exact, Assumptions.ncReadOnly,
    Assumption.ncReadOnly, Assumptions.storeDrain, hp', Assumptions.sharedBits, hs, ↓reduceIte]
  split_ifs <;> rfl

private theorem stagingShift {L : Launch} {g a src dst pc : Nat} {t : TState}
    (hpc : t.pc = pc) (ha : pc ∉ paramAdds) (hp : pc ∉ prefetchTensorMapSites)
    (hs : Assumptions.sharedBitsSites.contains pc = true)
    (hxpc : Assumptions.sharedSwizzleXorSites.contains pc = false) (hx : a < 2 ^ 32)
    (hr : t.regs src = some (shP L g a)) :
    execLocalA Assumptions.all L g t
      (.int ⟨.shr, .int .u 64, false, [some dst], [.reg src, .imm 3]⟩) =
      .ok (PTX.next (setReg t dst (.bits 64 (BitVec.ofNat 64 (a / 8))))) := by
  rw [stagingRule (hpc ▸ ha) (hpc ▸ hp) (hpc ▸ hs)]
  simp only [hpc, hxpc,
    Bool.false_eq_true, ↓reduceIte, List.map_cons, List.map_nil, Assumptions.sharedPtrBits,
    readReg, hr, shP]
  simp [execInt, DType.width, DType.kind?, readBits, bind, Except.bind, pure,
    Except.pure, V5.Core.truncBits_64, V5.Core.toNat_ofNat_lt (by omega : a < 2 ^ 64)]
  have he : (BitVec.ofNat 64 a) >>> 3 = BitVec.ofNat 64 (a / 8) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
    rw [Nat.mod_eq_of_lt (show a < 2 ^ 64 by omega),
      Nat.mod_eq_of_lt (show a / 8 < 2 ^ 64 by omega)]
  change PTX.next (setReg t dst (.bits 64 ((BitVec.ofNat 64 a) >>> 3))) = _
  rw [he]

private theorem stagingMask {L : Launch} {g a src dst pc : Nat} {t : TState}
    (hpc : t.pc = pc) (ha : pc ∉ paramAdds) (hp : pc ∉ prefetchTensorMapSites)
    (hs : pc ∉ Assumptions.sharedBitsSites)
    (hf : Assumptions.peerPack t.pc = none)
    (hr : t.regs src = some (.bits 64 (BitVec.ofNat 64 (a / 8)))) :
    execLocalA Assumptions.all L g t
      (.int ⟨.and, .int .b 64, false, [some dst], [.reg src, .imm 112]⟩) =
      .ok (PTX.next (setReg t dst (.bits 64 (BitVec.ofNat 64 (a / 8 &&& 112))))) := by
  rw [V5.Cert.execLocalA_of_noSeg_noRule noSegments.segFreeAt

    (asms_localRule_int (hpc ▸ ha) (hpc ▸ hp) (hpc ▸ hs) (Assumptions.peerPackRule_of_none hf))]
  rw [execLocal_int rfl]
  simp [execInt, DType.width, readBits, readReg, hr, bind, Except.bind, pure, Except.pure,
    V5.Core.truncBits_64]

private theorem stagingXor {L : Launch} {g a src mask dst pc : Nat} {t : TState}
    (hpc : t.pc = pc) (ha : pc ∉ paramAdds) (hp : pc ∉ prefetchTensorMapSites)
    (hs : Assumptions.sharedBitsSites.contains pc = true)
    (hxpc : Assumptions.sharedSwizzleXorSites.contains pc = true) (hx : a < 2 ^ 32)
    (hr : t.regs src = some (shP L g a))
    (hm : t.regs mask = some (.bits 64 (BitVec.ofNat 64 (a / 8 &&& 112)))) :
    execLocalA Assumptions.all L g t
      (.int ⟨.xor, .int .b 64, false, [some dst], [.reg mask, .reg src]⟩) =
      .ok (PTX.next (setReg t dst (shP L g ((a / 8 &&& 112) ^^^ a)))) := by
  rw [stagingRule (hpc ▸ ha) (hpc ▸ hp) (hpc ▸ hs)]
  simp only [hpc, hxpc,
    ↓reduceIte, List.map_cons, List.map_nil, Assumptions.sharedPtrBits, readReg, hr, hm, shP]
  simp [execInt, DType.width, readBits, readReg, hm, V5.Core.truncBits_64,
    V5.Core.toNat_ofNat_lt (by omega : a < 2 ^ 64), bind, Except.bind, pure, Except.pure,
    Assumptions.keepSwizzleTag, Except.map, hr, PTX.next, setReg]

private theorem swizzleSegment {P : Params} {L : Launch} {g : Nat} {w : BitVec 64} {d : D}
    {pc src sh mk dst a : Nat}
    (hc₀ : kernel.code[pc]? =
      some ⟨none, .int ⟨.shr, .int .u 64, false, [some sh], [.reg src, .imm 3]⟩⟩)
    (hc₁ : kernel.code[pc + 1]? =
      some ⟨none, .int ⟨.and, .int .b 64, false, [some mk], [.reg sh, .imm 112]⟩⟩)
    (hc₂ : kernel.code[pc + 2]? =
      some ⟨none, .int ⟨.xor, .int .b 64, false, [some dst], [.reg mk, .reg src]⟩⟩)
    (hrule₀ : pc ∉ paramAdds ∧ pc ∉ prefetchTensorMapSites ∧
      Assumptions.sharedBitsSites.contains pc = true ∧
      Assumptions.sharedSwizzleXorSites.contains pc = false)
    (hrule₁ : pc + 1 ∉ paramAdds ∧ pc + 1 ∉ prefetchTensorMapSites ∧
      pc + 1 ∉ Assumptions.sharedBitsSites ∧ Assumptions.peerPack (pc + 1) = none)
    (hrule₂ : pc + 2 ∉ paramAdds ∧ pc + 2 ∉ prefetchTensorMapSites ∧
      Assumptions.sharedBitsSites.contains (pc + 2) = true ∧
      Assumptions.sharedSwizzleXorSites.contains (pc + 2) = true)
    (hsrc : src ∈ ctlLive pc) (hs : src ≠ sh) (hm : src ≠ mk)
    (hv : valueOf P L g w d src = shP L g a) (ha : a < 2 ^ 32)
    (hv' : valueOf P L g w d dst = shP L g ((a / 8 &&& 112) ^^^ a))
    (hkeep : ∀ r ∈ ctlLive (pc + 3), r = dst ∨ r ∈ ctlLive pc ∧ r ≠ sh ∧ r ≠ mk) :
    Seg kernel Assumptions.all L g 3 pc (vF P L g w pc d) (pc + 3)
      (vF P L g w (pc + 3) d) := by
  intro t ht
  let v₁ : Value := .bits 64 (BitVec.ofNat 64 (a / 8))
  let v₂ : Value := .bits 64 (BitVec.ofNat 64 (a / 8 &&& 112))
  let v₃ : Value := shP L g ((a / 8 &&& 112) ^^^ a)
  let u₁ := PTX.next (setReg t sh v₁)
  let u₂ := PTX.next (setReg u₁ mk v₂)
  let u₃ := PTX.next (setReg u₂ dst v₃)
  have hp₁ : u₁.pc = pc + 1 := congrArg (· + 1) ht.1
  have hp₂ : u₂.pc = pc + 2 := congrArg (· + 1) hp₁
  have hp₃ : u₃.pc = pc + 3 := congrArg (· + 1) hp₂
  have hr : t.regs src = some (shP L g a) := hv ▸ holds_mem (atHolds ht) (mem_factsFrom hsrc)
  have h₁ := stagingShift (dst := sh) ht.1 hrule₀.1 hrule₀.2.1 hrule₀.2.2.1 hrule₀.2.2.2 ha hr
  have hh : u₁.regs sh = some v₁ := Function.update_self ..
  have h₂ := stagingMask (L := L) (g := g) (dst := mk) hp₁ hrule₁.1 hrule₁.2.1 hrule₁.2.2.1
    (hp₁ ▸ hrule₁.2.2.2) hh
  have h₃ := stagingXor (dst := dst) hp₂ hrule₂.1 hrule₂.2.1 hrule₂.2.2.1 hrule₂.2.2.2 ha
    (show u₂.regs src = some (shP L g a) by
      simp [u₂, u₁, PTX.next, setReg, Function.update, hs, hm, hr])
    (show u₂.regs mk = some v₂ from Function.update_self ..)
  have htbl := V5.Step.checkCodeTable_cons hc₀ (V5.Step.checkCodeTable_cons hc₁
    (V5.Step.checkCodeTable_cons hc₂ V5.Step.checkCodeTable_nil))
  have hf := ht.2.2.2.1
  have he := V5.Cert.execPath_step ht.1 (V5.Cert.execInstr_unguarded hf rfl h₁)
    (V5.Cert.execPath_step hp₁ (V5.Cert.execInstr_unguarded (show u₁.fault = none from hf) rfl h₂)
      (V5.Cert.execPath_step hp₂ (V5.Cert.execInstr_unguarded (show u₂.fault = none from hf) rfl h₃)
        (V5.Cert.execPath_nil _ _ _ u₃)))
  refine ⟨u₃, V5.Cert.runPath_generic htbl he, hp₃, ht.2.1, ht.2.2.1, hf, ?_⟩
  apply holds_of_pointwise
  intro r hr
  by_cases hd : r = dst
  · subst r
    rw [hv']
    exact Function.update_self ..
  · obtain ⟨hpc, hsh, hmk⟩ := (hkeep r hr).resolve_left hd
    have hval := holds_mem (atHolds ht) (mem_factsFrom hpc)
    simpa only [u₃, u₂, u₁, PTX.next, setReg, Function.update_of_ne hd, Function.update_of_ne hsh,
      Function.update_of_ne hmk] using hval


set_option hygiene false in
local macro "stage_chunk " pc:num p₁:num p₂:num : tactic =>
  `(tactic| (
    refine swizzleSegment (mla_code% $pc) (mla_code% $p₁) (mla_code% $p₂)
      ?_ ?_ ?_ ?_ ?_ ?_ rfl ha rfl ?_
    all_goals decide +kernel))

/-- The certified three-instruction swizzle of one staging address. -/
theorem stageSwizzle {P : Params} {L : Launch} {m : Mem0} {g : Nat} {w : BitVec 64}
    (hp : Pre P L m) (d : D) (k : Fin 8) :
    Seg kernel Assumptions.all L g 3 (115 + 4 * k.val) (vF P L g w (115 + 4 * k.val) d)
      (118 + 4 * k.val) (vF P L g w (118 + 4 * k.val) d) := by
  have ha := stP_lt hp g k.isLt
  fin_cases k
  · stage_chunk 115 116 117
  · stage_chunk 119 120 121
  · stage_chunk 123 124 125
  · stage_chunk 127 128 129
  · stage_chunk 131 132 133
  · stage_chunk 135 136 137
  · stage_chunk 139 140 141
  · stage_chunk 143 144 145

/-- **The staging stretch** (pcs 104–145): from the facts after `setmaxnreg` to the facts at
pc 146, the eight staging pointers among them. -/
theorem stageSeg (hp : Pre P L m) (d : D) :
    SegU kernel Assumptions.all L g 104 (vF P L g w 103 d) 146 (vF P L g w 146 d) := by
  have hs := sharedBase_lt hp
  have hq := stQuad_lt L g
  refine SegU.comp (b := 110) (G := vF P L g w 110 d) (by w0_seg) ?_
  refine SegU.comp (stageWrite (d := d) (dst := 3111)
    (codeTable_at Paths0.path_entry_35_ok (i := 6) rfl) rfl
    (by decide +kernel) (by decide +kernel) fun t ht => ?_) ?_
  · obtain ⟨hpc, -, -, -, hR⟩ := ht
    have hr := holds_mem hR (mem_factsFrom (r := 3110) (by decide +kernel))
    change t.regs 3110 = some (.bits 64 (zext (sbw L))) at hr
    rw [zext_sbw hp] at hr
    exact stagingPointer hr (by omega)
  refine SegU.comp (b := 113) (G := vF P L g w 113 d) (by w0_seg) ?_
  refine SegU.comp (stageWrite (d := d) (dst := 3113)
    (codeTable_at Paths0.path_entry_35_ok (i := 9) rfl) rfl
    (by decide +kernel) (by decide +kernel) fun t ht => .inl ?_) ?_
  · obtain ⟨hpc, -, -, -, hR⟩ := ht
    have hq' := holds_mem hR (mem_factsFrom (r := 3112) (by decide +kernel))
    change t.regs 3112 = some (.bits 64 (stQuad L g)) at hq'
    have hq'' : t.regs 3112 = some (.bits 64 (BitVec.ofNat 64 (stQuad L g).toNat)) := by
      rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]; exact hq'
    rw [V5.Cert.execLocalA_of_noSeg_noRule noSegments.segFreeAt
      (fun a ha => asms_localRule_int (by rw [hpc]; decide) (by rw [hpc]; decide)
        (by rw [hpc]; decide) (Assumptions.peerPackRule_of_none (by rw [hpc]; rfl)) a ha)]
    exact V5.Core.execLocal_add_genericSharedPtr_reg
      (holds_mem hR (mem_factsFrom (r := 3111) (by decide +kernel)))
      hq'' (by omega) (by omega)
  refine SegU.comp (b := 115) (G := vF P L g w 115 d) (by st_add
    (codeTable_at Paths0.path_entry_35_ok (i := 10) rfl) 3114 65536) ?_
  refine SegU.comp (b := 118) (G := vF P L g w 118 d)
    (SegU.of_seg (stageSwizzle hp d 0)) ?_
  refine SegU.comp (b := 119) (G := vF P L g w 119 d)
    (by st_add (codeTable_at Paths0.path_entry_35_ok (i := 14) rfl) 3117 65552) ?_
  refine SegU.comp (b := 122) (G := vF P L g w 122 d)
    (SegU.of_seg (stageSwizzle hp d 1)) ?_
  refine SegU.comp (b := 123) (G := vF P L g w 123 d)
    (by st_add (codeTable_at Paths0.path_entry_35_ok (i := 18) rfl) 3120 65568) ?_
  refine SegU.comp (b := 126) (G := vF P L g w 126 d)
    (SegU.of_seg (stageSwizzle hp d 2)) ?_
  refine SegU.comp (b := 127) (G := vF P L g w 127 d)
    (by st_add (codeTable_at Paths0.path_entry_35_ok (i := 22) rfl) 3123 65584) ?_
  refine SegU.comp (b := 130) (G := vF P L g w 130 d)
    (SegU.of_seg (stageSwizzle hp d 3)) ?_
  refine SegU.comp (b := 131) (G := vF P L g w 131 d)
    (by st_add (codeTable_at Paths0.path_entry_35_ok (i := 26) rfl) 3126 65600) ?_
  refine SegU.comp (b := 134) (G := vF P L g w 134 d)
    (SegU.of_seg (stageSwizzle hp d 4)) ?_
  refine SegU.comp (b := 135) (G := vF P L g w 135 d)
    (by st_add (codeTable_at Paths0.path_entry_35_ok (i := 30) rfl) 3129 65616) ?_
  refine SegU.comp (b := 138) (G := vF P L g w 138 d)
    (SegU.of_seg (stageSwizzle hp d 5)) ?_
  refine SegU.comp (b := 139) (G := vF P L g w 139 d)
    (by st_add (codeTable_at Paths0.path_entry_35_ok (i := 34) rfl) 3132 65632) ?_
  refine SegU.comp (b := 142) (G := vF P L g w 142 d)
    (SegU.of_seg (stageSwizzle hp d 6)) ?_
  refine SegU.comp (b := 143) (G := vF P L g w 143 d)
    (by st_add (codeTable_at Paths0.path_entry_35_ok (i := 38) rfl) 3135 65648) ?_
  exact SegU.of_seg (stageSwizzle hp d 7)

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Control

end

section

public section

/-! # Warpgroup 0's obligations in the set-up (pcs 103–255)

The `setmaxnreg` (`smr`), the sink's load (`sink`), the two `.nc` length loads (`lenA`, `lenB`),
the bulk-group wait (`bwait`) and the arrival on the last-store barrier (`arrL`). The branches on
the parameter pointers (pcs 149, 153, 165, 178), the batch test (160, to the end at 1836) and the
no-block test (207, to the epilogue) are crossed by naming the predicate's fact and splitting it;
the scalar `ld.param`s of control words are single steps (`seg_ldp`, under `Pre`); the `selp` of
`%r18` (pc 244) on the symbolic `w > 1` is `selp244`. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Control
open PTX PTX.Proof
open PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Word

set_option maxRecDepth 100000

variable {P : Params} {L : Launch} {m : Mem0} {g : Nat} {w : BitVec 64}

theorem fresh_live {rs : List Nat} {v : Nat → Value} {r : Nat} (h : r ∉ rs) :
    ∀ q ∈ factsFrom rs v, q.1 ≠ r := by
  intro q hq he
  obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hq
  exact h (he ▸ hs)

theorem elems_pos (s : Site) : 0 < elems s := by
  unfold elems; split <;> decide

theorem acc_nil {d : D} (h : d.el = 0) : D.acc d = [] := by
  unfold D.acc; simp only [h, ↓reduceIte]

theorem finish_el (d : D) : (finish w d).el = d.el := by
  unfold finish; split <;> rfl

theorem afterA_el (d : D) : (afterA P d).el = d.el := by
  unfold afterA; split <;> rfl

theorem afterSink_el (d : D) : (afterSink P L g w d).el = d.el := by
  unfold afterSink; split
  · exact finish_el d
  · split
    · exact afterA_el _
    · rfl

theorem afterSmr_el (d : D) : (afterSmr P L g w d).el = d.el := by
  unfold afterSmr; split
  · exact afterSink_el d
  · rfl

theorem loopEntry_el (d : D) : (loopEntry d).el = d.el := by
  unfold loopEntry; split <;> rfl

/-- An event that continues at the next instruction, to a state `dn` at element 0. -/
theorem adv0 {d dn : D} {op : Op} (hc : kernel.code[d.site.pc]? = some ⟨none, op⟩)
    (hl : op.isLocal = false)
    (ha : ∀ {t u e}, Fires d.site.pc (eventTmpl Assumptions.all L g t op) e (some u) →
      u = PTX.next t)
    (hn : ∀ e, succ P L g w d e = some (some dn)) (hd : d.el = 0) (hdn : dn.el = 0)
    (seg : SegU kernel Assumptions.all L g (d.site.pc + 1) (facts P L g w d) dn.site.pc
      (facts P L g w dn)) : (sites P L g w).StepAt d :=
  advanceAtZeroSite (C := sites P L g w) (facts := facts P L g w) (fun _ _ => Iff.rfl) trivial
    hc hl ha hn hd (acc_nil hd) hdn (acc_nil hdn)
    (show dn.el < elems dn.site by rw [hdn]; exact elems_pos _) seg

set_option hygiene false in
/-- To the branch at `pc` (code lemma `c`) on the predicate register `p` holding `x`; `h` fixes
the side. -/
macro "w0_br " pc:term:max c:term:max p:term:max x:term:max h:term:max dd:term:max :
    tactic => `(tactic| (
  refine SegU.comp (b := $pc) (G := vF P L g w $pc $dd) (by w0_seg) ?_
  refine segmentPick (r := $p) (x := .pred $x) (mem_factsFrom_eq (by decide +kernel) rfl) ?_
  refine SegU.comp (branchLocal _ $c bra_rule noSegments.segFreePc) ?_
  rw [$h:term]))

set_option hygiene false in
/-- Over the `ld.param` at the segment's start (code lemma `c`) of the field `(off, x, n)`. -/
macro "w0_ldp0 " c:term:max off:term:max x:term:max n:term:max : tactic => `(tactic| (
  refine SegU.comp (SegU.of_seg (seg_ldp (off := $off) (x := $x) (n := $n) hp $c (by decide)
    (by decide) (by decide) (by simp [p0fields]) (mem_factsFrom_eq (by decide +kernel) rfl)
    (fresh_live (by decide +kernel)))) ?_))

set_option hygiene false in
/-- To the `ld.param` at `pc` of the field `(off, x, n)` of `param_0`, and over it. -/
macro "w0_ldp " pc:term:max c:term:max off:term:max x:term:max n:term:max dd:term:max :
    tactic => `(tactic| (
  refine SegU.comp (b := $pc) (G := vF P L g w $pc $dd) (by w0_seg) ?_
  refine SegU.comp (SegU.of_seg (seg_ldp (off := $off) (x := $x) (n := $n) hp $c (by decide)
    (by decide) (by decide) (by simp [p0fields]) (mem_factsFrom_eq (by decide +kernel) rfl)
    (fresh_live (by decide +kernel)))) ?_))

/-- From the batch test's jump (pc 1836): warp 0 deallocates, the others return. -/
theorem finSeg (d : D) : SegU kernel Assumptions.all L g 1836 (vF P L g w 160 d)
    (finish w d).site.pc (facts P L g w (finish w d)) := by
  cases h : scmpi .ne .b w 0
  · rw [show finish w d = { d with site := .dealloc } by
      simp only [finish, h, Bool.false_eq_true, ↓reduceIte]]
    w0_br 1837 (mla_code% 1837) 129 (scmpi .ne .b w 0) h d
    w0_seg
  · rw [show finish w d = { d with site := .exit } by simp only [finish, h, ↓reduceIte]]
    w0_br 1837 (mla_code% 1837) 129 (scmpi .ne .b w 0) h d
    w0_seg

/-- After the first length (from pc 176): the second length's load, or its parameter and the bulk
wait. -/
theorem segA (hp : Pre P L m) (d : D) : SegU kernel Assumptions.all L g 176 (vF P L g w 176 d)
    (afterA P d).site.pc (facts P L g w (afterA P d)) := by
  w0_ldp0 (codeTable_at Paths0.path_entry_44_ok (i := 5) rfl) 144 (P.extraTopkLenBase.getD 0) 8
  cases h : eqz64 (pw8 (P.extraTopkLenBase.getD 0))
  · rw [show afterA P d = { d with site := .lenB } by
      simp only [afterA, h, Bool.false_eq_true, ↓reduceIte]]
    w0_br 178
      (codeTable_at Paths0.path_entry_44_ok (i := 7) rfl)
      73 (eqz64 (pw8 (P.extraTopkLenBase.getD 0))) h d
    w0_seg
  · rw [show afterA P d = { d with site := .bwait, l1 := pw P.extra_topk } by
      simp only [afterA, h, ↓reduceIte]]
    w0_br 178
      (codeTable_at Paths0.path_entry_44_ok (i := 7) rfl)
      73 (eqz64 (pw8 (P.extraTopkLenBase.getD 0))) h d
    w0_ldp 183 (codeTable_at Paths0.path_entry_47_ok (i := 0) rfl) 120 P.extra_topk 4 d
    w0_seg

/-- After the sink (pc 158): the batch test, then the first length's load or parameter. -/
theorem segSink (hp : Pre P L m) (d : D) : SegU kernel Assumptions.all L g 158
    (vF P L g w 158 d) (afterSink P L g w d).site.pc (facts P L g w (afterSink P L g w d)) := by
  w0_ldp 158 (codeTable_at Paths0.path_entry_39_ok (i := 0) rfl) 0 P.b 4 d
  cases h1 : scmp .ge .s (r2W L g) (pw P.b)
  · w0_br 160
    (codeTable_at Paths0.path_entry_39_ok (i := 2) rfl) 71 (scmp .ge .s (r2W L g) (pw P.b)) h1 d
    w0_ldp 163 (codeTable_at Paths0.path_entry_40_ok (i := 2) rfl) 80 (P.topkLenBase.getD 0) 8 d
    cases h2 : eqz64 (pw8 (P.topkLenBase.getD 0))
    · rw [show afterSink P L g w d = { d with site := .lenA } by
        simp only [afterSink, h1, h2, Bool.false_eq_true, ↓reduceIte]]
      w0_br 165
        (codeTable_at Paths0.path_entry_40_ok (i := 4) rfl)
        72 (eqz64 (pw8 (P.topkLenBase.getD 0))) h2 d
      w0_seg
    · rw [show afterSink P L g w d = afterA P { d with l0 := pw P.topk } by
        simp only [afterSink, h1, h2, Bool.false_eq_true, ↓reduceIte]]
      w0_br 165
        (codeTable_at Paths0.path_entry_40_ok (i := 4) rfl)
        72 (eqz64 (pw8 (P.topkLenBase.getD 0))) h2 d
      w0_ldp 170 (codeTable_at Paths0.path_entry_43_ok (i := 0) rfl) 40 P.topk 4 d
      exact SegU.comp (b := 176) (G := vF P L g w 176 { d with l0 := pw P.topk }) (by w0_seg)
        (segA hp { d with l0 := pw P.topk })
  · rw [show afterSink P L g w d = finish w d by simp only [afterSink, h1, ↓reduceIte]]
    w0_br 160
      (codeTable_at Paths0.path_entry_39_ok (i := 2) rfl) 71 (scmp .ge .s (r2W L g) (pw P.b)) h1 d
    exact finSeg d

/-- After `setmaxnreg` (pc 104): the sink's pointer and head tests. -/
theorem segSmr (hp : Pre P L m) (d : D) :
    SegU kernel Assumptions.all L g 104 (vF P L g w 103 d) (afterSmr P L g w d).site.pc
      (facts P L g w (afterSmr P L g w d)) := by
  refine SegU.comp (stageSeg hp d) ?_
  w0_ldp 147 (codeTable_at Paths0.path_entry_35_ok (i := 43) rfl) 88 (P.sinkBase.getD 0) 8 d
  cases h1 : eqz64 (pw8 (P.sinkBase.getD 0))
  · w0_br 149
    (codeTable_at Paths0.path_entry_35_ok (i := 45) rfl) 69 (eqz64 (pw8 (P.sinkBase.getD 0))) h1 d
    w0_ldp 151 (codeTable_at Paths0.path_entry_36_ok (i := 1) rfl) 8 64 4 d
    cases h2 : scmp .ge .s (r10W L g) (pw 64)
    · rw [show afterSmr P L g w d = { d with site := .sink } by
        simp only [afterSmr, h1, h2, Bool.or_false, Bool.false_eq_true, ↓reduceIte]]
      w0_br 153
        (codeTable_at Paths0.path_entry_36_ok (i := 3) rfl) 70 (scmp .ge .s (r10W L g) (pw 64)) h2 d
      w0_seg
    · rw [show afterSmr P L g w d = afterSink P L g w d by
        simp only [afterSmr, h1, h2, Bool.or_true, ↓reduceIte]]
      w0_br 153
        (codeTable_at Paths0.path_entry_36_ok (i := 3) rfl) 70 (scmp .ge .s (r10W L g) (pw 64)) h2 d
      exact SegU.comp (b := 158) (G := vF P L g w 158 d) (by w0_seg) (segSink hp d)
  · rw [show afterSmr P L g w d = afterSink P L g w d by
      simp only [afterSmr, h1, Bool.true_or, ↓reduceIte]]
    w0_br 149
      (codeTable_at Paths0.path_entry_35_ok (i := 45) rfl) 69 (eqz64 (pw8 (P.sinkBase.getD 0))) h1 d
    exact SegU.comp (b := 158) (G := vF P L g w 158 d) (by w0_seg) (segSink hp d)

/-- The exact local step at the prologue's selection of the warp word offset. -/
theorem selp244 (c : Bool) {F : List (Nat × Value)} (hp : (75, Value.pred c) ∈ F)
    (hd : ∀ q ∈ F, q.1 ≠ 476) :
    Seg kernel Assumptions.all L g 1 244 F 245 ((476, w32 (sel c (i32 4) (i32 0))) :: F) := by
  intro t ht
  have hc : kernel.code[t.pc]? = some ⟨none, .int
      ⟨.selp, .int .b 32, false, [some 476], [.imm 4, .imm 0, .reg 75]⟩⟩ := by
    rw [ht.1]
    exact codeTable_at Paths0.path_entry_51_ok (i := 36) rfl
  have hr := holds_mem ht.2.2.2.2 hp
  have he := V5.Step.execLocal_selp_of
    (L := L) (g := g) (ty := .int .b 32) (d := 476) (a := .imm 4) (b := .imm 0)
    (va := w32 (i32 4)) (vb := w32 (i32 0)) hr rfl rfl rfl rfl
  have hv : (if c then w32 (i32 4) else w32 (i32 0)) = w32 (sel c (i32 4) (i32 0)) := by
    cases c <;> rfl
  rw [hv] at he
  have hL : ∀ a ∈ Assumptions.all, a.localRule L g t (.int
      ⟨.selp, .int .b 32, false, [some 476], [.imm 4, .imm 0, .reg 75]⟩) = none :=
    fun a ha => asms_localRule_int
      (by rw [ht.1]; decide) (by rw [ht.1]; decide) (by rw [ht.1]; decide)
      (Assumptions.peerPackRule_of_none (by rw [ht.1]; rfl)) a ha
  have he' : execLocalA Assumptions.all L g t (.int
      ⟨.selp, .int .b 32, false, [some 476], [.imm 4, .imm 0, .reg 75]⟩) =
      .ok (PTX.next (setReg t 476 (w32 (sel c (i32 4) (i32 0))))) := by
    rw [V5.Core.execLocalA_of_noSeg_noRule noSegments.segFreeAt hL]
    exact he
  have ho := V5.Core.out_tau ht.2.2.2.1 hc rfl rfl he'
  exact ⟨_, by simp only [V5.Core.run, V5.Core.tauStep, ho, Option.bind_some], At.set ht hd⟩

private noncomputable abbrev loopStartFacts (d : D) : List (Nat × Value) :=
  (2954, w32 (parW (i16 0))) :: (2953, w32 (i32 0)) ::
    factsFrom (((ctlLive 207).erase 2954).erase 2953) (valueOf P L g w d)

/-- Decode the no-block test and establish both zero-valued ring registers. -/
private theorem segLoopStart (d : D) : SegU kernel Assumptions.all L g 201 (vF P L g w 200 d)
    207 (loopStartFacts (P := P) (L := L) (g := g) (w := w) d) := by
  w0_seg

private noncomputable abbrev emptyLoopFacts (d : D) : List (Nat × Value) :=
  (2954, w32 (parW (i16 0))) :: (2953, w32 (i32 0)) ::
    factsFrom (((ctlLive 1154).erase 2954).erase 2953) (valueOf P L g w d)

private theorem emptyLoopValues (d : D) {r : Nat} (hr : r ∈ ctlLive 1154)
    (hs : r ≠ 2953) (hp : r ≠ 2954) :
    valueOf P L g w { d with site := .ebar0, sl := i32 0, ps := i16 0 } r =
      valueOf P L g w d r := by
  change r ∈ [459, 460, 463, 465, 469, 471, 472, 1725, 1726, 2953, 2954, 2991, 2992, 2993,
    2994, 2995, 2996, 2997, 2998, 2999, 3001] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first
    | exact (hs rfl).elim
    | exact (hp rfl).elim
    | simp only [valueOf, values, valuesLen, valuesLoop, List.cons_append,
        List.nil_append, List.lookup_cons, Regs.w0VoteFalse, Regs.w0NoBlock, Regs.w0FirstBlock,
        Regs.w0MoreBlocks, Regs.w0ScoreFlip, Regs.w0LastVSlot, Nat.reduceBEq]

/-- Enter the epilogue directly when the tile has no blocks. -/
private theorem segLoopEmpty (d : D) : SegU kernel Assumptions.all L g 1150
    (loopStartFacts (P := P) (L := L) (g := g) (w := w) d)
    1154 (facts P L g w { d with site := .ebar0, sl := i32 0, ps := i16 0 }) := by
  have hpath : SegU kernel Assumptions.all L g 1150
      (loopStartFacts (P := P) (L := L) (g := g) (w := w) d)
      1154 (emptyLoopFacts (P := P) (L := L) (g := g) (w := w) d) := by
    w0_seg
  intro t ht
  rcases hpath t ht with ⟨u, hr, hu⟩ | hd
  · refine .inl ⟨u, hr, hu.mono ?_⟩
    apply holds_of_pointwise
    intro r hm
    have hF := hu.2.2.2.2
    by_cases hs : r = 2953
    · subst r
      exact hF.2.1
    by_cases hp : r = 2954
    · subst r
      exact hF.1
    rw [emptyLoopValues (P := P) (L := L) (g := g) (w := w) d hm hs hp]
    have hmem : r ∈ ((ctlLive 1154).erase 2954).erase 2953 :=
      (List.mem_erase_of_ne hs).mpr ((List.mem_erase_of_ne hp).mpr hm)
    exact holds_mem hF.2.2 (mem_factsFrom hmem)
  · exact .inr hd

/-- After the last-store arrival (pc 201): the no-block test, then the epilogue or the first
block with the rings at zero. -/
theorem segLoop (d : D) : SegU kernel Assumptions.all L g 201 (vF P L g w 200 d)
    (loopEntry d).site.pc (facts P L g w (loopEntry d)) := by
  refine SegU.comp (segLoopStart (P := P) (g := g) (w := w) d) ?_
  refine segmentPick (r := 74) (x := .pred (scmpi .lt .s (r15 d.l0 d.l1) 64))
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (mem_factsFrom_eq (by decide +kernel) rfl))) ?_
  refine SegU.comp (branchLocal _
    (codeTable_at Paths0.path_entry_50_ok (i := 6) rfl) bra_rule noSegments.segFreePc) ?_
  cases h : scmpi .lt .s (r15 d.l0 d.l1) 64
  · simp only [loopEntry, h, Bool.false_eq_true, ↓reduceIte]
    let entry : D := ⟨.bar0, d.el, d.a0, d.l0, d.l1, sub32 (i32 1) (nblk d.l0 d.l1),
      i32 1, i32 0, i16 0, i32 0, i16 0, d.vt⟩
    refine SegU.comp (b := 222) (G := (956, w32 (shl (r8W L g) 4)) ::
      (961, w32 (sbw L)) :: factsFrom (((ctlLive 222).erase 956).erase 961)
        (valueOf P L g w d)) (by w0_seg) ?_
    refine SegU.comp (b := 236) (G := vF P L g w 236 d) (by w0_seg) ?_
    refine SegU.comp (b := 244) (G := vF P L g w 244 entry) (by w0_seg) ?_
    refine SegU.comp (SegU.of_seg (selp244 (F := vF P L g w 244 entry) (scmpi .gt .s w 1)
      (mem_factsFrom_eq (by decide +kernel) rfl) (fresh_live (by decide +kernel)))) ?_
    w0_seg
  · simp only [loopEntry, h, ↓reduceIte]
    exact segLoopEmpty d

/-! ### The set-up sites -/

theorem stepAt_smr (hp : Pre P L m) (d : D) (hs : d.site = .smr) :
    (sites P L g w).StepAt d := by
  w0_site
  exact adv0 Wg0V5.acquireCode rfl Wg0V5.acquireNext (fun _ => rfl) rfl
    (afterSmr_el ⟨.smr, 0, a0, l0, l1, cnt, bi, vs, pv, sl, ps, vt⟩)
    (segSmr hp ⟨.smr, 0, a0, l0, l1, cnt, bi, vs, pv, sl, ps, vt⟩)

/-- A noncoherent sink read keeps the control facts and follows the setup continuation. -/
private theorem sinkSiteStep (hp : Pre P L m) (d : D) (hs : d.site = .sink) :
    (sites P L g w).StepAt d where
  site := by
    intro _
    have hpc : (sites P L g w).pc d = 156 := congrArg Site.pc hs
    refine ⟨Shard0.instr_load_1, ?_, rfl, trivial⟩
    rw [hpc]
    exact Shard0.code_load_1
  step := by
    intro t e u ins hat hi hc hf
    have hp156 : (sites P L g w).pc d = 156 := congrArg Site.pc hs
    rw [hp156] at hc
    have hcode : kernel.code[156]? = some Shard0.instr_load_1 := Shard0.code_load_1
    obtain rfl := Option.some.inj (hc.symm.trans hcode)
    obtain ⟨x, bs, rfl, rfl⟩ := ncFiring rfl rfl rfl rfl rfl rfl hf
    let dn := afterSink P L g w d
    have hn : (sites P L g w).next d ⟨(sites P L g w).pc d, .nc x bs⟩ =
        some (some dn) := by
      change succ P L g w d _ = _
      simp only [succ, hs, dn, dataRd]
    obtain ⟨hpc, hsub, ha, hfl, hF⟩ := hat
    have hzero : d.el = 0 := by
      have hd : d.el < elems d.site := hi
      rw [hs] at hd
      exact Nat.lt_one_iff.mp hd
    have ht0 : t.sub = 0 := hsub.trans hzero
    have hta : t.acc = [] := ha.trans (acc_nil hzero)
    have hel : dn.el = 0 := (afterSink_el d).trans hzero
    refine .inl (.inr ⟨dn, ?_⟩)
    cases hv : rebuild 3 bs with
    | error f =>
      exact ⟨_, hn, .refl, .inr ⟨f, V5.Step.out_fault (by simp [afterLoad, hv])⟩⟩
    | ok v =>
      change ∃ t', _ ∧ Relation.ReflTransGen (Tau kernel Assumptions.all L g)
        (afterLoad t [932] bs) t' ∧ _
      rw [V5.Core.afterLoad_ok ht0 hta hv]
      have hpath : SegU kernel Assumptions.all L g (d.site.pc + 1) (facts P L g w d)
          dn.site.pc (facts P L g w dn) := by
        refine SegU.comp (b := 158) (G := vF P L g w 158 d) ?_ (segSink hp d)
        have hd : d.el = 0 := hzero
        obtain ⟨s, el, a0, l0, l1, cnt, bi, vs, pv, sl, ps, vt⟩ := d
        dsimp only at hs hd
        subst s el
        w0_seg
      have hoff := fresh_live (rs := ctlLive 156) (r := 932)
        (v := valueOf P L g w d) (by decide +kernel)
      have hd := congrArg Site.pc hs
      have hf' : Holds (setReg t 932 v).regs (facts P L g w d) := by
        apply holds_update hF
        change ∀ q ∈ factsFrom (ctlLive d.site.pc) (valueOf P L g w d), _
        rw [hd]
        exact hoff
      rcases hpath { setReg t 932 v with pc := t.pc + 1, sub := 0, acc := [] }
          ⟨congrArg (· + 1) hpc, rfl, rfl, hfl, hf'⟩ with
        ⟨s, hl, hpc', hsub', ha', hf', hF'⟩ | ⟨s, f, hl, hf'⟩
      · refine ⟨s, hn, hl, .inl ⟨⟨hpc', hsub'.trans hel.symm, ha'.trans (acc_nil hel).symm,
          hf', hF'⟩, ?_⟩⟩
        show dn.el < elems dn.site
        rw [hel]
        exact elems_pos _
      · exact ⟨s, hn, hl, .inr ⟨f, hf'⟩⟩

theorem stepAt_sink (hp : Pre P L m) (d : D) (hs : d.site = .sink) :
    (sites P L g w).StepAt d :=
  sinkSiteStep hp d hs

theorem stepAt_lenB (d : D) (hs : d.site = .lenB) : (sites P L g w).StepAt d := by
  w0_site
  refine wordLoadSite (C := sites P L g w) (facts := facts P L g w)
    (f := fun x => ⟨.bwait, 0, a0, l0, x, cnt, bi, vs, pv, sl, ps, vt⟩)
    (fun _ _ => Iff.rfl) trivial Shard0.code_load_3
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (fun _ _ => rfl)
    (fresh_live (rs := ctlLive 181) (by decide +kernel))
    (fun _ => rfl) (fun _ => rfl) (fun _ => Nat.one_pos) (fun x => ?_)
  refine SegU.comp (branchU (codeTable_at Paths0.path_entry_46_ok (i := 0) rfl)) ?_
  w0_seg

theorem stepAt_bwait (d : D) (hs : d.site = .bwait) : (sites P L g w).StepAt d := by
  w0_site
  w0_adv Wg0V5.waitCode by exact Wg0V5.waitNext hf
  let d0 : D := ⟨.bwait, 0, a0, l0, l1, cnt, bi, vs, pv, sl, ps, vt⟩
  change SegU kernel Assumptions.all L g 199 (vF P L g w 198 d0) 200 (vF P L g w 200 d0)
  refine SegU.of_seg (n := 1) ?_
  intro t ht
  have hr : t.regs 940 = some (w32 (sbw L)) :=
    holds_mem ht.2.2.2.2 (mem_factsFrom (show 940 ∈ ctlLive 198 by decide +kernel))
  have hrw := Wg0V5.arriveSetup (L := L) (g := g) ht.1 ht.2.2.2.1 hr
  have hs' := At.set (v := w32 (addi (sbw L) 222768)) ht
    (not_mem_factsFrom (show 938 ∉ ctlLive 198 by decide +kernel))
  refine ⟨_, hrw, hs'.mono (holds_of_pointwise fun r hmem => ?_)⟩
  have hkeep : ∀ r ∈ ctlLive 200, r ∈ 938 :: ctlLive 198 := by decide +kernel
  rcases List.mem_cons.mp (hkeep r hmem) with rfl | h
  · exact hs'.2.2.2.2.1
  · exact holds_mem hs'.2.2.2.2 (List.mem_cons_of_mem _ (mem_factsFrom h))

theorem stepAt_arrL (d : D) (hs : d.site = .arrL) : (sites P L g w).StepAt d := by
  w0_site
  exact adv0 Wg0V5.arriveCode rfl Wg0V5.arriveNext (fun _ => rfl) rfl
    (loopEntry_el ⟨.arrL, 0, a0, l0, l1, cnt, bi, vs, pv, sl, ps, vt⟩)
    (segLoop ⟨.arrL, 0, a0, l0, l1, cnt, bi, vs, pv, sl, ps, vt⟩)

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Control

end

section

public section

/-! # Warpgroup 0's obligations in the Loop half

`Wg0.Loop.stepAt`: every state at a site before the epilogue (`Site.inLoop`, pc < 1147) steps,
under `Pre`. -/

/-! # Warpgroup 0's obligations at the rescale vote and the P stores (pcs 578–710)

The rescale vote (`vote`, its result `%p1` and the negation `%p110` decide the branch at pc 581,
whose two arms meet before the first P store) and the four four-element P stores (`ost`); after
the last, the branch at pc 710 on `%p112` (`bi = 1 ∨ ¬vt`) to the proxy fence or the rescale arm. -/

/-! # Warpgroup 0's obligations at the head of a block (pcs 256–289)

The named barrier 9 (`bar0`), the polls of the valid-mask and QK barriers (`wv`, `wq`), the
`tcgen05` fence and the stage's branch to its score-load order (`tcfa`, pc 276 on `%p76`), the
two score loads in either order (`sld`), their wait and fence (`sldw`, `tcfb`), and the
valid-mask word (`vm`). -/

/-! # Warpgroup 0's obligation at the end of a block (pcs 1122–1154)

The arrival on the softmax-ready barrier (`arrS`), then the loop's advance: unless the block is
the last (`%p113`, `cnt = 0`, pc 1124) the two rings move on; the counters advance, and the
branch at pc 1146 on `%p117` (`cnt + 1 ≠ 1`) goes back to the next block's barrier (pc 253) or on
to the epilogue's first barrier (pc 1154). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Control
open PTX PTX.Proof
open PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Word

set_option maxRecDepth 100000

variable {P : Params} {L : Launch} {g : Nat} {w : BitVec 64}

set_option hygiene false in
/-- A `selp` of two immediates on the symbolic predicate `c` held in register `r`: name the
predicate's fact, then each of its two values steps exactly. -/
local macro "w0_selp " r:term:max ", " c:term : tactic => `(tactic| (
  refine segmentPick (r := $r) (x := .pred $c) (mem_factsFrom_eq (by decide +kernel) rfl) ?_
  generalize $c = b
  cases b <;> w0_seg))

/-- The rings' advance (pcs 1125–1145, taken when the block is not the last) carries the loop's
control facts to the branch at pc 1146. The three `selp`s of the parities (pcs 1130, 1133, 1136)
pick on a symbolic predicate: the stretch is cut before each and its predicate split (the wrap
test `%p116` is stated outside the value table, so that splitting `%p115` reaches it). -/
theorem ringSeg (a0 : Value) (l0 l1 cnt bi vs pv sl ps : BitVec 64) (vt : Bool) :
    SegU kernel Assumptions.all L g 1125
      (factsFrom (ctlLive 1124)
        (valueOf P L g w ⟨.arrS, 0, a0, l0, l1, cnt, bi, vs, pv, sl, ps, vt⟩))
      1146 (factsFrom (ctlLive 1146) (valueOf P L g w ⟨.bar0, 0, a0, l0, l1, addi cnt 1, addi bi 1,
        nvs vs, npv vs pv, andi (not32 sl) 1, nps sl ps, vt⟩)) := by
  refine SegU.comp (b := 1130) (G := factsFrom (ctlLive 1130)
    (valueOf P L g w ⟨.arrS, 0, a0, l0, l1, cnt, bi, vs, pv, sl, ps, vt⟩)) (by w0_seg) ?_
  refine SegU.comp (b := 1133) (G := factsFrom (ctlLive 1133)
    (valueOf P L g w ⟨.arrS, 0, a0, l0, l1, cnt, bi, vs, pv, andi (not32 sl) 1,
      sel (psc sl ps) (i16 1) (i16 0), vt⟩)) (by w0_selp 114, psc sl ps) ?_
  refine SegU.comp (b := 1136) (G := (Regs.w0ValueFlip, .pred (pvc vs pv)) ::
    factsFrom ((ctlLive 1136).erase 116) (valueOf P L g w ⟨.arrS, 0, a0, l0, l1, cnt, bi, vs,
      pv, andi (not32 sl) 1, nps sl ps, vt⟩)) ?_ ?_
  · refine segmentPick (r := 115) (x := .pred (scmpi .eq .b vs 3))
      (mem_factsFrom_eq (by decide +kernel) rfl) ?_
    dsimp only [pvc]
    generalize scmpi .eq .b vs 3 = b
    cases b <;> w0_seg
  dsimp only [npv]
  generalize pvc vs pv = b
  cases b <;> w0_seg

set_option hygiene false in
local macro "arr_step " dn:term:max " by " ring:tacticSeq : tactic => `(tactic| (
  refine advanceAtZeroSite (C := sites P L g w) (facts := facts P L g w) (dn := $dn)
    (fun _ _ => Iff.rfl) trivial Shard2.code_mbarArrive_2 rfl
    (fun hf => mbarArriveContinues hf)
    (fun _ => by
      simp only [sites, succ, advance, hz, hb, Bool.false_eq_true, ↓reduceIte]) rfl rfl rfl rfl
    (Nat.zero_lt_succ _) ?_
  refine SegU.comp (b := 1124) (G := factsFrom (ctlLive 1124)
    (valueOf P L g w ⟨.arrS, 0, a0, l0, l1, cnt, bi, vs, pv, sl, ps, vt⟩)) (by w0_seg) ?_
  refine segmentPick (r := 113) (x := .pred (scmpi .eq .b cnt 0))
    (mem_factsFrom_eq (show 113 ∈ ctlLive 1124 by decide +kernel) rfl) ?_
  refine SegU.comp (branchLocal _ (mla_code% 1124) bra_rule noSegments.segFreePc) ?_
  rw [hz]
  refine SegU.comp (b := 1146) (G := factsFrom (ctlLive 1146) (valueOf P L g w $dn))
    (by $ring) ?_
  refine segmentPick (r := 117) (x := .pred (scmpi .ne .b (addi cnt 1) 1))
    (mem_factsFrom_eq (show 117 ∈ ctlLive 1146 by decide +kernel) rfl) ?_
  refine SegU.comp (branchLocal _ (mla_code% 1146) bra_rule noSegments.segFreePc) ?_
  rw [hb]
  w0_seg))

/-- The softmax-ready arrival and the loop's advance. -/
theorem stepAt_arrS (d : D) (hs : d.site = .arrS) :
    (sites P L g w).StepAt d := by
  w0_site
  cases hz : scmpi .eq .b cnt 0 <;> cases hb : scmpi .ne .b (addi cnt 1) 1
  · arr_step ⟨.ebar0, 0, a0, l0, l1, addi cnt 1, addi bi 1, nvs vs, npv vs pv,
      andi (not32 sl) 1, nps sl ps, vt⟩ by exact ringSeg a0 l0 l1 cnt bi vs pv sl ps vt
  · arr_step ⟨.bar0, 0, a0, l0, l1, addi cnt 1, addi bi 1, nvs vs, npv vs pv,
      andi (not32 sl) 1, nps sl ps, vt⟩ by exact ringSeg a0 l0 l1 cnt bi vs pv sl ps vt
  · arr_step ⟨.ebar0, 0, a0, l0, l1, addi cnt 1, addi bi 1, vs, pv, sl, ps, vt⟩ by w0_seg
  · arr_step ⟨.bar0, 0, a0, l0, l1, addi cnt 1, addi bi 1, vs, pv, sl, ps, vt⟩ by w0_seg

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Control

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Control
open PTX PTX.Proof
open PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Word

set_option maxRecDepth 100000

variable {P : Params} {L : Launch} {g : Nat} {w : BitVec 64}

theorem stepAt_bar0 (d : D) (hs : d.site = .bar0) : (sites P L g w).StepAt d := by
  w0_site
  w0_adv Shard0.code_bar_1 by exact barSyncNext hf
  w0_seg

theorem stepAt_wv (d : D) (hs : d.site = .wv) : (sites P L g w).StepAt d := by
  w0_site
  w0_poll .wq via Shard0.code_mbarWait_0,
    (PTX.V5.Cert.codeTable_getElem? Paths0.path_mbarWait_0_branch_ok (List.mem_cons_self ..)),
    (PTX.V5.Cert.codeTable_getElem? Paths0.path_entry_55_ok (List.mem_cons_self ..))

theorem stepAt_wq (d : D) (hs : d.site = .wq) : (sites P L g w).StepAt d := by
  w0_site
  w0_poll .tcfa via Shard0.code_mbarWait_1,
    (PTX.V5.Cert.codeTable_getElem? Paths0.path_mbarWait_1_branch_ok (List.mem_cons_self ..)),
    (PTX.V5.Cert.codeTable_getElem? Paths0.path_entry_58_ok (List.mem_cons_self ..))

/-- The fence, then the stage's branch on `%p76` (`w > 1`) to its score-load order. -/
theorem stepAt_tcfa (d : D) (hs : d.site = .tcfa) : (sites P L g w).StepAt d := by
  w0_site
  w0_adv Shard0.code_tc_2 by exact tcPlainContinues (.inl rfl) hf
  refine segmentPick (r := 76) (x := .pred (scmpi .gt .s w 1))
    (mem_factsFrom_eq (show 76 ∈ ctlLive 275 by decide +kernel) rfl) ?_
  refine SegU.comp (branchLocal _
    (codeSlice_at Shard0.shardCode_ok (i := 276) rfl) bra_rule noSegments.segFreePc) ?_
  generalize scmpi .gt .s w 1 = b
  cases b <;> w0_seg

set_option hygiene false in
local macro "ld_at " pc:term:max code:term:max : tactic => `(tactic| (
  refine tcDiscardLoadSite (C := Control.sites P L g w) (facts := facts P L g w)
    (live := ctlLive $pc) (fun _ _ => Iff.rfl) trivial
    $code (fun _ h => by cases h) (noLdWait _) rfl
    (by decide +kernel)
    (fun _ _ => rfl) rfl rfl rfl rfl Nat.one_pos ?_))

/-- The two score loads, in the stage's order. -/
theorem stepAt_sld (d : D) (a : Bool) (k : Fin 2) (hs : d.site = .sld a k) :
    (sites P L g w).StepAt d := by
  w0_site
  cases a <;> fin_cases k
  · ld_at 278 Shard0.code_tc_3; w0_seg
  · ld_at 280 Shard0.code_tc_4
    exact SegU.comp (branchU (codeTable_at Paths0.path_entry_62_ok (i := 0) rfl)) (by w0_seg)
  · ld_at 283 Shard0.code_tc_5; w0_seg
  · ld_at 285 Shard0.code_tc_6; w0_seg

theorem stepAt_sldw (d : D) (hs : d.site = .sldw) : (sites P L g w).StepAt d := by
  w0_site
  w0_adv Shard0.code_tc_7 by exact tcPlainContinues (.inr (.inr rfl)) hf
  w0_seg

theorem stepAt_tcfb (d : D) (hs : d.site = .tcfb) : (sites P L g w).StepAt d := by
  w0_site
  w0_adv Shard0.code_tc_8 by exact tcPlainContinues (.inr (.inl rfl)) hf
  w0_seg

/-- The valid-mask word: any payload continues to the peer stores. -/
theorem stepAt_vm (d : D) (hs : d.site = .vm) : (sites P L g w).StepAt d := by
  w0_site
  refine discardLoadSite (C := sites P L g w) (facts := facts P L g w)
    (fun _ _ => Iff.rfl) trivial Shard0.code_load_4 rfl rfl rfl rfl rfl rfl rfl rfl rfl
    (fun _ _ => rfl)
    Nat.one_pos (by
      change _ ∉ (factsFrom _ _).map Prod.fst; rw [factsFrom_keys]
      show _ ∉ ctlLive 289; decide +kernel) ?_
  w0_seg

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Control

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Control
open PTX PTX.Proof
open PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Word

set_option maxRecDepth 100000

variable {P : Params} {L : Launch} {g : Nat} {w : BitVec 64}

/-- The vote: its result is recorded, and both arms of the branch on its negation reach the
first P store. -/
theorem stepAt_vote (d : D) (hs : d.site = .vote) : (sites P L g w).StepAt d := by
  w0_site
  refine anyVoteSite (C := sites P L g w) (facts := facts P L g w)
    (dst := fun r => ⟨.ost 0, 0, a0, l0, l1, cnt, bi, vs, pv, sl, ps, r⟩)
    (fun _ _ => Iff.rfl) trivial Shard1.code_vote_0 (by
      change _ ∉ (factsFrom _ _).map Prod.fst; rw [factsFrom_keys]
      show _ ∉ ctlLive 578; decide +kernel)
    (fun _ _ _ => rfl) rfl rfl (fun _ => rfl) (fun _ => rfl) (fun _ => Nat.zero_lt_succ _)
    (fun r => ?_)
  refine SegU.comp (b := 581)
      (G := (Regs.w0VoteFalse, .pred (!r)) :: (Regs.w0VoteFalse, .pred (!r)) :: (1, .pred r) ::
    facts P L g w ⟨.vote, 0, a0, l0, l1, cnt, bi, vs, pv, sl, ps, vt⟩) (by w0_seg) ?_
  refine SegU.comp (branchLocal (!r) (mla_code% 581) bra_rule noSegments.segFreePc) ?_
  cases r <;> w0_seg

set_option hygiene false in
local macro "st4 " S:term:max code:term:max : tactic => `(tactic| (
  refine ostU $S rfl (by rfl) $code rfl rfl rfl rfl (Nat.zero_lt_succ _) ?_
  w0_seg))

/-- The first three P stores. -/
theorem stepAt_ost (d : D) (k : Fin 4) (hs : d.site = .ost k) (hk : k.val < 3) :
    (sites P L g w).StepAt d := by
  obtain ⟨s, el, a0, l0, l1, cnt, bi, vs, pv, sl, ps, vt⟩ := d
  dsimp only at hs; subst hs
  fin_cases k
  · st4 (.ost 1) Shard1.code_store_9
  · st4 (.ost 2) Shard1.code_store_10
  · st4 (.ost 3) Shard1.code_store_11
  · exact absurd hk (by decide)

set_option hygiene false in
local macro "last_st " S:term:max : tactic => `(tactic| (
  refine ostU $S rfl (by rfl) Shard1.code_store_12 rfl rfl rfl
    (by show (if scmpi .eq .b bi 1 || !vt then Site.fpx else .rsf) = _; rw [hb]; rfl)
    (Nat.zero_lt_succ _) ?_
  refine SegU.comp (b := 710) (G := (Regs.w0SkipScores, .pred (scmpi .eq .b bi 1 || !vt)) ::
    facts P L g w ⟨.ost 3, 0, a0, l0, l1, cnt, bi, vs, pv, sl, ps, vt⟩) (by w0_seg) ?_
  refine SegU.comp (branchLocal _ (mla_code% 710) bra_rule noSegments.segFreePc) ?_
  rw [hb]
  w0_seg))

/-- The last P store, then the branch to the proxy fence (first block or no rescale) or to the
rescale arm. -/
theorem stepAt_ost_last (d : D) (hs : d.site = .ost 3) : (sites P L g w).StepAt d := by
  obtain ⟨s, el, a0, l0, l1, cnt, bi, vs, pv, sl, ps, vt⟩ := d
  dsimp only at hs; subst hs
  cases hb : (scmpi .eq .b bi 1 || !vt)
  · last_st .rsf
  · last_st .fpx

/-- The four P stores. -/
theorem stepAt_ost_any (d : D) (k : Fin 4) (hs : d.site = .ost k) : (sites P L g w).StepAt d := by
  by_cases hk : k.val < 3
  · exact stepAt_ost d k hs hk
  · have h3 : k = 3 := Fin.ext (by have := k.isLt; show k.val = 3; omega)
    subst h3
    exact stepAt_ost_last d hs

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Control

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Loop
open PTX Wg0.Control

variable {P : Params} {L : Launch} {m : Mem0} {g : Nat} {w : BitVec 64}

/-- **The Loop half's step obligations.** -/
theorem stepAt (hp : Pre P L m) (d : D) (hl : d.site.inLoop = true)
    (lenA : d.site = .lenA → (Control.sites P L g w).StepAt d) :
    (Control.sites P L g w).StepAt d := by
  cases hs : d.site <;> rw [hs] at hl
  case smr => exact stepAt_smr hp d hs
  case sink => exact stepAt_sink hp d hs
  case lenA => exact lenA hs
  case lenB => exact stepAt_lenB d hs
  case bwait => exact stepAt_bwait d hs
  case arrL => exact stepAt_arrL d hs
  case bar0 => exact stepAt_bar0 d hs
  case wv => exact stepAt_wv d hs
  case wq => exact stepAt_wq d hs
  case tcfa => exact stepAt_tcfa d hs
  case sld a k => exact stepAt_sld d a k hs
  case sldw => exact stepAt_sldw d hs
  case tcfb => exact stepAt_tcfb d hs
  case vm => exact stepAt_vm d hs
  case pst k => exact stepAt_pst d k hs
  case bar1 => exact stepAt_bar1 d hs
  case pld k => exact stepAt_pld d k hs
  case mst => exact stepAt_mst d hs
  case bar2 => exact stepAt_bar2 d hs
  case arrV => exact stepAt_arrV d hs
  case mld => exact stepAt_mld d hs
  case vote => exact stepAt_vote d hs
  case ost k => exact stepAt_ost_any d k hs
  case rsf => exact stepAt_rsf d hs
  case rld c => exact stepAt_rld d c hs
  case rldw c => exact stepAt_rldw d c hs
  case rst c => exact stepAt_rst d c hs
  case rstw c => exact stepAt_rstw d c hs
  case rsfb => exact stepAt_rsfb d hs
  case fpx => exact stepAt_fpx d hs
  case arrS => exact stepAt_arrS d hs
  case old c | oldw c | ofpx c | obar c | oel c | otma c =>
    exfalso
    clear hs
    fin_cases c <;> exact absurd hl (by decide)
  case ost2 c k =>
    exfalso
    clear hs
    fin_cases c <;> fin_cases k <;> exact absurd hl (by decide)
  all_goals exact absurd hl (by decide)

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Loop

end
