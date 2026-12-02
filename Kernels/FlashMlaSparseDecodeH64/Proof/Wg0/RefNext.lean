-- SPDX-License-Identifier: Apache-2.0
module

import Mathlib.Tactic.IntervalCases
public import Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.RefCount
public import Kernels.FlashMlaSparseDecodeH64.Proof.Lib.Static
public import Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Events
import Kernels.FlashMlaSparseDecodeH64.Proof.Cert.Shard0

section

public section

/-! # Warpgroup 0's reference invariant: the plain steps

The step obligation of a site (`StepRef`). A site that fires neither an arrival nor a successful
poll (`Site.mb = false`, `evK_noMb`) keeps the mbarrier counts; its successor keeps the region,
the place and the words, or moves within the set-up, from the set-up to the end, or from the
epilogue after the SV poll to the end (`Same`, `succ_same`), so the invariant is kept
(`step_same`, `next_plain`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0
open PTX PTX.Proof Control
open PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Word

noncomputable section

variable {P : Params} {L : Launch} {g : Nat} {w : BitVec 64}

/-- The step obligation of the reference invariant at site `s`. -/
@[expose]
def StepRef (P : Params) (L : Launch) (g : Nat) (w : BitVec 64) (s : Site) : Prop :=
  ∀ (d : D) (n : Cnt → Nat) (e : Event) (d' : D), d.site = s → inRole e = true →
    (∀ f, e.kind ≠ .ub f) → RefCore L g d n → EvK P L g w d e →
    succ P L g w d e = some (some d') → RefCore L g d' (V5.SiteMachine.bump cls n e)

/-- The sites of the mbarrier events. -/
@[expose]
def Site.mb : Site → Bool
  | .arrL | .wv | .wq | .arrV | .arrS | .wsv => true
  | _ => false

/-- Every other site fires neither an arrival nor a successful poll. -/
theorem evK_noMb {d : D} {e : Event} (hs : d.site.mb = false) (hu : ∀ f, e.kind ≠ .ub f)
    (hev : EvK P L g w d e) : isMb e.kind = false := by
  obtain ⟨s, el, a0, l0, l1, cnt, bi, vs, pv, sl, ps, vt⟩ := d
  obtain ⟨pc, k⟩ := e
  simp only at hu
  cases s <;> simp only [Site.mb, Bool.true_eq_false] at hs <;>
    simp only [EvK, GWrAt, RdAt, WrAt, GenWrAt, NcEv, TcLdEv, TcStEv] at hev <;>
    (try casesm* _ ∨ _, _ ∧ _, Exists _) <;> subst_vars <;> simp_all [isMb]

/-- The successor moves within what the invariant does not distinguish. -/
@[expose]
def Same (d d' : D) : Prop :=
  (d'.site.reg = d.site.reg ∧ d'.site.idx = d.site.idx ∧ d'.words = d.words) ∨
    (d.site.reg = .setup ∧ d'.site.reg = .setup) ∨
    (d.site.reg = .epi ∧ d.site.idx = 1 ∧ d'.site.reg = .fin ∧ d'.words = d.words)

theorem step_same {d d' : D} {n : Cnt → Nat} {e : Event} (hmb : isMb e.kind = false)
    (hJ : RefCore L g d n) (hS : Same d d') : RefCore L g d' (V5.SiteMachine.bump cls n e) := by
  unfold RefCore at hJ ⊢
  have hb := bump_plain (n := n) hmb
  rcases hS with ⟨h1, h2, h3⟩ | ⟨h1, h2⟩ | ⟨h1, h2, h3, h4⟩
  · rw [h1, h2, h3]
    exact hJ.congr hb
  · rw [h1] at hJ
    rw [h2]
    exact RefAt.congr (k := .setup) hb hJ
  · rw [h1, h2] at hJ
    rw [h3, h4]
    exact (RefAt.congr (k := .epi) (i := 1) hb hJ).imp id id

set_option linter.unusedSimpArgs false in
set_option linter.unusedTactic false in
/-- **The successor of a site of no mbarrier event** moves within `Same`. -/
theorem succ_same {d d' : D} {e : Event} (hb : scmp .ge .s (r2W L g) (pw P.b) = false)
    (hs : d.site.mb = false) (hn : succ P L g w d e = some (some d')) : Same d d' := by
  obtain ⟨s, el, a0, l0, l1, cnt, bi, vs, pv, sl, ps, vt⟩ := d
  cases s <;> simp only [Site.mb, Bool.true_eq_false] at hs
  all_goals repeat' (rename_i x; fin_cases x)
  all_goals
    simp only [succ, dataRd, tcLoad, ncWord, poll, elemNext, afterSmr, afterSink, hb,
      Bool.false_eq_true, ↓reduceIte, afterA, finish, afterOst, nextChunk, afterObar, afterEld,
      Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, List.getD_cons_zero,
      List.getD_cons_succ, Fin.zero_eta, Fin.mk_one] at hn
    repeat' split at hn
    all_goals (simp only [Option.some.injEq, reduceCtorEq] at hn) <;> subst hn <;>
      simp [Same, Site.reg, Site.idx, Control.D.words]

set_option linter.unusedSimpArgs false in
set_option linter.unusedTactic false in
/-- **A step from a site other than the length loads keeps the launch facts**: a length load is
entered only where its pointer is set, and a word is set to the parameter only where the pointer
is not; a CTA inside the batch (`hb`) does not end at the sink. -/
theorem launch_plain {d d' : D} {e : Event} (hb : scmp .ge .s (r2W L g) (pw P.b) = false)
    (hL : LaunchOk P L g d) (hA : d.site ≠ .lenA) (hB : d.site ≠ .lenB)
    (hn : succ P L g w d e = some (some d')) : LaunchOk P L g d' := by
  obtain ⟨s, el, a0, l0, l1, cnt, bi, vs, pv, sl, ps, vt⟩ := d
  revert hL hA hB
  cases s
  all_goals repeat' (rename_i x; fin_cases x)
  case lenA => exact fun _ h => absurd rfl h
  case lenB => exact fun _ _ h => absurd rfl h
  all_goals
    intro hL _ _
    simp only [succ, dataRd, tcLoad, poll, elemNext, afterSmr, afterSink, afterA,
      finish, afterOst, nextChunk, afterObar, afterEld, loopEntry, advance, Fin.isValue,
      Fin.val_zero, Fin.val_one, Fin.val_two, List.getD_cons_zero, List.getD_cons_succ,
      Fin.zero_eta, Fin.mk_one] at hn
    repeat' split at hn
    all_goals (simp only [Option.some.injEq, reduceCtorEq] at hn) <;> subst hn <;>
      simp_all [LaunchOk, Site.lens, lenWA, lenWB]

/-- **The plain steps keep the invariant.** -/
theorem next_plain {s : Site} (hb : scmp .ge .s (r2W L g) (pw P.b) = false)
    (hs : s.mb = false) : StepRef P L g w s := by
  intro d n e d' hd _ hu hJ hev hn
  subst hd
  exact step_same (evK_noMb hs hu hev) hJ (succ_same hb hs hn)

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0

end

section

public section

/-! # Warpgroup 0's length loads read the row's words

-- domain: consistent

The event a warpgroup-0 state at a length load fires (`Wg0.lenOk`, `Wg0/Nc.lean`) is the `.nc`
read of the four bytes of the row's word (`topk_read`, `extra_read`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0
open PTX PTX.Proof Control
open PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Word

noncomputable section

variable {P : Params} {L : Launch} {m : Mem0} {g : Nat} {w : BitVec 64}
  {d : D} {t : TState} {ins : Instr} {e : Event} {o : Option TState}

/-- A length load fires from the state's first element. -/
private theorem sub_zero (hinv : (Control.sites P L g w).inv d) (hsub : t.sub = d.el) {s : Site}
    (hs : d.site = s) (h1 : elems s = 1) : t.sub = 0 := by
  have h : d.el < elems d.site := hinv
  rw [hs, h1] at h
  rw [hsub]
  exact Nat.lt_one_iff.mp h

/-- **The top-k length load reads the row's word.** -/
theorem topk_read (hp : Pre P L m) {x : Nat} (hx : P.topkLenBase = some x)
    (hs : d.site = .lenA) (hat : (Control.sites P L g w).AtD d t)
    (hinv : (Control.sites P L g w).inv d)
    (hc : kernel.code[(Control.sites P L g w).pc d]? = some ins)
    (hf : Fires ((Control.sites P L g w).pc d) (eventTmpl Assumptions.all L g t ins.op) e o) :
    ∃ bs, ReadsLaunchWord e (x + 4 * ctaidY L g) bs := by
  obtain ⟨-, hal, hrange⟩ := hp.topkLenAddressable x hx
  obtain ⟨hpc, hsub, -, -, hF⟩ := hat
  have hpd : (Control.sites P L g w).pc d = 168 := by simp [hs, Site.pc]
  rw [hpd] at hc hf
  rw [show d.site.pc = _ from hpd] at hpc
  have hreg := holds_mem hF (mem_factsFrom (r := 3140) (by rw [hs]; decide +kernel))
  simp only [valueOf, values, valuesLen, valuesLoop, valuesConst, valuesSetup, hx,
    Option.getD_some, List.lookup, List.cons_append, List.nil_append, Nat.reduceBEq] at hreg
  obtain rfl := Option.some.inj (hc.symm.trans Shard0.code_load_2)
  exact len_read hp hrange hal hpc (sub_zero hinv hsub hs rfl) hreg (by decide) hf

/-- **The extra length load reads the row's word.** -/
theorem extra_read (hp : Pre P L m) {x : Nat} (hx : P.extraTopkLenBase = some x)
    (hs : d.site = .lenB) (hat : (Control.sites P L g w).AtD d t)
    (hinv : (Control.sites P L g w).inv d)
    (hc : kernel.code[(Control.sites P L g w).pc d]? = some ins)
    (hf : Fires ((Control.sites P L g w).pc d) (eventTmpl Assumptions.all L g t ins.op) e o) :
    ∃ bs, ReadsLaunchWord e (x + 4 * ctaidY L g) bs := by
  obtain ⟨-, hal, hrange⟩ := hp.extraTopkLenAddressable x hx
  obtain ⟨hpc, hsub, -, -, hF⟩ := hat
  have hpd : (Control.sites P L g w).pc d = 181 := by simp [hs, Site.pc]
  rw [hpd] at hc hf
  rw [show d.site.pc = _ from hpd] at hpc
  have hreg := holds_mem hF (mem_factsFrom (r := 3142) (by rw [hs]; decide +kernel))
  simp only [valueOf, values, valuesLen, valuesLoop, valuesConst, valuesSetup, hx,
    Option.getD_some, List.lookup, List.cons_append, List.nil_append, Nat.reduceBEq] at hreg
  obtain rfl := Option.some.inj (hc.symm.trans Shard0.code_load_3)
  exact len_read hp hrange hal hpc (sub_zero hinv hsub hs rfl) hreg (by decide) hf

/-- **The sink load reads the head's word**: the four bytes at `x + 4 (t % 64)` (the sink's head
`t % 64`, `%r10`). -/
theorem sink_read (hp : Pre P L m) {x : Nat} (hx : P.sinkBase = some x)
    (hs : d.site = .sink) (hat : (Control.sites P L g w).AtD d t)
    (hinv : (Control.sites P L g w).inv d)
    (hc : kernel.code[(Control.sites P L g w).pc d]? = some ins)
    (hf : Fires ((Control.sites P L g w).pc d) (eventTmpl Assumptions.all L g t ins.op) e o) :
    ∃ bs, ReadsLaunchWord e (x + 4 * (tidOf L g % 64)) bs := by
  obtain ⟨-, hal, hrange⟩ := hp.sinkAddressable x hx
  obtain ⟨hpc, hsub, -, -, hF⟩ := hat
  have hpd : (Control.sites P L g w).pc d = 156 := by simp [hs, Site.pc]
  rw [hpd] at hc hf
  rw [show d.site.pc = _ from hpd] at hpc
  have hreg := holds_mem hF (mem_factsFrom (r := 3138) (by rw [hs]; decide +kernel))
  simp only [valueOf, values, valuesLen, valuesLoop, valuesConst, valuesSetup, hx,
    Option.getD_some, List.lookup, List.cons_append, List.nil_append, Nat.reduceBEq] at hreg
  obtain rfl := Option.some.inj (hc.symm.trans Shard0.code_load_1)
  have hr10 : r10W L g = W (tidOf L g % 64) := andi_W_low (k := 6) (tidOf_lt hp g) (by decide)
  have hrow : tidOf L g % 64 < 64 := Nat.mod_lt _ (by norm_num)
  have hw : add64 (pw8 x) (mulWide .u (r10W L g) 4) = W (x + 4 * (tidOf L g % 64)) := by
    rw [pw8_eq x (by omega), hr10]
    exact lenAddr_eq (by omega) (by omega)
  rw [hw] at hreg
  have hA : Assumptions.all.any (·.ncLoads t.pc) = true := by
    have hm : 156 ∈ ncLoads := by decide
    rw [hpc]
    simp [Assumptions.all, Assumptions.ncReadOnly, Assumption.ncReadOnly, hm]
  have hf' : Fires 156 (loadTmpl Assumptions.all L g t .global true 32 [932] 3138 0) e o := hf
  rw [V5.Core.loadTmpl_global_nc (sub_zero hinv hsub hs rfl) hreg (by omega) (by decide) (by omega)
    hA] at hf'
  obtain ⟨bs, -, rfl, -⟩ := hf'
  exact ⟨bs, rfl, by show ncLoads.contains 156 = true; decide⟩

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0

end

section

public section

/-! # Warpgroup 0's loop words

The block count of the two lengths (`rounds_range`), the counter's first word (`cnt_init`), and
the words after block `r` (`words_next`, `cnt_next`): the rings' slots and parities of block
`r + 1`, and the counter's test of the last block. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0
open PTX PTX.Proof Control
open PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Word

noncomputable section

theorem r15_range {x : BitVec 64} (hx : x.toNat < 2 ^ 32) (h : scmpi .lt .s x 64 = false) :
    64 ≤ x.toNat ∧ x.toNat < 2 ^ 31 := by
  simp only [scmpi, PTX.compare, r32, truncBits, i32, toSigned, BitVec.toNat_ofNat,
    BitVec.toNat_ofInt, decide_eq_false_iff_not] at h
  split_ifs at h <;> omega

/-- **The block count**: a padded total of at least 64 gives between 1 and `2 ^ 25` blocks, the
word of `nblk`. -/
theorem rounds_range {l0 l1 : BitVec 64} (h : scmpi .lt .s (r15 l0 l1) 64 = false) :
    1 ≤ rounds l0 l1 ∧ rounds l0 l1 < 2 ^ 26 ∧ nblk l0 l1 = W (rounds l0 l1) := by
  have hx : (r15 l0 l1).toNat < 2 ^ 32 := by
    simp only [r15, add32, truncBits, BitVec.toNat_ofNat]; omega
  obtain ⟨h1, h2⟩ := r15_range hx h
  have hw : r15 l0 l1 = W (r15 l0 l1).toNat := by simp [W]
  have hn : nblk l0 l1 = W ((r15 l0 l1).toNat / 64) := by
    unfold nblk
    rw [hw]
    w32_norm
  simp only [rounds, h, Bool.false_eq_true, ↓reduceIte, hn]
  rw [toNat_W (by omega)]
  exact ⟨by omega, by omega, rfl⟩

theorem addi1_W {x : Nat} (hx : x < 2 ^ 32) : addi (W x) 1 = W ((x + 1) % 2 ^ 32) := by
  apply BitVec.eq_of_toNat_eq
  simp only [addi, i32, r32, truncBits, W, BitVec.toNat_ofNat, BitVec.toNat_add,
    BitVec.toNat_ofInt]
  omega

/-- The counter's first word: `1 - R`. -/
theorem cnt_init {R : Nat} (h1 : 1 ≤ R) (hR : R < 2 ^ 26) :
    sub32 (i32 1) (W R) = W ((2 ^ 32 + 1 + 0 - R) % 2 ^ 32) := by
  apply BitVec.eq_of_toNat_eq
  simp only [sub32, i32, r32, truncBits, W, BitVec.toNat_ofNat, BitVec.toNat_sub,
    BitVec.toNat_ofInt]
  omega

/-- **The counter after block `r`**: the test of the last block, and the next word. -/
theorem cnt_next {r R : Nat} (hr : r < R) (hR : R < 2 ^ 26) :
    scmpi .eq .b (W ((2 ^ 32 + 1 + r - R) % 2 ^ 32)) 0 = decide (r + 1 = R) ∧
      addi (W ((2 ^ 32 + 1 + r - R) % 2 ^ 32)) 1 = W ((2 ^ 32 + 1 + (r + 1) - R) % 2 ^ 32) ∧
      scmpi .ne .b (W ((2 ^ 32 + 1 + (r + 1) - R) % 2 ^ 32)) 1 = decide (r + 1 ≠ R) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [scmpi_eq_b_W (by omega) (by omega) (by omega)]
    simp only [Int.toNat_zero, decide_eq_decide]
    omega
  · rw [addi1_W (by omega)]
    congr 1
    omega
  · rw [scmpi_ne_b_W (by omega) (by omega) (by omega)]
    simp only [Int.toNat_one, decide_eq_decide]
    omega

theorem nvs_W {v : Nat} (hv : v < 4) : nvs (W v) = W ((v + 1) % 4) := by
  interval_cases v <;> decide

theorem npv_W {v q : Nat} (hv : v < 4) (hq : q < 2) :
    npv (W v) (W q) = W (if v = 3 then 1 - q else q) := by
  interval_cases v <;> interval_cases q <;> decide

theorem nsl_W {h : Nat} (hh : h < 2) : andi (not32 (W h)) 1 = W (1 - h) := by
  interval_cases h <;> decide

theorem nps_W {h q : Nat} (hh : h < 2) (hq : q < 2) :
    nps (W h) (W q) = W (if h = 1 then 1 - q else q) := by
  interval_cases h <;> interval_cases q <;> decide

/-- **The rings' words after block `r`** are block `r + 1`'s. -/
theorem words_next (r : Nat) :
    nvs (W (r % 4)) = W ((r + 1) % 4) ∧ npv (W (r % 4)) (W (r / 4 % 2)) = W ((r + 1) / 4 % 2) ∧
      andi (not32 (W (r % 2))) 1 = W ((r + 1) % 2) ∧
      nps (W (r % 2)) (W (r / 2 % 2)) = W ((r + 1) / 2 % 2) := by
  rw [nvs_W (by omega), npv_W (by omega) (by omega), nsl_W (by omega), nps_W (by omega) (by omega)]
  refine ⟨by congr 1; omega, ?_, by congr 1; omega, ?_⟩
  · congr 1
    split_ifs <;> omega
  · congr 1
    split_ifs <;> omega

theorem bi_next {r : Nat} (hr : r < 2 ^ 26) : addi (W (r + 1)) 1 = W (r + 1 + 1) := by
  rw [addi1_W (by omega)]
  congr 1
  omega

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0

end

section

public section

/-! # Warpgroup 0's reference invariant is kept by every step

The six mbarrier sites (`next_arrL`, `next_wv`, `next_wq`, `next_arrV`, `next_arrS`, `next_wsv`),
the plain sites (`next_plain`), joined in `core_step`; `ref_step`: from a state with `Ref`, an
event of the state's shape that the machine follows leads to a state with `Ref` for the bumped
counts (an undefined-behaviour event bumps the class `ub`, after which `Ref` asks nothing). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0
open PTX PTX.Proof Control
open PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Word

noncomputable section

variable {P : Params} {L : Launch} {g : Nat} {w : BitVec 64}

theorem last_eq : (objs L g).last = smLoc L g (arrW L) 0 := by unfold objs lastL; rfl
theorem vReady_eq (j : Nat) : (objs L g).vReady j = smLoc L g (slotW L (W j) 222840) 0 := by
  unfold objs vReadyL; rfl
theorem vFree_eq (j : Nat) : (objs L g).vFree j = smLoc L g (slotW L (W j) 222872) 0 := by
  unfold objs vFreeL; rfl
theorem qk_eq (j : Nat) : (objs L g).qk j = smLoc L g (slotW L (W j) 222904) 0 := by
  unfold objs qkL; rfl
theorem so_eq (j : Nat) : (objs L g).so j = smLoc L g (slotW L (W j) 222920) 0 := by
  unfold objs soL; rfl
theorem sv_eq (j : Nat) : (objs L g).sv j = smLoc L g (slotW L (W j) 222936) 0 := by
  unfold objs svL; rfl

/-- The arrivals do not change before place 3, the polls not after place 2. -/
theorem arr_lo {O : Objs} {a : Bool} {r i i' : Nat} (h : i < 3) (h' : i' < 3) (l : Loc) :
    arrCnt O a r i l = arrCnt O a r i' l := by
  simp only [arrCnt, use, ind, show ¬ 3 ≤ i by omega, show ¬ 3 ≤ i' by omega, and_false,
    ↓reduceIte]

theorem acq_hi {O : Objs} {r : Nat} (l : Loc) : acqCnt O r 3 none l = acqCnt O r 2 none l := by
  simp only [acqCnt, use, ind, show 1 ≤ 3 by omega, show 1 ≤ 2 by omega, show 2 ≤ 3 by omega,
    show 2 ≤ 2 by omega, and_true]

/-- A poll that fails keeps the state: a plain step. -/
theorem poll_fail {d : D} {n : Cnt → Nat} {e : Event} {m : Loc} {q : Nat} {a : Bool}
    {sc : MbarScope} (hk : e.kind = .wait m q false a sc) (hJ : RefCore L g d n) :
    RefCore L g d (V5.SiteMachine.bump cls n e) :=
  step_same (by simp [isMb, hk]) hJ (.inl ⟨rfl, rfl, rfl⟩)

set_option hygiene false in
/-- Open a poll site's step: the poll's success `hk`, or its failure (closed). -/
macro "w0_poll_step" : tactic => `(tactic| (
  intro d n e d' hd hpc hu hJ hev hn
  obtain ⟨s, el, a0, l0, l1, cnt, bi, vs, pv, sl, ps, vt⟩ := d
  simp only at hd
  subst hd
  simp only [EvK, PollEv] at hev
  obtain ⟨ok, hk⟩ := hev.resolve_right (fun ⟨f, hf⟩ => hu f hf)
  simp only [succ, poll, hk] at hn
  cases ok
  · simp only [Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hn
    subst hn
    exact poll_fail hk hJ
  simp only [↓reduceIte, Option.some.injEq] at hn
  subst hn
  have hb := bump_acq (n := n) hpc hk
  unfold RefCore at hJ ⊢
  simp only [Site.reg, Site.idx, Control.D.words, RefAt] at hJ ⊢))

theorem next_wv : StepRef P L g w .wv := by
  w0_poll_step
  obtain ⟨r, hl, ha, hr⟩ := hJ
  have ⟨_, _, _, _, _, hvs, _⟩ := hl
  dsimp only at hvs
  refine ⟨r, hl, fun l => ?_, fun l => ?_⟩
  · rw [(hb l).1, ha l, acq_wv, vReady_eq]
    simp only [vReadyW, r19W, slotW, hvs]
  · rw [(hb l).2, hr l]
    exact arr_lo (by omega) (by omega) l

theorem next_wq : StepRef P L g w .wq := by
  w0_poll_step
  obtain ⟨r, hl, ha, hr⟩ := hJ
  have ⟨_, _, _, _, _, _, _, hsl, _⟩ := hl
  dsimp only at hsl
  refine ⟨r, hl, fun l => ?_, fun l => ?_⟩
  · rw [(hb l).1, ha l, acq_wq, qk_eq]
    simp only [qkW, r20W, slotW, hsl]
  · rw [(hb l).2, hr l]
    exact arr_lo (by omega) (by omega) l

theorem next_wsv : StepRef P L g w .wsv := by
  w0_poll_step
  obtain ⟨he, ha, hr⟩ := hJ
  have ⟨hsl, _⟩ := he
  dsimp only at hsl
  refine ⟨he, fun l => ?_, fun l => ?_⟩
  · rw [(hb l).1, ha l]
    simp only [Nat.reduceEqDiff, ↓reduceIte, acq_sv, sv_eq, svW, r20W, slotW, hsl, svSlot]
  · rw [(hb l).2, hr l]

theorem some_some_eq {X Y : D} (h : some (some X) = some (some Y)) : Y = X :=
  (Option.some.inj (Option.some.inj h)).symm

set_option hygiene false in
/-- Open an arrival site's step: the arrival `hk`, the bumped counts `hb`. -/
macro "w0_arr_step" : tactic => `(tactic| (
  intro d n e d' hd hpc hu hJ hev hn
  obtain ⟨s, el, a0, l0, l1, cnt, bi, vs, pv, sl, ps, vt⟩ := d
  simp only at hd
  subst hd
  simp only [EvK, ArrEv] at hev
  have hk := hev.resolve_right (fun ⟨f, hf⟩ => hu f hf)
  have hb := bump_arrive (n := n) hpc hk
  unfold RefCore at hJ ⊢
  simp only [succ] at hn))

theorem next_arrV : StepRef P L g w .arrV := by
  w0_arr_step
  obtain rfl := some_some_eq hn
  simp only [Site.reg, Site.idx, Control.D.words, RefAt] at hJ ⊢
  obtain ⟨r, hl, ha, hr⟩ := hJ
  have ⟨_, _, _, _, _, hvs, _⟩ := hl
  dsimp only at hvs
  refine ⟨r, hl, fun l => ?_, fun l => ?_⟩
  · rw [(hb l).1, ha l]
    exact (acq_hi l).symm
  · rw [(hb l).2, hr l, arr_arrV, vFree_eq]
    simp only [vFreeW, r19W, slotW, hvs]

theorem next_arrL : StepRef P L g w .arrL := by
  w0_arr_step
  obtain rfl := some_some_eq hn
  simp only [Site.reg, RefAt] at hJ
  obtain ⟨ha, hr⟩ := hJ
  have hlast : ∀ l, V5.SiteMachine.bump cls n e (.arrive l) = arrCnt (objs L g) true 0 0 l :=
    fun l => by
    rw [(hb l).2, hr l, arr_last, last_eq]
  cases h : scmpi .lt .s (r15 l0 l1) 64
  · obtain ⟨h1, h26, hnb⟩ := rounds_range h
    simp only [loopEntry, h, Bool.false_eq_true, ↓reduceIte, Site.reg, Site.idx,
      Control.D.words, RefAt]
    refine ⟨0, ⟨h, h26, h1, show i32 1 = W (0 + 1) by decide, ?_,
      show i32 0 = W (0 % 4) by decide, show i16 0 = W (0 / 4 % 2) by decide,
      show i32 0 = W (0 % 2) by decide, show i16 0 = W (0 / 2 % 2) by decide⟩, fun l => ?_, hlast⟩
    · dsimp only
      rw [hnb, cnt_init h1 h26]
    · rw [(hb l).1, ha l]
  · have h0 : rounds l0 l1 = 0 := by simp [rounds, h]
    simp only [loopEntry, h, ↓reduceIte, Site.reg, Site.idx, Control.D.words, RefAt, EpiOk,
      h0]
    refine ⟨⟨show i32 0 = W ((0 - 1) % 2) by decide, show i16 0 = W ((0 - 1) / 2 % 2) by decide⟩,
      fun l => ?_, hlast⟩
    rw [(hb l).1, ha l]
    rfl

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0

end
