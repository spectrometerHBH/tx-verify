-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.TmlFa4Fwd.Proof.Ref.FactsRows
public import Kernels.TmlFa4Fwd.Proof.Ref.TraceScanMma
public import Kernels.TmlFa4Fwd.Proof.Ref.TraceScanCorr
public import Kernels.TmlFa4Fwd.Proof.Ref.TraceSoftScan
public import Kernels.TmlFa4Fwd.Proof.Ref.TraceEpi
public import Kernels.TmlFa4Fwd.Proof.Ref.TraceCorr
public import Kernels.TmlFa4Fwd.Proof.Ref.TraceSoft
public import Kernels.TmlFa4Fwd.Proof.Ref.TraceMma
public import Kernels.TmlFa4Fwd.Proof.Ref.Local
public import Kernels.TmlFa4Fwd.Proof.Ref.SoftRounds
public import Kernels.TmlFa4Fwd.Proof.Ref.LoaderLedger
public import Kernels.TmlFa4Fwd.Proof.Ref.LocalUb
import Kernels.TmlFa4Fwd.Proof.Ref.LoaderV5
import Lemmas.V5.Domain.WarpUniform
import Kernels.TmlFa4Fwd.Proof.Ref.SoftmaxControlV5

public section

/-! # The thread facts from the roles' schedules (`Ref/FactsSched.lean`)

The global closed forms every warp follows — the collective schedule `schedS` (shuffles and
ballots, by the warp's role), the CTA-barrier schedule `schedB` and the poll schedule `schedR` —
and the assembly of `Iface.ThreadFacts` with the tracking of the thread machines
(`threadFacts_parts`): `TraceSched.sched` gives tracking and the scheduled collective values from
the roles' ledgers, `Facts.barUniform` / `Facts.pollSynced` the warp-uniform barriers and polls
from the roles' rows. -/

/-! # The loader warps' poll rows (`pollRow`, `pollOrd`)

The polls of a loader lane (warps 14 and 15) at each program counter, by round: the K/V ring
slot waits (`Loader.Site.slot`), warp 14's TMA group waits (`.tw`), the drain's slot waits
(`.dw`) and warp 14's Q wait (`.dq`).

* `PF`: the closed-form count of the successful polls at each poll point before a state, a
  function of the site and of the packets the lane has acquired (`na`);
* `PosS`: the state's words in terms of `na` and the round ghost (ring slot, round counter,
  Bias parities, the tile setup);
* `pinv`: both hold at every loader state (lifted along the trace from the role's entry);
* `ldPollR`, `pollRow`, `pollOrd`. -/

namespace PTX.Kernels.TmlFa4Fwd.Proof.TraceScanLd
open PTX PTX.V5 PTX.V5.Core PTX.Kernels.TmlFa4Fwd.Proof.Arith32
open PTX.Kernels.TmlFa4Fwd.Proof.TraceScan PTX.Kernels.TmlFa4Fwd.Proof.TraceSched
open PTX.Kernels.TmlFa4Fwd.Proof.Loader

noncomputable section

/-! ## Closed forms of the tile's rounds -/

section Consts
variable (su : Setup)

/-- The warm rounds' bound word. -/
abbrev wRv : BitVec 64 := min32 (max32 su.r31 (i32 0)) (i32 9)
/-- The warm rounds' bound. -/
abbrev wRN : Nat := (r32 (wRv su)).toNat
/-- The tile enters the warm rounds (at least two blocks). -/
@[expose] def isW : Bool := !(scmpi .lt .s su.r28 2)
/-- The warm rounds made. -/
@[expose] def nW : Nat := if isW su then wRN su else 0
/-- The tile enters the steady rounds. -/
@[expose] def stE : Bool := !(scmp .ge .s (wRv su) su.r31)
/-- The steady rounds made. -/
@[expose] def nS : Nat := if stE su then (r32 su.r31).toNat - wRN su else 0
/-- The tile's packets. -/
@[expose] def Atot : Nat := 2 + 2 * (nW su + nS su)
/-- Warp 14 runs Bias group 6. -/
@[expose] def c6 : Bool := scmpi .gt .s su.r28 10 && scmpi .lt .s su.r29 0

/-- The first packet of a block of period `per` in round `r`. -/
@[expose] def blk (per : Per) (r : Nat) : Nat :=
  match per with
  | .prime => 0
  | .warm => 2 + 2 * r
  | .steady => 2 + 2 * nW su + 2 * (r - wRN su)

end Consts

/-! ## Round-counter arithmetic -/

section Arith

theorem r32_toNat_lt (x : BitVec 64) : (r32 x).toNat < 2 ^ 32 := by
  simp only [r32, truncBits, BitVec.toNat_ofNat]; omega

theorem r32_r32 (x : BitVec 64) : r32 (r32 x) = r32 x := by
  apply BitVec.eq_of_toNat_eq
  simp only [r32, truncBits, BitVec.toNat_ofNat]; omega

theorem W_toNat_r32 (x : BitVec 64) : W (r32 x).toNat = r32 x := by
  simp only [W, BitVec.ofNat_toNat, BitVec.setWidth_eq]

theorem toSigned_Wa {a : Nat} (ha : a < 2 ^ 32) :
    toSigned 32 (W a) = if a < 2 ^ 31 then (a : Int) else (a : Int) - 2 ^ 32 := by
  have h1 : (W a).toNat = a := by simp only [W, BitVec.toNat_ofNat]; omega
  simp only [toSigned, h1, Nat.mod_eq_of_lt ha]

theorem lp_r32_W' {n : Nat} (h : n < 2 ^ 32) : (r32 (W n)).toNat = n := by
  rw [r32_W h]; simp only [W, BitVec.toNat_ofNat]; omega

theorem r32_word (x : BitVec 64) : ∃ a, a < 2 ^ 32 ∧ r32 x = W a :=
  ⟨_, r32_toNat_lt x, (W_toNat_r32 x).symm⟩

/-- The warm rounds' bound is a word of at most nine. -/
theorem wRv_W (su : Setup) : wRv su = W (wRN su) ∧ wRN su ≤ 9 := by
  have h9 : r32 (i32 9) = W 9 := by decide
  have h0 : r32 (i32 0) = W 0 := by decide
  obtain ⟨a, ha, hx⟩ := r32_word su.r31
  have hs := toSigned_Wa ha
  have s9 : toSigned 32 (W 9) = 9 := by decide
  have s0 : toSigned 32 (W 0) = 0 := by decide
  have e1 : r32 (W a) = W a := r32_W ha
  have e0 : r32 (W 0) = W 0 := by decide
  have e9 : r32 (W 9) = W 9 := by decide
  have n9 : (W 9).toNat = 9 := by decide
  have n0 : (W 0).toNat = 0 := by decide
  have na : (W a).toNat = a := by simp only [W, BitVec.toNat_ofNat]; omega
  simp only [wRv, wRN, min32, max32, PTX.compare, hx, h9, h0, s0, s9]
  by_cases hA : toSigned 32 (W a) > 0
  · simp only [hA, decide_true, ↓reduceIte, e1]
    by_cases hB : toSigned 32 (W a) < 9
    · simp only [hB, decide_true, ↓reduceIte, e1, na, true_and]
      split_ifs at hs <;> omega
    · simp only [hB, decide_false, Bool.false_eq_true, ↓reduceIte, e9, n9]
      exact ⟨trivial, le_rfl⟩
  · simp only [hA, decide_false, Bool.false_eq_true, ↓reduceIte, e0, s0,
      show (0 : Int) < 9 from by decide, decide_true, n0]
    exact ⟨trivial, by omega⟩

theorem warm_exit {su : Setup} {r : Nat} (h : r + 1 < 2 ^ 32)
    (hne : scmp .ne .b (addi (W r) 1) (wRv su) = false) : r + 1 = wRN su := by
  obtain ⟨hw, h9⟩ := wRv_W su
  rw [addi1_W h, hw, scmp_ne_b_W h (by omega)] at hne
  simpa using hne

theorem stE_pos {su : Setup} (h : stE su = true) :
    (r32 su.r31).toNat < 2 ^ 31 ∧ wRN su < (r32 su.r31).toNat := by
  obtain ⟨hw, h9⟩ := wRv_W su
  obtain ⟨a, ha, hx⟩ := r32_word su.r31
  have hs := toSigned_Wa ha
  have hn : toSigned 32 (W (wRN su)) = wRN su := toSigned_W (by omega)
  have na : (W a).toNat = a := by simp only [W, BitVec.toNat_ofNat]; omega
  simp only [stE, hw, scmp, PTX.compare, hx, r32_W (show wRN su < 2 ^ 32 by omega), hn,
    Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_false_iff_not] at h
  rw [hx, na]
  split_ifs at hs <;> omega

theorem steady_exit {su : Setup} {r : Nat} (hr : r < (r32 su.r31).toNat)
    (h31 : (r32 su.r31).toNat < 2 ^ 31)
    (hlt : scmp .lt .s (addi (W r) 1) su.r31 = false) : r + 1 = (r32 su.r31).toNat := by
  obtain ⟨a, ha, hx⟩ := r32_word su.r31
  have na : (W a).toNat = a := by simp only [W, BitVec.toNat_ofNat]; omega
  rw [hx, na] at hr h31
  rw [addi1_W (by omega), scmp, hx, r32_W (by omega)] at hlt
  simp only [PTX.compare, toSigned_W (show r + 1 < 2 ^ 31 by omega), toSigned_W h31,
    decide_eq_false_iff_not] at hlt
  rw [hx, na]
  omega

theorem c6_of_lt {su : Setup} (h : scmpi .lt .s su.r28 2 = true) : c6 su = false := by
  have h2 : toSigned 32 (i32 2) = 2 := by decide
  have h10 : toSigned 32 (i32 10) = 10 := by decide
  simp only [scmpi, PTX.compare, h2, decide_eq_true_eq] at h
  simp only [c6, scmpi, PTX.compare, h10, Bool.and_eq_false_imp, decide_eq_true_eq]
  intro h'; omega

end Arith

/-! ## Poll points and their counts -/

/-- The poll points of the loader. -/
inductive Pp where
  | sl (per : Per) (v : Bool)
  | tw (t : Fin 7)
  | dw (i : Fin 3)
  | dq

/-- The site of a poll point. -/
@[expose] def Pp.site : Pp → Site
  | .sl per v => .slot per v
  | .tw t => .tw t
  | .dw i => .dw i
  | .dq => .dq

@[expose] def bt (c : Bool) : Nat := if c then 1 else 0

@[simp] theorem bt_true : bt true = 1 := rfl
@[simp] theorem bt_false : bt false = 0 := rfl

/-- The packets of class `(per, v)` among the first `na` (`nw` warm rounds). -/
@[expose] def cls (per : Per) (v : Bool) (na nw : Nat) : Nat :=
  match per with
  | .prime => if v then (if 2 ≤ na then 1 else 0) else min na 1
  | .warm => if v then (min na (2 + 2 * nw) - 2) / 2 else (min na (2 + 2 * nw) - 1) / 2
  | .steady => if v then (na - (2 + 2 * nw)) / 2 else (na - (1 + 2 * nw)) / 2

/-- Past the wait of prime-period TMA group `t`. -/
@[expose] def pastP (s : Site) (t : Nat) : Bool :=
  match s with
  | .te t' _ | .ta t' | .tc t' _ => decide (t ≤ t'.val ∧ t'.val < 4)
  | .tw t' => decide (t < t'.val ∧ t'.val < 4)
  | .slot .prime true => true
  | _ => false

/-- Past group 4's wait in a warm round. -/
@[expose] def inR4 : Site → Bool
  | .te t _ | .ta t | .tc t _ => decide (t.val = 4 ∨ t.val = 5)
  | .tw t => decide (t.val = 5)
  | .slot .warm true => true
  | _ => false

/-- Past group 5's wait in a warm round. -/
@[expose] def inR5 : Site → Bool
  | .te t _ | .ta t | .tc t _ => decide (t.val = 5)
  | .slot .warm true => true
  | _ => false

/-- Inside group 6. -/
@[expose] def in6 : Site → Bool
  | .te t _ | .ta t | .tc t _ => decide (t.val = 6)
  | _ => false

/-- After the warm rounds. -/
@[expose] def post6 (s : Site) : Bool :=
  match s with
  | .word sk | .down sk | .up sk _ | .total sk => scanLate sk
  | .vote l | .pre l | .tiles l => l
  | .dw _ | .dq | .de | .da | .exit => true
  | _ => decide (perOf s = some .steady)

/-- Past drain wait `i`. -/
@[expose] def pastDw (s : Site) (i : Nat) : Bool :=
  match s with
  | .dw i' => decide (i < i'.val)
  | .dq | .de | .da | .exit => true
  | _ => false

/-- Past the drain's Q wait. -/
@[expose] def pastDq : Site → Bool
  | .de | .da | .exit => true
  | _ => false

/-- The successful polls of TMA group `t`'s wait. -/
@[expose] def twc (su : Setup) (t : Fin 7) (s : Site) (na : Nat) : Nat :=
  if t.val < 4 then (if 2 ≤ na then 1 else if na = 1 ∧ pastP s t.val then 1 else 0)
  else if t.val = 4 then cls .warm true na (nW su) + bt (inR4 s)
  else if t.val = 5 then cls .warm true na (nW su) + bt (inR5 s)
  else bt (in6 s) + bt (c6 su && post6 s && decide (2 ≤ na))

/-- **The successful polls at poll point `q` before a state** at site `s` with `na` packets
acquired (warp 15 for `b`). -/
@[expose] def PF (su : Setup) (b : Bool) (q : Pp) (s : Site) (na : Nat) : Nat :=
  match q with
  | .sl per v => cls per v na (nW su)
  | .tw t => if b then 0 else twc su t s na
  | .dw i => bt (pastDw s i.val)
  | .dq => if b then 0 else bt (pastDq s)

/-! ## The state's words -/

open TraceLoader (SlotIs isTma ite_of iteS_of)

/-- A K/V-loop state of period `per`, half `h`, `e` packets into the block, round `r`. -/
@[expose] def LoopP (su : Setup) (b : Bool) (per : Per) (h : Bool) (e : Nat) (x : V)
    (na r : Nat) : Prop :=
  x.su = su ∧ na = blk su per r + e ∧
  (per ≠ .prime → x.rnd = W r ∧ r < 2 ^ 31 ∧ SlotIs x (blk su per r)) ∧
  (per = .warm → isW su = true) ∧ (per = .steady → stE su = true) ∧
  (b = false → (per = .prime → h = true → x.bq0 = 0) ∧
    (per = .warm → x.bq0 = W ((r + bt h) % 2) ∧ x.bq1 = x.bq0))

/-- A TMA-group state of group `t` (`z`: the second copy of group 3). -/
@[expose] def GrpP (su : Setup) (t : Fin 7) (z : Bool) (x : V) (na r : Nat) : Prop :=
  x.su = su ∧
  (t.val < 4 → na = 1 ∧ (z = true → x.bq0 = 0)) ∧
  (t.val = 4 ∨ t.val = 5 → na = 3 + 2 * r ∧ r < nW su ∧ x.rnd = W r ∧
    SlotIs x (2 + 2 * r) ∧
    isW su = true ∧ x.bq0 = W (r % 2) ∧ x.bq1 = x.bq0) ∧
  (t.val = 6 → na = 2 + 2 * nW su ∧ SlotIs x na ∧ x.bq0 = W (nW su % 2) ∧ c6 su = true)

/-- A second-pass scheduler state (`z`: after the pass's exit test). -/
@[expose] def LateP (su : Setup) (z : Bool) (x : V) (na : Nat) : Prop :=
  na = Atot su ∧ SlotIs x na ∧ (z = true → x.qp = 0)

/-- A drain state. -/
@[expose] def DrainP (su : Setup) (x : V) (na : Nat) : Prop :=
  (x.qp = 0 → na = Atot su) ∧ (x.qp ≠ 0 → na = 0) ∧ SlotIs x na ∧
    (x.qp = 0 ∨ x.qp = 1#64)

/-- Past the slot wait of a K/V-loop site. -/
abbrev pk1 : Nat := 1

/-- **The words of a loader state** (warp 15 for `b`) with `na` packets acquired, round `r`. -/
@[expose] def PosS (su : Setup) (b : Bool) (s : Site) (x : V) (na r : Nat) : Prop :=
  (isTma s = true → b = false) ∧
  match s with
  | .setmax | .q0 | .q1 | .uk => na = 0
  | .word sk | .down sk | .up sk _ | .total sk =>
    if scanLate sk then LateP su false x na else na = 0
  | .vote l | .pre l | .tiles l => if l then LateP su true x na else na = 0
  | .pgLd per _ | .pgSt per _ | .rwSt per _ => LoopP su b per false 0 x na r
  | .slot per h => LoopP su b per h (bt h) x na r
  | .ptP per h _ | .ptR per h _ | .ptS per h _ | .lw per h _ | .xl per h _ | .xh per h _
  | .cp per h _ _ | .commit per h | .arrive per h => LoopP su b per h (bt h + 1) x na r
  | .tw t | .te t _ | .ta t => GrpP su t false x na r
  | .tc t c => GrpP su t (decide (t.val = 3 ∧ c.val = 1)) x na r
  | .dw _ | .dq | .de | .da | .exit => DrainP su x na

/-- The body facts at a K/V-loop state: the tile setup and the round's range. -/
@[expose] def BF (su : Setup) (d : D) : Prop :=
  perOf d.site ≠ none → d.v.su = su ∧ RndOk d

/-- The poll sites. -/
@[expose] def isPollS : Site → Bool
  | .slot _ _ | .tw _ | .dw _ | .dq => true
  | _ => false

/-- The poll points' program counters. -/
@[expose] def pollPcs : List Nat :=
  [517, 782, 960, 1206, 1430, 1611, 679, 704, 730, 756, 1146, 1175, 1361, 1866, 1877, 1888,
    1893]

theorem pp_pc (q : Pp) : q.site.pc ∈ pollPcs := by
  rcases q with ⟨per, v⟩ | t | i | _
  · cases per <;> cases v <;> decide
  · fin_cases t <;> decide
  · fin_cases i <;> decide
  · decide

theorem quiet_pc (s : Site) (hs : isPollS s = false) : s.pc ∉ pollPcs := by
  cases s with
  | slot | tw | dw | dq => cases hs
  | setmax | q0 | q1 | uk | de | da | exit => revert hs; decide
  | te t i | tc t i => revert t i; decide
  | ta t => revert t; decide
  | word sk | down sk | total sk => cases sk <;> decide
  | up sk j => cases sk <;> revert j <;> decide
  | vote l | pre l | tiles l => cases l <;> decide
  | pgLd per it | pgSt per it | rwSt per it => cases per <;> revert it <;> decide
  | ptP per v it | ptR per v it | ptS per v it | lw per v it | xl per v it | xh per v it =>
    cases per <;> cases v <;> revert it <;> decide
  | cp per v i c => cases per <;> cases v <;> revert i c <;> decide
  | commit per v | arrive per v => cases per <;> cases v <;> decide

theorem okPoll_ne {x : Nat} {e : Event} (h : e.pc ≠ x) : okPollAt x e = false := by
  obtain ⟨pc, kd⟩ := e
  cases kd
  case wait _ _ ok _ _ =>
    cases ok
    · rfl
    · simp only [okPollAt, beq_eq_false_iff_ne]; exact h
  all_goals rfl

theorem quiet_ok {s : Site} {e : Event} (hs : isPollS s = false) (hpc : e.pc = s.pc) (q : Pp) :
    okPollAt q.site.pc e = false :=
  okPoll_ne fun h => quiet_pc s hs (hpc ▸ h ▸ pp_pc q)

/-- The site's signature for the counts. -/
@[expose] def sigOf (s : Site) : List Bool :=
  [pastP s 0, pastP s 1, pastP s 2, pastP s 3, inR4 s, inR5 s, in6 s, post6 s, pastDw s 0,
    pastDw s 1, pastDw s 2, pastDq s]

theorem pf_sig {su : Setup} {b : Bool} {s s' : Site} (h : sigOf s' = sigOf s) (q : Pp) (na : Nat) :
    PF su b q s' na = PF su b q s na := by
  simp only [sigOf, List.cons.injEq] at h
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, -⟩ := h
  rcases q with ⟨per, v⟩ | ⟨t, ht⟩ | ⟨i, hi⟩ | _
  · rfl
  · simp only [PF, twc]
    rcases t with _ | _ | _ | _ | _ | _ | _ | t <;> first | omega | simp_all
  · simp only [PF]
    rcases i with _ | _ | _ | i <;> first | omega | simp_all
  · simp only [PF, h11]

theorem pf_quiet {su : Setup} {b : Bool} {s s' : Site} {e : Event} (h : sigOf s' = sigOf s)
    (hs : isPollS s = false) (hpc : e.pc = s.pc) (q : Pp) (na : Nat) :
    PF su b q s' na = PF su b q s na + bt (okPollAt q.site.pc e) := by
  rw [quiet_ok hs hpc q, pf_sig h]; rfl

/-! ## Steps -/

@[simp] theorem i32_0 : i32 0 = 0#64 := by decide
@[simp] theorem i32_1 : i32 1 = 1#64 := by decide
@[simp] theorem i32_2 : i32 2 = 2#64 := by decide


/-- The step's conclusion at successor `d'`. -/
abbrev Nxt (su : Setup) (b : Bool) (s : Site) (na : Nat) (e : Event) (d' : D) : Prop :=
  ∃ na' r', PosS su b d'.site d'.v na' r' ∧
    ∀ q, PF su b q d'.site na' = PF su b q s na + bt (okPollAt q.site.pc e)

/-- The step obligation at site `s`. -/
@[expose] def PStep (p : Params) (L : Launch) (g : Nat) (b : Bool) (su : Setup) (s : Site) :
    Prop :=
  ∀ (v : V) (kk : Fin 2) (e : Event) (d' : D) (na r : Nat),
    PosS su b s v na r → BF su ⟨s, v, kk⟩ → BF su d' → (∀ f, e.kind ≠ .ub f) →
    e.pc = s.pc →
    succ p L g (wOf b) ⟨s, v, kk⟩ e = some (some d') → Nxt su b s na e d'

theorem bf_su {su : Setup} {d : D} (hB : BF su d) (h : (perOf d.site).isSome = true) :
    d.v.su = su :=
  (hB (by intro h'; rw [h'] at h; cases h)).1

theorem bf_rnd {su : Setup} {d : D} (hB : BF su d) (h : (perOf d.site).isSome = true) :
    RndOk d :=
  (hB (by intro h'; rw [h'] at h; cases h)).2

section Steps
variable {p : Params} {L : Launch} {g : Nat} {b : Bool} {su : Setup}

set_option hygiene false in
/-- Close a quiet step keeping `na` and `r`. -/
macro "lp_qk" : tactic => `(tactic| (
  refine ⟨na, r, ?_, fun q => pf_quiet ?_ rfl hpc q na⟩
  · (try have hsu := bf_su hB' rfl)
    have hW9 := (wRv_W su).2
    simp only [PosS, LateP, LoopP, GrpP, DrainP, isTma, scanLate, SlotIs, scAt, D.mk', blk, bt,
      groupEnd.xori, TraceLoader.bq_flip] at hP ⊢
    simp_all
  · simp [sigOf, pastP, inR4, inR5, in6, post6, pastDw, pastDq, scAt, D.mk', perOf,
      scanLate]))

theorem st_setmax : PStep p L g b su .setmax := by
  intro v kk e d' na r hP hB hB' hub hpc hn
  simp only [succ, Option.some.injEq] at hn
  subst hn
  simp only [passStart]
  refine ite_of (fun _ => ?_) (fun _ => ?_) <;> lp_qk


set_option hygiene false in
/-- The counts at every poll point, by cases. -/
macro "lp_pfc" : tactic => `(tactic| (
  rcases q with ⟨per, h⟩ | t | i | _
  · cases per <;> cases h <;> simp [PF, cls] <;> omega
  · rcases t with ⟨_ | _ | _ | _ | _ | _ | _ | t, ht⟩ <;>
      simp [PF, twc, cls, pastP, inR4, inR5, in6, post6, perOf, scanLate, bt] <;>
      (try split_ifs) <;> omega
  · rcases i with ⟨_ | _ | _ | i, hi⟩ <;> simp [PF, pastDw] <;> omega
  · simp [PF, pastDq]))

set_option hygiene false in
/-- The counts at every poll point across a successful poll, by cases. -/
macro "lp_pfp" : tactic => `(tactic| (
  rcases q with ⟨per, h⟩ | t | i | _
  · cases per <;> cases h <;>
      simp (config := { decide := true }) [PF, cls, okPollAt, Pp.site, Site.pc, slotPc, twPc, pk,
        bt] <;>
      (try split_ifs) <;> omega
  · rcases t with ⟨_ | _ | _ | _ | _ | _ | _ | t, ht⟩ <;>
      simp (config := { decide := true }) [PF, twc, cls, pastP, inR4, inR5, in6, post6, perOf,
        scanLate, bt, okPollAt, Pp.site, Site.pc, slotPc, twPc, pk] <;>
      (try split_ifs) <;> first | omega | (cases c6 su <;> simp_all <;> omega)
  · rcases i with ⟨_ | _ | _ | i, hi⟩ <;>
      simp (config := { decide := true }) [PF, pastDw, okPollAt, Pp.site, Site.pc, bt] <;>
      (try split_ifs) <;> omega
  · simp (config := { decide := true }) [PF, pastDq, okPollAt, Pp.site, Site.pc, bt] <;>
      (try split_ifs) <;> omega))

set_option hygiene false in
/-- Close a quiet step keeping `na` and `r`, the counts by cases. -/
macro "lp_qn" : tactic => `(tactic| (
  refine ⟨na, r, ?_, fun q => ?_⟩
  · simp only [PosS, LateP, LoopP, GrpP, DrainP, isTma, scanLate, SlotIs, scAt, D.mk',
      blk] at hP ⊢
    simp_all
  · rw [quiet_ok rfl hpc q]
    obtain ⟨-, hP⟩ := hP
    simp only [LateP, scanLate, ↓reduceIte, Bool.false_eq_true] at hP
    lp_pfc))

set_option hygiene false in
/-- Split a step's successor and close every quiet branch. -/
macro "lp_sq" : tactic => `(tactic| (
  intro v kk e d' na r hP hB hB' hub hpc hn
  simp (config := { decide := true }) only [succ, word32, ↓reduceIte, Bool.false_eq_true, D.ite,
    D.iteS, scanExit, loopHead, afterTotal, afterTiles, passStart, pgEnter, pkStart, scanLate,
    loopOf, toExit, teElected, teNext, groupEnd, afterTail] at hn
  repeat' split at hn
  all_goals (try (first | (cases hn; done) |
    (simp only [Option.map_some, Option.some.injEq] at hn; subst hn)))
  all_goals first | lp_qk | lp_qn))

theorem st_word {sk : Epilogue.Scan} : PStep p L g b su (.word sk) := by lp_sq
theorem st_down {sk : Epilogue.Scan} : PStep p L g b su (.down sk) := by lp_sq
theorem st_up {sk : Epilogue.Scan} {j : Fin 5} : PStep p L g b su (.up sk j) := by lp_sq
theorem st_pre {l : Bool} : PStep p L g b su (.pre l) := by cases l <;> lp_sq
theorem st_q0 : PStep p L g b su .q0 := by lp_sq
theorem st_q1 : PStep p L g b su .q1 := by lp_sq
theorem st_pgLd {per : Per} {it : Fin 2} : PStep p L g b su (.pgLd per it) := by lp_sq
theorem st_pgSt {per : Per} {it : Fin 2} : PStep p L g b su (.pgSt per it) := by lp_sq
theorem st_ptP {per : Per} {h : Bool} {it : Fin 2} : PStep p L g b su (.ptP per h it) := by lp_sq
theorem st_ptR {per : Per} {h : Bool} {it : Fin 2} : PStep p L g b su (.ptR per h it) := by lp_sq
theorem st_lw {per : Per} {h : Bool} {i : Fin 2} : PStep p L g b su (.lw per h i) := by lp_sq
theorem st_xl {per : Per} {h : Bool} {i : Fin 16} : PStep p L g b su (.xl per h i) := by lp_sq
theorem st_xh {per : Per} {h : Bool} {i : Fin 16} : PStep p L g b su (.xh per h i) := by lp_sq
theorem st_cp {per : Per} {h : Bool} {i : Fin 16} {c : Fin 2} :
    PStep p L g b su (.cp per h i c) := by lp_sq
theorem st_commit {per : Per} {h : Bool} : PStep p L g b su (.commit per h) := by lp_sq
theorem st_total1 : PStep p L g b su (.total .first) := by lp_sq
theorem st_total2 : PStep p L g b su (.total .loop) := by lp_sq
theorem st_total3 : PStep p L g b su (.total .second) := by lp_sq
theorem st_total4 : PStep p L g b su (.total .loop2) := by lp_sq
theorem st_tiles {l : Bool} : PStep p L g b su (.tiles l) := by cases l <;> lp_sq
theorem st_uk : PStep p L g b su .uk := by lp_sq
theorem st_de : PStep p L g b su .de := by lp_sq
theorem st_da : PStep p L g b su .da := by lp_sq

theorem st_dq : PStep p L g b su .dq := by
  intro v kk e d' na r hP hB hB' hub hpc hn
  obtain ⟨pc, kd⟩ := e
  simp only at hpc
  subst hpc
  cases kd <;> simp only [succ, Option.some.injEq, reduceCtorEq] at hn
  rename_i m par ok acq sc
  cases ok <;> simp only [Bool.false_eq_true, ↓reduceIte] at hn <;> subst hn
  · exact ⟨na, r, hP, fun q => by simp [okPollAt, bt]⟩
  · refine ⟨na, r, ?_, fun q => ?_⟩
    · simp only [PosS, DrainP, isTma] at hP ⊢
      simp_all
    · obtain ⟨hb, hP⟩ := hP
      simp only [isTma, forall_const] at hb
      subst hb
      lp_pfp

theorem st_dw {i : Fin 3} : PStep p L g b su (.dw i) := by
  intro v kk e d' na r hP hB hB' hub hpc hn
  obtain ⟨pc, kd⟩ := e
  simp only at hpc
  subst hpc
  cases kd <;> simp only [succ, reduceCtorEq] at hn
  rename_i m par ok acq sc
  cases ok
  · simp only [Bool.false_eq_true, false_and, ↓reduceIte, Option.some.injEq] at hn
    subst hn
    exact ⟨na, r, hP, fun q => by simp [okPollAt, bt]⟩
  · have hP0 := hP
    obtain ⟨-, hP1⟩ := hP0
    simp only [DrainP] at hP1
    cases b <;> fin_cases i <;>
      simp [dwNext, TraceLoader.toExit_wOf, TraceLoader.not14_wOf, D.ite] at hn <;> subst hn <;>
      refine ⟨na, r, ?_, fun q => ?_⟩
    all_goals first
      | lp_pfp
      | (simp only [PosS, DrainP, isTma] at hP ⊢; simp_all)

/-- `D.ite` inside a reset successor. -/
theorem ite_of' {P : D → Prop} {c : Bool} {a b : D} (ha : c = true → P ⟨a.site, a.v, 0⟩)
    (hb : c = false → P ⟨b.site, b.v, 0⟩) :
    P ⟨(D.ite c a b).site, (D.ite c a b).v, 0⟩ := by
  cases c
  · exact hb rfl
  · exact ha rfl

/-- `D.iteS` inside a reset successor. -/
theorem iteS_of' {P : D → Prop} {c : Bool} {a b : D} (ha : c = true → P ⟨a.site, a.v, 0⟩)
    (hb : c = false → P ⟨b.site, b.v, 0⟩) :
    P ⟨(D.iteS c a b).site, (D.iteS c a b).v, 0⟩ := by
  cases c
  · exact hb rfl
  · exact ha rfl

/-- **The tail after the warm rounds** (`afterTail`): the steady rounds or the second pass. -/
theorem nxt_afterTail {s : Site} {v : V} {kk : Fin 2} {na : Nat} {e : Event}
    (hsu : v.su = su) (hna : na = 2 + 2 * nW su) (hS : SlotIs v na)
    (hq : ∀ q : Pp, okPollAt q.site.pc e = false)
    (hpf : ∀ q, PF su b q (.word .second) na = PF su b q s na) :
    Nxt su b s na e (afterTail p L g ⟨s, v, kk⟩) := by
  obtain ⟨hw, h9⟩ := wRv_W su
  have hpf' : ∀ s', sigOf s' = sigOf (.word .second) →
      ∀ q, PF su b q s' na = PF su b q s na + bt (okPollAt q.site.pc e) := by
    intro s' hs' q
    rw [hq q, pf_sig hs', hpf q]; rfl
  unfold afterTail
  refine iteS_of (fun hc => ?_) (fun hc => ?_)
  · have hst : stE su = false := by simp only [stE, wRv, ← hsu, hc, Bool.not_true]
    have hA : na = Atot su := by
      simp only [Atot, nS, hst, hna, Bool.false_eq_true, ↓reduceIte]; omega
    simp only [SlotIs] at hS
    simp only [passStart, ↓reduceIte]
    refine ite_of' (fun _ => ?_) (fun _ => ?_)
    · refine ⟨na, 0, ?_, hpf' _ rfl⟩
      simp [PosS, LateP, scanLate, isTma, hA, SlotIs, hS]
    · refine ⟨na, 0, ?_, hpf' _ rfl⟩
      simp [PosS, LateP, scanLate, isTma, hA, SlotIs, hS]
  · have hst : stE su = true := by simp only [stE, wRv, ← hsu, hc, Bool.not_false]
    have hrnd : warmRounds v = W (wRN su) := by
      rw [show warmRounds v = wRv v.su from rfl, hsu, hw]
    have hS' := hS
    simp only [SlotIs, hna] at hS'
    unfold pgEnter
    refine iteS_of' (fun _ => ?_) (fun _ => ?_)
    · refine ⟨na, wRN su, ?_, hpf' _ rfl⟩
      simp [PosS, LoopP, isTma, blk, hsu, hna, hrnd, hst, hS', SlotIs]
      omega
    · refine ⟨na, wRN su, ?_, hpf' _ rfl⟩
      simp [PosS, LoopP, isTma, blk, hsu, hna, hrnd, hst, hS', SlotIs]
      omega

/-- The Bias parities flipped at group 5's end. -/
abbrev flipV (v : V) : V :=
  { v with bq0 := groupEnd.xori v.bq0 1, bq1 := groupEnd.xori v.bq1 1 }

/-- Group 5's end: the Bias parities flip into the warm block's V half. -/
theorem nxt_ge5 {s : Site} {v : V} {na r : Nat} {e : Event}
    (hP : GrpP su 5 false v na r)
    (hsig : sigOf (.slot .warm true) = sigOf s) (hs : isPollS s = false) (hpc : e.pc = s.pc) :
    Nxt su b s na e (D.mk' (.slot .warm true) (flipV v)) := by
  obtain ⟨hsu, -, h45, -⟩ := hP
  obtain ⟨hna, hr, hrnd, hS, hW, hb0, hb1⟩ := h45 (.inr rfl)
  have h9 := (wRv_W su).2
  refine ⟨na, r, ?_, fun q => pf_quiet hsig hs hpc q na⟩
  have hr' : r < 2 ^ 31 := by simp only [nW, hW, ↓reduceIte] at hr; omega
  have hf := TraceLoader.bq_flip r
  simp only [SlotIs] at hS
  simp only [PosS, LoopP, isTma, flipV, groupEnd.xori, blk, bt, hb1, hb0, hf, hsu, hna,
    hrnd, hW, hS]
  simp [SlotIs]
  omega

end Steps

section Steps2
variable {p : Params} {L : Launch} {g : Nat} {b : Bool} {su : Setup}

set_option hygiene false in
/-- Split a TMA group step's successor. -/
macro "lp_sgrp" : tactic => `(tactic| (
  intro v kk e d' na r hP hB hB' hub hpc hn
  simp (config := { decide := true }) only [succ, ↓reduceIte, Bool.false_eq_true, D.ite,
    teElected, teNext, groupEnd] at hn
  repeat' split at hn
  all_goals (try (first | (cases hn; done) |
    (simp only [Option.map_some, Option.some.injEq] at hn; subst hn)))))

/-- The counts of group 6's sites are those of the second pass. -/
theorem pf_g6 {s : Site} {na : Nat} (h6 : in6 s = true) (hp : post6 s = false)
    (hP : pastP s 0 = false ∧ pastP s 1 = false ∧ pastP s 2 = false ∧ pastP s 3 = false)
    (h4 : inR4 s = false) (h5 : inR5 s = false) (hd : ∀ i, pastDw s i = false)
    (hq : pastDq s = false) (hc : c6 su = true) (hna : 2 ≤ na) (q : Pp) :
    PF su b q (.word .second) na = PF su b q s na := by
  obtain ⟨p0, p1, p2, p3⟩ := hP
  rcases q with ⟨per, v⟩ | ⟨t, ht⟩ | ⟨i, hi⟩ | _
  · rfl
  · simp only [PF, twc]
    rcases t with _ | _ | _ | _ | _ | _ | _ | t <;>
      simp_all [pastP, inR4, inR5, in6, post6, scanLate, bt]
  · simp only [PF, hd]; simp [pastDw]
  · simp only [PF, hq]; simp [pastDq]

theorem st_te52 : PStep p L g b su (.te 5 2) := by
  lp_sgrp
  · lp_qk
  · exact nxt_ge5 hP.2 rfl rfl hpc

theorem st_te62 : PStep p L g b su (.te 6 2) := by
  lp_sgrp
  · lp_qk
  · obtain ⟨-, hsu, -, -, h6⟩ := hP
    obtain ⟨hna, hS, -, hc⟩ := h6 rfl
    exact nxt_afterTail hsu hna hS (quiet_ok rfl hpc)
      (pf_g6 rfl rfl ⟨rfl, rfl, rfl, rfl⟩ rfl rfl (fun _ => rfl) rfl hc (by omega))

theorem st_tc51 : PStep p L g b su (.tc 5 1) := by
  lp_sgrp
  exact nxt_ge5 hP.2 rfl rfl hpc

theorem st_tc61 : PStep p L g b su (.tc 6 1) := by
  lp_sgrp
  obtain ⟨-, hsu, -, -, h6⟩ := hP
  obtain ⟨hna, hS, -, hc⟩ := h6 rfl
  exact nxt_afterTail hsu hna hS (quiet_ok rfl hpc)
    (pf_g6 rfl rfl ⟨rfl, rfl, rfl, rfl⟩ rfl rfl (fun _ => rfl) rfl hc (by omega))

theorem st_te {t : Fin 7} {i : Fin 3} : PStep p L g b su (.te t i) := by
  fin_cases t <;> fin_cases i
  all_goals first | exact st_te52 | exact st_te62 | lp_sq

theorem st_tc {t : Fin 7} {c : Fin 2} : PStep p L g b su (.tc t c) := by
  fin_cases t <;> fin_cases c
  all_goals first | exact st_tc51 | exact st_tc61 | lp_sq

theorem st_ta {t : Fin 7} : PStep p L g b su (.ta t) := by fin_cases t <;> lp_sq

/-- The round's range at a K/V-loop state, from the body facts. -/
theorem rnd_range {d : D} {per : Per} (hB : BF su d) (hp : perOf d.site = some per)
    {r : Nat} (hrnd : d.v.rnd = W r) (hr : r < 2 ^ 31) :
    (per = .warm → r < wRN su) ∧
      (per = .steady → wRN su ≤ r ∧ r < (r32 su.r31).toNat) := by
  have hsu := bf_su hB (by rw [hp]; rfl)
  have hR := bf_rnd hB (by rw [hp]; rfl)
  obtain ⟨hw, h9⟩ := wRv_W su
  have hwr : warmRounds d.v = W (wRN su) := by
    rw [show warmRounds d.v = wRv d.v.su from rfl, hsu, hw]
  have e1 : (r32 (W r)).toNat = r := lp_r32_W' (by omega)
  have e2 : (r32 (W (wRN su))).toNat = wRN su := lp_r32_W' (by omega)
  unfold RndOk at hR
  rw [hp] at hR
  cases per
  · exact ⟨nofun, nofun⟩
  · simp only [hrnd, hwr, e1, e2] at hR
    exact ⟨fun _ => hR, nofun⟩
  · simp only [hrnd, hwr, e1, e2, hsu] at hR
    exact ⟨nofun, fun _ => hR⟩

theorem st_slot {per : Per} {h : Bool} : PStep p L g b su (.slot per h) := by
  intro v kk e d' na r hP hB hB' hub hpc hn
  obtain ⟨pc, kd⟩ := e
  simp only at hpc
  subst hpc
  cases kd <;> simp only [succ, Option.some.injEq, reduceCtorEq] at hn
  rename_i m par ok acq sc
  cases ok <;> simp only [Bool.false_eq_true, ↓reduceIte] at hn <;> subst hn
  · exact ⟨na, r, hP, fun q => by simp [okPollAt, bt]⟩
  · refine ⟨na + 1, r, ?_, fun q => ?_⟩
    · have h' := hP.2
      show PosS su b (.ptP per h 0) v (na + 1) r
      simp only [PosS, isTma, Bool.false_eq_true, false_implies, true_and]
      simp only [LoopP] at h' ⊢
      obtain ⟨a1, a2, a3⟩ := h'
      exact ⟨a1, by omega, a3⟩
    · obtain ⟨-, hsu, hna, hR, hW, hS, -⟩ := hP
      have h9 := (wRv_W su).2
      cases per
      · cases h <;> simp only [blk, bt, Bool.false_eq_true, ↓reduceIte] at hna <;> lp_pfp
      · obtain ⟨hrnd, hr31, -⟩ := hR (by decide)
        have hr := (rnd_range hB rfl hrnd hr31).1 rfl
        have hw : nW su = wRN su := by simp [nW, hW rfl]
        cases h <;> simp only [blk, bt, Bool.false_eq_true, ↓reduceIte] at hna <;> lp_pfp
      · obtain ⟨hrnd, hr31, -⟩ := hR (by decide)
        have hr := ((rnd_range hB rfl hrnd hr31).2 rfl).1
        cases h <;> simp only [blk, bt, Bool.false_eq_true, ↓reduceIte] at hna <;> lp_pfp

theorem st_tw {t : Fin 7} : PStep p L g b su (.tw t) := by
  intro v kk e d' na r hP hB hB' hub hpc hn
  obtain ⟨pc, kd⟩ := e
  simp only at hpc
  subst hpc
  cases kd <;> simp only [succ, Option.some.injEq, reduceCtorEq] at hn
  rename_i m par ok acq sc
  cases ok <;> simp only [Bool.false_eq_true, ↓reduceIte] at hn <;> subst hn
  · exact ⟨na, r, hP, fun q => by simp [okPollAt, bt]⟩
  · refine ⟨na, r, ?_, fun q => ?_⟩
    · simp only [PosS, isTma] at hP ⊢
      exact hP
    · obtain ⟨hb, -, h03, h45, h6⟩ := hP
      obtain rfl : b = false := hb rfl
      have h9 := (wRv_W su).2
      have ht : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 := by
        fin_cases t <;> simp
      rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · obtain ⟨hna, -⟩ := h03 (by simp)
        lp_pfp
      · obtain ⟨hna, -⟩ := h03 (by simp)
        lp_pfp
      · obtain ⟨hna, -⟩ := h03 (by simp)
        lp_pfp
      · obtain ⟨hna, -⟩ := h03 (by simp)
        lp_pfp
      · obtain ⟨hna, hr, -⟩ := h45 (by simp)
        lp_pfp
      · obtain ⟨hna, hr, -⟩ := h45 (by simp)
        lp_pfp
      · obtain ⟨hna, -⟩ := h6 (by simp)
        lp_pfp
theorem st_vote {l : Bool} : PStep p L g b su (.vote l) := by cases l <;> lp_sq
theorem st_rwSt {per : Per} {it : Fin 2} : PStep p L g b su (.rwSt per it) := by lp_sq
theorem st_ptS {per : Per} {h : Bool} {it : Fin 2} : PStep p L g b su (.ptS per h it) := by lp_sq

theorem nxt_eta {s : Site} {na : Nat} {e : Event} {d : D} (k : Fin 2) (h : Nxt su b s na e d) :
    Nxt su b s na e ⟨d.site, d.v, k⟩ := h

/-- The counts of a K/V-loop site of the prime or warm block are those of the second pass when
group 6 does not run. -/
theorem pf_post {s : Site} {na : Nat} (hc : b = true ∨ c6 su = false) (h2 : 2 ≤ na)
    (hsig : sigOf s = [false, false, false, false, false, false, false, false, false, false, false,
      false]) (q : Pp) :
    PF su b q (.word .second) na = PF su b q s na := by
  simp only [sigOf, List.cons.injEq] at hsig
  obtain ⟨p0, p1, p2, p3, h4, h5, h6, h7, d0, d1, d2, dq, -⟩ := hsig
  rcases q with ⟨per, v⟩ | ⟨t, ht⟩ | ⟨i, hi⟩ | _
  · rfl
  · rcases hc with rfl | hc
    · simp [PF]
    · simp only [PF, twc]
      rcases t with _ | _ | _ | _ | _ | _ | _ | t <;>
        simp_all [pastP, inR4, inR5, in6, post6, scanLate, bt]
  · rcases i with _ | _ | _ | i <;> simp_all [PF, pastDw]
    omega
  · simp_all [PF, pastDq]

theorem st_arrive_pf : PStep p L g b su (.arrive .prime false) := by
  intro v kk e d' na r hP hB hB' hub hpc hn
  simp only [succ, afterArrive, TraceLoader.not14_wOf, Option.some.injEq] at hn
  subst hn
  cases b
  · simp only [D.ite, Bool.false_eq_true, ↓reduceIte]
    lp_qk
  · simp only [D.ite, ↓reduceIte]
    lp_qn

theorem st_arrive_sf : PStep p L g b su (.arrive .steady false) := by
  intro v kk e d' na r hP hB hB' hub hpc hn
  simp only [succ, afterArrive, Option.some.injEq] at hn
  subst hn
  lp_qk

theorem st_arrive_wf : PStep p L g b su (.arrive .warm false) := by
  intro v kk e d' na r hP hB hB' hub hpc hn
  simp only [succ, afterArrive, TraceLoader.not14_wOf, Option.some.injEq] at hn
  subst hn
  cases b
  · simp only [D.ite, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨-, hsu, hna, hR, hW, -, hbq⟩ := hP
    obtain ⟨hrnd, hr31, hS⟩ := hR (by decide)
    have hr := (rnd_range hB rfl hrnd hr31).1 rfl
    obtain ⟨-, hbw⟩ := hbq rfl
    obtain ⟨hb0, hb1⟩ := hbw rfl
    have hw : nW su = wRN su := by simp [nW, hW rfl]
    refine ⟨na, r, ?_, fun q =>
      pf_quiet (s := .arrive .warm false) (s' := .tw 4) rfl rfl hpc q na⟩
    simp only [blk, bt_false] at hna hS hb0
    dsimp only [PosS, GrpP, D.mk']
    refine ⟨fun _ => rfl, hsu, fun h => absurd h (by decide),
      fun _ => ⟨by omega, by omega, hrnd, hS, hW rfl, by simpa using hb0, hb1⟩,
      fun h => absurd h (by decide)⟩
  · simp only [D.ite, ↓reduceIte]
    lp_qn

theorem st_arrive_pt : PStep p L g b su (.arrive .prime true) := by
  intro v kk e d' na r hP hB hB' hub hpc hn
  simp only [succ, afterArrive, afterPrime, Option.some.injEq] at hn
  subst hn
  obtain ⟨-, hsu, hna, -, -, -, hbq⟩ := hP
  simp only [blk, bt, ↓reduceIte] at hna
  have hS2 : (i32 2 : BitVec 64) = BitVec.ofNat 64 (2 % 3) ∧
      (i32 1 : BitVec 64) = BitVec.ofNat 64 ((2 / 3 + 1) % 2) := by decide
  refine iteS_of (fun hc => ?_) (fun hc => ?_)
  · have hW : isW su = false := by simp [isW, ← hsu, hc]
    have hc6 : c6 su = false := c6_of_lt (by rw [← hsu]; exact hc)
    have hn0 : nW su = 0 := by simp [nW, hW]
    apply nxt_eta
    unfold afterWarm
    refine iteS_of' (fun hc' => ?_) (fun hc' => ?_)
    · apply nxt_eta
      exact nxt_afterTail hsu (by omega) (by rw [hna]; exact hS2) (quiet_ok rfl hpc)
        (pf_post (.inr hc6) (by omega) rfl)
    · exfalso
      simp only [c6] at hc6
      simp [hsu, hc6] at hc'
  · have hW : isW su = true := by simp [isW, ← hsu, hc]
    apply nxt_eta
    unfold pgEnter
    refine iteS_of' (fun _ => ?_) (fun _ => ?_) <;>
    · refine ⟨na, 0, ?_, fun q => pf_quiet rfl rfl hpc q na⟩
      simp only [PosS, LoopP, isTma, blk, bt, SlotIs]
      cases b
      · obtain ⟨hb0, -⟩ := hbq rfl
        simp [hsu, hna, hW, hb0 rfl]
      · simp [hsu, hna, hW]

theorem st_arrive_wt : PStep p L g b su (.arrive .warm true) := by
  intro v kk e d' na r hP hB hB' hub hpc hn
  simp only [succ, afterArrive, warmEnd, Option.some.injEq] at hn
  subst hn
  obtain ⟨-, hsu, hna, hR, hW, -, hbq⟩ := hP
  obtain ⟨hrnd, hr31, hS⟩ := hR (by decide)
  have hr := (rnd_range hB rfl hrnd hr31).1 rfl
  have hw : nW su = wRN su := by simp [nW, hW rfl]
  have h9 := (wRv_W su).2
  simp only [blk, bt_true] at hna hS
  have hSr : SlotIs (roundV v) (2 + 2 * (r + 1)) := by
    have := TraceLoader.SlotIs.round hS
    rwa [show 2 + 2 * r + 2 = 2 + 2 * (r + 1) by omega] at this
  have hrnd' : addi v.rnd 1 = W (r + 1) := by rw [hrnd]; exact addi1_W (by omega)
  refine iteS_of (fun hc => ?_) (fun hc => ?_)
  · apply nxt_eta
    unfold pgEnter
    refine iteS_of' (fun _ => ?_) (fun _ => ?_) <;>
    · refine ⟨na, r + 1, ?_, fun q => pf_quiet rfl rfl hpc q na⟩
      simp only [PosS]
      refine ⟨by simp [isTma], ?_⟩
      simp only [LoopP, blk]
      refine ⟨hsu, by simp; omega, fun _ => ⟨hrnd', by omega, hSr⟩, fun _ => hW rfl, nofun,
        fun hb => ⟨nofun, fun _ => ?_⟩⟩
      obtain ⟨-, hbw⟩ := hbq hb
      obtain ⟨hb0, hb1⟩ := hbw rfl
      simp only [bt_false, bt_true, add_zero] at hb0 ⊢
      exact ⟨hb0, hb1⟩
  · have hx : r + 1 = wRN su := by
      refine warm_exit (by omega) ?_
      rw [← hrnd, show wRv su = warmRounds v by rw [← hsu]]
      exact hc
    have hna' : na = 2 + 2 * nW su := by omega
    have e2 : na = 2 + 2 * (r + 1) := by omega
    have hSr' : SlotIs (roundV v) na := by rw [e2]; exact hSr
    apply nxt_eta
    unfold afterWarm
    refine iteS_of' (fun hc' => ?_) (fun hc' => ?_)
    · apply nxt_eta
      have hc6 : b = true ∨ c6 su = false := by
        cases b
        · right
          simp only [TraceLoader.not14_wOf, Bool.false_or, Bool.not_eq_eq_eq_not, Bool.not_true]
            at hc'
          simpa [c6, hsu, blocks] using hc'
        · exact .inl rfl
      exact nxt_afterTail hsu hna' hSr' (quiet_ok rfl hpc) (pf_post hc6 (by omega) rfl)
    · have hb : b = false := by
        cases b
        · rfl
        · simp [TraceLoader.not14_wOf] at hc'
      subst hb
      have hc6 : c6 su = true := by
        simp only [TraceLoader.not14_wOf, Bool.false_or, Bool.not_eq_eq_eq_not, Bool.not_false]
          at hc'
        simpa [c6, hsu, blocks] using hc'
      obtain ⟨-, hbw⟩ := hbq rfl
      obtain ⟨hb0, -⟩ := hbw rfl
      refine ⟨na, r, ?_, fun q =>
        pf_quiet (s := .arrive .warm true) (s' := .tw 6) rfl rfl hpc q na⟩
      simp only [PosS]
      refine ⟨by simp, ?_⟩
      simp only [GrpP]
      refine ⟨hsu, fun h => absurd h (by decide), fun h => absurd h (by decide), fun _ =>
        ⟨hna', hSr', ?_, hc6⟩⟩
      simp only [bt_true] at hb0
      rw [hb0, hw, ← hx]

theorem st_arrive_st : PStep p L g b su (.arrive .steady true) := by
  intro v kk e d' na r hP hB hB' hub hpc hn
  simp only [succ, afterArrive, steadyEnd, Option.some.injEq] at hn
  subst hn
  obtain ⟨-, hsu, hna, hR, -, hst, -⟩ := hP
  obtain ⟨hrnd, hr31, hS⟩ := hR (by decide)
  obtain ⟨hr0, hr1⟩ := (rnd_range hB rfl hrnd hr31).2 rfl
  obtain ⟨h31, -⟩ := stE_pos (hst rfl)
  simp only [blk, bt_true] at hna hS
  have hSr : SlotIs (roundV v) (2 + 2 * nW su + 2 * (r + 1 - wRN su)) := by
    have := TraceLoader.SlotIs.round hS
    rwa [show 2 + 2 * nW su + 2 * (r - wRN su) + 2 = 2 + 2 * nW su + 2 * (r + 1 - wRN su)
      by omega] at this
  have hrnd' : addi v.rnd 1 = W (r + 1) := by rw [hrnd]; exact addi1_W (by omega)
  refine iteS_of (fun hc => ?_) (fun hc => ?_)
  · apply nxt_eta
    unfold pgEnter
    refine iteS_of' (fun _ => ?_) (fun _ => ?_) <;>
    · refine ⟨na, r + 1, ?_, fun q => pf_quiet rfl rfl hpc q na⟩
      simp only [PosS]
      refine ⟨by simp [isTma], ?_⟩
      simp only [LoopP, blk]
      exact ⟨hsu, by simp; omega, fun _ => ⟨hrnd', by omega, hSr⟩, nofun, fun _ => hst rfl,
        fun _ => ⟨nofun, nofun⟩⟩
  · have hx : r + 1 = (r32 su.r31).toNat := by
      refine steady_exit hr1 h31 ?_
      rw [← hrnd, ← hsu]
      exact hc
    have hA : na = Atot su := by simp only [Atot, nS, hst rfl, ↓reduceIte]; omega
    have hSr' : SlotIs (roundV v) na := by
      rw [show na = 2 + 2 * nW su + 2 * (r + 1 - wRN su) by omega]; exact hSr
    apply nxt_eta
    simp only [passStart, ↓reduceIte]
    simp only [SlotIs] at hSr'
    refine ite_of (fun _ => ?_) (fun _ => ?_)
    · refine ⟨na, 0, ?_, fun q => pf_quiet rfl rfl hpc q na⟩
      simp [PosS, LateP, scanLate, isTma, hA, SlotIs, hSr']
    · refine ⟨na, 0, ?_, fun q => pf_quiet rfl rfl hpc q na⟩
      simp [PosS, LateP, scanLate, isTma, hA, SlotIs, hSr']

theorem st_arrive {per : Per} {h : Bool} : PStep p L g b su (.arrive per h) := by
  cases per <;> cases h
  · exact st_arrive_pf
  · exact st_arrive_pt
  · exact st_arrive_wf
  · exact st_arrive_wt
  · exact st_arrive_sf
  · exact st_arrive_st

theorem st_exit : PStep p L g b su .exit := by
  intro v kk e d' na r hP hB hB' hub hpc hn
  simp only [succ] at hn
  cases hn

/-- **The step at every site.** -/
theorem pstep (s : Site) : PStep p L g b su s := by
  cases s with
  | setmax => exact st_setmax
  | word sk => exact st_word
  | down sk => exact st_down
  | up sk i => exact st_up
  | total sk => cases sk
                · exact st_total1
                · exact st_total2
                · exact st_total3
                · exact st_total4
  | vote l => exact st_vote
  | pre l => exact st_pre
  | tiles l => exact st_tiles
  | q0 => exact st_q0
  | q1 => exact st_q1
  | uk => exact st_uk
  | pgLd per it => exact st_pgLd
  | pgSt per it => exact st_pgSt
  | rwSt per it => exact st_rwSt
  | slot per v => exact st_slot
  | ptP per v it => exact st_ptP
  | ptR per v it => exact st_ptR
  | ptS per v it => exact st_ptS
  | lw per v h => exact st_lw
  | xl per v i => exact st_xl
  | xh per v i => exact st_xh
  | cp per v i c => exact st_cp
  | commit per v => exact st_commit
  | arrive per v => exact st_arrive
  | tw t => exact st_tw
  | te t i => exact st_te
  | ta t => exact st_ta
  | tc t c => exact st_tc
  | dw i => exact st_dw
  | dq => exact st_dq
  | de => exact st_de
  | da => exact st_da
  | exit => exact st_exit

end Steps2


/-! ## The invariant along the trace -/

section Lift
variable {p : Params} {L : Launch} {m : Mem0} {X : Execution} {S : CollSched L}

/-- The lane's reference tile setup. -/
abbrev suR (p : Params) (L : Launch) (g : Nat) : Setup := Loader.setup p L g (vRef p L g)

/-- **The poll-count invariant** at a loader state before event `k`. -/
@[expose] def PInv (p : Params) (L : Launch) (X : Execution) (g : Nat) (b : Bool) (d : D)
    (k : Nat) : Prop :=
  k < (X.tr g).length → ∃ na r, PosS (suR p L g) b d.site d.v na r ∧
    ∀ q : Pp, pollRound q.site.pc ((X.tr g).take k) = PF (suR p L g) b q d.site na

theorem bf_of {g : Nat} {b : Bool} (hbody : BodyAt p L X S g b)
    (hrb : ∀ k, RecvBefore L X S g k) {k : Nat} {d : D} (hk : k < (X.tr g).length)
    (hσ : Frame.stateAt (Thread.ctl p L) X g k = some (some (.inr ⟨.loader b, d⟩))) :
    BF (suR p L g) d := fun hp =>
  let h := hbody k d hk hσ (hrb k) hp
  ⟨h.1, h.2.2.1⟩

theorem pf_zero (su : Setup) (b : Bool) (q : Pp) : PF su b q .setmax 0 = 0 := by
  rcases q with ⟨per, v⟩ | t | i | _
  · cases per <;> cases v <;> simp [PF, cls]
  · simp [PF, twc, cls, pastP, inR4, inR5, in6, post6, perOf]
  · simp [PF, pastDw]
  · simp [PF, pastDq]

theorem okPoll_start {x : Nat} {e : Event} {j : Nat} (h : TraceStart.StartKind L X g j e) :
    okPollAt x e = false := by
  obtain ⟨pc, kd⟩ := e
  rcases h with ⟨_, _, _, _, _, _, h⟩ | ⟨_, _, h⟩ | ⟨_, h, -⟩ | h | h <;>
    (simp only at h; subst h; rfl)

/-- **The invariant holds at every loader state.** -/
theorem pinv (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X) {g : Nat} {b : Bool}
    (hg : g < L.threads) (hbody : BodyAt p L X S g b) (hrb : ∀ k, RecvBefore L X S g k) :
    ∀ k d, k ≤ (X.tr g).length →
      Frame.stateAt (Thread.ctl p L) X g k = some (some (.inr ⟨.loader b, d⟩)) →
      PInv p L X g b d k := by
  refine Thread.lift (R := Thread.roleCtl p L) (i := .loader b)
    (fun d k => PInv p L X g b d k) ?_ ?_
  · intro k s e hs he h1 _
    refine ⟨0, 0, ⟨nofun, rfl⟩, fun q => ?_⟩
    change pollRound _ _ = PF _ _ q .setmax 0
    rw [pf_zero]
    exact TraceStart.start_countP hp hX hg hs _ (fun j e _ h => okPoll_start h)
      (fun e x h => by obtain ⟨pc, kd⟩ := e; simp only at h; subst h; rfl)
  · intro k d e d' hσ hP he hn hlen
    change succ p L g (wOf b) d e = some (some d') at hn
    have hk : k < (X.tr g).length := by omega
    obtain ⟨na, r, hpos, hcnt⟩ := hP hk
    have hub := Thread.not_last hX he hlen
    obtain ⟨t, ins, o, hat, hinv, hc, hf⟩ := Thread.fires hp hX he hub hσ
    have hpc : e.pc = d.site.pc := PTX.Proof.fires_event_pc hf
    have hσ' : Frame.stateAt (Thread.ctl p L) X g (k + 1) =
        some (some (.inr ⟨.loader b, d'⟩)) := by
      rw [Thread.step_role (R := Thread.roleCtl p L) hσ he]
      change (succ p L g (wOf b) d e).map _ = _
      rw [hn]; rfl
    have hB := bf_of hbody hrb hk hσ
    have hB' := bf_of hbody hrb hlen hσ'
    rcases d with ⟨s, v, kk⟩
    obtain ⟨na', r', hpos', hpf⟩ := pstep s v kk e d' na r hpos hB hB' hub hpc hn
    refine ⟨na', r', hpos', fun q => ?_⟩
    change ((X.tr g).take (k + 1)).countP (okPollAt _) = _
    rw [Thread.countP_succ he, hpf q]
    change pollRound _ _ + _ = _
    rw [hcnt q]
    rfl

end Lift


/-! ## The poll rows -/

open Iface (Mb)

/-- The empty barrier of ring packet `j` and its parity. -/
@[expose] def kvE (L : Launch) (c j : Nat) : Loc × Nat :=
  (Mb.loc L c (.kvEmpty ⟨j % 3, Nat.mod_lt _ (by decide)⟩), (j / 3 + 1) % 2)

/-- The object and parity of a loader poll at `pc` in round `n` (CTA `c`, tile setup `su`,
`pk`: the first pass picks a tile). -/
@[expose] def pollRAt (L : Launch) (su : Setup) (pk : Bool) (c pc n : Nat) : Loc × Nat :=
  let A := if pk then Atot su else 0
  if pc = 517 then kvE L c 0
  else if pc = 782 then kvE L c 1
  else if pc = 960 then kvE L c (2 + 2 * n)
  else if pc = 1206 then kvE L c (3 + 2 * n)
  else if pc = 1430 then kvE L c (2 + 2 * nW su + 2 * n)
  else if pc = 1611 then kvE L c (3 + 2 * nW su + 2 * n)
  else if pc = 679 then (Mb.loc L c (.qEmpty 0), 1)
  else if pc = 704 then (Mb.loc L c (.biasEmpty 0), 1)
  else if pc = 730 then (Mb.loc L c (.qEmpty 1), 1)
  else if pc = 756 then (Mb.loc L c (.biasEmpty 1), 1)
  else if pc = 1146 then (Mb.loc L c (.biasEmpty 0), n % 2)
  else if pc = 1175 then (Mb.loc L c (.biasEmpty 1), n % 2)
  else if pc = 1361 then (Mb.loc L c (.biasEmpty 0), nW su % 2)
  else if pc = 1866 then kvE L c A
  else if pc = 1877 then kvE L c (A + 1)
  else if pc = 1888 then kvE L c (A + 2)
  else if pc = 1893 then (Mb.loc L c (.qEmpty 1), if pk then 0 else 1)
  else (Mb.loc L c (.qEmpty 0), 0)

/-- The CTA's reference tile setup (its first lane's). -/
abbrev suC (p : Params) (L : Launch) (c : Nat) : Setup := suR p L (c * L.block)

/-- **The loader warps' poll row**: the object and parity of a poll at `pc` in round `n`. -/
@[expose] def ldPollR (p : Params) (L : Launch) (c _w pc n : Nat) : Loc × Nat :=
  pollRAt L (suC p L c) (picks p c) c pc n

/-- The poll point of a site. -/
@[expose] def ppOf : Site → Pp
  | .slot per h => .sl per h
  | .tw t => .tw t
  | .dw i => .dw i
  | _ => .dq

section Row
variable {p : Params} {L : Launch} {m : Mem0} {g : Nat} {b : Bool} {su : Setup}

theorem trunc_par {n : Nat} : (truncBits 32 (BitVec.ofNat 64 n)).toNat % 2 % 2 = n % 2 := by
  simp only [truncBits, BitVec.toNat_ofNat]; omega

/-- The row of a ring-slot wait on packet `j`. -/
theorem row_kv (hp : Pre p L m) {v : V} {j : Nat} (hS : TraceLoader.SlotIs v j) :
    kvE L (g / L.block) j =
      (smLoc L g (addi (add32 (sbW L) (shl v.slot 3)) 56) 0,
        (truncBits 32 v.par).toNat % 2 % 2) := by
  rw [hS.1, hS.2, TraceLoader.loc_kvE hp, trunc_par, Nat.mod_mod]
  rfl

theorem row_kv1 (hp : Pre p L m) {v : V} {j : Nat} (hS : TraceLoader.SlotIs v j) :
    kvE L (g / L.block) (j + 1) =
      (smLoc L g (addi (add32 (sbW L) (shl (nslot v.slot) 3)) 56) 0,
        (truncBits 32 (npar v.slot v.par)).toNat % 2 % 2) := by
  obtain ⟨h1, h2⟩ := hS.next
  rw [h1, h2, TraceLoader.loc_kvE hp, trunc_par, Nat.mod_mod]
  rfl

theorem row_kv2 (hp : Pre p L m) {v : V} {j : Nat} (hS : TraceLoader.SlotIs v j) :
    kvE L (g / L.block) (j + 2) =
      (smLoc L g (addi (add32 (sbW L) (shl (nslot (nslot v.slot)) 3)) 56) 0,
        (truncBits 32 (npar (nslot v.slot) (npar v.slot v.par))).toNat % 2 % 2) := by
  obtain ⟨h1, h2⟩ := hS.next
  rw [h1, h2, TraceLoader.nslot_mod, TraceLoader.npar_mod, TraceLoader.loc_kvE hp, trunc_par,
    Nat.mod_mod]
  rfl

set_option hygiene false in
/-- Evaluate the row's program-counter chain. -/
macro "lp_rowpc" : tactic => `(tactic| (
  simp (config := { decide := true }) only [pollRAt, ppOf, Site.pc, slotPc, twPc, pk,
    waitWords, List.getD_cons_zero, List.getD_cons_succ, ↓reduceIte]))

/-- **The row at a poll site.** -/
theorem row_site (hp : Pre p L m) (pick : Bool) (s : Site) (v : V) (kk : Fin 2) (na r : Nat)
    (hs : isPollS s = true) (hpos : PosS su b s v na r) (hB : BF su ⟨s, v, kk⟩)
    (hpk : ((∃ i, s = .dw i) ∨ s = .dq) → (v.qp = 0 ↔ pick = true)) :
    pollRAt L su pick (g / L.block) s.pc (PF su b (ppOf s) s na) =
      (smLoc L g (waitWords L v s).1 0, (truncBits 32 (waitWords L v s).2).toNat % 2 % 2) := by
  have h9 := (wRv_W su).2
  cases s with
  | slot per h =>
    obtain ⟨-, hsu, hna, hR, hW, hst, -⟩ := hpos
    cases per
    · simp only [blk, bt] at hna
      cases h
      · have hn : PF su b (ppOf (.slot .prime false)) (.slot .prime false) na = 0 := by
          simp [PF, ppOf, cls, hna]
        rw [hn]; lp_rowpc
        simp only [kvE]
        rw [TraceLoader.loc_addi' hp (.kvEmpty 0) (by rfl)]
        exact Prod.ext rfl
          (by change (0 / 3 + 1) % 2 = (truncBits 32 (i32 1)).toNat % 2 % 2; decide)
      · have hn : PF su b (ppOf (.slot .prime true)) (.slot .prime true) na = 0 := by
          simp [PF, ppOf, cls, hna]
        rw [hn]; lp_rowpc
        simp only [kvE]
        rw [TraceLoader.loc_addi' hp (.kvEmpty 1) (by rfl)]
        exact Prod.ext rfl
          (by change (1 / 3 + 1) % 2 = (truncBits 32 (i32 1)).toNat % 2 % 2; decide)
    · obtain ⟨hrnd, hr31, hS⟩ := hR (by decide)
      have hr := (rnd_range hB rfl hrnd hr31).1 rfl
      have hw : nW su = wRN su := by simp [nW, hW rfl]
      simp only [blk] at hna hS
      cases h
      · have hn : PF su b (ppOf (.slot .warm false)) (.slot .warm false) na = r := by
          simp [PF, ppOf, cls, hna]; omega
        rw [hn]; lp_rowpc
        exact row_kv hp hS
      · have hn : PF su b (ppOf (.slot .warm true)) (.slot .warm true) na = r := by
          simp [PF, ppOf, cls, hna]; omega
        rw [hn]; lp_rowpc
        rw [show 3 + 2 * r = 2 + 2 * r + 1 by omega]
        exact row_kv1 hp hS
    · obtain ⟨hrnd, hr31, hS⟩ := hR (by decide)
      have hr := ((rnd_range hB rfl hrnd hr31).2 rfl).1
      simp only [blk] at hna hS
      cases h
      · have hn : PF su b (ppOf (.slot .steady false)) (.slot .steady false) na = r - wRN su := by
          simp [PF, ppOf, cls, hna]; omega
        rw [hn]; lp_rowpc
        exact row_kv hp hS
      · have hn : PF su b (ppOf (.slot .steady true)) (.slot .steady true) na = r - wRN su := by
          simp [PF, ppOf, cls, hna]; omega
        rw [hn]; lp_rowpc
        rw [show 3 + 2 * nW su + 2 * (r - wRN su) = 2 + 2 * nW su + 2 * (r - wRN su) + 1 by
          omega]
        exact row_kv1 hp hS
  | tw t =>
    obtain ⟨hb, hsu, h03, h45, h6⟩ := hpos
    obtain rfl : b = false := hb rfl
    have ht : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 := by
      fin_cases t <;> simp
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · obtain ⟨hna, -⟩ := h03 (by simp)
      have hn : PF su false (ppOf (.tw 0)) (.tw 0) na = 0 := by simp [PF, ppOf, twc, hna, pastP]
      rw [hn]; lp_rowpc
      rw [TraceLoader.loc_addi' hp (.qEmpty 0) (by rfl)]
      exact Prod.ext rfl (by change 1 = (truncBits 32 (i32 1)).toNat % 2 % 2; decide)
    · obtain ⟨hna, -⟩ := h03 (by simp)
      have hn : PF su false (ppOf (.tw 1)) (.tw 1) na = 0 := by simp [PF, ppOf, twc, hna, pastP]
      rw [hn]; lp_rowpc
      rw [TraceLoader.loc_addi' hp (.biasEmpty 0) (by rfl)]
      exact Prod.ext rfl (by change 1 = (truncBits 32 (i32 1)).toNat % 2 % 2; decide)
    · obtain ⟨hna, -⟩ := h03 (by simp)
      have hn : PF su false (ppOf (.tw 2)) (.tw 2) na = 0 := by simp [PF, ppOf, twc, hna, pastP]
      rw [hn]; lp_rowpc
      rw [TraceLoader.loc_addi' hp (.qEmpty 1) (by rfl)]
      exact Prod.ext rfl (by change 1 = (truncBits 32 (i32 1)).toNat % 2 % 2; decide)
    · obtain ⟨hna, -⟩ := h03 (by simp)
      have hn : PF su false (ppOf (.tw 3)) (.tw 3) na = 0 := by simp [PF, ppOf, twc, hna, pastP]
      rw [hn]; lp_rowpc
      rw [TraceLoader.loc_addi' hp (.biasEmpty 1) (by rfl)]
      exact Prod.ext rfl (by change 1 = (truncBits 32 (i32 1)).toNat % 2 % 2; decide)
    · obtain ⟨hna, hr, -, -, -, hb0, -⟩ := h45 (by simp)
      have hn : PF su false (ppOf (.tw 4)) (.tw 4) na = r := by
        simp [PF, ppOf, twc, hna, cls, inR4]; omega
      rw [hn]; lp_rowpc
      rw [TraceLoader.loc_addi' hp (.biasEmpty 0) (by rfl), hb0, trunc_par, Nat.mod_mod]; rfl
    · obtain ⟨hna, hr, -, -, -, hb0, hb1⟩ := h45 (by simp)
      have hn : PF su false (ppOf (.tw 5)) (.tw 5) na = r := by
        simp [PF, ppOf, twc, hna, cls, inR5]; omega
      rw [hn]; lp_rowpc
      rw [TraceLoader.loc_addi' hp (.biasEmpty 1) (by rfl), hb1, hb0, trunc_par, Nat.mod_mod]; rfl
    · obtain ⟨hna, -, hb0, -⟩ := h6 (by simp)
      have hn : PF su false (ppOf (.tw 6)) (.tw 6) na = 0 := by
        simp [PF, ppOf, twc, in6, post6, perOf]
      rw [hn]; lp_rowpc
      rw [TraceLoader.loc_addi' hp (.biasEmpty 0) (by rfl), hb0, trunc_par, Nat.mod_mod]; rfl
  | dw i =>
    obtain ⟨-, h0, h1, hS, -⟩ := hpos
    have hA : (if pick then Atot su else 0) = na := by
      have := hpk (.inl ⟨i, rfl⟩)
      by_cases hq : v.qp = 0
      · simp [this.1 hq, h0 hq]
      · have hf : pick = false := by
          cases pick
          · rfl
          · exact absurd (this.2 rfl) hq
        simp [hf, h1 hq]
    have hn : PF su b (ppOf (.dw i)) (.dw i) na = 0 := by simp [PF, ppOf, pastDw]
    rw [hn]
    have hi : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp
    rcases hi with rfl | rfl | rfl
    · lp_rowpc; rw [hA]; exact row_kv hp hS
    · lp_rowpc; rw [hA]; exact row_kv1 hp hS
    · lp_rowpc; rw [hA]; exact row_kv2 hp hS
  | dq =>
    obtain ⟨hb, -, -, -, hq01⟩ := hpos
    obtain rfl : b = false := hb rfl
    have hpq := hpk (.inr rfl)
    have hn : PF su false (ppOf .dq) .dq na = 0 := by simp [PF, ppOf, pastDq]
    rw [hn]; lp_rowpc
    rw [TraceLoader.loc_addi' hp (.qEmpty 1) (by rfl)]
    rcases hq01 with hq | hq
    · simp only [hpq.1 hq, ↓reduceIte, hq]; rfl
    · have hf : pick = false := by
        cases pick
        · rfl
        · have := hpq.2 rfl; rw [this] at hq; cases hq
      simp only [hf, hq]; rfl
  | _ => cases hs

end Row


/-! ## The poll row and the order of rounds -/

/-- **The drain's tile flag** (a scheduler fact, from the first pass): at a drain wait, the
Q-parity word is zero exactly when the first pass picked a tile. -/
@[expose] def DrainPick (p : Params) (L : Launch) (X : Execution) (S : CollSched L) (g : Nat)
    (b : Bool) : Prop :=
  ∀ k (d : D), k < (X.tr g).length →
    Frame.stateAt (Thread.ctl p L) X g k = some (some (.inr ⟨.loader b, d⟩)) →
    RecvBefore L X S g k → ((∃ i, d.site = .dw i) ∨ d.site = .dq) →
    (d.v.qp = 0 ↔ picks p (g / L.block) = true)

section Final
variable {p : Params} {L : Launch} {m : Mem0} {X : Execution} {S : CollSched L}

theorem suR_r28 {g h : Nat} (hc : g / L.block = h / L.block) :
    (suR p L g).r28 = (suR p L h).r28 := by
  unfold suR vRef Loader.setup Loader.coords Loader.ctaW
  simp only [hc]

theorem suR_r31 {g h : Nat} (hc : g / L.block = h / L.block) :
    (suR p L g).r31 = (suR p L h).r31 := by
  unfold suR vRef Loader.setup Loader.coords Loader.ctaW
  simp only [hc]

theorem pollRAt_congr {su su' : Setup} (h28 : su.r28 = su'.r28) (h31 : su.r31 = su'.r31)
    (pick : Bool) (c pc n : Nat) : pollRAt L su pick c pc n = pollRAt L su' pick c pc n := by
  have ev : wRv su = wRv su' := by simp only [wRv, h31]
  have ew : wRN su = wRN su' := by simp only [wRN, ev]
  have e1 : nW su = nW su' := by unfold nW isW; rw [h28, ew]
  have e2 : Atot su = Atot su' := by unfold Atot nS stE; rw [e1, ev, ew, h31]
  simp only [pollRAt, e1, e2]

theorem ldPollR_eq (hp : Pre p L m) (g w pc n : Nat) :
    ldPollR p L (g / L.block) w pc n = pollRAt L (suR p L g) (picks p (g / L.block))
      (g / L.block) pc n := by
  have hb : 0 < L.block := by rw [hp.block]; decide
  have hc : g / L.block * L.block / L.block = g / L.block := Nat.mul_div_cancel _ hb
  exact pollRAt_congr (suR_r28 hc) (suR_r31 hc) _ _ _ _

/-- A wait event of a loader state is its poll site's. -/
theorem ev_wait {g w : Nat} {d : D} {e : Event} {ml : Loc} {par : Nat} {ok acq : Bool}
    {sc : MbarScope} (hE : Ev p L g w d e) (hk : e.kind = .wait ml par ok acq sc) :
    isPollS d.site = true ∧ ml = smLoc L g (waitWords L d.v d.site).1 0 ∧
      par = (truncBits 32 (waitWords L d.v d.site).2).toNat % 2 := by
  rcases d with ⟨s, v, kk⟩
  cases s
  case word sk =>
    exfalso
    cases sk <;> simp only [Ev] at hE <;> rcases hE with ⟨_, h⟩ | ⟨_, h⟩ <;> simp_all
  case slot | tw | dw | dq =>
    obtain ⟨ok', h⟩ := hE
    rw [hk] at h
    injection h with h1 h2
    exact ⟨rfl, h1, h2⟩
  all_goals exfalso
  all_goals simp only [Ev] at hE
  all_goals simp_all

end Final

/-! ## The ballots before the K/V loop -/

/-- The ballots a lane has made at a site: none in the first pass before its ballot, one from
the first pass's ballot through the K/V loop (`2`: no claim). -/
@[expose] def vph (s : Site) : Nat :=
  match s with
  | .setmax => 0
  | .word sk | .down sk | .up sk _ | .total sk => if scanLate sk then 2 else 0
  | .vote l => if l then 2 else 0
  | .pre l | .tiles l => if l then 2 else 1
  | .q0 | .q1 | .uk => 1
  | .dw _ | .dq | .de | .da | .exit => 2
  | _ => 1

section Votes
variable {p : Params} {L : Launch} {m : Mem0} {X : Execution} {S : CollSched L}

set_option hygiene false in
/-- Split a step's successor and check the ballot phase. -/
macro "lp_vsq" : tactic => `(tactic| (
  intro v kk e d' hn _
  simp (config := { decide := true }) only [succ, word32, ↓reduceIte, Bool.false_eq_true,
    D.ite, D.iteS, scanExit, loopHead, afterTotal, afterTiles, passStart, pgEnter, pkStart,
    scanLate, loopOf, toExit, teElected, teNext, groupEnd, afterTail, afterArrive, afterPrime,
    afterWarm, warmEnd, steadyEnd, dwNext] at hn
  repeat' split at hn
  all_goals (try (first | (cases hn; done) |
    (simp only [Option.map_some, Option.some.injEq] at hn; subst hn)))
  all_goals first
    | (left; rfl)
    | (right; rfl)
    | (simp [vph, scanLate]; done)))

/-- The ballot-phase step at site `s`. -/
abbrev VStep (p : Params) (L : Launch) (g w : Nat) (s : Site) : Prop :=
  ∀ (v : V) (kk : Fin 2) (e : Event) (d' : D),
    succ p L g w ⟨s, v, kk⟩ e = some (some d') → (∀ l, s ≠ .vote l) →
    vph d'.site = 2 ∨ vph d'.site = vph s

section VS
variable {g w : Nat}
theorem vs_setmax : VStep p L g w .setmax := by lp_vsq
theorem vs_word {sk : Epilogue.Scan} : VStep p L g w (.word sk) := by cases sk <;> lp_vsq
theorem vs_down {sk : Epilogue.Scan} : VStep p L g w (.down sk) := by cases sk <;> lp_vsq
theorem vs_up {sk : Epilogue.Scan} {j : Fin 5} : VStep p L g w (.up sk j) := by
  cases sk <;> lp_vsq
theorem vs_total1 : VStep p L g w (.total .first) := by lp_vsq
theorem vs_total2 : VStep p L g w (.total .loop) := by lp_vsq
theorem vs_total3 : VStep p L g w (.total .second) := by lp_vsq
theorem vs_total4 : VStep p L g w (.total .loop2) := by lp_vsq
theorem vs_pre {l : Bool} : VStep p L g w (.pre l) := by cases l <;> lp_vsq
theorem vs_tiles {l : Bool} : VStep p L g w (.tiles l) := by cases l <;> lp_vsq
theorem vs_q0 : VStep p L g w .q0 := by lp_vsq
theorem vs_q1 : VStep p L g w .q1 := by lp_vsq
theorem vs_uk : VStep p L g w .uk := by lp_vsq
theorem vs_pgLd {per : Per} {it : Fin 2} : VStep p L g w (.pgLd per it) := by lp_vsq
theorem vs_pgSt {per : Per} {it : Fin 2} : VStep p L g w (.pgSt per it) := by lp_vsq
theorem vs_rwSt {per : Per} {it : Fin 2} : VStep p L g w (.rwSt per it) := by lp_vsq
theorem vs_slot {per : Per} {h : Bool} : VStep p L g w (.slot per h) := by lp_vsq
theorem vs_ptP {per : Per} {h : Bool} {it : Fin 2} : VStep p L g w (.ptP per h it) := by lp_vsq
theorem vs_ptR {per : Per} {h : Bool} {it : Fin 2} : VStep p L g w (.ptR per h it) := by lp_vsq
theorem vs_ptS {per : Per} {h : Bool} {it : Fin 2} : VStep p L g w (.ptS per h it) := by lp_vsq
theorem vs_lw {per : Per} {h : Bool} {i : Fin 2} : VStep p L g w (.lw per h i) := by lp_vsq
theorem vs_xl {per : Per} {h : Bool} {i : Fin 16} : VStep p L g w (.xl per h i) := by lp_vsq
theorem vs_xh {per : Per} {h : Bool} {i : Fin 16} : VStep p L g w (.xh per h i) := by lp_vsq
theorem vs_cp {per : Per} {h : Bool} {i : Fin 16} {c : Fin 2} :
    VStep p L g w (.cp per h i c) := by lp_vsq
theorem vs_commit {per : Per} {h : Bool} : VStep p L g w (.commit per h) := by lp_vsq
theorem vs_arrive {per : Per} {h : Bool} : VStep p L g w (.arrive per h) := by
  cases per <;> cases h <;> lp_vsq
theorem vs_tw {t : Fin 7} : VStep p L g w (.tw t) := by lp_vsq
theorem vs_te {t : Fin 7} {i : Fin 3} : VStep p L g w (.te t i) := by
  fin_cases t <;> fin_cases i <;> lp_vsq
theorem vs_ta {t : Fin 7} : VStep p L g w (.ta t) := by lp_vsq
theorem vs_tc {t : Fin 7} {c : Fin 2} : VStep p L g w (.tc t c) := by
  fin_cases t <;> fin_cases c <;> lp_vsq
theorem vs_dw {i : Fin 3} : VStep p L g w (.dw i) := by fin_cases i <;> lp_vsq
theorem vs_dq : VStep p L g w .dq := by lp_vsq
theorem vs_de : VStep p L g w .de := by lp_vsq
theorem vs_da : VStep p L g w .da := by lp_vsq
theorem vs_exit : VStep p L g w .exit := by lp_vsq
end VS

/-- A step leaves the ballot phase unless it is the ballot. -/
theorem vstep {g w : Nat} (s : Site) : VStep p L g w s := by
  cases s with
  | setmax => exact vs_setmax
  | word sk => exact vs_word
  | down sk => exact vs_down
  | up sk i => exact vs_up
  | total sk =>
    cases sk
    · exact vs_total1
    · exact vs_total2
    · exact vs_total3
    · exact vs_total4
  | vote l => intro _ _ _ _ _ hs; exact absurd rfl (hs l)
  | pre l => exact vs_pre
  | tiles l => exact vs_tiles
  | q0 => exact vs_q0
  | q1 => exact vs_q1
  | uk => exact vs_uk
  | pgLd per it => exact vs_pgLd
  | pgSt per it => exact vs_pgSt
  | rwSt per it => exact vs_rwSt
  | slot per v => exact vs_slot
  | ptP per v it => exact vs_ptP
  | ptR per v it => exact vs_ptR
  | ptS per v it => exact vs_ptS
  | lw per v h => exact vs_lw
  | xl per v i => exact vs_xl
  | xh per v i => exact vs_xh
  | cp per v i c => exact vs_cp
  | commit per v => exact vs_commit
  | arrive per v => exact vs_arrive
  | tw t => exact vs_tw
  | te t i => exact vs_te
  | ta t => exact vs_ta
  | tc t c => exact vs_tc
  | dw i => exact vs_dw
  | dq => exact vs_dq
  | de => exact vs_de
  | da => exact vs_da
  | exit => exact vs_exit

/-- The ballot steps: the first pass's ballot enters phase one. -/
theorem vstep_vote {g w : Nat} (l : Bool) (v : V) (kk : Fin 2) (e : Event) (d' : D)
    (hn : succ p L g w ⟨.vote l, v, kk⟩ e = some (some d')) :
    vph d'.site = if l then 2 else 1 := by
  simp only [succ] at hn
  split at hn
  · simp only [Option.some.injEq] at hn
    subst hn
    cases l <;> simp only [D.ite] <;> split <;> rfl
  · cases hn

/-- Only a ballot site makes a ballot. -/
theorem ev_vote {g w : Nat} {d : D} {e : Event} (hE : Ev p L g w d e) (hv : isVoteE e = true) :
    ∃ l, d.site = .vote l := by
  obtain ⟨pc, kd⟩ := e
  cases kd <;> simp only [isVoteE, reduceCtorEq] at hv
  rename_i mask pr bb
  rcases d with ⟨s, v, kk⟩
  cases s
  case vote l => exact ⟨l, rfl⟩
  case word sk =>
    exfalso
    cases sk <;> simp only [Ev] at hE <;> rcases hE with ⟨_, h⟩ | ⟨_, h⟩ <;> cases h
  all_goals exfalso
  all_goals simp only [Ev] at hE
  all_goals simp_all

/-- **The ballots before a loader state.** -/
theorem vinv (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X) {g : Nat}
    {b : Bool} (hg : g < L.threads) :
    ∀ k d, k ≤ (X.tr g).length →
      Frame.stateAt (Thread.ctl p L) X g k = some (some (.inr ⟨.loader b, d⟩)) →
      k < (X.tr g).length → (vph d.site = 0 → vtc X g k = 0) ∧
        (vph d.site = 1 → vtc X g k = 1) := by
  refine Thread.lift (R := Thread.roleCtl p L) (i := .loader b)
    (fun d k => k < (X.tr g).length → (vph d.site = 0 → vtc X g k = 0) ∧
      (vph d.site = 1 → vtc X g k = 1)) ?_ ?_
  · intro k s e hs he h1 _
    refine ⟨fun _ => ?_, fun h => by cases h⟩
    exact TraceStart.start_countP hp hX hg hs _ (fun j e _ h => by
        obtain ⟨pc, kd⟩ := e
        rcases h with ⟨_, _, _, _, _, _, h⟩ | ⟨_, _, h⟩ | ⟨_, h, -⟩ | h | h <;>
          (simp only at h; subst h; rfl))
      (fun e x h => by obtain ⟨pc, kd⟩ := e; simp only at h; subst h; rfl)
  · intro k d e d' hσ hP he hn hlen
    change succ p L g (wOf b) d e = some (some d') at hn
    have hk : k < (X.tr g).length := by omega
    obtain ⟨h0, h1⟩ := hP hk
    have hub := Thread.not_last hX he hlen
    obtain ⟨t, ins, o, hat, hinv, hc, hf⟩ := Thread.fires hp hX he hub hσ
    have hEv := Loader.shape hp hinv hat hc hf
    have hsucc : vtc X g (k + 1) = vtc X g k + if isVoteE e then 1 else 0 :=
      Thread.countP_succ he _
    rcases d with ⟨s, v, kk⟩
    by_cases hv : ∃ l, s = .vote l
    · obtain ⟨l, rfl⟩ := hv
      have hph := vstep_vote l v kk e d' hn
      have hve : isVoteE e = true := by
        obtain ⟨pc, kd⟩ := e
        simp only [Ev] at hEv
        obtain ⟨bb, hk⟩ := hEv
        subst hk
        rfl
      rw [hsucc, hve]
      cases l
      · have := h0 (by simp [vph])
        simp only [Bool.false_eq_true, ↓reduceIte] at hph
        exact ⟨fun h => by omega, fun _ => by simp [this]⟩
      · simp only [↓reduceIte] at hph
        exact ⟨fun h => by omega, fun h => by omega⟩
    · have hve : isVoteE e = false := by
        cases h : isVoteE e
        · rfl
        · exact absurd (ev_vote hEv h) hv
      rw [hsucc, hve]
      have hs : ∀ l, s ≠ .vote l := fun l h => hv ⟨l, h⟩
      rcases vstep s v kk e d' hn hs with h2 | h2
      · exact ⟨fun h => by omega, fun h => by omega⟩
      · rw [h2]
        exact ⟨fun h => by simpa using h0 h, fun h => by simpa using h1 h⟩

end Votes

section Final2
variable {p : Params} {L : Launch} {m : Mem0} {X : Execution} {S : CollSched L}

/-- **The loader warps' poll row.** -/
theorem pollRow (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    {b : Bool}
    (hbody : ∀ g < L.threads, Role.ofWarp (Thread.warp L g) = .loader b → BodyAt p L X S g b)
    (hdrain : ∀ g < L.threads, Role.ofWarp (Thread.warp L g) = .loader b →
      DrainPick p L X S g b)
    {R : Nat × Nat → Nat → Nat → Loc × Nat}
    (hR : ∀ c w pc n, 14 ≤ w → w < 16 → R (c, w) pc n = ldPollR p L c w pc n) :
    Facts.PollRow p L X S R (.loader b) := by
  intro g k pc ml par ok acq sc hg hq hrb he
  have hwp := TraceLoader.warp_ld hq
  obtain ⟨hr, d, hσ⟩ := hq
  have hk : k < (X.tr g).length := (List.getElem?_eq_some_iff.mp he).1
  have hw14 : 14 ≤ Thread.warp L g ∧ Thread.warp L g < 16 := by
    change 14 ≤ Iface.warp L g ∧ Iface.warp L g < 16
    rw [hwp]; cases b <;> decide
  rw [hR _ _ _ _ hw14.1 hw14.2]
  change ldPollR p L (g / L.block) _ pc _ = _
  rw [ldPollR_eq hp]
  obtain ⟨na, r, hpos, hcnt⟩ := pinv hp hX hg (hbody g hg hr) hrb k d hk.le hσ hk
  have hub : ∀ f, (Event.mk pc (.wait ml par ok acq sc)).kind ≠ .ub f := fun f h => by cases h
  obtain ⟨t, ins, o, hat, hinv, hc, hf⟩ := Thread.fires hp hX he hub hσ
  have hEv := Loader.shape hp hinv hat hc hf
  have hpc := PTX.Proof.fires_event_pc hf
  obtain ⟨hs, hml, hpar⟩ := ev_wait hEv rfl
  have hpd := hdrain g hg hr k d hk hσ (hrb k)
  have hB := bf_of (hbody g hg hr) hrb hk hσ
  rcases d with ⟨s, v, kk⟩
  simp only at hpc hml hpar hs hpd
  subst hpc hml hpar
  have hcq : pollRound s.pc ((X.tr g).take k) = PF (suR p L g) b (ppOf s) s na := by
    have h := hcnt (ppOf s)
    have e : (ppOf s).site.pc = s.pc := by cases s <;> first | rfl | cases hs
    rwa [e] at h
  rw [hcq, row_site hp _ s v kk na r hs hpos hB hpd, Nat.mod_mod]

/-- The loop polls' program counters (the K/V ring waits of the warm and steady rounds). -/
@[expose] def loopPc (pc : Nat) : Bool := pc = 960 || pc = 1206 || pc = 1430 || pc = 1611

/-- The shuffles a lane has made before its loop poll at `pc` in round `n`. -/
@[expose] def shcAt (p : Params) (su : Setup) (c pc n : Nat) : Nat :=
  2 + passLen p c false + 32 * (2 + (if pc = 1206 ∨ pc = 1611 then 1 else 0)) +
    64 * (n + if pc = 1430 ∨ pc = 1611 then wRN su else 0)

/-- **What a loader poll's round determines**: at a loop poll, the shuffles made; at a warm
round's Bias wait, the (fixed) object; at any other poll, the round is zero. -/
theorem poll_kind (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    {b : Bool} {g k pc : Nat} {ml : Loc} {par : Nat} {ok acq : Bool} {sc : MbarScope}
    (hg : g < L.threads) (hbody : BodyAt p L X S g b) (hrb : ∀ k, RecvBefore L X S g k)
    (hq : Thread.InRole p L X g k (.loader b))
    (he : X.get (g, k) = some ⟨pc, .wait ml par ok acq sc⟩) :
    (loopPc pc = true → shc X g k =
      shcAt p (suR p L g) (g / L.block) pc (pollRound pc ((X.tr g).take k))) ∧
    (pc = 1146 → ml = Mb.loc L (g / L.block) (.biasEmpty 0)) ∧
    (pc = 1175 → ml = Mb.loc L (g / L.block) (.biasEmpty 1)) ∧
    (loopPc pc = false → pc ≠ 1146 → pc ≠ 1175 → pollRound pc ((X.tr g).take k) = 0) := by
  obtain ⟨hr, d, hσ⟩ := hq
  have hk : k < (X.tr g).length := (List.getElem?_eq_some_iff.mp he).1
  obtain ⟨na, r, hpos, hcnt⟩ := pinv hp hX hg hbody hrb k d hk.le hσ hk
  have hub : ∀ f, (Event.mk pc (.wait ml par ok acq sc)).kind ≠ .ub f := fun f h => by cases h
  obtain ⟨t, ins, o, hat, hinv, hc, hf⟩ := Thread.fires hp hX he hub hσ
  have hEv := Loader.shape hp hinv hat hc hf
  have hpc := PTX.Proof.fires_event_pc hf
  obtain ⟨hs, hml, -⟩ := ev_wait hEv rfl
  have hB := bf_of hbody hrb hk hσ
  have hbd := hbody k d hk hσ (hrb k)
  have h9 := (wRv_W (suR p L g)).2
  rcases d with ⟨s, v, kk⟩
  simp only at hpc hml hs hbd
  subst hpc hml
  have hcq : pollRound s.pc ((X.tr g).take k) = PF (suR p L g) b (ppOf s) s na := by
    have h := hcnt (ppOf s)
    have e : (ppOf s).site.pc = s.pc := by cases s <;> first | rfl | cases hs
    rwa [e] at h
  rw [hcq]
  cases s with
  | slot per h =>
    obtain ⟨-, hsu, hna, hR, hW, -, -⟩ := hpos
    cases per
    · simp only [blk, bt] at hna
      cases h <;> simp only [Bool.false_eq_true, ↓reduceIte, add_zero] at hna <;>
        refine ⟨fun h => absurd h (by decide), fun h => absurd h (by decide),
          fun h => absurd h (by decide), fun _ _ _ => ?_⟩ <;> simp [PF, ppOf, cls, hna]
    · obtain ⟨hrnd, hr31, -⟩ := hR (by decide)
      have hr := (rnd_range hB rfl hrnd hr31).1 rfl
      have hw : nW (suR p L g) = wRN (suR p L g) := by simp [nW, hW rfl]
      obtain ⟨-, -, -, hsh⟩ := hbd (by simp [perOf])
      have hsh' := hsh .warm h rfl
      rw [TraceScan.colls_eq, (vinv hp hX hg k _ hk.le hσ hk).2 (by simp [vph])] at hsh'
      rw [hrnd, lp_r32_W' (by omega)] at hsh'
      simp only [blk] at hna
      cases h
      · have hn : PF (suR p L g) b (ppOf (.slot .warm false)) (.slot .warm false) na = r := by
          simp [PF, ppOf, cls, hna]; omega
        rw [hn]
        refine ⟨fun _ => ?_, fun h => absurd h (by decide), fun h => absurd h (by decide),
          fun h => absurd h (by decide)⟩
        simp [shcAt, donePk, Site.pc, slotPc, pk] at hsh' ⊢; omega
      · have hn : PF (suR p L g) b (ppOf (.slot .warm true)) (.slot .warm true) na = r := by
          simp [PF, ppOf, cls, hna]; omega
        rw [hn]
        refine ⟨fun _ => ?_, fun h => absurd h (by decide), fun h => absurd h (by decide),
          fun h => absurd h (by decide)⟩
        simp [shcAt, donePk, Site.pc, slotPc, pk] at hsh' ⊢; omega
    · obtain ⟨hrnd, hr31, -⟩ := hR (by decide)
      have hr := ((rnd_range hB rfl hrnd hr31).2 rfl).1
      obtain ⟨-, -, -, hsh⟩ := hbd (by simp [perOf])
      have hsh' := hsh .steady h rfl
      rw [TraceScan.colls_eq, (vinv hp hX hg k _ hk.le hσ hk).2 (by simp [vph])] at hsh'
      rw [hrnd, lp_r32_W' (by omega)] at hsh'
      simp only [blk] at hna
      cases h
      · have hn : PF (suR p L g) b (ppOf (.slot .steady false)) (.slot .steady false) na =
            r - wRN (suR p L g) := by
          simp [PF, ppOf, cls, hna]; omega
        rw [hn]
        refine ⟨fun _ => ?_, fun h => absurd h (by decide), fun h => absurd h (by decide),
          fun h => absurd h (by decide)⟩
        simp [shcAt, donePk, Site.pc, slotPc, pk] at hsh' ⊢; omega
      · have hn : PF (suR p L g) b (ppOf (.slot .steady true)) (.slot .steady true) na =
            r - wRN (suR p L g) := by
          simp [PF, ppOf, cls, hna]; omega
        rw [hn]
        refine ⟨fun _ => ?_, fun h => absurd h (by decide), fun h => absurd h (by decide),
          fun h => absurd h (by decide)⟩
        simp [shcAt, donePk, Site.pc, slotPc, pk] at hsh' ⊢; omega
  | tw t =>
    obtain ⟨hb, -, h03, -, -⟩ := hpos
    obtain rfl : b = false := hb rfl
    have ht : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 := by
      fin_cases t <;> simp
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals refine ⟨fun h => absurd h (by decide), ?_, ?_, ?_⟩
    all_goals first
      | (intro h; exact absurd h (by decide))
      | (intro _; exact TraceLoader.loc_addi' hp _ (by rfl))
      | (intro _ h1 h2; first | exact absurd (by decide) h1 | exact absurd (by decide) h2)
      | (intro _ _ _; simp [PF, ppOf, twc, in6, post6, perOf]; done)
      | (intro _ _ _
         obtain ⟨hna, -⟩ := h03 (by decide)
         simp [PF, ppOf, twc, hna, pastP])
  | dw i =>
    refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun _ _ _ => by simp [PF, ppOf, pastDw]⟩ <;>
      fin_cases i <;> exact absurd h (by decide)
  | dq =>
    refine ⟨fun h => absurd h (by decide), fun h => absurd h (by decide),
      fun h => absurd h (by decide), fun _ _ _ => ?_⟩
    cases b <;> simp [PF, ppOf, pastDq]
  | _ => cases hs

end Final2

section Final3
variable {p : Params} {L : Launch} {m : Mem0} {X : Execution} {S : CollSched L}

/-- **The rounds of a loader poll are ordered**: two lanes of a warp polling at one program
counter in different rounds are ordered through the page-row shuffles between the rounds
(`V5.Domain.meet_poll_shfl`); the warm rounds' Bias waits poll one object, every other poll is
made once. -/
theorem pollOrd (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X) {b : Bool}
    (hbody : ∀ g < L.threads, Role.ofWarp (Thread.warp L g) = .loader b → BodyAt p L X S g b)
    (hrb : ∀ g k, RecvBefore L X S g k) : Facts.PollOrd p L X (.loader b) := by
  intro g h k k' pc ml ml' par par' ok ok' acq acq' sc sc' hg hh _ hw hq hq' he he' hml hlt
  obtain ⟨A1, A2, A3, A4⟩ := poll_kind hp hX hg (hbody g hg hq.1) (hrb g) hq he
  obtain ⟨B1, B2, B3, B4⟩ := poll_kind hp hX hh (hbody h hh hq'.1) (hrb h) hq' he'
  have hcta : g / L.block = h / L.block := hw.1.2.2
  by_cases hl : loopPc pc = true
  · have e1 := A1 hl
    have e2 := B1 hl
    have hwr : wRN (suR p L g) = wRN (suR p L h) := by
      simp only [wRN, wRv, suR_r31 hcta]
    have hk' := (List.getElem?_eq_some_iff.mp he').1
    refine V5.Domain.meet_poll_shfl hX hw he ?_ hk'
    simp only [shc] at e1 e2
    rw [e1, e2, hcta]
    simp only [shcAt, hwr]
    omega
  · have hl' : loopPc pc = false := by simpa using hl
    by_cases h1 : pc = 1146
    · exact absurd ((A2 h1).trans (by rw [hcta, B2 h1])) hml
    · by_cases h2 : pc = 1175
      · exact absurd ((A3 h2).trans (by rw [hcta, B3 h2])) hml
      · have := A4 hl' h1 h2
        have := B4 hl' h1 h2
        omega

end Final3

end

end PTX.Kernels.TmlFa4Fwd.Proof.TraceScanLd

namespace PTX.Kernels.TmlFa4Fwd.Proof.TraceScanLd
open PTX PTX.V5 PTX.V5.Core PTX.Kernels.TmlFa4Fwd.Proof.Arith32

noncomputable section

variable {p : Params} {L : Launch} {m : Mem0} {X : Execution} {g : Nat}

section Addr
open Loader

theorem lr_addrS {base i off : Nat} (hi : i < 2 ^ 31) (hr : base + 4 * i + off < 2 ^ 64)
    (ho : off < 2 ^ 31) :
    (vbits (addrS base (W i)) + BitVec.ofInt 64 off).toNat = base + 4 * i + off := by
  have hs : toSigned 32 (r32 (W i)) = i := by
    rw [r32_W (by omega)]; exact toSigned_W hi
  have h4 : toSigned 32 (i32 4) = 4 := by decide
  simp only [vbits, hs, h4]
  simp only [truncBits, BitVec.toNat_ofNat, BitVec.toNat_add, BitVec.toNat_ofInt,
    Nat.reducePow]
  omega

theorem lr_addrS0 {base i : Nat} (hi : i < 2 ^ 31) (hr : base + 4 * i < 2 ^ 64) :
    (vbits (addrS base (W i))).toNat = base + 4 * i := by
  have := lr_addrS (off := 0) hi (by omega) (by omega)
  simpa using this

theorem lr_trunc (x : BitVec 64) : truncBits 64 x = x := by
  apply BitVec.eq_of_toNat_eq
  simp only [truncBits, BitVec.toNat_ofNat]
  omega

theorem lr_addrU {base i : Nat} (hi : i < 2 ^ 31) (hr : base + 4 * i < 2 ^ 64) :
    (truncBits 64 (vbits (addrU base (W i)))).toNat = base + 4 * i := by
  have h4 : (i32 4).toNat = 4 := by decide
  simp only [vbits, r32_W (show i < 2 ^ 32 by omega), h4]
  simp only [truncBits, W, BitVec.toNat_ofNat, BitVec.toNat_add, Nat.reducePow]
  omega

end Addr

/-! ## The scan's address invariant -/

section Ok
open Loader

/-- **The loader's read-address invariant** at a state: the first-pass/second-pass word reads
are of a lane at most the batch, the loop's group and the chosen request are in range, and a
page-table load's row is below the used length. -/
@[expose] def lr_Ok (p : Params) (L : Launch) (g : Nat) (d : D) : Prop :=
  match d.site with
  | .word .first | .word .second => laneOf L g ≤ p.batch
  | .word .loop | .word .loop2 => ∃ n, d.v.sc.grp = W n ∧ n + 31 + laneOf L g ≤ p.batch
  | .down .loop | .down .loop2 | .up .loop _ | .up .loop2 _ | .total .loop | .total .loop2 =>
    ∃ n ≤ p.batch, d.v.sc.grp = W n
  | .vote _ | .pre _ | .tiles _ => ∃ n ≤ p.batch, d.v.sc.gx = W n
  | .q0 | .q1 | .uk => ∃ b < p.batch, chosen d.v.sc = W b
  | .pgLd per it => rowCond p L g d.v per it = false
  | _ => True

theorem lr_lane_lt (L : Launch) (g : Nat) : laneOf L g < 32 := Nat.mod_lt _ (by decide)

theorem lr_laneW (L : Launch) (g : Nat) : laneW L g = W (laneOf L g) :=
  r32_W (by have := lr_lane_lt L g; omega)

theorem lr_batchOf (hp : Pre p L m) (late : Bool) : batchOf p late = W p.batch :=
  TraceScan.batchOf_W hp late

theorem lr_ok_passStart (hp : Pre p L m) (l : Bool) (d : D) :
    lr_Ok p L g (passStart p L g l d) := by
  have hb := TraceScan.batch_lt hp
  have hl := lr_lane_lt L g
  have hB : (if l then paramW p.batch else BitVec.ofNat 64 p.batch) = W p.batch := by
    have := lr_batchOf hp l
    cases l
    · rfl
    · simpa [batchOf] using this
  unfold passStart D.ite
  rw [hB, lr_laneW, scmp_gt_W (by omega) (by omega)]
  by_cases h : p.batch < laneOf L g
  · cases l <;> simp [h, lr_Ok]
  · cases l <;> simp [h, lr_Ok] <;> omega

theorem lr_ok_scanExit {l : Bool} {d : D} {gx cur : BitVec 64} {n : Nat}
    (hn : n ≤ p.batch) (hg : gx = W n) : lr_Ok p L g (scanExit p l d gx cur) := by
  unfold scanExit D.ite
  cases l <;> dsimp only [Bool.false_eq_true, ↓reduceIte] <;> split
  all_goals first | (simp [lr_Ok]; done) | exact ⟨n, hn, hg⟩

theorem lr_ok_loopHead (hp : Pre p L m) {l : Bool} {d : D} {grp acc : BitVec 64} {n : Nat}
    (hn : n ≤ p.batch) (hg : grp = W n) : lr_Ok p L g (loopHead p L g l d grp acc) := by
  have hb := TraceScan.batch_lt hp
  have hl := lr_lane_lt L g
  have h31 : addi grp 31 = W (n + 31) := by rw [hg]; exact addi31_W (by omega)
  have hreq : reqOf L g grp = W (n + 31 + laneOf L g) := by
    simp only [reqOf, h31, lr_laneW]; exact add32_W (by omega)
  unfold loopHead D.ite
  rw [h31, lr_batchOf hp, min32_W (by omega) (by omega)]
  split
  · exact lr_ok_scanExit (Nat.min_le_right _ _) rfl
  · rw [hreq, scmp_gt_W (by omega) (by omega)]
    split
    · cases l <;> exact ⟨n, hn, hg⟩
    · rename_i h
      simp only [decide_eq_true_eq, not_lt] at h
      cases l <;> exact ⟨n, hg, h⟩

theorem lr_ok_afterTotal (hp : Pre p L m) {k : Epilogue.Scan} {d : D} {x : BitVec 64}
    (hk : k = .loop ∨ k = .loop2 → ∃ n ≤ p.batch, d.v.sc.grp = W n) :
    lr_Ok p L g (afterTotal p L g k d x) := by
  have hb := TraceScan.batch_lt hp
  unfold afterTotal D.ite
  cases k with
  | first | second =>
    dsimp only
    split
    · exact lr_ok_scanExit (Nat.zero_le _) i32_zero
    · exact lr_ok_loopHead hp (Nat.zero_le _) i32_zero
  | loop | loop2 =>
    obtain ⟨n, hn, hg⟩ := hk (by simp)
    dsimp only
    rw [hg, addi31_W (by omega), lr_batchOf hp, min32_W (by omega) (by omega)]
    split
    · exact lr_ok_loopHead hp (Nat.min_le_right _ _) rfl
    · exact lr_ok_scanExit (Nat.min_le_right _ _) rfl

theorem lr_ok_afterTiles (hp : Pre p L m) {d d' : D} {x : BitVec 64}
    (hg : ∃ n ≤ p.batch, d.v.sc.gx = W n) (h : afterTiles p L g d x = some d') :
    lr_Ok p L g d' := by
  have hb := TraceScan.batch_lt hp
  obtain ⟨n, hn, hgx⟩ := hg
  obtain ⟨c, hc, hpc⟩ := popc_W d.v.sc.bal
  have hch : chosen d.v.sc = W (c + n) := by
    simp only [chosen, hpc, hgx]; exact add32_W (by omega)
  have hpw : paramW p.batch = W p.batch := r32_W (by omega)
  unfold afterTiles at h
  dsimp only at h
  split_ifs at h
  simp only [Option.some.injEq] at h
  subst h
  unfold D.ite
  simp only [chosen] at hch
  simp only [chosen, hch, hpw, scmp_lt_W (b := p.batch) (show c + n < 2 ^ 31 by omega) (by omega)]
  split
  · rename_i h'
    simp only [decide_eq_true_eq] at h'
    exact ⟨c + n, h', by simp only [chosen, hch]⟩
  · simp [lr_Ok]

theorem lr_ok_pgEnter (d : D) (per : Per) (it : Fin 2) :
    lr_Ok p L g (pgEnter p L g d per it) := by
  unfold pgEnter D.iteS
  cases hc : rowCond p L g d.v per it
  · simpa [lr_Ok] using hc
  · simp [lr_Ok]

theorem lr_ok_afterTail (hp : Pre p L m) (d : D) : lr_Ok p L g (afterTail p L g d) := by
  unfold afterTail D.iteS
  split
  · exact lr_ok_passStart hp true _
  · exact lr_ok_pgEnter _ _ _

theorem lr_ok_afterWarm (hp : Pre p L m) {w : Nat} (d : D) :
    lr_Ok p L g (afterWarm p L g w d) := by
  unfold afterWarm D.iteS; dsimp only; split
  · exact lr_ok_afterTail hp d
  · simp [lr_Ok]

theorem lr_ok_afterPrime (hp : Pre p L m) {w : Nat} (d : D) :
    lr_Ok p L g (afterPrime p L g w d) := by
  unfold afterPrime D.iteS; split
  · exact lr_ok_afterWarm hp _
  · exact lr_ok_pgEnter _ _ _

theorem lr_ok_warmEnd (hp : Pre p L m) {w : Nat} (d : D) : lr_Ok p L g (warmEnd p L g w d) := by
  unfold warmEnd D.iteS; split
  · exact lr_ok_pgEnter _ _ _
  · exact lr_ok_afterWarm hp _

theorem lr_ok_steadyEnd (hp : Pre p L m) (d : D) : lr_Ok p L g (steadyEnd p L g d) := by
  unfold steadyEnd D.iteS; split
  · exact lr_ok_pgEnter _ _ _
  · exact lr_ok_passStart hp true _

theorem lr_ok_afterArrive (hp : Pre p L m) {w : Nat} (d : D) (per : Per) (v : Bool) :
    lr_Ok p L g (afterArrive p L g w d per v) := by
  cases per <;> cases v
  · simp only [afterArrive, D.ite]; split_ifs <;> simp [lr_Ok]
  · exact lr_ok_afterPrime hp _
  · simp only [afterArrive, D.ite]; split_ifs <;> simp [lr_Ok]
  · exact lr_ok_warmEnd hp _
  · simp [afterArrive, lr_Ok]
  · exact lr_ok_steadyEnd hp _

theorem lr_ok_groupEnd (hp : Pre p L m) (d : D) (t : Fin 7) :
    lr_Ok p L g (groupEnd p L g d t) := by
  fin_cases t
  all_goals first | exact lr_ok_afterTail hp _ | simp [groupEnd, lr_Ok]

theorem lr_ok_teNext (hp : Pre p L m) (d : D) (t : Fin 7) (i : Fin 3) :
    lr_Ok p L g (teNext p L g d t i) := by
  fin_cases i
  all_goals first | exact lr_ok_groupEnd hp _ _ | simp [teNext, lr_Ok]

theorem lr_ok_teElected (d : D) (t : Fin 7) (i : Fin 3) : lr_Ok p L g (teElected d t i) := by
  fin_cases i <;> simp [teElected, lr_Ok]

/-- The step obligation of `lr_Ok` at a site. -/
@[expose] def lr_Step (p : Params) (L : Launch) (g w : Nat) (s : Site) : Prop :=
  ∀ (v : V) (kk : Fin 2) (e : Event) (d' : D), lr_Ok p L g ⟨s, v, kk⟩ →
    succ p L g w ⟨s, v, kk⟩ e = some (some d') → lr_Ok p L g d'

set_option hygiene false in
/-- Reduce a step to its successor state. -/
macro "lr_tgt" : tactic => `(tactic| (
  obtain ⟨pc, kd⟩ := e
  cases kd <;> (try simp only [succ, word32, toExit, reduceCtorEq] at hn) <;>
    (repeat' split at hn) <;> (try simp only [Option.some.injEq, reduceCtorEq] at hn) <;>
    (try subst hn)))

set_option hygiene false in
/-- A step's successor holds `lr_Ok`. -/
macro "lr_step" : tactic => `(tactic| (
  intro v kk e d' hO hn
  lr_tgt
  all_goals first
    | exact hO
    | (simp [lr_Ok]; done)
    | (simp only [lr_Ok] at hO ⊢; exact hO)
    | exact lr_ok_passStart hp _ _
    | exact lr_ok_pgEnter _ _ _
    | exact lr_ok_afterArrive hp _ _ _
    | exact lr_ok_groupEnd hp _ _
    | exact lr_ok_teNext hp _ _ _
    | exact lr_ok_teElected _ _ _
    | (simp only [D.ite]; split_ifs <;> (simp [lr_Ok]; done))
    | (fin_cases i <;> (try simp only [dwNext, D.ite]) <;> (try split_ifs) <;>
        (simp [lr_Ok]; done))
    | (simp only [pkStart]; split_ifs <;> (simp [lr_Ok]; done))))

variable {w : Nat}

theorem lr_step_setmax (hp : Pre p L m) : lr_Step p L g w .setmax := by lr_step

theorem lr_step_word {k : Epilogue.Scan} : lr_Step p L g w (.word k) := by
  intro v kk e d' hO hn
  cases k <;> lr_tgt
  all_goals first
    | (simp [lr_Ok]; done)
    | (simp only [lr_Ok] at hO ⊢; obtain ⟨n, h1, h2⟩ := hO; exact ⟨n, by omega, h1⟩)
theorem lr_step_down {k : Epilogue.Scan} : lr_Step p L g w (.down k) := by
  cases k <;> lr_step
theorem lr_step_up {k : Epilogue.Scan} {j : Fin 5} :
    lr_Step p L g w (.up k j) := by
  cases k <;> lr_step
theorem lr_step_vote {l : Bool} : lr_Step p L g w (.vote l) := by
  intro v kk e d' hO hn
  lr_tgt
  simp only [lr_Ok] at hO
  simp only [D.ite]
  split <;> exact hO
theorem lr_step_pre {l : Bool} : lr_Step p L g w (.pre l) := by lr_step
theorem lr_step_q0 : lr_Step p L g w .q0 := by lr_step
theorem lr_step_q1 : lr_Step p L g w .q1 := by lr_step
theorem lr_step_uk : lr_Step p L g w .uk := by lr_step
theorem lr_step_pgLd {per : Per} {it : Fin 2} :
    lr_Step p L g w (.pgLd per it) := by lr_step

theorem lr_step_total (hp : Pre p L m) {k : Epilogue.Scan} : lr_Step p L g w (.total k) := by
  intro v kk e d' hO hn
  lr_tgt
  refine lr_ok_afterTotal hp fun hk => ?_
  rcases hk with rfl | rfl <;> exact hO
theorem lr_step_tiles (hp : Pre p L m) {l : Bool} : lr_Step p L g w (.tiles l) := by
  intro v kk e d' hO hn
  lr_tgt
  · simp [lr_Ok]
  · simp only [Option.map_eq_some_iff, Option.some.injEq] at hn
    obtain ⟨a, ha, rfl⟩ := hn
    exact lr_ok_afterTiles hp hO ha
theorem lr_step_pgSt {per : Per} {it : Fin 2} : lr_Step p L g w (.pgSt per it) := by lr_step
theorem lr_step_rwSt {per : Per} {it : Fin 2} : lr_Step p L g w (.rwSt per it) := by lr_step
theorem lr_step_slot {per : Per} {hv : Bool} : lr_Step p L g w (.slot per hv) := by lr_step
theorem lr_step_ptP {per : Per} {hv : Bool} {it : Fin 2} :
    lr_Step p L g w (.ptP per hv it) := by lr_step
theorem lr_step_ptR {per : Per} {hv : Bool} {it : Fin 2} :
    lr_Step p L g w (.ptR per hv it) := by lr_step
theorem lr_step_ptS {per : Per} {hv : Bool} {it : Fin 2} :
    lr_Step p L g w (.ptS per hv it) := by lr_step
theorem lr_step_lw {per : Per} {hv : Bool} {h : Fin 2} : lr_Step p L g w (.lw per hv h) := by
  lr_step
theorem lr_step_xl {per : Per} {hv : Bool} {i : Fin 16} : lr_Step p L g w (.xl per hv i) := by
  lr_step
theorem lr_step_xh {per : Per} {hv : Bool} {i : Fin 16} : lr_Step p L g w (.xh per hv i) := by
  lr_step
theorem lr_step_cp {per : Per} {hv : Bool} {i : Fin 16} {c : Fin 2} :
    lr_Step p L g w (.cp per hv i c) := by lr_step
theorem lr_step_commit {per : Per} {hv : Bool} : lr_Step p L g w (.commit per hv) := by lr_step
theorem lr_step_arrive (hp : Pre p L m) {per : Per} {hv : Bool} :
    lr_Step p L g w (.arrive per hv) := by lr_step
theorem lr_step_tw {t : Fin 7} : lr_Step p L g w (.tw t) := by lr_step
theorem lr_step_te (hp : Pre p L m) {t : Fin 7} {i : Fin 3} : lr_Step p L g w (.te t i) := by
  lr_step
theorem lr_step_ta {t : Fin 7} : lr_Step p L g w (.ta t) := by lr_step
theorem lr_step_tc (hp : Pre p L m) {t : Fin 7} {c : Fin 2} : lr_Step p L g w (.tc t c) := by
  lr_step
theorem lr_step_dw {i : Fin 3} : lr_Step p L g w (.dw i) := by lr_step
theorem lr_step_dq : lr_Step p L g w .dq := by lr_step
theorem lr_step_de : lr_Step p L g w .de := by lr_step
theorem lr_step_da : lr_Step p L g w .da := by lr_step
theorem lr_step_exit : lr_Step p L g w .exit := by lr_step

theorem lr_stepAll (hp : Pre p L m) (s : Site) : lr_Step p L g w s := by
  cases s with
  | setmax => exact lr_step_setmax hp
  | word => exact lr_step_word
  | down => exact lr_step_down
  | up => exact lr_step_up
  | total => exact lr_step_total hp
  | vote => exact lr_step_vote
  | pre => exact lr_step_pre
  | tiles => exact lr_step_tiles hp
  | q0 => exact lr_step_q0
  | q1 => exact lr_step_q1
  | uk => exact lr_step_uk
  | pgLd => exact lr_step_pgLd
  | pgSt => exact lr_step_pgSt
  | rwSt => exact lr_step_rwSt
  | slot => exact lr_step_slot
  | ptP => exact lr_step_ptP
  | ptR => exact lr_step_ptR
  | ptS => exact lr_step_ptS
  | lw => exact lr_step_lw
  | xl => exact lr_step_xl
  | xh => exact lr_step_xh
  | cp => exact lr_step_cp
  | commit => exact lr_step_commit
  | arrive => exact lr_step_arrive hp
  | tw => exact lr_step_tw
  | te => exact lr_step_te hp
  | ta => exact lr_step_ta
  | tc => exact lr_step_tc hp
  | dw => exact lr_step_dw
  | dq => exact lr_step_dq
  | de => exact lr_step_de
  | da => exact lr_step_da
  | exit => exact lr_step_exit

/-- **The read-address invariant holds at every followed loader state.** -/
theorem lr_ok (hp : Pre p L m) {b : Bool} :
    ∀ k (d : D), k ≤ (X.tr g).length →
      Frame.stateAt (Thread.ctl p L) X g k = some (some (.inr ⟨.loader b, d⟩)) →
      lr_Ok p L g d := by
  refine Thread.lift (R := Thread.roleCtl p L) (i := .loader b)
    (fun d _ => lr_Ok p L g d) ?_ ?_
  · intro k s e _ _ _
    simp [lr_Ok]
  · intro k d e d' _ hP _ hn
    exact lr_stepAll hp d.site d.v d.k e d' hP hn

end Ok

/-! ## Page-table addresses -/

section Page
open Loader

theorem lr_shrur_W {a n : Nat} (ha : a < 2 ^ 32) (hn : n < 32) :
    shrur (W a) (i32 (n : Int)) = W (a / 2 ^ n) := by
  have h1 : (r32 (i32 (n : Int))).toNat = n := by
    simp only [r32, i32, truncBits, BitVec.toNat_ofNat, BitVec.toNat_ofInt]; omega
  simp only [shrur, h1, show ¬ n ≥ 32 by omega, ↓reduceIte, r32_W ha]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, W, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by have := Nat.div_le_self a (2 ^ n); omega)]

theorem lr_pgIdx_W {a : Nat} (ha : a < 2 ^ 31) : pgIdx (W a) = W (a / 16) := by
  have hm : mul64 (BitVec.ofNat 64 1) (zext (W a)) = W a := by
    apply BitVec.eq_of_toNat_eq
    simp only [mul64, r64, zext, r32, truncBits, W, BitVec.toNat_ofNat, BitVec.toNat_mul]
    simp
    omega
  have hh : hiWord (W a) = W 0 := by
    apply BitVec.eq_of_toNat_eq
    simp only [hiWord, truncBits, W, BitVec.toNat_ofNat]
    rw [Nat.div_eq_of_lt (by omega)]
    simp
  have hs : sub32 (W a) (W 0) = W a := by rw [sub32_W (by omega) (by omega)]; rfl
  have h1 := lr_shrur_W (a := a) (n := 1) (by omega) (by omega)
  have h3 := lr_shrur_W (a := a / 2) (n := 3) (by omega) (by omega)
  have ha2 : add32 (W (a / 2 ^ 1)) (W 0) = W (a / 2) := by rw [add32_W (by omega)]; rfl
  simp only [pgIdx, hm, hh, hs]
  rw [show (1 : Int) = ((1 : Nat) : Int) from rfl, h1, ha2,
    show (3 : Int) = ((3 : Nat) : Int) from rfl, h3]
  congr 1
  omega

theorem lr_wide4_W {a : Nat} (ha : a < 2 ^ 29) : wide4 (W a) = W (4 * a) := by
  have h1 : toSigned 32 (r32 (W a)) = a := by rw [r32_W (by omega)]; exact toSigned_W (by omega)
  have h4 : toSigned 32 (i32 4) = 4 := by decide
  unfold wide4 mulWide
  rw [h1, h4]
  apply BitVec.eq_of_toNat_eq
  simp only [beq_self_eq_true, ↓reduceIte, truncBits, W, BitVec.toNat_ofNat, BitVec.toNat_ofInt]
  push_cast
  omega

theorem lr_ptRow_toNat (hp : Pre p L m) {v : V} {b q : Nat} (hb : b < p.batch)
    (hch : chosen v.sc = W b) (hq : q < p.pageTableStride) :
    (add64 (ptRow p v) (W (4 * q))).toNat =
      p.pageTableBase + 4 * (b * p.pageTableStride + q) := by
  have hr := hp.ranges ⟨p.pageTableBase, 4 * p.batch * p.pageTableStride⟩
    (by simp [Params.inputRegions])
  simp only at hr
  have hbt := hp.shape.2.1
  have h4 : 4 * p.batch * p.pageTableStride = 4 * (p.batch * p.pageTableStride) := by ring
  have hsb : b * p.pageTableStride + q < p.batch * p.pageTableStride := by
    have : (b + 1) * p.pageTableStride ≤ p.batch * p.pageTableStride :=
      Nat.mul_le_mul_right _ hb
    rw [Nat.add_mul, Nat.one_mul] at this
    omega
  have hm : mul64 (BitVec.ofNat 64 p.pageTableStride) (sext (chosen v.sc)) =
      W (p.pageTableStride * b) := by
    rw [hch, sext_W (by omega)]
    apply BitVec.eq_of_toNat_eq
    simp only [mul64, r64, truncBits, W, BitVec.toNat_ofNat, BitVec.toNat_mul]
    have : p.pageTableStride * b < 2 ^ 62 := by rw [Nat.mul_comm]; omega
    have hs : p.pageTableStride < 2 ^ 64 := by
      have := Nat.le_mul_of_pos_left p.pageTableStride (show 0 < p.batch by omega)
      omega
    simp only [Nat.mod_mod, Nat.mod_eq_of_lt hs, Nat.mod_eq_of_lt (show b < 2 ^ 64 by omega)]
  simp only [ptRow, hm, shl64_2_W, add64_W, toNat_W (show p.pageTableBase +
    4 * (p.pageTableStride * b) + 4 * q < 2 ^ 64 by
      have : p.pageTableStride * b = b * p.pageTableStride := Nat.mul_comm _ _
      omega)]
  rw [Nat.mul_comm p.pageTableStride b]
  omega

end Page

/-! ## The loader warps' global reads -/

section Reads
open Loader LocalUb.GReads

/-- **The page-table facts at a page-table load** (`pg_facts` of the loader's ledger): the
chosen request `b`, the tile's page-table row at the first block, the used-K word `b`'s length
and a nonnegative row. -/
@[expose] def LdPgAt (p : Params) (L : Launch) (X : Execution) (S : TraceSched.CollSched L)
    (b0 : Bool) : Prop :=
  ∀ {g k : Nat} {d : D}, g < L.threads → Role.ofWarp (Thread.warp L g) = .loader b0 →
    k < (X.tr g).length →
    Frame.stateAt (Thread.ctl p L) X g k = some (some (.inr ⟨.loader b0, d⟩)) →
    TraceSched.RecvBefore L X S g k → ∀ {per : Per} {it : Fin 2}, d.site = .pgLd per it →
    ∃ b, b < p.batch ∧ chosen d.v.sc = W b ∧ (per = .prime → d.v.su.rd11 = ptRow p d.v) ∧
      d.v.ukw = W (p.kLength b) ∧ (row0 p L g d.v per it).toNat < 2 ^ 31

theorem lr_cuQ {N b : Nat} (hb : b ≤ p.batch) (h : N = p.cuQBase + 4 * b) :
    LocalUb.GReads.InWord p (Loader.wordAcc N) := by
  delta LocalUb.GReads.InWord
  exact ⟨rfl, ⟨N, ⟨rfl, Or.inl ⟨b, hb, h⟩⟩⟩⟩

theorem lr_usedK {N b : Nat} (hb : b < p.batch) (h : N = p.usedKBase + 4 * b) :
    LocalUb.GReads.InWord p (Loader.wordAcc N) := by
  delta LocalUb.GReads.InWord
  exact ⟨rfl, ⟨N, ⟨rfl, Or.inr (Or.inl ⟨b, hb, h⟩)⟩⟩⟩

/-- A page-table load at a state with the page-table facts reads a page-table word of the
chosen request at a row below its used length. -/
theorem lr_page (hp : Pre p L m) {v : V} {per : Per} {it : Fin 2}
    (hrow : rowCond p L g v per it = false) {b : Nat} (hb : b < p.batch)
    (hch : chosen v.sc = W b) (hrd : per = .prime → v.su.rd11 = ptRow p v)
    (hu : v.ukw = W (p.kLength b)) (hr0 : (row0 p L g v per it).toNat < 2 ^ 31) :
    LocalUb.GReads.InWord p (Loader.wordAcc (add64 (if per = .prime then v.su.rd11 else ptRow p v)
      (wide4 (pgIdx (row0 p L g v per it)))).toNat) := by
  have hkl := (hp.lengths b hb).2.2
  have hst := (hp.pageTable b hb).1
  generalize hr : (row0 p L g v per it).toNat = r at hr0
  have hrW : row0 p L g v per it = W r := by rw [← hr]; exact eq_W _
  have hlt : r < p.kLength b := by
    unfold rowCond at hrow
    split_ifs at hrow
    · rw [hrW, hu, scmp_ge_W hr0 (by omega)] at hrow; simpa using hrow
    · rw [geW_eq, hrW, hu, scmp_ge_W hr0 (by omega)] at hrow; simpa using hrow
  have hq : r / 16 < (p.kLength b + 15) / 16 := by omega
  have hbase : (if per = .prime then v.su.rd11 else ptRow p v) = ptRow p v := by
    split_ifs with hp'
    · exact hrd hp'
    · rfl
  rw [hbase, hrW, lr_pgIdx_W hr0, lr_wide4_W (by omega), lr_ptRow_toNat hp hb hch (by omega)]
  delta LocalUb.GReads.InWord
  exact ⟨rfl, _, rfl, .inr (.inr ⟨b, hb, r / 16, hq, rfl⟩)⟩

/-- **The loader warps' global reads are of input words** (`LocalUb.GReads.RoleReads`): the
scheduler's cumulative-query words (`word`, `q0`, `q1`), the chosen request's used-K word
(`uk`) and the tile's page-table words (`pgLd`, given the page-table facts `hpg`). -/
theorem loaderReads (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    {S : TraceSched.CollSched L} (hrb : ∀ g < L.threads, ∀ k, TraceSched.RecvBefore L X S g k)
    (b0 : Bool) (hpg : LdPgAt p L X S b0) : RoleReads p L X (.loader b0) := by
  intro g k pc a bs hg hq he hsh hloc
  have hub : ∀ f, Kind.rd a bs ≠ .ub f := fun f h => by cases h
  obtain ⟨d, hσ, hEv, -⟩ := TraceLoader.at_ld hp hX hq he hub
  have hk := (List.getElem?_eq_some_iff.mp he).1
  have hO := lr_ok hp k d hk.le hσ
  have hb := TraceScan.batch_lt hp
  have hl := lr_lane_lt L g
  have hcq := hp.ranges ⟨p.cuQBase, 4 * (p.batch + 1)⟩ (by simp [Params.inputRegions])
  have huk := hp.ranges ⟨p.usedKBase, 4 * p.batch⟩ (by simp [Params.inputRegions])
  simp only at hcq huk
  rcases d with ⟨s, v, kk⟩
  cases s <;> simp only [Loader.Ev] at hEv
  all_goals try (simp at hEv; done)
  case word k' =>
    simp only [lr_Ok] at hO
    cases k' <;> simp only at hEv hO <;>
      obtain ⟨bs', hk'⟩ | ⟨f, hf⟩ := hEv <;> (try cases hf) <;>
      simp only [Kind.rd.injEq] at hk' <;> rw [hk'.1]
    · refine lr_cuQ hO ?_
      rw [lr_laneW, lr_addrU (by omega) (by omega)]
    · obtain ⟨n, hg', hn⟩ := hO
      have hreq : reqOf L g v.sc.grp = W (n + 31 + laneOf L g) := by
        rw [hg', reqOf, addi31_W (by omega), lr_laneW]; exact add32_W (by omega)
      refine lr_cuQ hn ?_
      rw [hreq, lr_trunc, lr_addrS0 (by omega) (by omega)]
    · refine lr_cuQ hO ?_
      rw [lr_laneW, lr_addrU (by omega) (by omega)]
    · obtain ⟨n, hg', hn⟩ := hO
      have hreq : reqOf L g v.sc.grp = W (n + 31 + laneOf L g) := by
        rw [hg', reqOf, addi31_W (by omega), lr_laneW]; exact add32_W (by omega)
      refine lr_cuQ hn ?_
      rw [hreq, lr_trunc, lr_addrS0 (by omega) (by omega)]
  case q0 =>
    simp only [lr_Ok] at hO
    obtain ⟨b, hb', hch⟩ := hO
    obtain ⟨bs', hk'⟩ | ⟨f, hf⟩ := hEv
    swap; · cases hf
    simp only [Kind.rd.injEq] at hk'
    rw [hk'.1]
    exact lr_cuQ (b := b) (by omega) (by rw [hch, lr_addrS0 (by omega) (by omega)])
  case q1 =>
    simp only [lr_Ok] at hO
    obtain ⟨b, hb', hch⟩ := hO
    obtain ⟨bs', hk'⟩ | ⟨f, hf⟩ := hEv
    swap; · cases hf
    simp only [Kind.rd.injEq] at hk'
    rw [hk'.1]
    refine lr_cuQ (b := b + 1) (by omega) ?_
    have h4 := lr_addrS (base := p.cuQBase) (i := b) (off := 4) (by omega) (by omega) (by omega)
    simp only [Nat.cast_ofNat] at h4
    rw [hch]
    omega
  case uk =>
    simp only [lr_Ok] at hO
    obtain ⟨b, hb', hch⟩ := hO
    obtain ⟨bs', hk'⟩ | ⟨f, hf⟩ := hEv
    swap; · cases hf
    simp only [Kind.rd.injEq] at hk'
    rw [hk'.1]
    exact lr_usedK hb' (by rw [hch, lr_addrS0 (by omega) (by omega)])
  case pgLd per it =>
    simp only [lr_Ok] at hO
    obtain ⟨b, hb', hch, hrd, hu, hr0⟩ := hpg hg hq.1 hk hσ (hrb g hg k) rfl
    obtain ⟨bs', hk'⟩ | ⟨f, hf⟩ := hEv
    swap; · cases hf
    simp only [Kind.rd.injEq] at hk'
    rw [hk'.1]
    exact lr_page hp hO hb' hch hrd hu hr0
  all_goals
    obtain ⟨bs', hk'⟩ := hEv
    simp only [Kind.rd.injEq] at hk'
    rw [hk'.1] at hloc
    simp [lacc, Loc.at] at hloc

end Reads

end
end PTX.Kernels.TmlFa4Fwd.Proof.TraceScanLd

/-! # The softmax warps' barrier and poll rows

The counts of a softmax lane's CTA barriers and of its polls' rounds by state (`bcOf`, `ex`,
`cinv`), and from them the closed-form barrier and poll schedules `softBar` / `softPollR` with the
rows `barRow` / `pollRow`. -/

namespace PTX.Kernels.TmlFa4Fwd.Proof.TraceSoft
open PTX PTX.V5 PTX.V5.Core PTX.Kernels.TmlFa4Fwd.Proof.Arith32
open PTX.Kernels.TmlFa4Fwd.Proof.TraceScan PTX.Kernels.TmlFa4Fwd.Proof.TraceSched

noncomputable section

/-! ## The counts of a softmax lane's barriers and polls by state -/

/-- The CTA barriers before round `u` (`nB` Bias rounds: two barriers in the first and each Bias
round, one in each plain round). -/
@[expose] def rbase (nB u : Nat) : Nat := if u ≤ nB then 2 * u + 2 else 3 + nB + u

/-- The barriers of the current round before a round site. -/
@[expose] def roff : Softmax.Site → Nat
  | .barr _ => 1
  | .stat pl => if pl then 0 else 1
  | .narr r => if r = .plain then 0 else 1
  | .pst r _ | .pwst r _ | .parr r | .pws r | .pel r | .parr2 r | .pwend r =>
    if r = .plain then 1 else 2
  | _ => 0

/-- **The CTA barriers before a softmax state** (`C`: the credit polls, round `C - 1`). -/
@[expose] def bcOf (nB n : Nat) (s : Softmax.Site) (C : Nat) : Nat :=
  match s with
  | .setmax | .bar1 => 1
  | .word k | .down k | .up k _ | .total k => if k.late then 4 + nB + n else 2
  | .vote l | .pre l | .tiles l | .wend l | .barEnd l => if l then 4 + nB + n else 2
  | .exit l => if l then 5 + nB + n else 3
  | .q0 | .q1 | .uk | .wq => 2
  | .fin _ | .finarr => 3 + nB + n
  | s => rbase nB (C - 1) + roff s

/-- The first pass's sites before the rounds. -/
@[expose] def preS : Softmax.Site → Bool
  | .setmax | .bar1 | .q0 | .q1 | .uk | .wq => true
  | .word k | .down k | .up k _ | .total k => !k.late
  | .vote l | .pre l | .tiles l => !l
  | _ => false

/-- The round sites up to the Bias poll. -/
@[expose] def beforeWb : Softmax.Site → Bool
  | .ws _ | .sld _ _ | .wb _ => true
  | _ => false

/-- A slot wait site. -/
@[expose] def isWs : Softmax.Site → Bool
  | .ws _ => true
  | _ => false

/-- **The rounds of the poll at `x` before a softmax state**, where they are fixed. -/
@[expose] def ex (nB x : Nat) (s : Softmax.Site) (C : Nat) : Option Nat :=
  if x = 7738 then (match s with | .barEnd _ | .exit _ => none | _ => some 0)
  else match rk s with
  | none => if preS s then some 0 else none
  | some .first =>
    if x = 3420 then none
    else if x = 3425 then (if isWs s then some 0 else none)
    else if x = 3498 then (if beforeWb s then some 0 else none)
    else some 0
  | some .bias =>
    if x = 5109 then some (if isWs s then C - 2 else C - 1)
    else if x = 5181 then some (if beforeWb s then C - 2 else C - 1)
    else if x = 6558 then some (C - 2)
    else if x = 6676 ∨ x = 7463 then some 0 else none
  | some .plain =>
    if x = 6676 then some (if isWs s then C - 2 - nB else C - 1 - nB)
    else if x = 7463 then some (C - 2 - nB) else none

/-- The round facts of a state with `C` credit polls. -/
@[expose] def RF (nB n : Nat) (s : Softmax.Site) (C : Nat) : Prop :=
  (∀ r, rk s = some r → 1 ≤ C ∧ C - 1 < n ∧ (r = .first ↔ C - 1 = 0) ∧
    (r = .bias ↔ 1 ≤ C - 1 ∧ C - 1 ≤ nB) ∧ (r = .plain ↔ nB < C - 1)) ∧
  (FinS s → C = n + 1)

variable {p : Params} {L : Launch} {g nB n : Nat}

/-- **One step of the counts** from a state `d`. -/
@[expose] def StepOK (p : Params) (L : Launch) (g nB n : Nat) (d : Softmax.Control.D) : Prop :=
  ∀ (d' : Softmax.Control.D) (pc : Nat) (kd : Kind) (C : Nat),
    Softmax.Control.Ev p L g d ⟨pc, kd⟩ → pc = d.site.pc → (∀ f, kd ≠ .ub f) →
    Softmax.Control.succ p L g d ⟨pc, kd⟩ = some (some d') → nB ≤ n - 1 →
    RF nB n d.site C → RF nB n d'.site (C + b2n (okPoll (Softmax.bl L g 192) ⟨pc, kd⟩)) →
    bcOf nB n d'.site (C + b2n (okPoll (Softmax.bl L g 192) ⟨pc, kd⟩)) =
        bcOf nB n d.site C + b2n (Iface.isBarEv ⟨pc, kd⟩) ∧
      ∀ x v', ex nB x d'.site (C + b2n (okPoll (Softmax.bl L g 192) ⟨pc, kd⟩)) = some v' →
        ∃ v, ex nB x d.site C = some v ∧ v' = v + b2n (okPollAt x ⟨pc, kd⟩)

set_option hygiene false in
/-- The step proof's first part: the event kind. -/
local macro "step_pre" : tactic => `(tactic| (
  intro d' pc kd C hev hpc hub hn hnB hd hd'
  have h0 : (∃ f, kd = .ub f) ↔ False := ⟨fun ⟨f, h⟩ => hub f h, False.elim⟩
  simp only at hpc hd hd' ⊢
  subst hpc
  simp only [Softmax.Control.Ev, Softmax.rdOrUb, Softmax.tcLdOrUb, h0, or_false] at hev
  (try split at hev) <;> (try simp only [h0, or_false] at hev) <;>
    (repeat' (first | subst hev | obtain ⟨_, hev⟩ := hev))))

set_option hygiene false in
/-- The step proof after the event kind is known. -/
local macro "step_core" : tactic => `(tactic| (
  simp only [Softmax.Control.succ, Softmax.Control.afterTotal, Softmax.Control.scanExit,
      Softmax.Control.loopHead, Softmax.Control.D.ite, Softmax.Control.passStart,
      Softmax.Control.scAt, Softmax.Control.word32, Softmax.Control.afterTiles,
      Softmax.afterLoads, Softmax.pstNext, Softmax.Control.afterRound,
      Softmax.Control.afterFirst, Softmax.Control.afterBias, Softmax.Control.afterPlain,
      Softmax.Control.plainEntry] at hn <;>
  (repeat' split at hn) <;>
  (try simp only [Option.some.injEq, reduceCtorEq, Option.map_some, Option.map_none] at hn) <;>
  (try subst hn) <;>
  (try clear h0 hub) <;>
  refine ⟨?_, fun x v' hx => ?_⟩ <;>
  simp only [bcOf, ex, rk, preS, beforeWb, isWs, roff, rbase, FinS, RF,
    Softmax.rdOf, Iface.isBarEv, okPoll, sourceWaitSuccess, okPollAt, b2n,
    Epilogue.Scan.late, Softmax.pollOff, bl_eq, Softmax.Site.pc, Softmax.Rd.pc, beq_iff_eq,
    decide_true, decide_false, ite_true, ite_false, Bool.false_eq_true, Bool.true_eq_false,
    Option.some.injEq, reduceCtorEq, forall_eq', false_implies, true_implies,
    imp_false, not_true_eq_false, implies_true, and_true, true_and, Bool.not_false,
    Bool.not_true, Softmax.loopOf, false_iff, true_iff, iff_false, iff_true] at hd hd' ⊢ <;>
  (try simp only [bcOf, ex, rk, preS, beforeWb, isWs, roff, rbase, FinS, RF,
    Softmax.rdOf, Iface.isBarEv, okPoll, sourceWaitSuccess, okPollAt, b2n,
    Epilogue.Scan.late, Softmax.pollOff, bl_eq, Softmax.Site.pc, Softmax.Rd.pc, beq_iff_eq,
    decide_true, decide_false, ite_true, ite_false, Bool.false_eq_true, Bool.true_eq_false,
    Option.some.injEq, reduceCtorEq, forall_eq', false_implies, true_implies,
    imp_false, not_true_eq_false, implies_true, and_true, true_and, Bool.not_false,
    Bool.not_true, Softmax.loopOf, false_iff, true_iff, iff_false, iff_true] at hx) <;>
  first
  | (simp only [Bool.false_eq_true, not_true_eq_false] at *; done)
  | omega
  | (split_ifs <;> omega)
  | (split_ifs at hx ⊢ <;>
      simp only [Option.some.injEq, reduceCtorEq, exists_eq_left', false_and,
        exists_false] at hx ⊢ <;> omega)
  | fail "LEFT"))

set_option hygiene false in
/-- The step proof of one site. -/
local macro "step_tac" : tactic => `(tactic| (step_pre <;>
  simp only [Softmax.Control.succ, Softmax.Control.afterTotal, Softmax.Control.scanExit,
      Softmax.Control.loopHead, Softmax.Control.D.ite, Softmax.Control.passStart,
      Softmax.Control.scAt, Softmax.Control.word32, Softmax.Control.afterTiles,
      Softmax.afterLoads, Softmax.pstNext, Softmax.Control.afterRound,
      Softmax.Control.afterFirst, Softmax.Control.afterBias, Softmax.Control.afterPlain,
      Softmax.Control.plainEntry] at hn <;>
  (repeat' split at hn) <;>
  (try simp only [Option.some.injEq, reduceCtorEq, Option.map_some, Option.map_none] at hn) <;>
  (try subst hn) <;> (try simp only [Bool.not_eq_true] at *) <;> (try subst_vars) <;>
  (try clear h0 hub) <;>
  refine ⟨?_, fun x v' hx => ?_⟩ <;>
  simp only [bcOf, ex, rk, preS, beforeWb, isWs, roff, rbase, FinS, RF,
    Softmax.rdOf, Iface.isBarEv, okPoll, sourceWaitSuccess, okPollAt, b2n,
    Epilogue.Scan.late, Softmax.pollOff, bl_eq, Softmax.Site.pc, Softmax.Rd.pc, beq_iff_eq,
    decide_true, decide_false, ite_true, ite_false, Bool.false_eq_true, Bool.true_eq_false,
    Option.some.injEq, reduceCtorEq, forall_eq', false_implies, true_implies,
    imp_false, not_true_eq_false, implies_true, and_true, true_and, Bool.not_false,
    Bool.not_true, Softmax.loopOf, false_iff, true_iff, iff_false, iff_true] at hd hd' ⊢ <;>
  (try simp only [bcOf, ex, rk, preS, beforeWb, isWs, roff, rbase, FinS, RF,
    Softmax.rdOf, Iface.isBarEv, okPoll, sourceWaitSuccess, okPollAt, b2n,
    Epilogue.Scan.late, Softmax.pollOff, bl_eq, Softmax.Site.pc, Softmax.Rd.pc, beq_iff_eq,
    decide_true, decide_false, ite_true, ite_false, Bool.false_eq_true, Bool.true_eq_false,
    Option.some.injEq, reduceCtorEq, forall_eq', false_implies, true_implies,
    imp_false, not_true_eq_false, implies_true, and_true, true_and, Bool.not_false,
    Bool.not_true, Softmax.loopOf, false_iff, true_iff, iff_false, iff_true] at hx) <;>
  first
  | (simp only [Bool.false_eq_true, not_true_eq_false] at *; done)
  | omega
  | (split_ifs <;> omega)
  | (split_ifs at hx ⊢ <;>
      simp only [Option.some.injEq, reduceCtorEq, exists_eq_left', false_and,
        exists_false] at hx ⊢ <;> omega)
  | fail "LEFT"))

theorem cs_setmax  (v : Softmax.Control.V) (kk : Fin 4) (acc : List Value) :
    StepOK p L g nB n ⟨.setmax, v, kk, acc⟩ := by
  step_tac

theorem cs_bar1  (v : Softmax.Control.V) (kk : Fin 4) (acc : List Value) :
    StepOK p L g nB n ⟨.bar1, v, kk, acc⟩ := by
  step_tac

theorem cs_word (sk : Epilogue.Scan) (v : Softmax.Control.V) (kk : Fin 4) (acc : List Value) :
    StepOK p L g nB n ⟨.word sk, v, kk, acc⟩ := by
  cases sk <;> step_tac

theorem cs_down (sk : Epilogue.Scan) (v : Softmax.Control.V) (kk : Fin 4) (acc : List Value) :
    StepOK p L g nB n ⟨.down sk, v, kk, acc⟩ := by
  cases sk <;> step_tac

theorem cs_up (sk : Epilogue.Scan) (j : Fin 5)
    (v : Softmax.Control.V) (kk : Fin 4) (acc : List Value) :
    StepOK p L g nB n ⟨.up sk j, v, kk, acc⟩ := by
  cases sk <;> step_tac

theorem cs_total (sk : Epilogue.Scan) (v : Softmax.Control.V) (kk : Fin 4) (acc : List Value) :
    StepOK p L g nB n ⟨.total sk, v, kk, acc⟩ := by
  cases sk <;> step_tac

theorem cs_vote (l : Bool) (v : Softmax.Control.V) (kk : Fin 4) (acc : List Value) :
    StepOK p L g nB n ⟨.vote l, v, kk, acc⟩ := by
  cases l <;> step_tac

theorem cs_pre (l : Bool) (v : Softmax.Control.V) (kk : Fin 4) (acc : List Value) :
    StepOK p L g nB n ⟨.pre l, v, kk, acc⟩ := by
  cases l <;> step_tac

theorem cs_tiles (l : Bool) (v : Softmax.Control.V) (kk : Fin 4) (acc : List Value) :
    StepOK p L g nB n ⟨.tiles l, v, kk, acc⟩ := by
  cases l <;> step_tac

theorem cs_q0  (v : Softmax.Control.V) (kk : Fin 4) (acc : List Value) :
    StepOK p L g nB n ⟨.q0, v, kk, acc⟩ := by
  step_tac

theorem cs_q1  (v : Softmax.Control.V) (kk : Fin 4) (acc : List Value) :
    StepOK p L g nB n ⟨.q1, v, kk, acc⟩ := by
  step_tac

theorem cs_uk  (v : Softmax.Control.V) (kk : Fin 4) (acc : List Value) :
    StepOK p L g nB n ⟨.uk, v, kk, acc⟩ := by
  step_tac

theorem cs_wq  (v : Softmax.Control.V) (kk : Fin 4) (acc : List Value) :
    StepOK p L g nB n ⟨.wq, v, kk, acc⟩ := by
  step_tac

theorem cs_ws (r : Softmax.Rd) (v : Softmax.Control.V) (kk : Fin 4) (acc : List Value) :
    StepOK p L g nB n ⟨.ws r, v, kk, acc⟩ := by
  cases r <;> step_tac

theorem cs_sld (r : Softmax.Rd) (c : Fin 4)
    (v : Softmax.Control.V) (kk : Fin 4) (acc : List Value) :
    StepOK p L g nB n ⟨.sld r c, v, kk, acc⟩ := by
  cases r <;> step_tac

theorem cs_sldw (c : Fin 4) (v : Softmax.Control.V) (kk : Fin 4) (acc : List Value) :
    StepOK p L g nB n ⟨.sldw c, v, kk, acc⟩ := by
  step_tac

theorem cs_wb (b : Bool) (v : Softmax.Control.V) (kk : Fin 4) (acc : List Value) :
    StepOK p L g nB n ⟨.wb b, v, kk, acc⟩ := by
  cases b <;> step_tac

theorem cs_bld (b : Bool) (c : Fin 16) (v : Softmax.Control.V) (kk : Fin 4) (acc : List Value) :
    StepOK p L g nB n ⟨.bld b c, v, kk, acc⟩ := by
  cases b <;> step_tac

theorem cs_fence (b : Bool) (v : Softmax.Control.V) (kk : Fin 4) (acc : List Value) :
    StepOK p L g nB n ⟨.fence b, v, kk, acc⟩ := by
  cases b <;> step_tac

theorem cs_bsync (b : Bool) (v : Softmax.Control.V) (kk : Fin 4) (acc : List Value) :
    StepOK p L g nB n ⟨.bsync b, v, kk, acc⟩ := by
  cases b <;> step_tac

theorem cs_barr (b : Bool) (v : Softmax.Control.V) (kk : Fin 4) (acc : List Value) :
    StepOK p L g nB n ⟨.barr b, v, kk, acc⟩ := by
  cases b <;> step_tac

theorem cs_stat (b : Bool) (v : Softmax.Control.V) (kk : Fin 4) (acc : List Value) :
    StepOK p L g nB n ⟨.stat b, v, kk, acc⟩ := by
  cases b <;> step_tac

theorem cs_narr (r : Softmax.Rd) (v : Softmax.Control.V) (kk : Fin 4) (acc : List Value) :
    StepOK p L g nB n ⟨.narr r, v, kk, acc⟩ := by
  cases r <;> step_tac

theorem cs_pst_first0 (v : Softmax.Control.V) (kk : Fin 4) (acc : List Value) :
    StepOK p L g nB n ⟨.pst .first 0, v, kk, acc⟩ := by
  step_tac

theorem cs_pst_first1 (v : Softmax.Control.V) (kk : Fin 4) (acc : List Value) :
    StepOK p L g nB n ⟨.pst .first 1, v, kk, acc⟩ := by
  step_tac

theorem cs_pst_first2 (v : Softmax.Control.V) (kk : Fin 4) (acc : List Value) :
    StepOK p L g nB n ⟨.pst .first 2, v, kk, acc⟩ := by
  step_tac

theorem cs_pst_first3 (v : Softmax.Control.V) (kk : Fin 4) (acc : List Value) :
    StepOK p L g nB n ⟨.pst .first 3, v, kk, acc⟩ := by
  step_tac

theorem cs_pst_bias0 (v : Softmax.Control.V) (kk : Fin 4) (acc : List Value) :
    StepOK p L g nB n ⟨.pst .bias 0, v, kk, acc⟩ := by
  step_tac

theorem cs_pst_bias1 (v : Softmax.Control.V) (kk : Fin 4) (acc : List Value) :
    StepOK p L g nB n ⟨.pst .bias 1, v, kk, acc⟩ := by
  step_tac

theorem cs_pst_bias2 (v : Softmax.Control.V) (kk : Fin 4) (acc : List Value) :
    StepOK p L g nB n ⟨.pst .bias 2, v, kk, acc⟩ := by
  step_tac

theorem cs_pst_bias3 (v : Softmax.Control.V) (kk : Fin 4) (acc : List Value) :
    StepOK p L g nB n ⟨.pst .bias 3, v, kk, acc⟩ := by
  step_tac

theorem cs_pst_plain0 (v : Softmax.Control.V) (kk : Fin 4) (acc : List Value) :
    StepOK p L g nB n ⟨.pst .plain 0, v, kk, acc⟩ := by
  step_tac

theorem cs_pst_plain1 (v : Softmax.Control.V) (kk : Fin 4) (acc : List Value) :
    StepOK p L g nB n ⟨.pst .plain 1, v, kk, acc⟩ := by
  step_tac

theorem cs_pst_plain2 (v : Softmax.Control.V) (kk : Fin 4) (acc : List Value) :
    StepOK p L g nB n ⟨.pst .plain 2, v, kk, acc⟩ := by
  step_tac

theorem cs_pst_plain3 (v : Softmax.Control.V) (kk : Fin 4) (acc : List Value) :
    StepOK p L g nB n ⟨.pst .plain 3, v, kk, acc⟩ := by
  step_tac


theorem cs_pwst (r : Softmax.Rd) (q : Fin 2)
    (v : Softmax.Control.V) (kk : Fin 4) (acc : List Value) :
    StepOK p L g nB n ⟨.pwst r q, v, kk, acc⟩ := by
  cases r <;> step_tac

theorem cs_parr (r : Softmax.Rd) (v : Softmax.Control.V) (kk : Fin 4) (acc : List Value) :
    StepOK p L g nB n ⟨.parr r, v, kk, acc⟩ := by
  cases r <;> step_tac

theorem cs_pws (r : Softmax.Rd) (v : Softmax.Control.V) (kk : Fin 4) (acc : List Value) :
    StepOK p L g nB n ⟨.pws r, v, kk, acc⟩ := by
  cases r <;> step_tac

theorem cs_pel (r : Softmax.Rd) (v : Softmax.Control.V) (kk : Fin 4) (acc : List Value) :
    StepOK p L g nB n ⟨.pel r, v, kk, acc⟩ := by
  cases r <;> step_tac

theorem cs_parr2 (r : Softmax.Rd) (v : Softmax.Control.V) (kk : Fin 4) (acc : List Value) :
    StepOK p L g nB n ⟨.parr2 r, v, kk, acc⟩ := by
  cases r <;> step_tac

theorem cs_pwend_first (v : Softmax.Control.V) (kk : Fin 4) (acc : List Value) :
    StepOK p L g nB n ⟨.pwend .first, v, kk, acc⟩ := by
  intro d' pc kd C hev hpc hub hn hnB hd hd'
  simp only at hpc hd hd' ⊢
  subst hpc
  simp only [Softmax.Control.Ev] at hev
  obtain ⟨ok, rfl⟩ := hev
  cases ok <;> step_core

theorem cs_pwend_bias (v : Softmax.Control.V) (kk : Fin 4) (acc : List Value) :
    StepOK p L g nB n ⟨.pwend .bias, v, kk, acc⟩ := by
  intro d' pc kd C hev hpc hub hn hnB hd hd'
  simp only at hpc hd hd' ⊢
  subst hpc
  simp only [Softmax.Control.Ev] at hev
  obtain ⟨ok, rfl⟩ := hev
  cases ok <;> step_core

theorem cs_pwend_plain (v : Softmax.Control.V) (kk : Fin 4) (acc : List Value) :
    StepOK p L g nB n ⟨.pwend .plain, v, kk, acc⟩ := by
  intro d' pc kd C hev hpc hub hn hnB hd hd'
  simp only at hpc hd hd' ⊢
  subst hpc
  simp only [Softmax.Control.Ev] at hev
  obtain ⟨ok, rfl⟩ := hev
  cases ok <;> step_core


theorem cs_fin0 (v : Softmax.Control.V) (kk : Fin 4) (acc : List Value) :
    StepOK p L g nB n ⟨.fin 0, v, kk, acc⟩ := by
  step_tac

theorem cs_fin1 (v : Softmax.Control.V) (kk : Fin 4) (acc : List Value) :
    StepOK p L g nB n ⟨.fin 1, v, kk, acc⟩ := by
  step_tac

theorem cs_finarr  (v : Softmax.Control.V) (kk : Fin 4) (acc : List Value) :
    StepOK p L g nB n ⟨.finarr, v, kk, acc⟩ := by
  step_tac

theorem cs_wend (l : Bool) (v : Softmax.Control.V) (kk : Fin 4) (acc : List Value) :
    StepOK p L g nB n ⟨.wend l, v, kk, acc⟩ := by
  cases l <;> step_tac

theorem cs_barEnd (l : Bool) (v : Softmax.Control.V) (kk : Fin 4) (acc : List Value) :
    StepOK p L g nB n ⟨.barEnd l, v, kk, acc⟩ := by
  cases l <;> step_tac

theorem cs_exit (l : Bool) (v : Softmax.Control.V) (kk : Fin 4) (acc : List Value) :
    StepOK p L g nB n ⟨.exit l, v, kk, acc⟩ := by
  cases l <;> step_tac


/-- The second pass and its end poll: the sites after the final statistics where the credit
polls are the rounds plus one. -/
@[expose] def postFin : Softmax.Site → Bool
  | .word k | .down k | .up k _ | .total k => k.late
  | .vote l | .pre l | .tiles l | .wend l => l
  | _ => false

/-- **A step into the second pass** comes from the final statistics or the second pass and is no
credit poll. -/
@[expose] def PfOK (p : Params) (L : Launch) (g : Nat) (d : Softmax.Control.D) : Prop :=
  ∀ (d' : Softmax.Control.D) (pc : Nat) (kd : Kind),
    Softmax.Control.Ev p L g d ⟨pc, kd⟩ → pc = d.site.pc → (∀ f, kd ≠ .ub f) →
    Softmax.Control.succ p L g d ⟨pc, kd⟩ = some (some d') → postFin d'.site = true →
    (FinS d.site ∨ postFin d.site = true) ∧ okPoll (Softmax.bl L g 192) ⟨pc, kd⟩ = false

set_option hygiene false in
/-- The proof of `PfOK` at one site. -/
local macro "pf_tac" : tactic => `(tactic| (
  intro d' pc kd hev hpc hub hn hpf
  have h0 : (∃ f, kd = .ub f) ↔ False := ⟨fun ⟨f, h⟩ => hub f h, False.elim⟩
  simp only at hpc ⊢
  subst hpc
  simp only [Softmax.Control.Ev, Softmax.rdOrUb, Softmax.tcLdOrUb, h0, or_false] at hev
  (try split at hev) <;> (try simp only [h0, or_false] at hev) <;>
    (repeat' (first | subst hev | obtain ⟨_, hev⟩ := hev)) <;>
  simp only [Softmax.Control.succ, Softmax.Control.afterTotal, Softmax.Control.scanExit,
      Softmax.Control.loopHead, Softmax.Control.D.ite, Softmax.Control.passStart,
      Softmax.Control.scAt, Softmax.Control.word32, Softmax.Control.afterTiles,
      Softmax.afterLoads, Softmax.pstNext, Softmax.Control.afterRound,
      Softmax.Control.afterFirst, Softmax.Control.afterBias, Softmax.Control.afterPlain,
      Softmax.Control.plainEntry] at hn <;>
  (repeat' split at hn) <;>
  (try simp only [Option.some.injEq, reduceCtorEq, Option.map_some, Option.map_none] at hn) <;>
  (try subst hn) <;> (try simp only [Bool.not_eq_true] at *) <;> (try subst_vars) <;>
  simp only [postFin, FinS, okPoll, sourceWaitSuccess, Softmax.pollOff, bl_eq,
    Epilogue.Scan.late, Softmax.loopOf, Bool.false_eq_true, decide_true, decide_false,
    true_or, or_true, and_true, true_and, reduceCtorEq, Bool.not_eq_true,
    decide_eq_false_iff_not, ite_false,
    ite_true, ↓reduceIte]
    at hpf ⊢ <;>
  first
  | done
  | (simp only [Bool.false_eq_true, not_true_eq_false] at *; done)
  | omega
  | fail "LEFT"))

set_option hygiene false in
/-- The proof of `PfOK` once the event kind is known. -/
local macro "pf_core" : tactic => `(tactic| (
  simp only [Softmax.Control.succ, Softmax.Control.afterTotal, Softmax.Control.scanExit,
      Softmax.Control.loopHead, Softmax.Control.D.ite, Softmax.Control.passStart,
      Softmax.Control.scAt, Softmax.Control.word32, Softmax.Control.afterTiles,
      Softmax.afterLoads, Softmax.pstNext, Softmax.Control.afterRound,
      Softmax.Control.afterFirst, Softmax.Control.afterBias, Softmax.Control.afterPlain,
      Softmax.Control.plainEntry] at hn <;>
  (repeat' split at hn) <;>
  (try simp only [Option.some.injEq, reduceCtorEq, Option.map_some, Option.map_none] at hn) <;>
  (try subst hn) <;>
  simp only [postFin, FinS, okPoll, sourceWaitSuccess, Softmax.pollOff, bl_eq,
    Epilogue.Scan.late, Softmax.loopOf, Bool.false_eq_true, decide_true, decide_false,
    true_or, or_true, and_true, true_and, reduceCtorEq, Bool.not_eq_true,
    decide_eq_false_iff_not, ite_false,
    ite_true, ↓reduceIte]
    at hpf ⊢ <;>
  first
  | done
  | (simp only [Bool.false_eq_true, not_true_eq_false] at *; done)
  | omega
  | fail "LEFT"))

theorem pf_setmax (v : Softmax.Control.V) (kk : Fin 4) (acc : List Value) :
    PfOK p L g ⟨.setmax, v, kk, acc⟩ := by
  pf_tac

theorem pf_bar1 (v : Softmax.Control.V) (kk : Fin 4) (acc : List Value) :
    PfOK p L g ⟨.bar1, v, kk, acc⟩ := by
  pf_tac

theorem pf_word (sk : Epilogue.Scan)(v : Softmax.Control.V) (kk : Fin 4) (acc : List Value) :
    PfOK p L g ⟨.word sk, v, kk, acc⟩ := by
  cases sk <;> pf_tac

theorem pf_down (sk : Epilogue.Scan)(v : Softmax.Control.V) (kk : Fin 4) (acc : List Value) :
    PfOK p L g ⟨.down sk, v, kk, acc⟩ := by
  cases sk <;> pf_tac

theorem pf_up (sk : Epilogue.Scan) (j : Fin 5)
    (v : Softmax.Control.V) (kk : Fin 4) (acc : List Value) :
    PfOK p L g ⟨.up sk j, v, kk, acc⟩ := by
  cases sk <;> pf_tac

theorem pf_total (sk : Epilogue.Scan)(v : Softmax.Control.V) (kk : Fin 4) (acc : List Value) :
    PfOK p L g ⟨.total sk, v, kk, acc⟩ := by
  cases sk <;> pf_tac

theorem pf_vote (l : Bool)(v : Softmax.Control.V) (kk : Fin 4) (acc : List Value) :
    PfOK p L g ⟨.vote l, v, kk, acc⟩ := by
  cases l <;> pf_tac

theorem pf_pre (l : Bool)(v : Softmax.Control.V) (kk : Fin 4) (acc : List Value) :
    PfOK p L g ⟨.pre l, v, kk, acc⟩ := by
  cases l <;> pf_tac

theorem pf_tiles (l : Bool)(v : Softmax.Control.V) (kk : Fin 4) (acc : List Value) :
    PfOK p L g ⟨.tiles l, v, kk, acc⟩ := by
  cases l <;> pf_tac

theorem pf_q0 (v : Softmax.Control.V) (kk : Fin 4) (acc : List Value) :
    PfOK p L g ⟨.q0, v, kk, acc⟩ := by
  pf_tac

theorem pf_q1 (v : Softmax.Control.V) (kk : Fin 4) (acc : List Value) :
    PfOK p L g ⟨.q1, v, kk, acc⟩ := by
  pf_tac

theorem pf_uk (v : Softmax.Control.V) (kk : Fin 4) (acc : List Value) :
    PfOK p L g ⟨.uk, v, kk, acc⟩ := by
  pf_tac

theorem pf_wq (v : Softmax.Control.V) (kk : Fin 4) (acc : List Value) :
    PfOK p L g ⟨.wq, v, kk, acc⟩ := by
  pf_tac

theorem pf_ws (r : Softmax.Rd)(v : Softmax.Control.V) (kk : Fin 4) (acc : List Value) :
    PfOK p L g ⟨.ws r, v, kk, acc⟩ := by
  cases r <;> pf_tac

theorem pf_sld (r : Softmax.Rd) (c : Fin 4)(v : Softmax.Control.V) (kk : Fin 4) (acc : List Value) :
    PfOK p L g ⟨.sld r c, v, kk, acc⟩ := by
  cases r <;> pf_tac

theorem pf_sldw (c : Fin 4)(v : Softmax.Control.V) (kk : Fin 4) (acc : List Value) :
    PfOK p L g ⟨.sldw c, v, kk, acc⟩ := by
  pf_tac

theorem pf_wb (b : Bool)(v : Softmax.Control.V) (kk : Fin 4) (acc : List Value) :
    PfOK p L g ⟨.wb b, v, kk, acc⟩ := by
  cases b <;> pf_tac

theorem pf_bld (b : Bool) (c : Fin 16)(v : Softmax.Control.V) (kk : Fin 4) (acc : List Value) :
    PfOK p L g ⟨.bld b c, v, kk, acc⟩ := by
  cases b <;> pf_tac

theorem pf_fence (b : Bool)(v : Softmax.Control.V) (kk : Fin 4) (acc : List Value) :
    PfOK p L g ⟨.fence b, v, kk, acc⟩ := by
  cases b <;> pf_tac

theorem pf_bsync (b : Bool)(v : Softmax.Control.V) (kk : Fin 4) (acc : List Value) :
    PfOK p L g ⟨.bsync b, v, kk, acc⟩ := by
  cases b <;> pf_tac

theorem pf_barr (b : Bool)(v : Softmax.Control.V) (kk : Fin 4) (acc : List Value) :
    PfOK p L g ⟨.barr b, v, kk, acc⟩ := by
  cases b <;> pf_tac

theorem pf_stat (b : Bool)(v : Softmax.Control.V) (kk : Fin 4) (acc : List Value) :
    PfOK p L g ⟨.stat b, v, kk, acc⟩ := by
  cases b <;> pf_tac

theorem pf_narr (r : Softmax.Rd)(v : Softmax.Control.V) (kk : Fin 4) (acc : List Value) :
    PfOK p L g ⟨.narr r, v, kk, acc⟩ := by
  cases r <;> pf_tac

theorem pf_pwst (r : Softmax.Rd) (q : Fin 2)
    (v : Softmax.Control.V) (kk : Fin 4) (acc : List Value) :
    PfOK p L g ⟨.pwst r q, v, kk, acc⟩ := by
  cases r <;> pf_tac

theorem pf_parr (r : Softmax.Rd)(v : Softmax.Control.V) (kk : Fin 4) (acc : List Value) :
    PfOK p L g ⟨.parr r, v, kk, acc⟩ := by
  cases r <;> pf_tac

theorem pf_pws (r : Softmax.Rd)(v : Softmax.Control.V) (kk : Fin 4) (acc : List Value) :
    PfOK p L g ⟨.pws r, v, kk, acc⟩ := by
  cases r <;> pf_tac

theorem pf_pel (r : Softmax.Rd)(v : Softmax.Control.V) (kk : Fin 4) (acc : List Value) :
    PfOK p L g ⟨.pel r, v, kk, acc⟩ := by
  cases r <;> pf_tac

theorem pf_parr2 (r : Softmax.Rd)(v : Softmax.Control.V) (kk : Fin 4) (acc : List Value) :
    PfOK p L g ⟨.parr2 r, v, kk, acc⟩ := by
  cases r <;> pf_tac

theorem pf_finarr (v : Softmax.Control.V) (kk : Fin 4) (acc : List Value) :
    PfOK p L g ⟨.finarr, v, kk, acc⟩ := by
  pf_tac

theorem pf_wend (l : Bool)(v : Softmax.Control.V) (kk : Fin 4) (acc : List Value) :
    PfOK p L g ⟨.wend l, v, kk, acc⟩ := by
  cases l <;> pf_tac

theorem pf_barEnd (l : Bool)(v : Softmax.Control.V) (kk : Fin 4) (acc : List Value) :
    PfOK p L g ⟨.barEnd l, v, kk, acc⟩ := by
  cases l <;> pf_tac

theorem pf_exit (l : Bool)(v : Softmax.Control.V) (kk : Fin 4) (acc : List Value) :
    PfOK p L g ⟨.exit l, v, kk, acc⟩ := by
  cases l <;> pf_tac

theorem pf_pst_first0 (v : Softmax.Control.V) (kk : Fin 4) (acc : List Value) :
    PfOK p L g ⟨.pst .first 0, v, kk, acc⟩ := by
  pf_tac

theorem pf_pst_first1 (v : Softmax.Control.V) (kk : Fin 4) (acc : List Value) :
    PfOK p L g ⟨.pst .first 1, v, kk, acc⟩ := by
  pf_tac

theorem pf_pst_first2 (v : Softmax.Control.V) (kk : Fin 4) (acc : List Value) :
    PfOK p L g ⟨.pst .first 2, v, kk, acc⟩ := by
  pf_tac

theorem pf_pst_first3 (v : Softmax.Control.V) (kk : Fin 4) (acc : List Value) :
    PfOK p L g ⟨.pst .first 3, v, kk, acc⟩ := by
  pf_tac

theorem pf_pwend_first (v : Softmax.Control.V) (kk : Fin 4) (acc : List Value) :
    PfOK p L g ⟨.pwend .first, v, kk, acc⟩ := by
  intro d' pc kd hev hpc hub hn hpf
  simp only at hpc ⊢
  subst hpc
  simp only [Softmax.Control.Ev] at hev
  obtain ⟨ok, rfl⟩ := hev
  cases ok <;> pf_core

theorem pf_pst_bias0 (v : Softmax.Control.V) (kk : Fin 4) (acc : List Value) :
    PfOK p L g ⟨.pst .bias 0, v, kk, acc⟩ := by
  pf_tac

theorem pf_pst_bias1 (v : Softmax.Control.V) (kk : Fin 4) (acc : List Value) :
    PfOK p L g ⟨.pst .bias 1, v, kk, acc⟩ := by
  pf_tac

theorem pf_pst_bias2 (v : Softmax.Control.V) (kk : Fin 4) (acc : List Value) :
    PfOK p L g ⟨.pst .bias 2, v, kk, acc⟩ := by
  pf_tac

theorem pf_pst_bias3 (v : Softmax.Control.V) (kk : Fin 4) (acc : List Value) :
    PfOK p L g ⟨.pst .bias 3, v, kk, acc⟩ := by
  pf_tac

theorem pf_pwend_bias (v : Softmax.Control.V) (kk : Fin 4) (acc : List Value) :
    PfOK p L g ⟨.pwend .bias, v, kk, acc⟩ := by
  intro d' pc kd hev hpc hub hn hpf
  simp only at hpc ⊢
  subst hpc
  simp only [Softmax.Control.Ev] at hev
  obtain ⟨ok, rfl⟩ := hev
  cases ok <;> pf_core

theorem pf_pst_plain0 (v : Softmax.Control.V) (kk : Fin 4) (acc : List Value) :
    PfOK p L g ⟨.pst .plain 0, v, kk, acc⟩ := by
  pf_tac

theorem pf_pst_plain1 (v : Softmax.Control.V) (kk : Fin 4) (acc : List Value) :
    PfOK p L g ⟨.pst .plain 1, v, kk, acc⟩ := by
  pf_tac

theorem pf_pst_plain2 (v : Softmax.Control.V) (kk : Fin 4) (acc : List Value) :
    PfOK p L g ⟨.pst .plain 2, v, kk, acc⟩ := by
  pf_tac

theorem pf_pst_plain3 (v : Softmax.Control.V) (kk : Fin 4) (acc : List Value) :
    PfOK p L g ⟨.pst .plain 3, v, kk, acc⟩ := by
  pf_tac

theorem pf_pwend_plain (v : Softmax.Control.V) (kk : Fin 4) (acc : List Value) :
    PfOK p L g ⟨.pwend .plain, v, kk, acc⟩ := by
  intro d' pc kd hev hpc hub hn hpf
  simp only at hpc ⊢
  subst hpc
  simp only [Softmax.Control.Ev] at hev
  obtain ⟨ok, rfl⟩ := hev
  cases ok <;> pf_core

theorem pf_fin0 (v : Softmax.Control.V) (kk : Fin 4) (acc : List Value) :
    PfOK p L g ⟨.fin 0, v, kk, acc⟩ := by
  pf_tac

theorem pf_fin1 (v : Softmax.Control.V) (kk : Fin 4) (acc : List Value) :
    PfOK p L g ⟨.fin 1, v, kk, acc⟩ := by
  pf_tac

/-- **Steps into the second pass**, from every softmax state. -/
theorem pf_ok (d : Softmax.Control.D) : PfOK p L g d := by
  rcases d with ⟨site, v, kk, acc⟩
  cases site with
  | setmax => exact pf_setmax v kk acc
  | bar1 => exact pf_bar1 v kk acc
  | word sk => exact pf_word sk v kk acc
  | down sk => exact pf_down sk v kk acc
  | up sk j => exact pf_up sk j v kk acc
  | total sk => exact pf_total sk v kk acc
  | vote l => exact pf_vote l v kk acc
  | pre l => exact pf_pre l v kk acc
  | tiles l => exact pf_tiles l v kk acc
  | q0 => exact pf_q0 v kk acc
  | q1 => exact pf_q1 v kk acc
  | uk => exact pf_uk v kk acc
  | wq => exact pf_wq v kk acc
  | ws r => exact pf_ws r v kk acc
  | sld r c => exact pf_sld r c v kk acc
  | sldw c => exact pf_sldw c v kk acc
  | wb b => exact pf_wb b v kk acc
  | bld b c => exact pf_bld b c v kk acc
  | fence b => exact pf_fence b v kk acc
  | bsync b => exact pf_bsync b v kk acc
  | barr b => exact pf_barr b v kk acc
  | stat b => exact pf_stat b v kk acc
  | narr r => exact pf_narr r v kk acc
  | pst r q =>
    cases r <;> fin_cases q
    · exact pf_pst_first0 v kk acc
    · exact pf_pst_first1 v kk acc
    · exact pf_pst_first2 v kk acc
    · exact pf_pst_first3 v kk acc
    · exact pf_pst_bias0 v kk acc
    · exact pf_pst_bias1 v kk acc
    · exact pf_pst_bias2 v kk acc
    · exact pf_pst_bias3 v kk acc
    · exact pf_pst_plain0 v kk acc
    · exact pf_pst_plain1 v kk acc
    · exact pf_pst_plain2 v kk acc
    · exact pf_pst_plain3 v kk acc
  | pwst r q => exact pf_pwst r q v kk acc
  | parr r => exact pf_parr r v kk acc
  | pws r => exact pf_pws r v kk acc
  | pel r => exact pf_pel r v kk acc
  | parr2 r => exact pf_parr2 r v kk acc
  | pwend r =>
    cases r
    · exact pf_pwend_first v kk acc
    · exact pf_pwend_bias v kk acc
    · exact pf_pwend_plain v kk acc
  | fin q =>
    fin_cases q
    · exact pf_fin0 v kk acc
    · exact pf_fin1 v kk acc
  | finarr => exact pf_finarr v kk acc
  | wend l => exact pf_wend l v kk acc
  | barEnd l => exact pf_barEnd l v kk acc
  | exit l => exact pf_exit l v kk acc

/-- **One step of the counts**, from every softmax state. -/
theorem step_ok (d : Softmax.Control.D) : StepOK p L g nB n d := by
  rcases d with ⟨site, v, kk, acc⟩
  cases site with
  | setmax => exact cs_setmax v kk acc
  | bar1 => exact cs_bar1 v kk acc
  | word sk => exact cs_word sk v kk acc
  | down sk => exact cs_down sk v kk acc
  | up sk j => exact cs_up sk j v kk acc
  | total sk => exact cs_total sk v kk acc
  | vote l => exact cs_vote l v kk acc
  | pre l => exact cs_pre l v kk acc
  | tiles l => exact cs_tiles l v kk acc
  | q0 => exact cs_q0 v kk acc
  | q1 => exact cs_q1 v kk acc
  | uk => exact cs_uk v kk acc
  | wq => exact cs_wq v kk acc
  | ws r => exact cs_ws r v kk acc
  | sld r c => exact cs_sld r c v kk acc
  | sldw c => exact cs_sldw c v kk acc
  | wb b => exact cs_wb b v kk acc
  | bld b c => exact cs_bld b c v kk acc
  | fence b => exact cs_fence b v kk acc
  | bsync b => exact cs_bsync b v kk acc
  | barr b => exact cs_barr b v kk acc
  | stat b => exact cs_stat b v kk acc
  | narr r => exact cs_narr r v kk acc
  | pst r q =>
    cases r <;> fin_cases q
    · exact cs_pst_first0 v kk acc
    · exact cs_pst_first1 v kk acc
    · exact cs_pst_first2 v kk acc
    · exact cs_pst_first3 v kk acc
    · exact cs_pst_bias0 v kk acc
    · exact cs_pst_bias1 v kk acc
    · exact cs_pst_bias2 v kk acc
    · exact cs_pst_bias3 v kk acc
    · exact cs_pst_plain0 v kk acc
    · exact cs_pst_plain1 v kk acc
    · exact cs_pst_plain2 v kk acc
    · exact cs_pst_plain3 v kk acc
  | pwst r q => exact cs_pwst r q v kk acc
  | parr r => exact cs_parr r v kk acc
  | pws r => exact cs_pws r v kk acc
  | pel r => exact cs_pel r v kk acc
  | parr2 r => exact cs_parr2 r v kk acc
  | pwend r =>
    cases r
    · exact cs_pwend_first v kk acc
    · exact cs_pwend_bias v kk acc
    · exact cs_pwend_plain v kk acc
  | fin q =>
    fin_cases q
    · exact cs_fin0 v kk acc
    · exact cs_fin1 v kk acc
  | finarr => exact cs_finarr v kk acc
  | wend l => exact cs_wend l v kk acc
  | barEnd l => exact cs_barEnd l v kk acc
  | exit l => exact cs_exit l v kk acc


/-! ## The tile at a state -/

/-- The second pass's sites. -/
@[expose] def lateS : Softmax.Site → Bool
  | .word k | .down k | .up k _ | .total k => k.late
  | .vote l | .pre l | .tiles l | .wend l | .barEnd l | .exit l => l
  | _ => false

section Tile
variable {m : Mem0} {X : Execution} {S : CollSched L}

theorem cta_lt (hg : g < L.threads) : g / L.block < L.grid :=
  Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hg)

/-- **A softmax state after the first pass's pick has a tile.** -/
theorem tile_at (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (hI : InputWords p X) (hS : SoftSched p L S) (hg : g < L.threads)
    (hr : Role.ofWarp (Thread.warp L g) = .softmax) {k : Nat} {d : Softmax.Control.D}
    (hk : k < (X.tr g).length)
    (hσ : Frame.stateAt (Thread.ctl p L) X g k = some (some (.inr ⟨.softmax, d⟩)))
    (hrb : RecvBefore L X S g k) (hs : Post d.site ∨ lateS d.site = true) :
    ∃ t, Thread.tileMap p L (g / L.block) = some t := by
  have hF := (sinv hp hX hI hS hg hr k d hk.le hσ).2 hk hrb
  have hc := cta_lt hg
  rcases hs with hs | hs
  · obtain ⟨R, bal, hC, -, -⟩ := fits_post hF hs
    exact Corr.picked_tile hp hc hC.1.1
  · have hPS : ∃ n0 v0, PassStart p (g / L.block) true n0 v0 := by
      rcases d with ⟨site, v, kk, acc⟩
      cases site <;> simp only [lateS, Bool.false_eq_true] at hs <;>
        simp only [Fits, toE, siteE] at hF
      all_goals first
        | (obtain ⟨_, n0, v0, h, -⟩ := hF; simp only [hs] at h; exact ⟨n0, v0, h⟩)
        | (subst hs; obtain ⟨n0, v0, h, -⟩ := hF; exact ⟨n0, v0, h⟩)
    obtain ⟨n0, v0, R, bal, hP, -⟩ := hPS
    exact Corr.picked_tile hp hc hP

/-- **A softmax lane that ends after the first pass has no tile.** -/
theorem notile_at (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (hI : InputWords p X) (hS : SoftSched p L S) (hg : g < L.threads)
    (hr : Role.ofWarp (Thread.warp L g) = .softmax) {k : Nat} {d : Softmax.Control.D}
    (hk : k < (X.tr g).length)
    (hσ : Frame.stateAt (Thread.ctl p L) X g k = some (some (.inr ⟨.softmax, d⟩)))
    (hrb : RecvBefore L X S g k) (hs : siteE d.site = .exit false) :
    Thread.tileMap p L (g / L.block) = none := by
  have hF := (sinv hp hX hI hS hg hr k d hk.le hσ).2 hk hrb
  have hc := cta_lt hg
  simp only [Fits, toE, hs] at hF
  obtain ⟨n0, v0, -, R, hE, hA⟩ := hF
  cases ht : Thread.tileMap p L (g / L.block) with
  | none => rfl
  | some t =>
    exfalso
    have hP := ((scan_tile hp hc).1 t ht).1
    obtain rfl := hE.unique hP.1
    rcases hA with ⟨h1, -⟩ | ⟨bal, hB, -, -, -, hn⟩
    · rw [hP.2.2.1] at h1; cases h1
    · obtain rfl := hB.unique hP.2.1
      exact hn rfl hP

end Tile


/-! ## The counts along the trace -/

section Inv
variable {m : Mem0} {X : Execution} {S : CollSched L}

/-- The Bias rounds of lane `g`'s tile (`0` without a tile). -/
@[expose] def nBOf (p : Params) (L : Launch) (g : Nat) : Nat :=
  match Thread.tileMap p L (g / L.block) with
  | some t => biasRounds p L g t
  | none => 0

/-- The rounds of lane `g`'s tile (`0` without a tile). -/
@[expose] def nOf (p : Params) (L : Launch) (g : Nat) : Nat :=
  match Thread.tileMap p L (g / L.block) with
  | some t => t.n
  | none => 0

theorem nB_le : nBOf p L g ≤ nOf p L g - 1 := by
  unfold nBOf nOf biasRounds; split <;> omega

theorem soft_warp (hr : Role.ofWarp (Thread.warp L g) = .softmax) : Iface.warp L g < 8 := by
  have : Thread.warp L g < 8 := by unfold Role.ofWarp at hr; split_ifs at hr; omega
  exact this

/-- **The round facts at a softmax state.** -/
theorem rf_at (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (hI : InputWords p X) (hU : UsedKWords p X) (hS : SoftSched p L S)
    (hrb : ∀ k, RecvBefore L X S g k) (hg : g < L.threads)
    (hr : Role.ofWarp (Thread.warp L g) = .softmax) {k : Nat} {d : Softmax.Control.D}
    (hk : k < (X.tr g).length)
    (hσ : Frame.stateAt (Thread.ctl p L) X g k = some (some (.inr ⟨.softmax, d⟩))) :
    RF (nBOf p L g) (nOf p L g) d.site (ctOf L X g k).C := by
  have hw := soft_warp hr
  obtain ⟨e, he⟩ : ∃ e, X.get (g, k) = some e := ⟨_, List.getElem?_eq_getElem hk⟩
  have hno := noUb_of hX he
  have hpost : (∃ r, rk d.site = some r) ∨ FinS d.site → Post d.site := by
    rcases d with ⟨site, v, kk, acc⟩
    rintro (⟨r, h⟩ | h) <;> cases site <;> simp_all [rk, FinS, Post]
  refine ⟨fun r hrk => ?_, fun hf => ?_⟩
  · obtain ⟨t, hT⟩ := tile_at hp hX hI hS hg hr hk hσ (hrb k) (.inl (hpost (.inl ⟨r, hrk⟩)))
    obtain ⟨u, hC, hu, h1, h2, h3⟩ := round_of hp hX hI hU hS hrb hg hw hT hk.le hσ hno hrk
    simp only [nBOf, nOf, hT]
    rw [hC]
    exact ⟨by omega, by omega, by simpa using h1, by simpa using h2, by simpa using h3⟩
  · obtain ⟨t, hT⟩ := tile_at hp hX hI hS hg hr hk hσ (hrb k) (.inl (hpost (.inr hf)))
    have := (fin_of hp hX hI hU hS hrb hg hw hT hk.le hσ hno hf).2.2.1
    simp only [nOf, hT]
    exact this

theorem get_of_lt {i : Nat} (h : i < (X.tr g).length) : ∃ f, X.get (g, i) = some f :=
  ⟨_, List.getElem?_eq_getElem h⟩

/-- A softmax state makes no startup barrier. -/
theorem soft_not_bar0 (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (hg : g < L.threads) (hw : Iface.warp L g < 8) {j pc : Nat} {d : Softmax.Control.D}
    (hσ : Frame.stateAt (Thread.ctl p L) X g j = some (some (.inr ⟨.softmax, d⟩)))
    (he : X.get (g, j) = some ⟨pc, .bar Iface.barStart none .sync⟩) : False := by
  obtain ⟨t, ins, o, hat, hin, hc, hf⟩ := Thread.fires hp hX he (fun f h => by cases h) hσ
  have hev := Softmax.Control.shape hp hg hat hin.1 hc hf
  have hnb : 3 ≤ (Softmax.nbW L g).toNat := by rw [nbW_eq hw]; simp only [Iface.statId]; omega
  rcases d with ⟨site, v, kk, acc⟩
  cases site <;> simp only [Softmax.Control.Ev, Softmax.rdOrUb, Softmax.tcLdOrUb] at hev <;>
    (try split at hev) <;> simp [Iface.barStart] at hev

/-- The startup's barrier is the only one before the role's entry. -/
theorem entry_bars (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (hg : g < L.threads) (hw : Iface.warp L g < 8)
    {k : Nat} {s : Startup.D} (hσ : Frame.stateAt (Thread.ctl p L) X g k = some (some (.inl s)))
    {k' : Nat} {e' : Event} (he' : X.get (g, k') = some e') (hk' : k < k')
    {d : Softmax.Control.D}
    (hσ' : Frame.stateAt (Thread.ctl p L) X g k' = some (some (.inr ⟨.softmax, d⟩)))
    {d1 : Softmax.Control.D}
    (hent : Frame.stateAt (Thread.ctl p L) X g (k + 1) = some (some (.inr ⟨.softmax, d1⟩))) :
    ((X.tr g).take (k + 1)).countP Iface.isBarEv = 1 := by
  obtain ⟨j, hj, pc, hbj⟩ := Thread.bar0_before hp hX he' hσ'
  have hlen : k' < (X.tr g).length := (List.getElem?_eq_some_iff.mp he').1
  obtain ⟨k0, hk0, s0, e0, h1, -, h3, hall⟩ := Thread.inr_entry (R := Thread.roleCtl p L) hσ'
  have hk0 : k0 = k := by
    rcases Nat.lt_trichotomy k0 k with h | h | h
    · obtain ⟨d', hd'⟩ := hall k h hk'.le
      rw [hσ] at hd'; cases hd'
    · exact h
    · obtain ⟨s', hs'⟩ := Thread.inl_le (R := Thread.roleCtl p L) h1 (show k + 1 ≤ k0 by omega)
      rw [hs'] at hent; cases hent
  subst hk0
  have hjk : j ≤ k0 := by
    by_contra hc
    obtain ⟨d', hd'⟩ := hall j (by omega) hj.le
    exact soft_not_bar0 hp hX hg hw hd' hbj
  have key : ∀ i, j < i → i ≤ k0 + 1 → ((X.tr g).take i).countP Iface.isBarEv = 1 := by
    intro i
    induction i with
    | zero => intro h; omega
    | succ i ih =>
      intro h1' h2
      obtain ⟨f, hf⟩ := get_of_lt (X := X) (g := g) (i := i) (by omega)
      rw [Thread.countP_succ hf]
      obtain ⟨si, hsi⟩ := Thread.inl_le (R := Thread.roleCtl p L) h1 (show i ≤ k0 by omega)
      by_cases hij : i = j
      · subst hij
        rw [hbj] at hf
        cases hf
        have := (TraceStart.start_bar_first hp hX hbj rfl ⟨si, hsi⟩).2
        change ((X.tr g).take i).countP Iface.isBarEv = 0 at this
        rw [this]; rfl
      · have ih' := ih (by omega) (by omega)
        cases hb : Iface.isBarEv f
        · rw [ih']; rfl
        · have := (TraceStart.start_bar_first hp hX hf hb ⟨si, hsi⟩).2
          change ((X.tr g).take i).countP Iface.isBarEv = 0 at this
          omega
  exact key (k0 + 1) (by omega) le_rfl

/-- **The count invariant** at a softmax state before an event. -/
@[expose] def CInv (p : Params) (L : Launch) (X : Execution) (g : Nat) (d : Softmax.Control.D)
    (k : Nat) : Prop :=
  k < (X.tr g).length →
    ((X.tr g).take k).countP Iface.isBarEv =
        bcOf (nBOf p L g) (nOf p L g) d.site (ctOf L X g k).C ∧
      (∀ x v, ex (nBOf p L g) x d.site (ctOf L X g k).C = some v →
        pollRound x ((X.tr g).take k) = v) ∧
      (postFin d.site = true → (ctOf L X g k).C = nOf p L g + 1)

theorem cinv (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (hI : InputWords p X) (hU : UsedKWords p X) (hS : SoftSched p L S)
    (hrb : ∀ k, RecvBefore L X S g k) (hg : g < L.threads)
    (hr : Role.ofWarp (Thread.warp L g) = .softmax) :
    ∀ k (d : Softmax.Control.D), k ≤ (X.tr g).length →
      Frame.stateAt (Thread.ctl p L) X g k = some (some (.inr ⟨.softmax, d⟩)) →
      CInv p L X g d k := by
  have hw := soft_warp hr
  refine Thread.lift (R := Thread.roleCtl p L) (i := .softmax) (fun d k => CInv p L X g d k)
    ?_ ?_
  · intro k s e hσ he h1 hk1
    obtain ⟨e1, he1⟩ := get_of_lt (X := X) (g := g) hk1
    have hz := zero_entry hp hX hw hσ he
    have hC : (ctOf L X g (k + 1)).C = 0 := hz.2.1
    rw [hC]
    refine ⟨?_, fun x v hx => ?_, fun h => by simp [postFin] at h⟩
    · rw [entry_bars hp hX hg hw hσ he1 (by omega) h1 h1]
      rfl
    · have hv : v = 0 := by
        change ex _ x Softmax.Site.setmax 0 = some v at hx
        simp only [ex, rk, preS] at hx
        split at hx <;> simp_all
      subst hv
      apply Thread.countP_zero
      intro j hj f hf
      obtain ⟨sj, hsj⟩ := Thread.inl_le (R := Thread.roleCtl p L) hσ (show j ≤ k by omega)
      have hub := Thread.not_last hX hf (by omega)
      rcases start_kinds hp hX hf hub hsj with ⟨_, _, _, _, _, _, h⟩ | ⟨_, _, _, h⟩ |
        ⟨_, _, h⟩ | h | h <;> obtain ⟨pc, kd⟩ := f <;> simp only at h <;> subst h <;> rfl
  · intro k d e d' hσ hP he hn hk1
    change Softmax.Control.succ p L g d e = some (some d') at hn
    have hk : k < (X.tr g).length := (List.getElem?_eq_some_iff.mp he).1
    have hub := Thread.not_last hX he hk1
    obtain ⟨hb, hpl, hpf⟩ := hP hk
    have hσ' : Frame.stateAt (Thread.ctl p L) X g (k + 1) =
        some (some (.inr ⟨.softmax, d'⟩)) := by
      rw [Thread.step_role (R := Thread.roleCtl p L) hσ he]
      change (Softmax.Control.succ p L g d e).map _ = _
      rw [hn]; rfl
    have hC : (ctOf L X g (k + 1)).C =
        (ctOf L X g k).C + b2n (okPoll (Softmax.bl L g 192) e) := by
      rw [ctOf_succ he]; rfl
    obtain ⟨t0, ins, o, hat, hinv, hc, hf⟩ := Thread.fires hp hX he hub hσ
    have hev := Softmax.Control.shape hp hg hat hinv.1 hc hf
    have hpc := PTX.Proof.fires_event_pc hf
    have hrf := rf_at hp hX hI hU hS hrb hg hr hk hσ
    have hrf' := rf_at hp hX hI hU hS hrb hg hr hk1 hσ'
    obtain ⟨pc, kd⟩ := e
    rw [hC] at hrf' ⊢
    obtain ⟨h1, h2⟩ := step_ok d d' pc kd (ctOf L X g k).C hev hpc hub hn nB_le hrf hrf'
    refine ⟨?_, fun x v' hx => ?_, fun h' => ?_⟩
    rotate_right
    · obtain ⟨h3 | h3, h4⟩ := pf_ok d d' pc kd hev hpc hub hn h'
      · rw [h4, hrf.2 h3]; rfl
      · rw [h4, hpf h3]; rfl
    · rw [Thread.countP_succ he, h1, hb]; rfl
    · obtain ⟨v, hv, rfl⟩ := h2 x v' hx
      change ((X.tr g).take (k + 1)).countP (okPollAt x) = _
      rw [Thread.countP_succ he]
      change pollRound x ((X.tr g).take k) + _ = _
      rw [hpl x v hv]; rfl

end Inv


/-! ## The barrier and poll rows -/

section Rows
variable {m : Mem0} {X : Execution} {S : CollSched L}

/-- The kind of the `n`-th CTA-barrier event of softmax warp `w` of CTA `c` (lane
`c * L.block + 32 * w` represents the warp). -/
@[expose] def softBar (p : Params) (L : Launch) (c w n : Nat) : Kind :=
  if n = 0 then .bar Iface.barStart none .sync
  else if n = 1 then .bar 2 (some 416) .sync
  else match Thread.tileMap p L c with
    | none => .bar 2 (some 416) .arrive
    | some t =>
      if n < 4 + 2 * biasRounds p L (c * L.block + 32 * w) t then
        (if n % 2 = 0 then
          .bar (if Softmax.stg L (c * L.block + 32 * w) then 12 else 11) (some 128) .sync
        else .bar (Softmax.nbW L (c * L.block + 32 * w)).toNat (some 64) .arrive)
      else if n ≤ 3 + biasRounds p L (c * L.block + 32 * w) t + t.n then
        .bar (Softmax.nbW L (c * L.block + 32 * w)).toNat (some 64) .arrive
      else .bar 2 (some 416) .arrive

theorem softBar_zero (c w : Nat) : softBar p L c w 0 = .bar Iface.barStart none .sync := rfl

theorem rep_eq (hp : Pre p L m) (g : Nat) :
    (g / L.block * L.block + 32 * Thread.warp L g) % L.block / 32 = g % L.block / 32 ∧
      (g / L.block * L.block + 32 * Thread.warp L g) / L.block = g / L.block := by
  have hb : L.block = 512 := hp.block
  unfold Thread.warp
  rw [hb]
  omega

theorem rep_stg (hp : Pre p L m) (g : Nat) :
    Softmax.stg L (g / L.block * L.block + 32 * Thread.warp L g) = Softmax.stg L g := by
  simp only [Softmax.stg, Softmax.warpW, (rep_eq hp g).1]

theorem rep_nbW (hp : Pre p L m) (g : Nat) :
    Softmax.nbW L (g / L.block * L.block + 32 * Thread.warp L g) = Softmax.nbW L g := by
  simp only [Softmax.nbW, Softmax.stg, Softmax.warpW, (rep_eq hp g).1]

theorem rep_bias (hp : Pre p L m) (g : Nat) (t : Iface.Tile) :
    biasRounds p L (g / L.block * L.block + 32 * Thread.warp L g) t = biasRounds p L g t := by
  simp only [biasRounds, sbOf, Softmax.stg, Softmax.warpW, (rep_eq hp g).1]

theorem rep_bl (hp : Pre p L m) (g o : Nat) :
    Softmax.bl L (g / L.block * L.block + 32 * Thread.warp L g) o = Softmax.bl L g o := by
  simp only [Softmax.bl, Softmax.stS, Softmax.stg, Softmax.warpW, (rep_eq hp g).1,
    (rep_eq hp g).2]


section SoftBar
variable {c w n : Nat} {t : Iface.Tile}

theorem softBar_sb (hT : Thread.tileMap p L c = some t) (h2 : 2 ≤ n)
    (hlt : n < 4 + 2 * biasRounds p L (c * L.block + 32 * w) t) (he : n % 2 = 0) :
    softBar p L c w n =
      .bar (if Softmax.stg L (c * L.block + 32 * w) then 12 else 11) (some 128) .sync := by
  simp only [softBar, hT]
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left hlt, ite_eq_left he]

theorem softBar_nb (hT : Thread.tileMap p L c = some t) (h2 : 2 ≤ n)
    (h : (n < 4 + 2 * biasRounds p L (c * L.block + 32 * w) t ∧ n % 2 = 1) ∨
      (4 + 2 * biasRounds p L (c * L.block + 32 * w) t ≤ n ∧
        n ≤ 3 + biasRounds p L (c * L.block + 32 * w) t + t.n)) :
    softBar p L c w n = .bar (Softmax.nbW L (c * L.block + 32 * w)).toNat (some 64) .arrive := by
  simp only [softBar, hT]
  rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  rcases h with ⟨h1, h3⟩ | ⟨h1, h3⟩
  · rw [ite_eq_left h1, ite_eq_right (by omega)]
  · rw [ite_eq_right (by omega), ite_eq_left h3]

theorem softBar_end (hT : Thread.tileMap p L c = some t) (h2 : 2 ≤ n)
    (h1 : 4 + 2 * biasRounds p L (c * L.block + 32 * w) t ≤ n)
    (h3 : 3 + biasRounds p L (c * L.block + 32 * w) t + t.n < n) :
    softBar p L c w n = .bar 2 (some 416) .arrive := by
  simp only [softBar, hT]
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega)]

theorem softBar_none (hT : Thread.tileMap p L c = none) (h2 : 2 ≤ n) :
    softBar p L c w n = .bar 2 (some 416) .arrive := by
  simp only [softBar, hT]
  rw [ite_eq_right (by omega), ite_eq_right (by omega)]

end SoftBar

/-- **The softmax warps' CTA-barrier row.** -/
theorem barRow (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (hI : InputWords p X) (hU : UsedKWords p X) (hS : SoftSched p L S)
    {B : Nat → Nat → Nat → Kind} (hB : ∀ c w n, w < 8 → B c w n = softBar p L c w n) :
    Facts.BarRow p L X S B .softmax := by
  intro g k e hg hq hrb he hbe
  obtain ⟨hr, d, hσ⟩ := hq
  have hw := soft_warp hr
  have hk : k < (X.tr g).length := (List.getElem?_eq_some_iff.mp he).1
  have hub : ∀ f, e.kind ≠ .ub f := fun f h => by
    obtain ⟨pc, kd⟩ := e; simp only at h; subst h; simp [Iface.isBarEv] at hbe
  obtain ⟨hcnt, -, hpf⟩ := cinv hp hX hI hU hS hrb hg hr k d hk.le hσ hk
  have hrf := rf_at hp hX hI hU hS hrb hg hr hk hσ
  obtain ⟨t0, ins, o, hat, hin, hc, hf⟩ := Thread.fires hp hX he hub hσ
  have hev := Softmax.Control.shape hp hg hat hin.1 hc hf
  rw [hB _ _ _ (show Thread.warp L g < 8 from hw)]
  change e.kind = softBar p L (g / L.block) (Thread.warp L g) _
  change _ = softBar p L (g / L.block) (Thread.warp L g)
    (((X.tr g).take k).countP Iface.isBarEv)
  rw [hcnt]
  have hst := rep_stg hp g
  have hnb := rep_nbW hp g
  have hbr := rep_bias hp g
  have htile : Post d.site ∨ lateS d.site = true →
      ∃ t, Thread.tileMap p L (g / L.block) = some t :=
    tile_at hp hX hI hS hg hr hk hσ (hrb k)
  obtain ⟨pc, kd⟩ := e
  simp only at hub hbe ⊢
  rcases d with ⟨site, v, kk, acc⟩
  have h0 : (∃ f, kd = .ub f) ↔ False := ⟨fun ⟨f, h⟩ => hub f h, False.elim⟩
  cases site <;> simp only [Softmax.Control.Ev, Softmax.rdOrUb, Softmax.tcLdOrUb, h0,
    or_false] at hev <;> (try split at hev) <;>
    (repeat' (first | subst hev | obtain ⟨_, hev⟩ := hev)) <;>
    simp only [Iface.isBarEv, Bool.false_eq_true] at hbe
  · rfl
  all_goals have hnB : nBOf p L g ≤ nOf p L g - 1 := nB_le
  · rename_i b hs
    obtain ⟨t, hT⟩ := htile (.inl trivial)
    obtain ⟨h1, h2, h3, h4, -⟩ := hrf.1 _ rfl
    simp only [nBOf, nOf, hT] at h3 h4 hnB ⊢
    have hu : (ctOf L X g k).C - 1 ≤ biasRounds p L g t := by
      cases b <;> simp [Softmax.rdOf] at h3 h4 <;> omega
    simp only [bcOf, rbase, roff, hu, ↓reduceIte, Nat.add_zero]
    rw [softBar_sb hT (by omega) (by rw [hbr]; omega) (by omega), hst, hs]; rfl
  · rename_i b hs
    obtain ⟨t, hT⟩ := htile (.inl trivial)
    obtain ⟨h1, h2, h3, h4, -⟩ := hrf.1 _ rfl
    simp only [nBOf, nOf, hT] at h3 h4 hnB ⊢
    have hu : (ctOf L X g k).C - 1 ≤ biasRounds p L g t := by
      cases b <;> simp [Softmax.rdOf] at h3 h4 <;> omega
    simp only [bcOf, rbase, roff, hu, ↓reduceIte, Nat.add_zero]
    rw [softBar_sb hT (by omega) (by rw [hbr]; omega) (by omega), hst]
    simp [hs]
  · rename_i r
    obtain ⟨t, hT⟩ := htile (.inl trivial)
    obtain ⟨h1, h2, h3, h4, h5⟩ := hrf.1 _ rfl
    simp only [nBOf, nOf, hT] at h2 h3 h4 h5 hnB ⊢
    rw [← hnb]
    cases r <;> simp at h3 h4 h5
    · simp only [bcOf, rbase, roff, show (ctOf L X g k).C - 1 ≤ biasRounds p L g t by omega,
        ↓reduceIte, reduceCtorEq]
      exact (softBar_nb hT (by omega) (.inl ⟨by rw [hbr]; omega, by omega⟩)).symm
    · simp only [bcOf, rbase, roff, show (ctOf L X g k).C - 1 ≤ biasRounds p L g t by omega,
        ↓reduceIte, reduceCtorEq]
      exact (softBar_nb hT (by omega) (.inl ⟨by rw [hbr]; omega, by omega⟩)).symm
    · simp only [bcOf, rbase, roff, show ¬ (ctOf L X g k).C - 1 ≤ biasRounds p L g t by omega,
        ↓reduceIte]
      exact (softBar_nb hT (by omega) (.inr ⟨by rw [hbr]; omega, by rw [hbr]; omega⟩)).symm
  · obtain ⟨t, hT⟩ := htile (.inl trivial)
    have hn1 := (Thread.tileOk hp hT).2.blocks
    simp only [nBOf, nOf, hT] at hnB ⊢
    rw [← hnb]
    simp only [bcOf]
    exact (softBar_nb hT (by omega) (.inr ⟨by rw [hbr]; omega, by rw [hbr]⟩)).symm
  · rename_i l
    cases l
    · have hT := notile_at hp hX hI hS hg hr hk hσ (hrb k) rfl
      simp only [bcOf, Bool.false_eq_true, ↓reduceIte]
      exact (softBar_none hT le_rfl).symm
    · obtain ⟨t, hT⟩ := htile (.inr rfl)
      have hn1 := (Thread.tileOk hp hT).2.blocks
      simp only [nBOf, nOf, hT] at hnB ⊢
      simp only [bcOf, ↓reduceIte]
      exact (softBar_end hT (by omega) (by rw [hbr]; omega) (by rw [hbr]; omega)).symm


/-- The object and parity of softmax warp `w`'s poll at `x` in its round `r` (CTA `c`). -/
@[expose] def softPollR (p : Params) (L : Launch) (c w x r : Nat) : Loc × Nat :=
  (Softmax.bl L (c * L.block + 32 * w) (offAt x),
    if x = 3420 then 1
    else if x = 5109 ∨ x = 5181 ∨ x = 6558 then (r + 1) % 2
    else if x = 6676 ∨ x = 7463 then
      (match Thread.tileMap p L c with
        | some t => (r + 1 + biasRounds p L (c * L.block + 32 * w) t) % 2
        | none => 0)
    else if x = 7738 then
      (match Thread.tileMap p L c with
        | some t => t.n % 2
        | none => 1)
    else 0)

/-- **The softmax warps' poll row.** -/
theorem pollRow (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (hI : InputWords p X) (hU : UsedKWords p X) (hS : SoftSched p L S)
    {R : Nat × Nat → Nat → Nat → Loc × Nat}
    (hR : ∀ c w pc n, w < 8 → R (c, w) pc n = softPollR p L c w pc n) :
    Facts.PollRow p L X S R .softmax := by
  intro g k pc ml par ok acq sc hg hq hrb he
  obtain ⟨hr, d, hσ⟩ := hq
  have hw := soft_warp hr
  have hk : k < (X.tr g).length := (List.getElem?_eq_some_iff.mp he).1
  have hub : ∀ f, (Event.mk pc (.wait ml par ok acq sc)).kind ≠ .ub f := fun f h => by cases h
  obtain ⟨-, hpl, hpf⟩ := cinv hp hX hI hU hS hrb hg hr k d hk.le hσ hk
  have hrf := rf_at hp hX hI hU hS hrb hg hr hk hσ
  have hl := led hp hX hg hw hk.le hσ (noUb_of hX he)
  obtain ⟨t0, ins, o, hat, hin, hc, hf⟩ := Thread.fires hp hX he hub hσ
  have hev := Softmax.Control.shape hp hg hat hin.1 hc hf
  have hpc := PTX.Proof.fires_event_pc hf
  obtain ⟨hps, hml⟩ := sev_poll hev rfl
  rw [hR _ _ _ _ (show Thread.warp L g < 8 from hw)]
  change softPollR p L (g / L.block) (Thread.warp L g) pc _ = _
  have hbl := rep_bl hp g
  have hbr := rep_bias hp g
  have htile : Post d.site ∨ lateS d.site = true →
      ∃ t, Thread.tileMap p L (g / L.block) = some t :=
    tile_at hp hX hI hS hg hr hk hσ (hrb k)
  simp only at hpc
  subst hpc
  have hnB : nBOf p L g ≤ nOf p L g - 1 := nB_le
  rcases d with ⟨site, v, kk, acc⟩
  simp only [Softmax.Control.Ev] at hev
  have hC1 : ∀ x v, ex (nBOf p L g) x _ (ctOf L X g k).C = some v →
      pollRound x ((X.tr g).take k) = v := hpl
  clear hpl
  cases site with
  | wq =>
    obtain ⟨_, hev⟩ := hev
    simp only [Kind.wait.injEq] at hev
    obtain ⟨rfl, rfl, -, -, -⟩ := hev
    simp only [softPollR, hbl, Prod.mk.injEq, offAt, Softmax.pollOff, Softmax.Site.pc,
      Softmax.pollW]
    exact ⟨by norm_num, by norm_num; decide⟩
  | ws r =>
    obtain ⟨_, hev⟩ := hev
    simp only [Kind.wait.injEq] at hev
    obtain ⟨rfl, rfl, -, -, -⟩ := hev
    simp only [Led] at hl
    obtain ⟨u, hR, hK⟩ := hl
    have hCu : (ctOf L X g k).C = u + 1 := hR.2.1
    cases r
    · simp only [softPollR, hbl, Prod.mk.injEq, offAt, Softmax.pollOff, Softmax.Site.pc,
        Softmax.Rd.pc, Softmax.pollW]
      exact ⟨by norm_num, by norm_num; decide⟩
    · simp only [Kd] at hK
      have h1 := hC1 5109 ((ctOf L X g k).C - 2) (by simp [ex, rk, isWs])
      simp only [softPollR, hbl, Prod.mk.injEq, offAt, Softmax.pollOff, Softmax.Site.pc,
        Softmax.Rd.pc, Softmax.pollW, h1]
      refine ⟨by norm_num, ?_⟩
      simp only [par] at hK
      norm_num
      omega
    · simp only [Kd] at hK
      obtain ⟨t, hT⟩ := htile (.inl trivial)
      have h5 := (hrf.1 _ rfl).2.2.2.2
      simp only [nBOf, hT] at h5
      have h1 := hC1 6676 ((ctOf L X g k).C - 2 - nBOf p L g) (by simp [ex, rk, isWs])
      simp only [nBOf, hT] at h1
      simp only [softPollR, hbl, Prod.mk.injEq, offAt, Softmax.pollOff, Softmax.Site.pc,
        Softmax.Rd.pc, Softmax.pollW, h1, hT, hbr]
      refine ⟨by norm_num, ?_⟩
      simp only [par] at hK
      norm_num
      simp at h5
      omega
  | wb b =>
    obtain ⟨_, hev⟩ := hev
    simp only [Kind.wait.injEq] at hev
    obtain ⟨rfl, rfl, -, -, -⟩ := hev
    cases b
    · simp only [softPollR, hbl, Prod.mk.injEq, offAt, Softmax.pollOff, Softmax.Site.pc,
        Softmax.pollW]
      exact ⟨by norm_num, by norm_num; decide⟩
    · simp only [Led] at hl
      obtain ⟨u, hR, hK⟩ := hl
      have hCu : (ctOf L X g k).C = u + 1 := hR.2.1
      simp only [Kd, Softmax.rdOf, ite_true] at hK
      have h1 := hC1 5181 ((ctOf L X g k).C - 2) (by simp [ex, rk, beforeWb, Softmax.rdOf])
      simp only [softPollR, hbl, Prod.mk.injEq, offAt, Softmax.pollOff, Softmax.Site.pc,
        Softmax.pollW, ↓reduceIte, h1]
      refine ⟨by norm_num, ?_⟩
      simp only [par] at hK
      norm_num
      omega
  | pwend r =>
    obtain ⟨_, hev⟩ := hev
    simp only [Kind.wait.injEq] at hev
    obtain ⟨rfl, rfl, -, -, -⟩ := hev
    simp only [Led] at hl
    obtain ⟨u, hR, hK⟩ := hl
    have hCu : (ctOf L X g k).C = u + 1 := hR.2.1
    cases r
    · simp only [softPollR, hbl, Prod.mk.injEq, offAt, Softmax.pollOff, Softmax.Site.pc,
        Softmax.Rd.pc, Softmax.pollW]
      exact ⟨by norm_num, by norm_num; decide⟩
    · simp only [Kd] at hK
      have h1 := hC1 6558 ((ctOf L X g k).C - 2) (by simp [ex, rk])
      simp only [softPollR, hbl, Prod.mk.injEq, offAt, Softmax.pollOff, Softmax.Site.pc,
        Softmax.Rd.pc, Softmax.pollW, h1]
      refine ⟨by norm_num, ?_⟩
      simp only [par] at hK
      norm_num
      omega
    · simp only [Kd] at hK
      obtain ⟨t, hT⟩ := htile (.inl trivial)
      have h5 := (hrf.1 _ rfl).2.2.2.2
      simp only [nBOf, hT] at h5
      have h1 := hC1 7463 ((ctOf L X g k).C - 2 - nBOf p L g) (by simp [ex, rk])
      simp only [nBOf, hT] at h1
      simp only [softPollR, hbl, Prod.mk.injEq, offAt, Softmax.pollOff, Softmax.Site.pc,
        Softmax.Rd.pc, Softmax.pollW, h1, hT, hbr]
      refine ⟨by norm_num, ?_⟩
      simp only [par] at hK
      norm_num
      simp at h5
      omega
  | wend l =>
    obtain ⟨_, hev⟩ := hev
    simp only [Kind.wait.injEq] at hev
    obtain ⟨rfl, rfl, -, -, -⟩ := hev
    simp only [Led] at hl
    cases l
    · have hT := notile_at hp hX hI hS hg hr hk hσ (hrb k) rfl
      simp only [Bool.false_eq_true, ↓reduceIte] at hl
      simp only [softPollR, hbl, Prod.mk.injEq, offAt, Softmax.pollOff, Softmax.Site.pc,
        Softmax.pollW, hT]
      refine ⟨by norm_num, ?_⟩
      have := hl.2
      simp only [par] at this
      norm_num
      omega
    · obtain ⟨t, hT⟩ := htile (.inr rfl)
      simp only [↓reduceIte] at hl
      obtain ⟨n', hF⟩ := hl
      have hC := hpf rfl
      simp only [nOf, hT] at hC
      have hn' : n' = t.n := by have := hF.2.2.1; omega
      subst hn'
      simp only [softPollR, hbl, Prod.mk.injEq, offAt, Softmax.pollOff, Softmax.Site.pc,
        Softmax.pollW, hT]
      refine ⟨by norm_num, ?_⟩
      have := hF.2.2.2.2.2.2.2.1
      simp only [par] at this
      norm_num
      omega
  | _ => simp [PollSite] at hps

end Rows

end
end PTX.Kernels.TmlFa4Fwd.Proof.TraceSoft

namespace PTX.Kernels.TmlFa4Fwd.Proof.Facts
open PTX PTX.V5 PTX.V5.Core
open PTX.Kernels.TmlFa4Fwd.Proof.Thread PTX.Kernels.TmlFa4Fwd.Proof.Iface
open PTX.Kernels.TmlFa4Fwd.Proof.TraceScan PTX.Kernels.TmlFa4Fwd.Proof.TraceSched

noncomputable section

variable {p : Params} {L : Launch} {m : Mem0} {X : Execution}

/-! ## Roles of warps -/

theorem soft_of {w : Nat} (h : Role.ofWarp w = .softmax) : w < 8 := by
  unfold Role.ofWarp at h; split_ifs at h; omega

theorem corr_of {w : Nat} (h : Role.ofWarp w = .correction) : 8 ≤ w ∧ w < 12 := by
  unfold Role.ofWarp at h; split_ifs at h; omega

theorem mma_of {w : Nat} (h : Role.ofWarp w = .mma) : w = 12 := by
  unfold Role.ofWarp at h; split_ifs at h; omega

theorem epi_of {w : Nat} (h : Role.ofWarp w = .epilogue) : w = 13 := by
  unfold Role.ofWarp at h; split_ifs at h; omega

theorem ld_of {w : Nat} {b : Bool} (h : Role.ofWarp w = .loader b) :
    (w = 14 ∧ b = false) ∨ (w = 15 ∧ b = true) := by
  unfold Role.ofWarp at h; split_ifs at h <;> cases h <;> simp_all

theorem warp_lt16 (hp : Pre p L m) (g : Nat) : Thread.warp L g < 16 := by
  have hb := hp.block
  have := Nat.mod_lt g (show 0 < L.block by omega)
  unfold Thread.warp; omega

theorem stub_of (hp : Pre p L m) {g : Nat} {r : Startup.Entry}
    (h : Role.ofWarp (Thread.warp L g) = .stub r) : False := by
  have := warp_lt16 hp g
  unfold Role.ofWarp at h; split_ifs at h; omega

/-! ## The collective schedule -/

/-- **The collective schedule of every thread**, by its warp's role. -/
@[expose] def schedCl (p : Params) (L : Launch) (X : Execution) (g n : Nat) : Coll :=
  if Thread.warp L g < 8 then TraceSoft.softColl p L g n
  else if Thread.warp L g < 12 then Corr.corrColl p L (Corr.votePredX X) g n
  else if Thread.warp L g = 12 then TraceScanMma.mmaColl p L g n
  else if Thread.warp L g = 13 then epiColl p L g n
  else TraceScanLd.ldColl p L X g n

/-- The collectives of every thread before it exits. -/
@[expose] def schedTot (p : Params) (L : Launch) (g : Nat) : Nat :=
  if Thread.warp L g < 8 then TraceSoft.softTotal p L g
  else if Thread.warp L g < 12 then Corr.corrTotal p L g
  else if Thread.warp L g = 12 then TraceScanMma.mmaTotal p L g
  else if Thread.warp L g = 13 then epiTotal p L g
  else TraceScanLd.ldTotal p L g

theorem sched_warp {g h : Nat} (hw : SameWarp L g h) :
    schedTot p L g = schedTot p L h ∧
      ∀ n, (schedCl p L X g n).isShfl = (schedCl p L X h n).isShfl := by
  have hw' : Thread.warp L g = Thread.warp L h := hw.2
  unfold schedCl schedTot
  rw [hw']
  split_ifs
  · exact TraceSoft.softColl_warp hw
  · exact Corr.corrColl_warp hw
  · exact TraceScanMma.mmaColl_warp hw
  · exact epiColl_warp hw
  · exact TraceScanLd.ldColl_warp hw

/-- **The global collective schedule.** -/
abbrev schedS (p : Params) (L : Launch) (X : Execution) : CollSched L :=
  schedOf L (schedCl p L X) (schedTot p L) sched_warp

theorem sched_start {g j : Nat} (hj : j < 3) :
    schedCl p L X g j = .shfl (Thread.vOf L g j) := by
  unfold schedCl
  split_ifs
  · exact TraceSoft.softColl_start hj
  · exact Corr.corrColl_start hj
  · exact TraceScanMma.mmaColl_start hj
  · exact epiColl_start hj
  · exact TraceScanLd.ldColl_start hj

theorem sched_h0 (g j : Nat) (hj : j < 3) :
    (schedS p L X).shfl g j = true ∧ (schedS p L X).op g j = vOf L g j := by
  simp only [schedS, schedOf, sched_start hj, Coll.isShfl, and_self]

theorem sched_hT (g : Nat) : 3 ≤ (schedS p L X).total g := by
  show 3 ≤ schedTot p L g
  unfold schedTot
  split_ifs
  · exact TraceSoft.three_le_softTotal
  · exact Corr.three_le_corrTotal
  · exact TraceScanMma.three_le_mmaTotal
  · exact three_le_epiTotal
  · exact TraceScanLd.three_le_ldTotal

theorem follows_soft :
    Follows L (schedS p L X) .softmax (TraceSoft.softColl p L) (TraceSoft.softTotal p L) :=
  follows_schedOf fun g _ h => by
    have := soft_of h
    refine ⟨?_, funext fun n => ?_⟩ <;> simp [schedTot, schedCl, this]

theorem follows_corr :
    Follows L (schedS p L X) .correction (Corr.corrColl p L (Corr.votePredX X))
      (Corr.corrTotal p L) :=
  follows_schedOf fun g _ h => by
    have := corr_of h
    have h8 : ¬ Thread.warp L g < 8 := by omega
    refine ⟨?_, funext fun n => ?_⟩ <;> simp [schedTot, schedCl, h8, this.2]

theorem follows_mma :
    Follows L (schedS p L X) .mma (TraceScanMma.mmaColl p L) (TraceScanMma.mmaTotal p L) :=
  follows_schedOf fun g _ h => by
    have := mma_of h
    refine ⟨?_, funext fun n => ?_⟩ <;> simp [schedTot, schedCl, this]

theorem follows_epi : Follows L (schedS p L X) .epilogue (epiColl p L) (epiTotal p L) :=
  follows_schedOf fun g _ h => by
    have := epi_of h
    refine ⟨?_, funext fun n => ?_⟩ <;> simp [schedTot, schedCl, this]

theorem follows_ld {b : Bool} :
    Follows L (schedS p L X) (.loader b) (TraceScanLd.ldColl p L X) (TraceScanLd.ldTotal p L) :=
  follows_schedOf fun g _ h => by
    have h' : Thread.warp L g = 14 ∨ Thread.warp L g = 15 := by
      rcases ld_of h with h | h <;> simp [h.1]
    rcases h' with h' | h' <;>
      refine ⟨?_, funext fun n => ?_⟩ <;> simp [schedTot, schedCl, h']

/-- Every thread past the launch has an empty trace, so it received the scheduled values. -/
theorem recv_all (hX : Consistent L kernel Assumptions.all m X) {S : CollSched L}
    (h : ∀ g < L.threads, ∀ k, RecvBefore L X S g k) : ∀ g k, RecvBefore L X S g k := by
  intro g k
  by_cases hg : g < L.threads
  · exact h g hg k
  · have he : X.tr g = [] := hX.outside g (by omega)
    intro i _
    have hn : X.get (g, i) = none := by simp [Execution.get, he]
    refine ⟨fun _ _ _ _ _ _ _ h => ?_, fun _ _ _ _ h => ?_⟩
    · rw [hn] at h; cases h
    · rw [hn] at h; cases h

/-! ## The barrier and poll schedules -/

theorem BarRow.congr {S : CollSched L} {B B' : Nat → Nat → Nat → Kind} {r : Role}
    (h : BarRow p L X S B r) (hB : ∀ c w n, Role.ofWarp w = r → B c w n = B' c w n) :
    BarRow p L X S B' r := by
  intro g k e hg hq hrb he hb
  rw [h g k e hg hq hrb he hb, hB _ _ _ hq.1]

/-- **The CTA-barrier schedule** of every warp (`Bs`: the softmax warps'). -/
@[expose] def schedB (p : Params) (L : Launch) (Bs : Nat → Nat → Nat → Kind) (c w n : Nat) :
    Kind :=
  if w < 8 then Bs c w n
  else if w < 12 then Corr.corrBar p L c w n
  else if n = 0 then .bar barStart none .sync
  else .bar 2 (some 416) .sync

/-- The correction's poll site at a poll position. -/
@[expose] def corrSiteAt (pc : Nat) : Correction.Site :=
  if pc = 8473 then .fw 0 0 else if pc = 8476 then .fw 0 1
  else if pc = 8769 then .fw 1 0 else if pc = 8772 then .fw 1 1 else .wend false

/-- **The poll schedule** of every warp (`Rs`: the softmax warps', `Rl`: the loaders'). -/
@[expose] def schedR (p : Params) (L : Launch) (Rs Rl : Nat → Nat → Nat → Nat → Loc × Nat)
    (cw : Nat × Nat) (pc n : Nat) : Loc × Nat :=
  if cw.2 < 8 then Rs cw.1 cw.2 pc n
  else if cw.2 < 12 then
    (⟨.shared, cw.1, L.sharedBase + Correction.pollOff (corrSiteAt pc)⟩,
      Corr.corrPar p cw.1 (corrSiteAt pc))
  else if cw.2 = 12 then TraceScanMma.mmaPollR p L cw.1 pc n
  else if cw.2 = 13 then
    (if pc = 2958 then (⟨.shared, cw.1, L.sharedBase + 208⟩, 0)
      else (⟨.shared, cw.1, L.sharedBase + 216⟩, 0))
  else Rl cw.1 cw.2 pc n

theorem corrSiteAt_pc {s : Correction.Site} (hs : Corr.PollSite s) :
    Correction.pollOff (corrSiteAt s.pc) = Correction.pollOff s ∧
      ∀ c, Corr.corrPar p c (corrSiteAt s.pc) = Corr.corrPar p c s := by
  cases s <;> simp only [Corr.PollSite] at hs
  · rename_i st k
    fin_cases st <;> fin_cases k <;> simp [corrSiteAt, Correction.Site.pc]
  · simp [corrSiteAt, Correction.Site.pc, Correction.pollOff, Corr.corrPar]

/-- The loaders' ledgers (the part of the schedule's ledgers not yet proved by a role file). -/
abbrev LdLedgers (p : Params) (L : Launch) (X : Execution) : Prop :=
  ∀ {S : CollSched L} {g : Nat} {b : Bool},
    Follows L S (.loader b) (TraceScanLd.ldColl p L X) (TraceScanLd.ldTotal p L) →
    g < L.threads → Role.ofWarp (Thread.warp L g) = .loader b →
    RoleLedger p L X S g (.loader b) ∧ KeepsAtR p L X S g (.loader b)

/-- **Tracking and the scheduled collective values**: every thread machine is followed and
every lane received the global schedule's values (`schedS`) at its shuffles and ballots. -/
theorem sched_core (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (hll : LdLedgers p L X) :
    Frame.Tracked (ctl p L) X ∧ (∀ g k, RecvBefore L X (schedS p L X) g k) := by
  have hI := Local.inputWords hp hX
  have hU : TraceScanMma.UsedKWords p X := fun g k pc b bs hb he =>
    Local.usedKWords hp hX g k pc b bs hb he
  have hK : Corr.InputWordsK p X := fun g k pc b bs hb he =>
    Local.usedKWords hp hX g k pc b bs hb he
  have hU' := Local.usedKWords' hp hX
  have hpr : ∀ {g i pc mask a bal}, X.get (g, i) = some ⟨pc, .vote mask a bal⟩ →
      Corr.votePredX X g (colls X g i) = a := fun he => Corr.votePredX_spec he
  have hled : ∀ g < L.threads, RoleLedger p L X (schedS p L X) g (Role.ofWarp (Thread.warp L g)) ∧
      KeepsAtR p L X (schedS p L X) g (Role.ofWarp (Thread.warp L g)) := by
    intro g hg
    generalize hr : Role.ofWarp (Thread.warp L g) = r
    cases r with
    | softmax =>
      exact ⟨TraceSoft.roleLedger hp hX hI follows_soft hg hr,
        TraceSoft.keepsAtR hp hX hI hU' follows_soft hg hr⟩
    | correction =>
      exact ⟨Corr.roleLedger hp hX hI hK follows_corr hpr hg hr,
        Corr.keepsAtR hp hX hI hK follows_corr hg hr⟩
    | mma =>
      exact ⟨TraceScanMma.roleLedger hp hX hI hU follows_mma hg hr,
        TraceScanMma.keepsAtR hp hX hI hU follows_mma hg hr⟩
    | epilogue =>
      exact ⟨TraceScan.roleLedger hp hX hI follows_epi hg hr,
        TraceScan.keepsAtR hp hX hI follows_epi hg hr⟩
    | loader b => exact hll follows_ld hg hr
    | stub e => exact (stub_of hp hr).elim
  have hs := TraceSched.sched hp hX (fun g hg => (hled g hg).2)
    (TraceSched.ledger_of hp hX sched_h0 sched_hT fun g hg => (hled g hg).1)
  exact ⟨hs.1, recv_all hX hs.2.1⟩

/-! ## The assembly -/

/-- **The thread facts and the tracking from the roles' parts**: the softmax warps' barrier and
poll rows (against closed forms `Bs`, `Rs`), the loaders' ledgers, poll rows (`Rl`) and poll
orders; everything else is proved by the roles' files. -/
theorem threadFacts_parts (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (Bs : Nat → Nat → Nat → Kind) (hBs0 : ∀ c w, Bs c w 0 = .bar barStart none .sync)
    (Rs Rl : Nat → Nat → Nat → Nat → Loc × Nat)
    (hsb : ∀ {S : CollSched L} {B : Nat → Nat → Nat → Kind},
      TraceSoft.SoftSched p L S → (∀ c w n, w < 8 → B c w n = Bs c w n) →
      BarRow p L X S B .softmax)
    (hsr : ∀ {S : CollSched L} {R : Nat × Nat → Nat → Nat → Loc × Nat},
      TraceSoft.SoftSched p L S → (∀ c w pc n, w < 8 → R (c, w) pc n = Rs c w pc n) →
      PollRow p L X S R .softmax)
    (hll : LdLedgers p L X)
    (hlr : ∀ {S : CollSched L} {R : Nat × Nat → Nat → Nat → Loc × Nat} {b : Bool},
      Follows L S (.loader b) (TraceScanLd.ldColl p L X) (TraceScanLd.ldTotal p L) →
      (∀ c w pc n, 14 ≤ w → w < 16 → R (c, w) pc n = Rl c w pc n) →
      PollRow p L X S R (.loader b))
    (hlo : ∀ {S : CollSched L} {b : Bool},
      Follows L S (.loader b) (TraceScanLd.ldColl p L X) (TraceScanLd.ldTotal p L) →
      (∀ g k, RecvBefore L X S g k) → PollOrd p L X (.loader b))
    (hld : (∀ g < L.threads, ∀ k, RecvBefore L X (schedS p L X) g k) →
      Frame.Tracked (ctl p L) X → RingFacts L X → LdFacts L X)
    (hmma : TraceMma.MmaRecv L X → Frame.Tracked (ctl p L) X → RingFacts L X →
      (∀ {g k e} (c : TcCopy.Spec), g < L.threads → At X g k e → e.kind ≠ .tc (.cp c)) →
      (∀ {g k e} (s : TcShift.Spec), g < L.threads → At X g k e → e.kind ≠ .tc (.shift s)) →
      (∀ {g k e grp dst} {r : Tmem.Request}, g < L.threads → At X g k e →
        e.kind = .tc (.resource grp dst r) → IsMma L g) →
      (∀ {g k e}, g < L.threads → At X g k e → isMmaEv e = true → IsMma L g) → MmaFacts L X)
    (hsoft : (∀ g < L.threads, ∀ k, RecvBefore L X (schedS p L X) g k) →
      Frame.Tracked (ctl p L) X → RingFacts L X → SoftFacts L X)
    (hcorr : (∀ g < L.threads, ∀ k, RecvBefore L X (schedS p L X) g k) →
      Frame.Tracked (ctl p L) X → RingFacts L X → CorrFacts L X)
    (hepi : (∀ g < L.threads, ∀ k, RecvBefore L X (schedS p L X) g k) →
      Frame.Tracked (ctl p L) X → RingFacts L X → EpiFacts L X) :
    ThreadFacts L X ∧ Frame.Tracked (ctl p L) X := by
  have hI := Local.inputWords hp hX
  have hU : TraceScanMma.UsedKWords p X := fun g k pc b bs hb he =>
    Local.usedKWords hp hX g k pc b bs hb he
  have hK : Corr.InputWordsK p X := fun g k pc b bs hb he =>
    Local.usedKWords hp hX g k pc b bs hb he
  have hs := sched_core hp hX hll
  have ht := hs.1
  have hrb' := hs.2
  have hrb : ∀ g < L.threads, ∀ k, RecvBefore L X (schedS p L X) g k := fun g _ k => hrb' g k
  -- barriers
  have hB0 : ∀ c w, schedB p L Bs c w 0 = .bar barStart none .sync := by
    intro c w
    by_cases h8 : w < 8
    · simp [schedB, h8, hBs0]
    · by_cases h12 : w < 12 <;> simp [schedB, h8, h12, Corr.corrBar]
  have hbar : ∀ g < L.threads,
      BarRow p L X (schedS p L X) (schedB p L Bs) (Role.ofWarp (Thread.warp L g)) := by
    intro g _
    generalize hr : Role.ofWarp (Thread.warp L g) = r
    cases r with
    | softmax => exact hsb follows_soft fun c w n hw => by simp [schedB, hw]
    | correction =>
      refine BarRow.congr (Corr.barRow hp hX hI hK follows_corr) fun c w n hw => ?_
      have := corr_of hw
      have h8 : ¬ w < 8 := by omega
      simp [schedB, h8, this.2]
    | mma =>
      exact TraceScanMma.barRow hp hX fun c n hn => by
        have : n ≠ 0 := by omega
        simp [schedB, this]
    | epilogue => exact TraceScan.barRow hp hX _
    | loader b => exact TraceScanLd.barRow hp hX _ b
    | stub e => exact (stub_of hp hr).elim
  -- polls
  have hpoll : ∀ g < L.threads,
      PollRow p L X (schedS p L X) (schedR p L Rs Rl) (Role.ofWarp (Thread.warp L g)) := by
    intro g _
    generalize hr : Role.ofWarp (Thread.warp L g) = r
    cases r with
    | softmax => exact hsr follows_soft fun c w pc n hw => by simp [schedR, hw]
    | correction =>
      refine Corr.pollRow hp hX hI hK follows_corr fun c w n s h8 h12 hs => ?_
      have h8' : ¬ w < 8 := by omega
      obtain ⟨h1, h2⟩ := corrSiteAt_pc (p := p) hs
      simp only [schedR, h8', h12, ite_false, ite_true, h1, h2]
    | mma =>
      exact TraceScanMma.pollRow hp hX hI hU follows_mma fun c n s hs => by
        simp [schedR, TraceScanMma.mmaPollR_spec hs]
    | epilogue => exact TraceScan.pollRow hp hX fun c n => by simp [schedR]
    | loader b =>
      exact hlr follows_ld fun c w pc n h14 h16 => by
        have h8 : ¬ w < 8 := by omega
        have h12 : ¬ w < 12 := by omega
        have h12' : w ≠ 12 := by omega
        have h13 : w ≠ 13 := by omega
        simp [schedR, h8, h12, h12', h13]
    | stub e => exact (stub_of hp hr).elim
  have hpo : ∀ g < L.threads, PollOrd p L X (Role.ofWarp (Thread.warp L g)) := by
    intro g _
    generalize hr : Role.ofWarp (Thread.warp L g) = r
    cases r with
    | softmax => exact TraceSoft.pollOrd hp hX
    | correction => exact Corr.pollOrd hp hX
    | mma => exact TraceScanMma.pollOrd hp hX hI hU follows_mma hrb'
    | epilogue => exact TraceScan.pollOrd hp hX
    | loader b => exact hlo follows_ld hrb'
    | stub e => exact (stub_of hp hr).elim
  have hrf : RoleFacts p L X :=
    ⟨fun b => TraceLoader.rows hp hX b, TraceMma.rows hp hX ht, TraceSoft.rows p hp hX ht,
      TraceCorr.rows hp hX ht, TraceEpi.rows hp hX ht⟩
  exact ⟨threadFacts_of hp hX ht hrf (barUniform hp hX ht hB0 hrb hbar)
    (pollSynced hp hX ht hrb hpoll pollBranch_sel (pollRounds hp hX ht hpo)) (hld hrb ht)
    (hmma (TraceScanMma.mmaRecv hp hX ht hI hU follows_mma hrb') ht) (hsoft hrb ht)
    (hcorr hrb ht) (hepi hrb ht), ht⟩


/-- **The thread facts and the tracking**, with the softmax warps' rows proved; the loaders'
ledgers, poll rows (against `Rl`) and poll orders remain premises, as do the role bundles (given
the scheduled values of `schedS`). -/
theorem threadFacts_ld (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (Rl : Nat → Nat → Nat → Nat → Loc × Nat) (hll : LdLedgers p L X)
    (hlr : ∀ {S : CollSched L} {R : Nat × Nat → Nat → Nat → Loc × Nat} {b : Bool},
      Follows L S (.loader b) (TraceScanLd.ldColl p L X) (TraceScanLd.ldTotal p L) →
      (∀ c w pc n, 14 ≤ w → w < 16 → R (c, w) pc n = Rl c w pc n) →
      PollRow p L X S R (.loader b))
    (hlo : ∀ {S : CollSched L} {b : Bool},
      Follows L S (.loader b) (TraceScanLd.ldColl p L X) (TraceScanLd.ldTotal p L) →
      (∀ g k, RecvBefore L X S g k) → PollOrd p L X (.loader b))
    (hld : (∀ g < L.threads, ∀ k, RecvBefore L X (schedS p L X) g k) →
      Frame.Tracked (ctl p L) X → RingFacts L X → LdFacts L X)
    (hmma : TraceMma.MmaRecv L X → Frame.Tracked (ctl p L) X → RingFacts L X →
      (∀ {g k e} (c : TcCopy.Spec), g < L.threads → At X g k e → e.kind ≠ .tc (.cp c)) →
      (∀ {g k e} (s : TcShift.Spec), g < L.threads → At X g k e → e.kind ≠ .tc (.shift s)) →
      (∀ {g k e grp dst} {r : Tmem.Request}, g < L.threads → At X g k e →
        e.kind = .tc (.resource grp dst r) → IsMma L g) →
      (∀ {g k e}, g < L.threads → At X g k e → isMmaEv e = true → IsMma L g) → MmaFacts L X)
    (hsoft : (∀ g < L.threads, ∀ k, RecvBefore L X (schedS p L X) g k) →
      Frame.Tracked (ctl p L) X → RingFacts L X → SoftFacts L X)
    (hcorr : (∀ g < L.threads, ∀ k, RecvBefore L X (schedS p L X) g k) →
      Frame.Tracked (ctl p L) X → RingFacts L X → CorrFacts L X)
    (hepi : (∀ g < L.threads, ∀ k, RecvBefore L X (schedS p L X) g k) →
      Frame.Tracked (ctl p L) X → RingFacts L X → EpiFacts L X) :
    ThreadFacts L X ∧ Frame.Tracked (ctl p L) X :=
  threadFacts_parts hp hX (TraceSoft.softBar p L) TraceSoft.softBar_zero
    (TraceSoft.softPollR p L) Rl
    (fun hS hB => TraceSoft.barRow hp hX (Local.inputWords hp hX) (Local.usedKWords' hp hX) hS hB)
    (fun hS hR => TraceSoft.pollRow hp hX (Local.inputWords hp hX) (Local.usedKWords' hp hX) hS hR)
    hll hlr hlo hld hmma hsoft hcorr hepi


/-- **The thread facts and the tracking (`hole_facts`)**: every role's lane-local schedule facts
are proved; only the role bundles remain premises, each given the tracking, the mbarrier facts and
the scheduled values of `schedS` (the MMA's also the lane-0 broadcasts, `MmaRecv`). -/
theorem threadFacts_all (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (hld : (∀ g < L.threads, ∀ k, RecvBefore L X (schedS p L X) g k) →
      Frame.Tracked (ctl p L) X → RingFacts L X → LdFacts L X)
    (hmma : TraceMma.MmaRecv L X → Frame.Tracked (ctl p L) X → RingFacts L X →
      (∀ {g k e} (c : TcCopy.Spec), g < L.threads → At X g k e → e.kind ≠ .tc (.cp c)) →
      (∀ {g k e} (s : TcShift.Spec), g < L.threads → At X g k e → e.kind ≠ .tc (.shift s)) →
      (∀ {g k e grp dst} {r : Tmem.Request}, g < L.threads → At X g k e →
        e.kind = .tc (.resource grp dst r) → IsMma L g) →
      (∀ {g k e}, g < L.threads → At X g k e → isMmaEv e = true → IsMma L g) → MmaFacts L X)
    (hsoft : (∀ g < L.threads, ∀ k, RecvBefore L X (schedS p L X) g k) →
      Frame.Tracked (ctl p L) X → RingFacts L X → SoftFacts L X)
    (hcorr : (∀ g < L.threads, ∀ k, RecvBefore L X (schedS p L X) g k) →
      Frame.Tracked (ctl p L) X → RingFacts L X → CorrFacts L X)
    (hepi : (∀ g < L.threads, ∀ k, RecvBefore L X (schedS p L X) g k) →
      Frame.Tracked (ctl p L) X → RingFacts L X → EpiFacts L X) :
    ThreadFacts L X ∧ Frame.Tracked (ctl p L) X :=
  threadFacts_ld hp hX (TraceScanLd.ldPollR p L)
    (fun hS hg hr => ⟨TraceScanLd.roleLedger hp hX hS hg hr, TraceScanLd.keepsAtR hp hX hS hg hr⟩)
    (fun hS hR => TraceScanLd.pollRow hp hX (fun _ hg hr => TraceScanLd.body_at hp hX hS hg hr)
      (fun _ hg hr => TraceScanLd.drainPick hp hX hS hg hr) hR)
    (fun hS hrb => TraceScanLd.pollOrd hp hX
      (fun _ hg hr => TraceScanLd.body_at hp hX hS hg hr) hrb)
    hld hmma hsoft hcorr hepi


/-- **The loaders' schedule ledgers.** -/
theorem ldLedgers (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X) :
    LdLedgers p L X := fun hS hg hr =>
  ⟨TraceScanLd.roleLedger hp hX hS hg hr, TraceScanLd.keepsAtR hp hX hS hg hr⟩

/-- **Tracking and the scheduled collective values**, unconditionally. -/
theorem sched_all (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X) :
    Frame.Tracked (ctl p L) X ∧ (∀ g k, RecvBefore L X (schedS p L X) g k) :=
  sched_core hp hX (ldLedgers hp hX)

/-- **The loaders' global reads are input words** (`LocalUb.GReads.RoleReads`). -/
theorem loaderReads_all (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (b0 : Bool) : LocalUb.GReads.RoleReads p L X (.loader b0) := by
  have hU : TraceScanLd.UsedK p X := fun g k pc b bs hb he =>
    Local.usedKWords hp hX g k pc b bs hb he
  intro _ _ _ _ _
  exact TraceScanLd.loaderReads hp hX (fun g _ k => (sched_all hp hX).2 g k) b0
    (by
      intro _ _ _ hg hr hk hσ hrb _ _ hs
      exact TraceScanLd.pg_facts hp hX (Local.inputWords hp hX) hU follows_ld hg hr hσ hrb hk hs)

end
end PTX.Kernels.TmlFa4Fwd.Proof.Facts
