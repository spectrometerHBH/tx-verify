-- SPDX-License-Identifier: Apache-2.0
module
public import Kernels.TmlFa4Fwd.Proof.Ref.Trace
import Kernels.TmlFa4Fwd.Proof.Ref.SoftmaxControlV5
import Mathlib.Tactic.IntervalCases
import Lemmas.Kernel.ElectSource
public section
namespace PTX.Kernels.TmlFa4Fwd.Proof.TraceSoft
open PTX PTX.V5 PTX.Kernels.TmlFa4Fwd.Proof.Thread PTX.Kernels.TmlFa4Fwd.Proof.Arith32
open PTX.Kernels.TmlFa4Fwd.Proof.Softmax

noncomputable section
set_option linter.unusedSimpArgs false

/-! ## Parity helpers -/

theorem tb_mod2 (z : BitVec 64) : (truncBits 32 z).toNat % 2 = z.toNat % 2 := by
  simp only [truncBits, BitVec.toNat_ofNat]
  have : z.toNat % 2 ^ 32 < 2 ^ 64 := by omega
  rw [Nat.mod_eq_of_lt this]; omega

theorem xmod2 {m n : Nat} : (m ^^^ n) % 2 = (m + n) % 2 := by
  have h := Nat.testBit_xor m n 0
  simp only [Nat.testBit_zero] at h
  rw [Nat.add_mod]
  rcases Nat.mod_two_eq_zero_or_one m with hm | hm <;>
    rcases Nat.mod_two_eq_zero_or_one n with hn | hn <;>
    rcases Nat.mod_two_eq_zero_or_one (m ^^^ n) with hx | hx <;> simp [hm, hn, hx] at h ⊢

/-- The parity of a 32-bit register word. -/
@[expose] def par (x : BitVec 64) : Nat := (truncBits 32 x).toNat % 2

theorem par_xor (x : BitVec 64) : par (xor32 x (i32 1)) = (par x + 1) % 2 := by
  unfold par
  rw [tb_mod2, xor32, BitVec.toNat_xor, xmod2, r32, r32]
  have : (truncBits 32 (i32 1)).toNat = 1 := by decide
  rw [this]; omega

theorem par_one : par (i32 1) = 1 := by decide

/-! ## The counters -/

/-- The counters of a softmax lane: successful polls of the S-full, credit and Bias-full
objects; arrivals on the P-full, second P-full and Bias-empty objects; statistics-barrier and
barrier-2 events; warp barriers. -/
structure Ct where
  S : Nat
  C : Nat
  Bf : Nat
  P : Nat
  P2 : Nat
  E : Nat
  N : Nat
  T2 : Nat
  W : Nat
  LD : Nat
  ST : Nat

@[expose] def b2n (b : Bool) : Nat := if b then 1 else 0

/-- A `tcgen05.ld` event. -/
@[expose] def isLd (e : Event) : Bool := match e.kind with | .tc (.ld ..) => true | _ => false

/-- The counters over a list of events. -/
@[expose] def ctL (L : Launch) (g : Nat) (es : List Event) : Ct :=
  ⟨es.countP (okPoll (bl L g 80)), es.countP (okPoll (bl L g 192)),
    es.countP (okPoll (bl L g 320)), es.countP (arrivesOn (bl L g 96)),
    es.countP (arrivesOn (bl L g 112)), es.countP (arrivesOn (bl L g 336)),
    es.countP (Execution.isBarId (nbW L g).toNat), es.countP (Execution.isBarId 2),
    es.countP Execution.isWarpBar, es.countP isLd, es.countP Tm.isTcSt⟩

/-- One event's step of the counters. -/
@[expose] def tick (L : Launch) (g : Nat) (c : Ct) (e : Event) : Ct :=
  ⟨c.S + b2n (okPoll (bl L g 80) e), c.C + b2n (okPoll (bl L g 192) e),
    c.Bf + b2n (okPoll (bl L g 320) e), c.P + b2n (arrivesOn (bl L g 96) e),
    c.P2 + b2n (arrivesOn (bl L g 112) e), c.E + b2n (arrivesOn (bl L g 336) e),
    c.N + b2n (Execution.isBarId (nbW L g).toNat e), c.T2 + b2n (Execution.isBarId 2 e),
    c.W + b2n (Execution.isWarpBar e), c.LD + b2n (isLd e), c.ST + b2n (Tm.isTcSt e)⟩

theorem ctL_snoc (L : Launch) (g : Nat) (es : List Event) (e : Event) :
    ctL L g (es ++ [e]) = tick L g (ctL L g es) e := by
  simp only [ctL, tick, List.countP_append, List.countP_singleton, b2n]

/-- The counters of thread `g` before its event `k`. -/
abbrev ctOf (L : Launch) (X : Execution) (g k : Nat) : Ct := ctL L g ((X.tr g).take k)

theorem ctOf_succ {L : Launch} {X : Execution} {g k : Nat} {e : Event}
    (he : X.get (g, k) = some e) : ctOf L X g (k + 1) = tick L g (ctOf L X g k) e := by
  rw [ctOf, take_succ he, ctL_snoc]

/-! ## The ledger -/

@[expose] def Zero (c : Ct) (t2 : Nat) : Prop :=
  c.S = 0 ∧ c.C = 0 ∧ c.Bf = 0 ∧ c.P = 0 ∧ c.P2 = 0 ∧ c.E = 0 ∧ c.N = 0 ∧ c.T2 = t2 ∧ c.W = 0 ∧
    c.LD = 0 ∧ c.ST = 0

/-- The counters in round `u` (rounds begun before it), with the round's progress `s`
(S-full poll), `n` (statistics arrival), `q` (P-full arrival), `w` (warp barrier), `q2` (second
P-full arrival) and the Bias-empty lag `l`. -/
@[expose] def Rnd (z ldr : Bool) (u : Nat) (c : Ct) (s n q w q2 l a b : Nat) : Prop :=
  c.S = u + s ∧ c.C = u + 1 ∧ c.N = u + n ∧ c.P = u + q ∧ c.W = u + w ∧
    c.P2 = (if ldr then u + q2 else 0) ∧ c.T2 = 1 ∧ (if z then c.E + l = c.Bf else c.E = 0) ∧
    c.LD = 4 * u + a ∧ c.ST = 4 * u + b

/-- The round kind's constraints: the first round is round 0 with `j` Bias polls; a later
round keeps the poll parities in its registers. -/
@[expose] def Kd (r : Rd) (u : Nat) (v : Control.V) (c : Ct) (j : Nat) : Prop :=
  match r with
  | .first => u = 0 ∧ c.Bf = j
  | .bias => 1 ≤ u ∧ par v.spar = u % 2 ∧ par v.ppar = u % 2 ∧ par v.bpar = u % 2 ∧ c.Bf = u + j
  | .plain => 1 ≤ u ∧ par v.spar = u % 2 ∧ par v.ppar = u % 2

/-- After the rounds (`fin`, `finarr`: `a = 0`; the second scan and its end: `a = 1`). -/
@[expose] def Fin' (n : Nat) (v : Control.V) (c : Ct) (a : Nat) : Prop :=
  1 ≤ n ∧ c.S = n ∧ c.C = n + 1 ∧ c.N = n + a ∧ c.P = n ∧ c.W = n ∧ c.T2 = 1 ∧
    par v.ppar = n % 2 ∧ c.LD = 4 * n ∧ c.ST = 4 * n

/-- The P-full arrivals of a round before its P store `q` (the fourth follows the arrival). -/
@[expose] def pIdx (q : Fin 4) : Nat := q.val / 3

theorem pIdx0 : pIdx 0 = 0 := rfl
theorem pIdx1 : pIdx 1 = 0 := rfl
theorem pIdx2 : pIdx 2 = 0 := rfl
theorem pIdx3 : pIdx 3 = 1 := rfl
theorem fq0 : (0 : Fin 4).val = 0 := rfl
theorem fq1 : (1 : Fin 4).val = 1 := rfl
theorem fq2 : (2 : Fin 4).val = 2 := rfl
theorem fq3 : (3 : Fin 4).val = 3 := rfl
theorem fv0 : (0 : Fin 2).val = 0 := rfl
theorem fv1 : (1 : Fin 2).val = 1 := rfl

@[expose] def jOf : Rd → Nat
  | .plain => 0
  | _ => 1

/-- **The softmax lane's count ledger** at control state `d` with counters `c`; `z`: the lane
takes the Bias-empty arrival, `ldr`: the lane wins its warp's elections. -/
@[expose] def Led (z ldr : Bool) (d : Control.D) (c : Ct) : Prop :=
  match d.site with
  | .setmax | .bar1 => Zero c 0
  | .word k | .down k | .up k _ | .total k =>
    match k with
    | .first | .loop => Zero c 1
    | .second | .loop2 => ∃ n, Fin' n d.v c 1
  | .vote l | .pre l | .tiles l => if l then ∃ n, Fin' n d.v c 1 else Zero c 1
  | .q0 | .q1 | .uk | .wq => Zero c 1
  | .ws r => ∃ u, Rnd z ldr u c 0 0 0 0 0 0 0 0 ∧ Kd r u d.v c 0
  | .sld r cc => ∃ u, Rnd z ldr u c 1 0 0 0 0 0 cc.val 0 ∧ Kd r u d.v c 0
  | .sldw cc => ∃ u, Rnd z ldr u c 1 0 0 0 0 0 (cc.val + 1) 0 ∧ Kd .plain u d.v c 0
  | .wb b => ∃ u, Rnd z ldr u c 1 0 0 0 0 0 4 0 ∧ Kd (rdOf b) u d.v c 0
  | .bld b _ | .fence b | .bsync b => ∃ u, Rnd z ldr u c 1 0 0 0 0 1 4 0 ∧
      Kd (rdOf b) u d.v c 1
  | .barr b => z = true ∧ ∃ u, Rnd z ldr u c 1 0 0 0 0 1 4 0 ∧ Kd (rdOf b) u d.v c 1
  | .stat pl => ∃ u, Rnd z ldr u c 1 0 0 0 0 0 4 0 ∧
      Kd (if pl then .plain else .bias) u d.v c (if pl then 0 else 1)
  | .narr r => ∃ u, Rnd z ldr u c 1 0 0 0 0 0 4 0 ∧ Kd r u d.v c (jOf r)
  | .pst r q => ∃ u, Rnd z ldr u c 1 1 (pIdx q) 0 0 0 4 q.val ∧ Kd r u d.v c (jOf r)
  | .pwst r j => ∃ u, Rnd z ldr u c 1 1 j.val 0 0 0 4 (3 + j.val) ∧ Kd r u d.v c (jOf r)
  | .parr r => ∃ u, Rnd z ldr u c 1 1 0 0 0 0 4 3 ∧ Kd r u d.v c (jOf r)
  | .pws r => ∃ u, Rnd z ldr u c 1 1 1 0 0 0 4 4 ∧ Kd r u d.v c (jOf r)
  | .pel r => ∃ u, Rnd z ldr u c 1 1 1 1 0 0 4 4 ∧ Kd r u d.v c (jOf r)
  | .parr2 r => ldr = true ∧ ∃ u, Rnd z ldr u c 1 1 1 1 0 0 4 4 ∧ Kd r u d.v c (jOf r)
  | .pwend r => ∃ u, Rnd z ldr u c 1 1 1 1 1 0 4 4 ∧ Kd r u d.v c (jOf r)
  | .fin _ | .finarr => ∃ n, Fin' n d.v c 0
  | .wend l => if l then ∃ n, Fin' n d.v c 1 else Zero c 1 ∧ par d.v.ppar = 1
  | .barEnd _ => c.T2 = 1
  | .exit _ => c.T2 = 2

theorem bl_eq {L : Launch} {g a b : Nat} : bl L g a = bl L g b ↔ a = b := by
  simp only [bl, Loc.mk.injEq, true_and]; omega

theorem tick_wait (L : Launch) (g : Nat) (c : Ct) (pc o par : Nat) (ok acq : Bool)
    (sc : MbarScope) : tick L g c ⟨pc, .wait (bl L g o) par ok acq sc⟩ =
      ⟨c.S + b2n (ok && o == 80), c.C + b2n (ok && o == 192), c.Bf + b2n (ok && o == 320),
        c.P, c.P2, c.E, c.N, c.T2, c.W, c.LD, c.ST⟩ := by
  simp only [tick, okPoll, sourceWaitSuccess, arrivesOn, sourceArrive, Execution.isBarId,
    Execution.isWarpBar, b2n, isLd, Tm.isTcSt]
  cases ok <;> simp [bl_eq]

theorem tick_arrive (L : Launch) (g : Nat) (c : Ct) (pc o tx n : Nat) (rel : Bool)
    (sc : MbarScope) : tick L g c ⟨pc, .arrive (bl L g o) tx n rel sc⟩ =
      ⟨c.S, c.C, c.Bf, c.P + b2n (o == 96), c.P2 + b2n (o == 112), c.E + b2n (o == 336), c.N,
        c.T2, c.W, c.LD, c.ST⟩ := by
  simp [tick, okPoll, sourceWaitSuccess, arrivesOn, sourceArrive, Execution.isBarId,
    Execution.isWarpBar, b2n, bl_eq, isLd, Tm.isTcSt]

theorem tick_bar (L : Launch) (g : Nat) (c : Ct) (pc id : Nat) (n : Option Nat) (md : BarMode) :
    tick L g c ⟨pc, .bar id n md⟩ =
      ⟨c.S, c.C, c.Bf, c.P, c.P2, c.E, c.N + b2n (id == (nbW L g).toNat),
        c.T2 + b2n (id == 2), c.W, c.LD, c.ST⟩ := by
  simp [tick, okPoll, sourceWaitSuccess, arrivesOn, sourceArrive, Execution.isBarId,
    Execution.isWarpBar, b2n, isLd, Tm.isTcSt]

theorem tick_warpBar (L : Launch) (g : Nat) (c : Ct) (pc m i : Nat) :
    tick L g c ⟨pc, .warpBar m i⟩ =
      ⟨c.S, c.C, c.Bf, c.P, c.P2, c.E, c.N, c.T2, c.W + 1, c.LD, c.ST⟩ := by
  simp [tick, okPoll, sourceWaitSuccess, arrivesOn, sourceArrive, Execution.isBarId,
    Execution.isWarpBar, b2n, isLd, Tm.isTcSt]

theorem tick_ld (L : Launch) (g : Nat) (c : Ct) (pc a : Nat) (vals : List Value) (sh : TcShape) :
    tick L g c ⟨pc, .tc (.ld a vals sh)⟩ =
      ⟨c.S, c.C, c.Bf, c.P, c.P2, c.E, c.N, c.T2, c.W, c.LD + 1, c.ST⟩ := by
  simp [tick, okPoll, sourceWaitSuccess, arrivesOn, sourceArrive, Execution.isBarId,
    Execution.isWarpBar, b2n, isLd, Tm.isTcSt]

theorem tick_st (L : Launch) (g : Nat) (c : Ct) (pc a : Nat) (vals : List Value) (sh : TcShape) :
    tick L g c ⟨pc, .tc (.st a vals sh)⟩ =
      ⟨c.S, c.C, c.Bf, c.P, c.P2, c.E, c.N, c.T2, c.W, c.LD, c.ST + 1⟩ := by
  simp [tick, okPoll, sourceWaitSuccess, arrivesOn, sourceArrive, Execution.isBarId,
    Execution.isWarpBar, b2n, isLd, Tm.isTcSt]

theorem tick_other (L : Launch) (g : Nat) (c : Ct) (e : Event)
    (hw : ∀ m par ok acq sc, e.kind ≠ .wait m par ok acq sc)
    (ha : ∀ m tx n rel sc, e.kind ≠ .arrive m tx n rel sc)
    (hb : ∀ id n md, e.kind ≠ .bar id n md) (hwb : ∀ m i, e.kind ≠ .warpBar m i)
    (hl : ∀ a v s, e.kind ≠ .tc (.ld a v s)) (hs : ∀ a v s, e.kind ≠ .tc (.st a v s)) :
    tick L g c e = c := by
  obtain ⟨pc, kd⟩ := e
  cases kd <;> first
    | (exfalso; exact hw _ _ _ _ _ rfl) | (exfalso; exact ha _ _ _ _ _ rfl)
    | (exfalso; exact hb _ _ _ rfl) | (exfalso; exact hwb _ _ rfl)
    | simp [tick, okPoll, sourceWaitSuccess, arrivesOn, sourceArrive, Execution.isBarId,
        Execution.isWarpBar, b2n, isLd, Tm.isTcSt]


variable {p : Params} {L : Launch} {g : Nat}

/-- The facts of the lane a step uses. -/
structure Hyp (p : Params) (L : Launch) (g : Nat) (z ldr : Bool) (e : Event) : Prop where
  z : z = !(scmpi .ne .b (andi (tidW L g) 31) 0)
  ldr : ∀ pc inst ld, e.kind = .elect (2 ^ 32 - 1) inst ld → e.pc = pc →
    (laneOf L g = ld ↔ ldr = true)
  nb : 3 ≤ (nbW L g).toNat ∧ (nbW L g).toNat ≤ 10
  ub : ∀ f, e.kind ≠ .ub f

theorem kd_bf {r : Rd} {u : Nat} {v : Control.V} {c c' : Ct} {j : Nat} (h : c'.Bf = c.Bf)
    (hk : Kd r u v c j) : Kd r u v c' j := by
  cases r <;> simp only [Kd, h] at hk ⊢ <;> exact hk

/-! ### The first scan -/

theorem led_first_scan {z ldr : Bool} {c : Ct} (h : Zero c 1) (d : Control.D) (late : Bool)
    (hl : late = false)
    (hs : d.site = .word .first ∨ d.site = .word .loop ∨ d.site = .down .first ∨
      d.site = .down .loop ∨ (∃ j, d.site = .up .first j) ∨ (∃ j, d.site = .up .loop j) ∨
      d.site = .total .first ∨ d.site = .total .loop ∨ d.site = .vote late ∨
      d.site = .pre late ∨ d.site = .tiles late ∨ d.site = .q0 ∨ d.site = .q1 ∨ d.site = .uk ∨
      d.site = .wq ∨ (d.site = .wend late ∧ par d.v.ppar = 1)) : Led z ldr d c := by
  subst hl
  rcases hs with h1 | h1 | h1 | h1 | ⟨j, h1⟩ | ⟨j, h1⟩ | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 |
    h1 | ⟨h1, h2⟩ <;> simp only [Led, h1, h, Bool.false_eq_true, ite_false]
  exact ⟨trivial, h2⟩


theorem led_post {z ldr : Bool} {c : Ct} {n : Nat} (h : Fin' n d.v c 1)
    (hs : d.site = .word .second ∨ d.site = .word .loop2 ∨ d.site = .down .second ∨
      d.site = .down .loop2 ∨ (∃ j, d.site = .up .second j) ∨ (∃ j, d.site = .up .loop2 j) ∨
      d.site = .total .second ∨ d.site = .total .loop2 ∨ d.site = .vote true ∨
      d.site = .pre true ∨ d.site = .tiles true ∨ d.site = .wend true) :
    Led z ldr d c := by
  rcases hs with h1 | h1 | h1 | h1 | ⟨j, h1⟩ | ⟨j, h1⟩ | h1 | h1 | h1 | h1 | h1 | h1 <;>
    simp only [Led, h1, ite_true] <;> exact ⟨n, h⟩


theorem tick_rd {c : Ct} {e : Event} (h : (∃ a bs, e.kind = .rd a bs) ∨ ∃ f, e.kind = .ub f)
    (hub : ∀ f, e.kind ≠ .ub f) : tick L g c e = c := by
  rcases h with ⟨a, bs, h⟩ | ⟨f, h⟩
  · exact tick_other L g c e (by simp [h]) (by simp [h]) (by simp [h])
      (by simp [h]) (by simp [h]) (by simp [h])
  · exact absurd h (hub f)

theorem tick_shfl {c : Ct} {e : Event} (h : ∃ md a b c' r ok, e.kind = .shfl md a b c' r ok) :
    tick L g c e = c := by
  obtain ⟨_, _, _, _, _, _, h⟩ := h
  exact tick_other L g c e (by simp [h]) (by simp [h]) (by simp [h])
      (by simp [h]) (by simp [h]) (by simp [h])

/-- Closes a round step's counter table. -/
macro "rnd_tac" : tactic => `(tactic| (simp only [Rnd, b2n, ite_true, ite_false,
  Bool.false_eq_true, Bool.and_self, Bool.and_true, Bool.and_false, Bool.true_and,
  Bool.false_and, Nat.add_zero, Nat.reduceBEq, beq_self_eq_true, pIdx0, pIdx1, pIdx2, pIdx3,
  fv0, fv1, fq0, fq1, fq2, fq3] at * <;> omega))

section Step
variable {z ldr : Bool} {c : Ct} {v : Control.V} {k : Fin 4} {acc : List Value} {e : Event}
  {d' : Control.D}

theorem step_word (sc : Epilogue.Scan) (H : Hyp p L g z ldr e)
    (hl : Led z ldr ⟨.word sc, v, k, acc⟩ c) (hev : Control.Ev p L g ⟨.word sc, v, k, acc⟩ e)
    (hn : Control.succ p L g ⟨.word sc, v, k, acc⟩ e = some (some d')) :
    Led z ldr d' (tick L g c e) := by
  rw [tick_rd hev H.ub]
  obtain ⟨pc, kd⟩ := e
  simp only [Control.succ] at hn
  split at hn
  · rename_i a bs hk
    split at hn
    · rename_i x hx
      simp only [Control.word32] at hn
      split at hn
      · cases hn; cases sc <;> exact hl
      · cases hn
    · cases hn
  · cases hn


theorem step_down (sc : Epilogue.Scan) (H : Hyp p L g z ldr e)
    (hl : Led z ldr ⟨.down sc, v, k, acc⟩ c) (hev : Control.Ev p L g ⟨.down sc, v, k, acc⟩ e)
    (hn : Control.succ p L g ⟨.down sc, v, k, acc⟩ e = some (some d')) :
    Led z ldr d' (tick L g c e) := by
  obtain ⟨r, ok, hk⟩ := hev
  rw [tick_shfl ⟨_, _, _, _, _, _, hk⟩]
  obtain ⟨pc, kd⟩ := e
  simp only at hk; subst hk
  simp only [Control.succ, Control.word32] at hn
  split at hn
  · cases hn; cases sc <;> exact hl
  · cases hn

theorem step_up (sc : Epilogue.Scan) (j : Fin 5) (H : Hyp p L g z ldr e)
    (hl : Led z ldr ⟨.up sc j, v, k, acc⟩ c) (hev : Control.Ev p L g ⟨.up sc j, v, k, acc⟩ e)
    (hn : Control.succ p L g ⟨.up sc j, v, k, acc⟩ e = some (some d')) :
    Led z ldr d' (tick L g c e) := by
  obtain ⟨r, ok, hk⟩ := hev
  rw [tick_shfl ⟨_, _, _, _, _, _, hk⟩]
  obtain ⟨pc, kd⟩ := e
  simp only at hk; subst hk
  simp only [Control.succ, Control.word32] at hn
  split at hn
  · cases hn; fin_cases j <;> cases sc <;> exact hl
  · cases hn

theorem step_total (sc : Epilogue.Scan) (H : Hyp p L g z ldr e)
    (hl : Led z ldr ⟨.total sc, v, k, acc⟩ c) (hev : Control.Ev p L g ⟨.total sc, v, k, acc⟩ e)
    (hn : Control.succ p L g ⟨.total sc, v, k, acc⟩ e = some (some d')) :
    Led z ldr d' (tick L g c e) := by
  obtain ⟨r, ok, hk⟩ := hev
  rw [tick_shfl ⟨_, _, _, _, _, _, hk⟩]
  obtain ⟨pc, kd⟩ := e
  simp only at hk; subst hk
  simp only [Control.succ, Control.word32] at hn
  split at hn
  · cases hn
    cases sc <;>
      simp only [Control.afterTotal, Control.loopHead, Control.scanExit, Control.D.ite,
        Control.scAt] <;>
      split_ifs <;> simp_all [Led, par_one, loopOf, Fin']
  · cases hn


theorem tick_vote {c : Ct} {e : Event} (h : ∃ m pr b, e.kind = .vote m pr b) :
    tick L g c e = c := by
  obtain ⟨_, _, _, h⟩ := h
  exact tick_other L g c e (by simp [h]) (by simp [h]) (by simp [h])
      (by simp [h]) (by simp [h]) (by simp [h])

theorem step_vote (l : Bool) (H : Hyp p L g z ldr e)
    (hl : Led z ldr ⟨.vote l, v, k, acc⟩ c) (hev : Control.Ev p L g ⟨.vote l, v, k, acc⟩ e)
    (hn : Control.succ p L g ⟨.vote l, v, k, acc⟩ e = some (some d')) :
    Led z ldr d' (tick L g c e) := by
  obtain ⟨b, hk⟩ := hev
  rw [tick_vote ⟨_, _, _, hk⟩]
  obtain ⟨pc, kd⟩ := e
  simp only at hk; subst hk
  simp only [Control.succ, Option.some.injEq] at hn
  subst hn
  simp only [Control.D.ite, Control.scAt]
  split_ifs <;> exact hl

theorem step_pre (l : Bool) (H : Hyp p L g z ldr e)
    (hl : Led z ldr ⟨.pre l, v, k, acc⟩ c) (hev : Control.Ev p L g ⟨.pre l, v, k, acc⟩ e)
    (hn : Control.succ p L g ⟨.pre l, v, k, acc⟩ e = some (some d')) :
    Led z ldr d' (tick L g c e) := by
  obtain ⟨r, ok, hk⟩ := hev
  rw [tick_shfl ⟨_, _, _, _, _, _, hk⟩]
  obtain ⟨pc, kd⟩ := e
  simp only at hk; subst hk
  simp only [Control.succ, Control.word32] at hn
  split at hn
  · cases hn; cases l <;> exact hl
  · cases hn

theorem step_tiles (l : Bool) (H : Hyp p L g z ldr e)
    (hl : Led z ldr ⟨.tiles l, v, k, acc⟩ c) (hev : Control.Ev p L g ⟨.tiles l, v, k, acc⟩ e)
    (hn : Control.succ p L g ⟨.tiles l, v, k, acc⟩ e = some (some d')) :
    Led z ldr d' (tick L g c e) := by
  obtain ⟨r, ok, hk⟩ := hev
  rw [tick_shfl ⟨_, _, _, _, _, _, hk⟩]
  obtain ⟨pc, kd⟩ := e
  simp only at hk; subst hk
  simp only [Control.succ] at hn
  split at hn
  · split at hn
    · cases hn; cases l
      · simp at *
      · exact hl
    · cases l
      · simp only [Control.afterTiles] at hn
        split_ifs at hn
        · simp only [Option.map_some, Option.some.injEq] at hn
          subst hn
          simp only [Control.D.ite]
          split_ifs <;> simp_all [Led, par_one]
        · simp at hn
        · simp at hn
      · simp_all
  · cases hn

theorem step_q (s : Site) (hs : s = .q0 ∨ s = .q1 ∨ s = .uk) (H : Hyp p L g z ldr e)
    (hl : Led z ldr ⟨s, v, k, acc⟩ c) (hev : Control.Ev p L g ⟨s, v, k, acc⟩ e)
    (hn : Control.succ p L g ⟨s, v, k, acc⟩ e = some (some d')) :
    Led z ldr d' (tick L g c e) := by
  rcases hs with rfl | rfl | rfl <;>
  · rw [tick_rd hev H.ub]
    obtain ⟨pc, kd⟩ := e
    simp only [Control.succ] at hn
    split at hn
    · split at hn
      · simp only [Control.word32] at hn
        split at hn
        · cases hn; exact hl
        · cases hn
      · cases hn
    · cases hn

theorem step_setmax (_H : Hyp p L g z ldr e)
    (hl : Led z ldr ⟨.setmax, v, k, acc⟩ c) (hev : Control.Ev p L g ⟨.setmax, v, k, acc⟩ e)
    (hn : Control.succ p L g ⟨.setmax, v, k, acc⟩ e = some (some d')) :
    Led z ldr d' (tick L g c e) := by
  obtain ⟨inc, n, inst, hk⟩ := hev
  rw [tick_other L g c e (by simp [hk]) (by simp [hk]) (by simp [hk])
      (by simp [hk]) (by simp [hk]) (by simp [hk])]
  simp only [Control.succ, Option.some.injEq] at hn
  subst hn; exact hl

theorem step_bar1 (H : Hyp p L g z ldr e)
    (hl : Led z ldr ⟨.bar1, v, k, acc⟩ c) (hev : Control.Ev p L g ⟨.bar1, v, k, acc⟩ e)
    (hn : Control.succ p L g ⟨.bar1, v, k, acc⟩ e = some (some d')) :
    Led z ldr d' (tick L g c e) := by
  obtain ⟨pc, kd⟩ := e
  simp only [Control.Ev] at hev; subst hev
  rw [tick_bar]
  simp only [Control.succ, Option.some.injEq] at hn
  subst hn
  have h2 : (2 == (nbW L g).toNat) = false := by
    have := H.nb; simp only [beq_eq_false_iff_ne]; omega
  obtain ⟨h1, h2', h3, h4, h5, h6, h7, h8, h9⟩ := hl
  simp only [Control.passStart, Control.D.ite, Control.scAt]
  split_ifs <;> simp_all [Led, Zero, b2n]


theorem step_wq (H : Hyp p L g z ldr e)
    (hl : Led z ldr ⟨.wq, v, k, acc⟩ c) (hev : Control.Ev p L g ⟨.wq, v, k, acc⟩ e)
    (hn : Control.succ p L g ⟨.wq, v, k, acc⟩ e = some (some d')) :
    Led z ldr d' (tick L g c e) := by
  obtain ⟨pc, kd⟩ := e
  simp only [Control.Ev, pollOff] at hev
  obtain ⟨ok, rfl⟩ := hev
  rw [tick_wait]
  simp only [Control.succ, Option.some.injEq] at hn
  subst hn
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hl
  cases ok
  · simp_all [Led, Zero, b2n]
  · simp only [Led, ite_true, Rnd, Kd, b2n]
    refine ⟨0, ?_, rfl, ?_⟩ <;> cases z <;> cases ldr <;> simp_all

theorem step_ws (r : Rd) (H : Hyp p L g z ldr e)
    (hl : Led z ldr ⟨.ws r, v, k, acc⟩ c) (hev : Control.Ev p L g ⟨.ws r, v, k, acc⟩ e)
    (hn : Control.succ p L g ⟨.ws r, v, k, acc⟩ e = some (some d')) :
    Led z ldr d' (tick L g c e) := by
  obtain ⟨pc, kd⟩ := e
  simp only [Control.Ev, pollOff] at hev
  obtain ⟨ok, rfl⟩ := hev
  rw [tick_wait]
  simp only [Control.succ, Option.some.injEq] at hn
  subst hn
  obtain ⟨u, hr, hk⟩ := hl
  cases ok
  · exact ⟨u, by simpa [b2n] using hr, kd_bf (by simp [b2n]) hk⟩
  · refine ⟨u, ?_, kd_bf (by simp [b2n]) hk⟩
    cases z <;> cases ldr <;> rnd_tac


/-- An event that changes no counter. -/
theorem tick_nc {c : Ct} {e : Event} {kd : Kind} (h : e.kind = kd)
    (hw : ∀ m par ok acq sc, kd ≠ .wait m par ok acq sc)
    (ha : ∀ m tx n rel sc, kd ≠ .arrive m tx n rel sc)
    (hb : ∀ id n md, kd ≠ .bar id n md) (hwb : ∀ m i, kd ≠ .warpBar m i)
    (hl : ∀ a v s, kd ≠ .tc (.ld a v s)) (hs : ∀ a v s, kd ≠ .tc (.st a v s)) :
    tick L g c e = c :=
  tick_other L g c e (h ▸ hw) (h ▸ ha) (h ▸ hb) (h ▸ hwb) (h ▸ hl) (h ▸ hs)

theorem tick_tc {c : Ct} {e : Event} {t : TcKind} (h : e.kind = .tc t)
    (hl : ∀ a v s, t ≠ .ld a v s) (hs : ∀ a v s, t ≠ .st a v s) : tick L g c e = c :=
  tick_nc h (by simp) (by simp) (by simp) (by simp) (by simpa using hl) (by simpa using hs)

theorem tick_wr {c : Ct} {e : Event} (h : (∃ a bs, e.kind = .wr a bs) ∨ ∃ f, e.kind = .ub f)
    (hub : ∀ f, e.kind ≠ .ub f) : tick L g c e = c := by
  rcases h with ⟨a, bs, h⟩ | ⟨f, h⟩
  · exact tick_nc h (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
  · exact absurd h (hub f)

theorem fin4_succ {cc : Fin 4} (h : ¬ cc.val = 3) : (cc + 1).val = cc.val + 1 := by
  rw [Fin.val_add]; simp only [Fin.isValue, Fin.val_one]; omega

theorem step_sld (r : Rd) (cc : Fin 4) (H : Hyp p L g z ldr e)
    (hl : Led z ldr ⟨.sld r cc, v, k, acc⟩ c) (hev : Control.Ev p L g ⟨.sld r cc, v, k, acc⟩ e)
    (hn : Control.succ p L g ⟨.sld r cc, v, k, acc⟩ e = some (some d')) :
    Led z ldr d' (tick L g c e) := by
  rcases hev with ⟨a, vals, sh, hk⟩ | ⟨f, hk⟩
  swap; · exact absurd hk (H.ub f)
  obtain ⟨pc, kd⟩ := e
  simp only at hk; subst hk
  rw [tick_ld]
  simp only [Control.succ] at hn
  obtain ⟨u, hr, hk⟩ := hl
  have hc4 := cc.isLt
  cases r <;> simp only [Option.some.injEq] at hn <;> subst hn
  · split_ifs with h3
    · refine ⟨u, ?_, hk⟩; cases z <;> cases ldr <;> rnd_tac
    · refine ⟨u, ?_, hk⟩; rw [fin4_succ h3]; cases z <;> cases ldr <;> rnd_tac
  · split_ifs with h3
    · refine ⟨u, ?_, hk⟩; cases z <;> cases ldr <;> rnd_tac
    · refine ⟨u, ?_, hk⟩; rw [fin4_succ h3]; cases z <;> cases ldr <;> rnd_tac
  · refine ⟨u, ?_, hk⟩; cases z <;> cases ldr <;> rnd_tac

theorem step_sldw (cc : Fin 4) (H : Hyp p L g z ldr e) (hi : Control.Inv ⟨.sldw cc, v, k, acc⟩)
    (hl : Led z ldr ⟨.sldw cc, v, k, acc⟩ c) (hev : Control.Ev p L g ⟨.sldw cc, v, k, acc⟩ e)
    (hn : Control.succ p L g ⟨.sldw cc, v, k, acc⟩ e = some (some d')) :
    Led z ldr d' (tick L g c e) := by
  have hk1 : k = 1 := by
    simp only [Control.Inv, Control.midOk, Site.first] at hi
    rcases hi with ⟨-, -, h⟩ | ⟨h, -⟩
    · cases h
    · exact h
  subst hk1
  simp only [Control.Ev] at hev
  rcases hev with hk | ⟨f, hk⟩
  swap; · exact absurd hk (H.ub f)
  rw [tick_tc hk (by simp) (by simp)]
  simp only [Control.succ, ite_true, Option.some.injEq] at hn
  subst hn
  obtain ⟨u, hr, hk⟩ := hl
  have hc4 := cc.isLt
  split_ifs with h3
  · refine ⟨u, ?_, hk⟩; cases z <;> cases ldr <;> rnd_tac
  · refine ⟨u, ?_, hk⟩; rw [fin4_succ h3]; cases z <;> cases ldr <;> rnd_tac

theorem step_wb (b : Bool) (H : Hyp p L g z ldr e)
    (hl : Led z ldr ⟨.wb b, v, k, acc⟩ c) (hev : Control.Ev p L g ⟨.wb b, v, k, acc⟩ e)
    (hn : Control.succ p L g ⟨.wb b, v, k, acc⟩ e = some (some d')) :
    Led z ldr d' (tick L g c e) := by
  obtain ⟨pc, kd⟩ := e
  simp only [Control.Ev, pollOff] at hev
  obtain ⟨ok, rfl⟩ := hev
  rw [tick_wait]
  simp only [Control.succ, Option.some.injEq] at hn
  subst hn
  obtain ⟨u, hr, hk⟩ := hl
  cases ok
  · exact ⟨u, by simpa [b2n] using hr, kd_bf (by simp [b2n]) hk⟩
  · refine ⟨u, ?_, ?_⟩
    · cases z <;> cases ldr <;> rnd_tac
    · cases b <;> simp only [rdOf, Kd, b2n, ite_true, ite_false, Bool.false_eq_true,
        Bool.and_true, Nat.reduceBEq, beq_self_eq_true] at hk ⊢ <;> omega

theorem step_bld (b : Bool) (cc : Fin 16) (H : Hyp p L g z ldr e)
    (hl : Led z ldr ⟨.bld b cc, v, k, acc⟩ c) (hev : Control.Ev p L g ⟨.bld b cc, v, k, acc⟩ e)
    (hn : Control.succ p L g ⟨.bld b cc, v, k, acc⟩ e = some (some d')) :
    Led z ldr d' (tick L g c e) := by
  rw [tick_rd hev H.ub]
  obtain ⟨pc, kd⟩ := e
  simp only [Control.succ] at hn
  split at hn
  · split at hn
    · split_ifs at hn <;> simp only [Option.some.injEq] at hn <;> subst hn <;> exact hl
    · cases hn
  · cases hn

theorem step_fence (b : Bool) (_H : Hyp p L g z ldr e)
    (hl : Led z ldr ⟨.fence b, v, k, acc⟩ c) (hev : Control.Ev p L g ⟨.fence b, v, k, acc⟩ e)
    (hn : Control.succ p L g ⟨.fence b, v, k, acc⟩ e = some (some d')) :
    Led z ldr d' (tick L g c e) := by
  obtain ⟨kk, sc, hk⟩ := hev
  rw [tick_nc hk (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)]
  simp only [Control.succ, Option.some.injEq] at hn
  subst hn; exact hl


theorem step_bsync (b : Bool) (H : Hyp p L g z ldr e)
    (hl : Led z ldr ⟨.bsync b, v, k, acc⟩ c) (hev : Control.Ev p L g ⟨.bsync b, v, k, acc⟩ e)
    (hn : Control.succ p L g ⟨.bsync b, v, k, acc⟩ e = some (some d')) :
    Led z ldr d' (tick L g c e) := by
  obtain ⟨pc, kd⟩ := e
  simp only [Control.Ev] at hev; subst hev
  have hnb := H.nb
  have hz := H.z
  rw [tick_bar]
  have h1 : ((if stg L g = true then 12 else 11) == (nbW L g).toNat) = false := by
    split_ifs <;> simp only [beq_eq_false_iff_ne] <;> omega
  have h2 : ((if stg L g = true then 12 else 11) == 2) = false := by split_ifs <;> rfl
  rw [h1, h2]
  simp only [Control.succ, Option.some.injEq] at hn
  subst hn
  obtain ⟨u, hr, hk⟩ := hl
  simp only [b2n, Bool.false_eq_true, ite_false, Nat.add_zero]
  simp only [Control.D.ite]
  cases hc : scmpi .ne .b (andi (tidW L g) 31) 0
  · have hz' : z = true := by rw [hz, hc]; rfl
    simp only [hc, Bool.false_eq_true, ite_false, Led]
    exact ⟨hz', u, hr, hk⟩
  · rw [hc] at hz; subst hz
    cases b <;>
      simp only [hc, ite_true, Led, Kd, rdOf, jOf, ite_false, Bool.false_eq_true] at hk ⊢ <;>
      exact ⟨u, by simpa [Rnd] using hr, hk⟩

theorem step_barr (b : Bool) (H : Hyp p L g z ldr e)
    (hl : Led z ldr ⟨.barr b, v, k, acc⟩ c) (hev : Control.Ev p L g ⟨.barr b, v, k, acc⟩ e)
    (hn : Control.succ p L g ⟨.barr b, v, k, acc⟩ e = some (some d')) :
    Led z ldr d' (tick L g c e) := by
  obtain ⟨pc, kd⟩ := e
  simp only [Control.Ev, arrOff] at hev; subst hev
  rw [tick_arrive]
  simp only [Control.succ, Option.some.injEq] at hn
  subst hn
  obtain ⟨hz, u, hr, hk⟩ := hl
  subst hz
  cases b
  · refine ⟨u, ?_, kd_bf rfl hk⟩
    cases ldr <;> rnd_tac
  · refine ⟨u, ?_, kd_bf rfl hk⟩
    cases ldr <;> rnd_tac

theorem step_stat (pl : Bool) (H : Hyp p L g z ldr e)
    (hl : Led z ldr ⟨.stat pl, v, k, acc⟩ c) (hev : Control.Ev p L g ⟨.stat pl, v, k, acc⟩ e)
    (hn : Control.succ p L g ⟨.stat pl, v, k, acc⟩ e = some (some d')) :
    Led z ldr d' (tick L g c e) := by
  rw [tick_wr hev H.ub]
  simp only [Control.succ, Option.some.injEq] at hn
  subst hn
  obtain ⟨u, hr, hk⟩ := hl
  cases pl <;> exact ⟨u, hr, hk⟩

theorem step_narr (r : Rd) (H : Hyp p L g z ldr e)
    (hl : Led z ldr ⟨.narr r, v, k, acc⟩ c) (hev : Control.Ev p L g ⟨.narr r, v, k, acc⟩ e)
    (hn : Control.succ p L g ⟨.narr r, v, k, acc⟩ e = some (some d')) :
    Led z ldr d' (tick L g c e) := by
  obtain ⟨pc, kd⟩ := e
  simp only [Control.Ev] at hev; subst hev
  have hnb := H.nb
  rw [tick_bar]
  have h2 : ((nbW L g).toNat == 2) = false := by simp only [beq_eq_false_iff_ne]; omega
  rw [h2]
  simp only [Control.succ, Option.some.injEq] at hn
  subst hn
  obtain ⟨u, hr, hk⟩ := hl
  refine ⟨u, ?_, kd_bf rfl hk⟩
  cases z <;> cases ldr <;> rnd_tac


theorem step_pst (r : Rd) (q : Fin 4) (H : Hyp p L g z ldr e)
    (hl : Led z ldr ⟨.pst r q, v, k, acc⟩ c) (hev : Control.Ev p L g ⟨.pst r q, v, k, acc⟩ e)
    (hn : Control.succ p L g ⟨.pst r q, v, k, acc⟩ e = some (some d')) :
    Led z ldr d' (tick L g c e) := by
  simp only [Control.Ev] at hev
  obtain ⟨u, hr, hk⟩ := hl
  have hq : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 := by omega
  split at hev
  · rename_i hdl
    rw [tick_tc hev (by simp) (by simp)]
    cases r <;> rcases hq with rfl | rfl | rfl | rfl <;>
      simp [Site.delayed] at hdl
    all_goals
      have hk0 : k = 0 := Fin.ext (by simpa using hdl)
      subst hk0
      simp only [Control.succ, ite_true, Option.some.injEq] at hn
      subst hn
      exact ⟨u, hr, hk⟩
  · rename_i hdl
    rcases hev with ⟨a, vals, sh, hst⟩ | ⟨f, hst⟩
    swap; · exact absurd hst (H.ub f)
    obtain ⟨pc, kd⟩ := e
    simp only at hst; subst hst
    rw [tick_st]
    cases r <;> rcases hq with rfl | rfl | rfl | rfl <;>
      simp only [Control.succ, pstNext, Fin.isValue] at hn <;>
      (try split_ifs at hn with hk0) <;>
      (try (subst hk0; simp [Site.delayed] at hdl)) <;>
      (try simp only [Option.some.injEq] at hn) <;> subst hn <;>
      refine ⟨u, ?_, hk⟩ <;> cases z <;> cases ldr <;> rnd_tac

theorem step_pwst (r : Rd) (q : Fin 2) (H : Hyp p L g z ldr e)
    (hl : Led z ldr ⟨.pwst r q, v, k, acc⟩ c) (hev : Control.Ev p L g ⟨.pwst r q, v, k, acc⟩ e)
    (hn : Control.succ p L g ⟨.pwst r q, v, k, acc⟩ e = some (some d')) :
    Led z ldr d' (tick L g c e) := by
  rcases hev with hk | ⟨f, hk⟩
  swap; · exact absurd hk (H.ub f)
  rw [tick_tc hk (by simp) (by simp)]
  obtain ⟨u, hr, hk⟩ := hl
  simp only [Control.succ, Option.some.injEq] at hn
  subst hn
  fin_cases q <;> exact ⟨u, by simpa [pIdx0, pIdx1, pIdx2, pIdx3] using hr, hk⟩

theorem step_parr (r : Rd) (H : Hyp p L g z ldr e)
    (hl : Led z ldr ⟨.parr r, v, k, acc⟩ c) (hev : Control.Ev p L g ⟨.parr r, v, k, acc⟩ e)
    (hn : Control.succ p L g ⟨.parr r, v, k, acc⟩ e = some (some d')) :
    Led z ldr d' (tick L g c e) := by
  obtain ⟨pc, kd⟩ := e
  simp only [Control.Ev, arrOff] at hev; subst hev
  rw [tick_arrive]
  simp only [Control.succ, Option.some.injEq] at hn
  subst hn
  obtain ⟨u, hr, hk⟩ := hl
  refine ⟨u, ?_, kd_bf rfl hk⟩
  cases z <;> cases ldr <;> rnd_tac

theorem step_pws (r : Rd) (H : Hyp p L g z ldr e)
    (hl : Led z ldr ⟨.pws r, v, k, acc⟩ c) (hev : Control.Ev p L g ⟨.pws r, v, k, acc⟩ e)
    (hn : Control.succ p L g ⟨.pws r, v, k, acc⟩ e = some (some d')) :
    Led z ldr d' (tick L g c e) := by
  rcases hev with ⟨inst, hk⟩ | ⟨f, hk⟩
  swap; · exact absurd hk (H.ub f)
  obtain ⟨pc, kd⟩ := e
  simp only at hk; subst hk
  rw [tick_warpBar]
  simp only [Control.succ, Option.some.injEq] at hn
  subst hn
  obtain ⟨u, hr, hk⟩ := hl
  refine ⟨u, ?_, kd_bf rfl hk⟩
  cases z <;> cases ldr <;> rnd_tac

theorem step_pel (r : Rd) (H : Hyp p L g z ldr e)
    (hl : Led z ldr ⟨.pel r, v, k, acc⟩ c) (hev : Control.Ev p L g ⟨.pel r, v, k, acc⟩ e)
    (hn : Control.succ p L g ⟨.pel r, v, k, acc⟩ e = some (some d')) :
    Led z ldr d' (tick L g c e) := by
  rcases hev with ⟨inst, ld, hpc, hk⟩ | ⟨f, hk⟩
  swap; · exact absurd hk (H.ub f)
  have hL := H.ldr _ inst ld hk rfl
  rw [tick_nc hk (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)]
  obtain ⟨pc, kd⟩ := e
  simp only at hk; subst hk
  simp only [Control.succ, Option.some.injEq] at hn
  subst hn
  obtain ⟨u, hr, hk⟩ := hl
  split_ifs with h
  · have hl' := hL.1 h
    subst hl'
    exact ⟨rfl, u, hr, hk⟩
  · have hl' : ldr = false := by
      cases hh : ldr
      · rfl
      · exact absurd (hL.2 hh) h
    subst hl'
    refine ⟨u, ?_, hk⟩
    cases z <;> rnd_tac

theorem step_parr2 (r : Rd) (H : Hyp p L g z ldr e)
    (hl : Led z ldr ⟨.parr2 r, v, k, acc⟩ c) (hev : Control.Ev p L g ⟨.parr2 r, v, k, acc⟩ e)
    (hn : Control.succ p L g ⟨.parr2 r, v, k, acc⟩ e = some (some d')) :
    Led z ldr d' (tick L g c e) := by
  obtain ⟨pc, kd⟩ := e
  simp only [Control.Ev, arrOff] at hev; subst hev
  rw [tick_arrive]
  simp only [Control.succ, Option.some.injEq] at hn
  subst hn
  obtain ⟨hld, u, hr, hk⟩ := hl
  subst hld
  refine ⟨u, ?_, kd_bf rfl hk⟩
  cases z <;> rnd_tac


theorem step_pwend (r : Rd) (H : Hyp p L g z ldr e)
    (hl : Led z ldr ⟨.pwend r, v, k, acc⟩ c) (hev : Control.Ev p L g ⟨.pwend r, v, k, acc⟩ e)
    (hn : Control.succ p L g ⟨.pwend r, v, k, acc⟩ e = some (some d')) :
    Led z ldr d' (tick L g c e) := by
  obtain ⟨pc, kd⟩ := e
  simp only [Control.Ev, pollOff] at hev
  obtain ⟨ok, rfl⟩ := hev
  clear H
  rw [tick_wait]
  simp only [Control.succ, Option.some.injEq] at hn
  subst hn
  obtain ⟨u, hr, hk⟩ := hl
  cases ok
  · exact ⟨u, by simpa [b2n] using hr, kd_bf (by simp [b2n]) hk⟩
  simp only [ite_true, b2n, Bool.true_and, Nat.reduceBEq, beq_self_eq_true, ite_false,
    Bool.false_eq_true, Nat.add_zero]
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := hr
  have fin1 : ∀ n (v' : Control.V), n = u + 1 → par v'.ppar = n % 2 →
      Fin' n v' ⟨c.S, c.C + 1, c.Bf, c.P, c.P2, c.E, c.N, c.T2, c.W, c.LD, c.ST⟩ 0 := by
    intro n v' hn hp
    subst hn
    exact ⟨by omega, by simp only; omega, by simp only; omega, by simp only; omega,
      by simp only; omega, by simp only; omega, by simp only; omega, hp, by simp only; omega,
      by simp only; omega⟩
  have rnd1 : Rnd z ldr (u + 1) ⟨c.S, c.C + 1, c.Bf, c.P, c.P2, c.E, c.N, c.T2, c.W, c.LD, c.ST⟩
      0 0 0 0 0 0 0 0 := by
    refine ⟨by simp only; omega, by simp only; omega, by simp only; omega, by simp only; omega,
      by simp only; omega, ?_, h7, ?_, by simp only; omega, by simp only; omega⟩
    · simp only; rw [h6]
    · simpa using h8
  cases r
  · simp only [Kd, jOf] at hk
    have hu0 := hk.1
    have hb := hk.2
    subst hu0
    simp only [Control.afterRound, Control.afterFirst, Control.plainEntry, Control.D.ite]
    split
    · split
      · exact ⟨1, fin1 1 _ rfl par_one⟩
      · exact ⟨1, rnd1, by simp only [Kd]; exact ⟨le_rfl, par_one, par_one⟩⟩
    · refine ⟨1, rnd1, ?_⟩
      exact ⟨le_rfl, par_one, par_one, par_one, by simp only at hb ⊢; omega⟩
  · simp only [Kd, jOf] at hk
    obtain ⟨hu, hs, hp', hbp, hb⟩ := hk
    simp only [Control.afterRound, Control.afterBias, Control.plainEntry, Control.D.ite]
    split
    · refine ⟨u + 1, rnd1, ?_⟩
      simp only [Kd, par_xor]; refine ⟨by omega, by omega, by omega, by omega, ?_⟩
      omega
    · split
      · exact ⟨u + 1, fin1 _ _ rfl (by simp only [par_xor]; omega)⟩
      · refine ⟨u + 1, rnd1, ?_⟩
        simp only [Kd, par_xor]; omega
  · simp only [Kd, jOf] at hk
    obtain ⟨hu, hs, hp'⟩ := hk
    simp only [Control.afterRound, Control.afterPlain, Control.D.ite]
    split
    · refine ⟨u + 1, rnd1, ?_⟩
      simp only [Kd, par_xor]; omega
    · exact ⟨u + 1, fin1 _ _ rfl (by simp only [par_xor]; omega)⟩

theorem step_fin (j : Fin 2) (H : Hyp p L g z ldr e)
    (hl : Led z ldr ⟨.fin j, v, k, acc⟩ c) (hev : Control.Ev p L g ⟨.fin j, v, k, acc⟩ e)
    (hn : Control.succ p L g ⟨.fin j, v, k, acc⟩ e = some (some d')) :
    Led z ldr d' (tick L g c e) := by
  rw [tick_wr hev H.ub]
  have hj : j = 0 ∨ j = 1 := by omega
  rcases hj with rfl | rfl <;> simp only [Control.succ, Option.some.injEq] at hn <;>
    subst hn <;> exact hl

theorem step_finarr (H : Hyp p L g z ldr e)
    (hl : Led z ldr ⟨.finarr, v, k, acc⟩ c) (hev : Control.Ev p L g ⟨.finarr, v, k, acc⟩ e)
    (hn : Control.succ p L g ⟨.finarr, v, k, acc⟩ e = some (some d')) :
    Led z ldr d' (tick L g c e) := by
  obtain ⟨pc, kd⟩ := e
  simp only [Control.Ev] at hev; subst hev
  have hnb := H.nb
  rw [tick_bar]
  have h2 : ((nbW L g).toNat == 2) = false := by simp only [beq_eq_false_iff_ne]; omega
  rw [h2]
  simp only [Control.succ, Option.some.injEq] at hn
  subst hn
  obtain ⟨n, h1, h2, h3, h4, h5, h6, h7, h8⟩ := hl
  have hf : Fin' n v ⟨c.S, c.C, c.Bf, c.P, c.P2, c.E, c.N + b2n true, c.T2 + b2n false, c.W,
      c.LD, c.ST⟩ 1 :=
    ⟨h1, h2, h3, by simp only [b2n, ite_true]; omega, h5, h6,
      by simp only [b2n, Bool.false_eq_true, ite_false]; omega, h8⟩
  simp only [beq_self_eq_true]
  simp only [Control.passStart, Control.D.ite, Control.scAt]
  split_ifs <;> exact ⟨n, hf⟩

theorem step_wend (l : Bool) (H : Hyp p L g z ldr e)
    (hl : Led z ldr ⟨.wend l, v, k, acc⟩ c) (hev : Control.Ev p L g ⟨.wend l, v, k, acc⟩ e)
    (hn : Control.succ p L g ⟨.wend l, v, k, acc⟩ e = some (some d')) :
    Led z ldr d' (tick L g c e) := by
  obtain ⟨pc, kd⟩ := e
  simp only [Control.Ev, pollOff] at hev
  obtain ⟨ok, rfl⟩ := hev
  rw [tick_wait]
  simp only [Control.succ, Option.some.injEq] at hn
  subst hn
  cases ok
  · simpa [b2n] using hl
  · have ht : c.T2 = 1 := by
      cases l
      · exact hl.1.2.2.2.2.2.2.2.1
      · obtain ⟨n, h⟩ := hl; exact h.2.2.2.2.2.2.1
    simpa [Led, b2n] using ht

theorem step_barEnd (l : Bool) (H : Hyp p L g z ldr e)
    (hl : Led z ldr ⟨.barEnd l, v, k, acc⟩ c) (hev : Control.Ev p L g ⟨.barEnd l, v, k, acc⟩ e)
    (hn : Control.succ p L g ⟨.barEnd l, v, k, acc⟩ e = some (some d')) :
    Led z ldr d' (tick L g c e) := by
  rcases hev with hk | ⟨f, hk⟩
  swap; · exact absurd hk (H.ub f)
  obtain ⟨pc, kd⟩ := e
  simp only at hk; subst hk
  have hnb := H.nb
  rw [tick_bar]
  have h2 : (2 == (nbW L g).toNat) = false := by simp only [beq_eq_false_iff_ne]; omega
  simp only [Control.succ, Option.some.injEq] at hn
  subst hn
  simp only [Led] at hl ⊢
  simp only [h2, b2n, beq_self_eq_true, ite_true, Bool.false_eq_true, ite_false]
  omega

/-- **One step of the ledger.** -/
theorem step {d : Control.D} (H : Hyp p L g z ldr e) (hi : Control.Inv d) (hl : Led z ldr d c)
    (hev : Control.Ev p L g d e) (hn : Control.succ p L g d e = some (some d')) :
    Led z ldr d' (tick L g c e) := by
  rcases d with ⟨site, v, k, acc⟩
  cases site with
  | setmax => exact step_setmax H hl hev hn
  | bar1 => exact step_bar1 H hl hev hn
  | word sc => exact step_word sc H hl hev hn
  | down sc => exact step_down sc H hl hev hn
  | up sc j => exact step_up sc j H hl hev hn
  | total sc => exact step_total sc H hl hev hn
  | vote l => exact step_vote l H hl hev hn
  | pre l => exact step_pre l H hl hev hn
  | tiles l => exact step_tiles l H hl hev hn
  | q0 => exact step_q _ (.inl rfl) H hl hev hn
  | q1 => exact step_q _ (.inr (.inl rfl)) H hl hev hn
  | uk => exact step_q _ (.inr (.inr rfl)) H hl hev hn
  | wq => exact step_wq H hl hev hn
  | ws r => exact step_ws r H hl hev hn
  | sld r cc => exact step_sld r cc H hl hev hn
  | sldw cc => exact step_sldw cc H hi hl hev hn
  | wb b => exact step_wb b H hl hev hn
  | bld b cc => exact step_bld b cc H hl hev hn
  | fence b => exact step_fence b H hl hev hn
  | bsync b => exact step_bsync b H hl hev hn
  | barr b => exact step_barr b H hl hev hn
  | stat pl => exact step_stat pl H hl hev hn
  | narr r => exact step_narr r H hl hev hn
  | pst r q => exact step_pst r q H hl hev hn
  | pwst r q => exact step_pwst r q H hl hev hn
  | parr r => exact step_parr r H hl hev hn
  | pws r => exact step_pws r H hl hev hn
  | pel r => exact step_pel r H hl hev hn
  | parr2 r => exact step_parr2 r H hl hev hn
  | pwend r => exact step_pwend r H hl hev hn
  | fin j => exact step_fin j H hl hev hn
  | finarr => exact step_finarr H hl hev hn
  | wend l => exact step_wend l H hl hev hn
  | barEnd l => exact step_barEnd l H hl hev hn
  | exit l => simp [Control.succ] at hn

end Step

/-! ## Lane facts -/

theorem stg_eq {L : Launch} {g : Nat} (hw : Iface.warp L g < 8) :
    stg L g = decide (3 < Iface.warp L g) := by
  have : warpW L g = BitVec.ofNat 64 (Iface.warp L g) := rfl
  simp only [stg, this]
  generalize Iface.warp L g = w at hw ⊢
  interval_cases w <;> decide
theorem nbW_eq {L : Launch} {g : Nat} (hw : Iface.warp L g < 8) :
    (nbW L g).toNat = Iface.statId (Iface.warp L g / 4) (Iface.warp L g % 4) := by
  have : warpW L g = BitVec.ofNat 64 (Iface.warp L g) := rfl
  simp only [nbW, this, Iface.statId]
  rw [stg_eq hw]
  generalize Iface.warp L g = w at hw ⊢
  interval_cases w <;> decide
theorem zOf_iff {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) (g : Nat) :
    (!(scmpi .ne .b (andi (tidW L g) 31) 0)) = true ↔ Iface.lane L g = 0 := by
  have ht : tidW L g = truncBits 32 (BitVec.ofNat 64 (g % L.block)) := by
    simp only [tidW, Launch.oneDim_tidOf hp.cluster.2.2, Dim3.get]
  rw [ht]
  have hb := hp.block
  have hl : g % L.block < 512 := hb ▸ Nat.mod_lt g (by rw [hb]; decide)
  simp only [Iface.lane]
  generalize g % L.block = t at hl ⊢
  have htb : ∀ x : BitVec 64, (truncBits 32 x).toNat = x.toNat % 2 ^ 32 := by
    intro x; simp only [truncBits, BitVec.toNat_ofNat]; omega
  have h31 : (BitVec.ofInt 64 31).toNat % 2 ^ 32 = 31 := by decide
  have h0 : (i32 0).toNat = 0 := by decide
  have hv : (r32 (andi (truncBits 32 (BitVec.ofNat 64 t)) 31)).toNat = t % 32 := by
    simp only [andi, r32, i32, htb, BitVec.toNat_and, BitVec.toNat_ofNat]
    have : t % 2 ^ 64 % 2 ^ 32 % 2 ^ 32 = t := by omega
    rw [this, h31, show (31 : Nat) = 2 ^ 5 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    omega
  simp only [scmpi, compare, hv, h0, Bool.not_eq_true', decide_eq_false_iff_not]
  omega

/-- The lane takes the Bias-empty arrival (the code's test `tid & 31 == 0`). -/
@[expose] def zOf (L : Launch) (g : Nat) : Bool := !(scmpi .ne .b (andi (tidW L g) 31) 0)

open Classical in
/-- The lane wins its warp's full-mask elections. -/
@[expose] def ldrOf (L : Launch) (X : Execution) (g : Nat) : Bool :=
  decide (∃ j pc inst, X.get (g, j) = some ⟨pc, .elect (2 ^ 32 - 1) inst (laneOf L g)⟩)

/-- The stage's object (`Fin 2`). -/
abbrev sfOf (L : Launch) (g : Nat) : Fin 2 := ⟨Iface.softStage L g % 2, Nat.mod_lt _ (by decide)⟩

theorem bl_loc {L : Launch} {g : Nat} (hw : Iface.warp L g < 8) (o : Nat) :
    bl L g o = Tm.bar L (Iface.cta L g) (8 * (Iface.warp L g / 4) + o) := by
  simp only [bl, stS, stg_eq hw, Tm.bar, Iface.cta, Loc.mk.injEq, true_and]
  split_ifs with h
  · simp only [decide_eq_true_eq] at h; omega
  · simp only [decide_eq_true_eq] at h; omega

theorem sf_val {L : Launch} {g : Nat} (hw : Iface.warp L g < 8) :
    (sfOf L g).val = Iface.warp L g / 4 := by
  show Iface.softStage L g % 2 = _
  unfold Iface.softStage; omega

theorem loc_sFull {L : Launch} {g : Nat} (hw : Iface.warp L g < 8) :
    bl L g 80 = (Iface.Mb.sFull (sfOf L g)).loc L (Iface.cta L g) := by
  rw [bl_loc hw]; simp only [Iface.Mb.loc, Iface.Mb.off, Iface.softStage]; congr 1; omega
theorem loc_credit {L : Launch} {g : Nat} (hw : Iface.warp L g < 8) :
    bl L g 192 = (Iface.Mb.credit (sfOf L g)).loc L (Iface.cta L g) := by
  rw [bl_loc hw]; simp only [Iface.Mb.loc, Iface.Mb.off, Iface.softStage]; congr 1; omega
theorem loc_biasFull {L : Launch} {g : Nat} (hw : Iface.warp L g < 8) :
    bl L g 320 = (Iface.Mb.biasFull (sfOf L g)).loc L (Iface.cta L g) := by
  rw [bl_loc hw]; simp only [Iface.Mb.loc, Iface.Mb.off, Iface.softStage]; congr 1; omega
theorem loc_pFull {L : Launch} {g : Nat} (hw : Iface.warp L g < 8) :
    bl L g 96 = (Iface.Mb.pFull (sfOf L g)).loc L (Iface.cta L g) := by
  rw [bl_loc hw]; simp only [Iface.Mb.loc, Iface.Mb.off, Iface.softStage]; congr 1; omega
theorem loc_p2Full {L : Launch} {g : Nat} (hw : Iface.warp L g < 8) :
    bl L g 112 = (Iface.Mb.p2Full (sfOf L g)).loc L (Iface.cta L g) := by
  rw [bl_loc hw]; simp only [Iface.Mb.loc, Iface.Mb.off, Iface.softStage]; congr 1; omega
theorem loc_biasEmpty {L : Launch} {g : Nat} (hw : Iface.warp L g < 8) :
    bl L g 336 = (Iface.Mb.biasEmpty (sfOf L g)).loc L (Iface.cta L g) := by
  rw [bl_loc hw]; simp only [Iface.Mb.loc, Iface.Mb.off, Iface.softStage]; congr 1; omega


/-! ## Along the trace -/

section Trace
variable {p : Params} {L : Launch} {m : Mem0} {X : Execution} {g : Nat}

theorem tick_start {s : Startup.D} {e : Event} {c : Ct} (hnb : 3 ≤ (nbW L g).toNat)
    (hx : exit L g s = none) (hE : (∀ f, e.kind ≠ .ub f) → Startup.Ev L g s e) :
    tick L g c e = c := by
  by_cases hub : ∃ f, e.kind = .ub f
  · obtain ⟨f, h⟩ := hub
    exact tick_nc h (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
  have hE := hE (fun f h => hub ⟨f, h⟩)
  obtain ⟨pc, kd⟩ := e
  rcases s with ⟨site, x1, x2, x3⟩
  cases site with
  | sh j =>
    have hj : j = 0 ∨ j = 1 ∨ j = 2 := by omega
    rcases hj with rfl | rfl | rfl <;> obtain ⟨r, ok, h⟩ := hE <;> simp only at h <;>
      exact tick_nc h (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
  | elect j =>
    rcases hE with ⟨inst, ld, -, h⟩ | ⟨f, h⟩
    · exact tick_nc h (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
    · exact absurd ⟨f, h⟩ hub
  | init n =>
    rcases hE with ⟨l, c', h⟩ | ⟨f, h⟩
    · exact tick_nc h (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
    · exact absurd ⟨f, h⟩ hub
  | fence =>
    exact tick_nc (e := ⟨pc, kd⟩) hE (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
  | bar =>
    simp only [Startup.Ev] at hE; subst hE
    rw [tick_bar]
    have h1 : (0 == (nbW L g).toNat) = false := by simp only [beq_eq_false_iff_ne]; omega
    simp only [h1, b2n, Bool.false_eq_true, ite_false, Nat.add_zero, Nat.reduceBEq]
  | enter r => simp [exit] at hx

theorem zero_entry (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (hw : Iface.warp L g < 8) {k : Nat} {s : Startup.D} {e : Event}
    (hs : Frame.stateAt (ctl p L) X g k = some (some (.inl s))) (he : X.get (g, k) = some e) :
    Zero (ctOf L X g (k + 1)) 0 := by
  have hnb : 3 ≤ (nbW L g).toNat := by rw [nbW_eq hw]; simp only [Iface.statId]; omega
  have hlen : k < (X.tr g).length := (List.getElem?_eq_some_iff.mp he).1
  suffices h : ∀ j ≤ k + 1, ctOf L X g j = ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩ by
    rw [h _ le_rfl]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  intro j hj
  induction j with
  | zero => simp [ctOf, ctL]
  | succ j ih =>
    obtain ⟨e', he'⟩ := get_of_lt (X := X) (g := g) (k := j) (by omega)
    obtain ⟨s', hs'⟩ := inl_le (R := roleCtl p L) hs (j := j) (by omega)
    rw [ctOf_succ he', ih (by omega)]
    exact tick_start hnb (inl_exit (R := roleCtl p L) hs')
      (fun hub => start_ev hp hX he' hub hs')

/-- No event before `k` is undefined behaviour. -/
@[expose] def NoUb (X : Execution) (g k : Nat) : Prop :=
  ∀ j < k, ∀ e, X.get (g, j) = some e → ∀ f, e.kind ≠ .ub f

/-- **The ledger along the trace.** -/
theorem led (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (hg : g < L.threads) (hw : Iface.warp L g < 8) {k : Nat} {d : Control.D}
    (hk : k ≤ (X.tr g).length)
    (hσ : Frame.stateAt (ctl p L) X g k = some (some (.inr ⟨.softmax, d⟩)))
    (hno : NoUb X g k) : Led (zOf L g) (ldrOf L X g) d (ctOf L X g k) := by
  refine lift (R := roleCtl p L) (i := .softmax)
    (fun d k => NoUb X g k → Led (zOf L g) (ldrOf L X g) d (ctOf L X g k)) ?_ ?_ k d hk hσ hno
  · intro k s e hs he _ _
    exact zero_entry hp hX hw hs he
  · intro k d e d' hσ hP he hn hno
    have hub : ∀ f, e.kind ≠ .ub f := hno k (Nat.lt_succ_self k) e he
    have hl := hP fun j hj => hno j (by omega)
    obtain ⟨t, ins, o, hat, hinv, hc, hf⟩ := fires hp hX he hub hσ
    have hev := Control.shape hp hg hat hinv.1 hc hf
    rw [ctOf_succ he]
    refine step ?_ hinv.1 hl hev hn
    refine ⟨rfl, ?_, ?_, hub⟩
    · intro pc inst ld hk hpc
      constructor
      · intro hl'
        simp only [ldrOf, decide_eq_true_eq]
        obtain ⟨pc', kd⟩ := e
        simp only at hk; subst hk; subst hl'
        exact ⟨k, pc', inst, he⟩
      · intro hl'
        simp only [ldrOf, decide_eq_true_eq] at hl'
        obtain ⟨j, pc', inst', hj⟩ := hl'
        obtain ⟨pc'', kd⟩ := e
        simp only at hk; subst hk
        exact (elect_leader hX hj he ⟨⟨hg, hg, rfl⟩, rfl⟩)
    · rw [nbW_eq hw]; simp only [Iface.statId]; omega


/-! ## The counters by their interface names -/

theorem ct_S (hw : Iface.warp L g < 8) (k : Nat) :
    (ctOf L X g k).S = Iface.polls L X g k (.sFull (sfOf L g)) := by
  simp only [ctOf, ctL, Iface.polls, okPolls, Iface.pre, loc_sFull hw]
theorem ct_C (hw : Iface.warp L g < 8) (k : Nat) :
    (ctOf L X g k).C = Iface.polls L X g k (.credit (sfOf L g)) := by
  simp only [ctOf, ctL, Iface.polls, okPolls, Iface.pre, loc_credit hw]
theorem ct_Bf (hw : Iface.warp L g < 8) (k : Nat) :
    (ctOf L X g k).Bf = Iface.polls L X g k (.biasFull (sfOf L g)) := by
  simp only [ctOf, ctL, Iface.polls, okPolls, Iface.pre, loc_biasFull hw]
theorem ct_P (hw : Iface.warp L g < 8) (k : Nat) :
    (ctOf L X g k).P = Iface.arrs L X g k (.pFull (sfOf L g)) := by
  simp only [ctOf, ctL, Iface.arrs, arrivals, Iface.pre, loc_pFull hw]
theorem ct_P2 (hw : Iface.warp L g < 8) (k : Nat) :
    (ctOf L X g k).P2 = Iface.arrs L X g k (.p2Full (sfOf L g)) := by
  simp only [ctOf, ctL, Iface.arrs, arrivals, Iface.pre, loc_p2Full hw]
theorem ct_E (hw : Iface.warp L g < 8) (k : Nat) :
    (ctOf L X g k).E = Iface.arrs L X g k (.biasEmpty (sfOf L g)) := by
  simp only [ctOf, ctL, Iface.arrs, arrivals, Iface.pre, loc_biasEmpty hw]
theorem ct_N (hw : Iface.warp L g < 8) (k : Nat) :
    (ctOf L X g k).N =
      Iface.bars X g k (Iface.statId (Iface.softStage L g) (Iface.warp L g % 4)) := by
  simp only [ctOf, ctL, Iface.bars, Iface.pre, nbW_eq hw, Iface.softStage]
theorem ct_T2 (k : Nat) : (ctOf L X g k).T2 = Iface.bars X g k Iface.barTmem := by
  simp only [ctOf, ctL, Iface.bars, Iface.pre, Iface.barTmem]
theorem ct_LD (k : Nat) :
    (ctOf L X g k).LD = ((X.tr g).take k).countP isLd := rfl
theorem ct_ST (k : Nat) : (ctOf L X g k).ST = Tm.stN X g k := rfl
theorem ct_W (k : Nat) : (ctOf L X g k).W = warpBars X g k := by
  simp only [ctOf, ctL, warpBars]

/-- **The ledger at an event** that is not undefined behaviour. -/
theorem led_at (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (hg : g < L.threads) (hw : Iface.warp L g < 8) {k : Nat} {d : Control.D} {e : Event}
    (hσ : Frame.stateAt (ctl p L) X g k = some (some (.inr ⟨.softmax, d⟩)))
    (he : X.get (g, k) = some e) : Led (zOf L g) (ldrOf L X g) d (ctOf L X g k) := by
  have hlen : k < (X.tr g).length := (List.getElem?_eq_some_iff.mp he).1
  exact led hp hX hg hw (by omega) hσ fun j hj e' he' => not_last hX he' (by omega)

end Trace

/-! ## Per-site count facts -/

section Facts
variable {p : Params} {L : Launch} {m : Mem0} {X : Execution} {g k : Nat} {d : Control.D}
  {e : Event}

/-- The common premises of the per-site facts. -/
structure SAt (p : Params) (L : Launch) (m : Mem0) (X : Execution) (g k : Nat) (d : Control.D)
    (e : Event) : Prop where
  hp : Pre p L m
  hX : Consistent L kernel Assumptions.all m X
  hg : g < L.threads
  hw : Iface.warp L g < 8
  hσ : Frame.stateAt (ctl p L) X g k = some (some (.inr ⟨.softmax, d⟩))
  he : X.get (g, k) = some e
  hub : ∀ f, e.kind ≠ .ub f

theorem SAt.led (h : SAt p L m X g k d e) : Led (zOf L g) (ldrOf L X g) d (ctOf L X g k) :=
  led_at h.hp h.hX h.hg h.hw h.hσ h.he

theorem p_gate_at (h : SAt p L m X g k d e) {r : Rd} (hs : d.site = .parr r) :
    Iface.arrs L X g k (.pFull (sfOf L g)) + 1 = Iface.polls L X g k (.sFull (sfOf L g)) := by
  have hl := h.led
  rw [← ct_P h.hw, ← ct_S h.hw]
  simp only [Led, hs] at hl
  obtain ⟨u, hr, -⟩ := hl
  simp only [Rnd] at hr; omega

theorem p2_gate_at (h : SAt p L m X g k d e) {r : Rd} (hs : d.site = .parr2 r) :
    Iface.arrs L X g k (.p2Full (sfOf L g)) + 1 = Iface.polls L X g k (.sFull (sfOf L g)) := by
  have hl := h.led
  rw [← ct_P2 h.hw, ← ct_S h.hw]
  simp only [Led, hs] at hl
  obtain ⟨hd, u, hr, -⟩ := hl
  simp only [Rnd, hd, ite_true] at hr; omega

theorem bias_gate_at (h : SAt p L m X g k d e) {b : Bool} (hs : d.site = .barr b) :
    Iface.arrs L X g k (.biasEmpty (sfOf L g)) < Iface.polls L X g k (.biasFull (sfOf L g)) ∧
      Iface.lane L g = 0 := by
  have hl := h.led
  rw [← ct_E h.hw, ← ct_Bf h.hw]
  simp only [Led, hs] at hl
  obtain ⟨hz, u, hr, -⟩ := hl
  simp only [Rnd, hz, ite_true] at hr
  exact ⟨by omega, (zOf_iff h.hp g).1 hz⟩

theorem ld_at (h : SAt p L m X g k d e) {r : Rd} {c : Fin 4} (hs : d.site = .sld r c) :
    1 ≤ Iface.polls L X g k (.sFull (sfOf L g)) ∧
      Iface.arrs L X g k (.pFull (sfOf L g)) + 1 = Iface.polls L X g k (.sFull (sfOf L g)) := by
  have hl := h.led
  rw [← ct_P h.hw, ← ct_S h.hw]
  simp only [Led, hs] at hl
  obtain ⟨u, hr, -⟩ := hl
  simp only [Rnd] at hr; omega

theorem st_at (h : SAt p L m X g k d e) {r : Rd} {q : Fin 4} (hs : d.site = .pst r q) :
    1 ≤ Iface.polls L X g k (.sFull (sfOf L g)) ∧ (q = 3 ∨
      Iface.arrs L X g k (.pFull (sfOf L g)) + 1 = Iface.polls L X g k (.sFull (sfOf L g))) := by
  have hl := h.led
  rw [← ct_P h.hw, ← ct_S h.hw]
  simp only [Led, hs] at hl
  obtain ⟨u, hr, -⟩ := hl
  simp only [Rnd] at hr
  have hq : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 := by omega
  rcases hq with rfl | rfl | rfl | rfl <;> simp only [pIdx0, pIdx1, pIdx2, pIdx3] at hr <;>
    first | exact ⟨by omega, .inl rfl⟩ | exact ⟨by omega, .inr (by omega)⟩

theorem stat_wr_at (h : SAt p L m X g k d e) {pl : Bool} (hs : d.site = .stat pl) :
    let N := Iface.bars X g k (Iface.statId (Iface.softStage L g) (Iface.warp L g % 4))
    N ≤ Iface.polls L X g k (.credit (sfOf L g)) + 1 ∧ 1 ≤ N ∧
      Iface.polls L X g k (.sFull (sfOf L g)) = N + 1 := by
  have hl := h.led
  simp only
  rw [← ct_N h.hw, ← ct_C h.hw, ← ct_S h.hw]
  simp only [Led, hs] at hl
  obtain ⟨u, hr, hk⟩ := hl
  have hu : 1 ≤ u := by cases pl <;> exact hk.1
  simp only [Rnd] at hr; omega

theorem fin_wr_at (h : SAt p L m X g k d e) {j : Fin 2} (hs : d.site = .fin j) :
    let N := Iface.bars X g k (Iface.statId (Iface.softStage L g) (Iface.warp L g % 4))
    N ≤ Iface.polls L X g k (.credit (sfOf L g)) + 1 ∧ 1 ≤ N ∧
      Iface.polls L X g k (.sFull (sfOf L g)) = N := by
  have hl := h.led
  simp only
  rw [← ct_N h.hw, ← ct_C h.hw, ← ct_S h.hw]
  simp only [Led, hs] at hl
  obtain ⟨n, hn⟩ := hl
  simp only [Fin'] at hn; omega

theorem bias_rd_at (h : SAt p L m X g k d e) {b : Bool} {c : Fin 16} (hs : d.site = .bld b c) :
    Iface.arrs L X g k (.biasEmpty (sfOf L g)) < Iface.polls L X g k (.biasFull (sfOf L g)) := by
  have hl := h.led
  rw [← ct_E h.hw, ← ct_Bf h.hw]
  simp only [Led, hs] at hl
  obtain ⟨u, hr, hk⟩ := hl
  have hb : 1 ≤ (ctOf L X g k).Bf := by
    cases b <;> simp only [rdOf, Kd, ite_true, ite_false, Bool.false_eq_true] at hk <;> omega
  simp only [Rnd] at hr
  split_ifs at hr <;> omega

theorem stat_bar_at (h : SAt p L m X g k d e) (hs : (∃ r, d.site = .narr r) ∨ d.site = .finarr) :
    Iface.bars X g k (Iface.statId (Iface.softStage L g) (Iface.warp L g % 4)) + 1 =
      Iface.polls L X g k (.credit (sfOf L g)) := by
  have hl := h.led
  rw [← ct_N h.hw, ← ct_C h.hw]
  rcases hs with ⟨r, hs⟩ | hs <;> simp only [Led, hs] at hl
  · obtain ⟨u, hr, -⟩ := hl; simp only [Rnd] at hr; omega
  · obtain ⟨n, hn⟩ := hl; simp only [Fin'] at hn; omega

theorem stat_arrive_at (h : SAt p L m X g k d e) :
    (∀ r, d.site = .narr r → Iface.polls L X g k (.sFull (sfOf L g)) =
      Iface.bars X g k (Iface.statId (Iface.softStage L g) (Iface.warp L g % 4)) + 1) ∧
    (d.site = .finarr → Iface.polls L X g k (.sFull (sfOf L g)) =
      Iface.bars X g k (Iface.statId (Iface.softStage L g) (Iface.warp L g % 4))) := by
  have hl := h.led
  rw [← ct_N h.hw, ← ct_S h.hw]
  refine ⟨fun r hs => ?_, fun hs => ?_⟩ <;> simp only [Led, hs] at hl
  · obtain ⟨u, hr, -⟩ := hl; simp only [Rnd] at hr; omega
  · obtain ⟨n, hn⟩ := hl; simp only [Fin'] at hn; omega

theorem pws_at (h : SAt p L m X g k d e) {r : Rd} (hs : d.site = .pws r) :
    Iface.polls L X g k (.sFull (sfOf L g)) = warpBars X g k + 1 := by
  have hl := h.led
  rw [← ct_W (L := L), ← ct_S h.hw]
  simp only [Led, hs] at hl
  obtain ⟨u, hr, -⟩ := hl; simp only [Rnd] at hr; omega

/-- The barrier-2 events before a site: none before `bar1`, one until `barEnd`, two at `exit`. -/
@[expose] def t2Of : Site → Nat
  | .setmax | .bar1 => 0
  | .exit _ => 2
  | _ => 1

set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
theorem led_T2 {z ldr : Bool} {d : Control.D} {c : Ct} (hl : Led z ldr d c) :
    c.T2 = t2Of d.site := by
  rcases d with ⟨site, v, kk, acc⟩
  cases site <;> simp only [Led, t2Of] at hl ⊢ <;> (try split at hl) <;> first
    | (obtain ⟨-, -, -, -, -, -, -, h8, -⟩ := hl; exact h8)
    | (obtain ⟨⟨-, -, -, -, -, -, -, h8, -⟩, -⟩ := hl; exact h8)
    | exact hl
    | (obtain ⟨n, -, -, -, -, -, -, h7, -⟩ := hl; exact h7)
    | (obtain ⟨u, ⟨-, -, -, -, -, -, h7, -⟩, -⟩ := hl; exact h7)
    | (obtain ⟨-, u, ⟨-, -, -, -, -, -, h7, -⟩, -⟩ := hl; exact h7)

theorem t2_at (h : SAt p L m X g k d e) : Iface.bars X g k Iface.barTmem = t2Of d.site := by
  rw [← ct_T2 (L := L)]
  exact led_T2 h.led

theorem mb_inj {L : Launch} {c : Nat} {b b' : Iface.Mb} (h : b.loc L c = b'.loc L c) :
    b = b' := by
  have ho : b.off = b'.off := by
    simp only [Iface.Mb.loc, Tm.bar, Loc.mk.injEq, true_and] at h; omega
  cases b <;> cases b' <;> simp only [Iface.Mb.off] at ho <;>
    first | (exfalso; split_ifs at ho <;> omega) | (exfalso; omega) |
      (congr 1; ext; split_ifs at ho <;> omega) | (congr 1; ext; omega)

/-- **Tensor Memory stores by round**: the lane's P store `q` of round `u` (`u + 1` S-full
polls, `u + 1` statistics arrivals) is its `4 u + q`-th store. -/
theorem st_count_at (h : SAt p L m X g k d e) {r : Rd} {q : Fin 4} (hs : d.site = .pst r q) :
    ∃ u, Iface.polls L X g k (.sFull (sfOf L g)) = u + 1 ∧ Tm.stN X g k = 4 * u + q.val ∧
      Iface.bars X g k (Iface.statId (Iface.softStage L g) (Iface.warp L g % 4)) = u + 1 := by
  have hl := h.led
  rw [← ct_S h.hw, ← ct_ST (L := L), ← ct_N h.hw]
  simp only [Led, hs] at hl
  obtain ⟨u, hr, -⟩ := hl
  simp only [Rnd] at hr
  exact ⟨u, by omega, by omega, by omega⟩

/-- **Tensor Memory loads by round**: the lane's score load `c` of round `u` is its
`4 u + c`-th load. -/
theorem ld_count_at (h : SAt p L m X g k d e) {r : Rd} {c : Fin 4} (hs : d.site = .sld r c) :
    ∃ u, Iface.polls L X g k (.sFull (sfOf L g)) = u + 1 ∧
      Iface.bars X g k (Iface.statId (Iface.softStage L g) (Iface.warp L g % 4)) = u ∧
      ((X.tr g).take k).countP isLd = 4 * u + c.val := by
  have hl := h.led
  rw [← ct_S h.hw, ← ct_LD (L := L), ← ct_N h.hw]
  simp only [Led, hs] at hl
  obtain ⟨u, hr, -⟩ := hl
  simp only [Rnd] at hr
  exact ⟨u, by omega, by omega, by omega⟩

set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
/-- **The poll parities** from the ledger: a poll of the lane's object `b` waits for the
parity of its successful polls of `b` plus the object's offset. -/
theorem wait_of_led {g k : Nat} {d : Control.D} {e : Event} (hw : Iface.warp L g < 8)
    (hl : Led (zOf L g) (ldrOf L X g) d (ctOf L X g k)) (hev : Control.Ev p L g d e) :
    ∀ (b : Iface.Mb) par ok acq sc,
    e.kind = .wait (b.loc L (Iface.cta L g)) par ok acq sc →
    par % 2 = (Iface.polls L X g k b + b.pollOffset) % 2 := by
  intro b pr ok acq sc hk
  have h0 : (truncBits 32 (i32 0)).toNat % 2 = 0 := by decide
  have h1 : (truncBits 32 (i32 1)).toNat % 2 = 1 := by decide
  rcases d with ⟨site, v, kk, acc⟩
  have hloc : ∀ {o} {b' : Iface.Mb}, bl L g o = b'.loc L (Iface.cta L g) →
      b.loc L (Iface.cta L g) = bl L g o → b = b' := fun h1 h2 => mb_inj (h2.trans h1)
  cases site <;> simp only [Control.Ev, hk, rdOrUb, tcLdOrUb, Kind.wait.injEq] at hev
  all_goals first
    | (simp at hev; done)
    | (split at hev <;> simp at hev; done)
    | skip
  all_goals obtain ⟨ok', hb, hpr, -⟩ := hev
  all_goals simp only [pollOff] at hb
  all_goals clear hk
  · -- wq
    obtain rfl := hloc (loc_credit hw) hb
    obtain ⟨-, h2, -⟩ := hl
    rw [← ct_C hw, h2, hpr, show pollW ⟨.wq, v, kk, acc⟩ = i32 1 from rfl]
    simp only [Iface.Mb.pollOffset]; omega
  · -- ws
    rename_i r
    obtain rfl := hloc (loc_sFull hw) hb
    obtain ⟨u, ⟨h2, -⟩, hk⟩ := hl
    rw [← ct_S hw, h2, hpr]
    simp only [Iface.Mb.pollOffset]
    cases r <;> simp only [Kd, par] at hk
    · rw [show pollW ⟨.ws .first, v, kk, acc⟩ = i32 0 from rfl]; omega
    · rw [show pollW ⟨.ws .bias, v, kk, acc⟩ = v.spar from rfl]; omega
    · rw [show pollW ⟨.ws .plain, v, kk, acc⟩ = v.spar from rfl]; omega
  · -- wb
    rename_i x
    obtain rfl := hloc (loc_biasFull hw) hb
    obtain ⟨u, -, hk⟩ := hl
    rw [← ct_Bf hw, hpr]
    simp only [Iface.Mb.pollOffset]
    cases x <;> simp only [Kd, par, rdOf, Bool.false_eq_true, ite_false, ite_true] at hk
    · rw [show pollW ⟨.wb false, v, kk, acc⟩ = i32 0 from rfl]; omega
    · rw [show pollW ⟨.wb true, v, kk, acc⟩ = v.bpar from rfl]; omega
  · -- pwend
    rename_i r
    obtain rfl := hloc (loc_credit hw) hb
    obtain ⟨u, ⟨-, h2, -⟩, hk⟩ := hl
    rw [← ct_C hw, h2, hpr]
    simp only [Iface.Mb.pollOffset]
    cases r <;> simp only [Kd, par] at hk
    · rw [show pollW ⟨.pwend .first, v, kk, acc⟩ = i32 0 from rfl]; omega
    · rw [show pollW ⟨.pwend .bias, v, kk, acc⟩ = v.ppar from rfl]; omega
    · rw [show pollW ⟨.pwend .plain, v, kk, acc⟩ = v.ppar from rfl]; omega
  · -- wend
    rename_i l
    obtain rfl := hloc (loc_credit hw) hb
    rw [← ct_C hw, hpr, show pollW ⟨.wend l, v, kk, acc⟩ = v.ppar from rfl]
    simp only [Iface.Mb.pollOffset]
    cases l
    · obtain ⟨⟨-, h2, -⟩, hpp⟩ := hl
      simp only [par] at hpp; omega
    · obtain ⟨n, -, -, h2, -, -, -, -, hpp⟩ := hl
      simp only [par] at hpp; omega

/-- **The poll parities**: a poll of the lane's object `b` waits for the parity of its
successful polls of `b` plus the object's offset. -/
theorem wait_at (h : SAt p L m X g k d e) : ∀ (b : Iface.Mb) par ok acq sc,
    e.kind = .wait (b.loc L (Iface.cta L g)) par ok acq sc →
    par % 2 = (Iface.polls L X g k b + b.pollOffset) % 2 := by
  obtain ⟨t, ins, o, hat, hinv, hc, hf⟩ := fires h.hp h.hX h.he h.hub h.hσ
  exact wait_of_led h.hw h.led (Control.shape h.hp h.hg hat hinv.1 hc hf)

end Facts

end
end PTX.Kernels.TmlFa4Fwd.Proof.TraceSoft
