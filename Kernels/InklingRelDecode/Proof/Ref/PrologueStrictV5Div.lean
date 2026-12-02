-- SPDX-License-Identifier: Apache-2.0
module

import Tactics.KernelRfl
import Lemmas.Hw.Cluster.Unit
import Kernels.InklingRelDecode.Proof.Cert.Paths0
public import Kernels.InklingRelDecode.Proof.Ref.PrologueStrictV5Post

/-! ## Ref.PrologueStrictV5Div -/

section

public section

/-! # The signed divisions of the prologue never fail (pure V5)

The prologue divides twice by `num_splits` (register 532, the startup's `b32 Q.splits`): pc 59
(`%r486 = %r637 / %r532`, after the third request load, `Site.ld 2`) and pc 182
(`%r679 = %r678 / %r532`, after the gate barrier, `Site.bar2`). Core has no rule for a zero
divisor, a negative inexact quotient or a quotient beyond `2 ^ 31` (`intDiv`), so the native walks
tolerate undefined behaviour there; `post_strict` asks to exclude it (`hdiv`).

Both numerators are `splits + ~split + blocks = splits - 1 - split + p / 128` with `split <
splits` and `p < 2 ^ 31` (`p = seq + 127` at pc 59, `p = seq - qlen` at pc 182), so the division
succeeds (`intDiv_iters_ok`) when the request words are the launch's (`Pre`: `splitsRange`,
`seqRange`, `cuMono`, `qLenSeq`; the CTA bounds `cta_bounds`).

Local steps of a typed state move forward (`tau_lt`) and are deterministic, so the state at a
position reached from the post-event state is unique (`tau_unique`). A run without undefined
behaviour (`Run`, `SWalk`, by `swalk_ev` over the certified paths) reaches the division's state
with known operands (`run59`, `run182`), where the step is `.tau` (`not_localUb_div`). The other
division is out of reach: pc 182 is past the unguarded barrier of pc 180 (`stay_le`), pc 59 is
before pc 181 (`tauStar_le`). `div_ld2` and `div_bar2` are the `hdiv` hypotheses of `post_strict`
for the two sites. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Ref.PrologueStrict
open PTX PTX.V5 PTX.V5.Core PTX.V5.Cert
open Ref.Prologue
open Proof.Prologue
open Proof.Prologue.Control (D)

noncomputable section

/-! ## The word arithmetic of the numerators -/

theorem r32_ofNat {n : Nat} (h : n < 2 ^ 32) : r32 (BitVec.ofNat 64 n) = BitVec.ofNat 64 n := by
  apply BitVec.eq_of_toNat_eq
  simp only [truncBits, BitVec.toNat_ofNat]
  omega

theorem add32_ofNat {a b : Nat} (h : a + b < 2 ^ 32) :
    add32 (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = BitVec.ofNat 64 (a + b) := by
  apply BitVec.eq_of_toNat_eq
  simp only [truncBits, BitVec.toNat_ofNat, BitVec.toNat_add]
  omega

theorem shift_ofNat {n s : Nat} (hs : s < n) (hn : n < 2 ^ 32) :
    add32 (BitVec.ofNat 64 n) (not32 (BitVec.ofNat 64 s)) = BitVec.ofNat 64 (n - 1 - s) := by
  apply BitVec.eq_of_toNat_eq
  simp only [truncBits, BitVec.toNat_ofNat, BitVec.toNat_add, BitVec.toNat_not]
  omega

theorem shrs_ofNat {p k : Nat} {kk : Int} (h : p < 2 ^ 31) (e : (i32 kk).toNat = k)
    (hk : k < 32) : shrs (BitVec.ofNat 64 p) kk = BitVec.ofNat 64 (p / 2 ^ k) := by
  have hm : min k 32 = k := by omega
  simp only [shrs]
  rw [e, hm]
  have h2 : toSigned 32 (r32 (BitVec.ofNat 64 p)) = (p : Int) := by
    simp only [toSigned, truncBits, BitVec.toNat_ofNat]
    have : p % 2 ^ 64 % 2 ^ 32 % 2 ^ 64 % 2 ^ 32 = p := by omega
    rw [this]; simp only [show 32 - 1 = 31 from rfl]
    rw [ite_eq_left_of_eq_true _ _ (eq_true h)]
  rw [h2]
  have h3 : (p : Int) / 2 ^ k = ((p / 2 ^ k : Nat) : Int) := by
    rw [Int.natCast_div, Nat.cast_pow]; rfl
  rw [h3, BitVec.ofInt_natCast]
  have : p / 2 ^ k ≤ p := Nat.div_le_self _ _
  exact r32_ofNat (by omega)

theorem div128_ofNat {p : Nat} (h : p < 2 ^ 31) :
    div128 (BitVec.ofNat 64 p) = BitVec.ofNat 64 (p / 128) := by
  unfold div128
  rw [shrs_ofNat h (k := 31) rfl (by omega), Nat.div_eq_of_lt h]
  have h25 : shru (BitVec.ofNat 64 0) 25 = BitVec.ofNat 64 0 := rfl
  rw [h25, add32_ofNat (by omega), Nat.add_zero, shrs_ofNat h (k := 7) rfl (by omega)]
  rfl

/-- **The division of a block count by the splits succeeds**: the numerator
`splits - 1 - split + p / 128` is non-negative and below `2 ^ 31`, the divisor positive. -/
theorem intDiv_iters_ok {n s p : Nat} (hs : s < n) (hn : n + 2 ^ 24 < 2 ^ 31) (hp : p < 2 ^ 31) :
    ∃ q, intDiv .s 32 (r32 (add32 (add32 (BitVec.ofNat 64 n) (not32 (BitVec.ofNat 64 s)))
      (div128 (BitVec.ofNat 64 p)))) (r32 (BitVec.ofNat 64 n)) = .ok q := by
  rw [shift_ofNat hs (by omega), div128_ofNat hp, add32_ofNat (by omega), r32_ofNat (by omega),
    r32_ofNat (by omega)]
  have hA : intOf .s 32 (BitVec.ofNat 64 (n - 1 - s + p / 128)) =
      ((n - 1 - s + p / 128 : Nat) : Int) := by
    simp only [intOf, toSigned, BitVec.toNat_ofNat, ite_true]
    rw [ite_eq_left_of_eq_true _ _ (eq_true (by omega))]; congr 1; omega
  have hB : intOf .s 32 (BitVec.ofNat 64 n) = (n : Int) := by
    simp only [intOf, toSigned, BitVec.toNat_ofNat, ite_true]
    rw [ite_eq_left_of_eq_true _ _ (eq_true (by omega))]; congr 1; omega
  simp only [intDiv, hA, hB]
  generalize hA' : n - 1 - s + p / 128 = A
  have hAl : A < 2 ^ 31 := by omega
  have h1 : ¬ ((n : Int) = 0) := by omega
  have h2 : ¬ (((A : Int).tmod n ≠ 0) ∧ ((A : Int) < 0) ≠ ((n : Int) < 0)) := by
    intro ⟨_, h⟩; apply h; simp only [eq_iff_iff]; omega
  have h3 : ¬ ((A : Int).tdiv n ≥ 2 ^ (32 - 1)) := by
    intro h
    have := Int.tdiv_le_self (a := (A : Int)) (b := (n : Int)) (by omega)
    omega
  simp only [h1, h2, ite_false, true_and, h3]
  exact ⟨_, rfl⟩

theorem addi_ofNat {a k : Nat} (h : a + k < 2 ^ 32) :
    addi (BitVec.ofNat 64 a) (k : Int) = BitVec.ofNat 64 (a + k) := by
  apply BitVec.eq_of_toNat_eq
  simp only [truncBits, BitVec.toNat_ofNat, BitVec.toNat_add, BitVec.toNat_ofInt]
  have : ((k : Int) % ((2 ^ 64 : Nat) : Int)).toNat = k := by
    rw [Int.emod_eq_of_lt (by omega) (by omega)]; rfl
  rw [this]
  omega

/-! ## Runs without undefined behaviour -/

variable {L : Launch} {g : Nat}

/-- From `u` the thread reaches a state of `P` by local steps. -/
@[expose] def Run (L : Launch) (g : Nat) (u : TState) (P : TState → Prop) : Prop :=
  ∃ t', Relation.ReflTransGen (Tau kernel Assumptions.all L g) u t' ∧ P t'

/-- From `u`, the local instructions of `path` (if it is the code's) reach `P`. -/
@[expose] def SWalk (L : Launch) (g : Nat) (path : List (Nat × Instr)) (u : TState)
    (P : TState → Prop) : Prop :=
  checkCodeTable kernel path → Run L g u P

theorem swalk_stop {path : List (Nat × Instr)} {u : TState} {P : TState → Prop} (h : P u) :
    SWalk L g path u P :=
  fun _ => ⟨u, .refl, h⟩

/-- A local step that runs. -/
theorem swalk_ev {pc : Nat} {op : Op} {rest : List (Nat × Instr)} {u R : TState}
    {P : TState → Prop} (hpc : u.pc = pc) (hp : plainU pc ⟨none, op⟩ = true)
    (hf : u.fault = none) (hloc : op.isLocal = true) (he : execLocal L g u op = .ok R)
    (hr : SWalk L g rest R P) : SWalk L g ((pc, ⟨none, op⟩) :: rest) u P := by
  intro ht
  have hc : kernel.code[u.pc]? = some ⟨none, op⟩ := hpc ▸ codeTable_getElem? ht (by simp)
  have hp' := plainU_plain hp
  simp only [plainAt, Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at hp'
  have hA := execLocalA_plain (L := L) (g := g) (t := u) (hpc ▸ hp'.1) hp'.2
  have htl : checkCodeTable kernel rest := by
    simp only [checkCodeTable, List.map_cons, List.cons.injEq] at ht; exact ht.2
  obtain ⟨t', h2, hq⟩ := hr htl
  exact ⟨t', .head (out_tau hf hc rfl hloc (hA.trans he)) h2, hq⟩

/-- One step by an evaluation lemma, then the overlay form. -/
local macro "sex_step" e:term : tactic =>
  `(tactic| (refine swalk_ev rfl (by decide) rfl rfl $e ?_; pnorm))

/-- Read a register through an overlay and match the evaluation lemma's operand. -/
local macro "prd" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| (pread [$ts,*] <;> try exact rfl))

theorem ex_sub {t : TState} {d a b w1 w2 : Nat} {x y : BitVec 64}
    (ha : t.regs a = some (.bits w1 x)) (hb : t.regs b = some (.bits w2 y)) :
    execLocal L g t (.int ⟨.sub, .int .s 32, false, [some d], [.reg a, .reg b]⟩) =
      .ok (PTX.next (setReg t d (.bits 32 (sub32 x y)))) := by
  have hrule : (Op.int ⟨.sub, .int .s 32, false, [some d], [.reg a, .reg b]⟩).rule =
      some .threadInt := rfl
  simp only [execLocal, hrule, execInt, readValue, readBits, readReg, ha, hb, bind, Except.bind,
    pure, Except.pure, DType.width]


/-- The numerator of an iteration count: `splits + ~split + blocks`. -/
abbrev numer (N X : Nat) (B : BitVec 64) : BitVec 64 :=
  add32 (add32 (BitVec.ofNat 64 N) (not32 (BitVec.ofNat 64 (X % 2 ^ 32)))) B

private abbrev sequenceLengthReg : Nat := dstAt (Site.pc (.ld 2)) 0

private theorem sequenceLengthReg_eq : sequenceLengthReg = 612 := by kernel_rfl

set_option maxRecDepth 65536 in
/-- **pcs 42 to 58**: from the state after the third request load, the numerator of pc 59. -/
private theorem run59 {regs : Nat → Option Value} {cf : Option Bool} {S X N : Nat} {Lw : BitVec 64}
    (h481 : regs 481 = some (.bits 32 Lw)) (h478 : regs 478 = some (u32 X))
    (h532 : regs 532 = some (b32 N)) :
    SWalk L g Cert.Paths0.path_entry_7
      ⟨42, toRegsOver [(sequenceLengthReg, b32 S)] regs, cf, 0, [], none⟩
      (fun t => t.pc = 59 ∧ t.fault = none ∧
        t.regs 637 = some (.bits 32 (numer N X (div128 (addi (BitVec.ofNat 64 S) 127)))) ∧
        t.regs 532 = some (b32 N)) := by
  rw [sequenceLengthReg_eq]
  dsimp only [Cert.Paths0.path_entry_7]
  sex_step (ex_sub (by prd []) (by prd [h481]))
  sex_step (ex_addi (by prd []))
  sex_step (ex_pos (by prd []))
  sex_step (ex_shru (by prd []))
  sex_step (ex_shrs (by prd []))
  sex_step (ex_shru (by prd []))
  sex_step (ex_add (by prd []) (by prd []))
  sex_step (ex_shrs (by prd []))
  sex_step (ex_addi (by prd []))
  sex_step (ex_shrs (by prd []))
  sex_step (ex_shru (by prd []))
  sex_step (ex_add (by prd []) (by prd []))
  sex_step (ex_shrs (by prd []))
  sex_step (ex_andi (by prd []))
  sex_step (ex_not (by prd [h478, u32, b32]))
  sex_step (ex_add (by prd [h532, b32]) (by prd []))
  sex_step (ex_add (by prd []) (by prd []))
  exact swalk_stop ⟨rfl, rfl, by prd [], by prd [h532]⟩

set_option maxRecDepth 65536 in
/-- **pc 181**: from the state after the gate barrier, the numerator of pc 182. -/
private theorem run182 {regs : Nat → Option Value} {cf : Option Bool} {N : Nat}
    {A B : BitVec 64} (h636 : regs 636 = some (.bits 32 A)) (h484 : regs 484 = some (.bits 32 B))
    (h532 : regs 532 = some (b32 N)) :
    SWalk L g Cert.Paths0.path_entry_20 ⟨181, toRegsOver [] regs, cf, 0, [], none⟩
      (fun t => t.pc = 182 ∧ t.fault = none ∧ t.regs 678 = some (.bits 32 (add32 A B)) ∧
        t.regs 532 = some (b32 N)) := by
  dsimp only [Cert.Paths0.path_entry_20]
  sex_step (ex_add (by prd [h636]) (by prd [h484]))
  exact swalk_stop ⟨rfl, rfl, by prd [], by prd [h532]⟩

private theorem code59 : kernel.code[59]? = some ⟨none, .int ⟨.div, .int .s 32, false,
    [some 486], [.reg 637, .reg 532]⟩⟩ :=
  codeTable_getElem? Cert.Paths0.path_entry_7_ok (by simp [Cert.Paths0.path_entry_7])

private theorem code182 : kernel.code[182]? = some ⟨none, .int ⟨.div, .int .s 32, false,
    [some 679], [.reg 678, .reg 532]⟩⟩ :=
  codeTable_getElem? Cert.Paths0.path_entry_20_ok (by simp [Cert.Paths0.path_entry_20])

/-- A signed division whose `intDiv` succeeds is no undefined behaviour. -/
theorem not_localUb_div {s : TState} {pc dst a b n : Nat} {x : BitVec 64} (hpc : s.pc = pc)
    (hf : s.fault = none)
    (hc : kernel.code[pc]? = some ⟨none, .int ⟨.div, .int .s 32, false, [some dst],
      [.reg a, .reg b]⟩⟩)
    (hp : plainU pc ⟨none, .int ⟨.div, .int .s 32, false, [some dst], [.reg a, .reg b]⟩⟩ = true)
    (ha : s.regs a = some (.bits 32 x)) (hb : s.regs b = some (b32 n))
    (hd : ∃ q, intDiv .s 32 (r32 x) (r32 (BitVec.ofNat 64 n)) = .ok q) : ¬ LocalUb L g s := by
  obtain ⟨q, hq⟩ := hd
  have hrule : (Op.int ⟨.div, .int .s 32, false, [some dst], [.reg a, .reg b]⟩).rule =
      some .threadInt := rfl
  have he : execLocal L g s (.int ⟨.div, .int .s 32, false, [some dst], [.reg a, .reg b]⟩) =
      .ok (PTX.next (setReg s dst (.bits 32 (intBits 32 q)))) := by
    simp only [execLocal, hrule, execInt, intResult, DType.intLanes?, readBits, readReg, ha, hb,
      b32, bind, Except.bind, pure, Except.pure, DType.width]
    rw [hq]
  have hp' := plainU_plain hp
  simp only [plainAt, Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at hp'
  have hA := execLocalA_plain (L := L) (g := g) (t := s) (hpc ▸ hp'.1) hp'.2
  rintro ⟨⟨f, hout⟩, -⟩
  rw [out_tau hf (hpc ▸ hc) rfl rfl (hA.trans he)] at hout
  cases hout

/-- Local runs from a state of the invariant meet a position at most once. -/
theorem tau_unique {u s0 s : TState} (hu : Inv u)
    (h0 : Relation.ReflTransGen (Tau kernel Assumptions.all L g) u s0)
    (h : Relation.ReflTransGen (Tau kernel Assumptions.all L g) u s) (hpc : s.pc = s0.pc) :
    s = s0 := by
  rcases rtg_tau_total h0 h with h' | h'
  · rcases Relation.ReflTransGen.cases_head h' with rfl | ⟨x, hx, hxs⟩
    · rfl
    · have i0 := tauStar_inv h0 hu
      have := (tau_lt i0 hx).1
      have := tauStar_le hxs (tau_inv i0 hx)
      omega
  · rcases Relation.ReflTransGen.cases_head h' with rfl | ⟨x, hx, hxs⟩
    · rfl
    · have i0 := tauStar_inv h hu
      have := (tau_lt i0 hx).1
      have := tauStar_le hxs (tau_inv i0 hx)
      omega

/-! ## The launch bounds -/

theorem cta_bounds {Q : Params} {m : Mem0} (hp : Pre Q L m) (hg : g < L.threads) :
    ctaX L g < Q.splits ∧ ctaZ L g < Q.b := by
  have hc : g / L.block < L.grid := Nat.div_lt_of_lt_mul (by
    simpa [Launch.threads, Nat.mul_comm] using hg)
  have hs : ∀ k, (L.clusterPlaces k).shape = ⟨1, 1, 1⟩ := by
    intro k
    rw [hp.clusterPlaces, hp.clusterNctaid]
    rfl
  have hcn : g / L.block < L.nclusters := hp.nclusters ▸ hc
  have hco : L.ctaidOf (g / L.block) =
      ⟨g / L.block / (kvHeads * Q.b), g / L.block / Q.b % kvHeads, g / L.block % Q.b⟩ := by
    simp only [Launch.ctaidOf, Launch.placeOf, Launch.clusterCtaidOf,
      Launch.clusterOfCta_unit hs hcn, Launch.rankOfCta_unit hs hcn, hp.clusterPlaces,
      hp.clusterNctaid, hp.gridShape, ClusterPlace.uniform, Dim3.coord]
    simp
  simp only [ctaX, ctaZ, hco]
  refine ⟨Nat.div_lt_of_lt_mul ?_, Nat.mod_lt _ hp.bPos⟩
  simpa [hp.grid, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using hc

/-! ## The request words -/

theorem sub32_ofNat {a b : Nat} (hb : b ≤ a) (h : a - b < 2 ^ 32) :
    sub32 (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = BitVec.ofNat 64 (a - b) := by
  apply BitVec.eq_of_toNat_eq
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hb
  rw [Nat.add_sub_cancel_left] at h ⊢
  simp only [truncBits, BitVec.toNat_ofNat, BitVec.toNat_sub, Nat.reducePow]
  omega

/-- The words past the request's first token, from the launch's words. -/
theorem word_prior {S q0 q1 : Nat} (h01 : q0 ≤ q1) (hl : q1 - q0 ≤ S) (hS : S < 2 ^ 31) :
    word (subValue (b32 S) (subValue (b32 q1) (b32 q0))) = BitVec.ofNat 64 (S - (q1 - q0)) := by
  have e1 : word (subValue (b32 q1) (b32 q0)) = BitVec.ofNat 64 (q1 - q0) := by
    show truncBits 32 (sub32 (truncBits 32 (BitVec.ofNat 64 q1))
      (truncBits 32 (BitVec.ofNat 64 q0))) = _
    simp only [sub32, r32, truncBits_idem]
    rw [show truncBits 32 (truncBits 32 (BitVec.ofNat 64 q1) - truncBits 32 (BitVec.ofNat 64 q0))
      = sub32 (BitVec.ofNat 64 q1) (BitVec.ofNat 64 q0) from rfl, sub32_ofNat h01 (by omega)]
  show truncBits 32 (sub32 (truncBits 32 (BitVec.ofNat 64 S)) (word (subValue (b32 q1) (b32 q0))))
    = _
  rw [e1]
  simp only [sub32, r32, truncBits_idem]
  rw [show truncBits 32 (truncBits 32 (BitVec.ofNat 64 S) - truncBits 32 (BitVec.ofNat 64
      (q1 - q0))) = sub32 (BitVec.ofNat 64 S) (BitVec.ofNat 64 (q1 - q0)) from rfl,
    sub32_ofNat hl (by omega)]

/-! ## The two sites -/

variable {Q : Params} {w : Value} {m : Mem0}

/-- The shape of the third request load: a weak global `ld.b32` into register 612. -/
private theorem ld_shape (ins : Instr)
    (h : ins = ⟨none, .mem ⟨.load, some .global, .weak, none, .int .b 32, 1, .same, false, false,
      ⟨none, none, none, none, none⟩, ⟨.reg 2057 64, 0⟩, [some 612], [], false⟩⟩) :
    ∃ a, ins = ⟨none, .mem a⟩ ∧ a.rule = some .threadAccess ∧ a.locSpace? = some .global ∧
      a.addr.base = .reg 2057 64 ∧ a.kind = .load ∧ a.sem = .weak ∧ a.nc = false ∧
      a.regs = [612] := by
  subst h; exact ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **The division of pc 59 never fails** after the third request load (`Site.ld 2`, pc 41),
when the request words are the launch's. -/
theorem div_ld2 (hp : Pre Q L m) (hg : g < L.threads) {d : D} {t u : TState} {e : Event}
    {ins : Instr} (hs : d.site = .ld 2) (hat : AtD Q L g w d t)
    (hc : kernel.code[41]? = some ins)
    (hf : Fires 41 (eventTmpl Assumptions.all L g t ins.op) e (some u))
    (hfirst : d.first = b32 (Q.qStart (ctaZ L g)))
    (hlast : d.last = b32 (Q.qStart (ctaZ L g + 1)))
    (hv : ∀ a bs, e.kind = .rd a bs → rebuild 3 bs = .ok (b32 (Q.seqK (ctaZ L g))))
    (hu : Inv u) :
    ∀ s, Relation.ReflTransGen (Tau kernel Assumptions.all L g) u s → Inv s →
      (s.pc = 59 ∨ s.pc = 182) → ¬ LocalUb L g s := by
  obtain ⟨hX, hZ⟩ := cta_bounds hp hg
  have hseq := hp.seqRange _ hZ
  have hsp := hp.splitsRange
  obtain ⟨mm, hins, hr, hl, hb, hk, hss, hnc, hregs⟩ :=
    ld_shape Cert.Shard0.instr_load_3 rfl
  obtain rfl := Option.some.inj (hc.symm.trans Cert.Shard0.code_load_3)
  rw [hins] at hf
  obtain ⟨acc, bs, rfl, rfl⟩ := load_fires hr hl hb hk hss hnc hf
  have hv' := hv acc bs rfl
  obtain ⟨site, a, b, c, el, f⟩ := d
  simp only at hs hfirst hlast
  subst hs hfirst hlast
  obtain ⟨R0, hpc, hsub, hacc, hfl, hR, hF, hco, -, h481, -⟩ := hat
  obtain ⟨pc, regs, cf, sub, acc', fault⟩ := t
  obtain rfl : pc = 41 := hpc
  obtain rfl : sub = 0 := hsub
  obtain rfl : acc' = [] := hacc
  obtain rfl : fault = none := hfl
  replace h481 : regs 481 = some (.bits 32 (sub32 (word (b32 (Q.qStart (ctaZ L g + 1))))
      (word (b32 (Q.qStart (ctaZ L g)))))) := by rw [← rLen]; exact h481
  replace hF : ∀ r, r ∉ prologueWrites → regs r = R0 r := hF
  obtain ⟨-, -, -, -, h532, -⟩ := entry_regs (regs := regs) hR hF
  have h478 : regs 478 = some (u32 (ctaX L g)) := (coords_iff.mp hco).1
  rw [hregs, afterLoad_over hv'] at hu ⊢
  obtain ⟨s0, h0, hpc0, hf0, h637, h532'⟩ :=
    run59 (L := L) (g := g) (S := Q.seqK (ctaZ L g)) (cf := cf) h481 h478 h532
      Cert.Paths0.path_entry_7_ok
  intro s hrs his hpc
  rcases hpc with hpc | hpc
  · obtain rfl := tau_unique hu h0 hrs (hpc.trans hpc0.symm)
    refine not_localUb_div hpc0 hf0 code59 (by decide) h637 h532' ?_
    simp only [numer]
    rw [Nat.mod_eq_of_lt (show ctaX L g < 2 ^ 32 by omega),
      show (127 : Int) = ((127 : Nat) : Int) from rfl, addi_ofNat (by omega)]
    exact intDiv_iters_ok hX (by omega) (by omega)
  · have := stay_le code180 (by decide) hrs hu (by simp)
    omega

/-- **The division of pc 182 never fails** after the gate barrier (`Site.bar2`, pc 180), when
the request words are the launch's. -/
theorem div_bar2 (hp : Pre Q L m) (hg : g < L.threads) {d : D} {t u : TState} {e : Event}
    {ins : Instr} (hs : d.site = .bar2) (hat : AtD Q L g w d t)
    (hc : kernel.code[180]? = some ins)
    (hf : Fires 180 (eventTmpl Assumptions.all L g t ins.op) e (some u))
    (hfirst : d.first = b32 (Q.qStart (ctaZ L g)))
    (hlast : d.last = b32 (Q.qStart (ctaZ L g + 1)))
    (hseq : d.seq = b32 (Q.seqK (ctaZ L g)))
    (hu : Inv u) :
    ∀ s, Relation.ReflTransGen (Tau kernel Assumptions.all L g) u s → Inv s →
      (s.pc = 59 ∨ s.pc = 182) → ¬ LocalUb L g s := by
  obtain ⟨hX, hZ⟩ := cta_bounds hp hg
  have hsr := hp.seqRange _ hZ
  have hsp := hp.splitsRange
  have hmono := hp.cuMono _ hZ
  have hql : Q.qStart (ctaZ L g + 1) - Q.qStart (ctaZ L g) ≤ Q.seqK (ctaZ L g) :=
    hp.qLenSeq _ hZ
  obtain rfl := Option.some.inj (hc.symm.trans Cert.Shard0.code_bar_2)
  rw [tmpl_bar_sync_n Cert.Shard0.code_bar_2 Cert.Shard0.code_bar_2
    (readBits_imm (n := 0) (by decide)) (by decide) (readBits_imm (n := 128) (by decide))
    (by decide)] at hf
  obtain rfl := Option.some.inj hf.2
  obtain ⟨site, a, b, c, el, f⟩ := d
  simp only at hs hfirst hlast hseq
  subst hs hfirst hlast hseq
  obtain ⟨R0, hpc, hsub, hacc, hfl, hR, hF, -, hrq, -⟩ := hat
  obtain ⟨pc, regs, cf, sub, acc, fault⟩ := t
  obtain rfl : pc = 180 := hpc
  obtain rfl : sub = 0 := hsub
  obtain rfl : acc = [] := hacc
  obtain rfl : fault = none := hfl
  replace hF : ∀ r, r ∉ prologueWrites → regs r = R0 r := hF
  obtain ⟨-, -, -, -, h532, -⟩ := entry_regs (regs := regs) hR hF
  obtain ⟨-, -, -, -, h484, -, h636, -⟩ := request_iff.mp hrq
  rw [next_over] at hu ⊢
  obtain ⟨s0, h0, hpc0, hf0, h678, h532'⟩ :=
    run182 (L := L) (g := g) (cf := cf) h636 h484 h532 Cert.Paths0.path_entry_20_ok
  intro s hrs his hpc
  rcases hpc with hpc | hpc
  · have := tauStar_le hrs hu
    simp at this
    omega
  · obtain rfl := tau_unique hu h0 hrs (hpc.trans hpc0.symm)
    refine not_localUb_div hpc0 hf0 code182 (by decide) h678 h532' ?_
    simp only [priorV, lenV]
    rw [word_prior hmono hql (by omega), shiftW]
    exact intDiv_iters_ok hX (by omega) (by omega)

end

end PTX.Kernels.InklingRelDecode.Proof.Ref.PrologueStrict

end
end
