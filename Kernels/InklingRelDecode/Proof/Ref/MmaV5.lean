-- SPDX-License-Identifier: Apache-2.0
module

public import Lemmas.V5.Machine
public import Lemmas.V5.Step.Combinators
import Kernels.InklingRelDecode.Proof.Cert.Shard4
import Kernels.InklingRelDecode.Proof.Cert.Paths4
import Tactics.ExecRun
import Lemmas.V5.SiteStep.Sync
import Lemmas.V5.SiteStep.Tma
import Lemmas.V5.SiteStep.Mem
import Tactics.KernelRfl
public import Kernels.InklingRelDecode.Proof.Ref.Dispatch
public import Kernels.InklingRelDecode.Proof.Ref.Mma
public import Kernels.InklingRelDecode.Proof.Ref.MmaV5Exec

public section

/-! # The MMA role as a pure V5 site machine (`Ref/MmaV5.lean`)

`machine R L g` is the MMA warp of `Ref/Mma.lean` as a `.deferred` `V5.SiteMachine` over the
decoded kernel and `Assumptions.all`: its states, successors and invariant are `D`, `next` and
`Inv`, its concrete states `AtD L R` for the register file `R` the dispatch hands over at the role
entry. `stepAt` proves the per-site obligation of every state; `entry_atD` and `exit_dispatch`
are the hand-offs with the dispatch loop (`Ref/DispatchV5.lean`).

The local code between two sites runs through `Reach` (`execPath` over a certified path, or, in
the deferred mode, a state whose next event is UB): the loop's local segments (`seg_toQk`,
`seg_toPv`, `seg_back`, `seg_afterQk`, `seg_enter`) compose into the steps of the event sites. A
path runs on literal
overlay states (`toRegsOver`) by the exact Core results of `Ref/MmaV5Exec.lean` (`mrun`), and the
register equalities of the landing state close by `omega` (`mclose`). The `add.s32` of the TMEM
base word, whose value the role does not know, either fails (UB) or writes some value, which is
the base plus the column whenever the base is a `b32` (`reach_add_val`, recorded as `TmemReg`).
The site proofs hold in either safety mode; `stepFor` proves every step strict when the base word
is a `b32`, the loaded iteration count is a word and the broadcasts deliver words. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Ref.Mma
open PTX PTX.V5 PTX.V5.Core PTX.V5.Cert
open PTX.Kernels.InklingRelDecode.Proof.Cert

noncomputable section

/-! ### Reaching a state of the machine through local steps -/

/-- The registers of `keepRegs` hold `R`. -/
abbrev KeepR (R regs : Nat → Option Value) : Prop := ∀ r ∈ keepRegs, regs r = R r

theorem keep_iff {R regs : Nat → Option Value} : KeepR R regs ↔
    regs 3 = R 3 ∧ regs 462 = R 462 ∧ regs 463 = R 463 ∧ regs 464 = R 464 ∧
    regs 465 = R 465 ∧ regs 466 = R 466 ∧ regs 528 = R 528 ∧ regs 529 = R 529 ∧
    regs 530 = R 530 ∧ regs 531 = R 531 ∧ regs 532 = R 532 ∧ regs 534 = R 534 ∧
    regs 1949 = R 1949 ∧ regs 2020 = R 2020 := by
  unfold KeepR
  rw [keepRegs_eq]
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]

variable {L : Launch} {g : Nat} {R : Nat → Option Value} {mode : SafetyMode}

local notation "MM" => SiteMachine.toMode (machine R L g) mode

/-- From `u`, local steps reach a concrete state of `d`, or (in the deferred mode only) a state
whose next event is UB. -/
def Reach (mode : SafetyMode) (L : Launch) (g : Nat) (R : Nat → Option Value) (u : TState)
    (d : D) : Prop :=
  ∃ t', Relation.ReflTransGen (Tau kernel Assumptions.all L g) u t' ∧
    ((AtD L R d t' ∧ Inv d) ∨
      (mode = .deferred ∧ ∃ f, out kernel Assumptions.all L g t' = .ev (.ub f)))

/-- The words a broadcast delivers are words. -/
@[expose] def ShflTyped (e : Event) : Prop :=
  ∀ a b c y ok, e.kind = .shfl .idx a b c y ok → (wordBits y).isSome

theorem reach_here {u : TState} {d : D} (ha : AtD L R d u) (hi : Inv d) :
    Reach mode L g R u d :=
  ⟨u, .refl, .inl ⟨ha, hi⟩⟩

theorem reach_ub {u : TState} {d : D} {f : Fault} (hm : mode = .deferred)
    (h : out kernel Assumptions.all L g u = .ev (.ub f)) : Reach mode L g R u d :=
  ⟨u, .refl, .inr ⟨hm, f, h⟩⟩

theorem reach_path {p : List (Nat × Instr)} {u u1 : TState} {d : D}
    (ht : checkCodeTable kernel p) (hx : execPath Assumptions.all L g p u = some u1)
    (hr : Reach mode L g R u1 d) : Reach mode L g R u d := by
  obtain ⟨t', h1, h2⟩ := hr
  exact ⟨t', (run_rtg (runPath_generic ht hx)).trans h1, h2⟩

theorem reach_congr {u : TState} {d d' : D} (hr : Reach mode L g R u d)
    (ha : ∀ t, AtD L R d t → AtD L R d' t) (hi : Inv d → Inv d') : Reach mode L g R u d' := by
  obtain ⟨t', h1, h2 | h2⟩ := hr
  · exact ⟨t', h1, .inl ⟨ha _ h2.1, hi h2.2⟩⟩
  · exact ⟨t', h1, .inr h2⟩

theorem checkCodeTable_take {p : List (Nat × Instr)} (k : Nat) (h : checkCodeTable kernel p) :
    checkCodeTable kernel (p.take k) := by
  unfold checkCodeTable at *
  rw [List.map_take, List.map_take, h]

theorem checkCodeTable_drop {p : List (Nat × Instr)} (k : Nat) (h : checkCodeTable kernel p) :
    checkCodeTable kernel (p.drop k) := by
  unfold checkCodeTable at *
  rw [List.map_drop, List.map_drop, h]

/-- A local instruction whose Core step fails: its state's next event is UB. -/
theorem reach_err {pc : Nat} {op : Op} {rest : List (Nat × Instr)} {u : TState} {d : D}
    {f : Fault} (hm : mode = .deferred)
    (ht : checkCodeTable kernel ((pc, ⟨none, op⟩) :: rest)) (hpc : u.pc = pc)
    (hf : u.fault = none) (hrole : InRole u.pc) (hloc : op.isLocal = true)
    (h1 : Assumption.FloatForm.ofOp op = none) (h2 : Assumption.ApproxForm.ofOp op = none)
    (h3 : Assumptions.bf16Exact.localRule L g u op = none)
    (hx : execLocal L g u op = .error f) : Reach mode L g R u d := by
  have hc := codeTable_getElem? ht (List.mem_cons_self ..)
  refine reach_ub (f := f) hm ?_
  unfold out
  simp only [hf, hpc, hc, guardHolds, pure, Except.pure, hloc, ↓reduceIte]
  rw [local_core hrole h1 h2 h3, hx]

/-- `reach_err` from an existential failure. -/
theorem reach_err' {pc : Nat} {op : Op} {rest : List (Nat × Instr)} {u : TState} {d : D}
    (hm : mode = .deferred)
    (ht : checkCodeTable kernel ((pc, ⟨none, op⟩) :: rest)) (hpc : u.pc = pc)
    (hf : u.fault = none) (hrole : InRole u.pc) (hloc : op.isLocal = true)
    (h1 : Assumption.FloatForm.ofOp op = none) (h2 : Assumption.ApproxForm.ofOp op = none)
    (h3 : Assumptions.bf16Exact.localRule L g u op = none)
    (hx : ∃ f, execLocal L g u op = .error f) : Reach mode L g R u d :=
  hx.elim fun _ hx => reach_err hm ht hpc hf hrole hloc h1 h2 h3 hx

/-- An `add.s32` whose result is `val n` whenever the TMEM base word `%r463` is `b32 n`: it fails
(UB, in the deferred mode or when the base is no `b32`) or writes some value `v` with
`v = val n` for every such `n`. -/
theorem reach_add_val {pc dst : Nat} {a b : Opnd} {rest : List (Nat × Instr)} {u : TState}
    {d : D} {val : Nat → Value} (hm : mode = .deferred ∨ ∃ n, u.regs 463 = some (b32 n))
    (ht : checkCodeTable kernel
      ((pc, ⟨none, .int ⟨.add, .int .s 32, false, [some dst], [a, b]⟩⟩) :: rest))
    (hpc : u.pc = pc) (hf : u.fault = none) (hrole : InRole u.pc)
    (hloc : (Op.int ⟨.add, .int .s 32, false, [some dst], [a, b]⟩).isLocal = true)
    (hx : ∀ n, u.regs 463 = some (b32 n) →
      execLocal L g u (.int ⟨.add, .int .s 32, false, [some dst], [a, b]⟩) =
        .ok (PTX.next (setReg u dst (val n))))
    (hk : ∀ v, (∀ n, u.regs 463 = some (b32 n) → v = val n) →
      Reach mode L g R (PTX.next (setReg u dst v)) d) :
    Reach mode L g R u d := by
  have hc := codeTable_getElem? ht (List.mem_cons_self ..)
  rcases ex_add_any (L := L) (g := g) (t := u) (d := dst) (a := a) (b := b) with
    ⟨f, hx'⟩ | ⟨v, hx'⟩
  · refine reach_err (hm.resolve_right fun ⟨n, hn⟩ => ?_) ht hpc hf hrole hloc rfl rfl rfl hx'
    rw [hx n hn] at hx'
    cases hx'
  · refine reach_path (p := [(pc, _)]) (Step.checkCodeTable_cons hc Step.checkCodeTable_nil) ?_
      (hk v fun n hn => ?_)
    · refine execPath_step hpc (execInstr_unguarded hf hloc ?_) rfl
      rw [local_core hrole rfl rfl rfl, hx']
    · have e := (hx n hn).symm.trans hx'
      injection e with e
      have := congrArg (fun s : TState => s.regs dst) e
      simpa [PTX.next, setReg] using this.symm

/-- A TMEM column word from its value at each `b32` base word. -/
theorem tmemReg_of {x : Option Value} {v : Value} {c : Nat}
    (h : ∀ a, x = some (b32 a) → v = b32 ((a + c) % 2 ^ 32)) : TmemReg x (some v) c :=
  fun a ha => congrArg some (h a ha)

/-! ### The instruction indices of the MMA families -/

theorem qkPc_0 : qkPc 0 = 2483 := rfl
theorem qkPc_1 : qkPc 1 = 2486 := rfl
theorem qkPc_2 : qkPc 2 = 2488 := rfl
theorem qkPc_3 : qkPc 3 = 2490 := rfl
theorem qkPc_4 : qkPc 4 = 2492 := rfl
theorem qkPc_5 : qkPc 5 = 2494 := rfl
theorem qkPc_6 : qkPc 6 = 2496 := rfl
theorem qkPc_7 : qkPc 7 = 2498 := rfl
theorem pvPc_0 : pvPc 0 = 2530 := rfl
theorem pvPc_1 : pvPc 1 = 2533 := rfl
theorem pvPc_2 : pvPc 2 = 2535 := rfl
theorem pvPc_3 : pvPc 3 = 2537 := rfl
theorem pvPc_4 : pvPc 4 = 2539 := rfl
theorem pvPc_5 : pvPc 5 = 2541 := rfl
theorem pvPc_6 : pvPc 6 = 2543 := rfl
theorem pvPc_7 : pvPc 7 = 2545 := rfl
theorem fin8_0 : (((0 : Fin 8)) : Nat) = 0 := rfl
theorem fin8_1 : (((1 : Fin 8)) : Nat) = 1 := rfl
theorem fin8_2 : (((2 : Fin 8)) : Nat) = 2 := rfl
theorem fin8_3 : (((3 : Fin 8)) : Nat) = 3 := rfl
theorem fin8_4 : (((4 : Fin 8)) : Nat) = 4 := rfl
theorem fin8_5 : (((5 : Fin 8)) : Nat) = 5 := rfl
theorem fin8_6 : (((6 : Fin 8)) : Nat) = 6 := rfl
theorem fin8_7 : (((7 : Fin 8)) : Nat) = 7 := rfl

/-- The next instruction index of a site, as a literal. -/
local macro "pcn" : tactic =>
  `(tactic| (
    simp only [Site.pc, qkPc_0, qkPc_1, qkPc_2, qkPc_3, qkPc_4, qkPc_5, qkPc_6, qkPc_7, pvPc_0,
      pvPc_1, pvPc_2, pvPc_3, pvPc_4, pvPc_5, pvPc_6, pvPc_7, Nat.reduceAdd]
    try rfl))

/-! ### The path runner -/

attribute [local irreducible] execLocal

/-- Read a register of an overlay state. -/
local macro "mread" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| (
    simp only [PTX.V5.Tactics.reduceToRegsOver, $ts,*]
    try rfl))

/-- Read a predicate register of an overlay state and decide its value. -/
local macro "mpred" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| (
    simp only [PTX.V5.Tactics.reduceToRegsOver, Option.some.injEq, Value.pred.injEq,
      decide_eq_true_eq, decide_eq_false_iff_not, Bool.not_true, Bool.not_false, $ts,*]
    first | done | omega))

/-- One local instruction of the role by its exact Core result. -/
local macro "mex" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| first
    | exact ex_add_ri (by mread [$ts,*])
    | exact ex_add_rm1 (by mread [$ts,*])
    | exact ex_add_rr (by mread [$ts,*]) (by mread [$ts,*])
    | exact ex_sub_rr (by mread [$ts,*]) (by mread [$ts,*])
    | exact ex_mul_lo_98304 (by mread [$ts,*])
    | exact ex_mul_lo_24 (by mread [$ts,*])
    | exact ex_mul_hi_third (by mread [$ts,*])
    | exact ex_shr_r1 (by mread [$ts,*])
    | exact ex_mad_m24 (by mread [$ts,*]) (by mread [$ts,*])
    | exact ex_and_r1 (by mread [$ts,*])
    | exact ex_shl_r3 (by mread [$ts,*])
    | exact ex_shl_r7 (by mread [$ts,*])
    | exact ex_bfe (by mread [$ts,*]) (by decide)
    | exact ex_cvt_u64 (by mread [$ts,*])
    | exact ex_or64_lo (by mread [$ts,*]) (by omega) (by decide) (by decide)
    | exact ex_or64 (by mread [$ts,*])
    | exact ex_add64 (by mread [$ts,*])
    | exact ex_mov_imm (by decide)
    | exact ex_mov_m1
    | exact ex_mov_reg (by mread [$ts,*])
    | exact ex_mov_pred
    | exact ex_mov_smem
    | exact ex_setp_ne_rr (by mread [$ts,*]) (by mread [$ts,*])
    | exact ex_setp_eq_ri (by mread [$ts,*]) (by decide)
    | exact ex_setp_ne_ri (by mread [$ts,*]) (by decide)
    | exact ex_setp_gt_word (by mread [$ts,*]) (by assumption)
    | exact ex_setp_ge_word (by mread [$ts,*]) (by mread [$ts,*]) (by assumption)
        (by omega) (by omega)
    | exact ex_add_word1 (by mread [$ts,*]) (by assumption)
    | exact ex_setp_ne7_word (by mread [$ts,*]) (by assumption)
    | exact PTX.V5.Cert.execLocal_bra)

/-- One step of a certified path from an overlay state. -/
local macro "mstep" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| (
    apply PTX.V5.Cert.execPath_step rfl
    · first
      | (apply PTX.V5.Cert.execInstr_guarded_skip_mk
         mpred [$ts,*])
      | (apply PTX.V5.Cert.execInstr_guarded_take rfl (by mpred [$ts,*]) rfl
         rw [local_core (by constructor <;> (dsimp only [Site.pc]; omega)) rfl rfl rfl]
         exact PTX.V5.Cert.execLocal_bra)
      | (apply PTX.V5.Cert.execInstr_unguarded rfl rfl
         rw [local_core (by constructor <;> (dsimp only [Site.pc]; omega)) rfl rfl rfl]
         mex [$ts,*])
    try simp only [setReg_mk_toRegsOver, next_mk, skip_mk, PTX.V5.Tactics.reduceInsReg,
      Site.pc, Nat.reduceAdd]))

/-- Run a whole certified path from an overlay state. -/
local macro "mrun" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| (
    repeat mstep [$ts,*]
    rfl))

/-- The multiply-high by `0xAAAAAAAB` and the shift by one: the quotient by 3. -/
theorem mulhi_third (x : Nat) :
    x % 4294967296 * 2863311531 / 4294967296 % 4294967296 / 2 = x % 4294967296 / 3 := by
  have hy : x % 4294967296 < 4294967296 := Nat.mod_lt _ (by decide)
  generalize x % 4294967296 = y at hy ⊢
  have h1 := Nat.div_mul_le_self (y * 2863311531) 4294967296
  have h2 := Nat.lt_div_mul_add (a := y * 2863311531) (b := 4294967296) (by decide)
  generalize y * 2863311531 / 4294967296 = q at h1 h2 ⊢
  have hq3 : q < 4294967296 := by omega
  rw [Nat.mod_eq_of_lt hq3]
  omega

theorem keep_eq {t : TState} : Keep R t = KeepR R t.regs := rfl

/-- The register equalities of a concrete state, from an overlay state. -/
local macro "mclose" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| (
    simp only [AtD, keep_eq, keep_iff, SiteRegs, LoopRegs, KvRegs, PRegs, regSmem_eq, regTmem_eq,
      regWarpWord_eq, regNum_eq, regNumP1_eq, regIter_eq, regKvCur_eq, regPvCur_eq, regVCur_eq,
      regPrev_eq, regKCur_eq, regRing_eq, regKvBar_eq, regKvPar_eq, regQkSkip_eq, regKBase_eq,
      regSReady_eq, regQkElect_eq, regKDesc_eq, regPvPar_eq, regSmemPv_eq, regPBar_eq,
      regPPar_eq, regPvSkip_eq, regKvEmpty_eq, regVBase_eq, regPvAcc_eq, regPvElect_eq,
      regVDesc_eq, regODone_eq, regFinElect_eq, regOFinal_eq, Site.pc, QRegs, desc, vdesc, qLo,
      kLo, vLo, Nat.reduceEqDiff,
      PTX.V5.Tactics.reduceToRegsOver, Option.some.injEq, Value.pred.injEq, mulhi_third, D.limit,
      Nat.reducePow, beq_self_eq_true, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two,
      Nat.reduceAdd, Nat.reduceMul, Nat.reduceLT, true_implies, implies_true, ↓reduceIte,
      true_and, and_true, qkPc_0, qkPc_1, qkPc_2, qkPc_3, qkPc_4, qkPc_5, qkPc_6, qkPc_7, pvPc_0,
      pvPc_1, pvPc_2, pvPc_3, pvPc_4, pvPc_5, pvPc_6, pvPc_7, fin8_0, fin8_1, fin8_2, fin8_3,
      fin8_4, fin8_5, fin8_6, fin8_7, $ts,*]
    and_intros
    all_goals first
      | (refine congrArg b64 ?_; omega)
      | with_reducible rfl
      | (simp only [decide_eq_false_iff_not, decide_eq_true_eq]; omega)
      | (rw [decide_eq_decide]; constructor <;> intro <;> omega)
      | (refine congrArg b32 ?_; omega)))

set_option hygiene false in
/-- Open an overlay start state: literal fields, the kept registers `k1` to `k14`. -/
local macro "seg_open" : tactic =>
  `(tactic| (
    obtain ⟨pc, regs, cf, sub, acc, fault⟩ := u
    dsimp only at hpc hs ha hf hK hsm
    subst hpc hs ha hf
    obtain ⟨k1, k2, k3, k4, k5, k6, k7, k8, k9, k10, k11, k12, k13, k14⟩ := keep_iff.mp hK
    have hsmR : R 534 = some (b32 L.sharedBase) := k12 ▸ hsm))

set_option hygiene false in
/-- Open the loop registers `hl : LoopRegs L d _`. -/
local macro "loop_open" : tactic =>
  `(tactic| (
    simp only [LoopRegs, QRegs, regNum_eq, regNumP1_eq, regIter_eq, regKvCur_eq, regPvCur_eq,
      regKCur_eq, regVCur_eq, regPrev_eq, regTmem_eq] at hl
    obtain ⟨hw, h471, h472, h1911, h1910, h1908, h1909, h1906, h1907,
      ⟨q1, q2, q3, q4, q5, q6, q7, q8⟩, h564⟩ := hl
    rw [k3] at h564
    have hlim : d.limit < 2 ^ 32 := low_lt _
    have hlw : d.limit = low d.word := rfl))

set_option hygiene false in
/-- `mclose` with the facts of `seg_open` and `loop_open`. -/
local macro "lclose" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| mclose [k1, k2, k3, k4, k5, k6, k7, k8, k9, k10, k11, k12, k13, k14, hsm, hsmR,
    hw, h471, h472, h1911, h1910, h1908, h1909, h1906, h1907, q1, q2, q3, q4, q5, q6, q7, q8,
    h564, $ts,*])

/-! ### Local segments of the loop -/

section Segments
open Paths4

variable {d : D}

/-- The `kv_ready` registers of iteration `d.i` (2457 to 2460), then the `qkBar` site. -/
theorem seg_toQk {u : TState} (hpc : u.pc = 2457) (hs : u.sub = 0) (ha : u.acc = [])
    (hf : u.fault = none) (hK : KeepR R u.regs) (hsm : u.regs 534 = some (b32 L.sharedBase))
    (hl : LoopRegs L d u) (hi : d.i < d.limit) (hn : d.limit ≤ 2147483646)
    (hsb : L.sharedBase + 213340 ≤ 2 ^ 18) :
    Reach mode L g R u {d with site := .qkBar} := by
  seg_open
  loop_open
  refine reach_path (u1 := ?u1) path_entry_306_ok ?run (reach_here ?atd ⟨hi, hn⟩)
  case run =>
    show execPath _ _ _ _ ⟨2457, toRegsOver [] regs, cf, 0, [], none⟩ = _
    dsimp only [path_entry_306]
    mrun [h1911, h1910]
  case atd => lclose []

/-- The `p_ready` registers of iteration `d.i` (2502 to 2508), then the `pvBar` site. -/
theorem seg_toPv {u : TState} (hpc : u.pc = 2502) (hs : u.sub = 0) (ha : u.acc = [])
    (hf : u.fault = none) (hK : KeepR R u.regs) (hsm : u.regs 534 = some (b32 L.sharedBase))
    (hl : LoopRegs L d u) (hi0 : 0 < d.i) (hi : d.i ≤ d.limit) (hn : d.limit ≤ 2147483646)
    (hsb : L.sharedBase + 213340 ≤ 2 ^ 18) :
    Reach mode L g R u {d with site := .pvBar} := by
  seg_open
  loop_open
  refine reach_path (u1 := ?u1) path_entry_320_ok ?run (reach_here ?atd ⟨hi0, hi, hn⟩)
  case run =>
    show execPath _ _ _ _ ⟨2502, toRegsOver [] regs, cf, 0, [], none⟩ = _
    dsimp only [path_entry_320]
    mstep [h1911, hsm]
    mstep [h1911, hsm]
    mstep [h1911, hsm]
    mstep [h1911, hsm]
    mstep [h1911, hsm]
    mstep [h1911, hsm]
    mstep [h1911, hsm]
    rfl
  case atd => lclose []

/-- The loop increment (2447 to 2454) and the loop head: `iterNext d`. -/
theorem seg_back {u : TState} (hpc : u.pc = 2447) (hs : u.sub = 0) (ha : u.acc = [])
    (hf : u.fault = none) (hK : KeepR R u.regs) (hsm : u.regs 534 = some (b32 L.sharedBase))
    (hl : LoopRegs L d u) (hi : d.i ≤ d.limit) (hn : d.limit ≤ 2147483646)
    (hsb : L.sharedBase + 213340 ≤ 2 ^ 18) :
    Reach mode L g R u (iterNext d) := by
  seg_open
  loop_open
  by_cases hin : d.i = d.limit
  · have e : iterNext d = {d with i := d.i + 1, site := .finBar} := by simp [iterNext, hin]
    rw [e]
    refine reach_path (u1 := ?u1) path_entry_304_ok ?run (reach_here ?atd trivial)
    case run =>
      show execPath _ _ _ _ ⟨2447, toRegsOver [] regs, cf, 0, [], none⟩ = _
      dsimp only [path_entry_304]
      mrun [h1911, h1910, h1909, h1908, h1907, h1906, h472]
    case atd => lclose []
  by_cases hlast : d.i + 1 < d.limit
  · have e : iterNext d = {({d with i := d.i + 1} : D) with site := .qkBar} := by
      simp [iterNext, hin, hlast]
    rw [e]
    refine reach_path (u1 := ?u2)
      (Step.checkCodeTable_append path_entry_304_ok path_entry_305_ok) ?run2 ?next2
    case run2 =>
      show execPath _ _ _ _ ⟨2447, toRegsOver [] regs, cf, 0, [], none⟩ = _
      dsimp only [path_entry_304, path_entry_305, List.cons_append, List.nil_append]
      mrun [h1911, h1910, h1909, h1908, h1907, h1906, h472, h471]
    case next2 =>
      exact seg_toQk rfl rfl rfl rfl (by lclose []) (by lclose []) (by lclose [])
        (by simp only [D.limit]; omega) (by simp only [D.limit]; omega) hsb
  · have e : iterNext d = {({d with i := d.i + 1} : D) with site := .pvBar} := by
      simp [iterNext, hin, hlast]
    rw [e]
    refine reach_path (u1 := ?u3)
      (Step.checkCodeTable_append path_entry_304_ok
        (Step.checkCodeTable_append path_entry_305_ok path_entry_319_ok)) ?run3 ?next3
    case run3 =>
      show execPath _ _ _ _ ⟨2447, toRegsOver [] regs, cf, 0, [], none⟩ = _
      dsimp only [path_entry_304, path_entry_305, path_entry_319, List.cons_append,
        List.nil_append]
      mrun [h1911, h1910, h1909, h1908, h1907, h1906, h472, h471]
    case next3 =>
      exact seg_toPv rfl rfl rfl rfl (by lclose []) (by lclose []) (by lclose []) (Nat.succ_pos _)
        (by simp only [D.limit]; omega) (by simp only [D.limit]; omega) hsb

/-- The test of the first iteration (2500, 2501) after the QK half: `afterQk d`. -/
theorem seg_afterQk {u : TState} (hpc : u.pc = 2500) (hs : u.sub = 0) (ha : u.acc = [])
    (hf : u.fault = none) (hK : KeepR R u.regs) (hsm : u.regs 534 = some (b32 L.sharedBase))
    (hl : LoopRegs L d u) (hi : d.i < d.limit) (hn : d.limit ≤ 2147483646)
    (hsb : L.sharedBase + 213340 ≤ 2 ^ 18) :
    Reach mode L g R u (afterQk d) := by
  seg_open
  loop_open
  by_cases h0 : d.i = 0
  · have e : afterQk d = iterNext d := by simp [afterQk, h0]
    rw [e]
    refine reach_path (u1 := ?u1) path_entry_319_ok ?run ?next
    case run =>
      show execPath _ _ _ _ ⟨2500, toRegsOver [] regs, cf, 0, [], none⟩ = _
      dsimp only [path_entry_319]
      mrun [h1911]
    case next =>
      exact seg_back rfl rfl rfl rfl (by lclose []) (by lclose []) (by lclose []) (by omega) hn
        hsb
  · have e : afterQk d = {d with site := .pvBar} := by simp [afterQk, h0]
    rw [e]
    refine reach_path (u1 := ?u2) path_entry_319_ok ?run2 ?next2
    case run2 =>
      show execPath _ _ _ _ ⟨2500, toRegsOver [] regs, cf, 0, [], none⟩ = _
      dsimp only [path_entry_319]
      mrun [h1911]
    case next2 =>
      exact seg_toPv rfl rfl rfl rfl (by lclose []) (by lclose []) (by lclose [])
        (by omega) (by omega) hn hsb

/-- The limit checks and the loop setup (2425 to 2446), then the loop head with `i = 0`. -/
theorem seg_enter {u : TState} (hpc : u.pc = 2425) (hs : u.sub = 0) (ha : u.acc = [])
    (hf : u.fault = none) (hK : KeepR R u.regs) (hsm : u.regs 534 = some (b32 L.sharedBase))
    (h471 : u.regs 471 = some d.word) (hi0 : d.i = 0) (hsb : L.sharedBase + 213340 ≤ 2 ^ 18)
    (hw0 : mode = .deferred ∨ (wordBits d.word).isSome)
    (h463 : mode = .deferred ∨ ∃ n, R 463 = some (b32 n)) :
    Reach mode L g R u {d with site := startSite d.limit} := by
  seg_open
  dsimp only at h471
  have hlim : d.limit < 2 ^ 32 := low_lt _
  have hlw : d.limit = low d.word := rfl
  cases hw' : wordBits d.word with
  | none =>
    obtain ⟨f, hx⟩ := ex_setp_gt_word_err (L := L) (g := g)
      (t := ⟨2425, regs, cf, 0, [], none⟩) (p := 6) h471 hw'
    exact reach_err (hw0.resolve_right (by simp [hw'])) path_entry_302_ok rfl rfl
      (by constructor <;> (dsimp only; omega)) rfl rfl rfl rfl hx
  | some x =>
  have hw : (wordBits d.word).isSome = true := by simp [hw']
  by_cases hbig : 2147483646 < d.limit
  · have e : startSite d.limit = .finBar := by simp [startSite, hbig]
    rw [e]
    refine reach_path (u1 := ?u1) path_entry_302_ok ?run (reach_here ?atd trivial)
    case run =>
      show execPath _ _ _ _ ⟨2425, toRegsOver [] regs, cf, 0, [], none⟩ = _
      dsimp only [path_entry_302]
      mrun [h471]
    case atd => mclose [k1, k2, k3, k4, k5, k6, k7, k8, k9, k10, k11, k12, k13, k14, hsm, hsmR]
  refine reach_path (u1 := ?u2) path_entry_302_ok ?run2 ?next2
  case run2 =>
    show execPath _ _ _ _ ⟨2425, toRegsOver [] regs, cf, 0, [], none⟩ = _
    dsimp only [path_entry_302]
    mrun [h471]
  case next2 =>
  refine reach_add_val (h463.imp id fun ⟨n, hn⟩ => ⟨n, by
      simp only [PTX.V5.Tactics.reduceToRegsOver]; rw [k3]; exact hn⟩)
    path_entry_303_ok rfl rfl (by constructor <;> (dsimp only; omega)) rfl
    (fun n hn => ex_add_ri hn) (fun v hv => ?_)
  have h564 : TmemReg (R 463) (some v) 256 := tmemReg_of fun n hn =>
    hv n (by simp only [PTX.V5.Tactics.reduceToRegsOver]; rw [k3]; exact hn)
  simp only [setReg_mk_toRegsOver, next_mk, PTX.V5.Tactics.reduceInsReg, Nat.reduceAdd]
  refine reach_path (u1 := ?u3) (checkCodeTable_drop 1 path_entry_303_ok) ?run3 ?next3
  case run3 =>
    dsimp only [path_entry_303, List.drop]
    mrun [h471, hsm]
  case next3 =>
  by_cases hz : d.limit = 0
  · have e : startSite d.limit = .finBar := by simp [startSite, hz]
    rw [e]
    refine reach_path (u1 := ?u4)
      (Step.checkCodeTable_append path_entry_305_ok path_entry_319_ok) ?run4 ?next4
    case run4 =>
      dsimp only [path_entry_305, path_entry_319, List.cons_append, List.nil_append]
      mrun [h471]
    case next4 =>
      refine reach_congr (seg_back (d := d) rfl rfl rfl rfl
        (by mclose [k1, k2, k3, k4, k5, k6, k7, k8, k9, k10, k11, k12, k13, k14, hsm, hsmR])
        (by mclose [hsm]) (by mclose [hsm, h471, hw, k3, h564]) (by omega) (by omega) hsb)
        (fun t h => ?_) (fun _ => trivial)
      simp only [iterNext, hi0, hz, ↓reduceIte] at h
      exact h
  · have e : startSite d.limit = .qkBar := by simp [startSite, hz, hbig]
    rw [e]
    refine reach_path (u1 := ?u5) path_entry_305_ok ?run5 ?next5
    case run5 =>
      dsimp only [path_entry_305]
      mrun [h471]
    case next5 =>
      exact seg_toQk rfl rfl rfl rfl
        (by mclose [k1, k2, k3, k4, k5, k6, k7, k8, k9, k10, k11, k12, k13, k14, hsm, hsmR])
        (by mclose [hsm]) (by mclose [hsm, h471, hw, k3, h564]) (by omega) (by omega) hsb

end Segments

/-- A state that `Reach` lands at is a `Good` state of the machine in its mode. -/
theorem good_of_reach {d : D} {t : TState}
    (h : (AtD L R d t ∧ Inv d) ∨
      (mode = .deferred ∧ ∃ f, out kernel Assumptions.all L g t = .ev (.ub f))) :
    (MM).Good (some d) t := by
  cases mode with
  | inline =>
    rcases h with h | ⟨h, -⟩
    · exact h
    · cases h
  | deferred =>
    rcases h with h | ⟨-, h⟩
    · exact .inl h
    · exact .inr h

/-- The obligation of site `d` (instruction `ins`) for the event `e`, from the literal overlay
state of a concrete state. -/
def GoFor (mode : SafetyMode) (L : Launch) (g : Nat) (R : Nat → Option Value) (d : D)
    (ins : Instr) (e : Event) : Prop :=
  ∀ {regs : Nat → Option Value} {cf : Option Bool} {u : TState},
    AtD L R d ⟨Site.pc d.site, toRegsOver [] regs, cf, 0, [], none⟩ → Inv d →
    Fires (Site.pc d.site)
      (eventTmpl Assumptions.all L g ⟨Site.pc d.site, toRegsOver [] regs, cf, 0, [], none⟩
        ins.op) e (some u) →
    next L g d e = some none ∨ (∃ d', next L g d e = some (some d') ∧ Reach mode L g R u d') ∨
      (next L g d e = none ∧
        Core.Machine.Dead (K := kernel) (A := Assumptions.all) (L := L) (g := g) u)

/-- **Strict site step from an inline `Reach`** for one event. -/
theorem stepFor_go {d : D} {ins : Instr} {e : Event}
    (hcode : kernel.code[Site.pc d.site]? = some ins) (hstep : GoFor .inline L g R d ins e) :
    (machine R L g).StepFor d e := by
  intro t u ins' ha hi hc hf
  obtain rfl : ins' = ins := Option.some.inj (hc.symm.trans hcode)
  obtain ⟨pc, regs, cf, sub, acc, fault⟩ := t
  have ha' := ha
  obtain ⟨hpc, hs, hac, hft, -⟩ := ha'
  dsimp only at hpc hs hac hft
  subst hpc hs hac hft
  rcases hstep (regs := regs) ha hi hf with hn | ⟨d', hn, t', hr, hg | ⟨hm, -⟩⟩ | hd
  · exact .inl (.inl hn)
  · exact .inl (.inr ⟨d', t', hn, hr, hg⟩)
  · cases hm
  · exact .inr hd

/-- **Site step from `Reach`**: every continuing firing of the site's event, from the literal
overlay state of a concrete state, has a successor that the local steps reach. -/
theorem stepAt_go {d : D} {ins : Instr} (hcode : kernel.code[Site.pc d.site]? = some ins)
    (hloc : ins.op.isLocal = false)
    (hguard : ∀ t, AtD L R d t → Inv d → guardHolds t ins.guard = .ok true)
    (hstep : ∀ {regs : Nat → Option Value} {cf : Option Bool} {e : Event} {u : TState},
      AtD L R d ⟨Site.pc d.site, toRegsOver [] regs, cf, 0, [], none⟩ → Inv d →
      Fires (Site.pc d.site)
        (eventTmpl Assumptions.all L g ⟨Site.pc d.site, toRegsOver [] regs, cf, 0, [],
        none⟩ ins.op) e (some u) →
      next L g d e = some none ∨ (∃ d', next L g d e = some (some d') ∧ Reach mode L g R u d') ∨
        (next L g d e = none ∧
          Core.Machine.Dead (K := kernel) (A := Assumptions.all) (L := L) (g := g) u)) :
    (MM).StepAt d where
  site hi := ⟨ins, hcode, hloc, fun t ha => hguard t ha hi⟩
  step := by
    intro t e u ins' ha hi hc hf
    obtain rfl : ins' = ins := Option.some.inj (hc.symm.trans hcode)
    obtain ⟨pc, regs, cf, sub, acc, fault⟩ := t
    have ha' := ha
    obtain ⟨hpc, hs, hac, hft, -⟩ := ha'
    dsimp only at hpc hs hac hft
    subst hpc hs hac hft
    rcases hstep (regs := regs) ha hi hf with hn | ⟨d', hn, t', hr, hg⟩ | hd
    · exact .inl (.inl hn)
    · exact .inl (.inr ⟨d', t', hn, hr, good_of_reach hg⟩)
    · exact .inr hd

/-- A site whose firings all continue at the next instruction, landing at `d'`. -/
theorem stepAt_adv {d d' : D} {ins : Instr} (hcode : kernel.code[Site.pc d.site]? = some ins)
    (hloc : ins.op.isLocal = false)
    (hguard : ∀ t, AtD L R d t → Inv d → guardHolds t ins.guard = .ok true)
    (hfire : ∀ {t e u},
      Fires (Site.pc d.site) (eventTmpl Assumptions.all L g t ins.op) e (some u) →
      u = PTX.next t)
    (hn : ∀ e, next L g d e = some (some d')) {n : Nat} (hn1 : (Site.pc d.site) + 1 = n)
    (hr : ∀ {regs : Nat → Option Value} {cf : Option Bool},
      AtD L R d ⟨Site.pc d.site, toRegsOver [] regs, cf, 0, [], none⟩ → Inv d →
      Reach mode L g R ⟨n, toRegsOver [] regs, cf, 0, [], none⟩ d') :
    (MM).StepAt d :=
  stepAt_go hcode hloc hguard fun ha hi hf => by
    obtain rfl := hfire hf
    subst hn1
    exact .inr (.inl ⟨d', hn _, hr ha hi⟩)

/-- An unguarded instruction. -/
theorem guard_none {d : D} : ∀ t, AtD L R d t → Inv d → guardHolds t none = .ok true :=
  fun _ _ _ => rfl

/-- A concrete state of `d` at the next pc with the same registers is one of `d'`. -/
theorem atD_step {d d' : D} {regs : Nat → Option Value} {cf : Option Bool} {n : Nat}
    (h : AtD L R d ⟨Site.pc d.site, toRegsOver [] regs, cf, 0, [], none⟩)
    (hpc : Site.pc d'.site = n)
    (hr : SiteRegs L d ⟨Site.pc d.site, toRegsOver [] regs, cf, 0, [], none⟩ →
      SiteRegs L d' ⟨n, toRegsOver [] regs, cf, 0, [], none⟩) :
    AtD L R d' ⟨n, toRegsOver [] regs, cf, 0, [], none⟩ :=
  ⟨hpc.symm, rfl, rfl, rfl, h.2.2.2.2.1, h.2.2.2.2.2.1, hr h.2.2.2.2.2.2⟩

theorem guard_true {t : TState} {p : Nat} (h : t.regs p = some (.pred true)) :
    guardHolds t (some (p, false)) = .ok true := by
  simp [guardHolds, readReg, h, bind, Except.bind, pure, Except.pure]

set_option hygiene false in
/-- Open a concrete state `h : AtD L R d ⟨_, toRegsOver [] regs, _⟩` whose site registers are
`True`: the kept registers `k1` to `k14`, `hsm`, `hsmR`. -/
local macro "at_open0" : tactic =>
  `(tactic| (
    simp only [AtD, keep_eq, keep_iff, SiteRegs, Site.pc, regSmem_eq,
      PTX.V5.Tactics.reduceToRegsOver, true_and, and_true] at h
    obtain ⟨⟨k1, k2, k3, k4, k5, k6, k7, k8, k9, k10, k11, k12, k13, k14⟩, hsm⟩ := h
    have hsmR : R 534 = some (b32 L.sharedBase) := k12 ▸ hsm))

set_option hygiene false in
/-- Open a concrete state: the kept registers, `hsm`, `hsmR` and the site registers `hr`. -/
local macro "at_open" : tactic =>
  `(tactic| (
    simp only [AtD, keep_eq, keep_iff, SiteRegs, Site.pc, LoopRegs, KvRegs, PRegs,
      regNum_eq, regNumP1_eq, regIter_eq, regKvCur_eq, regPvCur_eq, regKCur_eq, regVCur_eq,
      regPrev_eq, regRing_eq, regKvBar_eq, regKvPar_eq, regQkSkip_eq, regKBase_eq, regSReady_eq,
      regQkElect_eq, regKDesc_eq, regPvPar_eq, regSmemPv_eq, regPBar_eq, regPPar_eq,
      regPvSkip_eq, regKvEmpty_eq, regVBase_eq, regPvElect_eq, regVDesc_eq, regODone_eq,
      regFinElect_eq, regOFinal_eq, regSmem_eq, regTmem_eq, regPvAcc_eq, QRegs,
      PTX.V5.Tactics.reduceToRegsOver, Nat.reduceEqDiff, ↓reduceIte, Nat.reduceMul,
      Nat.reduceAdd, Nat.reduceLT, true_implies, true_and, qkPc_0, qkPc_1, qkPc_2, qkPc_3, qkPc_4,
      qkPc_5, qkPc_6, qkPc_7, pvPc_0, pvPc_1, pvPc_2, pvPc_3, pvPc_4, pvPc_5, pvPc_6, pvPc_7,
      fin8_0, fin8_1, fin8_2, fin8_3, fin8_4, fin8_5, fin8_6, fin8_7] at h
    obtain ⟨⟨k1, k2, k3, k4, k5, k6, k7, k8, k9, k10, k11, k12, k13, k14⟩, hsm, hr⟩ := h
    have hsmR : R 534 = some (b32 L.sharedBase) := k12 ▸ hsm))

set_option hygiene false in
/-- The loop registers of `hr` (first component). -/
local macro "hr_loop" : tactic =>
  `(tactic| (
    obtain ⟨⟨hw, h471, h472, h1911, h1910, h1908, h1909, h1906, h1907,
      ⟨q1, q2, q3, q4, q5, q6, q7, q8⟩, h564⟩, hr⟩ := hr
    rw [k3] at h564
    have hlim : low w < 2 ^ 32 := low_lt _))

section Steps
open Shard4 Paths4

variable {i : Nat} {w : Value}

theorem setMaxReg_step : (MM).StepAt ⟨.setMaxReg, i, w⟩ :=
  stepAt_adv (d' := ⟨.ldNum, i, w⟩) code_setMaxReg_7 rfl guard_none
    (fun hf => by
      obtain ⟨_, -, hu⟩ := site_set_max_reg (A := Assumptions.all) code_setMaxReg_7
        code_setMaxReg_7 (by decide) hf
      exact Option.some.inj hu)
    (fun _ => rfl) (by pcn) (fun h hi => reach_here (atD_step h rfl (fun _ => trivial)) hi)

theorem qkBar_step : (MM).StepAt ⟨.qkBar, i, w⟩ :=
  stepAt_adv (d' := ⟨.kvWait, i, w⟩) code_bar_36 rfl guard_none (fun hf => fires_warpBar hf)
    (fun _ => rfl) (by pcn) (fun h hi => reach_here (atD_step h rfl id) hi)

theorem pvBar_step : (MM).StepAt ⟨.pvBar, i, w⟩ :=
  stepAt_adv (d' := ⟨.pWait, i, w⟩) code_bar_38 rfl guard_none (fun hf => fires_warpBar hf)
    (fun _ => rfl) (by pcn) (fun h hi => reach_here (atD_step h rfl id) hi)

theorem finBar_step : (MM).StepAt ⟨.finBar, i, w⟩ :=
  stepAt_adv (d' := ⟨.finElect, i, w⟩) code_bar_40 rfl guard_none (fun hf => fires_warpBar hf)
    (fun _ => rfl) (by pcn) (fun h hi => reach_here (atD_step h rfl id) hi)

theorem bar1_step : (MM).StepAt ⟨.bar1, i, w⟩ :=
  stepAt_adv (d' := ⟨.setMaxRegInc, i, w⟩) code_bar_41 rfl guard_none
    (fun hf => fires_async_next (op := instr_bar_41.op) trivial hf)
    (fun _ => rfl) (by pcn) (fun h hi => reach_here (atD_step h rfl id) hi)

theorem setMaxRegInc_step : (MM).StepAt ⟨.setMaxRegInc, i, w⟩ :=
  stepAt_adv (d' := ⟨.dispatch, i, w⟩) code_setMaxReg_8 rfl guard_none
    (fun hf => by
      obtain ⟨_, -, hu⟩ := site_set_max_reg (A := Assumptions.all) code_setMaxReg_8
        code_setMaxReg_8 (by decide) hf
      exact Option.some.inj hu)
    (fun _ => rfl) (by pcn) (fun {regs cf} h _ => by
      at_open0
      refine reach_path (u1 := ?u1) path_entry_336_ok ?run (reach_here ?atd trivial)
      case run =>
        dsimp only [path_entry_336]
        mrun []
      case atd => mclose [k1, k2, k3, k4, k5, k6, k7, k8, k9, k10, k11, k12, k13, k14, hsm, hsmR])

theorem finCommit_step : (MM).StepAt ⟨.finCommit, i, w⟩ :=
  stepAt_adv (d' := ⟨.bar1, i, w⟩) code_tc_13 rfl
    (fun t h _ => guard_true (by simpa only [AtD, SiteRegs, regFinElect_eq] using h.2.2.2.2.2.2.2))
    (fun hf => fires_commit hf) (fun _ => rfl) (by pcn)
    (fun h hi => reach_here (atD_step h rfl (fun _ => trivial)) hi)

theorem bar0_step (hsb : L.sharedBase + 213340 ≤ 2 ^ 18)
    (hw0 : mode = .deferred ∨ (wordBits w).isSome)
    (h463 : mode = .deferred ∨ ∃ n, R 463 = some (b32 n)) :
    (MM).StepAt ⟨.bar0, i, w⟩ :=
  stepAt_adv (d' := ⟨startSite (D.limit ⟨.bar0, i, w⟩), i, w⟩)
    code_bar_35 rfl guard_none
    (fun hf => fires_async_next (op := instr_bar_35.op) trivial hf) (fun _ => rfl) (by pcn)
    (fun {regs cf} h hi => by
      simp only [AtD, SiteRegs, regNum_eq] at h
      obtain ⟨-, -, -, -, hK, hsm, h471⟩ := h
      exact seg_enter rfl rfl rfl rfl hK (by simpa only [regSmem_eq] using hsm) h471 hi hsb hw0
        h463)

theorem qkCommit_step (hsb : L.sharedBase + 213340 ≤ 2 ^ 18) :
    (MM).StepAt ⟨.qkCommit, i, w⟩ :=
  stepAt_adv (d' := afterQk ⟨.qkCommit, i, w⟩) code_tc_10 rfl
    (fun t h _ => guard_true (by simpa only [AtD, SiteRegs, regQkElect_eq] using
      h.2.2.2.2.2.2.2.2))
    (fun hf => fires_commit hf) (fun _ => rfl) (by pcn)
    (fun {regs cf} h hi => by
      simp only [AtD, SiteRegs] at h
      obtain ⟨-, -, -, -, hK, hsm, hl, -⟩ := h
      exact seg_afterQk rfl rfl rfl rfl hK (by simpa only [regSmem_eq] using hsm) hl hi.1 hi.2
        hsb)

theorem pvCommit1_step (hsb : L.sharedBase + 213340 ≤ 2 ^ 18) :
    (MM).StepAt ⟨.pvCommit1, i, w⟩ :=
  stepAt_adv (d' := ⟨.pvCommit2, i, w⟩) code_tc_11 rfl
    (fun t h _ => guard_true (by
      obtain ⟨-, -, -, -, -, -, -, -, -, h15⟩ := h
      simpa only [regPvElect_eq] using h15))
    (fun hf => fires_commit hf) (fun _ => rfl) (by pcn)
    (fun {regs cf} h hi => by
      at_open
      hr_loop
      obtain ⟨h561, h567, h15⟩ := hr
      refine reach_path (u1 := ?u1) path_entry_333_ok ?run (reach_here ?atd hi)
      case run =>
        dsimp only [path_entry_333]
        mrun [h561]
      case atd => lclose [h561, h567, h15])

theorem pvCommit2_step (hsb : L.sharedBase + 213340 ≤ 2 ^ 18) :
    (MM).StepAt ⟨.pvCommit2, i, w⟩ :=
  stepAt_adv (d' := iterNext ⟨.pvCommit2, i, w⟩) code_tc_12 rfl
    (fun t h _ => guard_true (by
      obtain ⟨-, -, -, -, -, -, -, -, h15⟩ := h
      simpa only [regPvElect_eq] using h15))
    (fun hf => fires_commit hf) (fun _ => rfl) (by pcn)
    (fun {regs cf} h hi => by
      simp only [AtD, SiteRegs] at h
      obtain ⟨-, -, -, -, hK, hsm, hl, -⟩ := h
      refine reach_path (u1 := ?u1) path_entry_334_ok ?run ?next
      case run =>
        dsimp only [path_entry_334]
        mrun []
      case next =>
        exact seg_back rfl rfl rfl rfl hK (by simpa only [regSmem_eq] using hsm) hl hi.2.1
          hi.2.2 hsb)

theorem qkSkip_step (hsb : L.sharedBase + 213340 ≤ 2 ^ 18) :
    (MM).StepAt ⟨.qkSkip, i, w⟩ :=
  stepAt_adv (d' := afterQk ⟨.qkSkip, i, w⟩) code_bar_37 rfl guard_none
    (fun hf => fires_warpBar hf) (fun _ => rfl) (by pcn)
    (fun {regs cf} h hi => by
      simp only [AtD, SiteRegs] at h
      obtain ⟨-, -, -, -, hK, hsm, hl, h8⟩ := h
      simp only [regQkSkip_eq] at h8
      refine reach_path (u1 := ?u1) path_entry_309_ok ?run ?next
      case run =>
        dsimp only [path_entry_309]
        mrun [h8]
      case next =>
        exact seg_afterQk rfl rfl rfl rfl hK (by simpa only [regSmem_eq] using hsm) hl hi.1
          hi.2 hsb)

theorem pvSkip_step (hsb : L.sharedBase + 213340 ≤ 2 ^ 18) :
    (MM).StepAt ⟨.pvSkip, i, w⟩ :=
  stepAt_adv (d' := iterNext ⟨.pvSkip, i, w⟩) code_bar_39 rfl guard_none
    (fun hf => fires_warpBar hf) (fun _ => rfl) (by pcn)
    (fun {regs cf} h hi => by
      simp only [AtD, SiteRegs] at h
      obtain ⟨-, -, -, -, hK, hsm, hl, h13⟩ := h
      simp only [regPvSkip_eq] at h13
      refine reach_path (u1 := ?u1) path_entry_323_ok ?run ?next
      case run =>
        dsimp only [path_entry_323]
        mrun [h13]
      case next =>
        exact seg_back rfl rfl rfl rfl hK (by simpa only [regSmem_eq] using hsm) hl hi.2.1
          hi.2.2 hsb)

theorem qkBar2_step (hsb : L.sharedBase + 213340 ≤ 2 ^ 18)
    (h463 : mode = .deferred ∨ ∃ n, R 463 = some (b32 n)) :
    (MM).StepAt ⟨.qkBar2, i, w⟩ :=
  stepAt_adv (d' := ⟨.qkElect, i, w⟩) code_bar_37 rfl guard_none
    (fun hf => fires_warpBar hf) (fun _ => rfl) (by pcn)
    (fun {regs cf} h hi => by
      at_open
      hr_loop
      obtain ⟨h473, h8⟩ := hr
      have hi' : i < low w ∧ low w ≤ 2147483646 := hi
      refine reach_path (u1 := ?u1) (Step.checkCodeTable_append path_entry_309_ok
        (checkCodeTable_take 4 path_entry_310_ok)) ?run ?next
      case run =>
        dsimp only [path_entry_309, path_entry_310, List.take, List.cons_append,
          List.nil_append]
        mrun [h8, h473, h1909, h1911]
      case next =>
        refine reach_add_val (h463.imp id fun ⟨n, hn⟩ => ⟨n, by
            simp only [PTX.V5.Tactics.reduceToRegsOver]; rw [k3]; exact hn⟩)
          (checkCodeTable_drop 4 path_entry_310_ok) rfl rfl
          (by constructor <;> (dsimp only; omega)) rfl
          (fun n hn => ex_add_rr (by mread []) hn) (fun v hv => ?_)
        have h547 : TmemReg (R 463) (some v) (128 * (i % 2)) := tmemReg_of fun n hn =>
          (hv n (by simp only [PTX.V5.Tactics.reduceToRegsOver]; rw [k3]; exact hn)).trans
            (congrArg b32 (by omega))
        simp only [setReg_mk_toRegsOver, next_mk, PTX.V5.Tactics.reduceInsReg, Nat.reduceAdd]
        refine reach_path (u1 := ?u2) (checkCodeTable_drop 5 path_entry_310_ok) ?run2
          (reach_here ?atd hi)
        case run2 =>
          dsimp only [path_entry_310, List.drop]
          mrun [hsm]
        case atd => lclose [h473, h8, h547])

theorem pvBar2_step (hsb : L.sharedBase + 213340 ≤ 2 ^ 18)
    (h463 : mode = .deferred ∨ ∃ n, R 463 = some (b32 n)) :
    (MM).StepAt ⟨.pvBar2, i, w⟩ :=
  stepAt_adv (d' := ⟨.pvElect, i, w⟩) code_bar_39 rfl guard_none
    (fun hf => fires_warpBar hf) (fun _ => rfl) (by pcn)
    (fun {regs cf} h hi => by
      at_open
      hr_loop
      obtain ⟨h477, h561, h13⟩ := hr
      have hi' : 0 < i ∧ i ≤ low w ∧ low w ≤ 2147483646 := hi
      refine reach_path (u1 := ?u1) (Step.checkCodeTable_append path_entry_323_ok
        (checkCodeTable_take 7 path_entry_324_ok)) ?run ?next
      case run =>
        dsimp only [path_entry_323, path_entry_324, List.take, List.cons_append,
          List.nil_append]
        mrun [h13, h477, h1907, h1908, h1906]
      case next =>
        refine reach_add_val (h463.imp id fun ⟨n, hn⟩ => ⟨n, by
            simp only [PTX.V5.Tactics.reduceToRegsOver]; rw [k3]; exact hn⟩)
          (checkCodeTable_drop 7 path_entry_324_ok) rfl rfl
          (by constructor <;> (dsimp only; omega)) rfl
          (fun n hn => ex_add_rr (by mread []) hn) (fun v hv => ?_)
        have h565 : TmemReg (R 463) (some v) (128 * ((i - 1) % 2)) := tmemReg_of fun n hn =>
          (hv n (by simp only [PTX.V5.Tactics.reduceToRegsOver]; rw [k3]; exact hn)).trans
            (congrArg b32 (by omega))
        simp only [setReg_mk_toRegsOver, next_mk, PTX.V5.Tactics.reduceInsReg, Nat.reduceAdd]
        refine reach_path (u1 := ?u2) (checkCodeTable_drop 8 path_entry_324_ok) ?run2
          (reach_here ?atd hi)
        case run2 =>
          dsimp only [path_entry_324, List.drop]
          mrun [h1911]
        case atd => lclose [h477, h561, h13, h565])

theorem kvWait_step (hsb : L.sharedBase + 213340 ≤ 2 ^ 18) (hal : L.sharedBase % 1024 = 0) :
    (MM).StepAt ⟨.kvWait, i, w⟩ :=
  stepAt_go code_mbarWait_3 rfl guard_none (fun {regs cf e u} h hi hf => by
    at_open
    hr_loop
    obtain ⟨h473, h474, h545⟩ := hr
    obtain ⟨ok, sc', rfl, hu⟩ := site_mbar_wait_at (A := Assumptions.all) code_mbarWait_3
      code_mbarWait_3
      (mbarLoc_b32 h474 (by omega) (by omega)) (readBits_b32 h545 (by omega)) hf
    obtain rfl := Option.some.inj hu
    simp only [setReg_mk_toRegsOver, next_mk, PTX.V5.Tactics.reduceInsReg, Site.pc,
      Nat.reduceAdd]
    cases ok
    · refine .inr (.inl ⟨_, rfl, ?_⟩)
      refine reach_path (u1 := ?u1) path_entry_307_ok ?run (reach_here ?atd hi)
      case run =>
        dsimp only [path_entry_307]
        mrun []
      case atd => lclose [h473, h474, h545]
    · refine .inr (.inl ⟨_, rfl, ?_⟩)
      refine reach_path (u1 := ?u2) path_entry_307_ok ?run2 (reach_here ?atd2 hi)
      case run2 =>
        dsimp only [path_entry_307]
        mrun []
      case atd2 => lclose [h473, h474, h545])

theorem pWait_step (hsb : L.sharedBase + 213340 ≤ 2 ^ 18) (hal : L.sharedBase % 1024 = 0) :
    (MM).StepAt ⟨.pWait, i, w⟩ :=
  stepAt_go code_mbarWait_4 rfl guard_none (fun {regs cf e u} h hi hf => by
    at_open
    hr_loop
    obtain ⟨h477, h561, h557, h558⟩ := hr
    obtain ⟨ok, sc', rfl, hu⟩ := site_mbar_wait_at (A := Assumptions.all) code_mbarWait_4
      code_mbarWait_4
      (mbarLoc_b32 h557 (by omega) (by omega)) (readBits_b32 h558 (by omega)) hf
    obtain rfl := Option.some.inj hu
    simp only [setReg_mk_toRegsOver, next_mk, PTX.V5.Tactics.reduceInsReg, Site.pc,
      Nat.reduceAdd]
    cases ok
    · refine .inr (.inl ⟨_, rfl, ?_⟩)
      refine reach_path (u1 := ?u1) path_entry_321_ok ?run (reach_here ?atd hi)
      case run =>
        dsimp only [path_entry_321]
        mrun []
      case atd => lclose [h477, h561, h557, h558]
    · refine .inr (.inl ⟨_, rfl, ?_⟩)
      refine reach_path (u1 := ?u2) path_entry_321_ok ?run2 (reach_here ?atd2 hi)
      case run2 =>
        dsimp only [path_entry_321]
        mrun []
      case atd2 => lclose [h477, h561, h557, h558])

/-- The QK broadcast for one event: a received word that is no word fails the test. -/
private theorem qkShfl_go {e : Event} (hty : mode = .deferred ∨ ShflTyped e) :
    GoFor mode L g R ⟨.qkShfl, i, w⟩ instr_shfl_13 e :=
  fun {regs cf u} h hi hf => by
    at_open
    hr_loop
    obtain ⟨h473, h474, h545⟩ := hr
    obtain ⟨av, bv, cv, recv, ok, rfl, rfl⟩ := fires_shfl hf
    refine .inr (.inl ⟨_, rfl, ?_⟩)
    simp only [setReg_mk_toRegsOver, next_mk, PTX.V5.Tactics.reduceInsReg, Site.pc,
      Nat.reduceAdd]
    cases hrv : wordBits recv with
    | none =>
      refine reach_err' (hty.resolve_right fun ht => ?_) path_entry_308_ok rfl rfl
        (by constructor <;> (dsimp only; omega)) rfl rfl rfl rfl
        (ex_setp_ne7_word_err (by mread []) hrv)
      simpa [hrv] using ht av bv cv recv ok rfl
    | some x =>
    have hv : (wordBits recv).isSome = true := by simp [hrv]
    by_cases h7 : low recv = 7
    · simp only [h7, ↓reduceIte]
      refine reach_path (u1 := ?u1) path_entry_308_ok ?run (reach_here ?atd hi)
      case run =>
        dsimp only [path_entry_308]
        mrun []
      case atd => lclose [h473, h474, h545, h7]
    · simp only [h7, ↓reduceIte]
      refine reach_path (u1 := ?u2) path_entry_308_ok ?run2 (reach_here ?atd2 hi)
      case run2 =>
        dsimp only [path_entry_308]
        mrun []
      case atd2 => lclose [h473, h474, h545]

theorem qkShfl_step (hm : mode = .deferred) : (MM).StepAt ⟨.qkShfl, i, w⟩ :=
  stepAt_go code_shfl_13 rfl guard_none fun h hi hf => qkShfl_go (.inl hm) h hi hf

/-- The PV broadcast for one event: a received word that is no word fails the test. -/
private theorem pvShfl_go {e : Event} (hty : mode = .deferred ∨ ShflTyped e) :
    GoFor mode L g R ⟨.pvShfl, i, w⟩ instr_shfl_14 e :=
  fun {regs cf u} h hi hf => by
    at_open
    hr_loop
    obtain ⟨h477, h561, h557, h558⟩ := hr
    obtain ⟨av, bv, cv, recv, ok, rfl, rfl⟩ := fires_shfl hf
    refine .inr (.inl ⟨_, rfl, ?_⟩)
    simp only [setReg_mk_toRegsOver, next_mk, PTX.V5.Tactics.reduceInsReg, Site.pc,
      Nat.reduceAdd]
    cases hrv : wordBits recv with
    | none =>
      refine reach_err' (hty.resolve_right fun ht => ?_) path_entry_322_ok rfl rfl
        (by constructor <;> (dsimp only; omega)) rfl rfl rfl rfl
        (ex_setp_ne7_word_err (by mread []) hrv)
      simpa [hrv] using ht av bv cv recv ok rfl
    | some x =>
    have hv : (wordBits recv).isSome = true := by simp [hrv]
    by_cases h7 : low recv = 7
    · simp only [h7, ↓reduceIte]
      refine reach_path (u1 := ?u1) path_entry_322_ok ?run (reach_here ?atd hi)
      case run =>
        dsimp only [path_entry_322]
        mrun []
      case atd => lclose [h477, h561, h557, h558, h7]
    · simp only [h7, ↓reduceIte]
      refine reach_path (u1 := ?u2) path_entry_322_ok ?run2 (reach_here ?atd2 hi)
      case run2 =>
        dsimp only [path_entry_322]
        mrun []
      case atd2 => lclose [h477, h561, h557, h558]

theorem pvShfl_step (hm : mode = .deferred) : (MM).StepAt ⟨.pvShfl, i, w⟩ :=
  stepAt_go code_shfl_14 rfl guard_none fun h hi hf => pvShfl_go (.inl hm) h hi hf

theorem qkElect_step (hsb : L.sharedBase + 213340 ≤ 2 ^ 18) :
    (MM).StepAt ⟨.qkElect, i, w⟩ :=
  stepAt_go code_elect_28 rfl guard_none (fun {regs cf e u} h hi hf => by
    at_open
    hr_loop
    obtain ⟨h475, h549, h547⟩ := hr
    rw [k3] at h547
    have hi' : i < low w ∧ low w ≤ 2147483646 := hi
    obtain ⟨m, inst, leader, rfl, rfl⟩ := fires_elect hf
    simp only [setReg_mk_toRegsOver, next_mk, PTX.V5.Tactics.reduceInsReg, Site.pc,
      Nat.reduceAdd]
    by_cases hl : laneOf L g = leader
    · subst hl
      refine .inr (.inl ⟨⟨.qk 0, i, w⟩, by simp only [next, ↓reduceIte], ?_⟩)
      refine reach_path (u1 := ?u1) path_entry_311_ok ?run (reach_here ?atd hi)
      case run =>
        dsimp only [path_entry_311]
        mrun [h475]
      case atd => lclose [h475, h549, h547]
    · have hb : (laneOf L g == leader) = false := by simpa using hl
      refine .inr (.inl ⟨afterQk ⟨.qkElect, i, w⟩, by simp only [next, hl, ↓reduceIte], ?_⟩)
      refine reach_path (u1 := ?u2)
        (Step.checkCodeTable_append path_entry_311_ok
        (Step.checkCodeTable_cons code_mma_0
        (Step.checkCodeTable_append path_entry_312_ok
        (Step.checkCodeTable_cons code_mma_1
        (Step.checkCodeTable_append path_entry_313_ok
        (Step.checkCodeTable_cons code_mma_2
        (Step.checkCodeTable_append path_entry_314_ok
        (Step.checkCodeTable_cons code_mma_3
        (Step.checkCodeTable_append path_entry_315_ok
        (Step.checkCodeTable_cons code_mma_4
        (Step.checkCodeTable_append path_entry_316_ok
        (Step.checkCodeTable_cons code_mma_5
        (Step.checkCodeTable_append path_entry_317_ok
        (Step.checkCodeTable_cons code_mma_6
        (Step.checkCodeTable_append path_entry_318_ok
        (Step.checkCodeTable_cons code_mma_7
        (Step.checkCodeTable_cons code_tc_10 Step.checkCodeTable_nil)))))))))))))))))
        ?run2 ?next2
      case run2 =>
        dsimp only [path_entry_311, path_entry_312, path_entry_313, path_entry_314,
          path_entry_315, path_entry_316, path_entry_317, path_entry_318, List.cons_append,
          List.nil_append]
        mrun [h475, hb]
      case next2 =>
        exact seg_afterQk rfl rfl rfl rfl (by lclose [hb]) (by lclose [hb])
          (by lclose [hb]) hi'.1 hi'.2 hsb)

theorem pvElect_step (hsb : L.sharedBase + 213340 ≤ 2 ^ 18) :
    (MM).StepAt ⟨.pvElect, i, w⟩ :=
  stepAt_go code_elect_29 rfl guard_none (fun {regs cf e u} h hi hf => by
    at_open
    hr_loop
    obtain ⟨h561, h476, h567, h565, h14⟩ := hr
    rw [k3] at h565
    have hi' : 0 < i ∧ i ≤ low w ∧ low w ≤ 2147483646 := hi
    obtain ⟨m, inst, leader, rfl, rfl⟩ := fires_elect hf
    simp only [setReg_mk_toRegsOver, next_mk, PTX.V5.Tactics.reduceInsReg, Site.pc,
      Nat.reduceAdd]
    by_cases hl : laneOf L g = leader
    · subst hl
      refine .inr (.inl ⟨⟨.pv 0, i, w⟩, by simp only [next, ↓reduceIte], ?_⟩)
      refine reach_path (u1 := ?u1) path_entry_325_ok ?run (reach_here ?atd hi)
      case run =>
        dsimp only [path_entry_325]
        mrun [h476]
      case atd => lclose [h561, h476, h567, h565, h14]
    · have hb : (laneOf L g == leader) = false := by simpa using hl
      refine .inr (.inl ⟨iterNext ⟨.pvElect, i, w⟩, by simp only [next, hl, ↓reduceIte], ?_⟩)
      refine reach_path (u1 := ?u2)
        (Step.checkCodeTable_append path_entry_325_ok
        (Step.checkCodeTable_cons code_mma_8
        (Step.checkCodeTable_append path_entry_326_ok
        (Step.checkCodeTable_cons code_mma_9
        (Step.checkCodeTable_append path_entry_327_ok
        (Step.checkCodeTable_cons code_mma_10
        (Step.checkCodeTable_append path_entry_328_ok
        (Step.checkCodeTable_cons code_mma_11
        (Step.checkCodeTable_append path_entry_329_ok
        (Step.checkCodeTable_cons code_mma_12
        (Step.checkCodeTable_append path_entry_330_ok
        (Step.checkCodeTable_cons code_mma_13
        (Step.checkCodeTable_append path_entry_331_ok
        (Step.checkCodeTable_cons code_mma_14
        (Step.checkCodeTable_append path_entry_332_ok
        (Step.checkCodeTable_cons code_mma_15
        (Step.checkCodeTable_cons code_tc_11
        (Step.checkCodeTable_append path_entry_333_ok
        (Step.checkCodeTable_cons code_tc_12 path_entry_334_ok)))))))))))))))))))
        ?run2 ?next2
      case run2 =>
        dsimp only [path_entry_325, path_entry_326, path_entry_327, path_entry_328,
          path_entry_329, path_entry_330, path_entry_331, path_entry_332, path_entry_333,
          path_entry_334, List.cons_append, List.nil_append]
        mrun [h476, h561, hb]
      case next2 =>
        exact seg_back rfl rfl rfl rfl (by lclose [hb]) (by lclose [hb])
          (by lclose [hb]) hi'.2.1 hi'.2.2 hsb)

theorem finElect_step (hsb : L.sharedBase + 213340 ≤ 2 ^ 18) :
    (MM).StepAt ⟨.finElect, i, w⟩ :=
  stepAt_go code_elect_30 rfl guard_none (fun {regs cf e u} h hi hf => by
    at_open0
    obtain ⟨m, inst, leader, rfl, rfl⟩ := fires_elect hf
    simp only [setReg_mk_toRegsOver, next_mk, PTX.V5.Tactics.reduceInsReg, Site.pc,
      Nat.reduceAdd]
    by_cases hl : laneOf L g = leader
    · subst hl
      refine .inr (.inl ⟨⟨.finCommit, i, w⟩, by simp only [next, ↓reduceIte], ?_⟩)
      refine reach_path (u1 := ?u1) path_entry_335_ok ?run (reach_here ?atd hi)
      case run =>
        dsimp only [path_entry_335]
        mrun [hsm]
      case atd => mclose [k1, k2, k3, k4, k5, k6, k7, k8, k9, k10, k11, k12, k13, k14, hsm, hsmR]
    · have hb : (laneOf L g == leader) = false := by simpa using hl
      refine .inr (.inl ⟨⟨.bar1, i, w⟩, by simp only [next, hl, ↓reduceIte], ?_⟩)
      refine reach_path (u1 := ?u2)
        (Step.checkCodeTable_append path_entry_335_ok
          (Step.checkCodeTable_cons code_tc_13 Step.checkCodeTable_nil)) ?run2
        (reach_here ?atd2 hi)
      case run2 =>
        dsimp only [path_entry_335, List.cons_append, List.nil_append]
        mrun [hsm, hb]
      case atd2 =>
        mclose [k1, k2, k3, k4, k5, k6, k7, k8, k9, k10, k11, k12, k13, k14, hsm, hsmR])

theorem qk0_step : (MM).StepAt ⟨.qk 0, i, w⟩ :=
  stepAt_adv (d' := ⟨.qk 1, i, w⟩) code_mma_0 rfl
    (fun t h _ => guard_true (by
      obtain ⟨-, -, -, -, -, -, -, -, -, h10, -⟩ := h
      simpa only [regQkElect_eq] using h10))
    (fun hf => fires_mma hf) (fun _ => rfl) (by pcn)
    (fun {regs cf} h hi => by
      at_open
      hr_loop
      obtain ⟨h2043, h549, h10, h547, h548, -, hen⟩ := hr
      rw [k3] at h547
      refine reach_path (u1 := ?u1) path_entry_312_ok ?run (reach_here ?atd hi)
      case run =>
        dsimp only [path_entry_312]
        mrun [h2043]
      case atd => lclose [h2043, h549, h10, h547, h548, hen])

theorem qk1_step : (MM).StepAt ⟨.qk 1, i, w⟩ :=
  stepAt_adv (d' := ⟨.qk 2, i, w⟩) code_mma_1 rfl
    (fun t h _ => guard_true (by
      obtain ⟨-, -, -, -, -, -, -, -, -, h10, -⟩ := h
      simpa only [regQkElect_eq] using h10))
    (fun hf => fires_mma hf) (fun _ => rfl) (by pcn)
    (fun {regs cf} h hi => by
      at_open
      hr_loop
      obtain ⟨h2043, h549, h10, h547, h548, -, hen⟩ := hr
      rw [k3] at h547
      refine reach_path (u1 := ?u1) path_entry_313_ok ?run (reach_here ?atd hi)
      case run =>
        dsimp only [path_entry_313]
        mrun [h2043]
      case atd => lclose [h2043, h549, h10, h547, h548, hen])

theorem qk2_step : (MM).StepAt ⟨.qk 2, i, w⟩ :=
  stepAt_adv (d' := ⟨.qk 3, i, w⟩) code_mma_2 rfl
    (fun t h _ => guard_true (by
      obtain ⟨-, -, -, -, -, -, -, -, -, h10, -⟩ := h
      simpa only [regQkElect_eq] using h10))
    (fun hf => fires_mma hf) (fun _ => rfl) (by pcn)
    (fun {regs cf} h hi => by
      at_open
      hr_loop
      obtain ⟨h2043, h549, h10, h547, h548, -, hen⟩ := hr
      rw [k3] at h547
      refine reach_path (u1 := ?u1) path_entry_314_ok ?run (reach_here ?atd hi)
      case run =>
        dsimp only [path_entry_314]
        mrun [h2043]
      case atd => lclose [h2043, h549, h10, h547, h548, hen])

theorem qk3_step : (MM).StepAt ⟨.qk 3, i, w⟩ :=
  stepAt_adv (d' := ⟨.qk 4, i, w⟩) code_mma_3 rfl
    (fun t h _ => guard_true (by
      obtain ⟨-, -, -, -, -, -, -, -, -, h10, -⟩ := h
      simpa only [regQkElect_eq] using h10))
    (fun hf => fires_mma hf) (fun _ => rfl) (by pcn)
    (fun {regs cf} h hi => by
      at_open
      hr_loop
      obtain ⟨h2043, h549, h10, h547, h548, -, hen⟩ := hr
      rw [k3] at h547
      refine reach_path (u1 := ?u1) path_entry_315_ok ?run (reach_here ?atd hi)
      case run =>
        dsimp only [path_entry_315]
        mrun [h2043]
      case atd => lclose [h2043, h549, h10, h547, h548, hen])

theorem qk4_step : (MM).StepAt ⟨.qk 4, i, w⟩ :=
  stepAt_adv (d' := ⟨.qk 5, i, w⟩) code_mma_4 rfl
    (fun t h _ => guard_true (by
      obtain ⟨-, -, -, -, -, -, -, -, -, h10, -⟩ := h
      simpa only [regQkElect_eq] using h10))
    (fun hf => fires_mma hf) (fun _ => rfl) (by pcn)
    (fun {regs cf} h hi => by
      at_open
      hr_loop
      obtain ⟨h2043, h549, h10, h547, h548, -, hen⟩ := hr
      rw [k3] at h547
      refine reach_path (u1 := ?u1) path_entry_316_ok ?run (reach_here ?atd hi)
      case run =>
        dsimp only [path_entry_316]
        mrun [h2043]
      case atd => lclose [h2043, h549, h10, h547, h548, hen])

theorem qk5_step : (MM).StepAt ⟨.qk 5, i, w⟩ :=
  stepAt_adv (d' := ⟨.qk 6, i, w⟩) code_mma_5 rfl
    (fun t h _ => guard_true (by
      obtain ⟨-, -, -, -, -, -, -, -, -, h10, -⟩ := h
      simpa only [regQkElect_eq] using h10))
    (fun hf => fires_mma hf) (fun _ => rfl) (by pcn)
    (fun {regs cf} h hi => by
      at_open
      hr_loop
      obtain ⟨h2043, h549, h10, h547, h548, -, hen⟩ := hr
      rw [k3] at h547
      refine reach_path (u1 := ?u1) path_entry_317_ok ?run (reach_here ?atd hi)
      case run =>
        dsimp only [path_entry_317]
        mrun [h2043]
      case atd => lclose [h2043, h549, h10, h547, h548, hen])

theorem qk6_step : (MM).StepAt ⟨.qk 6, i, w⟩ :=
  stepAt_adv (d' := ⟨.qk 7, i, w⟩) code_mma_6 rfl
    (fun t h _ => guard_true (by
      obtain ⟨-, -, -, -, -, -, -, -, -, h10, -⟩ := h
      simpa only [regQkElect_eq] using h10))
    (fun hf => fires_mma hf) (fun _ => rfl) (by pcn)
    (fun {regs cf} h hi => by
      at_open
      hr_loop
      obtain ⟨h2043, h549, h10, h547, h548, -, hen⟩ := hr
      rw [k3] at h547
      refine reach_path (u1 := ?u1) path_entry_318_ok ?run (reach_here ?atd hi)
      case run =>
        dsimp only [path_entry_318]
        mrun [h2043]
      case atd => lclose [h2043, h549, h10, h547, h548, hen])

theorem qk7_step : (MM).StepAt ⟨.qk 7, i, w⟩ :=
  stepAt_adv (d' := ⟨.qkCommit, i, w⟩) code_mma_7 rfl
    (fun t h _ => guard_true (by
      obtain ⟨-, -, -, -, -, -, -, -, -, h10, -⟩ := h
      simpa only [regQkElect_eq] using h10))
    (fun hf => fires_mma hf) (fun _ => rfl) (by pcn)
    (fun h hi => reach_here (atD_step h rfl (fun h => ⟨h.1, h.2.2.1, h.2.2.2.1⟩)) hi)

theorem pv0_step : (MM).StepAt ⟨.pv 0, i, w⟩ :=
  stepAt_adv (d' := ⟨.pv 1, i, w⟩) code_mma_8 rfl
    (fun t h _ => guard_true (by
      obtain ⟨-, -, -, -, -, -, -, -, -, -, h15, -⟩ := h
      simpa only [regPvElect_eq] using h15))
    (fun hf => fires_mma hf) (fun _ => rfl) (by pcn)
    (fun {regs cf} h hi => by
      at_open
      hr_loop
      obtain ⟨h561, h2052, h567, h15, h565, h566, -, hen⟩ := hr
      rw [k3] at h565
      refine reach_path (u1 := ?u1) path_entry_326_ok ?run (reach_here ?atd hi)
      case run =>
        dsimp only [path_entry_326]
        mrun [h2052]
      case atd => lclose [h561, h2052, h567, h15, h565, h566, hen])

theorem pv1_step : (MM).StepAt ⟨.pv 1, i, w⟩ :=
  stepAt_adv (d' := ⟨.pv 2, i, w⟩) code_mma_9 rfl
    (fun t h _ => guard_true (by
      obtain ⟨-, -, -, -, -, -, -, -, -, -, h15, -⟩ := h
      simpa only [regPvElect_eq] using h15))
    (fun hf => fires_mma hf) (fun _ => rfl) (by pcn)
    (fun {regs cf} h hi => by
      at_open
      hr_loop
      obtain ⟨h561, h2052, h567, h15, h565, h566, -, hen⟩ := hr
      rw [k3] at h565
      refine reach_path (u1 := ?u1) path_entry_327_ok ?run (reach_here ?atd hi)
      case run =>
        dsimp only [path_entry_327]
        mrun [h2052]
      case atd => lclose [h561, h2052, h567, h15, h565, h566, hen])

theorem pv2_step : (MM).StepAt ⟨.pv 2, i, w⟩ :=
  stepAt_adv (d' := ⟨.pv 3, i, w⟩) code_mma_10 rfl
    (fun t h _ => guard_true (by
      obtain ⟨-, -, -, -, -, -, -, -, -, -, h15, -⟩ := h
      simpa only [regPvElect_eq] using h15))
    (fun hf => fires_mma hf) (fun _ => rfl) (by pcn)
    (fun {regs cf} h hi => by
      at_open
      hr_loop
      obtain ⟨h561, h2052, h567, h15, h565, h566, -, hen⟩ := hr
      rw [k3] at h565
      refine reach_path (u1 := ?u1) path_entry_328_ok ?run (reach_here ?atd hi)
      case run =>
        dsimp only [path_entry_328]
        mrun [h2052]
      case atd => lclose [h561, h2052, h567, h15, h565, h566, hen])

theorem pv3_step : (MM).StepAt ⟨.pv 3, i, w⟩ :=
  stepAt_adv (d' := ⟨.pv 4, i, w⟩) code_mma_11 rfl
    (fun t h _ => guard_true (by
      obtain ⟨-, -, -, -, -, -, -, -, -, -, h15, -⟩ := h
      simpa only [regPvElect_eq] using h15))
    (fun hf => fires_mma hf) (fun _ => rfl) (by pcn)
    (fun {regs cf} h hi => by
      at_open
      hr_loop
      obtain ⟨h561, h2052, h567, h15, h565, h566, -, hen⟩ := hr
      rw [k3] at h565
      refine reach_path (u1 := ?u1) path_entry_329_ok ?run (reach_here ?atd hi)
      case run =>
        dsimp only [path_entry_329]
        mrun [h2052]
      case atd => lclose [h561, h2052, h567, h15, h565, h566, hen])

theorem pv4_step : (MM).StepAt ⟨.pv 4, i, w⟩ :=
  stepAt_adv (d' := ⟨.pv 5, i, w⟩) code_mma_12 rfl
    (fun t h _ => guard_true (by
      obtain ⟨-, -, -, -, -, -, -, -, -, -, h15, -⟩ := h
      simpa only [regPvElect_eq] using h15))
    (fun hf => fires_mma hf) (fun _ => rfl) (by pcn)
    (fun {regs cf} h hi => by
      at_open
      hr_loop
      obtain ⟨h561, h2052, h567, h15, h565, h566, -, hen⟩ := hr
      rw [k3] at h565
      refine reach_path (u1 := ?u1) path_entry_330_ok ?run (reach_here ?atd hi)
      case run =>
        dsimp only [path_entry_330]
        mrun [h2052]
      case atd => lclose [h561, h2052, h567, h15, h565, h566, hen])

theorem pv5_step : (MM).StepAt ⟨.pv 5, i, w⟩ :=
  stepAt_adv (d' := ⟨.pv 6, i, w⟩) code_mma_13 rfl
    (fun t h _ => guard_true (by
      obtain ⟨-, -, -, -, -, -, -, -, -, -, h15, -⟩ := h
      simpa only [regPvElect_eq] using h15))
    (fun hf => fires_mma hf) (fun _ => rfl) (by pcn)
    (fun {regs cf} h hi => by
      at_open
      hr_loop
      obtain ⟨h561, h2052, h567, h15, h565, h566, -, hen⟩ := hr
      rw [k3] at h565
      refine reach_path (u1 := ?u1) path_entry_331_ok ?run (reach_here ?atd hi)
      case run =>
        dsimp only [path_entry_331]
        mrun [h2052]
      case atd => lclose [h561, h2052, h567, h15, h565, h566, hen])

theorem pv6_step : (MM).StepAt ⟨.pv 6, i, w⟩ :=
  stepAt_adv (d' := ⟨.pv 7, i, w⟩) code_mma_14 rfl
    (fun t h _ => guard_true (by
      obtain ⟨-, -, -, -, -, -, -, -, -, -, h15, -⟩ := h
      simpa only [regPvElect_eq] using h15))
    (fun hf => fires_mma hf) (fun _ => rfl) (by pcn)
    (fun {regs cf} h hi => by
      at_open
      hr_loop
      obtain ⟨h561, h2052, h567, h15, h565, h566, -, hen⟩ := hr
      rw [k3] at h565
      refine reach_path (u1 := ?u1) path_entry_332_ok ?run (reach_here ?atd hi)
      case run =>
        dsimp only [path_entry_332]
        mrun [h2052]
      case atd => lclose [h561, h2052, h567, h15, h565, h566, hen])

theorem pv7_step : (MM).StepAt ⟨.pv 7, i, w⟩ :=
  stepAt_adv (d' := ⟨.pvCommit1, i, w⟩) code_mma_15 rfl
    (fun t h _ => guard_true (by
      obtain ⟨-, -, -, -, -, -, -, -, -, -, h15, -⟩ := h
      simpa only [regPvElect_eq] using h15))
    (fun hf => fires_mma hf) (fun _ => rfl) (by pcn)
    (fun h hi => reach_here (atD_step h rfl (fun h => ⟨h.1, h.2.1, h.2.2.2.1, h.2.2.2.2.1⟩)) hi)

/-- The address of the loaded iteration count. -/
theorem num_addr (hsb : L.sharedBase + 213340 ≤ 2 ^ 18) :
    wrapAddr 32 (BitVec.ofNat 64 (L.sharedBase + 0)) 212996 = L.sharedBase + 212996 := by
  simp only [wrapAddr, truncBits, Nat.add_zero, PTX.V5.Arith.ofInt_ofNat,
    BitVec.ofNat_add_ofNat, BitVec.toNat_ofNat]
  omega

/-- The load of the iteration count, for any instruction with its template. -/
theorem ldNum_gen {ins : Instr} (hcode : kernel.code[2423]? = some ins)
    (hloc : ins.op.isLocal = false) (hg : ins.guard = none)
    (htmpl : ∀ t : TState, eventTmpl Assumptions.all L g t ins.op = .read
      { loc := ⟨.shared, g / L.block, L.sharedBase + 212996 + 4 * t.sub⟩, size := 4, elem := t.sub }
      (afterAccessLoad t .same 32 [471])) :
    (MM).StepAt ⟨.ldNum, i, w⟩ :=
  stepAt_go hcode hloc (fun t _ _ => by rw [hg]; rfl) (fun {regs cf e u} h hi hf => by
    rw [htmpl] at hf
    obtain ⟨bs, -, rfl, hu⟩ := hf
    have hu' := Option.some.inj hu
    cases hr : rebuild 3 bs with
    | error f =>
      refine .inr (.inr ⟨by simp only [next, hr, Except.toOption]; rfl, u, f, .refl,
        Step.out_fault ?_⟩)
      rw [hu']
      simp only [afterAccessLoad, hr, bind, Except.bind]
    | ok v =>
      refine .inr (.inl ⟨⟨.bar0, i, v⟩, by simp only [next, hr, Except.toOption]; rfl, ?_⟩)
      have hu2 : u = ⟨2424, toRegsOver [(471, v)] regs, cf, 0, [], none⟩ := by
        rw [hu']
        simp only [afterAccessLoad, hr, extendLoaded, bind, Except.bind, pure, Except.pure,
          Site.pc]
        simp [setRegs, setReg_over]
        rfl
      subst hu2
      at_open0
      exact reach_here (by mclose [k1, k2, k3, k4, k5, k6, k7, k8, k9, k10, k11, k12, k13, k14,
        hsm, hsmR]) hi)

theorem ldNum_step (hsb : L.sharedBase + 213340 ≤ 2 ^ 18) (hal : L.sharedBase % 1024 = 0) :
    (MM).StepAt ⟨.ldNum, i, w⟩ :=
  ldNum_gen code_load_207 rfl rfl (fun t =>
    tmpl_load_sharedSym_vec (A := Assumptions.all) (L := L) (g := g) (t := t) code_load_207
      code_load_207 (haddr := num_addr hsb) (hal := by simp only [DType.width]; omega))

/-- The dispatch head is the exit of the role: the machine stops following the thread. -/
theorem dispatch_step : (MM).StepAt ⟨.dispatch, i, w⟩ :=
  stepAt_go code_setMaxReg_4 rfl guard_none (fun _ _ _ => .inl rfl)

end Steps

/-! ### The step obligations -/

/-- **The step obligation of every state of the MMA role** (the exit `.dispatch` included: the
machine stops there), for a launch satisfying the kernel's precondition. -/
theorem stepAt {Q : Params} {m : Mem0} (hp : Pre Q L m) (d : D) :
    (machine R L g).StepAt d := by
  have hsb : L.sharedBase + 213340 ≤ 2 ^ 18 := hp.sharedRange
  have hal : L.sharedBase % 1024 = 0 := hp.sharedAlignment
  obtain ⟨s, i, w⟩ := d
  cases s with
  | setMaxReg => exact setMaxReg_step (mode := .deferred)
  | ldNum => exact ldNum_step (mode := .deferred) hsb hal
  | bar0 => exact bar0_step (mode := .deferred) hsb (.inl rfl) (.inl rfl)
  | qkBar => exact qkBar_step (mode := .deferred)
  | kvWait => exact kvWait_step (mode := .deferred) hsb hal
  | qkShfl => exact qkShfl_step (mode := .deferred) rfl
  | qkBar2 => exact qkBar2_step (mode := .deferred) hsb (.inl rfl)
  | qkSkip => exact qkSkip_step (mode := .deferred) hsb
  | qkElect => exact qkElect_step (mode := .deferred) hsb
  | qk j =>
    rcases j with ⟨_ | _ | _ | _ | _ | _ | _ | _ | n, hn⟩
    · exact qk0_step (mode := .deferred)
    · exact qk1_step (mode := .deferred)
    · exact qk2_step (mode := .deferred)
    · exact qk3_step (mode := .deferred)
    · exact qk4_step (mode := .deferred)
    · exact qk5_step (mode := .deferred)
    · exact qk6_step (mode := .deferred)
    · exact qk7_step (mode := .deferred)
    · omega
  | qkCommit => exact qkCommit_step (mode := .deferred) hsb
  | pvBar => exact pvBar_step (mode := .deferred)
  | pWait => exact pWait_step (mode := .deferred) hsb hal
  | pvShfl => exact pvShfl_step (mode := .deferred) rfl
  | pvBar2 => exact pvBar2_step (mode := .deferred) hsb (.inl rfl)
  | pvSkip => exact pvSkip_step (mode := .deferred) hsb
  | pvElect => exact pvElect_step (mode := .deferred) hsb
  | pv j =>
    rcases j with ⟨_ | _ | _ | _ | _ | _ | _ | _ | n, hn⟩
    · exact pv0_step (mode := .deferred)
    · exact pv1_step (mode := .deferred)
    · exact pv2_step (mode := .deferred)
    · exact pv3_step (mode := .deferred)
    · exact pv4_step (mode := .deferred)
    · exact pv5_step (mode := .deferred)
    · exact pv6_step (mode := .deferred)
    · exact pv7_step (mode := .deferred)
    · omega
  | pvCommit1 => exact pvCommit1_step (mode := .deferred) hsb
  | pvCommit2 => exact pvCommit2_step (mode := .deferred) hsb
  | finBar => exact finBar_step (mode := .deferred)
  | finElect => exact finElect_step (mode := .deferred) hsb
  | finCommit => exact finCommit_step (mode := .deferred)
  | bar1 => exact bar1_step (mode := .deferred)
  | setMaxRegInc => exact setMaxRegInc_step (mode := .deferred)
  | dispatch => exact dispatch_step (mode := .deferred)

/-- **Every step of the MMA role is strict** when the TMEM base word is a `b32`, the loaded
iteration count is a word, and the words the broadcasts deliver are words. -/
theorem stepFor {Q : Params} {m : Mem0} (hp : Pre Q L m) (d : D) (e : Event)
    (h463 : ∃ n, R 463 = some (b32 n)) (hw : d.site = .bar0 → (wordBits d.word).isSome)
    (hty : (d.site = .qkShfl ∨ d.site = .pvShfl) → ShflTyped e) :
    (machine R L g).StepFor d e := by
  have hsb : L.sharedBase + 213340 ≤ 2 ^ 18 := hp.sharedRange
  have hal : L.sharedBase % 1024 = 0 := hp.sharedAlignment
  obtain ⟨s, i, w⟩ := d
  intro t u ins ha hi hc hf
  cases s with
  | setMaxReg => exact (setMaxReg_step (mode := .inline)).step ins ha hi hc hf
  | ldNum => exact (ldNum_step (mode := .inline) hsb hal).step ins ha hi hc hf
  | bar0 => exact (bar0_step (mode := .inline) hsb (.inr (hw rfl)) (.inr h463)).step ins ha hi hc hf
  | qkBar => exact (qkBar_step (mode := .inline)).step ins ha hi hc hf
  | kvWait => exact (kvWait_step (mode := .inline) hsb hal).step ins ha hi hc hf
  | qkShfl =>
    exact stepFor_go (L := L) (g := g) (R := R) (d := ⟨.qkShfl, i, w⟩) (e := e)
      Shard4.code_shfl_13 (qkShfl_go (.inr (hty (.inl rfl)))) ins ha hi hc hf
  | qkBar2 => exact (qkBar2_step (mode := .inline) hsb (.inr h463)).step ins ha hi hc hf
  | qkSkip => exact (qkSkip_step (mode := .inline) hsb).step ins ha hi hc hf
  | qkElect => exact (qkElect_step (mode := .inline) hsb).step ins ha hi hc hf
  | qk j =>
    rcases j with ⟨_ | _ | _ | _ | _ | _ | _ | _ | n, hn⟩
    · exact (qk0_step (mode := .inline)).step ins ha hi hc hf
    · exact (qk1_step (mode := .inline)).step ins ha hi hc hf
    · exact (qk2_step (mode := .inline)).step ins ha hi hc hf
    · exact (qk3_step (mode := .inline)).step ins ha hi hc hf
    · exact (qk4_step (mode := .inline)).step ins ha hi hc hf
    · exact (qk5_step (mode := .inline)).step ins ha hi hc hf
    · exact (qk6_step (mode := .inline)).step ins ha hi hc hf
    · exact (qk7_step (mode := .inline)).step ins ha hi hc hf
    · omega
  | qkCommit => exact (qkCommit_step (mode := .inline) hsb).step ins ha hi hc hf
  | pvBar => exact (pvBar_step (mode := .inline)).step ins ha hi hc hf
  | pWait => exact (pWait_step (mode := .inline) hsb hal).step ins ha hi hc hf
  | pvShfl =>
    exact stepFor_go (L := L) (g := g) (R := R) (d := ⟨.pvShfl, i, w⟩) (e := e)
      Shard4.code_shfl_14 (pvShfl_go (.inr (hty (.inr rfl)))) ins ha hi hc hf
  | pvBar2 => exact (pvBar2_step (mode := .inline) hsb (.inr h463)).step ins ha hi hc hf
  | pvSkip => exact (pvSkip_step (mode := .inline) hsb).step ins ha hi hc hf
  | pvElect => exact (pvElect_step (mode := .inline) hsb).step ins ha hi hc hf
  | pv j =>
    rcases j with ⟨_ | _ | _ | _ | _ | _ | _ | _ | n, hn⟩
    · exact (pv0_step (mode := .inline)).step ins ha hi hc hf
    · exact (pv1_step (mode := .inline)).step ins ha hi hc hf
    · exact (pv2_step (mode := .inline)).step ins ha hi hc hf
    · exact (pv3_step (mode := .inline)).step ins ha hi hc hf
    · exact (pv4_step (mode := .inline)).step ins ha hi hc hf
    · exact (pv5_step (mode := .inline)).step ins ha hi hc hf
    · exact (pv6_step (mode := .inline)).step ins ha hi hc hf
    · exact (pv7_step (mode := .inline)).step ins ha hi hc hf
    · omega
  | pvCommit1 => exact (pvCommit1_step (mode := .inline) hsb).step ins ha hi hc hf
  | pvCommit2 => exact (pvCommit2_step (mode := .inline) hsb).step ins ha hi hc hf
  | finBar => exact (finBar_step (mode := .inline)).step ins ha hi hc hf
  | finElect => exact (finElect_step (mode := .inline) hsb).step ins ha hi hc hf
  | finCommit => exact (finCommit_step (mode := .inline)).step ins ha hi hc hf
  | bar1 => exact (bar1_step (mode := .inline)).step ins ha hi hc hf
  | setMaxRegInc => exact (setMaxRegInc_step (mode := .inline)).step ins ha hi hc hf
  | dispatch => exact (dispatch_step (mode := .inline)).step ins ha hi hc hf

/-! ### The hand-offs with the dispatch loop -/

private theorem dLow_eq : Dispatch.regLow = 3 := by kernel_rfl
private theorem dWord_eq : Dispatch.regWarpWord = 465 := by kernel_rfl
private theorem dBase_eq : Dispatch.regSmemBase = 534 := by kernel_rfl

/-- **Entry hand-off**: the dispatch's state at the MMA entry (pc 2422) is the role's first
state, for the register file `R := t.regs` it hands over. -/
theorem entry_atD {Keep : (Nat → Option Value) → Prop} {x n : Nat} {t : TState}
    (h : Dispatch.AtD Keep L g x ⟨.mmaEntry, n⟩ t) :
    AtD L t.regs init t ∧ Inv init := by
  obtain ⟨hpc, hs, ha, hf, -, -, -, h534⟩ := h
  refine ⟨⟨hpc, hs, ha, hf, fun _ _ => rfl, ?_, trivial⟩, rfl⟩
  rw [regSmem_eq]
  rwa [dBase_eq] at h534

/-- The entry as a `Good` state of the machine. -/
theorem entry_good {Keep : (Nat → Option Value) → Prop} {x n : Nat} {t : TState}
    (h : Dispatch.AtD Keep L g x ⟨.mmaEntry, n⟩ t) :
    (machine t.regs L g).Good (some (machine t.regs L g).init) t := by
  obtain ⟨ha, hi⟩ := entry_atD h
  exact SiteMachine.good_of_atD (C := machine t.regs L g) ha hi

/-- The registers the dispatch reads at its head, at the role entry: the low-warp predicate and
the warp word. -/
theorem entry_regs {Keep : (Nat → Option Value) → Prop} {x n : Nat} {t : TState}
    (h : Dispatch.AtD Keep L g x ⟨.mmaEntry, n⟩ t) :
    t.regs 3 = some (.pred (decide (g % L.block < 32))) ∧ t.regs 465 = some (b32 x) := by
  obtain ⟨-, -, -, -, -, h3, h465, -⟩ := h
  rw [dLow_eq] at h3
  rw [dWord_eq] at h465
  exact ⟨h3, h465⟩

/-- **Exit contract**: a concrete state of the role's exit `.dispatch` is at the dispatch head
(pc 2337) with no sub-step, accumulator or fault, the registers of `keepRegs` as at the entry and
the shared base in `%r73`. -/
theorem exit_atD {d : D} {t : TState} (h : AtD L R d t) (hd : d.site = .dispatch) :
    t.pc = 2337 ∧ t.sub = 0 ∧ t.acc = [] ∧ t.fault = none ∧ KeepR R t.regs ∧
      t.regs 534 = some (b32 L.sharedBase) := by
  obtain ⟨hpc, hs, ha, hf, hK, hsm, -⟩ := h
  rw [hd] at hpc
  rw [regSmem_eq] at hsm
  exact ⟨hpc, hs, ha, hf, hK, hsm⟩

/-- **Exit hand-off**: at the role's exit the dispatch's head state holds again, for a `Keep`
predicate determined by the registers of `keepRegs` and an entry register file `R` that held the
dispatch's head registers. -/
theorem exit_dispatch {Keep : (Nat → Option Value) → Prop} {x n : Nat} {d : D} {t : TState}
    (h : AtD L R d t) (hd : d.site = .dispatch)
    (hK : ∀ regs, KeepR R regs → Keep regs)
    (h3 : R 3 = some (.pred (decide (g % L.block < 32)))) (h465 : R 465 = some (b32 x)) :
    Dispatch.AtD Keep L g x ⟨.head, n⟩ t := by
  obtain ⟨hpc, hs, ha, hf, hk, hsm⟩ := exit_atD h hd
  obtain ⟨k1, -, -, -, k5, -⟩ := keep_iff.mp hk
  refine ⟨hpc, hs, ha, hf, hK _ hk, ?_, ?_, ?_⟩
  · rw [dLow_eq, k1, h3]
  · rw [dWord_eq, k5, h465]
  · rw [dBase_eq, hsm]



end
end PTX.Kernels.InklingRelDecode.Proof.Ref.Mma
