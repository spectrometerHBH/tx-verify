-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.FlashAttn4Fwd.Data.CodeWindows
public import Kernels.FlashAttn4Fwd.Proof.Ref.MmaDef
import Kernels.FlashAttn4Fwd.Proof.Cert.Shard1
import Kernels.FlashAttn4Fwd.Proof.Cert.Shard2
import Kernels.FlashAttn4Fwd.Proof.Cert.Shard7
import Kernels.FlashAttn4Fwd.Proof.Cert.Shard9
import Lemmas.Hw.Isa.Tmpl
import Lemmas.V5.Core.Tmpl
import Mathlib.Tactic.FinCases
public import Lemmas.V5.Cert.ShardLookup
public import Lemmas.V5.Cert.SymExec
public import Lemmas.V5.Step.Combinators
public import Lemmas.V5.SiteStep.Sync
public import Lemmas.V5.SiteStep.Tc
public import Lemmas.V5.SiteStep.Mem
public import Lemmas.V5.Domain.Trace
public import Lemmas.Exec.Execution.EventFrameSource
public import Tactics.PccClose
public meta import Lean

public section

/-! # Shared MMA paths and continuations -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof.Mma

theorem kvSlot_lt (L : Launch) (i u : Nat) : kvSlot L i u < 6 := Nat.mod_lt _ (by decide)

end PTX.Kernels.FlashAttn4Fwd.Proof.Mma

namespace PTX.Kernels.FlashAttn4Fwd.Proof.Mma.V5
open Mma
open PTX PTX.Proof PTX.V5 PTX.V5.Core PTX.V5.Cert PTX.V5.Arith PTX.V5.Step

noncomputable section
set_option maxRecDepth 100000

/-! ## 1. Paths through a code lookup -/

/-- The instruction a lookup gives at `pc` (`ret` off the lookup). -/
@[expose] def lkCode (lk : Nat → Option Instr) (pc : Nat) : Instr := (lk pc).getD ⟨none, .ret⟩

/-- The path through the given PCs. -/
@[expose] def lkPath (lk : Nat → Option Instr) (pcs : List Nat) : List (Nat × Instr) :=
  pcs.map fun pc => (pc, lkCode lk pc)

/-- An instruction no assumption rewrites: off the segment and peer-bit sites, neither a
floating nor an approximate form. -/
@[expose] def plainIns (p : Nat × Instr) : Bool :=
  !(Assumptions.swExp2Sites.contains p.1) && !(Assumptions.peerBitSites.contains p.1) &&
    (Assumption.FloatForm.ofOp p.2.op).isNone && (Assumption.ApproxForm.ofOp p.2.op).isNone

/-- A path is good when its PCs are in the lookup and its instructions are plain. -/
@[expose] def goodPath (lk : Nat → Option Instr) (pcs : List Nat) : Bool :=
  pcs.all fun pc => (lk pc).isSome && plainIns (pc, lkCode lk pc)

/-- A lookup that agrees with the kernel's code. -/
@[expose] def LkOk (lk : Nat → Option Instr) : Prop :=
  ∀ {pc ins}, lk pc = some ins → kernel.code[pc]? = some ins

theorem lk_code {lk : Nat → Option Instr} (hlk : LkOk lk) {pc : Nat}
    (h : (lk pc).isSome = true) : kernel.code[pc]? = some (lkCode lk pc) := by
  obtain ⟨ins, hi⟩ := Option.isSome_iff_exists.mp h
  rw [hlk hi]; simp [lkCode, hi]

theorem goodPath_table {lk : Nat → Option Instr} (hlk : LkOk lk) {pcs : List Nat}
    (h : goodPath lk pcs = true) : checkCodeTable kernel (lkPath lk pcs) := by
  induction pcs with
  | nil => rfl
  | cons pc pcs ih =>
    simp only [goodPath, List.all_cons, Bool.and_eq_true] at h
    obtain ⟨⟨hs, -⟩, hr⟩ := h
    simp only [lkPath, List.map_cons, checkCodeTable, List.cons.injEq]
    exact ⟨lk_code hlk hs, ih (by simpa [goodPath] using hr)⟩

theorem execLocalA_asms {L : Launch} {g : Nat} {t : TState} {op : Op}
    (h : plainIns (t.pc, ⟨none, op⟩) = true) :
    execLocalA asms L g t op = execLocalA [] L g t op := by
  simp only [plainIns, Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true,
    Option.isNone_iff_eq_none] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  have h1' : t.pc ∉ Assumptions.swExp2Sites := fun hm => by simp at h1; exact h1 hm
  have h2' : t.pc ∉ Assumptions.peerBitSites := fun hm => by simp at h2; exact h2 hm
  rw [PTX.V5.Core.execLocalA_nil, execLocalA_noSegment, execLocalRule_of_none
    (asms_localRule_none h3 h4)]
  intro a ha
  simp only [asms, Assumptions.all, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first
    | rfl
    | (simp [Assumptions.swExp2, Assumption.segmentExact, h1']; done)
    | (unfold Assumptions.peerBit Assumption.pairEvenAt
       dsimp only
       rw [ite_eq_right_iff.mpr (fun hc => absurd (by simpa using hc.1) h2')])

theorem execInstr_asms {L : Launch} {g : Nat} {t : TState} {ins : Instr}
    (h : plainIns (t.pc, ins) = true) :
    execInstr asms L g ins t = execInstr [] L g ins t := by
  have h' : plainIns (t.pc, ⟨none, ins.op⟩) = true := h
  simp only [execInstr, execLocalA_asms h']

theorem execPath_asms {L : Launch} {g : Nat} :
    ∀ {path : List (Nat × Instr)} {t : TState}, path.all plainIns = true →
      execPath asms L g path t = execPath [] L g path t
  | [], _, _ => rfl
  | (pc, ins) :: rest, t, h => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    simp only [execPath]
    split
    · rename_i hpc
      subst hpc
      rw [execInstr_asms h.1]
      cases execInstr [] L g ins t with
      | none => rfl
      | some t1 => exact execPath_asms h.2
    · rfl

theorem goodPath_exec {lk : Nat → Option Instr} {L : Launch} {g : Nat} {pcs : List Nat}
    {t : TState} (h : goodPath lk pcs = true) :
    execPath asms L g (lkPath lk pcs) t = execPath [] L g (lkPath lk pcs) t := by
  apply execPath_asms
  induction pcs with
  | nil => rfl
  | cons pc pcs ih =>
    simp only [goodPath, List.all_cons, Bool.and_eq_true] at h
    simp only [lkPath, List.map_cons, List.all_cons, Bool.and_eq_true]
    exact ⟨h.1.2, ih h.2⟩

/-- A step that fires `e`, continues at `u` and runs a good path to `d'`. -/
theorem post_path {lk : Nat → Option Instr} (hlk : LkOk lk) {L : Launch} {g : Nat} {d d' : D}
    {e : Event} {u : TState} {pcs : List Nat} (hn : next L g d e = some (some d'))
    (hgp : goodPath lk pcs = true) (hi : Inv L g d' ∧ BaseOk d')
    (h : ∃ t', execPath [] L g (lkPath lk pcs) u = some t' ∧ AtD L g d' t') :
    Step.Post (machine L g) d e u := by
  obtain ⟨t', hx, ha⟩ := h
  exact Step.Post.lands (C := machine L g) hn (goodPath_table hlk hgp)
    ⟨t', by rw [goodPath_exec hgp]; exact hx, ha, hi⟩

/-! ## 2. Registers -/

/-- The registers of the prologue's hand-off. -/
@[expose] def baseRegs : List Nat :=
  [665, 666, 667, 668, 669, 309, 310, 311, 312, 3941, 3942, 3943, 3944, 337, 336, 338, 339, 308,
    342, 3936, 756, 340, 935, 3250, 343, 970, 3251, 956]

theorem base_frame {L : Launch} {g rk : Nat} {t t' : TState}
    (h : Prologue.Base L g 12 rk t) (hr : ∀ r ∈ baseRegs, t'.regs r = t.regs r) :
    Prologue.Base L g 12 rk t' := by
  have q := fun r (hm : r ∈ baseRegs) => hr r hm
  exact ⟨(q _ (by decide)).trans h.sk, (q _ (by decide)).trans h.nbDiv,
    (q _ (by decide)).trans h.nbMul, (q _ (by decide)).trans h.hDiv,
    (q _ (by decide)).trans h.hMul, (q _ (by decide)).trans h.nbS1,
    (q _ (by decide)).trans h.nbS2, (q _ (by decide)).trans h.hS1,
    (q _ (by decide)).trans h.hS2, (q _ (by decide)).trans h.map7,
    (q _ (by decide)).trans h.map6, (q _ (by decide)).trans h.map5,
    (q _ (by decide)).trans h.map4, (q _ (by decide)).trans h.smem,
    (q _ (by decide)).trans h.warp, (q _ (by decide)).trans h.parity,
    (q _ (by decide)).trans h.rank, (q _ (by decide)).trans h.mask,
    (q _ (by decide)).trans h.lead, (q _ (by decide)).trans h.cluster,
    (q _ (by decide)).trans h.bar16, (q _ (by decide)).trans h.bar128,
    (q _ (by decide)).trans h.bar160, (q _ (by decide)).trans h.bar192,
    (q _ (by decide)).trans h.bar240, (q _ (by decide)).trans h.bar256,
    (q _ (by decide)).trans h.bar272, (q _ (by decide)).trans h.bar320⟩

/-- The state after a path: the overlay of the path's writes on the registers of `t`. -/
theorem atD_over {L : Launch} {g : Nat} {d' : D} {t : TState} {m : List (Nat × Value)}
    {pc sub : Nat} {acc : List Value} {cf : Option Bool}
    (hB : Prologue.Base L g 12 (rankOf L g) t)
    (hfr : baseRegs.all (freshFrom (m.map Prod.fst)) = true) (hpc : pc = d'.site.pc)
    (hs : sub = d'.site.sub) (ha : acc = [])
    (hR : RegsHold ⟨pc, toRegsOver m t.regs, cf, sub, acc, none⟩ (regTbl L g d')) :
    AtD L g d' ⟨pc, toRegsOver m t.regs, cf, sub, acc, none⟩ :=
  ⟨hpc, hs, ha, rfl, base_frame hB fun r hr =>
    toRegsOver_of_fresh (List.all_eq_true.mp hfr r hr), hR⟩

/-! ## 3. Event continuations -/

section Fire
variable {A : List Assumption} {L : Launch} {g pc : Nat} {t u : TState} {e : Event}

/-- An instruction whose only continuation is `next t`. -/
@[expose] def AdvOp : Op → Prop
  | .setMaxReg .. | .tcMma .. | .tcCommit .. | .barSyncN .. | .tcRelinquish ..
  | .tcDealloc .. => True
  | _ => False

theorem fires_adv {op : Op} (h : AdvOp op)
    (hf : Fires pc (eventTmpl A L g t op) e (some u)) : u = PTX.next t := by
  have hm : EventFrame.CallbackFrame (· = PTX.next t) (eventTmpl A L g t op) := by
    cases op <;> simp only [AdvOp] at h
    all_goals
      simp only [eventTmpl, barTmpl, tcTmpl, SetMaxNReg.tmpl, mmaTmpl,
        mmaSmemTmpl, mmaTmemTmpl]
      repeat' first
        | rfl
        | exact True.intro
        | apply EventFrame.ofExec_frame
        | (apply EventFrame.allOk_bind; intro v)
        | (dsimp only; done)
        | (dsimp only)
        | split
  exact EventFrame.callbackFrame_fires (P := fun x => x = PTX.next t) hm hf

/-- A poll continues after writing its outcome to its predicate. -/
theorem fires_poll {p b : Nat} {off : Int} {par : Opnd} {acq : Bool} {sc : MbarScope}
    (hf : Fires pc (eventTmpl A L g t (.mbarWait p b off par acq sc)) e (some u)) :
    ∃ m q ok acq' sc', e.kind = .wait m q ok acq' sc' ∧ u = PTX.next (setReg t p (.pred ok)) := by
  simp only [eventTmpl, tmaTmpl, bind, Except.bind, pure, Except.pure] at hf
  cases hm : mbarLoc L g t b off with
  | error f => simp [hm, ofExec, Fires, widenMbarScope] at hf
  | ok m =>
    cases hq : readBits L g t 32 par with
    | error f => simp [hm, hq, ofExec, Fires, widenMbarScope] at hf
    | ok q =>
      simp only [hm, hq, ofExec, widenMbarScope] at hf
      cases acq <;> cases sc <;> split_ifs at hf
      all_goals
        obtain ⟨ok, he, ho⟩ := hf
        exact ⟨_, _, ok, _, _, by rw [he], Option.some.inj ho⟩

theorem fires_widen {m : Tmpl} {p : Nat}
    (hf : Fires pc (widenMbarScope A p m) e (some u)) : ∃ e', Fires pc m e' (some u) := by
  unfold widenMbarScope at hf
  split_ifs at hf
  · split at hf
    · exact ⟨_, rfl, hf.2⟩
    · obtain ⟨ok, -, ho⟩ := hf; exact ⟨_, ok, rfl, ho⟩
    · exact ⟨e, hf⟩
  · exact ⟨e, hf⟩

/-- An arrival without a state destination continues at `next t`. -/
theorem fires_arrive {b : Nat} {off : Int} {tx c : Opnd} {cl rel : Bool} {sc : MbarScope}
    (hf : Fires pc (eventTmpl A L g t (.mbarArrive b off tx c cl rel sc none)) e (some u)) :
    u = PTX.next t := by
  simp only [eventTmpl, tmaTmpl] at hf
  obtain ⟨e', hf'⟩ := fires_widen hf
  refine EventFrame.callbackFrame_fires (P := fun x => x = PTX.next t) ?_ hf'
  repeat' first
    | rfl
    | apply EventFrame.ofExec_frame
    | (apply EventFrame.allOk_bind; intro v)
    | split
/-- The state an election writes its predicate in: with the leader in `dst`, if any. -/
@[expose] def electPre (t : TState) : Option Nat → Nat → TState
  | none, _ => t
  | some d, ld => setReg t d (.bits 32 (BitVec.ofNat 64 ld))

/-- An election continues with its predicate set to the lane's election. -/
theorem fires_elect {ty : Option DType} {dst : Option Nat} {p : Nat} {mask : Opnd}
    (hf : Fires pc (eventTmpl A L g t (.warp ⟨.elect, ty, [dst, some p], [], some mask⟩)) e
      (some u)) :
    ∃ mk inst ld, e.kind = .elect mk inst ld ∧
      u = PTX.next (setReg (electPre t dst ld) p (.pred (laneOf L g == ld))) := by
  have hrule : WarpInstr.rule ⟨.elect, ty, [dst, some p], [], some mask⟩ = some .threadElect :=
    rfl
  simp only [eventTmpl, warpTmpl, hrule, electTmpl] at hf
  split at hf
  · simp [Fires] at hf
  · split_ifs at hf
    · obtain ⟨inst, ld, rfl, ho⟩ := hf
      refine ⟨_, inst, ld, rfl, (Option.some.inj ho).trans ?_⟩
      cases dst <;> rfl
    · simp [Fires] at hf

/-- A shuffle without a predicate continues with the received value in its destination. -/
theorem fires_shfl {mode : ShflMode} {ty : Option DType} {d : Nat} {a b c mask : Opnd}
    (hf : Fires pc (eventTmpl A L g t (.warp ⟨.shfl mode, ty, [some d], [a, b, c], some mask⟩))
      e (some u)) :
    ∃ av bv cv recv ok, e.kind = .shfl mode av bv cv recv ok ∧ u = PTX.next (setReg t d recv) := by
  have hrule : WarpInstr.rule ⟨.shfl mode, ty, [some d], [a, b, c], some mask⟩ =
      some .threadShfl := by cases mode <;> rfl
  simp only [eventTmpl, warpTmpl, hrule, shflTmpl] at hf
  split at hf
  · split_ifs at hf
    · obtain ⟨recv, ok, rfl, ho⟩ := hf
      exact ⟨_, _, _, recv, ok, rfl, Option.some.inj ho⟩
    · simp [Fires] at hf
    · simp [Fires] at hf
  all_goals simp [Fires] at hf
end Fire


/-! ## 4a. Word arithmetic of descriptors -/

theorem split_desc (lo : Nat) :
    splitValue 64 (desc lo) = (b32 (lo % 2 ^ 32),
      b32 ((lo + descHi * 2 ^ 32) % 2 ^ 64 / 2 ^ 32 % 2 ^ 32)) := by
  simp only [desc, b64, b32, splitValue, Nat.reduceDiv, truncBits_32_ofNat, BitVec.toNat_ofNat,
    Nat.add_mul_mod_self_right]

theorem desc_bytes (lo : Nat) : (desc lo).bytes = 8 := rfl

theorem join_bits (x y : BitVec 64) :
    joinValue (.bits 32 x) (.bits 32 y) = .bits 64 (x ||| y <<< 32) := by
  simp [joinValue]

@[pcc_arith] theorem or_shift32 {a b : Nat} (ha : a < 2 ^ 32) :
    a ||| b * 2 ^ 32 = a + b * 2 ^ 32 := by
  rw [Nat.or_comm, show b * 2 ^ 32 = b <<< 32 by rw [Nat.shiftLeft_eq]]
  rw [← Nat.shiftLeft_add_eq_or_of_lt ha, Nat.shiftLeft_eq]; omega

theorem and16383 {a : Nat} (ha : a < 16384) : a &&& 16383 = a := by
  rw [show (16383 : Nat) = 2 ^ 14 - 1 by rfl, Nat.and_two_pow_sub_one_eq_mod]; omega

theorem or65536 {a : Nat} (ha : a < 65536) : a ||| 65536 = a + 65536 := by
  rw [Nat.or_comm, show (65536 : Nat) = 1 <<< 16 by rfl,
    ← Nat.shiftLeft_add_eq_or_of_lt ha, Nat.shiftLeft_eq]; omega

theorem or_shl32 {a b : Nat} (ha : a < 2 ^ 32) :
    a ||| b <<< 32 % 2 ^ 64 = a + b * 2 ^ 32 % 2 ^ 64 := by
  have hc : b <<< 32 % 2 ^ 64 = (b % 2 ^ 32) <<< 32 := by
    rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq]; omega
  rw [hc, Nat.or_comm, ← Nat.shiftLeft_add_eq_or_of_lt ha, Nat.shiftLeft_eq]
  omega

/-- A packed descriptor word pair is the descriptor of its low word. -/
theorem join_desc {lo hi : BitVec 64} {y : Nat} (hl : lo.toNat = y)
    (hh : hi.toNat = descHi) (hy : y < 2 ^ 32) : Value.bits 64 (lo ||| hi <<< 32) = desc y := by
  have : lo ||| hi <<< 32 = BitVec.ofNat 64 (y + descHi * 2 ^ 32) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_or, BitVec.toNat_shiftLeft, hl, hh, or_shl32 hy, BitVec.toNat_ofNat]
    unfold descHi; omega
  rw [this]; rfl

theorem lo_add (x : Nat) (c : Int) :
    (truncBits 32 (truncBits 32 (BitVec.ofNat 64 x) + truncBits 32 (BitVec.ofInt 64 c))).toNat =
      (x % 2 ^ 32 + (c % 2 ^ 64).toNat) % 2 ^ 32 := by
  simp only [truncBits, BitVec.toNat_ofNat, BitVec.toNat_add, BitVec.toNat_ofInt]
  omega

theorem hi_const : (truncBits 32 (BitVec.ofInt 64 1073758272)).toNat = descHi := by
  decide

theorem hi_split {x : Nat} (hx : x < 2 ^ 32) :
    (BitVec.ofNat 64 ((x + descHi * 2 ^ 32) % 2 ^ 64 / 2 ^ 32 % 2 ^ 32)).toNat = descHi := by
  rw [BitVec.toNat_ofNat]; unfold descHi; omega

macro "lo_norm" : tactic => `(tactic| (try simp only [qLo, kLo, vLo, descHi, Bool.false_eq_true,
  ↓reduceIte, ite_true]))

theorem bits_b32 {x : BitVec 64} {y : Nat} (h : x.toNat = y) (hy : y < 2 ^ 64) :
    Value.bits 32 x = b32 y := by
  have : x = BitVec.ofNat 64 y := by
    apply BitVec.eq_of_toNat_eq; rw [h, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hy]
  rw [this]; rfl

/-- Close `some (.bits 32 x) = some (b32 y)`. -/
macro "word_close" : tactic => `(tactic| (
  apply congrArg some
  apply bits_b32
  all_goals first
    | (rw [lo_add]; simp only [Int.reduceNegSucc, Int.reducePow, Int.reduceMod,
        Int.reduceToNat])
    | rw [BitVec.toNat_ofNat]
    | skip
  all_goals (lo_norm <;> omega)))

/-- Close `some (.bits 64 (lo ||| hi <<< 32)) = some (desc y)`. -/
macro "desc_close" : tactic => `(tactic| (
  try simp only [join_bits]
  apply congrArg some
  apply join_desc
  all_goals first
    | (rw [lo_add]; simp only [Int.reduceNegSucc, Int.reducePow, Int.reduceMod,
        Int.reduceToNat])
    | rw [hi_const]
    | rw [hi_split]
    | rw [BitVec.toNat_ofNat]
    | skip
  all_goals (lo_norm <;> omega)))


/-! ## 5. Continuations as overlays -/

theorem next_mk {t : TState} {pc : Nat} (hpc : t.pc = pc) (hf : t.fault = none) :
    PTX.next t = ⟨pc + 1, toRegsOver [] t.regs, t.cf, t.sub, t.acc, none⟩ := by
  obtain ⟨pc, regs, cf, sub, acc, f⟩ := t
  simp only at hf hpc; subst hf hpc; rfl

theorem next_set_mk {t : TState} {r pc : Nat} {v : Value} (hpc : t.pc = pc)
    (hf : t.fault = none) :
    PTX.next (setReg t r v) =
      ⟨pc + 1, toRegsOver [(r, v)] t.regs, t.cf, t.sub, t.acc, none⟩ := by
  obtain ⟨pc, regs, cf, sub, acc, f⟩ := t
  simp only at hf hpc; subst hf hpc
  simp only [PTX.next, setReg, TState.mk.injEq, true_and, and_true]
  funext k
  by_cases hk : k = r
  · subst hk; simp [toRegsOver]
  · simp [toRegsOver, Function.update, hk]

theorem next_set2_mk {t : TState} {r r' pc : Nat} {v v' : Value} (hpc : t.pc = pc)
    (hf : t.fault = none) :
    PTX.next (setReg (setReg t r v) r' v') =
      ⟨pc + 1, toRegsOver [(r', v'), (r, v)] t.regs, t.cf, t.sub, t.acc, none⟩ := by
  obtain ⟨pc, regs, cf, sub, acc, f⟩ := t
  simp only at hf hpc; subst hf hpc
  simp only [PTX.next, setReg, TState.mk.injEq, true_and, and_true]
  funext k
  by_cases hk : k = r' <;> by_cases hk' : k = r <;> simp [toRegsOver, Function.update, hk, hk']

/-- An election's continuation, the lane's election evaluated to `b`. -/
theorem elect_mk {L : Launch} {g : Nat} {t : TState} {dst : Option Nat} {p pc ld : Nat}
    {b : Bool} (hpc : t.pc = pc) (hf : t.fault = none) (hb : (laneOf L g == ld) = b) :
    PTX.next (setReg (electPre t dst ld) p (.pred (laneOf L g == ld))) =
      ⟨pc + 1, toRegsOver ((p, .pred b) ::
        (match dst with | none => [] | some d => [(d, .bits 32 (BitVec.ofNat 64 ld))])) t.regs,
        t.cf, t.sub, t.acc, none⟩ := by
  rw [hb]
  cases dst with
  | none => exact next_set_mk hpc hf
  | some d => exact next_set2_mk hpc hf

/-- A predicate register written with `b` (a path overlay entry). -/
abbrev predW (p : Nat) (b : Bool) : Nat × Value := (p, .pred b)

/-- The destinations of the constant broadcasts (`shflDst k`) and of the Q descriptor's. -/
abbrev rSh0 : Nat := 884
abbrev rSh1 : Nat := 897
abbrev rSh2 : Nat := 924
abbrev rSh3 : Nat := 892
abbrev rSh4 : Nat := 917
abbrev rSh5 : Nat := 893
abbrev rSh6 : Nat := 922
abbrev rSh7 : Nat := 916
abbrev rSh8 : Nat := 918
abbrev rSh9 : Nat := 933
abbrev rSh10 : Nat := 947
abbrev rSh11 : Nat := 934
abbrev rSh12 : Nat := 946
abbrev rSh13 : Nat := 948
abbrev rQDst : Nat := 860

private theorem rSh_ok : rSh0 = shflDst 0 ∧ rSh1 = shflDst 1 ∧ rSh2 = shflDst 2 ∧
    rSh3 = shflDst 3 ∧ rSh4 = shflDst 4 ∧ rSh5 = shflDst 5 ∧ rSh6 = shflDst 6 ∧
    rSh7 = shflDst 7 ∧ rSh8 = shflDst 8 ∧ rSh9 = shflDst 9 ∧ rSh10 = shflDst 10 ∧
    rSh11 = shflDst 11 ∧ rSh12 = shflDst 12 ∧ rSh13 = shflDst 13 := by
  decide

/-- From a concrete state of `d` whose registers are overlaid with `w` at `pc`, the path through
`pcs` reaches a concrete state of `d'`. -/
@[expose] def Runs (lk : Nat → Option Instr) (L : Launch) (g : Nat) (d d' : D) (pc : Nat)
    (w : List (Nat × Value)) (pcs : List Nat) : Prop :=
  ∀ t, AtD L g d t → ∃ t', execPath [] L g (lkPath lk pcs)
    ⟨pc, toRegsOver w t.regs, t.cf, t.sub, t.acc, none⟩ = some t' ∧ AtD L g d' t'

theorem post_runs {lk : Nat → Option Instr} (hlk : LkOk lk) {L : Launch} {g : Nat} {d d' : D}
    {e : Event} {t u : TState} {pc : Nat} {w : List (Nat × Value)} {pcs : List Nat}
    (hn : next L g d e = some (some d')) (hgp : goodPath lk pcs = true)
    (hi : Inv L g d' ∧ BaseOk d') (hr : Runs lk L g d d' pc w pcs) (hat : AtD L g d t)
    (hu : u = ⟨pc, toRegsOver w t.regs, t.cf, t.sub, t.acc, none⟩) :
    Step.Post (machine L g) d e u :=
  post_path hlk hn hgp hi (hu ▸ hr t hat)

/-- Whether the goal is `execPath _ _ _ [] _ = _`. -/
meta def pathDone : Lean.Elab.Tactic.TacticM (Option Bool) := do
  let tgt ← Lean.instantiateMVars (← Lean.Elab.Tactic.getMainTarget)
  let some (_, lhs, _) := tgt.eq? | return none
  unless lhs.isAppOfArity ``PTX.V5.Cert.execPath 5 do return none
  let p ← Lean.Meta.whnfR (lhs.getArg! 3)
  return some (p.isAppOf ``List.nil)

/-- Step a path to its end, then close the empty path. -/
elab "mma_steps" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic => do
  let mut fuel := 400
  while fuel > 0 do
    fuel := fuel - 1
    match ← pathDone with
    | some true =>
      Lean.Elab.Tactic.evalTactic (← `(tactic| exact PTX.V5.Cert.execPath_nil _ _ _ _))
      return
    | some false =>
      Lean.Elab.Tactic.evalTactic (← `(tactic| pcc_unroll_step [$ts,*]))
    | none => throwError "mma_steps: not an execPath goal"

/-- Unfold the register table of a site into a conjunction of register equations. -/
macro "unfold_tbl" h:ident : tactic => `(tactic| simp only [regTbl, itemTbl, siteTbl, qTbl,
  s0Tbl, col0Tbl, col128Tbl, vTbl, tripTbl, kTbl, lastTbl, qkTbl, pvTbl, RegsHold,
  List.cons_append, List.nil_append, List.append_nil, qLow, decide_true, decide_false,
  Bool.or_true, Bool.true_or, Bool.or_false, Bool.false_or, and_true, Fin.isValue, Fin.reduceEq,
  Site.sub, shflDst, shflSrc, rCMask, blk, rQDesc, Fin.coe_ofNat_eq_mod, Nat.reduceMod,
  Nat.reduceAdd, Nat.reduceMul, Nat.reduceEqDiff, ↓reduceIte] at $h:ident)

/-- Unfold the register table of the goal. -/
macro "unfold_goal" : tactic => `(tactic| simp only [regTbl, itemTbl, siteTbl, qTbl,
  s0Tbl, col0Tbl, col128Tbl, vTbl, tripTbl, kTbl, lastTbl, qkTbl, pvTbl, RegsHold,
  List.cons_append, List.nil_append, List.append_nil, qLow, decide_true, decide_false,
  Bool.or_true, Bool.true_or, Bool.or_false, Bool.false_or, and_true, Fin.isValue, Fin.reduceEq,
  shflDst, shflSrc, rCMask, blk, rQDesc, Fin.coe_ofNat_eq_mod, Nat.reduceMod, Nat.reduceAdd,
  Nat.reduceMul, Nat.reduceEqDiff, ↓reduceIte, Nat.add_one_ne_zero])

theorem and_16383 (a : Nat) : a &&& 16383 = a % 16384 := by
  rw [show (16383 : Nat) = 2 ^ 14 - 1 by rfl, Nat.and_two_pow_sub_one_eq_mod]

theorem xor_one {p : Nat} (h : p < 2) : p ^^^ 1 = 1 - p := by
  rcases (by omega : p = 0 ∨ p = 1) with rfl | rfl <;> rfl

/-! ## 4b. The ring and the loop counters -/

theorem shb {P : Params} {L : Launch} {mem0 : Mem0} (hpre : Pre P L mem0) :
    L.sharedBase + 232448 ≤ 2 ^ 18 ∧ L.sharedBase % 1024 = 0 :=
  ⟨by have h := hpre.sharedRange; unfold sharedBytes at h; exact h, hpre.sharedAlignment⟩

theorem kvPar_lt (L : Launch) (i u : Nat) : kvPar L i u < 2 := Nat.mod_lt _ (by decide)

theorem kvSlot_succ (L : Launch) (i u : Nat) :
    kvSlot L i (u + 1) = if kvSlot L i u = 5 then 0 else kvSlot L i u + 1 := by
  by_cases h : kvSlot L i u = 5
  · simp only [h, ↓reduceIte]; simp only [kvSlot, kvUse] at h ⊢; omega
  · simp only [h, ↓reduceIte]; simp only [kvSlot, kvUse] at h ⊢; omega

theorem kvPar_succ (L : Launch) (i u : Nat) :
    kvPar L i (u + 1) = if kvSlot L i u = 5 then 1 - kvPar L i u else kvPar L i u := by
  by_cases h : kvSlot L i u = 5
  · simp only [h, ↓reduceIte]; simp only [kvPar, kvSlot, kvUse] at h ⊢; omega
  · simp only [h, ↓reduceIte]; simp only [kvPar, kvSlot, kvUse] at h ⊢; omega

/-! Rewrites inside the decisions of `setp` (whose instances are not canonical). -/

theorem inc_toNat {x : Nat} (hx : x < 6) : (truncBits 32 (truncBits 32 (BitVec.ofNat 64 x) +
    truncBits 32 (BitVec.ofInt 64 ((1 : Nat) : Int)))).toNat = x + 1 := by
  simp only [truncBits, BitVec.toNat_ofNat, BitVec.toNat_add, BitVec.toNat_ofInt]; omega

theorem six : (truncBits 32 (BitVec.ofInt 64
    (@OfNat.ofNat Int (nat_lit 6) (@instOfNatAtLeastTwo Int (nat_lit 6) _ _)))).toNat = 6 := by
  decide

theorem six' : (truncBits 32 (BitVec.ofInt 64 6)).toNat = 6 := by decide

theorem ts_ofNat {n : Nat} (h : n < 2 ^ 31) :
    toSigned 32 (truncBits 32 (BitVec.ofNat 64 n)) = n := by
  rw [truncBits_32_ofNat, toSigned_ofNat_of_lt (by decide) (by omega), Nat.mod_eq_of_lt (by omega)]

theorem ts_one : toSigned 32 (truncBits 32 (BitVec.ofInt 64 ((1 : Nat) : Int))) = 1 := by decide

theorem inc_toNat' {x : Nat} (hx : x + 1 < 2 ^ 32) : (truncBits 32 (truncBits 32
    (BitVec.ofNat 64 x) + truncBits 32 (BitVec.ofInt 64 ((1 : Nat) : Int)))).toNat = x + 1 := by
  simp only [truncBits, BitVec.toNat_ofNat, BitVec.toNat_add, BitVec.toNat_ofInt]; omega

theorem t32_toNat {n : Nat} (h : n < 2 ^ 32) : (truncBits 32 (BitVec.ofNat 64 n)).toNat = n := by
  simp only [truncBits, BitVec.toNat_ofNat]; omega

theorem t32_zero : (truncBits 32 (BitVec.ofInt 64 ((0 : Nat) : Int))).toNat = 0 := by decide

theorem pPar_succ (L : Launch) (i t : Nat) : pPar L i (t + 1) = 1 - pPar L i t := by
  simp only [pPar]; omega

theorem pPar_lt (L : Launch) (i t : Nat) : pPar L i t < 2 := Nat.mod_lt _ (by decide)

theorem kvUse_item {L : Launch} {i t : Nat} (ht : t + 1 = trips L) :
    kvUse L (i + 1) 0 = kvUse L i (1 + 2 * t + 1) := by
  simp only [kvUse, kvBase, Nat.mul_succ]; omega

theorem kvSlot_item {L : Launch} {i t : Nat} (ht : t + 1 = trips L) :
    kvSlot L (i + 1) 0 = kvSlot L i (1 + 2 * t + 1) := by
  simp only [kvSlot, kvUse_item ht]

theorem kvPar_item {L : Launch} {i t : Nat} (ht : t + 1 = trips L) :
    kvPar L (i + 1) 0 = kvPar L i (1 + 2 * t + 1) := by
  simp only [kvPar, kvUse_item ht]

theorem pPar_item {L : Launch} {i t : Nat} (ht : t + 1 = trips L) :
    pPar L (i + 1) 0 = 1 - pPar L i t := by
  simp only [pPar, pBase, Nat.mul_succ]; omega

theorem work_succ' (L : Launch) (g i : Nat) : work L g (i + 1) = work L g i + clusters L := by
  simp only [work, Nat.succ_mul]; omega

theorem add_word {a b : Nat} (h : a + b < 2 ^ 32) :
    truncBits 32 (truncBits 32 (BitVec.ofNat 64 a) + truncBits 32 (BitVec.ofNat 64 b)) =
      BitVec.ofNat 64 (a + b) := by
  apply BitVec.eq_of_toNat_eq
  simp only [truncBits, BitVec.toNat_ofNat, BitVec.toNat_add]; omega

theorem inc_word {a : Nat} (h : a + 1 < 2 ^ 32) :
    truncBits 32 (truncBits 32 (BitVec.ofNat 64 a) +
      truncBits 32 (BitVec.ofInt 64 ((1 : Nat) : Int))) = BitVec.ofNat 64 (a + 1) := by
  apply BitVec.eq_of_toNat_eq
  simp only [truncBits, BitVec.toNat_ofNat, BitVec.toNat_add, BitVec.toNat_ofInt]; omega

/-- Close `some (.bits w x) = some (.bits w y)` through the words' numbers. -/
macro "bv_close" : tactic => `(tactic| (
  simp only [b32, Prologue.sb, Option.some.injEq, Value.bits.injEq, true_and]
  apply BitVec.eq_of_toNat_eq
  simp (disch := omega) only [truncBits, BitVec.toNat_ofNat, BitVec.toNat_add,
    BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, and_16383,
    or65536, xor_one, Nat.xor_zero, Nat.mod_eq_of_lt,
    BitVec.toNat_ofInt, ite_false, ite_true, ↓reduceIte, Nat.shiftLeft_eq, BitVec.toNat_and,
    BitVec.toNat_or, BitVec.toNat_xor, qLo, kLo, vLo, Bool.false_eq_true, Nat.reducePow,
    Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, Int.reduceMod, Int.reduceToNat,
    Int.reduceNegSucc, Int.reducePow,
    Nat.reduceMod, Nat.reduceLeDiff, Nat.reduceMul, Nat.reduceAdd]
  omega))

/-- Close `some (.pred (decide p)) = some (.pred (decide q))` by cases. -/
macro "pred_close" : tactic => `(tactic| (
  simp only [Option.some.injEq, Value.pred.injEq, decide_eq_decide]
  split_ifs with h <;> simp [h, truncBits]))

/-- Close one register equation of a target table. -/
macro "reg_close" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic| first
  | with_reducible rfl
  | desc_close
  | word_close
  | bv_close
  | pred_close
  | (pcc_norm [b32, Prologue.sb, $ts,*]; done))

end
end PTX.Kernels.FlashAttn4Fwd.Proof.Mma.V5

namespace PTX.Kernels.FlashAttn4Fwd.Proof.Mma
open PTX PTX.Proof PTX.V5 PTX.V5.Core PTX.V5.Cert PTX.V5.Arith PTX.V5.Step Mma.V5

noncomputable section
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-- The instruction at `pc` in the shards the MMA warp's paths cross. -/
@[expose] def mlook (pc : Nat) : Option Instr :=
  if pc < 1024 then shardInstr Decoded.window1 512 pc
  else if pc < 1536 then shardInstr Decoded.window2 1024 pc
  else if pc < 4096 then shardInstr Decoded.window7 3584 pc
  else shardInstr Decoded.window9 4608 pc

theorem mlook_ok : LkOk mlook := fun {pc ins} h => by
  unfold mlook at h
  split at h
  · exact shard_code Cert.Shard1.shardCode_ok h
  · split at h
    · exact shard_code Cert.Shard2.shardCode_ok h
    · split at h
      · exact shard_code Cert.Shard7.shardCode_ok h
      · exact shard_code Cert.Shard9.shardCode_ok h

open Lean Meta in
dsimproc_decl reduceMPath (lkPath mlook _) := fun e => do
  if e.hasFVar || e.hasMVar then return .continue
  return .done (← withTransparency .all (reduce e))

open Lean Meta in
dsimproc_decl reduceMCode (lkCode mlook _) := fun e => do
  if e.hasFVar || e.hasMVar then return .continue
  return .done (← withTransparency .all (reduce e))

theorem code_at {pc : Nat} (h : (mlook pc).isSome = true) :
    kernel.code[pc]? = some (lkCode mlook pc) := lk_code mlook_ok h

-- Run the path from the continuation to the target state and close its registers.
set_option hygiene false in
macro "mma_land" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic| (
  simp only [reduceMPath, Int.ofNat_eq_natCast, Nat.cast_ofNat]
  apply Exists.intro; constructor
  · mma_steps [hR, hB.sk, hB.smem, hB.warp, hB.parity, hB.rank, hB.mask, hB.lead, hB.cluster,
      hB.bar16, hB.bar128, hB.bar160, hB.bar192, hB.bar240, hB.bar256, hB.bar272, hB.bar320,
      Prologue.sb, $ts,*]
  · refine atD_over hB ?_ (by dsimp only <;> decide +kernel)
      (by first | (rw [hs] <;> rfl) | rfl) (by first | rfl | exact ha) ?_
    · simp only [List.map_cons, List.map_nil] <;> decide
    unfold_goal
    all_goals try simp only [PTX.V5.Tactics.reduceToRegsOver, hR, hB.smem, Prologue.sb,
      and_true, true_and]
    all_goals try and_intros
    all_goals reg_close [$ts,*]))

-- Open a site's concrete state.
set_option hygiene false in
macro "mma_open" : tactic => `(tactic| (
  obtain ⟨hpc, hs, ha, hflt, hB, hR⟩ := hat
  unfold_tbl hR))

-- Prove a `Runs` obligation.
set_option hygiene false in
macro "mma_run" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic| (
  intro t hat
  mma_open
  mma_land [$ts,*]))

theorem guard_true {t : TState} {p : Nat} (h : t.regs p = some (.pred true)) :
    guardHolds t (some (p, false)) = .ok true := by
  simp [guardHolds, readReg, h, bind, Except.bind, pure, Except.pure]

end
end PTX.Kernels.FlashAttn4Fwd.Proof.Mma
