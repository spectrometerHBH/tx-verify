-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.FlashAttn4Fwd.Proof.Ref.MmaDef
import Kernels.FlashAttn4Fwd.Proof.Cert.Shard1
import Kernels.FlashAttn4Fwd.Proof.Cert.Shard2
import Kernels.FlashAttn4Fwd.Proof.Cert.Shard7
import Kernels.FlashAttn4Fwd.Proof.Cert.Shard9
import Lemmas.Isa.Tmpl
import Lemmas.V5.Core.Tmpl
import Mathlib.Tactic.FinCases
public import Lemmas.V5.Cert.ShardLookup
public import Lemmas.V5.Cert.SymExec
public import Lemmas.V5.Step.Combinators
public import Lemmas.V5.SiteStep.Sync
public import Lemmas.V5.SiteStep.Tc
public import Lemmas.V5.SiteStep.Mem
public import Lemmas.V5.Domain.Trace
public import Lemmas.Execution.EventFrameSource
public import Tactics.PccClose
public meta import Lean

public section

/-! # The MMA warp's steps (V5)

Every state of the MMA warp's site machine (`Mma.machine`) steps (`steps`), and the dispatch's
hand-off is the machine's first state (`entry`). A step fires the site's event and runs the
local code to the next site along a path of the code shards (`mpath`), evaluated by `pcc_*`
symbolic execution over the registers of the state (`regTbl`, overlaid on the thread's
registers). -/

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
private def mlook (pc : Nat) : Option Instr :=
  if pc < 1024 then shardInstr Cert.Shard1.shardCode 512 pc
  else if pc < 1536 then shardInstr Cert.Shard2.shardCode 1024 pc
  else if pc < 4096 then shardInstr Cert.Shard7.shardCode 3584 pc
  else shardInstr Cert.Shard9.shardCode 4608 pc

private theorem mlook_ok : LkOk mlook := fun {pc ins} h => by
  unfold mlook at h
  split at h
  · exact shard_code Cert.Shard1.shardCode_ok h
  · split at h
    · exact shard_code Cert.Shard2.shardCode_ok h
    · split at h
      · exact shard_code Cert.Shard7.shardCode_ok h
      · exact shard_code Cert.Shard9.shardCode_ok h

open Lean Meta in
dsimproc_decl reduceMPathA (lkPath mlook _) := fun e => do
  if e.hasFVar || e.hasMVar then return .continue
  return .done (← withTransparency .all (reduce e))

open Lean Meta in
dsimproc_decl reduceMCodeA (lkCode mlook _) := fun e => do
  if e.hasFVar || e.hasMVar then return .continue
  return .done (← withTransparency .all (reduce e))

private theorem code_at {pc : Nat} (h : (mlook pc).isSome = true) :
    kernel.code[pc]? = some (lkCode mlook pc) := lk_code mlook_ok h

-- Run the path from the continuation to the target state and close its registers.
set_option hygiene false in
local macro "mma_land" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic| (
  simp only [reduceMPathA, Int.ofNat_eq_natCast, Nat.cast_ofNat]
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
local macro "mma_open" : tactic => `(tactic| (
  obtain ⟨hpc, hs, ha, hflt, hB, hR⟩ := hat
  unfold_tbl hR))

-- Prove a `Runs` obligation.
set_option hygiene false in
local macro "mma_run" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic| (
  intro t hat
  mma_open
  mma_land [$ts,*]))

private theorem guard_true {t : TState} {p : Nat} (h : t.regs p = some (.pred true)) :
    guardHolds t (some (p, false)) = .ok true := by
  simp [guardHolds, readReg, h, bind, Except.bind, pure, Except.pure]

section Steps
variable {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat}

private theorem run_qWait0_ok (hpre : Pre P L mem0) (i tr : Nat) (base : Value) :
    Runs mlook L g ⟨.qWait 0, i, tr, base⟩ ⟨.kvWait 0, i, tr, base⟩ 596
      [predW 5353 true]
      ([596, 598, 599, 600]) := by
  obtain ⟨hsb, hal⟩ := shb hpre
  have hs0 := kvSlot_lt L i 0
  have hs1 := kvSlot_lt L i (1 + 2 * tr)
  have hs2 := kvSlot_lt L i (2 + 2 * tr)
  mma_run []

private theorem run_qWait0_fail (hpre : Pre P L mem0) (i tr : Nat) (base : Value) :
    Runs mlook L g ⟨.qWait 0, i, tr, base⟩ ⟨.qWait 0, i, tr, base⟩ 596
      [predW 5353 false]
      ([596, 597]) := by
  obtain ⟨hsb, hal⟩ := shb hpre
  have hs0 := kvSlot_lt L i 0
  have hs1 := kvSlot_lt L i (1 + 2 * tr)
  have hs2 := kvSlot_lt L i (2 + 2 * tr)
  mma_run []

theorem step_qWait0 (hpre : Pre P L mem0) (i tr : Nat) (base : Value) :
    (machine L g).StepAt ⟨.qWait 0, i, tr, base⟩ := by
  have hc := code_at (pc := 595) (by decide)
  simp only [reduceMCodeA] at hc
  refine stepAt_of_post hc rfl (fun _ _ => rfl) ?_
  intro t e u hat hi hf
  obtain ⟨m, q, ok, acq, sc, he, rfl⟩ := fires_poll hf
  cases ok
  · refine post_runs mlook_ok ?_ ?_ ?_ (run_qWait0_fail hpre i tr base) hat
      (next_set_mk (show t.pc = 595 from hat.1) hat.2.2.2.1)
    · simp [next, he]
    · decide
    · exact hi
  · refine post_runs mlook_ok ?_ ?_ ?_ (run_qWait0_ok hpre i tr base) hat
      (next_set_mk (show t.pc = 595 from hat.1) hat.2.2.2.1)
    · simp [next, he, kvNext, pNext, p2Next, pvGrp, afterGrp]
    · decide
    · exact ⟨⟨hi.1.t, hi.1.i, hi.1.trip⟩, nofun⟩

private theorem run_qWait1_ok (hpre : Pre P L mem0) (i tr : Nat) (base : Value) :
    Runs mlook L g ⟨.qWait 1, i, tr, base⟩ ⟨.shfl 2, i, tr, base⟩ 671
      [predW 5371 true]
      ([671, 673]) := by
  obtain ⟨hsb, hal⟩ := shb hpre
  have hs0 := kvSlot_lt L i 0
  have hs1 := kvSlot_lt L i (1 + 2 * tr)
  have hs2 := kvSlot_lt L i (2 + 2 * tr)
  mma_run []

private theorem run_qWait1_fail (hpre : Pre P L mem0) (i tr : Nat) (base : Value) :
    Runs mlook L g ⟨.qWait 1, i, tr, base⟩ ⟨.qWait 1, i, tr, base⟩ 671
      [predW 5371 false]
      ([671, 672]) := by
  obtain ⟨hsb, hal⟩ := shb hpre
  have hs0 := kvSlot_lt L i 0
  have hs1 := kvSlot_lt L i (1 + 2 * tr)
  have hs2 := kvSlot_lt L i (2 + 2 * tr)
  mma_run []

theorem step_qWait1 (hpre : Pre P L mem0) (i tr : Nat) (base : Value) :
    (machine L g).StepAt ⟨.qWait 1, i, tr, base⟩ := by
  have hc := code_at (pc := 670) (by decide)
  simp only [reduceMCodeA] at hc
  refine stepAt_of_post hc rfl (fun _ _ => rfl) ?_
  intro t e u hat hi hf
  obtain ⟨m, q, ok, acq, sc, he, rfl⟩ := fires_poll hf
  cases ok
  · refine post_runs mlook_ok ?_ ?_ ?_ (run_qWait1_fail hpre i tr base) hat
      (next_set_mk (show t.pc = 670 from hat.1) hat.2.2.2.1)
    · simp [next, he]
    · decide
    · exact hi
  · refine post_runs mlook_ok ?_ ?_ ?_ (run_qWait1_ok hpre i tr base) hat
      (next_set_mk (show t.pc = 670 from hat.1) hat.2.2.2.1)
    · simp [next, he, kvNext, pNext, p2Next, pvGrp, afterGrp]
    · decide
    · exact ⟨⟨hi.1.t, hi.1.i, hi.1.trip⟩, nofun⟩

private theorem run_kvWait0_ok (hpre : Pre P L mem0) (i tr : Nat) (base : Value) :
    Runs mlook L g ⟨.kvWait 0, i, tr, base⟩ ⟨.shfl 0, i, tr, base⟩ 602
      [predW 5354 true]
      ([602, 604, 605, 606, 607, 608, 609]) := by
  obtain ⟨hsb, hal⟩ := shb hpre
  have hs0 := kvSlot_lt L i 0
  have hs1 := kvSlot_lt L i (1 + 2 * tr)
  have hs2 := kvSlot_lt L i (2 + 2 * tr)
  mma_run []

private theorem run_kvWait0_fail (hpre : Pre P L mem0) (i tr : Nat) (base : Value) :
    Runs mlook L g ⟨.kvWait 0, i, tr, base⟩ ⟨.kvWait 0, i, tr, base⟩ 602
      [predW 5354 false]
      ([602, 603]) := by
  obtain ⟨hsb, hal⟩ := shb hpre
  have hs0 := kvSlot_lt L i 0
  have hs1 := kvSlot_lt L i (1 + 2 * tr)
  have hs2 := kvSlot_lt L i (2 + 2 * tr)
  mma_run []

theorem step_kvWait0 (hpre : Pre P L mem0) (i tr : Nat) (base : Value) :
    (machine L g).StepAt ⟨.kvWait 0, i, tr, base⟩ := by
  have hc := code_at (pc := 601) (by decide)
  simp only [reduceMCodeA] at hc
  refine stepAt_of_post hc rfl (fun _ _ => rfl) ?_
  intro t e u hat hi hf
  obtain ⟨m, q, ok, acq, sc, he, rfl⟩ := fires_poll hf
  cases ok
  · refine post_runs mlook_ok ?_ ?_ ?_ (run_kvWait0_fail hpre i tr base) hat
      (next_set_mk (show t.pc = 601 from hat.1) hat.2.2.2.1)
    · simp [next, he]
    · decide
    · exact hi
  · refine post_runs mlook_ok ?_ ?_ ?_ (run_kvWait0_ok hpre i tr base) hat
      (next_set_mk (show t.pc = 601 from hat.1) hat.2.2.2.1)
    · simp [next, he, kvNext, pNext, p2Next, pvGrp, afterGrp]
    · decide
    · exact ⟨⟨hi.1.t, hi.1.i, hi.1.trip⟩, nofun⟩

private theorem run_kvWait1_ok (hpre : Pre P L mem0) (i tr : Nat) (base : Value) :
    Runs mlook L g ⟨.kvWait 1, i, tr, base⟩ ⟨.pWait 0, i, tr, base⟩ 752
      [predW 5388 true]
      ([752]) := by
  obtain ⟨hsb, hal⟩ := shb hpre
  have hs0 := kvSlot_lt L i 0
  have hs1 := kvSlot_lt L i (1 + 2 * tr)
  have hs2 := kvSlot_lt L i (2 + 2 * tr)
  mma_run []

private theorem run_kvWait1_fail (hpre : Pre P L mem0) (i tr : Nat) (base : Value) :
    Runs mlook L g ⟨.kvWait 1, i, tr, base⟩ ⟨.kvWait 1, i, tr, base⟩ 752
      [predW 5388 false]
      ([752, 753]) := by
  obtain ⟨hsb, hal⟩ := shb hpre
  have hs0 := kvSlot_lt L i 0
  have hs1 := kvSlot_lt L i (1 + 2 * tr)
  have hs2 := kvSlot_lt L i (2 + 2 * tr)
  mma_run []

theorem step_kvWait1 (hpre : Pre P L mem0) (i tr : Nat) (base : Value) :
    (machine L g).StepAt ⟨.kvWait 1, i, tr, base⟩ := by
  have hc := code_at (pc := 751) (by decide)
  simp only [reduceMCodeA] at hc
  refine stepAt_of_post hc rfl (fun _ _ => rfl) ?_
  intro t e u hat hi hf
  obtain ⟨m, q, ok, acq, sc, he, rfl⟩ := fires_poll hf
  cases ok
  · refine post_runs mlook_ok ?_ ?_ ?_ (run_kvWait1_fail hpre i tr base) hat
      (next_set_mk (show t.pc = 751 from hat.1) hat.2.2.2.1)
    · simp [next, he]
    · decide
    · exact hi
  · refine post_runs mlook_ok ?_ ?_ ?_ (run_kvWait1_ok hpre i tr base) hat
      (next_set_mk (show t.pc = 751 from hat.1) hat.2.2.2.1)
    · simp [next, he, kvNext, pNext, p2Next, pvGrp, afterGrp]
    · decide
    · exact ⟨⟨hi.1.t, hi.1.i, hi.1.trip⟩, nofun⟩

private theorem run_kvWait2_ok (hpre : Pre P L mem0) (i tr : Nat) (base : Value) :
    Runs mlook L g ⟨.kvWait 2, i, tr, base⟩ ⟨.shfl 6, i, tr, base⟩ 809
      [predW 5400 true]
      ([809, 811, 812, 813, 814, 815, 816]) := by
  obtain ⟨hsb, hal⟩ := shb hpre
  have hs0 := kvSlot_lt L i 0
  have hs1 := kvSlot_lt L i (1 + 2 * tr)
  have hs2 := kvSlot_lt L i (2 + 2 * tr)
  mma_run []

private theorem run_kvWait2_fail (hpre : Pre P L mem0) (i tr : Nat) (base : Value) :
    Runs mlook L g ⟨.kvWait 2, i, tr, base⟩ ⟨.kvWait 2, i, tr, base⟩ 809
      [predW 5400 false]
      ([809, 810]) := by
  obtain ⟨hsb, hal⟩ := shb hpre
  have hs0 := kvSlot_lt L i 0
  have hs1 := kvSlot_lt L i (1 + 2 * tr)
  have hs2 := kvSlot_lt L i (2 + 2 * tr)
  mma_run []

theorem step_kvWait2 (hpre : Pre P L mem0) (i tr : Nat) (base : Value) :
    (machine L g).StepAt ⟨.kvWait 2, i, tr, base⟩ := by
  have hc := code_at (pc := 808) (by decide)
  simp only [reduceMCodeA] at hc
  refine stepAt_of_post hc rfl (fun _ _ => rfl) ?_
  intro t e u hat hi hf
  obtain ⟨m, q, ok, acq, sc, he, rfl⟩ := fires_poll hf
  cases ok
  · refine post_runs mlook_ok ?_ ?_ ?_ (run_kvWait2_fail hpre i tr base) hat
      (next_set_mk (show t.pc = 808 from hat.1) hat.2.2.2.1)
    · simp [next, he]
    · decide
    · exact hi
  · refine post_runs mlook_ok ?_ ?_ ?_ (run_kvWait2_ok hpre i tr base) hat
      (next_set_mk (show t.pc = 808 from hat.1) hat.2.2.2.1)
    · simp [next, he, kvNext, pNext, p2Next, pvGrp, afterGrp]
    · decide
    · exact ⟨⟨hi.1.t, hi.1.i, hi.1.trip⟩, nofun⟩

private theorem run_kvWait3_ok (hpre : Pre P L mem0) (i tr : Nat) (base : Value) :
    Runs mlook L g ⟨.kvWait 3, i, tr, base⟩ ⟨.pWait 2, i, tr, base⟩ 1004
      [predW 5444 true]
      ([1004]) := by
  obtain ⟨hsb, hal⟩ := shb hpre
  have hs0 := kvSlot_lt L i 0
  have hs1 := kvSlot_lt L i (1 + 2 * tr)
  have hs2 := kvSlot_lt L i (2 + 2 * tr)
  mma_run []

private theorem run_kvWait3_fail (hpre : Pre P L mem0) (i tr : Nat) (base : Value) :
    Runs mlook L g ⟨.kvWait 3, i, tr, base⟩ ⟨.kvWait 3, i, tr, base⟩ 1004
      [predW 5444 false]
      ([1004, 1005]) := by
  obtain ⟨hsb, hal⟩ := shb hpre
  have hs0 := kvSlot_lt L i 0
  have hs1 := kvSlot_lt L i (1 + 2 * tr)
  have hs2 := kvSlot_lt L i (2 + 2 * tr)
  mma_run []

theorem step_kvWait3 (hpre : Pre P L mem0) (i tr : Nat) (base : Value) :
    (machine L g).StepAt ⟨.kvWait 3, i, tr, base⟩ := by
  have hc := code_at (pc := 1003) (by decide)
  simp only [reduceMCodeA] at hc
  refine stepAt_of_post hc rfl (fun _ _ => rfl) ?_
  intro t e u hat hi hf
  obtain ⟨m, q, ok, acq, sc, he, rfl⟩ := fires_poll hf
  cases ok
  · refine post_runs mlook_ok ?_ ?_ ?_ (run_kvWait3_fail hpre i tr base) hat
      (next_set_mk (show t.pc = 1003 from hat.1) hat.2.2.2.1)
    · simp [next, he]
    · decide
    · exact hi
  · refine post_runs mlook_ok ?_ ?_ ?_ (run_kvWait3_ok hpre i tr base) hat
      (next_set_mk (show t.pc = 1003 from hat.1) hat.2.2.2.1)
    · simp [next, he, kvNext, pNext, p2Next, pvGrp, afterGrp]
    · decide
    · exact ⟨⟨hi.1.t, hi.1.i, hi.1.trip⟩, nofun⟩

private theorem run_pWait0_ok (hpre : Pre P L mem0) (i tr : Nat) (base : Value) :
    Runs mlook L g ⟨.pWait 0, i, tr, base⟩ ⟨.shfl 3, i, tr, base⟩ 755
      [predW 5389 true]
      ([755, 757, 758, 759, 760, 761, 762]) := by
  obtain ⟨hsb, hal⟩ := shb hpre
  have hs0 := kvSlot_lt L i 0
  have hs1 := kvSlot_lt L i (1 + 2 * tr)
  have hs2 := kvSlot_lt L i (2 + 2 * tr)
  mma_run []

private theorem run_pWait0_fail (hpre : Pre P L mem0) (i tr : Nat) (base : Value) :
    Runs mlook L g ⟨.pWait 0, i, tr, base⟩ ⟨.pWait 0, i, tr, base⟩ 755
      [predW 5389 false]
      ([755, 756]) := by
  obtain ⟨hsb, hal⟩ := shb hpre
  have hs0 := kvSlot_lt L i 0
  have hs1 := kvSlot_lt L i (1 + 2 * tr)
  have hs2 := kvSlot_lt L i (2 + 2 * tr)
  mma_run []

theorem step_pWait0 (hpre : Pre P L mem0) (i tr : Nat) (base : Value) :
    (machine L g).StepAt ⟨.pWait 0, i, tr, base⟩ := by
  have hc := code_at (pc := 754) (by decide)
  simp only [reduceMCodeA] at hc
  refine stepAt_of_post hc rfl (fun _ _ => rfl) ?_
  intro t e u hat hi hf
  obtain ⟨m, q, ok, acq, sc, he, rfl⟩ := fires_poll hf
  cases ok
  · refine post_runs mlook_ok ?_ ?_ ?_ (run_pWait0_fail hpre i tr base) hat
      (next_set_mk (show t.pc = 754 from hat.1) hat.2.2.2.1)
    · simp [next, he]
    · decide
    · exact hi
  · refine post_runs mlook_ok ?_ ?_ ?_ (run_pWait0_ok hpre i tr base) hat
      (next_set_mk (show t.pc = 754 from hat.1) hat.2.2.2.1)
    · simp [next, he, kvNext, pNext, p2Next, pvGrp, afterGrp]
    · decide
    · exact ⟨⟨hi.1.t, hi.1.i, hi.1.trip⟩, nofun⟩

private theorem run_pWait1_ok (hpre : Pre P L mem0) (i tr : Nat) (base : Value) :
    Runs mlook L g ⟨.pWait 1, i, tr, base⟩ ⟨.shfl 7, i, tr, base⟩ 877
      [predW 5417 true]
      ([877, 879]) := by
  obtain ⟨hsb, hal⟩ := shb hpre
  have hs0 := kvSlot_lt L i 0
  have hs1 := kvSlot_lt L i (1 + 2 * tr)
  have hs2 := kvSlot_lt L i (2 + 2 * tr)
  mma_run []

private theorem run_pWait1_fail (hpre : Pre P L mem0) (i tr : Nat) (base : Value) :
    Runs mlook L g ⟨.pWait 1, i, tr, base⟩ ⟨.pWait 1, i, tr, base⟩ 877
      [predW 5417 false]
      ([877, 878]) := by
  obtain ⟨hsb, hal⟩ := shb hpre
  have hs0 := kvSlot_lt L i 0
  have hs1 := kvSlot_lt L i (1 + 2 * tr)
  have hs2 := kvSlot_lt L i (2 + 2 * tr)
  mma_run []

theorem step_pWait1 (hpre : Pre P L mem0) (i tr : Nat) (base : Value) :
    (machine L g).StepAt ⟨.pWait 1, i, tr, base⟩ := by
  have hc := code_at (pc := 876) (by decide)
  simp only [reduceMCodeA] at hc
  refine stepAt_of_post hc rfl (fun _ _ => rfl) ?_
  intro t e u hat hi hf
  obtain ⟨m, q, ok, acq, sc, he, rfl⟩ := fires_poll hf
  cases ok
  · refine post_runs mlook_ok ?_ ?_ ?_ (run_pWait1_fail hpre i tr base) hat
      (next_set_mk (show t.pc = 876 from hat.1) hat.2.2.2.1)
    · simp [next, he]
    · decide
    · exact hi
  · refine post_runs mlook_ok ?_ ?_ ?_ (run_pWait1_ok hpre i tr base) hat
      (next_set_mk (show t.pc = 876 from hat.1) hat.2.2.2.1)
    · simp [next, he, kvNext, pNext, p2Next, pvGrp, afterGrp]
    · decide
    · exact ⟨⟨hi.1.t, hi.1.i, hi.1.trip⟩, nofun⟩

private theorem run_pWait2_ok (hpre : Pre P L mem0) (i tr : Nat) (base : Value) :
    Runs mlook L g ⟨.pWait 2, i, tr, base⟩ ⟨.shfl 9, i, tr, base⟩ 1007
      [predW 5445 true]
      ([1007, 1009, 1010, 1011, 1012, 1013, 1014]) := by
  obtain ⟨hsb, hal⟩ := shb hpre
  have hs0 := kvSlot_lt L i 0
  have hs1 := kvSlot_lt L i (1 + 2 * tr)
  have hs2 := kvSlot_lt L i (2 + 2 * tr)
  mma_run []

private theorem run_pWait2_fail (hpre : Pre P L mem0) (i tr : Nat) (base : Value) :
    Runs mlook L g ⟨.pWait 2, i, tr, base⟩ ⟨.pWait 2, i, tr, base⟩ 1007
      [predW 5445 false]
      ([1007, 1008]) := by
  obtain ⟨hsb, hal⟩ := shb hpre
  have hs0 := kvSlot_lt L i 0
  have hs1 := kvSlot_lt L i (1 + 2 * tr)
  have hs2 := kvSlot_lt L i (2 + 2 * tr)
  mma_run []

theorem step_pWait2 (hpre : Pre P L mem0) (i tr : Nat) (base : Value) :
    (machine L g).StepAt ⟨.pWait 2, i, tr, base⟩ := by
  have hc := code_at (pc := 1006) (by decide)
  simp only [reduceMCodeA] at hc
  refine stepAt_of_post hc rfl (fun _ _ => rfl) ?_
  intro t e u hat hi hf
  obtain ⟨m, q, ok, acq, sc, he, rfl⟩ := fires_poll hf
  cases ok
  · refine post_runs mlook_ok ?_ ?_ ?_ (run_pWait2_fail hpre i tr base) hat
      (next_set_mk (show t.pc = 1006 from hat.1) hat.2.2.2.1)
    · simp [next, he]
    · decide
    · exact hi
  · refine post_runs mlook_ok ?_ ?_ ?_ (run_pWait2_ok hpre i tr base) hat
      (next_set_mk (show t.pc = 1006 from hat.1) hat.2.2.2.1)
    · simp [next, he, kvNext, pNext, p2Next, pvGrp, afterGrp]
    · decide
    · exact ⟨⟨hi.1.t, hi.1.i, hi.1.trip⟩, nofun⟩

private theorem run_pWait3_ok (hpre : Pre P L mem0) (i tr : Nat) (base : Value) :
    Runs mlook L g ⟨.pWait 3, i, tr, base⟩ ⟨.shfl 12, i, tr, base⟩ 1058
      [predW 5456 true]
      ([1058, 1060]) := by
  obtain ⟨hsb, hal⟩ := shb hpre
  have hs0 := kvSlot_lt L i 0
  have hs1 := kvSlot_lt L i (1 + 2 * tr)
  have hs2 := kvSlot_lt L i (2 + 2 * tr)
  mma_run []

private theorem run_pWait3_fail (hpre : Pre P L mem0) (i tr : Nat) (base : Value) :
    Runs mlook L g ⟨.pWait 3, i, tr, base⟩ ⟨.pWait 3, i, tr, base⟩ 1058
      [predW 5456 false]
      ([1058, 1059]) := by
  obtain ⟨hsb, hal⟩ := shb hpre
  have hs0 := kvSlot_lt L i 0
  have hs1 := kvSlot_lt L i (1 + 2 * tr)
  have hs2 := kvSlot_lt L i (2 + 2 * tr)
  mma_run []

theorem step_pWait3 (hpre : Pre P L mem0) (i tr : Nat) (base : Value) :
    (machine L g).StepAt ⟨.pWait 3, i, tr, base⟩ := by
  have hc := code_at (pc := 1057) (by decide)
  simp only [reduceMCodeA] at hc
  refine stepAt_of_post hc rfl (fun _ _ => rfl) ?_
  intro t e u hat hi hf
  obtain ⟨m, q, ok, acq, sc, he, rfl⟩ := fires_poll hf
  cases ok
  · refine post_runs mlook_ok ?_ ?_ ?_ (run_pWait3_fail hpre i tr base) hat
      (next_set_mk (show t.pc = 1057 from hat.1) hat.2.2.2.1)
    · simp [next, he]
    · decide
    · exact hi
  · refine post_runs mlook_ok ?_ ?_ ?_ (run_pWait3_ok hpre i tr base) hat
      (next_set_mk (show t.pc = 1057 from hat.1) hat.2.2.2.1)
    · simp [next, he, kvNext, pNext, p2Next, pvGrp, afterGrp]
    · decide
    · exact ⟨⟨hi.1.t, hi.1.i, hi.1.trip⟩, nofun⟩

private theorem run_shfl0 (hpre : Pre P L mem0) (i tr : Nat) (base : Value) :
    Runs mlook L g ⟨.shfl 0, i, tr, base⟩ ⟨.shfl 1, i, tr, base⟩ 611
      [(rSh0, b32 (kLo L (kvSlot L i 0)))]
      ([611]) := by
  obtain ⟨hsb, hal⟩ := shb hpre
  have hs0 := kvSlot_lt L i 0
  have hs1 := kvSlot_lt L i (1 + 2 * tr)
  have hs2 := kvSlot_lt L i (2 + 2 * tr)
  mma_run []

theorem step_shfl0 (hpre : Pre P L mem0) (i tr : Nat) (base : Value) :
    (machine L g).StepAt ⟨.shfl 0, i, tr, base⟩ := by
  have hc := code_at (pc := 610) (by decide)
  simp only [reduceMCodeA] at hc
  refine stepAt_of_post hc rfl (fun _ _ => rfl) ?_
  intro t e u hat hi hf
  obtain ⟨av, bv, cv, recv, ok, he, rfl⟩ := fires_shfl hf
  by_cases hv : recv = b32 (kLo L (kvSlot L i 0))
  · subst hv
    refine post_runs mlook_ok ?_ ?_ ?_ (run_shfl0 hpre i tr base) hat
      (next_set_mk (show t.pc = 610 from hat.1) hat.2.2.2.1)
    · simp [next, he, shflVal, shflNext]
    · decide
    · exact ⟨⟨hi.1.t, hi.1.i, hi.1.trip⟩, nofun⟩
  · exact Step.Post.stop (by simp [next, he, shflVal, hv])

private theorem run_shfl1 (hpre : Pre P L mem0) (i tr : Nat) (base : Value) :
    Runs mlook L g ⟨.shfl 1, i, tr, base⟩ ⟨.elM 0, i, tr, base⟩ 613
      [(rSh1, b32 0)]
      ([]) := by
  obtain ⟨hsb, hal⟩ := shb hpre
  have hs0 := kvSlot_lt L i 0
  have hs1 := kvSlot_lt L i (1 + 2 * tr)
  have hs2 := kvSlot_lt L i (2 + 2 * tr)
  mma_run []

theorem step_shfl1 (hpre : Pre P L mem0) (i tr : Nat) (base : Value) :
    (machine L g).StepAt ⟨.shfl 1, i, tr, base⟩ := by
  have hc := code_at (pc := 612) (by decide)
  simp only [reduceMCodeA] at hc
  refine stepAt_of_post hc rfl (fun _ _ => rfl) ?_
  intro t e u hat hi hf
  obtain ⟨av, bv, cv, recv, ok, he, rfl⟩ := fires_shfl hf
  by_cases hv : recv = b32 0
  · subst hv
    refine post_runs mlook_ok ?_ ?_ ?_ (run_shfl1 hpre i tr base) hat
      (next_set_mk (show t.pc = 612 from hat.1) hat.2.2.2.1)
    · simp [next, he, shflVal, shflNext]
    · decide
    · exact ⟨⟨hi.1.t, hi.1.i, hi.1.trip⟩, nofun⟩
  · exact Step.Post.stop (by simp [next, he, shflVal, hv])

private theorem run_shfl2 (hpre : Pre P L mem0) (i tr : Nat) (base : Value) :
    Runs mlook L g ⟨.shfl 2, i, tr, base⟩ ⟨.elM 1, i, tr, base⟩ 675
      [(rSh2, b32 128)]
      ([675]) := by
  obtain ⟨hsb, hal⟩ := shb hpre
  have hs0 := kvSlot_lt L i 0
  have hs1 := kvSlot_lt L i (1 + 2 * tr)
  have hs2 := kvSlot_lt L i (2 + 2 * tr)
  mma_run []

theorem step_shfl2 (hpre : Pre P L mem0) (i tr : Nat) (base : Value) :
    (machine L g).StepAt ⟨.shfl 2, i, tr, base⟩ := by
  have hc := code_at (pc := 674) (by decide)
  simp only [reduceMCodeA] at hc
  refine stepAt_of_post hc rfl (fun _ _ => rfl) ?_
  intro t e u hat hi hf
  obtain ⟨av, bv, cv, recv, ok, he, rfl⟩ := fires_shfl hf
  by_cases hv : recv = b32 128
  · subst hv
    refine post_runs mlook_ok ?_ ?_ ?_ (run_shfl2 hpre i tr base) hat
      (next_set_mk (show t.pc = 674 from hat.1) hat.2.2.2.1)
    · simp [next, he, shflVal, shflNext]
    · decide
    · exact ⟨⟨hi.1.t, hi.1.i, hi.1.trip⟩, nofun⟩
  · exact Step.Post.stop (by simp [next, he, shflVal, hv])

private theorem run_shfl3 (hpre : Pre P L mem0) (i tr : Nat) (base : Value) :
    Runs mlook L g ⟨.shfl 3, i, tr, base⟩ ⟨.shfl 4, i, tr, base⟩ 764
      [(rSh3, b32 64)]
      ([]) := by
  obtain ⟨hsb, hal⟩ := shb hpre
  have hs0 := kvSlot_lt L i 0
  have hs1 := kvSlot_lt L i (1 + 2 * tr)
  have hs2 := kvSlot_lt L i (2 + 2 * tr)
  mma_run []

theorem step_shfl3 (hpre : Pre P L mem0) (i tr : Nat) (base : Value) :
    (machine L g).StepAt ⟨.shfl 3, i, tr, base⟩ := by
  have hc := code_at (pc := 763) (by decide)
  simp only [reduceMCodeA] at hc
  refine stepAt_of_post hc rfl (fun _ _ => rfl) ?_
  intro t e u hat hi hf
  obtain ⟨av, bv, cv, recv, ok, he, rfl⟩ := fires_shfl hf
  by_cases hv : recv = b32 64
  · subst hv
    refine post_runs mlook_ok ?_ ?_ ?_ (run_shfl3 hpre i tr base) hat
      (next_set_mk (show t.pc = 763 from hat.1) hat.2.2.2.1)
    · simp [next, he, shflVal, shflNext]
    · decide
    · exact ⟨⟨hi.1.t, hi.1.i, hi.1.trip⟩, nofun⟩
  · exact Step.Post.stop (by simp [next, he, shflVal, hv])

private theorem run_shfl4 (hpre : Pre P L mem0) (i tr : Nat) (base : Value) :
    Runs mlook L g ⟨.shfl 4, i, tr, base⟩ ⟨.shfl 5, i, tr, base⟩ 765
      [(rSh4, b32 (vLo L (kvSlot L i (1 + 2 * tr))))]
      ([765]) := by
  obtain ⟨hsb, hal⟩ := shb hpre
  have hs0 := kvSlot_lt L i 0
  have hs1 := kvSlot_lt L i (1 + 2 * tr)
  have hs2 := kvSlot_lt L i (2 + 2 * tr)
  mma_run []

theorem step_shfl4 (hpre : Pre P L mem0) (i tr : Nat) (base : Value) :
    (machine L g).StepAt ⟨.shfl 4, i, tr, base⟩ := by
  have hc := code_at (pc := 764) (by decide)
  simp only [reduceMCodeA] at hc
  refine stepAt_of_post hc rfl (fun _ _ => rfl) ?_
  intro t e u hat hi hf
  obtain ⟨av, bv, cv, recv, ok, he, rfl⟩ := fires_shfl hf
  by_cases hv : recv = b32 (vLo L (kvSlot L i (1 + 2 * tr)))
  · subst hv
    refine post_runs mlook_ok ?_ ?_ ?_ (run_shfl4 hpre i tr base) hat
      (next_set_mk (show t.pc = 764 from hat.1) hat.2.2.2.1)
    · simp [next, he, shflVal, shflNext]
    · decide
    · exact ⟨⟨hi.1.t, hi.1.i, hi.1.trip⟩, nofun⟩
  · exact Step.Post.stop (by simp [next, he, shflVal, hv])

private theorem run_shfl5 (hpre : Pre P L mem0) (i tr : Nat) (base : Value) :
    Runs mlook L g ⟨.shfl 5, i, tr, base⟩ ⟨.elM 2, i, tr, base⟩ 767
      [(rSh5, b32 256)]
      ([]) := by
  obtain ⟨hsb, hal⟩ := shb hpre
  have hs0 := kvSlot_lt L i 0
  have hs1 := kvSlot_lt L i (1 + 2 * tr)
  have hs2 := kvSlot_lt L i (2 + 2 * tr)
  mma_run []

theorem step_shfl5 (hpre : Pre P L mem0) (i tr : Nat) (base : Value) :
    (machine L g).StepAt ⟨.shfl 5, i, tr, base⟩ := by
  have hc := code_at (pc := 766) (by decide)
  simp only [reduceMCodeA] at hc
  refine stepAt_of_post hc rfl (fun _ _ => rfl) ?_
  intro t e u hat hi hf
  obtain ⟨av, bv, cv, recv, ok, he, rfl⟩ := fires_shfl hf
  by_cases hv : recv = b32 256
  · subst hv
    refine post_runs mlook_ok ?_ ?_ ?_ (run_shfl5 hpre i tr base) hat
      (next_set_mk (show t.pc = 766 from hat.1) hat.2.2.2.1)
    · simp [next, he, shflVal, shflNext]
    · decide
    · exact ⟨⟨hi.1.t, hi.1.i, hi.1.trip⟩, nofun⟩
  · exact Step.Post.stop (by simp [next, he, shflVal, hv])

private theorem run_shfl6 (hpre : Pre P L mem0) (i tr : Nat) (base : Value) :
    Runs mlook L g ⟨.shfl 6, i, tr, base⟩ ⟨.elM 3, i, tr, base⟩ 818
      [(rSh6, b32 (kLo L (kvSlot L i (2 + 2 * tr))))]
      ([818]) := by
  obtain ⟨hsb, hal⟩ := shb hpre
  have hs0 := kvSlot_lt L i 0
  have hs1 := kvSlot_lt L i (1 + 2 * tr)
  have hs2 := kvSlot_lt L i (2 + 2 * tr)
  mma_run []

theorem step_shfl6 (hpre : Pre P L mem0) (i tr : Nat) (base : Value) :
    (machine L g).StepAt ⟨.shfl 6, i, tr, base⟩ := by
  have hc := code_at (pc := 817) (by decide)
  simp only [reduceMCodeA] at hc
  refine stepAt_of_post hc rfl (fun _ _ => rfl) ?_
  intro t e u hat hi hf
  obtain ⟨av, bv, cv, recv, ok, he, rfl⟩ := fires_shfl hf
  by_cases hv : recv = b32 (kLo L (kvSlot L i (2 + 2 * tr)))
  · subst hv
    refine post_runs mlook_ok ?_ ?_ ?_ (run_shfl6 hpre i tr base) hat
      (next_set_mk (show t.pc = 817 from hat.1) hat.2.2.2.1)
    · simp [next, he, shflVal, shflNext]
    · decide
    · exact ⟨⟨hi.1.t, hi.1.i, hi.1.trip⟩, nofun⟩
  · exact Step.Post.stop (by simp [next, he, shflVal, hv])

private theorem run_shfl7 (hpre : Pre P L mem0) (i tr : Nat) (base : Value) :
    Runs mlook L g ⟨.shfl 7, i, tr, base⟩ ⟨.shfl 8, i, tr, base⟩ 881
      [(rSh7, b32 192)]
      ([881]) := by
  obtain ⟨hsb, hal⟩ := shb hpre
  have hs0 := kvSlot_lt L i 0
  have hs1 := kvSlot_lt L i (1 + 2 * tr)
  have hs2 := kvSlot_lt L i (2 + 2 * tr)
  mma_run []

theorem step_shfl7 (hpre : Pre P L mem0) (i tr : Nat) (base : Value) :
    (machine L g).StepAt ⟨.shfl 7, i, tr, base⟩ := by
  have hc := code_at (pc := 880) (by decide)
  simp only [reduceMCodeA] at hc
  refine stepAt_of_post hc rfl (fun _ _ => rfl) ?_
  intro t e u hat hi hf
  obtain ⟨av, bv, cv, recv, ok, he, rfl⟩ := fires_shfl hf
  by_cases hv : recv = b32 192
  · subst hv
    refine post_runs mlook_ok ?_ ?_ ?_ (run_shfl7 hpre i tr base) hat
      (next_set_mk (show t.pc = 880 from hat.1) hat.2.2.2.1)
    · simp [next, he, shflVal, shflNext]
    · decide
    · exact ⟨⟨hi.1.t, hi.1.i, hi.1.trip⟩, nofun⟩
  · exact Step.Post.stop (by simp [next, he, shflVal, hv])

private theorem run_shfl8 (hpre : Pre P L mem0) (i tr : Nat) (base : Value) :
    Runs mlook L g ⟨.shfl 8, i, tr, base⟩ ⟨.elM 4, i, tr, base⟩ 883
      [(rSh8, b32 384)]
      ([]) := by
  obtain ⟨hsb, hal⟩ := shb hpre
  have hs0 := kvSlot_lt L i 0
  have hs1 := kvSlot_lt L i (1 + 2 * tr)
  have hs2 := kvSlot_lt L i (2 + 2 * tr)
  mma_run []

theorem step_shfl8 (hpre : Pre P L mem0) (i tr : Nat) (base : Value) :
    (machine L g).StepAt ⟨.shfl 8, i, tr, base⟩ := by
  have hc := code_at (pc := 882) (by decide)
  simp only [reduceMCodeA] at hc
  refine stepAt_of_post hc rfl (fun _ _ => rfl) ?_
  intro t e u hat hi hf
  obtain ⟨av, bv, cv, recv, ok, he, rfl⟩ := fires_shfl hf
  by_cases hv : recv = b32 384
  · subst hv
    refine post_runs mlook_ok ?_ ?_ ?_ (run_shfl8 hpre i tr base) hat
      (next_set_mk (show t.pc = 882 from hat.1) hat.2.2.2.1)
    · simp [next, he, shflVal, shflNext]
    · decide
    · exact ⟨⟨hi.1.t, hi.1.i, hi.1.trip⟩, nofun⟩
  · exact Step.Post.stop (by simp [next, he, shflVal, hv])

private theorem run_shfl9 (hpre : Pre P L mem0) (i tr : Nat) (base : Value) :
    Runs mlook L g ⟨.shfl 9, i, tr, base⟩ ⟨.shfl 10, i, tr, base⟩ 1016
      [(rSh9, b32 64)]
      ([]) := by
  obtain ⟨hsb, hal⟩ := shb hpre
  have hs0 := kvSlot_lt L i 0
  have hs1 := kvSlot_lt L i (1 + 2 * tr)
  have hs2 := kvSlot_lt L i (2 + 2 * tr)
  mma_run []

theorem step_shfl9 (hpre : Pre P L mem0) (i tr : Nat) (base : Value) :
    (machine L g).StepAt ⟨.shfl 9, i, tr, base⟩ := by
  have hc := code_at (pc := 1015) (by decide)
  simp only [reduceMCodeA] at hc
  refine stepAt_of_post hc rfl (fun _ _ => rfl) ?_
  intro t e u hat hi hf
  obtain ⟨av, bv, cv, recv, ok, he, rfl⟩ := fires_shfl hf
  by_cases hv : recv = b32 64
  · subst hv
    refine post_runs mlook_ok ?_ ?_ ?_ (run_shfl9 hpre i tr base) hat
      (next_set_mk (show t.pc = 1015 from hat.1) hat.2.2.2.1)
    · simp [next, he, shflVal, shflNext]
    · decide
    · exact ⟨⟨hi.1.t, hi.1.i, hi.1.trip⟩, nofun⟩
  · exact Step.Post.stop (by simp [next, he, shflVal, hv])

private theorem run_shfl10 (hpre : Pre P L mem0) (i tr : Nat) (base : Value) :
    Runs mlook L g ⟨.shfl 10, i, tr, base⟩ ⟨.shfl 11, i, tr, base⟩ 1017
      [(rSh10, b32 (vLo L (kvSlot L i (1 + 2 * tr))))]
      ([1017]) := by
  obtain ⟨hsb, hal⟩ := shb hpre
  have hs0 := kvSlot_lt L i 0
  have hs1 := kvSlot_lt L i (1 + 2 * tr)
  have hs2 := kvSlot_lt L i (2 + 2 * tr)
  mma_run []

theorem step_shfl10 (hpre : Pre P L mem0) (i tr : Nat) (base : Value) :
    (machine L g).StepAt ⟨.shfl 10, i, tr, base⟩ := by
  have hc := code_at (pc := 1016) (by decide)
  simp only [reduceMCodeA] at hc
  refine stepAt_of_post hc rfl (fun _ _ => rfl) ?_
  intro t e u hat hi hf
  obtain ⟨av, bv, cv, recv, ok, he, rfl⟩ := fires_shfl hf
  by_cases hv : recv = b32 (vLo L (kvSlot L i (1 + 2 * tr)))
  · subst hv
    refine post_runs mlook_ok ?_ ?_ ?_ (run_shfl10 hpre i tr base) hat
      (next_set_mk (show t.pc = 1016 from hat.1) hat.2.2.2.1)
    · simp [next, he, shflVal, shflNext]
    · decide
    · exact ⟨⟨hi.1.t, hi.1.i, hi.1.trip⟩, nofun⟩
  · exact Step.Post.stop (by simp [next, he, shflVal, hv])

private theorem run_shfl11 (hpre : Pre P L mem0) (i tr : Nat) (base : Value) :
    Runs mlook L g ⟨.shfl 11, i, tr, base⟩ ⟨.elM 6, i, tr, base⟩ 1019
      [(rSh11, b32 256)]
      ([]) := by
  obtain ⟨hsb, hal⟩ := shb hpre
  have hs0 := kvSlot_lt L i 0
  have hs1 := kvSlot_lt L i (1 + 2 * tr)
  have hs2 := kvSlot_lt L i (2 + 2 * tr)
  mma_run []

theorem step_shfl11 (hpre : Pre P L mem0) (i tr : Nat) (base : Value) :
    (machine L g).StepAt ⟨.shfl 11, i, tr, base⟩ := by
  have hc := code_at (pc := 1018) (by decide)
  simp only [reduceMCodeA] at hc
  refine stepAt_of_post hc rfl (fun _ _ => rfl) ?_
  intro t e u hat hi hf
  obtain ⟨av, bv, cv, recv, ok, he, rfl⟩ := fires_shfl hf
  by_cases hv : recv = b32 256
  · subst hv
    refine post_runs mlook_ok ?_ ?_ ?_ (run_shfl11 hpre i tr base) hat
      (next_set_mk (show t.pc = 1018 from hat.1) hat.2.2.2.1)
    · simp [next, he, shflVal, shflNext]
    · decide
    · exact ⟨⟨hi.1.t, hi.1.i, hi.1.trip⟩, nofun⟩
  · exact Step.Post.stop (by simp [next, he, shflVal, hv])

private theorem run_shfl12 (hpre : Pre P L mem0) (i tr : Nat) (base : Value) :
    Runs mlook L g ⟨.shfl 12, i, tr, base⟩ ⟨.shfl 13, i, tr, base⟩ 1062
      [(rSh12, b32 192)]
      ([1062]) := by
  obtain ⟨hsb, hal⟩ := shb hpre
  have hs0 := kvSlot_lt L i 0
  have hs1 := kvSlot_lt L i (1 + 2 * tr)
  have hs2 := kvSlot_lt L i (2 + 2 * tr)
  mma_run []

theorem step_shfl12 (hpre : Pre P L mem0) (i tr : Nat) (base : Value) :
    (machine L g).StepAt ⟨.shfl 12, i, tr, base⟩ := by
  have hc := code_at (pc := 1061) (by decide)
  simp only [reduceMCodeA] at hc
  refine stepAt_of_post hc rfl (fun _ _ => rfl) ?_
  intro t e u hat hi hf
  obtain ⟨av, bv, cv, recv, ok, he, rfl⟩ := fires_shfl hf
  by_cases hv : recv = b32 192
  · subst hv
    refine post_runs mlook_ok ?_ ?_ ?_ (run_shfl12 hpre i tr base) hat
      (next_set_mk (show t.pc = 1061 from hat.1) hat.2.2.2.1)
    · simp [next, he, shflVal, shflNext]
    · decide
    · exact ⟨⟨hi.1.t, hi.1.i, hi.1.trip⟩, nofun⟩
  · exact Step.Post.stop (by simp [next, he, shflVal, hv])

private theorem run_shfl13 (hpre : Pre P L mem0) (i tr : Nat) (base : Value) :
    Runs mlook L g ⟨.shfl 13, i, tr, base⟩ ⟨.elM 7, i, tr, base⟩ 1064
      [(rSh13, b32 384)]
      ([]) := by
  obtain ⟨hsb, hal⟩ := shb hpre
  have hs0 := kvSlot_lt L i 0
  have hs1 := kvSlot_lt L i (1 + 2 * tr)
  have hs2 := kvSlot_lt L i (2 + 2 * tr)
  mma_run []

theorem step_shfl13 (hpre : Pre P L mem0) (i tr : Nat) (base : Value) :
    (machine L g).StepAt ⟨.shfl 13, i, tr, base⟩ := by
  have hc := code_at (pc := 1063) (by decide)
  simp only [reduceMCodeA] at hc
  refine stepAt_of_post hc rfl (fun _ _ => rfl) ?_
  intro t e u hat hi hf
  obtain ⟨av, bv, cv, recv, ok, he, rfl⟩ := fires_shfl hf
  by_cases hv : recv = b32 384
  · subst hv
    refine post_runs mlook_ok ?_ ?_ ?_ (run_shfl13 hpre i tr base) hat
      (next_set_mk (show t.pc = 1063 from hat.1) hat.2.2.2.1)
    · simp [next, he, shflVal, shflNext]
    · decide
    · exact ⟨⟨hi.1.t, hi.1.i, hi.1.trip⟩, nofun⟩
  · exact Step.Post.stop (by simp [next, he, shflVal, hv])

private theorem run_elC0_lead (hpre : Pre P L mem0) (i tr : Nat) (base : Value) (ld : Nat) :
    Runs mlook L g ⟨.elC 0, i, tr, base⟩ ⟨.commit 0, i, tr, base⟩ 666
      [predW 106 true, (882, .bits 32 (BitVec.ofNat 64 ld))]
      ([666, 667, 668]) := by
  obtain ⟨hsb, hal⟩ := shb hpre
  have hs0 := kvSlot_lt L i 0
  have hs1 := kvSlot_lt L i (1 + 2 * tr)
  have hs2 := kvSlot_lt L i (2 + 2 * tr)
  mma_run []

private theorem run_elC0_skip (hpre : Pre P L mem0) (i tr : Nat) (base : Value) (ld : Nat) :
    Runs mlook L g ⟨.elC 0, i, tr, base⟩ ⟨.qWait 1, i, tr, base⟩ 666
      [predW 106 false, (882, .bits 32 (BitVec.ofNat 64 ld))]
      ([666, 667]) := by
  obtain ⟨hsb, hal⟩ := shb hpre
  have hs0 := kvSlot_lt L i 0
  have hs1 := kvSlot_lt L i (1 + 2 * tr)
  have hs2 := kvSlot_lt L i (2 + 2 * tr)
  mma_run []

theorem step_elC0 (hpre : Pre P L mem0) (i tr : Nat) (base : Value) :
    (machine L g).StepAt ⟨.elC 0, i, tr, base⟩ := by
  have hc := code_at (pc := 665) (by decide)
  simp only [reduceMCodeA] at hc
  refine stepAt_of_post hc rfl (fun _ _ => rfl) ?_
  intro t e u hat hi hf
  obtain ⟨mk, inst, ld, he, rfl⟩ := fires_elect hf
  by_cases hl : laneOf L g = ld
  · refine post_runs mlook_ok ?_ ?_ ?_ (run_elC0_lead hpre i tr base ld) hat
      (elect_mk (dst := (some 882)) (show t.pc = 665 from hat.1) hat.2.2.2.1 (by simp [hl]))
    · simp [next, he, hl]
    · decide
    · exact ⟨⟨hi.1.t, hi.1.i, hi.1.trip⟩, nofun⟩
  · refine post_runs mlook_ok ?_ ?_ ?_ (run_elC0_skip hpre i tr base ld) hat
      (elect_mk (dst := (some 882)) (show t.pc = 665 from hat.1) hat.2.2.2.1 (by simpa using hl))
    · simp [next, he, hl, afterCommit, skipGrp, isPv, pvIdx, afterGrp]
    · decide
    · exact ⟨⟨hi.1.t, hi.1.i, hi.1.trip⟩, nofun⟩

private theorem run_elC1_lead (hpre : Pre P L mem0) (i tr : Nat) (base : Value) (ld : Nat) :
    Runs mlook L g ⟨.elC 1, i, tr, base⟩ ⟨.commit 1, i, tr, base⟩ 729
      [predW 108 true, (887, .bits 32 (BitVec.ofNat 64 ld))]
      ([729, 730, 731]) := by
  obtain ⟨hsb, hal⟩ := shb hpre
  have hs0 := kvSlot_lt L i 0
  have hs1 := kvSlot_lt L i (1 + 2 * tr)
  have hs2 := kvSlot_lt L i (2 + 2 * tr)
  mma_run []

private theorem run_elC1_skip (hpre : Pre P L mem0) (i tr : Nat) (base : Value) (ld : Nat) :
    Runs mlook L g ⟨.elC 1, i, tr, base⟩ ⟨.elC 2, i, tr, base⟩ 729
      [predW 108 false, (887, .bits 32 (BitVec.ofNat 64 ld))]
      ([729, 730]) := by
  obtain ⟨hsb, hal⟩ := shb hpre
  have hs0 := kvSlot_lt L i 0
  have hs1 := kvSlot_lt L i (1 + 2 * tr)
  have hs2 := kvSlot_lt L i (2 + 2 * tr)
  mma_run []

theorem step_elC1 (hpre : Pre P L mem0) (i tr : Nat) (base : Value) :
    (machine L g).StepAt ⟨.elC 1, i, tr, base⟩ := by
  have hc := code_at (pc := 728) (by decide)
  simp only [reduceMCodeA] at hc
  refine stepAt_of_post hc rfl (fun _ _ => rfl) ?_
  intro t e u hat hi hf
  obtain ⟨mk, inst, ld, he, rfl⟩ := fires_elect hf
  by_cases hl : laneOf L g = ld
  · refine post_runs mlook_ok ?_ ?_ ?_ (run_elC1_lead hpre i tr base ld) hat
      (elect_mk (dst := (some 887)) (show t.pc = 728 from hat.1) hat.2.2.2.1 (by simp [hl]))
    · simp [next, he, hl]
    · decide
    · exact ⟨⟨hi.1.t, hi.1.i, hi.1.trip⟩, nofun⟩
  · refine post_runs mlook_ok ?_ ?_ ?_ (run_elC1_skip hpre i tr base ld) hat
      (elect_mk (dst := (some 887)) (show t.pc = 728 from hat.1) hat.2.2.2.1 (by simpa using hl))
    · simp [next, he, hl, afterCommit, skipGrp, isPv, pvIdx, afterGrp]
    · decide
    · exact ⟨⟨hi.1.t, hi.1.i, hi.1.trip⟩, nofun⟩

private theorem run_elC3_lead (hpre : Pre P L mem0) (i tr : Nat) (base : Value) (ld : Nat) :
    Runs mlook L g ⟨.elC 3, i, tr, base⟩ ⟨.commit 3, i, tr, base⟩ 872
      [predW 115 true, (915, .bits 32 (BitVec.ofNat 64 ld))]
      ([872, 873, 874]) := by
  obtain ⟨hsb, hal⟩ := shb hpre
  have hs0 := kvSlot_lt L i 0
  have hs1 := kvSlot_lt L i (1 + 2 * tr)
  have hs2 := kvSlot_lt L i (2 + 2 * tr)
  mma_run []

private theorem run_elC3_skip (hpre : Pre P L mem0) (i tr : Nat) (base : Value) (ld : Nat) :
    Runs mlook L g ⟨.elC 3, i, tr, base⟩ ⟨.pWait 1, i, tr, base⟩ 872
      [predW 115 false, (915, .bits 32 (BitVec.ofNat 64 ld))]
      ([872, 873]) := by
  obtain ⟨hsb, hal⟩ := shb hpre
  have hs0 := kvSlot_lt L i 0
  have hs1 := kvSlot_lt L i (1 + 2 * tr)
  have hs2 := kvSlot_lt L i (2 + 2 * tr)
  mma_run []

theorem step_elC3 (hpre : Pre P L mem0) (i tr : Nat) (base : Value) :
    (machine L g).StepAt ⟨.elC 3, i, tr, base⟩ := by
  have hc := code_at (pc := 871) (by decide)
  simp only [reduceMCodeA] at hc
  refine stepAt_of_post hc rfl (fun _ _ => rfl) ?_
  intro t e u hat hi hf
  obtain ⟨mk, inst, ld, he, rfl⟩ := fires_elect hf
  by_cases hl : laneOf L g = ld
  · refine post_runs mlook_ok ?_ ?_ ?_ (run_elC3_lead hpre i tr base ld) hat
      (elect_mk (dst := (some 915)) (show t.pc = 871 from hat.1) hat.2.2.2.1 (by simp [hl]))
    · simp [next, he, hl]
    · decide
    · exact ⟨⟨hi.1.t, hi.1.i, hi.1.trip⟩, nofun⟩
  · refine post_runs mlook_ok ?_ ?_ ?_ (run_elC3_skip hpre i tr base ld) hat
      (elect_mk (dst := (some 915)) (show t.pc = 871 from hat.1) hat.2.2.2.1 (by simpa using hl))
    · simp [next, he, hl, afterCommit, skipGrp, isPv, pvIdx, afterGrp]
    · decide
    · exact ⟨⟨hi.1.t, hi.1.i, hi.1.trip⟩, nofun⟩

private theorem run_elC4_lead (hpre : Pre P L mem0) (i tr : Nat) (base : Value) (ld : Nat) :
    Runs mlook L g ⟨.elC 4, i, tr, base⟩ ⟨.commit 4, i, tr, base⟩ 917
      [predW 117 true, (921, .bits 32 (BitVec.ofNat 64 ld))]
      ([917, 918]) := by
  obtain ⟨hsb, hal⟩ := shb hpre
  have hs0 := kvSlot_lt L i 0
  have hs1 := kvSlot_lt L i (1 + 2 * tr)
  have hs2 := kvSlot_lt L i (2 + 2 * tr)
  mma_run []

private theorem run_elC4_skip (hpre : Pre P L mem0) (i tr : Nat) (base : Value) (ld : Nat) :
    Runs mlook L g ⟨.elC 4, i, tr, base⟩ ⟨.elM 5, i, tr, base⟩ 917
      [predW 117 false, (921, .bits 32 (BitVec.ofNat 64 ld))]
      ([917, 918, 920]) := by
  obtain ⟨hsb, hal⟩ := shb hpre
  have hs0 := kvSlot_lt L i 0
  have hs1 := kvSlot_lt L i (1 + 2 * tr)
  have hs2 := kvSlot_lt L i (2 + 2 * tr)
  mma_run []

theorem step_elC4 (hpre : Pre P L mem0) (i tr : Nat) (base : Value) :
    (machine L g).StepAt ⟨.elC 4, i, tr, base⟩ := by
  have hc := code_at (pc := 916) (by decide)
  simp only [reduceMCodeA] at hc
  refine stepAt_of_post hc rfl (fun _ _ => rfl) ?_
  intro t e u hat hi hf
  obtain ⟨mk, inst, ld, he, rfl⟩ := fires_elect hf
  by_cases hl : laneOf L g = ld
  · refine post_runs mlook_ok ?_ ?_ ?_ (run_elC4_lead hpre i tr base ld) hat
      (elect_mk (dst := (some 921)) (show t.pc = 916 from hat.1) hat.2.2.2.1 (by simp [hl]))
    · simp [next, he, hl]
    · decide
    · exact ⟨⟨hi.1.t, hi.1.i, hi.1.trip⟩, nofun⟩
  · refine post_runs mlook_ok ?_ ?_ ?_ (run_elC4_skip hpre i tr base ld) hat
      (elect_mk (dst := (some 921)) (show t.pc = 916 from hat.1) hat.2.2.2.1 (by simpa using hl))
    · simp [next, he, hl, afterCommit, skipGrp, isPv, pvIdx, afterGrp]
    · decide
    · exact ⟨⟨hi.1.t, hi.1.i, hi.1.trip⟩, nofun⟩

private theorem run_elC5_lead (hpre : Pre P L mem0) (i tr : Nat) (base : Value) (ld : Nat) :
    Runs mlook L g ⟨.elC 5, i, tr, base⟩ ⟨.commit 5, i, tr, base⟩ 974
      [predW 119 true, (925, .bits 32 (BitVec.ofNat 64 ld))]
      ([974, 975, 976]) := by
  obtain ⟨hsb, hal⟩ := shb hpre
  have hs0 := kvSlot_lt L i 0
  have hs1 := kvSlot_lt L i (1 + 2 * tr)
  have hs2 := kvSlot_lt L i (2 + 2 * tr)
  mma_run []

private theorem run_elC5_skip (hpre : Pre P L mem0) (i tr : Nat) (base : Value) (ld : Nat) :
    Runs mlook L g ⟨.elC 5, i, tr, base⟩ ⟨.elC 6, i, tr, base⟩ 974
      [predW 119 false, (925, .bits 32 (BitVec.ofNat 64 ld))]
      ([974, 975]) := by
  obtain ⟨hsb, hal⟩ := shb hpre
  have hs0 := kvSlot_lt L i 0
  have hs1 := kvSlot_lt L i (1 + 2 * tr)
  have hs2 := kvSlot_lt L i (2 + 2 * tr)
  mma_run []

theorem step_elC5 (hpre : Pre P L mem0) (i tr : Nat) (base : Value) :
    (machine L g).StepAt ⟨.elC 5, i, tr, base⟩ := by
  have hc := code_at (pc := 973) (by decide)
  simp only [reduceMCodeA] at hc
  refine stepAt_of_post hc rfl (fun _ _ => rfl) ?_
  intro t e u hat hi hf
  obtain ⟨mk, inst, ld, he, rfl⟩ := fires_elect hf
  by_cases hl : laneOf L g = ld
  · refine post_runs mlook_ok ?_ ?_ ?_ (run_elC5_lead hpre i tr base ld) hat
      (elect_mk (dst := (some 925)) (show t.pc = 973 from hat.1) hat.2.2.2.1 (by simp [hl]))
    · simp [next, he, hl]
    · decide
    · exact ⟨⟨hi.1.t, hi.1.i, hi.1.trip⟩, nofun⟩
  · refine post_runs mlook_ok ?_ ?_ ?_ (run_elC5_skip hpre i tr base ld) hat
      (elect_mk (dst := (some 925)) (show t.pc = 973 from hat.1) hat.2.2.2.1 (by simpa using hl))
    · simp [next, he, hl, afterCommit, skipGrp, isPv, pvIdx, afterGrp]
    · decide
    · exact ⟨⟨hi.1.t, hi.1.i, hi.1.trip⟩, nofun⟩

private theorem run_elC7_lead (hpre : Pre P L mem0) (i tr : Nat) (base : Value) (ld : Nat) :
    Runs mlook L g ⟨.elC 7, i, tr, base⟩ ⟨.commit 7, i, tr, base⟩ 993
      [predW 125 true, (929, .bits 32 (BitVec.ofNat 64 ld))]
      ([993, 994]) := by
  obtain ⟨hsb, hal⟩ := shb hpre
  have hs0 := kvSlot_lt L i 0
  have hs1 := kvSlot_lt L i (1 + 2 * tr)
  have hs2 := kvSlot_lt L i (2 + 2 * tr)
  mma_run []

private theorem run_elC7_skip (hpre : Pre P L mem0) (i tr : Nat) (base : Value) (ld : Nat) :
    Runs mlook L g ⟨.elC 7, i, tr, base⟩ ⟨.elC 8, i, tr, base⟩ 993
      [predW 125 false, (929, .bits 32 (BitVec.ofNat 64 ld))]
      ([993, 994]) := by
  obtain ⟨hsb, hal⟩ := shb hpre
  have hs0 := kvSlot_lt L i 0
  have hs1 := kvSlot_lt L i (1 + 2 * tr)
  have hs2 := kvSlot_lt L i (2 + 2 * tr)
  mma_run []

theorem step_elC7 (hpre : Pre P L mem0) (i tr : Nat) (base : Value) :
    (machine L g).StepAt ⟨.elC 7, i, tr, base⟩ := by
  have hc := code_at (pc := 992) (by decide)
  simp only [reduceMCodeA] at hc
  refine stepAt_of_post hc rfl (fun _ _ => rfl) ?_
  intro t e u hat hi hf
  obtain ⟨mk, inst, ld, he, rfl⟩ := fires_elect hf
  by_cases hl : laneOf L g = ld
  · refine post_runs mlook_ok ?_ ?_ ?_ (run_elC7_lead hpre i tr base ld) hat
      (elect_mk (dst := (some 929)) (show t.pc = 992 from hat.1) hat.2.2.2.1 (by simp [hl]))
    · simp [next, he, hl]
    · decide
    · exact ⟨⟨hi.1.t, hi.1.i, hi.1.trip⟩, nofun⟩
  · refine post_runs mlook_ok ?_ ?_ ?_ (run_elC7_skip hpre i tr base ld) hat
      (elect_mk (dst := (some 929)) (show t.pc = 992 from hat.1) hat.2.2.2.1 (by simpa using hl))
    · simp [next, he, hl, afterCommit, skipGrp, isPv, pvIdx, afterGrp]
    · decide
    · exact ⟨⟨hi.1.t, hi.1.i, hi.1.trip⟩, nofun⟩

private theorem run_elC8_lead (hpre : Pre P L mem0) (i tr : Nat) (base : Value) (ld : Nat) :
    Runs mlook L g ⟨.elC 8, i, tr, base⟩ ⟨.commit 8, i, tr, base⟩ 997
      [predW 127 true, (930, .bits 32 (BitVec.ofNat 64 ld))]
      ([997, 998]) := by
  obtain ⟨hsb, hal⟩ := shb hpre
  have hs0 := kvSlot_lt L i 0
  have hs1 := kvSlot_lt L i (1 + 2 * tr)
  have hs2 := kvSlot_lt L i (2 + 2 * tr)
  mma_run []

private theorem run_elC8_skip (hpre : Pre P L mem0) (i tr : Nat) (base : Value) (ld : Nat) :
    Runs mlook L g ⟨.elC 8, i, tr, base⟩ ⟨.kvWait 3, i, tr, base⟩ 997
      [predW 127 false, (930, .bits 32 (BitVec.ofNat 64 ld))]
      ([997, 998, 1000, 1001, 1002]) := by
  obtain ⟨hsb, hal⟩ := shb hpre
  have hs0 := kvSlot_lt L i 0
  have hs1 := kvSlot_lt L i (1 + 2 * tr)
  have hs2 := kvSlot_lt L i (2 + 2 * tr)
  mma_run []

theorem step_elC8 (hpre : Pre P L mem0) (i tr : Nat) (base : Value) :
    (machine L g).StepAt ⟨.elC 8, i, tr, base⟩ := by
  have hc := code_at (pc := 996) (by decide)
  simp only [reduceMCodeA] at hc
  refine stepAt_of_post hc rfl (fun _ _ => rfl) ?_
  intro t e u hat hi hf
  obtain ⟨mk, inst, ld, he, rfl⟩ := fires_elect hf
  by_cases hl : laneOf L g = ld
  · refine post_runs mlook_ok ?_ ?_ ?_ (run_elC8_lead hpre i tr base ld) hat
      (elect_mk (dst := (some 930)) (show t.pc = 996 from hat.1) hat.2.2.2.1 (by simp [hl]))
    · simp [next, he, hl]
    · decide
    · exact ⟨⟨hi.1.t, hi.1.i, hi.1.trip⟩, nofun⟩
  · refine post_runs mlook_ok ?_ ?_ ?_ (run_elC8_skip hpre i tr base ld) hat
      (elect_mk (dst := (some 930)) (show t.pc = 996 from hat.1) hat.2.2.2.1 (by simpa using hl))
    · simp [next, he, hl, afterCommit, skipGrp, isPv, pvIdx, afterGrp]
    · decide
    · exact ⟨⟨hi.1.t, hi.1.i, hi.1.trip⟩, nofun⟩

private theorem run_elC9_lead (hpre : Pre P L mem0) (i tr : Nat) (base : Value) (ld : Nat) :
    Runs mlook L g ⟨.elC 9, i, tr, base⟩ ⟨.commit 9, i, tr, base⟩ 1053
      [predW 129 true, (944, .bits 32 (BitVec.ofNat 64 ld))]
      ([1053, 1054, 1055]) := by
  obtain ⟨hsb, hal⟩ := shb hpre
  have hs0 := kvSlot_lt L i 0
  have hs1 := kvSlot_lt L i (1 + 2 * tr)
  have hs2 := kvSlot_lt L i (2 + 2 * tr)
  mma_run []

private theorem run_elC9_skip (hpre : Pre P L mem0) (i tr : Nat) (base : Value) (ld : Nat) :
    Runs mlook L g ⟨.elC 9, i, tr, base⟩ ⟨.pWait 3, i, tr, base⟩ 1053
      [predW 129 false, (944, .bits 32 (BitVec.ofNat 64 ld))]
      ([1053, 1054]) := by
  obtain ⟨hsb, hal⟩ := shb hpre
  have hs0 := kvSlot_lt L i 0
  have hs1 := kvSlot_lt L i (1 + 2 * tr)
  have hs2 := kvSlot_lt L i (2 + 2 * tr)
  mma_run []

theorem step_elC9 (hpre : Pre P L mem0) (i tr : Nat) (base : Value) :
    (machine L g).StepAt ⟨.elC 9, i, tr, base⟩ := by
  have hc := code_at (pc := 1052) (by decide)
  simp only [reduceMCodeA] at hc
  refine stepAt_of_post hc rfl (fun _ _ => rfl) ?_
  intro t e u hat hi hf
  obtain ⟨mk, inst, ld, he, rfl⟩ := fires_elect hf
  by_cases hl : laneOf L g = ld
  · refine post_runs mlook_ok ?_ ?_ ?_ (run_elC9_lead hpre i tr base ld) hat
      (elect_mk (dst := (some 944)) (show t.pc = 1052 from hat.1) hat.2.2.2.1 (by simp [hl]))
    · simp [next, he, hl]
    · decide
    · exact ⟨⟨hi.1.t, hi.1.i, hi.1.trip⟩, nofun⟩
  · refine post_runs mlook_ok ?_ ?_ ?_ (run_elC9_skip hpre i tr base ld) hat
      (elect_mk (dst := (some 944)) (show t.pc = 1052 from hat.1) hat.2.2.2.1 (by simpa using hl))
    · simp [next, he, hl, afterCommit, skipGrp, isPv, pvIdx, afterGrp]
    · decide
    · exact ⟨⟨hi.1.t, hi.1.i, hi.1.trip⟩, nofun⟩

private theorem run_elC10_lead (hpre : Pre P L mem0) (i tr : Nat) (base : Value) (ld : Nat) :
    Runs mlook L g ⟨.elC 10, i, tr, base⟩ ⟨.commit 10, i, tr, base⟩ 1098
      [predW 131 true, (952, .bits 32 (BitVec.ofNat 64 ld))]
      ([1098, 1099, 1100]) := by
  obtain ⟨hsb, hal⟩ := shb hpre
  have hs0 := kvSlot_lt L i 0
  have hs1 := kvSlot_lt L i (1 + 2 * tr)
  have hs2 := kvSlot_lt L i (2 + 2 * tr)
  mma_run []

private theorem run_elC10_skip (hpre : Pre P L mem0) (i tr : Nat) (base : Value) (ld : Nat) :
    Runs mlook L g ⟨.elC 10, i, tr, base⟩ ⟨.elC 11, i, tr, base⟩ 1098
      [predW 131 false, (952, .bits 32 (BitVec.ofNat 64 ld))]
      ([1098, 1099]) := by
  obtain ⟨hsb, hal⟩ := shb hpre
  have hs0 := kvSlot_lt L i 0
  have hs1 := kvSlot_lt L i (1 + 2 * tr)
  have hs2 := kvSlot_lt L i (2 + 2 * tr)
  mma_run []

theorem step_elC10 (hpre : Pre P L mem0) (i tr : Nat) (base : Value) :
    (machine L g).StepAt ⟨.elC 10, i, tr, base⟩ := by
  have hc := code_at (pc := 1097) (by decide)
  simp only [reduceMCodeA] at hc
  refine stepAt_of_post hc rfl (fun _ _ => rfl) ?_
  intro t e u hat hi hf
  obtain ⟨mk, inst, ld, he, rfl⟩ := fires_elect hf
  by_cases hl : laneOf L g = ld
  · refine post_runs mlook_ok ?_ ?_ ?_ (run_elC10_lead hpre i tr base ld) hat
      (elect_mk (dst := (some 952)) (show t.pc = 1097 from hat.1) hat.2.2.2.1 (by simp [hl]))
    · simp [next, he, hl]
    · decide
    · exact ⟨⟨hi.1.t, hi.1.i, hi.1.trip⟩, nofun⟩
  · refine post_runs mlook_ok ?_ ?_ ?_ (run_elC10_skip hpre i tr base ld) hat
      (elect_mk (dst := (some 952)) (show t.pc = 1097 from hat.1) hat.2.2.2.1 (by simpa using hl))
    · simp [next, he, hl, afterCommit, skipGrp, isPv, pvIdx, afterGrp]
    · decide
    · exact ⟨⟨hi.1.t, hi.1.i, hi.1.trip⟩, nofun⟩

private theorem run_commit0 (hpre : Pre P L mem0) (i tr : Nat) (base : Value) :
    Runs mlook L g ⟨.commit 0, i, tr, base⟩ ⟨.qWait 1, i, tr, base⟩ 670
      []
      ([]) := by
  obtain ⟨hsb, hal⟩ := shb hpre
  have hs0 := kvSlot_lt L i 0
  have hs1 := kvSlot_lt L i (1 + 2 * tr)
  have hs2 := kvSlot_lt L i (2 + 2 * tr)
  mma_run []

theorem step_commit0 (hpre : Pre P L mem0) (i tr : Nat) (base : Value) :
    (machine L g).StepAt ⟨.commit 0, i, tr, base⟩ := by
  have hc := code_at (pc := 669) (by decide)
  simp only [reduceMCodeA] at hc
  refine stepAt_of_post hc rfl (fun _ _ => rfl) ?_
  intro t e u hat hi hf
  obtain rfl := fires_adv (by simp only [AdvOp]) hf
  refine post_runs mlook_ok ?_ ?_ ?_ (run_commit0 hpre i tr base) hat
    (next_mk (show t.pc = 669 from hat.1) hat.2.2.2.1)
  · simp [next, mmaNext, isPv, pvIdx, pvGrp, afterGrp, skipGrp, p2Next, kvNext, pNext,
      afterCommit, shflNext]
  · decide
  · exact ⟨⟨hi.1.t, hi.1.i, hi.1.trip⟩, nofun⟩

private theorem run_commit1 (hpre : Pre P L mem0) (i tr : Nat) (base : Value) :
    Runs mlook L g ⟨.commit 1, i, tr, base⟩ ⟨.elC 2, i, tr, base⟩ 733
      []
      ([]) := by
  obtain ⟨hsb, hal⟩ := shb hpre
  have hs0 := kvSlot_lt L i 0
  have hs1 := kvSlot_lt L i (1 + 2 * tr)
  have hs2 := kvSlot_lt L i (2 + 2 * tr)
  mma_run []

theorem step_commit1 (hpre : Pre P L mem0) (i tr : Nat) (base : Value) :
    (machine L g).StepAt ⟨.commit 1, i, tr, base⟩ := by
  have hc := code_at (pc := 732) (by decide)
  simp only [reduceMCodeA] at hc
  refine stepAt_of_post hc rfl (fun _ _ => rfl) ?_
  intro t e u hat hi hf
  obtain rfl := fires_adv (by simp only [AdvOp]) hf
  refine post_runs mlook_ok ?_ ?_ ?_ (run_commit1 hpre i tr base) hat
    (next_mk (show t.pc = 732 from hat.1) hat.2.2.2.1)
  · simp [next, mmaNext, isPv, pvIdx, pvGrp, afterGrp, skipGrp, p2Next, kvNext, pNext,
      afterCommit, shflNext]
  · decide
  · exact ⟨⟨hi.1.t, hi.1.i, hi.1.trip⟩, nofun⟩

private theorem run_commit3 (hpre : Pre P L mem0) (i tr : Nat) (base : Value) :
    Runs mlook L g ⟨.commit 3, i, tr, base⟩ ⟨.pWait 1, i, tr, base⟩ 876
      []
      ([]) := by
  obtain ⟨hsb, hal⟩ := shb hpre
  have hs0 := kvSlot_lt L i 0
  have hs1 := kvSlot_lt L i (1 + 2 * tr)
  have hs2 := kvSlot_lt L i (2 + 2 * tr)
  mma_run []

theorem step_commit3 (hpre : Pre P L mem0) (i tr : Nat) (base : Value) :
    (machine L g).StepAt ⟨.commit 3, i, tr, base⟩ := by
  have hc := code_at (pc := 875) (by decide)
  simp only [reduceMCodeA] at hc
  refine stepAt_of_post hc rfl (fun _ _ => rfl) ?_
  intro t e u hat hi hf
  obtain rfl := fires_adv (by simp only [AdvOp]) hf
  refine post_runs mlook_ok ?_ ?_ ?_ (run_commit3 hpre i tr base) hat
    (next_mk (show t.pc = 875 from hat.1) hat.2.2.2.1)
  · simp [next, mmaNext, isPv, pvIdx, pvGrp, afterGrp, skipGrp, p2Next, kvNext, pNext,
      afterCommit, shflNext]
  · decide
  · exact ⟨⟨hi.1.t, hi.1.i, hi.1.trip⟩, nofun⟩

private theorem run_commit4 (hpre : Pre P L mem0) (i tr : Nat) (base : Value) :
    Runs mlook L g ⟨.commit 4, i, tr, base⟩ ⟨.elM 5, i, tr, base⟩ 920
      []
      ([920]) := by
  obtain ⟨hsb, hal⟩ := shb hpre
  have hs0 := kvSlot_lt L i 0
  have hs1 := kvSlot_lt L i (1 + 2 * tr)
  have hs2 := kvSlot_lt L i (2 + 2 * tr)
  mma_run []

theorem step_commit4 (hpre : Pre P L mem0) (i tr : Nat) (base : Value) :
    (machine L g).StepAt ⟨.commit 4, i, tr, base⟩ := by
  have hc := code_at (pc := 919) (by decide)
  simp only [reduceMCodeA] at hc
  refine stepAt_of_post hc rfl (fun _ _ => rfl) ?_
  intro t e u hat hi hf
  obtain rfl := fires_adv (by simp only [AdvOp]) hf
  refine post_runs mlook_ok ?_ ?_ ?_ (run_commit4 hpre i tr base) hat
    (next_mk (show t.pc = 919 from hat.1) hat.2.2.2.1)
  · simp [next, mmaNext, isPv, pvIdx, pvGrp, afterGrp, skipGrp, p2Next, kvNext, pNext,
      afterCommit, shflNext]
  · decide
  · exact ⟨⟨hi.1.t, hi.1.i, hi.1.trip⟩, nofun⟩

private theorem run_commit5 (hpre : Pre P L mem0) (i tr : Nat) (base : Value) :
    Runs mlook L g ⟨.commit 5, i, tr, base⟩ ⟨.elC 6, i, tr, base⟩ 978
      []
      ([]) := by
  obtain ⟨hsb, hal⟩ := shb hpre
  have hs0 := kvSlot_lt L i 0
  have hs1 := kvSlot_lt L i (1 + 2 * tr)
  have hs2 := kvSlot_lt L i (2 + 2 * tr)
  mma_run []

theorem step_commit5 (hpre : Pre P L mem0) (i tr : Nat) (base : Value) :
    (machine L g).StepAt ⟨.commit 5, i, tr, base⟩ := by
  have hc := code_at (pc := 977) (by decide)
  simp only [reduceMCodeA] at hc
  refine stepAt_of_post hc rfl (fun _ _ => rfl) ?_
  intro t e u hat hi hf
  obtain rfl := fires_adv (by simp only [AdvOp]) hf
  refine post_runs mlook_ok ?_ ?_ ?_ (run_commit5 hpre i tr base) hat
    (next_mk (show t.pc = 977 from hat.1) hat.2.2.2.1)
  · simp [next, mmaNext, isPv, pvIdx, pvGrp, afterGrp, skipGrp, p2Next, kvNext, pNext,
      afterCommit, shflNext]
  · decide
  · exact ⟨⟨hi.1.t, hi.1.i, hi.1.trip⟩, nofun⟩

private theorem run_commit7 (hpre : Pre P L mem0) (i tr : Nat) (base : Value) :
    Runs mlook L g ⟨.commit 7, i, tr, base⟩ ⟨.elC 8, i, tr, base⟩ 996
      []
      ([]) := by
  obtain ⟨hsb, hal⟩ := shb hpre
  have hs0 := kvSlot_lt L i 0
  have hs1 := kvSlot_lt L i (1 + 2 * tr)
  have hs2 := kvSlot_lt L i (2 + 2 * tr)
  mma_run []

theorem step_commit7 (hpre : Pre P L mem0) (i tr : Nat) (base : Value) :
    (machine L g).StepAt ⟨.commit 7, i, tr, base⟩ := by
  have hc := code_at (pc := 995) (by decide)
  simp only [reduceMCodeA] at hc
  refine stepAt_of_post hc rfl (fun _ _ => rfl) ?_
  intro t e u hat hi hf
  obtain rfl := fires_adv (by simp only [AdvOp]) hf
  refine post_runs mlook_ok ?_ ?_ ?_ (run_commit7 hpre i tr base) hat
    (next_mk (show t.pc = 995 from hat.1) hat.2.2.2.1)
  · simp [next, mmaNext, isPv, pvIdx, pvGrp, afterGrp, skipGrp, p2Next, kvNext, pNext,
      afterCommit, shflNext]
  · decide
  · exact ⟨⟨hi.1.t, hi.1.i, hi.1.trip⟩, nofun⟩

private theorem run_commit8 (hpre : Pre P L mem0) (i tr : Nat) (base : Value) :
    Runs mlook L g ⟨.commit 8, i, tr, base⟩ ⟨.kvWait 3, i, tr, base⟩ 1000
      []
      ([1000, 1001, 1002]) := by
  obtain ⟨hsb, hal⟩ := shb hpre
  have hs0 := kvSlot_lt L i 0
  have hs1 := kvSlot_lt L i (1 + 2 * tr)
  have hs2 := kvSlot_lt L i (2 + 2 * tr)
  mma_run []

theorem step_commit8 (hpre : Pre P L mem0) (i tr : Nat) (base : Value) :
    (machine L g).StepAt ⟨.commit 8, i, tr, base⟩ := by
  have hc := code_at (pc := 999) (by decide)
  simp only [reduceMCodeA] at hc
  refine stepAt_of_post hc rfl (fun _ _ => rfl) ?_
  intro t e u hat hi hf
  obtain rfl := fires_adv (by simp only [AdvOp]) hf
  refine post_runs mlook_ok ?_ ?_ ?_ (run_commit8 hpre i tr base) hat
    (next_mk (show t.pc = 999 from hat.1) hat.2.2.2.1)
  · simp [next, mmaNext, isPv, pvIdx, pvGrp, afterGrp, skipGrp, p2Next, kvNext, pNext,
      afterCommit, shflNext]
  · decide
  · exact ⟨⟨hi.1.t, hi.1.i, hi.1.trip⟩, nofun⟩

private theorem run_commit9 (hpre : Pre P L mem0) (i tr : Nat) (base : Value) :
    Runs mlook L g ⟨.commit 9, i, tr, base⟩ ⟨.pWait 3, i, tr, base⟩ 1057
      []
      ([]) := by
  obtain ⟨hsb, hal⟩ := shb hpre
  have hs0 := kvSlot_lt L i 0
  have hs1 := kvSlot_lt L i (1 + 2 * tr)
  have hs2 := kvSlot_lt L i (2 + 2 * tr)
  mma_run []

theorem step_commit9 (hpre : Pre P L mem0) (i tr : Nat) (base : Value) :
    (machine L g).StepAt ⟨.commit 9, i, tr, base⟩ := by
  have hc := code_at (pc := 1056) (by decide)
  simp only [reduceMCodeA] at hc
  refine stepAt_of_post hc rfl (fun _ _ => rfl) ?_
  intro t e u hat hi hf
  obtain rfl := fires_adv (by simp only [AdvOp]) hf
  refine post_runs mlook_ok ?_ ?_ ?_ (run_commit9 hpre i tr base) hat
    (next_mk (show t.pc = 1056 from hat.1) hat.2.2.2.1)
  · simp [next, mmaNext, isPv, pvIdx, pvGrp, afterGrp, skipGrp, p2Next, kvNext, pNext,
      afterCommit, shflNext]
  · decide
  · exact ⟨⟨hi.1.t, hi.1.i, hi.1.trip⟩, nofun⟩

private theorem run_commit10 (hpre : Pre P L mem0) (i tr : Nat) (base : Value) :
    Runs mlook L g ⟨.commit 10, i, tr, base⟩ ⟨.elC 11, i, tr, base⟩ 1102
      []
      ([]) := by
  obtain ⟨hsb, hal⟩ := shb hpre
  have hs0 := kvSlot_lt L i 0
  have hs1 := kvSlot_lt L i (1 + 2 * tr)
  have hs2 := kvSlot_lt L i (2 + 2 * tr)
  mma_run []

theorem step_commit10 (hpre : Pre P L mem0) (i tr : Nat) (base : Value) :
    (machine L g).StepAt ⟨.commit 10, i, tr, base⟩ := by
  have hc := code_at (pc := 1101) (by decide)
  simp only [reduceMCodeA] at hc
  refine stepAt_of_post hc rfl (fun _ _ => rfl) ?_
  intro t e u hat hi hf
  obtain rfl := fires_adv (by simp only [AdvOp]) hf
  refine post_runs mlook_ok ?_ ?_ ?_ (run_commit10 hpre i tr base) hat
    (next_mk (show t.pc = 1101 from hat.1) hat.2.2.2.1)
  · simp [next, mmaNext, isPv, pvIdx, pvGrp, afterGrp, skipGrp, p2Next, kvNext, pNext,
      afterCommit, shflNext]
  · decide
  · exact ⟨⟨hi.1.t, hi.1.i, hi.1.trip⟩, nofun⟩

private theorem run_relinquish (hpre : Pre P L mem0) (i tr : Nat) (base : Value) :
    Runs mlook L g ⟨.relinquish, i, tr, base⟩ ⟨.bar1, i, tr, base⟩ 1117
      []
      ([]) := by
  obtain ⟨hsb, hal⟩ := shb hpre
  have hs0 := kvSlot_lt L i 0
  have hs1 := kvSlot_lt L i (1 + 2 * tr)
  have hs2 := kvSlot_lt L i (2 + 2 * tr)
  mma_run []

theorem step_relinquish (hpre : Pre P L mem0) (i tr : Nat) (base : Value) :
    (machine L g).StepAt ⟨.relinquish, i, tr, base⟩ := by
  have hc := code_at (pc := 1116) (by decide)
  simp only [reduceMCodeA] at hc
  refine stepAt_of_post hc rfl (fun _ _ => rfl) ?_
  intro t e u hat hi hf
  obtain rfl := fires_adv (by simp only [AdvOp]) hf
  refine post_runs mlook_ok ?_ ?_ ?_ (run_relinquish hpre i tr base) hat
    (next_mk (show t.pc = 1116 from hat.1) hat.2.2.2.1)
  · simp [next, mmaNext, isPv, pvIdx, pvGrp, afterGrp, skipGrp, p2Next, kvNext, pNext,
      afterCommit, shflNext]
  · decide
  · exact ⟨⟨hi.1.t, hi.1.i, hi.1.trip⟩, nofun⟩

private theorem run_arrivePeer (hpre : Pre P L mem0) (i tr : Nat) (base : Value) :
    Runs mlook L g ⟨.arrivePeer, i, tr, base⟩ ⟨.waitDealloc, i, tr, base⟩ 1122
      []
      ([]) := by
  obtain ⟨hsb, hal⟩ := shb hpre
  have hs0 := kvSlot_lt L i 0
  have hs1 := kvSlot_lt L i (1 + 2 * tr)
  have hs2 := kvSlot_lt L i (2 + 2 * tr)
  mma_run []

theorem step_arrivePeer (hpre : Pre P L mem0) (i tr : Nat) (base : Value) :
    (machine L g).StepAt ⟨.arrivePeer, i, tr, base⟩ := by
  have hc := code_at (pc := 1121) (by decide)
  simp only [reduceMCodeA] at hc
  refine stepAt_of_post hc rfl (fun _ _ => rfl) ?_
  intro t e u hat hi hf
  obtain rfl := fires_arrive hf
  refine post_runs mlook_ok ?_ ?_ ?_ (run_arrivePeer hpre i tr base) hat
    (next_mk (show t.pc = 1121 from hat.1) hat.2.2.2.1)
  · simp [next, mmaNext, isPv, pvIdx, pvGrp, afterGrp, skipGrp, p2Next, kvNext, pNext,
      afterCommit, shflNext]
  · decide
  · exact ⟨⟨hi.1.t, hi.1.i, hi.1.trip⟩, nofun⟩

private theorem run_bar0 (hpre : Pre P L mem0) (i tr : Nat) (base : Value) :
    Runs mlook L g ⟨.bar0, i, tr, base⟩ ⟨.ldBase, i, tr, base⟩ 545
      []
      ([]) := by
  obtain ⟨hsb, hal⟩ := shb hpre
  have hs0 := kvSlot_lt L i 0
  have hs1 := kvSlot_lt L i (1 + 2 * tr)
  have hs2 := kvSlot_lt L i (2 + 2 * tr)
  mma_run []

theorem step_bar0 (hpre : Pre P L mem0) (i tr : Nat) (base : Value) :
    (machine L g).StepAt ⟨.bar0, i, tr, base⟩ := by
  have hc := code_at (pc := 544) (by decide)
  simp only [reduceMCodeA] at hc
  refine stepAt_of_post hc rfl (fun _ _ => rfl) ?_
  intro t e u hat hi hf
  obtain rfl := fires_adv (by simp only [AdvOp]) hf
  refine post_runs mlook_ok ?_ ?_ ?_ (run_bar0 hpre i tr base) hat
    (next_mk (show t.pc = 544 from hat.1) hat.2.2.2.1)
  · simp [next, mmaNext, isPv, pvIdx, pvGrp, afterGrp, skipGrp, p2Next, kvNext, pNext,
      afterCommit, shflNext]
  · decide
  · exact ⟨⟨hi.1.t, hi.1.i, hi.1.trip⟩, nofun⟩



/-! ### Head and end sites -/

theorem step_exit (i tr : Nat) (base : Value) :
    (machine L g).StepAt ⟨.exit, i, tr, base⟩ := by
  have hc := code_at (pc := 4896) (by decide)
  simp only [reduceMCodeA] at hc
  exact stepAt_exit hc (by simp) (fun _ _ => rfl)

private theorem fires_ldBase {A : List Assumption} {t u : TState} {e : Event} {pc : Nat}
    (hf : Fires pc (eventTmpl A L g t (lkCode mlook 545).op) e (some u)) :
    ∃ a bs, e.kind = .rd a bs ∧ u = afterLoad t [379] bs := by
  simp only [reduceMCodeA, eventTmpl] at hf
  rw [memTmpl_direct_weakLoad rfl rfl rfl rfl rfl] at hf
  simp only [loadTmpl] at hf
  split at hf
  · simp [Fires] at hf
  · obtain ⟨bs, -, rfl, hu⟩ := hf
    exact ⟨_, bs, rfl, Option.some.inj hu⟩

private theorem run_ldBase (hpre : Pre P L mem0) (i tr : Nat) (base v : Value) :
    Runs mlook L g ⟨.ldBase, i, tr, base⟩ ⟨.shflQ, i, tr, v⟩ 546 [(379, v)]
      [546, 547, 548, 549] := by
  obtain ⟨hsb, hal⟩ := shb hpre
  intro t hat
  obtain ⟨hpc, hs, ha, hflt, hB, hR⟩ := hat
  unfold_tbl hR
  mma_land []

theorem step_ldBase (hpre : Pre P L mem0) (i tr : Nat) (base : Value) :
    (machine L g).StepAt ⟨.ldBase, i, tr, base⟩ := by
  have hc := code_at (pc := 545) (by decide)
  refine stepAt_of_post hc (by simp only [reduceMCodeA]; rfl)
    (fun _ _ => by simp only [reduceMCodeA]; rfl) ?_
  intro t e u hat hi hf
  obtain ⟨a, bs, he, rfl⟩ := fires_ldBase hf
  cases hrb : rebuild 3 bs with
  | error f =>
    exact Step.Post.fault (f := f) (by simp [next, he, hrb]) (by simp [afterLoad, hrb])
  | ok v =>
    refine post_runs mlook_ok (d' := ⟨.shflQ, i, tr, v⟩) ?_ (by decide)
      ⟨⟨hi.1.t, nofun, trivial⟩, nofun⟩ (run_ldBase hpre i tr base v) hat ?_
    · simp [next, he, hrb]
    · obtain ⟨pc, regs, cf, sub, acc, f⟩ := t
      obtain ⟨hpc, hs, ha, hflt, -⟩ := hat
      simp only at hpc hs ha hflt
      subst hpc hs ha hflt
      simp only [afterLoad, hrb, setRegs, List.nil_append, List.length_singleton, Nat.zero_add,
        Nat.lt_irrefl, ↓reduceIte, setReg, Site.pc, Site.sub, TState.mk.injEq, true_and, and_true]
      try and_intros
      all_goals first
        | rfl
        | (funext k; by_cases hk : k = 379 <;> simp [toRegsOver, Function.update, hk])

private theorem fires_alloc {A : List Assumption} {t u : TState} {e : Event} {pc : Nat}
    (hs : t.sub = 0) (hf : Fires pc (eventTmpl A L g t (lkCode mlook 543).op) e (some u)) :
    u = if laneOf L g = 0 then { t with sub := 1 } else PTX.next t := by
  simp only [reduceMCodeA, eventTmpl, tcTmpl, hs] at hf
  refine EventFrame.callbackFrame_fires
    (P := fun x => x = if laneOf L g = 0 then { t with sub := 1 } else PTX.next t) ?_ hf
  repeat' first
    | rfl
    | apply EventFrame.ofExec_frame
    | (apply EventFrame.allOk_bind; intro v)
    | (dsimp only; done)
    | split

private theorem fires_allocW {A : List Assumption} {t u : TState} {e : Event} {pc : Nat}
    (hs : t.sub = 1) (hf : Fires pc (eventTmpl A L g t (lkCode mlook 543).op) e (some u)) :
    u = { t with pc := t.pc + 1, sub := 0 } := by
  simp only [reduceMCodeA, eventTmpl, tcTmpl, hs] at hf
  refine EventFrame.callbackFrame_fires
    (P := fun x => x = { t with pc := t.pc + 1, sub := 0 }) ?_ hf
  repeat' first
    | rfl
    | apply EventFrame.ofExec_frame
    | (apply EventFrame.allOk_bind; intro v)
    | (dsimp only; done)
    | split

theorem step_alloc (i tr : Nat) (base : Value) :
    (machine L g).StepAt ⟨.alloc, i, tr, base⟩ := by
  have hc := code_at (pc := 543) (by decide)
  refine stepAt_of_post hc (by simp only [reduceMCodeA]; rfl)
    (fun _ _ => by simp only [reduceMCodeA]; rfl) ?_
  intro t e u hat hi hf
  rw [fires_alloc hat.2.1 hf]
  obtain ⟨hpc, hs, ha, hflt, hB, hR⟩ := hat
  by_cases hl : laneOf L g = 0
  · simp only [hl, ↓reduceIte]
    refine Step.Post.here (C := machine L g) (d' := ⟨.allocWrite, i, tr, base⟩)
      (by simp [next, hl]) ⟨hpc, rfl, ha, hflt, base_frame hB (fun _ _ => rfl), ?_⟩ ⟨⟨hi.1.t,
          nofun, trivial⟩, nofun⟩
    exact hR
  · simp only [hl, ↓reduceIte]
    refine post_runs mlook_ok (d' := ⟨.bar0, i, tr, base⟩) (pcs := []) (by simp [next, hl])
      (by decide) ⟨⟨hi.1.t, nofun, trivial⟩, nofun⟩ ?_ ⟨hpc, hs, ha, hflt, hB, hR⟩
      (next_mk (show t.pc = 543 from hpc) hflt)
    intro t hat
    mma_open
    mma_land []

theorem step_allocWrite (i tr : Nat) (base : Value) :
    (machine L g).StepAt ⟨.allocWrite, i, tr, base⟩ := by
  have hc := code_at (pc := 543) (by decide)
  refine stepAt_of_post hc (by simp only [reduceMCodeA]; rfl)
    (fun _ _ => by simp only [reduceMCodeA]; rfl) ?_
  intro t e u hat hi hf
  rw [fires_allocW hat.2.1 hf]
  obtain ⟨hpc, hs, ha, hflt, hB, hR⟩ := hat
  refine Step.Post.here (C := machine L g) (d' := ⟨.bar0, i, tr, base⟩)
    (by simp [next]) ⟨by simp only [hpc]; rfl, rfl, ha, hflt, base_frame hB (fun _ _ => rfl), ?_⟩
    ⟨⟨hi.1.t, nofun, trivial⟩, nofun⟩
  simp only [regTbl, RegsHold] at hR ⊢
  exact ⟨hR.1, trivial⟩

private theorem run_dealloc (i tr : Nat) (base : Value) :
    Runs mlook L g ⟨.dealloc, i, tr, base⟩ ⟨.exit, i, tr, base⟩ 1127 []
      [1127, 1128, 1203, 1204, 3750, 3751, 3752] := by
  mma_run [truncBits, ne_eq, not_true_eq_false, not_false_eq_true, decide_true, decide_false]

theorem step_dealloc (i tr : Nat) (base : Value) :
    (machine L g).StepAt ⟨.dealloc, i, tr, base⟩ := by
  have hc := code_at (pc := 1126) (by decide)
  simp only [reduceMCodeA] at hc
  refine stepAt_of_post hc rfl (fun _ _ => rfl) ?_
  intro t e u hat hi hf
  obtain rfl := fires_adv (by simp only [AdvOp]) hf
  refine post_runs mlook_ok ?_ ?_ ?_ (run_dealloc i tr base) hat
    (next_mk (show t.pc = 1126 from hat.1) hat.2.2.2.1)
  · simp [next]
  · decide
  · exact ⟨⟨hi.1.t, nofun, trivial⟩, nofun⟩


/-! ### The hand-off pointer (`mapa`) -/

private theorem cta_lt (hg : g < L.threads) : g / L.block < L.grid := by
  simp only [Launch.threads] at hg
  exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hg)

private theorem rank_eq (hpre : Pre P L mem0) : rankOf L g = ctaOf L g % 2 := by
  simp only [rankOf, Launch.oneDim_rankOfCta hpre.oneDimLaunch.1, hpre.cluster]

private theorem peer_ok (hpre : Pre P L mem0) (hg : g < L.threads) :
    L.peerCta (g / L.block) (1 - ctaOf L g % 2) = some (peer L g) := by
  have hcl := hpre.cluster
  have hgr := hpre.grid
  have h1 := hpre.oneDimLaunch.1
  have hcta := cta_lt hg
  simp only [Launch.peerCta, Launch.oneDim_clusterOfCta h1, Launch.oneDim_clusterStart h1,
    Launch.oneDim_clusterSizeOf h1, hcl, peer, clusterOf, ctaOf, rank]
  have hX : g / L.block / 2 * 2 + (1 - g / L.block % 2) < L.grid := by
    rw [hgr]; rw [hgr] at hcta; omega
  have hlt : 1 - g / L.block % 2 < 2 := by omega
  simp [hcta, hlt, hX]

private theorem mapa_step (hpre : Pre P L mem0) (hg : g < L.threads) {s : TState}
    {X : BitVec 64} (hf : s.fault = none)
    (h956 : s.regs 956 = some (b32 (L.sharedBase + 320))) (h957 : s.regs 957 = some (.bits 32 X))
    (hX : (truncBits 32 X).toNat = 1 - ctaOf L g % 2) :
    execInstr [] L g ⟨none, .addr (.mapa false 32 958 (.reg 956) (.reg 957))⟩ s =
      some (PTX.next (setReg s 958 (peerPtr L g))) := by
  obtain ⟨hsb, hal⟩ := shb hpre
  apply execInstr_unguarded hf rfl
  rw [PTX.V5.Core.execLocalA_nil, execLocal_mapa_cluster (n := L.sharedBase + 320)
    (peer := peer L g) h956 (by omega) hg (cta_lt hg)
    (rb := truncBits 32 X) (by simp [readBits, readReg, h957, bind, Except.bind, pure,
      Except.pure]) (by rw [hX]; exact peer_ok hpre hg)]
  rfl

private theorem run_bar1 (hpre : Pre P L mem0) (hg : g < L.threads) (i tr : Nat) (base : Value) :
    Runs mlook L g ⟨.bar1, i, tr, base⟩ ⟨.arrivePeer, i, tr, base⟩ 1118 []
      [1118, 1119, 1120] := by
  obtain ⟨hsb, hal⟩ := shb hpre
  have hrk := rank_eq (g := g) hpre
  have hr2 : ctaOf L g % 2 < 2 := Nat.mod_lt _ (by decide)
  intro t hat
  mma_open
  simp only [reduceMPathA, Int.ofNat_eq_natCast, Nat.cast_ofNat]
  apply Exists.intro; constructor
  · pcc_unroll_step [hR, hB.rank, hB.bar320, Prologue.sb, hrk]
    have hX : (truncBits 32 (truncBits 32 (BitVec.ofNat 64 (ctaOf L g % 2)) ^^^
        truncBits 32 (BitVec.ofInt 64 ((1 : Nat) : Int)))).toNat = 1 - ctaOf L g % 2 := by
      simp only [truncBits, BitVec.toNat_ofNat, BitVec.toNat_xor, BitVec.toNat_ofInt,
        Nat.cast_one, Int.reduceMod, Int.reduceToNat, Nat.reducePow, Nat.reduceMod]
      simp (disch := omega) only [Nat.cast_ofNat, Int.reduceMod, Int.reduceToNat, Nat.reduceMod,
        Nat.mod_eq_of_lt, xor_one]
    apply PTX.V5.Cert.execPath_step rfl (mapa_step hpre hg rfl
      (by simp [toRegsOver, hB.bar320, Prologue.sb]) (by simp [toRegsOver]) hX)
    simp only [PTX.V5.Cert.setReg_mk_toRegsOver, PTX.V5.Cert.next_mk]
    mma_steps [hR, hB.smem, Prologue.sb]
  · refine atD_over hB ?_ (by first | (dsimp only; decide +kernel) | rfl)
      (by first | (rw [hs]; rfl) | rw [hs]) (by first | rfl | exact ha) ?_
    · simp only [List.map_cons, List.map_nil, PTX.V5.Tactics.reduceInsReg]; decide
    unfold_goal
    simp only [PTX.V5.Tactics.reduceToRegsOver, PTX.V5.Tactics.reduceInsReg, hR, and_true,
      true_and]
    try and_intros
    all_goals reg_close []

theorem step_bar1 (hpre : Pre P L mem0) (hg : g < L.threads) (i tr : Nat) (base : Value) :
    (machine L g).StepAt ⟨.bar1, i, tr, base⟩ := by
  have hc := code_at (pc := 1117) (by decide)
  simp only [reduceMCodeA] at hc
  refine stepAt_of_post hc rfl (fun _ _ => rfl) ?_
  intro t e u hat hi hf
  obtain rfl := fires_adv (by simp only [AdvOp]) hf
  refine post_runs mlook_ok ?_ ?_ ?_ (run_bar1 hpre hg i tr base) hat
    (next_mk (show t.pc = 1117 from hat.1) hat.2.2.2.1)
  · simp [next]
  · decide
  · exact ⟨⟨hi.1.t, nofun, trivial⟩, nofun⟩

/-! ### The hand-off poll -/

private theorem run_waitDealloc_ok (i tr : Nat) (base : Value) :
    Runs mlook L g ⟨.waitDealloc, i, tr, base⟩ ⟨.dealloc, i, tr, base⟩ 1123
      [predW 5467 true] [1123, 1125] := by
  mma_run []

private theorem run_waitDealloc_fail (i tr : Nat) (base : Value) :
    Runs mlook L g ⟨.waitDealloc, i, tr, base⟩ ⟨.waitDealloc, i, tr, base⟩ 1123
      [predW 5467 false] [1123, 1124] := by
  mma_run []

private theorem readBits_none {t : TState} {r : Nat} {v : Value} (h : t.regs r = some v)
    (hb : bitsOf v = none) : ∃ f, readBits L g t 32 (.reg r) = .error f := by
  cases v with
  | bits w x => simp [bitsOf] at hb
  | ptr w gen tg off =>
    exact ⟨_, by simp [readBits, readReg, h, bind, Except.bind, pure, Except.pure]; rfl⟩
  | _ =>
    simp only [bitsOf, Option.map_eq_none_iff] at hb
    exact ⟨_, by simp [readBits, readReg, h, hb, bind, Except.bind, pure, Except.pure]; rfl⟩

theorem step_waitDealloc (hpre : Pre P L mem0) (i tr : Nat) (base : Value) :
    (machine L g).StepAt ⟨.waitDealloc, i, tr, base⟩ := by
  have hc := code_at (pc := 1122) (by decide)
  simp only [reduceMCodeA] at hc
  refine stepAt_of_post hc rfl (fun _ _ => rfl) ?_
  intro t e u hat hi hf
  obtain ⟨m, q, ok, acq, sc, he, rfl⟩ := fires_poll hf
  have hu := next_set_mk (r := 5467) (v := .pred ok) (show t.pc = 1122 from hat.1) hat.2.2.2.1
  cases ok
  · refine post_runs mlook_ok ?_ ?_ hi (run_waitDealloc_fail i tr base) hat hu
    · simp [next, he]
    · decide
  · by_cases hb : (bitsOf base).isSome = true
    · refine post_runs mlook_ok (d' := ⟨.dealloc, i, tr, base⟩) ?_ ?_
        ⟨⟨hi.1.t, nofun, trivial⟩, fun _ => hb⟩
        (run_waitDealloc_ok i tr base) hat hu
      · simp [next, he, hb]
      · decide
    · refine Step.Post.dead (by simp [next, he, hb]) ?_
      rw [hu]
      obtain ⟨t', hx, hat'⟩ := run_waitDealloc_ok (L := L) (g := g) i tr base t hat
      have hgp : goodPath mlook [1123, 1125] = true := by decide
      have hr := runPath_generic (goodPath_table mlook_ok hgp)
        (by rw [goodPath_exec hgp]; exact hx)
      obtain ⟨hpc, -, -, hflt, -, hR⟩ := hat'
      simp only [regTbl, RegsHold] at hR
      obtain ⟨f, hrf⟩ := readBits_none (L := L) (g := g) hR.1
        (by simpa [Option.isSome_iff_ne_none] using hb)
      refine ⟨t', f, run_rtg hr, ?_⟩
      have hc' := code_at (pc := 1126) (by decide)
      simp only [reduceMCodeA] at hc'
      have hbl : L.block % 32 = 0 := by rw [hpre.block]
      simp [out, hflt, show t'.pc = 1126 from hpc, hc', guardHolds, eventTmpl, tcTmpl, hbl, hrf,
        ofExec, bind, Except.bind, pure, Except.pure, Op.isLocal]


end Steps

/-! ### The events of the sites -/

section Events
open PTX.V5.Domain
variable {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat}
variable {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat}

/-- The shared-memory bounds the event lemmas use. -/
theorem sb_bounds (hpre : Pre P L mem0) :
    L.sharedBase + 328 < 2 ^ 32 ∧ L.sharedBase % 8 = 0 := by
  have hbase := hpre.sharedRange
  unfold sharedBytes at hbase
  have hal := hpre.sharedAlignment
  omega

theorem kvPar_mod (L : Launch) (i u : Nat) : kvPar L i u % 2 = kvPar L i u := by
  simp [kvPar]

theorem pPar_mod (L : Launch) (i t : Nat) : pPar L i t % 2 = pPar L i t := by
  simp [pPar]

/-- An event that uses no mbarrier object is no poll, arrival, commit, copy or cancellation
request on any object. -/
theorem quiet_of_kind {e : Event} (h : ¬ PTX.Flow.ObjectKind e.kind) (m : Loc) :
    okPoll m e = false ∧ arrivesOn m e = false ∧ commitsTo m e = false ∧
      issuesTo m e = false ∧ clcIssuesTo m e = false := by
  obtain ⟨pc, k⟩ := e
  cases k <;> simp_all [PTX.Flow.ObjectKind, okPoll, sourceWaitSuccess, arrivesOn, sourceArrive,
    commitsTo, issuesTo, clcIssuesTo]
  rename_i tk
  cases tk <;> simp_all

/-- An election's mask is the value its mask operand reads; an election that does not
continue is undefined behaviour. -/
theorem fires_elect_mask {A : List Assumption} {t : TState} {e : Event} {o : Option TState}
    {dst : Option Nat} {p : Nat} {mask : Opnd}
    {pc : Nat} {bits : BitVec 64} {ty : Option DType} (hm : readBits L g t 32 mask = .ok bits)
    (hf : Fires pc (eventTmpl A L g t (.warp ⟨.elect, ty, [dst, some p], [], some mask⟩)) e o) :
    (∃ inst leader, e = ⟨pc, .elect bits.toNat inst leader⟩) ∨ ∃ f, e = ⟨pc, .ub f⟩ := by
  simp only [eventTmpl, warpTmpl_elect, electTmpl, hm] at hf
  split_ifs at hf
  · obtain ⟨inst, leader, rfl, -⟩ := hf
    exact .inl ⟨inst, leader, rfl⟩
  · exact .inr ⟨_, hf.1⟩

private theorem code_eq {pc : Nat} {ins : Instr} (hs : (mlook pc).isSome = true)
    (hc : kernel.code[pc]? = some ins) : ins = lkCode mlook pc :=
  Option.some.inj (hc.symm.trans (code_at hs))

/-- A site whose instruction names no mbarrier object and is no MMA fires a quiet event. -/
private theorem quiet_at {pc : Nat} {t : TState} {ins : Instr} {e : Event} {o : Option TState}
    (hq : ((mlook pc).isSome && !objectOp (lkCode mlook pc).op &&
      !tcMmaOp (lkCode mlook pc).op) = true)
    (hc : kernel.code[pc]? = some ins)
    (hf : Fires pc (eventTmpl asms L g t ins.op) e o) :
    ¬ PTX.Flow.ObjectKind e.kind ∧ isMma e = false := by
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hq
  obtain ⟨⟨hs, ho⟩, hm⟩ := hq
  obtain rfl := code_eq hs hc
  refine ⟨PTX.Flow.notObject_of_op ho hf, ?_⟩
  cases hk : isMma e
  · rfl
  · exfalso
    unfold isMma at hk
    split at hk
    · rename_i heq
      have := PTX.Flow.fires_tcMma_op hf heq
      rw [hm] at this
      cases this
    · cases hk

/-- A poll at a barrier address and a parity held in registers. -/
private theorem wait_ev {A : List Assumption} {t : TState} {p base par pc : Nat} {acq : Bool}
    {sc : MbarScope} {e : Event} {o : Option TState} (a x : Nat)
    (hb : t.regs base = some (b32 a)) (hp : t.regs par = some (b32 x)) (ha : a < 2 ^ 32)
    (h8 : a % 8 = 0) (hx : x < 2 ^ 32)
    (hf : Fires pc (eventTmpl A L g t (.mbarWait p base 0 (.reg par) acq sc)) e o) :
    ∃ ok acq' sc', e.kind = .wait ⟨.shared, g / L.block, a⟩ (x % 2) ok acq' sc' := by
  obtain ⟨ok, acq', sc', he, -⟩ :=
    fires_wait_at (mbarLoc_b32 hb ha h8) (readBits_b32 hp hx) hf
  refine ⟨ok, acq', sc', by rw [he]; simp [BitVec.toNat_ofNat]; try omega⟩

/-- A cluster mbarrier of the thread's own CTA at a register's address plus an offset. -/
private theorem clusterLoc_off {t : TState} {base a off : Nat}
    (hr : t.regs base = some (b32 a)) (ha : a + off < 2 ^ 32) (h8 : (a + off) % 8 = 0) :
    mbarClusterLoc L g t base (off : Int) = .ok ⟨.shared, g / L.block, a + off⟩ := by
  have h64 : a < 18446744073709551616 := by omega
  have h32 : a < 4294967296 := by omega
  have ho : off < 18446744073709551616 := by omega
  simp [mbarClusterLoc, sharedEffAddr, readReg, hr, b32, readBits, truncBits,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt h64, Nat.mod_eq_of_lt h32, bind, Except.bind,
    pure, Except.pure, BitVec.toNat_add, h8]
  omega

/-- A commit at a barrier address held in a register plus an offset, with mask 3. -/
private theorem commit_ev {A : List Assumption} {t : TState} {base mk pc : Nat} {e : Event}
    {o : Option TState} (hpre : Pre P L mem0) (hg : g < L.threads) (a off : Nat)
    (hb : t.regs base = some (b32 a)) (hk : t.regs mk = some (.bits 16 (BitVec.ofNat 64 3)))
    (ha : a + off < 2 ^ 32) (h8 : (a + off) % 8 = 0)
    (hf : Fires pc (eventTmpl A L g t (.tcCommit .two base (off : Int) (some (.reg mk)))) e
      o) :
    e.kind = .tc (.commit (cSpec L g ⟨.shared, g / L.block, a + off⟩)) := by
  have hcta : g / L.block < L.grid := by
    unfold Launch.threads at hg
    rw [hpre.block] at hg ⊢
    omega
  have he := (fires_tcCommit_at (s := cSpec L g ⟨.shared, g / L.block, a + off⟩) hg
    (clusterLoc_off hb ha h8)
    (show readBits L g t 16 (.reg mk) = .ok (truncBits 16 (BitVec.ofNat 64 3)) by
      simp [readBits, readReg, hk, bind, Except.bind, pure, Except.pure]) ?_ hf).1
  · rw [he]
  · have hv := hpre.oneDimLaunch
    simp [TcCommit.resolve, cSpec, Launch.oneDim_clusterOfCta hv.1,
      Launch.oneDim_clusterStart hv.1, Launch.oneDim_clusterSizeOf hv.1,
      Launch.oneDimLaunch_clusterGridValid hv, hpre.cluster, hcta, truncBits]

/-- A register of a state's table. -/
local macro "reg_tbl" h:ident : term => `(RegsHold.mem (atD_regs $h) (by
  simp [regTbl, itemTbl, siteTbl, qTbl, s0Tbl, col0Tbl, col128Tbl, vTbl, tripTbl, kTbl,
    lastTbl, qkTbl, pvTbl, blk, rQDesc, shflDst, rCMask, qLow]))

/-- Closes the location equation of a barrier of the thread's CTA. -/
local macro "loc_close" : tactic =>
  `(tactic| (simp [FBar.loc, FBar.off, slotOf, stOf, kvU, cSpec, cBar, Prologue.sb] <;>
    try omega))

/-- Open a site's instruction. -/
local macro "site_code" hc:ident hf:ident : tactic => `(tactic| (
  have hx := code_eq (by decide) $hc
  subst hx
  simp only [reduceMCodeA] at $hf:ident))


private theorem ev_qWait (hpre : Pre P L mem0) {k : Fin 2} {i tt : Nat} {base : Value}
    {t : TState} {ins : Instr} {e : Event} {o : Option TState}
    (h : AtD L g ⟨.qWait k, i, tt, base⟩ t) (hc : kernel.code[(Site.qWait k).pc]? = some ins)
    (hf : Fires (Site.qWait k).pc (eventTmpl asms L g t ins.op) e o) :
    ∃ ok acq sc, e.kind = .wait (bar L g (.qFull k)) (i % 2) ok acq sc := by
  have hb := sb_bounds hpre
  have hB := atD_base h
  fin_cases k <;> site_code hc hf
  · obtain ⟨ok, acq, sc, he⟩ := wait_ev (L.sharedBase) (i % 2) (base := 337) (par := 3922)
      (by rw [hB.smem, Prologue.sb, Nat.add_zero]) (reg_tbl h) (by omega) (by omega) (by omega) hf
    exact ⟨ok, acq, sc, by rw [he, Nat.mod_mod]; rfl⟩
  · obtain ⟨ok, acq, sc, he⟩ := wait_ev (L.sharedBase + 8) (i % 2) (base := 883)
      (par := 3922) (reg_tbl h) (reg_tbl h) (by omega) (by omega) (by omega) hf
    exact ⟨ok, acq, sc, by rw [he, Nat.mod_mod]; rfl⟩


private theorem ev_kvWait (hpre : Pre P L mem0) {k : Fin 4} {i tt : Nat} {base : Value}
    {t : TState} {ins : Instr} {e : Event} {o : Option TState}
    (h : AtD L g ⟨.kvWait k, i, tt, base⟩ t) (hc : kernel.code[(Site.kvWait k).pc]? = some ins)
    (hf : Fires (Site.kvWait k).pc (eventTmpl asms L g t ins.op) e o) :
    ∃ ok acq sc, e.kind = .wait (bar L g (.kvFull (slotOf L i (kvU k tt))))
      (kvPar L i (kvU k tt)) ok acq sc := by
  have hb := sb_bounds hpre
  have h0 := kvSlot_lt L i 0
  have h1 := kvSlot_lt L i (1 + 2 * tt)
  have h2 := kvSlot_lt L i (2 + 2 * tt)
  have hp0 := kvPar_lt L i 0
  have hp1 := kvPar_lt L i (1 + 2 * tt)
  have hp2 := kvPar_lt L i (2 + 2 * tt)
  fin_cases k <;> site_code hc hf
  · obtain ⟨ok, acq, sc, he⟩ := wait_ev (L.sharedBase + 8 * kvSlot L i 0 + 32)
      (kvPar L i 0) (base := 873) (par := 3924) (reg_tbl h) (reg_tbl h) (by omega) (by omega)
      (by omega) hf
    exact ⟨ok, acq, sc, by rw [he, kvPar_mod]; congr 1; loc_close⟩
  · obtain ⟨ok, acq, sc, he⟩ := wait_ev (L.sharedBase + 8 * kvSlot L i (1 + 2 * tt) + 32)
      (kvPar L i (1 + 2 * tt)) (base := 891) (par := 3921) (reg_tbl h) (reg_tbl h) (by omega) (by
          omega)
      (by omega) hf
    exact ⟨ok, acq, sc, by rw [he, kvPar_mod]; congr 1; loc_close⟩
  · obtain ⟨ok, acq, sc, he⟩ := wait_ev (L.sharedBase + 8 * kvSlot L i (2 + 2 * tt) + 32)
      (kvPar L i (2 + 2 * tt)) (base := 894) (par := 895) (reg_tbl h) (reg_tbl h) (by omega) (by
          omega)
      (by omega) hf
    exact ⟨ok, acq, sc, by rw [he, kvPar_mod]; congr 1; loc_close⟩
  · obtain ⟨ok, acq, sc, he⟩ := wait_ev (L.sharedBase + 8 * kvSlot L i (1 + 2 * tt) + 32)
      (kvPar L i (1 + 2 * tt)) (base := 931) (par := 3921) (reg_tbl h) (reg_tbl h) (by omega) (by
          omega)
      (by omega) hf
    exact ⟨ok, acq, sc, by rw [he, kvPar_mod]; congr 1; loc_close⟩

private theorem ev_pWait (hpre : Pre P L mem0) {k : Fin 4} {i tt : Nat} {base : Value}
    {t : TState} {ins : Instr} {e : Event} {o : Option TState}
    (h : AtD L g ⟨.pWait k, i, tt, base⟩ t)
    (hc : kernel.code[(Site.pWait k).pc]? = some ins)
    (hf : Fires (Site.pWait k).pc (eventTmpl asms L g t ins.op) e o) :
    ∃ ok acq sc, e.kind = .wait (bar L g (.pReady (stOf k))) (pPar L i tt) ok acq sc := by
  have hb := sb_bounds hpre
  have hB := atD_base h
  have hp := pPar_lt L i tt
  fin_cases k <;> site_code hc hf
  · obtain ⟨ok, acq, sc, he⟩ := wait_ev (L.sharedBase + 144) (pPar L i tt) (base := 932)
      (par := 3918) (reg_tbl h) (reg_tbl h) (by omega) (by omega) (by omega) hf
    exact ⟨ok, acq, sc, by rw [he, pPar_mod]; rfl⟩
  · obtain ⟨ok, acq, sc, he⟩ := wait_ev (L.sharedBase + 152) (pPar L i tt) (base := 945)
      (par := 3918) (reg_tbl h) (reg_tbl h) (by omega) (by omega) (by omega) hf
    exact ⟨ok, acq, sc, by rw [he, pPar_mod]; rfl⟩
  · obtain ⟨ok, acq, sc, he⟩ := wait_ev (L.sharedBase + 144) (pPar L i tt) (base := 932)
      (par := 3918) (reg_tbl h) (reg_tbl h) (by omega) (by omega) (by omega) hf
    exact ⟨ok, acq, sc, by rw [he, pPar_mod]; rfl⟩
  · obtain ⟨ok, acq, sc, he⟩ := wait_ev (L.sharedBase + 152) (pPar L i tt) (base := 945)
      (par := 3918) (reg_tbl h) (reg_tbl h) (by omega) (by omega) (by omega) hf
    exact ⟨ok, acq, sc, by rw [he, pPar_mod]; rfl⟩

private theorem ev_p2Wait (hpre : Pre P L mem0) {k : Fin 4} {lead : Bool} {i tt : Nat} {base :
    Value}
    {t : TState} {ins : Instr} {e : Event} {o : Option TState}
    (h : AtD L g ⟨.p2Wait k lead, i, tt, base⟩ t)
    (hc : kernel.code[(Site.p2Wait k lead).pc]? = some ins)
    (hf : Fires (Site.p2Wait k lead).pc (eventTmpl asms L g t ins.op) e o) :
    ∃ ok acq sc, e.kind = .wait (bar L g (.pReady2 (stOf k))) (pPar L i tt) ok acq sc := by
  have hb := sb_bounds hpre
  have hB := atD_base h
  have hp := pPar_lt L i tt
  fin_cases k <;> cases lead <;> site_code hc hf
  · obtain ⟨ok, acq, sc, he⟩ := wait_ev (L.sharedBase + 160) (pPar L i tt) (base := 935)
      (par := 3918) (by rw [hB.bar160, Prologue.sb]) (reg_tbl h) (by omega) (by omega) (by omega) hf
    exact ⟨ok, acq, sc, by rw [he, pPar_mod]; rfl⟩
  · obtain ⟨ok, acq, sc, he⟩ := wait_ev (L.sharedBase + 160) (pPar L i tt) (base := 935)
      (par := 3918) (by rw [hB.bar160, Prologue.sb]) (reg_tbl h) (by omega) (by omega) (by omega) hf
    exact ⟨ok, acq, sc, by rw [he, pPar_mod]; rfl⟩
  · obtain ⟨ok, acq, sc, he⟩ := wait_ev (L.sharedBase + 168) (pPar L i tt) (base := 949)
      (par := 3918) (reg_tbl h) (reg_tbl h) (by omega) (by omega) (by omega) hf
    exact ⟨ok, acq, sc, by rw [he, pPar_mod]; rfl⟩
  · obtain ⟨ok, acq, sc, he⟩ := wait_ev (L.sharedBase + 168) (pPar L i tt) (base := 949)
      (par := 3918) (reg_tbl h) (reg_tbl h) (by omega) (by omega) (by omega) hf
    exact ⟨ok, acq, sc, by rw [he, pPar_mod]; rfl⟩
  · obtain ⟨ok, acq, sc, he⟩ := wait_ev (L.sharedBase + 160) (pPar L i tt) (base := 935)
      (par := 3918) (by rw [hB.bar160, Prologue.sb]) (reg_tbl h) (by omega) (by omega) (by omega) hf
    exact ⟨ok, acq, sc, by rw [he, pPar_mod]; rfl⟩
  · obtain ⟨ok, acq, sc, he⟩ := wait_ev (L.sharedBase + 160) (pPar L i tt) (base := 935)
      (par := 3918) (by rw [hB.bar160, Prologue.sb]) (reg_tbl h) (by omega) (by omega) (by omega) hf
    exact ⟨ok, acq, sc, by rw [he, pPar_mod]; rfl⟩
  · obtain ⟨ok, acq, sc, he⟩ := wait_ev (L.sharedBase + 168) (pPar L i tt) (base := 949)
      (par := 3918) (reg_tbl h) (reg_tbl h) (by omega) (by omega) (by omega) hf
    exact ⟨ok, acq, sc, by rw [he, pPar_mod]; rfl⟩
  · obtain ⟨ok, acq, sc, he⟩ := wait_ev (L.sharedBase + 168) (pPar L i tt) (base := 949)
      (par := 3918) (reg_tbl h) (reg_tbl h) (by omega) (by omega) (by omega) hf
    exact ⟨ok, acq, sc, by rw [he, pPar_mod]; rfl⟩

private theorem ev_waitDealloc (hpre : Pre P L mem0) {i tt : Nat} {base : Value}
    {t : TState} {ins : Instr} {e : Event} {o : Option TState}
    (h : AtD L g ⟨.waitDealloc, i, tt, base⟩ t)
    (hc : kernel.code[Site.waitDealloc.pc]? = some ins)
    (hf : Fires Site.waitDealloc.pc (eventTmpl asms L g t ins.op) e o) :
    ∃ ok acq sc, e.kind = .wait (bar L g .dealloc) 0 ok acq sc := by
  have hb := sb_bounds hpre
  have hr : t.regs 956 = some (b32 (L.sharedBase + 320)) := by
    rw [(atD_base h).bar320, Prologue.sb]
  site_code hc hf
  obtain ⟨ok, acq, sc, he, -⟩ := fires_wait_at (mbarLoc_b32 hr (by omega) (by omega))
    (q := truncBits 32 0) (by simp [readBits]; rfl) hf
  exact ⟨ok, acq, sc, by rw [he]; rfl⟩

private theorem ev_arrivePeer (hpre : Pre P L mem0) (hg : g < L.threads) {i tt : Nat}
    {base : Value} {t : TState} {ins : Instr} {e : Event} {o : Option TState}
    (h : AtD L g ⟨.arrivePeer, i, tt, base⟩ t)
    (hc : kernel.code[Site.arrivePeer.pc]? = some ins)
    (hf : Fires Site.arrivePeer.pc (eventTmpl asms L g t ins.op) e o) :
    ∃ rel sc, e.kind = .arrive (FBar.loc L (peer L g) .dealloc) 0 1 rel sc := by
  have hb := sb_bounds hpre
  site_code hc hf
  have hr : t.regs 958 = some (peerPtr L g) := reg_tbl h
  have hn : t.regs 959 = some (b32 1) := reg_tbl h
  have hcta : g / L.block < L.grid := by
    unfold Launch.threads at hg
    rw [hpre.block] at hg ⊢
    omega
  have hgr := hpre.grid
  have hpe : peer L g = g / L.block / 2 * 2 + (1 - g / L.block % 2) := by
    simp only [peer, clusterOf, ctaOf, rank, Launch.oneDim_clusterOfCta hpre.oneDimLaunch.1,
      hpre.cluster]
  have hm := mbarClusterLoc_ptr (g := g) (base := 958) (a := L.sharedBase + 320) hr hg
    (by omega) (by simp only [Launch.oneDim_clusterOfCta hpre.oneDimLaunch.1, hpre.cluster]; omega)
    (by omega) (by omega)
  obtain ⟨rel, sc, he, -⟩ := fires_arrive_at (cluster := true) (bytes := truncBits 32 0) (n := 1)
    (by simpa using hm) (by simp [readBits]; rfl) (by simp [readBits, readReg, hn, b32, truncBits,
      bind, Except.bind, pure, Except.pure]) hf
  exact ⟨rel, sc, by rw [he]; rfl⟩


private theorem ev_commit (hpre : Pre P L mem0) (hg : g < L.threads) {c : Fin 12} {i tt : Nat}
    {base : Value} {t : TState} {ins : Instr} {e : Event} {o : Option TState}
    (h : AtD L g ⟨.commit c, i, tt, base⟩ t) (hc : kernel.code[(Site.commit c).pc]? = some ins)
    (hf : Fires (Site.commit c).pc (eventTmpl asms L g t ins.op) e o) :
    e.kind = .tc (.commit (cSpec L g (bar L g (cBar L ⟨.commit c, i, tt, base⟩ c)))) := by
  have hb := sb_bounds hpre
  have hB := atD_base h
  have h0 := kvSlot_lt L i 0
  have h1 := kvSlot_lt L i (1 + 2 * tt)
  have h2 := kvSlot_lt L i (2 + 2 * tt)
  fin_cases c <;> site_code hc hf
  · rw [commit_ev hpre hg (L.sharedBase + 128) 0 (base := 340) (mk := 323) (by rw [hB.bar128,
      Prologue.sb])
      (reg_tbl h) (by omega) (by omega) hf]
    loc_close
  · rw [commit_ev hpre hg (L.sharedBase + 136) 0 (base := 380) (mk := 324) (reg_tbl h)
      (reg_tbl h) (by omega) (by omega) hf]
    loc_close
  · rw [commit_ev hpre hg (L.sharedBase + 8 * kvSlot L i 0) 80 (base := 385) (mk := 308) (reg_tbl h)
      (by rw [hB.mask]) (by omega) (by omega) hf]
    loc_close
  · rw [commit_ev hpre hg (L.sharedBase + 128) 0 (base := 340) (mk := 325) (by rw [hB.bar128,
      Prologue.sb])
      (reg_tbl h) (by omega) (by omega) hf]
    loc_close
  · rw [commit_ev hpre hg (L.sharedBase + 8 * kvSlot L i (1 + 2 * tt)) 80 (base := 386) (mk :=
      308) (reg_tbl h)
      (by rw [hB.mask]) (by omega) (by omega) hf]
    loc_close
  · rw [commit_ev hpre hg (L.sharedBase + 136) 0 (base := 380) (mk := 326) (reg_tbl h)
      (reg_tbl h) (by omega) (by omega) hf]
    loc_close
  · rw [commit_ev hpre hg (L.sharedBase + 8 * kvSlot L i (2 + 2 * tt)) 80 (base := 388) (mk :=
      308) (reg_tbl h)
      (by rw [hB.mask]) (by omega) (by omega) hf]
    loc_close
  · rw [commit_ev hpre hg (L.sharedBase + 16) 0 (base := 756) (mk := 308) (by rw [hB.bar16,
      Prologue.sb])
      (by rw [hB.mask]) (by omega) (by omega) hf]
    loc_close
  · rw [commit_ev hpre hg (L.sharedBase + 24) 0 (base := 383) (mk := 308) (reg_tbl h)
      (by rw [hB.mask]) (by omega) (by omega) hf]
    loc_close
  · rw [commit_ev hpre hg (L.sharedBase + 192) 0 (base := 3250) (mk := 327) (by rw [hB.bar192,
      Prologue.sb])
      (reg_tbl h) (by omega) (by omega) hf]
    loc_close
  · rw [commit_ev hpre hg (L.sharedBase + 200) 0 (base := 382) (mk := 328) (reg_tbl h)
      (reg_tbl h) (by omega) (by omega) hf]
    loc_close
  · rw [commit_ev hpre hg (L.sharedBase + 8 * kvSlot L i (1 + 2 * tt)) 80 (base := 389) (mk :=
      308) (reg_tbl h)
      (by rw [hB.mask]) (by omega) (by omega) hf]
    loc_close

/-- A descriptor with high word `0x40004040` and a low word below `2^31` with bit 15 clear
decodes. -/
private theorem sharedDecode_of {x : Nat} {sw : TcShared.Swizzle}
    (hs : TcShared.decodeSwizzle (x / 2 ^ 61 % 8) = some sw)
    (hc : x < 2 ^ 64 ∧ x / 2 ^ 15 % 2 = 0 ∧ x / 2 ^ 31 % 2 = 0 ∧ x / 2 ^ 46 % 8 = 1 ∧
      x / 2 ^ 54 % 128 = 0) :
    ∃ d, TcShared.decode x = some d := by
  unfold TcShared.decode
  rw [hs]
  simp only [hc, and_self, ↓reduceIte, Option.some.injEq, exists_eq']

private theorem sharedDecode_some {lo hi : Nat} {sw : TcShared.Swizzle} (hlo : lo < 2 ^ 31)
    (h15 : lo / 2 ^ 15 % 2 = 0) (hhi : hi < 2 ^ 32) (hv : hi / 2 ^ 14 % 8 = 1)
    (hr : hi / 2 ^ 22 % 128 = 0) (hs : TcShared.decodeSwizzle (hi / 2 ^ 29 % 8) = some sw) :
    ∃ d, TcShared.decode (lo + hi * 2 ^ 32) = some d :=
  sharedDecode_of
    (by rw [show (lo + hi * 2 ^ 32) / 2 ^ 61 % 8 = hi / 2 ^ 29 % 8 by omega]; exact hs)
    (by omega)

/-- A descriptor with high word `0x40004040` and a low word below `2^31` with bit 15 clear
decodes. -/
private theorem desc_decode {lo : Nat} (hlo : lo < 2 ^ 31) (h15 : lo / 2 ^ 15 % 2 = 0) :
    ∃ d, TcShared.decode (lo + descHi * 2 ^ 32) = some d :=
  sharedDecode_some (sw := .b128) hlo h15 (by decide) (by decide) (by decide) rfl

/-- The CTAs of an MMA over the pair: the cluster of the issuing thread. -/
private theorem operands_two (hpre : Pre P L mem0) (hg : g < L.threads) (dsc : TcMma.Descriptor)
    (da db : TcShared.Descriptor) (hd : dsc.group = .two) :
    ∃ spec, TcMma.makeOperands L (g / L.block) dsc da db = some spec := by
  have hcta := cta_lt hg
  have hcl := hpre.cluster
  have hgr := hpre.grid
  have hone := hpre.oneDimLaunch.1
  unfold ctaOf at hcta
  have hrank : L.rankOfCta (g / L.block) = (g / L.block) % 2 := by
    rw [Launch.oneDim_rankOfCta hone, hcl]
  have hsz : L.clusterSizeOf (g / L.block) = 2 := by
    rw [Launch.oneDim_clusterSizeOf hone, hcl]
  have hbase : L.clusterStart (L.clusterOfCta (g / L.block)) = (g / L.block) / 2 * 2 := by
    rw [Launch.oneDim_clusterStart hone, Launch.oneDim_clusterOfCta hone, hcl]
  have hr0 : L.rankOfCta (g / L.block) / 2 * 2 = 0 := by rw [hrank]; omega
  have hlo : L.peerCta (g / L.block) (L.rankOfCta (g / L.block) / 2 * 2) =
      some (L.clusterStart (L.clusterOfCta (g / L.block))) := by
    have hc : g / L.block < L.grid ∧ 0 < L.clusterSizeOf (g / L.block) ∧
        L.clusterStart (L.clusterOfCta (g / L.block)) < L.grid :=
      ⟨hcta, by rw [hsz]; omega, by rw [hbase]; omega⟩
    rw [hr0]
    simp only [Launch.peerCta, ite_eq_left hc, Nat.add_zero]
  have hhi : L.peerCta (g / L.block) (L.rankOfCta (g / L.block) / 2 * 2 + 1) =
      some (L.clusterStart (L.clusterOfCta (g / L.block)) + 1) := by
    have hc : g / L.block < L.grid ∧ 1 < L.clusterSizeOf (g / L.block) ∧
        L.clusterStart (L.clusterOfCta (g / L.block)) + 1 < L.grid :=
      ⟨hcta, by rw [hsz]; omega, by rw [hbase]; omega⟩
    rw [hr0]
    simp only [Launch.peerCta, ite_eq_left hc]
  refine ⟨⟨dsc, da, db, L.clusterStart (L.clusterOfCta (g / L.block)),
    L.clusterStart (L.clusterOfCta (g / L.block)) + 1, none, {}⟩, ?_⟩
  rw [TcMma.makeOperands, hd, Launch.ctaGroup_two, hlo, hhi]
  rfl

private theorem isMma_of_fires {pc : Nat} {e : Event} {o : Option TState} {dd : Nat}
    {sp : TcMma.OperandSpec} {acc : Bool} {mk : List Nat} {u : TState}
    (hf : Fires pc (.tc (.mma dd sp acc mk) u) e o) : isMma e = true := by
  obtain ⟨rfl, -⟩ := hf
  rfl

/-- **A QK MMA is an MMA**: its accumulator column, Q and K descriptors and the QK instruction
descriptor in its registers. -/
private theorem qk_isMma (hpre : Pre P L mem0) (hg : g < L.threads) {t : TState}
    {pc dst ra rb c la lb : Nat} {en : Opnd} {e : Event} {o : Option TState} {op : Op}
    (hop : op = .tcMma (.dense .two false .f16 dst (.smem (.reg ra)) (.reg rb) (.reg 5351)
      (List.replicate 8 (.imm 0)) en))
    (hd : t.regs dst = some (b32 c)) (hc : c < 2 ^ 32)
    (hA : t.regs ra = some (desc la)) (hla : la < 2 ^ 31) (hla' : la / 2 ^ 15 % 2 = 0)
    (hB : t.regs rb = some (desc lb)) (hlb : lb < 2 ^ 31) (hlb' : lb / 2 ^ 15 % 2 = 0)
    (hI : t.regs 5351 = some (b32 qkIdesc)) (he : ∃ acc, mmaEnable t en = .ok acc)
    (hf : Fires pc (eventTmpl asms L g t op) e o) : isMma e = true := by
  subst hop
  obtain ⟨da, hda⟩ := desc_decode hla hla'
  obtain ⟨db, hdb⟩ := desc_decode hlb hlb'
  obtain ⟨dsc, hdi, hgr⟩ : ∃ dsc, TcMma.decode .two false .f16 qkIdesc = some dsc ∧
      dsc.group = .two := ⟨_, rfl, rfl⟩
  obtain ⟨spec, hs⟩ := operands_two hpre hg dsc da db hgr
  obtain ⟨acc, he⟩ := he
  have ht := tc_mma_en (L := L) (mask := List.replicate 8 (.imm 0)) (ms := List.replicate 8 0) hg
      hd hc
    hA (by unfold descHi; omega) hB (by unfold descHi; omega) hI (by decide) rfl rfl he hda hdb
    hdi hs
  simp only [eventTmpl] at hf
  rw [ht] at hf
  exact isMma_of_fires hf

/-- **A PV MMA is an MMA**: its accumulator and P columns, V descriptor, the PV instruction
descriptor, an A offset that stays in the column field. -/
private theorem pv_isMma (hpre : Pre P L mem0) (hg : g < L.threads) {t : TState}
    {pc dst ta rb ri c a lb : Nat} {aoff : Int} {en : Opnd} {e : Event} {o : Option TState}
    {op : Op}
    (hop : op = .tcMma (.dense .two false .f16 dst (.tmem ta aoff) (.reg rb) (.reg ri)
      (List.replicate 8 (.imm 0)) en))
    (hd : t.regs dst = some (b32 c)) (hc : c < 2 ^ 32)
    (hA : t.regs ta = some (b32 a)) (ha : a < 2 ^ 32) (ho : ∃ a', tmemOffset a aoff = .ok a')
    (hB : t.regs rb = some (desc lb)) (hlb : lb < 2 ^ 31) (hlb' : lb / 2 ^ 15 % 2 = 0)
    (hI : t.regs ri = some (b32 pvIdesc)) (he : ∃ acc, mmaEnable t en = .ok acc)
    (hf : Fires pc (eventTmpl asms L g t op) e o) : isMma e = true := by
  subst hop
  obtain ⟨db, hdb⟩ := desc_decode hlb hlb'
  obtain ⟨dsc, hdi, hgr, htr⟩ : ∃ dsc, TcMma.decode .two false .f16 pvIdesc = some dsc ∧
      dsc.group = .two ∧ dsc.transposeA = false := ⟨_, rfl, rfl, rfl⟩
  obtain ⟨spec, hs⟩ := operands_two hpre hg dsc db db hgr
  obtain ⟨acc, he⟩ := he
  obtain ⟨a', ho⟩ := ho
  have ht := tc_mma_tmem (L := L) (mask := List.replicate 8 (.imm 0)) (ms := List.replicate 8 0)
      hg hd hc hA ha ho hB
    (by unfold descHi; omega) hI (by decide) rfl rfl he hdb hdi htr hs
  simp only [eventTmpl] at hf
  rw [ht] at hf
  exact isMma_of_fires hf

/-- The low-word bounds of the descriptors (`Pre`'s shared-memory range). -/
local macro "lo_ok" : tactic => `(tactic| first
  | omega
  | (simp only [qLo, kLo, vLo, ↓reduceIte, Bool.false_eq_true]; omega))


private theorem ev_mma0_0 (hpre : Pre P L mem0) (hg : g < L.threads) {i tt : Nat}
    {base : Value} {t : TState} {ins : Instr} {e : Event} {o : Option TState}
    (h : AtD L g ⟨.mma 0 0, i, tt, base⟩ t) (hc : kernel.code[(Site.mma 0 0).pc]? = some ins)
    (hf : Fires (Site.mma 0 0).pc (eventTmpl asms L g t ins.op) e o) : isMma e = true := by
  have hbase := hpre.sharedRange
  unfold sharedBytes at hbase
  have h0 := kvSlot_lt L i 0
  have h1 := kvSlot_lt L i (1 + 2 * tt)
  have h2 := kvSlot_lt L i (2 + 2 * tt)
  site_code hc hf
  exact qk_isMma hpre hg (dst := 5357) (ra := 5343) (rb := 5363) rfl
    (c := 0) (reg_tbl h) (by decide) (la := qLo L true + 0) (reg_tbl h)
    (by lo_ok) (by lo_ok) (lb := kLo L (kvSlot L i 0) + 0) (reg_tbl h)
    (by lo_ok) (by lo_ok) (reg_tbl h) ⟨_, rfl⟩ hf

private theorem ev_mma0_1 (hpre : Pre P L mem0) (hg : g < L.threads) {i tt : Nat}
    {base : Value} {t : TState} {ins : Instr} {e : Event} {o : Option TState}
    (h : AtD L g ⟨.mma 0 1, i, tt, base⟩ t) (hc : kernel.code[(Site.mma 0 1).pc]? = some ins)
    (hf : Fires (Site.mma 0 1).pc (eventTmpl asms L g t ins.op) e o) : isMma e = true := by
  have hbase := hpre.sharedRange
  unfold sharedBytes at hbase
  have h0 := kvSlot_lt L i 0
  have h1 := kvSlot_lt L i (1 + 2 * tt)
  have h2 := kvSlot_lt L i (2 + 2 * tt)
  site_code hc hf
  exact qk_isMma hpre hg (dst := 5357) (ra := 5344) (rb := 5364) rfl
    (c := 0) (reg_tbl h) (by decide) (la := qLo L true + 2) (reg_tbl h)
    (by lo_ok) (by lo_ok) (lb := kLo L (kvSlot L i 0) + 2) (reg_tbl h)
    (by lo_ok) (by lo_ok) (reg_tbl h) ⟨_, rfl⟩ hf

private theorem ev_mma0_2 (hpre : Pre P L mem0) (hg : g < L.threads) {i tt : Nat}
    {base : Value} {t : TState} {ins : Instr} {e : Event} {o : Option TState}
    (h : AtD L g ⟨.mma 0 2, i, tt, base⟩ t) (hc : kernel.code[(Site.mma 0 2).pc]? = some ins)
    (hf : Fires (Site.mma 0 2).pc (eventTmpl asms L g t ins.op) e o) : isMma e = true := by
  have hbase := hpre.sharedRange
  unfold sharedBytes at hbase
  have h0 := kvSlot_lt L i 0
  have h1 := kvSlot_lt L i (1 + 2 * tt)
  have h2 := kvSlot_lt L i (2 + 2 * tt)
  site_code hc hf
  exact qk_isMma hpre hg (dst := 5357) (ra := 5345) (rb := 5365) rfl
    (c := 0) (reg_tbl h) (by decide) (la := qLo L true + 4) (reg_tbl h)
    (by lo_ok) (by lo_ok) (lb := kLo L (kvSlot L i 0) + 4) (reg_tbl h)
    (by lo_ok) (by lo_ok) (reg_tbl h) ⟨_, rfl⟩ hf

private theorem ev_mma0_3 (hpre : Pre P L mem0) (hg : g < L.threads) {i tt : Nat}
    {base : Value} {t : TState} {ins : Instr} {e : Event} {o : Option TState}
    (h : AtD L g ⟨.mma 0 3, i, tt, base⟩ t) (hc : kernel.code[(Site.mma 0 3).pc]? = some ins)
    (hf : Fires (Site.mma 0 3).pc (eventTmpl asms L g t ins.op) e o) : isMma e = true := by
  have hbase := hpre.sharedRange
  unfold sharedBytes at hbase
  have h0 := kvSlot_lt L i 0
  have h1 := kvSlot_lt L i (1 + 2 * tt)
  have h2 := kvSlot_lt L i (2 + 2 * tt)
  site_code hc hf
  exact qk_isMma hpre hg (dst := 5357) (ra := 5346) (rb := 5366) rfl
    (c := 0) (reg_tbl h) (by decide) (la := qLo L true + 6) (reg_tbl h)
    (by lo_ok) (by lo_ok) (lb := kLo L (kvSlot L i 0) + 6) (reg_tbl h)
    (by lo_ok) (by lo_ok) (reg_tbl h) ⟨_, rfl⟩ hf

private theorem ev_mma0_4 (hpre : Pre P L mem0) (hg : g < L.threads) {i tt : Nat}
    {base : Value} {t : TState} {ins : Instr} {e : Event} {o : Option TState}
    (h : AtD L g ⟨.mma 0 4, i, tt, base⟩ t) (hc : kernel.code[(Site.mma 0 4).pc]? = some ins)
    (hf : Fires (Site.mma 0 4).pc (eventTmpl asms L g t ins.op) e o) : isMma e = true := by
  have hbase := hpre.sharedRange
  unfold sharedBytes at hbase
  have h0 := kvSlot_lt L i 0
  have h1 := kvSlot_lt L i (1 + 2 * tt)
  have h2 := kvSlot_lt L i (2 + 2 * tt)
  site_code hc hf
  exact qk_isMma hpre hg (dst := 5357) (ra := 5347) (rb := 5367) rfl
    (c := 0) (reg_tbl h) (by decide) (la := qLo L true + 1024) (reg_tbl h)
    (by lo_ok) (by lo_ok) (lb := kLo L (kvSlot L i 0) + 512) (reg_tbl h)
    (by lo_ok) (by lo_ok) (reg_tbl h) ⟨_, rfl⟩ hf

private theorem ev_mma0_5 (hpre : Pre P L mem0) (hg : g < L.threads) {i tt : Nat}
    {base : Value} {t : TState} {ins : Instr} {e : Event} {o : Option TState}
    (h : AtD L g ⟨.mma 0 5, i, tt, base⟩ t) (hc : kernel.code[(Site.mma 0 5).pc]? = some ins)
    (hf : Fires (Site.mma 0 5).pc (eventTmpl asms L g t ins.op) e o) : isMma e = true := by
  have hbase := hpre.sharedRange
  unfold sharedBytes at hbase
  have h0 := kvSlot_lt L i 0
  have h1 := kvSlot_lt L i (1 + 2 * tt)
  have h2 := kvSlot_lt L i (2 + 2 * tt)
  site_code hc hf
  exact qk_isMma hpre hg (dst := 5357) (ra := 5348) (rb := 5368) rfl
    (c := 0) (reg_tbl h) (by decide) (la := qLo L true + 1026) (reg_tbl h)
    (by lo_ok) (by lo_ok) (lb := kLo L (kvSlot L i 0) + 514) (reg_tbl h)
    (by lo_ok) (by lo_ok) (reg_tbl h) ⟨_, rfl⟩ hf

private theorem ev_mma0_6 (hpre : Pre P L mem0) (hg : g < L.threads) {i tt : Nat}
    {base : Value} {t : TState} {ins : Instr} {e : Event} {o : Option TState}
    (h : AtD L g ⟨.mma 0 6, i, tt, base⟩ t) (hc : kernel.code[(Site.mma 0 6).pc]? = some ins)
    (hf : Fires (Site.mma 0 6).pc (eventTmpl asms L g t ins.op) e o) : isMma e = true := by
  have hbase := hpre.sharedRange
  unfold sharedBytes at hbase
  have h0 := kvSlot_lt L i 0
  have h1 := kvSlot_lt L i (1 + 2 * tt)
  have h2 := kvSlot_lt L i (2 + 2 * tt)
  site_code hc hf
  exact qk_isMma hpre hg (dst := 5357) (ra := 5349) (rb := 5369) rfl
    (c := 0) (reg_tbl h) (by decide) (la := qLo L true + 1028) (reg_tbl h)
    (by lo_ok) (by lo_ok) (lb := kLo L (kvSlot L i 0) + 516) (reg_tbl h)
    (by lo_ok) (by lo_ok) (reg_tbl h) ⟨_, rfl⟩ hf

private theorem ev_mma0_7 (hpre : Pre P L mem0) (hg : g < L.threads) {i tt : Nat}
    {base : Value} {t : TState} {ins : Instr} {e : Event} {o : Option TState}
    (h : AtD L g ⟨.mma 0 7, i, tt, base⟩ t) (hc : kernel.code[(Site.mma 0 7).pc]? = some ins)
    (hf : Fires (Site.mma 0 7).pc (eventTmpl asms L g t ins.op) e o) : isMma e = true := by
  have hbase := hpre.sharedRange
  unfold sharedBytes at hbase
  have h0 := kvSlot_lt L i 0
  have h1 := kvSlot_lt L i (1 + 2 * tt)
  have h2 := kvSlot_lt L i (2 + 2 * tt)
  site_code hc hf
  exact qk_isMma hpre hg (dst := 5357) (ra := 5350) (rb := 5370) rfl
    (c := 0) (reg_tbl h) (by decide) (la := qLo L true + 1030) (reg_tbl h)
    (by lo_ok) (by lo_ok) (lb := kLo L (kvSlot L i 0) + 518) (reg_tbl h)
    (by lo_ok) (by lo_ok) (reg_tbl h) ⟨_, rfl⟩ hf

private theorem ev_mma0 (hpre : Pre P L mem0) (hg : g < L.threads) {j : Fin 8} {i tt : Nat}
    {base : Value} {t : TState} {ins : Instr} {e : Event} {o : Option TState}
    (h : AtD L g ⟨.mma 0 j, i, tt, base⟩ t) (hc : kernel.code[(Site.mma 0 j).pc]? = some ins)
    (hf : Fires (Site.mma 0 j).pc (eventTmpl asms L g t ins.op) e o) : isMma e = true := by
  fin_cases j
  · exact ev_mma0_0 hpre hg h hc hf
  · exact ev_mma0_1 hpre hg h hc hf
  · exact ev_mma0_2 hpre hg h hc hf
  · exact ev_mma0_3 hpre hg h hc hf
  · exact ev_mma0_4 hpre hg h hc hf
  · exact ev_mma0_5 hpre hg h hc hf
  · exact ev_mma0_6 hpre hg h hc hf
  · exact ev_mma0_7 hpre hg h hc hf

private theorem ev_mma1_0 (hpre : Pre P L mem0) (hg : g < L.threads) {i tt : Nat}
    {base : Value} {t : TState} {ins : Instr} {e : Event} {o : Option TState}
    (h : AtD L g ⟨.mma 1 0, i, tt, base⟩ t) (hc : kernel.code[(Site.mma 1 0).pc]? = some ins)
    (hf : Fires (Site.mma 1 0).pc (eventTmpl asms L g t ins.op) e o) : isMma e = true := by
  have hbase := hpre.sharedRange
  unfold sharedBytes at hbase
  have h0 := kvSlot_lt L i 0
  have h1 := kvSlot_lt L i (1 + 2 * tt)
  have h2 := kvSlot_lt L i (2 + 2 * tt)
  site_code hc hf
  exact qk_isMma hpre hg (dst := 5374) (ra := 5343) (rb := 5380) rfl
    (c := 128) (reg_tbl h) (by decide) (la := qLo L false + 0) (reg_tbl h)
    (by lo_ok) (by lo_ok) (lb := kLo L (kvSlot L i 0) + 0) (reg_tbl h)
    (by lo_ok) (by lo_ok) (reg_tbl h) ⟨_, rfl⟩ hf

private theorem ev_mma1_1 (hpre : Pre P L mem0) (hg : g < L.threads) {i tt : Nat}
    {base : Value} {t : TState} {ins : Instr} {e : Event} {o : Option TState}
    (h : AtD L g ⟨.mma 1 1, i, tt, base⟩ t) (hc : kernel.code[(Site.mma 1 1).pc]? = some ins)
    (hf : Fires (Site.mma 1 1).pc (eventTmpl asms L g t ins.op) e o) : isMma e = true := by
  have hbase := hpre.sharedRange
  unfold sharedBytes at hbase
  have h0 := kvSlot_lt L i 0
  have h1 := kvSlot_lt L i (1 + 2 * tt)
  have h2 := kvSlot_lt L i (2 + 2 * tt)
  site_code hc hf
  exact qk_isMma hpre hg (dst := 5374) (ra := 5344) (rb := 5381) rfl
    (c := 128) (reg_tbl h) (by decide) (la := qLo L false + 2) (reg_tbl h)
    (by lo_ok) (by lo_ok) (lb := kLo L (kvSlot L i 0) + 2) (reg_tbl h)
    (by lo_ok) (by lo_ok) (reg_tbl h) ⟨_, rfl⟩ hf

private theorem ev_mma1_2 (hpre : Pre P L mem0) (hg : g < L.threads) {i tt : Nat}
    {base : Value} {t : TState} {ins : Instr} {e : Event} {o : Option TState}
    (h : AtD L g ⟨.mma 1 2, i, tt, base⟩ t) (hc : kernel.code[(Site.mma 1 2).pc]? = some ins)
    (hf : Fires (Site.mma 1 2).pc (eventTmpl asms L g t ins.op) e o) : isMma e = true := by
  have hbase := hpre.sharedRange
  unfold sharedBytes at hbase
  have h0 := kvSlot_lt L i 0
  have h1 := kvSlot_lt L i (1 + 2 * tt)
  have h2 := kvSlot_lt L i (2 + 2 * tt)
  site_code hc hf
  exact qk_isMma hpre hg (dst := 5374) (ra := 5345) (rb := 5382) rfl
    (c := 128) (reg_tbl h) (by decide) (la := qLo L false + 4) (reg_tbl h)
    (by lo_ok) (by lo_ok) (lb := kLo L (kvSlot L i 0) + 4) (reg_tbl h)
    (by lo_ok) (by lo_ok) (reg_tbl h) ⟨_, rfl⟩ hf

private theorem ev_mma1_3 (hpre : Pre P L mem0) (hg : g < L.threads) {i tt : Nat}
    {base : Value} {t : TState} {ins : Instr} {e : Event} {o : Option TState}
    (h : AtD L g ⟨.mma 1 3, i, tt, base⟩ t) (hc : kernel.code[(Site.mma 1 3).pc]? = some ins)
    (hf : Fires (Site.mma 1 3).pc (eventTmpl asms L g t ins.op) e o) : isMma e = true := by
  have hbase := hpre.sharedRange
  unfold sharedBytes at hbase
  have h0 := kvSlot_lt L i 0
  have h1 := kvSlot_lt L i (1 + 2 * tt)
  have h2 := kvSlot_lt L i (2 + 2 * tt)
  site_code hc hf
  exact qk_isMma hpre hg (dst := 5374) (ra := 5346) (rb := 5383) rfl
    (c := 128) (reg_tbl h) (by decide) (la := qLo L false + 6) (reg_tbl h)
    (by lo_ok) (by lo_ok) (lb := kLo L (kvSlot L i 0) + 6) (reg_tbl h)
    (by lo_ok) (by lo_ok) (reg_tbl h) ⟨_, rfl⟩ hf

private theorem ev_mma1_4 (hpre : Pre P L mem0) (hg : g < L.threads) {i tt : Nat}
    {base : Value} {t : TState} {ins : Instr} {e : Event} {o : Option TState}
    (h : AtD L g ⟨.mma 1 4, i, tt, base⟩ t) (hc : kernel.code[(Site.mma 1 4).pc]? = some ins)
    (hf : Fires (Site.mma 1 4).pc (eventTmpl asms L g t ins.op) e o) : isMma e = true := by
  have hbase := hpre.sharedRange
  unfold sharedBytes at hbase
  have h0 := kvSlot_lt L i 0
  have h1 := kvSlot_lt L i (1 + 2 * tt)
  have h2 := kvSlot_lt L i (2 + 2 * tt)
  site_code hc hf
  exact qk_isMma hpre hg (dst := 5374) (ra := 5347) (rb := 5384) rfl
    (c := 128) (reg_tbl h) (by decide) (la := qLo L false + 1024) (reg_tbl h)
    (by lo_ok) (by lo_ok) (lb := kLo L (kvSlot L i 0) + 512) (reg_tbl h)
    (by lo_ok) (by lo_ok) (reg_tbl h) ⟨_, rfl⟩ hf

private theorem ev_mma1_5 (hpre : Pre P L mem0) (hg : g < L.threads) {i tt : Nat}
    {base : Value} {t : TState} {ins : Instr} {e : Event} {o : Option TState}
    (h : AtD L g ⟨.mma 1 5, i, tt, base⟩ t) (hc : kernel.code[(Site.mma 1 5).pc]? = some ins)
    (hf : Fires (Site.mma 1 5).pc (eventTmpl asms L g t ins.op) e o) : isMma e = true := by
  have hbase := hpre.sharedRange
  unfold sharedBytes at hbase
  have h0 := kvSlot_lt L i 0
  have h1 := kvSlot_lt L i (1 + 2 * tt)
  have h2 := kvSlot_lt L i (2 + 2 * tt)
  site_code hc hf
  exact qk_isMma hpre hg (dst := 5374) (ra := 5348) (rb := 5385) rfl
    (c := 128) (reg_tbl h) (by decide) (la := qLo L false + 1026) (reg_tbl h)
    (by lo_ok) (by lo_ok) (lb := kLo L (kvSlot L i 0) + 514) (reg_tbl h)
    (by lo_ok) (by lo_ok) (reg_tbl h) ⟨_, rfl⟩ hf

private theorem ev_mma1_6 (hpre : Pre P L mem0) (hg : g < L.threads) {i tt : Nat}
    {base : Value} {t : TState} {ins : Instr} {e : Event} {o : Option TState}
    (h : AtD L g ⟨.mma 1 6, i, tt, base⟩ t) (hc : kernel.code[(Site.mma 1 6).pc]? = some ins)
    (hf : Fires (Site.mma 1 6).pc (eventTmpl asms L g t ins.op) e o) : isMma e = true := by
  have hbase := hpre.sharedRange
  unfold sharedBytes at hbase
  have h0 := kvSlot_lt L i 0
  have h1 := kvSlot_lt L i (1 + 2 * tt)
  have h2 := kvSlot_lt L i (2 + 2 * tt)
  site_code hc hf
  exact qk_isMma hpre hg (dst := 5374) (ra := 5349) (rb := 5386) rfl
    (c := 128) (reg_tbl h) (by decide) (la := qLo L false + 1028) (reg_tbl h)
    (by lo_ok) (by lo_ok) (lb := kLo L (kvSlot L i 0) + 516) (reg_tbl h)
    (by lo_ok) (by lo_ok) (reg_tbl h) ⟨_, rfl⟩ hf

private theorem ev_mma1_7 (hpre : Pre P L mem0) (hg : g < L.threads) {i tt : Nat}
    {base : Value} {t : TState} {ins : Instr} {e : Event} {o : Option TState}
    (h : AtD L g ⟨.mma 1 7, i, tt, base⟩ t) (hc : kernel.code[(Site.mma 1 7).pc]? = some ins)
    (hf : Fires (Site.mma 1 7).pc (eventTmpl asms L g t ins.op) e o) : isMma e = true := by
  have hbase := hpre.sharedRange
  unfold sharedBytes at hbase
  have h0 := kvSlot_lt L i 0
  have h1 := kvSlot_lt L i (1 + 2 * tt)
  have h2 := kvSlot_lt L i (2 + 2 * tt)
  site_code hc hf
  exact qk_isMma hpre hg (dst := 5374) (ra := 5350) (rb := 5387) rfl
    (c := 128) (reg_tbl h) (by decide) (la := qLo L false + 1030) (reg_tbl h)
    (by lo_ok) (by lo_ok) (lb := kLo L (kvSlot L i 0) + 518) (reg_tbl h)
    (by lo_ok) (by lo_ok) (reg_tbl h) ⟨_, rfl⟩ hf

private theorem ev_mma1 (hpre : Pre P L mem0) (hg : g < L.threads) {j : Fin 8} {i tt : Nat}
    {base : Value} {t : TState} {ins : Instr} {e : Event} {o : Option TState}
    (h : AtD L g ⟨.mma 1 j, i, tt, base⟩ t) (hc : kernel.code[(Site.mma 1 j).pc]? = some ins)
    (hf : Fires (Site.mma 1 j).pc (eventTmpl asms L g t ins.op) e o) : isMma e = true := by
  fin_cases j
  · exact ev_mma1_0 hpre hg h hc hf
  · exact ev_mma1_1 hpre hg h hc hf
  · exact ev_mma1_2 hpre hg h hc hf
  · exact ev_mma1_3 hpre hg h hc hf
  · exact ev_mma1_4 hpre hg h hc hf
  · exact ev_mma1_5 hpre hg h hc hf
  · exact ev_mma1_6 hpre hg h hc hf
  · exact ev_mma1_7 hpre hg h hc hf

private theorem ev_mma2_0 (hpre : Pre P L mem0) (hg : g < L.threads) {i tt : Nat}
    {base : Value} {t : TState} {ins : Instr} {e : Event} {o : Option TState}
    (h : AtD L g ⟨.mma 2 0, i, tt, base⟩ t) (hc : kernel.code[(Site.mma 2 0).pc]? = some ins)
    (hf : Fires (Site.mma 2 0).pc (eventTmpl asms L g t ins.op) e o) : isMma e = true := by
  have hbase := hpre.sharedRange
  unfold sharedBytes at hbase
  have h0 := kvSlot_lt L i 0
  have h1 := kvSlot_lt L i (1 + 2 * tt)
  have h2 := kvSlot_lt L i (2 + 2 * tt)
  site_code hc hf
  exact pv_isMma hpre hg (dst := 5393) (ta := 5394) (rb := 5398) (ri := 5392) rfl
    (c := 256) (reg_tbl h) (by decide) (a := 64) (reg_tbl h) (by decide)
    ⟨_, tmemOffset_of (a := 64) (off := 0) (by decide)⟩
    (lb := vLo L (kvSlot L i (1 + 2 * tt)) + 0) (reg_tbl h) (by lo_ok) (by lo_ok)
    (reg_tbl h) ⟨_, mmaEnable_reg (p := 5391)
      (accumulate := decide (tt ≠ 0)) (reg_tbl h)⟩ hf

private theorem ev_mma2_1 (hpre : Pre P L mem0) (hg : g < L.threads) {i tt : Nat}
    {base : Value} {t : TState} {ins : Instr} {e : Event} {o : Option TState}
    (h : AtD L g ⟨.mma 2 1, i, tt, base⟩ t) (hc : kernel.code[(Site.mma 2 1).pc]? = some ins)
    (hf : Fires (Site.mma 2 1).pc (eventTmpl asms L g t ins.op) e o) : isMma e = true := by
  have hbase := hpre.sharedRange
  unfold sharedBytes at hbase
  have h0 := kvSlot_lt L i 0
  have h1 := kvSlot_lt L i (1 + 2 * tt)
  have h2 := kvSlot_lt L i (2 + 2 * tt)
  site_code hc hf
  exact pv_isMma hpre hg (dst := 5393) (ta := 5394) (rb := 5398) (ri := 5392) rfl
    (c := 256) (reg_tbl h) (by decide) (a := 64) (reg_tbl h) (by decide)
    ⟨_, tmemOffset_of (a := 64) (off := 8) (by decide)⟩
    (lb := vLo L (kvSlot L i (1 + 2 * tt)) + 128) (reg_tbl h) (by lo_ok) (by lo_ok)
    (reg_tbl h) ⟨_, rfl⟩ hf

private theorem ev_mma2_2 (hpre : Pre P L mem0) (hg : g < L.threads) {i tt : Nat}
    {base : Value} {t : TState} {ins : Instr} {e : Event} {o : Option TState}
    (h : AtD L g ⟨.mma 2 2, i, tt, base⟩ t) (hc : kernel.code[(Site.mma 2 2).pc]? = some ins)
    (hf : Fires (Site.mma 2 2).pc (eventTmpl asms L g t ins.op) e o) : isMma e = true := by
  have hbase := hpre.sharedRange
  unfold sharedBytes at hbase
  have h0 := kvSlot_lt L i 0
  have h1 := kvSlot_lt L i (1 + 2 * tt)
  have h2 := kvSlot_lt L i (2 + 2 * tt)
  site_code hc hf
  exact pv_isMma hpre hg (dst := 5393) (ta := 5394) (rb := 5398) (ri := 5392) rfl
    (c := 256) (reg_tbl h) (by decide) (a := 64) (reg_tbl h) (by decide)
    ⟨_, tmemOffset_of (a := 64) (off := 16) (by decide)⟩
    (lb := vLo L (kvSlot L i (1 + 2 * tt)) + 256) (reg_tbl h) (by lo_ok) (by lo_ok)
    (reg_tbl h) ⟨_, rfl⟩ hf

private theorem ev_mma2_3 (hpre : Pre P L mem0) (hg : g < L.threads) {i tt : Nat}
    {base : Value} {t : TState} {ins : Instr} {e : Event} {o : Option TState}
    (h : AtD L g ⟨.mma 2 3, i, tt, base⟩ t) (hc : kernel.code[(Site.mma 2 3).pc]? = some ins)
    (hf : Fires (Site.mma 2 3).pc (eventTmpl asms L g t ins.op) e o) : isMma e = true := by
  have hbase := hpre.sharedRange
  unfold sharedBytes at hbase
  have h0 := kvSlot_lt L i 0
  have h1 := kvSlot_lt L i (1 + 2 * tt)
  have h2 := kvSlot_lt L i (2 + 2 * tt)
  site_code hc hf
  exact pv_isMma hpre hg (dst := 5393) (ta := 5394) (rb := 5398) (ri := 5392) rfl
    (c := 256) (reg_tbl h) (by decide) (a := 64) (reg_tbl h) (by decide)
    ⟨_, tmemOffset_of (a := 64) (off := 24) (by decide)⟩
    (lb := vLo L (kvSlot L i (1 + 2 * tt)) + 384) (reg_tbl h) (by lo_ok) (by lo_ok)
    (reg_tbl h) ⟨_, rfl⟩ hf

private theorem ev_mma2_4 (hpre : Pre P L mem0) (hg : g < L.threads) {i tt : Nat}
    {base : Value} {t : TState} {ins : Instr} {e : Event} {o : Option TState}
    (h : AtD L g ⟨.mma 2 4, i, tt, base⟩ t) (hc : kernel.code[(Site.mma 2 4).pc]? = some ins)
    (hf : Fires (Site.mma 2 4).pc (eventTmpl asms L g t ins.op) e o) : isMma e = true := by
  have hbase := hpre.sharedRange
  unfold sharedBytes at hbase
  have h0 := kvSlot_lt L i 0
  have h1 := kvSlot_lt L i (1 + 2 * tt)
  have h2 := kvSlot_lt L i (2 + 2 * tt)
  site_code hc hf
  exact pv_isMma hpre hg (dst := 5393) (ta := 5394) (rb := 5398) (ri := 5392) rfl
    (c := 256) (reg_tbl h) (by decide) (a := 64) (reg_tbl h) (by decide)
    ⟨_, tmemOffset_of (a := 64) (off := 32) (by decide)⟩
    (lb := vLo L (kvSlot L i (1 + 2 * tt)) + 512) (reg_tbl h) (by lo_ok) (by lo_ok)
    (reg_tbl h) ⟨_, rfl⟩ hf

private theorem ev_mma2_5 (hpre : Pre P L mem0) (hg : g < L.threads) {i tt : Nat}
    {base : Value} {t : TState} {ins : Instr} {e : Event} {o : Option TState}
    (h : AtD L g ⟨.mma 2 5, i, tt, base⟩ t) (hc : kernel.code[(Site.mma 2 5).pc]? = some ins)
    (hf : Fires (Site.mma 2 5).pc (eventTmpl asms L g t ins.op) e o) : isMma e = true := by
  have hbase := hpre.sharedRange
  unfold sharedBytes at hbase
  have h0 := kvSlot_lt L i 0
  have h1 := kvSlot_lt L i (1 + 2 * tt)
  have h2 := kvSlot_lt L i (2 + 2 * tt)
  site_code hc hf
  exact pv_isMma hpre hg (dst := 5393) (ta := 5394) (rb := 5398) (ri := 5392) rfl
    (c := 256) (reg_tbl h) (by decide) (a := 64) (reg_tbl h) (by decide)
    ⟨_, tmemOffset_of (a := 64) (off := 40) (by decide)⟩
    (lb := vLo L (kvSlot L i (1 + 2 * tt)) + 640) (reg_tbl h) (by lo_ok) (by lo_ok)
    (reg_tbl h) ⟨_, rfl⟩ hf

private theorem ev_mma2_6 (hpre : Pre P L mem0) (hg : g < L.threads) {i tt : Nat}
    {base : Value} {t : TState} {ins : Instr} {e : Event} {o : Option TState}
    (h : AtD L g ⟨.mma 2 6, i, tt, base⟩ t) (hc : kernel.code[(Site.mma 2 6).pc]? = some ins)
    (hf : Fires (Site.mma 2 6).pc (eventTmpl asms L g t ins.op) e o) : isMma e = true := by
  have hbase := hpre.sharedRange
  unfold sharedBytes at hbase
  have h0 := kvSlot_lt L i 0
  have h1 := kvSlot_lt L i (1 + 2 * tt)
  have h2 := kvSlot_lt L i (2 + 2 * tt)
  site_code hc hf
  exact pv_isMma hpre hg (dst := 5393) (ta := 5394) (rb := 5398) (ri := 5392) rfl
    (c := 256) (reg_tbl h) (by decide) (a := 64) (reg_tbl h) (by decide)
    ⟨_, tmemOffset_of (a := 64) (off := 48) (by decide)⟩
    (lb := vLo L (kvSlot L i (1 + 2 * tt)) + 768) (reg_tbl h) (by lo_ok) (by lo_ok)
    (reg_tbl h) ⟨_, rfl⟩ hf

private theorem ev_mma2_7 (hpre : Pre P L mem0) (hg : g < L.threads) {i tt : Nat}
    {base : Value} {t : TState} {ins : Instr} {e : Event} {o : Option TState}
    (h : AtD L g ⟨.mma 2 7, i, tt, base⟩ t) (hc : kernel.code[(Site.mma 2 7).pc]? = some ins)
    (hf : Fires (Site.mma 2 7).pc (eventTmpl asms L g t ins.op) e o) : isMma e = true := by
  have hbase := hpre.sharedRange
  unfold sharedBytes at hbase
  have h0 := kvSlot_lt L i 0
  have h1 := kvSlot_lt L i (1 + 2 * tt)
  have h2 := kvSlot_lt L i (2 + 2 * tt)
  site_code hc hf
  exact pv_isMma hpre hg (dst := 5393) (ta := 5394) (rb := 5398) (ri := 5392) rfl
    (c := 256) (reg_tbl h) (by decide) (a := 64) (reg_tbl h) (by decide)
    ⟨_, tmemOffset_of (a := 64) (off := 56) (by decide)⟩
    (lb := vLo L (kvSlot L i (1 + 2 * tt)) + 896) (reg_tbl h) (by lo_ok) (by lo_ok)
    (reg_tbl h) ⟨_, rfl⟩ hf

private theorem ev_mma2 (hpre : Pre P L mem0) (hg : g < L.threads) {j : Fin 8} {i tt : Nat}
    {base : Value} {t : TState} {ins : Instr} {e : Event} {o : Option TState}
    (h : AtD L g ⟨.mma 2 j, i, tt, base⟩ t) (hc : kernel.code[(Site.mma 2 j).pc]? = some ins)
    (hf : Fires (Site.mma 2 j).pc (eventTmpl asms L g t ins.op) e o) : isMma e = true := by
  fin_cases j
  · exact ev_mma2_0 hpre hg h hc hf
  · exact ev_mma2_1 hpre hg h hc hf
  · exact ev_mma2_2 hpre hg h hc hf
  · exact ev_mma2_3 hpre hg h hc hf
  · exact ev_mma2_4 hpre hg h hc hf
  · exact ev_mma2_5 hpre hg h hc hf
  · exact ev_mma2_6 hpre hg h hc hf
  · exact ev_mma2_7 hpre hg h hc hf

private theorem ev_mma3_0 (hpre : Pre P L mem0) (hg : g < L.threads) {i tt : Nat}
    {base : Value} {t : TState} {ins : Instr} {e : Event} {o : Option TState}
    (h : AtD L g ⟨.mma 3 0, i, tt, base⟩ t) (hc : kernel.code[(Site.mma 3 0).pc]? = some ins)
    (hf : Fires (Site.mma 3 0).pc (eventTmpl asms L g t ins.op) e o) : isMma e = true := by
  have hbase := hpre.sharedRange
  unfold sharedBytes at hbase
  have h0 := kvSlot_lt L i 0
  have h1 := kvSlot_lt L i (1 + 2 * tt)
  have h2 := kvSlot_lt L i (2 + 2 * tt)
  site_code hc hf
  exact qk_isMma hpre hg (dst := 5403) (ra := 5343) (rb := 5409) rfl
    (c := 0) (reg_tbl h) (by decide) (la := qLo L true + 0) (reg_tbl h)
    (by lo_ok) (by lo_ok) (lb := kLo L (kvSlot L i (2 + 2 * tt)) + 0) (reg_tbl h)
    (by lo_ok) (by lo_ok) (reg_tbl h) ⟨_, rfl⟩ hf

private theorem ev_mma3_1 (hpre : Pre P L mem0) (hg : g < L.threads) {i tt : Nat}
    {base : Value} {t : TState} {ins : Instr} {e : Event} {o : Option TState}
    (h : AtD L g ⟨.mma 3 1, i, tt, base⟩ t) (hc : kernel.code[(Site.mma 3 1).pc]? = some ins)
    (hf : Fires (Site.mma 3 1).pc (eventTmpl asms L g t ins.op) e o) : isMma e = true := by
  have hbase := hpre.sharedRange
  unfold sharedBytes at hbase
  have h0 := kvSlot_lt L i 0
  have h1 := kvSlot_lt L i (1 + 2 * tt)
  have h2 := kvSlot_lt L i (2 + 2 * tt)
  site_code hc hf
  exact qk_isMma hpre hg (dst := 5403) (ra := 5344) (rb := 5410) rfl
    (c := 0) (reg_tbl h) (by decide) (la := qLo L true + 2) (reg_tbl h)
    (by lo_ok) (by lo_ok) (lb := kLo L (kvSlot L i (2 + 2 * tt)) + 2) (reg_tbl h)
    (by lo_ok) (by lo_ok) (reg_tbl h) ⟨_, rfl⟩ hf

private theorem ev_mma3_2 (hpre : Pre P L mem0) (hg : g < L.threads) {i tt : Nat}
    {base : Value} {t : TState} {ins : Instr} {e : Event} {o : Option TState}
    (h : AtD L g ⟨.mma 3 2, i, tt, base⟩ t) (hc : kernel.code[(Site.mma 3 2).pc]? = some ins)
    (hf : Fires (Site.mma 3 2).pc (eventTmpl asms L g t ins.op) e o) : isMma e = true := by
  have hbase := hpre.sharedRange
  unfold sharedBytes at hbase
  have h0 := kvSlot_lt L i 0
  have h1 := kvSlot_lt L i (1 + 2 * tt)
  have h2 := kvSlot_lt L i (2 + 2 * tt)
  site_code hc hf
  exact qk_isMma hpre hg (dst := 5403) (ra := 5345) (rb := 5411) rfl
    (c := 0) (reg_tbl h) (by decide) (la := qLo L true + 4) (reg_tbl h)
    (by lo_ok) (by lo_ok) (lb := kLo L (kvSlot L i (2 + 2 * tt)) + 4) (reg_tbl h)
    (by lo_ok) (by lo_ok) (reg_tbl h) ⟨_, rfl⟩ hf

private theorem ev_mma3_3 (hpre : Pre P L mem0) (hg : g < L.threads) {i tt : Nat}
    {base : Value} {t : TState} {ins : Instr} {e : Event} {o : Option TState}
    (h : AtD L g ⟨.mma 3 3, i, tt, base⟩ t) (hc : kernel.code[(Site.mma 3 3).pc]? = some ins)
    (hf : Fires (Site.mma 3 3).pc (eventTmpl asms L g t ins.op) e o) : isMma e = true := by
  have hbase := hpre.sharedRange
  unfold sharedBytes at hbase
  have h0 := kvSlot_lt L i 0
  have h1 := kvSlot_lt L i (1 + 2 * tt)
  have h2 := kvSlot_lt L i (2 + 2 * tt)
  site_code hc hf
  exact qk_isMma hpre hg (dst := 5403) (ra := 5346) (rb := 5412) rfl
    (c := 0) (reg_tbl h) (by decide) (la := qLo L true + 6) (reg_tbl h)
    (by lo_ok) (by lo_ok) (lb := kLo L (kvSlot L i (2 + 2 * tt)) + 6) (reg_tbl h)
    (by lo_ok) (by lo_ok) (reg_tbl h) ⟨_, rfl⟩ hf

private theorem ev_mma3_4 (hpre : Pre P L mem0) (hg : g < L.threads) {i tt : Nat}
    {base : Value} {t : TState} {ins : Instr} {e : Event} {o : Option TState}
    (h : AtD L g ⟨.mma 3 4, i, tt, base⟩ t) (hc : kernel.code[(Site.mma 3 4).pc]? = some ins)
    (hf : Fires (Site.mma 3 4).pc (eventTmpl asms L g t ins.op) e o) : isMma e = true := by
  have hbase := hpre.sharedRange
  unfold sharedBytes at hbase
  have h0 := kvSlot_lt L i 0
  have h1 := kvSlot_lt L i (1 + 2 * tt)
  have h2 := kvSlot_lt L i (2 + 2 * tt)
  site_code hc hf
  exact qk_isMma hpre hg (dst := 5403) (ra := 5347) (rb := 5413) rfl
    (c := 0) (reg_tbl h) (by decide) (la := qLo L true + 1024) (reg_tbl h)
    (by lo_ok) (by lo_ok) (lb := kLo L (kvSlot L i (2 + 2 * tt)) + 512) (reg_tbl h)
    (by lo_ok) (by lo_ok) (reg_tbl h) ⟨_, rfl⟩ hf

private theorem ev_mma3_5 (hpre : Pre P L mem0) (hg : g < L.threads) {i tt : Nat}
    {base : Value} {t : TState} {ins : Instr} {e : Event} {o : Option TState}
    (h : AtD L g ⟨.mma 3 5, i, tt, base⟩ t) (hc : kernel.code[(Site.mma 3 5).pc]? = some ins)
    (hf : Fires (Site.mma 3 5).pc (eventTmpl asms L g t ins.op) e o) : isMma e = true := by
  have hbase := hpre.sharedRange
  unfold sharedBytes at hbase
  have h0 := kvSlot_lt L i 0
  have h1 := kvSlot_lt L i (1 + 2 * tt)
  have h2 := kvSlot_lt L i (2 + 2 * tt)
  site_code hc hf
  exact qk_isMma hpre hg (dst := 5403) (ra := 5348) (rb := 5414) rfl
    (c := 0) (reg_tbl h) (by decide) (la := qLo L true + 1026) (reg_tbl h)
    (by lo_ok) (by lo_ok) (lb := kLo L (kvSlot L i (2 + 2 * tt)) + 514) (reg_tbl h)
    (by lo_ok) (by lo_ok) (reg_tbl h) ⟨_, rfl⟩ hf

private theorem ev_mma3_6 (hpre : Pre P L mem0) (hg : g < L.threads) {i tt : Nat}
    {base : Value} {t : TState} {ins : Instr} {e : Event} {o : Option TState}
    (h : AtD L g ⟨.mma 3 6, i, tt, base⟩ t) (hc : kernel.code[(Site.mma 3 6).pc]? = some ins)
    (hf : Fires (Site.mma 3 6).pc (eventTmpl asms L g t ins.op) e o) : isMma e = true := by
  have hbase := hpre.sharedRange
  unfold sharedBytes at hbase
  have h0 := kvSlot_lt L i 0
  have h1 := kvSlot_lt L i (1 + 2 * tt)
  have h2 := kvSlot_lt L i (2 + 2 * tt)
  site_code hc hf
  exact qk_isMma hpre hg (dst := 5403) (ra := 5349) (rb := 5415) rfl
    (c := 0) (reg_tbl h) (by decide) (la := qLo L true + 1028) (reg_tbl h)
    (by lo_ok) (by lo_ok) (lb := kLo L (kvSlot L i (2 + 2 * tt)) + 516) (reg_tbl h)
    (by lo_ok) (by lo_ok) (reg_tbl h) ⟨_, rfl⟩ hf

private theorem ev_mma3_7 (hpre : Pre P L mem0) (hg : g < L.threads) {i tt : Nat}
    {base : Value} {t : TState} {ins : Instr} {e : Event} {o : Option TState}
    (h : AtD L g ⟨.mma 3 7, i, tt, base⟩ t) (hc : kernel.code[(Site.mma 3 7).pc]? = some ins)
    (hf : Fires (Site.mma 3 7).pc (eventTmpl asms L g t ins.op) e o) : isMma e = true := by
  have hbase := hpre.sharedRange
  unfold sharedBytes at hbase
  have h0 := kvSlot_lt L i 0
  have h1 := kvSlot_lt L i (1 + 2 * tt)
  have h2 := kvSlot_lt L i (2 + 2 * tt)
  site_code hc hf
  exact qk_isMma hpre hg (dst := 5403) (ra := 5350) (rb := 5416) rfl
    (c := 0) (reg_tbl h) (by decide) (la := qLo L true + 1030) (reg_tbl h)
    (by lo_ok) (by lo_ok) (lb := kLo L (kvSlot L i (2 + 2 * tt)) + 518) (reg_tbl h)
    (by lo_ok) (by lo_ok) (reg_tbl h) ⟨_, rfl⟩ hf

private theorem ev_mma3 (hpre : Pre P L mem0) (hg : g < L.threads) {j : Fin 8} {i tt : Nat}
    {base : Value} {t : TState} {ins : Instr} {e : Event} {o : Option TState}
    (h : AtD L g ⟨.mma 3 j, i, tt, base⟩ t) (hc : kernel.code[(Site.mma 3 j).pc]? = some ins)
    (hf : Fires (Site.mma 3 j).pc (eventTmpl asms L g t ins.op) e o) : isMma e = true := by
  fin_cases j
  · exact ev_mma3_0 hpre hg h hc hf
  · exact ev_mma3_1 hpre hg h hc hf
  · exact ev_mma3_2 hpre hg h hc hf
  · exact ev_mma3_3 hpre hg h hc hf
  · exact ev_mma3_4 hpre hg h hc hf
  · exact ev_mma3_5 hpre hg h hc hf
  · exact ev_mma3_6 hpre hg h hc hf
  · exact ev_mma3_7 hpre hg h hc hf

private theorem ev_mma4_0 (hpre : Pre P L mem0) (hg : g < L.threads) {i tt : Nat}
    {base : Value} {t : TState} {ins : Instr} {e : Event} {o : Option TState}
    (h : AtD L g ⟨.mma 4 0, i, tt, base⟩ t) (hc : kernel.code[(Site.mma 4 0).pc]? = some ins)
    (hf : Fires (Site.mma 4 0).pc (eventTmpl asms L g t ins.op) e o) : isMma e = true := by
  have hbase := hpre.sharedRange
  unfold sharedBytes at hbase
  have h0 := kvSlot_lt L i 0
  have h1 := kvSlot_lt L i (1 + 2 * tt)
  have h2 := kvSlot_lt L i (2 + 2 * tt)
  site_code hc hf
  exact pv_isMma hpre hg (dst := 5421) (ta := 5422) (rb := 5426) (ri := 5420) rfl
    (c := 384) (reg_tbl h) (by decide) (a := 192) (reg_tbl h) (by decide)
    ⟨_, tmemOffset_of (a := 192) (off := 0) (by decide)⟩
    (lb := vLo L (kvSlot L i (1 + 2 * tt)) + 0) (reg_tbl h) (by lo_ok) (by lo_ok)
    (reg_tbl h) ⟨_, mmaEnable_reg (p := 5419)
      (accumulate := decide (tt ≠ 0)) (reg_tbl h)⟩ hf

private theorem ev_mma4_1 (hpre : Pre P L mem0) (hg : g < L.threads) {i tt : Nat}
    {base : Value} {t : TState} {ins : Instr} {e : Event} {o : Option TState}
    (h : AtD L g ⟨.mma 4 1, i, tt, base⟩ t) (hc : kernel.code[(Site.mma 4 1).pc]? = some ins)
    (hf : Fires (Site.mma 4 1).pc (eventTmpl asms L g t ins.op) e o) : isMma e = true := by
  have hbase := hpre.sharedRange
  unfold sharedBytes at hbase
  have h0 := kvSlot_lt L i 0
  have h1 := kvSlot_lt L i (1 + 2 * tt)
  have h2 := kvSlot_lt L i (2 + 2 * tt)
  site_code hc hf
  exact pv_isMma hpre hg (dst := 5421) (ta := 5422) (rb := 5426) (ri := 5420) rfl
    (c := 384) (reg_tbl h) (by decide) (a := 192) (reg_tbl h) (by decide)
    ⟨_, tmemOffset_of (a := 192) (off := 8) (by decide)⟩
    (lb := vLo L (kvSlot L i (1 + 2 * tt)) + 128) (reg_tbl h) (by lo_ok) (by lo_ok)
    (reg_tbl h) ⟨_, rfl⟩ hf

private theorem ev_mma4_2 (hpre : Pre P L mem0) (hg : g < L.threads) {i tt : Nat}
    {base : Value} {t : TState} {ins : Instr} {e : Event} {o : Option TState}
    (h : AtD L g ⟨.mma 4 2, i, tt, base⟩ t) (hc : kernel.code[(Site.mma 4 2).pc]? = some ins)
    (hf : Fires (Site.mma 4 2).pc (eventTmpl asms L g t ins.op) e o) : isMma e = true := by
  have hbase := hpre.sharedRange
  unfold sharedBytes at hbase
  have h0 := kvSlot_lt L i 0
  have h1 := kvSlot_lt L i (1 + 2 * tt)
  have h2 := kvSlot_lt L i (2 + 2 * tt)
  site_code hc hf
  exact pv_isMma hpre hg (dst := 5421) (ta := 5422) (rb := 5426) (ri := 5420) rfl
    (c := 384) (reg_tbl h) (by decide) (a := 192) (reg_tbl h) (by decide)
    ⟨_, tmemOffset_of (a := 192) (off := 16) (by decide)⟩
    (lb := vLo L (kvSlot L i (1 + 2 * tt)) + 256) (reg_tbl h) (by lo_ok) (by lo_ok)
    (reg_tbl h) ⟨_, rfl⟩ hf

private theorem ev_mma4_3 (hpre : Pre P L mem0) (hg : g < L.threads) {i tt : Nat}
    {base : Value} {t : TState} {ins : Instr} {e : Event} {o : Option TState}
    (h : AtD L g ⟨.mma 4 3, i, tt, base⟩ t) (hc : kernel.code[(Site.mma 4 3).pc]? = some ins)
    (hf : Fires (Site.mma 4 3).pc (eventTmpl asms L g t ins.op) e o) : isMma e = true := by
  have hbase := hpre.sharedRange
  unfold sharedBytes at hbase
  have h0 := kvSlot_lt L i 0
  have h1 := kvSlot_lt L i (1 + 2 * tt)
  have h2 := kvSlot_lt L i (2 + 2 * tt)
  site_code hc hf
  exact pv_isMma hpre hg (dst := 5421) (ta := 5422) (rb := 5426) (ri := 5420) rfl
    (c := 384) (reg_tbl h) (by decide) (a := 192) (reg_tbl h) (by decide)
    ⟨_, tmemOffset_of (a := 192) (off := 24) (by decide)⟩
    (lb := vLo L (kvSlot L i (1 + 2 * tt)) + 384) (reg_tbl h) (by lo_ok) (by lo_ok)
    (reg_tbl h) ⟨_, rfl⟩ hf

private theorem ev_mma4_4 (hpre : Pre P L mem0) (hg : g < L.threads) {i tt : Nat}
    {base : Value} {t : TState} {ins : Instr} {e : Event} {o : Option TState}
    (h : AtD L g ⟨.mma 4 4, i, tt, base⟩ t) (hc : kernel.code[(Site.mma 4 4).pc]? = some ins)
    (hf : Fires (Site.mma 4 4).pc (eventTmpl asms L g t ins.op) e o) : isMma e = true := by
  have hbase := hpre.sharedRange
  unfold sharedBytes at hbase
  have h0 := kvSlot_lt L i 0
  have h1 := kvSlot_lt L i (1 + 2 * tt)
  have h2 := kvSlot_lt L i (2 + 2 * tt)
  site_code hc hf
  exact pv_isMma hpre hg (dst := 5421) (ta := 5422) (rb := 5426) (ri := 5420) rfl
    (c := 384) (reg_tbl h) (by decide) (a := 192) (reg_tbl h) (by decide)
    ⟨_, tmemOffset_of (a := 192) (off := 32) (by decide)⟩
    (lb := vLo L (kvSlot L i (1 + 2 * tt)) + 512) (reg_tbl h) (by lo_ok) (by lo_ok)
    (reg_tbl h) ⟨_, rfl⟩ hf

private theorem ev_mma4_5 (hpre : Pre P L mem0) (hg : g < L.threads) {i tt : Nat}
    {base : Value} {t : TState} {ins : Instr} {e : Event} {o : Option TState}
    (h : AtD L g ⟨.mma 4 5, i, tt, base⟩ t) (hc : kernel.code[(Site.mma 4 5).pc]? = some ins)
    (hf : Fires (Site.mma 4 5).pc (eventTmpl asms L g t ins.op) e o) : isMma e = true := by
  have hbase := hpre.sharedRange
  unfold sharedBytes at hbase
  have h0 := kvSlot_lt L i 0
  have h1 := kvSlot_lt L i (1 + 2 * tt)
  have h2 := kvSlot_lt L i (2 + 2 * tt)
  site_code hc hf
  exact pv_isMma hpre hg (dst := 5421) (ta := 5422) (rb := 5426) (ri := 5420) rfl
    (c := 384) (reg_tbl h) (by decide) (a := 192) (reg_tbl h) (by decide)
    ⟨_, tmemOffset_of (a := 192) (off := 40) (by decide)⟩
    (lb := vLo L (kvSlot L i (1 + 2 * tt)) + 640) (reg_tbl h) (by lo_ok) (by lo_ok)
    (reg_tbl h) ⟨_, rfl⟩ hf

private theorem ev_mma4_6 (hpre : Pre P L mem0) (hg : g < L.threads) {i tt : Nat}
    {base : Value} {t : TState} {ins : Instr} {e : Event} {o : Option TState}
    (h : AtD L g ⟨.mma 4 6, i, tt, base⟩ t) (hc : kernel.code[(Site.mma 4 6).pc]? = some ins)
    (hf : Fires (Site.mma 4 6).pc (eventTmpl asms L g t ins.op) e o) : isMma e = true := by
  have hbase := hpre.sharedRange
  unfold sharedBytes at hbase
  have h0 := kvSlot_lt L i 0
  have h1 := kvSlot_lt L i (1 + 2 * tt)
  have h2 := kvSlot_lt L i (2 + 2 * tt)
  site_code hc hf
  exact pv_isMma hpre hg (dst := 5421) (ta := 5422) (rb := 5426) (ri := 5420) rfl
    (c := 384) (reg_tbl h) (by decide) (a := 192) (reg_tbl h) (by decide)
    ⟨_, tmemOffset_of (a := 192) (off := 48) (by decide)⟩
    (lb := vLo L (kvSlot L i (1 + 2 * tt)) + 768) (reg_tbl h) (by lo_ok) (by lo_ok)
    (reg_tbl h) ⟨_, rfl⟩ hf

private theorem ev_mma4_7 (hpre : Pre P L mem0) (hg : g < L.threads) {i tt : Nat}
    {base : Value} {t : TState} {ins : Instr} {e : Event} {o : Option TState}
    (h : AtD L g ⟨.mma 4 7, i, tt, base⟩ t) (hc : kernel.code[(Site.mma 4 7).pc]? = some ins)
    (hf : Fires (Site.mma 4 7).pc (eventTmpl asms L g t ins.op) e o) : isMma e = true := by
  have hbase := hpre.sharedRange
  unfold sharedBytes at hbase
  have h0 := kvSlot_lt L i 0
  have h1 := kvSlot_lt L i (1 + 2 * tt)
  have h2 := kvSlot_lt L i (2 + 2 * tt)
  site_code hc hf
  exact pv_isMma hpre hg (dst := 5421) (ta := 5422) (rb := 5426) (ri := 5420) rfl
    (c := 384) (reg_tbl h) (by decide) (a := 192) (reg_tbl h) (by decide)
    ⟨_, tmemOffset_of (a := 192) (off := 56) (by decide)⟩
    (lb := vLo L (kvSlot L i (1 + 2 * tt)) + 896) (reg_tbl h) (by lo_ok) (by lo_ok)
    (reg_tbl h) ⟨_, rfl⟩ hf

private theorem ev_mma4 (hpre : Pre P L mem0) (hg : g < L.threads) {j : Fin 8} {i tt : Nat}
    {base : Value} {t : TState} {ins : Instr} {e : Event} {o : Option TState}
    (h : AtD L g ⟨.mma 4 j, i, tt, base⟩ t) (hc : kernel.code[(Site.mma 4 j).pc]? = some ins)
    (hf : Fires (Site.mma 4 j).pc (eventTmpl asms L g t ins.op) e o) : isMma e = true := by
  fin_cases j
  · exact ev_mma4_0 hpre hg h hc hf
  · exact ev_mma4_1 hpre hg h hc hf
  · exact ev_mma4_2 hpre hg h hc hf
  · exact ev_mma4_3 hpre hg h hc hf
  · exact ev_mma4_4 hpre hg h hc hf
  · exact ev_mma4_5 hpre hg h hc hf
  · exact ev_mma4_6 hpre hg h hc hf
  · exact ev_mma4_7 hpre hg h hc hf

private theorem ev_mma5_0 (hpre : Pre P L mem0) (hg : g < L.threads) {i tt : Nat}
    {base : Value} {t : TState} {ins : Instr} {e : Event} {o : Option TState}
    (h : AtD L g ⟨.mma 5 0, i, tt, base⟩ t) (hc : kernel.code[(Site.mma 5 0).pc]? = some ins)
    (hf : Fires (Site.mma 5 0).pc (eventTmpl asms L g t ins.op) e o) : isMma e = true := by
  have hbase := hpre.sharedRange
  unfold sharedBytes at hbase
  have h0 := kvSlot_lt L i 0
  have h1 := kvSlot_lt L i (1 + 2 * tt)
  have h2 := kvSlot_lt L i (2 + 2 * tt)
  site_code hc hf
  exact qk_isMma hpre hg (dst := 5430) (ra := 5343) (rb := 5436) rfl
    (c := 128) (reg_tbl h) (by decide) (la := qLo L false + 0) (reg_tbl h)
    (by lo_ok) (by lo_ok) (lb := kLo L (kvSlot L i (2 + 2 * tt)) + 0) (reg_tbl h)
    (by lo_ok) (by lo_ok) (reg_tbl h) ⟨_, rfl⟩ hf

private theorem ev_mma5_1 (hpre : Pre P L mem0) (hg : g < L.threads) {i tt : Nat}
    {base : Value} {t : TState} {ins : Instr} {e : Event} {o : Option TState}
    (h : AtD L g ⟨.mma 5 1, i, tt, base⟩ t) (hc : kernel.code[(Site.mma 5 1).pc]? = some ins)
    (hf : Fires (Site.mma 5 1).pc (eventTmpl asms L g t ins.op) e o) : isMma e = true := by
  have hbase := hpre.sharedRange
  unfold sharedBytes at hbase
  have h0 := kvSlot_lt L i 0
  have h1 := kvSlot_lt L i (1 + 2 * tt)
  have h2 := kvSlot_lt L i (2 + 2 * tt)
  site_code hc hf
  exact qk_isMma hpre hg (dst := 5430) (ra := 5344) (rb := 5437) rfl
    (c := 128) (reg_tbl h) (by decide) (la := qLo L false + 2) (reg_tbl h)
    (by lo_ok) (by lo_ok) (lb := kLo L (kvSlot L i (2 + 2 * tt)) + 2) (reg_tbl h)
    (by lo_ok) (by lo_ok) (reg_tbl h) ⟨_, rfl⟩ hf

private theorem ev_mma5_2 (hpre : Pre P L mem0) (hg : g < L.threads) {i tt : Nat}
    {base : Value} {t : TState} {ins : Instr} {e : Event} {o : Option TState}
    (h : AtD L g ⟨.mma 5 2, i, tt, base⟩ t) (hc : kernel.code[(Site.mma 5 2).pc]? = some ins)
    (hf : Fires (Site.mma 5 2).pc (eventTmpl asms L g t ins.op) e o) : isMma e = true := by
  have hbase := hpre.sharedRange
  unfold sharedBytes at hbase
  have h0 := kvSlot_lt L i 0
  have h1 := kvSlot_lt L i (1 + 2 * tt)
  have h2 := kvSlot_lt L i (2 + 2 * tt)
  site_code hc hf
  exact qk_isMma hpre hg (dst := 5430) (ra := 5345) (rb := 5438) rfl
    (c := 128) (reg_tbl h) (by decide) (la := qLo L false + 4) (reg_tbl h)
    (by lo_ok) (by lo_ok) (lb := kLo L (kvSlot L i (2 + 2 * tt)) + 4) (reg_tbl h)
    (by lo_ok) (by lo_ok) (reg_tbl h) ⟨_, rfl⟩ hf

private theorem ev_mma5_3 (hpre : Pre P L mem0) (hg : g < L.threads) {i tt : Nat}
    {base : Value} {t : TState} {ins : Instr} {e : Event} {o : Option TState}
    (h : AtD L g ⟨.mma 5 3, i, tt, base⟩ t) (hc : kernel.code[(Site.mma 5 3).pc]? = some ins)
    (hf : Fires (Site.mma 5 3).pc (eventTmpl asms L g t ins.op) e o) : isMma e = true := by
  have hbase := hpre.sharedRange
  unfold sharedBytes at hbase
  have h0 := kvSlot_lt L i 0
  have h1 := kvSlot_lt L i (1 + 2 * tt)
  have h2 := kvSlot_lt L i (2 + 2 * tt)
  site_code hc hf
  exact qk_isMma hpre hg (dst := 5430) (ra := 5346) (rb := 5439) rfl
    (c := 128) (reg_tbl h) (by decide) (la := qLo L false + 6) (reg_tbl h)
    (by lo_ok) (by lo_ok) (lb := kLo L (kvSlot L i (2 + 2 * tt)) + 6) (reg_tbl h)
    (by lo_ok) (by lo_ok) (reg_tbl h) ⟨_, rfl⟩ hf

private theorem ev_mma5_4 (hpre : Pre P L mem0) (hg : g < L.threads) {i tt : Nat}
    {base : Value} {t : TState} {ins : Instr} {e : Event} {o : Option TState}
    (h : AtD L g ⟨.mma 5 4, i, tt, base⟩ t) (hc : kernel.code[(Site.mma 5 4).pc]? = some ins)
    (hf : Fires (Site.mma 5 4).pc (eventTmpl asms L g t ins.op) e o) : isMma e = true := by
  have hbase := hpre.sharedRange
  unfold sharedBytes at hbase
  have h0 := kvSlot_lt L i 0
  have h1 := kvSlot_lt L i (1 + 2 * tt)
  have h2 := kvSlot_lt L i (2 + 2 * tt)
  site_code hc hf
  exact qk_isMma hpre hg (dst := 5430) (ra := 5347) (rb := 5440) rfl
    (c := 128) (reg_tbl h) (by decide) (la := qLo L false + 1024) (reg_tbl h)
    (by lo_ok) (by lo_ok) (lb := kLo L (kvSlot L i (2 + 2 * tt)) + 512) (reg_tbl h)
    (by lo_ok) (by lo_ok) (reg_tbl h) ⟨_, rfl⟩ hf

private theorem ev_mma5_5 (hpre : Pre P L mem0) (hg : g < L.threads) {i tt : Nat}
    {base : Value} {t : TState} {ins : Instr} {e : Event} {o : Option TState}
    (h : AtD L g ⟨.mma 5 5, i, tt, base⟩ t) (hc : kernel.code[(Site.mma 5 5).pc]? = some ins)
    (hf : Fires (Site.mma 5 5).pc (eventTmpl asms L g t ins.op) e o) : isMma e = true := by
  have hbase := hpre.sharedRange
  unfold sharedBytes at hbase
  have h0 := kvSlot_lt L i 0
  have h1 := kvSlot_lt L i (1 + 2 * tt)
  have h2 := kvSlot_lt L i (2 + 2 * tt)
  site_code hc hf
  exact qk_isMma hpre hg (dst := 5430) (ra := 5348) (rb := 5441) rfl
    (c := 128) (reg_tbl h) (by decide) (la := qLo L false + 1026) (reg_tbl h)
    (by lo_ok) (by lo_ok) (lb := kLo L (kvSlot L i (2 + 2 * tt)) + 514) (reg_tbl h)
    (by lo_ok) (by lo_ok) (reg_tbl h) ⟨_, rfl⟩ hf

private theorem ev_mma5_6 (hpre : Pre P L mem0) (hg : g < L.threads) {i tt : Nat}
    {base : Value} {t : TState} {ins : Instr} {e : Event} {o : Option TState}
    (h : AtD L g ⟨.mma 5 6, i, tt, base⟩ t) (hc : kernel.code[(Site.mma 5 6).pc]? = some ins)
    (hf : Fires (Site.mma 5 6).pc (eventTmpl asms L g t ins.op) e o) : isMma e = true := by
  have hbase := hpre.sharedRange
  unfold sharedBytes at hbase
  have h0 := kvSlot_lt L i 0
  have h1 := kvSlot_lt L i (1 + 2 * tt)
  have h2 := kvSlot_lt L i (2 + 2 * tt)
  site_code hc hf
  exact qk_isMma hpre hg (dst := 5430) (ra := 5349) (rb := 5442) rfl
    (c := 128) (reg_tbl h) (by decide) (la := qLo L false + 1028) (reg_tbl h)
    (by lo_ok) (by lo_ok) (lb := kLo L (kvSlot L i (2 + 2 * tt)) + 516) (reg_tbl h)
    (by lo_ok) (by lo_ok) (reg_tbl h) ⟨_, rfl⟩ hf

private theorem ev_mma5_7 (hpre : Pre P L mem0) (hg : g < L.threads) {i tt : Nat}
    {base : Value} {t : TState} {ins : Instr} {e : Event} {o : Option TState}
    (h : AtD L g ⟨.mma 5 7, i, tt, base⟩ t) (hc : kernel.code[(Site.mma 5 7).pc]? = some ins)
    (hf : Fires (Site.mma 5 7).pc (eventTmpl asms L g t ins.op) e o) : isMma e = true := by
  have hbase := hpre.sharedRange
  unfold sharedBytes at hbase
  have h0 := kvSlot_lt L i 0
  have h1 := kvSlot_lt L i (1 + 2 * tt)
  have h2 := kvSlot_lt L i (2 + 2 * tt)
  site_code hc hf
  exact qk_isMma hpre hg (dst := 5430) (ra := 5350) (rb := 5443) rfl
    (c := 128) (reg_tbl h) (by decide) (la := qLo L false + 1030) (reg_tbl h)
    (by lo_ok) (by lo_ok) (lb := kLo L (kvSlot L i (2 + 2 * tt)) + 518) (reg_tbl h)
    (by lo_ok) (by lo_ok) (reg_tbl h) ⟨_, rfl⟩ hf

private theorem ev_mma5 (hpre : Pre P L mem0) (hg : g < L.threads) {j : Fin 8} {i tt : Nat}
    {base : Value} {t : TState} {ins : Instr} {e : Event} {o : Option TState}
    (h : AtD L g ⟨.mma 5 j, i, tt, base⟩ t) (hc : kernel.code[(Site.mma 5 j).pc]? = some ins)
    (hf : Fires (Site.mma 5 j).pc (eventTmpl asms L g t ins.op) e o) : isMma e = true := by
  fin_cases j
  · exact ev_mma5_0 hpre hg h hc hf
  · exact ev_mma5_1 hpre hg h hc hf
  · exact ev_mma5_2 hpre hg h hc hf
  · exact ev_mma5_3 hpre hg h hc hf
  · exact ev_mma5_4 hpre hg h hc hf
  · exact ev_mma5_5 hpre hg h hc hf
  · exact ev_mma5_6 hpre hg h hc hf
  · exact ev_mma5_7 hpre hg h hc hf

private theorem ev_mma6_0 (hpre : Pre P L mem0) (hg : g < L.threads) {i tt : Nat}
    {base : Value} {t : TState} {ins : Instr} {e : Event} {o : Option TState}
    (h : AtD L g ⟨.mma 6 0, i, tt, base⟩ t) (hc : kernel.code[(Site.mma 6 0).pc]? = some ins)
    (hf : Fires (Site.mma 6 0).pc (eventTmpl asms L g t ins.op) e o) : isMma e = true := by
  have hbase := hpre.sharedRange
  unfold sharedBytes at hbase
  have h0 := kvSlot_lt L i 0
  have h1 := kvSlot_lt L i (1 + 2 * tt)
  have h2 := kvSlot_lt L i (2 + 2 * tt)
  site_code hc hf
  exact pv_isMma hpre hg (dst := 5449) (ta := 5450) (rb := 5454) (ri := 5448) rfl
    (c := 256) (reg_tbl h) (by decide) (a := 64) (reg_tbl h) (by decide)
    ⟨_, tmemOffset_of (a := 64) (off := 0) (by decide)⟩
    (lb := vLo L (kvSlot L i (1 + 2 * tt)) + 0) (reg_tbl h) (by lo_ok) (by lo_ok)
    (reg_tbl h) ⟨_, mmaEnable_reg (p := 5447)
      (accumulate := decide (tt ≠ 0)) (reg_tbl h)⟩ hf

private theorem ev_mma6_1 (hpre : Pre P L mem0) (hg : g < L.threads) {i tt : Nat}
    {base : Value} {t : TState} {ins : Instr} {e : Event} {o : Option TState}
    (h : AtD L g ⟨.mma 6 1, i, tt, base⟩ t) (hc : kernel.code[(Site.mma 6 1).pc]? = some ins)
    (hf : Fires (Site.mma 6 1).pc (eventTmpl asms L g t ins.op) e o) : isMma e = true := by
  have hbase := hpre.sharedRange
  unfold sharedBytes at hbase
  have h0 := kvSlot_lt L i 0
  have h1 := kvSlot_lt L i (1 + 2 * tt)
  have h2 := kvSlot_lt L i (2 + 2 * tt)
  site_code hc hf
  exact pv_isMma hpre hg (dst := 5449) (ta := 5450) (rb := 5454) (ri := 5448) rfl
    (c := 256) (reg_tbl h) (by decide) (a := 64) (reg_tbl h) (by decide)
    ⟨_, tmemOffset_of (a := 64) (off := 8) (by decide)⟩
    (lb := vLo L (kvSlot L i (1 + 2 * tt)) + 128) (reg_tbl h) (by lo_ok) (by lo_ok)
    (reg_tbl h) ⟨_, rfl⟩ hf

private theorem ev_mma6_2 (hpre : Pre P L mem0) (hg : g < L.threads) {i tt : Nat}
    {base : Value} {t : TState} {ins : Instr} {e : Event} {o : Option TState}
    (h : AtD L g ⟨.mma 6 2, i, tt, base⟩ t) (hc : kernel.code[(Site.mma 6 2).pc]? = some ins)
    (hf : Fires (Site.mma 6 2).pc (eventTmpl asms L g t ins.op) e o) : isMma e = true := by
  have hbase := hpre.sharedRange
  unfold sharedBytes at hbase
  have h0 := kvSlot_lt L i 0
  have h1 := kvSlot_lt L i (1 + 2 * tt)
  have h2 := kvSlot_lt L i (2 + 2 * tt)
  site_code hc hf
  exact pv_isMma hpre hg (dst := 5449) (ta := 5450) (rb := 5454) (ri := 5448) rfl
    (c := 256) (reg_tbl h) (by decide) (a := 64) (reg_tbl h) (by decide)
    ⟨_, tmemOffset_of (a := 64) (off := 16) (by decide)⟩
    (lb := vLo L (kvSlot L i (1 + 2 * tt)) + 256) (reg_tbl h) (by lo_ok) (by lo_ok)
    (reg_tbl h) ⟨_, rfl⟩ hf

private theorem ev_mma6_3 (hpre : Pre P L mem0) (hg : g < L.threads) {i tt : Nat}
    {base : Value} {t : TState} {ins : Instr} {e : Event} {o : Option TState}
    (h : AtD L g ⟨.mma 6 3, i, tt, base⟩ t) (hc : kernel.code[(Site.mma 6 3).pc]? = some ins)
    (hf : Fires (Site.mma 6 3).pc (eventTmpl asms L g t ins.op) e o) : isMma e = true := by
  have hbase := hpre.sharedRange
  unfold sharedBytes at hbase
  have h0 := kvSlot_lt L i 0
  have h1 := kvSlot_lt L i (1 + 2 * tt)
  have h2 := kvSlot_lt L i (2 + 2 * tt)
  site_code hc hf
  exact pv_isMma hpre hg (dst := 5449) (ta := 5450) (rb := 5454) (ri := 5448) rfl
    (c := 256) (reg_tbl h) (by decide) (a := 64) (reg_tbl h) (by decide)
    ⟨_, tmemOffset_of (a := 64) (off := 24) (by decide)⟩
    (lb := vLo L (kvSlot L i (1 + 2 * tt)) + 384) (reg_tbl h) (by lo_ok) (by lo_ok)
    (reg_tbl h) ⟨_, rfl⟩ hf

private theorem ev_mma6_4 (hpre : Pre P L mem0) (hg : g < L.threads) {i tt : Nat}
    {base : Value} {t : TState} {ins : Instr} {e : Event} {o : Option TState}
    (h : AtD L g ⟨.mma 6 4, i, tt, base⟩ t) (hc : kernel.code[(Site.mma 6 4).pc]? = some ins)
    (hf : Fires (Site.mma 6 4).pc (eventTmpl asms L g t ins.op) e o) : isMma e = true := by
  have hbase := hpre.sharedRange
  unfold sharedBytes at hbase
  have h0 := kvSlot_lt L i 0
  have h1 := kvSlot_lt L i (1 + 2 * tt)
  have h2 := kvSlot_lt L i (2 + 2 * tt)
  site_code hc hf
  exact pv_isMma hpre hg (dst := 5449) (ta := 5450) (rb := 5454) (ri := 5448) rfl
    (c := 256) (reg_tbl h) (by decide) (a := 64) (reg_tbl h) (by decide)
    ⟨_, tmemOffset_of (a := 64) (off := 32) (by decide)⟩
    (lb := vLo L (kvSlot L i (1 + 2 * tt)) + 512) (reg_tbl h) (by lo_ok) (by lo_ok)
    (reg_tbl h) ⟨_, rfl⟩ hf

private theorem ev_mma6_5 (hpre : Pre P L mem0) (hg : g < L.threads) {i tt : Nat}
    {base : Value} {t : TState} {ins : Instr} {e : Event} {o : Option TState}
    (h : AtD L g ⟨.mma 6 5, i, tt, base⟩ t) (hc : kernel.code[(Site.mma 6 5).pc]? = some ins)
    (hf : Fires (Site.mma 6 5).pc (eventTmpl asms L g t ins.op) e o) : isMma e = true := by
  have hbase := hpre.sharedRange
  unfold sharedBytes at hbase
  have h0 := kvSlot_lt L i 0
  have h1 := kvSlot_lt L i (1 + 2 * tt)
  have h2 := kvSlot_lt L i (2 + 2 * tt)
  site_code hc hf
  exact pv_isMma hpre hg (dst := 5449) (ta := 5450) (rb := 5454) (ri := 5448) rfl
    (c := 256) (reg_tbl h) (by decide) (a := 64) (reg_tbl h) (by decide)
    ⟨_, tmemOffset_of (a := 64) (off := 40) (by decide)⟩
    (lb := vLo L (kvSlot L i (1 + 2 * tt)) + 640) (reg_tbl h) (by lo_ok) (by lo_ok)
    (reg_tbl h) ⟨_, rfl⟩ hf

private theorem ev_mma6_6 (hpre : Pre P L mem0) (hg : g < L.threads) {i tt : Nat}
    {base : Value} {t : TState} {ins : Instr} {e : Event} {o : Option TState}
    (h : AtD L g ⟨.mma 6 6, i, tt, base⟩ t) (hc : kernel.code[(Site.mma 6 6).pc]? = some ins)
    (hf : Fires (Site.mma 6 6).pc (eventTmpl asms L g t ins.op) e o) : isMma e = true := by
  have hbase := hpre.sharedRange
  unfold sharedBytes at hbase
  have h0 := kvSlot_lt L i 0
  have h1 := kvSlot_lt L i (1 + 2 * tt)
  have h2 := kvSlot_lt L i (2 + 2 * tt)
  site_code hc hf
  exact pv_isMma hpre hg (dst := 5449) (ta := 5450) (rb := 5454) (ri := 5448) rfl
    (c := 256) (reg_tbl h) (by decide) (a := 64) (reg_tbl h) (by decide)
    ⟨_, tmemOffset_of (a := 64) (off := 48) (by decide)⟩
    (lb := vLo L (kvSlot L i (1 + 2 * tt)) + 768) (reg_tbl h) (by lo_ok) (by lo_ok)
    (reg_tbl h) ⟨_, rfl⟩ hf

private theorem ev_mma6_7 (hpre : Pre P L mem0) (hg : g < L.threads) {i tt : Nat}
    {base : Value} {t : TState} {ins : Instr} {e : Event} {o : Option TState}
    (h : AtD L g ⟨.mma 6 7, i, tt, base⟩ t) (hc : kernel.code[(Site.mma 6 7).pc]? = some ins)
    (hf : Fires (Site.mma 6 7).pc (eventTmpl asms L g t ins.op) e o) : isMma e = true := by
  have hbase := hpre.sharedRange
  unfold sharedBytes at hbase
  have h0 := kvSlot_lt L i 0
  have h1 := kvSlot_lt L i (1 + 2 * tt)
  have h2 := kvSlot_lt L i (2 + 2 * tt)
  site_code hc hf
  exact pv_isMma hpre hg (dst := 5449) (ta := 5450) (rb := 5454) (ri := 5448) rfl
    (c := 256) (reg_tbl h) (by decide) (a := 64) (reg_tbl h) (by decide)
    ⟨_, tmemOffset_of (a := 64) (off := 56) (by decide)⟩
    (lb := vLo L (kvSlot L i (1 + 2 * tt)) + 896) (reg_tbl h) (by lo_ok) (by lo_ok)
    (reg_tbl h) ⟨_, rfl⟩ hf

private theorem ev_mma6 (hpre : Pre P L mem0) (hg : g < L.threads) {j : Fin 8} {i tt : Nat}
    {base : Value} {t : TState} {ins : Instr} {e : Event} {o : Option TState}
    (h : AtD L g ⟨.mma 6 j, i, tt, base⟩ t) (hc : kernel.code[(Site.mma 6 j).pc]? = some ins)
    (hf : Fires (Site.mma 6 j).pc (eventTmpl asms L g t ins.op) e o) : isMma e = true := by
  fin_cases j
  · exact ev_mma6_0 hpre hg h hc hf
  · exact ev_mma6_1 hpre hg h hc hf
  · exact ev_mma6_2 hpre hg h hc hf
  · exact ev_mma6_3 hpre hg h hc hf
  · exact ev_mma6_4 hpre hg h hc hf
  · exact ev_mma6_5 hpre hg h hc hf
  · exact ev_mma6_6 hpre hg h hc hf
  · exact ev_mma6_7 hpre hg h hc hf

private theorem ev_mma7_0 (hpre : Pre P L mem0) (hg : g < L.threads) {i tt : Nat}
    {base : Value} {t : TState} {ins : Instr} {e : Event} {o : Option TState}
    (h : AtD L g ⟨.mma 7 0, i, tt, base⟩ t) (hc : kernel.code[(Site.mma 7 0).pc]? = some ins)
    (hf : Fires (Site.mma 7 0).pc (eventTmpl asms L g t ins.op) e o) : isMma e = true := by
  have hbase := hpre.sharedRange
  unfold sharedBytes at hbase
  have h0 := kvSlot_lt L i 0
  have h1 := kvSlot_lt L i (1 + 2 * tt)
  have h2 := kvSlot_lt L i (2 + 2 * tt)
  site_code hc hf
  exact pv_isMma hpre hg (dst := 5460) (ta := 5461) (rb := 5465) (ri := 5459) rfl
    (c := 384) (reg_tbl h) (by decide) (a := 192) (reg_tbl h) (by decide)
    ⟨_, tmemOffset_of (a := 192) (off := 0) (by decide)⟩
    (lb := vLo L (kvSlot L i (1 + 2 * tt)) + 0) (reg_tbl h) (by lo_ok) (by lo_ok)
    (reg_tbl h) ⟨_, mmaEnable_reg (p := 5458)
      (accumulate := decide (tt ≠ 0)) (reg_tbl h)⟩ hf

private theorem ev_mma7_1 (hpre : Pre P L mem0) (hg : g < L.threads) {i tt : Nat}
    {base : Value} {t : TState} {ins : Instr} {e : Event} {o : Option TState}
    (h : AtD L g ⟨.mma 7 1, i, tt, base⟩ t) (hc : kernel.code[(Site.mma 7 1).pc]? = some ins)
    (hf : Fires (Site.mma 7 1).pc (eventTmpl asms L g t ins.op) e o) : isMma e = true := by
  have hbase := hpre.sharedRange
  unfold sharedBytes at hbase
  have h0 := kvSlot_lt L i 0
  have h1 := kvSlot_lt L i (1 + 2 * tt)
  have h2 := kvSlot_lt L i (2 + 2 * tt)
  site_code hc hf
  exact pv_isMma hpre hg (dst := 5460) (ta := 5461) (rb := 5465) (ri := 5459) rfl
    (c := 384) (reg_tbl h) (by decide) (a := 192) (reg_tbl h) (by decide)
    ⟨_, tmemOffset_of (a := 192) (off := 8) (by decide)⟩
    (lb := vLo L (kvSlot L i (1 + 2 * tt)) + 128) (reg_tbl h) (by lo_ok) (by lo_ok)
    (reg_tbl h) ⟨_, rfl⟩ hf

private theorem ev_mma7_2 (hpre : Pre P L mem0) (hg : g < L.threads) {i tt : Nat}
    {base : Value} {t : TState} {ins : Instr} {e : Event} {o : Option TState}
    (h : AtD L g ⟨.mma 7 2, i, tt, base⟩ t) (hc : kernel.code[(Site.mma 7 2).pc]? = some ins)
    (hf : Fires (Site.mma 7 2).pc (eventTmpl asms L g t ins.op) e o) : isMma e = true := by
  have hbase := hpre.sharedRange
  unfold sharedBytes at hbase
  have h0 := kvSlot_lt L i 0
  have h1 := kvSlot_lt L i (1 + 2 * tt)
  have h2 := kvSlot_lt L i (2 + 2 * tt)
  site_code hc hf
  exact pv_isMma hpre hg (dst := 5460) (ta := 5461) (rb := 5465) (ri := 5459) rfl
    (c := 384) (reg_tbl h) (by decide) (a := 192) (reg_tbl h) (by decide)
    ⟨_, tmemOffset_of (a := 192) (off := 16) (by decide)⟩
    (lb := vLo L (kvSlot L i (1 + 2 * tt)) + 256) (reg_tbl h) (by lo_ok) (by lo_ok)
    (reg_tbl h) ⟨_, rfl⟩ hf

private theorem ev_mma7_3 (hpre : Pre P L mem0) (hg : g < L.threads) {i tt : Nat}
    {base : Value} {t : TState} {ins : Instr} {e : Event} {o : Option TState}
    (h : AtD L g ⟨.mma 7 3, i, tt, base⟩ t) (hc : kernel.code[(Site.mma 7 3).pc]? = some ins)
    (hf : Fires (Site.mma 7 3).pc (eventTmpl asms L g t ins.op) e o) : isMma e = true := by
  have hbase := hpre.sharedRange
  unfold sharedBytes at hbase
  have h0 := kvSlot_lt L i 0
  have h1 := kvSlot_lt L i (1 + 2 * tt)
  have h2 := kvSlot_lt L i (2 + 2 * tt)
  site_code hc hf
  exact pv_isMma hpre hg (dst := 5460) (ta := 5461) (rb := 5465) (ri := 5459) rfl
    (c := 384) (reg_tbl h) (by decide) (a := 192) (reg_tbl h) (by decide)
    ⟨_, tmemOffset_of (a := 192) (off := 24) (by decide)⟩
    (lb := vLo L (kvSlot L i (1 + 2 * tt)) + 384) (reg_tbl h) (by lo_ok) (by lo_ok)
    (reg_tbl h) ⟨_, rfl⟩ hf

private theorem ev_mma7_4 (hpre : Pre P L mem0) (hg : g < L.threads) {i tt : Nat}
    {base : Value} {t : TState} {ins : Instr} {e : Event} {o : Option TState}
    (h : AtD L g ⟨.mma 7 4, i, tt, base⟩ t) (hc : kernel.code[(Site.mma 7 4).pc]? = some ins)
    (hf : Fires (Site.mma 7 4).pc (eventTmpl asms L g t ins.op) e o) : isMma e = true := by
  have hbase := hpre.sharedRange
  unfold sharedBytes at hbase
  have h0 := kvSlot_lt L i 0
  have h1 := kvSlot_lt L i (1 + 2 * tt)
  have h2 := kvSlot_lt L i (2 + 2 * tt)
  site_code hc hf
  exact pv_isMma hpre hg (dst := 5460) (ta := 5461) (rb := 5465) (ri := 5459) rfl
    (c := 384) (reg_tbl h) (by decide) (a := 192) (reg_tbl h) (by decide)
    ⟨_, tmemOffset_of (a := 192) (off := 32) (by decide)⟩
    (lb := vLo L (kvSlot L i (1 + 2 * tt)) + 512) (reg_tbl h) (by lo_ok) (by lo_ok)
    (reg_tbl h) ⟨_, rfl⟩ hf

private theorem ev_mma7_5 (hpre : Pre P L mem0) (hg : g < L.threads) {i tt : Nat}
    {base : Value} {t : TState} {ins : Instr} {e : Event} {o : Option TState}
    (h : AtD L g ⟨.mma 7 5, i, tt, base⟩ t) (hc : kernel.code[(Site.mma 7 5).pc]? = some ins)
    (hf : Fires (Site.mma 7 5).pc (eventTmpl asms L g t ins.op) e o) : isMma e = true := by
  have hbase := hpre.sharedRange
  unfold sharedBytes at hbase
  have h0 := kvSlot_lt L i 0
  have h1 := kvSlot_lt L i (1 + 2 * tt)
  have h2 := kvSlot_lt L i (2 + 2 * tt)
  site_code hc hf
  exact pv_isMma hpre hg (dst := 5460) (ta := 5461) (rb := 5465) (ri := 5459) rfl
    (c := 384) (reg_tbl h) (by decide) (a := 192) (reg_tbl h) (by decide)
    ⟨_, tmemOffset_of (a := 192) (off := 40) (by decide)⟩
    (lb := vLo L (kvSlot L i (1 + 2 * tt)) + 640) (reg_tbl h) (by lo_ok) (by lo_ok)
    (reg_tbl h) ⟨_, rfl⟩ hf

private theorem ev_mma7_6 (hpre : Pre P L mem0) (hg : g < L.threads) {i tt : Nat}
    {base : Value} {t : TState} {ins : Instr} {e : Event} {o : Option TState}
    (h : AtD L g ⟨.mma 7 6, i, tt, base⟩ t) (hc : kernel.code[(Site.mma 7 6).pc]? = some ins)
    (hf : Fires (Site.mma 7 6).pc (eventTmpl asms L g t ins.op) e o) : isMma e = true := by
  have hbase := hpre.sharedRange
  unfold sharedBytes at hbase
  have h0 := kvSlot_lt L i 0
  have h1 := kvSlot_lt L i (1 + 2 * tt)
  have h2 := kvSlot_lt L i (2 + 2 * tt)
  site_code hc hf
  exact pv_isMma hpre hg (dst := 5460) (ta := 5461) (rb := 5465) (ri := 5459) rfl
    (c := 384) (reg_tbl h) (by decide) (a := 192) (reg_tbl h) (by decide)
    ⟨_, tmemOffset_of (a := 192) (off := 48) (by decide)⟩
    (lb := vLo L (kvSlot L i (1 + 2 * tt)) + 768) (reg_tbl h) (by lo_ok) (by lo_ok)
    (reg_tbl h) ⟨_, rfl⟩ hf

private theorem ev_mma7_7 (hpre : Pre P L mem0) (hg : g < L.threads) {i tt : Nat}
    {base : Value} {t : TState} {ins : Instr} {e : Event} {o : Option TState}
    (h : AtD L g ⟨.mma 7 7, i, tt, base⟩ t) (hc : kernel.code[(Site.mma 7 7).pc]? = some ins)
    (hf : Fires (Site.mma 7 7).pc (eventTmpl asms L g t ins.op) e o) : isMma e = true := by
  have hbase := hpre.sharedRange
  unfold sharedBytes at hbase
  have h0 := kvSlot_lt L i 0
  have h1 := kvSlot_lt L i (1 + 2 * tt)
  have h2 := kvSlot_lt L i (2 + 2 * tt)
  site_code hc hf
  exact pv_isMma hpre hg (dst := 5460) (ta := 5461) (rb := 5465) (ri := 5459) rfl
    (c := 384) (reg_tbl h) (by decide) (a := 192) (reg_tbl h) (by decide)
    ⟨_, tmemOffset_of (a := 192) (off := 56) (by decide)⟩
    (lb := vLo L (kvSlot L i (1 + 2 * tt)) + 896) (reg_tbl h) (by lo_ok) (by lo_ok)
    (reg_tbl h) ⟨_, rfl⟩ hf

private theorem ev_mma7 (hpre : Pre P L mem0) (hg : g < L.threads) {j : Fin 8} {i tt : Nat}
    {base : Value} {t : TState} {ins : Instr} {e : Event} {o : Option TState}
    (h : AtD L g ⟨.mma 7 j, i, tt, base⟩ t) (hc : kernel.code[(Site.mma 7 j).pc]? = some ins)
    (hf : Fires (Site.mma 7 j).pc (eventTmpl asms L g t ins.op) e o) : isMma e = true := by
  fin_cases j
  · exact ev_mma7_0 hpre hg h hc hf
  · exact ev_mma7_1 hpre hg h hc hf
  · exact ev_mma7_2 hpre hg h hc hf
  · exact ev_mma7_3 hpre hg h hc hf
  · exact ev_mma7_4 hpre hg h hc hf
  · exact ev_mma7_5 hpre hg h hc hf
  · exact ev_mma7_6 hpre hg h hc hf
  · exact ev_mma7_7 hpre hg h hc hf

/-- **The event a state fires is the event of its site** (`Ev`). -/
theorem site_event (hpre : Pre P L mem0) (hg : g < L.threads) :
    Shape (machine L g) (Ev L g) := by
  intro d t ins e o hat _ hc hf
  obtain ⟨site, i, tt, base⟩ := d
  change AtD L g ⟨site, i, tt, base⟩ t at hat
  change kernel.code[site.pc]? = some ins at hc
  change Fires site.pc (eventTmpl asms L g t ins.op) e o at hf
  cases site with
  | qWait k => exact ev_qWait hpre hat hc hf
  | kvWait k => exact ev_kvWait hpre hat hc hf
  | pWait k => exact ev_pWait hpre hat hc hf
  | p2Wait k lead => exact ev_p2Wait hpre hat hc hf
  | waitDealloc => exact ev_waitDealloc hpre hat hc hf
  | arrivePeer => exact ev_arrivePeer hpre hg hat hc hf
  | commit c => exact ev_commit hpre hg hat hc hf
  | mma b j =>
    fin_cases b
    · exact ev_mma0 hpre hg hat hc hf
    · exact ev_mma1 hpre hg hat hc hf
    · exact ev_mma2 hpre hg hat hc hf
    · exact ev_mma3 hpre hg hat hc hf
    · exact ev_mma4 hpre hg hat hc hf
    · exact ev_mma5 hpre hg hat hc hf
    · exact ev_mma6 hpre hg hat hc hf
    · exact ev_mma7 hpre hg hat hc hf
  | shfl k => fin_cases k <;> exact quiet_at (by decide) hc hf
  | elM b => fin_cases b <;> exact quiet_at (by decide) hc hf
  | elC c => fin_cases c <;> exact quiet_at (by decide) hc hf
  | _ => exact quiet_at (by decide) hc hf

/-- `site_event` in the argument order of the Flow-based tree, over the V5 `AtD`. -/
theorem site_event' (hpre : Pre P L mem0) (hg : g < L.threads) {d : D} {t : TState}
    {ins : Instr} {e : Event} {o : Option TState}
    (h : AtD L g d t) (hi : Inv L g d ∧ BaseOk d) (hc : kernel.code[d.site.pc]? = some ins)
    (hf : Fires d.site.pc (eventTmpl asms L g t ins.op) e o) : Ev L g d e :=
  site_event hpre hg (d := d) h hi hc hf

end Events


end
end PTX.Kernels.FlashAttn4Fwd.Proof.Mma
