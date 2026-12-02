-- SPDX-License-Identifier: Apache-2.0
-- domain: consistent
module

import Lemmas.V5.Step.Matrix
public import Lemmas.V5.Progress.Warp
public import Lemmas.V5.Domain.Trace
public import Lemmas.Hw.Tmem.PairProtocol
public import Lemmas.V5.Step.OutRun
public import Lemmas.V5.Kernel.Next
public import Kernels.InklingRelDecode.Assumptions

/-! ## Lib.NoUb5 -/

section

public section

/-! # Templates that are not undefined behaviour, and event shapes (`Lib/NoUb5.lean`)

Small facts about instruction templates over the native V5 vocabulary: the immediate-operand
barrier and the 512-column deallocation are not undefined behaviour, the event an instruction other
than an exit fires either continues the thread or is undefined behaviour (`shape_cont`), and a
plain load fires a read (`fires_accessLoad` and `read_live`). -/

namespace PTX.Kernels.InklingRelDecode.Proof.NoUb5
open PTX PTX.V5 PTX.V5.Core

noncomputable section

variable {A : List Assumption} {L : Launch} {g pc : Nat} {t : TState}

theorem readBits_bits {w r n : Nat} {x : BitVec 64} (hr : t.regs r = some (.bits n x)) :
    readBits L g t w (.reg r) = .ok (truncBits w x) := by
  simp [readBits, readReg, hr, bind, Except.bind, pure, Except.pure]

theorem barSync_imm_ok {id : Nat} {al : Bool} (hid : id < 16) (f : Fault) :
    eventTmpl A L g t (.barSync (.imm id) al) ≠ .ub f := by
  have hid' : (truncBits 32 (BitVec.ofInt 64 (id : Int))).toNat = id := by
    simp [truncBits]; omega
  simp only [eventTmpl, barTmpl, readBits, pure, Except.pure, hid']
  simp [show ¬ 16 ≤ id by omega]

theorem tcDealloc_imm_ok {grp : CtaGroup} {ra n : Nat} {x : BitVec 64}
    (hb : L.block % 32 = 0) (hra : t.regs ra = some (.bits n x)) (f : Fault) :
    eventTmpl A L g t (.tcDealloc grp (.reg ra) (.imm 512)) ≠ .ub f := by
  simp only [eventTmpl, tcTmpl, readBits_bits hra, hb, bind, Except.bind, pure, Except.pure]
  have h : readBits L g t 32 (.imm 512) = .ok (BitVec.ofNat 64 512) := rfl
  rw [h]
  simp [Tmem.validColumns, ofExec]

theorem fires_pc {m : Tmpl} {e : Event} {o : Option TState} (h : Fires pc m e o) : e.pc = pc := by
  cases m <;> simp only [Fires] at h <;> aesop

/-- The event of an instruction other than an exit: one that continues the thread, or undefined
behaviour. -/
theorem shape_cont {P : Event → Prop} {op : Op} {e : Event} {o : Option TState}
    (hf : Fires pc (eventTmpl A L g t op) e o)
    (hop : op ≠ .ret ∧ op ≠ .exit) (hs : ∀ u, Fires pc (eventTmpl A L g t op) e (some u) → P e)
    (hub : ∀ f, P ⟨pc, .ub f⟩) : P e := by
  cases o with
  | some u => exact hs u hf
  | none =>
    have hpc := fires_pc hf
    rcases fires_none_ends hf with ⟨f, hk⟩ | hk
    · obtain ⟨epc, k⟩ := e
      simp only at hk hpc
      subst hk hpc
      exact hub f
    · rcases PTX.V5.Domain.fires_exit_op hf hk with h | h
      · exact absurd h hop.1
      · exact absurd h hop.2

/-- After a load that no direct location rule covers and without `.nc`, the thread is in
`afterAccessLoad t a.ext a.elem.width a.regs bs` for the bytes read. -/
theorem fires_accessLoad {u : TState} {a : MemAccess} {e : Event}
    (hk : a.kind = .load) (hnc : a.nc = false) (hsp : a.locSpace? = none)
    (hf : Fires pc (eventTmpl A L g t (.mem a)) e (some u)) :
    ∃ r bs, e = ⟨pc, .rd r bs⟩ ∧ u = afterAccessLoad t a.ext a.elem.width a.regs bs := by
  have hnotAtomic : a.rule ≠ some .threadAtomic := by
    rw [MemAccess.rule, hk]
    repeat' split
    all_goals simp_all
  have hacc : Fires pc (accessTmpl A L g t a) e (some u) →
      ∃ r bs, e = ⟨pc, .rd r bs⟩ ∧ u = afterAccessLoad t a.ext a.elem.width a.regs bs := by
    intro hf
    rcases accessTmpl_load (A := A) (L := L) (g := g) (t := t) hk with ⟨f, h⟩ | ⟨r, -, -, h⟩ |
      ⟨r, k, hn, -⟩
    · rw [h] at hf
      exact absurd hf.2 (by simp)
    · rw [h] at hf
      obtain ⟨bs, -, rfl, hu⟩ := hf
      exact ⟨_, bs, rfl, Option.some.inj hu⟩
    · simp [hnc] at hn
  simp only [eventTmpl, memTmpl, hsp] at hf
  split at hf
  · simp_all
  · simp_all
  · split at hf
    · exact hacc hf
    · exact absurd hf.2 (by simp)

/-- A full-mask warp barrier is not undefined behaviour. -/
theorem warpBar_ok {A : List Assumption} {L : Launch} {g : Nat} {t : TState} {ty : Option DType}
    (f : Fault) :
    eventTmpl A L g t (.warp ⟨.barWarp, ty, [], [], some (.imm (-1))⟩) ≠ .ub f := by
  have hm := electMember_full (Nat.mod_lt (g % L.block) (show 0 < 32 by decide))
  simp only [eventTmpl, warpTmpl_barWarp, warpBarTmpl, readBits, pure, Except.pure]
  rw [show (truncBits 32 (BitVec.ofInt 64 (-1))).toNat = 4294967295 by decide]
  simp [laneOf, hm]

/-- A full-mask election with an immediate mask is not undefined behaviour. -/
theorem elect_imm_ok {A : List Assumption} {L : Launch} {g : Nat} {t : TState}
    {dst : Option Nat} {p : Nat} {ty : Option DType} (f : Fault) :
    eventTmpl A L g t (.warp ⟨.elect, ty, [dst, some p], [], some (.imm (-1))⟩) ≠ .ub f := by
  have hm := electMember_full (Nat.mod_lt (g % L.block) (show 0 < 32 by decide))
  simp only [eventTmpl, warpTmpl_elect, electTmpl, readBits, pure, Except.pure]
  rw [show (truncBits 32 (BitVec.ofInt 64 (-1))).toNat = 4294967295 by decide]
  simp [laneOf, hm]

/-- A full-mask shuffle of a 32-bit register with immediate lane and clamp is not undefined
behaviour, in a launch of whole warps. -/
theorem shfl_imm_ok {A : List Assumption} {L : Launch} {g : Nat} {t : TState}
    {mode : ShflMode} {d : Nat} {p : Option Nat} {r : Nat} {b c : Int} {x : BitVec 64}
    (hm : mode = .bfly ∨ mode = .idx) (hb : L.block % 32 = 0)
    (hr : t.regs r = some (.bits 32 x)) (f : Fault) :
    eventTmpl A L g t (.warp { kind := .shfl mode, ty := some (.int .b 32),
                               dsts := some d :: (p.map some).toList,
                               srcs := [.reg r, .imm b, .imm c], mask := some (.imm (-1)) }) ≠
      .ub f := by
  have hrule : WarpInstr.rule { kind := .shfl mode, ty := some (.int .b 32),
                                dsts := some d :: (p.map some).toList,
                                srcs := [.reg r, .imm b, .imm c], mask := some (.imm (-1)) } =
      some .threadShfl := by
    rcases hm with rfl | rfl <;> cases p <;> rfl
  simp only [eventTmpl, warpTmpl, hrule, shflTmpl, readValue, readReg, hr, readBits, pure,
    Except.pure]
  rw [show (truncBits 32 (BitVec.ofInt 64 (-1))).toNat = 2 ^ 32 - 1 by decide]
  simp [hb, Value.bytes]

/-- A weak load of an aligned shared symbol has a read template. -/
theorem ldSharedSym_ok {t : TState} {m : MemAccess} {o : Nat} {w : SharedWindow}
    (hk : m.kind = .load) (hsem : m.sem = .weak) (hsp : m.space = some (.shared w))
    (hb : m.addr.base = .sharedSym o) (hnc : m.nc = false)
    (hrule : m.rule = some .threadAccess) (hloc : m.locSpace? = none)
    (hglob : (m.hints.globalOnly || m.vec == 8 || (m.vec == 4 && m.elem.width == 64)) = false)
    (hw : m.elem.width / 8 ≠ 0)
    (hal : wrapAddr 32 (BitVec.ofNat 64 (L.sharedBase + o)) m.addr.off %
      (m.elem.width / 8 * m.vec) = 0) (f : Fault) :
    eventTmpl A L g t (.mem m) ≠ .ub f := by
  simp only [eventTmpl]
  unfold memTmpl
  rw [hrule, hloc]
  simp only [ite_true]
  unfold accessTmpl
  rw [hk, accessAcc_of_weak hsem]
  simp only [accessLoc, hsp, hb, hnc, Bool.false_eq_true, ↓reduceIte, bind, Except.bind, pure,
    Except.pure, elemAcc]
  simp only [Bool.false_or, hglob, Bool.false_and, Bool.false_eq_true, ↓reduceIte, hw, hal,
    ne_eq, not_true_eq_false, or_self]
  intro h
  cases h

/-- After an election the thread's predicate says whether it is the leader. -/
theorem fires_elect {A : List Assumption} {L : Launch} {g : Nat} {t u : TState}
    {dst : Option Nat} {p : Nat} {mask : Opnd} {pc : Nat} {e : Event} {ty : Option DType}
    (hf : Fires pc (eventTmpl A L g t (.warp ⟨.elect, ty, [dst, some p], [], some mask⟩)) e
      (some u)) :
    ∃ mk inst leader, e = ⟨pc, .elect mk inst leader⟩ ∧
      u = next (setReg (dst.elim t fun d => setReg t d (.bits 32 (BitVec.ofNat 64 leader))) p
        (.pred (laneOf L g == leader))) := by
  simp only [eventTmpl, warpTmpl_elect, electTmpl] at hf
  split at hf
  · simp [Fires] at hf
  · split_ifs at hf
    · obtain ⟨inst, leader, rfl, hu⟩ := hf
      refine ⟨_, inst, leader, rfl, ?_⟩
      obtain rfl := Option.some.inj hu
      cases dst <;> rfl
    · simp [Fires] at hf

/-- A nonfaulting scalar load fires a read that can be rebuilt as a word. -/
theorem read_live {pc : Nat} {ins : Instr} {a : MemAccess} {t : TState}
    {o : Option TState} {v : Event} (hop : ins.op = .mem a) (hk : a.kind = .load)
    (hnc : a.nc = false) (hsp : a.locSpace? = none)
    (hf : Fires pc (eventTmpl A L g t ins.op) v o) (hu : ∀ f, v.kind ≠ .ub f)
    (rebuilds : ∀ ac bs, v.kind = .rd ac bs → ∃ x, rebuild 3 bs = .ok x) :
    ∃ ac bs, v.kind = .rd ac bs ∧ (rebuild 3 bs).toOption.isSome = true := by
  rw [hop] at hf
  refine shape_cont (P := fun e => (∀ f, e.kind ≠ .ub f) →
    (∀ ac bs, e.kind = .rd ac bs → ∃ x, rebuild 3 bs = .ok x) →
    ∃ ac bs, e.kind = .rd ac bs ∧ (rebuild 3 bs).toOption.isSome = true) hf
    ⟨nofun, nofun⟩ ?_ (fun f hu' => absurd rfl (hu' f)) hu rebuilds
  intro u hf' hu' rebuilds'
  obtain ⟨ac, bs, rfl, -⟩ := fires_accessLoad hk hnc hsp hf'
  obtain ⟨x, hx⟩ := rebuilds' ac bs rfl
  exact ⟨ac, bs, rfl, by rw [hx]; rfl⟩

end
end PTX.Kernels.InklingRelDecode.Proof.NoUb5

end
end
