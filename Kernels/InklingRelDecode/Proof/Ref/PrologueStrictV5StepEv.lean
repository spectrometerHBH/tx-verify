-- SPDX-License-Identifier: Apache-2.0
module

import Lemmas.Hw.Cluster.Unit
public import Kernels.InklingRelDecode.Proof.Ref.PrologueStrictV5Post
public import Kernels.InklingRelDecode.Proof.Ref.PrologueValsV5Base

/-! ## Ref.PrologueStrictV5StepEv -/

section

public section

/-! # The typed invariant after a prologue event (pure V5)

`WfP Q L g e`: the window's well-formedness of an event of a data thread. The request loads
(pcs 34, 37, 41) return the launch's words (`cu_seqlens_q[r]`, `cu_seqlens_q[r + 1]`,
`seq_lens[r]` with `r` the CTA's `%ctaid.z`), the block-table loads a 32-bit word, the query
loads a bf16 half, the warp-index broadcasts a 32-bit word, and the event is not the
`barrier.sync 1` of pc 573.

The prologue's events fall in a few classes (`evCls`): `setmaxnreg`, `mbarrier.init`, the proxy
fence, `bar.sync 0, 128`, `mbarrier.arrive`, the unicast tensor copy (all continue at the next
position), the election, the warp-index broadcast, a store and a weak global load. `evOk_all`
checks on the code that every event from pc 27 to 572 is of a class, and that the loads and
broadcasts are at the pcs `WfP` speaks of. `inv_event`: from a concrete state of the typed
invariant (`Inv`) whose event is well formed, the post-event state satisfies the invariant. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Ref.PrologueStrict
open PTX PTX.V5 PTX.V5.Core PTX.V5.Cert
open Proof.Prologue Ref.Prologue

noncomputable section

/-! ## Well-formed events -/

/-- The pcs of the block-table loads of the preload. -/
@[expose] def blkPcs : List Nat := [197, 220, 241, 262, 283, 304]

/-- The pcs of the warp-index broadcasts. -/
@[expose] def shflPcs : List Nat := [202, 244, 286]

/-- **The window's well-formedness of an event** of data thread `g`. -/
structure WfP (Q : Params) (L : Launch) (g : Nat) (e : Event) : Prop where
  ne573 : e.pc ≠ 573
  first : e.pc = 34 → ∀ acc bs, e.kind = .rd acc bs →
    rebuild 3 bs = .ok (b32 (Q.qStart (ctaZ L g)))
  last : e.pc = 37 → ∀ acc bs, e.kind = .rd acc bs →
    rebuild 3 bs = .ok (b32 (Q.qStart (ctaZ L g + 1)))
  seq : e.pc = 41 → ∀ acc bs, e.kind = .rd acc bs →
    rebuild 3 bs = .ok (b32 (Q.seqK (ctaZ L g)))
  blk : e.pc ∈ blkPcs → ∀ acc bs, e.kind = .rd acc bs → ∃ p, rebuild 3 bs = .ok (b32 p)
  qry : ∀ j, j < 64 → e.pc = 388 + 2 * j → ∀ acc bs, e.kind = .rd acc bs →
    ∃ x, rebuild 3 bs = .ok (.float .bf16 x)
  shfl : e.pc ∈ shflPcs → ∀ md a b c recv ok, e.kind = .shfl md a b c recv ok →
    ∃ p, recv = .bits 32 p

/-! ## The classes of the prologue's events -/

/-- A weak global scalar load into one register. -/
@[expose] def loadOk (a : MemAccess) : Bool :=
  decide (a.rule = some .threadAccess) && decide (a.locSpace? = some .global) &&
  (match a.addr.base with | .reg _ _ => true | _ => false) && decide (a.kind = .load) &&
  decide (a.sem = .weak) && !a.nc && (match a.dsts with | [some _] => true | _ => false)

/-- The events that continue at the next position: `setmaxnreg`, `mbarrier.init`, the proxy
fence, `bar.sync 0, 128`, `mbarrier.arrive` and the unicast tensor copy. -/
@[expose] def nextCls : Op → Bool
  | .setMaxReg _ n => SetMaxNReg.validCount n
  | .mbarInit .. => true
  | .fence (.proxy _ _ none) => true
  | .barSyncN (.imm 0) (.imm 128) _ => true
  | .mbarArrive _ _ _ _ false _ _ none => true
  | .cpTensor false false _ _ _ _ _ _ none .tile none => true
  | _ => false

/-- The class of an event instruction (0: none of the prologue's). -/
@[expose] def evCls (op : Op) : Nat :=
  if nextCls op then 1 else
  match op with
  | .warp ⟨.elect, none, [some _, some _], [], some (.imm (.negSucc 0))⟩ => 7
  | .warp ⟨.shfl .idx, some (.int .b 32), [some _], [.reg 464, .imm 0, .imm 31],
      some (.imm (.negSucc 0))⟩ => 8
  | .mem a => if a.kind = .store then 9 else if loadOk a then 10 else 0
  | _ => 0

/-- The pcs of the 32-bit loads. -/
@[expose] def w32Pcs : List Nat := [34, 37, 41] ++ blkPcs

/-- The check of the event at `pc`: a local instruction, or an event of a class whose loads and
broadcasts are at the pcs `WfP` speaks of. -/
@[expose] def evOk (pc : Nat) : Bool :=
  match kernel.code[pc]? with
  | none => false
  | some ins => ins.op.isLocal ||
    match ins.op with
    | .mem a =>
      if a.kind = .store then true
      else loadOk a && ((a.elem.width == 32 && w32Pcs.contains pc) ||
        (a.elem.width == 16 && decide (388 ≤ pc) && decide (pc < 516) && pc % 2 == 0))
    | op => evCls op != 0 && (evCls op != 8 || shflPcs.contains pc)

theorem evOk_all : (List.range' 27 546).all evOk = true := by decide +kernel

variable {Q : Params} {L : Launch} {g : Nat}

/-! ## The events that continue at the next position -/

theorem ev_next {pc : Nat} {t u : TState} {e : Event} {op : Op} (h : nextCls op = true)
    (hf : Fires pc (eventTmpl Assumptions.all L g t op) e (some u)) :
    u = PTX.next t := by
  unfold nextCls at h
  split at h <;> try (cases h; done)
  · rename_i inc n
    rw [setMaxReg_tmpl h] at hf
    obtain ⟨_, -, hu⟩ := hf
    exact Option.some.inj hu
  · exact init_fires hf
  · obtain ⟨-, hu⟩ := hf
    exact Option.some.inj hu
  · have h0 : readBits L g t 32 (.imm 0) = .ok 0 := readBits_imm (n := 0) (by decide)
    have h128 : readBits L g t 32 (.imm 128) = .ok 128 := readBits_imm (n := 128) (by decide)
    simp [eventTmpl, barTmpl, h0, h128] at hf
    exact Option.some.inj hf.2
  · exact arrive_fires hf
  · exact copy_fires hf

theorem evTags_next {op : Op} (h : nextCls op = true) : evTags op = [] := by
  unfold nextCls at h
  split at h <;> first | rfl | cases h

theorem cls_warp {wi : WarpInstr} (h : evCls (.warp wi) ≠ 0) :
    (∃ d p, wi = ⟨.elect, none, [some d, some p], [], some (.imm (-1))⟩) ∨
    (∃ d, wi = ⟨.shfl .idx, some (.int .b 32), [some d], [.reg 464, .imm 0, .imm 31],
      some (.imm (-1))⟩) := by
  unfold evCls at h
  simp only [nextCls, Bool.false_eq_true, ↓reduceIte] at h
  generalize hw : Op.warp wi = op at h
  split at h
  · cases hw; exact .inl ⟨_, _, rfl⟩
  · cases hw; exact .inr ⟨_, rfl⟩
  · cases hw
  · exact absurd rfl h

/-! ## The loads and the broadcasts -/

/-- The value of a well-formed load at a load position of the code. -/
theorem load_val {e : Event} {pc wd : Nat} {acc : Acc} {bs : List (Option Byte)}
    (hW : WfP Q L g e) (he : e = ⟨pc, .rd acc bs⟩)
    (h : (wd == 32 && w32Pcs.contains pc) ||
      (wd == 16 && decide (388 ≤ pc) && decide (pc < 516) && pc % 2 == 0) = true) :
    ∃ v, rebuild 3 bs = .ok v ∧ (if wd == 16 then VTag.float .bf16 else .bits wd).sat v := by
  subst he
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  rcases h with ⟨rfl, hm⟩ | ⟨⟨⟨rfl, h1⟩, h2⟩, h3⟩
  · have hb : ∀ p, (if (32 == 16) = true then VTag.float .bf16 else .bits 32).sat (b32 p) :=
      fun p => ⟨_, rfl⟩
    simp only [w32Pcs, blkPcs, List.cons_append, List.nil_append, List.contains_cons,
      List.contains_nil, Bool.or_false, Bool.or_eq_true, beq_iff_eq] at hm
    rcases hm with rfl | rfl | rfl | hm
    · exact ⟨_, hW.first rfl acc bs rfl, hb _⟩
    · exact ⟨_, hW.last rfl acc bs rfl, hb _⟩
    · exact ⟨_, hW.seq rfl acc bs rfl, hb _⟩
    · obtain ⟨p, hp⟩ := hW.blk (by simp only [blkPcs, List.mem_cons, List.not_mem_nil]; omega)
        acc bs rfl
      exact ⟨_, hp, hb _⟩
  · obtain ⟨x, hx⟩ := hW.qry ((pc - 388) / 2) (by omega) (by simp only; omega) acc bs rfl
    exact ⟨_, hx, ⟨x, rfl⟩⟩

/-! ## The invariant after an event -/

/-- **The typed invariant after a well-formed event** of a concrete prologue state. -/
theorem inv_event {m : Mem0} {w : Value} (hp : Pre Q L m) {c : Control.D} {t u : TState}
    {e : Event} {ins : Instr} (hat : Ref.Prologue.AtD Q L g w c t)
    (hc : kernel.code[t.pc]? = some ins) (hl : ins.op.isLocal = false) (hi : Inv t)
    (hW : WfP Q L g e) (hf : Fires t.pc (eventTmpl Assumptions.all L g t ins.op) e (some u)) :
    Inv u := by
  have hepc := PTX.Proof.fires_event_pc hf
  have h573 : t.pc ≠ 573 := fun h => hW.ne573 (hepc.trans h)
  obtain ⟨h27, hle, hfl, hty⟩ := hi
  have hok : evOk t.pc = true :=
    List.all_eq_true.mp evOk_all t.pc (List.mem_range'_1.mpr ⟨h27, by omega⟩)
  obtain ⟨hup, hk⟩ := PrologueVals.event_keep (L := L) (g := g) rfl h27 (by omega) hf
  obtain ⟨R0, -, -, hacc, -, hR, hF, -⟩ := hat
  unfold evOk at hok
  rw [hc] at hok
  simp only [hl, Bool.false_or] at hok
  obtain ⟨gd, op⟩ := ins
  simp only at hok hk hf hl
  have hI : Inv t := ⟨h27, hle, hfl, hty⟩
  by_cases hn : nextCls op = true
  · have hu := ev_next hn hf
    subst hu
    exact inv_post hI hc hl h573 rfl hfl hk (fun r tg h => by rw [evTags_next hn] at h; cases h)
  replace hn : nextCls op = false := by simpa using hn
  cases op with
  | warp wi =>
    have h0 : evCls (.warp wi) ≠ 0 := by
      intro h0; simp [h0] at hok
    rcases cls_warp h0 with ⟨d, pr, rfl⟩ | ⟨d, rfl⟩
    · obtain ⟨mask, inst, leader, rfl, rfl⟩ := elect_fires hf
      refine inv_post hI hc hl h573 rfl hfl hk fun r tg h => ?_
      simp only [evTags, List.lookup] at h
      by_cases h1 : r = pr
      · subst h1
        simp only [beq_self_eq_true, Option.some.injEq] at h
        subst h
        exact ⟨.pred (laneOf L g == leader), by simp [PTX.next, setReg], _, rfl⟩
      · have h1' : (r == pr) = false := beq_false_of_ne h1
        by_cases h2 : r = d
        · subst h2
          simp only [h1', beq_self_eq_true, Option.some.injEq] at h
          subst h
          exact ⟨.bits 32 (BitVec.ofNat 64 leader), by simp [PTX.next, setReg, Function.update, h1],
            _, rfl⟩
        · simp [h1', beq_false_of_ne h2] at h
    · have h8 : evCls (.warp ⟨.shfl .idx, some (.int .b 32), [some d],
          [.reg 464, .imm 0, .imm 31], some (.imm (-1))⟩) = 8 := rfl
      have hpc : t.pc ∈ shflPcs := by simpa [h8] using hok
      have hm : readBits L g t 32 (.imm (-1)) = .ok (BitVec.ofNat 64 (2 ^ 32 - 1)) := by
        simp only [readBits, pure, Except.pure, Except.ok.injEq]
        decide
      obtain ⟨-, -, -, h464, -⟩ := entry_regs (regs := t.regs) hR hF
      have ha : readValue L g t 32 (.reg 464) = .ok (b32 (g % L.block / 32)) := by
        simp [readValue, readReg, h464, pure, Except.pure]
      obtain ⟨recv, ok, rfl, hu⟩ := site_shfl_idx (p := none) hc hc hm (by decide)
        (by rw [hp.block]) ha rfl (readBits_imm (n := 0) (by decide))
        (readBits_imm (n := 31) (by decide)) hf
      obtain rfl := Option.some.inj hu
      obtain ⟨x, rfl⟩ := hW.shfl hpc _ _ _ _ _ _ rfl
      refine inv_post hI hc hl h573 rfl hfl hk fun r tg h => ?_
      simp only [evTags, List.lookup] at h
      by_cases h1 : r = d
      · subst h1
        simp only [beq_self_eq_true, Option.some.injEq] at h
        subst h
        exact ⟨.bits 32 x, by simp [PTX.next, setReg], _, rfl⟩
      · simp [beq_false_of_ne h1] at h
  | mem a =>
    by_cases hks : a.kind = .store
    · obtain ⟨_, _, -, rfl⟩ := fires_st hks hf
      unfold PTX.afterStore
      split_ifs
      · exact inv_stay hI rfl hfl rfl
      · refine inv_post hI hc hl h573 rfl hfl (fun _ _ => rfl) fun r tg h => ?_
        simp [evTags, hks] at h
    simp only [hks, ↓reduceIte, Bool.and_eq_true] at hok
    obtain ⟨hL, hcond⟩ := hok
    simp only [loadOk, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hL
    obtain ⟨⟨⟨⟨⟨⟨hr, hsp⟩, hbase⟩, hkl⟩, hs⟩, hnc⟩, hds⟩ := hL
    obtain ⟨base, wb, hb⟩ : ∃ b w, a.addr.base = .reg b w := by
      revert hbase; cases a.addr.base <;> simp
    obtain ⟨d, hd⟩ : ∃ d, a.dsts = [some d] := by
      revert hds
      rcases a.dsts with _ | ⟨_ | d, _ | _⟩ <;> simp
    obtain ⟨acc, bs, rfl, rfl⟩ := load_fires hr hsp hb hkl hs hnc hf
    obtain ⟨v, hv, hsat⟩ := load_val hW rfl hcond
    have hregs : a.regs = [d] := by simp [MemAccess.regs, hd]
    rw [hregs] at hk ⊢
    have hu : afterLoad t [d] bs = { setReg t d v with pc := t.pc + 1, sub := 0, acc := [] } := by
      simp [afterLoad, hv, hacc, setRegs]
    rw [hu] at hk ⊢
    refine inv_post hI hc hl h573 rfl hfl hk fun r tg h => ?_
    simp only [evTags, hd] at h
    split at h
    · rename_i d' heq
      simp only [List.cons.injEq, Option.some.injEq, and_true] at heq
      subst heq
      simp only [List.lookup] at h
      by_cases h1 : r = d
      · subst h1
        simp only [beq_self_eq_true, Option.some.injEq] at h
        subst h
        exact ⟨v, by simp [setReg], hsat⟩
      · simp [beq_false_of_ne h1] at h
    · simp at h
  | _ => simp [evCls, hn] at hok


end

end PTX.Kernels.InklingRelDecode.Proof.Ref.PrologueStrict

end

end
