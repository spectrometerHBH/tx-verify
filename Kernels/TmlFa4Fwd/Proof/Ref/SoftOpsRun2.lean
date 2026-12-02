-- SPDX-License-Identifier: Apache-2.0
module

import Kernels.TmlFa4Fwd.Proof.Lib.CodeLookup

public import Kernels.TmlFa4Fwd.Proof.Ref.SoftOps
public import Kernels.TmlFa4Fwd.Assumptions.Transparency
public import Lemmas.Hw.Register.RegisterFrame
public import Lemmas.Hw.Isa.Rule
import Tactics.KernelRfl
public import Kernels.TmlFa4Fwd.Proof.Ref.Softmax
import Kernels.TmlFa4Fwd.Proof.Cert.Shard3
import Kernels.TmlFa4Fwd.Proof.Cert.Shard4
import Kernels.TmlFa4Fwd.Proof.Cert.Shard5
import Kernels.TmlFa4Fwd.Proof.Cert.Shard6
import Lemmas.V5.Cert.ShardLookup
import Lemmas.V5.SiteStep.Sync
import Tactics.PccClose
import Mathlib.Tactic.FinCases

public import Kernels.TmlFa4Fwd.Proof.Ref.SoftOpsRunBase

public section

/-! # The plain rounds' tracked registers (`TrkStep`)

The tracked-register steps of the plain round's sites whose successors need a data stretch: the
packs between the score loads (kept registers), the products, maximum and factor (`pcsPA`, after
the fourth load's wait), the exponent stretch (`pcsPB`, with its software `exp2` instances), the
unpacks before the P stores (`pcsPU*`), and the rescaled row sum (`pcsPE`) with the round-end
branch to the next plain round or to the final statistics. -/

namespace PTX.Kernels.TmlFa4Fwd.Proof.Softmax.Data
open PTX PTX.V5 PTX.V5.Core PTX.V5.Cert
open PTX.Kernels.TmlFa4Fwd.Proof.Softmax
open PTX.Kernels.TmlFa4Fwd.Proof.SoftOps
open PTX.Kernels.TmlFa4Fwd.Proof.Cert

noncomputable section
set_option maxRecDepth 8192

namespace RoundPlain

/-! ## Shard lookup -/

private def sAt (pc : Nat) : Option Instr :=
  if Shard6.basePc ≤ pc then CodeLookup.shard6Instr pc
  else if Shard5.basePc ≤ pc then CodeLookup.shard5Instr pc
  else if Shard4.basePc ≤ pc then CodeLookup.shard4Instr pc
  else CodeLookup.shard3Instr pc

private theorem sAt_kernel : ∀ pc ins, sAt pc = some ins → kernel.code[pc]? = some ins := by
  intro pc ins h
  unfold sAt at h
  split_ifs at h
  · exact shard_code Shard6.shardCode_ok ((CodeLookup.shard6Instr_eq pc) ▸ h)
  · exact shard_code Shard5.shardCode_ok ((CodeLookup.shard5Instr_eq pc) ▸ h)
  · exact shard_code Shard4.shardCode_ok ((CodeLookup.shard4Instr_eq pc) ▸ h)
  · exact shard_code Shard3.shardCode_ok ((CodeLookup.shard3Instr_eq pc) ▸ h)

/-- An event instruction at `pc` (decided on the shards). -/
private theorem evAt {pc : Nat}
    (h : (sAt pc).map (fun i => (i.guard.isNone, i.op.isLocal)) = some (true, false)) :
    ∃ op, kernel.code[pc]? = some ⟨none, op⟩ ∧ op.isLocal = false := by
  cases hs : sAt pc with
  | none => rw [hs] at h; cases h
  | some ins =>
    rw [hs] at h
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨gd, op⟩ := ins
    simp only [Option.isNone_iff_eq_none] at h
    obtain ⟨rfl, hl⟩ := h
    exact ⟨op, sAt_kernel _ _ hs, hl⟩

/-! ## Event continuations -/

private theorem tcTmpl_st_shape {L : Launch} {g ta : Nat} {ss : List Opnd} {sh : TcShape}
    {t : TState} :
    (∃ a vals, tcTmpl L g t (.tcSt ta ss sh) = .tc (.st a vals sh) (PTX.next t)) ∨
    ∃ f, tcTmpl L g t (.tcSt ta ss sh) = .ub f := by
  cases sh <;> simp only [tcTmpl, ofExec, bind, Except.bind, pure, Except.pure] <;>
    (split_ifs <;> try (exact .inr ⟨_, rfl⟩)) <;>
    (cases readBits L g t 32 (.reg ta) with
     | error _ => exact .inr ⟨_, rfl⟩
     | ok a =>
       dsimp only; split_ifs <;> try (exact .inr ⟨_, rfl⟩)
       cases ss.mapM (readValue L g t 32) with
       | error _ => exact .inr ⟨_, rfl⟩
       | ok vals => dsimp only; split_ifs <;> first | exact .inl ⟨_, _, rfl⟩ | exact .inr ⟨_, rfl⟩)

/-- A P store at a site without the delayed wait continues at the next instruction. -/
private theorem fires_tcSt_next {L : Launch} {g pc ta : Nat} {ss : List Opnd} {sh : TcShape}
    {t u : TState} {e : Event} (hd : Assumptions.delayedTmemSites.contains t.pc = false)
    (hf : Fires pc (eventTmpl Assumptions.all L g t (.tcSt ta ss sh)) e (some u)) :
    u = PTX.next t := by
  have hbody := tcTmpl_st_shape (L := L) (g := g) (ta := ta) (ss := ss) (sh := sh) (t := t)
  have hwf : Assumptions.all.any (·.tcStWaitLd t.pc) = false := by
    rw [Assumptions.all_tcStWaitLd, hd]
  simp only [eventTmpl, tcStTmpl, hwf, Bool.false_eq_true, ↓reduceIte] at hf
  rcases hbody with ⟨a, vals, h⟩ | ⟨f, h⟩
  · rw [h] at hf; exact Option.some.inj hf.2
  · rw [h] at hf; simp [Fires] at hf

private theorem fires_widen_ub {pc tpc : Nat} {f : Fault} {e : Event} {u : TState}
    (hf : Fires pc (widenMbarScope Assumptions.all tpc (.ub f)) e (some u)) : False := by
  unfold widenMbarScope at hf
  split_ifs at hf <;> (dsimp only [Fires] at hf; exact absurd hf.2 (by simp))

private theorem fires_mbarArrive_cont {L : Launch} {g pc base : Nat} {off : Int}
    {tx count : Opnd} {cl rel : Bool} {sc : MbarScope} {st : Option Nat}
    {t u : TState} {e : Event}
    (hf : Fires pc (eventTmpl Assumptions.all L g t
      (.mbarArrive base off tx count cl rel sc st)) e (some u)) :
    u = PTX.next (mbarStateDest t st) := by
  simp only [eventTmpl, tmaTmpl, bind, Except.bind, pure, Except.pure, ofExec] at hf
  cases cl <;> simp only [↓reduceIte, Bool.false_eq_true] at hf
  · cases h1 : mbarLoc L g t base off with
    | error f => rw [h1] at hf; exact (fires_widen_ub hf).elim
    | ok m =>
      rw [h1] at hf
      cases h2 : readBits L g t 32 tx with
      | error f => rw [h2] at hf; exact (fires_widen_ub hf).elim
      | ok bt =>
        rw [h2] at hf
        cases h3 : readBits L g t 32 count with
        | error f => rw [h3] at hf; exact (fires_widen_ub hf).elim
        | ok bc =>
          rw [h3] at hf; dsimp only at hf; unfold widenMbarScope at hf
          cases rel <;> cases sc <;> split_ifs at hf <;>
            (dsimp only [Fires] at hf; exact Option.some.inj hf.2)
  · cases h1 : mbarClusterLoc L g t base off with
    | error f => rw [h1] at hf; exact (fires_widen_ub hf).elim
    | ok m =>
      rw [h1] at hf
      cases h2 : readBits L g t 32 tx with
      | error f => rw [h2] at hf; exact (fires_widen_ub hf).elim
      | ok bt =>
        rw [h2] at hf
        cases h3 : readBits L g t 32 count with
        | error f => rw [h3] at hf; exact (fires_widen_ub hf).elim
        | ok bc =>
          rw [h3] at hf; dsimp only at hf; unfold widenMbarScope at hf
          cases rel <;> cases sc <;> split_ifs at hf <;>
            (dsimp only [Fires] at hf; exact Option.some.inj hf.2)

private theorem fires_mbarWait_cont {L : Launch} {g pc p base : Nat} {off : Int}
    {par : Opnd} {acq : Bool} {sc : MbarScope} {t u : TState} {e : Event}
    (hf : Fires pc (eventTmpl Assumptions.all L g t
      (.mbarWait p base off par acq sc)) e (some u)) :
    ∃ m q ok acq' sc', e = ⟨pc, .wait m q ok acq' sc'⟩ ∧
      u = PTX.next (setReg t p (.pred ok)) := by
  simp only [eventTmpl, tmaTmpl, bind, Except.bind, pure, Except.pure, ofExec] at hf
  cases h1 : mbarLoc L g t base off with
  | error f => rw [h1] at hf; exact (fires_widen_ub hf).elim
  | ok m =>
    rw [h1] at hf
    cases h2 : readBits L g t 32 par with
    | error f => rw [h2] at hf; exact (fires_widen_ub hf).elim
    | ok bv =>
      rw [h2] at hf; dsimp only at hf
      unfold widenMbarScope at hf
      cases acq <;> cases sc <;> split_ifs at hf <;>
        (dsimp only [Fires] at hf; obtain ⟨ok, he, hu⟩ := hf
         exact ⟨_, _, ok, _, _, he, Option.some.inj hu⟩)

private theorem fires_barArrive_cont {L : Launch} {g pc : Nat} {idOp nOp : Opnd} {al : Bool}
    {t u : TState} {e : Event}
    (hf : Fires pc (eventTmpl Assumptions.all L g t (.barArrive idOp nOp al)) e (some u)) :
    u = PTX.next t := by
  simp only [eventTmpl, barTmpl] at hf
  cases h1 : readBits L g t 32 idOp with
  | error f => rw [h1] at hf; dsimp only [Fires] at hf; exact absurd hf.2 (by simp)
  | ok id =>
    rw [h1] at hf; dsimp only at hf
    split_ifs at hf
    · dsimp only [Fires] at hf; exact absurd hf.2 (by simp)
    · cases h2 : readBits L g t 32 nOp with
      | error f => rw [h2] at hf; dsimp only [Fires] at hf; exact absurd hf.2 (by simp)
      | ok n =>
        rw [h2] at hf; dsimp only at hf
        split_ifs at hf
        · dsimp only [Fires] at hf; exact Option.some.inj hf.2
        · dsimp only [Fires] at hf; exact Option.some.inj hf.2
        · dsimp only [Fires] at hf; exact absurd hf.2 (by simp)

/-- The wait half of a score load (`sub = 1` at a waiting load) continues at the next
instruction. -/
private theorem fires_waitLd {L : Launch} {g pc ta : Nat} {ds : List Nat} {sh : TcShape}
    {t u : TState} {e : Event} (hw : Assumptions.all.any (·.tcLdWait t.pc) = true)
    (hs : t.sub ≠ 0)
    (hf : Fires pc (eventTmpl Assumptions.all L g t (.tcLd ds ta sh none)) e (some u)) :
    u = { PTX.next t with sub := 0 } := by
  simp only [eventTmpl, tcLdTmpl, hw, ↓reduceIte, hs] at hf
  exact Option.some.inj hf.2

/-! ## Tracked steps from stretches -/

/-- **A stretch to an event instruction** gives the successor's tracked registers. -/
private theorem trk_steps {p : Params} {L : Launch} {g : Nat} {d' : D} {u : TState}
    {pc stop : Nat} {dom dom' W : List Nat} {V V' : Nat → Value}
    (h : StepsTo L g pc stop dom V dom' W V')
    (hev : ∃ op, kernel.code[stop]? = some ⟨none, op⟩ ∧ op.isLocal = false)
    (hdom : (trk d'.site).all dom'.contains = true)
    (htbl : ∀ r ∈ trk d'.site, V' r = tbl p L g d'.site d'.v r)
    (hpc : u.pc = pc) (hsub : u.sub = 0) (hacc : u.acc = []) (hf : u.fault = none)
    (hd : ∀ r ∈ dom, u.regs r = some (V r)) :
    (∀ t', Relation.ReflTransGen (Tau kernel Assumptions.all L g) u t' →
      Stops kernel Assumptions.all L g t' → Trk p L g d' t') ∨
      Core.Machine.Dead (K := kernel) (A := Assumptions.all) (L := L) (g := g) u := by
  obtain ⟨op, hop, hl⟩ := hev
  exact h.data hop hl hpc hsub hacc hf hd (fun t' _ _ _ _ _ hdm r hr => by
    rw [← htbl r hr]
    exact hdm r (List.contains_iff_mem.mp (List.all_eq_true.mp hdom r hr)))

/-- A state at an event instruction has no local step. -/
private theorem rtg_stuck {L : Launch} {g : Nat} {u t' : TState} {op : Op}
    (hc : kernel.code[u.pc]? = some ⟨none, op⟩) (hl : op.isLocal = false)
    (hf : u.fault = none) (hr : Relation.ReflTransGen (Tau kernel Assumptions.all L g) u t') :
    t' = u := by
  rcases Relation.ReflTransGen.cases_head hr with rfl | ⟨x, hx, -⟩
  · rfl
  · exfalso
    unfold Tau out at hx
    simp [hf, hc, guardHolds, pure, Except.pure, hl] at hx

/-- **A tracked step without local steps**: the successor's tracked registers are tracked at
the source with the same values. -/
private theorem trk_stay {p : Params} {L : Launch} {g : Nat} {d d' : D} {t u : TState} {op : Op}
    (hc : kernel.code[u.pc]? = some ⟨none, op⟩) (hl : op.isLocal = false)
    (hf : u.fault = none) (hreg : ∀ r ∈ trk d.site, u.regs r = t.regs r) (ht : Trk p L g d t)
    (hsub : ∀ r ∈ trk d'.site,
      r ∈ trk d.site ∧ tbl p L g d'.site d'.v r = tbl p L g d.site d.v r) :
    ∀ t', Relation.ReflTransGen (Tau kernel Assumptions.all L g) u t' →
      Stops kernel Assumptions.all L g t' → Trk p L g d' t' := by
  intro t' hr _ r hr'
  rw [rtg_stuck hc hl hf hr, hreg r (hsub r hr').1, (hsub r hr').2]
  exact ht r (hsub r hr').1

theorem liftCtl_mk (d : D) (s : Site) :
    liftCtl d (Control.D.mk' s d.v.ctl) = D.mk' s d.v := rfl

/-- The invariant of a site that is no mid-step site. -/
private theorem inv_plain {s : Site} {v : V} {k : Fin 4} {acc : List Value}
    (hb : ∀ b c, s ≠ .bld b c) (hm : ∀ k acc, ¬ Control.midOk s k acc)
    (hi : Control.Inv (erase ⟨s, v, k, acc⟩)) : k = 0 ∧ acc = [] := by
  unfold Control.Inv erase at hi
  split at hi
  · rename_i b c h; exact absurd h (hb b c)
  · rcases hi with ⟨h1, h2, -⟩ | h
    · exact ⟨h1, h2⟩
    · exact absurd h (hm _ _)

/-! ## Decided chains (runs, software `exp2` instances, jumps) -/

/-- A chain of runs whose items need no value premise, software `exp2` instances and jumps,
decided. -/
@[expose] def okB (code : Nat → Option Instr) : Nat → List Nat → List Piece → Bool
  | _, _, [] => true
  | pc, dm, .run items :: ps => runOk code pc dm items && items.all reqFree && noFn items &&
      okB code (pc + items.length) (runDom dm items) ps
  | pc, dm, .sw m :: ps => swOk code pc dm m && okB code m.stop ((Piece.sw m).dom dm) ps
  | pc, dm, .jump tgt :: ps => jumpOk code pc tgt && okB code tgt dm ps
  | _, _, .br .. :: _ => false

/-- The software `exp2` matches of a chain. -/
@[expose] def SwM : Nat → List Piece → Prop
  | _, [] => True
  | pc, .run items :: ps => SwM (pc + items.length) ps
  | pc, .sw m :: ps => PTX.Assumption.cuteExp2.matchAt kernel pc = some m ∧ SwM m.stop ps
  | _, .jump tgt :: ps => SwM tgt ps
  | _, .br .. :: _ => True

private theorem chainOk_of {code : Nat → Option Instr} {L : Launch} {g : Nat} :
    ∀ (pc : Nat) (dm : List Nat) (V : Nat → Value) (ps : List Piece),
      okB code pc dm ps = true → SwM pc ps → ChainOk code L g pc dm V ps
  | _, _, _, [], _, _ => trivial
  | pc, dm, V, .run items :: ps, h, hm => by
    simp only [okB, Bool.and_eq_true] at h
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
    exact ⟨⟨h1, runReq_of_free V items h2, runFn_of_noFn pc items h3⟩,
      chainOk_of _ _ _ ps h4 hm⟩
  | pc, dm, V, .sw m :: ps, h, hm => by
    simp only [okB, Bool.and_eq_true] at h
    exact ⟨⟨h.1, hm.1⟩, chainOk_of _ _ _ ps h.2 hm.2⟩
  | pc, dm, V, .jump tgt :: ps, h, hm => by
    simp only [okB, Bool.and_eq_true] at h
    exact ⟨h.1, chainOk_of _ _ _ ps h.2 hm⟩
  | _, _, _, .br .. :: _, h, _ => by simp [okB] at h

/-! ## The packs between the score loads (`sldw c`, `c < 3`) -/

/-- The score-pair registers the packs of the plain loads write. -/
@[expose] def pairW : List Nat := (List.range 60).map (7431 + ·) ++ [8687, 8688, 8689, 8690]

/-- The sixteen packs after a load's wait. -/
@[expose] def packs : List Item := List.replicate 16 (.opq pairW)

private def trkW : List Nat := [7255, 7256, 7257]

private theorem packs_ok : ∀ c : Fin 3,
    runOk sAt ((Site.sldw ⟨c.val, by omega⟩).pc + 1) trkW packs = true ∧
      (Site.sldw ⟨c.val, by omega⟩).pc + 1 + packs.length =
        (Site.sld .plain ⟨c.val + 1, by omega⟩).pc ∧
      runDom trkW packs = trkW := by
  decide +kernel

private theorem ev_sld : ∀ c : Fin 4,
    ∃ op, kernel.code[(Site.sld .plain c).pc]? = some ⟨none, op⟩ ∧ op.isLocal = false := by
  intro c; fin_cases c <;> exact evAt (by decide +kernel)

private theorem runV_packs (V : Nat → Value) : runV V packs = V := rfl

private theorem tcLdWait_sldw (c : Fin 4) :
    Assumptions.all.any (·.tcLdWait (Site.sldw c).pc) = true := by
  rw [Assumptions.all_tcLdWait]
  fin_cases c <;> kernel_rfl

private def sldwInstr (c : Fin 4) : Instr :=
  match c.val with
  | 0 => Shard5.instr_tc_35 | 1 => Shard5.instr_tc_36 | 2 => Shard5.instr_tc_37
  | _ => Shard5.instr_tc_38

private theorem sldwInstr_code (c : Fin 4) :
    kernel.code[(Site.sldw c).pc]? = some (sldwInstr c) := by
  fin_cases c
  · exact Shard5.code_tc_35
  · exact Shard5.code_tc_36
  · exact Shard5.code_tc_37
  · exact Shard5.code_tc_38

private theorem sldwInstr_ld (c : Fin 4) :
    ∃ ds ta sh, sldwInstr c = ⟨none, .tcLd ds ta sh none⟩ := by
  fin_cases c <;> exact ⟨_, _, _, rfl⟩

/-! ## The products, maximum and factor (`sldw 3` to `stat true`, pcs 6731 to 6890) -/

/-- The items of `pcsPA`. -/
@[expose] def itPA : List Item :=
  match pcsPA with
  | [.run its] => its
  | _ => []

private theorem pcsPA_eq : pcsPA = [.run itPA] := rfl

private theorem okPA : runOk sAt 6731 (7257 :: domPA) itPA = true := by decide +kernel
private theorem noFnPA : noFn itPA = true := by decide +kernel
private theorem lenPA : 6731 + itPA.length = 6890 := by decide +kernel
private theorem domPA_trk :
    (trk (.stat true)).all (runDom (7257 :: domPA) itPA).contains = true := by
  decide +kernel

private theorem stepsPA {p : Params} {L : Launch} {g : Nat} (v : V) :
    StepsTo L g 6731 6890 (7257 :: domPA) (inP p L g v)
      (runDom (7257 :: domPA) itPA) (runW itPA) (vPA p L g v) := by
  have h := run_steps (L := L) (g := g) sAt_kernel itPA 6731 (7257 :: domPA) (inP p L g v)
    okPA (by kernel_rfl) (runFn_of_noFn _ _ noFnPA)
  rw [lenPA] at h
  exact h

private theorem memPA : ∀ r ∈ domPA, r ∈ plainPairs ∨ (5284 ≤ r ∧ r < 5316) ∨ r = 7133 ∨
    r = 7255 := by decide +kernel

private theorem pairs_idx : ∀ r ∈ plainPairs,
    plainPairs.idxOf r / 16 < 3 ∧
      rScorePair .plain ⟨plainPairs.idxOf r / 16 % 4, Nat.mod_lt _ (by decide)⟩
        ⟨plainPairs.idxOf r % 16, Nat.mod_lt _ (by decide)⟩ = r := by
  decide +kernel

private theorem n7133 : 7133 ∉ plainPairs := by decide +kernel
private theorem n7255 : 7255 ∉ plainPairs := by decide +kernel

private theorem loaded_reg : ∀ i : Fin 32, rLoaded 3 i = 5284 + i.val := by decide +kernel

private theorem loaded_notPair : ∀ i : Fin 32, (5284 + i.val) ∉ plainPairs := by
  decide +kernel

private theorem regs_PA : dstAt 6658 = 7133 ∧ dstAt 6659 = 8692 ∧ rNegScale = 1230 := by
  decide +kernel

private theorem inP_of {p : Params} {L : Launch} {g : Nat} {v : V} {t : TState}
    (hP : ScorePairsPrefix .plain v 3 t) (hL : LoadedChunk v 3 t)
    (h7133 : t.regs 7133 = some (w32 (paramW p.scaleLog2Bits)))
    (h7255 : t.regs 7255 = some v.m) (h7257 : t.regs 7257 = some v.l) :
    ∀ r ∈ 7257 :: domPA, t.regs r = some (inP p L g v r) := by
  intro r hr
  rcases List.mem_cons.mp hr with rfl | hr
  · rw [h7257]; rfl
  rcases memPA r hr with hm | ⟨h1, h2⟩ | rfl | rfl
  · obtain ⟨hi, hreg⟩ := pairs_idx r hm
    have h := hP ⟨plainPairs.idxOf r / 16 % 4, Nat.mod_lt _ (by decide)⟩
      (by show _ % 4 < 3; omega) ⟨plainPairs.idxOf r % 16, Nat.mod_lt _ (by decide)⟩
    rw [hreg] at h
    rw [h]
    unfold inP
    simp only [hm, ↓reduceIte]
    rfl
  · have h := hL ⟨r - 5284, by omega⟩
    rw [loaded_reg] at h
    simp only [show 5284 + (r - 5284) = r by omega] at h
    rw [h]
    have hn := loaded_notPair ⟨r - 5284, by omega⟩
    simp only [show 5284 + (r - 5284) = r by omega] at hn
    unfold inP
    simp [hn, h1, h2]
  · rw [h7133]; unfold inP; simp [n7133]
  · rw [h7255]; unfold inP; simp [n7255]

private theorem ev6890 : ∃ op, kernel.code[6890]? = some ⟨none, op⟩ ∧ op.isLocal = false :=
  evAt (by decide +kernel)

/-! ## The exponent stretch (`narr .plain` to `pst .plain 0`, pcs 6892 to 7416) -/

/-- The registers the exponent stretch starts from. -/
@[expose] def domNP : List Nat := 1230 :: 8692 :: trkSP

private theorem okPB : okB sAt 6892 domNP pcsPB = true := by decide +kernel

private theorem swPB : SwM 6892 pcsPB :=
  ⟨swMatch_7090, swMatch_7121, swMatch_7154, swMatch_7175, swMatch_7232, swMatch_7253,
    swMatch_7286, swMatch_7307, trivial⟩

private theorem stopPB : chainStop 6892 pcsPB = 7416 := by decide +kernel

private theorem domPB_trk :
    (trk (.pst .plain 0)).all (chainDom domNP pcsPB).contains = true := by decide +kernel

private theorem trkSP_ne : ∀ r ∈ trkSP, r ≠ 1230 ∧ r ≠ 8692 := by decide +kernel

private theorem ev7416 : ∃ op, kernel.code[7416]? = some ⟨none, op⟩ ∧ op.isLocal = false :=
  evAt (by decide +kernel)

/-! ## The P part (`pst .plain q`, `parr .plain`) -/

private theorem okU1 : okB sAt 7417 (trk (.pst .plain 0)) pcsPU1 = true := by decide +kernel
private theorem stopU1 : chainStop 7417 pcsPU1 = 7425 := by decide +kernel
private theorem domU1 :
    (trk (.pst .plain 1)).all (chainDom (trk (.pst .plain 0)) pcsPU1).contains = true := by
  decide +kernel
private theorem okU2 : okB sAt 7426 (trk (.pst .plain 1)) pcsPU2 = true := by decide +kernel
private theorem stopU2 : chainStop 7426 pcsPU2 = 7434 := by decide +kernel
private theorem domU2 :
    (trk (.pst .plain 2)).all (chainDom (trk (.pst .plain 1)) pcsPU2).contains = true := by
  decide +kernel
private theorem okU3 : okB sAt 7438 (trk (.parr .plain)) pcsPU3 = true := by decide +kernel
private theorem stopU3 : chainStop 7438 pcsPU3 = 7446 := by decide +kernel
private theorem domU3 :
    (trk (.pst .plain 3)).all (chainDom (trk (.parr .plain)) pcsPU3).contains = true := by
  decide +kernel

private theorem ev7425 : ∃ op, kernel.code[7425]? = some ⟨none, op⟩ ∧ op.isLocal = false :=
  evAt (by decide +kernel)
private theorem ev7434 : ∃ op, kernel.code[7434]? = some ⟨none, op⟩ ∧ op.isLocal = false :=
  evAt (by decide +kernel)
private theorem ev7435 : ∃ op, kernel.code[7435]? = some ⟨none, op⟩ ∧ op.isLocal = false :=
  evAt (by decide +kernel)
private theorem ev7446 : ∃ op, kernel.code[7446]? = some ⟨none, op⟩ ∧ op.isLocal = false :=
  evAt (by decide +kernel)
private theorem ev7447 : ∃ op, kernel.code[7447]? = some ⟨none, op⟩ ∧ op.isLocal = false :=
  evAt (by decide +kernel)

private theorem notDelayed : ∀ q : Fin 4,
    Assumptions.delayedTmemSites.contains (Site.pst .plain q).pc = false := by decide +kernel

private def pstInstr (q : Fin 4) : Instr :=
  match q.val with
  | 0 => Shard5.instr_tc_39 | 1 => Shard5.instr_tc_40 | 2 => Shard5.instr_tc_41
  | _ => Shard5.instr_tc_43

private theorem pstInstr_code (q : Fin 4) :
    kernel.code[(Site.pst .plain q).pc]? = some (pstInstr q) := by
  fin_cases q
  · exact Shard5.code_tc_39
  · exact Shard5.code_tc_40
  · exact Shard5.code_tc_41
  · exact Shard5.code_tc_43

private theorem pstInstr_st (q : Fin 4) :
    ∃ ta ss sh, pstInstr q = ⟨none, .tcSt ta ss sh⟩ := by
  fin_cases q <;> exact ⟨_, _, _, rfl⟩

private theorem n8850 : (trk (.parr .plain)).contains 8850 = false := by decide +kernel

/-! ## The round end (`pwend .plain`) -/

private theorem br7464 : sAt 7464 = some ⟨some (9886, false), .bra 7466 true⟩ := rfl
private theorem jmp7465 : sAt 7465 = some ⟨none, .bra 7463 true⟩ := rfl
private theorem br7604 : sAt 7604 = some ⟨some (651, false), .bra 6661 false⟩ := rfl
private theorem nsw : (7464 ∉ Assumptions.swExp2Sites) ∧ (7465 ∉ Assumptions.swExp2Sites) ∧
    (7604 ∉ Assumptions.swExp2Sites) := by decide +kernel

private theorem okPE : okB sAt 7466 (trk (.pwend .plain)) pcsPE = true := by decide +kernel
private theorem stopPE : chainStop 7466 pcsPE = 7604 := by decide +kernel
private theorem domPE_end : ∀ r ∈ trkW, r ∈ chainDom (trk (.pwend .plain)) pcsPE := by
  decide +kernel
private theorem n9886 : (trk (.pwend .plain)).contains 9886 = false := by decide +kernel

/-- The registers the round end's branches write. -/
@[expose] def endW : List Nat :=
  [7151, 652, 653, 5809, 5810, 5811, 5812, 5813, 5814, 644, 5176, 5177, 5178, 5179, 5180,
    5181, 5182, 5183, 5184, 5185, 1055, 5186, 5187, 5126]

/-- The fall-through of the round end (pcs 7605 to 7614, to the final statistics). -/
@[expose] def fallIt : List Item := List.replicate 9 (.opq endW)
/-- The taken side of the round end (pcs 6661 to 6676, to the next round's wait). -/
@[expose] def takeIt : List Item := List.replicate 15 (.opq endW)

private theorem okFall : runOk sAt 7605 trkW fallIt = true ∧ 7605 + fallIt.length = 7614 ∧
    runDom trkW fallIt = trkW := by decide +kernel
private theorem okTake : runOk sAt 6661 trkW takeIt = true ∧ 6661 + takeIt.length = 6676 ∧
    runDom trkW takeIt = trkW := by decide +kernel

private theorem ev7614 : ∃ op, kernel.code[7614]? = some ⟨none, op⟩ ∧ op.isLocal = false :=
  evAt (by decide +kernel)
private theorem ev6676 : ∃ op, kernel.code[6676]? = some ⟨none, op⟩ ∧ op.isLocal = false :=
  evAt (by decide +kernel)
private theorem ev7463 : ∃ op, kernel.code[7463]? = some ⟨none, op⟩ ∧ op.isLocal = false :=
  evAt (by decide +kernel)

/-- The maximum and its copy after the row sum are the round's maximum. -/
private theorem vE_7256 (p : Params) (L : Launch) (g : Nat) (v : V) :
    chainV (vP3 p L g v) pcsPE 7256 = vPA p L g v 7256 := by kernel_rfl
private theorem vE_7255 (p : Params) (L : Launch) (g : Nat) (v : V) :
    chainV (vP3 p L g v) pcsPE 7255 = vPA p L g v 7256 := by kernel_rfl

/-- **A guarded branch with an unknown guard** to two stretches with different stops. -/
private theorem branch2 {L : Launch} {g pc tgt p s1 s2 : Nat} {neg uni : Bool}
    {dom dom1 dom2 W1 W2 : List Nat} {V V1 V2 : Nat → Value}
    (hc : sAt pc = some ⟨some (p, neg), .bra tgt uni⟩) (hpc : pc ∉ Assumptions.swExp2Sites)
    (h1 : StepsTo L g (pc + 1) s1 dom V dom1 W1 V1) (h2 : StepsTo L g tgt s2 dom V dom2 W2 V2)
    (t : TState) (htp : t.pc = pc) (hsub : t.sub = 0) (hacc : t.acc = []) (hf : t.fault = none)
    (hd : ∀ r ∈ dom, t.regs r = some (V r)) :
    (∃ t', Relation.ReflTransGen (Tau kernel Assumptions.all L g) t t' ∧ t'.fault = none ∧
      ((t'.pc = s1 ∧ ∀ r ∈ dom1, t'.regs r = some (V1 r)) ∨
        (t'.pc = s2 ∧ ∀ r ∈ dom2, t'.regs r = some (V2 r)))) ∨
      Core.Machine.Dead (K := kernel) (A := Assumptions.all) (L := L) (g := g) t := by
  have hk := sAt_kernel pc _ hc
  subst htp
  cases hg : guardHolds t (some (p, neg)) with
  | error f =>
    exact .inr (Core.Machine.dead_of_ub (f := f) (by simp [out, hf, hk, hg]))
  | ok b =>
    cases b with
    | false =>
      have ht : Tau kernel Assumptions.all L g t (skip t) := by
        simp [Tau, out, hf, hk, hg]
      rcases h1 (skip t) rfl rfl rfl hf hd with ⟨t', hr, h1, -, -, h4, -, h6⟩ | hdead
      · exact .inl ⟨t', .head ht hr, h4, .inl ⟨h1, h6⟩⟩
      · obtain ⟨u, f, hu, ho⟩ := hdead
        exact .inr ⟨u, f, .head ht hu, ho⟩
    | true =>
      have ht : Tau kernel Assumptions.all L g t { t with pc := tgt } := by
        simp only [Tau, out, hf, hk, hg]
        simp [execA_core hpc (op := .bra tgt uni) rfl, V5.Cert.execLocal_bra, Op.isLocal, pure,
          Except.pure, hf]
      rcases h2 { t with pc := tgt } rfl hsub hacc hf hd with
        ⟨t', hr, h1, -, -, h4, -, h6⟩ | hdead
      · exact .inl ⟨t', .head ht hr, h4, .inr ⟨h1, h6⟩⟩
      · obtain ⟨u, f, hu, ho⟩ := hdead
        exact .inr ⟨u, f, .head ht hu, ho⟩

private theorem stops_at {L : Launch} {g : Nat} {t : TState} {pc : Nat}
    (hev : ∃ op, kernel.code[pc]? = some ⟨none, op⟩ ∧ op.isLocal = false) (hpc : t.pc = pc)
    (hf : t.fault = none) : Stops kernel Assumptions.all L g t := by
  obtain ⟨op, hop, hl⟩ := hev
  exact ⟨eventTmpl Assumptions.all L g t op,
    by simp [out, hf, hpc, hop, guardHolds, pure, Except.pure, hl]⟩

/-- The tracked registers of the state after a plain round. -/
private theorem trk_end {p : Params} {L : Launch} {g : Nat} {d' : D} {t : TState}
    {M Lv : Value} (hs : d'.site = .ws .plain ∨ d'.site = .fin 0) (hm : d'.v.m = M)
    (hl : d'.v.l = Lv) (h : ∀ r ∈ trkW, t.regs r = some (if r = 7257 then Lv else M)) :
    Trk p L g d' t := by
  intro r hr
  rcases d' with ⟨site, w, k, acc⟩
  simp only at hs hm hl hr ⊢
  subst hm hl
  rcases hs with rfl | rfl
  · exact h r hr
  · exact h r (by simp only [trk, List.mem_cons, List.mem_nil_iff, or_false] at hr
                  simp only [trkW, List.mem_cons, List.mem_nil_iff, or_false]; omega)

end RoundPlain

open RoundPlain

variable {p : Params} {L : Launch} {m : Mem0} {g : Nat}

/-! ## `sldw c` -/

theorem trkStep_sldw (_hp : Pre p L m) (_hg : g < L.threads) (_hw : g % L.block / 32 < 8)
    (c : Fin 4) (v : V) (k : Fin 4) (acc : List Value) :
    TrkStep p L g ⟨.sldw c, v, k, acc⟩ := by
  intro t e u d' ins hat hi hc hf hn
  have hk1 : k = 1 ∧ acc = [] := by
    have hi' : Control.Inv (erase ⟨.sldw c, v, k, acc⟩) := hi
    unfold Control.Inv erase at hi'
    revert hi'
    simp only [Site.first, Bool.false_eq_true, and_false, false_or, Control.midOk]
    exact id
  obtain ⟨rfl, rfl⟩ := hk1
  obtain rfl := Option.some.inj (hc.symm.trans (sldwInstr_code c))
  obtain ⟨ds, ta, sh, hI⟩ := sldwInstr_ld c
  rw [hI] at hf
  have hpc : t.pc = (Site.sldw c).pc := hat.1.1
  have hsub : t.sub = 1 := hat.1.2.2.1
  have hacc : t.acc = [] := hat.1.2.2.2.1
  obtain rfl := fires_waitLd (by rw [hpc]; exact tcLdWait_sldw c) (by omega) hf
  simp only [code, succ, dataTag, Control.succ, erase, ↓reduceIte, Option.map_some,
    Option.some.injEq] at hn
  subst hn
  have htrk := hat.2.2
  by_cases h3 : c.val = 3
  · -- the products, maximum and factor stretch
    simp only [h3, ↓reduceIte]
    rw [liftCtl_mk ⟨.sldw c, v, 1, []⟩]
    obtain ⟨hL, hP, -⟩ := hat.2.1
    have hc3 : c = 3 := Fin.ext h3
    subst hc3
    have hsr := hat.1.2.2.2.2.2
    simp only [Control.SiteRegs] at hsr
    obtain ⟨-, -, -, hpl⟩ := hsr
    obtain ⟨-, -, -, -, -, -, -, -, -, -, h6658, -⟩ := hpl
    rw [regs_PA.1] at h6658
    have h7255 : t.regs 7255 = some v.m := htrk 7255 (by simp [trk])
    have h7257 : t.regs 7257 = some v.l := htrk 7257 (by simp [trk])
    refine (trk_steps (d' := D.mk' (.stat true) v) (stepsPA (p := p) (L := L) (g := g) v)
      ev6890 domPA_trk (fun _ _ => rfl) (u := { PTX.next t with sub := 0 })
      (by simp only [PTX.next, hpc]; rfl) rfl (by simpa [PTX.next] using hacc)
      (by simpa [PTX.next] using hat.1.2.1) ?_).imp (fun h t' hr hs _ => h t' hr hs) id
    exact inP_of hP hL h6658 h7255 h7257
  · -- the packs between two loads
    have hc3 : c.val < 3 := by omega
    obtain ⟨hok, hlen, hdom⟩ := packs_ok ⟨c.val, hc3⟩
    have hcc : (⟨c.val, by omega⟩ : Fin 4) = c := rfl
    rw [hcc] at hok hlen
    have hst := run_steps (L := L) (g := g) sAt_kernel packs _ trkW (tbl p L g (.sldw c) v) hok
      (runReq_of_free _ _ (by decide +kernel)) (runFn_of_noFn _ _ (by decide +kernel))
    rw [hlen, hdom, runV_packs] at hst
    simp only [h3, ↓reduceIte]
    rw [liftCtl_mk ⟨.sldw c, v, 1, []⟩]
    refine (trk_steps (d' := D.mk' (.sld .plain (c + 1)) v) hst ?_ ?_ ?_
      (u := { PTX.next t with sub := 0 }) (by simp only [PTX.next, hpc]) rfl
      (by simpa [PTX.next] using hacc) (by simpa [PTX.next] using hat.1.2.1)
      (fun r hr => htrk r hr)).imp (fun h t' hr hs _ => h t' hr hs) id
    · exact ev_sld _
    · rfl
    · intro r _; rfl

/-! ## `narr .plain` -/

theorem trkStep_narr_plain (_hp : Pre p L m) (_hg : g < L.threads) (_hw : g % L.block / 32 < 8)
    (v : V) (k : Fin 4) (acc : List Value) :
    TrkStep p L g ⟨.narr .plain, v, k, acc⟩ := by
  intro t e u d' ins hat hi hc hf hn
  obtain rfl := Option.some.inj (hc.symm.trans Shard5.code_bar_10)
  obtain rfl := fires_barArrive_cont hf
  obtain ⟨rfl, rfl⟩ := inv_plain (s := .narr .plain) (v := v) (fun _ _ h => by cases h)
    (fun _ _ h => by simp [Control.midOk] at h) hi
  simp only [code, succ, dataTag, Control.succ, erase, Option.map_some,
    Option.some.injEq] at hn
  subst hn
  rw [liftCtl_mk ⟨.narr .plain, v, 0, []⟩]
  have hpc : t.pc = 6891 := hat.1.1
  have hsub : t.sub = 0 := hat.1.2.2.1
  have hacc : t.acc = [] := hat.1.2.2.2.1
  have hsr := hat.1.2.2.2.2.2
  simp only [Control.SiteRegs] at hsr
  obtain ⟨-, -, -, hpl⟩ := hsr
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, h6659, -⟩ := hpl
  rw [regs_PA.2.1] at h6659
  have h1230 : t.regs 1230 = some (negS p) := by
    have h := hat.2.1
    simp only [DataAt0] at h
    rw [regs_PA.2.2] at h
    exact h
  have htrk := hat.2.2
  let V0 : Nat → Value := fun r => if r = 1230 then negS p
    else if r = 8692 then
      joinValue (w32 (paramW p.scaleLog2Bits)) (w32 (paramW p.scaleLog2Bits))
    else vPA p L g v r
  have hst := chain_steps (L := L) (g := g) sAt_kernel pcsPB 6892 domNP V0
    (chainOk_of _ _ _ _ okPB swPB)
  rw [stopPB] at hst
  refine (trk_steps (d' := D.mk' (.pst .plain 0) v) hst ev7416 domPB_trk (fun _ _ => rfl)
    (u := PTX.next t) (by simp only [PTX.next, hpc]) hsub hacc hat.1.2.1 ?_).imp
    (fun h t' hr hs _ => h t' hr hs) id
  intro r hr
  simp only [domNP, List.mem_cons] at hr
  rcases hr with rfl | rfl | hr
  · simpa [V0, PTX.next] using h1230
  · simpa [V0, PTX.next] using h6659
  · obtain ⟨h1, h2⟩ := trkSP_ne r hr
    simp only [V0, h1, h2, ↓reduceIte, PTX.next]
    exact htrk r hr

/-! ## `pst .plain q` -/

theorem trkStep_pst_plain (_hp : Pre p L m) (_hg : g < L.threads) (_hw : g % L.block / 32 < 8)
    (q : Fin 4) (v : V) (k : Fin 4) (acc : List Value) :
    TrkStep p L g ⟨.pst .plain q, v, k, acc⟩ := by
  intro t e u d' ins hat hi hc hf hn
  obtain ⟨rfl, rfl⟩ := inv_plain (s := .pst .plain q) (v := v) (fun _ _ h => by cases h)
    (fun _ _ h => by simp [Control.midOk] at h) hi
  obtain rfl := Option.some.inj (hc.symm.trans (pstInstr_code q))
  obtain ⟨ta, ss, sh, hI⟩ := pstInstr_st q
  rw [hI] at hf
  have hpc : t.pc = (Site.pst .plain q).pc := hat.1.1
  have hsub : t.sub = 0 := hat.1.2.2.1
  have hacc : t.acc = [] := hat.1.2.2.2.1
  obtain rfl := fires_tcSt_next (by rw [hpc]; exact notDelayed q) hf
  simp only [code, succ, dataTag, Control.succ, erase, Option.map_some,
    Option.some.injEq] at hn
  subst hn
  have htrk := hat.2.2
  fin_cases q
  · simp only [pstNext]
    have hst := chain_steps (L := L) (g := g) sAt_kernel pcsPU1 7417 (trk (.pst .plain 0))
      (tbl p L g (.pst .plain 0) v) (chainOk_of _ _ _ _ okU1 trivial)
    rw [stopU1] at hst
    refine (trk_steps (d' := D.mk' (.pst .plain 1) v) hst ev7425 domU1 (fun _ _ => rfl)
      (u := PTX.next t) (by simp only [PTX.next, hpc]; rfl) hsub hacc hat.1.2.1
      htrk).imp (fun h t' hr hs _ => h t' hr hs) id
  · simp only [pstNext]
    have hst := chain_steps (L := L) (g := g) sAt_kernel pcsPU2 7426 (trk (.pst .plain 1))
      (tbl p L g (.pst .plain 1) v) (chainOk_of _ _ _ _ okU2 trivial)
    rw [stopU2] at hst
    refine (trk_steps (d' := D.mk' (.pst .plain 2) v) hst ev7434 domU2 (fun _ _ => rfl)
      (u := PTX.next t) (by simp only [PTX.next, hpc]; rfl) hsub hacc hat.1.2.1
      htrk).imp (fun h t' hr hs _ => h t' hr hs) id
  · simp only [pstNext]
    obtain ⟨op, hop, hl⟩ := ev7435
    exact .inl fun t' hr hs _ => trk_stay (u := PTX.next t) (t := t)
      (d := ⟨.pst .plain 2, v, 0, []⟩) (d' := D.mk' (.pwst .plain 0) v)
      (by simp only [PTX.next, hpc]; exact hop) hl hat.1.2.1 (fun _ _ => rfl) htrk
      (fun r hr => ⟨List.mem_append_left _ hr, rfl⟩) t' hr hs
  · simp only [pstNext]
    obtain ⟨op, hop, hl⟩ := ev7447
    exact .inl fun t' hr hs _ => trk_stay (u := PTX.next t) (t := t)
      (d := ⟨.pst .plain 3, v, 0, []⟩) (d' := D.mk' (.pwst .plain 1) v)
      (by simp only [PTX.next, hpc]; exact hop) hl hat.1.2.1 (fun _ _ => rfl) htrk
      (fun r hr => ⟨List.mem_append_left _ hr, rfl⟩) t' hr hs

/-! ## `parr .plain` -/

theorem trkStep_parr_plain (_hp : Pre p L m) (_hg : g < L.threads) (_hw : g % L.block / 32 < 8)
    (v : V) (k : Fin 4) (acc : List Value) :
    TrkStep p L g ⟨.parr .plain, v, k, acc⟩ := by
  intro t e u d' ins hat hi hc hf hn
  obtain ⟨rfl, rfl⟩ := inv_plain (s := .parr .plain) (v := v) (fun _ _ h => by cases h)
    (fun _ _ h => by simp [Control.midOk] at h) hi
  obtain rfl := Option.some.inj (hc.symm.trans Shard5.code_mbarArrive_16)
  obtain rfl := fires_mbarArrive_cont hf
  simp only [code, succ, dataTag, Control.succ, erase, Option.map_some,
    Option.some.injEq] at hn
  subst hn
  rw [liftCtl_mk ⟨.parr .plain, v, 0, []⟩]
  have hpc : t.pc = 7437 := hat.1.1
  have hsub : t.sub = 0 := hat.1.2.2.1
  have hacc : t.acc = [] := hat.1.2.2.2.1
  have htrk := hat.2.2
  have hst := chain_steps (L := L) (g := g) sAt_kernel pcsPU3 7438 (trk (.parr .plain))
    (tbl p L g (.parr .plain) v) (chainOk_of _ _ _ _ okU3 trivial)
  rw [stopU3] at hst
  refine (trk_steps (d' := D.mk' (.pst .plain 3) v) hst ev7446 domU3 (fun _ _ => rfl)
    (u := PTX.next (mbarStateDest t (some 8850))) (by simp [PTX.next, mbarStateDest, hpc])
    (by simpa [PTX.next, mbarStateDest] using hsub)
    (by simpa [PTX.next, mbarStateDest] using hacc)
    (by simpa [PTX.next, mbarStateDest] using hat.1.2.1) ?_).imp
    (fun h t' hr hs _ => h t' hr hs) id
  intro r hr
  have hne : r ≠ 8850 := by
    rintro rfl; have h := n8850; rw [List.contains_iff_mem.mpr hr] at h; cases h
  simp only [PTX.next, mbarStateDest, Function.update_of_ne hne]
  exact htrk r hr

/-! ## `pwend .plain` -/

theorem trkStep_pwend_plain (_hp : Pre p L m) (_hg : g < L.threads) (_hw : g % L.block / 32 < 8)
    (v : V) (k : Fin 4) (acc : List Value) :
    TrkStep p L g ⟨.pwend .plain, v, k, acc⟩ := by
  intro t e u d' ins hat hi hc hf hn
  obtain ⟨rfl, rfl⟩ := inv_plain (s := .pwend .plain) (v := v) (fun _ _ h => by cases h)
    (fun _ _ h => by simp [Control.midOk] at h) hi
  obtain rfl := Option.some.inj (hc.symm.trans Shard5.code_mbarWait_41)
  obtain ⟨mb, q, ok, acq', sc', rfl, rfl⟩ := fires_mbarWait_cont hf
  simp only [code, succ, dataTag, Option.some.injEq] at hn
  subst hn
  have hpc : t.pc = 7463 := hat.1.1
  have hsub : t.sub = 0 := hat.1.2.2.1
  have hacc : t.acc = [] := hat.1.2.2.2.1
  have htrk := hat.2.2
  have hcode := fun pc ins (h : sAt pc = some ins) => sAt_kernel pc ins h
  let V0 : Nat → Value := fun r => if r = 9886 then .pred ok else vP3 p L g v r
  have hd0 : ∀ r ∈ 9886 :: trk (.pwend .plain),
      (PTX.next (setReg t 9886 (.pred ok))).regs r = some (V0 r) := by
    intro r hr
    rcases List.mem_cons.mp hr with rfl | hr
    · simp [PTX.next, setReg, V0]
    · have hne : r ≠ 9886 := by
        rintro rfl; have h := n9886; rw [List.contains_iff_mem.mpr hr] at h; cases h
      simp only [PTX.next, setReg, Function.update_of_ne hne, V0, hne, ↓reduceIte]
      exact htrk r hr
  have hupc : (PTX.next (setReg t 9886 (.pred ok))).pc = 7464 := by
    simp [PTX.next, setReg, hpc]
  have husub : (PTX.next (setReg t 9886 (.pred ok))).sub = 0 := by
    simpa [PTX.next, setReg] using hsub
  have huacc : (PTX.next (setReg t 9886 (.pred ok))).acc = [] := by
    simpa [PTX.next, setReg] using hacc
  have huf : (PTX.next (setReg t 9886 (.pred ok))).fault = none := by
    simpa [PTX.next, setReg] using hat.1.2.1
  cases ok
  · -- the wait failed: back to the wait
    simp only [Bool.false_eq_true, ↓reduceIte]
    have h1 : StepsTo L g 7464 7465 (9886 :: trk (.pwend .plain)) V0
        (9886 :: trk (.pwend .plain)) [] V0 :=
      br_steps (taken := false) hcode br7464 nsw.1 List.mem_cons_self (by simp [V0])
    have h2 : StepsTo L g 7465 7463 (9886 :: trk (.pwend .plain)) V0
        (9886 :: trk (.pwend .plain)) [] V0 := jump_steps hcode jmp7465 nsw.2.1
    refine (trk_steps (d' := ⟨.pwend .plain, v, 0, []⟩) (h1.comp h2) ev7463 ?_ ?_ hupc husub
      huacc huf hd0).imp (fun h t' hr hs _ => h t' hr hs) id
    · show (trk (.pwend .plain)).all (9886 :: trk (.pwend .plain)).contains = true
      decide +kernel
    · intro r hr
      have hne : r ≠ 9886 := by
        rintro rfl; have h := n9886; rw [List.contains_iff_mem.mpr hr] at h; cases h
      simp only [V0, hne, ↓reduceIte]; rfl
  · -- the wait succeeded: the row sum, then the next round or the final statistics
    simp only [↓reduceIte]
    have h1 : StepsTo L g 7464 7466 (9886 :: trk (.pwend .plain)) V0
        (9886 :: trk (.pwend .plain)) [] V0 :=
      br_steps (taken := true) hcode br7464 nsw.1 List.mem_cons_self (by simp [V0])
    have h2 := ((chain_steps (L := L) (g := g) sAt_kernel pcsPE 7466 (trk (.pwend .plain))
      (vP3 p L g v) (chainOk_of _ _ _ _ okPE trivial)).congr (V₀ := V0) (fun r hr => by
        have hne : r ≠ 9886 := by
          rintro rfl; have h := n9886; rw [List.contains_iff_mem.mpr hr] at h; cases h
        simp only [V0, hne, ↓reduceIte])).of_dom (dom₀ := 9886 :: trk (.pwend .plain))
      (fun r hr => List.mem_cons_of_mem _ hr)
    rw [stopPE] at h2
    let Ve : Nat → Value := fun r => if r = 7257 then vPE p L g v 7257 else vPA p L g v 7256
    have hst := (h1.comp h2).weaken (dom'' := trkW) (V'' := Ve) (W' := [] ++ chainW pcsPE)
      (fun r hr => ⟨domPE_end r hr, by
        simp only [trkW, List.mem_cons, List.mem_nil_iff, or_false] at hr
        rcases hr with rfl | rfl | rfl
        · exact vE_7255 p L g v
        · exact vE_7256 p L g v
        · rfl⟩) (fun _ h => h)
    have hfall := run_steps (L := L) (g := g) sAt_kernel fallIt 7605 trkW Ve okFall.1
      (runReq_of_free _ _ (by decide +kernel)) (runFn_of_noFn _ _ (by decide +kernel))
    rw [okFall.2.1, okFall.2.2] at hfall
    have htake := run_steps (L := L) (g := g) sAt_kernel takeIt 6661 trkW Ve okTake.1
      (runReq_of_free _ _ (by decide +kernel)) (runFn_of_noFn _ _ (by decide +kernel))
    rw [okTake.2.1, okTake.2.2] at htake
    have hsite : (afterRound p L g ⟨.pwend .plain, v, 0, []⟩ .plain).site = .ws .plain ∨
        (afterRound p L g ⟨.pwend .plain, v, 0, []⟩ .plain).site = .fin 0 := by
      simp only [afterRound, Control.afterRound, Control.afterPlain, liftCtl, Control.D.ite]
      split <;> simp
    rcases hst _ hupc husub huacc huf hd0 with ⟨t1, hr1, hpc1, hsub1, hacc1, hf1, -, hd1⟩ | hdd
    · rcases branch2 br7604 nsw.2.2 hfall htake t1 hpc1 hsub1 hacc1 hf1 hd1 with
        ⟨t2, hr2, hf2, hcase⟩ | hdd
      · refine .inl fun t' hr' hs' _ => ?_
        have hs2 : Stops kernel Assumptions.all L g t2 := by
          rcases hcase with ⟨h, -⟩ | ⟨h, -⟩
          · exact stops_at ev7614 h hf2
          · exact stops_at ev6676 h hf2
        obtain rfl := stop_unique hr' (hr1.trans hr2) hs' hs2
        refine trk_end hsite rfl rfl fun r hr => ?_
        rcases hcase with ⟨-, h⟩ | ⟨-, h⟩
        · exact h r hr
        · exact h r hr
      · obtain ⟨w, f, hw, ho⟩ := hdd
        exact .inr ⟨w, f, hr1.trans hw, ho⟩
    · exact .inr hdd

end
end PTX.Kernels.TmlFa4Fwd.Proof.Softmax.Data
