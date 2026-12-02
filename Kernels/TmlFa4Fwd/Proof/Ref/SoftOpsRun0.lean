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

/-! # The first softmax round's tracked registers (`TrkStep`) -/

namespace PTX.Kernels.TmlFa4Fwd.Proof.Softmax.Data
open PTX PTX.V5 PTX.V5.Core PTX.V5.Cert
open PTX.Kernels.TmlFa4Fwd.Proof.SoftOps
open PTX.Kernels.TmlFa4Fwd.Proof.Cert PTX.Kernels.TmlFa4Fwd.Proof.Arith32

noncomputable section
set_option maxRecDepth 8192

namespace RoundFirst

/-! ## Shard lookup -/

private def sAtX (pc : Nat) : Option Instr :=
  if Shard6.basePc ≤ pc then CodeLookup.shard6Instr pc
  else if Shard5.basePc ≤ pc then CodeLookup.shard5Instr pc
  else if Shard4.basePc ≤ pc then CodeLookup.shard4Instr pc
  else CodeLookup.shard3Instr pc

private theorem sAtX_kernel : ∀ pc ins, sAtX pc = some ins → kernel.code[pc]? = some ins := by
  intro pc ins h
  unfold sAtX at h
  split_ifs at h
  · exact shard_code Shard6.shardCode_ok ((CodeLookup.shard6Instr_eq pc) ▸ h)
  · exact shard_code Shard5.shardCode_ok ((CodeLookup.shard5Instr_eq pc) ▸ h)
  · exact shard_code Shard4.shardCode_ok ((CodeLookup.shard4Instr_eq pc) ▸ h)
  · exact shard_code Shard3.shardCode_ok ((CodeLookup.shard3Instr_eq pc) ▸ h)

/-! ## Event continuations -/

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
       | ok vals =>
         dsimp only; split_ifs <;> first | exact .inl ⟨_, _, rfl⟩ | exact .inr ⟨_, rfl⟩)

private theorem fires_tcSt_cont {L : Launch} {g pc ta : Nat} {ss : List Opnd} {sh : TcShape}
    {t u : TState} {e : Event}
    (hf : Fires pc (eventTmpl Assumptions.all L g t (.tcSt ta ss sh)) e (some u)) :
    if Assumptions.all.any (·.tcStWaitLd t.pc) && t.sub == 0 then
      e = ⟨pc, .tc .waitLd⟩ ∧ u = { t with sub := 1 }
    else
      (∃ a vals, e = ⟨pc, .tc (.st a vals sh)⟩) ∧
        u = (if Assumptions.all.any (·.tcStWaitLd t.pc) then { PTX.next t with sub := 0 }
             else PTX.next t) := by
  have hbody := tcTmpl_st_shape (L := L) (g := g) (ta := ta) (ss := ss) (sh := sh) (t := t)
  simp only [eventTmpl, tcStTmpl] at hf
  split at hf
  · rename_i hwt
    split at hf
    · rename_i hsub0
      simp only [hwt, hsub0, beq_self_eq_true, Bool.and_self, ↓reduceIte] at hf ⊢
      by_cases hb : L.block % 32 = 0
      · simp only [hb, ↓reduceIte, Fires] at hf; exact ⟨hf.1, Option.some.inj hf.2⟩
      · simp only [hb, ↓reduceIte, Fires] at hf; exact absurd hf.2 (by simp)
    · rename_i hsubne
      have hbeq : (t.sub == 0) = false := beq_false_of_ne hsubne
      simp only [hwt, hbeq, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
      have hbody' := tcTmpl_st_shape (L := L) (g := g) (ta := ta) (ss := ss) (sh := sh)
        (t := { t with sub := 0 })
      rcases hbody' with ⟨a, vals, h⟩ | ⟨f, h⟩
      · rw [h] at hf
        exact ⟨⟨a, vals, hf.1⟩, by simpa [hwt, PTX.next] using Option.some.inj hf.2⟩
      · rw [h] at hf; simp [Fires] at hf
  · rename_i hwn
    have hwf : Assumptions.all.any (·.tcStWaitLd t.pc) = false := Bool.eq_false_iff.mpr hwn
    simp only [hwf, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    rcases hbody with ⟨a, vals, h⟩ | ⟨f, h⟩
    · rw [h] at hf; exact ⟨⟨a, vals, hf.1⟩, Option.some.inj hf.2⟩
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

private theorem fires_barSyncN_cont {L : Launch} {g pc : Nat} {idOp nOp : Opnd} {al : Bool}
    {t u : TState} {e : Event}
    (hf : Fires pc (eventTmpl Assumptions.all L g t (.barSyncN idOp nOp al)) e (some u)) :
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

/-! ## Decided chains -/

/-- A chain of runs whose items need no value premise, and jumps, decided. -/
@[expose] def plainOkB (code : Nat → Option Instr) : Nat → List Nat → List Piece → Bool
  | _, _, [] => true
  | pc, dm, .run items :: ps => runOk code pc dm items && items.all reqFree && noFn items &&
      plainOkB code (pc + items.length) (runDom dm items) ps
  | pc, dm, .jump tgt :: ps => jumpOk code pc tgt && plainOkB code tgt dm ps
  | _, _, _ => false

theorem chainOk_of_plain {code : Nat → Option Instr} {L : Launch} {g : Nat} :
    ∀ (pc : Nat) (dm : List Nat) (V : Nat → Value) (ps : List Piece),
      plainOkB code pc dm ps = true → ChainOk code L g pc dm V ps
  | _, _, _, [], _ => trivial
  | pc, dm, V, .run items :: ps, h => by
    simp only [plainOkB, Bool.and_eq_true] at h
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
    exact ⟨⟨h1, runReq_of_free V items h2, runFn_of_noFn pc items h3⟩,
      chainOk_of_plain _ _ _ ps h4⟩
  | pc, dm, V, .jump tgt :: ps, h => by
    simp only [plainOkB, Bool.and_eq_true] at h
    exact ⟨h.1, chainOk_of_plain _ _ _ ps h.2⟩
  | _, _, _, .sw _ :: _, h => by simp [plainOkB] at h
  | _, _, _, .br .. :: _, h => by simp [plainOkB] at h

/-! ## Generic tracked steps -/

/-- A state at an event instruction has no local step. -/
theorem rtg_stuck {L : Launch} {g : Nat} {u t' : TState} {op : Op}
    (hc : kernel.code[u.pc]? = some ⟨none, op⟩) (hl : op.isLocal = false)
    (hf : u.fault = none) (hr : Relation.ReflTransGen (Tau kernel Assumptions.all L g) u t') :
    t' = u := by
  rcases Relation.ReflTransGen.cases_head hr with rfl | ⟨x, hx, -⟩
  · rfl
  · exfalso
    unfold Tau out at hx
    simp [hf, hc, guardHolds, pure, Except.pure, hl] at hx

/-- An event instruction at `pc` (decided on the shards). -/
private theorem evAt {pc : Nat}
    (h : (sAtX pc).map (fun i => (i.guard.isNone, i.op.isLocal)) = some (true, false)) :
    ∃ op, kernel.code[pc]? = some ⟨none, op⟩ ∧ op.isLocal = false := by
  cases hs : sAtX pc with
  | none => rw [hs] at h; cases h
  | some ins =>
    rw [hs] at h
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨gd, op⟩ := ins
    simp only [Option.isNone_iff_eq_none] at h
    obtain ⟨rfl, hl⟩ := h
    exact ⟨op, sAtX_kernel _ _ hs, hl⟩

/-- **A tracked step without local steps**: the successor's tracked registers are tracked at
the source with the same values, and the post-event state is at an event instruction. -/
theorem trk_stay {p : Params} {L : Launch} {g : Nat} {d d' : D} {t u : TState} {op : Op}
    (hc : kernel.code[u.pc]? = some ⟨none, op⟩) (hl : op.isLocal = false)
    (hf : u.fault = none) (hreg : u.regs = t.regs) (ht : Trk p L g d t)
    (hsub : ∀ r ∈ trk d'.site,
      r ∈ trk d.site ∧ tbl p L g d'.site d'.v r = tbl p L g d.site d.v r) :
    ∀ t', Relation.ReflTransGen (Tau kernel Assumptions.all L g) u t' →
      Stops kernel Assumptions.all L g t' → Trk p L g d' t' := by
  intro t' hr _ r hr'
  rw [rtg_stuck hc hl hf hr, hreg, (hsub r hr').2]
  exact ht r (hsub r hr').1

/-- **A tracked step along a decided chain** from the source's tracked registers. -/
private theorem trk_chain {p : Params} {L : Launch} {g : Nat} {d d' : D} {u : TState}
    {pc stop : Nat}
    {ps : List Piece} (hok : plainOkB sAtX pc (trk d.site) ps = true)
    (hstop : chainStop pc ps = stop)
    (hev : ∃ op, kernel.code[stop]? = some ⟨none, op⟩ ∧ op.isLocal = false)
    (hdom : (trk d'.site).all (chainDom (trk d.site) ps).contains = true)
    (htbl : ∀ r, tbl p L g d'.site d'.v r = chainV (tbl p L g d.site d.v) ps r)
    (hpc : u.pc = pc) (hsub : u.sub = 0) (hacc : u.acc = []) (hf : u.fault = none)
    (hd : ∀ r ∈ trk d.site, u.regs r = some (tbl p L g d.site d.v r)) :
    (∀ t', Relation.ReflTransGen (Tau kernel Assumptions.all L g) u t' →
      Stops kernel Assumptions.all L g t' → Trk p L g d' t') ∨
      Core.Machine.Dead (K := kernel) (A := Assumptions.all) (L := L) (g := g) u := by
  have hst := chain_steps (L := L) (g := g) sAtX_kernel ps pc (trk d.site)
    (tbl p L g d.site d.v) (chainOk_of_plain _ _ _ _ hok)
  rw [hstop] at hst
  obtain ⟨op, hop, hloc⟩ := hev
  exact hst.data hop hloc hpc hsub hacc hf hd (P := Trk p L g d')
    (fun t' _ _ _ _ _ hdm r hr => by
      rw [htbl]; exact hdm r (List.contains_iff_mem.mp (List.all_eq_true.mp hdom r hr)))

/-! ## The exponent stretch (`narr .first` to `pst .first 0`) -/

/-- The registers the exponent stretch starts from. -/
@[expose] def domNF : List Nat := trkNF ++ [7132]

private theorem fb_ok : plainOkB sAtX 4398 domNF pcsFB = true := by decide +kernel

private theorem fb_stop : chainStop 4398 pcsFB = 4826 := by decide +kernel

private theorem fb_dom : (trk (.pst .first 0)).all (chainDom domNF pcsFB).contains = true := by
  decide +kernel

private theorem nf_1230 : (trkNF.contains 1230) = false := by decide +kernel

private theorem dst3592 : dstAt 3592 = 7132 := by decide +kernel

private theorem vFA_7132 (p : Params) (L : Launch) (g : Nat) (v : V) :
    vFA p L g v 7132 = w32 (paramW p.scaleLog2Bits) := by kernel_rfl

private theorem ev4826 :
    ∃ op, kernel.code[4826]? = some ⟨none, op⟩ ∧ op.isLocal = false := by
  have h : (sAtX 4826).map (fun i => (i.guard.isNone, i.op.isLocal)) = some (true, false) := by
    decide +kernel
  cases hs : sAtX 4826 with
  | none => rw [hs] at h; cases h
  | some ins =>
    rw [hs] at h
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨gd, op⟩ := ins
    simp only [Option.isNone_iff_eq_none] at h
    obtain ⟨rfl, hl⟩ := h
    exact ⟨op, sAtX_kernel _ _ hs, hl⟩

/-- **`narr .first`**: the exponent stretch `FB` to the first P store. -/
theorem trkStep_narrF {p : Params} {L : Launch} {g : Nat} (v : V) (k : Fin 4)
    (acc : List Value) : TrkStep p L g ⟨.narr .first, v, k, acc⟩ := by
  intro t e u d' ins hat hi hc hf hn
  obtain rfl := Option.some.inj (hc.symm.trans Shard4.code_bar_5)
  obtain rfl := fires_barArrive_cont hf
  simp only [code, succ, dataTag, Control.succ, erase, Option.map_some, Option.some.injEq] at hn
  subst hn
  have hpc : t.pc = 4397 := hat.1.1
  rcases hi with ⟨hk, hacc0, -⟩ | hmid
  swap; · simp [Control.midOk, erase] at hmid
  have hsub : t.sub = 0 := by rw [hat.1.2.2.1]; simp only [erase] at hk ⊢; rw [hk]; rfl
  have hacc : t.acc = [] := by rw [hat.1.2.2.2.1]; exact hacc0
  have hsr := hat.1.2.2.2.2.2
  simp only [Control.SiteRegs] at hsr
  obtain ⟨-, -, -, hti, -⟩ := hsr
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, h3592⟩ := hti
  have h7132 : t.regs 7132 = some (w32 (paramW p.scaleLog2Bits)) := by
    rw [← dst3592]; exact h3592 (by show 3592 < 4397; decide)
  have htrk := hat.2.2
  let V : Nat → Value := fun r => if r = 1230 then negS p else vFA p L g v r
  have hd : ∀ r ∈ domNF, (PTX.next t).regs r = some (V r) := by
    intro r hr
    simp only [domNF, List.mem_append, List.mem_singleton] at hr
    rcases hr with hr | rfl
    · have h1 : r ≠ 1230 := fun h => by
        subst h; have h2 := List.contains_iff_mem.mpr hr; rw [nf_1230] at h2; cases h2
      simp only [V, h1, ↓reduceIte]
      exact htrk r hr
    · simp only [V, show (7132 : Nat) ≠ 1230 by decide, ↓reduceIte, vFA_7132]
      exact h7132
  have hst := chain_steps (L := L) (g := g) sAtX_kernel pcsFB 4398 domNF V
    (chainOk_of_plain _ _ _ _ fb_ok)
  rw [fb_stop] at hst
  obtain ⟨op, hop, hloc⟩ := ev4826
  rcases hst.data (u := PTX.next t) hop hloc (show t.pc + 1 = 4398 by omega) hsub hacc
    hat.1.2.1 hd
    (P := Trk p L g ⟨.pst .first 0, v, 0, []⟩)
    (fun t' _ _ _ _ _ hdom r hr => hdom r (List.contains_iff_mem.mp
      (List.all_eq_true.mp fb_dom r hr))) with h | h
  · exact .inl fun t' hr hs _ => h t' hr hs
  · exact .inr h

/-! ## The P part of the first round -/

private theorem hook (pc : Nat) :
    Assumptions.all.any (·.tcStWaitLd pc) = Assumptions.delayedTmemSites.contains pc :=
  Assumptions.all_tcStWaitLd pc

private theorem fu1_ok : plainOkB sAtX 4827 (trk (.pst .first 0)) pcsFU1 = true := by
  decide +kernel
private theorem fu1_stop : chainStop 4827 pcsFU1 = 4835 := by decide +kernel
private theorem fu1_dom :
    (trk (.pst .first 1)).all (chainDom (trk (.pst .first 0)) pcsFU1).contains = true := by
  decide +kernel
private theorem fu2_ok : plainOkB sAtX 4836 (trk (.pst .first 1)) pcsFU2 = true := by
  decide +kernel
private theorem fu2_stop : chainStop 4836 pcsFU2 = 4844 := by decide +kernel
private theorem fu2_dom :
    (trk (.pst .first 2)).all (chainDom (trk (.pst .first 1)) pcsFU2).contains = true := by
  decide +kernel
private theorem fu3_ok : plainOkB sAtX 4848 (trk (.parr .first)) pcsFU3 = true := by
  decide +kernel
private theorem fu3_stop : chainStop 4848 pcsFU3 = 4856 := by decide +kernel
private theorem fu3_dom :
    (trk (.pst .first 3)).all (chainDom (trk (.parr .first)) pcsFU3).contains = true := by
  decide +kernel
private theorem ev4835 :
    ∃ op, kernel.code[4835]? = some ⟨none, op⟩ ∧ op.isLocal = false :=
  evAt (by decide +kernel)
private theorem ev4844 :
    ∃ op, kernel.code[4844]? = some ⟨none, op⟩ ∧ op.isLocal = false :=
  evAt (by decide +kernel)
private theorem ev4845 :
    ∃ op, kernel.code[4845]? = some ⟨none, op⟩ ∧ op.isLocal = false :=
  evAt (by decide +kernel)
private theorem ev4856 :
    ∃ op, kernel.code[4856]? = some ⟨none, op⟩ ∧ op.isLocal = false :=
  evAt (by decide +kernel)
private theorem ev4857 :
    ∃ op, kernel.code[4857]? = some ⟨none, op⟩ ∧ op.isLocal = false :=
  evAt (by decide +kernel)
private theorem hk4826 : Assumptions.delayedTmemSites.contains 4826 = true := by decide +kernel
private theorem hk4835 : Assumptions.delayedTmemSites.contains 4835 = false := by decide +kernel
private theorem hk4844 : Assumptions.delayedTmemSites.contains 4844 = false := by decide +kernel
private theorem hk4856 : Assumptions.delayedTmemSites.contains 4856 = false := by decide +kernel

theorem liftCtl_mk (d : D) (s : Site) :
    liftCtl d (Control.D.mk' s d.v.ctl) = D.mk' s d.v := rfl

private theorem tbl_F1 {p : Params} {L : Launch} {g : Nat} (w : V) (r : Nat) :
    tbl p L g (.pst .first 1) w r = chainV (tbl p L g (.pst .first 0) w) pcsFU1 r := rfl
private theorem tbl_F2 {p : Params} {L : Launch} {g : Nat} (w : V) (r : Nat) :
    tbl p L g (.pst .first 2) w r = chainV (tbl p L g (.pst .first 1) w) pcsFU2 r := rfl
private theorem tbl_F3 {p : Params} {L : Launch} {g : Nat} (w : V) (r : Nat) :
    tbl p L g (.pst .first 3) w r = chainV (tbl p L g (.parr .first) w) pcsFU3 r := rfl

private theorem pstF0 {p : Params} {L : Launch} {g : Nat} (v : V) (k : Fin 4)
    (acc : List Value) : TrkStep p L g ⟨.pst .first 0, v, k, acc⟩ := by
  intro t e u d' ins hat hi hc hf hn
  obtain rfl := Option.some.inj (hc.symm.trans Shard4.code_tc_19)
  have hcont := fires_tcSt_cont hf
  have hpc : t.pc = 4826 := hat.1.1
  have hsub : t.sub = k.val := hat.1.2.2.1
  have hacc0 : acc = [] := by
    rcases hi with ⟨-, h, -⟩ | h
    · simpa [erase] using h
    · simp only [erase, Control.midOk] at h; exact h.2
  have hacc : t.acc = [] := by rw [hat.1.2.2.2.1]; exact hacc0
  rw [hpc, hook, hk4826] at hcont
  simp only [Bool.true_and, ↓reduceIte] at hcont
  simp only [code, succ, dataTag, Control.succ, erase] at hn
  by_cases hk : k = 0
  · subst hk
    simp only [hsub] at hcont
    obtain ⟨-, hu⟩ := hcont
    simp only [↓reduceIte, Option.map_some, Option.some.injEq] at hn
    subst hn
    obtain ⟨op, hop, hl⟩ := ev4826
    exact .inl fun t' hr hs _ => trk_stay (u := u) (t := t) (by rw [hu]; exact hop) hl
      (by rw [hu]; exact hat.1.2.1) (by rw [hu]) hat.2.2 (fun r hr => ⟨hr, rfl⟩) t' hr hs
  · have hk' : (t.sub == 0) = false := by
      rw [hsub]; exact beq_false_of_ne (fun h => hk (Fin.ext h))
    simp only [hk', Bool.false_eq_true, ↓reduceIte] at hcont
    obtain ⟨-, rfl⟩ := hcont
    simp only [hk, ↓reduceIte, Option.map_some, Option.some.injEq] at hn
    subst hn
    rw [liftCtl_mk ⟨.pst .first 0, v, k, acc⟩]
    rcases trk_chain (d := ⟨.pst .first 0, v, k, acc⟩) (d' := D.mk' (.pst .first 1) v)
      fu1_ok fu1_stop ev4835 fu1_dom (tbl_F1 v)
      (u := { PTX.next t with sub := 0 }) (by simp only [PTX.next]; omega) rfl
      (by simp only [PTX.next]; exact hacc) hat.1.2.1 (fun r hr => hat.2.2 r hr) with h | h
    · exact .inl fun t' hr hs _ => h t' hr hs
    · exact .inr h

private theorem pstF1 {p : Params} {L : Launch} {g : Nat} (v : V) (k : Fin 4)
    (acc : List Value) : TrkStep p L g ⟨.pst .first 1, v, k, acc⟩ := by
  intro t e u d' ins hat hi hc hf hn
  obtain rfl := Option.some.inj (hc.symm.trans Shard4.code_tc_20)
  have hcont := fires_tcSt_cont hf
  have hpc : t.pc = 4835 := hat.1.1
  have hm : ∀ k acc, Control.midOk (.pst .first 1) k acc = False := fun _ _ => rfl
  have hacc : t.acc = [] := by
    rw [hat.1.2.2.2.1]
    rcases hi with ⟨-, h, -⟩ | h
    · exact h
    · simp only [erase, hm] at h
  have hsub : t.sub = 0 := by
    rw [hat.1.2.2.1]
    rcases hi with ⟨h, -⟩ | h
    · simp only [erase] at h; rw [h]; rfl
    · simp only [erase, hm] at h
  rw [hpc, hook, hk4835] at hcont
  simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hcont
  obtain ⟨-, rfl⟩ := hcont
  simp only [code, succ, dataTag, Control.succ, erase, pstNext, Option.map_some,
    Option.some.injEq] at hn
  subst hn
  rw [liftCtl_mk ⟨.pst .first 1, v, k, acc⟩]
  rcases trk_chain (d := ⟨.pst .first 1, v, k, acc⟩) (d' := D.mk' (.pst .first 2) v)
    fu2_ok fu2_stop ev4844 fu2_dom (tbl_F2 v) (u := PTX.next t) (by simp only [PTX.next]; omega)
    hsub hacc hat.1.2.1 (fun r hr => hat.2.2 r hr) with h | h
  · exact .inl fun t' hr hs _ => h t' hr hs
  · exact .inr h

private theorem pstF23 {p : Params} {L : Launch} {g : Nat} (q : Fin 4) (hq : 2 ≤ q.val)
    (v : V) (k : Fin 4) (acc : List Value) :
    TrkStep p L g ⟨.pst .first q, v, k, acc⟩ := by
  intro t e u d' ins hat hi hc hf hn
  have hk : ∀ pc, Assumptions.delayedTmemSites.contains pc = false →
      (if Assumptions.all.any (·.tcStWaitLd pc) && t.sub == 0 then
        e = ⟨pc, .tc .waitLd⟩ ∧ u = { t with sub := 1 }
      else (∃ a vals, e = ⟨pc, .tc (.st a vals .s32x32b)⟩) ∧
        u = (if Assumptions.all.any (·.tcStWaitLd pc) then { PTX.next t with sub := 0 }
             else PTX.next t)) → u = PTX.next t := by
    intro pc h0 h
    rw [hook, h0] at h
    simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte] at h
    exact h.2
  have hq' : q = 2 ∨ q = 3 := by omega
  rcases hq' with rfl | rfl
  · obtain rfl := Option.some.inj (hc.symm.trans Shard4.code_tc_21)
    have hcont := fires_tcSt_cont hf
    have hpc : t.pc = 4844 := hat.1.1
    rw [hpc] at hcont
    obtain rfl := hk _ hk4844 hcont
    simp only [code, succ, dataTag, Control.succ, erase, pstNext, Option.map_some,
      Option.some.injEq] at hn
    subst hn
    obtain ⟨op, hop, hl⟩ := ev4845
    rw [liftCtl_mk ⟨.pst .first 2, v, k, acc⟩]
    exact .inl fun t' hr hs _ => trk_stay (u := PTX.next t) (t := t)
      (d := ⟨.pst .first 2, v, k, acc⟩) (d' := D.mk' (.pwst .first 0) v)
      (by simp only [PTX.next, hpc]; exact hop) hl hat.1.2.1 rfl hat.2.2
      (fun r hr => ⟨List.mem_append_left _ hr, rfl⟩) t' hr hs
  · obtain rfl := Option.some.inj (hc.symm.trans Shard4.code_tc_23)
    have hcont := fires_tcSt_cont hf
    have hpc : t.pc = 4856 := hat.1.1
    rw [hpc] at hcont
    obtain rfl := hk _ hk4856 hcont
    simp only [code, succ, dataTag, Control.succ, erase, pstNext, Option.map_some,
      Option.some.injEq] at hn
    subst hn
    obtain ⟨op, hop, hl⟩ := ev4857
    rw [liftCtl_mk ⟨.pst .first 3, v, k, acc⟩]
    exact .inl fun t' hr hs _ => trk_stay (u := PTX.next t) (t := t)
      (d := ⟨.pst .first 3, v, k, acc⟩) (d' := D.mk' (.pwst .first 1) v)
      (by simp only [PTX.next, hpc]; exact hop) hl hat.1.2.1 rfl hat.2.2
      (fun r hr => ⟨List.mem_append_left _ hr, rfl⟩) t' hr hs

private theorem pf_8186 : (trkPF.contains 8186) = false := by decide +kernel

private theorem parrF {p : Params} {L : Launch} {g : Nat} (v : V) (k : Fin 4)
    (acc : List Value) : TrkStep p L g ⟨.parr .first, v, k, acc⟩ := by
  intro t e u d' ins hat hi hc hf hn
  obtain rfl := Option.some.inj (hc.symm.trans Shard4.code_mbarArrive_11)
  obtain rfl := fires_mbarArrive_cont hf
  have hpc : t.pc = 4847 := hat.1.1
  have hm : ∀ k acc, Control.midOk (.parr .first) k acc = False := fun _ _ => rfl
  have hacc : t.acc = [] := by
    rw [hat.1.2.2.2.1]
    rcases hi with ⟨-, h, -⟩ | h
    · exact h
    · simp only [erase, hm] at h
  have hsub : t.sub = 0 := by
    rw [hat.1.2.2.1]
    rcases hi with ⟨h, -⟩ | h
    · simp only [erase] at h; rw [h]; rfl
    · simp only [erase, hm] at h
  simp only [code, succ, dataTag, Control.succ, erase, Option.map_some,
    Option.some.injEq] at hn
  subst hn
  rw [liftCtl_mk ⟨.parr .first, v, k, acc⟩]
  have hd : ∀ r ∈ trk (Site.parr .first),
      (PTX.next (mbarStateDest t (some 8186))).regs r =
        some (tbl p L g (Site.parr .first) v r) := by
    intro r hr
    have hne : r ≠ 8186 := fun h => by
      subst h; have h2 := List.contains_iff_mem.mpr hr
      change trkPF.contains 8186 = true at h2
      rw [pf_8186] at h2; cases h2
    simp only [PTX.next, mbarStateDest]
    rw [Function.update_of_ne hne]
    exact hat.2.2 r hr
  rcases trk_chain (d := ⟨.parr .first, v, k, acc⟩) (d' := D.mk' (.pst .first 3) v)
    fu3_ok fu3_stop ev4856 fu3_dom (tbl_F3 v) (u := PTX.next (mbarStateDest t (some 8186)))
    (by simp only [PTX.next, mbarStateDest]; omega) hsub hacc hat.1.2.1 hd with h | h
  · exact .inl fun t' hr hs _ => h t' hr hs
  · exact .inr h

/-! ## Local runs with a predicate of their stop states -/

/-- The post-event conclusion of a tracked step: every stopped state the local steps reach
satisfies `P`, or the thread is dead. -/
abbrev Post (L : Launch) (g : Nat) (P : TState → Prop) (u : TState) : Prop :=
  (∀ t', Relation.ReflTransGen (Tau kernel Assumptions.all L g) u t' →
    Stops kernel Assumptions.all L g t' → P t') ∨
    Core.Machine.Dead (K := kernel) (A := Assumptions.all) (L := L) (g := g) u

theorem post_tau {L : Launch} {g : Nat} {P : TState → Prop} {u x : TState}
    (h : Tau kernel Assumptions.all L g u x) (hx : Post L g P x) : Post L g P u := by
  rcases hx with hx | ⟨s, f, hs, ho⟩
  · refine .inl fun t' hr hs' => ?_
    rcases Relation.ReflTransGen.cases_head hr with rfl | ⟨y, hy, hr'⟩
    · exact absurd h (not_tau_of_stops hs')
    · rw [tau_det hy h] at hr'
      exact hx t' hr' hs'
  · exact .inr ⟨s, f, .head h hs, ho⟩

/-- **A guarded branch with an unknown guard**: both sides give `P`. -/
theorem post_branch {L : Launch} {g pc tgt p : Nat} {neg uni : Bool}
    (hc : kernel.code[pc]? = some ⟨some (p, neg), .bra tgt uni⟩)
    (hpc : pc ∉ Assumptions.swExp2Sites) {u : TState} (hu : u.pc = pc) (hf : u.fault = none)
    {P : TState → Prop} (hfall : Post L g P (skip u)) (htake : Post L g P { u with pc := tgt }) :
    Post L g P u := by
  subst hu
  cases hg : guardHolds u (some (p, neg)) with
  | error f => exact .inr (Core.Machine.dead_of_ub (f := f) (by simp [out, hf, hc, hg]))
  | ok b =>
    cases b with
    | false => exact post_tau (by simp [Tau, out, hf, hc, hg]) hfall
    | true =>
      refine post_tau ?_ htake
      simp only [Tau, out, hf, hc, hg]
      simp [execA_core hpc (op := .bra tgt uni) rfl, V5.Cert.execLocal_bra, Op.isLocal, pure,
        Except.pure, hf]

/-- **A stretch followed by more local steps**. -/
theorem post_steps {L : Launch} {g pc mid : Nat} {dom dom' W : List Nat} {V V' : Nat → Value}
    (h : StepsTo L g pc mid dom V dom' W V') {u : TState} (hpc : u.pc = pc) (hsub : u.sub = 0)
    (hacc : u.acc = []) (hf : u.fault = none) (hd : ∀ r ∈ dom, u.regs r = some (V r))
    {P : TState → Prop}
    (hk : ∀ t1, Relation.ReflTransGen (Tau kernel Assumptions.all L g) u t1 → t1.pc = mid →
      t1.sub = 0 → t1.acc = [] → t1.fault = none → (∀ r, r ∉ W → t1.regs r = u.regs r) →
      (∀ r ∈ dom', t1.regs r = some (V' r)) → Post L g P t1) : Post L g P u := by
  rcases h u hpc hsub hacc hf hd with ⟨t1, hr, h1, h2, h3, h4, h5, h6⟩ | hdead
  · rcases hk t1 hr h1 h2 h3 h4 h5 h6 with hk' | ⟨s, f, hs, ho⟩
    · refine .inl fun t' hr' hs' => hk' t' ?_ hs'
      rcases rtg_tau_total hr hr' with h | h
      · exact h
      · rcases Relation.ReflTransGen.cases_head h with rfl | ⟨y, hy, -⟩
        · exact .refl
        · exact absurd hy (not_tau_of_stops hs')
    · exact .inr ⟨s, f, hr.trans hs, ho⟩
  · exact .inr hdead

/-! ## The maximum stretch (`bsync false`, `barr false` to `narr .first`) -/

private def opAt (pc : Nat) : Op := match sAtX pc with | some i => i.op | none => .bra 0 false

private def itsOf : List Piece → List Item
  | [.run its] => its
  | _ => []

private def setT (s : Nat) : Item → Item
  | .movS d sr _ => .movS d sr s
  | it => it

private def okT : Item → Bool
  | .fn .. => false
  | .movS _ sr _ => decide (sr = ⟨.tid, some .x⟩)
  | _ => true

private theorem itemOk_setT (code : Nat → Option Instr) (pc : Nat) (dm : List Nat) (s : Nat)
    (it : Item) : itemOk code pc dm (setT s it) = itemOk code pc dm it := by
  cases it <;> rfl

private theorem dom_setT (dm : List Nat) (s : Nat) (it : Item) :
    (setT s it).dom dm = it.dom dm := by
  cases it <;> rfl

private theorem runOk_setT (code : Nat → Option Instr) (s : Nat) :
    ∀ (its : List Item) (pc : Nat) (dm : List Nat),
      runOk code pc dm (its.map (setT s)) = runOk code pc dm its
  | [], _, _ => rfl
  | it :: its, pc, dm => by
    simp only [List.map_cons, runOk, itemOk_setT, dom_setT, runOk_setT code s its]

private theorem runDom_setT (s : Nat) : ∀ (its : List Item) (dm : List Nat),
    runDom dm (its.map (setT s)) = runDom dm its
  | [], _ => rfl
  | it :: its, dm => by simp only [List.map_cons, runDom, dom_setT, runDom_setT s its]

private theorem runFn_setT {L : Launch} {g : Nat} :
    ∀ (its : List Item) (pc : Nat), its.all okT = true →
      RunFn L g pc (its.map (setT (tidX L g)))
  | [], _, _ => trivial
  | it :: its, pc, h => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    refine ⟨?_, runFn_setT its (pc + 1) h.2⟩
    cases it <;> simp_all [okT, setT, Item.FnOk]
    rfl

private abbrev wInv (p : Params) : Value := w32 (paramW p.invScaleBits)

private def ldIt (w : Value) : List Item :=
  [.fn (opAt 3591) 7135 [] (fun _ => .ok w), .opq [7132]]

private def domF0 : List Nat := domFA.erase 7135

private def itsFA (p : Params) (s : Nat) : List Item :=
  (ldIt (wInv p) ++ itsOf (pcsFA 0)).map (setT s)

private theorem okFA0 : runOk sAtX 3591 domF0 (ldIt (.bits 32 0) ++ itsOf (pcsFA 0)) = true := by
  decide +kernel

private theorem okFA (w : Value) :
    runOk sAtX 3591 domF0 (ldIt w ++ itsOf (pcsFA 0)) = true := by
  rw [← okFA0]; rfl

private theorem lenFA0 : (itsOf (pcsFA 0)).length = 804 := by decide +kernel

private theorem okTFA : (itsOf (pcsFA 0)).all okT = true := by decide +kernel

private theorem pcsFA_eqT (s : Nat) : pcsFA s = [.run ((itsOf (pcsFA 0)).map (setT s))] := by
  rfl

private theorem nfDom0 :
    trkNF.all (runDom domF0 (ldIt (.bits 32 0) ++ itsOf (pcsFA 0))).contains = true := by
  decide +kernel

private theorem core3591 : Assumptions.coreOp (opAt 3591) = true := by decide +kernel

private theorem kernelName : kernel.name =
    "kernel_cutlass_kernel_flash_attncuteflash_fwd_sm100FlashAttentionForwardSm100_ob\
    ject_at__tensor000o111012_tensorptrbf16gmemalign16oi64div81i64div8i64div8_tensorptrbf16\
    gmemalign16o1i64div8_0" := rfl

private theorem param_at {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m)
    (i val : Nat) (s : String) (hs : param i = s) (hm : (i, val) ∈ p.scalarWords) :
    L.params s = some val := by
  rw [← hs]; exact (hp.values (i, val) hm).2

private theorem dec14 : toString (14 : Nat) = "14" := by
  rw [Nat.toString_eq_repr, Nat.repr_eq_repr_append_repr (by decide)]
  simp only [show (14 / 10 : Nat) = 1 by decide, show (14 % 10 : Nat) = 4 by decide,
    Nat.repr_of_lt (n := 1) (by decide), Nat.repr_of_lt (n := 4) (by decide),
    Nat.digitChar_eq_one.mpr rfl, Nat.digitChar_eq_four.mpr rfl]; rfl

private theorem param14_eq {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) :
    L.params "kernel_cutlass_kernel_flash_attncuteflash_fwd_sm100FlashAttentionForwardSm100_ob\
      ject_at__tensor000o111012_tensorptrbf16gmemalign16oi64div81i64div8i64div8_tensorptrbf16\
      gmemalign16o1i64div8_0_param_14" = some p.invScaleBits :=
  param_at hp 14 p.invScaleBits _ (by rw [param, kernelName, dec14]; rfl)
    (by simp [Params.scalarWords])

private theorem op3591 : opAt 3591 = PTX.Op.mem
    { kind := PTX.MemKind.load, space := some (PTX.StateSpace.param), sem := PTX.Sem.weak,
      scope := none, elem := PTX.DType.int (PTX.IType.b) 32, vec := 1, ext := PTX.MemExt.same,
      nc := false, noftz := false,
      hints := { cop := none, l1 := none, l2 := none, prefetch := none, policy := none },
      addr :=
        { base := PTX.AddrBase.param
            "kernel_cutlass_kernel_flash_attncuteflash_fwd_sm100FlashAttentionForwardSm100_ob\
            ject_at__tensor000o111012_tensorptrbf16gmemalign16oi64div81i64div8i64div8_tensorp\
            trbf16gmemalign16o1i64div8_0_param_14" false, off := 0 }, dsts := [some 7135],
      srcs := [], mmio := false } := by kernel_rfl

/-- The scale word's `ld.param` (pc 3591) as a value item. -/
private theorem fnOk3591 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m) :
    (Item.fn (opAt 3591) 7135 [] (fun _ => .ok (wInv p))).FnOk L g 3591 := by
  intro t ht W _
  rw [execA_core (by rw [ht]; decide +kernel) core3591]
  have hrule : (opAt 3591).rule = some .threadMove := by kernel_rfl
  unfold execLocal
  rw [hrule]
  dsimp only
  rw [op3591]
  simp [execMove, param14_eq hp, MemAccess.regs]
  rfl

private theorem runV_FA (p : Params) (L : Launch) (g : Nat) (v : V) (s : Nat) :
    runV (inF p L g v) (itsFA p s) = runV (inF p L g v) ((itsOf (pcsFA 0)).map (setT s)) := by
  have h : Function.update (inF p L g v) 7135 (wInv p) = inF p L g v := by
    rw [show wInv p = inF p L g v 7135 by simp [inF]]
    exact Function.update_eq_self _ _
  show runV (Function.update (inF p L g v) 7135 (wInv p)) _ = _
  rw [h]
  rfl

private theorem stepsFA {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m) (v : V) :
    StepsTo L g 3591 4397 domF0 (inF p L g v) (runDom domF0 (itsFA p (tidX L g)))
      (runW (itsFA p (tidX L g))) (vFA p L g v) := by
  have hfn : RunFn L g 3591 (itsFA p (tidX L g)) :=
    ⟨fnOk3591 hp, trivial, runFn_setT _ 3593 okTFA⟩
  have h := run_steps (L := L) (g := g) sAtX_kernel (itsFA p (tidX L g)) 3591 domF0
    (inF p L g v) (by unfold itsFA; rw [runOk_setT]; exact okFA _) (by kernel_rfl) hfn
  have hl : 3591 + (itsFA p (tidX L g)).length = 4397 := by
    simp only [itsFA, List.length_map, List.length_append, lenFA0]; rfl
  rw [hl, runV_FA] at h
  unfold vFA
  rw [pcsFA_eqT]
  exact h

private theorem nfDom (p : Params) (s : Nat) :
    ∀ r ∈ trkNF, r ∈ runDom domF0 (itsFA p s) := by
  intro r hr
  have h : runDom domF0 (itsFA p s) = runDom domF0 (ldIt (.bits 32 0) ++ itsOf (pcsFA 0)) := by
    unfold itsFA; rw [runDom_setT]; rfl
  rw [h]
  exact List.contains_iff_mem.mp (List.all_eq_true.mp nfDom0 r hr)

private theorem pairF_reg : ∀ c : Fin 4, ∀ j : Fin 16,
    rScorePair .first c j = 7303 + 16 * c.val + j.val := by decide +kernel

private theorem halfF_reg : ∀ c : Fin 16, ∀ h : Fin 8,
    rBiasHalf false c h = 786 + 8 * c.val + 7 - h.val := by decide +kernel

private theorem dstF : dstAt 35 = 1062 ∧ dstAt 3371 = 1223 ∧ dstAt 3373 = 1224 ∧
    dstAt 3423 = 1229 ∧ dstAt 3401 = 2868 := by decide +kernel

private theorem memF0 : ∀ r ∈ domF0, (7303 ≤ r ∧ r < 7367) ∨ (786 ≤ r ∧ r < 914) ∨
    r = 1062 ∨ r = 1223 ∨ r = 1224 ∨ r = 1229 ∨ r = 2868 := by decide +kernel

private theorem pairsF_of {v : V} {t : TState} (hP : ScorePairsPrefix .first v 4 t) {r : Nat}
    (h1 : 7303 ≤ r) (h2 : r < 7367) : t.regs r = some (pairV v (r - 7303)) := by
  have hc : (r - 7303) / 16 < 4 := by omega
  have hj : (r - 7303) % 16 < 16 := Nat.mod_lt _ (by decide)
  have h := hP ⟨_, hc⟩ hc ⟨_, hj⟩
  rw [pairF_reg] at h
  have hr : 7303 + 16 * ((r - 7303) / 16) + (r - 7303) % 16 = r := by omega
  simp only [hr] at h
  rw [h]
  unfold pairV
  have he : (⟨(r - 7303) / 16 % 4, Nat.mod_lt _ (by decide)⟩ : Fin 4) = ⟨_, hc⟩ :=
    Fin.ext (Nat.mod_eq_of_lt hc)
  rw [he]

private theorem halvesF_of {v : V} {t : TState} (hH : BiasHalvesPrefix false v 16 t) {r : Nat}
    (h1 : 786 ≤ r) (h2 : r < 914) :
    t.regs r = some (halfV v ((r - 786) / 8) (7 - (r - 786) % 8)) := by
  have hc : (r - 786) / 8 < 16 := by omega
  have hh : 7 - (r - 786) % 8 < 8 := by omega
  have h := hH ⟨_, hc⟩ hc ⟨_, hh⟩
  rw [halfF_reg] at h
  have hr : 786 + 8 * ((r - 786) / 8) + 7 - (7 - (r - 786) % 8) = r := by omega
  simp only [hr] at h
  rw [h]
  unfold halfV
  have he : (⟨(r - 786) / 8 % 16, Nat.mod_lt _ (by decide)⟩ : Fin 16) = ⟨_, hc⟩ :=
    Fin.ext (Nat.mod_eq_of_lt hc)
  rw [he]

private theorem inF_of {p : Params} {L : Launch} {g : Nat} {v : V} {t : TState}
    (hP : ScorePairsPrefix .first v 4 t) (hH : BiasHalvesPrefix false v 16 t)
    (h1062 : t.regs 1062 = some (b32 (g % L.block / 32)))
    (h1223 : t.regs 1223 = some (w32 (sub32 v.sc.c0 v.sc.c1)))
    (h1224 : t.regs 1224 = some (w32 v.ukw))
    (h1229 : t.regs 1229 = some (w32 (Control.r169 p L g v.ctl)))
    (h2868 : t.regs 2868 = some (w32 (Control.r1808 p L g v.ctl))) :
    ∀ r ∈ domF0, t.regs r = some (inF p L g v r) := by
  intro r hr
  rcases memF0 r hr with ⟨h1, h2⟩ | ⟨h1, h2⟩ | rfl | rfl | rfl | rfl | rfl
  · rw [pairsF_of hP h1 h2]; unfold inF; simp [h1, h2]
  · rw [halvesF_of hH h1 h2]; unfold inF
    have : ¬ (7303 ≤ r ∧ r < 7367) := by omega
    simp [this, h1, h2]
  all_goals first
    | (rw [h1062]; rfl) | (rw [h1223]; rfl) | (rw [h1224]; rfl) | (rw [h1229]; rfl)
    | (rw [h2868]; rfl)

/-- The maximum stretch's inputs at the first round's barrier sites. -/
private theorem barF_in {p : Params} {L : Launch} {g : Nat} {v : V} {k : Fin 4}
    {acc : List Value} {t : TState} {site : Site} (hs : site = .bsync false ∨ site = .barr false)
    (hat : (code p L g).AtD ⟨site, v, k, acc⟩ t) :
    ∀ r ∈ domF0, t.regs r = some (inF p L g v r) := by
  obtain ⟨d35, d3371, d3373, d3423, d3401⟩ := dstF
  rcases hs with rfl | rfl
  all_goals
    obtain ⟨⟨-, -, -, -, hst, hsr⟩, ⟨hP, hH, -⟩, -⟩ := hat
    obtain ⟨-, -, -, hti⟩ := hsr
    obtain ⟨h1, h2, -, -, -, h6, -, -, h9, -⟩ := hti
    have h1062 := hst.1
    rw [d35] at h1062
    rw [d3371] at h1
    rw [d3373] at h2
    rw [d3401] at h6
    have h1229 :=
      (h9 (by first | (show 3424 < 3583; decide) | (show 3424 < 3590; decide))).1
    rw [d3423] at h1229
    exact inF_of hP hH h1062 h1 h2 h1229 h6

private theorem inv_firstF {s : Site} {v : V} {k : Fin 4} {acc : List Value}
    (hb : ∀ b c, s ≠ .bld b c) (hm : ∀ k acc, ¬ Control.midOk s k acc)
    (hi : Control.Inv (erase ⟨s, v, k, acc⟩)) : k = 0 ∧ acc = [] := by
  unfold Control.Inv erase at hi
  split at hi
  · rename_i b c h; exact absurd h (hb b c)
  · rcases hi with ⟨h1, h2, -⟩ | h
    · exact ⟨h1, h2⟩
    · exact absurd h (hm _ _)

private theorem stop4397 :
    ∃ op, kernel.code[4397]? = some ⟨none, op⟩ ∧ op.isLocal = false :=
  ⟨_, Shard4.code_bar_5, rfl⟩

/-- A state at pc 3591 with the maximum stretch's inputs reaches `narr .first` with its tracked
registers. -/
private theorem trk_narrF {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    (v : V) {u : TState} (hpc : u.pc = 3591) (hsub : u.sub = 0) (hacc : u.acc = [])
    (hf : u.fault = none) (hd : ∀ r ∈ domF0, u.regs r = some (inF p L g v r)) :
    Post L g (Trk p L g (D.mk' (.narr .first) v)) u := by
  obtain ⟨op, hstop, hloc⟩ := stop4397
  refine (stepsFA hp v).data hstop hloc hpc hsub hacc hf hd ?_
  intro t' _ _ _ _ _ hdom' r hr
  exact hdom' r (nfDom p (tidX L g) r hr)

private theorem barrF {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m) (v : V)
    (k : Fin 4) (acc : List Value) : TrkStep p L g ⟨.barr false, v, k, acc⟩ := by
  intro t e u d' ins hat hi hc hf hn
  obtain rfl := Option.some.inj (hc.symm.trans Shard4.code_mbarArrive_10)
  obtain rfl := fires_mbarArrive_cont hf
  simp only [code, succ, dataTag, Control.succ, erase, Option.map_some, Option.some.injEq] at hn
  subst hn
  obtain ⟨rfl, rfl⟩ := inv_firstF (s := .barr false) (v := v) (fun _ _ h => by cases h)
    (fun _ _ h => by simp [Control.midOk] at h) hi
  have hd := barF_in (.inr rfl) hat
  obtain ⟨⟨hpc, hfl, hsub, hacc, -⟩, -⟩ := hat
  have hpc' : t.pc = 3590 := hpc
  refine (trk_narrF hp v (u := PTX.next (mbarStateDest t (some 7894)))
    (by simp [PTX.next, hpc'])
    (by simpa [PTX.next, mbarStateDest, erase] using hsub)
    (by simpa [PTX.next, mbarStateDest, erase] using hacc)
    (by simpa [PTX.next, mbarStateDest] using hfl) ?_).imp (fun h t' hr hs _ => h t' hr hs) id
  intro r hr
  have hne : r ≠ 7894 := by
    intro h; subst h; revert hr; decide +kernel
  simp only [PTX.next, mbarStateDest, Function.update_of_ne hne]
  exact hd r hr

private def itsSk : List Item :=
  [.opq [492], .opq [1046], .opq [3076], .opq [3077], .opq [3078]]

private theorem okSk : runOk sAtX 3585 [] itsSk = true := by decide +kernel

private theorem br3584 : sAtX 3584 = some ⟨some (482, false), .bra 3591 false⟩ := by rfl

private theorem bsyncF {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m) (v : V)
    (k : Fin 4) (acc : List Value) : TrkStep p L g ⟨.bsync false, v, k, acc⟩ := by
  intro t e u d' ins hat hi hc hf hn
  obtain rfl := Option.some.inj (hc.symm.trans Shard4.code_bar_4)
  obtain rfl := fires_barSyncN_cont hf
  obtain ⟨rfl, rfl⟩ := inv_firstF (s := .bsync false) (v := v) (fun _ _ h => by cases h)
    (fun _ _ h => by simp [Control.midOk] at h) hi
  have hsite : (d'.site = .narr .first ∧ d'.v = v) ∨ d'.site = .barr false := by
    simp only [code, succ, dataTag, Control.succ, erase, Option.map_some,
      Option.some.injEq] at hn
    subst hn
    unfold Control.D.ite
    split
    · exact .inl ⟨rfl, rfl⟩
    · exact .inr rfl
  have hd := barF_in (.inl rfl) hat
  obtain ⟨⟨hpc, hfl, hsub, hacc, -⟩, -⟩ := hat
  have hpc' : t.pc = 3583 := hpc
  have hsub' : t.sub = 0 := by simpa [erase] using hsub
  have hacc' : t.acc = [] := by simpa [erase] using hacc
  refine post_branch (sAtX_kernel _ _ br3584) (by decide +kernel) (u := PTX.next t)
    (by simp [PTX.next, hpc']) (by simpa [PTX.next] using hfl) ?_ ?_
  · -- lane 0: the arrive at `barr false`
    have hst := run_steps (L := L) (g := g) sAtX_kernel itsSk 3585 [] (fun _ => .bits 32 0)
      okSk rfl (runFn_of_noFn _ _ rfl)
    refine hst.data (u := skip (PTX.next t)) Shard4.code_mbarArrive_10 rfl
      (by simp [skip, PTX.next, hpc']) rfl rfl (by simpa [skip, PTX.next] using hfl)
      (fun _ h => by cases h) ?_
    intro t' h1 _ _ _ _ _ hA r hr
    rcases hsite with ⟨hs, -⟩ | hs
    · have h2 := hA.1
      change t'.pc = d'.site.pc at h2
      rw [hs, h1] at h2
      exact absurd h2 (by decide)
    · rw [hs] at hr; cases hr
  · refine (trk_narrF hp v (u := { PTX.next t with pc := 3591 }) rfl
      (by simpa [PTX.next] using hsub') (by simpa [PTX.next] using hacc')
      (by simpa [PTX.next] using hfl) (fun r hr => by simpa [PTX.next] using hd r hr)).imp
      (fun h t' hr hs _ => ?_) id
    intro r hr'
    rcases hsite with ⟨hse, hv⟩ | hse
    · have := h t' hr hs r (by rw [← hse]; exact hr')
      change t'.regs r = some (tbl p L g d'.site d'.v r)
      rw [hse, hv]; exact this
    · rw [hse] at hr'; cases hr'


/-! ## The round end (`pwend .first`) -/

private theorem upd_other {it : Item} {V : Nat → Value} {r : Nat} (h : r ∉ it.writes) :
    it.upd V r = V r := by
  cases it
  case opq ws => rfl
  all_goals
    unfold Item.upd
    exact foldl_updateV_other _ (by rw [Item.vals_keys _ _ (fun _ h => by cases h)]; exact h)

private theorem runV_other {r : Nat} :
    ∀ (items : List Item) (V : Nat → Value), r ∉ runW items → runV V items r = V r
  | [], _, _ => rfl
  | it :: its, V, h => by
    simp only [runW, List.flatMap_cons, List.mem_append, not_or] at h
    show runV (it.upd V) its r = V r
    rw [runV_other its _ (by simpa [runW] using h.2), upd_other h.1]

private theorem chainV_run_other {V : Nat → Value} {ps : List Piece} {r : Nat}
    (hp : ps = [.run (itsOf ps)]) (h : r ∉ runW (itsOf ps)) : chainV V ps r = V r := by
  rw [hp]; exact runV_other _ V h

private theorem vF3_7256 (p : Params) (L : Launch) (g : Nat) (v : V) :
    vF3 p L g v 7256 = vFA p L g v 7256 := by
  unfold vF3 vF2 vF1 vF0
  rw [chainV_run_other rfl (by decide +kernel), chainV_run_other rfl (by decide +kernel),
    chainV_run_other rfl (by decide +kernel), chainV_run_other rfl (by decide +kernel)]
  rfl

private def feA : List Item := (itsOf pcsFE).take 139

private def itsFB' : List Item :=
  [.opq [628], .opq [629], .opq [3962], .opq [1360], .opq [3963], .opq [630], .opq [7258],
   .opq [7253]]

private theorem okFEa : runOk sAtX 4877 trkPF feA = true := by decide +kernel
private theorem freeFEa : feA.all reqFree = true ∧ noFn feA = true := by decide +kernel
private theorem lenFEa : 4877 + feA.length = 5016 := by decide +kernel
private theorem domFEa : 7257 ∈ runDom trkPF feA := by decide +kernel
private theorem wFEa : 7256 ∉ runW feA := by decide +kernel
private theorem wFEb : 7257 ∉ runW ((itsOf pcsFE).drop 139) := by decide +kernel
private theorem okFB' : runOk sAtX 5016 [] itsFB' = true := by decide +kernel

private theorem vFE_7257 (p : Params) (L : Launch) (g : Nat) (v : V) :
    vFE p L g v 7257 = runV (vF3 p L g v) feA 7257 := by
  have e : itsOf pcsFE = (itsOf pcsFE).take 139 ++ (itsOf pcsFE).drop 139 :=
    (List.take_append_drop _ _).symm
  calc vFE p L g v 7257 = runV (vF3 p L g v) (itsOf pcsFE) 7257 := rfl
    _ = runV (runV (vF3 p L g v) feA) ((itsOf pcsFE).drop 139) 7257 := by
        rw [feA, ← runV_append, ← e]
    _ = _ := runV_other _ _ wFEb

private def itsB1 : List Item :=
  [.opq [7248], .opq [1361], .opq [7253], .opq [7249], .opq [7250], .opq [7258], .mov 7251 7256,
   .opq [631], .opq [3966], .opq [3967], .opq [3968], .opq [3969], .opq [3970], .opq [3971],
   .opq [3972], .opq [3973], .opq [3974], .opq [3975], .opq [3976], .opq [3977], .opq [3978],
   .opq [3979], .opq [3980], .opq [3981], .opq [3982], .opq [3983], .opq [3984], .opq [3985],
   .opq [3986], .opq [3987], .opq [3988], .opq [3989], .opq [3990], .opq [3991], .opq [3992],
   .opq [3993], .opq [3994], .opq [3995], .opq [3996], .opq [3997], .opq [3998], .opq [3999],
   .opq [4000], .opq [4001], .opq [4002], .opq [4003], .opq [4004], .opq [4005], .opq [4006],
   .opq [4007], .opq [4008], .opq [4009], .opq [4010], .opq [4011], .opq [4012], .opq [4013],
   .opq [4014], .opq [4015], .opq [4016], .opq [4017], .opq [4018], .opq [4019], .opq [4020],
   .opq [4021], .opq [4022], .opq [4023], .opq [4024], .opq [4025], .opq [4026], .opq [4027],
   .opq [4028], .opq [4029], .opq [4030], .opq [4031], .opq [4032], .opq [4033], .opq [4034],
   .opq [4035], .opq [632], .opq [7249], .opq [1050], .opq [4036], .opq [4037], .opq [3964]]

private def itsP0 : List Item :=
  [.opq [1491], .opq [643]]

private def itsP1 : List Item :=
  [.opq [7254], .opq [7133], .opq [8692], .mov 7255 7256, .opq [644], .opq [5176], .opq [5177],
   .opq [5178], .opq [5179], .opq [5180], .opq [5181], .opq [5182], .opq [5183], .opq [5184],
   .opq [5185], .opq [1055], .opq [5186], .opq [5187], .opq [5126]]

private def itsP2 : List Item :=
  [.opq [7151], .opq [652], .opq [653], .opq [5809], .opq [5810], .opq [5811], .opq [5812],
   .opq [5813], .opq [5814]]


private theorem okB1 : runOk sAtX 5025 [7256] itsB1 = true := by decide +kernel
private theorem okP0 : runOk sAtX 6654 [] itsP0 = true := by decide +kernel
private theorem okP1 : runOk sAtX 6657 [7256] itsP1 = true := by decide +kernel
private theorem okP2 : runOk sAtX 7605 [] itsP2 = true := by decide +kernel
private theorem lenB1 : 5025 + itsB1.length = 5109 := by decide +kernel
private theorem lenP1 : 6657 + itsP1.length = 6676 := by decide +kernel
private theorem lenP2 : 7605 + itsP2.length = 7614 := by decide +kernel
private theorem freeB1 : itsB1.all reqFree = true ∧ noFn itsB1 = true := by decide +kernel
private theorem freeP1 : itsP1.all reqFree = true ∧ noFn itsP1 = true := by decide +kernel
private theorem freeP2 : itsP2.all reqFree = true ∧ noFn itsP2 = true := by decide +kernel
private theorem freeP0 : itsP0.all reqFree = true ∧ noFn itsP0 = true := by decide +kernel
private theorem wB1 :
    7256 ∉ runW itsB1 ∧ 7257 ∉ runW itsB1 ∧ 7251 ∈ runDom [7256] itsB1 := by
  decide +kernel
private theorem wP0 : 7256 ∉ runW itsP0 ∧ 7257 ∉ runW itsP0 := by decide +kernel
private theorem wP1 :
    7256 ∉ runW itsP1 ∧ 7257 ∉ runW itsP1 ∧ 7255 ∈ runDom [7256] itsP1 := by
  decide +kernel
private theorem wP2 : 7256 ∉ runW itsP2 ∧ 7257 ∉ runW itsP2 := by decide +kernel
private theorem wFB' : 7256 ∉ runW itsFB' ∧ 7257 ∉ runW itsFB' := by decide +kernel

private theorem br4875 : sAtX 4875 = some ⟨some (9753, false), .bra 4877 true⟩ := by rfl
private theorem jmp4876 : sAtX 4876 = some ⟨none, .bra 4874 true⟩ := by rfl
private theorem br5024 : sAtX 5024 = some ⟨some (630, false), .bra 6654 false⟩ := by rfl
private theorem br6656 : sAtX 6656 = some ⟨some (643, false), .bra 7605 false⟩ := by rfl

private theorem round_site {p : Params} {L : Launch} {g : Nat} (d : D) (r : Rd) :
    (afterRound p L g d r).site = (Control.afterRound p L g (erase d) r).site := by
  unfold afterRound
  generalize Control.afterRound p L g (erase d) r = c
  rfl

private theorem ite2_site (b1 b2 : Bool) (v1 v2 v3 : Control.V) :
    (Control.D.ite b1 (Control.D.ite b2 (Control.D.mk' (.fin 0) v1)
      (Control.D.mk' (.ws .plain) v2)) (Control.D.mk' (.ws .bias) v3)).site = .ws .bias ∨
    (Control.D.ite b1 (Control.D.ite b2 (Control.D.mk' (.fin 0) v1)
      (Control.D.mk' (.ws .plain) v2)) (Control.D.mk' (.ws .bias) v3)).site = .ws .plain ∨
    (Control.D.ite b1 (Control.D.ite b2 (Control.D.mk' (.fin 0) v1)
      (Control.D.mk' (.ws .plain) v2)) (Control.D.mk' (.ws .bias) v3)).site = .fin 0 := by
  cases b1 <;> cases b2 <;>
    first | exact .inl rfl | exact .inr (.inl rfl) | exact .inr (.inr rfl)

private theorem afterFirst_eq {p : Params} {L : Launch} {g : Nat} (c : Control.D) :
    ∃ b1 b2 v1 v2 v3, Control.afterRound p L g c .first = Control.D.ite b1 (Control.D.ite b2
      (Control.D.mk' (.fin 0) v1) (Control.D.mk' (.ws .plain) v2))
      (Control.D.mk' (.ws .bias) v3) := by
  simp only [Control.afterRound]
  unfold Control.afterFirst Control.plainEntry
  dsimp only
  exact ⟨_, _, _, _, _, rfl⟩

/-- The sites the first round ends at. -/
private theorem afterFirst_site {p : Params} {L : Launch} {g : Nat} (d : D) :
    (afterRound p L g d .first).site = .ws .bias ∨ (afterRound p L g d .first).site = .ws .plain ∨
      (afterRound p L g d .first).site = .fin 0 := by
  rw [round_site]
  obtain ⟨b1, b2, v1, v2, v3, h⟩ := afterFirst_eq (p := p) (L := L) (g := g) (erase d)
  rw [h]
  exact ite2_site _ _ _ _ _

/-- The tracked registers at the site after a round, from the maximum `c`, the row sum `l` and
the copies the path to the site makes. -/
private theorem trk_end {p : Params} {L : Launch} {g : Nat} {d : D} {t' : TState}
    (hA : Control.AtD p L g (erase d) t')
    (hs : d.site = .ws .bias ∨ d.site = .ws .plain ∨ d.site = .fin 0)
    {c l : Value} (hm : d.v.m = c) (hl : d.v.l = l)
    (h56 : t'.regs 7256 = some c) (h57 : t'.regs 7257 = some l)
    (h51 : t'.pc = 5109 → t'.regs 7251 = some c)
    (h55 : t'.pc = 6676 → t'.regs 7255 = some c) : Trk p L g d t' := by
  have hpc : t'.pc = d.site.pc := hA.1
  intro r hr
  rcases hs with hs | hs | hs <;> rw [hs] at hr hpc ⊢ <;>
    simp only [trk, List.mem_cons, List.not_mem_nil, or_false] at hr
  · rcases hr with rfl | rfl | rfl
    · show _ = some (if (7251 : Nat) = 7257 then d.v.l else d.v.m)
      rw [show (if (7251 : Nat) = 7257 then d.v.l else d.v.m) = d.v.m from rfl, hm]; exact h51 hpc
    · show _ = some (if (7256 : Nat) = 7257 then d.v.l else d.v.m)
      rw [show (if (7256 : Nat) = 7257 then d.v.l else d.v.m) = d.v.m from rfl, hm]; exact h56
    · show _ = some (if (7257 : Nat) = 7257 then d.v.l else d.v.m)
      rw [show (if (7257 : Nat) = 7257 then d.v.l else d.v.m) = d.v.l from rfl, hl]; exact h57
  · rcases hr with rfl | rfl | rfl
    · show _ = some (if (7255 : Nat) = 7257 then d.v.l else d.v.m)
      rw [show (if (7255 : Nat) = 7257 then d.v.l else d.v.m) = d.v.m from rfl, hm]; exact h55 hpc
    · show _ = some (if (7256 : Nat) = 7257 then d.v.l else d.v.m)
      rw [show (if (7256 : Nat) = 7257 then d.v.l else d.v.m) = d.v.m from rfl, hm]; exact h56
    · show _ = some (if (7257 : Nat) = 7257 then d.v.l else d.v.m)
      rw [show (if (7257 : Nat) = 7257 then d.v.l else d.v.m) = d.v.l from rfl, hl]; exact h57
  · rcases hr with rfl | rfl
    · show _ = some (if (7256 : Nat) = 7257 then d.v.l else d.v.m)
      rw [show (if (7256 : Nat) = 7257 then d.v.l else d.v.m) = d.v.m from rfl, hm]; exact h56
    · show _ = some (if (7257 : Nat) = 7257 then d.v.l else d.v.m)
      rw [show (if (7257 : Nat) = 7257 then d.v.l else d.v.m) = d.v.l from rfl, hl]; exact h57

private theorem endF_m (p : Params) (L : Launch) (g : Nat) (v : V) (k : Fin 4)
    (acc : List Value) :
    (afterRound p L g ⟨.pwend .first, v, k, acc⟩ .first).v.m = vFA p L g v 7256 := by
  dsimp only [afterRound, endM]

private theorem endF_l (p : Params) (L : Launch) (g : Nat) (v : V) (k : Fin 4)
    (acc : List Value) :
    (afterRound p L g ⟨.pwend .first, v, k, acc⟩ .first).v.l = vFE p L g v 7257 := by
  dsimp only [afterRound, endL]

set_option maxRecDepth 100000 in
private theorem runV_B1 (c : Value) : runV (fun _ => c) itsB1 7251 = c := rfl

set_option maxRecDepth 100000 in
private theorem runV_P1 (c : Value) : runV (fun _ => c) itsP1 7255 = c := rfl

private theorem stopW (pc : Nat) (h : (sAtX pc).map (fun i => (i.guard.isNone, i.op.isLocal)) =
    some (true, false)) : ∃ op, kernel.code[pc]? = some ⟨none, op⟩ ∧ op.isLocal = false :=
  evAt h

private theorem pwendF {p : Params} {L : Launch} {g : Nat} (v : V) (k : Fin 4)
    (acc : List Value) : TrkStep p L g ⟨.pwend .first, v, k, acc⟩ := by
  intro t e u d' ins hat hi hc hf hn
  obtain rfl := Option.some.inj (hc.symm.trans Shard4.code_mbarWait_36)
  obtain ⟨mb, q, ok, acq, sc, rfl, rfl⟩ := fires_mbarWait_cont hf
  obtain ⟨rfl, rfl⟩ := inv_firstF (s := .pwend .first) (v := v) (fun _ _ h => by cases h)
    (fun _ _ h => by simp [Control.midOk] at h) hi
  have htrk : ∀ r ∈ trkPF, t.regs r = some (vF3 p L g v r) := hat.2.2
  obtain ⟨⟨hpc, hfl, hsub, hacc, -⟩, -⟩ := hat
  have hpc' : t.pc = 4874 := hpc
  have hsub' : t.sub = 0 := by simpa [erase] using hsub
  have hacc' : t.acc = [] := by simpa [erase] using hacc
  have hn' : (if ok then afterRound p L g ⟨.pwend .first, v, 0, []⟩ .first
      else ⟨.pwend .first, v, 0, []⟩) = d' := by
    simpa [code, succ, dataTag] using hn
  subst hn'
  have h9 : ∀ r ∈ trkPF, r ≠ 9753 := by decide +kernel
  have hreg : ∀ r, r ≠ 9753 → (PTX.next (setReg t 9753 (.pred ok))).regs r = t.regs r := by
    intro r hr; simp [PTX.next, setReg, Function.update_of_ne hr]
  have h9753 : (PTX.next (setReg t 9753 (.pred ok))).regs 9753 = some (.pred ok) := by
    simp [PTX.next, setReg]
  have hupc : (PTX.next (setReg t 9753 (.pred ok))).pc = 4875 := by
    simp [PTX.next, setReg, hpc']
  have husub : (PTX.next (setReg t 9753 (.pred ok))).sub = 0 := by
    simpa [PTX.next, setReg] using hsub'
  have huacc : (PTX.next (setReg t 9753 (.pred ok))).acc = [] := by
    simpa [PTX.next, setReg] using hacc'
  have hufl : (PTX.next (setReg t 9753 (.pred ok))).fault = none := by
    simpa [PTX.next, setReg] using hfl
  generalize PTX.next (setReg t 9753 (.pred ok)) = u at *
  have hV0 : ∀ r ∈ 9753 :: trkPF,
      u.regs r = some (Function.update (vF3 p L g v) 9753 (.pred ok) r) := by
    intro r hr
    rcases List.mem_cons.mp hr with rfl | hr
    · simp [h9753]
    · rw [hreg r (h9 r hr), htrk r hr, Function.update_of_ne (h9 r hr)]
  cases ok
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hst := chain_steps (L := L) (g := g) sAtX_kernel [.br 9753 false 4877 false, .jump 4874]
      4875 (9753 :: trkPF) (Function.update (vF3 p L g v) 9753 (.pred false))
      ⟨⟨show brOk sAtX 4875 9753 false 4877 (9753 :: trkPF) = true by decide +kernel,
        by simp⟩, ⟨show jumpOk sAtX 4876 4874 = true by decide +kernel, trivial⟩⟩
    obtain ⟨op, hop, hl⟩ := stopW 4874 (by decide +kernel)
    refine (hst.data (u := u) hop hl hupc husub huacc hufl hV0 ?_).imp
      (fun h t' hr hs _ => h t' hr hs) id
    intro t' _ _ _ _ _ hdom r hr
    rw [hdom r (List.mem_cons_of_mem _ hr)]
    simp only [chainV, Piece.apply, Function.update_of_ne (h9 r hr)]
    rfl
  · simp only [↓reduceIte]
    have S1 : StepsTo L g 4875 4877 (9753 :: trkPF)
        (Function.update (vF3 p L g v) 9753 (.pred true)) (9753 :: trkPF) []
        (Function.update (vF3 p L g v) 9753 (.pred true)) :=
      br_steps (dom := 9753 :: trkPF) (V := Function.update (vF3 p L g v) 9753 (.pred true))
        (taken := true) sAtX_kernel br4875 (by decide +kernel) (by simp) (by simp)
    have S2 := run_steps (L := L) (g := g) sAtX_kernel feA 4877 trkPF (vF3 p L g v) okFEa
      (runReq_of_free _ _ freeFEa.1) (runFn_of_noFn _ _ freeFEa.2)
    rw [lenFEa] at S2
    have S2' := (S2.congr (V₀ := Function.update (vF3 p L g v) 9753 (.pred true))
      (fun r hr => Function.update_of_ne (h9 r hr) _ _)).of_dom (dom₀ := 9753 :: trkPF)
      (fun r hr => List.mem_cons_of_mem _ hr)
    refine post_steps (S1.comp S2') hupc husub huacc hufl hV0 ?_
    intro t1 _ h1 h2 h3 h4 h5 hd1
    have t1_57 : t1.regs 7257 = some (vFE p L g v 7257) := by
      rw [vFE_7257]; exact hd1 7257 domFEa
    have t1_56 : t1.regs 7256 = some (vFA p L g v 7256) := by
      rw [h5 7256 (by simpa using wFEa), hreg 7256 (by decide), htrk 7256 (by decide +kernel),
        vF3_7256]
    have S3 := run_steps (L := L) (g := g) sAtX_kernel itsFB' 5016 [] (fun _ => .bits 32 0)
      okFB' (runReq_of_free _ _ (by decide +kernel)) (runFn_of_noFn _ _ (by decide +kernel))
    rw [show 5016 + itsFB'.length = 5024 by decide +kernel] at S3
    refine post_steps S3 h1 h2 h3 h4 (fun _ h => by cases h) ?_
    intro t2 _ g1 g2 g3 g4 g5 _
    have t2_56 : t2.regs 7256 = some (vFA p L g v 7256) := by rw [g5 7256 wFB'.1]; exact t1_56
    have t2_57 : t2.regs 7257 = some (vFE p L g v 7257) := by rw [g5 7257 wFB'.2]; exact t1_57
    refine post_branch (sAtX_kernel _ _ br5024) (by decide +kernel) g1 g4 ?_ ?_
    · have hst := run_steps (L := L) (g := g) sAtX_kernel itsB1 5025 [7256]
        (fun _ => vFA p L g v 7256) okB1 (runReq_of_free _ _ freeB1.1)
        (runFn_of_noFn _ _ freeB1.2)
      rw [lenB1] at hst
      obtain ⟨op, hop, hl⟩ := stopW 5109 (by decide +kernel)
      refine hst.data (u := skip t2) hop hl (by simp [skip, g1]) rfl rfl
        (by simpa [skip] using g4) (fun r hr => by
          simp only [List.mem_singleton] at hr; subst hr; exact t2_56) ?_
      intro t' h1' _ _ _ hfr hdom hA
      exact trk_end hA (afterFirst_site _) (endF_m ..) (endF_l ..)
        (by rw [hfr 7256 wB1.1]; exact t2_56) (by rw [hfr 7257 wB1.2.1]; exact t2_57)
        (fun _ => (hdom 7251 wB1.2.2).trans (by rw [runV_B1]))
        (fun h => absurd (h1'.symm.trans h) (by decide))
    · have S4 := run_steps (L := L) (g := g) sAtX_kernel itsP0 6654 [] (fun _ => .bits 32 0)
        okP0 (runReq_of_free _ _ freeP0.1) (runFn_of_noFn _ _ freeP0.2)
      rw [show 6654 + itsP0.length = 6656 by decide +kernel] at S4
      refine post_steps S4 (u := { t2 with pc := 6654 }) rfl g2 g3 g4 (fun _ h => by cases h) ?_
      intro t3 _ k1 k2 k3 k4 k5 _
      have t3_56 : t3.regs 7256 = some (vFA p L g v 7256) := by rw [k5 7256 wP0.1]; exact t2_56
      have t3_57 : t3.regs 7257 = some (vFE p L g v 7257) := by rw [k5 7257 wP0.2]; exact t2_57
      refine post_branch (sAtX_kernel _ _ br6656) (by decide +kernel) k1 k4 ?_ ?_
      · have hst := run_steps (L := L) (g := g) sAtX_kernel itsP1 6657 [7256]
          (fun _ => vFA p L g v 7256) okP1 (runReq_of_free _ _ freeP1.1)
          (runFn_of_noFn _ _ freeP1.2)
        rw [lenP1] at hst
        obtain ⟨op, hop, hl⟩ := stopW 6676 (by decide +kernel)
        refine hst.data (u := skip t3) hop hl (by simp [skip, k1]) rfl rfl
          (by simpa [skip] using k4) (fun r hr => by
            simp only [List.mem_singleton] at hr; subst hr; exact t3_56) ?_
        intro t' h1' _ _ _ hfr hdom hA
        exact trk_end hA (afterFirst_site _) (endF_m ..) (endF_l ..)
          (by rw [hfr 7256 wP1.1]; exact t3_56)
          (by rw [hfr 7257 wP1.2.1]; exact t3_57) (fun h => absurd (h1'.symm.trans h) (by decide))
          (fun _ => (hdom 7255 wP1.2.2).trans (by rw [runV_P1]))
      · have hst := run_steps (L := L) (g := g) sAtX_kernel itsP2 7605 []
          (fun _ => .bits 32 0) okP2 (runReq_of_free _ _ freeP2.1) (runFn_of_noFn _ _ freeP2.2)
        rw [lenP2] at hst
        obtain ⟨op, hop, hl⟩ := stopW 7614 (by decide +kernel)
        refine hst.data (u := { t3 with pc := 7605 }) hop hl rfl k2 k3 k4
          (fun _ h => by cases h) ?_
        intro t' h1' _ _ _ hfr _ hA
        exact trk_end hA (afterFirst_site _) (endF_m ..) (endF_l ..)
          (by rw [hfr 7256 wP2.1]; exact t3_56)
          (by rw [hfr 7257 wP2.2]; exact t3_57) (fun h => absurd (h1'.symm.trans h) (by decide))
          (fun h => absurd (h1'.symm.trans h) (by decide))

end RoundFirst

open RoundFirst
section Exports
variable {p : Params} {L : Launch} {m : Mem0} {g : Nat}

theorem trkStep_narr_first (_hp : Pre p L m) (_hg : g < L.threads)
    (_hw : g % L.block / 32 < 8) (v : V) (k : Fin 4) (acc : List Value) :
    TrkStep p L g ⟨.narr .first, v, k, acc⟩ := @trkStep_narrF p L g v k acc

theorem trkStep_pst_first (_hp : Pre p L m) (_hg : g < L.threads)
    (_hw : g % L.block / 32 < 8) (q : Fin 4) (v : V) (k : Fin 4) (acc : List Value) :
    TrkStep p L g ⟨.pst .first q, v, k, acc⟩ := by
  match q with
  | 0 => exact @pstF0 p L g v k acc
  | 1 => exact @pstF1 p L g v k acc
  | 2 => exact @pstF23 p L g 2 (by decide) v k acc
  | 3 => exact @pstF23 p L g 3 (by decide) v k acc

theorem trkStep_bsync_false (hp : Pre p L m) (_hg : g < L.threads)
    (_hw : g % L.block / 32 < 8) (v : V) (k : Fin 4) (acc : List Value) :
    TrkStep p L g ⟨.bsync false, v, k, acc⟩ := @bsyncF p L m g hp v k acc

theorem trkStep_barr_false (hp : Pre p L m) (_hg : g < L.threads)
    (_hw : g % L.block / 32 < 8) (v : V) (k : Fin 4) (acc : List Value) :
    TrkStep p L g ⟨.barr false, v, k, acc⟩ := @barrF p L m g hp v k acc

theorem trkStep_pwend_first (_hp : Pre p L m) (_hg : g < L.threads)
    (_hw : g % L.block / 32 < 8) (v : V) (k : Fin 4) (acc : List Value) :
    TrkStep p L g ⟨.pwend .first, v, k, acc⟩ := @pwendF p L g v k acc

theorem trkStep_parr_first (_hp : Pre p L m) (_hg : g < L.threads)
    (_hw : g % L.block / 32 < 8) (v : V) (k : Fin 4) (acc : List Value) :
    TrkStep p L g ⟨.parr .first, v, k, acc⟩ := @parrF p L g v k acc

end Exports

end
end PTX.Kernels.TmlFa4Fwd.Proof.Softmax.Data
