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

/-! # The Bias rounds' tracked registers (`TrkStep`)

The tracked-register steps of the Bias round's sites whose successors need a data stretch: the
products, maximum and factor (`pcsBA`), the exponent stretch with its path branch (`pcsBB`,
`pcsBpA`/`pcsBpB`, `pcsBC`), the unpacks before the P stores (`pcsBU*`) and the rescaled row sum
with the round-end branches (`pcsBE`). -/

namespace PTX.Kernels.TmlFa4Fwd.Proof.Softmax.Data
open PTX PTX.V5 PTX.V5.Core PTX.V5.Cert
open PTX.Kernels.TmlFa4Fwd.Proof.Arith32
open PTX.Kernels.TmlFa4Fwd.Proof.Softmax
open PTX.Kernels.TmlFa4Fwd.Proof.SoftOps
open Cert

noncomputable section
set_option maxRecDepth 8192

namespace RoundBias

/-! ## Event continuations (from `Ref/SoftmaxDataV5.lean`) -/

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


private theorem fires_mem_store_cont {L : Launch} {g pc base w : Nat} {sp : Space}
    {a : MemAccess} {t u : TState} {e : Event}
    (hr : a.rule = some .threadAccess) (hl : a.locSpace? = some sp)
    (hb : a.addr.base = .reg base w) (hk : a.kind = .store) (hs : a.sem = .weak)
    (hlen : a.srcs.length = 1) (hsub : t.sub = 0)
    (hf : Fires pc (eventTmpl Assumptions.all L g t (.mem a)) e (some u)) :
    (∃ acc bs, e = ⟨pc, .wr acc bs⟩) ∧ u = PTX.next t := by
  change Fires pc (memTmpl Assumptions.all L g t a) e (some u) at hf
  rw [memTmpl_direct_weakStore hr hl hb hk hs] at hf
  unfold storeTmpl at hf
  cases h1 : (effAddr L g t sp base a.addr.off >>= fun loc =>
      elemAcc loc (a.elem.width / 8) a.srcs.length t.sub) with
  | error f => simp [h1, Fires] at hf
  | ok acc =>
    simp only [h1] at hf
    cases h2 : a.srcs[t.sub]? with
    | none => simp [h2, Fires] at hf
    | some o =>
      simp only [h2] at hf
      cases h3 : (readValue L g t a.elem.width o >>= storeValue a.elem.width) with
      | error f => simp [h3, Fires] at hf
      | ok v =>
        simp only [h3, Fires, afterStore, hlen, hsub, Nat.zero_add, Nat.lt_irrefl, ↓reduceIte] at hf
        exact ⟨⟨acc, v.toBytes, hf.1⟩, by cases t; simp_all [PTX.next]⟩


private theorem fires_tcWaitSt_cont {L : Launch} {g pc : Nat} {t u : TState} {e : Event}
    (hf : Fires pc (eventTmpl Assumptions.all L g t .tcWaitSt) e (some u)) :
    e = ⟨pc, .tc .waitSt⟩ ∧ u = PTX.next t := by
  simp only [eventTmpl, tcTmpl, ofExec, bind, Except.bind, pure, Except.pure] at hf
  by_cases hb : L.block % 32 = 0
  · simp only [hb, ↓reduceIte, Fires] at hf
    exact ⟨hf.1, Option.some.inj hf.2⟩
  · simp only [hb, ↓reduceIte, Fires] at hf; exact absurd hf.2 (by simp)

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


/-! ## Shard lookup -/

private def sAt (pc : Nat) : Option Instr :=
  if Shard6.basePc ≤ pc then CodeLookup.shard6Instr pc
  else if Shard5.basePc ≤ pc then CodeLookup.shard5Instr pc
  else if Shard4.basePc ≤ pc then CodeLookup.shard4Instr pc
  else CodeLookup.shard3Instr pc

private theorem sAt_kernel {pc : Nat} {ins : Instr} (h : sAt pc = some ins) :
    kernel.code[pc]? = some ins := by
  unfold sAt at h
  split_ifs at h
  · exact shard_code Shard6.shardCode_ok ((CodeLookup.shard6Instr_eq pc) ▸ h)
  · exact shard_code Shard5.shardCode_ok ((CodeLookup.shard5Instr_eq pc) ▸ h)
  · exact shard_code Shard4.shardCode_ok ((CodeLookup.shard4Instr_eq pc) ▸ h)
  · exact shard_code Shard3.shardCode_ok ((CodeLookup.shard3Instr_eq pc) ▸ h)

/-! ## Register anchors -/

private theorem pairB_reg : ∀ c : Fin 4, ∀ j : Fin 16,
    rScorePair .bias c j = 7367 + 16 * c.val + j.val := by decide +kernel

private theorem halfB_reg : ∀ c : Fin 16, ∀ h : Fin 8,
    rBiasHalf true c h = 914 + 8 * c.val + 7 - h.val := by decide +kernel

private theorem dst_regs : dstAt 35 = 1062 ∧ dstAt 3592 = 7132 ∧ dstAt 3596 = 7896 ∧
    dstAt 5535 = 634 ∧ dstAt 5103 = 632 ∧ dstAt 4398 = 1230 := by decide +kernel


/-! ## Runs with the `%tid.x` move -/

/-- The items of a one-run chain. -/
private def runItems : List Piece → List Item
  | [.run its] => its
  | _ => []

/-- The item with its `%tid.x` value set to `s`. -/
private def setS (s : Nat) : Item → Item
  | .movS d sr _ => .movS d sr s
  | it => it

/-- No `fn` item; every special-register move reads `%tid.x`. -/
private def okS : Item → Bool
  | .fn .. => false
  | .movS _ sr _ => decide (sr = ⟨.tid, some .x⟩)
  | _ => true

private theorem itemOk_setS (code : Nat → Option Instr) (pc : Nat) (dm : List Nat) (s : Nat)
    (it : Item) : itemOk code pc dm (setS s it) = itemOk code pc dm it := by
  cases it <;> rfl

private theorem dom_setS (dm : List Nat) (s : Nat) (it : Item) :
    (setS s it).dom dm = it.dom dm := by
  cases it <;> rfl

private theorem runOk_setS (code : Nat → Option Instr) (s : Nat) :
    ∀ (its : List Item) (pc : Nat) (dm : List Nat),
      runOk code pc dm (its.map (setS s)) = runOk code pc dm its
  | [], _, _ => rfl
  | it :: its, pc, dm => by
    simp only [List.map_cons, runOk, itemOk_setS, dom_setS, runOk_setS code s its]

private theorem runFn_setS {L : Launch} {g : Nat} :
    ∀ (its : List Item) (pc : Nat), its.all okS = true →
      RunFn L g pc (its.map (setS (tidX L g)))
  | [], _, _ => trivial
  | it :: its, pc, h => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    refine ⟨?_, runFn_setS its (pc + 1) h.2⟩
    cases it <;> simp_all [okS, setS, Item.FnOk]
    rfl

/-- `pcsBA s` is one run, its `%tid.x` move reading `s`. -/
private theorem pcsBA_eq (s : Nat) : pcsBA s = [.run ((runItems (pcsBA 0)).map (setS s))] := by
  rfl

private theorem okBA : runOk sAt 5279 (7257 :: domBA) (runItems (pcsBA 0)) = true := by
  decide +kernel
private theorem okSBA : (runItems (pcsBA 0)).all okS = true := by decide +kernel
private theorem lenBA : 5279 + (runItems (pcsBA 0)).length = 5682 := by decide +kernel

/-- **The products, maximum and factor stretch** (pcs 5279 to 5682). -/
private theorem stepsBA {p : Params} {L : Launch} {g : Nat} (v : V) :
    StepsTo L g 5279 5682 (7257 :: domBA) (inB p L g v)
      (runDom (7257 :: domBA) ((runItems (pcsBA 0)).map (setS (tidX L g))))
      (runW ((runItems (pcsBA 0)).map (setS (tidX L g)))) (vBA p L g v) := by
  have h := run_steps (L := L) (g := g) (fun _ _ h => sAt_kernel h)
    ((runItems (pcsBA 0)).map (setS (tidX L g))) 5279 (7257 :: domBA) (inB p L g v)
    (by rw [runOk_setS]; exact okBA) (by kernel_rfl) (runFn_setS _ _ okSBA)
  rw [List.length_map, lenBA] at h
  unfold vBA
  rw [pcsBA_eq]
  exact h


/-! ## The inputs of the Bias round's maximum stretch -/

private theorem memBA : ∀ r ∈ domBA, (7367 ≤ r ∧ r < 7431) ∨ (914 ≤ r ∧ r < 1042) ∨
    r = 1062 ∨ r = 7132 ∨ r = 7896 ∨ r = 7251 ∨ r = 7257 := by decide +kernel

private theorem pairs_of {v : V} {t : TState} (hP : ScorePairsPrefix .bias v 4 t) {r : Nat}
    (h1 : 7367 ≤ r) (h2 : r < 7431) : t.regs r = some (pairV v (r - 7367)) := by
  have hc : (r - 7367) / 16 < 4 := by omega
  have hj : (r - 7367) % 16 < 16 := Nat.mod_lt _ (by decide)
  have h := hP ⟨_, hc⟩ hc ⟨_, hj⟩
  rw [pairB_reg] at h
  have hr : 7367 + 16 * ((r - 7367) / 16) + (r - 7367) % 16 = r := by omega
  simp only [hr] at h
  rw [h]
  unfold pairV
  have he : (⟨(r - 7367) / 16 % 4, Nat.mod_lt _ (by decide)⟩ : Fin 4) = ⟨_, hc⟩ :=
    Fin.ext (Nat.mod_eq_of_lt hc)
  rw [he]

private theorem halves_of {v : V} {t : TState} (hH : BiasHalvesPrefix true v 16 t) {r : Nat}
    (h1 : 914 ≤ r) (h2 : r < 1042) :
    t.regs r = some (halfV v ((r - 914) / 8) (7 - (r - 914) % 8)) := by
  have hc : (r - 914) / 8 < 16 := by omega
  have hh : 7 - (r - 914) % 8 < 8 := by omega
  have h := hH ⟨_, hc⟩ hc ⟨_, hh⟩
  rw [halfB_reg] at h
  have hr : 914 + 8 * ((r - 914) / 8) + 7 - (7 - (r - 914) % 8) = r := by omega
  simp only [hr] at h
  rw [h]
  unfold halfV
  have he : (⟨(r - 914) / 8 % 16, Nat.mod_lt _ (by decide)⟩ : Fin 16) = ⟨_, hc⟩ :=
    Fin.ext (Nat.mod_eq_of_lt hc)
  rw [he]

private theorem inB_of {p : Params} {L : Launch} {g : Nat} {v : V} {t : TState}
    (hP : ScorePairsPrefix .bias v 4 t) (hH : BiasHalvesPrefix true v 16 t)
    (h1062 : t.regs 1062 = some (b32 (g % L.block / 32)))
    (h7132 : t.regs 7132 = some (w32 (paramW p.scaleLog2Bits)))
    (h7896 : t.regs 7896 =
      some (joinValue (w32 (paramW p.invScaleBits)) (w32 (paramW p.invScaleBits))))
    (h7251 : t.regs 7251 = some v.m) (h7257 : t.regs 7257 = some v.l) :
    ∀ r ∈ domBA, t.regs r = some (inB p L g v r) := by
  intro r hr
  rcases memBA r hr with ⟨h1, h2⟩ | ⟨h1, h2⟩ | rfl | rfl | rfl | rfl | rfl
  · rw [pairs_of hP h1 h2]; unfold inB; simp [h1, h2]
  · rw [halves_of hH h1 h2]; unfold inB
    have : ¬ (7367 ≤ r ∧ r < 7431) := by omega
    simp [this, h1, h2]
  all_goals first
    | (rw [h1062]; rfl) | (rw [h7132]; rfl) | (rw [h7896]; rfl) | (rw [h7251]; rfl)
    | (rw [h7257]; rfl)


/-! ## `barr true` → `stat false` -/

private theorem trkSB_dom : ∀ r ∈ trkSB, r ∈ runDom (7257 :: domBA) (runItems (pcsBA 0)) := by
  decide +kernel

private theorem runDom_setS (s : Nat) : ∀ (its : List Item) (dm : List Nat),
    runDom dm (its.map (setS s)) = runDom dm its
  | [], _ => rfl
  | it :: its, dm => by simp only [List.map_cons, runDom, dom_setS, runDom_setS s its]

private theorem stop5682 : ∃ op, kernel.code[5682]? = some ⟨none, op⟩ ∧ op.isLocal = false :=
  ⟨_, Shard5.code_store_12, rfl⟩

/-- A stretch to `stat false` (pc 5682) ending with the maximum stretch's values gives the
tracked registers of `stat false`. -/
private theorem trk_statB {p : Params} {L : Launch} {g : Nat} {v : V} {pc : Nat}
    {dom dom' W : List Nat} {V0 : Nat → Value}
    (h : StepsTo L g pc 5682 dom V0 dom' W (vBA p L g v)) (hdom : ∀ r ∈ trkSB, r ∈ dom')
    {u : TState} (hpc : u.pc = pc) (hsub : u.sub = 0) (hacc : u.acc = []) (hf : u.fault = none)
    (hd : ∀ r ∈ dom, u.regs r = some (V0 r)) :
    (∀ t', Relation.ReflTransGen (Tau kernel Assumptions.all L g) u t' →
      Stops kernel Assumptions.all L g t' → Trk p L g (D.mk' (.stat false) v) t') ∨
      Core.Machine.Dead (K := kernel) (A := Assumptions.all) (L := L) (g := g) u := by
  obtain ⟨op, hstop, hloc⟩ := stop5682
  refine StepsTo.data h hstop hloc hpc hsub hacc hf hd ?_
  intro t' _ _ _ _ _ hdom' r hr
  exact hdom' r (hdom r hr)

private theorem stepsBA_dom : ∀ r ∈ trkSB,
    r ∈ runDom (7257 :: domBA) ((runItems (pcsBA 0)).map (setS s)) := by
  intro r hr; rw [runDom_setS]; exact trkSB_dom r hr

/-- The facts at a Bias round's barrier states: the maximum stretch's inputs, the lane-0 test,
the tracked registers. -/
private theorem barB_facts {p : Params} {L : Launch} {g : Nat} {v : V} {k : Fin 4}
    {acc : List Value} {t : TState} {site : Site} (hs : site = .bsync true ∨ site = .barr true)
    (hat : (code p L g).AtD ⟨site, v, k, acc⟩ t) :
    (∀ r ∈ 7257 :: domBA, t.regs r = some (inB p L g v r)) ∧
    t.regs 632 = some (.pred (scmpi .ne .b (andi (tidW L g) 31) 0)) ∧
    t.regs 7251 = some v.m ∧ t.regs 7256 = some v.m ∧ t.regs 7257 = some v.l := by
  rcases hs with rfl | rfl
  all_goals
    obtain ⟨⟨-, -, -, -, hst, hsr⟩, ⟨hP, hH, -⟩, htr⟩ := hat
    obtain ⟨-, -, -, -, -, hb⟩ := hsr
    obtain ⟨-, h5103, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h3592, h3596, -⟩ := hb
    obtain ⟨h35, h3592', h3596', -, h5103', -⟩ := dst_regs
    have h1062 := hst.1
    rw [h35] at h1062
    rw [h3592'] at h3592
    rw [h3596'] at h3596
    rw [h5103'] at h5103
    have h7251 : t.regs 7251 = some v.m := htr 7251 (by simp [trk])
    have h7256 : t.regs 7256 = some v.m := htr 7256 (by simp [trk])
    have h7257 : t.regs 7257 = some v.l := htr 7257 (by simp [trk])
    refine ⟨?_, h5103, h7251, h7256, h7257⟩
    intro r hr
    rcases List.mem_cons.mp hr with rfl | hr
    · rw [h7257]; rfl
    · exact inB_of hP hH h1062 h3592 h3596 h7251 h7257 r hr

private theorem inv_first {s : Site} {v : V} {k : Fin 4} {acc : List Value}
    (hb : ∀ b c, s ≠ .bld b c) (hm : ∀ k acc, ¬ Control.midOk s k acc)
    (hi : Control.Inv (erase ⟨s, v, k, acc⟩)) : k = 0 ∧ acc = [] := by
  unfold Control.Inv erase at hi
  split at hi
  · rename_i b c h; exact absurd h (hb b c)
  · rcases hi with ⟨h1, h2, -⟩ | h
    · exact ⟨h1, h2⟩
    · exact absurd h (hm _ _)

private theorem trkStep_barr_true {p : Params} {L : Launch} {m : Mem0} {g : Nat} (_hp : Pre p L m)
    (_hg : g < L.threads) (_hw : g % L.block / 32 < 8) (v : V) (k : Fin 4) (acc : List Value) :
    TrkStep p L g ⟨.barr true, v, k, acc⟩ := by
  intro t e u d' ins hat hi hc hf hn
  obtain rfl := Option.some.inj (hc.symm.trans Shard4.code_mbarArrive_13)
  obtain rfl := fires_mbarArrive_cont hf
  simp only [code, succ, dataTag, Control.succ, erase, Option.map_some, Option.some.injEq] at hn
  subst hn
  obtain ⟨rfl, rfl⟩ := inv_first (s := .barr true) (v := v) (fun _ _ h => by cases h)
    (fun _ _ h => by simp [Control.midOk] at h) hi
  obtain ⟨hd, -⟩ := barB_facts (.inr rfl) hat
  obtain ⟨⟨hpc, hfl, hsub, hacc, -⟩, -⟩ := hat
  have hpc' : t.pc = 5278 := hpc
  refine (trk_statB (stepsBA (p := p) v) stepsBA_dom
    (u := PTX.next (mbarStateDest t (some 8315))) (by simp [PTX.next, hpc'])
    (by simpa [PTX.next, mbarStateDest, erase] using hsub)
    (by simpa [PTX.next, mbarStateDest, erase] using hacc)
    (by simpa [PTX.next, mbarStateDest] using hfl) ?_).imp (fun h t' hr hs _ => h t' hr hs) id
  intro r hr
  have hne : r ≠ 8315 := by
    intro h; subst h; revert hr; decide +kernel
  simp only [PTX.next, mbarStateDest, Function.update_of_ne hne]
  exact hd r hr

/-! ## `bsync true` -/

private theorem br5272 :
    sAt 5272 = some ⟨some (632, false), .bra 5279 false⟩ := by rfl


private def itB5273 : List Item := [.opq [633], .opq [1051], .opq [4236], .opq [4237], .opq [4238]]

private theorem okB5273 : runOk sAt 5273 [632, 7251, 7256, 7257] itB5273 = true := by
  decide +kernel

private theorem stop5278 : ∃ op, kernel.code[5278]? = some ⟨none, op⟩ ∧ op.isLocal = false :=
  ⟨_, Shard4.code_mbarArrive_13, rfl⟩

private theorem notMem632 : ∀ r ∈ 7257 :: domBA, r ≠ 632 := by decide +kernel

private theorem trkStep_bsync_true {p : Params} {L : Launch} {m : Mem0} {g : Nat} (_hp : Pre p L m)
    (_hg : g < L.threads) (_hw : g % L.block / 32 < 8) (v : V) (k : Fin 4) (acc : List Value) :
    TrkStep p L g ⟨.bsync true, v, k, acc⟩ := by
  intro t e u d' ins hat hi hc hf hn
  obtain rfl := Option.some.inj (hc.symm.trans Shard4.code_bar_7)
  obtain rfl := fires_barSyncN_cont hf
  obtain ⟨rfl, rfl⟩ := inv_first (s := .bsync true) (v := v) (fun _ _ h => by cases h)
    (fun _ _ h => by simp [Control.midOk] at h) hi
  obtain ⟨hd, h632, h7251, h7256, h7257⟩ := barB_facts (.inl rfl) hat
  obtain ⟨⟨hpc, hfl, hsub, hacc, -⟩, -⟩ := hat
  have hpc' : t.pc = 5271 := hpc
  have hsub' : t.sub = 0 := by simpa [erase] using hsub
  have hacc' : t.acc = [] := by simpa [erase] using hacc
  simp only [code, succ, dataTag, Control.succ, erase, Option.map_some, Option.some.injEq] at hn
  subst hn
  have hcode := fun pc ins (h : sAt pc = some ins) => sAt_kernel h
  by_cases hl : scmpi .ne .b (andi (tidW L g) 31) 0 = true
  · simp only [Control.D.ite, hl, ↓reduceIte]
    let V' : Nat → Value := fun r => if r = 632 then .pred true else inB p L g v r
    have h1 : StepsTo L g 5272 5279 (632 :: 7257 :: domBA) V' (632 :: 7257 :: domBA) [] V' :=
      br_steps (taken := true) hcode br5272 (by decide) List.mem_cons_self (by simp [V'])
    have h2 := ((stepsBA (p := p) (L := L) (g := g) v).congr (V₀ := V')
      (fun r hr => ite_eq_right_iff.mpr fun h => absurd h (notMem632 r hr))).of_dom
      (dom₀ := 632 :: 7257 :: domBA) (fun r hr => List.mem_cons_of_mem 632 hr)
    refine (trk_statB (h1.comp h2) stepsBA_dom (u := PTX.next t) (by simp [PTX.next, hpc'])
      hsub' hacc' hfl ?_).imp (fun h t' hr hs _ => h t' hr hs) id
    intro r hr
    rcases List.mem_cons.mp hr with rfl | hr
    · simp only [PTX.next, V', ↓reduceIte, h632, hl]
    · simp only [PTX.next, V', notMem632 r hr, ↓reduceIte]; exact hd r hr
  · simp only [Control.D.ite, hl, Bool.false_eq_true, ↓reduceIte]
    have hl' : scmpi .ne .b (andi (tidW L g) 31) 0 = false := by simpa using hl
    let V' : Nat → Value := fun r => if r = 632 then .pred false
      else if r = 7257 then v.l else v.m
    have h1 : StepsTo L g 5272 5273 [632, 7251, 7256, 7257] V' [632, 7251, 7256, 7257] [] V' :=
      br_steps (taken := false) hcode br5272 (by decide) (by simp) (by simp [V'])
    have h2 := run_steps (L := L) (g := g) hcode itB5273 5273 _ V' okB5273 rfl
      (runFn_of_noFn _ _ rfl)
    obtain ⟨op, hstop, hloc⟩ := stop5278
    refine (StepsTo.data (h1.comp h2) hstop hloc (u := PTX.next t) (by simp [PTX.next, hpc'])
      hsub' hacc' hfl ?_ ?_).imp (fun h t' hr hs _ => h t' hr hs) id
    · intro r hr
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl
      · simp only [PTX.next, V', ↓reduceIte, h632, hl']
      all_goals simp [PTX.next, V', h7251, h7256, h7257]
    · intro t' _ _ _ _ _ hdom r hr
      have hr' : r ∈ [7251, 7256, 7257] := hr
      have hm : r ∈ runDom [632, 7251, 7256, 7257] itB5273 :=
        (show ∀ r ∈ [7251, 7256, 7257], r ∈ runDom [632, 7251, 7256, 7257] itB5273 by
          decide +kernel) r hr'
      rw [hdom r hm]
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hr'
      rcases hr' with rfl | rfl | rfl <;> rfl


/-! ## Chains of pieces: appends and decided chains -/

open PTX.Assumption (SegMatch CuteSlot)

private theorem chainV_append (V : Nat → Value) : ∀ (a b : List Piece),
    chainV V (a ++ b) = chainV (chainV V a) b
  | [], _ => rfl
  | p :: a, b => chainV_append (p.apply V) a b

private theorem chainOk_append {code : Nat → Option Instr} {L : Launch} {g : Nat} :
    ∀ (a b : List Piece) (pc : Nat) (dm : List Nat) (V : Nat → Value),
      ChainOk code L g pc dm V a →
      ChainOk code L g (chainStop pc a) (chainDom dm a) (chainV V a) b →
      ChainOk code L g pc dm V (a ++ b)
  | [], _, _, _, _, _, h => h
  | _ :: a, b, _, _, _, ⟨h1, h2⟩, h => ⟨h1, chainOk_append a b _ _ _ h2 h⟩

/-- A chain of runs whose items need no value premise, software `exp2` instances and jumps,
decided (the instances' matches are a separate premise, `swList`). -/
private def okB2 (code : Nat → Option Instr) : Nat → List Nat → List Piece → Bool
  | _, _, [] => true
  | pc, dm, .run items :: ps => runOk code pc dm items && items.all reqFree && noFn items &&
      okB2 code (pc + items.length) (runDom dm items) ps
  | pc, dm, .jump tgt :: ps => jumpOk code pc tgt && okB2 code tgt dm ps
  | pc, dm, .sw m :: ps => swOk code pc dm m && okB2 code m.stop ((Piece.sw m).dom dm) ps
  | _, _, .br .. :: _ => false

/-- The software `exp2` instances of a chain with their `pc`s. -/
private def swList : Nat → List Piece → List (Nat × SegMatch CuteSlot)
  | _, [] => []
  | pc, .sw m :: ps => (pc, m) :: swList m.stop ps
  | pc, .run items :: ps => swList (pc + items.length) ps
  | _, .jump tgt :: ps => swList tgt ps
  | pc, .br p n tgt tk :: ps => swList ((Piece.br p n tgt tk).stop pc) ps

private theorem chainOk_of_okB2 {code : Nat → Option Instr} {L : Launch} {g : Nat} :
    ∀ (pc : Nat) (dm : List Nat) (V : Nat → Value) (ps : List Piece),
      okB2 code pc dm ps = true →
      (∀ q ∈ swList pc ps, PTX.Assumption.cuteExp2.matchAt kernel q.1 = some q.2) →
      ChainOk code L g pc dm V ps
  | _, _, _, [], _, _ => trivial
  | pc, dm, V, .run items :: ps, h, hm => by
    simp only [okB2, Bool.and_eq_true] at h
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
    exact ⟨⟨h1, runReq_of_free V items h2, runFn_of_noFn pc items h3⟩,
      chainOk_of_okB2 _ _ _ ps h4 hm⟩
  | pc, dm, V, .jump tgt :: ps, h, hm => by
    simp only [okB2, Bool.and_eq_true] at h
    exact ⟨h.1, chainOk_of_okB2 _ _ _ ps h.2 hm⟩
  | pc, dm, V, .sw m :: ps, h, hm => by
    simp only [okB2, Bool.and_eq_true] at h
    exact ⟨⟨h.1, hm (pc, m) List.mem_cons_self⟩,
      chainOk_of_okB2 _ _ _ ps h.2 fun q hq => hm q (List.mem_cons_of_mem _ hq)⟩
  | _, _, _, .br .. :: _, h, _ => by simp [okB2] at h

/-- A chain without software `exp2` instances. -/
private theorem chainOk_of_okB {code : Nat → Option Instr} {L : Launch} {g : Nat} {pc : Nat}
    {dm : List Nat} {V : Nat → Value} {ps : List Piece} (h : okB2 code pc dm ps = true)
    (hs : swList pc ps = []) : ChainOk code L g pc dm V ps :=
  chainOk_of_okB2 pc dm V ps h fun q hq => by rw [hs] at hq; cases hq

/-! ## `narr .bias` → `pst .bias 0`: the exponent stretch -/

/-- The registers the exponent stretch starts from. -/
private def domNB : List Nat := 7132 :: 1230 :: 634 :: trkSB

/-- The exponent stretch with its path. -/
private def psB (s : Nat) (b : Bool) : List Piece :=
  if b then pcsBB ++ .br 634 false 5977 true :: (pcsBpB ++ pcsBC s)
  else pcsBB ++ .br 634 false 5977 false :: ((pcsBpA ++ [.jump 6299]) ++ pcsBC s)

private theorem vB0_eq (p : Params) (L : Launch) (g : Nat) (v : V) (b : Bool)
    (hb : bPath p L g v = b) : vB0 p L g v = chainV (inBB p L g v) (psB (tidX L g) b) := by
  unfold vB0 psB
  rw [hb]
  cases b <;>
    simp only [Bool.false_eq_true, ↓reduceIte, List.append_assoc, List.cons_append,
      List.nil_append]

private theorem pcsBC_eq (s : Nat) : pcsBC s = [.run ((runItems (pcsBC 0)).map (setS s))] := by
  rfl

private theorem bb_ok : okB2 sAt 5684 domNB pcsBB = true := by decide +kernel
private theorem bb_sw : swList 5684 pcsBB = [] := by decide +kernel
private theorem bb_stop : chainStop 5684 pcsBB = 5815 := by decide +kernel
private theorem br_okF : brOk sAt 5815 634 false 5977 (chainDom domNB pcsBB) = true := by
  decide +kernel
private theorem bpA_ok : okB2 sAt 5816 (chainDom domNB pcsBB) (pcsBpA ++ [.jump 6299]) =
    true := by decide +kernel
private theorem bpA_sw : swList 5816 (pcsBpA ++ [.jump 6299]) = [] := by decide +kernel
private theorem bpA_stop : chainStop 5816 (pcsBpA ++ [.jump 6299]) = 6299 := by decide +kernel
private theorem bpB_ok : okB2 sAt 5977 (chainDom domNB pcsBB) pcsBpB = true := by decide +kernel
private theorem bpB_stop : chainStop 5977 pcsBpB = 6299 := by decide +kernel
private theorem bc_okF : runOk sAt 6299 (chainDom (chainDom domNB pcsBB)
    (pcsBpA ++ [.jump 6299])) (runItems (pcsBC 0)) = true := by decide +kernel
private theorem bc_okT : runOk sAt 6299 (chainDom (chainDom domNB pcsBB) pcsBpB)
    (runItems (pcsBC 0)) = true := by decide +kernel
private theorem bc_okS : (runItems (pcsBC 0)).all okS = true := by decide +kernel
private theorem stopF : chainStop 5684 (psB 0 false) = 6508 := by decide +kernel
private theorem stopT : chainStop 5684 (psB 0 true) = 6508 := by decide +kernel
private theorem domF : (trk (.pst .bias 0)).all (chainDom domNB (psB 0 false)).contains = true :=
  by decide +kernel
private theorem domT : (trk (.pst .bias 0)).all (chainDom domNB (psB 0 true)).contains = true :=
  by decide +kernel

private theorem bpB_sw : ∀ q ∈ swList 5977 pcsBpB,
    PTX.Assumption.cuteExp2.matchAt kernel q.1 = some q.2 := by
  have h : swList 5977 pcsBpB = [(6059, m6059), (6091, m6091), (6131, m6131), (6153, m6153),
      (6193, m6193), (6215, m6215), (6255, m6255), (6277, m6277)] := rfl
  intro q hq
  rw [h] at hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [swMatch_6059, swMatch_6091, swMatch_6131, swMatch_6153, swMatch_6193, swMatch_6215,
    swMatch_6255, swMatch_6277]

private theorem vBA_7132 (p : Params) (L : Launch) (g : Nat) (v : V) :
    vBA p L g v 7132 = w32 (paramW p.scaleLog2Bits) := by kernel_rfl

private theorem bb_634 (p : Params) (L : Launch) (g : Nat) (v : V) :
    chainV (inBB p L g v) pcsBB 634 = .pred (bPath p L g v) := by kernel_rfl

private theorem trkSB_ne : ∀ r ∈ trkSB, r ≠ 1230 ∧ r ≠ 634 := by decide +kernel

private theorem bc_chain {L : Launch} {g : Nat} {V : Nat → Value} {dm : List Nat}
    (hok : runOk sAt 6299 dm (runItems (pcsBC 0)) = true) :
    ChainOk sAt L g 6299 dm V (pcsBC (tidX L g)) := by
  rw [pcsBC_eq]
  exact ⟨⟨by rw [runOk_setS]; exact hok, by kernel_rfl, runFn_setS _ _ bc_okS⟩, trivial⟩

private theorem tailF {L : Launch} {g : Nat} (V : Nat → Value) :
    ChainOk sAt L g 5816 (chainDom domNB pcsBB) V ((pcsBpA ++ [.jump 6299]) ++ pcsBC (tidX L g)) :=
  chainOk_append _ _ _ _ _ (chainOk_of_okB bpA_ok bpA_sw) (by rw [bpA_stop]; exact bc_chain bc_okF)

private theorem tailT {L : Launch} {g : Nat} (V : Nat → Value) :
    ChainOk sAt L g 5977 (chainDom domNB pcsBB) V (pcsBpB ++ pcsBC (tidX L g)) :=
  chainOk_append _ _ _ _ _ (chainOk_of_okB2 _ _ _ _ bpB_ok bpB_sw)
    (by rw [bpB_stop]; exact bc_chain bc_okT)

private theorem chainOk_B (p : Params) (L : Launch) (g : Nat) (v : V) (b : Bool)
    (hb : chainV (inBB p L g v) pcsBB 634 = .pred b) :
    ChainOk sAt L g 5684 domNB (inBB p L g v) (psB (tidX L g) b) := by
  cases b
  · refine chainOk_append _ _ _ _ _ (chainOk_of_okB bb_ok bb_sw) ?_
    rw [bb_stop]
    exact ⟨⟨br_okF, by rw [hb]; rfl⟩, tailF _⟩
  · refine chainOk_append _ _ _ _ _ (chainOk_of_okB bb_ok bb_sw) ?_
    rw [bb_stop]
    exact ⟨⟨br_okF, by rw [hb]; rfl⟩, tailT _⟩

private theorem stop6508 : ∃ op, kernel.code[6508]? = some ⟨none, op⟩ ∧ op.isLocal = false :=
  ⟨_, Shard5.code_tc_29, rfl⟩

private theorem stopB (s : Nat) (b : Bool) : chainStop 5684 (psB s b) = 6508 := by
  cases b
  · exact stopF
  · exact stopT

private theorem domB (s : Nat) (b : Bool) :
    (trk (.pst .bias 0)).all (chainDom domNB (psB s b)).contains = true := by
  cases b
  · exact domF
  · exact domT


private theorem rtg_stuckP {L : Launch} {g : Nat} {u t' : TState} {op : Op}
    (hc : kernel.code[u.pc]? = some ⟨none, op⟩) (hl : op.isLocal = false)
    (hf : u.fault = none) (hr : Relation.ReflTransGen (Tau kernel Assumptions.all L g) u t') :
    t' = u := by
  rcases Relation.ReflTransGen.cases_head hr with rfl | ⟨x, hx, -⟩
  · rfl
  · exfalso
    unfold Tau out at hx
    simp [hf, hc, guardHolds, pure, Except.pure, hl] at hx

private theorem evAtP {pc : Nat}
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
    exact ⟨op, sAt_kernel hs, hl⟩

/-! ## Runs: appends and frames -/

private theorem runV_appendB (V : Nat → Value) : ∀ (a b : List Item),
    runV V (a ++ b) = runV (runV V a) b
  | [], _ => rfl
  | it :: a, b => runV_appendB (it.upd V) a b

/-- The row-sum stretch before the round-end test (pcs 6561 to 6650). -/
private def preBE : List Item := (runItems pcsBE).take 90

/-- The row-sum stretch with the round-end test's predicate opaque. -/
private def itsBE : List Item := preBE ++ [.opq [642], .mov 7251 7256]

private theorem dropBE (X : Nat → Value) : runV X ((runItems pcsBE).drop 90) 7257 = X 7257 := by
  kernel_rfl

private theorem vBE_run (p : Params) (L : Launch) (g : Nat) (v : V) :
    vBE p L g v = runV (vB3 p L g v) (runItems pcsBE) := rfl

private theorem vBE_7257 (p : Params) (L : Launch) (g : Nat) (v : V) :
    vBE p L g v 7257 = runV (vB3 p L g v) preBE 7257 := by
  rw [vBE_run, ← List.take_append_drop 90 (runItems pcsBE), runV_appendB, dropBE]
  rfl

private theorem preBE_7256 (W : Nat → Value) : runV W preBE 7256 = W 7256 := by kernel_rfl

private theorem itsBE_7257 (W : Nat → Value) : runV W itsBE 7257 = runV W preBE 7257 := by
  unfold itsBE; rw [runV_appendB]; rfl
private theorem itsBE_7256 (W : Nat → Value) : runV W itsBE 7256 = W 7256 := by
  unfold itsBE; rw [runV_appendB, ← preBE_7256 W]; rfl
private theorem itsBE_7251 (W : Nat → Value) : runV W itsBE 7251 = W 7256 := by
  unfold itsBE; rw [runV_appendB, ← preBE_7256 W]; rfl

private theorem bu1_7256 (W : Nat → Value) : chainV W pcsBU1 7256 = W 7256 := by kernel_rfl
private theorem bu2_7256 (W : Nat → Value) : chainV W pcsBU2 7256 = W 7256 := by kernel_rfl
private theorem bu3_7256 (W : Nat → Value) : chainV W pcsBU3 7256 = W 7256 := by kernel_rfl
private theorem psBT_7256 (W : Nat → Value) (s : Nat) : chainV W (psB s true) 7256 = W 7256 := by
  kernel_rfl
private theorem psBF_7256 (W : Nat → Value) (s : Nat) : chainV W (psB s false) 7256 = W 7256 := by
  kernel_rfl

private theorem vB3_def (p : Params) (L : Launch) (g : Nat) (v : V) :
    vB3 p L g v = chainV (vB2 p L g v) pcsBU3 := by
  unfold vB3; rfl
private theorem vB2_def (p : Params) (L : Launch) (g : Nat) (v : V) :
    vB2 p L g v = chainV (vB1 p L g v) pcsBU2 := by
  unfold vB2; rfl
private theorem vB1_def (p : Params) (L : Launch) (g : Nat) (v : V) :
    vB1 p L g v = chainV (vB0 p L g v) pcsBU1 := by
  unfold vB1; rfl

private theorem vB3_7256 (p : Params) (L : Launch) (g : Nat) (v : V) :
    vB3 p L g v 7256 = vBA p L g v 7256 := by
  rw [vB3_def, bu3_7256, vB2_def, bu2_7256, vB1_def, bu1_7256]
  obtain ⟨b, hb⟩ : ∃ b, bPath p L g v = b := ⟨_, rfl⟩
  rw [vB0_eq p L g v b hb]
  have h : inBB p L g v 7256 = vBA p L g v 7256 := by simp [inBB]
  cases b
  · rw [psBF_7256, h]
  · rw [psBT_7256, h]

/-! ## The round end -/

private theorem rtg_after {L : Launch} {g : Nat} {a b c : TState}
    (hab : Relation.ReflTransGen (Tau kernel Assumptions.all L g) a b)
    (hac : Relation.ReflTransGen (Tau kernel Assumptions.all L g) a c)
    (hc : Stops kernel Assumptions.all L g c) :
    Relation.ReflTransGen (Tau kernel Assumptions.all L g) b c := by
  rcases rtg_tau_total hab hac with h | h
  · exact h
  · rcases Relation.ReflTransGen.cases_head h with rfl | ⟨d, hd, -⟩
    · exact .refl
    · exact absurd hd (not_tau_of_stops hc)

private theorem dead_mono {L : Launch} {g : Nat} {a b : TState}
    (hab : Relation.ReflTransGen (Tau kernel Assumptions.all L g) a b)
    (hd : Machine.Dead (K := kernel) (A := Assumptions.all) (L := L) (g := g) b) :
    Machine.Dead (K := kernel) (A := Assumptions.all) (L := L) (g := g) a := by
  obtain ⟨u, f, hu, ho⟩ := hd
  exact ⟨u, f, hab.trans hu, ho⟩

/-- A guarded branch steps to its target or the next instruction (or the thread is dead). -/
private theorem bra_tau {L : Launch} {g : Nat} {t : TState} {p tgt : Nat} {neg uni : Bool}
    (hk : kernel.code[t.pc]? = some ⟨some (p, neg), .bra tgt uni⟩)
    (hpc : t.pc ∉ Assumptions.swExp2Sites) (hf : t.fault = none) (hsub : t.sub = 0)
    (hacc : t.acc = []) :
    (Tau kernel Assumptions.all L g t { t with pc := tgt }) ∨
      (Tau kernel Assumptions.all L g t { t with pc := t.pc + 1 }) ∨
      Machine.Dead (K := kernel) (A := Assumptions.all) (L := L) (g := g) t := by
  cases hg : guardHolds t (some (p, neg)) with
  | error f =>
    exact .inr (.inr (Machine.dead_of_ub (f := f) (by simp [out, hf, hk, hg])))
  | ok b =>
    cases b with
    | false =>
      have ht : Tau kernel Assumptions.all L g t (skip t) := by
        simp [Tau, out, hf, hk, hg]
      refine .inr (.inl ?_)
      have : skip t = { t with pc := t.pc + 1 } := by
        simp only [skip, hsub, hacc]
      rwa [this] at ht
    | true =>
      refine .inl ?_
      simp only [Tau, out, hf, hk, hg]
      simp [execA_core hpc (op := .bra tgt uni) rfl, V5.Cert.execLocal_bra, Op.isLocal, pure,
        Except.pure, hf]

/-- The successor of a state with a local step on the way to a stop. -/
private theorem rtg_next {L : Launch} {g : Nat} {a x c : TState}
    (hax : Tau kernel Assumptions.all L g a x)
    (hac : Relation.ReflTransGen (Tau kernel Assumptions.all L g) a c)
    (hc : Stops kernel Assumptions.all L g c) :
    Relation.ReflTransGen (Tau kernel Assumptions.all L g) x c :=
  rtg_after (.single hax) hac hc

private theorem code6653 : sAt 6653 = some ⟨some (642, false), .bra 5032 false⟩ := by rfl
private theorem code6656 : sAt 6656 = some ⟨some (643, false), .bra 7605 false⟩ := by rfl
private theorem nsw6653 : 6653 ∉ Assumptions.swExp2Sites := by decide +kernel
private theorem nsw6656 : 6656 ∉ Assumptions.swExp2Sites := by decide +kernel
private theorem ev5109 : ∃ op, kernel.code[5109]? = some ⟨none, op⟩ ∧ op.isLocal = false :=
  evAtP (by decide +kernel)
private theorem ev7614 : ∃ op, kernel.code[7614]? = some ⟨none, op⟩ ∧ op.isLocal = false :=
  evAtP (by decide +kernel)
private theorem ev6676 : ∃ op, kernel.code[6676]? = some ⟨none, op⟩ ∧ op.isLocal = false :=
  evAtP (by decide +kernel)

private def itsT1 : List Item := [.opq [1491], .opq [643]]
private def itsT2 : List Item := [.opq [7254], .opq [7133], .opq [8692], .mov 7255 7256,
  .opq [644], .opq [5176], .opq [5177], .opq [5178], .opq [5179], .opq [5180], .opq [5181],
  .opq [5182], .opq [5183], .opq [5184], .opq [5185], .opq [1055], .opq [5186], .opq [5187],
  .opq [5126]]
private def itsA : List Item := [.opq [631], .opq [3966], .opq [3967], .opq [3968],
  .opq [3969], .opq [3970], .opq [3971], .opq [3972], .opq [3973], .opq [3974], .opq [3975],
  .opq [3976], .opq [3977], .opq [3978], .opq [3979], .opq [3980], .opq [3981], .opq [3982],
  .opq [3983], .opq [3984], .opq [3985], .opq [3986], .opq [3987], .opq [3988], .opq [3989],
  .opq [3990], .opq [3991], .opq [3992], .opq [3993], .opq [3994], .opq [3995], .opq [3996],
  .opq [3997], .opq [3998], .opq [3999], .opq [4000], .opq [4001], .opq [4002], .opq [4003],
  .opq [4004], .opq [4005], .opq [4006], .opq [4007], .opq [4008], .opq [4009], .opq [4010],
  .opq [4011], .opq [4012], .opq [4013], .opq [4014], .opq [4015], .opq [4016], .opq [4017],
  .opq [4018], .opq [4019], .opq [4020], .opq [4021], .opq [4022], .opq [4023], .opq [4024],
  .opq [4025], .opq [4026], .opq [4027], .opq [4028], .opq [4029], .opq [4030], .opq [4031],
  .opq [4032], .opq [4033], .opq [4034], .opq [4035], .opq [632], .opq [7249], .opq [1050],
  .opq [4036], .opq [4037], .opq [3964]]
private def itsC : List Item := [.opq [7151], .opq [652], .opq [653], .opq [5809], .opq [5810],
  .opq [5811], .opq [5812], .opq [5813], .opq [5814]]
private theorem tA_ok : runOk sAt 5032 [7251, 7256, 7257] itsA = true := by decide +kernel
private theorem tC_ok : runOk sAt 7605 [7251, 7256, 7257] itsC = true := by decide +kernel
private theorem tA_dom : runDom [7251, 7256, 7257] itsA = [7251, 7256, 7257] := by decide +kernel
private theorem tC_dom : runDom [7251, 7256, 7257] itsC = [7251, 7256, 7257] := by decide +kernel
private theorem t1_ok : runOk sAt 6654 [7251, 7256, 7257] itsT1 = true := by decide +kernel
private theorem t2_ok : runOk sAt 6657 [7251, 7256, 7257] itsT2 = true := by decide +kernel
private theorem t1_dom : runDom [7251, 7256, 7257] itsT1 = [7251, 7256, 7257] := by decide +kernel
private theorem t2_dom : ∀ r ∈ [7255, 7256, 7257], r ∈ runDom [7251, 7256, 7257] itsT2 := by
  decide +kernel

/-- The registers of the round end. -/
private def endV (a c : Value) (r : Nat) : Value := if r = 7257 then c else a

/-- **The round end** (pc 6653): the branch back to the Bias rounds (5109), to the final
statistics (7614) or through the plain-round entry (6676, copying `%r6196` to `%r6195`). -/
private theorem tailB {L : Launch} {g : Nat} {u t1 t' : TState} {a c : Value}
    (hD : ¬ Machine.Dead (K := kernel) (A := Assumptions.all) (L := L) (g := g) u)
    (h1 : Relation.ReflTransGen (Tau kernel Assumptions.all L g) u t1) (hpc : t1.pc = 6653)
    (hsub : t1.sub = 0) (hacc : t1.acc = []) (hf : t1.fault = none)
    (h7251 : t1.regs 7251 = some a) (h7256 : t1.regs 7256 = some a)
    (h7257 : t1.regs 7257 = some c)
    (hr : Relation.ReflTransGen (Tau kernel Assumptions.all L g) u t')
    (hs : Stops kernel Assumptions.all L g t') :
    (t'.pc = 5109 ∨ t'.pc = 7614 ∨ t'.pc = 6676) ∧
      (∀ r ∈ [7251, 7256, 7257], t'.pc ≠ 6676 → t'.regs r = some (endV a c r)) ∧
      (∀ r ∈ [7255, 7256, 7257], t'.pc = 6676 → t'.regs r = some (endV a c r)) := by
  have h1t := rtg_after h1 hr hs
  have hk : kernel.code[t1.pc]? = some ⟨some (642, false), .bra 5032 false⟩ := by
    rw [hpc]; exact sAt_kernel code6653
  have hd1 : ∀ r ∈ [7251, 7256, 7257], t1.regs r = some (endV a c r) := by
    intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact h7251
    · exact h7256
    · exact h7257
  rcases bra_tau hk (by rw [hpc]; exact nsw6653) hf hsub hacc with ht | ht | hdd
  · -- back to the Bias rounds
    have hx := rtg_next ht h1t hs
    have hstA := run_steps (code := sAt) (L := L) (g := g) (fun _ _ h => sAt_kernel h) itsA
      5032 [7251, 7256, 7257] (endV a c) tA_ok rfl (runFn_of_noFn _ _ rfl)
    rcases hstA { t1 with pc := 5032 } rfl hsub hacc hf (fun r hr => hd1 r hr) with
      ⟨x2, hr2, hpc2, -, -, hf2, -, hd2⟩ | hdd
    swap
    · exact absurd (dead_mono (h1.tail ht) hdd) hD
    have hx2 := rtg_after hr2 hx hs
    have hpc2' : x2.pc = 5109 := hpc2
    rw [tA_dom] at hd2
    obtain ⟨op, hop, hl⟩ := ev5109
    obtain rfl := rtg_stuckP (u := x2) (by rw [hpc2']; exact hop) hl hf2 hx2
    exact ⟨.inl hpc2', fun r hr _ => hd2 r hr, fun _ _ h => by rw [hpc2'] at h; cases h⟩
  · have hx := rtg_next ht h1t hs
    set x1 : TState := { t1 with pc := t1.pc + 1 }
    let V : Nat → Value := endV a c
    have hst := run_steps (code := sAt) (L := L) (g := g) (fun _ _ h => sAt_kernel h) itsT1
      6654 [7251, 7256, 7257] V t1_ok rfl (runFn_of_noFn _ _ rfl)
    rcases hst x1 (by simp [x1, hpc]) hsub hacc hf (fun r hr => hd1 r hr) with
      ⟨x2, hr2, hpc2, hsub2, hacc2, hf2, -, hd2⟩ | hdd
    swap
    · exact absurd (dead_mono (h1.tail ht) hdd) hD
    have hx2 := rtg_after hr2 hx hs
    have hpc2' : x2.pc = 6656 := hpc2
    rw [t1_dom] at hd2
    have hk2 : kernel.code[x2.pc]? = some ⟨some (643, false), .bra 7605 false⟩ := by
      rw [hpc2']; exact sAt_kernel code6656
    rcases bra_tau hk2 (by rw [hpc2']; exact nsw6656) hf2 hsub2 hacc2 with ht2 | ht2 | hdd
    · have hx3 := rtg_next ht2 hx2 hs
      have hstC := run_steps (code := sAt) (L := L) (g := g) (fun _ _ h => sAt_kernel h) itsC
        7605 [7251, 7256, 7257] (endV a c) tC_ok rfl (runFn_of_noFn _ _ rfl)
      rcases hstC { x2 with pc := 7605 } rfl hsub2 hacc2 hf2 (fun r hr => hd2 r hr) with
        ⟨x4, hr4, hpc4, -, -, hf4, -, hd4⟩ | hdd
      swap
      · exact absurd (dead_mono ((h1.tail ht).trans (hr2.tail ht2)) hdd) hD
      have hx4 := rtg_after hr4 hx3 hs
      have hpc4' : x4.pc = 7614 := hpc4
      rw [tC_dom] at hd4
      obtain ⟨op, hop, hl⟩ := ev7614
      obtain rfl := rtg_stuckP (u := x4) (by rw [hpc4']; exact hop) hl hf4 hx4
      exact ⟨.inr (.inl hpc4'), fun r hr _ => hd4 r hr, fun _ _ h => by rw [hpc4'] at h; cases h⟩
    · have hx3 := rtg_next ht2 hx2 hs
      have hst2 := run_steps (code := sAt) (L := L) (g := g) (fun _ _ h => sAt_kernel h) itsT2
        6657 [7251, 7256, 7257] V t2_ok rfl (runFn_of_noFn _ _ rfl)
      rcases hst2 { x2 with pc := x2.pc + 1 } (by simp [hpc2']) hsub2 hacc2 hf2
        (fun r hr => hd2 r hr) with ⟨x4, hr4, hpc4, -, -, hf4, -, hd4⟩ | hdd
      swap
      · exact absurd (dead_mono ((h1.tail ht).trans (hr2.tail ht2)) hdd) hD
      have hx4 := rtg_after hr4 hx3 hs
      have hpc4' : x4.pc = 6676 := hpc4
      obtain ⟨op, hop, hl⟩ := ev6676
      obtain rfl := rtg_stuckP (u := x4) (by rw [hpc4']; exact hop) hl hf4 hx4
      refine ⟨.inr (.inr hpc4'), fun _ _ h => absurd hpc4' h, fun r hr _ => ?_⟩
      rw [hd4 r (t2_dom r hr)]
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl <;> rfl
    · exact absurd (dead_mono ((h1.tail ht).trans hr2) hdd) hD
  · exact absurd (dead_mono h1 hdd) hD



private theorem tblB0 (p : Params) (L : Launch) (g : Nat) (w : V) :
    tbl p L g (.pst .bias 0) w = vB0 p L g w :=
  funext fun _ => by simp only [tbl.eq_def]
private theorem tblB1 (p : Params) (L : Launch) (g : Nat) (w : V) :
    tbl p L g (.pst .bias 1) w = vB1 p L g w := rfl
private theorem tblB2 (p : Params) (L : Launch) (g : Nat) (w : V) :
    tbl p L g (.pst .bias 2) w = vB2 p L g w := rfl

/-- The exponent stretch as a stretch. -/
private theorem stepsNB (p : Params) (L : Launch) (g : Nat) (v : V) (b : Bool)
    (hb : bPath p L g v = b) :
    StepsTo L g 5684 6508 domNB (inBB p L g v) (chainDom domNB (psB (tidX L g) b))
      (chainW (psB (tidX L g) b)) (vB0 p L g v) := by
  have h := chain_steps (code := sAt) (L := L) (g := g) (fun _ _ h => sAt_kernel h) _ _ _ _
    (chainOk_B p L g v b (by rw [bb_634, hb]))
  rw [stopB, ← vB0_eq p L g v b hb] at h
  exact h

/-- **`narr .bias`**: the exponent stretch (with its path branch) to the first P store. -/
private theorem trkStep_narr_bias {p : Params} {L : Launch} {m : Mem0} {g : Nat} (_hp : Pre p L m)
    (_hg : g < L.threads) (_hw : g % L.block / 32 < 8) (v : V) (k : Fin 4) (acc : List Value) :
    TrkStep p L g ⟨.narr .bias, v, k, acc⟩ := by
  intro t e u d' ins hat hi hc hf hn
  obtain rfl := Option.some.inj (hc.symm.trans Shard5.code_bar_8)
  obtain rfl := fires_barArrive_cont hf
  simp only [code, succ, dataTag, Control.succ, erase, Option.map_some, Option.some.injEq] at hn
  subst hn
  obtain ⟨rfl, rfl⟩ := inv_first (s := .narr .bias) (v := v) (fun _ _ h => by cases h)
    (fun _ _ h => by simp [Control.midOk] at h) hi
  obtain ⟨⟨hpc, hfl, hsub, hacc, -, hsr⟩, hneg, htr⟩ := hat
  obtain ⟨-, -, -, -, -, hb⟩ := hsr
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h3592, -, -, -, -, -, -, h5535,
    -⟩ := hb
  obtain ⟨-, h3592', -, h5535', -, h4398⟩ := dst_regs
  rw [h3592'] at h3592
  rw [h5535'] at h5535
  have hpc' : t.pc = 5683 := hpc
  have h634 := h5535 (show 5535 < 5683 by decide)
  have hneg' : t.regs 1230 = some (negS p) := by
    have h : t.regs rNegScale = some (negS p) := hneg
    rwa [rNegScale, h4398] at h
  have hd : ∀ r ∈ domNB, (PTX.next t).regs r = some (inBB p L g v r) := by
    intro r hr
    simp only [domNB, List.mem_cons] at hr
    rcases hr with rfl | rfl | rfl | hr
    · rw [show (PTX.next t).regs 7132 = t.regs 7132 from rfl, h3592]
      simp only [inBB, show (7132 : Nat) ≠ 1230 by decide, show (7132 : Nat) ≠ 634 by decide,
        ↓reduceIte, vBA_7132]
    · exact hneg'
    · rw [show (PTX.next t).regs 634 = t.regs 634 from rfl, h634]; rfl
    · obtain ⟨h1, h2⟩ := trkSB_ne r hr
      simp only [inBB, h1, h2, ↓reduceIte]
      exact htr r hr
  have hst := stepsNB p L g v _ rfl
  obtain ⟨op, hop, hloc⟩ := stop6508
  have hsub' : (PTX.next t).sub = 0 := hsub
  have hacc' : (PTX.next t).acc = [] := hacc
  have hpcn : (PTX.next t).pc = 5684 := by
    rw [show (PTX.next t).pc = t.pc + 1 from rfl, hpc']
  refine (hst.data hop hloc hpcn hsub' hacc' hfl hd (P := Trk p L g (D.mk' (.pst .bias 0) v))
    (fun t' _ _ _ _ _ hdom r hr => ?_)).imp (fun h t' hr hs _ => h t' hr hs) id
  show t'.regs r = some (tbl p L g (.pst .bias 0) v r)
  rw [tblB0]
  exact hdom r (List.contains_iff_mem.mp (List.all_eq_true.mp (domB _ _) r hr))


/-! ## Generic tracked steps -/

/-- A state at an event instruction has no local step. -/
private theorem rtg_stuckB {L : Launch} {g : Nat} {u t' : TState} {op : Op}
    (hc : kernel.code[u.pc]? = some ⟨none, op⟩) (hl : op.isLocal = false)
    (hf : u.fault = none) (hr : Relation.ReflTransGen (Tau kernel Assumptions.all L g) u t') :
    t' = u := by
  rcases Relation.ReflTransGen.cases_head hr with rfl | ⟨x, hx, -⟩
  · rfl
  · exfalso
    unfold Tau out at hx
    simp [hf, hc, guardHolds, pure, Except.pure, hl] at hx

/-- An event instruction at `pc` (decided on the shards). -/
private theorem evAtB {pc : Nat}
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
    exact ⟨op, sAt_kernel hs, hl⟩

/-- A tracked step without local steps. -/
private theorem trk_stayB {p : Params} {L : Launch} {g : Nat} {d d' : D} {t u : TState} {op : Op}
    (hc : kernel.code[u.pc]? = some ⟨none, op⟩) (hl : op.isLocal = false)
    (hf : u.fault = none) (hreg : u.regs = t.regs) (ht : Trk p L g d t)
    (hsub : ∀ r ∈ trk d'.site, r ∈ trk d.site ∧ tbl p L g d'.site d'.v r = tbl p L g d.site d.v r) :
    ∀ t', Relation.ReflTransGen (Tau kernel Assumptions.all L g) u t' →
      Stops kernel Assumptions.all L g t' → Trk p L g d' t' := by
  intro t' hr _ r hr'
  rw [rtg_stuckB hc hl hf hr, hreg, (hsub r hr').2]
  exact ht r (hsub r hr').1

/-- A tracked step along a decided chain from the source's tracked registers. -/
private theorem trk_chainB {p : Params} {L : Launch} {g : Nat} {d d' : D} {u : TState}
    {pc stop : Nat} {ps : List Piece} (hok : okB2 sAt pc (trk d.site) ps = true)
    (hsw : swList pc ps = []) (hstop : chainStop pc ps = stop)
    (hev : ∃ op, kernel.code[stop]? = some ⟨none, op⟩ ∧ op.isLocal = false)
    (hdom : (trk d'.site).all (chainDom (trk d.site) ps).contains = true)
    (htbl : ∀ r, tbl p L g d'.site d'.v r = chainV (tbl p L g d.site d.v) ps r)
    (hpc : u.pc = pc) (hsub : u.sub = 0) (hacc : u.acc = []) (hf : u.fault = none)
    (hd : ∀ r ∈ trk d.site, u.regs r = some (tbl p L g d.site d.v r)) :
    (∀ t', Relation.ReflTransGen (Tau kernel Assumptions.all L g) u t' →
      Stops kernel Assumptions.all L g t' → Trk p L g d' t') ∨
      Core.Machine.Dead (K := kernel) (A := Assumptions.all) (L := L) (g := g) u := by
  have hst := chain_steps (code := sAt) (L := L) (g := g) (fun _ _ h => sAt_kernel h) ps pc
    (trk d.site) (tbl p L g d.site d.v) (chainOk_of_okB hok hsw)
  rw [hstop] at hst
  obtain ⟨op, hop, hloc⟩ := hev
  exact hst.data hop hloc hpc hsub hacc hf hd (P := Trk p L g d')
    (fun t' _ _ _ _ _ hdm r hr => by
      rw [htbl]; exact hdm r (List.contains_iff_mem.mp (List.all_eq_true.mp hdom r hr)))

private theorem liftCtl_mkB (d : D) (s : Site) :
    liftCtl d (Control.D.mk' s d.v.ctl) = D.mk' s d.v := rfl

/-! ## The P part of the Bias round -/

private theorem hookB (pc : Nat) :
    Assumptions.all.any (·.tcStWaitLd pc) = Assumptions.delayedTmemSites.contains pc :=
  Assumptions.all_tcStWaitLd pc

private theorem bu1_ok : okB2 sAt 6509 (trk (.pst .bias 0)) pcsBU1 = true := by decide +kernel
private theorem bu2_ok : okB2 sAt 6518 (trk (.pst .bias 1)) pcsBU2 = true := by decide +kernel
private theorem bu3_ok : okB2 sAt 6533 (trk (.parr .bias)) pcsBU3 = true := by decide +kernel
private theorem bu1_sw : swList 6509 pcsBU1 = [] := by decide +kernel
private theorem bu2_sw : swList 6518 pcsBU2 = [] := by decide +kernel
private theorem bu3_sw : swList 6533 pcsBU3 = [] := by decide +kernel
private theorem bu1_stop : chainStop 6509 pcsBU1 = 6517 := by decide +kernel
private theorem bu2_stop : chainStop 6518 pcsBU2 = 6526 := by decide +kernel
private theorem bu3_stop : chainStop 6533 pcsBU3 = 6541 := by decide +kernel
private theorem bu1_dom :
    (trk (.pst .bias 1)).all (chainDom (trk (.pst .bias 0)) pcsBU1).contains = true := by
  decide +kernel
private theorem bu2_dom :
    (trk (.pst .bias 2)).all (chainDom (trk (.pst .bias 1)) pcsBU2).contains = true := by
  decide +kernel
private theorem bu3_dom :
    (trk (.pst .bias 3)).all (chainDom (trk (.parr .bias)) pcsBU3).contains = true := by
  decide +kernel
private theorem ev6517 : ∃ op, kernel.code[6517]? = some ⟨none, op⟩ ∧ op.isLocal = false :=
  evAtB (by decide +kernel)
private theorem ev6526 : ∃ op, kernel.code[6526]? = some ⟨none, op⟩ ∧ op.isLocal = false :=
  evAtB (by decide +kernel)
private theorem ev6527 : ∃ op, kernel.code[6527]? = some ⟨none, op⟩ ∧ op.isLocal = false :=
  evAtB (by decide +kernel)
private theorem ev6541 : ∃ op, kernel.code[6541]? = some ⟨none, op⟩ ∧ op.isLocal = false :=
  evAtB (by decide +kernel)
private theorem ev6542 : ∃ op, kernel.code[6542]? = some ⟨none, op⟩ ∧ op.isLocal = false :=
  evAtB (by decide +kernel)
private theorem hk6508 : Assumptions.delayedTmemSites.contains 6508 = true := by decide +kernel
private theorem hk6517 : Assumptions.delayedTmemSites.contains 6517 = false := by decide +kernel
private theorem hk6526 : Assumptions.delayedTmemSites.contains 6526 = false := by decide +kernel
private theorem hk6541 : Assumptions.delayedTmemSites.contains 6541 = false := by decide +kernel

private theorem pstB0 {p : Params} {L : Launch} {g : Nat} (v : V) (k : Fin 4)
    (acc : List Value) : TrkStep p L g ⟨.pst .bias 0, v, k, acc⟩ := by
  intro t e u d' ins hat hi hc hf hn
  obtain rfl := Option.some.inj (hc.symm.trans Shard5.code_tc_29)
  have hcont := fires_tcSt_cont hf
  have hpc : t.pc = 6508 := hat.1.1
  have hsub : t.sub = k.val := hat.1.2.2.1
  have hacc0 : acc = [] := by
    rcases hi with ⟨-, h, -⟩ | h
    · simpa [erase] using h
    · simp only [erase, Control.midOk] at h; exact h.2
  have hacc : t.acc = [] := by rw [hat.1.2.2.2.1]; exact hacc0
  rw [hpc, hookB, hk6508] at hcont
  simp only [Bool.true_and, ↓reduceIte] at hcont
  simp only [code, succ, dataTag, Control.succ, erase] at hn
  by_cases hk : k = 0
  · subst hk
    simp only [hsub] at hcont
    obtain ⟨-, hu⟩ := hcont
    simp only [↓reduceIte, Option.map_some, Option.some.injEq] at hn
    subst hn
    obtain ⟨op, hop, hl⟩ := stop6508
    exact .inl fun t' hr hs _ => trk_stayB (u := u) (t := t) (by rw [hu]; exact hop) hl
      (by rw [hu]; exact hat.1.2.1) (by rw [hu]) hat.2.2 (fun r hr => ⟨hr, rfl⟩) t' hr hs
  · have hk' : (t.sub == 0) = false := by
      rw [hsub]; exact beq_false_of_ne (fun h => hk (Fin.ext h))
    simp only [hk', Bool.false_eq_true, ↓reduceIte] at hcont
    obtain ⟨-, rfl⟩ := hcont
    simp only [hk, ↓reduceIte, Option.map_some, Option.some.injEq] at hn
    subst hn
    rw [liftCtl_mkB ⟨.pst .bias 0, v, k, acc⟩]
    rcases trk_chainB (d := ⟨.pst .bias 0, v, k, acc⟩) (d' := D.mk' (.pst .bias 1) v)
      bu1_ok bu1_sw bu1_stop ev6517 bu1_dom
      (fun r => by
        show tbl p L g (.pst .bias 1) v r = chainV (tbl p L g (.pst .bias 0) v) pcsBU1 r
        rw [tblB1, vB1_def, tblB0])
      (u := { PTX.next t with sub := 0 }) (by simp only [PTX.next]; omega) rfl
      (by simp only [PTX.next]; exact hacc) hat.1.2.1 (fun r hr => hat.2.2 r hr) with h | h
    · exact .inl fun t' hr hs _ => h t' hr hs
    · exact .inr h

private theorem pstB1 {p : Params} {L : Launch} {g : Nat} (v : V) (k : Fin 4)
    (acc : List Value) : TrkStep p L g ⟨.pst .bias 1, v, k, acc⟩ := by
  intro t e u d' ins hat hi hc hf hn
  obtain rfl := Option.some.inj (hc.symm.trans Shard5.code_tc_30)
  have hcont := fires_tcSt_cont hf
  have hpc : t.pc = 6517 := hat.1.1
  have hm : ∀ k acc, Control.midOk (.pst .bias 1) k acc = False := fun _ _ => rfl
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
  rw [hpc, hookB, hk6517] at hcont
  simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hcont
  obtain ⟨-, rfl⟩ := hcont
  simp only [code, succ, dataTag, Control.succ, erase, pstNext, Option.map_some,
    Option.some.injEq] at hn
  subst hn
  rw [liftCtl_mkB ⟨.pst .bias 1, v, k, acc⟩]
  rcases trk_chainB (d := ⟨.pst .bias 1, v, k, acc⟩) (d' := D.mk' (.pst .bias 2) v)
    bu2_ok bu2_sw bu2_stop ev6526 bu2_dom
    (fun r => by
      show tbl p L g (.pst .bias 2) v r = chainV (tbl p L g (.pst .bias 1) v) pcsBU2 r
      rw [tblB2, vB2_def, tblB1]) (u := PTX.next t)
    (by simp only [PTX.next]; omega) hsub hacc hat.1.2.1 (fun r hr => hat.2.2 r hr) with h | h
  · exact .inl fun t' hr hs _ => h t' hr hs
  · exact .inr h

private theorem pstB23 {p : Params} {L : Launch} {g : Nat} (q : Fin 4) (hq : 2 ≤ q.val)
    (v : V) (k : Fin 4) (acc : List Value) :
    TrkStep p L g ⟨.pst .bias q, v, k, acc⟩ := by
  intro t e u d' ins hat hi hc hf hn
  have hk : ∀ pc, Assumptions.delayedTmemSites.contains pc = false →
      (if Assumptions.all.any (·.tcStWaitLd pc) && t.sub == 0 then
        e = ⟨pc, .tc .waitLd⟩ ∧ u = { t with sub := 1 }
      else (∃ a vals, e = ⟨pc, .tc (.st a vals .s32x32b)⟩) ∧
        u = (if Assumptions.all.any (·.tcStWaitLd pc) then { PTX.next t with sub := 0 }
             else PTX.next t)) → u = PTX.next t := by
    intro pc h0 h
    rw [hookB, h0] at h
    simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte] at h
    exact h.2
  have hq' : q = 2 ∨ q = 3 := by omega
  rcases hq' with rfl | rfl
  · obtain rfl := Option.some.inj (hc.symm.trans Shard5.code_tc_31)
    have hcont := fires_tcSt_cont hf
    have hpc : t.pc = 6526 := hat.1.1
    rw [hpc] at hcont
    obtain rfl := hk _ hk6526 hcont
    simp only [code, succ, dataTag, Control.succ, erase, pstNext, Option.map_some,
      Option.some.injEq] at hn
    subst hn
    obtain ⟨op, hop, hl⟩ := ev6527
    rw [liftCtl_mkB ⟨.pst .bias 2, v, k, acc⟩]
    exact .inl fun t' hr hs _ => trk_stayB (u := PTX.next t) (t := t)
      (d := ⟨.pst .bias 2, v, k, acc⟩) (d' := D.mk' (.pwst .bias 0) v)
      (by simp only [PTX.next, hpc]; exact hop) hl hat.1.2.1 rfl hat.2.2
      (fun r hr => ⟨List.mem_append_left _ hr, rfl⟩) t' hr hs
  · obtain rfl := Option.some.inj (hc.symm.trans Shard5.code_tc_33)
    have hcont := fires_tcSt_cont hf
    have hpc : t.pc = 6541 := hat.1.1
    rw [hpc] at hcont
    obtain rfl := hk _ hk6541 hcont
    simp only [code, succ, dataTag, Control.succ, erase, pstNext, Option.map_some,
      Option.some.injEq] at hn
    subst hn
    obtain ⟨op, hop, hl⟩ := ev6542
    rw [liftCtl_mkB ⟨.pst .bias 3, v, k, acc⟩]
    exact .inl fun t' hr hs _ => trk_stayB (u := PTX.next t) (t := t)
      (d := ⟨.pst .bias 3, v, k, acc⟩) (d' := D.mk' (.pwst .bias 1) v)
      (by simp only [PTX.next, hpc]; exact hop) hl hat.1.2.1 rfl hat.2.2
      (fun r hr => ⟨List.mem_append_left _ hr, rfl⟩) t' hr hs

/-- **`pst .bias q`**: the unpacks before the next P stores. -/
private theorem trkStep_pst_bias {p : Params} {L : Launch} {m : Mem0} {g : Nat} (_hp : Pre p L m)
    (_hg : g < L.threads) (_hw : g % L.block / 32 < 8) (q : Fin 4) (v : V) (k : Fin 4)
    (acc : List Value) : TrkStep p L g ⟨.pst .bias q, v, k, acc⟩ := by
  match q with
  | 0 => exact @pstB0 p L g v k acc
  | 1 => exact @pstB1 p L g v k acc
  | 2 => exact @pstB23 p L g 2 (by decide) v k acc
  | 3 => exact @pstB23 p L g 3 (by decide) v k acc

/-- **`parr .bias`**: the unpacks before the fourth P store. -/
private theorem trkStep_parr_bias {p : Params} {L : Launch} {m : Mem0} {g : Nat} (_hp : Pre p L m)
    (_hg : g < L.threads) (_hw : g % L.block / 32 < 8) (v : V) (k : Fin 4) (acc : List Value) :
    TrkStep p L g ⟨.parr .bias, v, k, acc⟩ := by
  intro t e u d' ins hat hi hc hf hn
  obtain rfl := Option.some.inj (hc.symm.trans Shard5.code_mbarArrive_14)
  obtain rfl := fires_mbarArrive_cont hf
  simp only [code, succ, dataTag, Control.succ, erase, Option.map_some, Option.some.injEq] at hn
  subst hn
  obtain ⟨rfl, rfl⟩ := inv_first (s := .parr .bias) (v := v) (fun _ _ h => by cases h)
    (fun _ _ h => by simp [Control.midOk] at h) hi
  obtain ⟨⟨hpc, hfl, hsub, hacc, -⟩, -, htr⟩ := hat
  have hpc' : t.pc = 6532 := hpc
  rw [liftCtl_mkB ⟨.parr .bias, v, 0, []⟩]
  rcases trk_chainB (d := ⟨.parr .bias, v, 0, []⟩) (d' := D.mk' (.pst .bias 3) v)
    bu3_ok bu3_sw bu3_stop ev6541 bu3_dom (fun _ => rfl)
    (u := PTX.next (mbarStateDest t (some 8603))) (by simp [PTX.next, hpc'])
    (by simpa [PTX.next, mbarStateDest, erase] using hsub)
    (by simpa [PTX.next, mbarStateDest, erase] using hacc)
    (by simpa [PTX.next, mbarStateDest] using hfl)
    (by
      intro r hr
      have hne : r ≠ 8603 := by
        have hr' : r ∈ trkPB := hr
        intro h; subst h; revert hr'; decide +kernel
      simp only [PTX.next, mbarStateDest, Function.update_of_ne hne]
      exact htr r hr) with h | h
  · exact .inl fun t' hr hs _ => h t' hr hs
  · exact .inr h


private theorem brT_ok : brOk sAt 6559 9820 false 6561 (9820 :: trk (.pwend .bias)) = true := by
  decide +kernel
private theorem jmp_ok : jumpOk sAt 6560 6558 = true := by decide +kernel

private theorem pw_okF {L : Launch} {g : Nat} {W : Nat → Value} :
    ChainOk sAt L g 6559 (9820 :: trk (.pwend .bias)) W
    [.br 9820 false 6561 false, .jump 6558] ↔ W 9820 = .pred false := by
  constructor
  · intro h; exact h.1.2
  · intro h; exact ⟨⟨brT_ok, h⟩, ⟨jmp_ok, trivial⟩⟩

private theorem be_ok : runOk sAt 6561 (trk (.pwend .bias)) itsBE = true := by decide +kernel
private theorem be_free : itsBE.all reqFree = true := by decide +kernel
private theorem be_noFn : noFn itsBE = true := by decide +kernel
private theorem be_len : 6561 + itsBE.length = 6653 := by decide +kernel
private theorem be_dom : ∀ r ∈ [7251, 7256, 7257], r ∈ runDom (trk (.pwend .bias)) itsBE := by
  decide +kernel
private theorem pwB_9820 : ∀ r ∈ trk (.pwend .bias), r ≠ 9820 := by decide +kernel
private theorem stop6558 : ∃ op, kernel.code[6558]? = some ⟨none, op⟩ ∧ op.isLocal = false :=
  ⟨_, Shard5.code_mbarWait_39, rfl⟩

private theorem afterB_site (p : Params) (L : Launch) (g : Nat) (d : D) :
    (afterRound p L g d .bias).site = .ws .bias ∨ (afterRound p L g d .bias).site = .fin 0 ∨
      (afterRound p L g d .bias).site = .ws .plain := by
  simp only [afterRound, liftCtl, Control.afterRound, Control.afterBias, Control.plainEntry,
    Control.D.ite]
  split_ifs <;> simp

private theorem trk_end {s : Site} (hs : s = .ws .bias ∨ s = .fin 0 ∨ s = .ws .plain) (w : V)
    (r : Nat) :
    tbl p L g s w r = endV w.m w.l r := by
  rcases hs with rfl | rfl | rfl <;> rfl

/-- **`pwend .bias`**: a failed poll stays; the round end computes the row sum, copies the
maximum and branches to the next round, the plain rounds or the final statistics. -/
private theorem trkStep_pwend_bias {p : Params} {L : Launch} {m : Mem0} {g : Nat} (_hp : Pre p L m)
    (_hg : g < L.threads) (_hw : g % L.block / 32 < 8) (v : V) (k : Fin 4) (acc : List Value) :
    TrkStep p L g ⟨.pwend .bias, v, k, acc⟩ := by
  intro t e u d' ins hat hi hc hf hn
  obtain rfl := Option.some.inj (hc.symm.trans Shard5.code_mbarWait_39)
  obtain ⟨mq, q, ok, acq, sc, rfl, rfl⟩ := fires_mbarWait_cont hf
  obtain ⟨rfl, rfl⟩ := inv_first (s := .pwend .bias) (v := v) (fun _ _ h => by cases h)
    (fun _ _ h => by simp [Control.midOk] at h) hi
  obtain ⟨⟨hpc, hfl, hsub, hacc, -⟩, -, htr⟩ := hat
  have hpc' : t.pc = 6558 := hpc
  have hsub' : t.sub = 0 := hsub
  have hacc' : t.acc = [] := hacc
  simp only [code, succ, dataTag, Option.some.injEq] at hn
  subst hn
  have hcode := fun pc ins (h : sAt pc = some ins) => sAt_kernel h
  have hreg : ∀ r ∈ trk (.pwend .bias), (PTX.next (setReg t 9820 (.pred ok))).regs r =
      some (vB3 p L g v r) := by
    intro r hr
    simp only [PTX.next, setReg, Function.update_of_ne (pwB_9820 r hr)]
    exact htr r hr
  cases ok with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    let V : Nat → Value := fun r => if r = 9820 then .pred false else vB3 p L g v r
    have hst := chain_steps (code := sAt) (L := L) (g := g) hcode
      [.br 9820 false 6561 false, .jump 6558] 6559 (9820 :: trk (.pwend .bias)) V
      ((pw_okF (L := L) (g := g)).mpr (by simp [V]))
    obtain ⟨op, hop, hloc⟩ := stop6558
    refine (hst.data hop hloc (u := PTX.next (setReg t 9820 (.pred false)))
      (by simp [PTX.next, setReg, hpc']) (by simpa [PTX.next, setReg] using hsub')
      (by simpa [PTX.next, setReg] using hacc') (by simpa [PTX.next, setReg] using hfl) ?_
      (P := Trk p L g ⟨.pwend .bias, v, 0, []⟩) ?_).imp (fun h t' hr hs _ => h t' hr hs) id
    · intro r hr
      rcases List.mem_cons.mp hr with rfl | hr
      · simp [V, PTX.next, setReg]
      · simp only [V, pwB_9820 r hr, ↓reduceIte]; exact hreg r hr
    · intro t' _ _ _ _ _ hdom r hr
      rw [hdom r (List.mem_cons_of_mem _ hr)]
      show some (V r) = _
      simp only [V, pwB_9820 r hr, ↓reduceIte]
      rfl
  | true =>
    simp only [↓reduceIte]
    by_cases hD : Machine.Dead (K := kernel) (A := Assumptions.all) (L := L) (g := g)
      (PTX.next (setReg t 9820 (.pred true)))
    · exact .inr hD
    refine .inl fun t' hr hs hctl => ?_
    let V : Nat → Value := fun r => if r = 9820 then .pred true else vB3 p L g v r
    have h1 : StepsTo L g 6559 6561 (9820 :: trk (.pwend .bias)) V
        (9820 :: trk (.pwend .bias)) [] V :=
      chain_steps (code := sAt) (L := L) (g := g) hcode [.br 9820 false 6561 true] 6559
        (9820 :: trk (.pwend .bias)) V ⟨⟨brT_ok, by simp [V]⟩, trivial⟩
    have h2 := run_steps (code := sAt) (L := L) (g := g) hcode itsBE 6561 (trk (.pwend .bias))
      (vB3 p L g v) be_ok (runReq_of_free _ _ be_free) (runFn_of_noFn _ _ be_noFn)
    rw [be_len] at h2
    have h2' := (h2.congr (V₀ := V)
      (fun r hr => by simp only [V, pwB_9820 r hr, ↓reduceIte])).of_dom
      (dom₀ := 9820 :: trk (.pwend .bias)) (fun r hr => List.mem_cons_of_mem _ hr)
    rcases (h1.comp h2') (PTX.next (setReg t 9820 (.pred true)))
      (by simp [PTX.next, setReg, hpc']) (by simpa [PTX.next, setReg] using hsub')
      (by simpa [PTX.next, setReg] using hacc') (by simpa [PTX.next, setReg] using hfl)
      (by
        intro r hr
        rcases List.mem_cons.mp hr with rfl | hr
        · simp [V, PTX.next, setReg]
        · simp only [V, pwB_9820 r hr, ↓reduceIte]; exact hreg r hr) with
      ⟨t1, hr1, hpc1, hsub1, hacc1, hf1, -, hd1⟩ | hdd
    swap
    · exact absurd hdd hD
    have e51 := hd1 7251 (be_dom 7251 (by simp))
    have e56 := hd1 7256 (be_dom 7256 (by simp))
    have e57 := hd1 7257 (be_dom 7257 (by simp))
    rw [itsBE_7251, vB3_7256] at e51
    rw [itsBE_7256, vB3_7256] at e56
    rw [itsBE_7257, ← vBE_7257] at e57
    obtain ⟨hpcs, hk, hp⟩ := tailB hD hr1 hpc1 hsub1 hacc1 hf1 e51 e56 e57 hr hs
    have hsite := afterB_site p L g ⟨.pwend .bias, v, 0, []⟩
    have hpcd : t'.pc = (afterRound p L g ⟨.pwend .bias, v, 0, []⟩ .bias).site.pc := hctl.1
    intro r hr
    rw [trk_end hsite]
    show t'.regs r = some (endV (vBA p L g v 7256) (vBE p L g v 7257) r)
    rcases hsite with h | h | h <;> rw [h] at hr hpcd
    · exact hk r hr (by rw [hpcd]; decide)
    · exact hk r (by simp only [trk] at hr; simp_all) (by rw [hpcd]; decide)
    · exact hp r hr hpcd


end RoundBias

/-! ## The exported tracked steps of the Bias round -/

variable {p : Params} {L : Launch} {m : Mem0} {g : Nat}

theorem trkStep_bsync_true (hp : Pre p L m) (hg : g < L.threads) (hw : g % L.block / 32 < 8)
    (v : V) (k : Fin 4) (acc : List Value) : TrkStep p L g ⟨.bsync true, v, k, acc⟩ :=
  RoundBias.trkStep_bsync_true hp hg hw v k acc

theorem trkStep_barr_true (hp : Pre p L m) (hg : g < L.threads) (hw : g % L.block / 32 < 8)
    (v : V) (k : Fin 4) (acc : List Value) : TrkStep p L g ⟨.barr true, v, k, acc⟩ :=
  RoundBias.trkStep_barr_true hp hg hw v k acc

theorem trkStep_narr_bias (hp : Pre p L m) (hg : g < L.threads) (hw : g % L.block / 32 < 8)
    (v : V) (k : Fin 4) (acc : List Value) : TrkStep p L g ⟨.narr .bias, v, k, acc⟩ :=
  RoundBias.trkStep_narr_bias hp hg hw v k acc

theorem trkStep_pst_bias (hp : Pre p L m) (hg : g < L.threads) (hw : g % L.block / 32 < 8)
    (q : Fin 4) (v : V) (k : Fin 4) (acc : List Value) :
    TrkStep p L g ⟨.pst .bias q, v, k, acc⟩ :=
  RoundBias.trkStep_pst_bias hp hg hw q v k acc

theorem trkStep_parr_bias (hp : Pre p L m) (hg : g < L.threads) (hw : g % L.block / 32 < 8)
    (v : V) (k : Fin 4) (acc : List Value) : TrkStep p L g ⟨.parr .bias, v, k, acc⟩ :=
  RoundBias.trkStep_parr_bias hp hg hw v k acc

theorem trkStep_pwend_bias (hp : Pre p L m) (hg : g < L.threads) (hw : g % L.block / 32 < 8)
    (v : V) (k : Fin 4) (acc : List Value) : TrkStep p L g ⟨.pwend .bias, v, k, acc⟩ :=
  RoundBias.trkStep_pwend_bias hp hg hw v k acc

end
end PTX.Kernels.TmlFa4Fwd.Proof.Softmax.Data
