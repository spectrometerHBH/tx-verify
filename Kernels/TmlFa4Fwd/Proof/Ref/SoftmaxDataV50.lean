-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.TmlFa4Fwd.Proof.Ref.Softmax
public import Kernels.TmlFa4Fwd.Assumptions.Transparency
import Kernels.TmlFa4Fwd.Proof.Cert.Shard0
public import Kernels.TmlFa4Fwd.Data.Shard0Code
import Kernels.TmlFa4Fwd.Proof.Cert.Shard3
public import Kernels.TmlFa4Fwd.Data.Shard3Code
import Kernels.TmlFa4Fwd.Proof.Cert.Shard4
public import Kernels.TmlFa4Fwd.Data.Shard4Code
import Kernels.TmlFa4Fwd.Proof.Cert.Shard5
public import Kernels.TmlFa4Fwd.Data.Shard5Code
import Kernels.TmlFa4Fwd.Proof.Cert.Shard6
public import Kernels.TmlFa4Fwd.Data.Shard6Code
import Kernels.TmlFa4Fwd.Proof.Cert.Regs
public import Lemmas.Hw.Register.RegisterFrame
public import Lemmas.V5.Cert.ShardLookup
public import Lemmas.V5.SiteStep.Mem
public import Lemmas.V5.SiteStep.Sync
public import Lemmas.V5.SiteStep.Tc
public import Lemmas.V5.SiteStep.Tma
public import Lemmas.V5.Step.Combinators
public import Lemmas.V5.Step.OutRun
import Tactics.PccClose
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases

import Tactics.KernelRfl
public import Lemmas.V5.Cert.SymExec
public import Lemmas.V5.Cert.UnrollCheck
public import Kernels.TmlFa4Fwd.Proof.Ref.SoftmaxDataV5Base

public section

namespace PTX.Kernels.TmlFa4Fwd.Proof.Softmax.Data
open PTX PTX.V5 PTX.V5.Core PTX.V5.Cert PTX.V5.Arith PTX.V5.Step
open PTX.Kernels.TmlFa4Fwd.Proof.Arith32
open PTX.Kernels.TmlFa4Fwd.Proof.Softmax
open Cert
noncomputable section
set_option maxRecDepth 8192
/-! ## 2. Data steps per site -/

/-- Sites whose data predicate is `True`. -/
private def dT_triv : Site → Bool
  | .sld _ _ | .sldw _ | .wb _ | .bld _ _ | .fence _ | .bsync _ | .barr _ | .ws .bias
  | .ws .plain | .stat _ | .narr .bias | .narr .plain | .pst _ _ | .pwst _ _ | .parr _
  | .pws _ | .pel _ | .parr2 _ | .pwend _ => false
  | _ => true

private theorem dT_dataAt {p : Params} {L : Launch} {g : Nat} {d : D} {t : TState}
    (h : dT_triv d.site = true) : DataAt0' p L g d t := by
  rcases d with ⟨s, v, k, acc⟩
  cases s <;> simp_all [dT_triv, DataAt0', DataAt0] <;> rename_i r <;> cases r <;> simp_all

private theorem dT_ite {c : Bool} {a b : Control.D} (ha : dT_triv a.site = true)
    (hb : dT_triv b.site = true) : dT_triv (Control.D.ite c a b).site = true := by
  unfold Control.D.ite; split <;> assumption

private theorem dT_scanExit {p : Params} {late : Bool} {d : Control.D} {gx cur : BitVec 64} :
    dT_triv (Control.scanExit p late d gx cur).site = true :=
  dT_ite rfl rfl

private theorem dT_loopHead {p : Params} {L : Launch} {g : Nat} {late : Bool} {d : Control.D}
    {grp acc : BitVec 64} : dT_triv (Control.loopHead p L g late d grp acc).site = true :=
  dT_ite dT_scanExit (dT_ite rfl rfl)

private theorem dT_afterTotal {p : Params} {L : Launch} {g : Nat} {k : Epilogue.Scan}
    {d : Control.D}
    {x : BitVec 64} : dT_triv (Control.afterTotal p L g k d x).site = true := by
  unfold Control.afterTotal
  cases k <;> exact dT_ite (by first | exact dT_scanExit | exact dT_loopHead)
    (by first | exact dT_scanExit | exact dT_loopHead)

private theorem dT_passStart {p : Params} {L : Launch} {g : Nat} {late : Bool} {d : Control.D} :
    dT_triv (Control.passStart p L g late d).site = true := by
  unfold Control.passStart; cases late <;> exact dT_ite rfl rfl

private theorem dT_word32 {v : Value} {f : BitVec 64 → Control.D} {c : Control.D}
    (hf : ∀ x, dT_triv (f x).site = true) (h : Control.word32 v f = some (some c)) :
    dT_triv c.site = true := by
  unfold Control.word32 at h
  split at h
  · simp only [Option.some.injEq] at h; subst h; exact hf _
  · simp at h

/-- Sources all of whose successors carry a trivial data predicate. -/
@[expose] def dT_src : Site → Bool
  | .setmax | .bar1 | .word _ | .down _ | .up _ _ | .total _ | .vote _ | .pre _ | .tiles _
  | .q0 | .q1 | .uk | .wq | .fin _ | .finarr | .wend _ | .barEnd _ | .exit _ => true
  | _ => false

private theorem dT_afterTiles {p : Params} {L : Launch} {g : Nat} {d c : Control.D}
    {x : BitVec 64} (h : Control.afterTiles p L g d x = some c) : dT_triv c.site = true := by
  unfold Control.afterTiles at h
  dsimp only at h
  split_ifs at h
  simp only [Option.some.injEq] at h; subst h; exact dT_ite rfl rfl

private theorem dT_ctl {p : Params} {L : Launch} {g : Nat} {s : Site} {v : Control.V} {k : Fin 4}
    {acc : List Value} {e : Event} {c : Control.D} (hs : dT_src s = true)
    (h : Control.succ p L g ⟨s, v, k, acc⟩ e = some (some c)) : dT_triv c.site = true := by
  cases s <;> (try exact absurd hs Bool.false_ne_true) <;> simp only [Control.succ] at h
  all_goals (repeat' split at h)
  all_goals (try simp only [Option.some.injEq, reduceCtorEq] at h)
  all_goals (try subst h)
  all_goals first
    | contradiction
    | rfl
    | exact dT_passStart
    | exact dT_word32 (fun _ => rfl) h
    | exact dT_word32 (fun _ => dT_afterTotal) h
    | exact dT_ite rfl rfl
    | (obtain ⟨a, ha, hac⟩ := Option.map_eq_some_iff.mp h
       cases hac; exact dT_afterTiles ha)

theorem dT_step {p : Params} {L : Launch} {g : Nat} {d : D} (hs : dT_src d.site = true) :
    Step0 p L g d :=
  dstep_triv fun e d' hn _ =>
    dT_dataAt (dT_ctl (s := d.site) (v := d.v.ctl) (k := d.k) (acc := d.acc) hs
      ((over p L g).next (show (code p L g).next d e = some (some d') from hn)))


/-! ### Data steps of the polls, the fences and the named barriers -/


private theorem dA_ev_bar {L : Launch} {g pc : Nat} {idOp nOp : Opnd} {al : Bool}
    {R : List (Nat × Nat)} {keep : List Nat} {t u : TState} {e : Event}
    {ins : Instr} (hc : kernel.code[pc]? = some ins)
    (hcode : kernel.code[pc]? = some ⟨none, .barSyncN idOp nOp al⟩)
    (hf : Fires pc (eventTmpl Assumptions.all L g t ins.op) e (some u)) (hpc : t.pc = pc)
    (hn : okNext R (pc + 1) = true) :
    okNext R u.pc = true ∧ ∀ r ∈ keep, u.regs r = t.regs r := by
  obtain rfl := Option.some.inj (hc.symm.trans hcode)
  obtain rfl := DataProof.fires_barSyncN_cont hf
  exact ⟨by simpa [PTX.next, hpc] using hn, keep_next⟩


private theorem dA_mP0 : ∀ x ∈ kPairs (rdOf false), x ∈ List.range' 7303 64 := by
  decide +kernel
private theorem dA_mP1 : ∀ x ∈ kPairs (rdOf true), x ∈ List.range' 7367 64 := by
  decide +kernel
private theorem dA_mH0 : ∀ x ∈ kHalves false, x ∈ List.range' 786 128 := by decide +kernel
private theorem dA_mH1 : ∀ x ∈ kHalves true, x ∈ List.range' 914 128 := by decide +kernel
private theorem dA_mN : ∀ x ∈ kNeg, x ∈ [1230] := by decide +kernel

private theorem dA_l {a b : List Nat} : ∀ x ∈ a, x ∈ a ++ b :=
  fun _ hx => List.mem_append_left _ hx
private theorem dA_r {a b : List Nat} : ∀ x ∈ b, x ∈ a ++ b :=
  fun _ hx => List.mem_append_right _ hx

private theorem dA_sub {a b c : List Nat} (h : ∀ x ∈ a, x ∈ b) (hb : ∀ x ∈ b, x ∈ c) :
    ∀ x ∈ a, x ∈ c := fun x hx => hb x (h x hx)

/-- The first round's data registers (score pairs, bias halves). -/
private abbrev dA_k0 : List Nat := List.range' 7303 64 ++ List.range' 786 128
/-- The later rounds' data registers (score pairs, bias halves, negated scale). -/
private abbrev dA_k1 : List Nat := List.range' 7367 64 ++ List.range' 914 128 ++ [1230]

private theorem dA_ok1 : regionOk [(3426, 3428)] [1230] = true := by decide +kernel
private theorem dA_ok2 : regionOk [(5110, 5112)] [1230] = true := by decide +kernel
private theorem dA_ok3 : regionOk [(6677, 6679)] [1230] = true := by decide +kernel
private theorem dA_ok4 : regionOk [(3499, 3501)] (List.range' 7303 64 ++ [1230]) = true := by
  decide +kernel
private theorem dA_ok5 : regionOk [(5182, 5189)] (List.range' 7367 64 ++ [1230]) = true := by
  decide +kernel
private theorem dA_ok6 : regionOk [(4875, 5109), (6654, 6676), (7605, 7614)] [1230] = true := by
  decide +kernel
private theorem dA_ok7 : regionOk [(5032, 5109), (6559, 6676), (7605, 7614)] [1230] = true := by
  decide +kernel
private theorem dA_ok8 : regionOk [(6661, 6676), (7464, 7614)] [1230] = true := by decide +kernel
private theorem dA_ok9 : regionOk [(3584, 3590), (3591, 4397)] dA_k0 = true := by decide +kernel
private theorem dA_ok10 : regionOk [(5272, 5278), (5279, 5682)] dA_k1 = true := by decide +kernel
private theorem dA_ok11 : regionOk [(5279, 5682)] [1230] = true := by decide +kernel

theorem dataStep_fence {p : Params} {L : Launch} {g : Nat} (b : Bool) (v : V) (k : Fin 4)
    (acc : List Value) :
    Step0 p L g ⟨.fence b, v, k, acc⟩ := by
  refine dstep_keep (if b then [(5270, 5271)] else [(3582, 3583)])
    (kPairs (rdOf b) ++ kHalves b ++ kNeg) (by cases b <;> decide +kernel) ?_ ?_
  · intro t e u ins hat hc hf
    have hpc : t.pc = (Site.fence b).pc := hat.1.1
    cases b
    · obtain ⟨-, hu⟩ := site_fence_proxy hc Shard4.code_fence_1 hf
      obtain rfl := Option.some.inj hu
      exact ⟨by simp only [PTX.next, hpc, Site.pc]; decide +kernel, fun _ _ => rfl⟩
    · obtain ⟨-, hu⟩ := site_fence_proxy hc Shard4.code_fence_2 hf
      obtain rfl := Option.some.inj hu
      exact ⟨by simp only [PTX.next, hpc, Site.pc]; decide +kernel, fun _ _ => rfl⟩
  · intro t e d' hat hn t' he
    simp only [succ, dataTag, Control.succ, erase, Option.map_some, Option.some.injEq] at hn
    subst hn
    obtain ⟨h1, h2, h3⟩ := hat.2.1
    exact ⟨pairs_frame h1 (fun x hx => by simp [hx]) he,
      halves_frame h2 (fun x hx => by simp [hx]) he,
      fun hb => neg_frame (h3 hb) (fun x hx => by simp [hx]) he⟩

private theorem dA_ws_D {p : Params} {L : Launch} {g : Nat} {r : Rd} {v : V} {k : Fin 4}
    {acc : List Value} {keep : List Nat} (hk : ∀ x ∈ kNeg, x ∈ keep) {t : TState} {e : Event}
    {d' : D} (hat : AtD p L g ⟨.ws r, v, k, acc⟩ t)
    (hn : succ p L g ⟨.ws r, v, k, acc⟩ e = some (some d')) (t' : TState)
    (he : ∀ x ∈ keep, t'.regs x = t.regs x) : DataAt0' p L g d' t' := by
  simp only [succ, dataTag, Control.succ, erase] at hn
  cases hk' : e.kind <;> simp only [hk', reduceCtorEq, Option.map_none, Option.map_some,
    Option.some.injEq] at hn
  subst hn
  have hneg := hat.2.1
  split <;> cases r <;> simp only [DataAt0', DataAt0, liftCtl] at hneg ⊢
  all_goals first
    | exact neg_frame hneg hk he
    | exact ⟨fun c hc => absurd hc (by simp), fun _ => neg_frame hneg hk he⟩
    | exact ⟨fun c hc => absurd hc (by simp), fun h => absurd rfl h⟩

theorem dataStep_ws {p : Params} {L : Launch} {g : Nat} (r : Rd) (v : V) (k : Fin 4)
    (acc : List Value) :
    Step0 p L g ⟨.ws r, v, k, acc⟩ := by
  cases r
  · refine dstep_keep [(3426, 3428)] [1230] dA_ok1 ?_
      (fun hat hn t' he => dA_ws_D dA_mN hat hn t' he)
    intro t e u ins hat hc hf
    exact dA_ev_wait (pc := 3425) hc Shard4.code_mbarWait_34 hf hat.1.1 (by decide +kernel)
      (by decide +kernel)
  · refine dstep_keep [(5110, 5112)] [1230] dA_ok2 ?_
      (fun hat hn t' he => dA_ws_D dA_mN hat hn t' he)
    intro t e u ins hat hc hf
    exact dA_ev_wait (pc := 5109) hc Shard4.code_mbarWait_37 hf hat.1.1 (by decide +kernel)
      (by decide +kernel)
  · refine dstep_keep [(6677, 6679)] [1230] dA_ok3 ?_
      (fun hat hn t' he => dA_ws_D dA_mN hat hn t' he)
    intro t e u ins hat hc hf
    exact dA_ev_wait (pc := 6676) hc Shard5.code_mbarWait_40 hf hat.1.1 (by decide +kernel)
      (by decide +kernel)

private theorem dA_wb_D {p : Params} {L : Launch} {g : Nat} {b : Bool} {v : V} {k : Fin 4}
    {acc : List Value} {keep : List Nat} (hkp : ∀ x ∈ kPairs (rdOf b), x ∈ keep)
    (hkn : ∀ x ∈ kNeg, x ∈ keep) {t : TState} {e : Event}
    {d' : D} (hat : AtD p L g ⟨.wb b, v, k, acc⟩ t)
    (hn : succ p L g ⟨.wb b, v, k, acc⟩ e = some (some d')) (t' : TState)
    (he : ∀ x ∈ keep, t'.regs x = t.regs x) : DataAt0' p L g d' t' := by
  simp only [succ, dataTag, Control.succ, erase] at hn
  cases hk : e.kind <;> simp only [hk, reduceCtorEq, Option.map_none, Option.map_some,
    Option.some.injEq] at hn
  subst hn
  obtain ⟨h1, h2⟩ := hat.2.1
  have hp := pairs_frame h1 hkp he
  have hn' := fun hb => neg_frame (h2 hb) hkn he
  split <;> simp only [DataAt0', DataAt0, liftCtl]
  · exact ⟨by simp, hp, fun c hc => absurd hc (by simp), hn'⟩
  · exact ⟨hp, hn'⟩

theorem dataStep_wb {p : Params} {L : Launch} {g : Nat} (b : Bool) (v : V) (k : Fin 4)
    (acc : List Value) :
    Step0 p L g ⟨.wb b, v, k, acc⟩ := by
  cases b
  · refine dstep_keep [(3499, 3501)] (List.range' 7303 64 ++ [1230]) dA_ok4 ?_
      (fun hat hn t' he => dA_wb_D (dA_sub dA_mP0 dA_l) (dA_sub dA_mN dA_r)
        hat hn t' he)
    intro t e u ins hat hc hf
    exact dA_ev_wait (pc := 3498) hc Shard4.code_mbarWait_35 hf hat.1.1 (by decide +kernel)
      (by decide +kernel)
  · refine dstep_keep [(5182, 5189)] (List.range' 7367 64 ++ [1230]) dA_ok5 ?_
      (fun hat hn t' he => dA_wb_D (dA_sub dA_mP1 dA_l) (dA_sub dA_mN dA_r)
        hat hn t' he)
    intro t e u ins hat hc hf
    exact dA_ev_wait (pc := 5181) hc Shard4.code_mbarWait_38 hf hat.1.1 (by decide +kernel)
      (by decide +kernel)

private theorem dA_ite_or {P : Site → Prop} (c : Bool) (a b : Control.D) (ha : P a.site)
    (hb : P b.site) : P (Control.D.ite c a b).site := by cases c <;> assumption

private abbrev dA_RS (s : Site) : Prop := s = .ws .bias ∨ s = .ws .plain ∨ s = .fin 0

private theorem dA_round_site {p : Params} {L : Launch} {g : Nat} (c : Control.D) (r : Rd) :
    dA_RS (Control.afterRound p L g c r).site := by
  cases r
  · simp only [Control.afterRound, Control.afterFirst, Control.plainEntry]
    exact dA_ite_or _ _ _ (dA_ite_or _ _ _ (Or.inr (Or.inr rfl)) (Or.inr (Or.inl rfl)))
      (Or.inl rfl)
  · simp only [Control.afterRound, Control.afterBias, Control.plainEntry]
    exact dA_ite_or _ _ _ (Or.inl rfl)
      (dA_ite_or _ _ _ (Or.inr (Or.inr rfl)) (Or.inr (Or.inl rfl)))
  · simp only [Control.afterRound, Control.afterPlain]
    exact dA_ite_or _ _ _ (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl))

private theorem dA_pwend_D {p : Params} {L : Launch} {g : Nat} {r : Rd} {v : V} {k : Fin 4}
    {acc : List Value} {keep : List Nat} (hk : ∀ x ∈ kNeg, x ∈ keep) {t : TState} {e : Event}
    {d' : D} (hat : AtD p L g ⟨.pwend r, v, k, acc⟩ t)
    (hn : succ p L g ⟨.pwend r, v, k, acc⟩ e = some (some d')) (t' : TState)
    (he : ∀ x ∈ keep, t'.regs x = t.regs x) : DataAt0' p L g d' t' := by
  have hneg := neg_frame hat.2.1 hk he
  have hc := (over p L g).next
    (show (code p L g).next ⟨.pwend r, v, k, acc⟩ e = some (some d') from hn)
  rcases d' with ⟨s, v', k', acc'⟩
  simp only [Control.code, Control.succ, erase] at hc
  cases hk' : e.kind <;> simp only [hk', reduceCtorEq, Option.some.injEq] at hc
  split at hc
  · have hs := dA_round_site (p := p) (L := L) (g := g) ⟨.pwend r, v.ctl, k, acc⟩ r
    rw [hc] at hs
    rcases hs with rfl | rfl | rfl <;> simp only [DataAt0', DataAt0]
    · exact hneg
    · exact hneg
  · injection hc with hs; subst hs; exact hneg

theorem dataStep_pwend {p : Params} {L : Launch} {g : Nat} (r : Rd) (v : V) (k : Fin 4)
    (acc : List Value) :
    Step0 p L g ⟨.pwend r, v, k, acc⟩ := by
  cases r
  · refine dstep_keep [(4875, 5109), (6654, 6676), (7605, 7614)] [1230] dA_ok6 ?_
      (fun hat hn t' he => dA_pwend_D dA_mN hat hn t' he)
    intro t e u ins hat hc hf
    exact dA_ev_wait (pc := 4874) hc Shard4.code_mbarWait_36 hf hat.1.1 (by decide +kernel)
      (by decide +kernel)
  · refine dstep_keep [(5032, 5109), (6559, 6676), (7605, 7614)] [1230] dA_ok7 ?_
      (fun hat hn t' he => dA_pwend_D dA_mN hat hn t' he)
    intro t e u ins hat hc hf
    exact dA_ev_wait (pc := 6558) hc Shard5.code_mbarWait_39 hf hat.1.1 (by decide +kernel)
      (by decide +kernel)
  · refine dstep_keep [(6661, 6676), (7464, 7614)] [1230] dA_ok8 ?_
      (fun hat hn t' he => dA_pwend_D dA_mN hat hn t' he)
    intro t e u ins hat hc hf
    exact dA_ev_wait (pc := 7463) hc Shard5.code_mbarWait_41 hf hat.1.1 (by decide +kernel)
      (by decide +kernel)

private theorem dA_bsync_D {p : Params} {L : Launch} {g : Nat} {b : Bool} {v : V} {k : Fin 4}
    {acc : List Value} {keep : List Nat} (hkp : ∀ x ∈ kPairs (rdOf b), x ∈ keep)
    (hkh : ∀ x ∈ kHalves b, x ∈ keep) (hkn : b = true → ∀ x ∈ kNeg, x ∈ keep)
    {t : TState} {e : Event}
    {d' : D} (hat : AtD p L g ⟨.bsync b, v, k, acc⟩ t)
    (hn : succ p L g ⟨.bsync b, v, k, acc⟩ e = some (some d')) (t' : TState)
    (he : ∀ x ∈ keep, t'.regs x = t.regs x) : DataAt0' p L g d' t' := by
  simp only [succ, dataTag, Control.succ, erase, Option.map_some, Option.some.injEq] at hn
  subst hn
  obtain ⟨h1, h2, h3⟩ := hat.2.1
  have hp := pairs_frame h1 hkp he
  have hh := halves_frame h2 hkh he
  have hn' := fun hb => neg_frame (h3 hb) (hkn hb) he
  simp only [Control.D.ite]
  cases b <;> split <;> simp only [DataAt0', DataAt0, liftCtl, Bool.false_eq_true, ↓reduceIte]
  all_goals first
    | exact ⟨hp, hh, fun _ => hn' rfl⟩
    | exact ⟨hp, hh, fun h => h.elim⟩
    | exact hn' rfl

theorem dataStep_bsync {p : Params} {L : Launch} {g : Nat} (b : Bool) (v : V) (k : Fin 4)
    (acc : List Value) :
    Step0 p L g ⟨.bsync b, v, k, acc⟩ := by
  cases b
  · refine dstep_keep [(3584, 3590), (3591, 4397)] dA_k0 dA_ok9 ?_
      (fun hat hn t' he => dA_bsync_D (dA_sub dA_mP0 dA_l) (dA_sub dA_mH0 dA_r)
        (fun h => absurd h (by decide)) hat hn t' he)
    intro t e u ins hat hc hf
    exact dA_ev_bar (pc := 3583) hc Shard4.code_bar_4 hf hat.1.1 (by decide +kernel)
  · refine dstep_keep [(5272, 5278), (5279, 5682)] dA_k1 dA_ok10 ?_
      (fun hat hn t' he => dA_bsync_D (dA_sub (dA_sub dA_mP1 dA_l) dA_l)
        (dA_sub (dA_sub dA_mH1 dA_r) dA_l) (fun _ => dA_sub dA_mN dA_r) hat hn t' he)
    intro t e u ins hat hc hf
    exact dA_ev_bar (pc := 5271) hc Shard4.code_bar_7 hf hat.1.1 (by decide +kernel)

theorem dataStep_barr {p : Params} {L : Launch} {g : Nat} (b : Bool) (v : V) (k : Fin 4)
    (acc : List Value) :
    Step0 p L g ⟨.barr b, v, k, acc⟩ := by
  cases b
  · refine dstep_triv fun e d' hn t => ?_
    simp only [succ, dataTag, Control.succ, erase, Option.map_some, Option.some.injEq] at hn
    subst hn
    simp only [DataAt0', DataAt0, liftCtl, Bool.false_eq_true, ↓reduceIte]
  · refine dstep_keep [(5279, 5682)] [1230] dA_ok11 ?_ ?_
    · intro t e u ins hat hc hf
      exact dA_ev_arrive (pc := 5278) hc Shard4.code_mbarArrive_13 hf hat.1.1
        (by decide +kernel) (by decide +kernel)
    · intro t e d' hat hn t' he
      simp only [succ, dataTag, Control.succ, erase, Option.map_some, Option.some.injEq] at hn
      subst hn
      obtain ⟨-, -, h3⟩ := hat.2.1
      simp only [DataAt0', DataAt0, liftCtl, ↓reduceIte]
      exact neg_frame (h3 rfl) dA_mN he

end
end PTX.Kernels.TmlFa4Fwd.Proof.Softmax.Data
