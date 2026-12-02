-- SPDX-License-Identifier: Apache-2.0
-- domain: consistent
module

public import Lemmas.V5.Core.Exec
public import Kernels.InklingRelDecode.Proof.Lib.FloatKinds
import Kernels.InklingRelDecode.Proof.Cert.Shard4
import Kernels.InklingRelDecode.Proof.Lib.WarpVisits
import Mathlib.Tactic.IntervalCases
public import Kernels.InklingRelDecode.Proof.Lib.Strict5
public import Kernels.InklingRelDecode.Proof.Iface.Objects
import Kernels.InklingRelDecode.Proof.Ref.EpiSafeV5
import Kernels.InklingRelDecode.Proof.Ref.EpilogueV5
public import Kernels.InklingRelDecode.Proof.Lib.Frame5
import Kernels.InklingRelDecode.Proof.Cert.Shard1
import Kernels.InklingRelDecode.Proof.Cert.Shard5
import Kernels.InklingRelDecode.Proof.Cert.Shard2
import Kernels.InklingRelDecode.Proof.Ref.EpiStrictV5Run
import Kernels.InklingRelDecode.Proof.Ref.Epilogue
import Kernels.InklingRelDecode.Proof.Ref.SoftmaxStrictV5Entry
import Kernels.InklingRelDecode.Proof.Ref.SoftmaxStrictV5Land
public import Kernels.InklingRelDecode.Proof.Ref.SoftmaxStrictV5Lane
import Kernels.InklingRelDecode.Proof.Ref.SoftmaxStrictV5Rules
public import Kernels.InklingRelDecode.Proof.Ref.SoftmaxVals
import Kernels.InklingRelDecode.Proof.Ref.SoftmaxValsAlpha
public import Kernels.InklingRelDecode.Proof.Common.LaunchRounds
public import Kernels.InklingRelDecode.Proof.Common.Staged.BcastIdx
public import Kernels.InklingRelDecode.Proof.Common.Staged.LateThread
public import Kernels.InklingRelDecode.Proof.Common.StartupWords
import Kernels.InklingRelDecode.Proof.Lib.TcOperands
import Kernels.InklingRelDecode.Proof.Softmax.ControlCounts
import Kernels.InklingRelDecode.Proof.Softmax.Data.BiasAt
public import Kernels.InklingRelDecode.Proof.Softmax.Data.DerivedProof
import Kernels.InklingRelDecode.Proof.Softmax.PollStep

/-! ## Softmax.Soft.RescaleState -/

section

public section

/-! # The words of the rescale store at its site

At the site of the rescale store (pc 2328) the 64 words it stores are the registers `1612 + i`, the
product of the rescale factor with the word `i` of the accumulator load, as the value state holds
them. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Softmax.Soft
open Ref.Vals (mulE okVal)
open PTX.V5.Core (b32)
open PTX PTX.Proof Control Data

variable {L : Launch} {g : Nat} {ent : Control.Entry}

theorem rs2_reg (V : Nat → Value) {i : Nat} (hi : i < 64) :
    (1612 + i, okVal (.bits 32 0) (mulE false (V 507) (V (1547 + i)))) ∈
      Ref.SoftmaxVals.rsFacts2 V := by
  simp only [Ref.SoftmaxVals.rsFacts2, List.mem_append, List.mem_map, List.mem_range]
  exact .inl (.inr ⟨i, hi, rfl⟩)

theorem st_ops : ∃ ss sh, kernel.code[2328]? = some ⟨some (171, false), .tcSt 1611 ss sh⟩ ∧
    ss.length = 64 ∧ (∀ i < 64, ss[i]? = some (.reg (1612 + i))) ∧ ∀ s, sh ≠ .packed16 s :=
  ⟨_, _, (code_at% 2328), rfl, fun i hi => by interval_cases i <;> rfl, fun _ h => nomatch h⟩


/-- **The words of the rescale store at its site** are the rescale factor times the words of the
accumulator load. -/
theorem rs_site_words {a : Nat} {vals : List Value} {sh : TcShape} {y : Data.D} {t : TState}
    {ins : Instr} {o : Option TState} (ht : (softValEx ent L g).AtD y t)
    (hc : kernel.code[y.c.site.pc]? = some ins)
    (fire : Fires y.c.site.pc (eventTmpl Assumptions.all L g t ins.op)
      ⟨2328, .tc (.st a vals sh)⟩ o) (site : y.c.site = .stO) :
    vals.length = 64 ∧ ∀ i < 64, vals[i]? = some (okVal (.bits 32 0)
      (mulE false (alphaWord (scaleW L) y.v.m y.v.mx) (y.v.ov.getD i (b32 0)))) := by
  have h7 : y.c.site.pc = 2328 := by rw [site]; rfl
  rw [h7] at hc fire
  obtain ⟨ss, sh0, hcode, hsl, hss, hsh⟩ := st_ops
  obtain rfl := Option.some.inj (hc.symm.trans hcode)
  refine ⟨(TcOperands.fires_tcSt_valsAny hsh fire rfl).1.trans hsl, fun i hi => ?_⟩
  have reg : t.regs (1612 + i) = some (okVal (.bits 32 0) (mulE false (rsV L y.v 507)
      (rsV L y.v (1547 + i)))) := by
    have mem : (1612 + i, okVal (.bits 32 0) (mulE false (rsV L y.v 507)
        (rsV L y.v (1547 + i)))) ∈ dFS L y.c.site y.v := by
      rw [site]
      exact rs2_reg _ hi
    exact softVal_dataAt ht _ (dFS_native L y.c.site y.v ▸ mem)
  have := TcOperands.fires_tcSt_word hsh fire rfl (hss i hi) reg
  have e507 : rsV L y.v 507 = alphaWord (scaleW L) y.v.m y.v.mx := by simp [rsV, alphaWord]
  have eov : rsV L y.v (1547 + i) = y.v.ov.getD i (b32 0) := by
    simp [rsV, show 1547 ≤ 1547 + i by omega, show 1547 + i < 1611 by omega, PTX.V5.Core.b32,
      V5.Core.b32]
  rw [e507, eov] at this
  exact this

end PTX.Kernels.InklingRelDecode.Proof.Softmax.Soft

end
end

/-! ## Softmax.Soft.Step -/

section

/-! # The value thread's state at a softmax site and its predecessor

A state of the value thread at a softmax site is the prologue's word, the entry and the softmax
value machine's state (`softVState`); the state before it is the prologue's last state (and the
softmax's state is the empty one) or a softmax state with a value-machine step. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Softmax.Soft
open PTX PTX.Proof Control Data

variable {Q : Params} {L : Launch} {g : Nat}

/-- The native value state at a softmax site. -/
public abbrev softVState (w : Value) (ent : Control.Entry) (y : Data.D) (n : Cls → Nat) :
    (lateThread Q L g).D := (.inr ⟨.inl (.prologue w), .inr ⟨ent, .inl y⟩⟩, n)

public theorem softVState_pc (w : Value) (ent : Control.Entry) (y : Data.D) (n : Cls → Nat) :
    (lateThread Q L g).pc (softVState w ent y n) = y.c.site.pc := by
  change Ref.Softmax.Site.pc y.c.site = y.c.site.pc
  cases y.c.site <;> rfl

/-- The native value state at a prologue site. -/
public abbrev proVState (w : Value) (d : Prologue.Data.D) (n : Cls → Nat) :
    (lateThread Q L g).D := (.inr ⟨.inl (.prologue w), .inl d⟩, n)

public theorem softV_pred {s : (lateThread Q L g).D} {e : Event} {w : Value}
    {ent : Control.Entry} {y : Data.D} {n : Cls → Nat}
    (hs : (lateThread Q L g).next s e = some (some (softVState w ent y n))) :
    (y = {} ∧ ∃ (d : Prologue.Data.D) (cnt : Cls → Nat), s = proVState w d cnt) ∨
      ∃ (old : Data.D) (cnt : Cls → Nat), s = softVState w ent old cnt ∧
        Data.succ ent L g old e = some (some y) := by
  obtain ⟨a, b⟩ := V5.SiteMachine.counted_next_some hs
  obtain ⟨s0, cnt⟩ := s
  rcases s0 with start | ⟨r, old⟩
  · change (Startup.succ L g start e).map _ = _ at a
    rcases hn : Startup.succ L g start e with _ | _ | t <;> rw [hn] at a <;>
      try solve | cases a
    simp only [Option.map_some, Option.some.injEq] at a
    obtain ⟨site, tm, x, word⟩ := t
    cases site <;> try contradiction
    rename_i entry
    cases entry <;> cases a
  change ((lateFragV Q L g r).next old e).map _ = _ at a
  rcases hn : (lateFragV Q L g r).next old e with _ | _ | t <;>
    rw [hn] at a <;> try solve | cases a
  simp only [Option.map_some, Option.some.injEq] at a
  cases a
  rcases old with old | ⟨ent', old⟩
  · change (Ref.PrologueVals.succ Q L g old e).map _ = _ at hn
    rcases hv : Ref.PrologueVals.succ Q L g old e with _ | _ | dn <;> rw [hv] at hn <;>
      try solve | cases hn
    simp only [Option.map_some] at hn
    unfold V5.SiteMachine.enter at hn
    split at hn <;> cases hn
    exact .inl ⟨rfl, old, cnt, rfl⟩
  · rcases old with old | ⟨u, old⟩
    · change ((softValCode5 ent' L g).next (Sum.inl old) e).map
        (Option.map fun d' => (Sum.inr ⟨ent', d'⟩ : (dataValCode5 Q L g w).D)) = _ at hn
      rcases hv : (softValCode5 ent' L g).next (Sum.inl old) e with _ | _ | dn <;> rw [hv] at hn <;>
        try solve | cases hn
      simp only [Option.map_some] at hn
      cases hn
      change (Data.succ ent L g old e).map _ = _ at hv
      rcases hs : Data.succ ent L g old e with _ | _ | dn' <;> rw [hs] at hv <;>
        try solve | cases hv
      simp only [Option.map_some, Option.some.injEq] at hv
      unfold V5.SiteMachine.enter at hv
      split at hv <;> cases hv
      exact .inr ⟨old, cnt, rfl, hs⟩
    · change ((softValCode5 ent' L g).next (Sum.inr ⟨u, old⟩) e).map
        (Option.map fun d' => (Sum.inr ⟨ent', d'⟩ : (dataValCode5 Q L g w).D)) = _ at hn
      rcases hv : (softValCode5 ent' L g).next (Sum.inr ⟨u, old⟩) e with _ | _ | dn <;>
        rw [hv] at hn <;> try solve | cases hn
      simp only [Option.map_some] at hn
      cases hn
      change ((Ref.Epilogue.machine _ L g).next old e).map _ = _ at hv
      rcases hv' : (Ref.Epilogue.machine _ L g).next old e with _ | _ | z <;> rw [hv'] at hv <;>
        cases hv


end PTX.Kernels.InklingRelDecode.Proof.Softmax.Soft

end

/-! ## Softmax.Soft.Window -/

section

public section

/-! # The strict window of the softmax and the epilogue behind it (V5)

The states of the window are the softmax states of the native value thread machine
(`lateThread`) whose entry has the zero base word and the aligned bases, and the states of the
epilogue behind them. A softmax state steps strictly (`val_step`): the event lands the control
machine in its successor's state predicate at a safe stop state (`Ref.SoftmaxStrict.land`), so
the value machine's step reaches its successor's state predicate (its undefined-behaviour and
dead alternatives are refuted). The epilogue states take no step of the window (its events stay
below pc 2565). The invariant of the window's concrete states is the typed invariant `Inv` with
the warp's lane offset (`MidQ`); the fact of the lane's states is the lane facts along local
runs (`TauLane`); the window's events are well formed (`SWf`), below pc 2565, and the broadcast
of pc 1261 delivers the warp's index. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Softmax.Soft
open PTX.V5.Core (b32)
open PTX PTX.Proof

noncomputable section

variable {Q : Params} {L : Launch} {g : Nat}

/-- The thread state of the value machine at a softmax state. -/
abbrev softSt (w : Value) (ent : Control.Entry) (s : Data.D) (n : Cls → Nat) :
    (lateThread Q L g).D := (.inr ⟨.inl (.prologue w), .inr ⟨ent, .inl s⟩⟩, n)

/-- The thread state of the value machine at an epilogue state. -/
abbrev epiSt (w : Value) (ent : Control.Entry) (z : Epilogue.Control.D) (n : Cls → Nat) :
    (lateThread Q L g).D := (.inr ⟨.inl (.prologue w), .inr ⟨ent, .inr ⟨(), z⟩⟩⟩, n)

/-- What the window needs of the entry. -/
@[expose] def EntOk (ent : Control.Entry) : Prop :=
  ent.base = b32 0 ∧ ent.rel % 2 = 0 ∧ ent.outBase % 4 = 0 ∧ ent.lseBase % 4 = 0

/-- The states of the window. -/
@[expose] def OkS (d : (lateThread Q L g).D) : Prop :=
  ∃ w ent n, EntOk ent ∧ ((∃ s, d = softSt w ent s n) ∨ ∃ z, d = epiSt w ent z n)

/-- The facts the window's events and states need beyond the launch: the launch's shape. -/
@[expose] def WinLaunch (L : Launch) : Prop :=
  L.block % 32 = 0 ∧ L.sharedBase % 1024 = 0 ∧ L.sharedBase + 213344 ≤ 2 ^ 32 ∧
    ∃ s : ℝ, valFloat .f32 (Data.scaleVal L) = .ok s ∧ s ≠ 0

/-- The invariant of the window's concrete states. -/
def WinQ (L : Launch) (g : Nat) (t : TState) : Prop :=
  Proof.Ref.SoftmaxStrict.Inv L t ∧ Proof.Ref.SoftmaxStrict.MidQ L g t

/-- The fact of the lane's states after an event. -/
def WinP (L : Launch) (g : Nat) (t : TState) : Prop :=
  Proof.Ref.SoftmaxStrict.TauLane L g t

/-- The window's events. -/
def WinWf (L : Launch) (g : Nat) (e : Event) : Prop :=
  Proof.Ref.SoftmaxStrict.SWf e ∧ e.pc < 2565 ∧ (e.pc = 1261 → ∀ m a b c recv ok,
    e.kind = .shfl m a b c recv ok → recv = b32 (g % L.block / 32))

private theorem softLaunch (hl : WinLaunch L) : Proof.Ref.SoftmaxStrict.SoftLaunch L :=
  ⟨hl.1, hl.2.1, hl.2.2.1⟩

private theorem epiLaunch (hl : WinLaunch L) : Proof.Ref.Epilogue.EpiLaunch L :=
  ⟨hl.1, hl.2.1, hl.2.2.1⟩

private theorem epiEntry5_bases {ent : Control.Entry} (ho : ent.outBase % 4 = 0)
    (hl : ent.lseBase % 4 = 0) (t : Nat) :
    (epiEntry5 ent t).outBase % 4 = 0 ∧ (epiEntry5 ent t).lseBase % 4 = 0 := by
  unfold epiEntry5 epiAddr5
  split_ifs <;> simp [Epilogue.Control.Entry.outBase, Epilogue.Control.Entry.lseBase, ho, hl]

/-- The row sum and the LSE word at the epilogue's first poll are data. -/
private theorem d32_2565 {t : TState} (hq : Proof.Ref.SoftmaxStrict.Inv L t) (hpc : t.pc = 2565) :
    Proof.Ref.Epilogue.D32r t.regs 1915 ∧ Proof.Ref.Epilogue.D32r t.regs 524 := by
  have hsh := hq.2.2.2.2.2.2.2
  rw [hpc] at hsh
  exact ⟨hsh 1915 false (by decide +kernel), hsh 524 false (by decide +kernel)⟩

/-- **The epilogue's first poll is safe** from a state of the softmax's hand-off. -/
private theorem epi_safe {ent : Control.Entry} {R0 : Nat → Option Value} {c : Proof.Ref.Softmax.D}
    {u : TState} (hl : WinLaunch L) (hok : EntOk ent) (hlane : g % L.block < 128)
    (hin : SoftIn ent L g R0) (hs : c.site = .epilogue) (hat : Proof.Ref.Softmax.AtD ent L g R0 c u)
    (hci : Control.Inv ent (g % L.block) c) (hq : Proof.Ref.SoftmaxStrict.Inv L u) :
    Proof.Ref.SoftmaxStrict.SafeAt L g u := by
  have hx : epiExit5 c = some () := by simp [epiExit5, hs]
  obtain ⟨hE, -⟩ := soft_handoff5 c () u hx ⟨R0, hin, hat⟩ hci
  intro ins hc f
  obtain ⟨ho, hlb⟩ := epiEntry5_bases hok.2.2.1 hok.2.2.2 (g % L.block)
  have hpc : u.pc = 2565 := hat.1.trans (by rw [hs]; rfl)
  exact Proof.Ref.Epilogue.safe_epi (epiLaunch hl) hok.1 ho hlb hlane hE
    (Proof.Ref.Epilogue.TQ.wait hpc (d32_2565 hq hpc)) (by intro h; cases h)
    (by rw [← hE.1]; exact hc) f

private theorem succ_none {ent : Control.Entry} {d : Data.D} {ev : Event}
    (h : Data.succ ent L g d ev = some none) : Control.next ent L g d.c ev = some none := by
  unfold Data.succ at h
  cases hn : Control.next ent L g d.c ev with
  | none => rw [hn] at h; cases h
  | some o =>
    cases o with
    | none => rfl
    | some c => rw [hn] at h; cases h

/-- **A softmax value state steps strictly.** -/
private theorem val_step {ent : Control.Entry} (hl : WinLaunch L) (hok : EntOk ent)
    (hlane : g % L.block < 128) (hSV : ∀ d, (softValEx ent L g).StepAt d) (d : Data.D)
    (hx : epiExit5 d.c = none) (e : Event) :
    Strict5.StepForQP (softValEx ent L g) (WinQ L g) (WinP L g) (WinWf L g) d e := by
  intro t u ins hat hinv hc hq hw hf hp
  have hR : Proof.Ref.SoftmaxStrict.RulesOk L g := Proof.Ref.SoftmaxStrict.rules_ok hl.2.2.2
  obtain ⟨R0, hin, -, ⟨hA, -⟩, -, -, -, -, -, hadr⟩ := hat.1
  have hs : d.c.site ≠ .epilogue := by
    intro h
    simp [epiExit5, h] at hx
  have hpc : t.pc = Proof.Ref.Softmax.Site.pc d.c.site := hA.1
  have hB : Proof.Ref.SoftmaxVals.AdT ent L g t := by
    intro a ha
    rw [hpc] at ha
    exact hadr a ha
  have hO : R0 623 = some (Proof.Ref.Softmax.u32 (L.sharedBase + 213312)) := hin.2.oDone
  obtain ⟨hiu, hno⟩ :=
    Proof.Ref.SoftmaxStrict.land_not_dead hR (softLaunch hl) hok.1 hin.1 hO hA hinv
    hs hB hq.1 hc hf hw.1 hp hq.2 hw.2.2
    (fun c' u' _ hs' hat' hci' hq' => epi_safe hl hok hlane hin hs' hat' hci' hq')
  rcases (hSV d).step ins hat hinv hc hf with (hn | ⟨d', t', hn, hr, hg⟩) | ⟨-, hd⟩
  · exact absurd (Proof.Ref.SoftmaxStrict.next_none (succ_none hn)) hs
  · rcases hg with ⟨ha', hi'⟩ | ⟨f, hub⟩
    · obtain ⟨c', hnc, rfl⟩ := Proof.Ref.SoftmaxVals.succ_inv hn
      obtain ⟨R0', -, -, ⟨hA', -⟩, -⟩ := ha'.1
      exact ⟨_, t', hn, hr, ha', hi', Proof.Ref.SoftmaxStrict.inv_path hR hiu hp hr,
        (Proof.Ref.SoftmaxStrict.mid_next hA hq.2 hf hw.2.2 hnc hA').2⟩
    · exact absurd hub (hno t' f hr)
  · obtain ⟨x, f, hx', hub⟩ := hd
    exact absurd hub (hno x f hx')

theorem epi_pc_ge (s : Epilogue.Site) : 2565 ≤ Epilogue.Site.pc s := by
  cases s with
  | store k =>
    have := Proof.Ref.Epilogue.storePc_ge k
    simp only [Epilogue.Site.pc]
    omega
  | _ => simp [Epilogue.Site.pc]

/-- The value machine's step obligations of a softmax state. -/
theorem softVal_steps (ent : Control.Entry) : ∀ d, (softValEx ent L g).StepAt d :=
  fun _ => softValEx_stepAt (fun _ hE => Proof.Ref.SoftmaxVals.stepAt hE
    (Proof.Ref.SoftmaxVals.alpha_run (L := L) (g := g)))

/-- **The window's states step strictly** on its events. -/
theorem winS_step (hl : WinLaunch L) (hlane : g % L.block < 128) (d : (lateThread Q L g).D)
    (e : Event) (hd : OkS d) :
    Strict5.StepForQP (lateThread Q L g) (WinQ L g) (WinP L g) (WinWf L g) d e := by
  obtain ⟨w, ent, n, hok, ⟨s, rfl⟩ | ⟨z, rfl⟩⟩ := hd
  · have h3 : Strict5.StepForQP (softValCode5 ent L g) (WinQ L g) (WinP L g) (WinWf L g)
        (.inl s) e :=
      Strict5.branch_inl (fun hx => val_step hl hok hlane (softVal_steps ent) s hx e)
        softVal_handoff5
    have h5 : Strict5.StepForQP (dataValCode5 Q L g w) (WinQ L g) (WinP L g) (WinWf L g)
        (.inr ⟨ent, .inl s⟩) e :=
      Strict5.branch_inr (P0 := Proof.Ref.PrologueVals.machine Q L g w)
        (R := fun e => softValCode5 e L g) (exit := fun d => dataExit5 Q L g w d.c) (i := ent)
        h3
    have h6 : Strict5.StepForQP (lateFragV Q L g (.inl (.prologue w))) (WinQ L g) (WinP L g)
        (WinWf L g) (.inr ⟨ent, .inl s⟩) e := h5
    have h7 : Strict5.StepForQP (V5.SiteMachine.branch (Proof.Ref.Startup.machine Q L g).toDeferred
        (lateFragV Q L g) (T5.gatedExit Startup.enterOf (sel L g))) (WinQ L g) (WinP L g)
        (WinWf L g) (.inr ⟨.inl (.prologue w), .inr ⟨ent, .inl s⟩⟩) e :=
      Strict5.branch_inr (i := Sum.inl (Role.prologue w)) h6
    intro t u ins
    exact Strict5.counted (cls := cls) h7 n ins
  · intro t u ins _ _ _ _ hw hf _
    exfalso
    have h1 := EventFrame.fires_source_pc hf
    have h2 := epi_pc_ge z.site
    have h3 : (lateThread Q L g).pc (epiSt w ent z n) = Epilogue.Site.pc z.site := rfl
    have := hw.2.1
    omega

/-- **The window's states are closed under the machine's steps.** -/
theorem winS_next {d d' : (lateThread Q L g).D} {e : Event} (hd : OkS d)
    (hn : (lateThread Q L g).next d e = some (some d')) : OkS d' := by
  obtain ⟨w, ent, n, hok, ⟨s, rfl⟩ | ⟨z, rfl⟩⟩ := hd
  · change (((Data.succ ent L g s e).map (Option.map _)).map _ |>.map _ |>.map _) =
      some (some d') at hn
    rcases h : Data.succ ent L g s e with _ | _ | s' <;> rw [h] at hn
    · cases hn
    · cases hn
    · obtain rfl := Option.some.inj (Option.some.inj hn)
      refine ⟨w, ent, V5.SiteMachine.bump cls n e, hok, ?_⟩
      cases hx : epiExit5 s'.c with
      | none => exact .inl ⟨s', by rw [V5.SiteMachine.enter_none hx]⟩
      | some exit =>
        cases exit
        exact .inr ⟨{}, by rw [V5.SiteMachine.enter_some hx]⟩
  · change (((Epilogue.Control.next (epiEntry5 ent (g % L.block)) L g z e).map _).map _
      |>.map _ |>.map _) = some (some d') at hn
    rcases h : Epilogue.Control.next (epiEntry5 ent (g % L.block)) L g z e with _ | _ | z' <;>
      rw [h] at hn
    · cases hn
    · cases hn
    · obtain rfl := Option.some.inj (Option.some.inj hn)
      exact ⟨w, ent, V5.SiteMachine.bump cls n e, hok, .inr ⟨z', rfl⟩⟩


/-! ## The window's facts in the terms of its users -/

/-- **The lane's states have the window's fact**, from the value facts of the lane. -/
theorem winP_of {X : Execution} (hv : Iface.LateValues L X) (lane : g % L.block < 128) :
    ∀ t, Strict5.LaneAt kernel Assumptions.all L X g t → WinP L g t := by
  rintro t ⟨k, t0, hr, ht⟩ v hvt
  have h : Iface.LaneState L X g v := ⟨k, t0, hr, ht.trans hvt⟩
  exact ⟨⟨hv.noDecline g v lane h, hv.pack g v lane h⟩, hv.half g v lane h, hv.exp2 g v lane h⟩

/-- **A window's event**, from the facts of the words it brings in. -/
theorem winWf_of {e : Event} (hpc : e.pc < 2565)
    (htc : ∀ a vals sh, e.pc ∈ [1265, 2260, 2607] → e.kind = .tc (.ld a vals sh) →
      ∀ v ∈ vals, Proof.Ref.Epilogue.D32 v)
    (hidx : e.pc = 1261 ∨ e.pc = 2603 → ∀ m av bv cv recv ok,
      e.kind = .shfl m av bv cv recv ok → recv = b32 (g % L.block / 32))
    (hld : e.pc = 2252 → ∀ x bs, e.kind = .rd x bs →
      ∃ v, rebuild 3 bs = .ok v ∧ Proof.Ref.Epilogue.D32 v)
    (hbias : e.pc % 2 = 0 → (680 ≤ e.pc ∧ e.pc ≤ 806 ∨ 1124 ≤ e.pc ∧ e.pc ≤ 1250) →
      ∀ x bs, e.kind = .rd x bs → ∃ v, rebuild 3 bs = .ok v)
    (hbfly : e.pc ∈ [1838, 2234, 2242, 2244, 2246, 2248, 2253, 2255] →
      ∀ m av bv cv recv ok, e.kind = .shfl m av bv cv recv ok → Proof.Ref.Epilogue.D32 recv) :
    WinWf L g e :=
  ⟨⟨htc, fun h m av bv cv recv ok hk => ⟨_, hidx h m av bv cv recv ok hk⟩, hld, hbias, hbfly⟩,
    hpc, fun h => hidx (.inl h)⟩

/-- **The window's entry**: the state after the barrier at 573, at the first softmax state, with
the tags of the registers the window reads. -/
theorem winQ_entry {t : TState} (hpc : t.pc = 574) (hf : t.fault = none) (hs : t.sub = 0)
    (ha : t.acc = []) (hpred : ∀ r ∈ [3, 177], ∃ b, t.regs r = some (.pred b))
    (hhalf : ∃ x, t.regs 199 = some (.bits 16 x))
    (hword : ∀ r ∈ [462, 463, 464, 478, 481, 482, 483, 484, 485, 486, 487, 490, 491, 525, 527,
      532, 533, 610, 666, 792, 1912], ∃ x, t.regs r = some (.bits 32 x))
    (hwide : ∀ r ∈ [2019, 2023, 2024], ∃ x, t.regs r = some (.bits 64 x))
    (heven : ∃ x : BitVec 64, t.regs 2019 = some (.bits 64 x) ∧ x.toNat % 2 = 0)
    (hscale : t.regs 525 = some (Data.scaleVal L)) : WinQ L g t := by
  refine ⟨Proof.Ref.SoftmaxStrict.entry_inv hpc hf hs ha
    ⟨hpred, hhalf, hword, hwide, heven, hscale⟩, fun h => ?_⟩
  rw [hpc] at h
  exact absurd h (by decide)

/-- **The row sum and the LSE word at the epilogue's first poll are data.** -/
theorem winQ_d32 {t : TState} (hq : WinQ L g t) (hpc : t.pc = 2565) :
    (∃ x, t.regs 1915 = some x ∧ Proof.Ref.Epilogue.D32 x) ∧
      (∃ x, t.regs 524 = some x ∧ Proof.Ref.Epilogue.D32 x) :=
  d32_2565 hq.1 hpc

/-- **The event of a softmax state of the window is safe.** -/
theorem winQ_safe {w : Value} {ent : Control.Entry} {s : Data.D} {n : Cls → Nat} {t : TState}
    (hl : WinLaunch L) (hok : EntOk ent) (hat : (lateThread Q L g).AtD (softSt w ent s n) t)
    (hq : WinQ L g t) (hs : s.c.site ≠ .epilogue) :
    ∀ ins, kernel.code[t.pc]? = some ins → ∀ f,
      eventTmpl Assumptions.all L g t ins.op ≠ .ub f := by
  have ha : (softValEx ent L g).AtD s t := hat
  obtain ⟨R0, hin, -, ⟨hA, -⟩, -, -, -, -, -, hadr⟩ := ha.1
  have hpc : t.pc = Proof.Ref.Softmax.Site.pc s.c.site := hA.1
  have hB : Proof.Ref.SoftmaxVals.AdT ent L g t := by
    intro a hm
    rw [hpc] at hm
    exact hadr a hm
  exact Proof.Ref.SoftmaxStrict.site_safe (softLaunch hl) hok.1 hin.2.oDone hA hq.1 hq.2 hB hs

end
end PTX.Kernels.InklingRelDecode.Proof.Softmax.Soft

end
end

/-! ## Softmax.Soft.Early -/

section

public section

/-! # The states before the softmax

The startup's and the prologue's states of the value thread: they only follow their own and
their pcs are not those of the score poll and of the shuffle of the maxima. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Softmax.Soft
open PTX PTX.Proof Control Data

variable {Q : Params} {L : Launch} {g : Nat}

/-- The states before the softmax: the startup and the prologue. -/
@[expose] public def Early (s : (lateThread Q L g).D) : Prop :=
  (∃ b, s.1 = .inl b) ∨ ∃ (w : Value) (d : Prologue.Data.D), s.1 = .inr ⟨.inl (.prologue w), .inl d⟩

public theorem early_pred {s s' : (lateThread Q L g).D} {e : Event}
    (h : (lateThread Q L g).next s e = some (some s')) (hs' : Early s') : Early s := by
  obtain ⟨a, b⟩ := V5.SiteMachine.counted_next_some h
  obtain ⟨s0, cnt⟩ := s
  rcases s0 with start | ⟨r, old⟩
  · exact .inl ⟨_, rfl⟩
  change ((lateFragV Q L g r).next old e).map _ = _ at a
  rcases hn : (lateFragV Q L g r).next old e with _ | _ | t <;>
    rw [hn] at a <;> try solve | cases a
  simp only [Option.map_some, Option.some.injEq] at a
  obtain ⟨x, n'⟩ := s'
  cases a
  rcases hs' with ⟨b, hb⟩ | ⟨w, d, hd⟩
  · cases hb
  · cases hd
    rcases old with old | ⟨ent, old⟩
    · exact .inr ⟨w, old, rfl⟩
    · change ((softValCode5 ent L g).next old e).map _ = _ at hn
      rcases hv : (softValCode5 ent L g).next old e with _ | _ | dn <;> rw [hv] at hn <;> cases hn

private theorem startup_far (st : Startup.Site) : st.pc ≠ 1257 ∧ st.pc ≠ 1838 := by
  cases st <;> first | decide | (rename_i r; cases r <;> decide)

public theorem early_pc {s : (lateThread Q L g).D} (h : Early s) :
    (lateThread Q L g).pc s ≠ 1257 ∧ (lateThread Q L g).pc s ≠ 1838 := by
  obtain ⟨s0, cnt⟩ := s
  rcases h with ⟨b, hb⟩ | ⟨w, d, hd⟩
  · change s0 = _ at hb
    subst hb
    exact startup_far _
  · change s0 = _ at hd
    subst hd
    have := d.c.site.pc_range
    change d.c.site.pc ≠ 1257 ∧ d.c.site.pc ≠ 1838
    omega

end PTX.Kernels.InklingRelDecode.Proof.Softmax.Soft

end
end

/-! ## Softmax.Soft.Induct -/

section

/-! # An invariant of the softmax value machine along the trace

A property of the value machine's state (and the position) that holds at its first state and is
kept by each step of the machine on an event of the trace (an event that is not undefined
behaviour, at the pc of the state's site) holds at every softmax state the thread reaches. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Softmax.Soft
open PTX PTX.Proof Control Data

variable {Q : Params} {L : Launch} {g : Nat}

/-- **An invariant of the softmax value machine along the trace**, which may mention the entry. -/
public theorem soft_induct_ent {m : Mem0} {X : Execution} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (J : Control.Entry → Nat → Data.D → Prop)
    (init : ∀ ent k, J ent k {})
    (step : ∀ k ent old y e, X.get (g, k) = some e → (∀ f, e.kind ≠ .ub f) →
      e.pc = old.c.site.pc → succ ent L g old e = some (some y) → J ent k old → J ent (k + 1) y) :
    ∀ k, k ≤ (X.tr g).length → ∀ s, V5.Frame.stateAt (lateThread Q L) X g k = some (some s) →
      Frame5.NoUbBefore X g k → ∀ w ent y n, s = softVState w ent y n → J ent k y := by
  have key := Frame5.stateAt_inv (C := lateThread Q L) (X := X) (g := g)
    (fun k s => Frame5.NoUbBefore X g k → ∀ w ent y n, s = softVState w ent y n → J ent k y)
    (by
      intro nub w ent y n h
      rw [lateThread_init_eq] at h
      cases h)
    (by
      intro k e s s' he hs IH hn nub'
      have nub0 : Frame5.NoUbBefore X g k := fun j hj => nub' j (by omega)
      have he' : X.get (g, k) = some e := he
      have hu : ∀ f, e.kind ≠ .ub f := nub' k (by omega) e he'
      have pc := Frame5.event_pcU (fun g h => lateThread_sound hp h) hX he' hs hu
      intro w ent y n hsd
      subst hsd
      rcases softV_pred hn with ⟨rfl, d, cnt, rfl⟩ | ⟨old, cnt, rfl, hv⟩
      · exact init _ _
      · rw [softVState_pc] at pc
        exact step k ent old y e he' hu pc hv (IH nub0 w ent old cnt rfl))
  exact fun k hk s hs nub => key k s hk hs nub

/-- **An invariant of the softmax value machine along the trace.** -/
public theorem soft_induct {m : Mem0} {X : Execution} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (J : Nat → Data.D → Prop)
    (init : ∀ k, J k {})
    (step : ∀ k ent old y e, X.get (g, k) = some e → (∀ f, e.kind ≠ .ub f) →
      e.pc = old.c.site.pc → succ ent L g old e = some (some y) → J k old → J (k + 1) y) :
    ∀ k, k ≤ (X.tr g).length → ∀ s, V5.Frame.stateAt (lateThread Q L) X g k = some (some s) →
      Frame5.NoUbBefore X g k → ∀ w ent y n, s = softVState w ent y n → J k y :=
  soft_induct_ent hp hX (fun _ => J) (fun _ => init) fun k ent => step k ent

end PTX.Kernels.InklingRelDecode.Proof.Softmax.Soft

end

/-! ## Softmax.Soft.At574 -/

section

public section

/-! # A state of the value machine at position 574 is the first softmax state

The prologue's exit site has position 574 too, but it is no state of the thread machine (the
hand-off enters the softmax at once). -/

namespace PTX.Kernels.InklingRelDecode.Proof.Softmax.Soft
open PTX PTX.Proof

noncomputable section

variable {Q : Params} {L : Launch} {g : Nat}

private theorem site_574 (s : Prologue.Site) (h : s.pc = 574) : s = .exit := by
  revert h
  cases s <;> try (intro _; rfl)
  all_goals (repeat' (rename_i j; revert j))
  all_goals decide +kernel

/-- **A state of the value machine at position 574 is a softmax state.** -/
theorem soft_574 {d : (lateThread Q L g).D} (hinv : (lateThread Q L g).inv d)
    (hpc : (lateThread Q L g).pc d = 574) : ∃ w ent s n, d = softSt w ent s n := by
  obtain ⟨s, n⟩ := d
  rcases s with ⟨s, tm, x, w⟩ | ⟨r, s⟩
  · exfalso
    change s.pc = 574 at hpc
    revert hpc
    cases s <;> first | decide | (rename_i r; cases r <;> decide)
  · rcases r with r | r
    · cases r with
      | prologue w =>
        rcases s with s | ⟨e, s | ⟨⟨⟩, s⟩⟩
        · exfalso
          have no : dataExit5 Q L g w s.c = none := hinv.2
          have hs : s.c.site = .exit := site_574 _ hpc
          simp [dataExit5, hs] at no
        · exact ⟨w, e, s, n, rfl⟩
        · exfalso
          have := (Epilogue.Site.pc_range s.site).1
          change s.site.pc = 574 at hpc
          omega
      | dispatch w x =>
        exfalso
        rcases s with ⟨s, i⟩ | ⟨r, s⟩
        · change s.pc = 574 at hpc
          revert hpc
          cases s <;> decide
        · have bounds : 2337 ≤ (workerFrag5 Q L g w x r).pc s := by
            cases r with
            | mma =>
              change 2337 ≤ s.site.pc
              generalize s.site = site
              cases site <;> first | decide | (rename_i j; fin_cases j <;> decide)
            | loader =>
              change 2337 ≤ s.site.pc
              generalize s.site = site
              cases site <;> first | decide | (rename_i j; fin_cases j <;> decide) |
                (rename_i j b; fin_cases j <;> cases b <;> decide)
          have : (workerFrag5 Q L g w x r).pc s = 574 := hpc
          omega
    · exfalso
      cases r <;> first | (change (27 : Nat) = 574 at hpc; omega) |
        (change (2337 : Nat) = 574 at hpc; omega)

end
end PTX.Kernels.InklingRelDecode.Proof.Softmax.Soft

end
end

/-! ## Softmax.Soft.Ledger -/

section

/-! # The round counter of the value machine and the polls of the trace

At a state of the value machine the successful polls of `s_ready` before it are the state's
round counter plus one once the poll of the round is past. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Softmax.Soft
open PTX PTX.Proof Control Data

variable {L : Launch} {g : Nat}

/-- The polls of pc 1257 before position `k` match the counter of a state. -/
@[expose] public def Led (X : Execution) (g k : Nat) (y : Data.D) : Prop :=
  V5.pollRound 1257 ((X.tr g).take k) = y.c.i + y.c.site.afterS.toNat

private theorem site_1257 (s : Site) (h : s.pc = 1257) : s = .waitS := by
  revert h
  cases s <;> repeat' first | decide +kernel | (rename_i j; revert j)

theorem Site.pc_ne_1257 {s : Site} (h : s ≠ .waitS) : s.pc ≠ 1257 := fun e => h (site_1257 s e)

private theorem next_led {e : Entry} {d dn : Control.D} {ev : Event}
    (step : Control.next e L g d ev = some (some dn)) :
    (d.site ≠ .waitS ∧ dn.i = d.i ∧ dn.site.afterS = d.site.afterS) ∨
    (d.site ≠ .waitS ∧ (d.site = .bar21 ∨ d.site = .arrive) ∧ dn.i = d.i + 1 ∧
      dn.site.afterS = false ∧ d.site.afterS = true) ∨
    (d.site = .waitS ∧ ((dn.site = .shfl4 ∧ dn.i = d.i ∧ ∃ a b c s, ev.kind = .wait a b true c s) ∨
      (dn.site = .waitS ∧ dn.i = d.i ∧ ∃ a b c s, ev.kind = .wait a b false c s))) := by
  obtain ⟨s, i, v⟩ := d
  have loop : ∀ t i, (loopSite e t i).afterS = false := by
    intro t i
    unfold loopSite
    split <;> first | rfl | (split <;> rfl)
  by_cases hw : s = .waitS
  · subst hw
    simp only [Control.next] at step
    split at step
    · rename_i hk
      split at step
      · rename_i hok
        cases step
        subst hok
        exact .inr (.inr ⟨rfl, .inl ⟨by simp, rfl, _, _, _, _, hk⟩⟩)
      · rename_i hok
        cases step
        simp only [Bool.not_eq_true] at hok
        subst hok
        exact .inr (.inr ⟨rfl, .inr ⟨rfl, rfl, _, _, _, _, hk⟩⟩)
    · cases step
  cases s <;> simp only [Control.next, advance] at step
  all_goals try exact absurd rfl hw
  all_goals repeat' split at step
  all_goals cases step
  all_goals dsimp only
  all_goals first
    | exact .inl ⟨hw, rfl, rfl⟩
    | exact .inl ⟨hw, rfl, by rw [loop]; rfl⟩
    | exact .inr (.inl ⟨hw, by simp, rfl, by rw [loop], rfl⟩)

private theorem ok_poll {ev : Event} {a b c s} (hpc : ev.pc = 1257)
    (hk : ev.kind = .wait a b true c s) :
    V5.okPollAt 1257 ev = true := by
  obtain ⟨p, kk⟩ := ev
  change p = 1257 at hpc
  change kk = _ at hk
  subst hk hpc
  simp [V5.okPollAt]

private theorem no_poll {ev : Event} {a b c s} (hk : ev.kind = .wait a b false c s) :
    V5.okPollAt 1257 ev = false := by
  obtain ⟨p, kk⟩ := ev
  change kk = _ at hk
  subst hk
  simp [V5.okPollAt]

/-- **The counter follows the polls**: one step keeps `Led`. -/
public theorem led_step {X : Execution} {k : Nat} {ent : Entry} {old y : Data.D} {e : Event}
    (he : X.get (g, k) = some e) (pc : e.pc = old.c.site.pc)
    (hn : succ ent L g old e = some (some y)) (h : Led X g k old) : Led X g (k + 1) y := by
  obtain ⟨c', hnc, rfl⟩ := succ_inv hn
  unfold Led at h ⊢
  dsimp only at h ⊢
  rcases next_led hnc with ⟨hw, hi, hs⟩ | ⟨hw, -, hi, hs, ho⟩ |
    ⟨hw, ⟨s4, hi, a, b, c, s, hk⟩ | ⟨s4, hi, a, b, c, s, hk⟩⟩
  · rw [poll_same he (by rw [pc]; exact Site.pc_ne_1257 hw), hi, hs]
    exact h
  · rw [poll_same he (by rw [pc]; exact Site.pc_ne_1257 hw), hi, hs]
    rw [ho] at h
    simpa using h
  · have p1257 : e.pc = 1257 := by rw [pc, hw]; rfl
    rw [poll_step he, ok_poll p1257 hk, hi, s4]
    rw [hw] at h
    simpa [Site.afterS] using h
  · have p1257 : e.pc = 1257 := by rw [pc, hw]; rfl
    rw [poll_step he, no_poll hk, hi, s4]
    rw [hw] at h
    simpa [Site.afterS] using h

end PTX.Kernels.InklingRelDecode.Proof.Softmax.Soft

end

/-! ## Softmax.Soft.Ind -/

section

/-! # An invariant of the value machine with its control invariant and its round counter

The step of a property of the value machine may use the control machine's invariant of the state
before it and the match of its round counter with the polls of the trace (`Led`). -/

namespace PTX.Kernels.InklingRelDecode.Proof.Softmax.Soft
open PTX PTX.Proof Control Data

variable {Q : Params} {L : Launch} {g : Nat}

private theorem inv_init {ent : Control.Entry} (ok : ent.Ok) (t : g % L.block < 256) :
    Inv ent (g % L.block) ({} : Data.D).c :=
  ⟨ok, t, Nat.zero_le _, fun _ => rfl, (fun _ h => by cases h), (fun _ h => by cases h),
    (fun h => by cases h), fun _ h => absurd rfl h⟩

/-- The instruction the event of a state fires: the state's thread, instruction and result. -/
@[expose] public def Fired (ent : Control.Entry) (L : Launch) (g : Nat) (y : Data.D)
    (e : Event) : Prop :=
  ∃ (t : TState) (ins : Instr) (o : Option TState), (softValEx ent L g).AtD y t ∧
    kernel.code[y.c.site.pc]? = some ins ∧
    Fires y.c.site.pc (eventTmpl Assumptions.all L g t ins.op) e o

/-- **An invariant of the value machine with its control invariant and its poll counter.** -/
public theorem soft_ind {m : Mem0} {X : Execution} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (J : Control.Entry → Nat → Data.D → Prop)
    (init : ∀ ent k, ent.Ok → V5.pollRound 1257 ((X.tr g).take k) = 0 → J ent k {})
    (step : ∀ k ent old y e, ent.Ok → X.get (g, k) = some e → (∀ f, e.kind ≠ .ub f) →
      Fired ent L g old e → e.pc = old.c.site.pc → succ ent L g old e = some (some y) →
      Led X g k old →
      Inv ent (g % L.block) old.c → J ent k old → J ent (k + 1) y) :
    ∀ k, k ≤ (X.tr g).length → ∀ s, V5.Frame.stateAt (lateThread Q L) X g k = some (some s) →
      Frame5.NoUbBefore X g k →
      (Early s → V5.pollRound 1257 ((X.tr g).take k) = 0) ∧
      ∀ w ent y n, s = softVState w ent y n → ent.Ok →
        Led X g k y ∧ Inv ent (g % L.block) y.c ∧ J ent k y := by
  have thr : g % L.block < 256 := hp.block ▸ Nat.mod_lt _ (by rw [hp.block]; decide)
  have key := Frame5.stateAt_inv (C := lateThread Q L) (X := X) (g := g)
    (fun k s => Frame5.NoUbBefore X g k → (Early s → V5.pollRound 1257 ((X.tr g).take k) = 0) ∧
      ∀ w ent y n, s = softVState w ent y n → ent.Ok →
        Led X g k y ∧ Inv ent (g % L.block) y.c ∧ J ent k y)
    (by
      intro nub
      refine ⟨fun _ => by simp [V5.pollRound], fun w ent y n h => ?_⟩
      rw [lateThread_init_eq] at h
      cases h)
    (by
      intro k e s s' he hs IH hn nub'
      have nub0 : Frame5.NoUbBefore X g k := fun j hj => nub' j (by omega)
      have he' : X.get (g, k) = some e := he
      have hu : ∀ f, e.kind ≠ .ub f := nub' k (by omega) e he'
      obtain ⟨E1, E2⟩ := IH nub0
      have pc := Frame5.event_pcU (fun g h => lateThread_sound hp h) hX he' hs hu
      refine ⟨fun hearly => ?_, fun w ent y n hsd ok => ?_⟩
      · have es := early_pred hn hearly
        rw [poll_same he' (pc ▸ (early_pc es).1), E1 es]
      · subst hsd
        rcases softV_pred hn with ⟨rfl, d, cnt, rfl⟩ | ⟨old, cnt, rfl, hv⟩
        · have es : Early (proVState (Q := Q) (L := L) (g := g) w d cnt) := .inr ⟨w, d, rfl⟩
          have p0 : V5.pollRound 1257 ((X.tr g).take (k + 1)) = 0 := by
            rw [poll_same he' (pc ▸ (early_pc es).1), E1 es]
          exact ⟨by simpa [Led, Site.afterS] using p0, inv_init ok thr, init ent _ ok p0⟩
        · rw [softVState_pc] at pc
          obtain ⟨led, inv, J0⟩ := E2 w ent old cnt rfl ok
          obtain ⟨c', hnc, rfl⟩ := succ_inv hv
          obtain ⟨t, ins, o, ht, hc, fire⟩ :=
            softVal_fired_at hp hX he' hs hu
          exact ⟨led_step he' pc hv led, inv_next inv hnc, step k ent old _ e ok he' hu
            ⟨t, ins, o, ht, hc, fire⟩ pc hv led inv J0⟩)
  exact fun k hk s hs nub => key k s hk hs nub

end PTX.Kernels.InklingRelDecode.Proof.Softmax.Soft

end

/-! ## Softmax.Soft.CurDefs -/

section

public section

/-! # The bias words of the value state

A word of the value state that stands for a bias is the `bf16` word of the specification's bias, or
the default (a zero) when the specification's bias is zero. In round `i` the words `cur` are the
biases of the block `splits * i + x`, and the loads of the loop fill `ld` with those of the next. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Softmax.Soft
open PTX PTX.Proof Control Data

/-- A bias word reads as the bias `b`. -/
@[expose] def BW (v : Value) (b : ℝ) : Prop := v = .float .bf16 b ∨ (v = dflt ∧ b = 0)

/-- The sites from the entry of the loop to its end. -/
@[expose] def loopLike : Site → Bool
  | .setMaxReg | .bar0 | .pre _ | .epilogue => false
  | _ => true

/-- The sites after the loop's own bias loads. -/
@[expose] def postNxt : Site → Bool
  | .setMaxReg | .bar0 | .pre _ | .nxt _ | .epilogue => false
  | _ => true

/-- The sites whose event changes no bias word. -/
@[expose] def Plain : Site → Bool
  | .setMaxReg | .bar0 | .pre _ | .nxt _ | .bar21 | .arrive | .epilogue => false
  | _ => true

/-- What the entry says about the CTA. -/
structure EntSp (Q : Params) (L : Launch) (g : Nat) (ent : Control.Entry) : Prop where
  split : ent.split = (L.ctaidOf (g / L.block)).get .x
  splits : ent.splits = Q.splits
  nbias : ent.nbias = Q.nBias ((L.ctaidOf (g / L.block)).get .z)

/-- **The bias words of a state** (of a lane whose row loads): the preloads so far, the words the
loop's packs read, the loop's loads so far and the words the next round will read. -/
structure CurBody (Q : Params) (L : Launch) (g : Nat) (ent : Control.Entry) (y : Data.D) :
    Prop where
  pre : ∀ j : Fin 64, y.c.site = .pre j →
    ∀ j' < j.val, y.v.ld j' = .float .bf16 (Lib.laneBias Q L g 0 j')
  cur : loopLike y.c.site = true → ∀ j' < 64, BW (y.v.cur j') (Lib.laneBias Q L g y.c.i j')
  nxt : ∀ j : Fin 64, y.c.site = .nxt j →
    ∀ j' < j.val, y.v.ld j' = .float .bf16 (Lib.laneBias Q L g (y.c.i + 1) j')
  post : postNxt y.c.site = true → y.c.i + 1 < ent.limit →
    ∀ j' < 64, BW (y.v.ld j') (Lib.laneBias Q L g (y.c.i + 1) j')

/-- **The bias words of a state.** -/
@[expose] def CurOk (Q : Params) (L : Launch) (g : Nat) (ent : Control.Entry) (y : Data.D) : Prop :=
  validRow ent (g % L.block) = true → CurBody Q L g ent y

theorem Plain.post {s : Site} (h : Plain s = true) : postNxt s = true := by
  cases s <;> simp_all [Plain, postNxt]

theorem postNxt.loop {s : Site} (h : postNxt s = true) : loopLike s = true := by
  cases s <;> simp_all [postNxt, loopLike]

theorem postNxt.not_pre {s : Site} (h : postNxt s = true) (j : Fin 64) : s ≠ .pre j := by
  rintro rfl; simp [postNxt] at h

theorem postNxt.not_nxt {s : Site} (h : postNxt s = true) (j : Fin 64) : s ≠ .nxt j := by
  rintro rfl; simp [postNxt] at h

/-- The biases of a block below the first one with a bias are zero. -/
theorem laneBias_zero {Q : Params} {L : Launch} {g i : Nat}
    (h : Q.splits * i + (L.ctaidOf (g / L.block)).get .x <
      Q.nBias ((L.ctaidOf (g / L.block)).get .z))
    (j : Nat) (hj : j < 64) : Lib.laneBias Q L g i j = 0 := by
  unfold Lib.laneBias bias
  have : ¬ Q.nBias ((L.ctaidOf (g / L.block)).get .z) * 128 ≤ Lib.laneKey Q L g i j := by
    unfold Lib.laneKey
    omega
  simp [this]

variable {Q : Params} {L : Launch} {g : Nat} {ent : Control.Entry}

/-- The words of a block below the first one with a bias read as zero. -/
theorem bw_zero (h : Q.splits * i + (L.ctaidOf (g / L.block)).get .x <
      Q.nBias ((L.ctaidOf (g / L.block)).get .z)) (j : Nat) (hj : j < 64) :
    BW dflt (Lib.laneBias Q L g i j) := .inr ⟨rfl, laneBias_zero h j hj⟩

/-- A loop that did not start the preloads has no bias in its first block. -/
theorem zero_first (E : EntSp Q L g ent) (ok : ent.Ok) (hv : validRow ent (g % L.block) = true)
    (hl : 0 < ent.limit) (hn : preEnabled ent (g % L.block) = false) :
    Q.splits * 0 + (L.ctaidOf (g / L.block)).get .x <
      Q.nBias ((L.ctaidOf (g / L.block)).get .z) := by
  have lim := ok.limitEq
  simp only [preEnabled, hv, Bool.true_and, decide_eq_false_iff_not, not_and] at hn
  split_ifs at lim with h31
  · have := hn (by omega) h31
    rw [← E.split, ← E.nbias]
    omega
  · omega

/-- A loop that did not start the loads of the next block has no bias in it. -/
theorem zero_next (E : EntSp Q L g ent) (ok : ent.Ok) (hv : validRow ent (g % L.block) = true)
    (hl : i + 1 < ent.limit) (hn : nextEnabled ent (g % L.block) i = false) :
    Q.splits * (i + 1) + (L.ctaidOf (g / L.block)).get .x <
      Q.nBias ((L.ctaidOf (g / L.block)).get .z) := by
  have lim := ok.limitEq
  simp only [nextEnabled, hv, Bool.true_and, decide_eq_false_iff_not, not_and] at hn
  split_ifs at lim with h31
  · have := hn (by omega) h31
    rw [← E.split, ← E.nbias, ← E.splits]
    nlinarith
  · omega

end PTX.Kernels.InklingRelDecode.Proof.Softmax.Soft

end
end

/-! ## Softmax.Soft.OvAt -/

section

public section

/-! # The accumulator words of the value state

On the rescale path (from the wait of the accumulator load to the wait of the rescale store) the
value state's `ov` is what the accumulator load of the round returned. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Softmax.Soft
open PTX PTX.Proof Control Data

variable {Q : Params} {L : Launch} {g : Nat} {ent : Control.Entry}

/-- The sites of the rescale path after the accumulator load. -/
@[expose] def ovSite : Site → Bool
  | .waitLdO | .bar24 | .stO | .waitStO => true
  | _ => false

/-- **The accumulator words**: on the rescale path `ov` is the words of the round's load. -/
structure OvOk (X : Execution) (g k : Nat) (y : Data.D) : Prop where
  ev : ovSite y.c.site = true → ∃ k' a sh, k' < k ∧
    X.get (g, k') = some ⟨2260, .tc (.ld a y.v.ov sh)⟩ ∧
    V5.pollRound 1257 ((X.tr g).take k') = y.c.i + 1
  len : ovSite y.c.site = true → y.v.ov.length = 64

theorem ovSite_loop (e : Control.Entry) (t i : Nat) : ovSite (loopSite e t i) = false := by
  unfold loopSite
  split <;> first | rfl | (split <;> rfl)

theorem rec_ov {d : Data.D} {e : Event} {s : Site} (h : d.c.site ≠ .ldO) :
    (record L d e s).ov = d.v.ov := by
  obtain ⟨⟨s0, i, hh⟩, v⟩ := d
  cases s0 <;> try (exact absurd rfl h)
  all_goals (unfold record; dsimp only; repeat' split)
  all_goals first | rfl | simp_all

theorem next_ov {d dn : Control.D} {ev : Event} {g : Nat}
    (step : Control.next ent L g d ev = some (some dn)) (h : ovSite dn.site = true) :
    (d.site = .ldO ∨ ovSite d.site = true) ∧ dn.i = d.i := by
  obtain ⟨s, i, v⟩ := d
  cases s <;> simp only [Control.next, advance] at step
  all_goals repeat' split at step
  all_goals cases step
  all_goals first
    | (exfalso; rw [ovSite_loop] at h; exact Bool.false_ne_true h)
    | simp_all [ovSite]

/-- **The event of the accumulator load**: a load of 64 words at pc 2260. -/
theorem fired_ldO {old : Data.D} {e : Event} (hf : Fired ent L g old e)
    (hs : old.c.site = .ldO) (hu : ∀ f, e.kind ≠ .ub f) :
    ∃ a vals sh, e = ⟨2260, .tc (.ld a vals sh)⟩ ∧ vals.length = 64 := by
  obtain ⟨t, ins, o, ht, hc, fire⟩ := hf
  have pc : old.c.site.pc = 2260 := by rw [hs]; rfl
  change kernel.code[old.c.site.pc]? = some ins at hc
  change Fires old.c.site.pc (eventTmpl Assumptions.all L g t ins.op) e o at fire
  rw [pc] at hc fire
  obtain rfl := Option.some.inj (hc.symm.trans (code_at% 2260))
  have hw : Assumptions.all.any (·.tcLdWait t.pc) = false := by
    have hpc : t.pc = Ref.Softmax.Site.pc old.c.site := (softValEx ent L g).atD_pc ht
    rw [hpc, hs]
    decide +kernel
  obtain ⟨a, vals, hl, rfl⟩ := TcOperands.fires_tcLd_kind (fun s h => by cases h) fire hw hu
  exact ⟨a, vals, _, rfl, by rw [hl]; rfl⟩

theorem ov_step {X : Execution} {k : Nat} {old y : Data.D} {e : Event}
    (he : X.get (g, k) = some e) (hu : ∀ f, e.kind ≠ .ub f) (fd : Fired ent L g old e)
    (hn : succ ent L g old e = some (some y)) (led : Led X g k old) (J : OvOk X g k old) :
    OvOk X g (k + 1) y := by
  obtain ⟨c', hnc, rfl⟩ := succ_inv hn
  have key : ∀ hs : ovSite c'.site = true, (∃ k' a sh, k' < k + 1 ∧
      X.get (g, k') = some ⟨2260, .tc (.ld a (record L old e c'.site).ov sh)⟩ ∧
      V5.pollRound 1257 ((X.tr g).take k') = c'.i + 1) ∧
        (record L old e c'.site).ov.length = 64 := by
    intro hs
    obtain ⟨hold, hi⟩ := next_ov hnc hs
    rcases hold with hl | hsc
    · obtain ⟨a, vals, sh, rfl, hl64⟩ := fired_ldO fd hl hu
      have rs : (record L old ⟨2260, .tc (.ld a vals sh)⟩ c'.site).ov = vals := by
        simp [record, hl]
      refine ⟨⟨k, a, sh, by omega, by rw [rs]; exact he, ?_⟩, by rw [rs]; exact hl64⟩
      have := led
      simp only [Led, hl, Site.afterS, Bool.toNat_true] at this
      rw [this, hi]
    · have hne : old.c.site ≠ .ldO := fun h => by simp [h, ovSite] at hsc
      rw [rec_ov hne]
      obtain ⟨k', a, sh, hk', hg, hp⟩ := J.ev hsc
      exact ⟨⟨k', a, sh, by omega, hg, by rw [hp, hi]⟩, J.len hsc⟩
  exact ⟨fun hs => key hs |>.1, fun hs => key hs |>.2⟩

/-- **The accumulator words of the value state along the trace.** -/
theorem soft_ov {m : Mem0} {X : Execution} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) :
    ∀ k, k ≤ (X.tr g).length → ∀ s, V5.Frame.stateAt (lateThread Q L) X g k = some (some s) →
      Frame5.NoUbBefore X g k → ∀ w ent y n, s = softVState w ent y n → ent.Ok →
        OvOk X g k y := by
  intro k hk s hs nub w ent y n hsd ok
  exact (soft_ind hp hX (fun _ k y => OvOk X g k y)
    (fun _ _ _ _ => ⟨fun h => by simp [ovSite] at h, fun h => by simp [ovSite] at h⟩)
    (fun k ent old y e ok he hu fd pc hn led inv J => ov_step he hu fd hn led J)
    k hk s hs nub).2 w ent y n hsd ok |>.2.2

end PTX.Kernels.InklingRelDecode.Proof.Softmax.Soft

end
end

/-! ## Softmax.Soft.ScoreAt -/

section

public section

/-! # The score words of the value state

After the score load of a round the value state's `s` is what the load of the trace returned: the
event of the load, its 64 words, and the round counter of the poll before it. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Softmax.Soft
open PTX PTX.Proof Control Data

variable {Q : Params} {L : Launch} {g : Nat} {ent : Control.Entry}

/-- The sites from the score load's successor to the end of the round. -/
@[expose] def scored : Site → Bool
  | .setMaxReg | .bar0 | .pre _ | .nxt _ | .waitS | .shfl4 | .ldS | .epilogue => false
  | _ => true

/-- **The score words**: at a site after the load, `s` is the load's words, of this round. -/
structure ScOk (X : Execution) (g k : Nat) (y : Data.D) : Prop where
  ev : scored y.c.site = true → ∃ k' a sh, k' < k ∧
    X.get (g, k') = some ⟨1265, .tc (.ld a y.v.s sh)⟩ ∧
    V5.pollRound 1257 ((X.tr g).take k') = y.c.i + 1
  len : scored y.c.site = true → y.v.s.length = 64

theorem scored_loop (e : Control.Entry) (t i : Nat) : scored (loopSite e t i) = false := by
  unfold loopSite
  split <;> first | rfl | (split <;> rfl)

theorem rec_s {d : Data.D} {e : Event} {s : Site} (h : d.c.site ≠ .ldS) :
    (record L d e s).s = d.v.s := by
  obtain ⟨⟨s0, i, hh⟩, v⟩ := d
  cases s0 <;> try (exact absurd rfl h)
  all_goals (unfold record; dsimp only; repeat' split)
  all_goals first | rfl | simp_all

theorem next_scored {d dn : Control.D} {ev : Event} {g : Nat}
    (step : Control.next ent L g d ev = some (some dn)) (h : scored dn.site = true) :
    (d.site = .ldS ∨ scored d.site = true) ∧ dn.i = d.i := by
  obtain ⟨s, i, v⟩ := d
  cases s <;> simp only [Control.next, advance] at step
  all_goals repeat' split at step
  all_goals cases step
  all_goals first
    | (exfalso; rw [scored_loop] at h; exact Bool.false_ne_true h)
    | simp_all [scored]

/-- **The event of the score load**: a load of 64 words at pc 1265. -/
theorem fired_ldS {old : Data.D} {e : Event} (hf : Fired ent L g old e)
    (hs : old.c.site = .ldS) (hu : ∀ f, e.kind ≠ .ub f) :
    ∃ a vals sh, e = ⟨1265, .tc (.ld a vals sh)⟩ ∧ vals.length = 64 := by
  obtain ⟨t, ins, o, ht, hc, fire⟩ := hf
  have pc : old.c.site.pc = 1265 := by rw [hs]; rfl
  change kernel.code[old.c.site.pc]? = some ins at hc
  change Fires old.c.site.pc (eventTmpl Assumptions.all L g t ins.op) e o at fire
  rw [pc] at hc fire
  obtain rfl := Option.some.inj (hc.symm.trans (code_at% 1265))
  have hw : Assumptions.all.any (·.tcLdWait t.pc) = false := by
    have hpc : t.pc = Ref.Softmax.Site.pc old.c.site := (softValEx ent L g).atD_pc ht
    rw [hpc, hs]
    decide +kernel
  obtain ⟨a, vals, hl, rfl⟩ := TcOperands.fires_tcLd_kind (fun s h => by cases h) fire hw hu
  exact ⟨a, vals, _, rfl, by rw [hl]; rfl⟩

theorem sc_step {X : Execution} {k : Nat} {old y : Data.D} {e : Event}
    (he : X.get (g, k) = some e) (hu : ∀ f, e.kind ≠ .ub f) (fd : Fired ent L g old e)
    (hn : succ ent L g old e = some (some y)) (led : Led X g k old) (J : ScOk X g k old) :
    ScOk X g (k + 1) y := by
  obtain ⟨c', hnc, rfl⟩ := succ_inv hn
  have key : ∀ hs : scored c'.site = true, (∃ k' a sh, k' < k + 1 ∧
      X.get (g, k') = some ⟨1265, .tc (.ld a (record L old e c'.site).s sh)⟩ ∧
      V5.pollRound 1257 ((X.tr g).take k') = c'.i + 1) ∧
        (record L old e c'.site).s.length = 64 := by
    intro hs
    obtain ⟨hold, hi⟩ := next_scored hnc hs
    rcases hold with hl | hsc
    · obtain ⟨a, vals, sh, rfl, hl64⟩ := fired_ldS fd hl hu
      have rs : (record L old ⟨1265, .tc (.ld a vals sh)⟩ c'.site).s = vals := by simp [record, hl]
      refine ⟨⟨k, a, sh, by omega, by rw [rs]; exact he, ?_⟩, by rw [rs]; exact hl64⟩
      have := led
      simp only [Led, hl, Site.afterS, Bool.toNat_true] at this
      rw [this, hi]
    · have hne : old.c.site ≠ .ldS := fun h => by simp [h, scored] at hsc
      rw [rec_s hne]
      obtain ⟨k', a, sh, hk', hg, hp⟩ := J.ev hsc
      exact ⟨⟨k', a, sh, by omega, hg, by rw [hp, hi]⟩, J.len hsc⟩
  exact ⟨fun hs => key hs |>.1, fun hs => key hs |>.2⟩

/-- **The score words of the value state along the trace.** -/
theorem soft_sc {m : Mem0} {X : Execution} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) :
    ∀ k, k ≤ (X.tr g).length → ∀ s, V5.Frame.stateAt (lateThread Q L) X g k = some (some s) →
      Frame5.NoUbBefore X g k → ∀ w ent y n, s = softVState w ent y n → ent.Ok →
        ScOk X g k y := by
  intro k hk s hs nub w ent y n hsd ok
  exact (soft_ind hp hX (fun _ k y => ScOk X g k y)
    (fun _ _ _ _ => ⟨fun h => by simp [scored] at h, fun h => by simp [scored] at h⟩)
    (fun k ent old y e ok he hu fd pc hn led inv J => sc_step he hu fd hn led J)
    k hk s hs nub).2 w ent y n hsd ok |>.2.2

end PTX.Kernels.InklingRelDecode.Proof.Softmax.Soft

end
end

/-! ## Softmax.Soft.Entry -/

section

public section

/-! # The state of the lane at its first softmax event

A clean event at position 574 of a data lane is fired at a softmax state of the value machine
(`soft_574`), whose entry has the zero base word (`recorded_zero`) and the launch's request
numbers and bases (`reached_numbers`). -/

namespace PTX.Kernels.InklingRelDecode.Proof.Softmax.Soft
open PTX.V5.Core (b32)
open PTX PTX.Proof

noncomputable section

variable {Q : Params} {L : Launch} {m : Mem0} {X : Execution} {g : Nat}

theorem entOk_of {w : Value} {ent : Control.Entry} (hp : Pre Q L m) (zero : ent.base = b32 0)
    (nums : EntryNumbers Q L g w ent) : EntOk ent := by
  obtain ⟨⟨d, rfl⟩, -, -⟩ := nums
  exact ⟨zero, hp.relAlign, hp.oAlign, hp.lseAlign⟩

/-- **The state at the first softmax event**: a softmax state with an entry the window accepts. -/
theorem entry_state (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (hf : Follow Q L X) (base : Iface.BaseRead L X) {j : Nat} {e1 : Event}
    (he1 : X.get (g, j + 1) = some e1) (clean : ∀ f, e1.kind ≠ .ub f)
    (nu : Frame5.NoUbBefore X g (j + 1)) (h574 : e1.pc = 574) :
    ∃ w ent s n, V5.Frame.stateAt (lateThread Q L) X g (j + 1) = some (some (softSt w ent s n)) ∧
      EntOk ent := by
  have hg := V5.Frame.lt_of_get hX he1
  have hC : ∀ g < L.threads, (lateThread Q L g).Sound := fun g hg => lateThread_sound hp hg
  obtain ⟨dk, hdk, -⟩ := Frame5.good_stateU (C := lateThread Q L)
    (J := fun g σ => guardedTable Q L g (lateErase Q L g σ)) hC hX he1
    (fun pc f h => clean f (congrArg Event.kind h)) (lateFollowed hf hg (j + 1))
  have pos := Frame5.event_pcU hC hX he1 hdk clean
  obtain ⟨t, ins, o, -, hinv, -, -⟩ := Frame5.fired_siteU hC hX he1 hdk clean
  obtain ⟨w, ent, s, n, rfl⟩ := soft_574 hinv (pos.symm.trans h574)
  refine ⟨w, ent, s, n, hdk, ?_⟩
  have hk : j + 1 ≤ (X.tr g).length := (List.getElem?_eq_some_iff.mp he1).1.le
  have hs := Frame5.stateAt_map_some lateThread_stepMap hdk
  exact entOk_of hp (recorded_zero hp hX base hk nu hs) (reached_numbers hp hX hg hk hs)

end
end PTX.Kernels.InklingRelDecode.Proof.Softmax.Soft

end
end

/-! ## Softmax.Soft.CurStep -/

section

public section

namespace PTX.Kernels.InklingRelDecode.Proof.Softmax.Soft
open PTX PTX.Proof Control Data

variable {Q : Params} {L : Launch} {g : Nat} {ent : Control.Entry}

theorem rec_keep {d : Data.D} {e : Event} {s : Site} (h : Plain d.c.site = true) :
    (record L d e s).cur = d.v.cur ∧ (record L d e s).ld = d.v.ld := by
  obtain ⟨⟨s0, i, hh⟩, v⟩ := d
  cases s0 <;> try (simp [Plain] at h; done)
  all_goals (unfold record; dsimp only; repeat' split)
  all_goals first | exact ⟨rfl, rfl⟩ | contradiction

theorem next_plain {d dn : Control.D} {ev : Event} (h : Plain d.site = true)
    (step : Control.next ent L g d ev = some (some dn)) :
    dn.i = d.i ∧ postNxt dn.site = true := by
  obtain ⟨s, i, v⟩ := d
  cases s <;> try (simp [Plain] at h; done)
  all_goals simp only [Control.next] at step
  all_goals repeat' split at step
  all_goals cases step
  all_goals refine ⟨rfl, ?_⟩
  all_goals rfl


/-! ### The control step from the special sites -/

theorem loopSite_cases (e : Control.Entry) (t i : Nat) :
    (loopSite e t i = .epilogue ∧ i = e.limit) ∨ (loopSite e t i = .nxt 0 ∧ i ≠ e.limit) ∨
      (loopSite e t i = .waitS ∧ i ≠ e.limit ∧ nextEnabled e t i = false) := by
  unfold loopSite
  by_cases h1 : i = e.limit
  · simp [h1]
  · by_cases h2 : nextEnabled e t i = true <;> simp [h1, h2]

private theorem next_bar0 {d dn : Control.D} {ev : Event} (hs : d.site = .bar0)
    (step : Control.next ent L g d ev = some (some dn)) :
    (preEnabled ent (g % L.block) = true ∧ dn = {d with site := .pre 0}) ∨
      (preEnabled ent (g % L.block) = false ∧
        dn = {d with site := loopSite ent (g % L.block) d.i}) := by
  obtain ⟨s, i, v⟩ := d
  cases hs
  simp only [Control.next] at step
  split at step
  · cases step; exact .inl ⟨by assumption, rfl⟩
  · cases step; exact .inr ⟨by simp_all, rfl⟩

private theorem next_pre {d dn : Control.D} {ev : Event} {j : Fin 64} (hs : d.site = .pre j)
    (step : Control.next ent L g d ev = some (some dn)) :
    (∃ h : j.val + 1 < 64, dn = {d with site := .pre ⟨j.val + 1, h⟩}) ∨
      (j.val = 63 ∧ dn = {d with site := loopSite ent (g % L.block) d.i}) := by
  obtain ⟨s, i, v⟩ := d
  cases hs
  simp only [Control.next] at step
  split at step
  · cases step; exact .inl ⟨by assumption, rfl⟩
  · cases step; exact .inr ⟨by omega, rfl⟩

private theorem next_nxt {d dn : Control.D} {ev : Event} {j : Fin 64} (hs : d.site = .nxt j)
    (step : Control.next ent L g d ev = some (some dn)) :
    (∃ h : j.val + 1 < 64, dn = {d with site := .nxt ⟨j.val + 1, h⟩}) ∨
      (j.val = 63 ∧ dn = {d with site := .waitS}) := by
  obtain ⟨s, i, v⟩ := d
  cases hs
  simp only [Control.next] at step
  split at step
  · cases step; exact .inl ⟨by assumption, rfl⟩
  · cases step; exact .inr ⟨by omega, rfl⟩

private theorem next_bar21 {d dn : Control.D} {ev : Event} (hs : d.site = .bar21)
    (step : Control.next ent L g d ev = some (some dn)) :
    dn = {d with site := .arrive} ∨ dn = advance ent (g % L.block) d := by
  obtain ⟨s, i, v⟩ := d
  cases hs
  simp only [Control.next] at step
  split at step
  · cases step; exact .inl rfl
  · cases step; exact .inr rfl

private theorem next_arrive {d dn : Control.D} {ev : Event} (hs : d.site = .arrive)
    (step : Control.next ent L g d ev = some (some dn)) :
    dn = advance ent (g % L.block) d := by
  obtain ⟨s, i, v⟩ := d
  cases hs
  simp only [Control.next] at step
  cases step; rfl


/-! ### Transfer lemmas -/

theorem cur_vac {c : Control.D} {v : Vals} (h : c.site = .setMaxReg ∨ c.site = .bar0 ∨
    c.site = .epilogue) : CurOk Q L g ent ⟨c, v⟩ := by
  intro _
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rcases h with h | h | h <;> simp [h, loopLike, postNxt]

theorem cur_pre0 {c : Control.D} {v : Vals} (h : c.site = .pre 0) : CurOk Q L g ent ⟨c, v⟩ := by
  intro _
  refine ⟨fun j hj j' hj' => ?_, fun hl => ?_, fun j hj => ?_, fun hp => ?_⟩
  · rw [h] at hj
    cases hj
    exact absurd hj' (by simp)
  · simp [h, loopLike] at hl
  · simp [h] at hj
  · simp [h, postNxt] at hp

theorem cur_same {old : Data.D} {c' : Control.D} {v' : Vals} (hp : postNxt c'.site = true)
    (hi : c'.i = old.c.i) (hc : v'.cur = old.v.cur) (hl : v'.ld = old.v.ld)
    (ho : postNxt old.c.site = true) (h : CurOk Q L g ent old) : CurOk Q L g ent ⟨c', v'⟩ := by
  intro hv
  obtain ⟨-, h2, -, h4⟩ := h hv
  refine ⟨fun j hj => absurd hj (postNxt.not_pre hp j), fun _ j' hj' => ?_, fun j hj => absurd hj
    (postNxt.not_nxt hp j), fun _ hlt j' hj' => ?_⟩
  · simp only [hc, hi]
    exact h2 (postNxt.loop ho) j' hj'
  · simp only [hl, hi] at hlt ⊢
    exact h4 ho hlt j' hj'

/-- A state at the site the loop's control picks has the bias words its loads left. -/
theorem cur_loop {c : Control.D} {v : Vals} (hs : c.site = loopSite ent (g % L.block) c.i)
    (hcur : validRow ent (g % L.block) = true → c.site ≠ .epilogue →
      ∀ j' < 64, BW (v.cur j') (Lib.laneBias Q L g c.i j'))
    (hld : validRow ent (g % L.block) = true → c.site = .waitS → c.i + 1 < ent.limit →
      ∀ j' < 64, BW (v.ld j') (Lib.laneBias Q L g (c.i + 1) j')) : CurOk Q L g ent ⟨c, v⟩ := by
  rcases loopSite_cases ent (g % L.block) c.i with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -, -⟩ <;> rw [← hs] at h
  · exact cur_vac (Or.inr (Or.inr h))
  · intro hv
    refine ⟨fun j hj => by simp_all, fun _ => hcur hv (by simp [h]), fun j hj j' hj' => ?_,
      fun hp => by simp [h, postNxt] at hp⟩
    rw [h] at hj
    cases hj
    exact absurd hj' (by simp)
  · intro hv
    exact ⟨fun j hj => by simp_all, fun _ => hcur hv (by simp [h]), fun j hj => by simp_all,
      fun _ hlt => hld hv h hlt⟩

/-! ### The loads of the bias sites -/

theorem bias_kind {old : Data.D} {e : Event} (hf : Fired ent L g old e)
    (hu : ∀ f, e.kind ≠ .ub f) (hs : (∃ j, old.c.site = .pre j) ∨ ∃ j, old.c.site = .nxt j) :
    ∃ a bs, e.kind = .rd a bs := by
  obtain ⟨t, ins, o, -, hc, fire⟩ := hf
  rcases hs with ⟨j, hj⟩ | ⟨j, hj⟩
  · have pcs : old.c.site.pc = 680 + 2 * j.val := by rw [hj]; rfl
    rw [pcs] at hc fire
    rcases Lib.global_load_kind hc (bias_pre_load j) fire with h | ⟨f, hf⟩
    · exact h
    · exact absurd hf (hu f)
  · have pcs : old.c.site.pc = 1124 + 2 * j.val := by rw [hj]; rfl
    rw [pcs] at hc fire
    rcases Lib.global_load_kind hc (bias_nxt_load j) fire with h | ⟨f, hf⟩
    · exact h
    · exact absurd hf (hu f)

theorem load_word {X : Execution} {k : Nat} {old : Data.D} {e : Event} {a : Acc}
    {bs : List (Option Byte)} {j : Fin 64} (hB : Lib.BiasEv Q L g X)
    (he : X.get (g, k) = some e) (pc : e.pc = old.c.site.pc) (hk : e.kind = .rd a bs)
    (hl : Led X g k old) :
    (old.c.site = .pre j → old.c.i = 0 →
      Lib.loadWord bs = .float .bf16 (Lib.laneBias Q L g 0 j.val)) ∧
    (old.c.site = .nxt j →
      Lib.loadWord bs = .float .bf16 (Lib.laneBias Q L g (old.c.i + 1) j.val)) := by
  obtain ⟨p, kd⟩ := e
  change kd = _ at hk
  subst hk
  change p = _ at pc
  have h := hB k p a bs j.val j.isLt he
  unfold Led at hl
  constructor
  · intro hs hi
    have := h.1 (by rw [pc, hs]; rfl)
    rw [hl, hs, hi] at this
    simp only [Site.afterS, Bool.toNat_false, Nat.add_zero] at this
    rw [Lib.loadWord, this]; rfl
  · intro hs
    have := h.2 (by rw [pc, hs]; rfl)
    rw [hl, hs] at this
    simp only [Site.afterS, Bool.toNat_false, Nat.add_zero] at this
    rw [Lib.loadWord, this]; rfl

/-! ### The words the special sites record -/

private theorem rec_bar0 {d : Data.D} {e : Event} {s : Site} (hs : d.c.site = .bar0) :
    (loopB s → (record L d e s).cur = (fun _ => dflt) ∧ (record L d e s).ld = fun _ => dflt) ∧
    (¬ loopB s → (record L d e s).cur = d.v.cur ∧ (record L d e s).ld = fun _ => dflt) := by
  obtain ⟨⟨s0, i, hh⟩, v⟩ := d
  change s0 = _ at hs
  subst hs
  constructor <;> intro h <;> simp [record, h]

private theorem rec_pre {d : Data.D} {e : Event} {s : Site} {j : Fin 64} {a : Acc}
    {bs : List (Option Byte)} (hs : d.c.site = .pre j) (hk : e.kind = .rd a bs) :
    (loopB s → (record L d e s).cur = Function.update d.v.ld j.val (Lib.loadWord bs) ∧
      (record L d e s).ld = fun _ => dflt) ∧
    (¬ loopB s → (record L d e s).cur = d.v.cur ∧
      (record L d e s).ld = Function.update d.v.ld j.val (Lib.loadWord bs)) := by
  obtain ⟨⟨s0, i, hh⟩, v⟩ := d
  change s0 = _ at hs
  subst hs
  constructor <;> intro h <;> simp [record, h, hk]

private theorem rec_nxt {d : Data.D} {e : Event} {s : Site} {j : Fin 64} {a : Acc}
    {bs : List (Option Byte)} (hs : d.c.site = .nxt j) (hk : e.kind = .rd a bs) :
    (record L d e s).cur = d.v.cur ∧
      (record L d e s).ld = Function.update d.v.ld j.val (Lib.loadWord bs) := by
  obtain ⟨⟨s0, i, hh⟩, v⟩ := d
  change s0 = _ at hs
  subst hs
  simp [record, hk]

private theorem rec_bar21 {d : Data.D} {e : Event} {s : Site}
    (hs : d.c.site = .bar21 ∨ d.c.site = .arrive) :
    (s = .arrive → (record L d e s).cur = d.v.cur ∧ (record L d e s).ld = d.v.ld) ∧
    (s ≠ .arrive → (record L d e s).cur = d.v.ld ∧ (record L d e s).ld = fun _ => dflt) := by
  obtain ⟨⟨s0, i, hh⟩, v⟩ := d
  change s0 = _ ∨ s0 = _ at hs
  rcases hs with rfl | rfl <;> constructor <;> intro h <;> simp [record, h]

/-! ### One step -/

private theorem loopB_loopSite (e : Control.Entry) (t i : Nat) : loopB (loopSite e t i) := by
  rcases loopSite_cases e t i with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ <;> simp [loopB, h]

private theorem loopSite_ne_arrive (e : Control.Entry) (t i : Nat) :
    loopSite e t i ≠ .arrive := by
  rcases loopSite_cases e t i with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ <;> simp [h]

private theorem next_setMax {d dn : Control.D} {ev : Event} (hs : d.site = .setMaxReg)
    (step : Control.next ent L g d ev = some (some dn)) : dn.site = .bar0 := by
  obtain ⟨s, i, v⟩ := d
  cases hs
  simp only [Control.next] at step
  cases step
  rfl

/-- The step from the end of a round to the next one. -/
private theorem cur_adv {old : Data.D} {c' : Control.D} {e : Event}
    (E : EntSp Q L g ent) (ok : ent.Ok) (hs : old.c.site = .bar21 ∨ old.c.site = .arrive)
    (hc : c' = advance ent (g % L.block) old.c) (hi' : Control.Inv ent (g % L.block) c')
    (h : CurOk Q L g ent old) (hne : c'.site ≠ .arrive) :
    CurOk Q L g ent ⟨c', record L old e c'.site⟩ := by
  obtain ⟨hcr, hld⟩ := (rec_bar21 (L := L) (d := old) (e := e) (s := c'.site) hs).2 hne
  have hsite : c'.site = loopSite ent (g % L.block) c'.i := by rw [hc]; rfl
  have hold : postNxt old.c.site = true := by rcases hs with hs | hs <;> simp [hs, postNxt]
  have hi1 : c'.i = old.c.i + 1 := by rw [hc]; rfl
  refine cur_loop hsite (fun hv hn j' hj' => ?_) (fun hv hw hlt j' hj' => ?_)
  · rw [hcr, hi1]
    rcases loopSite_cases ent (g % L.block) c'.i with ⟨h1, -⟩ | ⟨-, h1⟩ | ⟨-, h1, -⟩
    · exact absurd (hsite.trans h1) hn
    all_goals
      have hb := hi'.bound
      exact (h hv).post hold (by omega) j' hj'
  · rw [hld]
    rcases loopSite_cases ent (g % L.block) c'.i with ⟨h1, -⟩ | ⟨h1, -⟩ | ⟨-, -, h1⟩
    · rw [hsite] at hw; rw [h1] at hw; cases hw
    · rw [hsite] at hw; rw [h1] at hw; cases hw
    · exact bw_zero (zero_next E ok hv hlt h1) j' hj'

private theorem classes (s : Site) (h : Plain s = false) :
    s = .setMaxReg ∨ s = .bar0 ∨ (∃ j, s = .pre j) ∨ (∃ j, s = .nxt j) ∨ s = .bar21 ∨
      s = .arrive ∨ s = .epilogue := by
  cases s <;> simp_all [Plain]

/-- **A step keeps the bias words.** -/
theorem cur_step {X : Execution} {k : Nat} {old y : Data.D} {e : Event}
    (hB : Lib.BiasEv Q L g X) (E : EntSp Q L g ent) (ok : ent.Ok)
    (he : X.get (g, k) = some e) (hu : ∀ f, e.kind ≠ .ub f) (hf : Fired ent L g old e)
    (pc : e.pc = old.c.site.pc) (hn : succ ent L g old e = some (some y)) (hl : Led X g k old)
    (hi : Control.Inv ent (g % L.block) old.c) (h : CurOk Q L g ent old) :
    CurOk Q L g ent y := by
  obtain ⟨c', hnc, rfl⟩ := succ_inv hn
  have hi' := inv_next hi hnc
  by_cases hp : Plain old.c.site = true
  · obtain ⟨hi1, hp1⟩ := next_plain hp hnc
    obtain ⟨hc, hl'⟩ := rec_keep (L := L) (e := e) (s := c'.site) hp
    exact cur_same hp1 hi1 hc hl' (Plain.post hp) h
  rw [Bool.not_eq_true] at hp
  rcases classes _ hp with hs | hs | ⟨j, hs⟩ | ⟨j, hs⟩ | hs | hs | hs
  · exact cur_vac (Or.inr (Or.inl (next_setMax hs hnc)))
  · -- the barrier before the preloads
    rcases next_bar0 hs hnc with ⟨-, h1⟩ | ⟨hpe, h1⟩
    · exact cur_pre0 (by rw [h1])
    · have hi0 : old.c.i = 0 := hi.init (Or.inr hs)
      have hsite : c'.site = loopSite ent (g % L.block) c'.i := by rw [h1]
      have hci : c'.i = 0 := by rw [h1]; exact hi0
      obtain ⟨hcur, hld⟩ := (rec_bar0 (L := L) (d := old) (e := e) (s := c'.site) hs).1
        (by rw [hsite]; exact loopB_loopSite _ _ _)
      refine cur_loop hsite (fun hv hn j' hj' => ?_) (fun hv hw hlt j' hj' => ?_)
      · rw [hcur, hci]
        rcases loopSite_cases ent (g % L.block) c'.i with ⟨h1, -⟩ | ⟨-, h1⟩ | ⟨-, h1, -⟩
        · exact absurd (hsite.trans h1) hn
        all_goals
          have := zero_first E ok hv (by omega) hpe
          exact bw_zero this j' hj'
      · rw [hld]
        rcases loopSite_cases ent (g % L.block) c'.i with ⟨h1, -⟩ | ⟨h1, -⟩ | ⟨-, -, h1⟩
        · rw [hsite, h1] at hw; cases hw
        · rw [hsite, h1] at hw; cases hw
        · exact bw_zero (zero_next E ok hv hlt h1) j' hj'
  · -- a preload
    obtain ⟨a, bs, hk⟩ := bias_kind hf hu (.inl ⟨j, hs⟩)
    have hi0 := (hi.pre j hs).1
    have word := (load_word hB he pc hk hl (j := j)).1 hs hi0
    have hi1 : c'.i = old.c.i := by
      rcases next_pre hs hnc with ⟨_, h1⟩ | ⟨_, h1⟩
      · rw [h1]
      · rw [h1]
    rcases next_pre hs hnc with ⟨hj, h1⟩ | ⟨hj, h1⟩
    · obtain ⟨-, hld⟩ := (rec_pre (L := L) (d := old) (e := e) (s := c'.site) hs hk).2
        (by rw [h1]; simp [loopB])
      intro hv
      refine ⟨fun j2 hj2 j' hj' => ?_, fun hl => by simp [h1, loopLike] at hl,
        fun j2 hj2 => by simp [h1] at hj2, fun hp => by simp [h1, postNxt] at hp⟩
      rw [h1] at hj2
      have e2 : j2 = ⟨j.val + 1, hj⟩ := by simpa using hj2.symm
      subst e2
      rw [hld]
      by_cases hjj : j' = j.val
      · rw [hjj, Function.update_self, word]
      · rw [Function.update_of_ne hjj]
        exact (h hv).pre j hs j' (by simp at hj'; omega)
    · obtain ⟨hcur, hld⟩ := (rec_pre (L := L) (d := old) (e := e) (s := c'.site) hs hk).1
        (by have := loopB_loopSite ent (g % L.block) old.c.i; rw [h1]; exact this)
      have hsite : c'.site = loopSite ent (g % L.block) c'.i := by rw [h1]
      refine cur_loop hsite (fun hv hn j' hj' => ?_) (fun hv hw hlt j' hj' => ?_)
      · rw [hcur, hi1, hi0]
        by_cases hjj : j' = j.val
        · exact .inl (by rw [hjj, Function.update_self, word])
        · exact .inl (by
            rw [Function.update_of_ne hjj]
            exact (h hv).pre j hs j' (by omega))
      · rw [hld]
        rcases loopSite_cases ent (g % L.block) c'.i with ⟨h1, -⟩ | ⟨h1, -⟩ | ⟨-, -, h1⟩
        · rw [hsite, h1] at hw; cases hw
        · rw [hsite, h1] at hw; cases hw
        · exact bw_zero (zero_next E ok hv hlt h1) j' hj'
  · -- a load of the loop
    obtain ⟨a, bs, hk⟩ := bias_kind hf hu (.inr ⟨j, hs⟩)
    have word := (load_word hB he pc hk hl (j := j)).2 hs
    obtain ⟨hcur, hld⟩ := rec_nxt (L := L) (d := old) (e := e) (s := c'.site) hs hk
    have hi1 : c'.i = old.c.i := by
      rcases next_nxt hs hnc with ⟨_, h1⟩ | ⟨_, h1⟩
      · rw [h1]
      · rw [h1]
    have hlp : loopLike old.c.site = true := by simp [hs, loopLike]
    intro hv
    rcases next_nxt hs hnc with ⟨hj, h1⟩ | ⟨hj, h1⟩
    · refine ⟨fun j2 hj2 => by simp [h1] at hj2, fun _ j' hj' => ?_, fun j2 hj2 j' hj' => ?_,
        fun hp => by simp [h1, postNxt] at hp⟩
      · rw [hcur, hi1]
        exact (h hv).cur hlp j' hj'
      · rw [h1] at hj2
        have e2 : j2 = ⟨j.val + 1, hj⟩ := by simpa using hj2.symm
        subst e2
        rw [hld, hi1]
        by_cases hjj : j' = j.val
        · rw [hjj, Function.update_self, word]
        · rw [Function.update_of_ne hjj]
          exact (h hv).nxt j hs j' (by simp at hj'; omega)
    · refine ⟨fun j2 hj2 => by simp [h1] at hj2, fun _ j' hj' => ?_,
        fun j2 hj2 => by simp [h1] at hj2, fun _ hlt j' hj' => ?_⟩
      · rw [hcur, hi1]
        exact (h hv).cur hlp j' hj'
      · rw [hld, hi1]
        by_cases hjj : j' = j.val
        · exact .inl (by rw [hjj, Function.update_self, word])
        · exact .inl (by
            rw [Function.update_of_ne hjj]
            exact (h hv).nxt j hs j' (by omega))
  · -- the end of the round
    rcases next_bar21 hs hnc with h1 | h1
    · obtain ⟨hc, hl'⟩ := (rec_bar21 (L := L) (d := old) (e := e) (s := c'.site)
        (Or.inl hs)).1 (by rw [h1])
      exact cur_same (by rw [h1]; rfl) (by rw [h1]) hc hl' (by simp [hs, postNxt]) h
    · exact cur_adv E ok (Or.inl hs) h1 hi' h (by rw [h1]; exact (loopSite_ne_arrive _ _ _))
  · exact cur_adv E ok (Or.inr hs) (next_arrive hs hnc) hi' h
      (by rw [next_arrive hs hnc]; exact (loopSite_ne_arrive _ _ _))
  · simp [Control.next, hs] at hnc

/-- **The bias words of the value state along the trace**, given the bias loads of the lane. -/
theorem soft_cur {m : Mem0} {X : Execution} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hB : Lib.BiasEv Q L g X) :
    ∀ k, k ≤ (X.tr g).length → ∀ s, V5.Frame.stateAt (lateThread Q L) X g k = some (some s) →
      Frame5.NoUbBefore X g k → ∀ w ent y n, s = softVState w ent y n → ent.Ok →
        EntSp Q L g ent → CurOk Q L g ent y := by
  intro k hk s hs nub w ent y n hsd ok E
  obtain ⟨-, -, key⟩ := (soft_ind hp hX (fun ent _ y => EntSp Q L g ent → CurOk Q L g ent y)
    (fun ent _ _ _ _ => cur_vac (Or.inl rfl))
    (fun k ent old y e ok he hu hf pc hn hl hi J E => cur_step hB E ok he hu hf pc hn hl hi (J E))
    k hk s hs nub).2 w ent y n hsd ok
  exact key E

end PTX.Kernels.InklingRelDecode.Proof.Softmax.Soft

end
end

/-! ## Softmax.Soft.WinState -/

section

public section

/-! # The words the first window reads, along the trace

The bias words and the score words of the value state together with the control invariant, at
every softmax state of a lane (one pass of `soft_ind`). -/

namespace PTX.Kernels.InklingRelDecode.Proof.Softmax.Soft
open PTX PTX.Proof Control Data

variable {Q : Params} {L : Launch} {g : Nat}

/-- **The control invariant, the bias words and the score words at every softmax state.** -/
theorem soft_win {m : Mem0} {X : Execution} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hB : Lib.BiasEv Q L g X) :
    ∀ k, k ≤ (X.tr g).length → ∀ s, V5.Frame.stateAt (lateThread Q L) X g k = some (some s) →
      Frame5.NoUbBefore X g k → ∀ w ent y n, s = softVState w ent y n → ent.Ok →
        EntSp Q L g ent →
        Led X g k y ∧ Inv ent (g % L.block) y.c ∧ CurOk Q L g ent y ∧ ScOk X g k y := by
  intro k hk s hs nub w ent y n hsd ok E
  obtain ⟨led, inv, key⟩ := (soft_ind hp hX
    (fun ent k y => EntSp Q L g ent → CurOk Q L g ent y ∧ ScOk X g k y)
    (fun ent _ _ _ _ => ⟨cur_vac (Or.inl rfl),
      ⟨fun h => by simp [scored] at h, fun h => by simp [scored] at h⟩⟩)
    (fun k ent old y e ok he hu fd pc hn led inv J E =>
      ⟨cur_step hB E ok he hu fd pc hn led inv (J E).1, sc_step he hu fd hn led (J E).2⟩)
    k hk s hs nub).2 w ent y n hsd ok
  exact ⟨led, inv, (key E).1, (key E).2⟩

end PTX.Kernels.InklingRelDecode.Proof.Softmax.Soft

end
end

/-! ## Softmax.Soft.Lane -/

section

public section

/-! # No undefined behaviour in the softmax of a data lane

The first undefined-behaviour event of a data lane at a pc from 574 to 2564, after the barrier at
573: the strict window starts at the first softmax state, whose invariant is the entry typing of
the prologue (`hE`), and runs to the event. The undefined behaviour at the first softmax event
itself is the one of the setmaxreg at 574, which has none. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Softmax.Soft
open PTX.V5.Core (fires_ub)
open PTX PTX.Proof

noncomputable section
set_option maxRecDepth 100000

variable {Q : Params} {L : Launch} {m : Mem0} {X : Execution} {g : Nat}

/-- The launch facts of the window. -/
theorem winLaunch (hp : Pre Q L m) : WinLaunch L :=
  ⟨by rw [hp.block], hp.sharedAlignment, by
    have := hp.sharedRange
    unfold sharedBytes at this
    omega, Q.scale, Data.scaleVal_float hp, hp.scalePos.ne'⟩

/-- **The run of a lane split at an event**: the state before it, after it, and the prefix runs. -/
theorem run_split {o : Option TState} (hr : Run kernel Assumptions.all L g {} (X.tr g) o) {j : Nat}
    {e : Event} (he : X.get (g, j) = some e) (hlen : j + 1 < (X.tr g).length) :
    ∃ t0 t1 u, Run kernel Assumptions.all L g {} ((X.tr g).take j) (some t0) ∧
      Relation.ReflTransGen (Tau kernel Assumptions.all L g) t0 t1 ∧
      EStep kernel Assumptions.all L g t1 e (some u) ∧
      Run kernel Assumptions.all L g {} ((X.tr g).take (j + 1)) (some u) := by
  have hsplit : (X.tr g).take (j + 1) ++ (X.tr g).drop (j + 1) = X.tr g := List.take_append_drop _ _
  rw [← hsplit] at hr
  obtain ⟨o1, h1⟩ := V5.Core.run_prefix hr
  have hj : (X.tr g)[j]? = some e := he
  have htk : (X.tr g).take (j + 1) = (X.tr g).take j ++ [e] := by
    rw [List.take_add_one, hj]; rfl
  rw [htk] at h1 hr
  obtain ⟨u0, s, hr0, hs, hes⟩ := Frame5.run_unsnoc _ e h1
  cases o1 with
  | none =>
    have := V5.Core.run_ended h1 hr
    have h2 : (X.tr g).drop (j + 1) ≠ [] := by
      intro h; have := List.length_drop (i := j + 1) (l := X.tr g); simp [h] at this; omega
    exact absurd this h2
  | some u => exact ⟨u0, s, u, hr0, hs, hes, by rw [htk]; exact h1⟩

theorem code_574 : ∃ ins, kernel.code[574]? = some ins ∧ ins.guard = none ∧
    ins.op.isLocal = false :=
  ⟨_, Cert.Shard1.code_setMaxReg_1, rfl, by decide +kernel⟩

private theorem stops_574 {u : TState} (hpc : u.pc = 574) :
    V5.Core.Stops kernel Assumptions.all L g u := by
  cases hf : u.fault with
  | some f => exact ⟨.ub f, by simp [out, hf]⟩
  | none =>
    obtain ⟨ins, hc, hguard, hlocal⟩ := code_574
    exact ⟨_, V5.Core.out_event hf (hpc.symm ▸ hc) (hguard.symm ▸ rfl) hlocal⟩

/-- The event after the barrier is fired at the state after it (no local step at 574). -/
theorem next_step {o : Option TState} (hr : Run kernel Assumptions.all L g {} (X.tr g) o) {j : Nat}
    {u : TState} (hru : Run kernel Assumptions.all L g {} ((X.tr g).take (j + 1)) (some u))
    {e1 : Event} (he1 : X.get (g, j + 1) = some e1) (h574 : u.pc = 574) :
    ∃ o1, EStep kernel Assumptions.all L g u e1 o1 := by
  have hsplit : (X.tr g).take (j + 2) ++ (X.tr g).drop (j + 2) = X.tr g := List.take_append_drop _ _
  rw [← hsplit] at hr
  obtain ⟨o2, h2⟩ := V5.Core.run_prefix hr
  have hj : (X.tr g)[j + 1]? = some e1 := he1
  have htk : (X.tr g).take (j + 2) = (X.tr g).take (j + 1) ++ [e1] := by
    rw [show j + 2 = j + 1 + 1 by rfl, List.take_add_one, hj]; rfl
  rw [htk] at h2
  obtain ⟨u1, s, hr1, hs, hes⟩ := Frame5.run_unsnoc _ e1 h2
  obtain rfl := Option.some.inj (V5.Core.run_det hr1 hru)
  rcases Relation.ReflTransGen.cases_head hs with h | ⟨v, hv, -⟩
  · subst h; exact ⟨o2, hes⟩
  · exact absurd hv (V5.Core.not_tau_of_stops (stops_574 h574))

/-- **No setmaxreg at 574 is undefined behaviour**: the event after the barrier at 573. -/
theorem no_ub_574 (hp : Pre Q L m) {u : TState} (hpc : u.pc = 574) (hfl : u.fault = none)
    {e1 : Event} {o1 : Option TState} (hes : EStep kernel Assumptions.all L g u e1 o1) (f : Fault)
    (hk : e1.kind = .ub f) : False := by
  obtain ⟨ins, hc574, hgd, hl⟩ := code_574
  have hc : kernel.code[u.pc]? = some ins := by rw [hpc]; exact hc574
  obtain ⟨m', ho, hf⟩ := hes
  rw [V5.Core.out_event hfl hc (by simp [guardHolds, hgd]; rfl) hl] at ho
  cases ho
  have := fires_ub hf hk
  exact Proof.Ref.SoftmaxStrict.plain_site (Proof.Ref.SoftmaxStrict.SoftLaunch.mk
    (winLaunch hp).1 (winLaunch hp).2.1 (winLaunch hp).2.2.1) hc574
    Proof.Ref.SoftmaxStrict.c574 (by decide) f this

/-- The bridge of the entry's tags: a register of the entry environment with a bit tag. -/
private theorem ty_bits {u : TState} (hty : V5.Cert.EnvTyped Iface.entryEnv u) {r w : Nat}
    (h : Iface.entryEnv.lookup r = some (.bits w)) : ∃ x, u.regs r = some (.bits w x) := by
  obtain ⟨v, hv, ⟨x, rfl⟩⟩ := hty r _ h
  exact ⟨x, hv⟩

private theorem ty_pred {u : TState} (hty : V5.Cert.EnvTyped Iface.entryEnv u) {r : Nat}
    (h : Iface.entryEnv.lookup r = some .pred) : ∃ b, u.regs r = some (.pred b) := by
  obtain ⟨v, hv, ⟨b, rfl⟩⟩ := hty r _ h
  exact ⟨b, hv⟩

/-- **The window's invariant at its entry**: the tags of the entry environment after the barrier
at 573, and the value facts of the first softmax state. -/
private theorem entry_q {w : Value} {ent : Control.Entry} {s : Data.D} {n : Cls → Nat}
    {u : TState} (hok : EntOk ent) (hpc : u.pc = 574)
    (hat : (lateThread Q L g).AtD (softSt w ent s n) u) (hty : V5.Cert.EnvTyped Iface.entryEnv u) :
    WinQ L g u := by
  have ha : (softValEx ent L g).AtD s u := hat
  obtain ⟨R0, hin, -, ⟨hA, hdata⟩, -, -, -, -, -, hadr⟩ := ha.1
  have hsite : s.c.site = .setMaxReg := by
    have h := hA.1
    rw [hpc] at h
    revert h
    cases s.c.site with
    | pre j => have := j.isLt; simp only [Proof.Ref.Softmax.Site.pc]; omega
    | nxt j => have := j.isLt; simp only [Proof.Ref.Softmax.Site.pc]; omega
    | _ => simp [Proof.Ref.Softmax.Site.pc]
  have hfr := hA.2.2.2.2.1
  have hadr' : ∀ a ∈ Proof.Ref.SoftmaxVals.adAt 574, a.holds ent L g u.regs := by
    rw [← hpc, hA.1]
    exact hadr
  obtain ⟨-, -, h666, h792⟩ := hadr' .base (by decide +kernel)
  obtain ⟨-, -, -, h2019, -⟩ := hadr' .inp (by decide +kernel)
  have h491 : u.regs 491 = some (V5.Core.b32 256) := by
    rw [hfr 491 (Proof.Ref.Softmax.input_fresh (by simp)), hin.1.tm256 hok.1]
  have h525 : u.regs 525 = some (Data.scaleVal L) :=
    hdata (Data.entryFact L)
      (by
        change _ ∈ Proof.Ref.SoftmaxVals.dFS L s.c.site s.v
        rw [hsite]; simp [Proof.Ref.SoftmaxVals.dFS])
  refine winQ_entry hpc hA.2.2.2.1 hA.2.1 hA.2.2.1 ?_ (ty_bits hty (by decide)) ?_ ?_
    ⟨_, h2019, ?_⟩ h525
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl <;> exact ty_pred hty (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first
      | exact ty_bits hty (by decide)
      | exact ⟨_, h491⟩
      | exact ⟨_, h666⟩
      | exact ⟨_, h792⟩
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl <;> exact ty_bits hty (by decide)
  · have := hok.2.1
    simp only [BitVec.toNat_ofNat]
    omega

/-- The events of the window are well formed. -/
private theorem wf_events (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (hf : Follow Q L X) (hv : Iface.LateValues L X) (lane : g % L.block < 128)
    (hnames : ∀ n P w, (P = 1261 ∨ P = 2603) → Lib.ShflAt X g P n w →
      w = V5.Core.b32 (g % L.block / 32))
    (hld : ∀ i a bs, X.get (g, i) = some ⟨2252, .rd a bs⟩ → ∃ v, rebuild 3 bs = .ok v)
    {j k : Nat}
    (hpcw : ∀ i ev, j < i → i < k → X.get (g, i) = some ev → ev.pc < 2565) :
    ∀ i ev, j < i → i < k → X.get (g, i) = some ev → WinWf L g ev := by
  intro i ev hji hik hev
  obtain ⟨pc', kd⟩ := ev
  refine winWf_of (hpcw i _ hji hik hev) ?_ ?_ ?_ ?_ ?_
  · intro a vals sh hmem hk w hw
    obtain rfl : kd = .tc (.ld a vals sh) := hk
    exact hv.tcLd hev lane hmem w hw
  · intro hpc2 mode a b c recv ok hk
    obtain rfl : kd = .shfl mode a b c recv ok := hk
    obtain ⟨rfl, rfl, rfl⟩ := bcast_idx hp hX hf hev hpc2
    exact hnames _ pc' _ hpc2 ⟨i, a, ok, hev, rfl⟩
  · intro hpc2 a bs hk
    obtain rfl : kd = .rd a bs := hk
    obtain rfl : pc' = 2252 := hpc2
    obtain ⟨v, hv'⟩ := hld i a bs hev
    refine ⟨v, hv', ?_⟩
    obtain ⟨w, hw, hd⟩ := hv.ld hev lane
    obtain rfl : v = w := Except.ok.inj (hv'.symm.trans hw)
    exact hd
  · intro hev2 hrng a bs hk
    obtain rfl : kd = .rd a bs := hk
    dsimp only at hev2 hrng
    have site : (∃ j : Fin 64, pc' = 680 + 2 * j.val) ∨ ∃ j : Fin 64, pc' = 1124 + 2 * j.val := by
      rcases hrng with h | h
      · exact .inl ⟨⟨(pc' - 680) / 2, by omega⟩, by simp only; omega⟩
      · exact .inr ⟨⟨(pc' - 1124) / 2, by omega⟩, by simp only; omega⟩
    obtain ⟨x, hx⟩ := Export.bias_half hp hX hf hev site
    exact ⟨_, hx⟩
  · intro hmem mode a b c recv ok hk
    obtain rfl : kd = .shfl mode a b c recv ok := hk
    exact hv.bfly hev lane hmem

/-- **The window of the softmax ends in a state and a stop state with the invariant**: the events
after the barrier at 573 and before `i` are those of the window (below the epilogue), and the
event `i` is any event of the lane. -/
theorem soft_window (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (hf : Follow Q L X) (base : Iface.BaseRead L X) (hv : Iface.LateValues L X)
    (lane : g % L.block < 128)
    (hnames : ∀ n P w, (P = 1261 ∨ P = 2603) → Lib.ShflAt X g P n w →
      w = V5.Core.b32 (g % L.block / 32))
    (hld : ∀ i a bs, X.get (g, i) = some ⟨2252, .rd a bs⟩ → ∃ v, rebuild 3 bs = .ok v)
    {j i : Nat} {e5 ei : Event} (hji : j + 1 < i) (he5 : X.get (g, j) = some e5)
    (hei : X.get (g, i) = some ei)
    (hpcw : ∀ i' ev, j < i' → i' < i → X.get (g, i') = some ev → ev.pc < 2565)
    (hE : ∀ t0 t1 u, Run kernel Assumptions.all L g {} ((X.tr g).take j) (some t0) →
      Relation.ReflTransGen (Tau kernel Assumptions.all L g) t0 t1 →
      EStep kernel Assumptions.all L g t1 e5 (some u) →
      u.pc = 574 ∧ u.fault = none ∧ V5.Cert.EnvTyped Iface.entryEnv u) :
    ∃ σ, V5.Frame.stateAt (lateThread Q L) X g i = some (some σ) ∧ OkS σ ∧
      ∃ t0 t1 o', Run kernel Assumptions.all L g {} ((X.tr g).take i) (some t0) ∧
        Relation.ReflTransGen (Tau kernel Assumptions.all L g) t0 t1 ∧
        (lateThread Q L g).AtD σ t1 ∧ (lateThread Q L g).inv σ ∧ WinQ L g t1 ∧
        EStep kernel Assumptions.all L g t1 ei o' := by
  have hg := V5.Frame.lt_of_get hX hei
  have nu := Frame5.noUbBefore_of_get hX hei
  have hlenk : i < (X.tr g).length := (List.getElem?_eq_some_iff.mp hei).1
  obtain ⟨o, hr⟩ := hX.thr g hg
  obtain ⟨t0, t1, u, hrun, htau, hes, hru⟩ := run_split hr he5 (by omega)
  obtain ⟨hu574, -, hty⟩ := hE t0 t1 u hrun htau hes
  obtain ⟨e1, he1⟩ : ∃ e1, X.get (g, j + 1) = some e1 :=
    ⟨_, List.getElem?_eq_getElem (l := X.tr g) (i := j + 1) (by omega)⟩
  obtain ⟨o1, hes1⟩ := next_step hr hru he1 hu574
  have hnu1 : Frame5.NoUbBefore X g (j + 1) := fun i hi => nu i (by omega)
  have clean1 : ∀ f, e1.kind ≠ .ub f := fun f => nu (j + 1) (by omega) e1 he1 f
  have h574 : e1.pc = 574 := by rw [EventFrame.estep_source_pc hes1]; exact hu574
  obtain ⟨w, ent, s, n, h0, hok⟩ := entry_state hp hX hf base he1 clean1 hnu1 h574
  have hC : ∀ g < L.threads, ∀ d, (lateThread Q L g).StepAt d :=
    fun g hg => (lateThread_sound hp hg).steps
  have hW := wf_events hp hX hf hv lane hnames hld hpcw
  have hQ0 : ∀ t0', Run kernel Assumptions.all L g {} ((X.tr g).take (j + 1)) (some t0') →
      ∃ t1', Relation.ReflTransGen (Tau kernel Assumptions.all L g) t0' t1' ∧
        (lateThread Q L g).AtD (softSt w ent s n) t1' ∧
        (lateThread Q L g).inv (softSt w ent s n) ∧ WinQ L g t1' := by
    intro t0' hr'
    obtain rfl : u = t0' := (Option.some.inj (V5.Core.run_det hr' hru)).symm
    obtain ⟨t', ht', hgd⟩ := V5.SiteMachine.end_good (lateThread_sound hp hg) hru h0
    obtain rfl : u = t' := by
      rcases Relation.ReflTransGen.cases_head ht' with h | ⟨v, hv', -⟩
      · exact h
      · exact absurd hv' (V5.Core.not_tau_of_stops (V5.Core.stops_of_estep hes1))
    rcases hgd with ⟨ha, hi⟩ | ⟨f, hub⟩
    · exact ⟨u, .refl, ha, hi, entry_q hok hu574 ha hty⟩
    · exfalso
      obtain ⟨ins, hc574, hgd, hl⟩ := code_574
      have hc : kernel.code[u.pc]? = some ins := by rw [hu574]; exact hc574
      have hfl : u.fault = none := (hE t0 t1 u hrun htau hes).2.1
      rw [V5.Core.out_event hfl hc (by simp [guardHolds, hgd]; rfl) hl] at hub
      exact Proof.Ref.SoftmaxStrict.plain_site (Proof.Ref.SoftmaxStrict.SoftLaunch.mk
        (winLaunch hp).1 (winLaunch hp).2.1 (winLaunch hp).2.2.1) hc574
        Proof.Ref.SoftmaxStrict.c574 (by decide) f (Out.ev.inj hub)
  have hmk : i = j + 1 + (i - (j + 1)) := by omega
  have key := Strict5.window_end (C := lateThread Q L) hC hX (winP_of hv lane)
    (fun d e hd => winS_step (winLaunch hp) lane d e hd)
    (fun d e d' hd _ hn => winS_next hd hn) (k0 := j + 1) (n := i - (j + 1)) h0
    ⟨w, ent, n, hok, Or.inl ⟨s, rfl⟩⟩ hQ0 (e := ei) (by rw [← hmk]; exact hei)
    (fun i' hi1 hi2 ej hej => hW i' ej (by omega) (by omega) hej)
  rw [← hmk] at key
  exact key

/-- **A data lane has no undefined behaviour at a softmax pc after the barrier at 573.** -/
theorem noUb_soft_core (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (hf : Follow Q L X) (base : Iface.BaseRead L X) (hv : Iface.LateValues L X)
    (lane : g % L.block < 128)
    (hnames : ∀ n P w, (P = 1261 ∨ P = 2603) → Lib.ShflAt X g P n w →
      w = V5.Core.b32 (g % L.block / 32))
    (hld : ∀ i a bs, X.get (g, i) = some ⟨2252, .rd a bs⟩ → ∃ v, rebuild 3 bs = .ok v)
    {j k pc : Nat} {e5 : Event} {f : Fault} (hjk : j < k) (he5 : X.get (g, j) = some e5)
    (he : X.get (g, k) = some ⟨pc, .ub f⟩) (hpc : pc < 2565)
    (hE : ∀ t0 t1 u, Run kernel Assumptions.all L g {} ((X.tr g).take j) (some t0) →
      Relation.ReflTransGen (Tau kernel Assumptions.all L g) t0 t1 →
      EStep kernel Assumptions.all L g t1 e5 (some u) →
      u.pc = 574 ∧ u.fault = none ∧ V5.Cert.EnvTyped Iface.entryEnv u) : False := by
  have hg := V5.Frame.lt_of_get hX he
  have hlenk : k < (X.tr g).length := (List.getElem?_eq_some_iff.mp he).1
  obtain ⟨o, hr⟩ := hX.thr g hg
  by_cases hk1 : k = j + 1
  · subst hk1
    obtain ⟨t0, t1, u, hrun, htau, hes, hru⟩ := run_split hr he5 (by omega)
    obtain ⟨hu574, hufl, -⟩ := hE t0 t1 u hrun htau hes
    obtain ⟨o1, hes1⟩ := next_step hr hru he hu574
    exact no_ub_574 hp hu574 hufl hes1 f rfl
  have hpcw : ∀ i' ev, j < i' → i' < k → X.get (g, i') = some ev → ev.pc < 2565 := by
    intro i' ev hi1 hi2 hev
    by_contra hge
    have := Lib.region_pc_ge_later (Lib.loClosed_epi (L := L)) hr (j := i') (i := k) hi2
      (e := ev) (e' := ⟨pc, .ub f⟩) hev (by omega) he
    change 2565 ≤ pc at this
    omega
  obtain ⟨σ, -, hok', t0, t1, o', -, -, hat, hi, hq, hes⟩ :=
    soft_window hp hX hf base hv lane hnames hld (by omega) he5 he hpcw hE
  have hC : ∀ g < L.threads, ∀ d, (lateThread Q L g).StepAt d :=
    fun g hg => (lateThread_sound hp hg).steps
  obtain ⟨ins, hc, hfire⟩ := V5.SiteMachine.fired_of_atD (hC g hg) hat hi hes
  have hu := V5.Core.fires_ub hfire (rfl : (⟨pc, .ub f⟩ : Event).kind = .ub f)
  have hpcσ := EventFrame.fires_source_pc hfire
  have hpc1 : t1.pc = (lateThread Q L g).pc σ := (lateThread Q L g).atD_pc hat
  obtain ⟨w', ent', n', hentok, ⟨s', rfl⟩ | ⟨z, rfl⟩⟩ := hok'
  · have hsite : s'.c.site ≠ .epilogue := by
      intro h
      have hx : epiExit5 s'.c = none := hi.2
      simp [epiExit5, h] at hx
    exact winQ_safe (winLaunch hp) hentok hat hq hsite ins (by rw [hpc1]; exact hc) f hu
  · exfalso
    have h1 : (lateThread Q L g).pc (epiSt w' ent' z n') = Epilogue.Site.pc z.site := rfl
    have := epi_pc_ge z.site
    change pc = _ at hpcσ
    omega

end
end PTX.Kernels.InklingRelDecode.Proof.Softmax.Soft

end
end

/-! ## Softmax.Soft.Exit -/

section

public section

/-! # The lane enters the epilogue typed

At the first event of a data lane from 2565 on, the value thread machine is at the first state of
the epilogue (`epi_first_state`), and the strict window of the softmax ends in the stop state at
which the event fires: the epilogue's state predicate holds there, and the window's typed
invariant makes the row sum and the LSE word `.f32` data (`EpiAt`). -/

namespace PTX.Kernels.InklingRelDecode.Proof.Softmax.Soft
open PTX PTX.Proof

noncomputable section
set_option maxRecDepth 100000

variable {Q : Params} {L : Launch} {m : Mem0} {X : Execution} {g : Nat}

/-- **The entry of the epilogue**: the first event of a data lane from 2565 on, after the barrier
at 573 and the events of the softmax's window. -/
theorem epi_at (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (hf : Follow Q L X) (base : Iface.BaseRead L X) (hv : Iface.LateValues L X)
    (lane : g % L.block < 128)
    (hnames : ∀ n P w, (P = 1261 ∨ P = 2603) → Lib.ShflAt X g P n w →
      w = V5.Core.b32 (g % L.block / 32))
    (hld : ∀ i a bs, X.get (g, i) = some ⟨2252, .rd a bs⟩ → ∃ v, rebuild 3 bs = .ok v)
    {j i : Nat} {e5 ei : Event} (hji : j < i) (he5 : X.get (g, j) = some e5)
    (hei : X.get (g, i) = some ei) (hge : 2565 ≤ ei.pc)
    (hpcw : ∀ i' ev, j < i' → i' < i → X.get (g, i') = some ev → ev.pc < 2565)
    (hE : ∀ t0 t1 u, Run kernel Assumptions.all L g {} ((X.tr g).take j) (some t0) →
      Relation.ReflTransGen (Tau kernel Assumptions.all L g) t0 t1 →
      EStep kernel Assumptions.all L g t1 e5 (some u) →
      u.pc = 574 ∧ u.fault = none ∧ V5.Cert.EnvTyped Iface.entryEnv u) :
    EpiAt Q L X g i := by
  have hg := V5.Frame.lt_of_get hX hei
  have hji : j + 1 < i := by
    by_contra hc
    obtain rfl : i = j + 1 := by omega
    obtain ⟨o, hr⟩ := hX.thr g hg
    obtain ⟨t0, t1, u, hrun, htau, hes, hru⟩ :=
      run_split hr he5 (List.getElem?_eq_some_iff.mp hei).1
    obtain ⟨hu574, -, -⟩ := hE t0 t1 u hrun htau hes
    obtain ⟨o1, hes1⟩ := next_step hr hru hei hu574
    have := EventFrame.estep_source_pc hes1
    omega
  have hC : ∀ g < L.threads, ∀ d, (lateThread Q L g).StepAt d :=
    fun g hg => (lateThread_sound hp hg).steps
  obtain ⟨σ, hs, hok', t0, t1, o', hrun, htau, hat, hi, hq, hes⟩ :=
    soft_window hp hX hf base hv lane hnames hld hji he5 hei hpcw hE
  obtain ⟨ins, hc, hfire⟩ := V5.SiteMachine.fired_of_atD (hC g hg) hat hi hes
  have hpcσ := EventFrame.fires_source_pc hfire
  obtain ⟨w, ent, n, hentok, ⟨s, rfl⟩ | ⟨z, rfl⟩⟩ := hok'
  · exfalso
    have hsite : s.c.site ≠ .epilogue := by
      intro h
      have hx : epiExit5 s.c = none := hi.2
      simp [epiExit5, h] at hx
    have h1 : (lateThread Q L g).pc (softSt w ent s n) = Proof.Ref.Softmax.Site.pc s.c.site := rfl
    have : Proof.Ref.Softmax.Site.pc s.c.site < 2565 := by
      cases h : s.c.site with
      | pre j => have := j.isLt; simp only [Proof.Ref.Softmax.Site.pc]; omega
      | nxt j => have := j.isLt; simp only [Proof.Ref.Softmax.Site.pc]; omega
      | epilogue => exact absurd h hsite
      | _ => simp [Proof.Ref.Softmax.Site.pc]
    omega
  · obtain ⟨hb0, -, hob, hlb⟩ := hentok
    have nu := Frame5.noUbBefore_of_get hX hei
    have hlen : i - 1 < (X.tr g).length := by
      have : i < (X.tr g).length := (List.getElem?_eq_some_iff.mp hei).1
      omega
    obtain ⟨e', he'⟩ : ∃ e', X.get (g, i - 1) = some e' :=
      ⟨_, List.getElem?_eq_getElem hlen⟩
    have hs' := hs
    obtain rfl : z = {} := epi_first_state hp hX (i := i - 1)
      (by rw [show i - 1 + 1 = i by omega]; exact hs') he'
      (hpcw _ _ (by omega) (by omega) he') (nu _ (by omega) _ he')
    refine ⟨⟨w, ent, n, hs', hb0, hob, hlb⟩, ?_⟩
    intro d t0' hd hrun'
    rw [hs'] at hd
    obtain rfl := Option.some.inj (Option.some.inj hd)
    obtain rfl := Option.some.inj (V5.Core.run_det hrun' hrun)
    have hpc : t1.pc = 2565 := (lateThread Q L g).atD_pc hat
    exact ⟨t1, htau, hat, hi, winQ_d32 hq hpc⟩

end
end PTX.Kernels.InklingRelDecode.Proof.Softmax.Soft

end
end
