-- SPDX-License-Identifier: Apache-2.0
-- domain: consistent
module

public import Lemmas.V5.Core.Exec
import Lemmas.Exec.Assumption.Facts
import Lemmas.V5.Cert.ShardLookup
import Lemmas.V5.Step.OutRun
public import Kernels.InklingRelDecode.Assumptions
public import Kernels.InklingRelDecode.Proof.Common.Export.EpiEntry
public import Kernels.InklingRelDecode.Proof.Common.Staged.BcastIdx
public import Kernels.InklingRelDecode.Proof.Iface.Objects
public import Kernels.InklingRelDecode.Proof.Lib.RescaleSkip
public import Kernels.InklingRelDecode.Proof.Lib.Strict5
import Kernels.InklingRelDecode.Proof.Ref.EpiFloatExecV5
import Kernels.InklingRelDecode.Proof.Ref.EpiSafeV5
import Kernels.InklingRelDecode.Proof.Ref.EpiStrictV5
import Kernels.InklingRelDecode.Proof.Ref.EpilogueV5
public import Kernels.InklingRelDecode.Proof.Ref.SoftmaxVals
public import Kernels.InklingRelDecode.Spec
import Kernels.InklingRelDecode.Proof.Cert.Shard5

/-! ## Epilogue.Strict.Lane -/

section

public section

/-! # No undefined behaviour in the epilogue of a data lane

The strict window of the epilogue on the native value thread machine `lateThread`: from the
epilogue's first state (`EpiAt`: the native state predicate and the row sum and LSE word as
`.f32` data), each state of the epilogue steps strictly (`Ref.Epilogue.sstep`, lifted through the
glue of `lateThread`) under the data facts of its site; the event of the window's last state is
not undefined behaviour (`Ref.Epilogue.safe_epi`). The floating rules are `EpiFloat` of a fact
`R` of the lane's states. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Epilogue.Strict
open PTX.V5.Core (b32)
open PTX PTX.Proof

noncomputable section

variable {Q : Params} {L : Launch} {m : Mem0} {X : Execution} {g : Nat}

/-- The thread state of the value machine at an epilogue state. -/
private abbrev eSt (w : Value) (ent : Softmax.Control.Entry) (z : Epilogue.Control.D)
    (n : Cls → Nat) : (lateThread Q L g).D :=
  (.inr ⟨.inl (.prologue w), .inr ⟨ent, .inr ⟨(), z⟩⟩⟩, n)

/-- What the window needs of the softmax's entry. -/
private def EntOkE (ent : Softmax.Control.Entry) : Prop :=
  ent.base = b32 0 ∧ ent.outBase % 4 = 0 ∧ ent.lseBase % 4 = 0

/-- The states of the window. -/
private def OkE (d : (lateThread Q L g).D) : Prop :=
  ∃ w ent z n, EntOkE ent ∧ d = eSt w ent z n

private theorem epiEntry5_bases {ent : Softmax.Control.Entry} (ho : ent.outBase % 4 = 0)
    (hl : ent.lseBase % 4 = 0) (t : Nat) :
    (epiEntry5 ent t).outBase % 4 = 0 ∧ (epiEntry5 ent t).lseBase % 4 = 0 := by
  unfold epiEntry5 epiAddr5
  split_ifs <;> simp [Epilogue.Control.Entry.outBase, Epilogue.Control.Entry.lseBase, ho, hl]

/-- **The window's states step strictly.** -/
private theorem winE_step {R : TState → Prop} (hF : Ref.Epilogue.EpiFloat L g R)
    (hblk : L.block % 32 = 0) (hlane : g % L.block < 128) (d : (lateThread Q L g).D)
    (e : Event) (hd : OkE d) :
    Strict5.StepForQP (lateThread Q L g) (Ref.Epilogue.TQ L g) (Ref.Epilogue.LaneR L g R)
      (Ref.Epilogue.EWf L g) d e := by
  obtain ⟨w, ent, z, n, hok, rfl⟩ := hd
  have E : Ref.Epilogue.StrictEnv (epiEntry5 ent (g % L.block)) L g R :=
    ⟨hF, hok.1, hlane, hblk⟩
  have h3 : Strict5.StepForQP (softValCode5 ent L g) (Ref.Epilogue.TQ L g)
      (Ref.Epilogue.LaneR L g R) (Ref.Epilogue.EWf L g) (.inr ⟨(), z⟩) e :=
    Strict5.branch_inr (P0 := softValEx ent L g)
      (R := fun _ : Unit => Ref.Epilogue.machine (epiEntry5 ent (g % L.block)) L g)
      (exit := fun d => epiExit5 d.c) (i := ()) (Ref.Epilogue.sstep E z e)
  have h5 : Strict5.StepForQP (dataValCode5 Q L g w) (Ref.Epilogue.TQ L g)
      (Ref.Epilogue.LaneR L g R) (Ref.Epilogue.EWf L g) (.inr ⟨ent, .inr ⟨(), z⟩⟩) e :=
    Strict5.branch_inr (P0 := Ref.PrologueVals.machine Q L g w)
      (R := fun e => softValCode5 e L g) (exit := fun d => dataExit5 Q L g w d.c) (i := ent) h3
  have h6 : Strict5.StepForQP (lateFragV Q L g (.inl (.prologue w))) (Ref.Epilogue.TQ L g)
      (Ref.Epilogue.LaneR L g R) (Ref.Epilogue.EWf L g) (.inr ⟨ent, .inr ⟨(), z⟩⟩) e := h5
  have h7 : Strict5.StepForQP (V5.SiteMachine.branch (Ref.Startup.machine Q L g).toDeferred
      (lateFragV Q L g) (T5.gatedExit Startup.enterOf (sel L g))) (Ref.Epilogue.TQ L g)
      (Ref.Epilogue.LaneR L g R) (Ref.Epilogue.EWf L g)
      (.inr ⟨.inl (.prologue w), .inr ⟨ent, .inr ⟨(), z⟩⟩⟩) e :=
    Strict5.branch_inr (i := Sum.inl (Role.prologue w)) h6
  intro t u ins
  exact Strict5.counted (cls := cls) h7 n ins

/-- **The window's states are closed under the machine's steps.** -/
private theorem winE_next {d d' : (lateThread Q L g).D} {e : Event} (hd : OkE d)
    (hn : (lateThread Q L g).next d e = some (some d')) : OkE d' := by
  obtain ⟨w, ent, z, n, hok, rfl⟩ := hd
  change (((Epilogue.Control.next (epiEntry5 ent (g % L.block)) L g z e).map _).map _
    |>.map _ |>.map _) = some (some d') at hn
  rcases h : Epilogue.Control.next (epiEntry5 ent (g % L.block)) L g z e with _ | _ | z' <;>
    rw [h] at hn
  · cases hn
  · cases hn
  · obtain rfl := Option.some.inj (Option.some.inj hn)
    exact ⟨w, ent, z', V5.SiteMachine.bump cls n e, hok, rfl⟩

private theorem epi_launch (hp : Pre Q L m) : Ref.Epilogue.EpiLaunch L :=
  ⟨by rw [hp.block], hp.sharedAlignment, by
    have := hp.sharedRange
    unfold sharedBytes at this
    omega⟩

/-- **A data lane has no undefined behaviour at a pc of the epilogue.** -/
theorem noUb_epi_core (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (lane : g % L.block < 128) {R : TState → Prop}
    (hRP : ∀ t, Strict5.LaneAt kernel Assumptions.all L X g t → R t)
    (hF : Ref.Epilogue.EpiFloat L g R)
    (htc : ∀ {k a vals sh}, X.get (g, k) = some ⟨2607, .tc (.ld a vals sh)⟩ →
      ∀ x ∈ vals, Ref.Epilogue.D32 x)
    (hrecv : ∀ {k mode a b c recv ok}, X.get (g, k) = some ⟨2603, .shfl mode a b c recv ok⟩ →
      recv = b32 (g % L.block / 32))
    {i k pc : Nat} {f : Fault} (hik : i ≤ k) (hat : EpiAt Q L X g i)
    (he : X.get (g, k) = some ⟨pc, .ub f⟩) : False := by
  obtain ⟨⟨w, ent, n, hs0, hb0, hob, hlb⟩, hstart⟩ := hat
  have hg := V5.Frame.lt_of_get hX he
  have hC : ∀ g < L.threads, ∀ d, (lateThread Q L g).StepAt d :=
    fun g hg => (lateThread_sound hp hg).steps
  have hblk : L.block % 32 = 0 := by rw [hp.block]
  have hP : ∀ t, Strict5.LaneAt kernel Assumptions.all L X g t → Ref.Epilogue.LaneR L g R t :=
    fun t ⟨k, t0, hr, ht⟩ t' ht' => hRP t' ⟨k, t0, hr, ht.trans ht'⟩
  have hW : ∀ j, i ≤ j → j < i + (k - i) → ∀ ej, X.get (g, j) = some ej →
      Ref.Epilogue.EWf L g ej := by
    intro j _ _ ej hev
    obtain ⟨pc', kd⟩ := ej
    refine ⟨?_, ?_⟩
    · intro hpc2 mode a b c recv ok hk
      change pc' = 2603 at hpc2
      obtain rfl : kd = .shfl mode a b c recv ok := hk
      subst hpc2
      exact hrecv hev
    · intro hpc2 a vals sh hk
      change pc' = 2607 at hpc2
      obtain rfl : kd = .tc (.ld a vals sh) := hk
      subst hpc2
      exact htc hev
  have hQ0 : ∀ t0, Run kernel Assumptions.all L g {} ((X.tr g).take i) (some t0) →
      ∃ t1, Relation.ReflTransGen (Tau kernel Assumptions.all L g) t0 t1 ∧
        (lateThread Q L g).AtD (eSt w ent {} n) t1 ∧ (lateThread Q L g).inv (eSt w ent {} n) ∧
        Ref.Epilogue.TQ L g t1 := by
    intro t0 hr
    obtain ⟨t1, ht, ha, hi, h1915, h524⟩ := hstart _ t0 hs0 hr
    exact ⟨t1, ht, ha, hi, Ref.Epilogue.TQ.wait ha.1 ⟨h1915, h524⟩⟩
  have hkk : i + (k - i) = k := by omega
  obtain ⟨σ, -, ⟨w', ent', z', n', ⟨hb', ho', hl'⟩, rfl⟩, t0, t1, o', -, -, ha, hi, hq, hes⟩ :=
    Strict5.window_end (C := lateThread Q L) hC hX hP
      (fun d e hd => winE_step hF hblk lane d e hd) (fun d e d' hd _ hn => winE_next hd hn)
      hs0 ⟨w, ent, {}, n, ⟨hb0, hob, hlb⟩, rfl⟩ hQ0 (by rw [hkk]; exact he) hW
  obtain ⟨ins, hc, hfire⟩ := V5.SiteMachine.fired_of_atD (hC g hg) ha hi hes
  have hu := V5.Core.fires_ub hfire (rfl : (⟨pc, .ub f⟩ : Event).kind = .ub f)
  change kernel.code[Site.pc z'.site]? = some ins at hc
  by_cases hz : z'.site = .exit
  · rw [hz, (show kernel.code[Site.pc .exit]? = _ from Ref.Epilogue.c_exit)] at hc
    obtain rfl := Option.some.inj hc
    simp [eventTmpl] at hu
  obtain ⟨ho, hl⟩ := epiEntry5_bases ho' hl' (g % L.block)
  exact Ref.Epilogue.safe_epi (epi_launch hp) hb' ho hl lane ha hq hz hc f hu

end
end PTX.Kernels.InklingRelDecode.Proof.Epilogue.Strict

end
end

/-! ## Epilogue.Export.NoUbLane -/

section

public section

/-! # No undefined behaviour in the epilogue of a data lane

A data lane's undefined-behaviour event at a pc from 2565 on (`Epilogue.Strict.noUb_epi_core`),
given the entry of the epilogue (`EpiAt`: the lane's first epilogue state with the row sum and
the LSE word as data), the words the broadcast delivers (`hnames`), the value facts
(`Iface.LateValues`: the words of the TMEM load) and the floating steps `EpiFloat` of a fact `R`
of the lane's states. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Epilogue.Export
open PTX PTX.Proof

/-- The packed products at 2642 to 2673 are `declinePc`s. -/
private theorem decline_mul : ∀ i < 32, Iface.declinePc (2642 + i) = true := by decide +kernel

/-- **The floating steps of the epilogue** (`Ref.Epilogue.EpiFloat`) for the lane's states, by the
value facts: the operand of `rcp.approx` is not a zero (`LateValues.rcp`) and the ideal rule does
not decline the packed products (`LateValues.noDecline`). -/
theorem epiFloat_of {L : Launch} {X : Execution} {g : Nat} (hv : Iface.LateValues L X)
    (lane : g % L.block < 128) : Ref.Epilogue.EpiFloat L g (Iface.LaneState L X g) :=
  Ref.Epilogue.epiFloat_v5 (fun t h hpc => hv.rcp g t lane h hpc)
    (fun t h h1 h2 => hv.noDecline g t lane h (by
      have hd := decline_mul (t.pc - 2642) (by omega)
      rwa [show 2642 + (t.pc - 2642) = t.pc by omega] at hd))

/-- **No data lane has undefined behaviour at a pc of the epilogue.** -/
public theorem noUb_epi {Q : Params} {L : Launch} {m : Mem0} {X : Execution} {g : Nat}
    (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X)
    (hv : Iface.LateValues L X) (lane : g % L.block < 128)
    {R : TState → Prop} (hRP : ∀ t, Iface.LaneState L X g t → R t)
    (hF : Ref.Epilogue.EpiFloat L g R)
    (hnames : ∀ n P w, (P = 1261 ∨ P = 2603) → Lib.ShflAt X g P n w →
      w = V5.Core.b32 (g % L.block / 32))
    {i k pc : Nat} {f : Fault} (hik : i ≤ k) (hat : EpiEntry Q L X g i)
    (he : X.get (g, k) = some ⟨pc, .ub f⟩) : False :=
  Strict.noUb_epi_core hp hX lane hRP hF
    (fun hev x hx => hv.tcLd hev lane (by decide) x hx)
    (fun {k mode a b c recv ok} hev => by
      obtain ⟨rfl, rfl, rfl⟩ := bcast_idx hp hX hf hev (Or.inr rfl)
      exact hnames _ 2603 _ (Or.inr rfl) ⟨k, a, ok, hev, rfl⟩)
    hik hat he

/-- The instruction at pc 2602 is `rcp.approx.ftz.f32`. -/
public theorem rcp_op_2602 {op : Op} (hop : kernel.code[2602]? = some ⟨none, op⟩) :
    op = PTX.Op.float
      { op := PTX.FOp.rcp, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
        cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
        relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
        dsts := [some 1761], srcs := [PTX.Opnd.reg 1762] } :=
  congrArg Instr.op (Option.some.inj (hop.symm.trans (code_at% 2602)))

end PTX.Kernels.InklingRelDecode.Proof.Epilogue.Export

end
end
