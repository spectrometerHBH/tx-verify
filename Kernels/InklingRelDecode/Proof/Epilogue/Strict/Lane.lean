-- SPDX-License-Identifier: Apache-2.0
-- domain: consistent
module

public import Kernels.InklingRelDecode.Proof.Epilogue.Sites
public import Kernels.InklingRelDecode.Proof.Lib.TcOperands
public import Lemmas.V5.Core.Exec
public import Kernels.InklingRelDecode.Spec
public import Kernels.InklingRelDecode.Assumptions
public import Kernels.InklingRelDecode.Proof.Lib.Word32
import Kernels.InklingRelDecode.Proof.Ref.Softmax
import Kernels.InklingRelDecode.Proof.Cert.Shard5
import Lemmas.Assumption.Facts
import Lemmas.V5.Cert.ShardLookup
import Lemmas.V5.Step.OutRun
public import Kernels.InklingRelDecode.Proof.Common.Staged.Early
public import Kernels.InklingRelDecode.Proof.Lib.RescaleSkip
public import Kernels.InklingRelDecode.Proof.Lib.Strict5
import Kernels.InklingRelDecode.Proof.Ref.EpiStrictV5
import Kernels.InklingRelDecode.Proof.Ref.EpiSafeV5
import Kernels.InklingRelDecode.Proof.Ref.EpilogueV5
public import Kernels.InklingRelDecode.Proof.Common.Export.EpiEntry
public import Kernels.InklingRelDecode.Proof.Iface.Objects
import Kernels.InklingRelDecode.Proof.Ref.EpiFloatExecV5
import Kernels.InklingRelDecode.Proof.Lib.WarpVisits
public import Kernels.InklingRelDecode.Proof.Ref.SoftmaxVals
import Kernels.InklingRelDecode.Proof.Lib.FloatKinds
import Kernels.InklingRelDecode.Proof.Softmax.PollStep
import Kernels.InklingRelDecode.Proof.Softmax.Sites
import Kernels.InklingRelDecode.Proof.Lib.Frame5
import Kernels.InklingRelDecode.Proof.Ref.Epilogue
import Kernels.InklingRelDecode.Proof.Common.Export.V5Ops

/-! ## Epilogue.Export.TcNext -/

section

public section
namespace PTX.Kernels.InklingRelDecode.Proof.Epilogue.Export
open PTX Control

/-- **A step of the epilogue control never lowers the clock, and raises it at the load, its wait
and the deallocation.** -/
public theorem time_next {e L g d dn ev} (h : Control.next e L g d ev = some (some dn)) :
    time d ≤ time dn ∧ (d.site.pc = 2607 ∨ d.site.pc = 2608 ∨ d.site.pc = 2851 ∨
      d.site.pc = 2846 ∨ d.site.pc = 2849 ∨ d.site.pc = 2850 → time d < time dn) := by
  have m := measure_next h
  have b1 := position_bound dn.site
  have b2 := position_bound d.site
  refine ⟨?_, fun hm => ?_⟩
  · unfold time measure at *; omega
  · obtain ⟨s, v⟩ := d
    cases s <;> simp only [Site.pc, storePc] at hm <;> try omega
    all_goals simp only [Control.next] at h
    all_goals cases h
    · simp only [time, Site.position]; omega
    · have gate : ∀ a b, 3 < (firstStore a b).position := by
        intro a b; cases a <;> cases b <;> decide
      have := gate e.valid (lead (g % L.block))
      simp only [time, Site.position] at *; omega
    all_goals first | (simp only [time, Site.position]; omega) |
      (split <;> simp only [time, Site.position] <;> omega)

/-- An epilogue clock is at least the epilogue's start, above every loop clock before it. -/
public theorem time_fin (d : D) : 1266 ≤ Lib.Slots.finish ∧ Lib.Slots.finish ≤ time d :=
  ⟨by simp [Lib.Slots.finish, Lib.Slots.frame, Lib.Slots.stride], Nat.le_add_right ..⟩

/-- **A lane of a CTA with the same earlier collective events as a lane at an epilogue collective
is no later**, unless it has passed the deallocation. -/
public theorem epi_lag {dh dE : D} {sk : Bool}
    (hE : dE.site = .load ∨ dE.site = .waitLd ∨ dE.site = .dealloc)
    (v1 : epiCount sk dh.site 2607 = epiCount sk dE.site 2607)
    (v2 : epiCount sk dh.site 2608 = epiCount sk dE.site 2608)
    (live : (dh.site = .shfl ∨ dh.site = .load ∨ dh.site = .waitLd) → sk = false)
    (liveE : (dE.site = .shfl ∨ dE.site = .load ∨ dE.site = .waitLd) → sk = false)
    (nex : dh.site = .exit → dE.site ≠ .dealloc) :
    time dh ≤ time dE ∧ (¬ (dh.site.pc = 2607 ∨ dh.site.pc = 2608 ∨ dh.site.pc = 2851) →
      time dh < time dE) := by
  obtain ⟨s, v⟩ := dh
  obtain ⟨sE, vE⟩ := dE
  simp only at hE v1 v2 live liveE nex ⊢
  rcases hE with rfl | rfl | rfl <;> cases sk <;> cases s <;>
    simp (config := {decide := true}) [epiCount, afterLoad, afterWaitLd, time, startTime,
      Site.position, Site.pc, storePc] at * <;> omega

end PTX.Kernels.InklingRelDecode.Proof.Epilogue.Export

end
end

/-! ## Epilogue.Export.EpiProd -/

section

public section

/-! # The epilogue's packed products

The 33 packs produce pairs of the returned output words and the repeated reciprocal.
The 32 products read those pairs in reverse register order. Their instruction families
are checked against shard 5. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Protocol.Values
open PTX.V5.Core (tau_det)
open PTX PTX.V5.Cert PTX.Kernels.InklingRelDecode.Proof.Lib
open PTX.V5.Core (out_tau tau_det)
open Ref.Epilogue (PackInput packBefore packSources packValue afterLoad_noSegment)

noncomputable section

private def mulInstr (j : Nat) : FloatInstr :=
  { op := .mul, ty := ⟨.f32, 2⟩, dsts := [some (2510 - j)],
    srcs := [.reg 2378, .reg (2377 - j)] }

private def mulOp (j : Nat) : Op := .float (mulInstr j)

private theorem mulCode (j : Fin 32) :
    kernel.code[2642 + j.val]? = some ⟨none, mulOp j.val⟩ :=
  shard_code_fin Cert.Shard5.shardCode_ok
    (pc := fun i : Fin 32 => 2642 + i.val) (ins := fun i => ⟨none, mulOp i.val⟩)
    (by kernel_rfl) j

private theorem fwd_ep : fwdAll 2567 = true := by decide +kernel

private def pairFloat (a b : ℝ) : Value := .pair (.float .f32 a) (.float .f32 b)

private def product (s : ℝ) (o : Nat → ℝ) (m : Nat) : Value :=
  pairFloat (s * o (2 * m)) (s * o (2 * m + 1))

private theorem mulStep {L : Launch} {g : Nat} {u : TState} {j : Nat} (hj : j < 32)
    (hpc : u.pc = 2642 + j) (hf : u.fault = none) {s : ℝ} {o : Nat → ℝ}
    (hs : u.regs 2378 = some (pairFloat s s))
    (ho : u.regs (2377 - j) = some (pairFloat (o (2 * (31 - j))) (o (2 * (31 - j) + 1)))) :
    Tau kernel Assumptions.all L g u (next (setReg u (2510 - j) (product s o (31 - j)))) := by
  refine out_tau hf (hpc ▸ mulCode ⟨j, hj⟩) rfl rfl ?_
  have hi : Assumption.IdealAt Assumptions.all .mulF32x2 L g u := by
    show Assumption.IdealAt (Assumption.idealReal _ _ _ :: _) .mulF32x2 L g u
    refine Assumption.idealAt_head (by decide) ?_
    intro a ha L' g' t hp
    exact Ref.Softmax.segFree_all
      (afterLoad_noSegment (pc := t.pc) (by omega)) a (List.mem_cons_of_mem _ ha)
  apply hi (mulOp j) rfl
  have h := V5.Step.execIdeal_mul2 (L := L) (g := g) (f := mulInstr j) rfl rfl rfl rfl hs ho
  have hmul := V5.Step.idealPair_mul_float s s (o (2 * (31 - j))) (o (2 * (31 - j) + 1))
  change V5.Step.idealPair Assumption.mulEReal (pairFloat s s)
      (pairFloat (o (2 * (31 - j))) (o (2 * (31 - j) + 1))) = some (.ok (product s o (31 - j)))
    at hmul
  rw [hmul] at h
  exact h

private theorem productsBefore {L : Launch} {g : Nat} {t c : TState}
    {s : ℝ} {o : Nat → ℝ} (hpc : t.pc = 2642) (hf : t.fault = none)
    (hs : t.regs 2378 = some (pairFloat s s))
    (hp : ∀ j < 32, t.regs (2346 + j) = some (pairFloat (o (2 * j)) (o (2 * j + 1))))
    (path : Relation.ReflTransGen (Tau kernel Assumptions.all L g) t c) :
    ∀ n ≤ 32, 2642 + n ≤ c.pc →
      ∃ u, u.pc = 2642 + n ∧ u.fault = none ∧ u.regs 2378 = some (pairFloat s s) ∧
        (∀ j < 32, u.regs (2346 + j) = some (pairFloat (o (2 * j)) (o (2 * j + 1)))) ∧
        (∀ j < n, u.regs (2510 - j) = some (product s o (31 - j))) ∧
        Relation.ReflTransGen (Tau kernel Assumptions.all L g) u c := by
  intro n
  induction n with
  | zero =>
    intro _ _
    exact ⟨t, hpc, hf, hs, hp, fun j hj => (Nat.not_lt_zero j hj).elim, path⟩
  | succ n ih =>
    intro hn hpc'
    obtain ⟨u, hpU, hfU, hsU, hpairs, hout, htail⟩ := ih (by omega) (by omega)
    have hm := hpairs (31 - n) (by omega)
    rw [show 2346 + (31 - n) = 2377 - n by omega] at hm
    have hstep := mulStep (L := L) (g := g) (by omega : n < 32) hpU hfU hsU hm
    rcases Relation.ReflTransGen.cases_head htail with rfl | ⟨v, huv, hvc⟩
    · omega
    · obtain rfl := tau_det huv hstep
      refine ⟨next (setReg u (2510 - n) (product s o (31 - n))),
        by simp [next, setReg, hpU, Nat.add_assoc], hfU, ?_, ?_, ?_, hvc⟩
      · have hne : 2378 ≠ 2510 - n := by omega
        simpa [next, setReg, Function.update_of_ne hne] using hsU
      · intro j hj
        have hne : 2346 + j ≠ 2510 - n := by omega
        simpa [next, setReg, Function.update_of_ne hne] using hpairs j hj
      · intro j hj
        by_cases h : j = n
        · subst j
          simp [next, setReg]
        · have hne : 2510 - j ≠ 2510 - n := by omega
          simpa [next, setReg, Function.update_of_ne hne] using hout j (by omega)

/-- At pc 2674 each pair is the product of two accumulator words with the reciprocal. -/
theorem prod_run {L : Launch} {g : Nat} {w c : TState} {s : ℝ} {o : Nat → ℝ}
    (hpc : w.pc = 2609) (hf : w.fault = none) (h61 : w.regs 1761 = some (.float .f32 s))
    (hw : ∀ j < 64, w.regs (1763 + j) = some (.float .f32 (o j)))
    (path : Relation.ReflTransGen (Tau kernel Assumptions.all L g) w c) (hc : c.pc = 2674) :
    ∀ m < 32, c.regs (2479 + m) =
      some (.pair (.float .f32 (s * o (2 * m))) (.float .f32 (s * o (2 * m + 1)))) := by
  let V : Nat → Value := fun r => (w.regs r).getD (.bits 32 0)
  have input : ∀ r, PackInput r → w.regs r = some (V r) ∧ (V r).bytes = 4 := by
    intro r h
    rcases h with rfl | ⟨hr, hlt⟩
    · simp [V, h61, Value.bytes, FloatFmt.bytes]
    · rw [show r = 1763 + (r - 1763) by omega]
      have hr' := hw (r - 1763) (by omega)
      simp [V, hr', Value.bytes, FloatFmt.bytes]
  obtain ⟨t, ht, hft, pairs, htail⟩ := packBefore hpc hf
    (fun r hr => (input r hr).1) (fun r hr => (input r hr).2) path (by omega)
  have hs : t.regs 2378 = some (pairFloat s s) := by
    rw [show (2378 : Nat) = 2346 + 32 by decide, pairs 32 (by decide)]
    simp [packValue, packSources, V, h61, pairFloat, joinValue]
  have hp : ∀ j < 32, t.regs (2346 + j) =
      some (pairFloat (o (2 * j)) (o (2 * j + 1))) := by
    intro j hj
    rw [pairs j (by omega)]
    have a1 := hw (2 * j) (by omega)
    have a2 := hw (2 * j + 1) (by omega)
    rw [show 1763 + (2 * j + 1) = 1764 + 2 * j by omega] at a2
    simp [packValue, packSources, hj, V, a1, a2, pairFloat, joinValue]
  obtain ⟨u, hu, _, _, _, outputs, hc'⟩ :=
    productsBefore ht hft hs hp htail 32 le_rfl (by omega)
  obtain rfl : u = c := tau_same fwd_ep (by omega) hc' (by omega)
  intro m hm
  have h := outputs (31 - m) (by omega)
  rwa [show 2510 - (31 - m) = 2479 + m by omega, show 31 - (31 - m) = m by omega] at h

end
end PTX.Kernels.InklingRelDecode.Proof.Protocol.Values

end
end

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

/-! ## Epilogue.Export.EpiRcp -/

section

public section

/-! # The epilogue's reciprocal chain

From the row sum `l` in register 1915 (the epilogue's entry, pc 2562) the epilogue sets the
predicate 178 (`l = 0`), fills the registers 2479 to 2510 with the zero pair and, unless the launch
has no block (the predicate 173), selects `l` or `1.0` and takes its reciprocal into
register 1761. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Protocol.Values
open PhaseFacts (evAtB no_tau_evAt)
open PTX.V5.Core (b32)
open PTX PTX.Proof PTX.Kernels.InklingRelDecode.Proof.Lib

noncomputable section
variable {L : Launch} {g : Nat} {X : Execution}

private def sKeep : List (Nat × Nat) := [(2562, 2846)]

private theorem keep_fwd : fwdOk sKeep [1915] = true := by decide +kernel
private theorem keep_ev : evKeep sKeep [1915] = true := by decide +kernel
private theorem keep_enter : enterOk sKeep 2562 = true := by decide +kernel
private theorem keep_pred : predOk 2562 [2561] = true := by decide +kernel
private theorem keep_zero : inS sKeep 0 = false := by decide +kernel
private theorem keep_out : evOut sKeep = true := by decide +kernel

/-- **The row sum stays in register 1915** from the epilogue's entry to its end. -/
theorem sum_kept {v : Value}
    (entry : ∀ t, Iface.LaneState L X g t → t.pc = 2562 → t.regs 1915 = some v) :
    ∀ t, Iface.LaneState L X g t → 2562 ≤ t.pc → t.pc ≤ 2846 → t.regs 1915 = some v := by
  intro t ht h1 h2
  refine win_ind (S := sKeep) (R := [1915]) (lo := 2562) (preds := [2561])
    (P := fun t => t.regs 1915 = some v) keep_fwd keep_ev keep_enter keep_pred
    keep_zero keep_out (fun t t' h hp => by rw [h 1915 (by simp)]; exact hp)
    (fun c w hc ht' _ hw => entry w (lane_tail hc ht') hw) t ht (by simp [inS, sKeep]; omega)

/-- **The state after the epilogue's wait** (pc 2566) carries the predicate 173 (`b`: the launch
has no block) and the zero register 1760. -/
@[expose] def EpiWait (L : Launch) (X : Execution) (g : Nat) (b : Bool) : Prop :=
  ∀ c, Iface.LaneState L X g c → c.pc = 2566 →
    c.regs 173 = some (.pred b) ∧ c.regs 1760 = some (b32 0)

private def sZ : List (Nat × Nat) := [(2566, 2600)]

private theorem z_noev : noEv sZ = true := by decide +kernel
private theorem z_enter : enterOk sZ 2566 = true := by decide +kernel
private theorem z_eventer : evEnterOk sZ 2566 = true := by decide +kernel
private theorem z_zero : inS sZ 0 = false := by decide +kernel
private theorem z_fwd : fwdAll 2567 = true := by decide +kernel
private theorem z_ev : evAtB kernel 2565 = true := by decide +kernel

private def zeroPair : Value := joinValue (b32 0) (b32 0)

private def zeroMove (j : Nat) : Op :=
  .move ⟨.scalar, .int .b 64, [some (2480 + j)], [.reg 2479]⟩

private theorem zeroMove_code (j : Fin 31) :
    kernel.code[2569 + j.val]? = some ⟨none, zeroMove j.val⟩ :=
  V5.Cert.shard_code_fin Cert.Shard5.shardCode_ok
    (pc := fun j : Fin 31 => 2569 + j.val) (ins := fun j => ⟨none, zeroMove j.val⟩)
    (by kernel_rfl) j

private theorem zeroCopies {w c : TState} {q b : Bool}
    (hw : w.pc = 2569) (hf : w.fault = none) (h173 : w.regs 173 = some (.pred b))
    (h178 : w.regs 178 = some (.pred q)) (hPair : w.regs 2479 = some zeroPair)
    (path : Relation.ReflTransGen (Tau kernel Assumptions.all L g) w c) :
    ∀ n ≤ 31, 2569 + n ≤ c.pc → ∃ u, u.pc = 2569 + n ∧ u.fault = none ∧
      u.regs 173 = some (.pred b) ∧ u.regs 178 = some (.pred q) ∧
      (∀ m ≤ n, u.regs (2479 + m) = some zeroPair) ∧
      Relation.ReflTransGen (Tau kernel Assumptions.all L g) u c := by
  intro n
  induction n with
  | zero =>
    intro _ _
    refine ⟨w, hw, hf, h173, h178, fun m hm => ?_, path⟩
    obtain rfl := Nat.eq_zero_of_le_zero hm
    exact hPair
  | succ n ih =>
    intro hn hc
    obtain ⟨u, hp, hfu, h173u, h178u, pairs, tail⟩ := ih (by omega) (by omega)
    have hmove : Tau kernel Assumptions.all L g u (next (setReg u (2480 + n) zeroPair)) := by
      refine V5.Core.out_tau hfu (hp ▸ zeroMove_code ⟨n, by omega⟩) rfl rfl ?_
      rw [Ref.Softmax.execLocalA_plain (Ref.Epilogue.emu_ge (by omega)) rfl]
      have hz : zeroPair.bytes = 8 := rfl
      simp [zeroMove, execLocal, Op.rule, MoveInstr.rule, execMove, readValue, readReg,
        pairs 0 (by omega), hz, DType.width, bind, Except.bind, pure, Except.pure]
    rcases Relation.ReflTransGen.cases_head tail with rfl | ⟨v, huv, hvc⟩
    · omega
    · obtain rfl := V5.Core.tau_det huv hmove
      refine ⟨next (setReg u (2480 + n) zeroPair),
        by simp [next, setReg, hp, Nat.add_assoc], hfu, ?_, ?_, ?_, hvc⟩
      · have hne : 173 ≠ 2480 + n := by omega
        simpa [next, setReg, Function.update_of_ne hne] using h173u
      · have hne : 178 ≠ 2480 + n := by omega
        simpa [next, setReg, Function.update_of_ne hne] using h178u
      · intro m hm
        by_cases he : m = n + 1
        · have hd : 2479 + m = 2480 + n := by omega
          simp [next, setReg, hd]
        · have hne : 2479 + m ≠ 2480 + n := by omega
          simpa [next, setReg, Function.update_of_ne hne] using pairs m (by omega)

private theorem initialZeroPack {w : TState}
    (hw : w.pc = 2567) (hf : w.fault = none) (hr : w.regs 1760 = some (b32 0)) :
    Tau kernel Assumptions.all L g w (next (setReg w 2479 zeroPair)) := by
  have hc : kernel.code[2567]? = some
      ⟨none, .move ⟨.pack, .int .b 64, [some 2479], [.reg 1760, .reg 1760]⟩⟩ :=
    code_at% 2567
  refine V5.Core.out_tau hf (hw ▸ hc) rfl rfl ?_
  rw [Ref.Softmax.execLocalA_plain (Ref.Epilogue.emu_ge (by omega)) rfl]
  have hz : (b32 0).bytes = 4 := rfl
  simp [zeroPair, execLocal, Op.rule, MoveInstr.rule, execMove, readValue, readReg, hr,
    hz, DType.width, bind, Except.bind, pure, Except.pure]

private theorem floatWordZero :
    valFloat .f32 (.bits 32 (BitVec.ofNat 64 0)) = .ok 0 :=
  V5.Core.valFloat_z0

private theorem sum_zero {l : ℝ} :
    Ref.Vals.okPred (Ref.Vals.setpE (.unord .eq) false (.float .f32 l)
      (.bits 32 (BitVec.ofNat 64 0))) = decide (l = 0) := by
  rw [Lib.setpE_fin (cmp := .eq) (Or.inr rfl) valFloat_float floatWordZero]
  simp [Ref.Vals.okPred, Assumption.erealCompare]

/-- The zero bits compare equal to zero. -/
theorem setp_zero_bits :
    Ref.Vals.okPred (Ref.Vals.setpE (.unord .eq) false
      (.bits 32 (BitVec.ofNat 64 0)) (.bits 32 (BitVec.ofNat 64 0))) = true := by
  rw [Lib.setpE_fin (cmp := .eq) (Or.inr rfl) floatWordZero floatWordZero]
  simp [Ref.Vals.okPred, Assumption.erealCompare]

/-- **The zero pairs and the comparison**: at pc 2600 the registers 2479 to 2510 hold the zero pair
and the predicate 178 says whether the sum is zero. -/
theorem zero_pairs_any {v : Value} {b : Bool}
    (entry : ∀ t, Iface.LaneState L X g t → t.pc = 2562 → t.regs 1915 = some v)
    (wait : EpiWait L X g b) :
    ∀ c, Iface.LaneState L X g c → c.pc = 2600 → c.regs 173 = some (.pred b) ∧
      c.regs 178 = some (.pred (Ref.Vals.okPred (Ref.Vals.setpE (.unord .eq) false v
        (.bits 32 (BitVec.ofNat 64 0))))) ∧
      ∀ m < 32, c.regs (2479 + m) = some (joinValue (b32 0) (b32 0)) := by
  intro c hc hpc
  obtain ⟨w, hwl, hwpc, hp⟩ := back_entry (S := sZ) z_noev z_enter z_eventer z_zero hc
    (by simp [inS, sZ, hpc])
  obtain ⟨hw173, hw1760⟩ := wait w hwl hwpc
  rcases Relation.ReflTransGen.cases_head hp with h | ⟨w2, ht, hp2⟩
  · subst h
    omega
  obtain ⟨ins, hci, -, hk⟩ := win_cases ht
  rw [hwpc, (show kernel.code[2566]? = _ from (code_at% 2566))] at hci
  obtain rfl := (Option.some.inj hci).symm
  rcases hk with ⟨-, hpc2, hreg⟩ | ⟨-, hpc2, -⟩
  swap
  · exfalso
    have em : 2566 ∉ Assumptions.emuSites := by decide +kernel
    have h65 : w2.pc = 2565 := by simpa [succs, hwpc, em] using hpc2
    rcases Relation.ReflTransGen.cases_head hp2 with h | ⟨x, hx, -⟩
    · subst h
      omega
    · exact no_tau_evAt (by rw [h65]; exact z_ev) hx
  have hw2 : w2.pc = 2567 := by omega
  have hl2 : Iface.LaneState L X g w2 := lane_tail hwl ht
  obtain ⟨x, hx, -⟩ : ∃ x, Tau kernel Assumptions.all L g w2 x ∧ True := by
    rcases Relation.ReflTransGen.cases_head hp2 with h | ⟨x, hx, -⟩
    · subst h
      omega
    · exact ⟨x, hx, trivial⟩
  obtain ⟨-, -, hf2, -⟩ := win_cases hx
  have hsum := sum_kept entry w2 hl2 (by omega) (by omega)
  have zr : w2.regs 1760 = some (b32 0) := (hreg 1760).trans hw1760
  have hp0 := initialZeroPack (L := L) (g := g) hw2 hf2 zr
  rcases Relation.ReflTransGen.cases_head hp2 with rfl | ⟨a, hwa, hpath⟩
  · omega
  obtain rfl := V5.Core.tau_det hwa hp0
  have hpc' : (next (setReg w2 2479 zeroPair)).pc = 2568 := by simp [next, setReg, hw2]
  have hr : (next (setReg w2 2479 zeroPair)).regs 1915 = some v := hsum
  have cmp := Softmax.Export.sumCompare (L := L) (g := g) hpc' hr
  rcases Relation.ReflTransGen.cases_head hpath with rfl | ⟨z, hz, htail⟩
  · omega
  have hf' : (next (setReg w2 2479 zeroPair)).fault = none := hf2
  cases hn : Ref.Vals.setpE (.unord .eq) false v (.bits 32 (BitVec.ofNat 64 0)) with
  | error f =>
    have hbad := V5.Core.out_ub hf' (hpc' ▸ Ref.Epilogue.code_2568) rfl rfl
      (by simpa [hn, Except.map] using cmp)
    rw [show out kernel Assumptions.all L g _ = .tau z from hz] at hbad
    cases hbad
  | ok q =>
    have ht := V5.Core.out_tau hf' (hpc' ▸ Ref.Epilogue.code_2568) rfl rfl
      (by simpa [hn, Except.map] using cmp)
    obtain rfl := V5.Core.tau_det hz ht
    obtain ⟨u, hpU, _, h173, h178, pairs, tail⟩ := zeroCopies (L := L) (g := g) (q := q)
      (w := next (setReg (next (setReg w2 2479 zeroPair)) 178 (.pred q))) (c := c)
      (by simp [next, setReg, hw2]) hf2 ((hreg 173).trans hw173)
      (by simp [next, setReg]) (by simp [next, setReg]) htail 31 le_rfl (by omega)
    obtain rfl : u = c := tau_same z_fwd (by omega) tail (by omega)
    refine ⟨h173, ?_, fun m hm => pairs m (by omega)⟩
    exact h178

/-- **The zero pairs and the comparison** for a row sum that reads as a number. -/
theorem zero_pairs {l : ℝ} {b : Bool}
    (entry : ∀ t, Iface.LaneState L X g t → t.pc = 2562 → t.regs 1915 = some (.float .f32 l))
    (wait : EpiWait L X g b) :
    ∀ c, Iface.LaneState L X g c → c.pc = 2600 → c.regs 173 = some (.pred b) ∧
      c.regs 178 = some (.pred (decide (l = 0))) ∧
      ∀ m < 32, c.regs (2479 + m) = some (joinValue (b32 0) (b32 0)) := by
  intro c hc hpc
  obtain ⟨h1, h2, h3⟩ := zero_pairs_any entry wait c hc hpc
  exact ⟨h1, by rw [h2, sum_zero], h3⟩

private def sR : List (Nat × Nat) := [(2601, 2602)]

private theorem r_noev : noEv sR = true := by decide +kernel
private theorem r_enter : enterOk sR 2601 = true := by decide +kernel
private theorem r_eventer : evEnterOk sR 2601 = true := by decide +kernel
private theorem r_zero : inS sR 0 = false := by decide +kernel
private theorem r_pred : predOk 2601 [2600] = true := by decide +kernel
private theorem r_land : evLand 2601 = true := by decide +kernel

/-- **A state at pc 2603 has a block**: the launch is not the empty one (any row sum value). -/
theorem rcp_block {v : Value} {b : Bool}
    (entry : ∀ t, Iface.LaneState L X g t → t.pc = 2562 → t.regs 1915 = some v)
    (wait : EpiWait L X g b) :
    ∀ t, Iface.LaneState L X g t → t.pc = 2603 → b = false := by
  intro t ht hpc
  obtain ⟨c, hc, hcpc, -⟩ := Softmax.Export.rcp_pred ht hpc
  obtain ⟨w1, hw1l, hw1pc, -⟩ := back_entry (S := sR) r_noev r_enter r_eventer r_zero hc
    (by simp [inS, sR, hcpc])
  obtain ⟨c0, hc0, hc0pc, hT0⟩ := tau_before r_pred r_land (by omega) hw1l hw1pc
  have hc0pc' : c0.pc = 2600 := by simpa using hc0pc
  obtain ⟨h173, -, -⟩ := zero_pairs_any entry wait c0 hc0 hc0pc'
  have hcode := (code_at% 2600)
  rw [← hc0pc'] at hcode
  rcases tau_guard hT0 hcode h173 with ⟨hg, -, -⟩ | ⟨-, -, hex⟩
  · simpa using hg
  · exfalso
    rcases localA_pc_emu hex with (h | h) | ⟨h, -⟩
    · simp [nextPc] at h
      omega
    · simp [BrxTarget] at h
    · omega

/-- **The reciprocal of the sum**: at pc 2603 the launch has a block and register 1761 holds the
reciprocal of the sum, or of `1.0` when the sum is zero. -/
theorem rcp_chain {l : ℝ} {b : Bool}
    (entry : ∀ t, Iface.LaneState L X g t → t.pc = 2562 → t.regs 1915 = some (.float .f32 l))
    (wait : EpiWait L X g b) :
    ∀ t, Iface.LaneState L X g t → t.pc = 2603 →
      b = false ∧ t.regs 1761 = some (.float .f32 (1 / if l = 0 then 1 else l)) := by
  intro t ht hpc
  obtain ⟨c, hc, hcpc, hT⟩ := Softmax.Export.rcp_pred ht hpc
  obtain ⟨w1, hw1l, hw1pc, hp1⟩ := back_entry (S := sR) r_noev r_enter r_eventer r_zero hc
    (by simp [inS, sR, hcpc])
  obtain ⟨c0, hc0, hc0pc, hT0⟩ := tau_before r_pred r_land (by omega) hw1l hw1pc
  have hc0pc' : c0.pc = 2600 := by simpa using hc0pc
  obtain ⟨h173, h178, -⟩ := zero_pairs entry wait c0 hc0 hc0pc'
  have hcode := (code_at% 2600)
  rw [← hc0pc'] at hcode
  rcases tau_guard hT0 hcode h173 with ⟨hg, hpc1, hreg⟩ | ⟨-, -, hex⟩
  swap
  · exfalso
    rcases localA_pc_emu hex with (h | h) | ⟨h, -⟩
    · simp [nextPc] at h
      omega
    · simp [BrxTarget] at h
    · omega
  have hb : b = false := by simpa using hg
  refine ⟨hb, ?_⟩
  have hsum := sum_kept entry c0 hc0 (by omega) (by omega)
  have hl1 : w1.pc = 2601 := hw1pc
  obtain ⟨x, hx, -⟩ : ∃ x, Tau kernel Assumptions.all L g w1 x ∧ True := by
    rcases Relation.ReflTransGen.cases_head hp1 with h | ⟨x, hx, -⟩
    · subst h
      omega
    · exact ⟨x, hx, trivial⟩
  obtain ⟨-, -, hf1, -⟩ := win_cases hx
  let v := if l = 0 then Value.bits 32 (BitVec.ofNat 64 1065353216) else .float .f32 l
  let u1 := next (setReg w1 1762 v)
  have hsel : kernel.code[2601]? = some
      ⟨none, .int ⟨.selp, .float .f32, false, [some 1762],
        [.f32imm 1065353216, .reg 1915, .reg 178]⟩⟩ := code_at% 2601
  have hstep1 : Tau kernel Assumptions.all L g w1 u1 := by
    refine V5.Core.out_tau hf1 (hl1 ▸ hsel) rfl rfl ?_
    rw [Ref.Softmax.execLocalA_plain (Ref.Epilogue.emu_ge (by omega)) rfl]
    have hr : w1.regs 1915 = some (.float .f32 l) := (hreg 1915).trans hsum
    have ht := V5.Step.execLocal_selp_of (L := L) (g := g) (ty := .float .f32) (d := 1762)
      (a := .f32imm 1065353216) (va := .bits 32 (BitVec.ofNat 64 1065353216))
      ((hreg 178).trans h178) rfl (V5.Step.readValue_reg hr) rfl rfl
    simpa only [u1, v, decide_eq_true_eq] using ht
  have u1pc : u1.pc = 2602 := congrArg (· + 1) hl1
  have hv : valFloat .f32 v = .ok (V5.Step.recipV l) := by
    unfold v V5.Step.recipV
    split
    · exact Softmax.Data.floatWordOne
    · exact V5.Core.valFloat_fl _
  let u2 := next (setReg u1 1761 (.float .f32 (1 / V5.Step.recipV l)))
  have hstep2 : Tau kernel Assumptions.all L g u1 u2 := by
    refine V5.Core.out_tau hf1 (u1pc ▸ Ref.Epilogue.code_2602) rfl rfl ?_
    exact V5.Step.exec_rcp_fin (Lib.approx_2602 (L := L) (g := g) u1pc).1
      (by simp [u1, next, setReg]) hv (V5.Step.recipV_ne_zero l)
  have hpath : Relation.ReflTransGen (Tau kernel Assumptions.all L g) w1 u2 :=
    .head hstep1 (.single hstep2)
  have u2pc : u2.pc = 2603 := congrArg (· + 1) u1pc
  have same : t = u2 := by
    rcases V5.Core.rtg_tau_total (hp1.tail hT) hpath with h | h
    · exact tau_same z_fwd (by omega) h (by omega)
    · exact (tau_same z_fwd (by omega) h (by omega)).symm
  rw [same]
  simp [u2, next, setReg, V5.Step.recipV]

end
end PTX.Kernels.InklingRelDecode.Proof.Protocol.Values

end
end

/-! ## Epilogue.Export.EpiWin -/

section

public section

/-! # The pairs the epilogue stores

In the window of pcs 2674 to 2846 (the addresses, the LSE store and the word stores) the registers
2479 to 2510 hold the pairs: the zero pair when the launch has no block, else the products of the
reciprocal with the words the load at pc 2607 returned.  -/

namespace PTX.Kernels.InklingRelDecode.Proof.Protocol.Values
open PTX.V5.Core (b32)
open PTX PTX.Proof PTX.Kernels.InklingRelDecode.Proof.Lib

noncomputable section
variable {L : Launch} {g : Nat} {X : Execution}

/-- The pair in the register `2479 + m`. -/
@[expose] def pairV (b : Bool) (s : ℝ) (o : Nat → ℝ) (m : Nat) : Value :=
  if b then joinValue (b32 0) (b32 0)
  else .pair (.float .f32 (s * o (2 * m))) (.float .f32 (s * o (2 * m + 1)))

private def sW : List (Nat × Nat) := [(2674, 2846)]
private def rW : List Nat := (List.range 32).map (2479 + ·)
private def sP : List (Nat × Nat) := [(2609, 2673)]

private theorem w_fwd : fwdOk sW rW = true := by decide +kernel
private theorem w_ev : evKeep sW rW = true := by decide +kernel
private theorem w_enter : enterOk sW 2674 = true := by decide +kernel
private theorem w_pred : predOk 2674 [2600, 2673] = true := by decide +kernel
private theorem w_zero : inS sW 0 = false := by decide +kernel
private theorem w_out : evOut sW = true := by decide +kernel
private theorem p_noev : noEv sP = true := by decide +kernel
private theorem p_enter : enterOk sP 2609 = true := by decide +kernel
private theorem p_eventer : evEnterOk sP 2609 = true := by decide +kernel
private theorem p_zero : inS sP 0 = false := by decide +kernel
private theorem l_pred : predOk 2609 [] = true := by decide +kernel
private theorem l_ev : evPre 2609 = true := by decide +kernel
private theorem em2600 : 2600 ∉ Assumptions.emuSites := by decide +kernel

/-- **The state after the load's wait**: the load's words are in the registers 1763 to 1826, and
the reciprocal register is the one at the shuffle of pc 2603. -/
theorem load_state {w : TState} (hw : Iface.LaneState L X g w) (hpc : w.pc = 2609) :
    ∃ k a vals sh s'', X.get (g, k) = some ⟨2607, .tc (.ld a vals sh)⟩ ∧ vals.length = 64 ∧
      (∀ j, j < 64 → w.regs (1763 + j) = vals[j]?) ∧ Iface.LaneState L X g s'' ∧
      s''.pc = 2603 ∧ w.regs 1761 = s''.regs 1761 := by
  obtain ⟨k, e, hk, hepc, hr⟩ := ev_before l_pred l_ev (by omega) hw hpc
  obtain ⟨s, hls, hes⟩ := lane_pre hk hr
  have hspc := EventFrame.estep_source_pc hes
  have hpost := post_pc hes
  have hs08 : s.pc = 2608 := by omega
  obtain ⟨k', a, vals, sh, s', hget, hls', hs'pc, hlen, hwords, h61⟩ :=
    Softmax.Export.after_ld hls hs08
  obtain ⟨s'', hls'', hs''pc, heq⟩ := Softmax.Export.before_ld hls' hs'pc
  have hkeep : ∀ r, w.regs r = s.regs r := fun r => by
    obtain ⟨ins, hci, -, -⟩ := EventFrame.estep_event_source hes
    rw [hs08, (show kernel.code[2608]? = _ from (code_at% 2608))] at hci
    obtain rfl := (Option.some.inj hci).symm
    exact estep_keeps hes _ (by rw [hs08, (show kernel.code[2608]? = _ from (code_at% 2608))]) r
      (by simp [EventFrame.eventWrites, writesRegs])
  refine ⟨k', a, vals, sh, s'', hget, hlen, fun j hj => ?_, hls'', hs''pc, ?_⟩
  · rw [hkeep, hwords j hj]
  · rw [hkeep, h61, heq]

/-- **The pairs at pc 2674**, from the entry facts and the words of the load. -/
theorem pairs_entry {l : ℝ} {b : Bool} {o : Nat → ℝ}
    (entry : ∀ t, Iface.LaneState L X g t → t.pc = 2562 → t.regs 1915 = some (.float .f32 l))
    (wait : EpiWait L X g b)
    (ld : ∀ k a vals sh, X.get (g, k) = some ⟨2607, .tc (.ld a vals sh)⟩ →
      ∀ j, j < 64 → vals[j]? = some (.float .f32 (o j))) :
    ∀ c w, Iface.LaneState L X g c → Tau kernel Assumptions.all L g c w → c.pc ∈ [2600, 2673] →
      w.pc = 2674 → ∀ m < 32,
        w.regs (2479 + m) = some (pairV b (1 / if l = 0 then 1 else l) o m) := by
  intro c w hc ht hcp hw m hm
  have hcp' : c.pc = 2600 ∨ c.pc = 2673 := by simpa using hcp
  rcases hcp' with h0 | h3
  · obtain ⟨h173, -, hz⟩ := zero_pairs entry wait c hc h0
    have hcode := (code_at% 2600)
    rw [← h0] at hcode
    rcases tau_guard ht hcode h173 with ⟨-, hpc1, -⟩ | ⟨hg, -, -⟩
    · omega
    · have hb : b = true := by simpa using hg
      obtain ⟨ins, hci, -, hk⟩ := win_cases ht
      rcases hk with ⟨-, hpc1, -⟩ | ⟨-, -, hreg⟩
      · omega
      · rw [h0, (show kernel.code[2600]? = _ from (code_at% 2600))] at hci
        obtain rfl := (Option.some.inj hci).symm
        rw [hreg (2479 + m) (by simp [writesRegs]) (fun h => absurd (by simpa [h0] using h) em2600),
          hz m hm]
        simp [pairV, hb]
  · obtain ⟨w0, hw0l, hw0pc, hp⟩ := back_entry (S := sP) p_noev p_enter p_eventer p_zero hc
      (by simp [inS, sP, h3])
    obtain ⟨k, a, vals, sh, s'', hget, hlen, hwords, hs'', hs''pc, h61⟩ := load_state hw0l hw0pc
    obtain ⟨hb, hs⟩ := rcp_chain entry wait s'' hs'' hs''pc
    obtain ⟨x, hx, -⟩ : ∃ x, Tau kernel Assumptions.all L g w0 x ∧ True := by
      rcases Relation.ReflTransGen.cases_head hp with h | ⟨x, hx, -⟩
      · subst h
        omega
      · exact ⟨x, hx, trivial⟩
    obtain ⟨-, -, hf0, -⟩ := win_cases hx
    have hv : ∀ j, j < 64 → w0.regs (1763 + j) = some (.float .f32 (o j)) := fun j hj => by
      rw [hwords j hj, ld k a vals sh hget j hj]
    rw [prod_run (L := L) (g := g) hw0pc hf0 (by rw [h61, hs]) hv (hp.tail ht) hw m hm]
    simp [pairV, hb]

/-- **The pairs stay in the registers 2479 to 2510** through the window of the stores. -/
theorem pairs_win {l : ℝ} {b : Bool} {o : Nat → ℝ}
    (entry : ∀ t, Iface.LaneState L X g t → t.pc = 2562 → t.regs 1915 = some (.float .f32 l))
    (wait : EpiWait L X g b)
    (ld : ∀ k a vals sh, X.get (g, k) = some ⟨2607, .tc (.ld a vals sh)⟩ →
      ∀ j, j < 64 → vals[j]? = some (.float .f32 (o j))) :
    ∀ t, Iface.LaneState L X g t → 2674 ≤ t.pc → t.pc ≤ 2846 → ∀ m < 32,
      t.regs (2479 + m) = some (pairV b (1 / if l = 0 then 1 else l) o m) := by
  intro t ht h1 h2
  refine win_ind (S := sW) (R := rW) (lo := 2674) (preds := [2600, 2673])
    (P := fun t => ∀ m < 32, t.regs (2479 + m) = some (pairV b (1 / if l = 0 then 1 else l) o m))
    w_fwd w_ev w_enter w_pred w_zero w_out (fun t t' h hp m hm => ?_)
    (fun c w hc ht' hcp hw => pairs_entry entry wait ld c w hc ht' hcp hw) t ht
    (by simp [inS, sW]; omega)
  rw [h _ (List.mem_map.2 ⟨m, List.mem_range.2 hm, rfl⟩), hp m hm]

/-- **The zero pairs at pc 2674** of a launch without a block, for any value of the row sum. -/
theorem pairs_entry_zero {v : Value}
    (entry : ∀ t, Iface.LaneState L X g t → t.pc = 2562 → t.regs 1915 = some v)
    (wait : EpiWait L X g true) :
    ∀ c w, Iface.LaneState L X g c → Tau kernel Assumptions.all L g c w → c.pc ∈ [2600, 2673] →
      w.pc = 2674 → ∀ m < 32, w.regs (2479 + m) = some (joinValue (b32 0) (b32 0)) := by
  intro c w hc ht hcp hw m hm
  have hcp' : c.pc = 2600 ∨ c.pc = 2673 := by simpa using hcp
  rcases hcp' with h0 | h3
  · obtain ⟨h173, -, hz⟩ := zero_pairs_any entry wait c hc h0
    have hcode := (code_at% 2600)
    rw [← h0] at hcode
    rcases tau_guard ht hcode h173 with ⟨-, hpc1, -⟩ | ⟨-, -, -⟩
    · omega
    · obtain ⟨ins, hci, -, hk⟩ := win_cases ht
      rcases hk with ⟨-, hpc1, -⟩ | ⟨-, -, hreg⟩
      · omega
      · rw [h0, (show kernel.code[2600]? = _ from (code_at% 2600))] at hci
        obtain rfl := (Option.some.inj hci).symm
        rw [hreg (2479 + m) (by simp [writesRegs]) (fun h => absurd (by simpa [h0] using h) em2600),
          hz m hm]
  · exfalso
    obtain ⟨w0, hw0l, hw0pc, hp⟩ := back_entry (S := sP) p_noev p_enter p_eventer p_zero hc
      (by simp [inS, sP, h3])
    obtain ⟨-, -, -, -, s'', -, -, -, hs'', hs''pc, -⟩ := load_state hw0l hw0pc
    have := rcp_block entry wait s'' hs'' hs''pc
    simp at this

/-- **The zero pairs stay in the registers 2479 to 2510** for a launch without a block. -/
theorem pairs_win_zero {v : Value}
    (entry : ∀ t, Iface.LaneState L X g t → t.pc = 2562 → t.regs 1915 = some v)
    (wait : EpiWait L X g true) :
    ∀ t, Iface.LaneState L X g t → 2674 ≤ t.pc → t.pc ≤ 2846 → ∀ m < 32,
      t.regs (2479 + m) = some (joinValue (b32 0) (b32 0)) := by
  intro t ht h1 h2
  refine win_ind (S := sW) (R := rW) (lo := 2674) (preds := [2600, 2673])
    (P := fun t => ∀ m < 32, t.regs (2479 + m) = some (joinValue (b32 0) (b32 0)))
    w_fwd w_ev w_enter w_pred w_zero w_out (fun t t' h hp m hm => ?_)
    (fun c w hc ht' hcp hw => pairs_entry_zero entry wait c w hc ht' hcp hw) t ht
    (by simp [inS, sW]; omega)
  rw [h _ (List.mem_map.2 ⟨m, List.mem_range.2 hm, rfl⟩), hp m hm]

end
end PTX.Kernels.InklingRelDecode.Proof.Protocol.Values

end
end

/-! ## Epilogue.Export.EpiStore -/

section

public section

/-! # The words the epilogue stores

The unpack at pc `2750 + 3 q` splits the pair in register `2479 + q` into the registers
`1832 + 2 q` and `1833 + 2 q`; the stores at `2751 + 3 q` and `2752 + 3 q` write them. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Protocol.Values
open PTX.V5.Core (b32)
open PTX PTX.Proof PTX.Kernels.InklingRelDecode.Proof.Lib

noncomputable section
variable {L : Launch} {g : Nat} {X : Execution}

/-- The word `j` of the row: zero when the launch has no block, else the product. -/
@[expose] def wordV (b : Bool) (s : ℝ) (o : Nat → ℝ) (j : Nat) : Value :=
  if b then b32 0 else .float .f32 (s * o j)

theorem split_pair (b : Bool) (s : ℝ) (o : Nat → ℝ) (m : Nat) :
    splitValue 64 (pairV b s o m) = (wordV b s o (2 * m), wordV b s o (2 * m + 1)) ∧
      (pairV b s o m).bytes = 8 ∧ (wordV b s o (2 * m)).bytes = 4 ∧
      (wordV b s o (2 * m + 1)).bytes = 4 := by
  cases b
  · simp [pairV, wordV, splitValue, Value.bytes, FloatFmt.bytes]
  · refine ⟨?_, ?_, ?_, ?_⟩ <;> rfl

private def un (q : Nat) : Op := unpackMove 64 (1832 + 2 * q) (1833 + 2 * q) (2479 + q)

private def unOk (q : Nat) : Bool := match kernel.code[2750 + 3 * q]? with
  | some ⟨none, .move ⟨.unpack, .int .b 64, [some lo, some hi], [.reg a]⟩⟩ =>
    decide (lo = 1832 + 2 * q ∧ hi = 1833 + 2 * q ∧ a = 2479 + q)
  | _ => false

private theorem un_ok : ∀ q : Fin 32, unOk q.val = true := by decide +kernel

private theorem un_code (q : Fin 32) :
    kernel.code[2750 + 3 * q.val]? = some ⟨none, un q.val⟩ := by
  have h := un_ok q
  unfold unOk at h
  split at h
  · rename_i hc
    simp only [decide_eq_true_eq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact hc
  · contradiction

private theorem un_emu : ∀ q : Fin 32,
    Assumptions.emuSites.contains (2750 + 3 * q.val) = false := by decide +kernel

/-- **The unpack at pc `2750 + 3 q`** puts the halves of the pair into its two registers. -/
theorem unpack_tau {b t : TState} {q : Nat} (hq : q < 32) (hpc : b.pc = 2750 + 3 * q) {v : Value}
    (hv : b.regs (2479 + q) = some v) (h8 : v.bytes = 8)
    (h4 : (splitValue 64 v).1.bytes = 4 ∧ (splitValue 64 v).2.bytes = 4)
    (h : Tau kernel Assumptions.all L g b t) :
    t.regs (1832 + 2 * q) = some (splitValue 64 v).1 ∧
      t.regs (1833 + 2 * q) = some (splitValue 64 v).2 ∧
      ∀ r, r ≠ 1832 + 2 * q → r ≠ 1833 + 2 * q → t.regs r = b.regs r := by
  have hc : kernel.code[b.pc]? = some ⟨none, un q⟩ := by
    rw [hpc]; exact un_code ⟨q, hq⟩
  have he : Assumptions.emuSites.contains b.pc = false := hpc ▸ un_emu ⟨q, hq⟩
  have hx : execLocalA Assumptions.all L g b (un q) =
      .ok (next (setReg (setReg b (1832 + 2 * q) (splitValue 64 v).1)
        (1833 + 2 * q) (splitValue 64 v).2)) := by
    rw [Ref.Epilogue.execLocalA_all he rfl]
    change execLocal L g b (unpackMove 64 (1832 + 2 * q) (1833 + 2 * q) (2479 + q)) = _
    rw [execLocal_unpack rfl hv]
    exact ite_eq_left ⟨h8, h4⟩
  obtain rfl := tau_eq_of_execLocal hc rfl hx h
  refine ⟨?_, ?_, fun r h1 h2 => ?_⟩
  · simp [setReg, next]
  · simp [setReg, next]
  · simp [setReg, next, Function.update_of_ne h1, Function.update_of_ne h2]

/-- A one-source weak store through a base register, which advances when it continues. -/
@[expose] def stAdv (ins : Instr) : Bool := match ins.op with
  | .mem m => decide (m.rule = some .threadAccess ∧ m.kind = .store ∧ m.sem = .weak) &&
    m.locSpace?.isSome && (match m.addr.base with | .reg _ _ => true | _ => false) &&
    (match m.srcs with | [.reg _] => true | _ => false)
  | _ => false

theorem stAdv_adv {ins : Instr} (h : stAdv ins = true) {A : List Assumption} {t u : TState}
    {pc : Nat} {e : Event} (hf : Fires pc (eventTmpl A L g t ins.op) e (some u)) :
    u.pc = t.pc + 1 := by
  obtain ⟨gd, op⟩ := ins
  cases op <;> simp only [stAdv] at h <;> try contradiction
  rename_i m
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨hr, hk, hsem⟩, hsp⟩, hb⟩, hsrc⟩ := h
  obtain ⟨sp, hsp'⟩ := Option.isSome_iff_exists.mp hsp
  rcases hbase : m.addr.base with ⟨⟩ | ⟨base, w⟩ <;> rw [hbase] at hb <;> try simp at hb
  rcases hs : m.srcs with _ | ⟨x, _ | ⟨y, ys⟩⟩ <;> rw [hs] at hsrc <;> try simp at hsrc
  cases x <;> try simp at hsrc
  rename_i src
  exact (Export.V5Ops.fires_st_adv (a := m) hr hsp' hbase hk hsem hs hf).2.1

/-- **The event entry scan**: an event that lands at `P` is at a position of `preds`, or is an
advancing store at `P`. -/
@[expose] def evLandS (P : Nat) (preds : List Nat) : Bool :=
  scanCode (fun pc ins => ins.op.isLocal ||
    ((pc + 1 != P || preds.contains pc) && (pc != P || stAdv ins))) kernel.code 0

/-- **A state of the lane at `P`** follows a local step or an event from a state at `preds`. -/
theorem back_one {P preds} (hpr : predOk P preds = true) (hev : evLandS P preds = true)
    (hP : P ≠ 0) {w : TState} (hl : Iface.LaneState L X g w) (hw : w.pc = P) :
    ∃ c, Iface.LaneState L X g c ∧ c.pc ∈ preds ∧
      (Tau kernel Assumptions.all L g c w ∨
        ∃ e, EStep kernel Assumptions.all L g c e (some w)) := by
  obtain ⟨k, t0, hr, hrt⟩ := hl
  obtain ⟨k0, hk0, hr0⟩ := run_norm hr
  rcases Relation.ReflTransGen.cases_tail hrt with rfl | ⟨c, hc, ht⟩
  · cases k0 with
    | zero =>
      rw [List.take_zero] at hr0
      cases hr0
      simp at hw
      omega
    | succ k =>
      obtain ⟨e, he'⟩ : ∃ e, (X.tr g)[k]? = some e :=
        ⟨_, List.getElem?_eq_getElem (by omega)⟩
      obtain ⟨u, c, hu, hus, hes⟩ := pre_idx he' hr0
      obtain ⟨ins, hci, hnl, hf⟩ := EventFrame.estep_event_source hes
      have hp := post_pc hes
      have hsc := scanCode_get hev hci
      rw [Nat.zero_add] at hsc
      simp only [hnl, Bool.false_or, Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq] at hsc
      refine ⟨c, ⟨k, u, hu, hus⟩, ?_, .inr ⟨e, hes⟩⟩
      obtain ⟨h1, h2⟩ := hsc
      rcases (by omega : c.pc = P ∨ c.pc + 1 = P) with h | h
      · rcases h2 with h2 | h2
        · exact absurd h h2
        · have := stAdv_adv h2 hf
          omega
      · rcases h1 with h1 | h1
        · exact absurd h h1
        · simpa using h1
  · exact ⟨c, ⟨k, t0, hr, hc⟩, pred_of_tau hpr ht hw, .inl ht⟩

private theorem pr1 : ∀ q : Fin 32, predOk (2751 + 3 * q.val) [2750 + 3 * q.val] = true := by
  decide +kernel

private theorem land1 : ∀ q : Fin 32,
    evLandS (2751 + 3 * q.val) [2750 + 3 * q.val] = true := by decide +kernel

private theorem pr2 : ∀ q : Fin 32, predOk (2752 + 3 * q.val) [2751 + 3 * q.val] = true := by
  decide +kernel

private theorem land2 : ∀ q : Fin 32,
    evLandS (2752 + 3 * q.val) [2751 + 3 * q.val] = true := by decide +kernel

private theorem keep1 : ∀ q : Fin 32, (match kernel.code[2751 + 3 * q.val]? with
    | some ins => !ins.op.isLocal && !(EventFrame.eventWrites ins.op).contains (1833 + 2 * q.val)
    | none => false) = true := by decide +kernel

variable {b : Bool} {sc : ℝ} {o : Nat → ℝ}

/-- **The registers of the first store's unpack**, at the state of the first store. -/
theorem word_first
    (hpair : ∀ t, Iface.LaneState L X g t → 2674 ≤ t.pc → t.pc ≤ 2846 → ∀ m < 32,
      t.regs (2479 + m) = some (pairV b sc o m))
    {q : Nat} (hq : q < 32) {s : TState} (hs : Iface.LaneState L X g s)
    (hpc : s.pc = 2751 + 3 * q) :
    s.regs (1832 + 2 * q) = some (wordV b sc o (2 * q)) ∧
      s.regs (1833 + 2 * q) = some (wordV b sc o (2 * q + 1)) := by
  obtain ⟨c, hc, hcp, hT⟩ := back_one (pr1 ⟨q, hq⟩) (land1 ⟨q, hq⟩) (by omega) hs hpc
  have hcpc : c.pc = 2750 + 3 * q := by simpa using hcp
  rcases hT with hT | ⟨e, hes⟩
  swap
  · exfalso
    obtain ⟨ins, hci, hnl, -⟩ := EventFrame.estep_event_source hes
    rw [hcpc, un_code ⟨q, hq⟩] at hci
    obtain rfl := (Option.some.inj hci).symm
    have hl : (un q).isLocal = true := rfl
    exact absurd (hl.symm.trans hnl) (by decide)
  obtain ⟨hsp, h8, h4a, h4b⟩ := split_pair b sc o q
  obtain ⟨r1, r2, -⟩ := unpack_tau hq hcpc (hpair c hc (by omega) (by omega) q hq) h8
    (by rw [hsp]; exact ⟨h4a, h4b⟩) hT
  rw [hsp] at r1 r2
  exact ⟨r1, r2⟩

/-- **The register of the second store's word**, at the state of the second store. -/
theorem word_second
    (hpair : ∀ t, Iface.LaneState L X g t → 2674 ≤ t.pc → t.pc ≤ 2846 → ∀ m < 32,
      t.regs (2479 + m) = some (pairV b sc o m))
    {q : Nat} (hq : q < 32) {s : TState} (hs : Iface.LaneState L X g s)
    (hpc : s.pc = 2752 + 3 * q) : s.regs (1833 + 2 * q) = some (wordV b sc o (2 * q + 1)) := by
  obtain ⟨c, hc, hcp, hT⟩ := back_one (pr2 ⟨q, hq⟩) (land2 ⟨q, hq⟩) (by omega) hs hpc
  have hcpc : c.pc = 2751 + 3 * q := by simpa using hcp
  have kp := keep1 ⟨q, hq⟩
  rw [← hcpc] at kp
  rcases hT with hT | ⟨e, hes⟩
  · obtain ⟨ins, hci, -, hk⟩ := win_cases hT
    rw [hci] at kp
    rcases hk with ⟨-, -, hreg⟩ | ⟨hl, -, -⟩
    · rw [hreg, (word_first hpair hq hc hcpc).2]
    · simp [hl] at kp
  · obtain ⟨ins, hci, -, -⟩ := EventFrame.estep_event_source hes
    rw [hci] at kp
    rw [Lib.estep_keeps hes ins hci _ (by simp at kp; exact kp.2)]
    exact (word_first hpair hq hc hcpc).2

private def stOk (j : Nat) : Bool := match kernel.code[2751 + j + j / 2]? with
  | some ⟨_, .mem m⟩ => decide (Export.V5Ops.GlobalStore m (2380 + j) (1832 + j))
  | _ => false

private theorem st_ok : ∀ j : Fin 64, stOk j.val = true := by decide +kernel

private theorem wordV_bytes : (wordV b sc o j).bytes = 4 := by
  cases b <;> simp [wordV, Value.bytes, FloatFmt.bytes, b32]

/-- **An epilogue word store writes the bytes of its word.** -/
theorem store_word {m : Mem0} (hX : Consistent L kernel Assumptions.all m X)
    (hpair : ∀ t, Iface.LaneState L X g t → 2674 ≤ t.pc → t.pc ≤ 2846 → ∀ m < 32,
      t.regs (2479 + m) = some (pairV b sc o m))
    {k j : Nat} {a : Acc} {bs : List Byte} (hj : j < 64)
    (he : X.get (g, k) = some ⟨2751 + j + j / 2, .wr a bs⟩) :
    bs = (wordV b sc o j).toBytes := by
  obtain ⟨s, u, hs, hes⟩ := lane_of_event hX he (by simp [V5.EventEnds])
  obtain ⟨ins, hci, -, hf⟩ := EventFrame.estep_event_source hes
  have hspc := EventFrame.estep_source_pc hes
  have hpc : s.pc = 2751 + j + j / 2 := by simpa using hspc.symm
  have hv : s.regs (1832 + j) = some (wordV b sc o j) := by
    obtain ⟨q, hq, rfl | rfl⟩ : ∃ q, q < 32 ∧ (j = 2 * q ∨ j = 2 * q + 1) :=
      ⟨j / 2, by omega, by omega⟩
    · exact (word_first hpair hq hs (by omega)).1
    · have := word_second hpair hq hs (by omega)
      rwa [show 1832 + (2 * q + 1) = 1833 + 2 * q by omega]
  have hk := st_ok ⟨j, hj⟩
  unfold stOk at hk
  rw [hpc] at hci
  rw [hci] at hk
  obtain ⟨gd, op⟩ := ins
  cases op <;> simp only [] at hk <;> try contradiction
  rename_i mm
  have hm := of_decide_eq_true hk
  obtain ⟨hr, hsp, hb, hkd, hsem, hw, -, hsrc⟩ := hm
  obtain ⟨hsub, -, -⟩ :=
    Export.V5Ops.fires_st_adv (hr) (sp := .global) (by simpa using hsp) hb hkd hsem hsrc hf
  obtain ⟨acc, hacc⟩ := Export.V5Ops.fires_st_srcBytes hr (by simpa using hsp) hb hkd hsem hsrc
    (by rw [hw]; exact wordV_bytes) hsub hv hf (fun f h => by cases h)
  exact (Kind.wr.inj hacc).2

end
end PTX.Kernels.InklingRelDecode.Proof.Protocol.Values

end
end

/-! ## Epilogue.Export.EpiLse -/

section

public section

/-! # The word the epilogue stores for the log normalizer

The normalizer of register 524 (`scale * log2e * m + log2 l`, from `lg2` at pc 2562 and `fma` at
pc 2563) stays in its register to the `selp` at pc 2680, which picks it or the `-inf` pattern by the
predicate 178 (the sum is zero); the store at pc 2682 writes that word. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Protocol.Values
open PTX.V5.Core (b32)
open PTX PTX.Proof PTX.Kernels.InklingRelDecode.Proof.Lib

noncomputable section
variable {L : Launch} {g : Nat} {X : Execution}

/-- The word of the LSE store: the `-inf` pattern for a zero sum, else the normalizer. -/
@[expose] def lseV (l sc mr : ℝ) : Value :=
  if l = 0 then .bits 32 (truncBits 32 (BitVec.ofInt 64 (-8388608)))
  else .float .f32 (sc * mr + Real.logb 2 l)

private def s524 : List (Nat × Nat) := [(2564, 2846)]
private def s178 : List (Nat × Nat) := [(2600, 2846)]

private theorem a_fwd : fwdOk s524 [524] = true := by decide +kernel
private theorem a_ev : evKeep s524 [524] = true := by decide +kernel
private theorem a_enter : enterOk s524 2564 = true := by decide +kernel
private theorem a_pred : predOk 2564 [2563] = true := by decide +kernel
private theorem a_zero : inS s524 0 = false := by decide +kernel
private theorem a_out : evOut s524 = true := by decide +kernel
private theorem b_fwd : fwdOk s178 [178] = true := by decide +kernel
private theorem b_ev : evKeep s178 [178] = true := by decide +kernel
private theorem b_enter : enterOk s178 2600 = true := by decide +kernel
private theorem b_pred : predOk 2600 [2599] = true := by decide +kernel
private theorem b_zero : inS s178 0 = false := by decide +kernel
private theorem b_out : evOut s178 = true := by decide +kernel
private theorem p63_pred : predOk 2563 [2562] = true := by decide +kernel
private theorem p63_land : evLand 2563 = true := by decide +kernel
private theorem p82_pred : predOk 2682 [2681] = true := by decide +kernel
private theorem p82_land : evLandS 2682 [2681] = true := by decide +kernel
private theorem p81_pred : predOk 2681 [2680] = true := by decide +kernel
private theorem p81_land : evLandS 2681 [2680] = true := by decide +kernel

/-- **The normalizer stays in register 524** from the `fma` to the end of the window. -/
theorem norm_kept {l sc mr : ℝ} (hl : 0 < l)
    (entry : ∀ t, Iface.LaneState L X g t → t.pc = 2562 → t.regs 1915 = some (.float .f32 l))
    (entry2 : ∀ t, Iface.LaneState L X g t → t.pc = 2562 →
      t.regs 1914 = some (.float .f32 mr) ∧ t.regs 498 = some (.float .f32 sc)) :
    ∀ t, Iface.LaneState L X g t → 2564 ≤ t.pc → t.pc ≤ 2846 →
      t.regs 524 = some (.float .f32 (sc * mr + Real.logb 2 l)) := by
  intro t ht h1 h2
  refine win_ind (S := s524) (R := [524]) (lo := 2564) (preds := [2563])
    (P := fun t => t.regs 524 = some (.float .f32 (sc * mr + Real.logb 2 l)))
    a_fwd a_ev a_enter a_pred a_zero a_out (fun t t' h hp => by rw [h 524 (by simp)]; exact hp)
    (fun c w hc ht' hcp hw => ?_) t ht (by simp [inS, s524]; omega)
  have hc63 : c.pc = 2563 := by simpa using hcp
  obtain ⟨c0, hc0, hc0p, hT0⟩ := tau_before p63_pred p63_land (by omega) hc hc63
  have hc02 : c0.pc = 2562 := by simpa using hc0p
  obtain ⟨-, h59, hk⟩ := lg2_tau hc02 hl (entry c0 hc0 hc02) hT0
  obtain ⟨e14, e98⟩ := entry2 c0 hc0 hc02
  obtain ⟨-, h524, -⟩ := fma_tau hc63 (by rw [hk 498 (by omega), e98])
    (by rw [hk 1914 (by omega), e14]) h59 ht'
  exact h524

/-- **The predicate 178 stays** from the zero pairs to the end of the window. -/
theorem zero_kept {l : ℝ} {b : Bool}
    (entry : ∀ t, Iface.LaneState L X g t → t.pc = 2562 → t.regs 1915 = some (.float .f32 l))
    (wait : EpiWait L X g b) :
    ∀ t, Iface.LaneState L X g t → 2600 ≤ t.pc → t.pc ≤ 2846 →
      t.regs 178 = some (.pred (decide (l = 0))) := by
  intro t ht h1 h2
  refine win_ind (S := s178) (R := [178]) (lo := 2600) (preds := [2599])
    (P := fun t => t.regs 178 = some (.pred (decide (l = 0))))
    b_fwd b_ev b_enter b_pred b_zero b_out (fun t t' h hp => by rw [h 178 (by simp)]; exact hp)
    (fun c w hc ht' hcp hw => ?_) t ht (by simp [inS, s178]; omega)
  obtain ⟨-, h178, -⟩ := zero_pairs entry wait w (lane_tail hc ht') hw
  exact h178

/-- **The predicate 178 stays** (any row sum value) from the zero pairs to the end of the window. -/
theorem zero_kept_any {v : Value} {b : Bool}
    (entry : ∀ t, Iface.LaneState L X g t → t.pc = 2562 → t.regs 1915 = some v)
    (wait : EpiWait L X g b) :
    ∀ t, Iface.LaneState L X g t → 2600 ≤ t.pc → t.pc ≤ 2846 →
      t.regs 178 = some (.pred (Ref.Vals.okPred (Ref.Vals.setpE (.unord .eq) false v
        (.bits 32 (BitVec.ofNat 64 0))))) := by
  intro t ht h1 h2
  refine win_ind (S := s178) (R := [178]) (lo := 2600) (preds := [2599])
    (P := fun t => t.regs 178 = some (.pred (Ref.Vals.okPred (Ref.Vals.setpE (.unord .eq) false v
      (.bits 32 (BitVec.ofNat 64 0))))))
    b_fwd b_ev b_enter b_pred b_zero b_out (fun t t' h hp => by rw [h 178 (by simp)]; exact hp)
    (fun c w hc ht' hcp hw => ?_) t ht (by simp [inS, s178]; omega)
  obtain ⟨-, h178, -⟩ := zero_pairs_any entry wait w (lane_tail hc ht') hw
  exact h178

private theorem em2681 : 2681 ∉ Assumptions.emuSites := by decide +kernel

private theorem em2680 : 2680 ∉ Assumptions.emuSites := by decide +kernel

/-- The registers of the selection at pc 2680. -/
private theorem sel_regs {l sc mr : ℝ} {b : Bool} (hl : 0 ≤ l)
    (entry : ∀ t, Iface.LaneState L X g t → t.pc = 2562 → t.regs 1915 = some (.float .f32 l))
    (entry2 : ∀ t, Iface.LaneState L X g t → t.pc = 2562 → 0 < l →
      t.regs 1914 = some (.float .f32 mr) ∧ t.regs 498 = some (.float .f32 sc))
    (wait : EpiWait L X g b) {c : TState} (hc : Iface.LaneState L X g c) (hpc : c.pc = 2680) :
    c.regs 178 = some (.pred (decide (l = 0))) ∧
      (l ≠ 0 → c.regs 524 = some (.float .f32 (sc * mr + Real.logb 2 l))) := by
  refine ⟨zero_kept entry wait c hc (by omega) (by omega), fun hne => ?_⟩
  have hpos : 0 < l := lt_of_le_of_ne hl (Ne.symm hne)
  exact norm_kept hpos entry (fun t ht h => entry2 t ht h hpos) c hc (by omega) (by omega)

/-- **The LSE store writes the bytes of its word.** -/
theorem lse_core {m : Mem0} {p : Bool} {V : Value}
    (hX : Consistent L kernel Assumptions.all m X) (hVb : V.bytes = 4)
    (selr : ∀ c, Iface.LaneState L X g c → c.pc = 2680 →
      c.regs 178 = some (.pred p) ∧ (p = false → c.regs 524 = some V))
    {k : Nat} {a : Acc} {bs : List Byte} (he : X.get (g, k) = some ⟨2682, .wr a bs⟩) :
    bs = (if p then Value.bits 32 (truncBits 32 (BitVec.ofInt 64 (-8388608))) else V).toBytes := by
  obtain ⟨s, u, hs, hes⟩ := lane_of_event hX he (by simp [V5.EventEnds])
  obtain ⟨ins, hci, -, hf⟩ := EventFrame.estep_event_source hes
  have hspc := EventFrame.estep_source_pc hes
  have hpc : s.pc = 2682 := by simpa using hspc.symm
  obtain ⟨c1, hc1, hp1, hT1⟩ := back_one p82_pred p82_land (by omega) hs hpc
  have hc1p : c1.pc = 2681 := by simpa using hp1
  rcases hT1 with hT1 | ⟨e1, hes1⟩
  swap
  · exfalso
    obtain ⟨ins1, hci1, hnl1, -⟩ := EventFrame.estep_event_source hes1
    rw [hc1p, (show kernel.code[2681]? = _ from (code_at% 2681))] at hci1
    obtain rfl := (Option.some.inj hci1).symm
    exact absurd hnl1 (by decide)
  obtain ⟨ins1, hci1, -, hk1⟩ := win_cases hT1
  rw [hc1p, (show kernel.code[2681]? = _ from (code_at% 2681))] at hci1
  obtain rfl := (Option.some.inj hci1).symm
  have hreg1 : s.regs 1831 = c1.regs 1831 := by
    rcases hk1 with ⟨hg, -⟩ | ⟨-, -, hreg⟩
    · simp at hg
    · exact hreg 1831 (by simp [writesRegs]) (fun h => absurd (by simpa [hc1p] using h) em2681)
  obtain ⟨c2, hc2, hp2, hT2⟩ := back_one p81_pred p81_land (by omega) hc1 hc1p
  have hc2p : c2.pc = 2680 := by simpa using hp2
  rcases hT2 with hT2 | ⟨e2, hes2⟩
  swap
  · exfalso
    obtain ⟨ins2, hci2, hnl2, -⟩ := EventFrame.estep_event_source hes2
    rw [hc2p, (show kernel.code[2680]? = _ from (code_at% 2680))] at hci2
    obtain rfl := (Option.some.inj hci2).symm
    exact absurd hnl2 (by decide)
  obtain ⟨h178, h524⟩ := selr c2 hc2 hc2p
  obtain ⟨-, -, hT, hF⟩ := selp_tau hc2p h178 (fun hp => ⟨V, h524 hp, hVb⟩) hT2
  have hv : s.regs 1831 = some (if p then Value.bits 32 (truncBits 32 (BitVec.ofInt 64 (-8388608)))
      else V) := by
    rw [hreg1]
    cases p
    · obtain ⟨v, hv, hw⟩ := hF rfl
      have hv' := h524 rfl
      rw [hv] at hv'
      rw [hw, Option.some.inj hv']
      rfl
    · rw [hT rfl]
      rfl
  have hbytes : (if p then Value.bits 32 (truncBits 32 (BitVec.ofInt 64 (-8388608))) else V).bytes
      = 4 := by
    cases p <;> simp [hVb, Value.bytes]
  obtain ⟨mm, hmm, hgs⟩ : ∃ mm, ins.op = .mem mm ∧ Export.V5Ops.GlobalStore mm 2379 1831 := by
    rw [hpc, (show kernel.code[2682]? = _ from (code_at% 2682))] at hci
    obtain rfl := (Option.some.inj hci).symm
    exact ⟨_, rfl, by decide⟩
  rw [hmm] at hf
  obtain ⟨hr, hsp, hb, hkd, hsem, hw, -, hsrc⟩ := hgs
  obtain ⟨hsub, -, -⟩ :=
    Export.V5Ops.fires_st_adv hr (sp := .global) (by simpa using hsp) hb hkd hsem hsrc hf
  obtain ⟨acc, hacc⟩ := Export.V5Ops.fires_st_srcBytes hr (by simpa using hsp) hb hkd hsem hsrc
    (by rw [hw]; exact hbytes) hsub hv hf (fun f h => by cases h)
  exact (Kind.wr.inj hacc).2


/-- **The LSE store writes the bytes of its word.** -/
theorem lse_store {m : Mem0} {l sc mr : ℝ} {b : Bool}
    (hX : Consistent L kernel Assumptions.all m X) (hl : 0 ≤ l)
    (entry : ∀ t, Iface.LaneState L X g t → t.pc = 2562 → t.regs 1915 = some (.float .f32 l))
    (entry2 : ∀ t, Iface.LaneState L X g t → t.pc = 2562 → 0 < l →
      t.regs 1914 = some (.float .f32 mr) ∧ t.regs 498 = some (.float .f32 sc))
    (wait : EpiWait L X g b) {k : Nat} {a : Acc} {bs : List Byte}
    (he : X.get (g, k) = some ⟨2682, .wr a bs⟩) : bs = (lseV l sc mr).toBytes := by
  have := lse_core (V := .float .f32 (sc * mr + Real.logb 2 l)) (p := decide (l = 0)) hX
    (by simp [Value.bytes, FloatFmt.bytes]) (fun c hc hpc => by
      obtain ⟨h178, h524⟩ := sel_regs hl entry entry2 wait hc hpc
      exact ⟨h178, fun hp => h524 (by simpa using hp)⟩) he
  rw [this]
  by_cases hz : l = 0 <;> simp [lseV, hz]

/-- **The LSE store of the empty launch writes the `-inf` pattern.** -/
theorem lse_store_zero {m : Mem0} {v : Value} {b : Bool}
    (hX : Consistent L kernel Assumptions.all m X)
    (entry : ∀ t, Iface.LaneState L X g t → t.pc = 2562 → t.regs 1915 = some v)
    (wait : EpiWait L X g b)
    (hz : Ref.Vals.okPred (Ref.Vals.setpE (.unord .eq) false v
      (.bits 32 (BitVec.ofNat 64 0))) = true)
    {k : Nat} {a : Acc} {bs : List Byte} (he : X.get (g, k) = some ⟨2682, .wr a bs⟩) :
    bs = (Value.bits 32 (truncBits 32 (BitVec.ofInt 64 (-8388608)))).toBytes := by
  have := lse_core (V := b32 0) (p := true) hX rfl (fun c hc hpc => by
    refine ⟨?_, fun h => absurd h (by simp)⟩
    rw [zero_kept_any entry wait c hc (by omega) (by omega), hz]) he
  simpa using this

end
end PTX.Kernels.InklingRelDecode.Proof.Protocol.Values

end
end
