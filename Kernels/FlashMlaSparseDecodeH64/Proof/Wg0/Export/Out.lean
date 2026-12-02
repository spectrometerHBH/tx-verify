-- SPDX-License-Identifier: Apache-2.0
module

import Mathlib.Tactic.IntervalCases
import Kernels.FlashMlaSparseDecodeH64.Proof.Lib.Generic
public import Kernels.FlashMlaSparseDecodeH64.Proof.Common.Follow
public import Kernels.FlashMlaSparseDecodeH64.Proof.Iface.Wg0
public import Kernels.FlashMlaSparseDecodeH64.Proof.Iface.Sync
import Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Export.MiscA
import Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Export.Rescale
import Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Export.Chain
import Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Export.ValidCore
import Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Data.ProbabilityWindow
import Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Data.Kinds
public import Kernels.FlashMlaSparseDecodeH64.Proof.Common.DequantWords
import Kernels.FlashMlaSparseDecodeH64.Proof.Common.RoleView
import Kernels.FlashMlaSparseDecodeH64.Proof.Common.IndexLive
import Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Data.NoUbLive
import Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Data.PayEpi
import Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.NoUbMem
import Kernels.FlashMlaSparseDecodeH64.Proof.Lib.Static
public import Kernels.FlashMlaSparseDecodeH64.Assumptions
public import Kernels.FlashMlaSparseDecodeH64.Spec
import Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.NoUbOut
public import Kernels.FlashMlaSparseDecodeH64.Proof.Lib.Index
import Kernels.FlashMlaSparseDecodeH64.Proof.Common.FollowStep
import Kernels.FlashMlaSparseDecodeH64.Proof.Common.CollWg1
public import Kernels.FlashMlaSparseDecodeH64.Proof.Iface.MemRows
public import Lemmas.Hw.CtaBarrier.CtaBarrierIdSourceCount
import Lemmas.Kernel.ElectSource
import Kernels.FlashMlaSparseDecodeH64.Proof.Common.Export.TcSteps
import Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.TcOrd

section

-- domain: valid-rows
public section

/-! # The block an event after the vote belongs to

An event of lane `y` at a pc from 579 to 1121 (after the vote, before the closing arrival) lies in
the block with `t` finished blocks before it. At any later prefix with more than `t` finished
blocks, entry `t` of the finished blocks is that block, and its words are those of the block in
progress at the event (`w0_ev_block`): the later events of the block are past the words' pcs. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.Proof MbarRow

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution} {y : Nat}

/-- Events at pcs past the vote leave the block's words unchanged. -/
theorem w0Words_ext_late (seg ex : List Event) (h : ∀ e ∈ ex, 579 ≤ e.pc) :
    w0Words (seg ++ ex) = w0Words seg := by
  obtain ⟨hlo, hhi, hmw, hpw⟩ := w0Words_ext seg ex (fun e he => by have := h e he; omega)
  have hpm : (w0Words (seg ++ ex)).pm = (w0Words seg).pm := by
    simp only [w0Words]
    rw [w0Last_ext _ _ _ _ (fun f hf => by have := h f hf; simp; omega)]
  have hvt : (w0Words (seg ++ ex)).vt = (w0Words seg).vt := by
    simp only [w0Words]
    rw [w0Last_ext _ _ _ _ (fun f hf => by have := h f hf; simp; omega)]
  cases h1 : w0Words (seg ++ ex)
  cases h2 : w0Words seg
  rw [h1, h2] at hlo hhi hmw hpw hpm hvt
  simp only at hlo hhi hmw hpw hpm hvt
  subst hlo hhi hmw hpm hvt
  congr 1
  funext j
  exact hpw j

/-- **The finished block of an event after the vote** (valid rows): the event at index `j` (pc 579
to 1121) of lane `y` with `t` finished blocks before it, at a later prefix `k` with more than `t`
finished blocks, has entry `t` of the finished blocks with the words of its block in progress. -/
theorem w0_ev_block (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) (hnu : ¬ HasUb X) (hw : warp L y < 4) (hv : W0Trace P X y) {j k : Nat}
    {e : Event} (he : X.get (y, j) = some e) (hpc : 579 ≤ e.pc ∧ e.pc < 1122)
    (hk : (w0Fin ((X.tr y).take j)).1.length < (w0Fin ((X.tr y).take k)).1.length) :
    ∃ s, (w0Fin ((X.tr y).take k)).1[(w0Fin ((X.tr y).take j)).1.length]? = some s ∧
      (w0Fin ((X.tr y).take j)).1 =
        (w0Fin ((X.tr y).take k)).1.take (w0Fin ((X.tr y).take j)).1.length ∧
      w0Words s = w0Words (w0Fin ((X.tr y).take j)).2 := by
  have hnE := w0_noEarly hp hX hFw hnu hw
  have hLj : w0Closed ((X.tr y).take j) = (w0Fin ((X.tr y).take j)).1.length :=
    (w0Fin_length (hnE j)).symm
  have hLk : (w0Fin ((X.tr y).take j)).1.length < w0Closed ((X.tr y).take k) := by
    rw [← w0Fin_length (hnE k)]; exact hk
  obtain ⟨Kc, cE, hKcl, hKp1, hLK⟩ := w0_close_idx hLk
  have hKlt : Kc < k := by
    have := (List.getElem?_eq_some_iff.mp hKcl).1
    simp only [List.length_take] at this
    omega
  have hK : X.get (y, Kc) = some cE := by
    rw [List.getElem?_take_of_lt hKlt] at hKcl
    exact hKcl
  rw [List.take_take, Nat.min_eq_left hKlt.le] at hLK
  have hjlt : j < Kc := by
    by_contra hge
    have hnj : Kc ≠ j := fun h => by
      subst h; rw [he] at hK; cases hK; omega
    have hsplit : (X.tr y).take (Kc + 1) = (X.tr y).take Kc ++ [cE] := by
      have : (X.tr y)[Kc]? = some cE := hK
      rw [List.take_add_one, this]; rfl
    have hA1 : w0Closed ((X.tr y).take (Kc + 1)) = w0Closed ((X.tr y).take Kc) + 1 := by
      unfold w0Closed
      rw [hsplit, List.countP_append]
      simp [hKp1, w0ArrSPc]
    have hA2 := w0Closed_mono (l := X.tr y) (show Kc + 1 ≤ j by omega)
    omega
  have hnoc := w0_noClose_between (X := X) (g := y) (k := j) (K := Kc) (by rw [hLK, hLj])
  have hKlen : Kc < (X.tr y).length := (List.getElem?_eq_some_iff.mp hK).1
  obtain ⟨ex, hexE, hfinB, hfinA⟩ := w0_tail hp hX hFw hw (hv.take _) he (by omega) (by omega)
    (lo := 579) (by omega) (fun e' he' hu => by
      have := Wg0.w0_pc_mono hp hX hFw hw (hv.take (j + 1)) (i := j) 1 le_rfl he he' hu
        (by omega)
        (fun q hq ev hev => by
          obtain rfl : q = 0 := by omega
          rw [Nat.add_zero, he] at hev
          cases hev
          omega)
      omega) hjlt hKlen (fun q hq => hnoc q hq.le)
  have hlenE : (w0Fin ((X.tr y).take Kc)).1.length = (w0Fin ((X.tr y).take j)).1.length := by
    rw [hfinA]
  have hblkE := w0Fin_block_of_close hp hX hFw hw hK hKp1 hKlt hnu
  rw [hlenE] at hblkE
  refine ⟨_, hblkE, ?_, ?_⟩
  · rw [← hfinA]
    exact List.prefix_iff_eq_take.mp (w0Fin_take_prefix hp hX hFw hnu hw hKlt.le)
  rw [hfinB, List.append_assoc]
  exact w0Words_ext_late _ _ (fun f hf => by
    rcases List.mem_append.mp hf with h | h
    · rw [List.mem_singleton.mp h]; omega
    · have := (hexE f h).1; omega)

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

end

section

-- domain: valid-rows
public section

/-! # Warpgroup 0 makes no undefined behaviour

`wg0_noUb`: an event fired from a state of warpgroup 0 of a followed lane is no undefined
behaviour, and the machine stops at it only if it is the exit, from the typing of the words the
lanes of warps 0 to 3 read (`W0Payloads`).

The state before the event is a live state of the data machine whose prefix is valid
(`W0Valid.of_payloads`) and holds the words loaded (`w0_upto`); the step into it is strict
(`w0_strict_at`), so the event fires from the template of its site from a strictly good state, and
the template is no fault (`w0_nonub`) when the registers the site's payload reads hold words (the
context of the window, `payAll_of`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.Proof MbarRow

noncomputable section

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution} {g : Nat}

/-- **Warpgroup 0 makes no undefined behaviour.** -/
theorem wg0_noUb (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) (hP : W0Payloads P L X) (k : Nat) (e : Event)
    (he : X.get (g, k) = some e) (ha : AliveIn P L X g k .wg0) :
    (∀ f, e.kind ≠ .ub f) ∧ (StopsAt P L X g k → e.kind = .exit) := by
  obtain ⟨σ, hσ, hr⟩ := aliveIn_iff.mp ha
  cases hr with
  | wg0 d0 n0 =>
  have hg := V5.Frame.lt_of_get hX he
  have hbef := noUbBefore_of_get hX he
  obtain ⟨hw, hC0, hL0⟩ := Wg0.Data.w0_alive_facts hFw hg hbef hσ
  have hTL : ThreadLive P L X g k := ⟨_, hσ⟩
  obtain ⟨hv, hLd⟩ := w0_upto hp hX hFw hw hP hg he hTL k le_rfl
  obtain ⟨st, hstk, hslot, hpre, hI, hPrev, hB⟩ :=
    followW_st hp hX hFw hw he hTL (w0_scale_rd hp) hv k le_rfl
  obtain ⟨d, n, rfl, hdc⟩ : ∃ d n, st = (.inr ⟨.inl .wg0, d⟩, n) ∧ d.c = d0 := by
    have h1 := control_of_data hstk
    rw [hσ] at h1
    obtain ⟨q, nq⟩ := st
    rcases hslot with ⟨b, hb⟩ | ⟨d, hd⟩
    · obtain rfl : q = .inl b := hb
      simp [eraseThread, V5.SiteMachine.eraseSum] at h1
    · obtain rfl : q = .inr ⟨.inl .wg0, d⟩ := hd
      simp [eraseThread, V5.SiteMachine.eraseSum, eraseValuePart, eraseFrag, wg0Erase] at h1
      exact ⟨d, nq, rfl, h1.1.symm⟩
  subst hdc
  obtain ⟨t, o, ins, hgood, hc, hf⟩ := Wg0.Data.w0_strict_at hp hX hFw hw hP hg he hTL hstk
  have hat : (Wg0.Data.sites P L g (warpW L g)).AtD d t := hgood.1
  have hi : (Wg0.Data.sites P L g (warpW L g)).inv d := hgood.2
  have hc' : kernel.code[(Wg0.Data.sites P L g (warpW L g)).pc d]? = some ins := hc
  have hf' : Fires ((Wg0.Data.sites P L g (warpW L g)).pc d)
      (eventTmpl Assumptions.all L g t ins.op) e o := hf
  have hK : Wg0.EvK P L g (warpW L g) d.c e :=
    Wg0.shapeK hp (Wg0.Data.w0_ctl_atD hat) hi hc' hf'
  have hpc : e.pc = d.c.site.pc := EventFrame.fires_source_pc hf'
  have hsink : d.c.site = .sink → eqz64 (pw8 (P.sinkBase.getD 0)) = false := by
    intro hsk
    cases k with
    | zero =>
      have := Wg0.Data.site_zero hstk rfl
      rw [hsk] at this
      cases this
    | succ j =>
      rcases hPrev d rfl j rfl with ⟨hs, -⟩ | ⟨f, c, -, -, hsucc, -⟩
      · rw [hsk] at hs
        cases hs
      · obtain ⟨-, hptr, -⟩ := Wg0.sink_pred hsucc hsk
        exact hptr
  have hs : Wg0.Data.W0State P d.c := Wg0.Data.w0State_of_ref hC0 hL0 hsink
  have htid : tidOf L g < 128 := by
    have h1 := tidOf_eq hp g
    have h2 := tidOf_x_eq hp g
    simp only [warp] at hw
    omega
  have hnu : ∀ f, e.kind ≠ .ub f := by
    intro f hfk
    have hpay : Wg0.Data.PayAll t ins := by
      by_cases hps : Wg0.Data.paySite d.c.site = false
      · exact Wg0.Data.pay_of_free hps hc'
      · have hps' : Wg0.Data.paySite d.c.site = true := by simpa using hps
        obtain ⟨hIW, hOk, hCar, -, hIE, hSk⟩ := hI d rfl
        have hld : W0Loaded ((X.tr g).take k) e.pc := by
          rw [hpc]
          exact Wg0.Data.w0Loaded_of (hLd _ hstk d rfl) hIW hIE
        have hv1 := Wg0.Data.w0_valid_pay hp.scalePos hps' hpc hv hld
        obtain ⟨-, -, -, -, hF0⟩ := hat
        have hF := ((holds_append _ _ _).mp hF0).2
        have hctx : Wg0.Data.WCtx L g P.scale ((X.tr g).take k) d e :=
          ⟨w0_scale_rd hp, hIW, hOk, hCar, hSk, hIE, hpc, hi, hv1, hP g k e hg hw he, hld⟩
        exact Wg0.Data.payAll_of hctx hF hc'
    exact absurd hfk (Wg0.Data.w0_nonub hp ⟨hg, cta_lt hp hg⟩ htid rfl d hs hat hi hc' hf' hpay f)
  refine ⟨hnu, fun hst => ?_⟩
  have h1 := thread_counted_next_dead.mp (next_none_of_stops he hσ hst)
  have h2 : Wg0.Control.succ P L g (warpW L g) d.c e = none := by
    rw [V5.SiteMachine.branch_next_inr] at h1
    exact Option.map_eq_none_iff.mp h1
  refine Wg0.Data.succ_none_exit h2 hK hnu (fun hs x bs hk => ?_)
  have hpl := hP g k e hg hw he
  rcases hs with hs | hs | hs
  · obtain ⟨_, _, -, -, hr⟩ := hpl.sink x bs hk (by rw [hpc, hs]; rfl)
    exact ⟨_, hr⟩
  · exact hpl.length x bs hk (Or.inl (by rw [hpc, hs]; rfl))
  · exact hpl.length x bs hk (Or.inr (by rw [hpc, hs]; rfl))

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

end

section

-- domain: valid-rows
public section

/-! # The low half is loaded before the peer stores

The events before a peer store `k` of a lane (pc `403 + 10 k`) are the stores `k - 1 .. 0`, the
valid-mask read (pc 289), the fence (287), the load wait (286) and the two score loads
(`w0_lo_before_pst`): the low half's load (pc 280 or 283) is in the block in progress, and it is
the block's last such load, so the block's low words are its words. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.Proof MbarRow

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution} {g : Nat}

namespace Wg0
open Wg0.Data

private theorem succOk_vm {c c' : Control.D} (h : succOk c c' = true) (hs : c'.site = .pst 0) :
    c.site = .vm := by
  obtain ⟨s, el, a0, l0, l1, cnt, bi, vs, pv, sl, ps, vt⟩ := c
  obtain ⟨s', el', a0', l0', l1', cnt', bi', vs', pv', sl', ps', vt'⟩ := c'
  dsimp only at h hs ⊢
  subst hs
  cases s <;> simp [succOk] at h ⊢
  all_goals (try (rename_i k'; fin_cases k' <;> simp at h ⊢))

private theorem succOk_tcfb {c c' : Control.D} (h : succOk c c' = true) (hs : c'.site = .vm) :
    c.site = .tcfb := by
  obtain ⟨s, el, a0, l0, l1, cnt, bi, vs, pv, sl, ps, vt⟩ := c
  obtain ⟨s', el', a0', l0', l1', cnt', bi', vs', pv', sl', ps', vt'⟩ := c'
  dsimp only at h hs ⊢
  subst hs
  cases s <;> simp [succOk] at h ⊢
  all_goals (try (rename_i k'; fin_cases k' <;> simp at h ⊢))

private theorem succOk_sldw {c c' : Control.D} (h : succOk c c' = true) (hs : c'.site = .tcfb) :
    c.site = .sldw := by
  obtain ⟨s, el, a0, l0, l1, cnt, bi, vs, pv, sl, ps, vt⟩ := c
  obtain ⟨s', el', a0', l0', l1', cnt', bi', vs', pv', sl', ps', vt'⟩ := c'
  dsimp only at h hs ⊢
  subst hs
  cases s <;> simp [succOk] at h ⊢
  all_goals (try (rename_i k'; fin_cases k' <;> simp at h ⊢))

private theorem succOk_sld1 {c c' : Control.D} (h : succOk c c' = true) (hs : c'.site = .sldw) :
    c.site = .sld false 1 ∨ c.site = .sld true 1 := by
  obtain ⟨s, el, a0, l0, l1, cnt, bi, vs, pv, sl, ps, vt⟩ := c
  obtain ⟨s', el', a0', l0', l1', cnt', bi', vs', pv', sl', ps', vt'⟩ := c'
  dsimp only at h hs ⊢
  subst hs
  cases s <;> simp [succOk] at h ⊢
  all_goals (try (rename_i k'; fin_cases k' <;> simp at h ⊢))

private theorem succOk_sld0t {c c' : Control.D} (h : succOk c c' = true)
    (hs : c'.site = .sld true 1) : c.site = .sld true 0 := by
  obtain ⟨s, el, a0, l0, l1, cnt, bi, vs, pv, sl, ps, vt⟩ := c
  obtain ⟨s', el', a0', l0', l1', cnt', bi', vs', pv', sl', ps', vt'⟩ := c'
  dsimp only at h hs ⊢
  subst hs
  cases s <;> simp [succOk] at h ⊢
  all_goals (try (rename_i k'; fin_cases k' <;> simp at h ⊢))
  all_goals (try simp_all)

/-- **The step into an event, by the sites' successor relation**: the event before an event at a
site `s'` (a pc that names `s'` alone) is at the pc of the site `s` the chain comes from. -/
private theorem w0_prev_gen (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) (hw : warp L g < 4) {j : Nat} {e' : Event}
    (he' : X.get (g, j + 1) = some e') (hub : ∀ u, e'.kind ≠ .ub u) (hge : 103 ≤ e'.pc) {B : Nat}
    (hB : j + 1 ≤ B)
    (hv0 : W0Valid P.scale ((X.tr g).take B)) {s' : Site} {Q : Nat → Prop}
    (hs' : ∀ x : Site, x.pc = e'.pc → x = s') (hin : innerSite s' = true)
    (hne : s' ≠ .bar0 ∧ s' ≠ .ebar0)
    (hsucc : ∀ c c' : Control.D, succOk c c' = true → c'.site = s' → Q c.site.pc) :
    ∃ f, X.get (g, j) = some f ∧ Q f.pc := by
  obtain ⟨f, c, d, hf, hcpc, hs, hsc, hc⟩ := w0_step_into_hub hp hX hFw hw he' hub hge
    (W0Valid.take_le hv0 hB) hs' hin
  refine ⟨f, hf, ?_⟩
  rcases hc with hc | hc
  · rcases Control.succ_arrS hsc hc with h | h <;> rw [hs] at h
    · exact absurd h hne.1
    · exact absurd h hne.2
  · rw [← hcpc]
    exact hsucc c d.c hc hs


private structure SitePcs (x : Site) : Prop where
  vm : x.pc = 289 → x = .vm
  tcfb : x.pc = 287 → x = .tcfb
  sldw : x.pc = 286 → x = .sldw
  sld1 : x.pc = 285 → x = .sld true 1
  pst0 : x.pc = 403 → x = .pst 0

private theorem site_pcs (x : Site) : SitePcs x := by
  cases x
  all_goals repeat' (rename_i y; fin_cases y)
  all_goals exact ⟨by decide, by decide, by decide, by decide, by decide⟩

/-- **The chain back from the first peer store**: the events before it are the valid-mask read
(pc 289), the fence (287), the load wait (286) and the score loads, the second the low half's
(pc 280, arm 0) or the first (pc 283, arm 1). -/
private theorem back_chain (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) (hw : warp L g < 4)
    {B j0 : Nat} (hv0 : W0Valid P.scale ((X.tr g).take B)) (hB : j0 ≤ B) {f0 : Event}
    (hf0 : X.get (g, j0) = some f0) (hu0 : ∀ u, f0.kind ≠ .ub u) (hpc0 : f0.pc = 403) :
    ∃ i f, i < j0 ∧ X.get (g, i) = some f ∧ (f.pc = 280 ∨ f.pc = 283) ∧
      ∀ q, i < q → q < j0 → ∃ f', X.get (g, q) = some f' ∧ 283 < f'.pc ∧ f'.pc < 403 := by
  have hnf : ∀ {j : Nat} {f : Event}, X.get (g, j) = some f → (∀ u, f.kind ≠ .ub u) →
      103 ≤ f.pc → f.pc < 1842 → ∃ j', j = j' + 1 := fun {j f} hf hu h1 h2 => by
    cases j with
    | zero => exact (w0_not_first hp hX hFw hf hu ⟨h1, h2⟩).elim
    | succ j' => exact ⟨j', rfl⟩
  obtain ⟨j1, rfl⟩ := hnf hf0 hu0 (by omega) (by omega)
  have hal := noUbBefore_of_get hX hf0
  obtain ⟨f1, hf1, hp1⟩ := Wg0.w0_prev_gen hp hX hFw hw hf0 hu0 (by omega) (by omega) hv0
    (s' := .pst 0) (Q := (· = 289)) (fun x hx => (site_pcs x).pst0 (by omega)) (by decide)
    (by decide) (fun c c' h hs => by rw [Wg0.succOk_vm h hs]; rfl)
  have hu1 : ∀ u, f1.kind ≠ .ub u := hal.ne (Nat.lt_succ_self _) hf1
  obtain ⟨j2, rfl⟩ := hnf hf1 hu1 (by omega) (by omega)
  obtain ⟨f2, hf2, hp2⟩ := Wg0.w0_prev_gen hp hX hFw hw hf1 hu1 (by omega) (by omega) hv0
    (s' := .vm) (Q := (· = 287)) (fun x hx => (site_pcs x).vm (by omega)) (by decide)
    (by decide) (fun c c' h hs => by rw [Wg0.succOk_tcfb h hs]; rfl)
  have hu2 : ∀ u, f2.kind ≠ .ub u := hal.ne (by omega) hf2
  obtain ⟨j3, rfl⟩ := hnf hf2 hu2 (by omega) (by omega)
  obtain ⟨f3, hf3, hp3⟩ := Wg0.w0_prev_gen hp hX hFw hw hf2 hu2 (by omega) (by omega) hv0
    (s' := .tcfb) (Q := (· = 286)) (fun x hx => (site_pcs x).tcfb (by omega)) (by decide)
    (by decide) (fun c c' h hs => by rw [Wg0.succOk_sldw h hs]; rfl)
  have hu3 : ∀ u, f3.kind ≠ .ub u := hal.ne (by omega) hf3
  obtain ⟨j4, rfl⟩ := hnf hf3 hu3 (by omega) (by omega)
  obtain ⟨f4, hf4, hp4⟩ := Wg0.w0_prev_gen hp hX hFw hw hf3 hu3 (by omega) (by omega) hv0
    (s' := .sldw) (Q := fun p => p = 280 ∨ p = 285) (fun x hx => (site_pcs x).sldw (by omega))
    (by decide) (by decide) (fun c c' h hs => by
      rcases Wg0.succOk_sld1 h hs with h | h <;> rw [h] <;> simp [Wg0.Site.pc])
  rcases hp4 with hp4 | hp4
  · refine ⟨j4, f4, by omega, hf4, .inl hp4, fun q h1 h2 => ?_⟩
    have : q = j4 + 1 ∨ q = j4 + 2 ∨ q = j4 + 3 := by omega
    rcases this with rfl | rfl | rfl
    · exact ⟨f3, hf3, by omega, by omega⟩
    · exact ⟨f2, hf2, by omega, by omega⟩
    · exact ⟨f1, hf1, by omega, by omega⟩
  · have hu4 : ∀ u, f4.kind ≠ .ub u := hal.ne (by omega) hf4
    obtain ⟨j5, rfl⟩ := hnf hf4 hu4 (by omega) (by omega)
    obtain ⟨f5, hf5, hp5⟩ := Wg0.w0_prev_gen hp hX hFw hw hf4 hu4 (by omega) (by omega) hv0
      (s' := .sld true 1) (Q := (· = 283)) (fun x hx => (site_pcs x).sld1 (by omega))
      (by decide) (by decide) (fun c c' h hs => by rw [Wg0.succOk_sld0t h hs]; rfl)
    refine ⟨j5, f5, by omega, hf5, .inr hp5, fun q h1 h2 => ?_⟩
    have : q = j5 + 1 ∨ q = j5 + 2 ∨ q = j5 + 3 ∨ q = j5 + 4 := by omega
    rcases this with rfl | rfl | rfl | rfl
    · exact ⟨f4, hf4, by omega, by omega⟩
    · exact ⟨f3, hf3, by omega, by omega⟩
    · exact ⟨f2, hf2, by omega, by omega⟩
    · exact ⟨f1, hf1, by omega, by omega⟩

/-- **The chain of stores back to the first**: the store `k0` is `k0` events after the store 0,
all the events between at pcs 403 to 473. -/
private theorem pst_chain (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) (hw : warp L g < 4) {B : Nat}
    (hv0 : W0Valid P.scale ((X.tr g).take B)) :
    ∀ k0, k0 < 8 → ∀ {j : Nat} {e : Event}, j ≤ B → X.get (g, j) = some e →
      (∀ u, e.kind ≠ .ub u) → e.pc = 403 + 10 * k0 →
      ∃ j0 f0, j0 + k0 = j ∧ X.get (g, j0) = some f0 ∧ f0.pc = 403 ∧
        ∀ q, j0 ≤ q → q ≤ j → ∃ f, X.get (g, q) = some f ∧ 403 ≤ f.pc ∧ f.pc ≤ 473 := by
  intro k0
  induction k0 with
  | zero =>
    intro _ j e _ he _ hpc
    exact ⟨j, e, rfl, he, hpc, fun q h1 h2 => ⟨e, by obtain rfl : q = j := by omega
                                                     exact he, by omega, by omega⟩⟩
  | succ k ih =>
    intro hk j e hjB he hu hpc
    have hnf : ∃ j', j = j' + 1 := by
      cases j with
      | zero => exact (w0_not_first hp hX hFw he hu ⟨by omega, by omega⟩).elim
      | succ j' => exact ⟨j', rfl⟩
    obtain ⟨j', rfl⟩ := hnf
    obtain ⟨f, hf, hpf⟩ := w0_prev_pst hp hX hFw hw (by omega) he hu hpc
      (W0Valid.take_le hv0 (by omega))
    obtain ⟨j0, f0, h1, h2, h3, h4⟩ := ih (by omega) (by omega) hf
      ((noUbBefore_of_get hX he).ne (Nat.lt_succ_self _) hf) hpf
    refine ⟨j0, f0, by omega, h2, h3, fun q hq1 hq2 => ?_⟩
    by_cases hq : q = j' + 1
    · subst hq
      exact ⟨e, he, by omega, by omega⟩
    · exact h4 q hq1 (by omega)

end Wg0

/-- Events after a cut: the block in progress of an extended list. -/
theorem w0Scan_snd_extend (l ex : List Event) (h : ∀ e ∈ ex, e.pc ≠ w0ArrSPc) :
    (w0Scan (l ++ ex)).2 = (w0Scan l).2 ++ ex := by
  induction ex using List.reverseRecOn with
  | nil => simp
  | append_singleton ex e ih =>
    rw [← List.append_assoc, w0Scan_snoc]
    have h1 : e.pc ≠ w0ArrSPc := h e (by simp)
    simp only [h1, ite_false]
    rw [ih (fun x hx => h x (by simp [hx])), List.append_assoc]

/-- The last event at pcs of a list with a tail of other pcs. -/
theorem w0Last_append_other {α : Type} (f : Event → Option α) (pcs : List Nat) (seg ex : List Event)
    (h : ∀ e ∈ ex, e.pc ∉ pcs) : w0Last f pcs (seg ++ ex) = w0Last f pcs seg := by
  induction ex using List.reverseRecOn with
  | nil => simp
  | append_singleton ex e ih =>
    rw [← List.append_assoc, Wg0.Data.w0Last_snoc]
    simp only [h e (by simp), ite_false]
    exact ih (fun x hx => h x (by simp [hx]))

/-- **The closed blocks of two prefixes agree** when no event between them closes a block. -/
theorem w0Closed_take_between {i j : Nat} (hij : i ≤ j)
    (h : ∀ q, i ≤ q → q < j → ∃ f, (X.tr g)[q]? = some f ∧ f.pc ≠ w0ArrSPc) :
    w0Closed ((X.tr g).take i) = w0Closed ((X.tr g).take j) := by
  induction j, hij using Nat.le_induction with
  | base => rfl
  | succ j hij ih =>
    obtain ⟨f, hf, hne⟩ := h j hij (by omega)
    rw [ih (fun q h1 h2 => h q h1 (by omega)), List.take_add_one, hf]
    unfold w0Closed
    simp [List.countP_append, hne]

/-- **The low half is loaded before a peer store**: the store `k0` (pc `403 + 10 k0`) at index
`j` has before it, in its block, the low half's load (pc 280 or 283) at index `i`, and the
block's low words at the store are its words. -/
theorem w0_lo_before_pst (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) (hw : warp L g < 4)
    {j k0 : Nat} {e : Event} (hv0 : W0Valid P.scale ((X.tr g).take j)) (hk0 : k0 < 8)
    (he : X.get (g, j) = some e) (hub : ∀ u, e.kind ≠ .ub u)
    (hpc : e.pc = 403 + 10 * k0) :
    ∃ i a vals sh pc', i < j ∧ X.get (g, i) = some ⟨pc', .tc (.ld a vals sh)⟩ ∧
      (pc' = 280 ∨ pc' = 283) ∧ w0Closed ((X.tr g).take i) = w0Closed ((X.tr g).take j) ∧
      (w0Words (w0Fin ((X.tr g).take j)).2).lo = vals := by
  obtain ⟨j0, f0, hj0, hf0, hp0, hch⟩ := Wg0.pst_chain hp hX hFw hw hv0 k0 hk0 le_rfl he hub hpc
  have hal := noUbBefore_of_get hX he
  have hu0 : ∀ u, f0.kind ≠ .ub u := by
    by_cases hjj : j0 = j
    · subst hjj
      obtain rfl := Option.some.inj (hf0.symm.trans he)
      exact hub
    · exact hal.ne (by omega) hf0
  obtain ⟨i, f, hi0, hfi, hlo, hmid⟩ := Wg0.back_chain hp hX hFw hw hv0 (by omega) hf0 hu0 hp0
  obtain ⟨a, vals, hkind, -, -⟩ := wg0_sldKind hp hX hFw hfi (hal.ne (by omega) hfi) (by omega)
  obtain ⟨pc', kd⟩ := f
  simp only at hkind hlo
  subst hkind
  have hij : i < j := by omega
  have hmid' : ∀ q, i < q → q < j → ∃ f', X.get (g, q) = some f' ∧ 283 < f'.pc ∧ f'.pc < 1122 := by
    intro q h1 h2
    by_cases hq : q < j0
    · obtain ⟨f', hf', h3, h4⟩ := hmid q h1 hq
      exact ⟨f', hf', h3, by omega⟩
    · obtain ⟨f', hf', h3, h4⟩ := hch q (by omega) (by omega)
      exact ⟨f', hf', by omega, by omega⟩
  have hnc : ∀ q, i ≤ q → q < j → ∃ f', (X.tr g)[q]? = some f' ∧ f'.pc ≠ w0ArrSPc := by
    intro q h1 h2
    by_cases hq : q = i
    · subst hq
      exact ⟨_, hfi, by simp only [w0ArrSPc]; omega⟩
    · obtain ⟨f', hf', h3, h4⟩ := hmid' q (by omega) h2
      exact ⟨f', hf', by simp only [w0ArrSPc]; omega⟩
  refine ⟨i, a, vals, .s32x32b, pc', hij, hfi, hlo, w0Closed_take_between hij.le hnc, ?_⟩
  rw [w0Fin_snd]
  have hfi' : (X.tr g)[i]? = some ⟨pc', .tc (.ld a vals .s32x32b)⟩ := hfi
  have hil : i < (X.tr g).length := (List.getElem?_eq_some_iff.mp hfi').1
  have hl : i < ((X.tr g).take j).length := by
    simp only [List.length_take]; omega
  have hsplit : (X.tr g).take j = (X.tr g).take i ++ ((X.tr g).take j).drop i := by
    conv_lhs => rw [← List.take_append_drop i ((X.tr g).take j), List.take_take,
      Nat.min_eq_left hij.le]
  have hel : ((X.tr g).take j)[i] = ⟨pc', .tc (.ld a vals .s32x32b)⟩ := by
    have := hfi'
    rw [List.getElem?_eq_getElem hil] at this
    simp only [List.getElem_take]
    exact Option.some.inj this
  have hdrop : ((X.tr g).take j).drop i =
      ⟨pc', .tc (.ld a vals .s32x32b)⟩ :: ((X.tr g).take j).drop (i + 1) := by
    rw [List.drop_eq_getElem_cons hl, hel]
  have hrest : ∀ e' ∈ ((X.tr g).take j).drop (i + 1), e'.pc ≠ w0ArrSPc ∧ 283 < e'.pc := by
    intro e' he'
    obtain ⟨n, hn, rfl⟩ := List.getElem_of_mem he'
    simp only [List.getElem_drop, List.getElem_take] at *
    have hn' : i + 1 + n < j := by simp only [List.length_drop, List.length_take] at hn; omega
    obtain ⟨f', hf', h3, h4⟩ := hmid' (i + 1 + n) (by omega) hn'
    have hf'' : (X.tr g)[i + 1 + n]? = some f' := hf'
    have : f' = (X.tr g)[i + 1 + n]'(List.getElem?_eq_some_iff.mp hf'').1 := by
      rw [List.getElem?_eq_getElem (List.getElem?_eq_some_iff.mp hf'').1] at hf''
      exact (Option.some.inj hf'').symm
    rw [← this]
    exact ⟨by simp only [w0ArrSPc]; omega, h3⟩
  have hall : ∀ e' ∈ ((X.tr g).take j).drop i, e'.pc ≠ w0ArrSPc := by
    intro e' he'
    rw [hdrop] at he'
    rcases List.mem_cons.mp he' with rfl | h
    · simp only [w0ArrSPc]; omega
    · exact (hrest e' h).1
  rw [hsplit, w0Scan_snd_extend _ _ hall, hdrop]
  rw [← List.singleton_append, ← List.append_assoc]
  unfold w0Words
  simp only
  rw [w0Last_append_other _ _ _ _ (fun e' he' => by
    have := (hrest e' he').2
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    omega), Wg0.Data.w0Last_snoc]
  rcases hlo with rfl | rfl <;> simp [w0TcVals]

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

end

section

-- domain: consistent
public section

/-! # A load of warpgroup 0 is waited for

A tensor load of warpgroup 0 (`tcgen05.ld`) is followed, with no other event of the lane between,
by its `tcgen05.wait::ld`: the machine steps from `sld arm 1`, `rld c` and `old c` to the
site of the wait, and from `sld arm 0` to `sld arm 1` (`wg0_ldNext`). So a lane with a later
event that is a barrier event has a wait between the load and that event (`wg0_ldWait`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.Proof MbarRow

noncomputable section

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution}

/-- A site whose event is a Tensor Memory load is a load site. -/
private theorem ld_site {g : Nat} {w : BitVec 64} {d : Wg0.Control.D} {e : Event} {a : Nat}
    {vals : List Value} {sh : TcShape} (h : Wg0.EvK P L g w d e)
    (hk : e.kind = .tc (.ld a vals sh)) :
    (∃ a0 k, d.site = .sld a0 k) ∨ (∃ c, d.site = .rld c) ∨ ∃ c, d.site = .old c := by
  obtain ⟨site, el, a0, l0, l1, cnt, bi, vs, pv, sl, ps, vt⟩ := d
  cases site <;> simp [Wg0.EvK, Wg0.PollEv, Wg0.ArrEv, GWrAt, RdAt, WrAt, GenWrAt, Wg0.NcEv,
    Wg0.TcLdEv, Wg0.TcStEv, hk] at h ⊢

section
variable (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X) (hFw : Follow P L X)
include hp hX hFw

/-- The state after a load of warpgroup 0 is the one of the successor site. -/
private theorem ld_succ {h k pc a : Nat} {vals : List Value} {sh : TcShape} {f' : Event}
    (hld : X.get (h, k) = some ⟨pc, .tc (.ld a vals sh)⟩) (hat : MbarRow.Wg0At L h pc)
    (hf' : X.get (h, k + 1) = some f') (hu' : ∀ fl, f'.kind ≠ .ub fl) :
    ∃ d s', Wg0.Ev P L h (warpW L h) d ⟨pc, .tc (.ld a vals sh)⟩ ∧
      Wg0.Ev P L h (warpW L h) { d with site := s' } f' ∧
      ((∃ a0, d.site = .sld a0 0 ∧ s' = .sld a0 1) ∨
        ((∀ a0, d.site ≠ .sld a0 0) ∧ (s' = .sldw ∨ ∃ c, s' = .rldw c ∨ s' = .oldw c))) := by
  have hub : ∀ fl, (⟨pc, .tc (.ld a vals sh)⟩ : Event).kind ≠ .ub fl := fun _ h => by cases h
  obtain ⟨σ, hσ, hJ, hi, hev, hpc⟩ := ev_at hp hX hFw hld hub
  obtain ⟨d, n, rfl, -, hE, -⟩ := wg0_state hJ hi hev hpc ⟨hat.2.1, hat.2.2⟩
  have hk := hE.2
  obtain ⟨s', hn, hcase⟩ : ∃ s', Wg0.Control.succ P L h (warpW L h) d ⟨pc, .tc (.ld a vals sh)⟩ =
      some (some { d with site := s' }) ∧
      ((∃ a0, d.site = .sld a0 0 ∧ s' = .sld a0 1) ∨
        ((∀ a0, d.site ≠ .sld a0 0) ∧ (s' = .sldw ∨ ∃ c, s' = .rldw c ∨ s' = .oldw c))) := by
    rcases ld_site hk rfl with ⟨a0, k0, hs⟩ | ⟨c, hs⟩ | ⟨c, hs⟩
    · fin_cases k0
      · exact ⟨.sld a0 1, by simp [Wg0.Control.succ, hs, Wg0.Control.tcLoad], .inl ⟨a0, hs, rfl⟩⟩
      · exact ⟨.sldw, by simp [Wg0.Control.succ, hs, Wg0.Control.tcLoad],
          .inr ⟨fun a1 h1 => by rw [hs] at h1; simp at h1, .inl rfl⟩⟩
    · exact ⟨.rldw c, by simp [Wg0.Control.succ, hs, Wg0.Control.tcLoad],
        .inr ⟨fun a1 h1 => by rw [hs] at h1; simp at h1, .inr ⟨c, .inl rfl⟩⟩⟩
    · exact ⟨.oldw c, by simp [Wg0.Control.succ, hs, Wg0.Control.tcLoad],
        .inr ⟨fun a1 h1 => by rw [hs] at h1; simp at h1, .inr ⟨c, .inr rfl⟩⟩⟩
  have hσ' : threadStateAt P L X h (k + 1) =
      some (some (.inr ⟨.inl .wg0, { d with site := s' }⟩,
        V5.SiteMachine.bump cls n ⟨pc, .tc (.ld a vals sh)⟩)) := by
    have hn' : (frag P L h .wg0).next d ⟨pc, .tc (.ld a vals sh)⟩ =
        some (some { d with site := s' }) := hn
    rw [threadState_succ (P := P) (L := L) hld, hσ]
    show (thread P L h).next _ _ = _
    rw [next_frag, hn']
    rfl
  obtain ⟨σ', hσ'', hJ', hi', hev', hpc'⟩ := ev_at hp hX hFw hf' hu'
  rw [hσ'] at hσ''
  obtain rfl := Option.some.inj (Option.some.inj hσ'')
  have hr : 103 ≤ f'.pc ∧ f'.pc < 1842 := by
    rw [hpc']
    show 103 ≤ s'.pc ∧ s'.pc < 1842
    rcases hcase with ⟨a0, -, rfl⟩ | ⟨-, rfl | ⟨c, rfl | rfl⟩⟩
    · cases a0 <;> simp [Wg0.Site.pc]
    · simp [Wg0.Site.pc]
    all_goals fin_cases c <;> simp [Wg0.Site.pc]
  obtain ⟨d', n', ⟨⟩, -, hE', -⟩ := wg0_state hJ' hi' hev' hpc' hr
  exact ⟨d, s', hE, hE', hcase⟩

theorem wg0_ldNext {h k pc a : Nat} {vals : List Value} {sh : TcShape} {f' : Event}
    (hld : X.get (h, k) = some ⟨pc, .tc (.ld a vals sh)⟩) (hat : MbarRow.Wg0At L h pc)
    (hf' : X.get (h, k + 1) = some f') (hu' : ∀ fl, f'.kind ≠ .ub fl) :
    ((pc = 278 ∨ pc = 283) ∧ ∃ a' vals' sh', f' = ⟨pc + 2, .tc (.ld a' vals' sh')⟩) ∨
      ((pc ≠ 278 ∧ pc ≠ 283) ∧ ∃ pc', f' = ⟨pc', .tc .waitLd⟩) := by
  obtain ⟨d, s', hE, hE', hcase⟩ := ld_succ hp hX hFw hld hat hf' hu'
  obtain ⟨hpd, hk⟩ := hE
  obtain ⟨hpf, hk'⟩ := hE'
  rcases hcase with ⟨a0, hs, rfl⟩ | ⟨hns, hs'⟩
  · left
    rw [hs] at hpd
    simp only [Wg0.EvK, Wg0.TcLdEv] at hk'
    obtain ⟨vals', hv⟩ | ⟨fl, hv⟩ := hk'
    · refine ⟨?_, 432, vals', .s32x32b, ?_⟩
      · cases a0 <;> simp [Wg0.Site.pc] at hpd <;> omega
      · obtain ⟨pc', kd⟩ := f'
        simp only at hv hpf
        subst hv
        rw [hpf]
        cases a0 <;> simp [Wg0.Site.pc] at hpd <;> subst hpd <;> rfl
    · exact absurd hv (hu' fl)
  · right
    refine ⟨?_, ?_⟩
    · rcases ld_site hk rfl with ⟨a1, k1, hs⟩ | ⟨c, hs⟩ | ⟨c, hs⟩ <;> rw [hs] at hpd
      · fin_cases k1
        · exact absurd hs (hns a1)
        · cases a1 <;> simp [Wg0.Site.pc] at hpd <;> omega
      · fin_cases c <;> simp [Wg0.Site.pc] at hpd <;> omega
      · fin_cases c <;> simp [Wg0.Site.pc] at hpd <;> omega
    · obtain ⟨pc', kd⟩ := f'
      refine ⟨pc', ?_⟩
      simp only [Wg0.EvK] at hk'
      rcases hs' with rfl | ⟨c, rfl | rfl⟩ <;> simp only at hk' <;> rw [hk']

omit hp hFw in
/-- The event after another event before a later event of the lane is no undefined behaviour,
if the later event is none. -/
private theorem next_ev {h j e : Nat} {f : Event}
    (hf : X.get (h, e) = some f) (hu : ∀ fl, f.kind ≠ .ub fl) (hj : j < e) :
    ∃ f', X.get (h, j + 1) = some f' ∧ ∀ fl, f'.kind ≠ .ub fl := by
  have hlen : e < (X.tr h).length := (List.getElem?_eq_some_iff.mp hf).1
  obtain ⟨f', hf'⟩ : ∃ f', X.get (h, j + 1) = some f' :=
    ⟨_, List.getElem?_eq_getElem (l := X.tr h) (by omega)⟩
  refine ⟨f', hf', fun fl hfl => ?_⟩
  obtain ⟨pc'', kd⟩ := f'
  simp only at hfl
  subst hfl
  have hle := ubLast hX hf' hf
  obtain rfl : e = j + 1 := by omega
  rw [hf] at hf'
  cases hf'
  exact hu fl rfl

/-- **A load of warpgroup 0 is waited for** before any later event of the lane that is neither
undefined behaviour nor a `tcgen05` event: its `tcgen05.wait::ld` lies between them. -/
theorem wg0_ldWaitAt {h k e pc a : Nat} {vals : List Value} {sh : TcShape} {f : Event}
    (hld : X.get (h, k) = some ⟨pc, .tc (.ld a vals sh)⟩) (hat : MbarRow.Wg0At L h pc)
    (hf : X.get (h, e) = some f) (hu : ∀ fl, f.kind ≠ .ub fl) (hnt : ∀ c, f.kind ≠ .tc c)
    (hke : k < e) :
    ∃ w pc', k < w ∧ w < e ∧ X.get (h, w) = some ⟨pc', .tc .waitLd⟩ := by
  obtain ⟨f', hf', hu'⟩ := next_ev hX hf hu hke
  rcases wg0_ldNext hp hX hFw hld hat hf' hu' with
    ⟨hpc, a', vals', sh', rfl⟩ | ⟨-, pc', rfl⟩
  · have hk1 : k + 1 < e := by
      rcases Nat.lt_or_ge (k + 1) e with h1 | h1
      · exact h1
      · obtain rfl : e = k + 1 := by omega
        rw [hf'] at hf
        cases hf
        exact (hnt _ rfl).elim
    obtain ⟨f'', hf'', hu''⟩ := next_ev hX hf hu hk1
    have hat' : MbarRow.Wg0At L h (pc + 2) := by
      obtain ⟨hw, h1, h2⟩ := hat
      refine ⟨hw, ?_, ?_⟩ <;> omega
    rcases wg0_ldNext hp hX hFw hf' hat' hf'' hu'' with ⟨hpc2, -⟩ | ⟨-, pc'', rfl⟩
    · omega
    · refine ⟨k + 2, pc'', by omega, ?_, hf''⟩
      rcases Nat.lt_or_ge (k + 2) e with h1 | h1
      · exact h1
      · obtain rfl : e = k + 2 := by omega
        rw [hf''] at hf
        cases hf
        exact (hnt _ rfl).elim
  · refine ⟨k + 1, pc', by omega, ?_, hf'⟩
    rcases Nat.lt_or_ge (k + 1) e with h1 | h1
    · exact h1
    · obtain rfl : e = k + 1 := by omega
      rw [hf'] at hf
      cases hf
      exact (hnt _ rfl).elim

/-- **A load of warpgroup 0 is waited for** before a later barrier event of the lane: its
`tcgen05.wait::ld` lies between them. -/
theorem wg0_ldWait {h k e pc a id : Nat} {vals : List Value} {sh : TcShape} {f : Event}
    {cnt : Option Nat} {md : BarMode}
    (hld : X.get (h, k) = some ⟨pc, .tc (.ld a vals sh)⟩) (hat : MbarRow.Wg0At L h pc)
    (hf : X.get (h, e) = some f) (hb : f.kind = .bar id cnt md) (hke : k < e) :
    ∃ w pc', k < w ∧ w < e ∧ X.get (h, w) = some ⟨pc', .tc .waitLd⟩ :=
  wg0_ldWaitAt hp hX hFw hld hat hf (fun _ h => by rw [hb] at h; cases h)
    (fun _ h => by rw [hb] at h; cases h) hke


/-- **The block of a load of the loop**: a load of warpgroup 0 at a score or rescale site of
block `r` has polled `qkDone j` once per use among blocks `0 … r` and arrived on `soReady j`
once per use among blocks `0 … r - 1`; a rescale load (a column below 400) is of a block `r ≥ 1`
(the rescale arm runs only past the first block, `ArmOk`); any other load is an output load, after
the lane's poll of `svDone` at pc 1184. -/
theorem wg0_ldPlace {h k pc a : Nat} {vals : List Value} {sh : TcShape}
    (he : X.get (h, k) = some ⟨pc, .tc (.ld a vals sh)⟩) (hat : MbarRow.Wg0At L h pc) :
    (∃ r, (a < 400 → 1 ≤ r) ∧ (400 ≤ a → vals.length = 32) ∧ ∀ j : Fin 2,
      okPolls (mbarLoc L (h / L.block) (.qkDone j)) ((X.tr h).take k) = ringUses 2 j (r + 1) ∧
      arrivals (mbarLoc L (h / L.block) (.soReady j)) ((X.tr h).take k) = ringUses 2 j r) ∨
    a < 400 ∧ ∃ jw p, jw < k ∧ X.get (h, jw) = some ⟨1184, .wait (mbarLoc L (h / L.block)
      (.svDone (slot2 (blocksOf P L (h / L.block) - 1)))) p true true .cta⟩ := by
  obtain ⟨hw, hlo, hhi⟩ := hat
  have hub : ∀ f, (⟨pc, .tc (.ld a vals sh)⟩ : Event).kind ≠ .ub f := fun _ h => by cases h
  obtain ⟨σ, hσ, hJ, hi, hev, hpc⟩ := ev_at hp hX hFw he hub
  obtain ⟨d, n, rfl, hRn, ⟨hpd, hk⟩, -⟩ := wg0_state hJ hi hev hpc ⟨hlo, hhi⟩
  have hR := hRn (state_ub hX hσ he)
  rw [show (fun c => n (.wg0 c)) = fun c => ((X.tr h).take k).countP (Wg0.cls c) from
    funext fun c => state_count hσ (.wg0 c)] at hR
  obtain ⟨-, -, -, hA⟩ := w0_tc hp hX hFw hw (V5.Frame.lt_of_get hX he) k
    (noUbBefore_of_get hX he) _ hσ
  obtain ⟨hc, -⟩ := hR (wg0_take_noUb hX he)
  rcases ld_site hk rfl with ⟨a0, k0, hs⟩ | ⟨c, hs⟩ | ⟨c, hs⟩
  · left
    simp only [Wg0.RefCore, hs, Wg0.Site.reg, Wg0.Site.idx, Wg0.RefAt] at hc
    obtain ⟨r, -, hq, ha⟩ := hc
    dsimp only at hq ha
    have hlt : ¬ a < 400 := by
      have := hk
      simp only [hs, Wg0.EvK, Wg0.TcLdEv] at this
      rcases this with ⟨vs, hv⟩ | ⟨f, hf⟩
      · simp only [Kind.tc.injEq, TcKind.ld.injEq] at hv
        omega
      · exact absurd hf (hub f)
    refine ⟨r, fun h' => absurd h' hlt, fun _ => ?_, fun j => ⟨?_, ?_⟩⟩
    · refine scoreLdLen hp hX he rfl ?_
      rw [hpd, hs]
      cases a0 <;> fin_cases k0 <;> simp [Wg0.Site.pc]
    · rw [show mbarLoc L (h / L.block) (.qkDone j) = loc L h (.qkDone j) from rfl,
        wg0_okPolls hp hX hFw hw, hq, Wg0.acq_qk hp]
      have := j.isLt
      unfold Wg0.use Wg0.ind ringUses
      split_ifs <;> omega
    · rw [show mbarLoc L (h / L.block) (.soReady j) = loc L h (.soReady j) from rfl,
        wg0_arrivals hp hX hFw hw, ha, Wg0.arr_so hp]
  · left
    simp only [Wg0.RefCore, hs, Wg0.Site.reg, Wg0.Site.idx, Wg0.RefAt] at hc
    obtain ⟨r, ⟨-, hRo, hrR, hbi, -⟩, hq, ha⟩ := hc
    dsimp only at hq ha
    have hlt : ¬ 400 ≤ a := by
      have := hk
      simp only [hs, Wg0.EvK, Wg0.TcLdEv] at this
      rcases this with ⟨vs, hv⟩ | ⟨f, hf⟩
      · simp only [Kind.tc.injEq, TcKind.ld.injEq] at hv
        have := c.isLt
        omega
      · exact absurd hf (hub f)
    refine ⟨r, fun _ => ?_, fun h' => absurd h' hlt, fun j => ⟨?_, ?_⟩⟩
    · have hv := hA (by rw [hs]; rfl)
      simp only [Wg0.armV, Wg0.Control.D.words] at hv hbi hRo hrR
      by_contra h0
      obtain rfl : r = 0 := by omega
      rw [hbi, scmpi_eq_b_W (n := 1) (by omega) (by omega) (by omega)] at hv
      simp at hv
    · rw [show mbarLoc L (h / L.block) (.qkDone j) = loc L h (.qkDone j) from rfl,
        wg0_okPolls hp hX hFw hw, hq, Wg0.acq_qk hp]
      have := j.isLt
      unfold Wg0.use Wg0.ind ringUses
      split_ifs <;> omega
    · rw [show mbarLoc L (h / L.block) (.soReady j) = loc L h (.soReady j) from rfl,
        wg0_arrivals hp hX hFw hw, ha, Wg0.arr_so hp]
  · right
    have hpc : d.site.pc = pc := hpd.symm
    rw [hs] at hpc
    refine ⟨?_, wg0_old_poll hp hX hFw hw he ⟨c.val, c.isLt, by
      rw [← hpc]; simp only [Wg0.Site.pc]⟩ ⟨hlo, hhi⟩⟩
    have := hk
    simp only [hs, Wg0.EvK, Wg0.TcLdEv] at this
    rcases this with ⟨vs, hv⟩ | ⟨f, hf⟩
    · simp only [Kind.tc.injEq, TcKind.ld.injEq] at hv
      have := c.isLt
      omega
    · exact absurd hf (hub f)

/-- **The block of a rescale load**: the load of chunk `c` of a lane of warpgroup 0 is of a block
`r ≥ 1`, with the polls of `qkDone j` and the arrivals on `soReady j` of `wg0_ldPlace`. -/
theorem wg0_rldPlace (c : Fin 4) {h k a : Nat} {vals : List Value} {sh : TcShape}
    (he : X.get (h, k) = some ⟨[716, 817, 918, 1019].getD c.val 0, .tc (.ld a vals sh)⟩)
    (hw : MbarRow.warp L h < 4) :
    ∃ r, 1 ≤ r ∧ ∀ j : Fin 2,
      okPolls (mbarLoc L (h / L.block) (.qkDone j)) ((X.tr h).take k) = ringUses 2 j (r + 1) ∧
      arrivals (mbarLoc L (h / L.block) (.soReady j)) ((X.tr h).take k) = ringUses 2 j r := by
  have hrng : ∀ c : Fin 4, 103 ≤ [716, 817, 918, 1019].getD c.val 0 ∧
      [716, 817, 918, 1019].getD c.val 0 < 1842 := by decide
  have hat : MbarRow.Wg0At L h ([716, 817, 918, 1019].getD c.val 0) :=
    ⟨hw, (hrng c).1, (hrng c).2⟩
  obtain ⟨hw, hlo, hhi⟩ := hat
  have hub : ∀ f, (⟨[716, 817, 918, 1019].getD c.val 0, .tc (.ld a vals sh)⟩ : Event).kind ≠
      .ub f := fun _ h => by cases h
  obtain ⟨σ, hσ, hJ, hi, hev, hpc⟩ := ev_at hp hX hFw he hub
  obtain ⟨d, n, rfl, hRn, ⟨hpd, hk⟩, -⟩ := wg0_state hJ hi hev hpc ⟨hlo, hhi⟩
  have hR := hRn (state_ub hX hσ he)
  rw [show (fun c => n (.wg0 c)) = fun c => ((X.tr h).take k).countP (Wg0.cls c) from
    funext fun c => state_count hσ (.wg0 c)] at hR
  obtain ⟨-, -, -, hA⟩ := w0_tc hp hX hFw hw (V5.Frame.lt_of_get hX he) k
    (noUbBefore_of_get hX he) _ hσ
  obtain ⟨hc, -⟩ := hR (wg0_take_noUb hX he)
  rcases ld_site hk rfl with ⟨a0, k0, hs⟩ | ⟨c', hs⟩ | ⟨c', hs⟩
  · exfalso
    rw [hs] at hpd
    cases a0 <;> fin_cases k0 <;> fin_cases c <;> simp [Wg0.Site.pc] at hpd
  · simp only [Wg0.RefCore, hs, Wg0.Site.reg, Wg0.Site.idx, Wg0.RefAt] at hc
    obtain ⟨r, ⟨-, hRo, hrR, hbi, -⟩, hq, ha⟩ := hc
    dsimp only at hq ha
    refine ⟨r, ?_, fun j => ⟨?_, ?_⟩⟩
    · have hv := hA (by rw [hs]; rfl)
      simp only [Wg0.armV, Wg0.Control.D.words] at hv hbi hRo hrR
      by_contra h0
      obtain rfl : r = 0 := by omega
      rw [hbi, scmpi_eq_b_W (n := 1) (by omega) (by omega) (by omega)] at hv
      simp at hv
    · rw [show mbarLoc L (h / L.block) (.qkDone j) = loc L h (.qkDone j) from rfl,
        wg0_okPolls hp hX hFw hw, hq, Wg0.acq_qk hp]
      have := j.isLt
      unfold Wg0.use Wg0.ind ringUses
      split_ifs <;> omega
    · rw [show mbarLoc L (h / L.block) (.soReady j) = loc L h (.soReady j) from rfl,
        wg0_arrivals hp hX hFw hw, ha, Wg0.arr_so hp]
  · exfalso
    rw [hs] at hpd
    fin_cases c' <;> fin_cases c <;> simp [Wg0.Site.pc] at hpd

end

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

end

section

-- domain: consistent
public section

/-! # Warpgroup 0's output trace facts

The three facts barrier 9's publication of the output tiles uses (`OutRows`,
`Protocol/Bar/Bar9.lean`), with `R` the CTA's block count:

* `wg0_outIssue`: a tensor store (pcs 1358, 1516, 1673, 1831: a static scan) is chunk `c`'s of a
  lane of warps 0 and 1, reading the slots of its tile, after its barrier-9 event of ordinal
  `2 R + 2 + c`: the store's state is `otma c`, which follows the election `oel c`, which follows
  barrier 9 at `obar c` only for a warp word at most `1` (`Wg0.opos_pred`); the barrier's ordinal
  among the role's is `3 R + 2 + c` (`Wg0.bar_ord`), the `2 R + 2 + c`-th on barrier 9
  (`w0_idCnt`);
* `wg0_outStage`: before its barrier-9 event of ordinal `2 R + 2 + c` a lane of warpgroup 0 made
  its proxy fence and before it its 32 staging stores of chunk `c`: that event is at `obar c`,
  and the 33 states before it are the chunk's consecutive sites (a backward walk, `walk`);
* `wg0_outExit`: an exiting lane of warpgroup 0 made at least `2 R + 6` barrier-9 events (it
  passed all `3 R + 7` role barriers, `w0_lagB`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.Proof MbarRow
open PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Word

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution}

/-! ### Barrier 9's ordinals -/

/-- The role's ordinal of barrier 9's `2 R + 2 + c`-th event is `3 R + 2 + c`. -/
private theorem cnt9_inj {R p B c : Nat} (hc : c < 4) (hB : Wg0.idAt R p B = 9)
    (h : w0IdCnt R p 9 B = 2 * R + 2 + c) : B = 3 * R + 2 + c := by
  have h0 := w0Cnt9_epi R p (2 + c) (by omega)
  rw [← Nat.add_assoc, show min (2 + c) 6 = 2 + c by omega] at h0
  have hid : Wg0.idAt R p (3 * R + 2 + c) = 9 := by
    simp only [Wg0.idAt]; split_ifs <;> omega
  rcases Nat.lt_trichotomy B (3 * R + 2 + c) with hl | he | hl
  · have h1 := w0IdCnt_mono (R := R) (p := p) (id := 9) (Nat.succ_le_of_lt hl)
    rw [w0IdCnt_succ, ite_eq_left hB] at h1
    omega
  · exact he
  · have h1 := w0IdCnt_mono (R := R) (p := p) (id := 9) (Nat.succ_le_of_lt hl)
    rw [w0IdCnt_succ, ite_eq_left hid] at h1
    omega

/-- A state of warpgroup 0 at position `i + 1` of an output sequence follows one at position
`i`; the election's state follows the barrier's only for a warp word at most `1`. -/
private theorem back1 (hFw : Follow P L X) (hnu : NoUbInner L X) {y : Nat}
    (hw : warp L y < 4) (hy : y < L.threads) {t : Nat} (ht : t < (X.tr y).length)
    {d : Wg0.Control.D} {n : Cls → Nat}
    (hσ : threadStateAt P L X y t = some (some (.inr ⟨.inl .wg0, d⟩, n)))
    {c : Fin 4} {i : Nat} (ho : Wg0.opos d = some (c, i + 1)) :
    ∃ t', t = t' + 1 ∧ ∃ (d' : Wg0.Control.D) (n' : Cls → Nat),
      threadStateAt P L X y t' = some (some (.inr ⟨.inl .wg0, d'⟩, n')) ∧
      Wg0.opos d' = some (c, i) ∧ (d.site = .oel c → scmpi .gt .s (warpW L y) 1 = false) ∧
      ∃ e, X.get (y, t') = some e ∧ Wg0.Control.succ P L y (warpW L y) d' e = some (some d) := by
  rcases wg0_pred_pre hFw (LaneUbFree.of_inner hnu hw ht) hw hy ht.le hσ with
      ⟨t', rfl, d', n', e, he, hs', hS⟩ | hsm
  · obtain ⟨h1, h2⟩ := Wg0.opos_pred hS ho
    exact ⟨t', rfl, d', n', hs', h1, h2, e, he, hS⟩
  · simp [Wg0.opos, hsm] at ho

/-- **The backward walk**: the `s` states before a state at position `i` of an output sequence
are at positions `i - s`. -/
private theorem walk (hFw : Follow P L X) (hnu : NoUbInner L X) {y : Nat}
    (hw : warp L y < 4) (hy : y < L.threads) {j : Nat} (hj : j < (X.tr y).length)
    {d : Wg0.Control.D} {n : Cls → Nat}
    (hσ : threadStateAt P L X y j = some (some (.inr ⟨.inl .wg0, d⟩, n)))
    {c : Fin 4} {i : Nat} (ho : Wg0.opos d = some (c, i)) :
    ∀ s ≤ i, s ≤ j ∧ ∃ (d' : Wg0.Control.D) (n' : Cls → Nat),
      threadStateAt P L X y (j - s) = some (some (.inr ⟨.inl .wg0, d'⟩, n')) ∧
      Wg0.opos d' = some (c, i - s) := by
  intro s
  induction s with
  | zero => intro; exact ⟨Nat.zero_le _, d, n, hσ, ho⟩
  | succ s ih =>
    intro hs
    obtain ⟨-, d1, n1, h1, o1⟩ := ih (by omega)
    rw [show i - s = (i - (s + 1)) + 1 by omega] at o1
    obtain ⟨t', ht', d2, n2, h2, o2, -⟩ := back1 hFw hnu hw hy (by omega) h1 o1
    exact ⟨by omega, d2, n2, by rw [show j - (s + 1) = t' by omega]; exact h2, o2⟩

private theorem get_lt {y t : Nat} (h : t < (X.tr y).length) : ∃ e, X.get (y, t) = some e :=
  ⟨_, List.getElem?_eq_getElem h⟩

/-- The event of a state of the output sequence has the state's kind. -/
private theorem ev_of (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) {t : Nat} {d : Wg0.Control.D}
    {n : Cls → Nat} (hσ : threadStateAt P L X y t = some (some (.inr ⟨.inl .wg0, d⟩, n)))
    {p : Fin 4 × Nat} (ho : Wg0.opos d = some p) {e : Event} (he : X.get (y, t) = some e)
    (hub : ∀ f, e.kind ≠ .ub f) :
    Wg0.EvK P L y (warpW L y) d e ∧ (∀ f, e.kind ≠ .ub f) ∧ e.pc = d.site.pc := by
  obtain ⟨σ, hσ', hJ, hi, hev, hpc⟩ := ev_at hp hX hFw he hub
  rw [hσ] at hσ'
  cases hσ'
  have hpc' : e.pc = d.site.pc := hpc
  have hr := Wg0.opos_pc ho
  obtain ⟨d', n', h, -, hE, -⟩ := wg0_state hJ hi hev hpc (by omega)
  simp only [Prod.mk.injEq, Sum.inr.injEq, Sigma.mk.inj_iff, heq_eq_eq, true_and] at h
  obtain ⟨rfl, -⟩ := h
  exact ⟨hE.2, hub, hpc'⟩

/-- The warp word is at most `1` exactly in warps 0 and 1. -/
private theorem warpW_le1 (hp : Pre P L m) {g : Nat}
    (h : scmpi .gt .s (warpW L g) 1 = false) : warp L g < 2 := by
  have hw : warp L g = warpOf L g := by
    simp only [warp, warpOf, tidOf_x_eq hp, tidOf_eq hp]
  have hl := warpOf_lt hp (g := g)
  rw [hw]
  simp only [warpW] at h
  generalize warpOf L g = k at hl h ⊢
  interval_cases k <;> simp_all (config := { decide := true })

/-- The barrier-9 count before the barrier of chunk `c` of a lane of warps 0–3. -/
private theorem obar_cnt (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) (hnu : NoUbInner L X) {y t : Nat} (hw : warp L y < 4) (hy : y < L.threads)
    {d : Wg0.Control.D} {n : Cls → Nat} {c : Fin 4}
    (ht : t < (X.tr y).length)
    (hσ : threadStateAt P L X y t = some (some (.inr ⟨.inl .wg0, d⟩, n)))
    (hs : d.site = .obar c) :
    ((X.tr y).take t).countP (Execution.isBarId 9) = 2 * blocksOf P L (y / L.block) + 2 + c := by
  rcases w0_bst_pre hFw (LaneUbFree.of_inner hnu hw ht) hw hy hσ with
    ⟨_, _, h, -⟩ | ⟨d', n', h, hC, hL, -, hB⟩
  · cases h
  simp only [Prod.mk.injEq, Sum.inr.injEq, Sigma.mk.inj_iff, heq_eq_eq, true_and] at h
  obtain ⟨rfl, -⟩ := h
  have hsb : d.site.isBar = true := by rw [hs]; rfl
  have hO : Wg0.barOrd d = 3 * blocksOf P L (y / L.block) + 2 + c := by
    rcases Wg0.bar_ord hsb hC hL with ⟨hr, -⟩ | ⟨-, ho⟩
    · rw [hs] at hr; cases hr
    · rw [ho, hs]; simp only [Wg0.Site.bidx]; omega
  rw [w0_idCnt hp hX hFw hw (le_refl 9) (by omega) t (LaneUbFree.of_inner hnu hw ht), w0BarCnt,
    Wg0.barTot]
  simp only [Wg0.barTot] at hB
  rw [hB, hO, Nat.add_assoc, w0Cnt9_epi _ _ _ (by omega)]
  omega

/-! ### The facts -/

/-- **An exiting lane of warpgroup 0 made at least `2 R + 6` barrier-9 events.** -/
theorem wg0_outExit (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) {y j pcx : Nat} (hw : warp L y < 4)
    (he : X.get (y, j) = some ⟨pcx, .exit⟩) :
    2 * blocksOf P L (y / L.block) + 6 ≤ (X.tr y).countP (Execution.isBarId 9) := by
  have hy := V5.Frame.lt_of_get hX he
  have hal := LaneUbFree.of_exit hX hy he
  have hB : 3 * blocksOf P L (y / L.block) + 7 ≤ w0BarCnt X y (X.tr y).length := by
    by_contra hlt
    exact (w0_lagB hp hX hFw hw hy (B := 3 * blocksOf P L (y / L.block) + 6) le_rfl
      (by omega) hal).1 j pcx he
  have hc := w0_idCnt hp hX hFw hw (le_refl 9) (by omega) (X.tr y).length hal
  rw [List.take_length] at hc
  rw [hc]
  have h1 := w0IdCnt_mono (R := blocksOf P L (y / L.block)) (p := warp L y % 2) (id := 9) hB
  rw [w0Cnt9_epi _ _ _ (le_refl 7)] at h1
  omega

/-- **The state at a barrier-9 event of ordinal `2 R + 2 + c`** of a lane of warpgroup 0 is
the chunk's named barrier `obar c`. -/
private theorem obar_state (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) (hnu : ¬ HasUb X) {y j pc c : Nat} {cnt : Option Nat} {md : BarMode}
    (hy : y < L.threads) (hw : warp L y < 4) (hc : c < 4)
    (he : X.get (y, j) = some ⟨pc, .bar 9 cnt md⟩)
    (hcnt : ((X.tr y).take j).countP (Execution.isBarId 9) =
      2 * blocksOf P L (y / L.block) + 2 + c) :
    ∃ (d : Wg0.Control.D) (n : Cls → Nat),
      threadStateAt P L X y j = some (some (.inr ⟨.inl .wg0, d⟩, n)) ∧
        d.site = .obar ⟨c, hc⟩ := by
  have hub : ∀ f, Kind.bar 9 cnt md ≠ .ub f := fun _ h => by cases h
  have hr : 103 ≤ pc ∧ pc < 1842 := w0_barPc hp hX hFw hw he (le_refl 9)
  obtain ⟨σ, hσ, hJ, hi, hev, hpc⟩ := ev_at hp hX hFw he hub
  obtain ⟨d, n, rfl, -, hE, -⟩ := wg0_state hJ hi hev hpc hr
  obtain ⟨-, -, hI⟩ := w0_atBar hp hX hFw hw he hr.1 hσ
  rcases w0_bst hFw hnu hw hy hσ with ⟨_, _, h, -⟩ | ⟨d', n', h, hC, hL, -, hB⟩
  · cases h
  simp only [Prod.mk.injEq, Sum.inr.injEq, Sigma.mk.inj_iff, heq_eq_eq, true_and] at h
  obtain ⟨rfl, -⟩ := h
  have hsb : d.site.isBar = true := Wg0.isBar_of_pc ((Wg0.evK_bar hub hE.2 rfl).imp
    (fun h => h.1) fun h => h.imp (fun h => h.1) fun h => h.1)
  rw [w0_idCnt hp hX hFw hw (le_refl 9) (by omega) j hnu] at hcnt
  have hB' := cnt9_inj hc hI.symm hcnt
  simp only [w0BarCnt, Wg0.barTot] at hB' hB
  rw [hB] at hB'
  refine ⟨d, n, hσ, ?_⟩
  rcases Wg0.bar_ord hsb hC hL with ⟨-, hbx, r, hrR, ho⟩ | ⟨hreg, ho⟩
  · omega
  · exact Wg0.obar_site hc hsb hreg (by omega)

/-- **Before its barrier-9 event of ordinal `2 R + 2 + c`** a lane of warpgroup 0 made its proxy
fence and before it its 32 staging stores of chunk `c`. -/
theorem wg0_outStage (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) (hnu : ¬ HasUb X) {y j pc c : Nat} (hy : y < L.threads)
    (hw : warp L y < 4) (hc : c < 4) (he : X.get (y, j) = some ⟨pc, .bar 9 (some 128) .sync⟩)
    (hcnt : ((X.tr y).take j).countP (Execution.isBarId 9) =
      2 * blocksOf P L (y / L.block) + 2 + c) :
    ∃ f < j, X.IsProxyFence (y, f) (.async (some (.shared .cta))) none ∧
      ∀ k < 8, ∀ el < 4, ∃ i < f, ∃ a bs, X.Writes (y, i) a bs ∧ a.size = 4 ∧
        a.loc = wsLoc L (y / L.block) (65536 + 16384 * ((L.tidOf y).x / 64) +
          128 * ((L.tidOf y).x % 64) + 16 * (k ^^^ (L.tidOf y).x % 8) + MemRow.wg0OutOff c +
          4 * el) := by
  have hjl : j < (X.tr y).length := (List.getElem?_eq_some_iff.mp he).1
  obtain ⟨d, n, hσ, hs⟩ := obar_state hp hX hFw hnu hy hw hc he hcnt
  have ho : Wg0.opos d = some (⟨c, hc⟩, 33) := by simp [Wg0.opos, hs]
  have hW := walk hFw hnu hw hy hjl hσ ho
  have ht : tidOf L y < 128 := MemRow.wg0_tid hw
  obtain ⟨hj1, d1, n1, hσ1, ho1⟩ := hW 1 (by omega)
  obtain ⟨e1, he1⟩ := get_lt (X := X) (y := y) (t := j - 1) (by omega)
  obtain ⟨hE1, -⟩ := ev_of hp hX hFw hσ1 ho1 he1 (noUb_kind hnu he1)
  have hs1 : d1.site = .ofpx ⟨c, hc⟩ := by
    rcases Wg0.opos_inv ho1 with ⟨k, -, h⟩ | ⟨-, h⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩
    · have := k.isLt; omega
    · exact h
    all_goals omega
  refine ⟨j - 1, by omega, ⟨e1.pc, ?_⟩, fun k hk el hel => ?_⟩
  · unfold Wg0.EvK at hE1
    rw [hs1] at hE1
    rw [he1, ← hE1]
  obtain ⟨hsj, d2, n2, hσ2, ho2⟩ := hW (33 - (4 * k + el)) (by omega)
  obtain ⟨e2, he2⟩ := get_lt (X := X) (y := y) (t := j - (33 - (4 * k + el))) (by omega)
  obtain ⟨hE2, hub2⟩ := ev_of hp hX hFw hσ2 ho2 he2 (noUb_kind hnu he2)
  rcases Wg0.opos_inv ho2 with ⟨k', hs2, h⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩
  rotate_left
  all_goals try omega
  obtain ⟨hel2, ⟨a, bs, hk2, ha, hl⟩ | ⟨f, hf⟩⟩ := Wg0.ost2_acc hp ht hs2 hE2
  · have hkk : k'.val = k := by omega
    have hee : d2.el = el := by omega
    refine ⟨j - (33 - (4 * k + el)), by omega, a, bs, ⟨e2.pc, ?_⟩, ha, ?_⟩
    · rw [he2, ← hk2]
    · rw [hl, hkk, hee]
      rfl
  · exact absurd hf (hub2.1 f)

/-- **A tensor store** is chunk `c`'s of a lane of warps 0 and 1, reading the slots of its tile,
two events after its barrier-9 event of ordinal `2 R + 2 + c`, right after its election, which
named the lane itself. -/
theorem wg0_outKey (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) (hnu : NoUbInner L X) {g k a : Nat} {s : TensorStore.Spec}
    (hi : X.TensorStoreIssue (g, k) a s) :
    warp L g < 2 ∧ ∃ c < 4, (∀ slot, ∃ h < 64, ∃ k < 8, ∃ el < 4, ∃ y < 4,
      s.sharedLoc slot = wsLoc L (g / L.block) (65536 + 16384 * warp L g + MemRow.wg0OutOff c +
        (128 * h + 16 * (k ^^^ h % 8) + 4 * el + y))) ∧
      ∃ j pc, k = j + 2 ∧ X.get (g, j) = some ⟨pc, .bar 9 (some 128) .sync⟩ ∧
        ((X.tr g).take j).countP (Execution.isBarId 9) =
          2 * blocksOf P L (g / L.block) + 2 + c ∧
        X.get (g, k) = some ⟨[1358, 1516, 1673, 1831].getD c 0, .tensorStore a s⟩ ∧
        ∃ pce inst, X.get (g, j + 1) = some ⟨pce, .elect (2 ^ 32 - 1) inst (PTX.laneOf L g)⟩ := by
  obtain ⟨pci, he⟩ := hi
  have hg := V5.Frame.lt_of_get hX he
  have hkl : k < (X.tr g).length := (List.getElem?_eq_some_iff.mp he).1
  have hr := store_pc hX he rfl
  have hub : ∀ f, Kind.tensorStore a s ≠ .ub f := fun _ h => by cases h
  obtain ⟨σ, hσ, hJ, hi, hev, hpc⟩ := ev_at hp hX hFw he hub
  obtain ⟨d, n, rfl, -, hE, hw⟩ := wg0_state hJ hi hev hpc hr
  obtain ⟨c, hs⟩ := Wg0.otma_of_ev hE.2 rfl
  have ho : Wg0.opos d = some (c, 34 + 1) := by simp [Wg0.opos, hs]
  obtain ⟨t1, rfl, d1, n1, hσ1, ho1, -, e1, he1, hS1⟩ := back1 hFw hnu hw hg hkl hσ ho
  have hs1 : d1.site = .oel c := by
    rcases Wg0.opos_inv ho1 with ⟨k, -, h⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, h⟩ | ⟨h, -⟩
    · have := k.isLt; omega
    all_goals first | exact h | omega
  obtain ⟨t2, rfl, d2, n2, hσ2, ho2, hW, -⟩ := back1 hFw hnu hw hg (by omega) hσ1 ho1
  have hs2 : d2.site = .obar c := by
    rcases Wg0.opos_inv ho2 with ⟨k, -, h⟩ | ⟨h, -⟩ | ⟨-, h⟩ | ⟨h, -⟩ | ⟨h, -⟩
    · have := k.isLt; omega
    all_goals first | exact h | omega
  have hw2 := warpW_le1 hp (hW hs1)
  obtain ⟨e2, he2⟩ := get_lt (X := X) (y := g) (t := t2) (by omega)
  obtain ⟨hE2, -⟩ := ev_of hp hX hFw hσ2 ho2 he2 (hnu.kind hw he2 (by omega))
  unfold Wg0.EvK at hE2
  rw [hs2] at hE2
  obtain ⟨c', hc', hpc', hsl⟩ := wg0_tensorStore_slot hp hX hFw he ⟨hw, hr⟩ rfl
  have hcc : c' = c.val := by
    have h1 : pci = Wg0.Site.pc (.otma c) := by rw [← hs]; exact hpc
    rw [h1] at hpc'
    simp only [Wg0.Site.pc] at hpc'
    have := c.isLt
    interval_cases c' <;> fin_cases c <;> simp_all
  subst hcc
  have hpcs : pci = [1358, 1516, 1673, 1831].getD c.val 0 := by
    rw [← hpc']
  obtain ⟨hE1, hu1⟩ := ev_of hp hX hFw hσ1 ho1 he1 (hnu.kind hw he1 (by omega))
  unfold Wg0.EvK at hE1
  rw [hs1] at hE1
  obtain ⟨inst, ld, hk1⟩ : ∃ inst ld, e1.kind = .elect (2 ^ 32 - 1) inst ld := by
    rcases hE1 with h | ⟨f, hf⟩
    · exact h
    · exact (hu1.1 f hf).elim
  have hld := Wg0.oel_leader hS1 hs1 hs hk1
  refine ⟨hw2, c.val, c.isLt, hsl, t2, e2.pc, rfl, by rw [he2, ← hE2], ?_, by rw [← hpcs]; exact he,
    e1.pc, inst, ?_⟩
  · exact obar_cnt hp hX hFw hnu hw hg (by omega) hσ2 hs2
  · rw [he1]
    obtain ⟨pc1, kd⟩ := e1
    simp only at hk1 ⊢
    rw [hk1, hld]

/-- **A tensor store** is chunk `c`'s of a lane of warps 0 and 1, reading the slots of its tile,
after its barrier-9 event of ordinal `2 R + 2 + c`. -/
theorem wg0_outIssue (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) (hnu : NoUbInner L X) {g k a : Nat} {s : TensorStore.Spec}
    (hi : X.TensorStoreIssue (g, k) a s) :
    warp L g < 2 ∧ ∃ c < 4, (∀ slot, ∃ h < 64, ∃ k < 8, ∃ el < 4, ∃ y < 4,
      s.sharedLoc slot = wsLoc L (g / L.block) (65536 + 16384 * warp L g + MemRow.wg0OutOff c +
        (128 * h + 16 * (k ^^^ h % 8) + 4 * el + y))) ∧
      ∃ j pc, j < k ∧ X.get (g, j) = some ⟨pc, .bar 9 (some 128) .sync⟩ ∧
        ((X.tr g).take j).countP (Execution.isBarId 9) =
          2 * blocksOf P L (g / L.block) + 2 + c := by
  obtain ⟨hw, c, hc, hsl, j, pc, hk, hj, hcnt, -⟩ := wg0_outKey hp hX hFw hnu hi
  exact ⟨hw, c, hc, hsl, j, pc, by omega, hj, hcnt⟩

/-! ### The election and the store of chunk `c` -/

/-- The warp word is at most `1` in warps 0 and 1. -/
private theorem warpW_lt2 (hp : Pre P L m) {g : Nat} (h : warp L g < 2) :
    scmpi .gt .s (warpW L g) 1 = false := by
  have hw : warp L g = warpOf L g := by
    simp only [warp, warpOf, tidOf_x_eq hp, tidOf_eq hp]
  have hl := warpOf_lt hp (g := g)
  rw [hw] at h
  simp only [warpW]
  generalize warpOf L g = k at hl h ⊢
  interval_cases k <;> simp_all (config := { decide := true })

/-- **The `n`-th element satisfying `p`** of a list with more than `n` of them. -/
private theorem nth_countP {α : Type} (p : α → Bool) :
    ∀ (l : List α) {n : Nat}, n < l.countP p →
      ∃ j a, l[j]? = some a ∧ p a = true ∧ (l.take j).countP p = n
  | [], n, h => by simp at h
  | a :: t, n, h => by
    by_cases hp : p a = true
    · rcases n with _ | n
      · exact ⟨0, a, rfl, hp, rfl⟩
      · rw [List.countP_cons_of_pos hp] at h
        obtain ⟨j, b, hj, hb, hc⟩ := nth_countP p t (by omega : n < t.countP p)
        exact ⟨j + 1, b, hj, hb, by simp [List.countP_cons_of_pos hp, hc]⟩
    · rw [List.countP_cons_of_neg hp] at h
      obtain ⟨j, b, hj, hb, hc⟩ := nth_countP p t h
      exact ⟨j + 1, b, hj, hb, by simp [List.countP_cons_of_neg hp, hc]⟩

/-- **One step forward** of a lane in warpgroup 0's machine along its event at `t`. -/
private theorem step_fwd {y t : Nat} {d d' : Wg0.Control.D} {n : Cls → Nat} {e : Event}
    (hσ : threadStateAt P L X y t = some (some (.inr ⟨.inl .wg0, d⟩, n)))
    (he : (X.tr y)[t]? = some e)
    (hs : Wg0.Control.succ P L y (warpW L y) d e = some (some d')) :
    ∃ n', threadStateAt P L X y (t + 1) = some (some (.inr ⟨.inl .wg0, d'⟩, n')) := by
  rw [threadState_succ (P := P) (L := L) he, hσ]
  have h : (frag P L y .wg0).next d e = some (some d') := hs
  refine ⟨V5.SiteMachine.bump cls n e, ?_⟩
  change (thread P L y).next (.inr ⟨.inl .wg0, d⟩, n) e = _
  rw [next_frag, h]
  rfl

/-- **The election and, for its leader, the store of chunk `c`** (complete execution): a lane of
warp 0 or 1 has a barrier-9 event `j` of ordinal `2 R + 2 + c`, then an election, and if it is the
elected lane the tensor store of chunk `c`. -/
private theorem out_elect (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) (hnu : ¬ HasUb X) (hC : Complete L X) {y c : Nat}
    (hy : y < L.threads) (hw : warp L y < 2) (hc : c < 4) :
    ∃ j pce inst ld, X.get (y, j + 1) = some ⟨pce, .elect (2 ^ 32 - 1) inst ld⟩ ∧
      (PTX.laneOf L y = ld → ∃ a s, X.get (y, j + 2) =
        some ⟨[1358, 1516, 1673, 1831].getD c 0, .tensorStore a s⟩) := by
  have hw4 : warp L y < 4 := by omega
  obtain ⟨kx, pcx, hkx, hexit⟩ := exitLast hC hy (noCanceled hX y)
  have hcnt := wg0_outExit hp hX hFw hw4 hexit
  obtain ⟨j, b, hj, hb, hcj⟩ := nth_countP (Execution.isBarId 9) (X.tr y)
    (n := 2 * blocksOf P L (y / L.block) + 2 + c) (by omega)
  obtain ⟨pcb, kd⟩ := b
  obtain ⟨cnt, md, rfl⟩ : ∃ cnt md, kd = .bar 9 cnt md := by
    cases kd <;> simp [Execution.isBarId] at hb
    rename_i i cnt md
    exact ⟨cnt, md, by rw [hb]⟩
  have hget : X.get (y, j) = some ⟨pcb, .bar 9 cnt md⟩ := hj
  obtain ⟨d, n, hσ, hs⟩ := obar_state hp hX hFw hnu hy hw4 hc hget hcj
  have hjx : j < kx := by
    by_contra hge
    have hl := (List.getElem?_eq_some_iff.mp hj).1
    have : j = kx := by omega
    subst this
    rw [hget] at hexit
    cases hexit
  -- the election
  obtain ⟨n1, hσ1⟩ := step_fwd hσ hj (d' := { d with site := .oel ⟨c, hc⟩ }) (by
    simp only [Wg0.Control.succ, hs, Wg0.Control.afterObar, warpW_lt2 hp hw]
    rfl)
  have ho1 : Wg0.opos { d with site := .oel ⟨c, hc⟩ } = some (⟨c, hc⟩, 34) := rfl
  obtain ⟨e1, he1⟩ := get_lt (X := X) (y := y) (t := j + 1) (by omega)
  obtain ⟨hE1, hu1, -⟩ := ev_of hp hX hFw hσ1 ho1 he1 (noUb_kind hnu he1)
  obtain ⟨inst, ld, hk1⟩ : ∃ inst ld, e1.kind = .elect (2 ^ 32 - 1) inst ld := by
    rcases hE1 with h | ⟨f, hf⟩
    · exact h
    · exact (hu1 f hf).elim
  refine ⟨j, e1.pc, inst, ld, by rw [he1]; obtain ⟨p1, k1⟩ := e1; simp only at hk1; rw [hk1],
    fun hl => ?_⟩
  have hj1 : j + 1 < kx := by
    by_contra hge
    have : j + 1 = kx := by omega
    subst this
    rw [he1] at hexit
    cases hexit
    simp at hk1
  obtain ⟨n2, hσ2⟩ := step_fwd hσ1 he1 (d' := { d with site := .otma ⟨c, hc⟩ }) (by
    simp only [Wg0.Control.succ, hk1, hl]
    rfl)
  have ho2 : Wg0.opos { d with site := .otma ⟨c, hc⟩ } = some (⟨c, hc⟩, 35) := rfl
  obtain ⟨e2, he2⟩ := get_lt (X := X) (y := y) (t := j + 2) (by omega)
  obtain ⟨hE2, hu2, hpc2⟩ := ev_of hp hX hFw hσ2 ho2 he2 (noUb_kind hnu he2)
  obtain ⟨a, s, hk2, -⟩ : ∃ a s, e2.kind = .tensorStore a s ∧ True := by
    rcases hE2 with ⟨a, s, h, -⟩ | ⟨f, hf⟩
    · exact ⟨a, s, h, trivial⟩
    · exact (hu2 f hf).elim
  refine ⟨a, s, ?_⟩
  obtain ⟨p2, k2⟩ := e2
  simp only at hk2 hpc2
  rw [he2, hk2, hpc2]
  simp only [Wg0.Site.pc]

/-- **The store of chunk `c` exists** (complete execution): in every CTA of the grid, warp `w < 2`
has a lane whose tensor store of chunk `c < 4` is an event (the elected lane). -/
theorem wg0_outStore (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) (hnu : ¬ HasUb X) (hC : Complete L X) {c0 w c : Nat}
    (hc0 : c0 * L.block < L.threads) (hw : w < 2) (hc : c < 4) :
    ∃ g k a s, g / L.block = c0 ∧ warp L g = w ∧
      X.get (g, k) = some ⟨[1358, 1516, 1673, 1831].getD c 0, .tensorStore a s⟩ := by
  have hb : L.block = 384 := hp.block
  have hwp : ∀ g, warp L g = g % 384 / 32 := fun g => by
    simp only [warp, tidOf_x_eq hp]
  have hth : L.threads = L.grid * 384 := by simp only [Launch.threads, hb]
  have hcb : c0 * L.block = c0 * 384 := by rw [hb]
  have hcg : c0 < L.grid := by omega
  have hy0 : c0 * L.block + 32 * w < L.threads := by omega
  have hy0w : warp L (c0 * L.block + 32 * w) = w := by rw [hwp, hb]; omega
  obtain ⟨j0, pce0, inst0, ld, he0, -⟩ := out_elect hp hX hFw hnu hC (c := c) hy0
    (by omega) hc
  have hld : ld < 32 := (hX.elect.1 _ _ _ _ _ he0).2.2.1
  have hyc : (c0 * L.block + 32 * w + ld) / L.block = c0 := by rw [hb]; omega
  have hyt : c0 * L.block + 32 * w + ld < L.threads := by omega
  have hyw : warp L (c0 * L.block + 32 * w + ld) = w := by rw [hwp, hb]; omega
  have hyl : PTX.laneOf L (c0 * L.block + 32 * w + ld) = ld := by
    simp only [PTX.laneOf, hb]
    omega
  obtain ⟨j, pce, inst, ld', he, hst⟩ := out_elect hp hX hFw hnu hC (c := c) hyt
    (by omega) hc
  have hsame : SameWarp L (c0 * L.block + 32 * w + ld) (c0 * L.block + 32 * w) :=
    ⟨⟨hyt, hy0, by rw [hb]; omega⟩, by rw [hb]; omega⟩
  have hld' : ld' = ld := elect_leader hX (e := (c0 * L.block + 32 * w + ld, j + 1))
      (f := (c0 * L.block + 32 * w, j0 + 1)) he he0 hsame
  obtain ⟨a, s, hk⟩ := hst (by rw [hld', hyl])
  exact ⟨_, j + 2, a, s, hyc, hyw, hk⟩

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

end
