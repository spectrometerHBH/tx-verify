-- SPDX-License-Identifier: Apache-2.0
module

import Kernels.FlashMlaSparseDecodeH64.Proof.Cert.Shard1
import Kernels.FlashMlaSparseDecodeH64.Proof.Cert.Shard2
import Kernels.FlashMlaSparseDecodeH64.Proof.Cert.Shard3
import Kernels.FlashMlaSparseDecodeH64.Proof.Lib.Generic
public import Kernels.FlashMlaSparseDecodeH64.Proof.Common.Follow
public import Kernels.FlashMlaSparseDecodeH64.Proof.Iface.Wg0
public import Kernels.FlashMlaSparseDecodeH64.Proof.Iface.Sync
import Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Data.ProbabilityWindow
public import Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Data.StepLd2
public import Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Data.NumBlockFull
public import Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Data.Kinds
public import Kernels.FlashMlaSparseDecodeH64.Proof.Common.DequantWords
public import Kernels.FlashMlaSparseDecodeH64.Proof.Common.IndexLive
import Kernels.FlashMlaSparseDecodeH64.Proof.Common.FollowView
public import Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Data.StepAll
import Kernels.FlashMlaSparseDecodeH64.Proof.Common.RoleView
public import Kernels.FlashMlaSparseDecodeH64.Proof.Common.FollowStep
import Kernels.FlashMlaSparseDecodeH64.Proof.Common.Roles
public import Kernels.FlashMlaSparseDecodeH64.Proof.Lib.Launch
public import Kernels.FlashMlaSparseDecodeH64.Proof.Common.CollWg1
public import Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.NoUbMem
public import Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.TcOrd
public import Kernels.FlashMlaSparseDecodeH64.Proof.Lib.Static
public import Kernels.FlashMlaSparseDecodeH64.Proof.Lib.Index
public import Kernels.FlashMlaSparseDecodeH64.Proof.Iface.MemRows
public import Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.RefCount
public import Lemmas.Protocol.UnitHandoff
import Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Control.SuccPc
import Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Events
import Lemmas.V5.SiteStep.Tc
import Lemmas.Hw.Tcgen05.TcGroup
import Kernels.FlashMlaSparseDecodeH64.Proof.Lib.CertLookup
import Kernels.FlashMlaSparseDecodeH64.Proof.Lib.TensorIssue
import Lemmas.V5.Core.Values

section

-- domain: valid-rows
public section

/-! # The data thread machine follows a lane of warpgroup 0

`FollowW P L X g k sc`: up to the event `k` of the lane `g`, the data machine of the lane (a
startup state, then warpgroup 0's) is in a state with the invariants of `Wg0/Data` on the trace
so far: the block's loads (`InvW`), the epilogue's reads (`InvE`), the chain's flag (`OkInv`), the
carried statistics (`CarryW`) and the vote (`VoteInv`). Only the statement is public; the machine
stays in the body. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.Proof MbarRow

noncomputable section

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution} {g : Nat}

namespace Wg0
open Wg0.Data

/-- **The step into a state**: on the chain, the state reached by event `j` follows a state at the
pc of event `j - 1` (or that event closes a block). -/
@[expose]
def PrevPc (P : Params) (L : Launch) (X : Execution) (g j : Nat) (d : D) : Prop :=
  ∀ i, j = i + 1 → (d.c.site = .smr ∧ ∀ f ∈ (X.tr g).take j, f.pc < 103) ∨
    ∃ f c, (X.tr g)[i]? = some f ∧ c.site.pc = f.pc ∧
      Control.succ P L g (warpW L g) c f = some (some d.c) ∧
      (d.ok = true → c.site = .arrS ∨ succOk c d.c = true)

/-- A state of a lane of warps 0-3: the startup's or warpgroup 0's. -/
private theorem w0_slot (hFw : Follow P L X) (hw : warp L g < 4)
    (hg : g < L.threads) {i : Nat} {s : (threadD P L g).D}
    (hs : valueStateAt P L X g i = some (some s)) :
    (∃ b, s.1 = .inl b) ∨ ∃ d, s.1 = .inr ⟨.inl .wg0, d⟩ := by
  have hJ := (follow_iff.mp hFw g hg i).2 _ (control_of_data hs)
  obtain ⟨q, n⟩ := s
  rcases q with b | ⟨e | r, d⟩
  · exact .inl ⟨b, rfl⟩
  · cases e with
    | wg0 => exact .inr ⟨d, rfl⟩
    | wg1 | dequant =>
      obtain ⟨-, -, -, h⟩ := hJ
      simp only [Entry.wg, wgOf, tidOf] at h
      simp only [warp] at hw
      omega
  · exact hJ.elim

/-- A role entered from the startup starts at its first state. -/
private theorem w0_enter {sc : ℝ} {b : Startup.D} {d : D} {l : List Event}
    (h : enterTable (startupCode P L g) (valuePartTable P L g)
      (selectRole (startupEnter P L g) (sel P L g)) b = .inr ⟨.inl .wg0, d⟩)
    (hl : ∀ f ∈ l, f.pc < 103) :
    (InvW l d ∧ OkInv d ∧ CarryW sc l d ∧ VoteInv l d ∧ InvE l d ∧ InvSk l d) ∧
      d.c.site = .smr := by
  unfold enterTable V5.SiteMachine.enter at h
  split at h
  · simp only [Sum.inr.injEq, Sigma.mk.inj_iff] at h
    obtain ⟨rfl, h⟩ := h
    cases eq_of_heq h
    have h0 : (Wg0.Data.sites P L g (warpW L g)).init.ok = false := rfl
    refine ⟨⟨invW_pre (P := P) (L := L) (g := g) (w := warpW L g) hl,
      okInv_init (P := P) (L := L) (g := g) (w := warpW L g), ?_, ?_,
      invE_pre (P := P) (L := L) (g := g) (w := warpW L g) hl,
      invSk_pre (P := P) (L := L) (g := g) (w := warpW L g) hl⟩, rfl⟩
    · intro h _; cases (h0.symm.trans h)
    · intro h _; cases (h0.symm.trans h)
  · cases h

/-- **The data thread machine follows the lane** up to its event `k`, with the invariants. -/
private theorem followW0 (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) (hw : warp L g < 4) {k : Nat} {e : Event}
    (he : X.get (g, k) = some e)
    (hσ : ∃ σ, threadStateAt P L X g k = some (some σ)) {sc : ℝ}
    (hx : Rd (.bits 32 (scX L)) (sc : EReal)) (hv : W0Valid sc ((X.tr g).take k)) :
    ∀ j ≤ k, ∃ s, valueStateAt P L X g j = some (some s) ∧
      (∀ b, s.1 = .inl b → ∀ f ∈ (X.tr g).take j, f.pc < 103) ∧
      (∀ d, s.1 = .inr ⟨.inl .wg0, d⟩ → InvW ((X.tr g).take j) d ∧ OkInv d ∧
        CarryW sc ((X.tr g).take j) d ∧ VoteInv ((X.tr g).take j) d ∧
        InvE ((X.tr g).take j) d ∧
        InvSk ((X.tr g).take j) d) ∧
      (∀ d, s.1 = .inr ⟨.inl .wg0, d⟩ → PrevPc P L X g j d) ∧
      ∀ d, s.1 = .inr ⟨.inl .wg0, d⟩ → PcBound ((X.tr g).take j) d ∧
        PcSeen ((X.tr g).take j) d := by
  have hg := V5.Frame.lt_of_get hX he
  have hk : k < (X.tr g).length := (List.getElem?_eq_some_iff.mp he).1
  obtain ⟨σk, hσk⟩ := hσ
  intro j hj
  induction j with
  | zero =>
    refine ⟨_, valueState_zero, fun b _ f hf => by simp at hf, fun d hd => ?_,
      fun d _ i hi => by omega, fun d hd => ⟨pcBound_early d (fun f hf => by simp at hf),
        pcSeen_smr (w0_enter (sc := sc) (l := (X.tr g).take 0) (b := (startupCode P L g).init) hd
          (fun f hf => by simp at hf)).2⟩⟩
    exact (w0_enter (sc := sc) (b := (startupCode P L g).init) hd (fun f hf => by simp at hf)).1
  | succ j ih0 =>
    obtain ⟨s, hst0, hpre, hI, -, hB⟩ := ih0 (by omega)
    have hev : X.get (g, j) = some ((X.tr g)[j]'(by omega)) := List.getElem?_eq_getElem _
    generalize (X.tr g)[j]'(by omega) = ev at hev
    have hevu : ∀ fl, ev.kind ≠ .ub fl := fun fl h => by
      obtain ⟨pc, kd⟩ := ev
      cases h
      have := ubLast hX hev he
      omega
    have hsg := control_of_data hst0
    have hcc : threadStateAt P L X g (j + 1) =
        (thread P L g).next (eraseThread P L g s) ev := by
      rw [threadState_succ (P := P) (L := L) hev, hsg]; rfl
    obtain ⟨τ, hτ⟩ : ∃ τ, (thread P L g).next (eraseThread P L g s) ev = some (some τ) := by
      rcases h : (thread P L g).next (eraseThread P L g s) ev with _ | _ | τ
      · rw [threadState_none_mono (hcc.trans h) (show j + 1 ≤ k by omega)] at hσk
        cases hσk
      · exact absurd (hcc.trans h) (follow_iff.mp hFw g hg (j + 1)).1
      · exact ⟨τ, rfl⟩
    have hpp := valueThread_event_pc hp hX hev hst0 hevu
    obtain ⟨-, -, -, -, hinv, -, -⟩ := valueThread_fired_site hp hX hev hst0 hevu
    have hsplit : (X.tr g).take (j + 1) = (X.tr g).take j ++ [ev] := by
      have hev' : (X.tr g)[j]? = some ev := hev
      rw [List.take_add_one, hev']; rfl
    have hvj : W0Valid sc ((X.tr g).take j ++ [ev]) := by
      rw [← hsplit]
      have := hv.take (j := j + 1)
      rwa [List.take_take, min_eq_left (by omega)] at this
    rw [valueState_succ (P := P) (L := L) hev, hst0, hsplit]
    obtain ⟨q, n⟩ := s
    rcases w0_slot hFw hw hg hst0 with ⟨b, hb⟩ | ⟨d, hd⟩
    · obtain rfl : q = .inl b := hb
      obtain ⟨s', ht'⟩ := role_next_start_of (R := threadParts P L g) (R' := valueParts P L g)
        (n' := n)
        hτ
      have hlt : ∀ f' ∈ (X.tr g).take j ++ [ev], f'.pc < 103 := by
        intro f' hev'
        rcases List.mem_append.mp hev' with h | h
        · exact hpre b rfl f' h
        · obtain rfl := List.mem_singleton.mp h
          have := startup_pc (d := b) (n := n) hinv
          have h2 : f'.pc = (thread P L g).pc (.inl b, n) := hpp
          omega
      obtain ⟨b', -, hEntered⟩ := role_next_start (R := valueParts P L g) ht'
      rw [valueEnter_eq] at hEntered
      refine ⟨s', ht', fun _ _ => hlt, fun d' hd' => ?_, fun d' hd' i hi => ?_,
        fun d' hd' => ⟨pcBound_early d' hlt,
          pcSeen_smr (w0_enter (sc := sc) (hEntered.symm.trans hd') hlt).2⟩⟩
      · exact (w0_enter (sc := sc) (hEntered.symm.trans hd') hlt).1
      · exact .inl ⟨(w0_enter (sc := sc) (hEntered.symm.trans hd') hlt).2, hsplit ▸ hlt⟩
    · obtain rfl : q = .inr ⟨.inl .wg0, d⟩ := hd
      obtain ⟨c', hc, -⟩ := role_next_role (R := threadParts P L g) hτ
      have hn : (fragD P L g .wg0).next d ev = some (some (dataNext L d c' ev)) := by
        change Wg0.Data.succ P L g (warpW L g) d ev = _
        simp only [Wg0.Data.succ, show Control.succ P L g (warpW L g) d.c ev = some (some c')
          from hc, Option.map_some]
      obtain ⟨s', ht'⟩ : ∃ s',
          (threadD P L g).next (.inr ⟨.inl .wg0, d⟩, n) ev =
            some (some s') := role_next_of_role (R := valueParts P L g) hn
      have hd2 : ∀ d₁, s'.1 = .inr ⟨.inl .wg0, d₁⟩ → d₁ = dataNext L d c' ev := fun d₁ hd₁ => by
        obtain ⟨d'', hn', hs''⟩ := role_next_role (R := valueParts P L g) ht'
        rw [hs''] at hd₁
        simp only [Sum.inr.injEq, Sigma.mk.inj_iff, heq_eq_eq, true_and] at hd₁
        subst hd₁
        exact (Option.some.inj (Option.some.inj (hn.symm.trans hn'))).symm
      refine ⟨s', ht', fun b' hb' => ?_, fun d₁ hd₁ => ?_, fun d₁ hd₁ i hi => ?_,
        fun d₁ hd₁ => ?_⟩
      · obtain ⟨d'', -, hs''⟩ := role_next_role (R := valueParts P L g) ht'
        rw [hs''] at hb'; cases hb'
      · obtain ⟨d'', hn', hs''⟩ := role_next_role (R := valueParts P L g) ht'
        rw [hs''] at hd₁
        simp only [Sum.inr.injEq, Sigma.mk.inj_iff, heq_eq_eq, true_and] at hd₁
        subst hd₁
        have hd'' : d'' = dataNext L d c' ev :=
          (Option.some.inj (Option.some.inj (hn.symm.trans hn'))).symm
        subst hd''
        obtain ⟨hIW, hOk, hCar, hVote, hIE, hSk⟩ := hI d rfl
        refine ⟨invW_step hIW hinv hpp hc, okInv_next hOk hn', carryW_step hx hIW hCar hpp hc hvj,
          voteInv_step hVote hpp hc, invE_step hIE hpp, invSk_step hSk hpp⟩
      · obtain rfl := hd2 d₁ hd₁
        have hij : i = j := by omega
        subst hij
        refine .inr ⟨ev, d.c, hev, hpp.symm, ?_, fun hok => ?_⟩
        · rw [dataNext_c]
          exact hc
        by_cases hs : d.c.site = .arrS
        · exact .inl hs
        · refine .inr ?_
          rw [dataNext_eq hs] at hok
          rw [dataNext_c]
          exact (Bool.and_eq_true_iff.mp hok).2
      · rw [hd2 d₁ hd₁]
        exact ⟨pcBound_step (hB d rfl).1 hpp hc, pcSeen_step (hB d rfl).2 hpp hc⟩

end Wg0

open Wg0.Data in
/-- The scale word of the launch reads as the scale of the parameters. -/
theorem w0_scale_rd (hp : Pre P L m) : Rd (.bits 32 (scX L)) (P.scale : EReal) := by
  obtain ⟨b, hb, hbytes, hval⟩ := hp.paramScale
  obtain ⟨hs32, hbs⟩ := scaleBits_spec hp
  have hbe : ∀ k < 4, leByte b k = leByte (scaleBits L) k := fun k hk =>
    Option.some.inj ((hbytes k hk).symm.trans (hbs k hk))
  have e : ∀ k < 4, (b / 256 ^ k) % 256 = (scaleBits L / 256 ^ k) % 256 := fun k hk => by
    have := congrArg BitVec.toNat (hbe k hk)
    simpa [leByte] using this
  have h0 := e 0 (by norm_num)
  have h1 := e 1 (by norm_num)
  have h2 := e 2 (by norm_num)
  have h3 := e 3 (by norm_num)
  simp only [pow_zero, Nat.div_one, Nat.pow_one] at h0 h1
  have hbb : b = scaleBits L := by
    have e2 : (256 : Nat) ^ 2 = 65536 := by norm_num
    have e3 : (256 : Nat) ^ 3 = 16777216 := by norm_num
    rw [e2] at h2
    rw [e3] at h3
    omega
  have hsx : scX L = BitVec.ofNat 64 b := by
    unfold scX
    congr 1
    simp only [leNat, leByte, BitVec.toNat_ofNat, pow_zero, Nat.div_one]
    norm_num
    omega
  have hq := Option.map_eq_some_iff.mp hval
  obtain ⟨q, hq1, hq2⟩ := hq
  have hv : valFloat .f32 (.bits 32 (BitVec.ofNat 64 b)) = .ok (P.scale) := by
    have := V5.Core.valFloat_b32 hq1 (by omega)
    rw [hq2] at this
    simpa [b32] using this
  have hc : Clean (.bits 32 (scX L)) := ⟨rfl, fun _ _ _ => by simp, fun w x hx => by
    simp only [Value.bits.injEq] at hx
    obtain ⟨-, rfl⟩ := hx
    rw [hsx, BitVec.toNat_ofNat]
    omega⟩
  rw [hsx] at hc ⊢
  exact rd_of_valFloat hc hv

open Wg0 Wg0.Data in
/-- The lane's data machine is, at every event up to `k`, in a startup state or in warpgroup 0's
with the invariants of the trace so far. -/
@[expose]
def FollowW (P : Params) (L : Launch) (X : Execution) (g k : Nat) (sc : ℝ) : Prop :=
  ∀ j ≤ k, ∃ s, valueStateAt P L X g j = some (some s) ∧
    ((∃ b, s.1 = .inl b) ∨ ∃ d, s.1 = .inr ⟨.inl .wg0, d⟩) ∧
    (∀ b, s.1 = .inl b → ∀ f ∈ (X.tr g).take j, f.pc < 103) ∧
    (∀ d, s.1 = .inr ⟨.inl .wg0, d⟩ → InvW ((X.tr g).take j) d ∧ OkInv d ∧
      CarryW sc ((X.tr g).take j) d ∧ VoteInv ((X.tr g).take j) d ∧ InvE ((X.tr g).take j) d ∧
      InvSk ((X.tr g).take j) d) ∧
    (∀ d, s.1 = .inr ⟨.inl .wg0, d⟩ → Wg0.PrevPc P L X g j d) ∧
    ∀ d, s.1 = .inr ⟨.inl .wg0, d⟩ → Wg0.Data.PcBound ((X.tr g).take j) d ∧
      Wg0.Data.PcSeen ((X.tr g).take j) d

open Wg0 Wg0.Data in
/-- **The thread machine is alive before event `k`** (at a state of any role). -/
@[expose]
def ThreadLive (P : Params) (L : Launch) (X : Execution) (g k : Nat) : Prop :=
  ∃ σ, threadStateAt P L X g k = some (some σ)

open Wg0 Wg0.Data in
/-- **The data thread machine follows the lane** up to its event `k` from any live state of the
thread machine there (no role asked), with the invariants. -/
theorem followW_st (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) (hw : warp L g < 4) {k : Nat} {e : Event}
    (he : X.get (g, k) = some e)
    (hσ : ThreadLive P L X g k) {sc : ℝ}
    (hx : Rd (.bits 32 (scX L)) (sc : EReal)) (hv : W0Valid sc ((X.tr g).take k)) :
    FollowW P L X g k sc := by
  intro j hj
  obtain ⟨s, hs, h1, h2, h3, h4⟩ := Wg0.followW0 hp hX hFw hw he hσ hx hv j hj
  exact ⟨s, hs, Wg0.w0_slot hFw hw (V5.Frame.lt_of_get hX he) hs, h1, h2, h3, h4⟩

open Wg0 Wg0.Data in
/-- **The data thread machine follows the lane** up to its event `k`, with the invariants. -/
theorem followW (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) (hw : warp L g < 4) {k : Nat} {e : Event}
    (he : X.get (g, k) = some e) (hub : ∀ f, e.kind ≠ .ub f) {sc : ℝ}
    (hx : Rd (.bits 32 (scX L)) (sc : EReal)) (hv : W0Valid sc ((X.tr g).take k)) :
    FollowW P L X g k sc :=
  by
    intro j hj
    obtain ⟨σ, h, -⟩ := ev_at hp hX hFw he hub
    obtain ⟨s, hs, h1, h2, h3, h4⟩ := Wg0.followW0 hp hX hFw hw he ⟨σ, h⟩ hx hv j hj
    exact ⟨s, hs, Wg0.w0_slot hFw hw (V5.Frame.lt_of_get hX he) hs, h1, h2, h3, h4⟩

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

end

section

open scoped PTX.Kernels.FlashMlaSparseDecodeH64.Proof.CertLookup

set_option hygiene false in
macro "out_reg " r:num : term =>
  `(holds_mem hF (mem_factsFrom (r := $r) (by decide +kernel)))

section

-- domain: valid-rows
public section

/-! # The strict chain of a lane of warpgroup 0

`w0_prev`: the step of the data thread machine before a state of a lane of warps 0 to 3 is strict
for its event (`Code.StepFor`): the startup's (`startup_steps`), or warpgroup 0's data machine's
(`dataStepFor_wg0`), whose conditions (`WinCond`, the length loads' bytes, the chain's flag) are
the hypothesis `hW` of the state. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.Proof

noncomputable section

variable {P : Params} {L : Launch} {m : Mem0} {g : Nat}

namespace Wg0
open Wg0.Data

/-- The side conditions of the strict step of warpgroup 0's data machine at a state and event. -/
@[expose]
def StepConds (L : Launch) (g : Nat) (dd : D) (ej : Event) : Prop :=
  (onChain dd.c.site = true → isStart dd.c.site = false → dd.ok = true) ∧ EvNcOk ej ∧
    WinCond L g dd ej

/-- **The step before a state of a lane of warps 0 to 3 is strict.** -/
theorem w0_prev (hp : Pre P L m) (hg : g < L.threads ∧ g / L.block < L.grid)
    {dj : (threadD P L g).D} {ej : Event}
    (hslot : (∃ b, dj.1 = .inl b) ∨ ∃ d, dj.1 = .inr ⟨.inl .wg0, d⟩)
    (hW : ∀ dd, dj.1 = .inr ⟨.inl .wg0, dd⟩ → StepConds L g dd ej) :
    (valueThreadSite P L g).StepFor dj ej := by
  rcases hslot with ⟨b, hb⟩ | ⟨dd, hdd⟩
  · obtain ⟨q, n⟩ := dj
    obtain rfl : q = .inl b := hb
    exact valueThread_start_stepFor hp
  · obtain ⟨q, n⟩ := dj
    obtain rfl : q = .inr ⟨.inl .wg0, dd⟩ := hdd
    obtain ⟨hok, hn, hw⟩ := hW dd rfl
    have hs : (valueParts P L g (.inl .wg0)).StepFor dd ej :=
      dataStepFor_wg0 hp hg dd ej hok hn hw
    exact fun {t u} ins hat hi hc hf => valueThread_role_stepFor (n := n) hs ins hat hi hc hf

end Wg0

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

end

section

-- domain: valid-rows
public section

/-! # The side conditions of warpgroup 0's strict step from a valid trace

`stepConds_of`: the strict step before an event of a lane of warpgroup 0 (`StepConds`) from the
context of a window (`WCtx`: the data state's invariants, the valid trace through the event, the
typed words of the event and the words its block has loaded), when the event is an `nc` read only at
the pcs of the sink and the length loads. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0
open PTX PTX.Proof PTX.Kernels.FlashMlaSparseDecodeH64
open PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Data

noncomputable section

variable {L : Launch} {g : Nat} {sc : ℝ} {l : List Event} {d : D} {e : Event}

/-- **All the windows' conditions** from the context of a window. -/
theorem winCond_of (c : WCtx L g sc l d e) : WinCond L g d e where
  w156 := wc_156 c
  w289 := wc_289 c
  peerStore := peerStorePackCondition c
  w475 := wc_475 c
  w477 := wc_477 c
  w482 := wc_482 c
  w487 := wc_487 c
  w492 := wc_492 c
  w497 := wc_497 c
  w502 := wc_502 c
  w507 := wc_507 c
  w512 := wc_512 c
  w572 := wc_572 c
  w578 := wc_578 c
  w711 := wc_711 c
  rescale := rescaleCondition c
  w1122 := wc_1122 c
  w1157 := wc_1157 c
  w1187 := wc_1187 c
  outputScale := outputScaleCondition c

/-- **The side conditions of the strict step** from the context of a window. -/
theorem stepConds_of (c : WCtx L g sc l d e)
    (hnc : ∀ x bs, e.kind = .nc x bs → e.pc = 156 ∨ e.pc = 168 ∨ e.pc = 181) :
    StepConds L g d e := by
  refine ⟨fun h1 h2 => c.hOk (by simp [innerSite, h1, h2]), fun x bs hk => ?_, winCond_of c⟩
  rcases hnc x bs hk with hp | hp | hp
  · obtain ⟨bits, q, -, -, hr⟩ := c.hpay.sink x bs hk hp
    exact ⟨_, hr⟩
  · exact c.hpay.length x bs hk (.inl hp)
  · exact c.hpay.length x bs hk (.inr hp)

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0

end

section

-- domain: valid-rows
public section

/-! # The step into an event of warpgroup 0's loop

The data state behind an event at a site of the code's chain follows a state at the pc of the
previous event through the control machine's step (`w0_step_into`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.Proof MbarRow
open PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Word

noncomputable section

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution} {g : Nat}

namespace Wg0
open Wg0.Data

/-- **The step into an event**: the data state behind the event at index `j + 1` (at a site of
the chain) follows a state at the pc of event `j` through the control step. -/
theorem w0_step_into_hub (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) (hw : warp L g < 4) {j : Nat} {e' : Event}
    (he' : X.get (g, j + 1) = some e') (hub : ∀ f, e'.kind ≠ .ub f) (hge : 103 ≤ e'.pc)
    (hv : W0Valid P.scale ((X.tr g).take (j + 1))) {s : Site}
    (hs : ∀ s' : Site, s'.pc = e'.pc → s' = s) (hin : innerSite s = true) :
    ∃ (f : Event) (c : Control.D) (d : D), X.get (g, j) = some f ∧ c.site.pc = f.pc ∧
      d.c.site = s ∧ Control.succ P L g (warpW L g) c f = some (some d.c) ∧
      (c.site = .arrS ∨ succOk c d.c = true) := by
  obtain ⟨st, hst, hslot, hpre, hI, hPrev, -⟩ :=
    followW hp hX hFw hw he' hub (w0_scale_rd hp) hv (j + 1) le_rfl
  have hpc' := valueThread_event_pc hp hX he' hst hub
  obtain ⟨q0, n⟩ := st
  rcases hslot with ⟨b, hb⟩ | ⟨d, hd⟩
  · obtain rfl : q0 = .inl b := hb
    obtain ⟨t, ins, o, hat, hinv, hcode, hf⟩ := valueThread_fired_site hp hX he' hst hub
    have h1 := startup_pc (d := b) (n := n) hinv
    have h2 : e'.pc = (thread P L g).pc (.inl b, n) := hpc'
    omega
  obtain rfl : q0 = .inr ⟨.inl .wg0, d⟩ := hd
  have hsite : d.c.site = s := by
    exact hs _ hpc'.symm
  obtain ⟨hIW, hOk, -⟩ := hI d rfl
  have hok : d.ok = true := hOk (by rw [hsite]; exact hin)
  rcases hPrev d rfl j rfl with ⟨hsm, -⟩ | ⟨f, c, hf, hpcf, hsucc, hok'⟩
  · have h3 := hsite
    rw [hsm] at h3
    subst h3
    simp [innerSite, isStart] at hin
  · exact ⟨f, c, d, hf, hpcf, hsite, hsucc, hok' hok⟩

end Wg0

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

end

section

public section

/-! # Warpgroup 0's places against its arrivals

The state-level core of the time facts of `Wg0/Export/Time.lean`: a state is no later than its
block's arrivals or has made all of them (`Wg0.early_core`), and a state at the end of the code
has made every arrival of the CTA's blocks (`Wg0.fin_core`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.Proof MbarRow

noncomputable section

variable {P : Params} {L : Launch} {y : Nat}

private theorem setup_le (d : Wg0.Control.D) (h : d.site.reg = .setup) : Wg0.place d ≤ 5 := by
  obtain ⟨site, el, a0, l0, l1, cnt, bi, vs, pv, sl, ps, vt⟩ := d
  cases site <;> simp only [Wg0.Site.reg, reduceCtorEq] at h <;>
    simp [Wg0.place, Wg0.regPlace, Wg0.Site.reg, Wg0.Site.ord, w0ArrL]

private theorem loop_le (d : Wg0.Control.D) (h : d.site.reg = .loop) :
    d.site.ord + Wg0.elOff d ≤ w0ArrS ∧ (d.site.idx ≤ 2 → d.site.ord + Wg0.elOff d ≤ w0ArrV) := by
  obtain ⟨site, el, a0, l0, l1, cnt, bi, vs, pv, sl, ps, vt⟩ := d
  cases site <;> simp only [Wg0.Site.reg, reduceCtorEq] at h <;>
    simp only [Wg0.Site.ord, Wg0.elOff, Wg0.Site.idx, w0ArrS, w0ArrV, w0Wv, w0Wq] <;>
    (try have := ‹Fin _›.isLt) <;> omega

private theorem epi_le (d : Wg0.Control.D) (h : d.site.reg = .epi) (hi : d.site.idx ≠ 1) :
    Wg0.place d = Wg0.regPlace d .epi ∧ d.site.ord + Wg0.elOff d ≤ 5 := by
  obtain ⟨site, el, a0, l0, l1, cnt, bi, vs, pv, sl, ps, vt⟩ := d
  cases site <;> simp only [Wg0.Site.reg, reduceCtorEq] at h <;>
    simp only [Wg0.Site.idx, ne_eq, not_true_eq_false] at hi <;>
    simp [Wg0.place, Wg0.Site.reg, Wg0.Site.ord, Wg0.elOff, w0Wsv]

private theorem lens_of (d : Wg0.Control.D) (h : d.site.reg = .epi ∨ d.site.reg = .fin) :
    2 ≤ d.site.lens := by
  obtain ⟨site, el, a0, l0, l1, cnt, bi, vs, pv, sl, ps, vt⟩ := d
  cases site <;> simp_all [Wg0.Site.reg, Wg0.Site.lens]

/-- A state is at a place no later than its block's arrivals, or it has made all its arrivals
(the epilogue after the SV poll and the end: the arrivals of the CTA's `blocksOf` blocks). -/
theorem Wg0.early_core {d : Wg0.Control.D} {n : Wg0.Cnt → Nat}
    (hc : Wg0.RefCore L y d n) (hL : Wg0.LaunchOk P L y d) :
    (∃ a r i, (∀ l, n (.arrive l) = Wg0.arrCnt (Wg0.objs L y) a r i l) ∧
      (a = false → Wg0.place d ≤ 5) ∧ Wg0.place d ≤ wg0Blk0 + stride * r + w0ArrS ∧
      (i ≤ 2 → Wg0.place d ≤ wg0Blk0 + stride * r + w0ArrV)) ∨
    (∀ l, n (.arrive l) = Wg0.arrCnt (Wg0.objs L y) true (blocksOf P L (y / L.block)) 0 l) := by
  unfold Wg0.RefCore Wg0.RefAt at hc
  have k1 : wg0Blk0 = 252 := rfl
  have k2 : wg0EpiBlk0 = 216 := rfl
  have k3 : w0ArrS = 74 := rfl
  have k4 : w0ArrV = 36 := rfl
  have k5 : stride = 128 := rfl
  cases hk : d.site.reg <;> rw [hk] at hc
  · have := setup_le d hk
    exact .inl ⟨false, 0, 0, hc.2, fun _ => this, (by omega), fun _ => (by omega)⟩
  · obtain ⟨r, ⟨-, hR, hr, hbi, -⟩, hC⟩ := hc
    obtain ⟨h1, h2⟩ := loop_le d hk
    have hpl : Wg0.place d = wg0Blk0 + stride * r + d.site.ord + Wg0.elOff d := by
      rw [Wg0.place_reg (by refine ⟨?_, ?_, ?_⟩ <;> intro h <;> simp [h, Wg0.Site.reg] at hk),
        hk]
      simp only [Wg0.regPlace, Wg0.Control.D.words] at hbi ⊢
      rw [hbi, toNat_W (by omega), Nat.add_sub_cancel]
    exact .inl ⟨true, r, _, hC.2, fun h => (by cases h), (by omega),
      fun hi => (by have := h2 hi; omega)⟩
  · obtain ⟨-, hC⟩ := hc
    simp only [Wg0.Control.D.words] at hC
    rw [Wg0.rounds_blocks hL (lens_of d (.inl hk))] at hC
    by_cases hi : d.site.idx = 1
    · exact .inr hC.2
    · simp only [hi, ↓reduceIte] at hC
      obtain ⟨hpl, h5⟩ := epi_le d hk hi
      simp only [Wg0.regPlace, Wg0.rounds_blocks hL (lens_of d (.inl hk))] at hpl
      exact .inl ⟨true, _, 0, hC.2, fun h => (by cases h), (by omega), fun _ => (by omega)⟩
  · obtain ⟨-, hC⟩ := hc
    simp only [Wg0.Control.D.words] at hC
    rw [Wg0.rounds_blocks hL (lens_of d (.inr hk))] at hC
    exact .inr hC.2

/-- A state at the end of the code: every arrival of the CTA's blocks made. -/
theorem Wg0.fin_core {d : Wg0.Control.D} {n : Wg0.Cnt → Nat}
    (hc : Wg0.RefCore L y d n) (hL : Wg0.LaunchOk P L y d) (hk : d.site.reg = .fin) :
    ∀ l, n (.arrive l) = Wg0.arrCnt (Wg0.objs L y) true (blocksOf P L (y / L.block)) 0 l := by
  unfold Wg0.RefCore Wg0.RefAt at hc
  rw [hk] at hc
  obtain ⟨-, hC⟩ := hc
  simp only [Wg0.Control.D.words] at hC
  rw [Wg0.rounds_blocks hL (lens_of d (.inr hk))] at hC
  exact hC.2

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

end

section

-- domain: consistent
public section

/-! # The place of warpgroup 0's machine along a lane's trace

The step of a state of warpgroup 0 is the machine's successor (`wg0_fwd`), the place grows along the
lane (`place_mono`) and strictly at an event that counts (`place_lt`): two events of one lane at
one site and element are one event. Role-internal; the exports of `Wg0/Export/` use it. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.Proof PTX.MbarRing MbarRow

noncomputable section

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution} {y : Nat}

/-- **The step of a state of warpgroup 0**: the state after an event is the machine's successor. -/
theorem wg0_fwd {t : Nat} {e : Event} {d : Wg0.Control.D} {n : Cls → Nat}
    (he : (X.tr y)[t]? = some e)
    (hσ : threadStateAt P L X y t = some (some (.inr ⟨.inl .wg0, d⟩, n)))
    {σ' : (thread P L y).D} (hσ' : threadStateAt P L X y (t + 1) = some (some σ')) :
    ∃ d1 n1, σ' = (.inr ⟨.inl .wg0, d1⟩, n1) ∧
      Wg0.Control.succ P L y (warpW L y) d e = some (some d1) := by
  rw [threadState_succ (P := P) (L := L) he, hσ] at hσ'
  change (thread P L y).next (.inr ⟨.inl .wg0, d⟩, n) e = _ at hσ'
  rw [next_frag] at hσ'
  rcases hS : (frag P L y .wg0).next d e with _ | _ | d1 <;> rw [hS] at hσ' <;>
    simp only [Option.map_none, Option.map_some, reduceCtorEq, Option.some.injEq] at hσ'
  exact ⟨d1, _, hσ'.symm, hS⟩

/-- A state of warpgroup 0 at a prefix is not `none` before a later live state. -/
theorem live_le (hFw : Follow P L X) (hy : y < L.threads) {a b : Nat} (hab : a ≤ b)
    {σ : (thread P L y).D}
    (hσ : threadStateAt P L X y b = some (some σ)) :
    ∃ σ', threadStateAt P L X y a = some (some σ') := by
  have h1 := (follow_iff.mp hFw y hy a).1
  rcases hs : threadStateAt P L X y a with _ | _ | σ'
  · rw [threadState_none_mono hs hab] at hσ
    cases hσ
  · exact absurd hs h1
  · exact ⟨σ', rfl⟩

/-- The reference invariant of a state of warpgroup 0 at the prefix's counts. -/
theorem refcore_at (hFw : Follow P L X) (hw : warp L y < 4)
    (hy : y < L.threads) {t : Nat} (hal : LaneUbFree X y t) {d : Wg0.Control.D} {n : Cls → Nat}
    (hσ : threadStateAt P L X y t = some (some (.inr ⟨.inl .wg0, d⟩, n))) :
    Wg0.RefCore L y d (fun c => ((X.tr y).take t).countP (Wg0.cls c)) := by
  rcases w0_bst_pre hFw hal hw hy hσ with ⟨d0, n0, h0, -⟩ | ⟨d0, n0, h0, hC, -⟩
  · simp at h0
  · simp only [Prod.mk.injEq, Sum.inr.injEq, Sigma.mk.inj_iff, heq_eq_eq, true_and] at h0
    obtain ⟨rfl, -⟩ := h0
    exact hC

/-- **The place grows along the lane**: between two states of warpgroup 0. -/
theorem place_mono (hFw : Follow P L X) (hw : warp L y < 4)
    (hy : y < L.threads) : ∀ (k t : Nat), LaneUbFree X y (t + k) →
    ∀ {d : Wg0.Control.D} {n : Cls → Nat},
    threadStateAt P L X y t = some (some (.inr ⟨.inl .wg0, d⟩, n)) →
    ∀ {d' : Wg0.Control.D} {n' : Cls → Nat},
    threadStateAt P L X y (t + k) = some (some (.inr ⟨.inl .wg0, d'⟩, n')) →
    Wg0.place d ≤ Wg0.place d'
  | 0, t, _, d, n, hσ, d', n', hσ' => by
    rw [Nat.add_zero, hσ] at hσ'
    simp only [Option.some.injEq, Sum.inr.injEq, Sigma.mk.inj_iff, heq_eq_eq, true_and,
      Prod.mk.injEq] at hσ'
    obtain ⟨rfl, -⟩ := hσ'
    exact Nat.le_refl _
  | k + 1, t, hal, d, n, hσ, d', n', hσ' => by
    by_cases hl : t < (X.tr y).length
    · obtain ⟨e, he⟩ : ∃ e, (X.tr y)[t]? = some e := ⟨_, List.getElem?_eq_getElem hl⟩
      obtain ⟨σ1, hσ1⟩ := live_le hFw hy (a := t + 1) (b := t + (k + 1)) (by omega) hσ'
      obtain ⟨d1, n1, rfl, hS⟩ := wg0_fwd he hσ hσ1
      have hC := refcore_at hFw hw hy (hal.mono (by omega)) hσ
      have h1 : Wg0.place d ≤ Wg0.place d1 := by
        rcases Wg0.place_next hC hS with ⟨rfl, -⟩ | h
        · exact Nat.le_refl _
        · exact h.le
      have h2 := place_mono hFw hw hy k (t + 1) (by rwa [show t + 1 + k = t + (k + 1) by omega])
        hσ1 (by rwa [show t + 1 + k = t + (k + 1) by omega])
      omega
    · rw [threadState_of_le (by omega), ← threadState_of_le (k := t) (by omega)] at hσ'
      rw [hσ] at hσ'
      simp only [Option.some.injEq, Sum.inr.injEq, Sigma.mk.inj_iff, heq_eq_eq, true_and,
        Prod.mk.injEq] at hσ'
      obtain ⟨rfl, -⟩ := hσ'
      exact Nat.le_refl _

/-- **The place grows strictly at an event that counts.** -/
theorem place_lt (hFw : Follow P L X) (hw : warp L y < 4)
    (hy : y < L.threads) {i i' : Nat} (hal : LaneUbFree X y i') {e : Event}
    (he : X.get (y, i) = some e)
    (hc : e.counts = true) (hii : i < i') {d d' : Wg0.Control.D} {n n' : Cls → Nat}
    (hσ : threadStateAt P L X y i = some (some (.inr ⟨.inl .wg0, d⟩, n)))
    (hσ' : threadStateAt P L X y i' = some (some (.inr ⟨.inl .wg0, d'⟩, n'))) :
    Wg0.place d < Wg0.place d' := by
  obtain ⟨σ1, hσ1⟩ := live_le hFw hy (a := i + 1) (b := i') (by omega) hσ'
  obtain ⟨d1, n1, rfl, hS⟩ := wg0_fwd he hσ hσ1
  have hC := refcore_at hFw hw hy (hal.mono (by omega)) hσ
  have h1 : Wg0.place d < Wg0.place d1 := by
    rcases Wg0.place_next hC hS with ⟨-, h⟩ | h
    · rw [hc] at h
      cases h
    · exact h
  have h2 := place_mono hFw hw hy (i' - (i + 1)) (i + 1)
    (by rwa [show i + 1 + (i' - (i + 1)) = i' by omega]) hσ1
    (by rwa [show i + 1 + (i' - (i + 1)) = i' by omega])
  omega

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

end

section

-- domain: consistent
public section

/-! # Warpgroup 0's states fire no undefined behaviour: the staging stores, the rescale stores,
the vote, the output

The staging stores go through generic pointers of the lane's CTA at aligned bytes; the rescale
arm's Tensor Memory stores need their 64 sources to hold 4-byte values; the vote needs its
predicate; the election, the deallocation and the output's TMA store have operands the set-up
fixes. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0
open PTX PTX.Proof Control
open PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Word

noncomputable section
set_option maxRecDepth 100000

variable {P : Params} {L : Launch} {m : Mem0} {g : Nat} {w : BitVec 64}

/-- **A weak generic store through a generic shared pointer at an aligned byte of a payload of the
element's width is no fault.** -/
theorem gen_wr_nonub {A : List Assumption} {t : TState} {a : MemAccess} {pc r x off n : Nat}
    {e : Event} {o : Option TState}
    (hk : a.kind = .store) (hsem : a.sem = .weak) (hsp : a.space = none)
    (hb : a.addr.base = .reg r 64) (ho : a.addr.off = (off : Int))
    (hchk : (a.nc || a.hints.globalOnly || a.vec == 8 || (a.vec == 4 && a.elem.width == 64)) =
      false)
    (hr : t.regs r = some (.ptr 64 true (.shared (g / L.block) (g / L.block))
      (BitVec.ofNat 64 x)))
    (hg : g < L.threads ∧ g / L.block < L.grid) (hx : x + off < 2 ^ 32)
    (hrule : a.rule = some .threadAccess) (hloc : a.locSpace? = none)
    (hw : a.elem.width / 8 ≠ 0) (hn : a.elem.width / 8 * a.vec = n)
    (hal : (x + off) % n = 0) (hsub : t.sub < a.srcs.length)
    (hall : ∀ o ∈ a.srcs, ∃ r, o = .reg r)
    (hpay : ∀ r, Opnd.reg r ∈ a.srcs → ∃ v, t.regs r = some v ∧ v.bytes = a.elem.width / 8)
    (hf : Fires pc (eventTmpl A L g t (.mem a)) e o) : ∀ f, e.kind ≠ .ub f := by
  intro f he
  have h := V5.Core.fires_ub hf he
  obtain ⟨rr, hr'⟩ := hall _ (List.getElem_mem hsub)
  have hs : a.srcs[t.sub]? = some (.reg rr) := by rw [List.getElem?_eq_getElem hsub, hr']
  obtain ⟨v, hv, hb'⟩ := hpay rr (hr' ▸ List.getElem_mem hsub)
  have hl : accessLoc L g t a = .ok ⟨.shared, g / L.block, x + off⟩ := by
    have h64 : x < 18446744073709551616 := by omega
    have hx' : (BitVec.ofNat 64 x).toNat = x := by
      rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt h64
    simp only [accessLoc, hsp, hb, ho, readReg, hr, readSharedAddress, readValue, bind,
      Except.bind, pure, Except.pure, hx', or_true, ite_true, hg, and_self]
    have hlt : x < 2 ^ 32 := by omega
    have hI : (0 : Int) ≤ (x : Int) + (off : Int) ∧ (x : Int) + (off : Int) < 2 ^ 32 := by omega
    have hT : ((x : Int) + (off : Int)).toNat = x + off := by omega
    simp only [hlt, hI, hT, ↓reduceIte, and_self]
  have hal' : ¬ (a.elem.width / 8 = 0 ∨ (x + off) % (a.elem.width / 8 * a.vec) ≠ 0) := by
    subst hn
    intro hh
    rcases hh with hh | hh
    · exact hw hh
    · exact hh hal
  simp only [eventTmpl] at h
  unfold memTmpl at h
  rw [hrule, hloc] at h
  simp only [ite_true] at h
  unfold accessTmpl at h
  rw [hk, accessAcc_of_weak hsem] at h
  simp only [hchk, Bool.false_and, Bool.false_eq_true, ↓reduceIte, bind, Except.bind, hl, elemAcc,
    hal', pure, Except.pure, hs, readValue, readReg, hv, storeValue_of_bytes hb'] at h
  cases h

/-- The staging pointer of chunk `k` is 16-byte aligned and leaves room for the chunk offsets. -/
theorem stW_bounds (hp : Pre P L m) (ht : tidOf L g < 128) {k : Nat} (hk : k < 8) :
    (∀ o, o % 16 = 0 → (stW L g k + o) % 16 = 0) ∧ ∀ o ≤ 40960, stW L g k + o < 2 ^ 32 := by
  have h := stW_eq (g := g) hp ht hk
  have hS := sharedBase_lt hp
  have h1 := hp.sharedAlignment
  have h2 := hp.sharedBase
  have hx : (k ^^^ tidOf L g % 8) < 8 := Nat.xor_lt_two_pow (n := 3) hk (Nat.mod_lt _ (by decide))
  rw [h]
  exact ⟨fun o ho => by omega, fun o ho => by omega⟩

theorem noUbAt_ost2 (hp : Pre P L m) (hg : g < L.threads ∧ g / L.block < L.grid) (d : D)
    (hs : ∃ c k, d.site = .ost2 c k) (ht : tidOf L g < 128) : W0NoUbPay P L g w d := by
  obtain ⟨c, k, hs⟩ := hs
  have hb := fun j : Nat => fun hj : j < 8 => stW_bounds (g := g) hp ht hj
  obtain ⟨s, el, a0, l0, l1, cnt, bi, vs, pv, sl, ps, vt⟩ := d
  cases hs
  fin_cases c <;> fin_cases k <;> w0_shapeS
  · change Fires _ (eventTmpl _ L g t (.mem _)) e o at hf
    intro hpay
    exact gen_wr_nonub (x := stW L g 0) (off := 0) rfl rfl rfl rfl rfl rfl
      (holds_mem hF (mem_factsFrom (by decide +kernel))) hg
      ((hb 0 (by decide)).2 _ (by decide)) (by decide)
      (by decide) (by decide) (by decide) (hb 0 (by decide) |>.1 0 (by decide))
      (by have h1 : el < 4 := hi; have h2 : t.sub = el := hsub; simp; omega) (by simp)
      (fun r hr => hpay _ rfl r hr) hf
  · change Fires _ (eventTmpl _ L g t (.mem _)) e o at hf
    intro hpay
    exact gen_wr_nonub (x := stW L g 1) (off := 0) rfl rfl rfl rfl rfl rfl
      (holds_mem hF (mem_factsFrom (by decide +kernel))) hg
      ((hb 1 (by decide)).2 _ (by decide)) (by decide)
      (by decide) (by decide) (by decide) (hb 1 (by decide) |>.1 0 (by decide))
      (by have h1 : el < 4 := hi; have h2 : t.sub = el := hsub; simp; omega) (by simp)
      (fun r hr => hpay _ rfl r hr) hf
  · change Fires _ (eventTmpl _ L g t (.mem _)) e o at hf
    intro hpay
    exact gen_wr_nonub (x := stW L g 2) (off := 0) rfl rfl rfl rfl rfl rfl
      (holds_mem hF (mem_factsFrom (by decide +kernel))) hg
      ((hb 2 (by decide)).2 _ (by decide)) (by decide)
      (by decide) (by decide) (by decide) (hb 2 (by decide) |>.1 0 (by decide))
      (by have h1 : el < 4 := hi; have h2 : t.sub = el := hsub; simp; omega) (by simp)
      (fun r hr => hpay _ rfl r hr) hf
  · change Fires _ (eventTmpl _ L g t (.mem _)) e o at hf
    intro hpay
    exact gen_wr_nonub (x := stW L g 3) (off := 0) rfl rfl rfl rfl rfl rfl
      (holds_mem hF (mem_factsFrom (by decide +kernel))) hg
      ((hb 3 (by decide)).2 _ (by decide)) (by decide)
      (by decide) (by decide) (by decide) (hb 3 (by decide) |>.1 0 (by decide))
      (by have h1 : el < 4 := hi; have h2 : t.sub = el := hsub; simp; omega) (by simp)
      (fun r hr => hpay _ rfl r hr) hf
  · change Fires _ (eventTmpl _ L g t (.mem _)) e o at hf
    intro hpay
    exact gen_wr_nonub (x := stW L g 4) (off := 0) rfl rfl rfl rfl rfl rfl
      (holds_mem hF (mem_factsFrom (by decide +kernel))) hg
      ((hb 4 (by decide)).2 _ (by decide)) (by decide)
      (by decide) (by decide) (by decide) (hb 4 (by decide) |>.1 0 (by decide))
      (by have h1 : el < 4 := hi; have h2 : t.sub = el := hsub; simp; omega) (by simp)
      (fun r hr => hpay _ rfl r hr) hf
  · change Fires _ (eventTmpl _ L g t (.mem _)) e o at hf
    intro hpay
    exact gen_wr_nonub (x := stW L g 5) (off := 0) rfl rfl rfl rfl rfl rfl
      (holds_mem hF (mem_factsFrom (by decide +kernel))) hg
      ((hb 5 (by decide)).2 _ (by decide)) (by decide)
      (by decide) (by decide) (by decide) (hb 5 (by decide) |>.1 0 (by decide))
      (by have h1 : el < 4 := hi; have h2 : t.sub = el := hsub; simp; omega) (by simp)
      (fun r hr => hpay _ rfl r hr) hf
  · change Fires _ (eventTmpl _ L g t (.mem _)) e o at hf
    intro hpay
    exact gen_wr_nonub (x := stW L g 6) (off := 0) rfl rfl rfl rfl rfl rfl
      (holds_mem hF (mem_factsFrom (by decide +kernel))) hg
      ((hb 6 (by decide)).2 _ (by decide)) (by decide)
      (by decide) (by decide) (by decide) (hb 6 (by decide) |>.1 0 (by decide))
      (by have h1 : el < 4 := hi; have h2 : t.sub = el := hsub; simp; omega) (by simp)
      (fun r hr => hpay _ rfl r hr) hf
  · change Fires _ (eventTmpl _ L g t (.mem _)) e o at hf
    intro hpay
    exact gen_wr_nonub (x := stW L g 7) (off := 0) rfl rfl rfl rfl rfl rfl
      (holds_mem hF (mem_factsFrom (by decide +kernel))) hg
      ((hb 7 (by decide)).2 _ (by decide)) (by decide)
      (by decide) (by decide) (by decide) (hb 7 (by decide) |>.1 0 (by decide))
      (by have h1 : el < 4 := hi; have h2 : t.sub = el := hsub; simp; omega) (by simp)
      (fun r hr => hpay _ rfl r hr) hf
  · change Fires _ (eventTmpl _ L g t (.mem _)) e o at hf
    intro hpay
    exact gen_wr_nonub (x := stW L g 0) (off := 8192) rfl rfl rfl rfl rfl rfl
      (holds_mem hF (mem_factsFrom (by decide +kernel))) hg
      ((hb 0 (by decide)).2 _ (by decide)) (by decide)
      (by decide) (by decide) (by decide) (hb 0 (by decide) |>.1 8192 (by decide))
      (by have h1 : el < 4 := hi; have h2 : t.sub = el := hsub; simp; omega) (by simp)
      (fun r hr => hpay _ rfl r hr) hf
  · change Fires _ (eventTmpl _ L g t (.mem _)) e o at hf
    intro hpay
    exact gen_wr_nonub (x := stW L g 1) (off := 8192) rfl rfl rfl rfl rfl rfl
      (holds_mem hF (mem_factsFrom (by decide +kernel))) hg
      ((hb 1 (by decide)).2 _ (by decide)) (by decide)
      (by decide) (by decide) (by decide) (hb 1 (by decide) |>.1 8192 (by decide))
      (by have h1 : el < 4 := hi; have h2 : t.sub = el := hsub; simp; omega) (by simp)
      (fun r hr => hpay _ rfl r hr) hf
  · change Fires _ (eventTmpl _ L g t (.mem _)) e o at hf
    intro hpay
    exact gen_wr_nonub (x := stW L g 2) (off := 8192) rfl rfl rfl rfl rfl rfl
      (holds_mem hF (mem_factsFrom (by decide +kernel))) hg
      ((hb 2 (by decide)).2 _ (by decide)) (by decide)
      (by decide) (by decide) (by decide) (hb 2 (by decide) |>.1 8192 (by decide))
      (by have h1 : el < 4 := hi; have h2 : t.sub = el := hsub; simp; omega) (by simp)
      (fun r hr => hpay _ rfl r hr) hf
  · change Fires _ (eventTmpl _ L g t (.mem _)) e o at hf
    intro hpay
    exact gen_wr_nonub (x := stW L g 3) (off := 8192) rfl rfl rfl rfl rfl rfl
      (holds_mem hF (mem_factsFrom (by decide +kernel))) hg
      ((hb 3 (by decide)).2 _ (by decide)) (by decide)
      (by decide) (by decide) (by decide) (hb 3 (by decide) |>.1 8192 (by decide))
      (by have h1 : el < 4 := hi; have h2 : t.sub = el := hsub; simp; omega) (by simp)
      (fun r hr => hpay _ rfl r hr) hf
  · change Fires _ (eventTmpl _ L g t (.mem _)) e o at hf
    intro hpay
    exact gen_wr_nonub (x := stW L g 4) (off := 8192) rfl rfl rfl rfl rfl rfl
      (holds_mem hF (mem_factsFrom (by decide +kernel))) hg
      ((hb 4 (by decide)).2 _ (by decide)) (by decide)
      (by decide) (by decide) (by decide) (hb 4 (by decide) |>.1 8192 (by decide))
      (by have h1 : el < 4 := hi; have h2 : t.sub = el := hsub; simp; omega) (by simp)
      (fun r hr => hpay _ rfl r hr) hf
  · change Fires _ (eventTmpl _ L g t (.mem _)) e o at hf
    intro hpay
    exact gen_wr_nonub (x := stW L g 5) (off := 8192) rfl rfl rfl rfl rfl rfl
      (holds_mem hF (mem_factsFrom (by decide +kernel))) hg
      ((hb 5 (by decide)).2 _ (by decide)) (by decide)
      (by decide) (by decide) (by decide) (hb 5 (by decide) |>.1 8192 (by decide))
      (by have h1 : el < 4 := hi; have h2 : t.sub = el := hsub; simp; omega) (by simp)
      (fun r hr => hpay _ rfl r hr) hf
  · change Fires _ (eventTmpl _ L g t (.mem _)) e o at hf
    intro hpay
    exact gen_wr_nonub (x := stW L g 6) (off := 8192) rfl rfl rfl rfl rfl rfl
      (holds_mem hF (mem_factsFrom (by decide +kernel))) hg
      ((hb 6 (by decide)).2 _ (by decide)) (by decide)
      (by decide) (by decide) (by decide) (hb 6 (by decide) |>.1 8192 (by decide))
      (by have h1 : el < 4 := hi; have h2 : t.sub = el := hsub; simp; omega) (by simp)
      (fun r hr => hpay _ rfl r hr) hf
  · change Fires _ (eventTmpl _ L g t (.mem _)) e o at hf
    intro hpay
    exact gen_wr_nonub (x := stW L g 7) (off := 8192) rfl rfl rfl rfl rfl rfl
      (holds_mem hF (mem_factsFrom (by decide +kernel))) hg
      ((hb 7 (by decide)).2 _ (by decide)) (by decide)
      (by decide) (by decide) (by decide) (hb 7 (by decide) |>.1 8192 (by decide))
      (by have h1 : el < 4 := hi; have h2 : t.sub = el := hsub; simp; omega) (by simp)
      (fun r hr => hpay _ rfl r hr) hf
  · change Fires _ (eventTmpl _ L g t (.mem _)) e o at hf
    intro hpay
    exact gen_wr_nonub (x := stW L g 0) (off := 32768) rfl rfl rfl rfl rfl rfl
      (holds_mem hF (mem_factsFrom (by decide +kernel))) hg
      ((hb 0 (by decide)).2 _ (by decide)) (by decide)
      (by decide) (by decide) (by decide) (hb 0 (by decide) |>.1 32768 (by decide))
      (by have h1 : el < 4 := hi; have h2 : t.sub = el := hsub; simp; omega) (by simp)
      (fun r hr => hpay _ rfl r hr) hf
  · change Fires _ (eventTmpl _ L g t (.mem _)) e o at hf
    intro hpay
    exact gen_wr_nonub (x := stW L g 1) (off := 32768) rfl rfl rfl rfl rfl rfl
      (holds_mem hF (mem_factsFrom (by decide +kernel))) hg
      ((hb 1 (by decide)).2 _ (by decide)) (by decide)
      (by decide) (by decide) (by decide) (hb 1 (by decide) |>.1 32768 (by decide))
      (by have h1 : el < 4 := hi; have h2 : t.sub = el := hsub; simp; omega) (by simp)
      (fun r hr => hpay _ rfl r hr) hf
  · change Fires _ (eventTmpl _ L g t (.mem _)) e o at hf
    intro hpay
    exact gen_wr_nonub (x := stW L g 2) (off := 32768) rfl rfl rfl rfl rfl rfl
      (holds_mem hF (mem_factsFrom (by decide +kernel))) hg
      ((hb 2 (by decide)).2 _ (by decide)) (by decide)
      (by decide) (by decide) (by decide) (hb 2 (by decide) |>.1 32768 (by decide))
      (by have h1 : el < 4 := hi; have h2 : t.sub = el := hsub; simp; omega) (by simp)
      (fun r hr => hpay _ rfl r hr) hf
  · change Fires _ (eventTmpl _ L g t (.mem _)) e o at hf
    intro hpay
    exact gen_wr_nonub (x := stW L g 3) (off := 32768) rfl rfl rfl rfl rfl rfl
      (holds_mem hF (mem_factsFrom (by decide +kernel))) hg
      ((hb 3 (by decide)).2 _ (by decide)) (by decide)
      (by decide) (by decide) (by decide) (hb 3 (by decide) |>.1 32768 (by decide))
      (by have h1 : el < 4 := hi; have h2 : t.sub = el := hsub; simp; omega) (by simp)
      (fun r hr => hpay _ rfl r hr) hf
  · change Fires _ (eventTmpl _ L g t (.mem _)) e o at hf
    intro hpay
    exact gen_wr_nonub (x := stW L g 4) (off := 32768) rfl rfl rfl rfl rfl rfl
      (holds_mem hF (mem_factsFrom (by decide +kernel))) hg
      ((hb 4 (by decide)).2 _ (by decide)) (by decide)
      (by decide) (by decide) (by decide) (hb 4 (by decide) |>.1 32768 (by decide))
      (by have h1 : el < 4 := hi; have h2 : t.sub = el := hsub; simp; omega) (by simp)
      (fun r hr => hpay _ rfl r hr) hf
  · change Fires _ (eventTmpl _ L g t (.mem _)) e o at hf
    intro hpay
    exact gen_wr_nonub (x := stW L g 5) (off := 32768) rfl rfl rfl rfl rfl rfl
      (holds_mem hF (mem_factsFrom (by decide +kernel))) hg
      ((hb 5 (by decide)).2 _ (by decide)) (by decide)
      (by decide) (by decide) (by decide) (hb 5 (by decide) |>.1 32768 (by decide))
      (by have h1 : el < 4 := hi; have h2 : t.sub = el := hsub; simp; omega) (by simp)
      (fun r hr => hpay _ rfl r hr) hf
  · change Fires _ (eventTmpl _ L g t (.mem _)) e o at hf
    intro hpay
    exact gen_wr_nonub (x := stW L g 6) (off := 32768) rfl rfl rfl rfl rfl rfl
      (holds_mem hF (mem_factsFrom (by decide +kernel))) hg
      ((hb 6 (by decide)).2 _ (by decide)) (by decide)
      (by decide) (by decide) (by decide) (hb 6 (by decide) |>.1 32768 (by decide))
      (by have h1 : el < 4 := hi; have h2 : t.sub = el := hsub; simp; omega) (by simp)
      (fun r hr => hpay _ rfl r hr) hf
  · change Fires _ (eventTmpl _ L g t (.mem _)) e o at hf
    intro hpay
    exact gen_wr_nonub (x := stW L g 7) (off := 32768) rfl rfl rfl rfl rfl rfl
      (holds_mem hF (mem_factsFrom (by decide +kernel))) hg
      ((hb 7 (by decide)).2 _ (by decide)) (by decide)
      (by decide) (by decide) (by decide) (hb 7 (by decide) |>.1 32768 (by decide))
      (by have h1 : el < 4 := hi; have h2 : t.sub = el := hsub; simp; omega) (by simp)
      (fun r hr => hpay _ rfl r hr) hf
  · change Fires _ (eventTmpl _ L g t (.mem _)) e o at hf
    intro hpay
    exact gen_wr_nonub (x := stW L g 0) (off := 40960) rfl rfl rfl rfl rfl rfl
      (holds_mem hF (mem_factsFrom (by decide +kernel))) hg
      ((hb 0 (by decide)).2 _ (by decide)) (by decide)
      (by decide) (by decide) (by decide) (hb 0 (by decide) |>.1 40960 (by decide))
      (by have h1 : el < 4 := hi; have h2 : t.sub = el := hsub; simp; omega) (by simp)
      (fun r hr => hpay _ rfl r hr) hf
  · change Fires _ (eventTmpl _ L g t (.mem _)) e o at hf
    intro hpay
    exact gen_wr_nonub (x := stW L g 1) (off := 40960) rfl rfl rfl rfl rfl rfl
      (holds_mem hF (mem_factsFrom (by decide +kernel))) hg
      ((hb 1 (by decide)).2 _ (by decide)) (by decide)
      (by decide) (by decide) (by decide) (hb 1 (by decide) |>.1 40960 (by decide))
      (by have h1 : el < 4 := hi; have h2 : t.sub = el := hsub; simp; omega) (by simp)
      (fun r hr => hpay _ rfl r hr) hf
  · change Fires _ (eventTmpl _ L g t (.mem _)) e o at hf
    intro hpay
    exact gen_wr_nonub (x := stW L g 2) (off := 40960) rfl rfl rfl rfl rfl rfl
      (holds_mem hF (mem_factsFrom (by decide +kernel))) hg
      ((hb 2 (by decide)).2 _ (by decide)) (by decide)
      (by decide) (by decide) (by decide) (hb 2 (by decide) |>.1 40960 (by decide))
      (by have h1 : el < 4 := hi; have h2 : t.sub = el := hsub; simp; omega) (by simp)
      (fun r hr => hpay _ rfl r hr) hf
  · change Fires _ (eventTmpl _ L g t (.mem _)) e o at hf
    intro hpay
    exact gen_wr_nonub (x := stW L g 3) (off := 40960) rfl rfl rfl rfl rfl rfl
      (holds_mem hF (mem_factsFrom (by decide +kernel))) hg
      ((hb 3 (by decide)).2 _ (by decide)) (by decide)
      (by decide) (by decide) (by decide) (hb 3 (by decide) |>.1 40960 (by decide))
      (by have h1 : el < 4 := hi; have h2 : t.sub = el := hsub; simp; omega) (by simp)
      (fun r hr => hpay _ rfl r hr) hf
  · change Fires _ (eventTmpl _ L g t (.mem _)) e o at hf
    intro hpay
    exact gen_wr_nonub (x := stW L g 4) (off := 40960) rfl rfl rfl rfl rfl rfl
      (holds_mem hF (mem_factsFrom (by decide +kernel))) hg
      ((hb 4 (by decide)).2 _ (by decide)) (by decide)
      (by decide) (by decide) (by decide) (hb 4 (by decide) |>.1 40960 (by decide))
      (by have h1 : el < 4 := hi; have h2 : t.sub = el := hsub; simp; omega) (by simp)
      (fun r hr => hpay _ rfl r hr) hf
  · change Fires _ (eventTmpl _ L g t (.mem _)) e o at hf
    intro hpay
    exact gen_wr_nonub (x := stW L g 5) (off := 40960) rfl rfl rfl rfl rfl rfl
      (holds_mem hF (mem_factsFrom (by decide +kernel))) hg
      ((hb 5 (by decide)).2 _ (by decide)) (by decide)
      (by decide) (by decide) (by decide) (hb 5 (by decide) |>.1 40960 (by decide))
      (by have h1 : el < 4 := hi; have h2 : t.sub = el := hsub; simp; omega) (by simp)
      (fun r hr => hpay _ rfl r hr) hf
  · change Fires _ (eventTmpl _ L g t (.mem _)) e o at hf
    intro hpay
    exact gen_wr_nonub (x := stW L g 6) (off := 40960) rfl rfl rfl rfl rfl rfl
      (holds_mem hF (mem_factsFrom (by decide +kernel))) hg
      ((hb 6 (by decide)).2 _ (by decide)) (by decide)
      (by decide) (by decide) (by decide) (hb 6 (by decide) |>.1 40960 (by decide))
      (by have h1 : el < 4 := hi; have h2 : t.sub = el := hsub; simp; omega) (by simp)
      (fun r hr => hpay _ rfl r hr) hf
  · change Fires _ (eventTmpl _ L g t (.mem _)) e o at hf
    intro hpay
    exact gen_wr_nonub (x := stW L g 7) (off := 40960) rfl rfl rfl rfl rfl rfl
      (holds_mem hF (mem_factsFrom (by decide +kernel))) hg
      ((hb 7 (by decide)).2 _ (by decide)) (by decide)
      (by decide) (by decide) (by decide) (hb 7 (by decide) |>.1 40960 (by decide))
      (by have h1 : el < 4 := hi; have h2 : t.sub = el := hsub; simp; omega) (by simp)
      (fun r hr => hpay _ rfl r hr) hf

/-! ### The rescale arm's stores -/

/-- What a Tensor Memory store's payload needs: its sources hold 4-byte values. -/
@[expose]
def PayTc (t : TState) (ins : Instr) : Prop :=
  ∀ ta ss sh, ins.op = .tcSt ta ss sh → ∀ r, Opnd.reg r ∈ ss →
    ∃ v, t.regs r = some v ∧ v.bytes = 4

/-- The obligation of a Tensor Memory store site. -/
abbrev W0NoUbTc (P : Params) (L : Launch) (g : Nat) (w : BitVec 64) (d : D) : Prop :=
  ∀ {t : TState} {ins : Instr} {e : Event} {o : Option TState},
    (Control.sites P L g w).AtD d t → (Control.sites P L g w).inv d →
    kernel.code[(Control.sites P L g w).pc d]? = some ins →
    Fires ((Control.sites P L g w).pc d) (eventTmpl Assumptions.all L g t ins.op) e o →
    PayTc t ins → ∀ f, e.kind ≠ .ub f

theorem tcst_nonub {A : List Assumption} {t : TState} {ss : List Opnd} {ta a pc : Nat}
    {e : Event} {o : Option TState} (hb : L.block % 32 = 0)
    (hn : TcShape.s32x32b.countOk ss.length = true) (hr : t.regs ta = some (b32 a))
    (ha : a < 2 ^ 16) (hs : TcShape.s32x32b.splitOk a = true)
    (hall : ∀ o ∈ ss, ∃ r, o = .reg r)
    (hpay : ∀ r, Opnd.reg r ∈ ss → ∃ v, t.regs r = some v ∧ v.bytes = 4)
    (hf : Fires pc (eventTmpl A L g t (.tcSt ta ss .s32x32b)) e o) : ∀ f, e.kind ≠ .ub f := by
  have hread (args : List Opnd) (hm : ∀ op ∈ args, op ∈ ss) :
      ∃ vals, args.mapM (readValue L g t 32) = .ok vals ∧
        vals.all (·.bytes = 4) = true := by
    induction args with
    | nil => exact ⟨[], rfl, rfl⟩
    | cons op rest ih =>
      obtain ⟨r, rfl⟩ := hall op (hm op (by simp))
      obtain ⟨v, hv, h4⟩ := hpay r (hm _ (by simp))
      obtain ⟨vs, hvs, h4s⟩ := ih (fun op hop => hm op (List.mem_cons_of_mem _ hop))
      exact ⟨v :: vs, by simp [List.mapM_cons, readValue, readReg, hv, hvs, bind,
        Except.bind, pure, Except.pure], by simp [h4, h4s]⟩
  obtain ⟨vals, hv, h4⟩ := hread ss fun _ h => h
  have haddr := tcDataAddressOk_of_row_zero (L := L) (g := g) hs (Nat.div_eq_of_lt ha)
  have storeTmpl (u : TState) (hu : u.regs = t.regs) :
      tcTmpl L g u (.tcSt ta ss .s32x32b) = .tc (.st a vals .s32x32b) (PTX.next u) := by
    have hru : u.regs ta = some (b32 a) := by rw [hu, hr]
    have hru' : readValue L g u 32 = readValue L g t 32 := by
      funext op
      cases op <;> simp only [readValue, readBits, readReg, hu]
    rw [tcTmpl_tcSt_plain (by intro s h; cases h), hru']
    simp only [ofExec, V5.Core.readBits_b32 hru (show a < 2 ^ 32 by omega),
      V5.Core.toNat_ofNat_lt (show a < 2 ^ 64 by omega), hb, hn, haddr, hv, h4,
      ↓reduceIte, bind, Except.bind, pure, Except.pure]
  have hTc : ∃ kind u, eventTmpl A L g t (.tcSt ta ss .s32x32b) = .tc kind u := by
    cases hw : A.any (·.tcStWaitLd t.pc)
    · exact ⟨_, _, (eventTmpl_tcSt_noWait hw).trans (storeTmpl t rfl)⟩
    · by_cases hsub : t.sub = 0
      · exact ⟨_, _, eventTmpl_tcSt_wait hw hsub hb⟩
      · exact ⟨_, _, (eventTmpl_tcSt_afterWait hw hsub).trans (storeTmpl _ rfl)⟩
  obtain ⟨kind, u, hm⟩ := hTc
  rw [hm] at hf
  obtain ⟨rfl, _⟩ := hf
  intro _ hk
  cases hk

theorem noUbAt_rst (hp : Pre P L m) (d : D) (hs : ∃ c, d.site = .rst c) : W0NoUbTc P L g w d := by
  obtain ⟨c, hs⟩ := hs
  have hb : L.block % 32 = 0 := by rw [hp.block]
  obtain ⟨s, el, a0, l0, l1, cnt, bi, vs, pv, sl, ps, vt⟩ := d
  cases hs
  fin_cases c <;> w0_shape
  · change Fires _ (eventTmpl _ L g t (.tcSt _ _ _)) e o at hf
    intro hpay
    exact tcst_nonub hb (by decide) (out_reg 1263) (by decide) (by decide) (by simp)
      (fun r hr => hpay _ _ _ rfl r hr) hf
  · change Fires _ (eventTmpl _ L g t (.tcSt _ _ _)) e o at hf
    intro hpay
    exact tcst_nonub hb (by decide) (out_reg 1392) (by decide) (by decide) (by simp)
      (fun r hr => hpay _ _ _ rfl r hr) hf
  · change Fires _ (eventTmpl _ L g t (.tcSt _ _ _)) e o at hf
    intro hpay
    exact tcst_nonub hb (by decide) (out_reg 1521) (by decide) (by decide) (by simp)
      (fun r hr => hpay _ _ _ rfl r hr) hf
  · change Fires _ (eventTmpl _ L g t (.tcSt _ _ _)) e o at hf
    intro hpay
    exact tcst_nonub hb (by decide) (out_reg 1650) (by decide) (by decide) (by simp)
      (fun r hr => hpay _ _ _ rfl r hr) hf

/-! ### The vote -/

/-- A full-mask `vote.any` of a predicate register is no fault. -/
theorem vote_any_ok {A : List Assumption} {t : TState} {dv a r : Nat} {neg : Bool}
    {ty : Option DType} {p : Bool} (hr : t.regs r = some (b32 4294967295))
    (hp : t.regs a = some (.pred p)) (hw : warpSize L g = 32) (f : Fault) :
    eventTmpl A L g t (.warp ⟨.vote .any neg, ty, [some dv], [.reg a], some (.reg r)⟩) ≠
      .ub f := by
  have hm := V5.Core.electMember_full (Nat.mod_lt (g % L.block) (show 0 < 32 by decide))
  have hw' : maskInWarp L g 4294967295 := by
    unfold maskInWarp; rw [hw]; decide
  have hw2 : (truncBits 32 (BitVec.ofNat 64 4294967295)).toNat = 4294967295 := by decide
  have hw : eventTmpl A L g t (.warp ⟨.vote .any neg, ty, [some dv], [.reg a], some (.reg r)⟩) =
      voteModeTmpl L g t .any dv a neg (.reg r) := rfl
  rw [hw]
  simp only [voteModeTmpl, readBits, readReg, readPred, hr, hp, b32, bind, Except.bind, pure,
    Except.pure, hw2]
  simp [PTX.laneOf, hm, hw']

/-- Every lane of a launch of the kernel's blocks is in a whole warp. -/
theorem warpSize_eq (hp : Pre P L m) : warpSize L g = 32 := by
  unfold warpSize
  rw [hp.block]
  omega

/-- What the vote's payload needs: its predicate register holds a predicate. -/
@[expose]
def PayVote (t : TState) (ins : Instr) : Prop :=
  ∀ wi, ins.op = .warp wi → ∀ r, Opnd.reg r ∈ wi.srcs → ∃ p, t.regs r = some (.pred p)

/-- The obligation of the vote. -/
abbrev W0NoUbVote (P : Params) (L : Launch) (g : Nat) (w : BitVec 64) (d : D) : Prop :=
  ∀ {t : TState} {ins : Instr} {e : Event} {o : Option TState},
    (Control.sites P L g w).AtD d t → (Control.sites P L g w).inv d →
    kernel.code[(Control.sites P L g w).pc d]? = some ins →
    Fires ((Control.sites P L g w).pc d) (eventTmpl Assumptions.all L g t ins.op) e o →
    PayVote t ins → ∀ f, e.kind ≠ .ub f

theorem noUbAt_vote (hp : Pre P L m) (d : D) (hs : d.site = .vote) : W0NoUbVote P L g w d := by
  obtain ⟨s, el, a0, l0, l1, cnt, bi, vs, pv, sl, ps, vt⟩ := d
  cases hs
  w0_shape
  intro hpay f hk
  obtain ⟨pr, hpr⟩ := hpay _ rfl 109 (by simp)
  exact vote_any_ok (out_reg 1112) hpr (warpSize_eq hp) f (V5.Core.fires_ub hf hk)

/-! ### The output -/

theorem noUbAt_oel (d : D) (hs : ∃ c, d.site = .oel c) : W0NoUbAt P L g w d := by
  obtain ⟨s, el, a0, l0, l1, cnt, bi, vs, pv, sl, ps, vt⟩ := d
  obtain ⟨c, hs⟩ := hs
  cases hs
  fin_cases c <;> w0_shape
  · exact fun f hk => V5.Core.elect_ok (out_reg 1912) f (V5.Core.fires_ub hf hk)
  · exact fun f hk => V5.Core.elect_ok (out_reg 2081) f (V5.Core.fires_ub hf hk)
  · exact fun f hk => V5.Core.elect_ok (out_reg 2250) f (V5.Core.fires_ub hf hk)
  · exact fun f hk => V5.Core.elect_ok (out_reg 2420) f (V5.Core.fires_ub hf hk)

theorem noUbAt_dealloc (hp : Pre P L m) (d : D) (hs : d.site = .dealloc) :
    W0NoUbAt P L g w d := by
  obtain ⟨s, el, a0, l0, l1, cnt, bi, vs, pv, sl, ps, vt⟩ := d
  cases hs
  w0_shape
  have ha : t.regs 2427 = some (b32 0) := out_reg 2427
  have hn : t.regs 2428 = some (b32 512) := out_reg 2428
  have hbase := V5.Core.readBits_b32 (L := L) (g := g) ha (by decide)
  have hsize := V5.Core.readBits_b32 (L := L) (g := g) hn (by decide)
  have hb : L.block % 32 = 0 := by rw [hp.block]
  intro f hk
  have hu := V5.Core.fires_ub hf hk
  simp only [eventTmpl, tcTmpl, hbase, hsize, hb, bind, Except.bind, pure, Except.pure,
    ↓reduceIte] at hu
  simp [Tmem.validColumns, ofExec, BitVec.toNat_ofNat] at hu

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0

end

section

-- domain: consistent
public section

/-! # Warpgroup 0's output store fires no undefined behaviour

The tile store of an output chunk: the map operand is the output map's descriptor slot of
`param_1` (`Pre.mapOBind`, valid), the source is a 128-byte aligned shared word of the lane's
CTA, the four coordinates are below `2 ^ 31` and the first is a multiple of 8 (a 16-byte origin
of two-byte elements). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0
open PTX PTX.Proof Control
open PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Word

noncomputable section
set_option maxRecDepth 100000

variable {P : Params} {L : Launch} {m : Mem0} {g : Nat} {w : BitVec 64}

theorem readBits32_of {t : TState} {r wd : Nat} {x : BitVec 64}
    (h : t.regs r = some (.bits wd x)) : readBits L g t 32 (.reg r) = .ok (truncBits 32 x) := by
  simp [readBits, readReg, h, bind, Except.bind, pure, Except.pure]

/-- A word that is a multiple of 8 is a multiple of 16 bytes as a two-byte element origin. -/
theorem origin_align {w : Nat} (h : w % 8 = 0) (h1 : w < 2 ^ 31) :
    (BitVec.ofNat 32 w).toInt * 2 % 16 = 0 := by
  rw [BitVec.toInt_eq_toNat_cond]
  simp only [BitVec.toNat_ofNat]
  split_ifs <;> omega

/-- **The output store's operand checks pass.** -/
theorem otma_nonub (hp : Pre P L m) {A : List Assumption} {t : TState} {rx ry src : Nat}
    {sx X Y cx cy : BitVec 64} {pc : Nat} {e : Event} {o : Option TState}
    (hf : Fires pc (eventTmpl A L g t
      (.cpTensorStore (.reg 3832) [.reg rx, .reg ry, .reg 459, .reg 460] src 0 none .tile none))
      e o)
    (hs : t.regs src = some (.bits 32 sx)) (hal : (smLoc L g sx 0).addr % 128 = 0)
    (hm : t.regs 3832 = some (.bits 64 (BitVec.ofNat 64 (P.param1Base + 512))))
    (hx : t.regs rx = some (.bits 32 X)) (hx1 : X.toNat < 2 ^ 31) (hx8 : X.toNat % 8 = 0)
    (hy : t.regs ry = some (.bits 32 Y)) (hy1 : Y.toNat < 2 ^ 31)
    (hcx : t.regs 459 = some (.bits 32 cx)) (hcx1 : cx.toNat < 2 ^ 31)
    (hcy : t.regs 460 = some (.bits 32 cy)) (hcy1 : cy.toNat < 2 ^ 31) :
    ∀ f, e.kind ≠ .ub f := by
  intro f he
  have h := V5.Core.fires_ub hf he
  have h64 : (BitVec.ofNat 64 (P.param1Base + 512)).toNat = P.param1Base + 512 := by
    have := hp.param1Range
    simp only [BitVec.toNat_ofNat]
    omega
  have hal64 := hp.param1Align
  have hmap : tensorMap L g t (.reg 3832) [.reg rx, .reg ry, .reg 459, .reg 460] .tile =
      .ok (P.param1Base + 512,
        ⟨3, mapO P.outBase 512 32768 (P.s_q * 32768) P.s_q P.b .zero P.oClass⟩) := by
    unfold tensorMap
    have h1 : (P.param1Base + 512) % 64 = 0 := by omega
    have hcrd : TensorMode.tile.coordinates 3 = 4 := rfl
    simp only [bind, Except.bind, pure, Except.pure, tensorMapAddress_regBits hm, h64, h1,
      ↓reduceIte, hp.mapOBind, List.length_cons, List.length_nil, hcrd,
      Geometry.mapO_valid_of_pre hp, true_or]
  have hsl : sharedEffAddr L g t false src 0 =
      .ok ⟨.shared, g / L.block, (truncBits 32 sx).toNat⟩ := by
    simp [sharedEffAddr, readReg, hs, readBits, bind, Except.bind, pure, Except.pure, truncBits]
  have hvs : [Opnd.reg rx, .reg ry, .reg 459, .reg 460].mapM (readBits L g t 32) =
      .ok [truncBits 32 X, truncBits 32 Y, truncBits 32 cx, truncBits 32 cy] := by
    simp only [List.mapM_cons, List.mapM_nil, readBits32_of hx, readBits32_of hy,
      readBits32_of hcx, readBits32_of hcy, bind, Except.bind, pure, Except.pure]
  have hal' : (truncBits 32 sx).toNat % 128 = 0 := by
    simpa [smLoc, truncBits] using hal
  have t32 : ∀ z : BitVec 64, z.toNat < 2 ^ 31 → (truncBits 32 z).toNat = z.toNat := by
    intro z hz
    simp only [truncBits, BitVec.toNat_ofNat]
    omega
  have hnn : ∀ axis : Fin 4, 0 ≤ (BitVec.ofNat 32 ([truncBits 32 X, truncBits 32 Y,
      truncBits 32 cx, truncBits 32 cy].getD axis.val 0).toNat).toInt := by
    intro axis
    have h (n : Nat) (hn : n < 2 ^ 31) : 0 ≤ (BitVec.ofNat 32 n).toInt := by
      rw [BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      split_ifs <;> omega
    apply h
    fin_cases axis <;> simp [t32 _ hx1, t32 _ hy1, t32 _ hcx1, t32 _ hcy1] <;> omega
  have hbox : TensorDescriptor.BoxAligned
      (mapO P.outBase 512 32768 (P.s_q * 32768) P.s_q P.b .zero P.oClass)
      (fun axis : Fin 4 => (BitVec.ofNat 32 ([truncBits 32 X, truncBits 32 Y, truncBits 32 cx,
        truncBits 32 cy].getD axis.val 0).toNat).toInt) := by
    simp only [TensorDescriptor.BoxAligned]
    simp [mapO, encodeTiled, TensorDescriptor.Format.bytes, truncBits]
    have e : X.toNat % 4294967296 % 18446744073709551616 = X.toNat := by omega
    rw [e]
    exact origin_align hx8 hx1
  have hbox' := (requireBoxAligned_eq_ok _ _).2 hbox
  simp only [eventTmpl, tensorStoreTmpl, tensorStoreSpec, cachePolicyRead, hmap, hsl, hvs, bind,
    Except.bind, pure, Except.pure, Option.all, hal', ↓reduceIte, hnn, implies_true, true_or,
    hbox', TensorMode.transfer, TensorMode.rowCoordinates] at h
  simp [ofExec] at h

/-- The coordinates of the output chunks for a warp word below 4. -/
theorem otma_cols {w : BitVec 64} (hw : w.toNat < 4) :
    (shl w 7).toNat < 2 ^ 31 ∧ (shl w 7).toNat % 8 = 0 ∧
    (addi (shl (shl w 1) 6) 64).toNat < 2 ^ 31 ∧ (addi (shl (shl w 1) 6) 64).toNat % 8 = 0 ∧
    (addi (shl (shl w 1) 6) 256).toNat < 2 ^ 31 ∧ (addi (shl (shl w 1) 6) 256).toNat % 8 = 0 ∧
    (addi (shl (shl w 1) 6) 320).toNat < 2 ^ 31 ∧ (addi (shl (shl w 1) 6) 320).toNat % 8 = 0 := by
  obtain h | h | h | h : w.toNat = 0 ∨ w.toNat = 1 ∨ w.toNat = 2 ∨ w.toNat = 3 := by omega
  · obtain rfl : w = 0 := BitVec.eq_of_toNat_eq (by simpa using h)
    decide
  · obtain rfl : w = 1 := BitVec.eq_of_toNat_eq (by simpa using h)
    decide
  · obtain rfl : w = 2 := BitVec.eq_of_toNat_eq (by simpa using h)
    decide
  · obtain rfl : w = 3 := BitVec.eq_of_toNat_eq (by simpa using h)
    decide

theorem noUbAt_otma (hp : Pre P L m) (d : D) (hs : ∃ c, d.site = .otma c)
    (hw : w = warpW L g) (ht : tidOf L g < 128) : W0NoUbAt P L g w d := by
  obtain ⟨c, hs⟩ := hs
  have hal : ∀ c : Fin 4, (smLoc L g (otmaW L (warpW L g) c) 0).addr % 128 = 0 := fun c =>
    wsLoc_al hp (otma_loc (g := g) hp ht c) (n := 128) (by decide)
      (by fin_cases c <;> simp [MemRow.wg0OutOff] <;> omega)
  have hwl : (warpW L g).toNat < 4 := by
    simp only [warpW, warpOf, BitVec.toNat_ofNat]
    omega
  have hcx : ∀ x : BitVec 64, x = BitVec.ofNat 64 (ctaidX L g) → x.toNat < 2 ^ 31 := by
    rintro x rfl
    have := ctaid_lt hp g
    have := hp.sqLt
    simp only [BitVec.toNat_ofNat]
    omega
  have hcy : ∀ x : BitVec 64, x = BitVec.ofNat 64 (ctaidY L g) → x.toNat < 2 ^ 31 := by
    rintro x rfl
    have := ctaid_lt hp g
    have := hp.bLt
    simp only [BitVec.toNat_ofNat]
    omega
  obtain ⟨a1, a2, b1, b2, c1, c2, d1, d2⟩ := otma_cols hwl
  obtain ⟨s, el, a0, l0, l1, cnt, bi, vs, pv, sl, ps, vt⟩ := d
  subst hw
  cases hs
  fin_cases c <;> w0_shape
  · exact fun f hk => otma_nonub hp hf (out_reg 1913) (hal 0) (out_reg 3832) (out_reg 1914) a1 a2
      (out_reg 1915) (by decide) (out_reg 459) (hcx _ rfl) (out_reg 460) (hcy _ rfl) f hk
  · exact fun f hk => otma_nonub hp hf (out_reg 2082) (hal 1) (out_reg 3832) (out_reg 2083) b1 b2
      (out_reg 2084) (by decide) (out_reg 459) (hcx _ rfl) (out_reg 460) (hcy _ rfl) f hk
  · exact fun f hk => otma_nonub hp hf (out_reg 2251) (hal 2) (out_reg 3832) (out_reg 2252) c1 c2
      (out_reg 2253) (by decide) (out_reg 459) (hcx _ rfl) (out_reg 460) (hcy _ rfl) f hk
  · exact fun f hk => otma_nonub hp hf (out_reg 2421) (hal 3) (out_reg 3832) (out_reg 2422) d1 d2
      (out_reg 2423) (by decide) (out_reg 459) (hcx _ rfl) (out_reg 460) (hcy _ rfl) f hk

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0

end

end
