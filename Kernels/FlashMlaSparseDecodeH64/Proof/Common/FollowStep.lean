-- SPDX-License-Identifier: Apache-2.0
module

import Mathlib.Tactic.IntervalCases
import Kernels.FlashMlaSparseDecodeH64.Proof.Cert.Regs

public import Kernels.FlashMlaSparseDecodeH64.Proof.Common.Follow
public import Kernels.FlashMlaSparseDecodeH64.Proof.Common.IndexLive
public import Kernels.FlashMlaSparseDecodeH64.Proof.Iface.Sync
public import Kernels.FlashMlaSparseDecodeH64.Proof.Lib.Launch
public import Kernels.FlashMlaSparseDecodeH64.Proof.Index.StrictWalkC
public import Kernels.FlashMlaSparseDecodeH64.Proof.Index.Measure
public import Kernels.FlashMlaSparseDecodeH64.Proof.Tma.RefNext
import Kernels.FlashMlaSparseDecodeH64.Proof.Lib.Static
public import Kernels.FlashMlaSparseDecodeH64.Proof.Lib.Index
public import Kernels.FlashMlaSparseDecodeH64.Proof.Wg1.Core
import Kernels.FlashMlaSparseDecodeH64.Proof.Startup.Sound
import Lemmas.V5.Frame
public import Kernels.FlashMlaSparseDecodeH64.Proof.Startup.Ref
public import Kernels.FlashMlaSparseDecodeH64.Proof.Dequant.Data.Continuations

public import Lemmas.Arith.Kit.CountAt
public import Lemmas.Kernel.FullVote
public import Lemmas.Hw.Step.WarpLanes
public import Lemmas.Hw.Step.WarpShfl

public section

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.VFrame
open PTX PTX.V5 PTX.V5.Frame

variable {mode : SafetyMode} {K : Kernel} {A : List Assumption} {L : Launch}
  {mem0 : Mem0} {X : Execution} {C : (g : Nat) → SiteMachine mode K A L g} {g : Nat}

/-- Count the events of a kind in a thread prefix. -/
abbrev cnt (X : Execution) (p : Event → Bool) (h j : Nat) : Nat :=
  ((X.tr h).take j).countP p

private theorem coll_le {S V : Event → Bool} {h s v : Nat} {Good : Nat → Prop}
    (IH : ∀ j, j < (X.tr h).length → cnt X S h j + cnt X V h j ≤ s + v → Good j)
    (hV : ∀ j e, X.get (h, j) = some e → V e = true → Good j → cnt X V h j = v →
      s < cnt X S h j)
    {j : Nat} (hsj : cnt X S h j ≤ s) : cnt X V h j ≤ v := by
  simp only [cnt] at IH hV hsj ⊢
  by_contra hn
  obtain ⟨k, e, hk, hv, hc⟩ := Kit.exists_countP_eq V ((X.tr h).take j) v (by omega)
  have hlen := (List.getElem?_eq_some_iff.mp hk).1
  have hkj : k < j := lt_of_lt_of_le hlen (List.length_take_le _ _)
  have hkt : k < (X.tr h).length := lt_of_lt_of_le hlen (List.length_take_le' _ _)
  rw [List.getElem?_take_of_lt hkj] at hk
  rw [List.take_take, Nat.min_eq_left hkj.le] at hc
  have hmono := V5.Core.countP_take_mono S (X.tr h) hkj.le
  have hh := hV k e hk hv (IH k hkt (by omega)) hc
  omega

/-- The warp collectives: shuffles and full-mask ballots. -/
@[expose]
def isColl (e : Event) : Bool := Execution.isShfl e || PTX.PCC.voteWith (2 ^ 32 - 1) e

/-- The warp collectives up to and including an event: the measure of the induction. -/
@[expose]
def collUpTo (X : Execution) (i : EvId) : Nat := ((X.tr i.1).take (i.2 + 1)).countP isColl

private theorem isShfl_not_vote {e : Event} (h : Execution.isShfl e = true) :
    PTX.PCC.voteWith (2 ^ 32 - 1) e = false := by
  obtain ⟨pc, k⟩ := e
  cases k <;> simp_all [Execution.isShfl, PTX.PCC.voteWith, voteClass]

theorem countColl (es : List Event) :
    es.countP isColl = es.countP Execution.isShfl + es.countP (PTX.PCC.voteWith (2 ^ 32 - 1)) := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    have hx := @isShfl_not_vote e
    simp only [List.countP_cons, ih, isColl]
    by_cases hs : Execution.isShfl e = true
    · simp only [hs, hx hs, Bool.or_false, ↓reduceIte, Bool.false_eq_true]
      omega
    · simp only [Bool.not_eq_true] at hs
      by_cases hv : PTX.PCC.voteWith (2 ^ 32 - 1) e = true
      · simp only [hs, hv, Bool.false_or, ↓reduceIte, Bool.false_eq_true]
        omega
      · simp only [Bool.not_eq_true] at hv
        simp only [hs, hv, Bool.false_or, ↓reduceIte, Bool.false_eq_true]
        omega

/-- The lanes of warp `w`: launched threads whose Core warp index in the CTA is `w`. -/
@[expose]
def InWarp (L : Launch) (w g : Nat) : Prop := g < L.threads ∧ g % L.block / 32 = w

/-- **The lanes of the warp of a lane of warp `w`**: lane `i` of the warp is launched, of warp
`w`, in the same CTA, has lane index `i`, and is in the same warp. -/
theorem lane_facts {w : Nat} (hb : L.block % 32 = 0) (hg : g < L.threads)
    (hw : g % L.block / 32 = w) {i : Nat} (hi : i < 32) :
    let h := g - PTX.laneOf L g + i
    h < L.threads ∧ h % L.block / 32 = w ∧ h / L.block = g / L.block ∧
      PTX.laneOf L h = i ∧ SameWarp L g h := by
  intro h
  obtain ⟨hs, hl⟩ := Step.sameWarp_lane hb hg hi
  obtain ⟨⟨-, hh, hc⟩, hwarp⟩ := hs
  exact ⟨hh, hwarp ▸ hw, hc.symm, hl, ⟨⟨hg, hh, hc⟩, hwarp⟩⟩

variable (C) in
/-- The lanes of warp `w` are followed with `J` at the positions with at most `n` collectives
before them. -/
@[expose]
def GoodUpTo (J : ∀ g, (C g).D → Prop) (X : Execution) (w n : Nat) : Prop :=
  ∀ h j, InWarp L w h → ((X.tr h).take j).countP isColl ≤ n → FollowedAt C J X h j

/-- **The source lanes of a collective are followed up to it**: with the order by the
collectives, every position of a lane of warp `w` with at most the collectives before the event
is followed. Only the lanes' events with fewer collectives up to them than the event are used. -/
theorem upTo_of_lt {J : ∀ g, (C g).D → Prop} {w k : Nat} {e : Event}
    (hinit : ∀ g, J g (C g).init) (he : X.get (g, k) = some e) (hc : isColl e = true)
    (hprev : ∀ j, collUpTo X j < collUpTo X (g, k) → InWarp L w j.1 → ¬ Bad C J X j) :
    GoodUpTo C J X w (((X.tr g).take k).countP isColl) := by
  intro h j hh hj
  refine followedAt_of_noBad (hinit h) j fun i hi => hprev (h, i) ?_ hh
  have h1 := V5.Core.countP_take_mono isColl (X.tr h) (show i + 1 ≤ j by omega)
  have h2 : ((X.tr g).take (k + 1)).countP isColl = ((X.tr g).take k).countP isColl + 1 := by
    rw [List.take_add_one, show (X.tr g)[k]? = some e from he]
    simp [List.countP_append, hc]
  simp only [collUpTo]
  omega

/-- **The source of a shuffle of a lane of warp `w`**: the source lane made the shuffle of the
same instance, sending the received value, from a followed position with the instance's shuffle
count and at most the current ballot count. -/
theorem shfl_src {J : ∀ g, (C g).D → Prop} {w : Nat}
    (hb : L.block % 32 = 0) (hX : Consistent L K A mem0 X)
    (hg : g < L.threads) (hw : g % L.block / 32 = w) {k pc ns nv : Nat} {mode : ShflMode}
    {a recv : Value} {b c : Nat} {ok : Bool}
    (he : X.get (g, k) = some ⟨pc, .shfl mode a b c recv ok⟩)
    (hcs : ((X.tr g).take k).countP Execution.isShfl = ns) (IH : GoodUpTo C J X w (ns + nv))
    (hV : ∀ h j e, InWarp L w h → h / L.block = g / L.block → X.get (h, j) = some e →
      PTX.PCC.voteWith (2 ^ 32 - 1) e = true → FollowedAt C J X h j →
      cnt X Execution.isShfl h j ≤ ns → cnt X (PTX.PCC.voteWith (2 ^ 32 - 1)) h j = nv → False)
    (hE : ∀ h j pc, InWarp L w h → h / L.block = g / L.block → X.get (h, j) = some ⟨pc, .exit⟩ →
      FollowedAt C J X h j →
      cnt X Execution.isShfl h j ≤ ns → cnt X (PTX.PCC.voteWith (2 ^ 32 - 1)) h j ≤ nv → False) :
    ∃ j pc' b' c' r' o',
      X.get (g - PTX.laneOf L g + (shflSource mode (PTX.laneOf L g) b c).1, j) =
        some ⟨pc', .shfl mode recv b' c' r' o'⟩ ∧
      FollowedAt C J X (g - PTX.laneOf L g + (shflSource mode (PTX.laneOf L g) b c).1) j ∧
      cnt X Execution.isShfl
        (g - PTX.laneOf L g + (shflSource mode (PTX.laneOf L g) b c).1) j = ns ∧
      cnt X (PTX.PCC.voteWith (2 ^ 32 - 1))
        (g - PTX.laneOf L g + (shflSource mode (PTX.laneOf L g) b c).1) j ≤
        nv := by
  have hK : X.ShflK (g, k) ns := ⟨⟨pc, mode, a, b, c, recv, ok, he⟩, hcs⟩
  obtain ⟨-, hsrc⟩ := hX.shfl g k ns pc mode a b c recv ok he hK
  have hsl := Step.shflSource_lt mode (show PTX.laneOf L g < 32 from Nat.mod_lt _ (by decide)) b c
  obtain ⟨hsT, hsW, hsC, -, -⟩ := lane_facts hb hg hw hsl
  have votes : ∀ i, cnt X Execution.isShfl
      (g - PTX.laneOf L g + (shflSource mode (PTX.laneOf L g) b c).1) i ≤ ns →
      cnt X (PTX.PCC.voteWith (2 ^ 32 - 1))
        (g - PTX.laneOf L g + (shflSource mode (PTX.laneOf L g) b c).1) i ≤
        nv :=
    fun i hi => coll_le (S := Execution.isShfl)
      (fun j _ hn => IH _ j ⟨hsT, hsW⟩ (by
        simp only [cnt] at hn
        rw [countColl]
        omega))
      (fun j0 e0 he0 hv0 hG hc0 => by
        by_contra hle
        exact hV _ j0 e0 ⟨hsT, hsW⟩ hsC he0 hv0 hG (by omega) hc0) hi
  rcases hsrc with ⟨j, pc', b', c', r', o', hK', hj⟩ | ⟨kx, pcx, hx, hcx⟩
  · have hvj := votes j (by simp only [cnt]; rw [hK'.2])
    simp only [cnt] at hvj
    exact ⟨j, pc', b', c', r', o', hj, IH _ j ⟨hsT, hsW⟩ (by rw [countColl, hK'.2]; omega),
      hK'.2, hvj⟩
  · exfalso
    have hvx := votes kx hcx
    simp only [cnt] at hvx
    exact hE _ kx pcx ⟨hsT, hsW⟩ hsC hx (IH _ kx ⟨hsT, hsW⟩ (by rw [countColl]; omega)) hcx hvx

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.VFrame

end

section

section

public section

/-! # The index warp's polls and arrivals are its role's

The index-warp instance of `Common/RoleLane.lean`: a lane of warp 7 synchronizes only at pcs of
the index code (`ix_inRole`), so its prefix counts of successful polls and of arrivals on an
object are the index warp's ledger's (`ix_okPolls`, `ix_arrivals`), before which no event is
undefined behaviour (`ix_take_noUb`). For the index warp's trace-level exports, which import this
file privately. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
export PTX.PCC (voteWith)
open PTX PTX.Proof MbarRow

noncomputable section

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution} {g j : Nat} {f : Event}

/-- **A lane of warp 7 synchronizes only at pcs of the index code.** -/
theorem ix_inRole (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) (hw : warp L g = 7) (hf : X.get (g, j) = some f)
    (hk : PollCommit f) : Index.inRole f = true := by
  obtain ⟨σ, h, hev, h0, h1, h2, hid⟩ := lane_role hp hX hFw hf hk
  cases h with
  | index d n _ _ _ hr =>
    rcases hr with hr | ⟨hx, -⟩
    · simp only [Index.inRole, decide_eq_true_eq]
      omega
    · obtain ⟨-, hk'⟩ : Index.Ev P L g d f := hev
      unfold Index.EvK at hk'
      rw [hx] at hk'
      exact (exit_not_sync hk' hk).elim
  | idle s n => exact absurd rfl (hid s n)
  | _ => exfalso; omega

/-- **A lane of warp 7's successful polls on `l` are the index warp's ledger's.** -/
theorem ix_okPolls (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) (hw : warp L g = 7) (k : Nat) (l : Loc) :
    okPolls l ((X.tr g).take k) = ((X.tr g).take k).countP (Index.cls (.acq l)) :=
  count_role (fun _ _ hj hk => ix_inRole hp hX hFw hw hj hk) (fun _ => okPoll_sync)
    (fun f => by
      obtain ⟨pc, kd⟩ := f
      cases kd with
      | wait l' q ok a sc =>
        cases ok <;> simp [Index.cls, Index.kindOf, sourceWaitSuccess, eq_comm]
      | _ => simp [Index.cls, Index.kindOf, sourceWaitSuccess]) k

/-- **A lane of warp 7's arrivals on `l` are the index warp's ledger's.** -/
theorem ix_arrivals (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) (hw : warp L g = 7) (k : Nat) (l : Loc) :
    arrivals l ((X.tr g).take k) = ((X.tr g).take k).countP (Index.cls (.arrive l)) :=
  count_role (fun _ _ hj hk => ix_inRole hp hX hFw hw hj hk) (fun _ => arrives_sync)
    (fun f => by
      obtain ⟨pc, kd⟩ := f
      cases kd with
      | wait l' q ok a sc => cases ok <;> simp [Index.cls, Index.kindOf, sourceArrive]
      | _ => simp [Index.cls, Index.kindOf, sourceArrive, eq_comm]) k

/-- **No event before a thread's event is undefined behaviour** (it would be the thread's last). -/
theorem ix_take_noUb {k : Nat} {e : Event} (hX : Consistent L kernel Assumptions.all m X)
    (he : X.get (g, k) = some e) : ((X.tr g).take k).countP (Index.cls .ub) = 0 :=
  take_noUb_of (fun f h => by
    obtain ⟨pc, kd⟩ := f
    cases kd with
    | ub fl => exact ⟨fl, rfl⟩
    | wait l q ok a sc => cases ok <;> simp [Index.cls, Index.kindOf] at h
    | _ => simp [Index.cls, Index.kindOf] at h) hX he

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

end

section

-- domain: consistent
public section

/-! # The index state at a pair load

From a thread state behind an event at a pair load of the index warp (pcs `2403`, `2429`, `2501`,
`2517`): the index state, its element and counters, the block the counters name, and the lane's
length words (`pair_state`). The state's invariant and event come from the caller (`Follow`'s
`ev_at`, or the step's own `JF`), so the lemma needs no `Follow`. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.Proof MbarRow

noncomputable section

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution}

private theorem site_pc4 {s : IxSite}
    (h : s.pc = 2403 ∨ s.pc = 2429 ∨ s.pc = 2501 ∨ s.pc = 2517) :
    s = .pre ∨ s = .pf ∨ s = .xpre ∨ s = .xpf := by
  cases s <;> simp [IxSite.pc] at h ⊢

/-- **The state behind a pair load.** -/
theorem pair_state (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    {g k pc : Nat} {a : Acc} {bs : List (Option Byte)}
    (he : X.get (g, k) = some ⟨pc, .nc a bs⟩)
    (hpc : pc = 2403 ∨ pc = 2429 ∨ pc = 2501 ∨ pc = 2517) {σ : (thread P L g).D}
    (hσ : threadStateAt P L X g k = some (some σ)) (hJ : (table P L).J g σ)
    (hi : (thread P L g).inv σ) (hev : (table P L).Ev g σ ⟨pc, .nc a bs⟩)
    (hpcσ : pc = (thread P L g).pc σ) :
    ∃ (d : Index.D) (n : Cls → Nat) (i : Nat),
      σ = (.inr ⟨.inl .wg1, .inr ⟨.inl .index, d⟩⟩, n) ∧ warp L g = 7 ∧ d.site.pc = pc ∧
      Index.EvK P L g d ⟨pc, .nc a bs⟩ ∧ d.el < 2 ∧ Index.Ctr P L g d.site d.c i ∧
      Index.blockOf L g (fun c => ((X.tr g).take k).countP (Index.cls c)) = i ∧
      d.c.l0 = lenWA P L (g / L.block) ∧ d.c.l1 = lenWB P L (g / L.block) := by
  have hr : 2332 ≤ pc ∧ pc < 2587 := by omega
  obtain ⟨d, n, rfl, hR, ⟨hpcE, hK⟩, hw⟩ := index_state hJ hi hev hpcσ hr
  have hR := hR (state_ub hX hσ he)
  have hc : (fun c => n (.index c)) = fun c => ((X.tr g).take k).countP (Index.cls c) :=
    funext fun c => state_count hσ (.index c)
  rw [hc] at hR
  obtain ⟨i, -, -, -, hrc, hct, -⟩ := hR (ix_take_noUb hX he)
  have hS := site_pc4 (s := d.site) (by dsimp only at hpcE; rw [← hpcE]; exact hpc)
  have hA : d.site ≠ .lenA := by rcases hS with h | h | h | h <;> rw [h] <;> simp
  have hB : d.site ≠ .lenB := by rcases hS with h | h | h | h <;> rw [h] <;> simp
  obtain ⟨h0, h1⟩ := ix_words_of hA hB (ix_ok hp hX hσ d n rfl).1
  obtain ⟨-, hel, -⟩ := ix_ok hp hX hσ d n rfl
  have hw0 : Index.incW d.site = 0 := by rcases hS with h | h | h | h <;> rw [h] <;> rfl
  rw [hw0] at hrc
  refine ⟨d, n, i, rfl, hw, hpcE.symm, hK, ?_, hct, Index.blockOf_eq hrc, h0, h1⟩
  have : d.site.elems = 2 := by rcases hS with h | h | h | h <;> rw [h] <;> rfl
  omega

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

end

section

public section

/-! # The TMA lane's polls and arrivals are its role's

The TMA instance of `Common/RoleLane.lean`: a lane of warp 5 synchronizes only at pcs
of the TMA code (`lane5_inRole`), so its prefix counts of successful polls and of arrivals on
an object are the TMA ledger's (`lane5_okPolls`, `lane5_arrivals`), as are its tensor loads
(`lane5_issues`), before which no event is
undefined behaviour (`lane5_take_noUb`). For the TMA role's trace-level exports, which import this
file privately. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.Proof MbarRow

noncomputable section

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution} {g j : Nat} {f : Event}

/-- **A lane of warp 5 synchronizes only at pcs of the TMA code.** -/
theorem lane5_inRole (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) (hw : warp L g = 5) (hf : X.get (g, j) = some f)
    (hk : PollCommit f) : Tma.inRole f = true := by
  obtain ⟨σ, h, hev, h0, h1, h2, hid⟩ := lane_role hp hX hFw hf hk
  cases h with
  | tma d n _ _ _ _ _ hr =>
    rcases hr with hr | ⟨hx, -⟩
    · simp only [Tma.inRole, decide_eq_true_eq]
      omega
    · obtain ⟨-, hk'⟩ : Tma.Ev L g d f := hev
      unfold Tma.EvK at hk'
      rw [hx] at hk'
      exact (exit_not_sync hk' hk).elim
  | idle s n => exact absurd rfl (hid s n)
  | _ => exfalso; omega

/-- **A lane of warp 5's successful polls on `l` are the TMA ledger's.** -/
theorem lane5_okPolls (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) (hw : warp L g = 5) (k : Nat) (l : Loc) :
    okPolls l ((X.tr g).take k) = ((X.tr g).take k).countP (Tma.cls (.acq l)) :=
  count_role (fun _ _ hj hk => lane5_inRole hp hX hFw hw hj hk) (fun _ => okPoll_sync)
    (fun f => by
      obtain ⟨pc, kd⟩ := f
      cases kd with
      | wait l' q ok a sc =>
        cases ok <;> simp [Tma.cls, Tma.kindOf, sourceWaitSuccess, eq_comm]
      | _ => simp [Tma.cls, Tma.kindOf, sourceWaitSuccess]) k

/-- **A lane of warp 5's arrivals on `l` are the TMA ledger's.** -/
theorem lane5_arrivals (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) (hw : warp L g = 5) (k : Nat) (l : Loc) :
    arrivals l ((X.tr g).take k) = ((X.tr g).take k).countP (Tma.cls (.arrive l)) :=
  count_role (fun _ _ hj hk => lane5_inRole hp hX hFw hw hj hk) (fun _ => arrives_sync)
    (fun f => by
      obtain ⟨pc, kd⟩ := f
      cases kd with
      | wait l' q ok a sc => cases ok <;> simp [Tma.cls, Tma.kindOf, sourceArrive]
      | _ => simp [Tma.cls, Tma.kindOf, sourceArrive, eq_comm]) k

/-- **A lane of warp 5's tensor loads on `l` are the TMA ledger's gathers on `l`.** -/
theorem lane5_issues (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) (hw : warp L g = 5) (k : Nat) (l : Loc) :
    ((X.tr g).take k).countP (issuesTo l) = ((X.tr g).take k).countP (Tma.cls (.gather l)) :=
  count_role (fun _ _ hj hk => lane5_inRole hp hX hFw hw hj hk) (fun _ => issues_sync)
    (fun f => by
      obtain ⟨pc, kd⟩ := f
      cases kd with
      | wait l' q ok a sc => cases ok <;> simp [Tma.cls, Tma.kindOf, issuesTo]
      | _ => simp [Tma.cls, Tma.kindOf, issuesTo, eq_comm]) k

/-- **No event before a thread's event is undefined behaviour** (it would be the thread's last). -/
theorem lane5_take_noUb {k : Nat} {e : Event} (hX : Consistent L kernel Assumptions.all m X)
    (he : X.get (g, k) = some e) : ((X.tr g).take k).countP (Tma.cls .ub) = 0 :=
  take_noUb_of (fun f h => by
    obtain ⟨pc, kd⟩ := f
    cases kd with
    | ub fl => exact ⟨fl, rfl⟩
    | wait l q ok a sc => cases ok <;> simp [Tma.cls, Tma.kindOf] at h
    | _ => simp [Tma.cls, Tma.kindOf] at h) hX he

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

end

section

public section

/-! # The TMA lane won its election

The TMA instance of `Common/SubWon.lean`. A lane of warp 5 that loses the election at pc 2165 is
handed back to warpgroup 1's idle code (`tma_lose_idle`), so a lane with an event of the TMA code
after the election won it (`tma_won`): an earlier event of the lane is the election with the full
mask whose leader is the lane's own index. Nor does it leave the TMA code after the election
(`tmaPostR`, `tma_post_next`): a later state or event of a lane with an event there is the role's
(`tma_post_state`, `tma_post_at`). For the TMA role's exports (`Tma/Export/*.lean`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.Proof MbarRow

noncomputable section

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution} {g k : Nat} {e : Event}

/-- **A lane that loses the TMA election enters the idle region.** -/
theorem tma_lose_idle {d : Tma.D} {n : Cls → Nat} (hs : d.site = .elect) {pc mk inst ld : Nat}
    (hld : PTX.laneOf L g ≠ ld) {σ' : (thread P L g).D}
    (hn : (thread P L g).toMachine.next (some (.inr ⟨.inl .wg1, .inr ⟨.inl .tma, d⟩⟩, n))
      ⟨pc, .elect mk inst ld⟩ = some (some σ')) : IdleR σ' := by
  simp only [V5.SiteMachine.toMachine] at hn
  simp at hn
  obtain ⟨a, ha, rfl⟩ := hn
  rw [Tma.succ_lose hs hld ha]
  cases hok : subOk L g .idle <;>
    simp [V5.SiteMachine.backEnter, subBack, V5.SiteMachine.enter, selectRole,
      wg1Enter, Wg1.exitOf, subSel,
      hok, IdleR]

/-- A TMA event after pc 2165 is not the election's. -/
private theorem tma_not_elect {d : Tma.D} (hE : Tma.Ev L g d e) (hr : 2165 < e.pc) :
    d.site ≠ .elect := by
  intro h
  have h1 := hE.1
  rw [h] at h1
  simp only [Tma.Site.pc] at h1
  omega

/-- An event of the TMA ledger's election class is an election at a pc of the TMA code. -/
private theorem tma_cls_elect {f : Event} (hcl : Tma.cls .elect f = true) :
    ∃ mk inst ld, f.kind = .elect mk inst ld ∧ 2165 ≤ f.pc ∧ f.pc ≤ 2330 := by
  obtain ⟨pc, kd⟩ := f
  cases kd with
  | elect mk inst ld =>
    simp only [Tma.cls, Tma.inRole, Bool.and_eq_true, decide_eq_true_eq] at hcl
    exact ⟨mk, inst, ld, rfl, hcl.1⟩
  | wait l q ok a sc => cases ok <;> simp [Tma.cls, Tma.kindOf] at hcl
  | _ => simp [Tma.cls, Tma.kindOf] at hcl

/-- **A lane at a TMA state after the election won it** (the state's ledger holds one
election): an earlier event of the lane is the election with the lane's index as leader. -/
theorem tma_won_at (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) {d : Tma.D} {n : Cls → Nat}
    (hσ : threadStateAt P L X g k =
      some (some (.inr ⟨.inl .wg1, .inr ⟨.inl .tma, d⟩⟩, n)))
    (hR : Tma.RefCore L g d (fun c => n (.tma c))) (hne : d.site ≠ .elect) :
    ∃ j < k, ∃ inst, X.get (g, j) = some ⟨2165, .elect (2 ^ 32 - 1) inst (PTX.laneOf L g)⟩ := by
  have h1 := Tma.elect_one hR hne
  have h2 := state_count hσ (.tma .elect)
  simp only at h2
  rw [h2] at h1
  obtain ⟨f, hf, hcl⟩ := List.countP_pos_iff.mp (by rw [h1]; exact Nat.one_pos)
  obtain ⟨j, hjk, hj⟩ := get_lt_of_mem_take hf
  obtain ⟨mk, inst, ld, hkd, hpc1, hpc2⟩ := tma_cls_elect hcl
  obtain ⟨pc, kd⟩ := f
  simp only at hkd hpc1 hpc2
  subst hkd
  obtain ⟨σj, hσj, hJj, hij, hevj, hpcj⟩ := ev_at hp hX hFw hj (fun _ h => by cases h)
  have hrj : 2162 ≤ pc ∧ pc < 2332 := ⟨by omega, by omega⟩
  obtain ⟨dj, nj, rfl, -, -, hEj, hlj, -⟩ := tma_state hJj hij hevj hpcj hrj
  obtain ⟨hsj, rfl, rfl⟩ := Tma.ev_elect hlj hEj
  refine ⟨j, hjk, inst, ?_⟩
  rw [won_of hj hjk hσj hσ (fun h => h)
    (fun h => by simp [V5.SiteMachine.toMachine, Tma.succ, Tma.electNext, hsj] at h)
    fun hld _ h => tma_lose_idle hsj hld h]
  exact hj

/-- **A lane with an event of the TMA code after the election won it**: an earlier event of the
lane is the election at pc 2165 with the full mask whose leader is the lane's index. -/
theorem tma_won (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) (he : X.get (g, k) = some e) (hub : ∀ f, e.kind ≠ .ub f)
    (hr : 2165 < e.pc ∧ e.pc < 2332) :
    ∃ j < k, ∃ inst, X.get (g, j) = some ⟨2165, .elect (2 ^ 32 - 1) inst (PTX.laneOf L g)⟩ := by
  obtain ⟨σ, hσ, hJ, hi, hev, hpc⟩ := ev_at hp hX hFw he hub
  obtain ⟨d, n, rfl, hR, -, hE, -, -⟩ := tma_state hJ hi hev hpc ⟨by omega, hr.2⟩
  have hu : n (.tma .ub) = 0 := (state_count hσ (.tma .ub)).trans (lane5_take_noUb hX he)
  exact tma_won_at hp hX hFw hσ (hR (state_ub hX hσ he) hu) (tma_not_elect hE hr.1)

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

end

section

public section

/-! # Strict steps in the V5 dispatcher -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.Proof

noncomputable section

variable {P : Params} {L : Launch} {g : Nat} {m : Mem0}

theorem wg1_inl_stepFor {s : Wg1.Site} {e : Event}
    (h : Wg1.exitOf s = none → (Wg1.headSiteMachine .deferred P L g).StepFor s e) :
    (wg1Loop P L g).StepFor (.inl s) e := by
  refine V5.SiteMachine.loop_inl_stepFor (fun hx => ?_) wg1Site_handoff wg1Site_init
  exact h (by simpa [selectRole, wg1Enter] using hx)

theorem wg1_inr_stepFor {i : SubEntry} {d : (subFrag P L g i).D} {e : Event}
    (h : subBack P L g i d = none → (wg1Parts P L g (.inl i)).StepFor d e) :
    (wg1Loop P L g).StepFor (.inr ⟨.inl i, d⟩) e := by
  refine V5.SiteMachine.loop_inr_stepFor (i := .inl i) (fun hx => ?_)
    wg1Site_handoff wg1Site_back wg1Site_init
  cases i <;> exact h hx

theorem thread_wg1_stepFor {s : (wg1Loop P L g).D} {n : Cls → Nat} {e : Event}
    (h : (wg1Loop P L g).StepFor s e) :
    (threadSite P L g).StepFor (.inr ⟨.inl .wg1, s⟩, n) e := by
  apply V5.SiteMachine.counted_stepFor (C := threadDispatch P L g)
  apply V5.SiteMachine.branch_inr_stepFor
  exact h

theorem startupSite_stepFor (hp : Pre P L m) {d : Startup.D} {e : Event}
    (hx : selectRole (startupEnter P L g) (sel P L g) d = none) :
    (Startup.siteMachine L g).toDeferred.StepFor d e := by
  exact (Startup.stepAt_all (g := g) hp d
    (by simpa [selectRole, startupEnter] using hx)).stepFor e

/-- A step of the thread machine at a startup state is strict. -/
theorem thread_start_stepFor (hp : Pre P L m) {d : Startup.D} {n : Cls → Nat} {e : Event} :
    (threadSite P L g).StepFor (.inl d, n) e := by
  apply V5.SiteMachine.counted_stepFor (C := threadDispatch P L g)
  exact V5.SiteMachine.branch_inl_stepFor (startupSite_stepFor hp) threadSite_handoff

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

end

section

public section

/-! # The TMA lane's extra length and its gathers' bytes
-- domain: consistent

An event of the TMA lane is fired from a concrete thread state with the TMA state's facts
(`tma_fired`, from the thread machine's soundness). With the extra cache off
(`P.extra_topk = 0`) the lane's extra length word is zero at every state after its election
(`tma_l1`): the elected lane starts with the parameter word and the extra length load, the only
step that changes it, reads the row's length, at most `extra_topk` (`Pre.paramExtraTopkLen`).
So a gather of a block that is not a main one has the extra cache on, and every gather moves 2304
bytes (`tma_gather_bytes`, `Tma/Gather.lean`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.Proof MbarRow

noncomputable section

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution} {g k : Nat} {e : Event}

/-- **The thread state behind a TMA event.** -/
theorem tma_fired (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    {d : Tma.D} {n : Cls → Nat} (he : X.get (g, k) = some e) (hub : ∀ f, e.kind ≠ .ub f)
    (hσ : threadStateAt P L X g k =
      some (some (.inr ⟨.inl .wg1, .inr ⟨.inl .tma, d⟩⟩, n))) :
    ∃ t ins o, (Tma.sites P L g).AtD d t ∧ kernel.code[(Tma.sites P L g).pc d]? = some ins ∧
      Fires ((Tma.sites P L g).pc d) (eventTmpl Assumptions.all L g t ins.op) e o := by
  obtain ⟨t, ins, o, hat, -, hc, hf⟩ :=
    thread_fired_site hp hX he hσ hub
  exact ⟨t, ins, o, hat, hc, hf⟩

/-- **A length load's step**: its pointer is set (`SiteOk`) and the machine continues with the
row's length word. -/
theorem load_next (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) {i : Nat} {f : Event} {d a : Tma.D} {n : Cls → Nat}
    (hs : d.site = .loadTopk ∨ d.site = .loadExtra)
    (hσ : threadStateAt P L X g i = some (some (.inr ⟨.inl .wg1, .inr ⟨.inl .tma, d⟩⟩, n)))
    (hf : (X.tr g)[i]? = some f) (ha : Tma.succ P L g d f = some (some a)) :
    Tma.SiteOk P L g d ∧
      (d.site = .loadTopk → a = Tma.afterTopk P d (W (P.topkLen (ctaidY L g)))) ∧
      (d.site = .loadExtra → a = Tma.lensD d d.l0 (W (P.extraTopkLen (ctaidY L g)))) := by
  have hget : X.get (g, i) = some f := hf
  have hub : ∀ fl, f.kind ≠ .ub fl := by
    intro fl hk
    rcases hs with hs | hs <;> simp [Tma.succ, hs, Tma.ncWord, hk] at ha
  obtain ⟨σ, hσ', hJ, hi, hev, hpc⟩ := ev_at hp hX hFw hget hub
  rw [hσ] at hσ'
  cases hσ'
  have hr : 2162 ≤ f.pc ∧ f.pc < 2332 := by
    have h1 : f.pc = d.site.pc := hpc
    rw [h1]
    rcases hs with hs | hs <;> rw [hs] <;> decide
  obtain ⟨d', n', heq, -, hok, -, -, -⟩ := tma_state hJ hi hev hpc hr
  simp only [Prod.mk.injEq, Sum.inr.injEq, Sigma.mk.inj_iff, heq_eq_eq] at heq
  obtain ⟨⟨-, -, -, rfl⟩, -⟩ := heq
  obtain ⟨t, ins, o, hat, hc, hf'⟩ := tma_fired hp hX hget hub hσ
  refine ⟨hok, fun h => ?_, fun h => ?_⟩
  · rw [Tma.tma_topk hp hX hget hok hat hc hf' h, Option.some.injEq, Option.some.injEq] at ha
    exact ha.symm
  · rw [Tma.tma_extra hp hX hget hok hat hc hf' h, Option.some.injEq, Option.some.injEq] at ha
    exact ha.symm

/-- **The election's winner's next state** is the elected lane's first state (or none). -/
theorem tma_lead (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) {j inst : Nat}
    (hj : X.get (g, j) = some ⟨2165, .elect (2 ^ 32 - 1) inst (PTX.laneOf L g)⟩) :
    threadStateAt P L X g (j + 1) = none ∨ ∃ dj n,
      threadStateAt P L X g (j + 1) =
        some (some (.inr ⟨.inl .wg1, .inr ⟨.inl .tma, Tma.leadNext P L g dj⟩⟩, n)) := by
  obtain ⟨σj, hσj, hJj, hij, hevj, hpcj⟩ := ev_at hp hX hFw hj (fun _ h => by cases h)
  obtain ⟨dj, nj, rfl, -, -, hEj, hlj, -⟩ := tma_state hJj hij hevj hpcj
    ⟨show 2162 ≤ 2165 by decide, show 2165 < 2332 by decide⟩
  obtain ⟨hsj, -, -⟩ := Tma.ev_elect hlj hEj
  rw [threadState_succ (P := P) (L := L) hj, hσj]
  simp only [Option.bind_some]
  cases hn' : (thread P L g).toMachine.next (some (.inr ⟨.inl .wg1, .inr ⟨.inl .tma, dj⟩⟩, nj))
      ⟨2165, .elect (2 ^ 32 - 1) inst (PTX.laneOf L g)⟩ with
  | none => exact .inl rfl
  | some o =>
    cases o with
    | none => simp [V5.SiteMachine.toMachine, Tma.succ, Tma.electNext, hsj] at hn'
    | some σ1 =>
      obtain ⟨a, ha, rfl⟩ := sub_step hn' fun a ha => by
        simp only [wg1PartTable, siteTable, SiteFacts.next, wg1Parts, subSites, Tma.sites] at ha
        simp [Tma.succ, Tma.electNext, hsj] at ha
        subst ha
        simp [subBack, (Tma.lead_post (P := P) (L := L) (g := g) dj).1.2 _]
      simp only [wg1PartTable, siteTable, SiteFacts.next, wg1Parts, subSites, Tma.sites] at ha
      simp only [Tma.succ, Tma.electNext, hsj, ↓reduceIte, Option.some.injEq] at ha
      subst ha
      exact .inr ⟨dj, _, rfl⟩

/-- **The winner's region**: after the election that lane `g` won (at `j`), every state is a TMA
state after the election with `Q`, when every elected first state has `Q` and every step of the
lane keeps it. -/
theorem tma_region (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) (Q : Tma.D → Prop) {j inst : Nat}
    (hj : X.get (g, j) = some ⟨2165, .elect (2 ^ 32 - 1) inst (PTX.laneOf L g)⟩)
    (hlead : ∀ d, Q (Tma.leadNext P L g d))
    (hstep : ∀ {i0 : Nat} {d a : Tma.D} {n : Cls → Nat} {f : Event},
      threadStateAt P L X g i0 =
        some (some (.inr ⟨.inl .wg1, .inr ⟨.inl .tma, d⟩⟩, n)) →
      Tma.Post d.site → Q d → (X.tr g)[i0]? = some f → Tma.succ P L g d f = some (some a) → Q a)
    {i : Nat} (hji : j < i) {σ : (thread P L g).D}
    (hσ : threadStateAt P L X g i = some (some σ)) :
    SubR .tma (fun d => Tma.Post d.site ∧ Q d) σ := by
  rcases tma_lead hp hX hFw hj with hn | ⟨dj, nj, hn⟩
  · rw [threadState_none_mono hn (show j + 1 ≤ i by omega)] at hσ
    cases hσ
  obtain ⟨hP, -⟩ := Tma.lead_post (P := P) (L := L) (g := g) dj
  refine region_stays_ev _ (j := j + 1) ?_ hn ⟨_, _, rfl, hP, hlead dj⟩ i (by omega) σ hσ
  rintro i0 σ0 σ' f - hσ0 ⟨d, n, rfl, hP, hq⟩ hf hn0
  obtain ⟨a, ha, rfl⟩ := sub_step hn0 fun a ha =>
    by simp [subBack, (Tma.succ_post (P := P) (L := L) (g := g) hP ha).2 _]
  exact ⟨a, _, rfl, Tma.succ_post hP ha, hstep hσ0 hP hq hf ha⟩

/-- The TMA states after the election with an extra length word of zero. -/
@[expose]
def tmaL1R : (thread P L g).D → Prop := SubR .tma fun d => Tma.Post d.site ∧ d.l1 = 0

/-- The extra length load reads zero when the extra cache is off. -/
private theorem extra_zero (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) (h0 : P.extra_topk = 0) {i : Nat} {f : Event} {d a : Tma.D}
    {n : Cls → Nat} (hs : d.site = .loadExtra)
    (hσ : threadStateAt P L X g i = some (some (.inr ⟨.inl .wg1, .inr ⟨.inl .tma, d⟩⟩, n)))
    (hf : (X.tr g)[i]? = some f) (ha : Tma.succ P L g d f = some (some a)) : a.l1 = 0 := by
  obtain ⟨hok, -, hx⟩ := load_next hp hX hFw (.inr hs) hσ hf ha
  rw [hx hs]
  obtain ⟨x, hx⟩ := len_ptr (hok.2.1 hs)
  have hm := hp.paramExtraTopkLen
  rw [hx] at hm
  obtain ⟨-, -, hmem⟩ := hm
  have h := (hmem _ (ctaid_lt hp g).2 0 (by decide)).2 _ (ctaid_lt hp g).2
  simp only [Tma.lensD]
  rw [h0] at h
  rw [Nat.le_zero.mp h]
  rfl

/-- **With the extra cache off, the TMA lane's extra length word is zero** at its states after an
event of the TMA code after the election. -/
theorem tma_l1 (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) (h0 : P.extra_topk = 0) (he : X.get (g, k) = some e)
    (hub : ∀ f, e.kind ≠ .ub f) (hr : 2165 < e.pc ∧ e.pc < 2332) {i : Nat} (hki : k ≤ i)
    {σ : (thread P L g).D} (hσ : threadStateAt P L X g i = some (some σ)) :
    tmaL1R σ := by
  obtain ⟨j, hjk, inst, hj⟩ := tma_won hp hX hFw he hub hr
  refine tma_region hp hX hFw (fun d => d.l1 = 0) hj (fun d => ?_) ?_ (by omega) hσ
  · rw [(Tma.lead_post (P := P) (L := L) (g := g) d).2, h0]
    rfl
  · intro i0 d a n f hσ0 hP hl hf ha
    by_cases hx : d.site = .loadExtra
    · exact extra_zero hp hX hFw h0 hx hσ0 hf ha
    · rw [Tma.l1_step hP.1 hx ha, hl]

/-- **The thread state behind a TMA gather**: a loop state at a gather site whose block is a main
one or has the extra cache on. -/
theorem tma_gather_at_n (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) (he : X.get (g, k) = some e) (hr : 2165 < e.pc ∧ e.pc < 2332)
    {a : Nat} {s : TensorCopy.Spec} (hk : e.kind = .tensorIssue a s) :
    ∃ d n t ins o kk, threadStateAt P L X g k =
      some (some (.inr ⟨.inl .wg1, .inr ⟨.inl .tma, d⟩⟩, n)) ∧
      (Tma.sites P L g).AtD d t ∧ d.site = .gather kk ∧
      kernel.code[(Tma.sites P L g).pc d]? = some ins ∧
      Fires ((Tma.sites P L g).pc d) (eventTmpl Assumptions.all L g t ins.op) e o ∧
      (Tma.isMain d = true ∨ P.extra_topk ≠ 0) ∧ Tma.LoopOk d ∧ Tma.Ev L g d e ∧
      ∀ c, c ≠ .ub → ((X.tr g).take k).countP (Tma.cls c) =
        Tma.cntAt (Tma.objs L g) 3 d.cnt.toNat d.site.stage d.site.rdN d.site.gN false c := by
  have hub : ∀ f, e.kind ≠ .ub f := by intro f h; rw [hk] at h; cases h
  obtain ⟨σ, hσ, hJ, hi, hev, hpc⟩ := ev_at hp hX hFw he hub
  obtain ⟨d, n, rfl, hR, -, hE, hl, -⟩ := tma_state hJ hi hev hpc ⟨by omega, hr.2⟩
  obtain ⟨kk, hs⟩ := Tma.ev_gather hl hE hk
  have hu : n (.tma .ub) = 0 := (state_count hσ (.tma .ub)).trans (lane5_take_noUb hX he)
  have hloop : d.site.inLoop = true := by rw [hs]; rfl
  obtain ⟨hL, hn⟩ := (Tma.core_loop hloop).mp (hR (state_ub hX hσ he) hu)
  have hmain : Tma.isMain d = true ∨ P.extra_topk ≠ 0 := by
    by_cases h0 : P.extra_topk = 0
    · obtain ⟨d', n', heq, -, hl1⟩ := tma_l1 hp hX hFw h0 he hub hr (Nat.le_refl k) hσ
      simp only [Prod.mk.injEq, Sum.inr.injEq, Sigma.mk.inj_iff, heq_eq_eq] at heq
      obtain ⟨⟨-, -, -, rfl⟩, -⟩ := heq
      exact .inl (Tma.isMain_of hL hl1)
    · exact .inr h0
  obtain ⟨t, ins, o, hat, hc, hf⟩ := tma_fired hp hX he hub hσ
  exact ⟨d, n, t, ins, o, kk, hσ, hat, hs, hc, hf, hmain, hL, hE,
    fun c hc => (state_count hσ (.tma c)).symm.trans (hn c hc)⟩

/-- **The thread state behind a TMA gather**, without its state. -/
theorem tma_gather_at (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) (he : X.get (g, k) = some e) (hr : 2165 < e.pc ∧ e.pc < 2332)
    {a : Nat} {s : TensorCopy.Spec} (hk : e.kind = .tensorIssue a s) :
    ∃ d t ins o kk, (Tma.sites P L g).AtD d t ∧ d.site = .gather kk ∧
      kernel.code[(Tma.sites P L g).pc d]? = some ins ∧
      Fires ((Tma.sites P L g).pc d) (eventTmpl Assumptions.all L g t ins.op) e o ∧
      (Tma.isMain d = true ∨ P.extra_topk ≠ 0) ∧ Tma.LoopOk d ∧ Tma.Ev L g d e ∧
      ∀ c, c ≠ .ub → ((X.tr g).take k).countP (Tma.cls c) =
        Tma.cntAt (Tma.objs L g) 3 d.cnt.toNat d.site.stage d.site.rdN d.site.gN false c := by
  obtain ⟨d, -, t, ins, o, kk, -, h⟩ := tma_gather_at_n hp hX hFw he hr hk
  exact ⟨d, t, ins, o, kk, h⟩

/-- **A TMA gather moves 2304 bytes.** -/
theorem tma_gather_bytes (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) (he : X.get (g, k) = some e) (hr : 2165 < e.pc ∧ e.pc < 2332)
    {a : Nat} {s : TensorCopy.Spec} (hk : e.kind = .tensorIssue a s) :
    TensorTransfer.bytes s.descriptor = 2304 := by
  obtain ⟨d, t, ins, o, kk, hat, hs, hc, hf, hmain, -⟩ := tma_gather_at hp hX hFw he hr hk
  exact Tma.gather_bytes hp hat hs hc hf hmain hk

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

end

section

public section

/-! # The TMA lane's length words are the launch's
-- domain: consistent

After the election the winner records the parameters (the CTA is inside the batch, `batch_in`)
and then the words its two `.nc` length loads read, the row's words in a consistent execution
(`load_next`, `Common/TmaLen.lean`); every other step keeps them (`Tma.words_step`). So from the
wait on `bar_q_utccp` on the words are `lenWA`, `lenWB` (`tma_words`) and the role's block count
is the CTA's (`tma_rounds_of`). With the reference invariant (`tma_win_state`), the state behind
the winner's exit follows its CTA barrier with every block's counts (`tma_exit_full`). For the
TMA role's time exports (`Tma/Export/Time.lean`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.Proof MbarRow
open PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Word

noncomputable section

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution} {g k : Nat} {e : Event}

/-- **The words a TMA state after the election has recorded.** -/
@[expose]
def tmaWordsOk (P : Params) (L : Launch) (g : Nat) (d : Tma.D) : Prop :=
  match d.site with
  | .loadTopk => d.l1 = pw P.extra_topk
  | .loadExtra => d.l0 = lenWA P L (g / L.block)
  | _ => d.l0 = lenWA P L (g / L.block) ∧ d.l1 = lenWB P L (g / L.block)

private theorem ok_of {d : Tma.D} (ht : d.site ≠ .loadTopk) (hx : d.site ≠ .loadExtra)
    (h0 : d.l0 = lenWA P L (g / L.block)) (h1 : d.l1 = lenWB P L (g / L.block)) :
    tmaWordsOk P L g d := by
  obtain ⟨site, l0, l1, neg, cnt, buf, slot, pf, pr, ac, cp, cq⟩ := d
  cases site with
  | loadTopk => exact absurd rfl ht
  | loadExtra => exact absurd rfl hx
  | _ => exact ⟨h0, h1⟩

/-- The words of a state off the length loads. -/
theorem tma_words_of_ok {d : Tma.D} (ht : d.site ≠ .loadTopk) (hx : d.site ≠ .loadExtra)
    (h : tmaWordsOk P L g d) :
    d.l0 = lenWA P L (g / L.block) ∧ d.l1 = lenWB P L (g / L.block) := by
  obtain ⟨site, l0, l1, neg, cnt, buf, slot, pf, pr, ac, cp, cq⟩ := d
  cases site with
  | loadTopk => exact absurd rfl ht
  | loadExtra => exact absurd rfl hx
  | _ => exact h

private theorem ok_after {d : Tma.D} {a : BitVec 64} (ha : a = lenWA P L (g / L.block))
    (hb : eqz64 (pw8 (P.extraTopkLenBase.getD 0)) = true → d.l1 = lenWB P L (g / L.block)) :
    tmaWordsOk P L g (Tma.afterTopk P d a) := by
  unfold Tma.afterTopk
  split
  · exact ⟨ha, hb ‹_›⟩
  · exact ha

/-- **The elected lane's first state records the launch's words** (or the parameters before
the loads). -/
theorem tma_lead_ok (hp : Pre P L m) (d : Tma.D) : tmaWordsOk P L g (Tma.leadNext P L g d) := by
  unfold Tma.leadNext
  simp only [batch_in hp g, Bool.false_eq_true, ite_false]
  split
  · rename_i hA
    apply ok_after
    · simp only [lenWA, hA, ite_true]
    · intro hB
      simp only [lenWB, hB, ite_true]
  · simp only [tmaWordsOk]

/-- A step of the winner keeps its words. -/
private theorem step_ok (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) {i : Nat} {f : Event} {d a : Tma.D} {n : Cls → Nat}
    (hσ : threadStateAt P L X g i = some (some (.inr ⟨.inl .wg1, .inr ⟨.inl .tma, d⟩⟩, n)))
    (hf : (X.tr g)[i]? = some f) (hP : Tma.Post d.site) (hok : tmaWordsOk P L g d)
    (ha : Tma.succ P L g d f = some (some a)) : tmaWordsOk P L g a := by
  by_cases ht : d.site = .loadTopk
  · obtain ⟨⟨hA, -, -⟩, h1, -⟩ := load_next hp hX hFw (.inl ht) hσ hf ha
    rw [h1 ht]
    simp only [tmaWordsOk, ht] at hok
    apply ok_after
    · simp only [lenWA, hA ht, rowOf_cta, Bool.false_eq_true, ite_false]
    · intro hB
      simp only [lenWB, hB, hok, ite_true]
  by_cases hx : d.site = .loadExtra
  · obtain ⟨⟨-, hB, -⟩, -, h2⟩ := load_next hp hX hFw (.inr hx) hσ hf ha
    rw [h2 hx]
    simp only [tmaWordsOk, hx] at hok
    exact ⟨hok, by simp only [Tma.lensD, lenWB, hB hx, rowOf_cta, Bool.false_eq_true, ite_false]⟩
  obtain ⟨h0, h1, ht', hx'⟩ := Tma.words_step hP.1 ht hx ha
  obtain ⟨w0, w1⟩ := tma_words_of_ok ht hx hok
  exact ok_of ht' hx' (h0.trans w0) (h1.trans w1)

/-- **The winner's states after its election record the launch's words.** -/
theorem tma_words (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) {j inst : Nat}
    (hj : X.get (g, j) = some ⟨2165, .elect (2 ^ 32 - 1) inst (PTX.laneOf L g)⟩) {i : Nat}
    (hji : j < i) {σ : (thread P L g).D} (hσ : threadStateAt P L X g i = some (some σ)) :
    SubR .tma (fun d => Tma.Post d.site ∧ tmaWordsOk P L g d) σ :=
  tma_region hp hX hFw _ hj (tma_lead_ok hp)
    (fun hσ0 hP hq hf ha => step_ok hp hX hFw hσ0 hf hP hq ha) hji hσ

/-- **The TMA lane's block count is the CTA's** at a state off the length loads. -/
theorem tma_rounds_of {d : Tma.D} (ht : d.site ≠ .loadTopk) (hx : d.site ≠ .loadExtra)
    (h : tmaWordsOk P L g d) : Tma.rounds d.l0 d.l1 = blocksOf P L (g / L.block) := by
  obtain ⟨h0, h1⟩ := tma_words_of_ok ht hx h
  rw [h0, h1]
  rfl

/-- No undefined behaviour in a shorter prefix, in the glued and the role's ledger. -/
theorem ub_zero {i i' : Nat} (h : ((X.tr g).take i).countP (cls .ub) = 0) (hi : i' ≤ i) :
    ((X.tr g).take i').countP (cls .ub) = 0 ∧ ((X.tr g).take i').countP (Tma.cls .ub) = 0 := by
  have hs := List.take_sublist_take_left hi (l := X.tr g)
  have h0 := List.countP_eq_zero.mp h
  refine ⟨List.countP_eq_zero.mpr fun f hf => h0 f (hs.subset hf),
    List.countP_eq_zero.mpr fun f hf hc => h0 f (hs.subset hf) ?_⟩
  obtain ⟨pc, kd⟩ := f
  cases kd with
  | wait l q ok a sc => cases ok <;> simp_all [Tma.cls, Tma.kindOf, cls]
  | _ => simp_all [Tma.cls, Tma.kindOf, cls]

/-- **A later state of the election's winner** is a TMA state after the election with its words
and the reference invariant at the lane's prefix counts, before undefined behaviour. -/
theorem tma_win_state (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) {j inst : Nat}
    (hj : X.get (g, j) = some ⟨2165, .elect (2 ^ 32 - 1) inst (PTX.laneOf L g)⟩) {i : Nat}
    (hji : j < i) {σ : (thread P L g).D} (hσ : threadStateAt P L X g i = some (some σ))
    (hu : ((X.tr g).take i).countP (cls .ub) = 0) :
    ∃ d n, σ = (.inr ⟨.inl .wg1, .inr ⟨.inl .tma, d⟩⟩, n) ∧ Tma.Post d.site ∧
      tmaWordsOk P L g d ∧ Tma.RefCore L g d (fun c => ((X.tr g).take i).countP (Tma.cls c)) := by
  obtain ⟨d, n, rfl, hP, hw⟩ := tma_words hp hX hFw hj hji hσ
  have hJ := (follow_iff.mp hFw g (V5.Frame.lt_of_get hX hj) i).2 _ hσ
  obtain ⟨-, ⟨-, -, ⟨hR, -⟩, -⟩, -, -⟩ := hJ
  obtain ⟨u0, u1⟩ := ub_zero hu (Nat.le_refl i)
  have hR := hR ((state_count hσ .ub).trans u0)
  have hc : ∀ c, n c = ((X.tr g).take i).countP (cls c) := state_count hσ
  simp only [hc] at hR
  exact ⟨d, n, rfl, hP, hw, hR u1⟩

/-- **The state behind the winner's exit follows its CTA barrier**: at an earlier prefix the
lane's counts are every block's (`cntAt` of the CTA's block count, before the barrier). -/
theorem tma_exit_full (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) {j inst : Nat}
    (hj : X.get (g, j) = some ⟨2165, .elect (2 ^ 32 - 1) inst (PTX.laneOf L g)⟩) {i : Nat}
    (hji : j < i) (hil : i ≤ (X.tr g).length) (hu : ((X.tr g).take i).countP (cls .ub) = 0)
    {d : Tma.D} {n : Cls → Nat}
    (hσ : threadStateAt P L X g i = some (some (.inr ⟨.inl .wg1, .inr ⟨.inl .tma, d⟩⟩, n)))
    (hx : d.site = .exit) :
    ∃ i', j < i' ∧ i' < i ∧ ∀ c, c ≠ .ub → ((X.tr g).take i').countP (Tma.cls c) =
      Tma.cntAt (Tma.objs L g) 3 (blocksOf P L (g / L.block)) 0 0 0 false c := by
  have hi1 : j + 1 ≠ i := by
    intro h
    subst h
    rcases tma_lead hp hX hFw hj with hn | ⟨dj, nj, hn⟩
    · rw [hn] at hσ
      cases hσ
    · rw [hn] at hσ
      simp only [Option.some.injEq, Prod.mk.injEq, Sum.inr.injEq, Sigma.mk.inj_iff,
        heq_eq_eq] at hσ
      obtain ⟨⟨-, -, -, rfl⟩, -⟩ := hσ
      exact Tma.lead_ne_exit dj (batch_in hp g) hx
  obtain ⟨f, hf⟩ : ∃ f, (X.tr g)[i - 1]? = some f := ⟨_, List.getElem?_eq_getElem (by omega)⟩
  have hn := threadState_succ (P := P) (L := L) hf
  rw [Nat.sub_add_cancel (by omega), hσ] at hn
  cases hs : threadStateAt P L X g (i - 1) with
  | none => rw [hs] at hn; cases hn
  | some o =>
    cases o with
    | none => exact absurd hs (follow_iff.mp hFw g (V5.Frame.lt_of_get hX hj) _).1
    | some σ0 =>
      rw [hs, Option.bind_some] at hn
      obtain ⟨d0, n0, rfl, hP, hw, hR⟩ := tma_win_state hp hX hFw hj (show j < i - 1 by omega) hs
        (ub_zero hu (show i - 1 ≤ i by omega)).1
      obtain ⟨a, ha, ha'⟩ := sub_step hn.symm fun a ha =>
        by simp [subBack, (Tma.succ_post (P := P) (L := L) (g := g) hP ha).2 _]
      simp only [Prod.mk.injEq, Sum.inr.injEq, Sigma.mk.inj_iff, heq_eq_eq] at ha'
      obtain ⟨⟨-, -, -, rfl⟩, -⟩ := ha'
      have hb := Tma.succ_exit hP ha hx
      have hrd := tma_rounds_of (by rw [hb]; simp) (by rw [hb]; simp) hw
      simp only [Tma.RefCore, hb] at hR
      refine ⟨i - 1, by omega, by omega, fun c hc => ?_⟩
      rw [hR c hc, hrd]

/-- **The winner has an event of the TMA code after the election** once it is past its first
state: its event at `j + 1`, fired from the elected lane's first state. -/
theorem tma_on_of (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) {j inst : Nat}
    (hj : X.get (g, j) = some ⟨2165, .elect (2 ^ 32 - 1) inst (PTX.laneOf L g)⟩) {i : Nat}
    (hji : j + 1 < i) (hil : i ≤ (X.tr g).length) (hu : ((X.tr g).take i).countP (cls .ub) = 0) :
    ∃ k e, X.get (g, k) = some e ∧ (∀ f, e.kind ≠ .ub f) ∧ TmaOn L g e.pc := by
  obtain ⟨f, hf⟩ : ∃ f, (X.tr g)[j + 1]? = some f := ⟨_, List.getElem?_eq_getElem (by omega)⟩
  have hget : X.get (g, j + 1) = some f := hf
  have hm : f ∈ (X.tr g).take i :=
    List.mem_iff_getElem?.mpr ⟨j + 1, by rw [List.getElem?_take_of_lt hji]; exact hf⟩
  have hfu : ∀ fl, f.kind ≠ .ub fl := fun fl hk => List.countP_eq_zero.mp hu f hm (by
    obtain ⟨pc, kd⟩ := f
    simp only at hk
    subst hk
    simp [cls])
  obtain ⟨σ, hσ, -, -, -, hpc⟩ := ev_at hp hX hFw hget hfu
  obtain ⟨σj, hσj, hJj, hij, hevj, hpcj⟩ := ev_at hp hX hFw hj (fun _ h => by cases h)
  obtain ⟨-, -, -, -, -, -, -, hw⟩ := tma_state hJj hij hevj hpcj
    ⟨show 2162 ≤ 2165 by decide, show 2165 < 2332 by decide⟩
  rcases tma_lead hp hX hFw hj with hn | ⟨dj, nj, hn⟩
  · rw [hn] at hσ
    cases hσ
  rw [hn, Option.some.injEq, Option.some.injEq] at hσ
  subst hσ
  have h1 : f.pc = (Tma.leadNext P L g dj).site.pc := hpc
  refine ⟨j + 1, f, hget, hfu, ⟨hw, ?_, ?_⟩, ?_⟩ <;>
    rcases Tma.lead_site dj (batch_in hp g) with h | h | h <;>
    rw [h1, h] <;> decide

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

end

section

public section

/-! # The index warp's strict window

The strict chain under the tag invariant `QT ixQt` (`Code.strictQ_windowPc`) over the thread
machine, from the head's shuffle that sent a lane to the index warp (word `7`) to any later event:
the head's shuffle is strict under the invariant (the exact walk to pc 2332 and
the index warp's strict parameter prefix `Index.qw_entry`), the index warp's states are strict
(`Index.stepQ_*`) while the machine's invariant `IxInv` holds (`Index.succ_inv`). -/

/-! # Strict transitions in the index warp's V5 dispatch -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.Proof

noncomputable section

variable {P : Params} {L : Launch} {g : Nat}

/-- A strict step of warpgroup 1 is a strict step of the thread's counted V5 dispatch. -/
private theorem thread_wg1_stepForQ {Q : TState → Prop} {Wf : Event → Prop}
    {s : (wg1Loop P L g).D} {n : Cls → Nat} {e : Event}
    (h : (wg1Loop P L g).StepForQ Q Wf s e) :
    (threadSite P L g).StepForQ Q Wf (.inr ⟨.inl .wg1, s⟩, n) e := by
  apply V5.SiteMachine.counted_stepForQ (C := threadDispatch P L g)
  apply V5.SiteMachine.branch_inr_stepForQ
  exact h

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.Proof Index
open PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Word

noncomputable section
set_option maxRecDepth 100000

variable {P : Params} {L : Launch} {m : Mem0} {g : Nat}

/-- **The events' well-formedness in the window**: the index warp's (`IxWf`), and the head's
shuffle received the word `7`. -/
@[expose]
def IxWfT (P : Params) (e : Event) : Prop :=
  IxWf P e ∧ ∀ md av bv cv recv ok, e.pc = 1843 → e.kind = .shfl md av bv cv recv ok →
    ∃ x, recv = .bits 32 x ∧ scmpi .eq .b x 7 = true

/-- The head's shuffle state of the thread machine. -/
abbrev hshState (P : Params) (L : Launch) (g : Nat) (n : Cls → Nat) : (thread P L g).D :=
  (.inr ⟨Sum.inl Entry.wg1, .inl Wg1.Site.hsh⟩, n)

/-- A state of the index warp in the thread machine. -/
abbrev idxState (P : Params) (L : Launch) (g : Nat) (d : Index.D) (n : Cls → Nat) :
    (thread P L g).D :=
  (.inr ⟨Sum.inl Entry.wg1, .inr ⟨Sum.inl SubEntry.index, d⟩⟩, n)

/-- **The states of the window**: the head's shuffle of an index lane, and the index warp's states
that satisfy `IxInv`. -/
@[expose]
def IxOk (P : Params) (L : Launch) (g : Nat) (σ : (thread P L g).D) : Prop :=
  (subOk L g .index = true ∧ ∃ n, σ = hshState P L g n) ∨
    ∃ d n, σ = idxState P L g d n ∧ IxInv P d

private theorem stepForQ_mono {mode : V5.SafetyMode} {K : Kernel} {A : List Assumption}
    {L : Launch} {g : Nat} {C : V5.SiteMachine mode K A L g}
    {Q : TState → Prop} {Wf Wf' : Event → Prop} {d : C.D} {e : Event} (h : C.StepForQ Q Wf d e)
    (hw : Wf' e → Wf e) : C.StepForQ Q Wf' d e :=
  fun ins hat hi hc hq hw' hf => h ins hat hi hc hq (hw hw') hf

/-- **The head's shuffle of an index lane is strict under the tag invariant.** -/
theorem thread_hshQ (hp : Pre P L m) (n : Cls → Nat) (e : Event) :
    (threadSite P L g).StepForQ (QT ixQt) (IxWfT P) (hshState P L g n) e := by
  refine thread_wg1_stepForQ (V5.SiteMachine.loop_inl_stepForQ
    (fun _ => ?_) wg1Site_handoff wg1Site_init)
  intro t u ins hat _ hc _ hwe hf
  obtain ⟨recv, ok, rfl, hu⟩ := Wg1.headShuffle hp hat hc hf
  cases hu
  obtain ⟨x, rfl, hx⟩ := hwe.2 .idx (w32 (shru (tw L g) 5)) 0 31 recv ok rfl rfl
  have hAfter := (certWritePair
    (d1 := Regs.reg_shfl_2_dst0) (v1 := .bits 32 x)
    (d2 := Regs.reg_shfl_2_dst1) (v2 := .pred ok) hat (by
      simp only [Wg1.headFacts, factsFrom_keys]
      decide +kernel))
  obtain ⟨v, hr, hAt⟩ := Wg1.head_index_entry (L := L) (g := g) x ok hx hAfter
  have hQ : QT ixQt v := by
    intro r tg h
    simp [hAt.1, ixQt_entry] at h
  obtain ⟨t', hr', hAt', hQ'⟩ := qw_entry hp Plain.mk' v hAt hQ
  exact .inl ⟨.index, t', by simp [Wg1.headSiteMachine, Wg1.succ, Wg1.dispatch, hx],
    hr.trans hr', hAt', trivial, hQ'⟩

/-- **A state of the index warp that satisfies the invariant is strict under the tag invariant.** -/
theorem thread_indexQ (hp : Pre P L m) {d : Index.D} (hi : IxInv P d) (n : Cls → Nat)
    (e : Event) : (threadSite P L g).StepForQ (QT ixQt) (IxWfT P) (idxState P L g d n) e :=
  thread_wg1_stepForQ (V5.SiteMachine.loop_inr_stepForQ (i := .inl .index)
    (fun _ => stepForQ_mono (Index.stepQ hp d hi e) fun h => h.1)
    wg1Site_handoff wg1Site_back wg1Site_init)

/-- **Every state of the window steps strictly under the tag invariant.** -/
theorem ixOk_stepQ (hp : Pre P L m) {σ : (thread P L g).D} (hok : IxOk P L g σ) (e : Event) :
    (threadSite P L g).StepForQ (QT ixQt) (IxWfT P) σ e := by
  rcases hok with ⟨-, n, rfl⟩ | ⟨d, n, rfl, hi⟩
  · exact thread_hshQ hp n e
  · exact thread_indexQ hp hi n e

/-- A step of the thread machine at an index state is the index warp's. -/
theorem thread_next_index {d : Index.D} {n : Cls → Nat} {e : Event} {σ' : (thread P L g).D}
    (h : (thread P L g).next (idxState P L g d n) e = some (some σ')) :
    ∃ d3 n', Index.succ P L g d e = some (some d3) ∧ σ' = idxState P L g d3 n' := by
  obtain ⟨h1, h2⟩ := thread_counted_next_some h
  rw [V5.SiteMachine.branch_next_inr] at h1
  rw [threadPart_next] at h1
  change (((Index.sites P L g).next d e).map _).map _ = _ at h1
  rcases hq : (Index.sites P L g).next d e with _ | _ | d3
  · rw [hq] at h1; simp at h1
  · rw [hq] at h1; simp at h1
  · rw [hq] at h1
    refine ⟨d3, σ'.2, hq, Prod.ext ?_ rfl⟩
    simp only [Option.map_some, Option.some.injEq, V5.SiteMachine.backEnter] at h1
    exact h1.symm

/-- **The head's shuffle that received `7` enters the index warp** (when the lane's gate passes). -/
theorem thread_next_hsh7 {n : Cls → Nat} {e : Event} {σ' : (thread P L g).D}
    (hgate : subOk L g .index = true) {md av bv cv x ok}
    (hk : e.kind = .shfl md av bv cv (.bits 32 x) ok) (h7 : scmpi .eq .b x 7 = true)
    (h : (thread P L g).next (hshState P L g n) e = some (some σ')) :
    ∃ n', σ' = idxState P L g (ofC (ixFirst P L g)) n' := by
  obtain ⟨h1, h2⟩ := thread_counted_next_some h
  rw [V5.SiteMachine.branch_next_inr] at h1
  rw [threadPart_next] at h1
  change Option.map (Option.map fun a => .inr ⟨Sum.inl Entry.wg1, a⟩)
    ((wg1Loop P L g).next (.inl Wg1.Site.hsh) e) = some (some σ'.1) at h1
  rw [V5.SiteMachine.loop_next_inl] at h1
  dsimp only [Wg1.headSiteMachine] at h1
  simp only [Wg1.succ, hk, Wg1.dispatch, h7, ↓reduceIte, Option.map_some, Option.some.injEq,
    V5.SiteMachine.enter, selectRole, wg1Enter, Wg1.exitOf, subSel, hgate] at h1
  exact ⟨σ'.2, Prod.ext h1.symm rfl⟩

/-- A step of the head's shuffle is one of a shuffle event. -/
theorem thread_next_hsh_kind {n : Cls → Nat} {e : Event} {σ' : (thread P L g).D}
    (h : (thread P L g).next (hshState P L g n) e = some (some σ')) :
    ∃ md av bv cv recv ok, e.kind = .shfl md av bv cv recv ok := by
  obtain ⟨h1, -⟩ := thread_counted_next_some h
  rw [V5.SiteMachine.branch_next_inr] at h1
  rw [threadPart_next] at h1
  change Option.map (Option.map fun a => .inr ⟨Sum.inl Entry.wg1, a⟩)
    ((wg1Loop P L g).next (.inl Wg1.Site.hsh) e) = some (some σ'.1) at h1
  rw [V5.SiteMachine.loop_next_inl] at h1
  dsimp only [Wg1.headSiteMachine] at h1
  simp only [Wg1.succ] at h1
  split at h1
  · rename_i md av bv cv recv ok hk
    exact ⟨md, av, bv, cv, recv, ok, hk⟩
  · simp at h1

/-- **The window's states are closed under the machine's steps.** -/
theorem ixOk_next {σ σ' : (thread P L g).D} {e : Event} (hok : IxOk P L g σ) (hw : IxWfT P e)
    (hpc : e.pc = (thread P L g).pc σ) (h : (thread P L g).next σ e = some (some σ')) :
    IxOk P L g σ' := by
  rcases hok with ⟨hgate, n, rfl⟩ | ⟨d, n, rfl, hi⟩
  · obtain ⟨md, av, bv, cv, recv, ok, hk⟩ := thread_next_hsh_kind h
    obtain ⟨x, rfl, h7⟩ := hw.2 md av bv cv recv ok hpc hk
    obtain ⟨n', rfl⟩ := thread_next_hsh7 hgate hk h7 h
    exact .inr ⟨_, n', rfl, ixInv_first P L g⟩
  · obtain ⟨d3, n', hs, rfl⟩ := thread_next_index h
    exact .inr ⟨d3, n', rfl, succ_inv hi hw.1 hpc hs⟩

/-- Bound counted events using the rank on the followed states of a deferred machine. -/
theorem countFollowed {K : Kernel} {A : List Assumption} {L : Launch} {mem0 : Mem0}
    {C : ∀ g, V5.SiteMachine .deferred K A L g} {X : Execution} {g : Nat}
    (hC : ∀ h < L.threads, (C h).Sound) (hX : Consistent L K A mem0 X) (hg : g < L.threads)
    (ht : V5.Frame.Tracked C X) (rank : (C g).D → Nat)
    (hdec : ∀ k d d' e, (X.tr g)[k]? = some e → V5.Frame.stateAt C X g k = some (some d) →
      (∀ f, e.kind ≠ .ub f) → (C g).next d e = some (some d') →
      rank d' + (if e.counts then 1 else 0) ≤ rank d) :
    (X.tr g).countP Event.counts ≤ rank (C g).init + 2 := by
  have hTrace := V5.Frame.trace hC hX hg
  let traceRank : Option (C g).D → Nat := fun d => d.elim 0 rank
  have h := V5.trace_count_le_resets_at traceRank (fun _ => false) 0 hTrace (by
    intro k e d d' u he h1 h2 hf
    change V5.Frame.stateAt C X g k = some d at h1
    change V5.Frame.stateAt C X g (k + 1) = some d' at h2
    cases d with
    | none => exact (ht g k hg h1).elim
    | some d =>
      cases d' with
      | none => exact (ht g (k + 1) hg h2).elim
      | some d' =>
        rw [V5.Frame.stateAt_succ he, h1] at h2
        have hn : (C g).next d e = some (some d') := h2
        obtain ⟨t, _, fire⟩ := hf
        have hu : ∀ f, e.kind ≠ .ub f := by
          intro f hk
          rw [V5.Core.fires_ub fire hk] at fire
          cases fire.2
        simpa [traceRank] using hdec k d d' e he h1 hu hn)
  simpa [traceRank] using h
/-- **The index warp's strict window**: from the head's shuffle of an index lane (the state before
event `k0`) to the state before any later event `k0 + (m' + 1)`, along a run whose events in the
window are well formed, the state is strictly good, satisfies the tag invariant and the
window's invariant, and fires its event. -/
theorem ix_window (hp : Pre P L m) {u : TState} {es : List Event} {o : Option TState}
    (hr : Run kernel Assumptions.all L g u es o) {k0 m' : Nat} {d dk0 dn : (thread P L g).D}
    {e' : Event} (hreach : (threadSite P L g).toMachine.Reach (some d) u)
    (hafter : (threadSite P L g).toMachine.after (some d) (es.take k0) = some (some dk0))
    (hgate : subOk L g .index = true) (hk0 : ∃ n, dk0 = hshState P L g n)
    (hW : ∀ e ∈ (es.drop k0).take (m' + 1), IxWfT P e)
    (hafter2 : (threadSite P L g).toMachine.after (some dk0) ((es.drop k0).take (m' + 1)) =
      some (some dn))
    (hn : es[k0 + (m' + 1)]? = some e') :
    IxOk P L g dn ∧ ∃ t1 o', (thread P L g).Good (some dn) t1 ∧ QT ixQt t1 ∧
      EStep kernel Assumptions.all L g t1 e' o' := by
  obtain ⟨n, rfl⟩ := hk0
  have hOk (σ : (threadSite P L g).D) (e : Event) (σ' : (threadSite P L g).D)
      (hok : IxOk P L g σ) (hw : IxWfT P e) (hpc : e.pc = (threadSite P L g).pc σ)
      (hn : (threadSite P L g).next σ e = some (some σ')) : IxOk P L g σ' := by
    rw [threadSite_pc σ] at hpc
    rw [threadSite_next] at hn
    exact ixOk_next hok hw hpc hn
  have hQ (t : TState) (hat : (threadSite P L g).AtD (hshState P L g n) t)
      (_ : (threadSite P L g).inv (hshState P L g n)) : QT ixQt t := by
    intro r tg h
    have hpc : t.pc = 1843 := ((threadSite_atD (hshState P L g n) t).mp hat).1
    rw [hpc, show ixQt 1843 = [] by decide +kernel] at h
    simp at h
  obtain ⟨hok, t, o', hat, hi, hQt, hf⟩ :=
    V5.SiteMachine.strictQ_windowPc (threadSite_sound hp)
      (fun _ e hok => ixOk_stepQ hp hok e) hOk hr hreach hafter
      (.inl ⟨hgate, n, rfl⟩) hQ hW
      hafter2 hn
  exact ⟨hok, t, o', ⟨(threadSite_atD dn t).mp hat, (threadSite_inv dn).mp hi⟩, hQt, hf⟩

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

end

section

public section

/-! # The startup's shuffles return the launch's words, and the dispatch's gates pass

The words the startup records (`Startup.RefW`) and the warp the head's exits pass on
(`Wg1.HRef`) are part of the role table's invariant, so the following premise owes them. This
file gives what discharges them and what they give:

* `startup_recv`: **the source fact**. A startup shuffle (the thread's first or second) returns
  the word lane 0 of its warp sent: the launch's warpgroup word (`wgW`), then its warp word
  (`warpW`). The lanes of the warp are followed at every position with at most the collectives
  before the shuffle (`VFrame.GoodUpTo`, from the following induction's earlier events by
  `VFrame.upTo_of_lt`, or from `Follow` itself); at such a position a lane has made at most one
  shuffle, so it is at a startup shuffle (`early`), and lane 0 at the shuffle of the same
  instance sent its word.
* `sel_pass`, `subSel_pass`: **the gates pass** at a state with the invariant: the startup's
  exit records the launch's words, the head's exit is the launch's warp's. So a followed thread
  never enters a stub.
* `head_recv`: the same for the head's shuffle (pc 1843, the thread's third): it returns the
  launch's warp word (`warpW`); `head_refNext` discharges `Wg1.hrefNext`'s shuffle premise.
* `startup_recv_follow`: the source fact under `Follow`. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.Proof

noncomputable section

private theorem shflSource_idx0 (lane : Nat) : shflSource .idx lane 0 31 = (0, true) := by
  simp [shflSource]

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution} {g : Nat}

/-- At a followed position of a lane with at most one shuffle before it, the event (no undefined
behaviour) is fired from the startup's shuffle of that count. -/
private theorem early (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    {h j : Nat} {e : Event} (hj : X.get (h, j) = some e)
    (hu : ∀ f, e.kind ≠ .ub f) (hG : V5.Frame.FollowedAt (threadSite P L) (table P L).J X h j)
    (hc : VFrame.cnt X Execution.isShfl h j ≤ 1) :
    ∃ s : Startup.D, ∃ jj : Fin 2, s.site = .sh jj ∧
      VFrame.cnt X Execution.isShfl h j = jj.val ∧ Startup.Ev L h s e := by
  obtain ⟨σ, hσ, hJ⟩ := thread_followed_state hp hX hj hu hG
  obtain ⟨t, ins, o, hat, hi, hcode, hf⟩ := thread_fired_site hp hX hj hσ hu
  have hev := (shapeOk hp (fun _ => True)).shape h trivial σ t ins e o hJ hat hi hcode hf
  have hn := state_count hσ .shfl
  obtain ⟨s, n⟩ := σ
  simp only [cls] at hn
  rcases s with d | ⟨i | r, d'⟩
  · obtain ⟨-, hW, -⟩ := hJ
    obtain ⟨site, x1, x2⟩ := d
    cases site with
    | sh jj =>
      obtain ⟨h2, -⟩ := hW
      exact ⟨⟨.sh jj, x1, x2⟩, jj, rfl, by simp only [VFrame.cnt]; omega, hev⟩
    | bar => obtain ⟨h2, -⟩ := hW; simp only [VFrame.cnt] at hc; omega
    | enter q => obtain ⟨h2, -⟩ := hW; simp only [VFrame.cnt] at hc; omega
    | elect _ => obtain ⟨h2, -⟩ := hW; simp only [VFrame.cnt] at hc; omega
    | init _ => obtain ⟨h2, -⟩ := hW; simp only [VFrame.cnt] at hc; omega
    | fence => obtain ⟨h2, -⟩ := hW; simp only [VFrame.cnt] at hc; omega
    | alloc => obtain ⟨h2, -⟩ := hW; simp only [VFrame.cnt] at hc; omega
    | allocSt => obtain ⟨h2, -⟩ := hW; simp only [VFrame.cnt] at hc; omega
    | ld => obtain ⟨h2, -⟩ := hW; simp only [VFrame.cnt] at hc; omega
    | trap => obtain ⟨h2, -⟩ := hW; simp only [VFrame.cnt] at hc; omega
    | relinq => obtain ⟨h2, -⟩ := hW; simp only [VFrame.cnt] at hc; omega
  · exfalso
    have h2 : 2 ≤ n .shfl := by
      cases i
      · obtain ⟨-, -, h2, -⟩ := hJ; exact h2
      · obtain ⟨-, -, h2, -⟩ := hJ; exact h2
      · obtain ⟨-, -, h2, -⟩ := hJ; exact h2
    simp only [VFrame.cnt] at hc
    omega
  · exact hJ.elim

/-- A startup shuffle site fires a shuffle. -/
private theorem sh_kind {s : Startup.D} {jj : Fin 2} {e : Event} (hs : s.site = .sh jj)
    (hev : Startup.Ev L g s e) :
    ∃ r ok, e.kind = .shfl .idx (w32 (if jj.val = 0 then BitVec.ofNat 64 (tidOf L g / 128)
      else Word.shru (tw L g) 5)) 0 31 r ok := by
  obtain ⟨site, x1, x2⟩ := s
  simp only at hs
  subst hs
  fin_cases jj
  · exact hev
  · exact hev

/-- **The source fact of the startup's shuffles**: the thread's shuffle with `jj` shuffles before
it returns the launch's warpgroup word (`jj = 0`) or warp word (`jj = 1`), when the lanes of its
warp are followed at the positions with at most the collectives before it. -/
theorem startup_recv (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    {k pc : Nat} {a r : Value} {ok : Bool} {jj : Fin 2}
    (he : X.get (g, k) = some ⟨pc, .shfl .idx a 0 31 r ok⟩)
    (hc : VFrame.cnt X Execution.isShfl g k = jj.val)
    (IH : VFrame.GoodUpTo (threadSite P L) (table P L).J X (g % L.block / 32)
      (((X.tr g).take k).countP VFrame.isColl)) :
    r = w32 (if jj.val = 0 then wgW L g else warpW L g) := by
  have hg := V5.Frame.lt_of_get hX he
  have hb : L.block % 32 = 0 := by rw [hp.block]
  have hj1 := jj.isLt
  rw [VFrame.countColl] at IH
  simp only [VFrame.cnt] at hc
  rw [hc] at IH
  obtain ⟨j, pc', b', c', r', o', hsj, hG, hcs, -⟩ := VFrame.shfl_src hb hX hg rfl he hc IH
    (fun h j e _ _ hj hv hG hcs _ => by
      obtain ⟨s, jj', hs, -, hev⟩ := early hp hX hj
        (fun f hk => by simp [voteWith, voteClass, hk] at hv) hG (by omega)
      obtain ⟨r0, ok0, hk⟩ := sh_kind hs hev
      simp [voteWith, voteClass, hk] at hv)
    (fun h j pc _ _ hj hG hcs _ => by
      obtain ⟨s, jj', hs, -, hev⟩ := early hp hX hj (fun f hk => by cases hk) hG
        (by omega)
      obtain ⟨r0, ok0, hk⟩ := sh_kind hs hev
      cases hk)
  obtain ⟨s, jj', hs, hc', hev⟩ := early hp hX hsj (fun f hk => by cases hk) hG
    (by omega)
  have hjj : jj' = jj := Fin.ext (by omega)
  obtain ⟨r0, ok0, hk⟩ := sh_kind hs hev
  rw [hjj] at hk
  simp only [Kind.shfl.injEq] at hk
  obtain ⟨-, hr, -⟩ := hk
  rw [hr, shflSource_idx0]
  fin_cases jj
  · simp only [↓reduceIte]
    show _ = w32 (BitVec.ofNat 64 (wgOf L g))
    rw [← lane0_wg hp g]
    rfl
  · simp only [one_ne_zero, ↓reduceIte]
    show w32 (truncBits 32 (BitVec.ofNat 64 (tidOf L _)) >>> (5 : Nat)) = _
    rw [shru_tw hp]
    simp only [warpW, lane0_warp hp g]

/-- At a followed position of a warpgroup-1 lane with at most two shuffles before it, the event
(no undefined behaviour) is no vote and no `exit`, and a shuffle after two is the head's, which
sends the lane's warp index. -/
private theorem early_head (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    {h j : Nat} {e : Event} (hj : X.get (h, j) = some e)
    (hu : ∀ f, e.kind ≠ .ub f) (hG : V5.Frame.FollowedAt (threadSite P L) (table P L).J X h j)
    (hc : VFrame.cnt X Execution.isShfl h j ≤ 2) (hwg : wgOf L h = 1) :
    voteClass e.kind = none ∧ e.kind ≠ .exit ∧
      (VFrame.cnt X Execution.isShfl h j = 2 → ∀ md a b c r ok,
        e.kind = .shfl md a b c r ok → a = w32 (Word.shru (tw L h) 5)) := by
  obtain ⟨σ, hσ, hJ⟩ := thread_followed_state hp hX hj hu hG
  obtain ⟨t, ins, o, hat, hi, hcode, hf⟩ := thread_fired_site hp hX hj hσ hu
  have hev := (shapeOk hp (fun _ => True)).shape h trivial σ t ins e o hJ hat hi hcode hf
  have hn := state_count hσ .shfl
  obtain ⟨s, n⟩ := σ
  simp only [cls] at hn
  simp only [VFrame.cnt] at hc ⊢
  rw [← hn] at hc ⊢
  rcases s with d | ⟨i | r, d'⟩
  · have hx : Startup.exitOf d = none := by
      have := hi.2
      simpa [selectRole, startupEnter] using this
    obtain ⟨hv, hsh⟩ := Startup.ev_coll hev hx
    obtain ⟨-, hex, -⟩ := Startup.ev_quiet hev hx
    refine ⟨hv, hex, fun h2 md a b c r ok hk => ?_⟩
    obtain ⟨jj, hs⟩ := hsh md a b c r ok hk
    obtain ⟨-, hW, -⟩ := hJ
    obtain ⟨site, x1, x2⟩ := d
    simp only at hs
    subst hs
    obtain ⟨hcnt, -⟩ := hW
    have := jj.isLt
    omega
  · cases i with
    | wg0 => obtain ⟨-, -, -, hg⟩ := hJ; simp [Entry.wg, hwg] at hg
    | dequant => obtain ⟨-, -, -, hg⟩ := hJ; simp [Entry.wg, hwg] at hg
    | wg1 =>
      obtain ⟨-, hW, -, -⟩ := hJ
      rcases d' with s | ⟨jj | r, d⟩
      · have hx := hi.2
        cases s with
        | smr =>
          obtain ⟨inst, hk⟩ := hev
          exact ⟨by simp [hk, voteClass], by simp [hk], fun _ md a b c r ok h => by
            rw [hk] at h; cases h⟩
        | hsh =>
          obtain ⟨r, ok, hk⟩ := hev
          refine ⟨by simp [hk, voteClass], by simp [hk], fun _ md a b c r' ok' h => ?_⟩
          rw [hk] at h
          cases h
          rfl
        | _ => simp [selectRole, wg1Enter, Wg1.exitOf] at hx
      · have h3 : 3 ≤ n .shfl := by cases jj <;> exact hW.1
        omega
      · exact hW.elim
  · exact hJ.elim

/-- **The source fact of the head's shuffle**: a warpgroup-1 lane's shuffle after the startup's
two (pc 1843) returns the launch's warp word, when the lanes of its warp are followed at the
positions with at most the collectives before it. -/
theorem head_recv (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    {k pc : Nat} {a r : Value} {ok : Bool}
    (he : X.get (g, k) = some ⟨pc, .shfl .idx a 0 31 r ok⟩)
    (hc : VFrame.cnt X Execution.isShfl g k = 2) (hwg : wgOf L g = 1)
    (IH : VFrame.GoodUpTo (threadSite P L) (table P L).J X (g % L.block / 32)
      (((X.tr g).take k).countP VFrame.isColl)) :
    r = w32 (warpW L g) := by
  have hg := V5.Frame.lt_of_get hX he
  have hb : L.block % 32 = 0 := by rw [hp.block]
  have hsame : ∀ h, h % L.block / 32 = g % L.block / 32 → wgOf L h = 1 := by
    intro h hh
    simp only [wgOf, tidOf_eq hp] at hwg ⊢
    rw [hp.block] at hh
    omega
  rw [VFrame.countColl] at IH
  simp only [VFrame.cnt] at hc
  rw [hc] at IH
  obtain ⟨j, pc', b', c', r', o', hsj, hG, hcs, -⟩ := VFrame.shfl_src hb hX hg rfl he hc IH
    (fun h j e hw _ hj hv hG hcs _ => by
      obtain ⟨hv', -, -⟩ := early_head hp hX hj
        (fun f hk => by simp [voteWith, voteClass, hk] at hv) hG hcs (hsame h hw.2)
      simp [voteWith, hv'] at hv)
    (fun h j pc hw _ hj hG hcs _ => by
      obtain ⟨-, hex, -⟩ := early_head hp hX hj (fun f hk => by cases hk) hG hcs
        (hsame h hw.2)
      exact hex rfl)
  obtain ⟨-, -, hsrc⟩ := early_head hp hX hsj (fun f hk => by cases hk) hG (by omega)
    (hsame _ (by
      obtain ⟨-, hw, -⟩ := VFrame.lane_facts hb hg rfl
        (Step.shflSource_lt .idx (show PTX.laneOf L g < 32 from Nat.mod_lt _ (by decide)) 0 31)
      exact hw))
  have ha := hsrc hcs _ _ _ _ _ _ rfl
  rw [ha, shflSource_idx0]
  show w32 (truncBits 32 (BitVec.ofNat 64 (tidOf L _)) >>> (5 : Nat)) = _
  rw [shru_tw hp]
  simp only [warpW, lane0_warp hp g]

/-- **The startup's gate passes** at an exit state with the invariant. -/
theorem sel_pass {d : Startup.D} {n : Cls → Nat} {r : Entry} (hJ : startupJ P L g d n)
    (hx : startupEnter P L g d = some r) : sel P L g r d = some r := by
  obtain ⟨-, hW, -⟩ := hJ
  obtain ⟨site, x1, x2⟩ := d
  cases site with
  | enter q =>
    obtain ⟨-, h1, h2⟩ := hW
    exact ite_eq_left_of_eq_true _ _ (eq_true (show x1 = wgW L g ∧ x2 = warpW L g from ⟨h1, h2⟩))
  | _ => simp [startupEnter, Startup.exitOf] at hx

/-- **Warpgroup 1's gates pass** at a head exit with the invariant. -/
theorem subSel_pass {s : Wg1.Site} {sh : Nat} {r : SubEntry} (hJ : Wg1.HRef L g s sh)
    (hx : wg1Enter P L g s = some r) : subSel P L g r s = some r := by
  cases s <;> simp only [wg1Enter, Wg1.exitOf, Option.map_some, Option.map_none,
    Option.some.injEq, reduceCtorEq] at hx <;> subst hx <;> simp only [Wg1.HRef] at hJ
  · obtain ⟨-, hw⟩ := hJ
    simp [subSel, subOk, hw]
  · obtain ⟨-, hw⟩ := hJ
    simp [subSel, subOk, hw]
  · obtain ⟨-, hw⟩ := hJ
    simp only [subSel, subOk, hw, beq_self_eq_true, ↓reduceIte]
  · obtain ⟨-, h4, h7⟩ := hJ
    simp [subSel, subOk, h4, h7]

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

end

section

public section

/-! # The following, step by step: the startup and its hand-offs

The following theorem (`Common/FollowProof.lean`) runs the library's induction
(`VFrame.followedOn`) with the role table's invariant and one more fact, `fresh`: before a role
starts, the role classes of the ledger count nothing (`RoleZero`), since every earlier event is
at a pc of the startup (below 103) or of warpgroup 1's head (1842–1852); a sub-role's state is
not a returning one. `JF` is the pair.

This file gives the thread machine's successor at a startup state and at a fragment state
(`next_startup`, `next_frag`), the first states of the warpgroups with their invariants at zero
role counts, and the startup's good step `startup_good`: from a state with the invariant and an
event of its shape whose shuffle returned the launch's word (`hrecv`, `Common/Recv.lean`), the
machine does not stop (the read-back at pc 92 is followed on every value) and the
successor has `JF`: a startup state by `Startup.refNext`, or, after barrier 0, the first state of
the warpgroup the gate passes (`sel_pass`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.Proof

noncomputable section

variable {P : Params} {L : Launch} {m : Mem0} {g : Nat}

/-! ### The extra fact -/

/-- The role classes of the ledger count nothing. -/
@[expose]
def RoleZero (n : Cls → Nat) : Prop :=
  (fun c => n (.mma c)) = (fun _ => 0) ∧ (fun c => n (.tma c)) = (fun _ => 0) ∧
    (fun c => n (.index c)) = (fun _ => 0) ∧ (fun c => n (.dequant c)) = (fun _ => 0) ∧
    (fun c => n (.wg0 c)) = (fun _ => 0)

/-- Before a role starts the role classes count nothing: at the startup, and at warpgroup 1's
head before undefined behaviour; a sub-role's state of the machine does not return to the head
(its return state is the head's, `subBack`). -/
@[expose]
def fresh : (thread P L g).D → Prop
  | (.inl _, n) => RoleZero n
  | (.inr ⟨.inl .wg1, .inl _⟩, n) => n .ub = 0 → RoleZero n
  | (.inr ⟨.inl .wg1, .inr ⟨.inl i, d⟩⟩, _) => subBack P L g i d = none
  | _ => True

/-- **The invariant of the following induction**: the role table's and `fresh`. -/
@[expose]
def JF (P : Params) (L : Launch) (g : Nat) (σ : (thread P L g).D) : Prop :=
  (table P L).J g σ ∧ fresh σ

/-- An event at a pc of the startup or of warpgroup 1's head counts in no role class. -/
theorem RoleZero.bump {n : Cls → Nat} {e : Event} (h : RoleZero n)
    (hpc : e.pc < 103 ∨ (1842 ≤ e.pc ∧ e.pc ≤ 1852)) : RoleZero (V5.SiteMachine.bump cls n e) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  have q1 := Mma.cls_of_not_inRole (e := e)
    (by simp only [Mma.inRole, decide_eq_false_iff_not]; omega)
  have q2 := Tma.cls_outside (e := e)
    (by simp only [Tma.inRole, decide_eq_false_iff_not]; omega)
  have q3 := Index.cls_outside (e := e)
    (by simp only [Index.inRole, decide_eq_false_iff_not]; omega)
  have q4 := Dequant.cls_of_not_inRole (e := e)
    (by simp only [Dequant.inRole, decide_eq_false_iff_not]; omega)
  have q5 := Wg0.cls_of_not_inRole (e := e)
    (by simp only [Wg0.inRole, decide_eq_false_iff_not]; omega)
  refine ⟨funext fun c => ?_, funext fun c => ?_, funext fun c => ?_, funext fun c => ?_,
    funext fun c => ?_⟩
  · simp only [V5.SiteMachine.bump, cls, q1, congrFun h1 c]; rfl
  · simp only [V5.SiteMachine.bump, cls, q2, congrFun h2 c]; rfl
  · simp only [V5.SiteMachine.bump, cls, q3, congrFun h3 c]; rfl
  · simp only [V5.SiteMachine.bump, cls, q4, congrFun h4 c]; rfl
  · simp only [V5.SiteMachine.bump, cls, q5, congrFun h5 c]; rfl

/-! ### The thread machine's successor -/

theorem next_startup (d : Startup.D) (n : Cls → Nat) (e : Event) :
    (thread P L g).next (.inl d, n) e =
      (Startup.succ L g d e).map (Option.map fun d' =>
        (enterTable (startupCode P L g) (threadPartTable P L g)
          (selectRole (startupEnter P L g) (sel P L g)) d', V5.SiteMachine.bump cls n e)) := by
  change ((threadDispatch P L g).counted cls).next (.inl d, n) e = _
  rw [V5.SiteMachine.counted_next]
  change ((Startup.succ L g d e).map (Option.map (fun d' =>
    V5.SiteMachine.enter (Startup.siteMachine L g).toDeferred (threadParts P L g)
      (selectRole (startupEnter P L g) (sel P L g)) d'))).map _ = _
  simp only [threadEnter_eq]
  rcases Startup.succ L g d e with _ | _ | d' <;> rfl

theorem next_frag (i : Entry) (d : (frag P L g i).D) (n : Cls → Nat) (e : Event) :
    (thread P L g).next (.inr ⟨.inl i, d⟩, n) e =
      ((frag P L g i).next d e).map (Option.map fun d' =>
        (.inr ⟨.inl i, d'⟩, V5.SiteMachine.bump cls n e)) := by
  exact thread_next_part (.inl i) d n e

/-- The thread machine's first state is the startup's, with no events counted. -/
theorem thread_init : (thread P L g).init = (.inl (Startup.siteMachine L g).init, fun _ => 0) := rfl

/-- **The first state has the invariant.** -/
theorem jf_init : JF P L g (thread P L g).init := by
  rw [thread_init]
  exact ⟨⟨Startup.ref_init.1, Startup.ref_init.2, Startup.refT_init⟩, rfl, rfl, rfl, rfl, rfl⟩

/-! ### The warpgroups' first states -/

theorem wg0_ref0 : Wg0.Ref P L g (Wg0.Control.sites P L g (warpW L g)).init (fun _ => 0) := by
  intro _
  simp [Wg0.RefCore, Wg0.RefAt, Wg0.Counts, Wg0.Site.reg, Wg0.acqCnt, Wg0.arrCnt, Wg0.use,
    ringUses, Wg0.ind, Wg0.LaunchOk, Wg0.Site.lens, Wg0.BarOk, Wg0.barTot, Wg0.barOrd,
    Wg0.Site.bidx]

/-- The warpgroup an entry's barrier exit passes to, by the launch's warpgroup. -/
@[expose]
def entryOfWg (L : Launch) (g : Nat) : Entry :=
  if wgOf L g = 1 then .wg1 else if wgOf L g = 2 then .dequant else .wg0

theorem wgOf_lt (hp : Pre P L m) : wgOf L g < 3 := by
  have := tidOf_eq hp g
  have := Nat.mod_lt g (show 0 < 384 by decide)
  unfold wgOf
  omega

/-- The barrier's exit passes to the launch's warpgroup. -/
theorem enter_wg (hp : Pre P L m) {d : Startup.D} (hx1 : d.x1 = wgW L g) :
    startupEnter P L g (Startup.enterOf d) = some (entryOfWg L g) := by
  have h3 := wgOf_lt (g := g) hp
  simp only [startupEnter, Startup.enterOf, hx1, entryOfWg, wgW]
  generalize wgOf L g = w at h3 ⊢
  interval_cases w <;>
    simp (config := { decide := true }) [Startup.exitOf]

/-- **The first state of the launch's warpgroup has the invariant**, after barrier 0 and the
startup's two shuffles, at zero role counts. -/
theorem frag_init (hp : Pre P L m) (n : Cls → Nat) (hz : RoleZero n)
    (hb : 1 ≤ n .bar0) (hs : n .shfl = 2)
    (ht : n .tmem = if Word.scmpi .ne .b (warpW L g) 0 then 0 else 2) :
    JF P L g (.inr ⟨.inl (entryOfWg L g), (frag P L g (entryOfWg L g)).init⟩, n) := by
  obtain ⟨-, -, -, hd, hw⟩ := id hz
  have h3 := wgOf_lt (g := g) hp
  unfold entryOfWg
  by_cases h1 : wgOf L g = 1
  · rw [ite_eq_left h1]
    exact ⟨⟨hb, ⟨hs, h1⟩, by omega, h1⟩, fun _ => hz⟩
  rw [ite_eq_right h1]
  by_cases h2 : wgOf L g = 2
  · rw [ite_eq_left h2]
    refine ⟨⟨hb, fun _ => ?_, by omega, h2⟩, trivial⟩
    rw [hd]
    exact Dequant.ref_init
  rw [ite_eq_right h2]
  refine ⟨⟨hb, ⟨fun _ => ?_, fun _ => ?_⟩, by omega, by simp only [Entry.wg]; omega⟩, trivial⟩
  · rw [hw]
    exact wg0_ref0
  · simp [Wg0.TmemAt, ht]

/-! ### The startup's step -/

/-- The barrier's exit is an entry state. -/
theorem enterOf_site (d : Startup.D) : ∃ q, (Startup.enterOf d).site = .enter q := by
  unfold Startup.enterOf
  split_ifs <;> exact ⟨_, rfl⟩

theorem word32_some {v : Value} {f : BitVec 64 → Startup.D} {d' : Startup.D}
    (h : Startup.word32 v f = some (some d')) : ∃ x, d' = f x := by
  unfold Startup.word32 at h
  split at h
  · exact ⟨_, (Option.some.inj (Option.some.inj h)).symm⟩
  · cases h

theorem afterLd_some {d d' : Startup.D} {v : Value} (h : Startup.afterLd d v = some (some d')) :
    Startup.exitOf d' = none := by
  unfold Startup.afterLd at h
  split at h
  · split_ifs at h <;> (obtain rfl := Option.some.inj (Option.some.inj h); rfl)
  · cases h

/-- Only the barrier's step leaves the startup. -/
theorem succ_enter {d d' : Startup.D} {e : Event} (hs : Startup.succ L g d e = some (some d'))
    (hx : Startup.exitOf d' ≠ none) : d.site = .bar ∧ d' = Startup.enterOf d := by
  obtain ⟨site, x1, x2⟩ := d
  cases site with
  | bar => exact ⟨rfl, (Option.some.inj (Option.some.inj hs)).symm⟩
  | sh j =>
    exfalso
    simp only [Startup.succ] at hs
    split at hs
    · obtain ⟨x, rfl⟩ := word32_some hs
      fin_cases j <;> simp only at hx <;> (try split_ifs at hx) <;> simp [Startup.exitOf] at hx
    · cases hs
  | ld =>
    exfalso
    simp only [Startup.succ] at hs
    split at hs
    · split at hs
      · exact hx (afterLd_some hs)
      · cases hs
    · cases hs
  | elect j =>
    exfalso
    simp only [Startup.succ] at hs
    split at hs
    · fin_cases j <;> simp only at hs <;> (try split_ifs at hs) <;>
        (obtain rfl := Option.some.inj (Option.some.inj hs); simp [Startup.exitOf] at hx)
    · cases hs
  | enter q => simp [Startup.succ] at hs
  | trap => simp [Startup.succ] at hs
  | init k =>
    exfalso
    simp only [Startup.succ, Option.some.injEq] at hs
    subst hs
    simp only [Startup.initSucc] at hx
    split_ifs at hx <;> simp [Startup.exitOf] at hx
  | alloc =>
    exfalso
    simp only [Startup.succ] at hs
    split_ifs at hs <;>
      (obtain rfl := Option.some.inj (Option.some.inj hs); simp [Startup.exitOf] at hx)
  | _ =>
    exfalso
    simp only [Startup.succ, Option.some.injEq] at hs
    subst hs
    simp [Startup.exitOf] at hx

/-- **The startup does not stop** at a state with its invariant, on an event of its shape whose
shuffle returned a word (the read-back is followed on every value: `Startup.afterLd`). -/
theorem startup_live {d : Startup.D} {e : Event} {mi b0 : Nat} (hR : Startup.Ref d mi b0)
    (hev : Startup.Ev L g d e)
    (hrecv : ∀ a r ok, e.kind = .shfl .idx a 0 31 r ok → ∃ x, r = w32 x) :
    Startup.succ L g d e ≠ some none := by
  obtain ⟨site, x1, x2⟩ := d
  cases site with
  | sh j =>
    fin_cases j <;> obtain ⟨r, ok, hk⟩ := hev <;> obtain ⟨x, rfl⟩ := hrecv _ r ok hk <;>
      simp [Startup.succ, hk, Startup.word32]
  | elect j =>
    obtain ⟨inst, ld, -, hk⟩ := hev
    fin_cases j <;> simp [Startup.succ, hk]
  | ld =>
    rcases hev with ⟨a, bs, hk, -⟩ | ⟨f, hk⟩
    · simp only [Startup.succ, hk]
      split
      · simp only [Startup.afterLd]
        split
        · split_ifs <;> simp
        · simp
      · simp
    · simp [Startup.succ, hk]
  | enter q => simp [Startup.succ]
  | _ => simp [Startup.succ]

/-- **The startup steps well**: from a state with the invariant and zero role counts, on an event
of its shape at its pc whose shuffle returned the launch's word, the machine does not stop and
the successor has `JF`. -/
theorem startup_good (hp : Pre P L m) {d : Startup.D} {n : Cls → Nat} {e : Event}
    (hJ : startupJ P L g d n) (hz : RoleZero n) (hev : Startup.Ev L g d e) (hpc : e.pc ≤ 97)
    (hrecv : ∀ a r ok, e.kind = .shfl .idx a 0 31 r ok →
      r = w32 (if n .shfl = 0 then wgW L g else warpW L g)) :
    VFrame.StepGood (threadSite P L) (JF P L) g (.inl d, n) e := by
  obtain ⟨hR, hW, hT⟩ := hJ
  have hz' := hz.bump (e := e) (.inl (by omega))
  unfold VFrame.StepGood
  rw [threadSite_next]
  rw [next_startup]
  rcases hs : Startup.succ L g d e with _ | _ | d'
  · simp
  · exact absurd hs (startup_live hR hev (fun a r ok hk => ⟨_, hrecv a r ok hk⟩))
  refine ⟨by simp, fun σ' h' => ?_⟩
  simp only [Option.map_some, Option.some.injEq] at h'
  subst h'
  obtain ⟨hR', hW'⟩ := Startup.refNext hp hR hW hev hs hrecv
  have hT' := Startup.refT_next hT hev hs
  have hJ' : startupJ P L g d' (V5.SiteMachine.bump cls n e) := ⟨hR', hW', hT'⟩
  cases hx : startupEnter P L g d' with
  | none =>
    rw [enterTable_none (by simp [selectRole, hx])]
    exact ⟨hJ', hz'⟩
  | some r =>
    have hsel := sel_pass hJ' hx
    obtain ⟨-, rfl⟩ := succ_enter hs (by
      intro h0
      simp [startupEnter, h0] at hx)
    obtain ⟨q, hq⟩ := enterOf_site d
    have hR2 := hR'
    have hW2 := hW'
    unfold Startup.Ref at hR2
    unfold Startup.RefW at hW2
    rw [hq] at hR2 hW2
    obtain ⟨-, hb⟩ := hR2
    obtain ⟨hsh, hx1, hx2⟩ := hW2
    have hT2 := hT'
    unfold Startup.RefT at hT2
    rw [hq, hx2] at hT2
    have hx1' : d.x1 = wgW L g := by
      rw [← hx1]
      unfold Startup.enterOf
      split_ifs <;> rfl
    have hwg := enter_wg (P := P) hp (d := d) hx1'
    rw [hx, Option.some.injEq] at hwg
    subst hwg
    rw [enterTable_some (i := .inl (entryOfWg L g)) (by simp [selectRole, hx, hsel])]
    exact frag_init hp _ hz' (Nat.le_of_eq hb.symm) hsh hT2

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

end

end

section

public section

/-! # Where the index warp's states come from

`next_into_index`: a step of the thread machine into a state of the index warp is a step of an
index state, or of the head's shuffle (the index warp is entered only by the head's dispatch on
the word `7`). `index_origin`: along a lane's trace, the state before any event at an index state
follows the head's shuffle state at an earlier event. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.Proof Index

noncomputable section

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution} {g : Nat}

/-- The startup's entry never lands on an index state. -/
theorem enter_top_ne_index {s : (startupCode P L g).D} {d' : Index.D}
    (ha : enterTable (startupCode P L g) (threadPartTable P L g)
      (selectRole (startupEnter P L g) (sel P L g)) s =
      Sum.inr ⟨Sum.inl Entry.wg1, Sum.inr ⟨Sum.inl SubEntry.index, d'⟩⟩) : False := by
  unfold enterTable V5.SiteMachine.enter at ha
  split at ha
  · rename_i i _
    simp only [Sum.inr.injEq] at ha
    cases i with
    | inl e =>
      cases e <;> simp only [Sigma.mk.inj_iff, Sum.inl.injEq, reduceCtorEq, false_and] at ha
      obtain ⟨-, h2⟩ := ha
      have h3 := eq_of_heq h2
      simp [V5.SiteMachine.enter, selectRole, wg1Enter, Wg1.exitOf] at h3
    | inr r => simp at ha
  · simp at ha

/-- **The index warp is entered from the head's shuffle.** -/
theorem next_into_index {σ σ' : (thread P L g).D} {e : Event}
    (h : (thread P L g).next σ e = some (some σ')) {d' : Index.D} {n' : Cls → Nat}
    (hσ' : σ' = idxState P L g d' n') :
    (∃ d n, σ = idxState P L g d n) ∨ ∃ n, σ = hshState P L g n := by
  obtain ⟨x, n⟩ := σ
  obtain ⟨h1, -⟩ := thread_counted_next_some h
  subst hσ'
  rcases x with s | ⟨i, y⟩
  · exfalso
    change ((Startup.succ L g s e).map (Option.map fun s' =>
      V5.SiteMachine.enter (Startup.siteMachine L g).toDeferred (threadParts P L g)
        (selectRole (startupEnter P L g) (sel P L g)) s')) = _ at h1
    simp only [Option.map_eq_some_iff] at h1
    obtain ⟨a, -, a1, rfl, ha⟩ := h1
    rw [threadEnter_eq] at ha
    exact enter_top_ne_index ha
  · have nextRole :
        ∃ d2, (threadPartTable P L g i).next y e = some (some d2) ∧
          (idxState P L g d' n').1 = .inr ⟨i, d2⟩ := by
      rw [V5.SiteMachine.branch_next_inr, threadPart_next] at h1
      change ((threadPartTable P L g i).next y e).map
        (Option.map fun z => .inr ⟨i, z⟩) = some (some (idxState P L g d' n').1) at h1
      simp only [Option.map_eq_some_iff] at h1
      obtain ⟨_, hnext, d2, hd2, hstate⟩ := h1
      exact ⟨d2, hnext.trans (congrArg some hd2), hstate.symm⟩
    obtain ⟨d2, hd2, hs1⟩ := nextRole
    rcases i with i | r
    · cases i
      · simp at hs1
      · simp only [Sum.inr.injEq, Sigma.mk.inj_iff, heq_eq_eq, true_and] at hs1
        obtain rfl := hs1
        change (wg1Loop P L g).next y e =
          some (some (.inr ⟨Sum.inl SubEntry.index, d'⟩)) at hd2
        rcases y with s | ⟨j, dj⟩
        · right
          cases s
          all_goals first
            | exact ⟨n, rfl⟩
            | simp [Wg1.headSiteMachine, Wg1.succ,
                V5.SiteMachine.enter, selectRole, wg1Enter, Wg1.exitOf] at hd2
        · rcases j with j | r
          · have hk : ∀ (i : SubEntry) (dd : (subFrag P L g i).D),
                (wg1Code P L g).next (.inr ⟨Sum.inl i, dd⟩) e =
                  some (some (.inr ⟨Sum.inl SubEntry.index, d'⟩)) → i = SubEntry.index := by
              intro i dd hh
              cases i
              all_goals first
                | rfl
                | (exfalso
                   change (((subFrag P L g _).next dd e).map _) = _ at hh
                   simp only [Option.map_eq_some_iff] at hh
                   obtain ⟨a, -, a1, rfl, ha⟩ := hh
                   unfold V5.SiteMachine.backEnter at ha
                   split at ha
                   · rename_i p hp
                     first
                       | (simp only [subBack] at hp; simp at hp)
                       | (simp only [subBack] at hp
                          split at hp
                          · split_ifs at hp
                            obtain rfl := Option.some.inj hp
                            unfold V5.SiteMachine.enter at ha
                            simp [selectRole, wg1Enter, Wg1.exitOf] at ha
                            split at ha
                            · rename_i hs
                              obtain ⟨h5, -⟩ := ha
                              obtain rfl := Sum.inl.inj h5
                              simp only [subSel] at hs
                              split_ifs at hs; simp at hs
                            · simp at ha
                          · cases hp)
                   · simp at ha)
            obtain rfl := hk j dj hd2
            exact .inl ⟨dj, n, rfl⟩
          · simp [wg1Parts, stubSite] at hd2
      · simp at hs1
    · simp at hs1

/-- **An index state follows the head's shuffle state** along a lane's trace. -/
theorem index_origin {d : Index.D} {n : Cls → Nat} :
    ∀ {k : Nat}, threadStateAt P L X g k = some (some (idxState P L g d n)) →
      ∃ k0 n0, k0 < k ∧ threadStateAt P L X g k0 = some (some (hshState P L g n0)) := by
  intro k
  induction k generalizing d n with
  | zero =>
    intro h
    rw [threadState_zero] at h
    have h1 := congrArg Prod.fst (Option.some.inj (Option.some.inj h))
    exact (enter_top_ne_index (s := (startupCode P L g).init) h1).elim
  | succ k ih =>
    intro h
    cases hg : (X.tr g)[k]? with
    | none =>
      have hl : (X.tr g).length ≤ k := List.getElem?_eq_none_iff.mp hg
      rw [threadState_of_le (by omega), ← threadState_of_le hl] at h
      obtain ⟨k0, n0, hk, h0⟩ := ih h
      exact ⟨k0, n0, by omega, h0⟩
    | some f =>
      rw [threadState_succ (P := P) (L := L) hg] at h
      cases hs : threadStateAt P L X g k with
      | none => simp [hs] at h
      | some o =>
        rw [hs] at h
        cases o with
        | none => simp [V5.SiteMachine.toMachine] at h
        | some σ0 =>
          rcases next_into_index h rfl with ⟨d0, n0, rfl⟩ | ⟨n0, rfl⟩
          · obtain ⟨k0, n1, hk, h0⟩ := ih hs
            exact ⟨k0, n1, by omega, h0⟩
          · exact ⟨k, n0, by omega, hs⟩

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

end
