-- SPDX-License-Identifier: Apache-2.0
module

import Kernels.FlashAttn4Fwd.Proof.Cert.Shard0
import Kernels.FlashAttn4Fwd.Proof.Cert.Shard1
import Kernels.FlashAttn4Fwd.Proof.Cert.Shard2
import Kernels.FlashAttn4Fwd.Proof.Cert.Shard3
import Kernels.FlashAttn4Fwd.Proof.Cert.Shard4
import Kernels.FlashAttn4Fwd.Proof.Cert.Shard5
import Kernels.FlashAttn4Fwd.Proof.Cert.Shard6
import Kernels.FlashAttn4Fwd.Proof.Cert.Shard7
import Kernels.FlashAttn4Fwd.Proof.Cert.Shard8
import Kernels.FlashAttn4Fwd.Proof.Cert.Shard9
import Kernels.FlashAttn4Fwd.Proof.Ref.PrologueV5
import Kernels.FlashAttn4Fwd.Proof.Ref.StoreV5
import Kernels.FlashAttn4Fwd.Proof.Ref.CorrectionV5
import Kernels.FlashAttn4Fwd.Proof.Ref.LoaderV5
import Kernels.FlashAttn4Fwd.Proof.Ref.MmaV5
import Kernels.FlashAttn4Fwd.Proof.Ref.SoftmaxV5
public import Kernels.FlashAttn4Fwd.Proof.Interface.Thread
public import Kernels.FlashAttn4Fwd.Proof.Ref.FactsRoles
public import Kernels.FlashAttn4Fwd.Proof.Ref.FactsWarps
public import Kernels.FlashAttn4Fwd.Proof.Ref.Follow
public import Kernels.FlashAttn4Fwd.Proof.Ref.LoaderMmaTrace
public import Kernels.FlashAttn4Fwd.Proof.Ref.SoftmaxStoreTrace
public import Kernels.FlashAttn4Fwd.Proof.Support

public section

-- ===== from FactsMmaExit =====
/-! # The MMA warp's end

A lane of warp 12 exits at the exit site, after its hand-off arrival on the peer's handshake
barrier and a successful poll of its own (`Counts.handoff`, `Counts.dealloc`; the arrival comes
before the wait site, `ExitFacts.mma_exit`). At its hand-off, a lane of the leader CTA has done
every item of its cluster (`Counts.done`), so it has polled each ring full barrier for every
use of those items (`Counts.qFull`, `Counts.kvFull`; `ExitFacts.mma_full`).

The premises of the cross-warp layer that are facts of the MMA role are proved here for warp 12
(`Cross.*_mma`): the exit after two `bar.sync 2`, the uses of the other CTA before the second
one, the base-word write and reads, and the barriers the arrivals and polls name. -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof
open PTX PTX.Proof PTX.Flow PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section
set_option maxRecDepth 100000

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}

/-- **The field `ExitFacts.mma_exit`.** -/
theorem ExitFacts_mma_exit (hpre : Pre P L mem0) (hX : Consistent L kernel asms mem0 X)
    (ht : V5.Frame.Tracked (code L) X) {g k pc : Nat} (_ : g < L.threads) (hw : warpOf L g = 12)
    (he : X.get (g, k) = some ⟨pc, .exit⟩) :
    ∃ a w, a < w ∧ w < k ∧
      (∃ pca tx cnt rel sc, X.get (g, a) =
        some ⟨pca, .arrive (FBar.loc L (pairCta (ctaOf L g)) .dealloc) tx cnt rel sc⟩) ∧
      ∃ pcw acq sc, X.get (g, w) =
        some ⟨pcw, .wait (FBar.loc L (ctaOf L g) .dealloc) 0 true acq sc⟩ := by
  obtain ⟨d, t, ins, o, -, hJ, -, -, -, -, hc, hf⟩ :=
    mma_state hpre hX ht he hw (by simp [Prologue.ProKind]) (fun f h => by cases h)
  have h1 := hJ.dealloc
  rw [Mma.exit_site hc hf rfl] at h1
  obtain ⟨w, pcw, p, acq, sc, hwk, hgw⟩ := exists_okPoll (X := X) (by rw [h1]; decide)
  obtain ⟨d', hJ', hs', -, rfl, -, -⟩ := mma_hs_wait hpre hX ht hw hgw
  have h2 := hJ'.handoff
  rw [hs'] at h2
  unfold arrivals at h2
  obtain ⟨a, e, ha, hea, hp, -⟩ := exists_nthEv (X := X)
    (p := arrivesOn (FBar.loc L (Mma.peer L g) .dealloc)) (g := g) (k := w) (n := 0)
    (by rw [h2]; decide)
  unfold arrivesOn sourceArrive at hp
  split at hp
  · rename_i m tx c rel sc' hk
    simp only [decide_eq_true_eq] at hp
    subst hp
    refine ⟨a, w, ha, hwk, ⟨e.pc, tx, c, rel, sc', ?_⟩, pcw, acq, sc, hgw⟩
    rw [hea, ← peer_eq hpre, ← hk]
  · cases hp

/-- Items of the cluster below the done ones are done: work items grow with the item. -/
theorem item_lt {g i j : Nat} (h : workOf L g i < totOf L) (hd : totOf L ≤ Mma.work L g j) :
    i < j := by
  have h' : clusterOf L g + i * clusterCount L < clusterOf L g + j * clusterCount L := by
    have := h
    unfold workOf at this
    unfold Mma.work at hd
    exact Nat.lt_of_lt_of_le this hd
  exact Nat.lt_of_mul_lt_mul_right (Nat.lt_of_add_lt_add_left h')

variable (hpre : Pre P L mem0) (hX : Consistent L kernel asms mem0 X)
include hpre hX

/-- **The field `ExitFacts.mma_full`.** -/
theorem ExitFacts_mma_full (ht : V5.Frame.Tracked (code L) X) {g a pc tx cnt u : Nat} {rel : Bool}
    {sc : MbarScope} {b : FBar} (_ : g < L.threads) (hw : warpOf L g = 12) (hev : ctaOf L g % 2 = 0)
    (he : X.get (g, a) =
      some ⟨pc, .arrive (FBar.loc L (pairCta (ctaOf L g)) .dealloc) tx cnt rel sc⟩) (hb : b.isFull)
    (hu : workOf L g (useItem P b u) < totOf L) :
    u < okPolls (b.loc L (ctaOf L g)) ((X.tr g).take a) := by
  obtain ⟨d, hJ, hs, -⟩ := mma_arrive hpre hX ht hw he
  have hlt := item_lt hu (hJ.done (by rw [hs]; rfl) (by simpa [Mma.rank, ctaOf] using hev))
  cases b with
  | qFull st =>
    have h := hJ.qFull st
    change u < okPolls (Mma.bar L g (.qFull st)) _
    rw [h]
    obtain ⟨site, i, tt, base⟩ := d
    simp only at hs hlt
    subst hs
    simpa [Mma.cnt, Mma.qA, Mma.Site.after, Mma.Site.ord, useItem] using hlt
  | kvFull s =>
    have h := hJ.kvFull s
    change u < okPolls (Mma.bar L g (.kvFull s)) _
    rw [h]
    obtain ⟨site, i, tt, base⟩ := d
    simp only at hs hlt
    subst hs
    simp only [useItem, ← trips_eq hpre] at hlt
    have hs6 := s.isLt
    have hm : 6 * u + s.val < 2 * Mma.trips L * i := by
      have := (Nat.div_lt_iff_lt_mul (by have := mma_trips_pos hpre; omega)).mp hlt
      rw [Nat.mul_comm i] at this
      exact this
    simp only [Mma.cnt, Mma.kvA, Mma.Site.after, Mma.Site.inTrip, Mma.Site.loop, Mma.Site.ord,
      Mma.slots]
    simp
    omega
  | _ => simp [FBar.isFull] at hb

/-! ### The cross-warp premises of the MMA role -/

/-- **`Cross.MmaExitBar2`**: a lane of warp 12 exits after its two `bar.sync 2`. -/
theorem Cross.MmaExitBar2_mma (ht : V5.Frame.Tracked (code L) X) :
    ∀ {g k pc : Nat}, g < L.threads → warpOf L g = 12 → X.get (g, k) = some ⟨pc, .exit⟩ →
      2 ≤ barOrd X g k 2 := by
  intro g k pc _ hw he
  obtain ⟨d, t, ins, o, -, hJ, -, -, -, -, hc, hf⟩ :=
    mma_state hpre hX ht he hw (by simp [Prologue.ProKind]) (fun f h => by cases h)
  have h := hJ.bar2
  rw [Mma.exit_site hc hf rfl] at h
  show 2 ≤ ((X.tr g).take k).countP (Execution.isBarId 2)
  rw [h]
  decide

/-- **`Cross.MmaBaseWrite`**: a write of warp 12 is lane 0's address store, the event after its
allocation, before barrier 2. -/
theorem Cross.MmaBaseWrite_mma (ht : V5.Frame.Tracked (code L) X) :
    ∀ {g k : Nat} {a : Acc} {bs : List Byte} {l : Loc}, warpOf L g = 12 →
      X.Writes (g, k) a bs → a.Covers l → L.sharedBase + 328 ≤ l.addr →
      l.addr < L.sharedBase + 332 →
        g % L.block = 384 ∧ a.loc = baseLoc L (ctaOf L g) ∧ a.size = 4 ∧ bs.length = 4 ∧
          barOrd X g k 2 = 0 ∧
          ∃ j pc grp dst n, k = j + 1 ∧
            X.get (g, j) = some ⟨pc, .tc (.resource grp dst (.alloc n))⟩ := by
  intro g k a bs l hw ⟨pc, he⟩ _ _ _
  obtain ⟨d, t, ins, u, -, hJ, -, -, hs, h, hc, hf⟩ :=
    mma_state_cont hpre hX ht he hw (by simp [Prologue.ProKind])
      (by rintro (⟨f, h⟩ | h) <;> cases h)
  have hd := Mma.write_site hpre h hc hf rfl
  obtain ⟨a', bs', hk, hloc, hsz, hlen⟩ :=
    Mma.allocWrite_site hpre hd h hc hf
  simp only [Kind.wr.injEq] at hk
  obtain ⟨rfl, rfl⟩ := hk
  obtain ⟨hl0, x, hlast, hkx⟩ := hJ.allocWrite hd
  have hb := hJ.bar2
  rw [hd] at hb
  have hlen' : k < (X.tr g).length := (List.getElem?_eq_some_iff.mp he).1
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := by
    cases k with
    | zero => simp at hlast
    | succ j => exact ⟨j, rfl⟩
  refine ⟨by simp only [warpOf, laneOf] at hw hl0; omega, hloc, hsz, hlen, hb, j, x.pc, .two,
    some (Mma.baseAt L g), 512, rfl, ?_⟩
  rw [List.getLast?_eq_getElem?, List.length_take, Nat.min_eq_left (by omega),
    Nat.add_sub_cancel, List.getElem?_take_of_lt (by omega)] at hlast
  show (X.tr g)[j]? = _
  rw [hlast, ← hkx]

/-- **`Cross.MmaBaseRead`**: a read of warp 12 follows its first `bar.sync 2`. -/
theorem Cross.MmaBaseRead_mma (ht : V5.Frame.Tracked (code L) X) :
    ∀ {g k : Nat} {a : Acc} {bs : List (Option Byte)} {l : Loc}, warpOf L g = 12 →
      X.Reads (g, k) a bs → a.Covers l → L.sharedBase + 328 ≤ l.addr →
      l.addr < L.sharedBase + 332 → ∃ b < k, Bar2Sync X g b 0 := by
  intro g k a bs l hw ⟨pc, he⟩ _ _ _
  obtain ⟨d, t, ins, u, -, hJ, -, -, hs, h, hc, hf⟩ :=
    mma_state_cont hpre hX ht he hw (by simp [Prologue.ProKind])
      (by rintro (⟨f, h⟩ | h) <;> cases h)
  refine bar2_nth hJ ?_
  have hb := (Mma.bar2_site hpre hc hf).1
  obtain ⟨site, i, tt, base⟩ := d
  cases site
  case setMaxReg =>
    code_at hc
    subst hc
    simp only [eventTmpl, SetMaxNReg.tmpl] at hf
    split_ifs at hf <;> simp [Fires] at hf
  case alloc =>
    have := Mma.alloc_site hpre rfl h hc hf
    cases this
  case allocWrite =>
    obtain ⟨_, _, hk, -⟩ := Mma.allocWrite_site hpre rfl h hc hf
    cases hk
  case bar0 => simp [Execution.isBarId, Mma.bar2Ev] at hb
  all_goals simp [Mma.bar2A]

/-- **`Cross.PeerBar2High`, for warp 12**: its commits and its arrivals on another CTA other
than the hand-off come before its second `bar.sync 2` (an arrival of warp 12 is the
hand-off). -/
theorem Cross.PeerBar2High_mma (ht : V5.Frame.Tracked (code L) X) :
    ∀ {g k : Nat} {ev : Event}, g < L.threads → warpOf L g = 12 → X.get (g, k) = some ev →
      PeerEvent L g ev → warpOf L g = 12 ∧ barOrd X g k 2 ≤ 1 := by
  intro g k ev _ hw he hp
  rcases hp with ⟨m, tx, cnt, rel, sc, hk, -, hne⟩ | ⟨sp, hk⟩
  · obtain ⟨d, -, -, hm, -⟩ := mma_arrive hpre hX ht hw (get_kind he hk)
    subst hm
    exact absurd rfl hne
  · obtain ⟨-, d, c, hJ, -, hs, -⟩ := commit_state hpre hX ht (get_kind he hk)
    have h := hJ.bar2
    rw [hs] at h
    refine ⟨hw, ?_⟩
    show ((X.tr g).take k).countP (Execution.isBarId 2) ≤ 1
    rw [h]
    simp [Mma.bar2A]

/-- **`Cross.SyncNamed`, for warp 12**: its arrival and polls name table barriers, not spare,
of its pair. -/
theorem Cross.SyncNamed_mma (ht : V5.Frame.Tracked (code L) X) :
    ∀ {g k pc : Nat} {m : Loc} {kd : Kind}, g < L.threads → warpOf L g = 12 →
      X.get (g, k) = some ⟨pc, kd⟩ →
      ((∃ tx c rel sc, kd = .arrive m tx c rel sc) ∨
        (∃ p ok acq sc, kd = .wait m p ok acq sc)) →
      ∃ (b : FBar) (c : Nat), m = b.loc L c ∧ c / 2 = ctaOf L g / 2 ∧
        ∀ i st, b ≠ .spare i st := by
  intro g k pc m kd _ hw he hk
  rcases hk with ⟨tx, c, rel, sc, rfl⟩ | ⟨p, ok, acq, sc, rfl⟩
  · obtain ⟨d, -, -, hm, -⟩ := mma_arrive hpre hX ht hw he
    refine ⟨.dealloc, _, hm, ?_, fun _ _ => nofun⟩
    rw [peer_eq hpre, pairCta]
    omega
  · obtain ⟨d, B, t, ins, -, -, hB, hm, -⟩ := mma_wait hpre hX ht hw he
    refine ⟨B, _, hm, rfl, fun i st h => ?_⟩
    subst h
    obtain ⟨site, i, tt, base⟩ := d
    cases site <;> simp [Mma.pollBar] at hB

omit hpre hX in
/-- Only the read-back is a load. -/
theorem Mma.read_ops :
    Mma.OpsOff (fun s => match s with | .ldBase => true | _ => false) readOp := by
  unfold Mma.OpsOff
  decide +kernel

/-- **A memory access of warp 12** is lane 0's address store or the read-back: of the four
bytes of the base word of its CTA. -/
theorem mma_access (ht : V5.Frame.Tracked (code L) X) {g k : Nat} {a : Acc} {w : Bool}
    (hw : warpOf L g = 12) (hA : X.Access (g, k) a w) : a.loc = Mma.baseAt L g ∧ a.size = 4 := by
  rcases Cross.access_rw hX hA with ⟨bs, ⟨pc, he⟩, -⟩ | ⟨bs, ⟨pc, he⟩, -⟩
  · obtain ⟨d, t, ins, u, -, -, -, -, hs, h, hc, hf⟩ :=
      mma_state_cont hpre hX ht he hw (by simp [Prologue.ProKind])
        (by rintro (⟨f, h⟩ | h) <;> cases h)
    have hop := fires_read_op hf rfl
    cases hd : (match d.site with | .ldBase => true | _ => false)
    · rw [Mma.read_ops.op hd hc] at hop
      cases hop
    · have hd' : d.site = .ldBase := by
        cases hds : d.site <;> simp [hds] at hd ⊢
      obtain ⟨a', bs', hk, hloc, hsz⟩ := Mma.ldBase_site hpre hd' h hc hf
      simp only [Kind.rd.injEq] at hk
      obtain ⟨rfl, rfl⟩ := hk
      exact ⟨hloc, hsz⟩
  · obtain ⟨d, t, ins, u, -, -, -, -, hs, h, hc, hf⟩ :=
      mma_state_cont hpre hX ht he hw (by simp [Prologue.ProKind])
        (by rintro (⟨f, h⟩ | h) <;> cases h)
    have hd := Mma.write_site hpre h hc hf rfl
    obtain ⟨a', bs', hk, hloc, hsz, -⟩ := Mma.allocWrite_site hpre hd h hc hf
    simp only [Kind.wr.injEq] at hk
    obtain ⟨rfl, rfl⟩ := hk
    exact ⟨hloc, hsz⟩

/-- **`Cross.LowAccessLow`, for warp 12**: its accesses are of the base word. -/
theorem Cross.LowAccessLow_mma (ht : V5.Frame.Tracked (code L) X) :
    ∀ {g k : Nat} {a : Acc} {w : Bool} {l : Loc}, warpOf L g = 12 → X.Access (g, k) a w →
      a.Covers l → l.addr < L.sharedBase + 68608 := by
  intro g k a w l hw hA hc
  obtain ⟨hloc, hsz⟩ := mma_access hpre hX ht hw hA
  obtain ⟨-, -, -, h⟩ := hc
  rw [hloc, hsz] at h
  simp only [Mma.baseAt] at h
  omega

end
end PTX.Kernels.FlashAttn4Fwd.Proof

-- ===== from FactsMmaPollColl =====
/-! # The MMA warp's collectives at its rendezvous polls

At each poll position of the MMA warp in `rdvSites` (EXT-DEPENDENCY-ORDER), the round of
a poll gives the item and the trip (`Counts.pollsAt`, `Mma.round_at`), and the lane's next
shuffle after the poll's success is the first broadcast after the poll site (`Mma.rdvShfl`), of
ordinal `4 + cnt shA (site, i, t)` (the prologue's four shuffles and the role's,
`TrackedCount.shflJ`). So the collective of a round is a function of the position and the round
(`Mma.collOf`):

* before a poll of a later round the lane has made that shuffle (`before`), its shuffles at the
  poll being more;
* when another lane of the warp polls the position in a later round, that lane made the shuffle,
  so this lane made it too (`ShflOk`), after its poll, since it has not yet made it there
  (`after`); the lane did not exit before it, as at its exit it has done every item of its
  cluster.

The MMA warp's other polls are the inner P-ready polls (`p2Wait`), followed by a plain `@p bra`
that is not a poll branch, and the hand-off wait (`waitDealloc`), made once per thread, so in
round 0 (`Cross.PollRest_mma`). -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof
open PTX PTX.Proof PTX.Flow PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section
set_option maxRecDepth 100000

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}

/-- The first broadcast after each rendezvous poll site of the MMA warp. -/
@[expose] def Mma.rdvShfl : Mma.Site → Option Mma.Site
  | .qWait 0 => some (.shfl 0)
  | .kvWait 0 => some (.shfl 0)
  | .qWait 1 => some (.shfl 2)
  | .kvWait 1 => some (.shfl 3)
  | .pWait 0 => some (.shfl 3)
  | .kvWait 2 => some (.shfl 6)
  | .pWait 1 => some (.shfl 7)
  | .kvWait 3 => some (.shfl 9)
  | .pWait 2 => some (.shfl 9)
  | .pWait 3 => some (.shfl 12)
  | _ => none

/-- The rendezvous poll sites. -/
@[expose] def Mma.rdvSites : List Mma.Site :=
  [.qWait 0, .kvWait 0, .qWait 1, .kvWait 1, .pWait 0, .kvWait 2, .pWait 1, .kvWait 3, .pWait 2,
    .pWait 3]

/-- The item and the trip of round `r` of a poll site. -/
@[expose] def Mma.roundIT (L : Launch) (s : Mma.Site) (r : Nat) : Nat × Nat :=
  if Mma.region s = 2 then (r / (Mma.trips L - 1), r % (Mma.trips L - 1))
  else (r, if Mma.region s = 1 then 0 else Mma.trips L - 1)

/-- The shuffle ordinal of round `r` at a rendezvous poll site. -/
@[expose] def Mma.collSite (L : Launch) (s : Mma.Site) (r : Nat) : Nat :=
  match Mma.rdvShfl s with
  | some s' => 4 + Mma.cnt L Mma.shA 6 2
      ⟨s', (Mma.roundIT L s r).1, (Mma.roundIT L s r).2, b32 0⟩
  | none => 0

/-- The collective of round `r` at position `pc` of the MMA warp. -/
@[expose] def Mma.collOf (L : Launch) (pc r : Nat) : Bool × Nat :=
  match Mma.rdvSites.find? (fun s => decide (s.pc = pc)) with
  | some s => (false, Mma.collSite L s r)
  | none => (false, 0)

private theorem Mma.rdv_isSome_check :
    Mma.allSites.all (fun s =>
      !(s.isPoll && rdvPos (s.pc + 1)) || (Mma.rdvShfl s).isSome) = true := by
  decide +kernel

private theorem Mma.mem_rdvSites_of_isSome {s : Mma.Site} (h : (Mma.rdvShfl s).isSome = true) :
    s ∈ Mma.rdvSites := by
  cases s with
  | qWait k => fin_cases k <;> simp [Mma.rdvSites]
  | kvWait k => fin_cases k <;> simp [Mma.rdvSites]
  | pWait k => fin_cases k <;> simp [Mma.rdvSites]
  | _ => simp [Mma.rdvShfl] at h

/-- The facts of one rendezvous poll site. -/
theorem Mma.rdv_site {s : Mma.Site} (hs : s ∈ Mma.rdvSites) :
    ∃ s', Mma.rdvShfl s = some s' ∧ Mma.shA s' = Mma.shA s ∧ s.loop = s'.loop ∧
      s.isPoll = true ∧ (Mma.region s = 2 ∨ Mma.shA s ≤ 7) ∧ Mma.shA s < 14 ∧
      Mma.rdvSites.find? (fun x => decide (x.pc = s.pc)) = some s := by
  simp only [Mma.rdvSites, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨_, rfl, rfl, rfl, rfl, by decide, by decide, rfl⟩

/-- The collective of a rendezvous poll site's round is the shuffle count at the site with the
round's item and trip. -/
theorem Mma.collOf_eq {s : Mma.Site} (hs : s ∈ Mma.rdvSites) (r : Nat) :
    Mma.collOf L s.pc r = (false, 4 + Mma.cnt L Mma.shA 6 2
      ⟨s, (Mma.roundIT L s r).1, (Mma.roundIT L s r).2, b32 0⟩) := by
  obtain ⟨s', h1, h2, h3, -, -, -, h7⟩ := Mma.rdv_site hs
  simp only [Mma.collOf, h7, Mma.collSite, h1, Mma.cnt, h2, h3]

/-- The round of a poll at a rendezvous site decodes to the state's item and trip. -/
theorem Mma.roundIT_at {g : Nat} {d : Mma.D} (hi : Mma.Inv L g d) (hs : d.site ∈ Mma.rdvSites) :
    Mma.roundIT L d.site (Mma.pollCnt L d.site d) = (d.i, d.t) := by
  obtain ⟨-, -, -, -, hp, -, -, -⟩ := Mma.rdv_site hs
  rcases Mma.round_at hi hp with ⟨hd, -⟩ | ⟨h2, hc, ht⟩ | ⟨h1, hc, ht⟩ | ⟨h3, hc, ht⟩
  · rw [hd] at hs
    simp [Mma.rdvSites] at hs
  · rw [hc]
    simp only [Mma.roundIT, h2, ite_true]
    have hpos : 0 < Mma.trips L - 1 := by omega
    rw [Nat.add_comm, Nat.add_mul_div_left _ _ hpos, Nat.div_eq_of_lt (by omega),
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
    simp
  · rw [hc, ht]
    simp [Mma.roundIT, h1]
  · rw [hc]
    simp only [Mma.roundIT, h3]
    simp
    omega

/-- The shuffle counts of a rendezvous site's rounds grow with the round. -/
theorem Mma.cnt_round_lt {g : Nat} {d : Mma.D} (hi : Mma.Inv L g d) (hs : d.site ∈ Mma.rdvSites)
    {r : Nat} (hr : r < Mma.pollCnt L d.site d) :
    Mma.cnt L Mma.shA 6 2
      ⟨d.site, (Mma.roundIT L d.site r).1, (Mma.roundIT L d.site r).2, b32 0⟩ <
      Mma.cnt L Mma.shA 6 2 d := by
  obtain ⟨-, -, -, -, hp, -, -, -⟩ := Mma.rdv_site hs
  have hIT := Mma.roundIT_at hi hs
  rcases Mma.round_at hi hp with ⟨hd, -⟩ | ⟨h2, hc, ht⟩ | ⟨h1, hc, ht⟩ | ⟨h3, hc, ht⟩
  · rw [hd] at hs
    simp [Mma.rdvSites] at hs
  · have hrt : r < (Mma.trips L - 1) * d.i + d.t := by rw [← hc]; exact hr
    simp only [Mma.roundIT, h2, ite_true, Mma.cnt]
    generalize hn1 : Mma.trips L - 1 = n1 at hrt ⊢
    have hn1p : 0 < n1 := by omega
    have hq := Nat.div_add_mod r n1
    have hρ := Nat.mod_lt r hn1p
    generalize r / n1 = q at hq ⊢
    generalize r % n1 = ρ at hq hρ ⊢
    have hlp : d.site.loop = 1 := by
      unfold Mma.Site.loop
      split_ifs with h
      · rfl
      · exfalso
        obtain ⟨site, _⟩ := d
        simp only at h2 h hs
        simp [Mma.rdvSites] at hs
        rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp_all [Mma.Site.ord, Mma.region, Mma.kvOrd, Mma.pOrd]
    rw [hlp, Nat.mul_one, Nat.mul_one]
    rcases Nat.lt_trichotomy q d.i with hlt | heq | hgt
    · have := Nat.mul_le_mul_left (6 * Mma.trips L + 2) (show q + 1 ≤ d.i by omega)
      rw [Nat.mul_add, Nat.mul_one] at this
      omega
    · subst heq
      omega
    · have := Nat.mul_le_mul_left n1 (show d.i + 1 ≤ q by omega)
      rw [Nat.mul_add, Nat.mul_one] at this
      omega
  · have hrt : r < d.i := by rw [← hc]; exact hr
    simp [Mma.roundIT, h1, Mma.cnt, ht]
    have := Nat.mul_lt_mul_of_pos_left hrt (show 0 < 6 * Mma.trips L + 2 by omega)
    omega
  · have hrt : r < d.i := by rw [← hc]; exact hr
    simp only [Mma.roundIT, h3, Mma.cnt]
    simp only [show (3 : Nat) ≠ 2 from by decide, show (3 : Nat) ≠ 1 from by decide, ite_false]
    have := Nat.mul_lt_mul_of_pos_left hrt (show 0 < 6 * Mma.trips L + 2 by omega)
    rw [show Mma.trips L - 1 = d.t by omega]
    omega


/-- The part of an item and the loop flag of a rendezvous poll site. -/
theorem Mma.rdv_loop : Mma.rdvSites.all (fun s => (decide (Mma.region s = 1) && s.loop == 0) ||
    (decide (Mma.region s = 2 ∨ Mma.region s = 3) && s.loop == 1)) = true := by
  decide +kernel

/-- **A poll of warp 12 at a rendezvous position**: a rendezvous poll site's, with the thread's
shuffles and its round at the position. -/
theorem rdv_poll (hpre : Pre P L mem0) (hX : Consistent L kernel asms mem0 X)
    (ht : V5.Frame.Tracked (code L) X) {g k pc p : Nat} {m : Loc} {ok acq : Bool} {sc : MbarScope}
    (hw : warpOf L g = 12) (he : X.get (g, k) = some ⟨pc, .wait m p ok acq sc⟩)
    (hu : rdvPos (pc + 1) = true) :
    ∃ d : Mma.D, V5.Frame.stateAt (code L) X g k = some (some (.inr (.mma d))) ∧
      Mma.Counts L g d ((X.tr g).take k) ∧ Mma.Inv L g d ∧ d.site ∈ Mma.rdvSites ∧
      pc = d.site.pc ∧
      ((X.tr g).take k).countP Execution.isShfl = 4 + Mma.cnt L Mma.shA 6 2 d ∧
      pollRound pc ((X.tr g).take k) = Mma.pollCnt L d.site d := by
  have hg := V5.Frame.lt_of_get hX he
  obtain ⟨d, t, ins, u, hσ, hJ, hi, -, hbM, h, hc, hf⟩ :=
    mma_state_cont hpre hX ht he hw (by simp [Prologue.ProKind])
      (by rintro (⟨f, h⟩ | h) <;> cases h)
  have hpc : pc = d.site.pc := fires_pc hf
  obtain ⟨B, hB, -, -⟩ := wait_ev (Mma.site_event hpre hg h ⟨hi, hbM⟩ hc hf) rfl
  have hpoll : d.site.isPoll = true := by
    obtain ⟨site, _⟩ := d
    cases site <;> simp_all [Mma.pollBar, Mma.Site.isPoll]
  have hrdv : d.site ∈ Mma.rdvSites := by
    have := List.all_eq_true.mp Mma.rdv_isSome_check d.site (Mma.mem_allSites _)
    rw [← hpc] at this
    exact Mma.mem_rdvSites_of_isSome (by simpa [hpoll, hu] using this)
  have hk : k < (X.tr g).length := (List.getElem?_eq_some_iff.mp he).1
  have hS := (RunInv.holds hpre hX hg (shflJ_run hpre hg) hk hσ).2.1
  refine ⟨d, hσ, hJ, hi, hrdv, hpc, hS, ?_⟩
  unfold pollRound
  rw [hpc]
  exact hJ.pollsAt d.site hpoll

/-- A shuffle event of a thread with `n` earlier shuffles. -/
theorem shflK_of {g j : Nat} {e : Event} (he : X.get (g, j) = some e)
    (hp : Execution.isShfl e = true) (hc : ((X.tr g).take j).countP Execution.isShfl = n) :
    X.ShflK (g, j) n := by
  obtain ⟨pc, k⟩ := e
  cases k <;> simp [Execution.isShfl] at hp
  exact ⟨⟨_, _, _, _, _, _, _, he⟩, hc⟩

/-- **The `before` clause of `Cross.PollColl`, for warp 12.** -/
theorem Cross.PollColl_mma_before (hpre : Pre P L mem0) (hX : Consistent L kernel asms mem0 X)
    (ht : V5.Frame.Tracked (code L) X) :
    ∀ {g k pc m p ok acq sc r}, g < L.threads → warpOf L g = 12 →
      X.get (g, k) = some ⟨pc, .wait m p ok acq sc⟩ →
      rdvPos (pc + 1) = true →
      r < pollRound pc ((X.tr g).take k) → ∃ b, b < k ∧ CollAt X g b (Mma.collOf L pc r) := by
  intro g k pc m p ok acq sc r _ hw he hu hr
  obtain ⟨d, -, hJ, hi, hrdv, hpc, hS, hR⟩ := rdv_poll hpre hX ht hw he hu
  rw [hR] at hr
  have hlt := Mma.cnt_round_lt hi hrdv hr
  rw [hpc, Mma.collOf_eq hrdv r]
  obtain ⟨j, e, hj, hej, hp, hcnt⟩ := exists_nthEv (X := X) (p := Execution.isShfl) (g := g)
    (k := k) (n := 4 + Mma.cnt L Mma.shA 6 2
      ⟨d.site, (Mma.roundIT L d.site r).1, (Mma.roundIT L d.site r).2, b32 0⟩)
    (by omega)
  exact ⟨j, hj, shflK_of hej hp hcnt⟩

/-- **The `after` clause of `Cross.PollColl`, for warp 12.** -/
theorem Cross.PollColl_mma_after (hpre : Pre P L mem0) (hX : Consistent L kernel asms mem0 X)
    (ht : V5.Frame.Tracked (code L) X) :
    ∀ {g h k k' pc m m' p p' ok ok' acq acq' sc sc'}, g < L.threads → h < L.threads →
      g ≠ h → SameWarp L g h → warpOf L g = 12 →
      X.get (g, k) = some ⟨pc, .wait m p ok acq sc⟩ →
      X.get (h, k') = some ⟨pc, .wait m' p' ok' acq' sc'⟩ →
      rdvPos (pc + 1) = true →
      pollRound pc ((X.tr g).take k) < pollRound pc ((X.tr h).take k') →
      ∃ a, k < a ∧ CollAt X g a (Mma.collOf L pc (pollRound pc ((X.tr g).take k))) := by
  intro g h k k' pc m m' p p' ok ok' acq acq' sc sc' hg hh _ hs hw he he' hu hlt
  have hw' : warpOf L h = 12 := by rw [← hw]; exact hs.2.symm
  obtain ⟨d, -, hJ, hi, hrdv, hpc, hS, hR⟩ := rdv_poll hpre hX ht hw he hu
  obtain ⟨b, -, hK⟩ := Cross.PollColl_mma_before hpre hX ht hh hw' he' hu hlt
  rw [hR, hpc, Mma.collOf_eq hrdv, Mma.roundIT_at hi hrdv] at hK ⊢
  have hn : Mma.cnt L Mma.shA 6 2 ⟨d.site, d.i, d.t, b32 0⟩ =
      Mma.cnt L Mma.shA 6 2 d := rfl
  rw [hn] at hK ⊢
  obtain ⟨⟨pcb, mb, ab, bb, cb, rb, ob, hgb⟩, hcb⟩ := hK
  rcases Step.shfl_lane_of_ready hX hgb ⟨⟨_, _, _, _, _, _, _, hgb⟩, hcb⟩
      (sameWarp_symm hs) with
      ⟨j, hKj⟩ | ⟨x, pcx, hex, hcx⟩
  · obtain ⟨⟨pcj, mj, aj, bj, cj, rj, oj, hgj⟩, -⟩ := id hKj
    refine ⟨j, ?_, hKj⟩
    by_contra hjk
    have hjk' : j < k := by
      rcases Nat.lt_or_eq_of_le (Nat.le_of_not_lt hjk) with h1 | h1
      · exact h1
      · subst h1
        rw [he] at hgj
        cases hgj
    have h1 := PTX.V5.Core.countP_take_succ (p := Execution.isShfl) hgj rfl
    have h2 := PTX.V5.Core.countP_take_mono Execution.isShfl (X.tr g) (show j + 1 ≤ k by omega)
    have h3 := hKj.2
    simp only at h3
    omega
  · exfalso
    obtain ⟨dx, t, ins, o, hσx, hJx, -, -, -, -, hcx', hfx⟩ :=
      mma_state hpre hX ht hex hw (by simp [Prologue.ProKind]) (fun f h => by cases h)
    have hsx := Mma.exit_site hcx' hfx rfl
    have hkx : x < (X.tr g).length := (List.getElem?_eq_some_iff.mp hex).1
    have hSx := (RunInv.holds hpre hX hg (shflJ_run hpre hg) hkx hσx).2.1
    have hitem := hi.i (by
      obtain ⟨site, _⟩ := d
      simp [Mma.rdvSites] at hrdv
      rcases hrdv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> trivial)
    have hdone := hJx.done (by rw [hsx]; rfl) hitem.2
    have hii := item_lt hitem.1 hdone
    obtain ⟨-, -, -, -, -, hreg, h14, -⟩ := Mma.rdv_site hrdv
    have hl := List.all_eq_true.mp Mma.rdv_loop d.site hrdv
    have htr := hi.trip
    unfold Mma.TripOk at htr
    have hpos := Nat.mul_le_mul_left (6 * Mma.trips L + 2) (show d.i + 1 ≤ dx.i by omega)
    rw [Nat.mul_add, Nat.mul_one] at hpos
    have hn1 := mma_trips_pos hpre
    simp only [shflCnt, Mma.shfls, Mma.cnt] at hSx
    simp only [Mma.cnt] at hcx
    rw [hsx] at hSx
    simp only [Mma.shA, Mma.Site.phase, Mma.Site.after, Mma.Site.inTrip, Mma.Site.loop,
      Mma.Site.ord] at hSx
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hl
    rcases hl with ⟨h1, hl⟩ | ⟨h23, hl⟩
    · rw [h1] at htr hreg
      simp only at htr
      rw [hl, htr] at hcx
      simp at hcx hreg
      omega
    · rw [hl] at hcx
      rcases h23 with h2 | h3
      · rw [h2] at htr
        simp only at htr
        have : d.t * 1 * 6 ≤ 6 * Mma.trips L := by omega
        omega
      · rw [h3] at htr hreg
        simp at htr hreg
        omega

/-! ### The other polls -/

/-- Among the MMA poll sites, those after which the branch is a poll branch (a guarded `bra.uni`
on the poll's predicate) outside `rdvSites` are the hand-off wait's: the inner
P-ready polls (`p2Wait`) are followed by a plain `@p bra`. -/
theorem Mma.rest_facts : Mma.allSites.all (fun s => !(s.isPoll &&
    !rdvPos (s.pc + 1) && V5.pollBranch kernel (s.pc + 1)) ||
    (match s with | .waitDealloc => true | _ => false)) = true := by
  decide +kernel

/-- **`Cross.PollRest`, MMA part**: a lane of the MMA warp polling at a position followed by a
poll branch that is not a rendezvous position polls at the hand-off wait, once per thread, so it
is in round 0 and the premise that asks for an order fails. -/
theorem Cross.PollRest_mma (hpre : Pre P L mem0) (hX : Consistent L kernel asms mem0 X)
    (ht : V5.Frame.Tracked (code L) X) {g h k k' pc p' : Nat} {m' : Loc} {ok' acq' : Bool}
    {sc' : MbarScope} (hw : warpOf L g = 12) (hs : SameWarp L g h)
    (he' : X.get (h, k') = some ⟨pc, .wait m' p' ok' acq' sc'⟩)
    (hb : V5.pollBranch kernel (pc + 1) = true)
    (hu : rdvPos (pc + 1) = false) :
    ¬ pollRound pc ((X.tr g).take k) < pollRound pc ((X.tr h).take k') := by
  have hw' : warpOf L h = 12 := by rw [← hw]; exact hs.2.symm
  obtain ⟨d, hJ, -, hpc, hpoll, -⟩ := mma_poll hpre hX ht hw' he'
  have hd : d.site = .waitDealloc := by
    have := List.all_eq_true.mp Mma.rest_facts d.site (Mma.mem_allSites _)
    rw [← hpc] at this
    have hwd : (match d.site with | .waitDealloc => true | _ => false) = true := by
      simp only [hpoll, hu, hb, Bool.not_false, Bool.and_true, Bool.not_true,
        Bool.false_or] at this
      exact this
    cases hds : d.site <;> simp [hds] at hwd ⊢
  have h0 : pollRound pc ((X.tr h).take k') = 0 := by
    unfold pollRound
    rw [hpc, hJ.pollsAt d.site hpoll]
    simp [Mma.pollCnt, Mma.deallocA, hd]
  omega

end
end PTX.Kernels.FlashAttn4Fwd.Proof

-- ===== from FactsLoaderPollColl =====
/-! # The loader's collectives at its rendezvous polls

The rendezvous positions of the loader warp are its six item polls (`Loader.rdv_wait`). The round
of a poll of use `u` gives the item and the trip (`Counts.rounds`, `roundOf_wait`), and the
lane's next collective after the poll's success is the election of the use (`elA` on the leader
CTA, `elC` otherwise), with as many elections before it as at the poll: `i E + preElects u t`
(`Counts.elects`), a function of the CTA, the position and the round (`Loader.collAt`).

* Before a poll of a later round the lane has made that election (`before`), its elections at the
  poll being more.
* When another lane of the warp polls the position in a later round, that lane made the election,
  so this lane took part in its instance (`ElectOk`), with the same ordinal (`ElectOrdinal`),
  after its poll, since it had not yet made it there (`after`).

Only the MMA warp and the loader poll at the rendezvous positions (`rdv_warp`), so their
collective functions together give `Cross.PollColl`. -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof
open PTX PTX.Proof PTX.Flow PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section
set_option maxRecDepth 100000

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}

namespace Loader
open Work

/-- One on the leader CTA `c` of a pair. -/
@[expose] def r0c (c : Nat) : Nat := if c % 2 = 0 then 1 else 0

/-- The elections of round `r` of use `u`'s poll in CTA `c`: the item's and trip's of the round. -/
@[expose] def roundElects (L : Launch) (c : Nat) (u : UseK) (r : Nat) : Nat :=
  let E := 4 * r0c c + 7 + (n L - 1) * (2 * r0c c + 3)
  if u.trip then
    r / (n L - 1) * E + preElectsC c u (r % (n L - 1))
  else r * E + preElectsC c u 0
where
  preElectsC (c : Nat) (u : UseK) (t : Nat) : Nat :=
    match u with
    | .k0 => 0
    | .q0 => r0c c + 2
    | .q1 => 2 * r0c c + 4
    | .v0 => 3 * r0c c + 6
    | .k => 4 * r0c c + 7 + t * (2 * r0c c + 3)
    | .v => 4 * r0c c + 7 + t * (2 * r0c c + 3) + (r0c c + 2)

/-- The loader's item poll sites. -/
@[expose] def waitSites : List UseK := [.k0, .q0, .q1, .v0, .k, .v]

/-- The collective of round `r` at position `pc` of the loader in CTA `c`. -/
@[expose] def collAt (L : Launch) (c pc r : Nat) : Bool × Nat :=
  match waitSites.find? (fun u => decide ((Site.wait u).pc = pc)) with
  | some u => (true, roundElects L c u r)
  | none => (true, 0)

/-- The rendezvous positions are the item polls'; each names its use. -/
theorem rdv_facts :
    waitSites.all (fun u => waitSites.find? (fun u' => decide ((Site.wait u').pc =
      (Site.wait u).pc)) = some u) = true ∧
    (List.finRange 6).all (fun k =>
      !rdvPos ((Site.drain k).pc + 1)) = true ∧
    !rdvPos (Site.drainQ.pc + 1) = true := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel

theorem mem_waitSites (u : UseK) : u ∈ waitSites := by cases u <;> simp [waitSites]

/-- The elections of a poll's own round are the elections at its state. -/
theorem roundElects_at {g : Nat} {d : D} {u : UseK} (hi : Inv L g d) (hs : d.site = .wait u) :
    roundElects L (ctaOf L g) u (roundOf L g d u) = electOf L g d := by
  rw [roundOf_wait hs]
  have hr : r0c (ctaOf L g) = r0 L g := rfl
  cases htr : u.trip
  · simp only [roundElects, htr, Bool.false_eq_true, ↓reduceIte, electOf, hs, hr, itemElects]
    cases u <;> simp_all [UseK.trip, roundElects.preElectsC, preElects]
  · have ht := hi.trip (by rw [hs]; cases u <;> simp_all [UseK.trip, Site.inTrip])
    simp only [roundElects, htr, ↓reduceIte, electOf, hs, hr, itemElects]
    have hpos : 0 < n L - 1 := by omega
    rw [Nat.mul_comm d.i, Nat.mul_add_div hpos, Nat.div_eq_of_lt (by omega), Nat.add_zero,
      Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt (by omega), Nat.mul_comm (n L - 1)]
    cases u <;> simp_all [UseK.trip, roundElects.preElectsC, preElects]

/-- The elections of an earlier round are fewer than at the poll. -/
theorem roundElects_lt {g : Nat} {d : D} {u : UseK} (hi : Inv L g d) (hs : d.site = .wait u)
    {r : Nat} (hr : r < roundOf L g d u) :
    roundElects L (ctaOf L g) u r < electOf L g d := by
  rw [roundOf_wait hs] at hr
  have hr0 : r0c (ctaOf L g) = r0 L g := rfl
  have hr01 : r0 L g ≤ 1 := by unfold r0; split_ifs <;> omega
  cases htr : u.trip
  · simp only [htr, Bool.false_eq_true, ↓reduceIte] at hr
    simp only [roundElects, htr, Bool.false_eq_true, ↓reduceIte, electOf, hs, hr0, itemElects]
    have hle := Nat.mul_le_mul_right (4 * r0 L g + 7 + (n L - 1) * (2 * r0 L g + 3))
      (show r + 1 ≤ d.i by omega)
    rw [Nat.add_mul, Nat.one_mul] at hle
    cases u <;> simp_all [UseK.trip, roundElects.preElectsC, preElects]
  · simp only [htr, ↓reduceIte] at hr
    have ht := hi.trip (by rw [hs]; cases u <;> simp_all [UseK.trip, Site.inTrip])
    simp only [roundElects, htr, ↓reduceIte, electOf, hs, hr0, itemElects]
    have hpos : 0 < n L - 1 := by omega
    have hq := Nat.div_add_mod r (n L - 1)
    have hρ := Nat.mod_lt r hpos
    generalize r / (n L - 1) = q at hq ⊢
    generalize r % (n L - 1) = ρ at hq hρ ⊢
    generalize hE : 4 * r0 L g + 7 + (n L - 1) * (2 * r0 L g + 3) = E
    rcases Nat.lt_trichotomy q d.i with hlt | heq | hgt
    · have hle := Nat.mul_le_mul_right E (show q + 1 ≤ d.i by omega)
      rw [Nat.add_mul, Nat.one_mul] at hle
      have hm := Nat.mul_le_mul_right (2 * r0 L g + 3) (show ρ + 1 ≤ n L - 1 by omega)
      rw [Nat.add_mul, Nat.one_mul] at hm
      cases u <;> simp_all [UseK.trip, roundElects.preElectsC, preElects] <;> omega
    · subst heq
      have hlt : ρ < d.t := by
        have := Nat.mul_comm d.i (n L - 1)
        omega
      have hm := Nat.mul_le_mul_right (2 * r0 L g + 3) (show ρ + 1 ≤ d.t by omega)
      rw [Nat.add_mul, Nat.one_mul] at hm
      cases u <;> simp_all [UseK.trip, roundElects.preElectsC, preElects]
    · exfalso
      have := Nat.mul_le_mul_right (n L - 1) (show d.i + 1 ≤ q by omega)
      rw [Nat.add_mul, Nat.one_mul] at this
      have := Nat.mul_comm (n L - 1) q
      omega

end Loader

theorem isElectE_eq_ev (x : Event) : Loader.isElectE x = isElectEv x := by
  obtain ⟨_, k⟩ := x
  cases k <;> rfl

/-- **A poll of the loader at a rendezvous position** is an item poll's, with the thread's
elections and its round at the position. -/
theorem loader_rdv_poll (hpre : Pre P L mem0) (hX : Consistent L kernel asms mem0 X)
    (ht : V5.Frame.Tracked (code L) X) {g k pc p : Nat} {m : Loc} {ok acq : Bool} {sc : MbarScope}
    (hw : warpOf L g = 14) (he : X.get (g, k) = some ⟨pc, .wait m p ok acq sc⟩)
    (hu : rdvPos (pc + 1) = true) :
    ∃ (d : Loader.D) (u : Loader.UseK), Loader.Inv L g d ∧ d.site = .wait u ∧
      pc = (Loader.Site.wait u).pc ∧
      elections X g k = Loader.electOf L g d ∧
      pollRound pc ((X.tr g).take k) = Loader.roundOf L g d u := by
  obtain ⟨d, t, ins, o, -, hJ, -, hi, hc, hf⟩ :=
    Loader.origin hpre hX ht he nofun (by simp [Prologue.ProKind]) hw
  have hpc : pc = d.site.pc := Loader.fires_pc hf
  have hwp := OpPcsFast.mem Loader.kernel_wait_pcs hc (Loader.waitOp_of hf rfl)
  rcases Loader.site_wait d.site hwp with ⟨u, hs⟩ | ⟨kk, hs⟩ | hs
  · refine ⟨d, u, hi, hs, hs ▸ hpc, ?_, ?_⟩
    · unfold elections
      rw [← hJ.elects]
      exact (List.countP_congr fun x _ => by rw [isElectE_eq_ev]).symm
    · rw [hpc, hs]
      exact hJ.rounds u
  · exfalso
    have := List.all_eq_true.mp Loader.rdv_facts.2.1 kk (List.mem_finRange kk)
    rw [hpc, hs] at hu
    simp [hu] at this
  · exfalso
    have := Loader.rdv_facts.2.2
    rw [hpc, hs] at hu
    simp [hu] at this

/-- The collective of a loader poll's round, at its position. -/
theorem Loader.collAt_wait (u : Loader.UseK) (c r : Nat) :
    Loader.collAt L c (Loader.Site.wait u).pc r = (true, Loader.roundElects L c u r) := by
  have h := List.all_eq_true.mp Loader.rdv_facts.1 u (Loader.mem_waitSites u)
  simp only [decide_eq_true_eq] at h
  simp only [Loader.collAt, h]

/-- **The `before` clause of `Cross.PollColl`, for warp 14.** -/
theorem Cross.PollColl_loader_before (hpre : Pre P L mem0) (hX : Consistent L kernel asms mem0 X)
    (ht : V5.Frame.Tracked (code L) X) :
    ∀ {g k pc m p ok acq sc r}, g < L.threads → warpOf L g = 14 →
      X.get (g, k) = some ⟨pc, .wait m p ok acq sc⟩ →
      rdvPos (pc + 1) = true →
      r < pollRound pc ((X.tr g).take k) →
      ∃ b, b < k ∧ CollAt X g b (Loader.collAt L (ctaOf L g) pc r) := by
  intro g k pc m p ok acq sc r _ hw he hu hr
  obtain ⟨d, u, hi, hs, hpc, hE, hR⟩ := loader_rdv_poll hpre hX ht hw he hu
  rw [hR] at hr
  have hlt := Loader.roundElects_lt hi hs hr
  rw [hpc, Loader.collAt_wait]
  obtain ⟨j, e, hj, hej, hp, hcnt⟩ := exists_nthEv (X := X) (p := isElectEv) (g := g)
    (k := k) (n := Loader.roundElects L (ctaOf L g) u r)
    (by unfold elections at hE; omega)
  obtain ⟨epc, ek⟩ := e
  cases ek <;> simp [isElectEv] at hp
  rename_i mask inst l
  obtain rfl := elect_full hX (e := (g, j)) hej
  exact ⟨j, hj, ⟨epc, inst, l, hej⟩, hcnt⟩

/-- **The `after` clause of `Cross.PollColl`, for warp 14.** -/
theorem Cross.PollColl_loader_after (hpre : Pre P L mem0) (hX : Consistent L kernel asms mem0 X)
    (ht : V5.Frame.Tracked (code L) X) :
    ∀ {g h k k' pc m m' p p' ok ok' acq acq' sc sc'}, g < L.threads → h < L.threads →
      g ≠ h → SameWarp L g h → warpOf L g = 14 →
      X.get (g, k) = some ⟨pc, .wait m p ok acq sc⟩ →
      X.get (h, k') = some ⟨pc, .wait m' p' ok' acq' sc'⟩ →
      rdvPos (pc + 1) = true →
      pollRound pc ((X.tr g).take k) < pollRound pc ((X.tr h).take k') →
      ∃ a, k < a ∧ CollAt X g a
        (Loader.collAt L (ctaOf L g) pc (pollRound pc ((X.tr g).take k))) := by
  intro g h k k' pc m m' p p' ok ok' acq acq' sc sc' hg hh _ hs hw he he' hu hlt
  have hw' : warpOf L h = 14 := by rw [← hw]; exact hs.2.symm
  have hcta : ctaOf L h = ctaOf L g := hs.1.2.2.symm
  obtain ⟨d, u, hi, hsd, hpc, hE, hR⟩ := loader_rdv_poll hpre hX ht hw he hu
  obtain ⟨b, -, hK⟩ := Cross.PollColl_loader_before hpre hX ht hh hw' he' hu hlt
  rw [hcta, hR, hpc, Loader.collAt_wait, Loader.roundElects_at hi hsd] at hK
  obtain ⟨⟨pcb, inst, l, hb⟩, hbn⟩ := hK
  rw [hR, hpc, Loader.collAt_wait, Loader.roundElects_at hi hsd]
  obtain ⟨j, hj⟩ := elect_participant hX (sameWarp_symm hs) hb (electMember_lane (L := L) g)
  have ho := electOrdinal hX (ElectMutual.of_full fun he => elect_full hX he)
    (sameWarp_symm hs) hb hj
  simp only at ho hbn
  unfold elections at hbn hE
  refine ⟨j, ?_, ⟨pcb, inst, l, hj⟩, by unfold elections; omega⟩
  by_contra hjk
  have hjk' : j < k := by
    rcases Nat.lt_or_eq_of_le (Nat.le_of_not_lt hjk) with h1 | h1
    · exact h1
    · subst h1
      have h1 : X.get (g, j) = some ⟨pcb, .elect 4294967295 inst l⟩ := hj
      rw [he] at h1
      cases h1
  have h1 := PTX.V5.Core.countP_take_succ (p := isElectEv) (X := X) hj rfl
  have h2 := PTX.V5.Core.countP_take_mono isElectEv (X.tr g) (show j + 1 ≤ k by omega)
  omega

theorem Idle.site_not_rdv (s : Idle.Site) :
    rdvPos (s.pc + 1) = false := by
  cases s <;> site_decide

theorem Store.site_not_rdv (s : Store.Site) :
    rdvPos (s.pc + 1) = false := by
  cases s <;> site_decide

theorem Softmax.site_not_rdv (s : Softmax.Site) :
    rdvPos (s.pc + 1) = false := by
  cases s <;> site_decide

theorem Correction.site_not_rdv (s : Correction.Site) :
    rdvPos (s.pc + 1) = false := by
  cases s <;> site_decide

/-- **Only the MMA warp and the loader poll at the rendezvous positions.** -/
theorem rdv_warp (hpre : Pre P L mem0) (hX : Consistent L kernel asms mem0 X)
    (ht : V5.Frame.Tracked (code L) X) {g k pc p : Nat} {m : Loc} {ok acq : Bool} {sc : MbarScope}
    (he : X.get (g, k) = some ⟨pc, .wait m p ok acq sc⟩)
    (hu : rdvPos (pc + 1) = true) :
    warpOf L g = 12 ∨ warpOf L g = 14 := by
  have hg := V5.Frame.lt_of_get hX he
  obtain ⟨d, t, ins, o, hσ, -, -, -, -, hf⟩ :=
    event_origin hpre hX ht (fun g hg => roleJ_run hpre hg) he nofun
  have hpc := fires_pc hf
  simp only at hpc
  rcases d with q | r
  · exact absurd (pro_event hpre hX he hσ (fun f h => by cases h)).proKind
      (by simp [Prologue.ProKind])
  have hw := role_warp_run hpre hg (V5.Frame.trace (C := code L) (fun _ hg => sound hpre hg) hX hg)
    k r hσ
  cases r with
  | mma _ => exact .inl hw
  | loader _ => exact .inr hw
  | idle s' => rw [hpc] at hu; simp only [pcOf] at hu; rw [Idle.site_not_rdv] at hu; cases hu
  | store s' => rw [hpc] at hu; simp only [pcOf] at hu; rw [Store.site_not_rdv] at hu; cases hu
  | softmax s' => rw [hpc] at hu; simp only [pcOf] at hu; rw [Softmax.site_not_rdv] at hu; cases hu
  | corr s' => rw [hpc] at hu; simp only [pcOf] at hu; rw [Correction.site_not_rdv] at hu; cases hu

/-- The collective function of the MMA warp and the loader. -/
@[expose] def rdvColl (L : Launch) (key : Nat × Nat) (pc r : Nat) : Bool × Nat :=
  if key.2 = 12 then Mma.collOf L pc r else Loader.collAt L key.1 pc r

/-- **`Cross.PollColl`** (the restated premise of `Thread/FactsWarp.lean`). -/
theorem Cross.pollColl (hpre : Pre P L mem0) (hX : Consistent L kernel asms mem0 X)
    (ht : V5.Frame.Tracked (code L) X) : Cross.PollColl L X := by
  refine ⟨rdvColl L, fun {g h k k' pc m m' p p' ok ok' acq acq' sc sc'} hg hh hgh hs he he'
    hu hlt => ?_, fun {g k pc m p ok acq sc r} hg he hu hr => ?_⟩
  · rcases rdv_warp hpre hX ht he hu with hw | hw
    · simp only [rdvColl, warpKey, hw, ↓reduceIte]
      exact Cross.PollColl_mma_after hpre hX ht hg hh hgh hs hw he he' hu hlt
    · simp only [rdvColl, warpKey, hw, show (14 : Nat) ≠ 12 from by decide, ↓reduceIte]
      exact Cross.PollColl_loader_after hpre hX ht hg hh hgh hs hw he he' hu hlt
  · rcases rdv_warp hpre hX ht he hu with hw | hw
    · simp only [rdvColl, warpKey, hw, ↓reduceIte]
      exact Cross.PollColl_mma_before hpre hX ht hg hw he hu hr
    · simp only [rdvColl, warpKey, hw, show (14 : Nat) ≠ 12 from by decide, ↓reduceIte]
      exact Cross.PollColl_loader_before hpre hX ht hg hw he hu hr

end
end PTX.Kernels.FlashAttn4Fwd.Proof

-- ===== from FactsStoreCoords =====
/-! # The store warp's coordinates

The output row register of item `i` (`Store.orowW`: the query block shifted by 9, `or` the CTA's
128-row half) holds `512 m + 128 r` for the item's query block `m` and the CTA's rank `r`, and its
second stage's (`or 256`) `256` more (`Store.orow_val`, `Store.orow256_val`): the bits are
disjoint. -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof
open PTX PTX.Proof PTX.Flow PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section
set_option maxRecDepth 100000

variable {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat}

/-! The normal form of 64-bit literals (private copies of `LoaderMmaTrace`'s). -/

private theorem nf_toNat (w a : Nat) : (BitVec.ofNat w a).toNat = a % 2 ^ w := by
  rw [BitVec.toNat_ofNat]
private theorem nf_ofInt (i : Int) :
    BitVec.ofInt 64 i = BitVec.ofNat 64 (i % 18446744073709551616).toNat := by
  apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_ofInt, BitVec.toNat_ofNat]; omega
private theorem nf_trunc (w a : Nat) :
    truncBits w (BitVec.ofNat 64 a) = BitVec.ofNat 64 (a % 18446744073709551616 % 2 ^ w) := by
  rw [truncBits, BitVec.toNat_ofNat]
private theorem nf_shl (a s : Nat) : BitVec.ofNat 64 a <<< s = BitVec.ofNat 64 (a * 2 ^ s) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftLeft_eq,
    Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
private theorem nf_or (a b : Nat) : BitVec.ofNat 64 a ||| BitVec.ofNat 64 b =
    BitVec.ofNat 64 (a % 18446744073709551616 ||| b % 18446744073709551616) := by
  apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_or, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    BitVec.toNat_ofNat]
  exact (Nat.mod_eq_of_lt (Nat.or_lt_two_pow (Nat.mod_lt _ (Nat.two_pow_pos 64))
    (Nat.mod_lt _ (Nat.two_pow_pos 64)))).symm
private theorem nf_mod64_32 (a : Nat) : a % 18446744073709551616 % 4294967296 = a % 4294967296 :=
  Nat.mod_mod_of_dvd a (by decide)
private theorem nf_eq (a b : Nat) : BitVec.ofNat 64 a = BitVec.ofNat 64 b ↔
    a % 18446744073709551616 = b % 18446744073709551616 := by
  constructor
  · intro h; have := congrArg BitVec.toNat h; rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat] at this
  · intro h; apply BitVec.eq_of_toNat_eq; rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat]

/-- `or` with a multiple of `512` and a value below `512` is a sum. -/
theorem lor_512 (m y : Nat) (hy : y < 512) : 512 * m ||| y = 512 * m + y := by
  have := Nat.two_pow_add_eq_or_of_lt (i := 9) (b := y) (by norm_num; omega) m
  norm_num at this
  omega

theorem Store.orow_val (hpre : Pre P L mem0) {i : Nat} (hw : workOf L g i < 2 ^ 32)
    (hm : 512 * (coordsOf L (workOf L g i)).2.2 + 512 < 2 ^ 31) :
    Store.orowW L g i =
      BitVec.ofNat 64 (512 * (coordsOf L (workOf L g i)).2.2 + 128 * Work.rank L g) := by
  have hr : Work.rank L g < 2 := Nat.mod_lt _ (by decide)
  rw [Store.orowW, Work.Dm.mblkW_eq hpre hw]
  generalize (coordsOf L (workOf L g i)).2.2 = m at hm ⊢
  generalize Work.rank L g = r at hr ⊢
  simp only [Work.orW, Work.shlW, Work.rd, nf_trunc, nf_shl, nf_or, nf_toNat, nf_ofInt,
    nf_mod64_32, Nat.reducePow, Nat.reduceMod, Int.reduceMod, Int.reduceToNat, ge_iff_le,
    Nat.reduceLeDiff, ↓reduceIte]
  rw [nf_eq]
  have e1 : m % 4294967296 * 512 % 4294967296 % 4294967296 % 18446744073709551616 = 512 * m := by
    omega
  have e2 : r % 4294967296 * 128 % 4294967296 % 4294967296 % 18446744073709551616 = 128 * r := by
    omega
  rw [e1, e2, lor_512 m (128 * r) (by omega)]

theorem Store.orow256_val (hpre : Pre P L mem0) {i : Nat} (hw : workOf L g i < 2 ^ 32)
    (hm : 512 * (coordsOf L (workOf L g i)).2.2 + 512 < 2 ^ 31) :
    Work.orW (Store.orowW L g i) (BitVec.ofInt 64 256) =
      BitVec.ofNat 64 (512 * (coordsOf L (workOf L g i)).2.2 + 128 * Work.rank L g + 256) := by
  have hr : Work.rank L g < 2 := Nat.mod_lt _ (by decide)
  rw [Store.orow_val hpre hw hm]
  generalize (coordsOf L (workOf L g i)).2.2 = m at hm ⊢
  generalize Work.rank L g = r at hr ⊢
  simp only [Work.orW, Work.rd, nf_trunc, nf_or, nf_ofInt, nf_mod64_32, Nat.reducePow,
    Nat.reduceMod, Int.reduceMod, Int.reduceToNat]
  rw [nf_eq]
  have e1 : (512 * m + 128 * r) % 4294967296 % 18446744073709551616 = 512 * m + 128 * r := by
    omega
  rw [e1]
  have hor : 128 * r ||| 256 = 128 * r + 256 := by
    rw [Nat.or_comm]
    have := Nat.two_pow_add_eq_or_of_lt (i := 8) (b := 128 * r) (by norm_num; omega) 1
    norm_num at this
    omega
  have h2 : 512 * m + 128 * r ||| 256 = 512 * m + (128 * r ||| 256) := by
    rw [← lor_512 m (128 * r) (by omega), Nat.or_assoc, lor_512 m _ (by rw [hor]; omega)]
  rw [h2, hor]
  omega

end
end PTX.Kernels.FlashAttn4Fwd.Proof

-- ===== from FactsStoreSpec =====
/-! # The specification of a TMA store

A TMA store of the store warp at site `tma st hh` of item `i < T` fires the store of half `hh` of
stage `st` of the item and no undefined behaviour (`Store.tma_event`, mirroring the loader's
`copy_is`): the O map at the map parameter `param_7` (`O_map_ok`), the coordinates the item's
registers hold (head dimension `64 hh`, row `512 m + 256 st + 128 r` (`Store.orow_val`), head,
batch), from the stage half's 128-aligned buffer of the thread's CTA. -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof
open PTX PTX.Proof PTX.Flow PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section
set_option maxRecDepth 100000

variable {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat} {t : TState}

/-! The specification of a firing tensor store (private copies of the old `Flow.TensorStoreOrigin`,
`Flow.TensorStoreOk`). -/

private theorem fires_cpTensorStore_ok {A : List Assumption} {L : Launch} {g : Nat} {t : TState}
    {map : Opnd} {cs : List Opnd} {src : Nat} {off : Int} {policy : Option Opnd}
    {mode : TensorMode} {reduce : Option AtomOp} {pc : Nat} {e : Event}
    {o : Option TState}
    (hf : Fires pc (eventTmpl A L g t (.cpTensorStore map cs src off policy mode reduce)) e o)
    {a : Nat} {s : TensorStore.Spec} (hk : e.kind = .tensorStore a s) :
    tensorStoreSpec L g t map cs src off policy mode reduce = .ok (a, s) := by
  simp only [eventTmpl, tensorStoreTmpl] at hf
  cases hs : tensorStoreSpec L g t map cs src off policy mode reduce with
  | error f =>
    simp only [hs, bind, Except.bind, ofExec, Fires] at hf
    rw [hf.1] at hk
    cases hk
  | ok r =>
    obtain ⟨a', s'⟩ := r
    simp only [hs, bind, Except.bind, pure, Except.pure, ofExec, Fires] at hf
    rw [hf.1] at hk
    cases hk
    rfl

private theorem tensorStoreSpec_origin_all {L : Launch} {g : Nat} {t : TState} {map : Opnd}
    {cs : List Opnd} {src : Nat} {off : Int} {policy : Option Opnd} {mode : TensorMode}
    {reduce : Option AtomOp} {a : Nat} {s : TensorStore.Spec} {vs : List (BitVec 64)}
    (h : tensorStoreSpec L g t map cs src off policy mode reduce = .ok (a, s))
    (hvs : cs.mapM (readBits L g t 32) = .ok vs) :
    ∀ i : Fin (s.outer + 1), s.origin i = (BitVec.ofNat 32 (vs.getD i.val 0).toNat).toInt := by
  unfold tensorStoreSpec at h
  simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw,
    hvs] at h
  rcases hm : tensorMap L g t map cs mode with f | ⟨a', outer, d⟩ <;> rw [hm] at h
  · cases h
  dsimp only at h
  rcases hd : sharedEffAddr L g t false src off with f | dl <;> simp only [hd] at h
  all_goals repeat' (split at h <;> (try (cases h; done)))
  all_goals cases h
  all_goals intro i
  all_goals rfl

private theorem tensorStoreSpec_origin_regs {L : Launch} {g : Nat} {t : TState} {map : Opnd}
    {src r0 r1 r2 r3 x0 x1 x2 x3 : Nat} {off : Int} {policy : Option Opnd} {mode : TensorMode}
    {reduce : Option AtomOp} {a : Nat} {s : TensorStore.Spec}
    (h : tensorStoreSpec L g t map [.reg r0, .reg r1, .reg r2, .reg r3] src off policy mode
      reduce = .ok (a, s))
    (h0 : t.regs r0 = some (b32 x0)) (h1 : t.regs r1 = some (b32 x1))
    (h2 : t.regs r2 = some (b32 x2)) (h3 : t.regs r3 = some (b32 x3)) (hx0 : x0 < 2 ^ 31)
    (hx1 : x1 < 2 ^ 31) (hx2 : x2 < 2 ^ 31) (hx3 : x3 < 2 ^ 31) :
    ∀ i : Fin (s.outer + 1), s.origin i = ([x0, x1, x2, x3].getD i.val 0 : Nat) := by
  have hv := tensorStoreSpec_origin_all h (vs := [BitVec.ofNat 64 x0, BitVec.ofNat 64 x1,
    BitVec.ofNat 64 x2, BitVec.ofNat 64 x3]) (by
      simp only [List.mapM_cons, List.mapM_nil, readBits_b32 h0 (by omega),
        readBits_b32 h1 (by omega), readBits_b32 h2 (by omega), readBits_b32 h3 (by omega),
        bind, Except.bind, pure, Except.pure])
  have key : ∀ x : Nat, x < 2 ^ 31 → (BitVec.ofNat 32 (BitVec.ofNat 64 x).toNat).toInt = x := by
    intro x hx
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    exact toInt_ofNat_lt32 hx
  intro i
  rw [hv i]
  rcases i with ⟨_ | _ | _ | _ | i, hi⟩
  · exact key x0 hx0
  · exact key x1 hx1
  · exact key x2 hx2
  · exact key x3 hx3
  · simp [List.getD]

private theorem cpTensorStore_ok {A : List Assumption} {L : Launch} {g : Nat} {t : TState}
    {map : Opnd} {cs : List Opnd} {src : Nat} {off : Int} {pol : Option Opnd} {a outer : Nat}
    {desc : TensorDescriptor.Descriptor outer} {sl : Loc} {vs : List (BitVec 64)}
    (hp : cachePolicyRead L g t pol = .ok ())
    (hm : tensorMap L g t map cs .tile = .ok (a, ⟨outer, desc⟩))
    (hs : sharedEffAddr L g t false src off = .ok sl) (h128 : sl.addr % 128 = 0)
    (hvs : cs.mapM (readBits L g t 32) = .ok vs)
    (hor : ∀ i : Nat, 0 ≤ (BitVec.ofNat 32 (vs.getD i 0).toNat).toInt)
    (hbox : TensorDescriptor.BoxAligned desc
      (fun axis : Fin (outer + 1) => (BitVec.ofNat 32 (vs.getD axis.val 0).toNat).toInt))
    (f : Fault) :
    eventTmpl A L g t (.cpTensorStore map cs src off pol .tile none) ≠ .ub f := by
  have hor' : ∀ axis : Fin (outer + 1),
      0 ≤ (BitVec.ofNat 32 (vs.getD axis.val 0).toNat).toInt := fun axis => hor axis.val
  simp only [eventTmpl, tensorStoreTmpl, tensorStoreSpec, hp, hm, hs, hvs, bind, Except.bind,
    pure, Except.pure, Option.all, h128, hor', TensorMode.transfer, requireBoxAligned, hbox]
  simp [ofExec]

theorem oOrigin_0 {L : Launch} {g j st hh : Nat} (h : 0 < 4) :
    oOrigin L g j st hh ⟨0, h⟩ = ((64 * hh : Nat) : Int) := rfl
theorem oOrigin_1 {L : Launch} {g j st hh : Nat} (h : 1 < 4) :
    oOrigin L g j st hh ⟨1, h⟩ = ((tileRow L g j st : Nat) : Int) := rfl
theorem oOrigin_2 {L : Launch} {g j st hh : Nat} (h : 2 < 4) :
    oOrigin L g j st hh ⟨2, h⟩ = ((tileHead L g j : Nat) : Int) := rfl
theorem oOrigin_3 {L : Launch} {g j st hh : Nat} (h : 3 < 4) :
    oOrigin L g j st hh ⟨3, h⟩ = ((tileBatch L g j : Nat) : Int) := rfl

/-- The O map, read through its parameter, is the launch's valid map. -/
theorem O_map_ok (hpre : Pre P L mem0) {cs : List Opnd} (hcs : cs.length = 4)
    (hr : t.regs 4099 = some (.ptr 64 true (.param (param "7")) 0)) :
    tensorMap L g t (.reg 4099) cs .tile =
      .ok (P.oMap, ⟨3, FlashAttn4Fwd.mapO P.oBase P.sq P.h P.b P.oFill P.oClass⟩) := by
  have hal := hpre.mapAlignment
  have hra := hpre.mapRange
  have hta := hpre.tensorAlignment
  have hsq := hpre.sqRange
  have hsqp := hpre.sqPos
  have hst := hpre.strideRange
  have hbr := hpre.batchRange
  have hbp := hpre.bPos
  have hhp := hpre.hPos
  have hv : TensorDescriptor.Valid (FlashAttn4Fwd.mapO P.oBase P.sq P.h P.b P.oFill P.oClass) :=
    encodeTiled_valid hta.2.2.2 ⟨hsqp, by omega⟩ hhp ⟨hbp, hbr⟩ hst.1 ⟨by decide, by decide⟩
  simp [tensorMap, tensorMapAddress, readValue, readReg, hr, hpre.paramO, mapParam,
    ParamObjectDecl.bytes, hpre.mapO, hv, hcs, TensorMode.coordinates, hal.2.2.2,
    show P.oMap ≤ 18446744073709551488 by omega, bind, Except.bind, pure, Except.pure]

/-- **A TMA store whose operand registers hold the item's coordinates** fires the store of its
half of its stage of its item, and no undefined behaviour. -/
theorem Store.tma_of_regs (hpre : Pre P L mem0) {pc r0 r1 src : Nat} {e : Event}
    {o : Option TState} (st hh : Fin 2) (i : Nat) (hi : i < Work.T L g)
    (hf : Fires pc (eventTmpl asms L g t (.cpTensorStore (.reg 4099)
      [.reg r0, .reg r1, .reg 3927, .reg 3926] src 0 (some (.reg 4100)) .tile none)) e o)
    (hmap : t.regs 4099 = some (.ptr 64 true (.param (param "7")) 0))
    (hpol : t.regs 4100 = some (.bits 64 (truncBits 64 (BitVec.ofInt 64 0))))
    (h0 : t.regs r0 = some (b32 (64 * hh.val))) (h1 : t.regs r1 = some (b32 (tileRow L g i st)))
    (h2 : t.regs 3927 = some (b32 (tileHead L g i)))
    (h3 : t.regs 3926 = some (b32 (tileBatch L g i)))
    (hsrc : t.regs src = some (b32 (stageBase L st hh))) :
    e.kind = .tensorStore P.oMap (oSpec P L g i st hh) := by
  obtain ⟨-, hb, hh', hm⟩ := Work.Dm.item_bounds hpre hi
  have hsq := hpre.sqRange
  have hbase := hpre.sharedRange
  have hal := hpre.sharedAlignment
  unfold sharedBytes at hbase
  have hst : st.val < 2 := st.isLt
  have hhv : hh.val < 2 := hh.isLt
  have hrb : tileRow L g i st < 2 ^ 31 := by
    have := rankOf_eq hpre g
    have : Work.rank L g < 2 := Nat.mod_lt _ (by decide)
    simp only [tileRow, tileBlock]
    omega
  have hs := sharedEffAddr_b32 (L := L) (g := g) (cluster := false) hsrc
    (by simp only [stageBase]; omega)
  rcases fires_cpTensorStore_kind hf with ⟨a, s, hk⟩ | ⟨f, hk⟩
  · have hok := fires_cpTensorStore_ok hf hk
    obtain ⟨hma, dd, hdd, -, hdesc, hrows, hred⟩ := tensorStoreSpec_ok hok
    obtain ⟨-, -, hsb⟩ := fires_cpTensorStore_spec hf a s hk
    obtain ⟨decl, hdecl⟩ := tensorMapAddress_param hmap hma
    rw [hpre.paramO] at hdecl
    have ha : a = P.oMap := (Prod.mk.inj (Option.some.inj hdecl)).2.symm
    subst ha
    rw [hpre.mapO] at hdd
    have hsig := Option.some.inj hdd
    have hor := tensorStoreSpec_origin_regs hok h0 h1 h2 h3 (by omega) hrb hh' hb
    rw [hs] at hsb
    rw [hk]
    congr 1
    obtain ⟨⟨outer, desc, origin, sb, rows⟩, red⟩ := s
    simp only at hsig hdesc hrows hred hsb hor
    obtain ⟨rfl, hdd'⟩ := Sigma.mk.inj hsig
    have hdd'' := eq_of_heq hdd'
    simp only [TensorMode.transfer] at hdesc
    subst hdesc hdd'' hred
    have hrw : rows = none := by simpa using hrows
    subst hrw
    simp only [oSpec, TensorStore.Spec.mk.injEq, TensorBox.mk.injEq, heq_eq_eq, true_and,
      and_true]
    refine ⟨?_, ?_⟩
    · funext x
      rw [hor x]
      rcases x with ⟨_ | _ | _ | _ | n, hn⟩
      · rw [oOrigin_0]; rfl
      · rw [oOrigin_1]; rfl
      · rw [oOrigin_2]; simp only [List.getD_cons_succ, List.getD_cons_zero]
      · rw [oOrigin_3]; simp only [List.getD_cons_succ, List.getD_cons_zero]
      · omega
    · rw [← Except.ok.inj hsb]
      simp only [ctaOf]
  · refine absurd (fires_ub hf hk) (cpTensorStore_ok ?_ (O_map_ok hpre rfl hmap) hs
      (by simp only [stageBase]; omega) (vs := [BitVec.ofNat 64 (64 * hh.val),
        BitVec.ofNat 64 (tileRow L g i st), BitVec.ofNat 64 (tileHead L g i),
        BitVec.ofNat 64 (tileBatch L g i)]) ?_ ?_ ?_ f)
    · simp [cachePolicyRead, readBits, readReg, hpol, truncBits, bind, Except.bind, pure,
        Except.pure]
    · simp only [List.mapM_cons, List.mapM_nil, readBits_b32 h0 (by omega),
        readBits_b32 h1 (by omega), readBits_b32 h2 (by simp only [tileHead]; omega),
        readBits_b32 h3 (by simp only [tileBatch]; omega), bind, Except.bind, pure, Except.pure]
    · have e : ∀ x : Nat, x < 2 ^ 31 → 0 ≤ (BitVec.ofNat 32 (BitVec.ofNat 64 x).toNat).toInt :=
        fun x hx => by
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), toInt_ofNat_lt32 hx]
          omega
      intro n
      rcases n with _ | _ | _ | _ | n
      · exact e _ (by omega)
      · exact e _ hrb
      · exact e _ hh'
      · exact e _ hb
      · simp [List.getD]
    · simp only [TensorDescriptor.BoxAligned, mapO, encodeTiled, TensorDescriptor.Format.bytes,
        Fin.val_zero, List.getD_cons_zero, BitVec.toNat_ofNat]
      rw [Nat.mod_eq_of_lt (by omega), toInt_ofNat_lt32 (by omega)]
      omega

/-- **The event of a TMA site** of item `i < T` is the store of its half of its stage of the
item (from the site's registers, `Store.atD_tma`). -/
theorem Store.tma_event (hpre : Pre P L mem0) {st hh : Fin 2} {i : Nat} {ins : Instr}
    {e : Event} {o : Option TState} (hi : i < Work.T L g)
    (h : Store.AtD L g ⟨.tma st hh, i⟩ t)
    (hc : kernel.code[(Store.Site.tma st hh).pc]? = some ins)
    (hf : Fires (Store.Site.tma st hh).pc (eventTmpl asms L g t ins.op) e o) :
    e.kind = .tensorStore P.oMap (oSpec P L g i st hh) := by
  obtain ⟨hw, hb, hh', hm⟩ := Work.Dm.item_bounds hpre hi
  have hsq := hpre.sqRange
  have hmm : 512 * (coordsOf L (workOf L g i)).2.2 + 512 < 2 ^ 31 := by omega
  have hw32 : workOf L g i < 2 ^ 32 := by omega
  have hrk := rankOf_eq hpre g
  have e0 : 512 * (coordsOf L (workOf L g i)).2.2 + 128 * Work.rank L g = tileRow L g i 0 := by
    simp only [tileRow, tileBlock, hrk, Work.rank]
    omega
  have e1 : 512 * (coordsOf L (workOf L g i)).2.2 + 128 * Work.rank L g + 256 =
      tileRow L g i 1 := by
    simp only [tileRow, tileBlock, hrk, Work.rank]
    omega
  obtain ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12⟩ := Store.atD_tma h
  have v3 : t.regs 3927 = some (b32 (tileHead L g i)) := by
    rw [r6]; simp only [Work.Dm.headW_eq hpre hw32, tileHead, b32]
  have v4 : t.regs 3926 = some (b32 (tileBatch L g i)) := by
    rw [r5]; simp only [Work.Dm.batchW_eq hpre hw32, tileBatch, b32]
  have v7 : t.regs 973 = some (b32 (tileRow L g i (0 : Fin 2))) := by
    rw [r4]; simp only [Store.orow_val hpre hw32 hmm, e0, b32, Fin.val_zero]
  rcases Store.fin2_cases st with rfl | rfl <;> rcases Store.fin2_cases hh with rfl | rfl
  · obtain rfl := Option.some.inj (hc.symm.trans Cert.Shard2.code_bulkCopy_10)
    exact Store.tma_of_regs hpre 0 0 i hi hf r1 r2 (by rw [r3]; rfl) v7 v3 v4 (by rw [r7]; rfl)
  · obtain rfl := Option.some.inj (hc.symm.trans Cert.Shard2.code_bulkCopy_11)
    exact Store.tma_of_regs hpre 0 1 i hi hf r1 r2 (by rw [r11 (.inr rfl)]; rfl) v7 v3 v4
      (by rw [r8]; rfl)
  · have v8 : t.regs 976 = some (b32 (tileRow L g i (1 : Fin 2))) := by
      rw [r12 rfl]; simp only [Store.orow256_val hpre hw32 hmm, e1, b32, Fin.val_one]
    obtain rfl := Option.some.inj (hc.symm.trans Cert.Shard2.code_bulkCopy_13)
    exact Store.tma_of_regs hpre 1 0 i hi hf r1 r2 (by rw [r3]; rfl) v8 v3 v4 (by rw [r9]; rfl)
  · have v8 : t.regs 976 = some (b32 (tileRow L g i (1 : Fin 2))) := by
      rw [r12 rfl]; simp only [Store.orow256_val hpre hw32 hmm, e1, b32, Fin.val_one]
    obtain rfl := Option.some.inj (hc.symm.trans Cert.Shard2.code_bulkCopy_14)
    exact Store.tma_of_regs hpre 1 1 i hi hf r1 r2 (by rw [r11 (.inl rfl)]; rfl) v8 v3 v4
      (by rw [r10]; rfl)

end
end PTX.Kernels.FlashAttn4Fwd.Proof

-- ===== from StoreShape =====
/-! # The store warp's events by state, with the TMA stores' specification

`Store.Ev` (`StoreV5`) leaves the tensor store of a TMA site unspecified; `EvT` adds it: the
tensor store of the site's half of its stage of the item (`Store.tma_event`). `shapeT` is the
shape table with it. -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof.Store
open PTX PTX.Proof PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section

/-- The event-shape table of the store warp, with the TMA stores' specification. -/
@[expose] def EvT (P : Params) (L : Launch) (g : Nat) (d : D) (e : Event) : Prop :=
  match d.site with
  | .tma st hh => e.kind = .tensorStore P.oMap (oSpec P L g d.i st hh)
  | _ => Ev P L g d e

/-- **The event a store state fires is the event of its site**, with the TMA stores'
specification. -/
theorem shapeT {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat} (hpre : Pre P L mem0)
    (hg : g < L.threads) : Shape (machine L g) (EvT P L g) := by
  intro d t ins e o hat hi hc hf
  obtain ⟨s, i⟩ := d
  cases s with
  | tma st hh =>
    have hi' : i < Work.T L g := by
      rcases hi with h | h
      · cases h
      · exact h (by simp)
    exact Store.tma_event hpre hi' hat hc hf
  | _ => exact shape hpre hg hat hi hc hf

end
end PTX.Kernels.FlashAttn4Fwd.Proof.Store
