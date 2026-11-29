-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.FlashMlaSparseDecodeH64.Proof.Common.Follow
public import Kernels.FlashMlaSparseDecodeH64.Proof.Iface.BarRows.Dequant
public import Kernels.FlashMlaSparseDecodeH64.Proof.Iface.MbarRows.Dequant
import Kernels.FlashMlaSparseDecodeH64.Proof.Common.RoleView.Dequant
import Kernels.FlashMlaSparseDecodeH64.Proof.Common.DequantLane
import Kernels.FlashMlaSparseDecodeH64.Proof.Dequant.RefNext

public section
-- Merged from Bar.lean
/-! # Warpgroup 2's named barrier

`dequant_bar`: a named-barrier event of a lane of warps 8–11 at a pc of warpgroup 2's code is
`everyone_sync` at pc 3610: barrier 12 of the whole CTA, `bar.sync`, without a thread count (the
code's count register holds 384 = `L.block`, recorded as `none`: `BarRow.recCnt`).
`barRow_dequant`: the row `BarRow.Dequant`. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.Proof PTX.Flow RoleView

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution}

/-- **A barrier event at a warpgroup-2 pc is `bar.sync 12` of the CTA at pc 3610.** -/
theorem dequant_bar (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) {g k : Nat} {e : Event} (he : X.get (g, k) = some e)
    (hat : MbarRow.DequantAt L g e.pc) (hb : Execution.isBar e = true) :
    e.pc = 3610 ∧ e.kind = .bar 12 none .sync := by
  obtain ⟨-, -, hlo, hhi⟩ := hat
  obtain ⟨pc, kd⟩ := e
  cases kd with
  | bar id cnt md =>
    obtain ⟨d, -, ⟨hpc, hk⟩, -⟩ := dequant_at hp hX hFw he (fun _ h => by cases h) ⟨hlo, hhi⟩
    obtain ⟨site, el, ac, l0, l1, cnt', sb, pb⟩ := d
    cases site <;>
      simp [Dequant.EvK, Dequant.PollEv, Dequant.LoadEv, Dequant.StoreEv] at hk
    case bar => exact ⟨hpc, by rw [hk.1, hk.2.1, hk.2.2]⟩
  | _ => simp [Execution.isBar] at hb

/-- **Row `BarRow.Dequant`**: a barrier event of a lane of warpgroup 2 is `everyone_sync` at
3610. -/
theorem barRow_dequant (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) : BarRow.Dequant P L X := fun _ he hat hb =>
  dequant_bar hp hX hFw he hat hb

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof
end

public section
-- Merged from Mbar.lean
/-! # Warpgroup 2's mbarrier row

`mbarRow_dequant`: an event of a warpgroup-2 lane at a pc of its code that names an mbarrier is
fired from a warpgroup-2 state (`dequant_at`, `Common/Where.lean`) whose site is one of the
role's mbarrier sites, on the site's object (`Dequant/Objs.lean`); the reference invariant's
counts are the lane's prefix counts of successful polls and arrivals (`wg2_okPolls`,
`wg2_arrivals`, `Common/DequantLane.lean`): in block `i` each family's two slots were used `i`
times, slot `i % 2` of them `i / 2` times, which give the ring slots and parities of
`DequantUse`. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.Proof PTX.Flow MbarRow RoleView

noncomputable section

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution}

/-- **Row `MbarRow.Dequant`**: every event of a warpgroup-2 lane at a pc of its code that names an
mbarrier is one of `DequantUse`. -/
theorem mbarRow_dequant (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) : MbarRow.Dequant P L X := by
  intro g k e l _ he hat hm
  have hub : ∀ f, e.kind ≠ .ub f := by
    intro f hk
    obtain ⟨pc, kd⟩ := e
    simp only at hk
    subst hk
    simp [Frame.MbarOf] at hm
  obtain ⟨hw8, hw12, hr1, hr2⟩ := hat
  obtain ⟨d, hR, hev, hw⟩ := dequant_at hp hX hFw he hub ⟨hr1, hr2⟩
  have hc := hR (wg2_take_noUb hX he)
  have hP := wg2_okPolls hp hX hFw hw k
  have hA := wg2_arrivals hp hX hFw hw k
  obtain ⟨hpc, hk⟩ := hev
  obtain ⟨pc, kd⟩ := e
  simp only at hpc hk hub ⊢
  subst hpc
  obtain ⟨site, el, ac, l0, l1, cnt, sb, pb⟩ := d
  cases site with
  | wq =>
    rcases hk with ⟨ok, hk⟩ | ⟨f, hk⟩
    · subst hk
      simp only [Frame.MbarOf] at hm
      have hl' := hm.trans (Dequant.q_loc hp)
      obtain ⟨h0, -⟩ := hc
      dsimp only at h0
      refine .qWait rfl hl' ⟨ok, by rw [hm]; rfl⟩ ?_
      rw [hP, hl']
      exact h0
    · exact absurd hk (hub f)
  | wraw =>
    obtain ⟨i, -, hsb, hpb, hn⟩ := hc
    dsimp only [Dequant.SlotCounts] at hsb hpb hn
    rcases hk with ⟨ok, hk⟩ | ⟨f, hk⟩
    · subst hk
      simp only [Frame.MbarOf] at hm
      have h2 : polls2 L g .rawReady ((X.tr g).take k) = i := by
        unfold polls2
        rw [hP, hP, (hn 0).1, (hn 1).1]
        exact Dequant.uses_sum i
      have hl' : l = loc L g (.rawReady (slot2 i)) := by
        rw [hm, Dequant.raw_loc hp, hsb, Dequant.slotF_slot2]
      refine .rawWait rfl (by rw [h2]; exact hl') ⟨ok, ?_⟩
      rw [← hm, hP, hl', (hn _).1, Dequant.rawPar_bit, hpb]
      simp only [Dequant.incR, Nat.add_zero, Dequant.uses_slot, decide_eq_true_eq]
      congr 1
      split_ifs <;> omega
    · exact absurd hk (hub f)
  | wsv =>
    obtain ⟨i, -, hsb, hpb, hn⟩ := hc
    dsimp only [Dequant.SlotCounts] at hsb hpb hn
    rcases hk with ⟨ok, hk⟩ | ⟨f, hk⟩
    · subst hk
      simp only [Frame.MbarOf] at hm
      have h2 : polls2 L g .svDone ((X.tr g).take k) = i := by
        unfold polls2
        rw [hP, hP, (hn 0).2.1, (hn 1).2.1]
        exact Dequant.uses_sum i
      have hl' : l = loc L g (.svDone (slot2 i)) := by
        rw [hm, Dequant.sv_loc hp, hsb, Dequant.slotF_slot2]
      refine .svWait rfl (by rw [h2]; exact hl') ⟨ok, ?_⟩
      rw [← hm, hP, hl', (hn _).2.1, Dequant.svPar_bit, hpb]
      simp only [Dequant.incS, Nat.add_zero, Dequant.uses_slot, decide_eq_true_eq]
      congr 1
      split_ifs <;> omega
    · exact absurd hk (hub f)
  | arrD =>
    obtain ⟨i, -, hsb, -, hn⟩ := hc
    dsimp only [Dequant.SlotCounts] at hsb hn
    simp only [Dequant.EvK] at hk
    subst hk
    simp only [Frame.MbarOf] at hm
    have h2 : arrs2 L g .dequantReady ((X.tr g).take k) = i := by
      unfold arrs2
      rw [hA, hA, (hn 0).2.2.1, (hn 1).2.2.1]
      exact Dequant.uses_sum i
    have hl' : l = loc L g (.dequantReady (slot2 i)) := by
      rw [hm, Dequant.ready_loc hp, hsb, Dequant.slotF_slot2]
    exact .readyArrive rfl (by rw [h2]; exact hl') (by rw [hm]; rfl)
  | arrF =>
    obtain ⟨i, -, hsb, -, hn⟩ := hc
    dsimp only [Dequant.SlotCounts] at hsb hn
    simp only [Dequant.EvK] at hk
    subst hk
    simp only [Frame.MbarOf] at hm
    have h2 : arrs2 L g .rawFree ((X.tr g).take k) = i := by
      unfold arrs2
      obtain ⟨-, -, -, h0⟩ := hn 0
      obtain ⟨-, -, -, h1⟩ := hn 1
      rw [hA, hA, h0, h1]
      exact Dequant.uses_sum i
    have hl' : l = loc L g (.rawFree (slot2 i)) := by
      rw [hm, Dequant.free_loc hp, hsb, Dequant.slotF_slot2]
    exact .freeArrive rfl (by rw [h2]; exact hl') (by rw [hm]; rfl)
  | smr =>
    obtain ⟨inst, hk⟩ := hk
    subst hk; simp [Frame.MbarOf] at hm
  | lenA | lenB =>
    rcases hk with ⟨_, _, hk⟩ | ⟨f, hk⟩
    · subst hk; simp [Frame.MbarOf] at hm
    · exact absurd hk (hub f)
  | scale _ | raw _ _ =>
    rcases hk with ⟨_, _, hk, -⟩ | ⟨f, hk⟩
    · subst hk; simp [Frame.MbarOf] at hm
    · exact absurd hk (hub f)
  | store _ _ =>
    rcases hk with ⟨_, _, hk, -⟩ | ⟨f, hk⟩
    · subst hk; simp [Frame.MbarOf] at hm
    · exact absurd hk (hub f)
  | fpx | bar | exit =>
    simp only [Dequant.EvK] at hk
    subst hk
    simp [Frame.MbarOf] at hm

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof
end

public section
-- Merged from Count.lean
/-! # Warpgroup 2's arrivals against its polls

The inputs of the ring objects the dequant lanes arrive on (`Protocol/Raw/Observe.lean`'s
`RawInputs.deqArr`, the `dequantReady` gate of `Protocol/Dequant/Obj.lean`), for a lane of warps
8–11 (the protocol's `deqLane L c b`):

* `dequant_freeArr`: an arrival on `rawFree s` follows more successful polls of `rawReady s`
  than the lane's earlier arrivals on `rawFree s`;
* `dequant_readyArr`: an arrival on `dequantReady s` follows more successful polls of `svDone s`
  than the lane's earlier arrivals on `dequantReady s`.

Both from the reference invariant at the arrival (`dequant_at`): in block `j` the arrivals are at
the sites `arrD`, `arrF` on slot `j % 2`, whose barriers were used `uses s j` times before the
block, and the block's two polls of the slot are made. The prefix counts are the ledger's
(`wg2_okPolls`, `wg2_arrivals`, `Common/DequantLane.lean`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.Proof PTX.Flow MbarRow RoleView

noncomputable section

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution}

private theorem loc_fam {g c : Nat} {f f' : MbarFam} (h : mbarLoc L c f = loc L g f') :
    c = g / L.block ∧ f = f' := by
  simp only [loc, mbarLoc, Loc.mk.injEq, Nat.add_left_cancel_iff, true_and] at h
  exact ⟨h.1, MbarFam.off_inj h.2⟩

private theorem free_slot {g c j : Nat} {s : Fin 2}
    (h : mbarLoc L c (.rawFree s) = loc L g (.rawFree (slot2 j))) :
    c = g / L.block ∧ s = slot2 j := by
  obtain ⟨h1, h2⟩ := loc_fam h
  exact ⟨h1, MbarFam.rawFree.inj h2⟩

private theorem ready_slot {g c j : Nat} {s : Fin 2}
    (h : mbarLoc L c (.dequantReady s) = loc L g (.dequantReady (slot2 j))) :
    c = g / L.block ∧ s = slot2 j := by
  obtain ⟨h1, h2⟩ := loc_fam h
  exact ⟨h1, MbarFam.dequantReady.inj h2⟩

/-- An arrival of a warpgroup-2 lane is one of block `j`'s two arrivals, with the block's counts. -/
private theorem arrive_block (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) {g i pc tx cnt : Nat} {l : Loc} {rel : Bool} {sc : MbarScope}
    (hw : 8 ≤ warp L g ∧ warp L g < 12)
    (he : X.get (g, i) = some ⟨pc, .arrive l tx cnt rel sc⟩) :
    ∃ j, (∀ b, Dequant.SlotCounts L g (fun c => ((X.tr g).take i).countP (Dequant.cls c)) b
      (Dequant.uses b (j + 1)) (Dequant.uses b (j + 1)) (Dequant.uses b (j + 1))
      (Dequant.uses b j)) ∧ l = loc L g (.rawFree (slot2 j)) ∨
    (∀ b, Dequant.SlotCounts L g (fun c => ((X.tr g).take i).countP (Dequant.cls c)) b
      (Dequant.uses b (j + 1)) (Dequant.uses b (j + 1)) (Dequant.uses b j) (Dequant.uses b j)) ∧
      l = loc L g (.dequantReady (slot2 j)) := by
  have hin := wg2_inRole hp hX hFw hw he (.inr (.inr (.inr ⟨l, tx, cnt, rel, sc, rfl⟩)))
  simp only [Dequant.inRole, decide_eq_true_eq] at hin
  obtain ⟨d, hR, hev, -⟩ :=
    dequant_at hp hX hFw he (fun f h => by cases h) ⟨hin.1, by dsimp only; omega⟩
  have hc := hR (wg2_take_noUb hX he)
  obtain ⟨-, hk⟩ := hev
  obtain ⟨site, el, ac, l0, l1, cnt', sb, pb⟩ := d
  cases site with
  | arrD =>
    obtain ⟨j, -, hsb, -, hn⟩ := hc
    dsimp only at hsb
    simp only [Dequant.EvK, Kind.arrive.injEq] at hk
    refine ⟨j, .inr ⟨hn, ?_⟩⟩
    rw [hk.1, Dequant.ready_loc hp, hsb, Dequant.slotF_slot2]
  | arrF =>
    obtain ⟨j, -, hsb, -, hn⟩ := hc
    dsimp only at hsb
    simp only [Dequant.EvK, Kind.arrive.injEq] at hk
    refine ⟨j, .inl ⟨hn, ?_⟩⟩
    rw [hk.1, Dequant.free_loc hp, hsb, Dequant.slotF_slot2]
  | lenA | lenB | wq | wraw | wsv | scale _ | raw _ _ | store _ _ =>
    simp [Dequant.EvK, Dequant.PollEv, Dequant.LoadEv, Dequant.StoreEv] at hk
  | smr | fpx | bar | exit => simp [Dequant.EvK] at hk

/-- **A dequant lane's arrival on `rawFree s` follows more successful polls of `rawReady s`
than its earlier arrivals on `rawFree s`** (`RawInputs.deqArr`). -/
theorem dequant_freeArr (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) {g c i pc tx cnt : Nat} {s : Fin 2} {rel : Bool} {sc : MbarScope}
    (hw : 8 ≤ warp L g ∧ warp L g < 12)
    (he : X.get (g, i) = some ⟨pc, .arrive (mbarLoc L c (.rawFree s)) tx cnt rel sc⟩) :
    arrivals (mbarLoc L c (.rawFree s)) ((X.tr g).take i) <
      okPolls (mbarLoc L c (.rawReady s)) ((X.tr g).take i) := by
  obtain ⟨j, ⟨hn, hl⟩ | ⟨-, hl⟩⟩ := arrive_block hp hX hFw hw he
  · obtain ⟨rfl, rfl⟩ := free_slot hl
    obtain ⟨h1, -, -, h4⟩ := hn (slot2 j)
    rw [wg2_arrivals hp hX hFw hw, wg2_okPolls hp hX hFw hw]
    simp only [loc] at h1 h4
    rw [h1, h4, Dequant.uses_succ]
    simp
  · exact absurd (loc_fam hl).2 (by simp)

/-- **A dequant lane's arrival on `dequantReady s` follows more successful polls of `svDone s`
than its earlier arrivals on `dequantReady s`** (the `dequantReady` gate's input). -/
theorem dequant_readyArr (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) {g c i pc : Nat} {s : Fin 2} {sc : MbarScope}
    (hw : 8 ≤ warp L g ∧ warp L g < 12)
    (he : X.get (g, i) = some ⟨pc, .arrive (mbarLoc L c (.dequantReady s)) 0 1 true sc⟩) :
    arrivals (mbarLoc L c (.dequantReady s)) ((X.tr g).take i) <
      okPolls (mbarLoc L c (.svDone s)) ((X.tr g).take i) := by
  obtain ⟨j, ⟨-, hl⟩ | ⟨hn, hl⟩⟩ := arrive_block hp hX hFw hw he
  · exact absurd (loc_fam hl).2 (by simp)
  · obtain ⟨rfl, rfl⟩ := ready_slot hl
    obtain ⟨-, h2, h3, -⟩ := hn (slot2 j)
    rw [wg2_arrivals hp hX hFw hw, wg2_okPolls hp hX hFw hw]
    simp only [loc] at h2 h3
    rw [h2, h3, Dequant.uses_succ]
    simp

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof
end
