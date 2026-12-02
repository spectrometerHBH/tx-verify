-- SPDX-License-Identifier: Apache-2.0
-- domain: consistent
module

public import Kernels.InklingRelDecode.Proof.Loader.Ref
public import Kernels.InklingRelDecode.Proof.Lib.Strict5
public import Kernels.InklingRelDecode.Proof.Common.Staged.Early
public import Lemmas.Order.ElectOrdinal
public import Lemmas.V5.Machine
public import Kernels.InklingRelDecode.Proof.Lib.TcOperands
import Kernels.InklingRelDecode.Proof.Common.RoleView.Loader
public import Kernels.InklingRelDecode.Proof.Lib.Frame5
public import Kernels.InklingRelDecode.Proof.Common.WorkerBalance
public import Kernels.InklingRelDecode.Proof.Iface.Objects
public import Kernels.InklingRelDecode.Proof.Lib.WarpVisits
public import Kernels.InklingRelDecode.Assumptions
public import Kernels.InklingRelDecode.Spec
import Lemmas.V5.NotEvent
import Kernels.InklingRelDecode.Proof.Common.Export.V5Ops
import Kernels.InklingRelDecode.Proof.Cert.Shard4
public import Kernels.InklingRelDecode.Proof.Common.LaunchLane
public import Kernels.InklingRelDecode.Proof.Common.Time
public import Kernels.InklingRelDecode.Proof.Lib.RescaleSkip
import Mathlib.Tactic.IntervalCases
import Tactics.KernelRfl
import Kernels.InklingRelDecode.Proof.Loader.Export.NoElection

/-! ## Loader.Export.BarCap -/

section

public section
namespace PTX.Kernels.InklingRelDecode.Proof.Loader.Export
open PTX

private theorem site_hit (s : Site) : s.pc ∈ Lib.barOneSites ↔ s = .beginBar ∨ s = .endBar := by
  cases s <;> repeat' first | decide +kernel | (rename_i j; revert j)

private theorem cap2 : Lib.barCap 2 = Lib.Slots.finish + 276 := by simp [Lib.barCap]

private theorem cap3 : Lib.barCap 3 = Lib.Slots.finish + 288 := by simp [Lib.barCap]

private theorem cap1 : Lib.barCap 1 = 289 := by simp [Lib.barCap, Lib.Slots.reuse]

private theorem loop_time (s : Site) (d : D) (h : d.site = s) (e : s ≠ .dec) (e1 : s ≠ .first)
    (e2 : s ≠ .second) (e3 : s ≠ .beginBar) (e4 : s ≠ .endBar) (e5 : s ≠ .inc)
    (e6 : s ≠ .dispatch) :
    time d = Lib.Slots.frame (bits d.counter).toNat + s.position := by
  subst h
  unfold time slotTime
  split <;> simp_all

/-- **A Loader state's clock against the generations of barrier 1.** -/
public theorem bar_cap (d : D) : Lib.BarCapAt (time d) d.site.pc (publicationPhase d.site) := by
  refine ⟨fun hb => ?_, fun h3 => ?_⟩
  · rw [site_hit] at hb
    rcases hb with h | h <;> rw [h] <;> decide
  rw [site_hit]
  have lt := bits_lt d.counter
  have pb := position_bound d.site
  obtain ⟨s, c, l, p, q⟩ := d
  cases s
  case dec => simp [time, publicationPhase, cap1, Lib.Slots.enter]
  case first => simp [time, publicationPhase, cap1]
  case second => simp [time, publicationPhase, cap1]
  case beginBar => simp [time, publicationPhase, cap1, Lib.Slots.reuse]
  case endBar => simp [time, publicationPhase, cap2]
  case inc => simp [time, publicationPhase, cap3, Lib.Slots.finish]
  case dispatch => simp [time, publicationPhase, cap3, Lib.Slots.finish]
  all_goals
    rw [loop_time _ ⟨_, c, l, p, q⟩ rfl (by simp) (by simp) (by simp) (by simp) (by simp)
      (by simp) (by simp)]
    rw [show publicationPhase _ = 2 from rfl, cap2]
    simp only [Lib.Slots.frame, Lib.Slots.finish, Lib.Slots.stride] at *
    refine ⟨by omega, by simp, fun _ => by omega⟩

/-- **A Loader state is later than the generation it has passed.** -/
public theorem bar_low (d : D) : Lib.BarLow (time d) (publicationPhase d.site) := by
  intro h1 h4
  have lt := bits_lt d.counter
  obtain ⟨s, c, l, p, q⟩ := d
  cases s <;> simp (config := {decide := true}) [time, slotTime, publicationPhase, Site.position,
    Lib.barCap, Lib.Slots.publish, Lib.Slots.reuse, Lib.Slots.enter, Lib.Slots.finish,
    Lib.Slots.frame, Lib.Slots.stride] at * <;> omega

end PTX.Kernels.InklingRelDecode.Proof.Loader.Export

end
end

/-! ## Loader.Export.RegBand -/

section

public section
namespace PTX.Kernels.InklingRelDecode.Proof.Loader.Export
open PTX

/- site pcs -/
private theorem loader_hit (s : Loader.Site) :
    s.pc ∈ Lib.requestPcs ↔ s = .dec ∨ s = .inc ∨ s = .dispatch := by
  cases s <;> repeat' first | decide +kernel | (rename_i j; revert j)

public theorem regBand (d) :
    (Loader.requestPhase d.site = 1 → Loader.time d = 285) ∧
    (Loader.requestPhase d.site = 2 → 285 < Loader.time d ∧
      Loader.time d ≤ Lib.Slots.finish + 280) ∧
    (Loader.requestPhase d.site = 3 → Loader.time d = Lib.Slots.finish + 284) ∧
    (d.site.pc ∈ Lib.requestPcs → Loader.time d =
      [0, 285, Lib.Slots.finish + 280, Lib.Slots.finish + 284].getD
        (Loader.requestPhase d.site) 0) ∧
    (Loader.requestPhase d.site = 2 → d.site.pc ∉ Lib.requestPcs →
      Loader.time d < Lib.Slots.finish + 280) ∧
    (Loader.requestPhase d.site ≠ 2 → d.site.pc ∈ Lib.requestPcs) := by
  have lt := Loader.bits_lt d.counter
  have pos := Loader.position_bound d.site
  obtain ⟨s,i,n,a,b⟩ := d
  simp only [Loader.requestPhase, Loader.time, Loader.slotTime, Lib.Slots.finish, Lib.Slots.frame,
    Lib.Slots.stride, Lib.Slots.enter, Lib.Slots.reuse, loader_hit] at *
  cases s <;> simp_all <;> omega

end PTX.Kernels.InklingRelDecode.Proof.Loader.Export

end
end

/-! ## Loader.Export.Coll -/

section

public section
namespace PTX.Kernels.InklingRelDecode.Proof.Loader.Export
open PTX

/-- At every observed loader election, all lanes have an election at the same PC
with the same leader, instance and number of preceding elections. -/
theorem electionPeers {Q : Params} {L : Launch} {mem0 : Mem0} {X : Execution}
    {g k pc mask inst leader : Nat} (_hp : Pre Q L mem0)
    (hX : Consistent L kernel Assumptions.all mem0 X) (_hf : Follow Q L X)
    (_hw : g % L.block / 32 = 6)
    (he : X.get (g,k) = some ⟨pc, .elect mask inst leader⟩) :
    mask = 4294967295 ∧ ∀ h, SameWarp L g h → ∃ j,
      X.get (h,j) = some ⟨pc, .elect mask inst leader⟩ ∧
      ((X.tr h).take j).countP isElectEv = ((X.tr g).take k).countP isElectEv := by
  have hm := Lib.elect_full hX he
  refine ⟨hm, ?_⟩
  intro h hsame
  have hmem : electMember mask (laneOf L h) := by
    rw [hm]
    have hl : laneOf L h < 32 := Nat.mod_lt _ (by decide)
    revert hl
    generalize laneOf L h = lane
    revert lane
    decide
  obtain ⟨j, p, p', m, m', label, l, l', hg, hpeer⟩ := ElectOrd.partner hX hsame he hmem
  obtain rfl : p = pc := (Event.mk.inj (Option.some.inj (hg.symm.trans he))).1
  obtain ⟨rfl,rfl,rfl⟩ := Kind.elect.inj (Event.mk.inj (Option.some.inj (hg.symm.trans he))).2
  obtain ⟨rfl,rfl,rfl,_⟩ := hX.elect.2.1 _ _ _ _ _ _ _ _ _ hg hpeer hsame
  exact ⟨j, hpeer, (electOrdinal hX (ElectMutual.of_full (fun h => Lib.elect_full hX h))
    hsame hg hpeer).symm⟩

/-- Four full-mask elections separate successful empty-ring polls. -/
theorem poll_elections {Q L m X g k l p ok a sc} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X) (hw : g%L.block/32=6)
    (he : X.get (g,k)=some ⟨2374,.wait l p ok a sc⟩) :
    elections X g k = 4*V5.pollRound 2374 ((X.tr g).take k) := by
  obtain ⟨d, pc, bal, -⟩ := Common.RoleView.loader_balance_view hp hX hf hw he (fun _ => nofun)
      (by decide : 2344 < 2374) (by decide : 2374 < 2422)
  have only (s : Site) : s.pc=2374 → s=.poll := by
    cases s <;> first | decide | (rename_i j; fin_cases j <;> decide) |
      (rename_i j b; fin_cases j <;> cases b <;> decide)
  rw [only _ pc.symm] at bal
  change elections X g k + 0 = _ at bal
  omega

end PTX.Kernels.InklingRelDecode.Proof.Loader.Export

end
end

/-! ## Loader.Export.CollLast -/

section

public section

/-! # What follows a blocking event of the loader warp

A blocking event of the loader warp is followed by a state at no collective. The machine does
not stop after it. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Loader.Export
open PTX PTX.V5.Frame PTX.Kernels.InklingRelDecode.Proof.Frame5

private theorem blk_sites : ∀ s : Loader.Site, s ≠ .dispatch → s.pc ∈ Lib.blockPcs →
    s = .dec ∨ s = .beginBar ∨ s = .endBar ∨ s = .inc := by
  intro s
  cases s <;> repeat' first | decide +kernel | (rename_i j; revert j)

private theorem next_block {L g} (d : Loader.D) (e : Event) (hx : d.site ≠ .dispatch)
    (hb : d.site.pc ∈ Lib.blockPcs) :
    ∃ d', Loader.next L g d e = some (some d') ∧
      (isWarpAt d'.site.pc = true → (d.site.pc, d'.site.pc) ∈ Lib.pairs) := by
  rcases blk_sites _ hx hb with h | h | h | h <;> simp only [Loader.next, h]
  all_goals first
    | exact ⟨_, rfl, by intro h; dsimp only at h ⊢; revert h; decide +kernel⟩
    | (repeat' split
       all_goals exact ⟨_, rfl, by intro h; dsimp only at h ⊢; revert h; decide +kernel⟩)

public theorem block {Q L m X g k e} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X)
    (he : X.get (g, k) = some e) (hu : ∀ f, e.kind ≠ .ub f) (nu : NoUbBefore X g k)
    (hr : 2344 ≤ e.pc ∧ e.pc < 2422) (hb : e.pc ∈ Lib.blockPcs) :
    Lib.BlockFacts (thread Q L) (CollAt Q L) X g k e :=
  Common.RoleView.loader_block hp hX hf he hu nu hr hb
    (fun d hx hpc => next_block d e hx (hpc ▸ hb))

end PTX.Kernels.InklingRelDecode.Proof.Loader.Export

end
end

/-! ## Loader.Export.CopyDest -/

section

namespace PTX.Kernels.InklingRelDecode.Proof.Loader.Export
open PTX PTX.Proof

/-- A tensor load of the worker routine is issued by a loader warp. -/
public theorem copy_warp {Q L m X g k pc addr sp} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X)
    (he : X.get (g,k)=some ⟨pc,.tensorIssue addr sp⟩)
    (site : pc ∈ [2389,2391,2394,2396,2404,2406,2410,2412]) : g%L.block/32=6 := by
  have range : 2344<pc ∧ pc<2422 := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at site
    omega
  exact Common.RoleView.loader_warp_of_range hp hX hf he (by simp) range.1 range.2

/-- **A loader copy lands in one ring slot**: the copy of a worker site on the ready barrier
of slot `s` of its CTA writes only bytes of that CTA's slot `s`. The counter is below `2^31`,
so the tile is slot `counter % 3` rather than the signed remainders the footprint alone
allows. -/
public theorem copy_dest {Q L m X g k pc addr sp} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X)
    (he : X.get (g,k)=some ⟨pc,.tensorIssue addr sp⟩)
    (site : pc ∈ [2389,2391,2394,2396,2404,2406,2410,2412]) :
    ∃ s : Fin 3, sp.mbar=Iface.kvReadyLoc L (g/L.block) s ∧
      ∀ {x y z l}, TensorCopy.writeLoc sp x y z=some l →
        l.cta=g/L.block ∧ Iface.InSlot L s.val l.addr ∧
        L.sharedBase+32768*s.val+Iface.copyOff pc ≤ l.addr ∧
        l.addr < L.sharedBase+32768*s.val+Iface.copyOff pc+8192 := by
  have warp := copy_warp hp hX hf he site
  have range : 2344<pc ∧ pc<2422 := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at site
    omega
  obtain ⟨R,⟨s,i,n,a,b⟩,t,ins,o,hat,hpc,hc,fire,hr,-,-,h1949⟩ :=
    Common.RoleView.loader_event_view hp hX hf warp he (by simp) range.1 range.2
  change pc=s.pc at hpc
  obtain ⟨p,half,rfl⟩ := copy_site s (hpc ▸ site)
  have lim := Lib.iter_range hp (V5.Frame.lt_of_get hX he)
  have h5 : Ref.Loader.bits i = bits i := bits_counter5 hr (by rfl)
  have small : (bits i).toNat<2^31 :=
    ref_counter_lt hr (by rfl) lim
  have hit := copy_slot5 hp (by rw [h5]; exact small) h1949 hat hc fire rfl
  have foot := copy_footprint hp h1949 hat hc fire rfl
  simp only [h5] at hit foot
  obtain ⟨_,hmbar,_⟩ := hit
  obtain ⟨_,_,slot,_⟩ := foot
  have off : boxOffset p half = Iface.copyOff (Site.copy p half).pc := by
    fin_cases p <;> cases half <;> rfl
  refine ⟨⟨(bits i).toNat%3,by omega⟩,hmbar,fun byte => ?_⟩
  obtain ⟨cta,inslot,lo,hi⟩ := slot small byte
  rw [off, ← hpc] at lo hi
  exact ⟨cta,inslot,lo,hi⟩

end PTX.Kernels.InklingRelDecode.Proof.Loader.Export

end

/-! ## Loader.Export.CopyFoot -/

section

namespace PTX.Kernels.InklingRelDecode.Proof.Loader.Export
open PTX PTX.Proof

private def packetPcs : List Nat := [2389,2391,2394,2396,2404,2406,2410,2412]

private theorem packet_CopyFoot (s : Loader.Site) :
    s.pc ∈ packetPcs → ∃ p half, s=.copy p half := by
  cases s <;> first | exact fun _ => ⟨_,_,rfl⟩ |
    (repeat' first | decide +kernel | (rename_i j; revert j))

/-- Every destination byte from the worker's eight tensor loads misses both
shared publications, including in executions with arbitrary dispatch and count reads. -/
public theorem copy_map {Q L m X g k pc addr sp} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X)
    (he : X.get (g,k)=some ⟨pc,.tensorIssue addr sp⟩)
    (site : pc ∈ [2389,2391,2394,2396,2404,2406,2410,2412]) :
    (⟨sp.outer,sp.descriptor⟩ : (n : Nat) × TensorDescriptor.Descriptor n) =
      ⟨1,mapKv Q.kvBase Q.slotStride Q.rows Q.kvClass⟩ ∧
    ∀ {x y z l}, TensorCopy.writeLoc sp x y z=some l →
    l.addr<L.sharedBase+196608 ∨ L.sharedBase+213340≤l.addr := by
  have range : 2344<pc ∧ pc<2422 := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at site
    omega
  obtain ⟨R, ⟨s, i, n, a, b⟩, t, ins, o, ht, ep, hc, fire, h1949⟩ :=
    Common.RoleView.loader_fired_no_follow hp hX he (by simp) range.1 range.2
  change pc = s.pc at ep
  obtain ⟨p, half, rfl⟩ := packet_CopyFoot s (ep ▸ site)
  obtain ⟨desc, foot, _⟩ := copy_footprint hp h1949 ht hc fire rfl
  exact ⟨desc, foot⟩

public theorem copy_byte {Q L m X g k pc addr sp x y z l} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X)
    (he : X.get (g,k)=some ⟨pc,.tensorIssue addr sp⟩)
    (site : pc ∈ [2389,2391,2394,2396,2404,2406,2410,2412])
    (byte : TensorCopy.writeLoc sp x y z=some l) :
    l.addr<L.sharedBase+196608 ∨ L.sharedBase+213340≤l.addr :=
  (copy_map hp hX he site).2 byte

end PTX.Kernels.InklingRelDecode.Proof.Loader.Export

end

/-! ## Loader.Export.Count -/

section

namespace PTX.Kernels.InklingRelDecode.Proof.Loader.Export
open PTX PTX.Proof

variable {Q : Params} {L : Launch} {m : Mem0} {X : Execution} {g k pc : Nat} {e : Event}

private def packet_Count (s : Site) : Prop := s = .arrive ∨ ∃ p half, s = .copy p half

private theorem packet_pc (s : Site) :
    s.pc ∈ [2378,2389,2391,2394,2396,2404,2406,2410,2412] → packet_Count s := by
  cases s with
  | arrive => exact fun _ => .inl rfl
  | copy p half => exact fun _ => .inr ⟨p,half,rfl⟩
  | page b => cases b <;> exact fun h => absurd h (by decide)
  | warpBar p | elect p => fin_cases p <;> exact fun h => absurd h (by decide)
  | _ => exact fun h => absurd h (by decide)

/-- The arrival and every issued packet use the slot of the last successful poll.
The transfer size counts bytes of the full descriptor box. -/
public theorem packet_credit (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (hf : Follow Q L X) (hw : g % L.block / 32 = 6) (he : X.get (g,k) = some e)
    (hpc : e.pc ∈ [2378,2389,2391,2394,2396,2404,2406,2410,2412])
    (hkind : (∃ obj tx n rel sc, e.kind = .arrive obj tx n rel sc) ∨
      (∃ addr sp, e.kind = .tensorIssue addr sp)) :
    let n := V5.pollRound 2374 ((X.tr g).take k)
    let j := Iface.preloadCount Q L (g / L.block) + n - 1
    let obj := Iface.kvReadyLoc L (g / L.block) ⟨j % 3, by omega⟩
    0 < n ∧ ((e.pc = 2378 ∧ e.kind = .arrive obj 65536 1 true .cta) ∨
      ∃ sp, e.kind = .tensorIssue Q.kvMap sp ∧ sp.mbar = obj ∧
        TensorTransfer.bytes sp.descriptor = 8192) := by
  have hnu : ∀ f, e.kind ≠ .ub f := by
    rcases hkind with ⟨_,_,_,_,_,he⟩ | ⟨_,_,he⟩ <;> simp [he]
  have hb : ∀ r ∈ [2378,2389,2391,2394,2396,2404,2406,2410,2412], 2344 < r ∧ r < 2422 := by
    decide
  obtain ⟨R,⟨s,i,n,a,b⟩,t,ins,o,hat,hp',hc,fire,hr,hcount,-,h1949⟩ :=
    Common.RoleView.loader_event_view hp hX hf hw he hnu (hb _ hpc).1 (hb _ hpc).2
  change e.pc = s.pc at hp'
  have hpack := packet_pc s (hp' ▸ hpc)
  have hin : s.inLoop := by rcases hpack with rfl | ⟨p,u,rfl⟩ <;> rfl
  have h5 : Ref.Loader.bits i = bits i := bits_counter5 hr hin
  obtain ⟨j,hlo,hhi,rfl,_⟩ := ref_loop hr hin
  have hn := Lib.iter_range hp (V5.Frame.lt_of_get hX he)
  change Lib.blocksOf Q L (g / L.block) < 2^31 at hn
  have hj : (bits (V5.Core.b32 j)).toNat = j := by
    rw [bits_b32 (by omega), BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hround : V5.pollRound 2374 ((X.tr g).take k) =
      j - Iface.preloadCount Q L (g / L.block) + 1 := by
    rcases hpack with rfl | ⟨p,u,rfl⟩ <;> simpa only [polls, hj] using hcount
  dsimp only
  have hj' : Iface.preloadCount Q L (g / L.block) +
    V5.pollRound 2374 ((X.tr g).take k) - 1 = j := by
    omega
  refine ⟨by omega, ?_⟩
  simp only [Iface.kvReadyLoc, Iface.kvReady, hj']
  rcases hpack with rfl | ⟨p,u,rfl⟩
  · left
    refine ⟨hp', ?_⟩
    have hit := arrive_slot5 hp (by rw [h5, hj]; omega) hat hc fire
    simp only [h5] at hit
    simpa only [Iface.kvReadyLoc, Iface.kvReady, hj] using hit
  · rcases hkind with ⟨l,tx,c,rel,sc,h⟩ | ⟨addr,sp,h⟩
    · exfalso
      have hcode := copy_instr p u
      obtain ⟨guard,dst,coords,hins⟩ := hcode
      obtain rfl := Option.some.inj (hc.symm.trans hins)
      have hz : V5.EventInClass .tensorIssue e.kind := V5.fires_eventClass fire
      simp [h, V5.EventInClass] at hz
    · have hit := copy_slot5 hp (by rw [h5, hj]; omega) h1949 hat hc fire h
      simp only [h5] at hit
      obtain ⟨rfl, hobj, hbytes⟩ := hit
      exact .inr ⟨sp,h,by simpa only [Iface.kvReadyLoc, Iface.kvReady, hj] using hobj,hbytes⟩

end PTX.Kernels.InklingRelDecode.Proof.Loader.Export

end

/-! ## Loader.Export.Election -/

section

namespace PTX.Kernels.InklingRelDecode.Proof.Loader.Export
open PTX

private def sites_Election := [2389,2391,2394,2396,2404,2406,2410,2412]

private theorem won_site (s : Site) (h : s.pc ∈ sites_Election) : s.won = true := by
  cases s <;> first | rfl | exact absurd h (by decide) |
    (rename_i p; fin_cases p <;> exact absurd h (by decide))

/-- Every ordinary event at a winning Loader instruction has a prior election of its lane. -/
public theorem elected {Q L m X g k e} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X)
    (he : X.get (g,k) = some e) (hu : ∀ f, e.kind ≠ .ub f)
    (pc : e.pc ∈ [2389,2391,2394,2396,2404,2406,2410,2412]) :
    Elected ((X.tr g).take k) (laneOf L g) := by
  have range : ∀ pc ∈ sites_Election, 2344 < pc ∧ pc < 2422 := by decide
  exact Common.RoleView.loader_elected_view hp hX hf he hu (range _ pc).1 (range _ pc).2
    (fun s h => won_site s (h ▸ pc)) predecessor_won

end PTX.Kernels.InklingRelDecode.Proof.Loader.Export

end

/-! ## Loader.Export.Mbar -/

section

public section
namespace PTX.Kernels.InklingRelDecode.Proof.Loader.Export
open PTX

/-- Every observed loader arrival supplies the full eight-copy byte credit at CTA scope. -/
theorem arriveCredit {Q : Params} {L : Launch} {mem0 : Mem0} {X : Execution}
    {g k tx count : Nat} {obj : Loc} {release : Bool} {scope : MbarScope}
    (_hp : Pre Q L mem0) (hX : Consistent L kernel Assumptions.all mem0 X)
    (_hf : Follow Q L X) (_hw : g % L.block / 32 = 6)
    (he : X.get (g,k) = some ⟨2378, .arrive obj tx count release scope⟩) :
    tx = 65536 ∧ count = 1 ∧ release = true ∧ scope = .cta := by
  obtain ⟨_, bad⟩ | ⟨t, ins, o, _, hc, fire⟩ := V5.Core.get_source hX he
  · contradiction
  obtain rfl := Option.some.inj (hc.symm.trans (code_at% 2378))
  cases hm : mbarLoc L g t 580 0 with
  | error f =>
    change Fires 2378 (eventTmpl _ L g t (.mbarArrive 580 0 (.imm 65536) (.imm 1)
      false true .cta none)) _ o at fire
    simp [eventTmpl, tmaTmpl, hm, widenMbarScope, ofExec, Fires, bind, Except.bind] at fire
  | ok m =>
    have hk := Export.V5Ops.fires_arrive_exact (by rfl) hm (by rfl) (by rfl) fire
    obtain ⟨_, ht, hn, hr, hs⟩ := Kind.arrive.inj hk
    exact ⟨ht, hn, hr, hs⟩

private theorem barrier_pc (s : Site) :
    (s.pc = 2374 → s = .poll) ∧ (s.pc = 2378 → s = .arrive) := by
  cases s <;> first | decide | (rename_i p; fin_cases p <;> decide) |
    (rename_i p b; fin_cases p <;> cases b <;> decide)

variable {Q : Params} {L : Launch} {m : Mem0} {X : Execution} {g k : Nat}

/-- The first empty poll starts at the first block that the prologue did not preload.
Each subsequent successful poll advances the slot and every third poll toggles the parity. -/
theorem poll (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (hf : Follow Q L X) (hw : g % L.block / 32 = 6) {l : Loc} {q : Nat} {ok acq : Bool}
    {sc : MbarScope} (he : Occurs L X g k ⟨2374, .wait l q ok acq sc⟩) :
    let j := Iface.preloadCount Q L (g / L.block) + V5.pollRound 2374 ((X.tr g).take k)
    l = ⟨.shared, g / L.block, L.sharedBase + Iface.kvEmpty ⟨j % 3, by omega⟩⟩ ∧
      q = 1 - j / 3 % 2 ∧ acq = true ∧ sc = .cta := by
  obtain ⟨R,⟨s,i,n,a,b⟩,t,ins,o,hat,hpc,hc,fire,hr,hcount,_⟩ :=
    Common.RoleView.loader_occ_view hp hX hf hw he (fun _ => nofun) (by change 2344 < 2374; decide)
      (by change 2374 < 2422; decide)
  obtain rfl := (barrier_pc s).1 hpc.symm
  have hn := Lib.iter_range hp (he.lt hX)
  have h5 : Ref.Loader.bits i = bits i := bits_counter5 hr (by rfl)
  obtain ⟨j,hlo,hhi,rfl,_⟩ := (ref_loop hr (by rfl))
  change j < Lib.blocksOf Q L (g / L.block) at hhi
  change Lib.blocksOf Q L (g / L.block) < 2^31 at hn
  have hj : (bits (V5.Core.b32 j)).toNat = j := by
    rw [bits_b32 (by omega), BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hit := poll_slot5 hp (by rw [h5, hj]; omega) hat hc fire
  simp only [h5] at hit
  obtain ⟨_,hk⟩ := hit
  obtain ⟨hl,hq,_,ha,hsc⟩ := Kind.wait.inj hk
  change V5.pollRound 2374 _ = (bits (V5.Core.b32 j)).toNat - _ at hcount
  simp only [Iface.kvEmpty, hj] at hcount hl hq
  dsimp only
  simp only [Iface.kvEmpty, hcount, Nat.add_sub_of_le hlo]
  exact ⟨hl,hq,ha,hsc⟩

end PTX.Kernels.InklingRelDecode.Proof.Loader.Export

end
end

/-! ## Loader.Export.PacketIndex -/

section

namespace PTX.Kernels.InklingRelDecode.Proof.Loader.Export
open PTX PTX.V5.Frame PTX.Kernels.InklingRelDecode.Proof.Frame5 PTX.Proof

private def sites_PacketIndex := [2378,2389,2391,2394,2396,2404,2406,2410,2412]

private def position (pc : Nat) := [2,6,7,10,11,15,16,19,20][sites_PacketIndex.idxOf pc]!

private theorem site_info (s : Site) (h : s.pc ∈ sites_PacketIndex) :
    (s=.arrive ∨ ∃ p b, s=.copy p b) ∧ s.position=position s.pc := by
  cases s <;> first
    | exact False.elim ((by decide : ¬ _ ∈ sites_PacketIndex) h)
    | exact ⟨.inl rfl,rfl⟩
    | (rename_i p b; exact ⟨.inr ⟨p,b,rfl⟩,by fin_cases p <;> cases b <;> rfl⟩)
    | (rename_i p; fin_cases p <;> contradiction)

/-- Only lane zero of the loader warp announces a packet. -/
public theorem announce_lane {Q L m X g k obj tx n rel sc} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X)
    (warp : g%L.block/32=6) (he : X.get (g,k)=some ⟨2378,.arrive obj tx n rel sc⟩) :
    laneOf L g=0 :=
  (Common.RoleView.loader_packet_visit hp hX hf warp he (by simp)
    (by decide : 2344 < 2378) (by decide : 2378 < 2422)
    (fun s h => (site_info s (h ▸ (by decide : 2378 ∈ sites_PacketIndex))).1)).1 rfl

/-- One event per packet site and successful poll ordinal, including on partial traces. -/
public theorem packet_unique {Q L m X g j k e v} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X) (words : RoleBytes L X)
    (warp : g%L.block/32=6) (first : X.get (g,j)=some e) (last : X.get (g,k)=some v)
    (pc : e.pc ∈ [2378,2389,2391,2394,2396,2404,2406,2410,2412]) (same : e.pc=v.pc)
    (nu : ∀ f, e.kind≠.ub f) (nv : ∀ f, v.kind≠.ub f) (ec : e.counts) (vc : v.counts)
    (ord : V5.pollRound 2374 ((X.tr g).take j)=V5.pollRound 2374 ((X.tr g).take k)) : j=k := by
  have bound : ∀ p ∈ sites_PacketIndex, 2344 < p ∧ p < 2422 := by decide
  obtain ⟨_, d1, h1, hpc1, hd1, hc1, hl1⟩ :=
    Common.RoleView.loader_packet_visit hp hX hf warp first nu
      (bound _ pc).1 (bound _ pc).2 (fun s h => (site_info s (h ▸ pc)).1)
  obtain ⟨_, d2, h2, hpc2, hd2, hc2, hl2⟩ :=
    Common.RoleView.loader_packet_visit hp hX hf warp last nv
      (bound _ (same ▸ pc)).1 (bound _ (same ▸ pc)).2
      (fun s h => (site_info s (h ▸ same ▸ pc)).1)
  have hpos1 := (site_info d1.site (hpc1 ▸ pc)).2
  have hpos2 := (site_info d2.site (hpc2 ▸ same ▸ pc)).2
  exact Common.RoleView.loader_unique_by_rank hp hX hf words first last ec vc h1 h2 hd1 hd2
    (by rw [hc1, hc2, hl1, hl2, ord]) (by rw [hpos1, hpos2, ← hpc1, ← hpc2, same])

end PTX.Kernels.InklingRelDecode.Proof.Loader.Export

end

/-! ## Loader.Export.PageAddress -/

section

namespace PTX.Kernels.InklingRelDecode.Proof.Loader.Export
open PTX PTX.Proof Word32

/-- A block-table load of the loader reads input bytes. -/
public theorem page_address {Q L m X g k pc a bs} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X)
    (warp : g % L.block / 32 = 6) (he : Occurs L X g k ⟨pc,.rd a bs⟩)
    (site : pc = 2382 ∨ pc = 2399) : Iface.InputAcc Q a := by
  have hg := he.lt hX
  obtain ⟨R,d,t,ins,o,hat,hpc,hc,fire,hr,_⟩ :=
    Common.RoleView.loader_occ_view hp hX hf warp he
      (by simp) (by change 2344 < pc; omega) (by change pc < 2422; omega)
  change pc = d.site.pc at hpc
  subst hpc
  obtain ⟨-, s, -, -, -, hs, rfl⟩ := page_acc5 hp hg hat hc fire rfl hr site
  have hz := (Lib.coordinate_bounds hp hg).2.2
  have hb := hp.bRange
  refine ⟨rfl, rfl, fun j hj => ?_⟩
  right; right; right; right; right
  refine ⟨_, hz, s, hs, j, hj, ?_⟩
  rw [Nat.mul_comm Q.strideBt]
  rfl

end PTX.Kernels.InklingRelDecode.Proof.Loader.Export

end

/-! ## Loader.Export.Producer -/

section

namespace PTX.Kernels.InklingRelDecode.Proof.Loader.Export
open PTX PTX.V5.Progress PTX.V5.Frame PTX.Kernels.InklingRelDecode.Proof.Frame5

/-- A packet instruction in block r. The number of completed polls identifies
the block even when two different blocks reuse the same ready object. -/
@[expose] public def Issued (Q : Params) (L : Launch) (X : Execution) (g pc r : Nat)
    (kind : Event → Prop) := ∃ k e, X.get (g,k)=some e ∧ e.pc=pc ∧ kind e ∧
      V5.pollRound 2374 ((X.tr g).take k)=r-Iface.preloadCount Q L (g/L.block)+1

private def kind (op : Issue) (Q : Params) (L : Launch) (g r : Nat) (e : Event) : Prop :=
  let obj := Iface.kvReadyLoc L (g/L.block) ⟨r%3,by omega⟩
  match op with
  | .arrival => e.kind=.arrive obj 65536 1 true .cta
  | .copy .. => ∃ sp, e.kind=.tensorIssue Q.kvMap sp ∧ sp.mbar=obj ∧
      TensorTransfer.bytes sp.descriptor=8192

private theorem issue {Q L m X g d k e r} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X)
    (he : X.get (g,k)=some e) (hs : Common.RoleView.AtLoader Q L X g k d)
    (nu : ∀ f, e.kind≠.ub f) (op : Issue) (site : d.site=op.site)
    (atBlock : (bits d.counter).toNat=r) (lim : r<2^31) :
    Issued Q L X g op.site.pc r (kind op Q L g r) := by
  obtain ⟨p, ref, hc', R, t, ins, o, hat, hc, fire, h1949⟩ :=
    Common.RoleView.atLoader_fired_info hp hX hf he hs nu
  rw [site] at p
  obtain ⟨s,i,v,a,b⟩ := d
  change s=op.site at site
  subst s
  have h5 : Ref.Loader.bits i = bits i :=
    bits_counter5 ref (by cases op <;> rfl)
  refine ⟨k,e,he,p,?_,?_⟩
  · cases op with
    | arrival =>
      have hit := arrive_slot5 hp (h5 ▸ atBlock ▸ lim) hat hc fire
      simpa only [kind,h5,←atBlock] using hit
    | copy z half =>
      obtain ⟨guard,dst,coords,code⟩ := copy_instr z half
      obtain rfl := Option.some.inj (hc.symm.trans code)
      have live : ∃ t, o=some t := by
        cases o with
        | some u => exact ⟨_,rfl⟩
        | none =>
          rcases V5.fires_none_ends fire with ⟨f,h⟩|exit
          · exact (nu f h).elim
          · have ret := Lib.ret_pc' code fire exit
            have no : ∀ p b, (Site.copy p b).pc ∉ Lib.retPcs := by decide
            exact (no z half ret).elim
      obtain ⟨u,rfl⟩ := live
      obtain ⟨addr,sp,ev,_,_⟩ := Export.V5Ops.fires_cpTensor_issue fire
      have kd := congrArg Event.kind ev
      obtain ⟨rfl,bar,bytes⟩ := copy_slot5 hp (h5 ▸ atBlock ▸ lim) h1949 hat code fire kd
      exact ⟨sp,kd,by simpa only [h5,←atBlock] using bar,bytes⟩
  · cases op <;> exact atBlock ▸ hc'

private theorem short {Q L m X g r} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X)
    (words : RoleBytes L X) (hu : NoUbOutside L X) (hg : g<L.threads) (warp : g%L.block/32=6)
    (lo : Iface.preloadCount Q L (g/L.block)≤r) (hi : r<Lib.blocksOf Q L (g/L.block))
    (op : Issue) (owns : ∀ e ∈ X.tr g, op.producer L g e)
    (missing : ¬Issued Q L X g op.site.pc r (kind op Q L g r)) :
    threadTime (scheduleV Q L) X g≤op.slot r ∧ ∀ k p, X.get (g,k)≠some ⟨p,.exit⟩ := by
  have size := Lib.blocksOf_lt hp hg
  apply Common.RoleView.loader_deadline_view hp hX hf words hu hg warp
    (by unfold Issue.slot slotTime Lib.Slots.frame; omega) (op.before r) trivial
    (fun _ => Issue.early)
  intro d k e he nu old hs ref
  refine ⟨fun eq => ?_, fun dn step => ?_⟩
  · obtain ⟨site, pos⟩ := Issue.at_slot old eq
    exact missing (issue hp hX hf he hs nu op site pos (by omega))
  · have next := Issue.before_next step ref size lo hi old (owns e (List.mem_of_getElem? he))
      (fun site pos => missing (issue hp hX hf he hs nu op site pos (by omega)))
    exact ⟨next, by obtain ⟨s, i, v, a, b⟩ := dn; rintro rfl; exact next⟩

/-- A missing recurrent arrival bounds the producer's clock without a next event.
A producer that has exited issued the arrival in every assigned block. -/
public theorem arrival_short {Q L m X g r} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X)
    (words : RoleBytes L X) (hu : NoUbOutside L X) (hg : g<L.threads) (warp : g%L.block/32=6)
    (lane : laneOf L g=0) (lo : Iface.preloadCount Q L (g/L.block)≤r)
    (hi : r<Lib.blocksOf Q L (g/L.block))
    (missing : ¬Issued Q L X g 2378 r fun e =>
      e.kind=.arrive (Iface.kvReadyLoc L (g/L.block) ⟨r%3,by omega⟩) 65536 1 true .cta) :
    threadTime (scheduleV Q L) X g≤Lib.Slots.readyArrival r ∧
      ∀ k pc, X.get (g,k)≠some ⟨pc,.exit⟩ :=
  short hp hX hf words hu hg warp lo hi .arrival (fun _ _ => lane) missing

/-- The winning loader owes both copies of each of four pairs per assigned block. -/
public theorem copy_short {Q L m X g r} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X)
    (words : RoleBytes L X) (hu : NoUbOutside L X) (hg : g<L.threads) (warp : g%L.block/32=6)
    (wins : ElectLead L g (X.tr g)) (lo : Iface.preloadCount Q L (g/L.block)≤r)
    (hi : r<Lib.blocksOf Q L (g/L.block)) (p : Fin 4) (b : Bool)
    (missing : ¬Issued Q L X g ([2389,2394,2404,2410][p.val]! + (if b then 2 else 0)) r
      fun e => ∃ sp, e.kind=.tensorIssue Q.kvMap sp ∧
        sp.mbar=Iface.kvReadyLoc L (g/L.block) ⟨r%3,by omega⟩ ∧
        TensorTransfer.bytes sp.descriptor=8192) :
    threadTime (scheduleV Q L) X g≤Lib.Slots.readyCopy r p b ∧
      ∀ k pc, X.get (g,k)≠some ⟨pc,.exit⟩ := by
  have bound := short hp hX hf words hu hg warp lo hi (.copy p b)
    (fun e mem mask inst lead kd => (wins e mem mask inst lead kd).symm) missing
  have eq : (Issue.copy p b).slot r=Lib.Slots.readyCopy r p b := by
    rfl
  exact ⟨eq ▸ bound.1,bound.2⟩

end PTX.Kernels.InklingRelDecode.Proof.Loader.Export

end

/-! ## Loader.Export.Time -/

section

namespace PTX.Kernels.InklingRelDecode.Proof.Loader.Export
open PTX PTX.V5.Progress

/-- Each next empty wait is for a recurrent block that the loader still owes.
The bound is strict even when the preload exhausts the assigned split. -/
public theorem empty_wait_time {Q L m X g l q ok ac sc} (hp : Pre Q L m) (hf : Follow Q L X)
    (hn : NextEv L kernel Assumptions.all m X g ⟨2374,.wait l q ok ac sc⟩) :
    let block := Iface.preloadCount Q L (g/L.block) + V5.pollRound 2374 (X.tr g)
    block < Lib.blocksOf Q L (g/L.block) ∧
      threadTime (scheduleV Q L) X g = Lib.Slots.emptyWait block :=
  Common.RoleView.loader_next_empty_wait hp hf hn

end PTX.Kernels.InklingRelDecode.Proof.Loader.Export

end

/-! ## Loader.Export.CopyOrigin -/

section

namespace PTX.Kernels.InklingRelDecode.Proof.Loader.Export
open PTX PTX.Proof Word32

/-- The coordinate registers of the eight copies: the column of the half tile and the row of the
page word. -/
private theorem shape (p : Fin 4) (half : Bool) :
    ∃ guard dst rc rr, kernel.code[(Site.copy p half).pc]? = some ⟨guard,
      .cpTensor false false dst 0 (.reg 1949) [.reg rc, .reg rr] 580 0 none .tile none⟩ ∧
      rc = [583, 586, 588, 590].getD (2 * (p.val % 2) + half.toNat) 0 ∧
      ((rr = 584 ∧ p.val < 2) ∨ (rr = 593 ∧ ¬ p.val < 2)) := by
  fin_cases p <;> cases half
  · exact ⟨_, _, _, _, (code_at% 2389), by simp, by simp⟩
  · exact ⟨_, _, _, _, (code_at% 2391), by simp, by simp⟩
  · exact ⟨_, _, _, _, (code_at% 2394), by simp, by simp⟩
  · exact ⟨_, _, _, _, (code_at% 2396), by simp, by simp⟩
  · exact ⟨_, _, _, _, (code_at% 2404), by simp, by simp⟩
  · exact ⟨_, _, _, _, (code_at% 2406), by simp, by simp⟩
  · exact ⟨_, _, _, _, (code_at% 2410), by simp, by simp⟩
  · exact ⟨_, _, _, _, (code_at% 2412), by simp, by simp⟩

private theorem col_value {Q L m g} (hp : Pre Q L m) (hg : g < L.threads) {d : D}
    {t : TState} (hl : Ref.Loader.LoopRegs Q L g d t) {rc c : Nat} (hc : c < 4)
    (hrc : rc = [583, 586, 588, 590].getD c 0) :
    t.regs rc = some (V5.Core.b32 ((L.ctaidOf (g / L.block)).get .y * Q.headCols + 64 * c)) := by
  obtain ⟨-, hy, -⟩ := Lib.coordinate_bounds hp hg
  have hc := hp.kvCols _ hy
  have hc1 := hp.kvCols 1 (by unfold kvHeads; omega)
  have hs := hp.slotStrideRange
  unfold headDim at hc hc1
  unfold kvHeads at hy
  have hmul : Ref.Loader.colW Q L g = W ((L.ctaidOf (g / L.block)).get .y * Q.headCols) := by
    change mul32 (W (Q.headCols % 2 ^ 32)) (r32 (W ((L.ctaidOf (g / L.block)).get .y))) = _
    rw [r32_W (by omega), Nat.mul_comm _ Q.headCols, Nat.mod_eq_of_lt (by omega)]
    exact mul32_W (by omega) (by omega) (by rw [Nat.mul_comm]; omega)
  have hadd (k : Nat) (hk : k < 2 ^ 31)
      (h : (L.ctaidOf (g / L.block)).get .y * Q.headCols + k < 2 ^ 32) :
      Ref.Loader.addW (Ref.Loader.colW Q L g) (Ref.Loader.imm k) =
        W ((L.ctaidOf (g / L.block)).get .y * Q.headCols + k) := by
    simp only [Ref.Loader.addW, Ref.Loader.imm, V5.Core.truncBits_idem]
    rw [hmul]
    exact addi_W hk h
  obtain ⟨-, -, -, -, -, -, -, -, -, -, h0, h1, h2, h3⟩ := hl
  interval_cases c <;> simp only [List.getD_cons_zero, List.getD_cons_succ] at hrc <;> subst hrc
  · rw [show Ref.Loader.rCol = 583 by kernel_rfl] at h0
    rw [h0]
    change some (Value.bits 32 (Ref.Loader.colW Q L g)) = _
    rw [hmul]
    rfl
  · rw [show Ref.Loader.rCol64 = 586 by kernel_rfl] at h1
    rw [h1]
    change some (Value.bits 32 (Ref.Loader.addW _ (Ref.Loader.imm (64 : Nat)))) = _
    rw [hadd 64 (by omega) (by omega)]
    rfl
  · rw [show Ref.Loader.rCol128 = 588 by kernel_rfl] at h2
    rw [h2]
    change some (Value.bits 32 (Ref.Loader.addW _ (Ref.Loader.imm (128 : Nat)))) = _
    rw [hadd 128 (by omega) (by omega)]
    rfl
  · rw [show Ref.Loader.rCol192 = 590 by kernel_rfl] at h3
    rw [h3]
    change some (Value.bits 32 (Ref.Loader.addW _ (Ref.Loader.imm (192 : Nat)))) = _
    rw [hadd 192 (by omega) (by omega)]
    rfl

private theorem row_value {Q L m g} (hp : Pre Q L m) (hg : g < L.threads) {p : Fin 4}
    {half : Bool} {i n a b : Value} {t : TState}
    (hpr : Ref.Loader.PairRegs Q L g ⟨.copy p half, i, n, a, b⟩ p t) {rr : Nat}
    (hrr : (rr = 584 ∧ p.val < 2 ∧ Lib.PageAt Q ((L.ctaidOf (g / L.block)).get .z)
        ((L.ctaidOf (g / L.block)).get .x) 0 i a) ∨
      (rr = 593 ∧ ¬ p.val < 2 ∧ Lib.PageAt Q ((L.ctaidOf (g / L.block)).get .z)
        ((L.ctaidOf (g / L.block)).get .x) 1 i b)) :
    ∃ j s, i = V5.Core.b32 j ∧ j < 2 ^ 31 ∧
      s = 2 * (Q.splits * j + (L.ctaidOf (g / L.block)).get .x) +
        (if rr = 584 then 0 else 1) ∧ s < 2 * Q.blocks ((L.ctaidOf (g / L.block)).get .z) ∧
      t.regs rr = some (V5.Core.b32 (Q.page ((L.ctaidOf (g / L.block)).get .z) s * Q.pageRows +
          (L.ctaidOf (g / L.block)).get .y * Q.headRows)) := by
  obtain ⟨-, hy, hz⟩ := Lib.coordinate_bounds hp hg
  obtain ⟨-, -, -, hpr', hhr, -⟩ := hp.scalarsRange
  have hpos := hp.pageRowsPos
  have hr := hp.rowsRange
  have hmul : ∀ (s : Nat) (hs : s < 2 * Q.blocks ((L.ctaidOf (g / L.block)).get .z)),
      Ref.Loader.pageRowW Q L g
        (Ref.Loader.bits (V5.Core.b32 (Q.page ((L.ctaidOf (g / L.block)).get .z)
        s))) =
      W (Q.page ((L.ctaidOf (g / L.block)).get .z) s * Q.pageRows +
        (L.ctaidOf (g / L.block)).get .y * Q.headRows) := by
    intro s hs
    have hin := hp.slabInside _ hz s hs _ hy
    have hpg := Nat.le_mul_of_pos_right (Q.page ((L.ctaidOf (g / L.block)).get .z) s) hpos
    unfold kvHeads at hy
    rw [bits5_b32 (by omega)]
    change mad32 (W _) (W (Q.pageRows % 2 ^ 32))
      (mul32 (W (Q.headRows % 2 ^ 32)) (r32 (W ((L.ctaidOf (g / L.block)).get .y)))) = _
    rw [r32_W (by omega), Nat.mod_eq_of_lt (show Q.pageRows < 2 ^ 32 by omega),
      Nat.mod_eq_of_lt (show Q.headRows < 2 ^ 32 by omega),
      mul32_W (by omega) (by omega) (by rw [Nat.mul_comm]; omega)]
    rw [mad32_W (by omega) (by omega) (by rw [Nat.mul_comm Q.headRows]; omega),
      Nat.mul_comm Q.headRows]
  unfold Ref.Loader.PairRegs at hpr
  rcases hrr with ⟨rfl, hp2, j, hj, hjb, hs, rfl⟩ | ⟨rfl, hp2, j, hj, hjb, hs, rfl⟩
  · simp only [hp2, ↓reduceIte] at hpr
    obtain ⟨-, -, h584, -⟩ := hpr
    rw [show Ref.Loader.rRow0 = 584 by kernel_rfl] at h584
    refine ⟨j, _, hj, hjb, rfl, hs, ?_⟩
    rw [h584]
    exact congrArg (fun x => some (Value.bits 32 x)) (hmul _ hs)
  · simp only [hp2, ↓reduceIte] at hpr
    obtain ⟨-, h593, -⟩ := hpr
    rw [show Ref.Loader.rRow1 = 593 by kernel_rfl] at h593
    refine ⟨j, _, hj, hjb, rfl, hs, ?_⟩
    rw [h593]
    exact congrArg (fun x => some (Value.bits 32 x)) (hmul _ hs)

/-- **A loader copy is the copy of a box of the slab its loop counter names**: the block `j` of the
CTA's split is the one the loop has reached, the columns come from the KV head of the CTA and the
half tile of the copy's index, the row from the block-table word of slab `2 (splits j + x) + i / 4`;
the box lands in the slot `j % 3` of the ring. -/
public theorem copy_slab_at {Q L m X g k pc addr sp} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X)
    (he : X.get (g,k) = some ⟨pc,.tensorIssue addr sp⟩)
    (site : pc ∈ [2389,2391,2394,2396,2404,2406,2410,2412]) :
    ∃ j D, j + 1 = V5.pollRound 2374 ((X.tr g).take k) + Iface.preloadCount Q L (g / L.block) ∧
      D = L.sharedBase + 32768 * (j % 3) + Iface.copyOff pc ∧
      2 * (Q.splits * j + (L.ctaidOf (g / L.block)).get .x) + Iface.copyIndex pc / 4 <
        2 * Q.blocks ((L.ctaidOf (g / L.block)).get .z) ∧
      sp = Lib.kvCopySpec Q (g / L.block)
        ((L.ctaidOf (g / L.block)).get .y * Q.headCols + 128 * (Iface.copyIndex pc / 2 % 2) +
          64 * (Iface.copyIndex pc % 2))
        (Q.page ((L.ctaidOf (g / L.block)).get .z)
          (2 * (Q.splits * j + (L.ctaidOf (g / L.block)).get .x) + Iface.copyIndex pc / 4) *
            Q.pageRows + (L.ctaidOf (g / L.block)).get .y * Q.headRows) D sp.mbar := by
  have warp := copy_warp hp hX hf he site
  have range : 2344 < pc ∧ pc < 2422 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at site
    omega
  have hg := V5.Frame.lt_of_get hX he
  obtain ⟨R,⟨s,i,n,a,b⟩,t,ins,o,hat,hpc,hc,fire,hr,hq,pg,h1949⟩ :=
    Common.RoleView.loader_event_view hp hX hf warp he (by simp) range.1 range.2
  change pc = s.pc at hpc
  obtain ⟨p,half,rfl⟩ := copy_site s (hpc ▸ site)
  subst hpc
  have key : Iface.copyIndex (Site.copy p half).pc = 2 * p.val + half.toNat ∧
      Iface.copyOff (Site.copy p half).pc = boxOffset p half := by
    fin_cases p <;> cases half <;> decide +kernel
  obtain ⟨guard,dst,rc,rr,hop,hrc,hrr⟩ := shape p half
  obtain rfl := Option.some.inj (hc.symm.trans hop)
  have h5 : Ref.Loader.bits i = bits i := bits_counter5 hr (by rfl)
  have foot := copy_footprint hp h1949 hat hc fire rfl
  simp only [h5] at foot
  obtain ⟨desc,-,-,base⟩ := foot
  have load := Lib.fires_tensor_copy fire rfl
  obtain ⟨-, -, -, -, -, hlr, hpr, -⟩ := hat
  have hc4 : 2 * (p.val % 2) + half.toNat < 4 := by
    have := p.isLt
    cases half <;> simp <;> omega
  have r0 := col_value hp hg hlr hc4 hrc
  obtain ⟨hpa, hpb⟩ := pg
  have hrr' : (rr = 584 ∧ p.val < 2 ∧ Lib.PageAt Q ((L.ctaidOf (g / L.block)).get .z)
        ((L.ctaidOf (g / L.block)).get .x) 0 i a) ∨
      (rr = 593 ∧ ¬ p.val < 2 ∧ Lib.PageAt Q ((L.ctaidOf (g / L.block)).get .z)
        ((L.ctaidOf (g / L.block)).get .x) 1 i b) := by
    rcases hrr with ⟨rfl, h⟩ | ⟨rfl, h⟩
    · exact .inl ⟨rfl, h, hpa (by simp [Site.pages, h])⟩
    · exact .inr ⟨rfl, h, hpb (by simp [Site.pages, h])⟩
  obtain ⟨j', sl, hj', hjb', hsl, hlt, r1⟩ := row_value hp hg hpr hrr'
  have small : (bits i).toNat < 2 ^ 31 := ref_counter_lt hr (by rfl) (Lib.iter_range hp hg)
  obtain ⟨j, hlo, hjh, hcnt, -⟩ := ref_loop hr (by rfl)
  change i = V5.Core.b32 j at hcnt
  have hhi : Lib.blocksOf Q L (g / L.block) < 2 ^ 31 := Lib.iter_range hp hg
  have hjj : j' = j := by
    have e := congrArg bits (hj'.symm.trans hcnt)
    rw [bits_b32 (by omega), bits_b32 (by omega)] at e
    have e2 := congrArg BitVec.toNat e
    simp only [BitVec.toNat_ofNat] at e2
    rwa [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at e2
  rw [hjj] at hsl
  have hrr0 : (if rr = 584 then 0 else 1) = Iface.copyIndex (Site.copy p half).pc / 4 := by
    have := p.isLt
    rcases hrr with ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> rw [key.1] <;> cases half <;> simp at * <;> omega
  rw [hrr0] at hsl
  subst hsl
  have hoff : ∀ p half, boxOffset p half % 1024 = 0 := by decide +kernel
  have := hp.sharedAlignment
  have := hoff p half
  have bnd := Lib.kv_coord_lt hp hg hlt (isV := (2 * (p.val % 2) + half.toNat) / 2)
    (hh := (2 * (p.val % 2) + half.toNat) % 2) (by omega) (by omega)
  obtain ⟨cta, d', hsp⟩ := Lib.kvCopySpec_of_load load desc r0 r1 (by omega) bnd.2.2
  have hb := base small
  rw [hsp] at hb
  obtain ⟨rfl, hd'⟩ : cta = g / L.block ∧ d' = L.sharedBase + 32768 * ((bits i).toNat % 3) +
      boxOffset p half := by simpa [Lib.kvCopySpec] using hb
  have hbj : (bits i).toNat = j := by
    rw [hcnt, bits_b32 (by omega), BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hq' : V5.pollRound 2374 ((X.tr g).take k) = (bits i).toNat - Iface.preloadCount Q L
      (g / L.block) + 1 := hq
  refine ⟨j, d', by omega, by rw [hd', hbj, key.2], hlt, ?_⟩
  refine hsp.trans ?_
  have e : (L.ctaidOf (g / L.block)).get .y * Q.headCols +
      64 * (2 * (p.val % 2) + half.toNat) =
      (L.ctaidOf (g / L.block)).get .y * Q.headCols +
        128 * (Iface.copyIndex (Site.copy p half).pc / 2 % 2) +
        64 * (Iface.copyIndex (Site.copy p half).pc % 2) := by
    rw [key.1]
    cases half <;> simp <;> omega
  rw [e]

/-- **A loader copy is the copy of a box of an existing slab**: the columns come from the KV
head of the CTA and the half tile, the row from the block-table word the loop has read. -/
public theorem copy_slab {Q L m X g k pc addr sp} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X)
    (he : X.get (g,k) = some ⟨pc,.tensorIssue addr sp⟩)
    (site : pc ∈ [2389,2391,2394,2396,2404,2406,2410,2412]) :
    Lib.KvSlab Q (g / L.block) sp := by
  obtain ⟨j, D, -, hD, hl, hsp⟩ := copy_slab_at hp hX hf he site
  have hidx : Iface.copyIndex pc < 8 := Iface.copyIndex_lt site
  have hoff := hp.sharedAlignment
  have hal : Iface.copyOff pc % 1024 = 0 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at site
    rcases site with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  obtain ⟨-, hy, hz⟩ := Lib.coordinate_bounds hp (V5.Frame.lt_of_get hX he)
  exact ⟨D, sp.mbar, _, _, _, Iface.copyIndex pc / 2 % 2, Iface.copyIndex pc % 2, hz, hl, hy,
    by omega, by omega, by omega, hsp⟩

end PTX.Kernels.InklingRelDecode.Proof.Loader.Export

end

/-! ## Loader.Export.CopyCount -/

section

namespace PTX.Kernels.InklingRelDecode.Proof.Loader.Export
open PTX PTX.Proof

variable {Q : Params} {L : Launch} {m : Mem0} {X : Execution} {g k pc : Nat}

/-- The copies a loader thread issued before a copy site: eight per earlier iteration and the
copies of this iteration at earlier sites. -/
private theorem total (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (hf : Follow Q L X) {a sp} (he : X.get (g,k)=some ⟨pc,.tensorIssue a sp⟩)
    (site : pc ∈ Iface.copyPcs) :
    0<V5.pollRound 2374 ((X.tr g).take k) ∧ ((X.tr g).take k).countP Loader.tensorEv =
      8*(V5.pollRound 2374 ((X.tr g).take k)-1) + Iface.copyIndex pc := by
  have nu : ∀ f, (⟨pc,.tensorIssue a sp⟩ : Event).kind ≠ .ub f := by simp
  have range : 2344<pc ∧ pc<2422 := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at site
    omega
  have warp := copy_warp hp hX hf he site
  obtain ⟨d, hd, bal, cop⟩ := Common.RoleView.loader_balance_view hp hX hf warp he nu
    range.1 range.2
  have wins : ElectLead L g ((X.tr g).take k) := by
    intro e he' mask inst ld kd
    obtain ⟨e',mem,mask',inst',kd'⟩ := elected hp hX hf he nu site
    have full := Lib.electLead_of_elected hX (g := g) ⟨e',List.mem_of_mem_take mem,mask',inst',kd'⟩
    exact full e (List.mem_of_mem_take he') mask inst ld kd
  obtain ⟨p,u,hsite⟩ := Loader.site_of_copyPc d.site (hd ▸ site)
  have same : ∀ e ∈ (X.tr g).take k, Common.RoleView.isWinnerEv L g e = isElectEv e := by
    intro e he'
    obtain ⟨q,kd⟩ := e
    cases kd <;> simp only [Common.RoleView.isWinnerEv, isElectEv]
    simp [wins _ he' _ _ _ rfl]
  have idx : Iface.copyIndex pc = 2*p.val + (if u then 1 else 0) := by
    have : pc = (Loader.Site.copy p u).pc := hsite ▸ hd
    subst this
    fin_cases p <;> cases u <;> rfl
  obtain ⟨ho,hq,_⟩ := Loader.copy_place p u
  rw [hsite] at bal cop
  rw [ho] at bal
  rw [hq] at cop
  have hsame : ((X.tr g).take k).countP (Common.RoleView.isWinnerEv L g) =
      ((X.tr g).take k).countP isElectEv :=
    List.countP_congr (fun e he' => by rw [same e he'])
  rw [hsame] at cop
  have hp3 := p.isLt
  cases u <;> simp only [Bool.false_eq_true, ↓reduceIte] at cop idx <;> omega

/-- A copy of a loader thread is at a loader site, ready-barrier slot `(pre + round - 1) % 3`. -/
private theorem facts (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (hf : Follow Q L X) {a sp} (he : X.get (g,k)=some ⟨pc,.tensorIssue a sp⟩)
    (warp : g%L.block/32=6) :
    pc ∈ Iface.copyPcs ∧ 0<V5.pollRound 2374 ((X.tr g).take k) ∧
      ((X.tr g).take k).countP Loader.tensorEv =
        8*(V5.pollRound 2374 ((X.tr g).take k)-1) + Iface.copyIndex pc ∧
      ∃ s : Fin 3, sp.mbar = Iface.kvReadyLoc L (g/L.block) s ∧
        s.val = (Iface.preloadCount Q L (g/L.block) +
          V5.pollRound 2374 ((X.tr g).take k) - 1)%3 := by
  have site : pc ∈ Iface.copyPcs := by
    rcases Lib.tensor_issue_site hX he with pre|wk
    · exfalso
      have range : 27<pc ∧ pc<574 := by
        simp only [Lib.preloadPcs, List.mem_cons, List.not_mem_nil, or_false] at pre
        omega
      exact (Common.RoleView.loader_not_prologue hp hX hf warp he (by simp)
        range.1 range.2).elim
    · exact wk
  obtain ⟨pos,tot⟩ := total hp hX hf he site
  refine ⟨site,pos,tot,?_⟩
  obtain ⟨_,hc⟩ := packet_credit hp hX hf warp he (e := ⟨pc,.tensorIssue a sp⟩)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false] at site ⊢; omega)
    (.inr ⟨a,sp,rfl⟩)
  rcases hc with ⟨_,kd⟩|⟨sp',kd,bar,_⟩
  · simp at kd
  · obtain ⟨-,rfl⟩ := Kind.tensorIssue.inj kd
    exact ⟨_,bar,rfl⟩

/-- Copies to one slot among the first `T` copies, eight per iteration. -/
private def toSlot (pre : Nat) (σ : Fin 3) (T : Nat) : Nat :=
  8 * Iface.ringVisits pre (T/8) σ + if (pre+T/8)%3 = σ.val then T%8 else 0

private theorem toSlot_succ (pre T : Nat) (σ : Fin 3) :
    toSlot pre σ (T+1) = toSlot pre σ T + if (pre+T/8)%3 = σ.val then 1 else 0 := by
  unfold toSlot Iface.ringVisits
  have := σ.isLt
  split_ifs <;> omega

private theorem ready_eq (c : Nat) {s s' : Fin 3} :
    Iface.kvReadyLoc L c s = Iface.kvReadyLoc L c s' ↔ s.val = s'.val := by
  simp only [Iface.kvReadyLoc, Iface.kvReady, Loc.mk.injEq, true_and, Nat.add_left_cancel_iff]
  omega

private theorem prefix_count (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (hf : Follow Q L X) (warp : g%L.block/32=6) (σ : Fin 3) (lim : k < (X.tr g).length) :
    ∀ j ≤ k, ((X.tr g).take j).countP (issuesTo (Iface.kvReadyLoc L (g/L.block) σ)) =
      toSlot (Iface.preloadCount Q L (g/L.block)) σ (((X.tr g).take j).countP Loader.tensorEv) := by
  intro j
  induction j with
  | zero => intro _; simp [toSlot, Iface.ringVisits]
  | succ j ih =>
    intro hj
    have lt : j < (X.tr g).length := by omega
    have prev := ih (by omega)
    rw [List.take_succ_eq_append_getElem lt, List.countP_append, List.countP_append, prev]
    rcases hev : (X.tr g)[j] with ⟨q,kd⟩
    cases kd with
    | tensorIssue a' sp' =>
      have get : X.get (g,j) = some ⟨q,.tensorIssue a' sp'⟩ := by
        rw [← hev]; exact List.getElem?_eq_getElem lt
      obtain ⟨site,pos,tot,s,bar,hs⟩ := facts hp hX hf get warp
      simp only [issuesTo, Loader.tensorEv, List.countP_singleton, bar, decide_eq_true_eq,
        ready_eq, ite_true]
      rw [toSlot_succ]
      have idx := Iface.copyIndex_lt site
      split_ifs <;> omega
    | _ => simp [issuesTo, Loader.tensorEv]

/-- **The loader's copy count**: the issues of a copy site to its ready barrier before it are
eight per earlier iteration that used the slot, plus the earlier sites of its own iteration. -/
public theorem copy_count (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (hf : Follow Q L X) {a sp} (he : X.get (g,k)=some ⟨pc,.tensorIssue a sp⟩)
    (warp : g%L.block/32=6) {σ : Fin 3} (bar : sp.mbar = Iface.kvReadyLoc L (g/L.block) σ) :
    pc ∈ Iface.copyPcs ∧ 0<V5.pollRound 2374 ((X.tr g).take k) ∧
      ((X.tr g).take k).countP (issuesTo sp.mbar) =
        8*Iface.ringVisits (Iface.preloadCount Q L (g/L.block))
          (V5.pollRound 2374 ((X.tr g).take k)-1) σ + Iface.copyIndex pc ∧
      σ.val = (Iface.preloadCount Q L (g/L.block) + V5.pollRound 2374 ((X.tr g).take k) - 1)%3 := by
  obtain ⟨site,pos,tot,s,bar',hs⟩ := facts hp hX hf he warp
  have eq := (ready_eq (L := L) (g/L.block)).mp (bar'.symm.trans bar)
  refine ⟨site,pos,?_,by omega⟩
  rw [bar,prefix_count hp hX hf warp σ (List.getElem?_eq_some_iff.mp he).1 k le_rfl]
  have idx := Iface.copyIndex_lt site
  unfold toSlot
  rw [tot]
  have : (8*(V5.pollRound 2374 ((X.tr g).take k)-1)+Iface.copyIndex pc)/8 =
      V5.pollRound 2374 ((X.tr g).take k)-1 := by omega
  rw [this]
  split_ifs <;> omega

/-- **A copy site's block is below the block count**: the loader's block at its `r`-th poll is
the preloaded count plus `r - 1`. -/
public theorem copy_block (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (hf : Follow Q L X) {a sp} (he : X.get (g,k)=some ⟨pc,.tensorIssue a sp⟩)
    (site : pc ∈ Iface.copyPcs) :
    Iface.preloadCount Q L (g/L.block)+V5.pollRound 2374 ((X.tr g).take k)-1 <
      Lib.blocksOf Q L (g/L.block) := by
  have nu : ∀ f, (⟨pc,.tensorIssue a sp⟩ : Event).kind ≠ .ub f := by simp
  have range : 2344<pc ∧ pc<2422 := by
    simp only [Iface.copyPcs, List.mem_cons,List.not_mem_nil,or_false] at site
    omega
  have warp := copy_warp hp hX hf he site
  obtain ⟨-, d, -, -, -, -, hd, -, -, ref, ord, -⟩ :=
    Common.RoleView.loader_event_view hp hX hf warp he nu range.1 range.2
  have hg := V5.Frame.lt_of_get hX he
  obtain ⟨p,u,hsite⟩ := Loader.site_of_copyPc d.site (hd ▸ site)
  obtain ⟨j,lo,hi,hc,-⟩ := Loader.ref_loop ref (by rw [hsite]; rfl)
  have size := Lib.blocksOf_lt hp hg
  have polls : Loader.polls (Iface.preloadCount Q L (g/L.block)) (Lib.blocksOf Q L (g/L.block)) d =
      (Loader.bits d.counter).toNat - Iface.preloadCount Q L (g/L.block) + 1 := by
    unfold Loader.polls; rw [hsite]
  rw [hc, Loader.bits_b32 (by change j < Lib.blocksOf Q L (g/L.block) at hi; omega),
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by change j < Lib.blocksOf Q L (g/L.block) at hi; omega)]
    at polls
  change j < Lib.blocksOf Q L (g/L.block) at hi
  omega

end PTX.Kernels.InklingRelDecode.Proof.Loader.Export

end

/-! ## Loader.Export.Row -/

section

namespace PTX.Kernels.InklingRelDecode.Proof.Loader.Export
open PTX MbarRow RowCert

private abbrev copies := [2389,2391,2394,2396,2404,2406,2410,2412]

public theorem mbarRow {Q L m X} (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (hf : Follow Q L X) : MbarRow.Loader Q L X := by
  intro g k e l _ he hat hm
  obtain ⟨hw,lo,hi⟩ := hat
  obtain ⟨s,hs,hpc,t,ins,u,ht,_,hop,fire⟩ := region_source loader_sites hX he hm lo hi
  rw [← ht] at fire
  have kinds : ∀ a ∈ MbarRow.loaderSites,
      (a.pc = 2374 ∧ a.shape = .wait (.reg 579)) ∨
      (a.pc = 2378 ∧ a.shape = .arrive (.imm 65536)) ∨
      (a.pc ∈ copies ∧ a.shape = .issue .tile) := by decide
  obtain ⟨pc,kd⟩ := e
  change s.pc = pc at hpc
  rcases kinds s hs with ⟨hs',h⟩ | ⟨hs',h⟩ | ⟨hs',h⟩
  · obtain rfl : pc = 2374 := hpc.symm.trans hs'
    obtain ⟨obj,q,ok,acq,sc,rfl⟩ := emits_wait (h ▸ hop) fire
    obtain rfl : l = obj := hm
    obtain ⟨rfl,rfl,rfl,rfl⟩ := poll hp hX hf hw (.inl he)
    exact .emptyWait rfl rfl ⟨ok,rfl⟩
  · obtain rfl : pc = 2378 := hpc.symm.trans hs'
    obtain ⟨obj,tx,c,rel,sc,rfl⟩ := emits_arrive (h ▸ hop) fire
    obtain rfl : l = obj := hm
    obtain ⟨hn,hh⟩ := packet_credit hp hX hf hw he (List.mem_cons_self) (.inl ⟨_,_,_,_,_,rfl⟩)
    rcases hh with ⟨_,hk⟩ | ⟨_,hk,_⟩
    · obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := Kind.arrive.inj hk
      exact .readyArrive rfl hn rfl rfl
    · cases hk
  · have hcopy : pc ∈ copies := hpc ▸ hs'
    obtain ⟨a,sp,rfl⟩ := emits_issue (h ▸ hop) fire
    obtain rfl : sp.mbar = l := hm
    obtain ⟨hn,hh⟩ := packet_credit hp hX hf hw he (List.mem_cons_of_mem _ hcopy)
      (.inr ⟨_,_,rfl⟩)
    rcases hh with ⟨_,hk⟩ | ⟨sp',hk,hl,hb⟩
    · cases hk
    · obtain ⟨rfl,rfl⟩ := Kind.tensorIssue.inj hk
      exact .readyCopy hcopy hn hl ⟨_,_,rfl,rfl,hb⟩

end PTX.Kernels.InklingRelDecode.Proof.Loader.Export

end

/-! ## Loader.Export.CopyPeers -/

section

namespace PTX.Kernels.InklingRelDecode.Proof.Loader.Export
open PTX PTX.V5.Frame PTX.Kernels.InklingRelDecode.Proof.Frame5

/-- Before a copy, every peer passed the empty poll for this packet. Its
full-mask election in the same round precedes the copy in dependency order. -/
public theorem copy_peers {Q L m X g k pc a sp} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X) (warp : g%L.block/32=6)
    (he : X.get (g,k)=some ⟨pc,.tensorIssue a sp⟩)
    (site : pc ∈ [2389,2391,2394,2396,2404,2406,2410,2412]) {h} (hw : SameWarp L g h) :
    ∃ j, j<(X.tr h).length ∧
      V5.pollRound 2374 ((X.tr h).take j)=V5.pollRound 2374 ((X.tr g).take k) ∧
      Relation.TransGen (DepStep L kernel X) (.thread (h,j),false) (.thread (g,k),false) := by
  have bounds : ∀ p ∈ [2389,2391,2394,2396,2404,2406,2410,2412], 2344<p ∧ p<2422 := by decide
  obtain ⟨d, pos, bal, -⟩ := Common.RoleView.loader_balance_view hp hX hf warp he (by simp)
    (bounds _ site).1 (bounds _ site).2
  have ranges (s : Site) : s.pc ∈ [2389,2391,2394,2396,2404,2406,2410,2412] → owed s<4 := by
    cases s <;> repeat' first | decide +kernel | (rename_i i; revert i)
  have debt := ranges d.site (pos ▸ site)
  have posRound := (packet_credit hp hX hf warp he (by
    change pc ∈ _; exact List.mem_cons_of_mem _ site) (.inr ⟨_,_,rfl⟩)).1
  let r := V5.pollRound 2374 ((X.tr g).take k)
  obtain ⟨u,uk,⟨p,kd⟩,get,kind,num⟩ := V5.Core.exists_nth isElectEv (X.tr g)
    (show 4*(r-1)<((X.tr g).take k).countP isElectEv from by dsimp [r]; omega)
  cases kd <;> try contradiction
  rename_i mask inst ld
  obtain ⟨_,peers⟩ := electionPeers hp hX hf warp get
  obtain ⟨j,peer,same⟩ := peers h hw
  have eq := election_round hp hX hf (hw.2 ▸ warp) peer
  exact ⟨j,(List.getElem?_eq_some_iff.mp peer).1,by rw [same,num] at eq; dsimp [r] at eq; omega,
    elect_depStep (e := (h,j)) (f := (g,u)) hX (sameWarp_symm hw) peer get uk
      (List.getElem?_eq_some_iff.mp he).1⟩

end PTX.Kernels.InklingRelDecode.Proof.Loader.Export

end

/-! ## Loader.Export.CopySame -/

section

namespace PTX.Kernels.InklingRelDecode.Proof.Loader.Export
open PTX PTX.Proof

variable {Q : Params} {L : Launch} {m : Mem0} {X : Execution} {g k1 k2 pc1 pc2 : Nat}

/-- **Two loader copies of one use that write one byte are one event.** The use of a copy is
its count of earlier issues to the slot's barrier over eight; within a use the copies are at
distinct sites with disjoint boxes, and one site is visited once per use. -/
public theorem copy_same_use (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (hf : Follow Q L X) (words : RoleBytes L X) (warp : g%L.block/32=6)
    {a1 a2 sp1 sp2 x1 y1 z1 x2 y2 z2 l σ}
    (e1 : X.get (g,k1)=some ⟨pc1,.tensorIssue a1 sp1⟩)
    (e2 : X.get (g,k2)=some ⟨pc2,.tensorIssue a2 sp2⟩)
    (b1 : sp1.mbar = Iface.kvReadyLoc L (g/L.block) σ)
    (b2 : sp2.mbar = Iface.kvReadyLoc L (g/L.block) σ)
    (same : ((X.tr g).take k1).countP (issuesTo sp1.mbar) / 8 =
      ((X.tr g).take k2).countP (issuesTo sp2.mbar) / 8)
    (w1 : TensorCopy.writeLoc sp1 x1 y1 z1 = some l)
    (w2 : TensorCopy.writeLoc sp2 x2 y2 z2 = some l) : k1 = k2 := by
  obtain ⟨site1,pos1,c1,r1⟩ := copy_count hp hX hf e1 warp b1
  obtain ⟨site2,pos2,c2,r2⟩ := copy_count hp hX hf e2 warp b2
  have i1 := Iface.copyIndex_lt site1
  have i2 := Iface.copyIndex_lt site2
  rw [c1, c2] at same
  have vis : Iface.ringVisits (Iface.preloadCount Q L (g/L.block))
      (V5.pollRound 2374 ((X.tr g).take k1)-1) σ =
      Iface.ringVisits (Iface.preloadCount Q L (g/L.block))
        (V5.pollRound 2374 ((X.tr g).take k2)-1) σ := by omega
  have round : V5.pollRound 2374 ((X.tr g).take k1) = V5.pollRound 2374 ((X.tr g).take k2) := by
    unfold Iface.ringVisits at vis
    have := σ.isLt
    omega
  obtain ⟨s1,bar1,d1⟩ := copy_dest hp hX hf e1 site1
  obtain ⟨s2,bar2,d2⟩ := copy_dest hp hX hf e2 site2
  have slot (s : Fin 3) (h : Iface.kvReadyLoc L (g/L.block) s = Iface.kvReadyLoc L (g/L.block) σ) :
      s.val = σ.val := by
    simp only [Iface.kvReadyLoc, Iface.kvReady, Loc.mk.injEq, true_and,
      Nat.add_left_cancel_iff] at h
    omega
  have t1 := slot s1 (bar1.symm.trans b1)
  have t2 := slot s2 (bar2.symm.trans b2)
  obtain ⟨_,_,lo1,hi1⟩ := d1 w1
  obtain ⟨_,_,lo2,hi2⟩ := d2 w2
  have pc : pc1 = pc2 := by
    by_contra ne
    rcases Iface.copyOff_apart site1 site2 ne with h | h <;> omega
  subst pc
  have member : pc1 ∈ [2378,2389,2391,2394,2396,2404,2406,2410,2412] := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at site1 ⊢
    omega
  exact packet_unique hp hX hf words warp e1 e2 member
    rfl (by simp) (by simp) rfl rfl round

end PTX.Kernels.InklingRelDecode.Proof.Loader.Export

end
