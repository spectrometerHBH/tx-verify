-- SPDX-License-Identifier: Apache-2.0
-- domain: consistent
module

public import Kernels.InklingRelDecode.Proof.Epilogue.Sites
public import Kernels.InklingRelDecode.Proof.Lib.Strict5
public import Kernels.InklingRelDecode.Proof.Lib.Frame5
public import Kernels.InklingRelDecode.Proof.Common.WorkerBalance
public import Kernels.InklingRelDecode.Proof.Common.Staged.Early
public import Kernels.InklingRelDecode.Proof.Lib.TcOperands
import Kernels.InklingRelDecode.Proof.Common.RoleView.Loader
public import Kernels.InklingRelDecode.Proof.Common.LaunchLane
public import Lemmas.V5.Machine
public import Kernels.InklingRelDecode.Proof.Iface.Objects
public import Lemmas.V5.Core.Exec
import Lemmas.Step.ExitLast
import Kernels.InklingRelDecode.Proof.Cert.Shard5
import Kernels.InklingRelDecode.Proof.Lib.WarpVisits
public import Kernels.InklingRelDecode.Proof.Common.Time
public import Kernels.InklingRelDecode.Proof.Lib.RescaleSkip
import Kernels.InklingRelDecode.Proof.Common.Export.V5Ops

/-! ## Epilogue.Export.BarCap -/

section

public section
namespace PTX.Kernels.InklingRelDecode.Proof.Epilogue.Export
open PTX Control

private theorem site_hit (s : Site) : s.pc ∈ Lib.barOneSites ↔ s = .join ∨ s = .sync1 := by
  cases s <;> first | decide | (rename_i j; revert j; decide +kernel)

private theorem cap2 : Lib.barCap 2 = Lib.Slots.finish + 276 := by simp [Lib.barCap]

private theorem cap3 : Lib.barCap 3 = Lib.Slots.finish + 288 := by simp [Lib.barCap]

/-- **An Epilogue state's clock against the generations of barrier 1.** -/
public theorem bar_cap (d : D) : Lib.BarCapAt (time d) d.site.pc (publicationPhase d.site) := by
  refine ⟨fun hb => ?_, fun h3 => ?_⟩
  · rw [site_hit] at hb
    rcases hb with h | h <;> rw [h] <;> decide
  rw [site_hit]
  obtain ⟨s, v⟩ := d
  cases s
  case store k =>
    have := k.isLt
    simp only [time, startTime, publicationPhase, Site.position, cap2]
    exact ⟨by omega, by simp, fun _ => by omega⟩
  all_goals
    simp only [time, startTime, publicationPhase, Site.position, cap2, cap3] at h3 ⊢
    first | (exfalso; omega) | simp

/-- **An Epilogue state is later than the generation it has passed.** -/
public theorem bar_low (d : D) : Lib.BarLow (time d) (publicationPhase d.site) := by
  intro h1 h4
  obtain ⟨s, v⟩ := d
  cases s <;> simp (config := {decide := true}) [time, startTime, publicationPhase, Site.position,
    Lib.barCap, Lib.Slots.reuse, Lib.Slots.finish, Lib.Slots.frame, Lib.Slots.stride] at *
  all_goals omega

end PTX.Kernels.InklingRelDecode.Proof.Epilogue.Export

end
end

/-! ## Epilogue.Export.RegBand -/

section

public section
namespace PTX.Kernels.InklingRelDecode.Proof.Epilogue.Export
open PTX

public theorem regBand (d) :
    (Epilogue.requestPhase d.site = 2 → Epilogue.time d ≤ Epilogue.startTime + 280) ∧
    (Epilogue.requestPhase d.site = 3 → Epilogue.startTime + 280 < Epilogue.time d) ∧
    (Epilogue.requestPhase d.site = 2 → d.site ≠ .setMax →
      Epilogue.time d < Epilogue.startTime + 280) := by
  obtain ⟨s,v⟩ := d
  refine ⟨fun h => ?_,fun h => ?_,fun h h' => ?_⟩
  all_goals cases s
  all_goals simp_all [Epilogue.requestPhase, Epilogue.time, Epilogue.Site.position]
  all_goals omega

end PTX.Kernels.InklingRelDecode.Proof.Epilogue.Export

end
end

/-! ## Epilogue.Export.CollLast -/

section

public section

/-! # What follows a blocking event of the epilogue

A blocking event of the epilogue is followed by a state at no collective. The machine does not
stop after it. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Epilogue.Export
open PTX PTX.V5.Frame PTX.Kernels.InklingRelDecode.Proof.Frame5

private theorem blk_sites : ∀ s : Epilogue.Site, s.pc ∈ Lib.blockPcs →
    s = .load ∨ s = .waitLd ∨ s = .join ∨ s = .setMax ∨ s = .sync1 ∨ s = .sync0 ∨ s = .dealloc := by
  intro s
  cases s <;> repeat' first | decide +kernel | (rename_i j; revert j)

private theorem next_block {ent : Epilogue.Control.Entry} {L g} (d : Epilogue.Control.D)
    (ev : Event)
    (hb : d.site.pc ∈ Lib.blockPcs) :
    ∃ d', Epilogue.Control.next ent L g d ev = some (some d') ∧
      (isWarpAt d'.site.pc = true → (d.site.pc, d'.site.pc) ∈ Lib.pairs) := by
  rcases blk_sites _ hb with h | h | h | h | h | h | h <;> simp only [Epilogue.Control.next, h]
  all_goals first
    | exact ⟨_, rfl, by intro h; dsimp only at h ⊢; revert h; decide +kernel⟩
    | (try simp only [Epilogue.Control.firstStore]
       repeat' split
       all_goals exact ⟨_, rfl, by intro h; dsimp only at h ⊢; revert h; decide +kernel⟩)

public theorem block {Q L m X g k e} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X)
    (he : X.get (g, k) = some e) (hu : ∀ f, e.kind ≠ .ub f) (nu : NoUbBefore X g k)
    (hr : 2565 ≤ e.pc ∧ e.pc < 2853) (hb : e.pc ∈ Lib.blockPcs) :
    Lib.BlockFacts (thread Q L) (CollAt Q L) X g k e :=
  Common.RoleView.epilogue_block hp hX hf he hu nu hr hb
    (fun ent d hpc => next_block (ent := ent) d e (hpc ▸ hb))

end PTX.Kernels.InklingRelDecode.Proof.Epilogue.Export

end
end

/-! ## Epilogue.Export.FinalCount -/

section

namespace PTX.Kernels.InklingRelDecode.Proof.Epilogue.Export
open PTX PTX.V5.Frame PTX.Kernels.InklingRelDecode.Proof.Frame5

/-- A waiting epilogue lane has never passed the final poll, even if it already tried it. -/
public theorem final_first {Q L m X g k obj p ok ac sc} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X) (words : RoleBytes L X)
    (get : X.get (g,k)=some ⟨2565,.wait obj p ok ac sc⟩) :
    V5.pollRound 2565 ((X.tr g).take k)=0 :=
  Common.RoleView.epilogue_final_first hp hX hf words get final_only

end PTX.Kernels.InklingRelDecode.Proof.Epilogue.Export

end

/-! ## Epilogue.Export.Mbar -/

section

namespace PTX.Kernels.InklingRelDecode.Proof.Epilogue.Export
open PTX MbarRow RowCert

/-- **The epilogue's poll that occurs** is of the final object. -/
public theorem wait_occ {Q L m X g k ev} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X) (he : Occurs L X g k ev)
    (nu : ∀ f, ev.kind≠.ub f) (pc : ev.pc=2565) :
    ∃ ok, ev.kind = .wait (loc L g Iface.oFinal) 0 ok true .cta := by
  obtain ⟨ent,d,t,ins,u,ht,eq,hc,fire⟩ :=
    Common.RoleView.epilogue_occ_view hp hX hf he nu (by omega) (by omega)
  have hpc : d.site.pc = 2565 := eq.symm.trans pc
  rw [hpc] at hc fire
  exact epilogue_wait_shape hp ht hpc hc fire

public theorem mbarRow {Q L m X} (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (hf : Follow Q L X) : MbarRow.Epilogue Q L X := by
  intro g k ev l _ he hat hm
  have pc : ev.pc=2565 := by
    rcases hat.2 with ⟨lo,hi⟩|⟨lo,hi⟩
    · obtain ⟨s,mem,hpc,_⟩ := region_source epilogue_sites hX he hm lo hi
      simp [epilogueSites] at mem
      exact hpc.symm.trans (congrArg RowCert.Site.pc mem)
    · obtain ⟨_,h,_⟩ := region_source epilogue_sites_1 hX he hm lo hi
      cases h
  have nu : ∀ f, ev.kind≠.ub f := by
    have h := objectKind hm
    intro f eq; rw [eq] at h; exact h.elim
  obtain ⟨ok,kind⟩ := wait_occ hp hX hf (.inl he) nu pc
  have addr : l = loc L g Iface.oFinal := by
    obtain ⟨p,kd⟩ := ev
    change kd=_ at kind
    cases kind
    exact hm
  exact .finalWait pc addr ⟨ok,addr ▸ kind⟩

end PTX.Kernels.InklingRelDecode.Proof.Epilogue.Export

end

/-! ## Epilogue.Export.Published -/

section

namespace PTX.Kernels.InklingRelDecode.Proof.Epilogue.Export
open PTX.V5.Core (b32)
open PTX PTX.Proof Control

private theorem prev_word {ent L g d ev dn} (step : Control.next ent L g d ev=some (some dn))
    (target : dn.site=.sync1) : d.site=.roleWord := by
  obtain ⟨s,v⟩ := d
  cases s <;> simp only [Control.next,firstStore,storeAt] at step
  all_goals repeat' split at step
  all_goals first | contradiction | (cases step; first | rfl | cases target)

private theorem store_event {A L g t o ev} (x : Nat)
    (imm : readValue L g t 32 (.imm x)=.ok (b32 x))
    (hf : Fires 2848 (eventTmpl A L g t (.mem (Lib.symStore 1 213336 [.imm x]))) ev
      (some o)) (sub : t.sub=0) : ∃ a bs, ev=⟨2848,.wr a bs⟩ := by
  have row := Lib.fires_st_sym (op := .mem (Lib.symStore 1 213336 [.imm x]))
    (A := A) (L := L) (g := g) (t := t) (e := ev) (u := o) (v := b32 x)
    (vec := 1) (off := 213336) (srcs := [.imm x]) (o := .imm x) (j := 0)
    (pc := 2848) rfl (by decide) sub rfl imm rfl (.inl rfl)
  generalize eventTmpl A L g t (.mem (Lib.symStore 1 213336 [.imm x])) = tpl at row hf
  obtain ⟨_,_,eq⟩ := row (by assumption)
  exact ⟨_,_,eq⟩

/-- A lane that reached the release at 2849 actually wrote the second dispatch word. -/
public theorem published_exit {Q L m X g k} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X)
    (he : X.get (g,k)=some ⟨2849,.bar 1 none .sync⟩) :
    ∃ u, u+1=k ∧ X.get (g,u)=some ⟨2848,.wr
      (Lib.wordAcc ⟨.shared,g/L.block,L.sharedBase+213336⟩) (b32 50529027).toBytes⟩ := by
  have len : k<(X.tr g).length := (List.getElem?_eq_some_iff.mp he).1
  obtain ⟨ent, d, hs, pc⟩ :=
    Common.RoleView.atEpilogue_of_pc hp hX he (by simp) (by decide : 2565 ≤ 2849) (by decide)
  have only (s : Site) : s.pc=2849 → s=.sync1 := by
    cases s <;> repeat' first | decide +kernel | (rename_i j; revert j)
  have place := only d.site pc.symm
  obtain ⟨u,old,ev,eq,live,get,mv⟩ :=
    Common.RoleView.atEpilogue_prev len.le (by rintro rfl; cases place) hs
  have atWord := prev_word mv place
  have clear := Frame5.noUbBefore_of_get hX he u (by omega) _ get
  obtain ⟨-, t, ins, o, sub, hc, hf⟩ := Common.RoleView.atEpilogue_fired hp hX live get clear
  change kernel.code[old.site.pc]?=some ins at hc
  change Fires old.site.pc _ _ _ at hf
  have src : old.site.pc=2848 := atWord ▸ rfl
  rw [src] at hc hf
  obtain rfl := Option.some.inj (hc.symm.trans (code_at% 2848))
  change Fires 2848 (eventTmpl Assumptions.all L g t
    (.mem (Lib.symStore 1 213336 [.imm 50529027]))) ev o at hf
  generalize Assumptions.all = A at hf
  cases o with
  | none =>
    generalize eventTmpl A L g t (.mem (Lib.symStore 1 213336 [.imm 50529027])) = tpl at hf
    rcases V5.fires_none_ends (pc := 2848) (e := ev) (m := tpl) hf with ⟨f,ub⟩|exit
    · exact (clear _ ub).elim
    · cases ev with | mk pc kind =>
        cases exit
        have last := Execution.exit_last hX (V5.Frame.lt_of_get hX he) get
        omega
  | some o =>
    have row := store_event (A := A) (L := L) (g := g) (t := t) (ev := ev) (o := o)
      50529027 rfl
    generalize eventTmpl A L g t (.mem (Lib.symStore 1 213336 [.imm 50529027])) = tpl at row hf
    obtain ⟨a,b,rfl⟩ := row hf sub
    obtain ⟨addr,data⟩ := Lib.role_word hp hX get (.inr ⟨rfl,rfl⟩)
    exact ⟨u,eq,addr ▸ data ▸ get⟩

end PTX.Kernels.InklingRelDecode.Proof.Epilogue.Export

end

/-! ## Epilogue.Export.Time -/

section

namespace PTX.Kernels.InklingRelDecode.Proof.Epilogue.Export
open PTX PTX.V5.Progress

public theorem final_wait_time {Q L m X g l q ok ac sc} (hp : Pre Q L m) (hf : Follow Q L X)
    (hn : NextEv L kernel Assumptions.all m X g ⟨2565,.wait l q ok ac sc⟩) :
    threadTime (scheduleV Q L) X g = Lib.Slots.finalWait := by
  obtain ⟨⟨site, v⟩, pc, ht⟩ := Common.RoleView.epilogue_next_wait_time hp hf hn
  rw [ht]
  have only (s : Site) : 2565=s.pc → s=.wait := by
    cases s <;> repeat' first | decide +kernel | (rename_i j; revert j)
  obtain rfl := only site pc
  exact Epilogue.final_wait_time v

end PTX.Kernels.InklingRelDecode.Proof.Epilogue.Export

end

/-! ## Epilogue.Export.Visit -/

section

-- domain: complete
public section

/-! # A complete epilogue lane visits every store of its row

A complete data lane ends with an exit, whose state is the epilogue's last site; walking the
epilogue machine back from there, a lane whose row loads has fired the store of every word and,
when it is a leading lane, the LSE store.  -/

namespace PTX.Kernels.InklingRelDecode.Proof.Epilogue.Export
open PTX PTX.V5.Frame PTX.Kernels.InklingRelDecode.Proof.Frame5 Epilogue Epilogue.Control

variable {Q : Params} {L : Launch} {m : Mem0} {X : Execution} {g : Nat}

/-- The sites an epilogue site continues at. -/
private def outs (v l : Bool) : Site → List Site
  | .wait => [.wait, .shfl, firstStore v l] | .shfl => [.load] | .load => [.waitLd]
  | .waitLd => [firstStore v l] | .lse => [.store 0] | .store j => [storeAt (j.val + 1)]
  | .join => [.setMax] | .setMax => [.roleWord] | .roleWord => [.sync1] | .sync1 => [.sync0]
  | .sync0 => [.dealloc, .exit] | .dealloc => [.exit] | .exit => []

private theorem next_outs {e : Entry} {d old : D} {ev : Event}
    (h : Control.next e L g old ev = some (some d)) :
    d.site ∈ outs e.valid (lead (g % L.block)) old.site := by
  obtain ⟨site, rcv⟩ := old
  cases site <;> simp only [Control.next] at h
  all_goals try (obtain rfl := Option.some.inj (Option.some.inj h); simp [outs, storeAt]; done)
  · split at h
    · split at h
      · obtain rfl := Option.some.inj (Option.some.inj h)
        simp only [outs, List.mem_cons, List.not_mem_nil, or_false]
        split_ifs <;> simp
      · obtain rfl := Option.some.inj (Option.some.inj h)
        simp [outs]
    · cases h
  · split at h
    · obtain rfl := Option.some.inj (Option.some.inj h)
      simp [outs]
    · cases h
  · obtain rfl := Option.some.inj (Option.some.inj h)
    simp only [outs, List.mem_cons, List.not_mem_nil, or_false]
    split_ifs <;> simp
  · cases h

private theorem mem_sites (s : Site) : s ∈ allSites := by
  cases s <;> simp [allSites]

private theorem pred_exit (v l : Bool) : ∀ o ∈ allSites, Site.exit ∈ outs v l o →
    o = .sync0 ∨ o = .dealloc := by cases v <;> cases l <;> decide +kernel

private theorem pred_dealloc (v l : Bool) : ∀ o ∈ allSites, Site.dealloc ∈ outs v l o →
    o = .sync0 := by cases v <;> cases l <;> decide +kernel

private theorem pred_sync0 (v l : Bool) : ∀ o ∈ allSites, Site.sync0 ∈ outs v l o →
    o = .sync1 := by cases v <;> cases l <;> decide +kernel

private theorem pred_sync1 (v l : Bool) : ∀ o ∈ allSites, Site.sync1 ∈ outs v l o →
    o = .roleWord := by cases v <;> cases l <;> decide +kernel

private theorem pred_roleWord (v l : Bool) : ∀ o ∈ allSites, Site.roleWord ∈ outs v l o →
    o = .setMax := by cases v <;> cases l <;> decide +kernel

private theorem pred_setMax (v l : Bool) : ∀ o ∈ allSites, Site.setMax ∈ outs v l o →
    o = .join := by cases v <;> cases l <;> decide +kernel

private theorem pred_join (l : Bool) : ∀ o ∈ allSites, Site.join ∈ outs true l o →
    o = .store 63 := by cases l <;> decide +kernel

private theorem pred_store (v l : Bool) : ∀ j : Fin 64, ∀ i : Fin 64, i.val = j.val + 1 →
    ∀ o ∈ allSites, Site.store i ∈ outs v l o → o = .store j := by
  cases v <;> cases l <;> decide +kernel

private theorem pred_store0 (v : Bool) : ∀ o ∈ allSites, Site.store 0 ∈ outs v true o →
    o = .lse := by cases v <;> decide +kernel

/-- The lane is at the epilogue site `s` before its event `k`, which is at the site's pc. -/
private def At (Q : Params) (L : Launch) (X : Execution) (g : Nat)
    (ent : Entry) (k : Nat) (s : Site) : Prop :=
  ∃ d ev, Common.RoleView.AtEpilogue Q L X g k ent d ∧ d.site = s ∧
    X.get (g, k) = some ev ∧ ev.pc = s.pc

/-- **The site before**: an event of a lane past its first site is preceded by an event at a
site it continues from. -/
private theorem back_step (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) {ent k s kx}
    (hnu : NoUbBefore X g kx) (hk : k ≤ kx) (hkx : kx ≤ (X.tr g).length)
    (hAt : At Q L X g ent k s) (off : s ≠ Site.wait) :
    ∃ u o, u < k ∧ At Q L X g ent u o ∧
      s ∈ outs ent.valid (lead (g % L.block)) o := by
  obtain ⟨d, ev, hs, hsite, -, -⟩ := hAt
  have later : d ≠ ({} : D) := fun h => off (by rw [← hsite, h])
  obtain ⟨u, old, ev', hu, hs', get, mv⟩ := Common.RoleView.atEpilogue_prev (by omega) later hs
  have clean : ∀ f, ev'.kind ≠ .ub f := hnu u (by omega) ev' get
  have pc := (Common.RoleView.atEpilogue_fired hp hX hs' get clean).1
  refine ⟨u, old.site, by omega, ⟨old, ev', hs', rfl, get, pc⟩, ?_⟩
  rw [← hsite]
  exact next_outs mv

private theorem step_to (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    {ent k s o kx} (hnu : NoUbBefore X g kx) (hk : k ≤ kx) (hkx : kx ≤ (X.tr g).length)
    (hAt : At Q L X g ent k s) (off : s ≠ Site.wait)
    (h : ∀ o' ∈ allSites, s ∈ outs ent.valid (lead (g % L.block)) o' →
      o' = o) : ∃ u, u < k ∧ At Q L X g ent u o := by
  obtain ⟨u, o', hu, hA, hm⟩ := back_step hp hX hnu hk hkx hAt off
  obtain rfl := h o' (mem_sites o') hm
  exact ⟨u, hu, hA⟩

/-- **A complete lane whose row loads fired every store and, leading, the LSE store.** -/
private theorem visit_stores (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) {ent kx}
    (hnu : NoUbBefore X g kx) (hkx : kx ≤ (X.tr g).length)
    (hv : ent.valid = true) (hAt : At Q L X g ent kx Site.exit) :
    (∀ j : Fin 64, ∃ u, u < kx ∧ At Q L X g ent u (Site.store j)) ∧
      (lead (g % L.block) = true → ∃ u, u < kx ∧ At Q L X g ent u Site.lse) := by
  have e0 : kx ≤ kx := le_rfl
  obtain ⟨u1, o1, hu1, hA1, hm1⟩ := back_step hp hX hnu e0 hkx hAt (by decide)
  obtain ⟨u2, hu2, hA2⟩ : ∃ u, u < kx ∧ At Q L X g ent u Site.sync0 := by
    rcases pred_exit _ _ o1 (mem_sites o1) hm1 with rfl | rfl
    · exact ⟨u1, hu1, hA1⟩
    · obtain ⟨u, hu, hA⟩ := step_to hp hX hnu (by omega) hkx hA1 (by decide)
        (fun o' h1 h2 => pred_dealloc _ _ o' h1 h2)
      exact ⟨u, by omega, hA⟩
  obtain ⟨u3, hu3, hA3⟩ := step_to hp hX hnu (by omega) hkx hA2 (by decide)
    (fun o' h1 h2 => pred_sync0 _ _ o' h1 h2)
  obtain ⟨u4, hu4, hA4⟩ := step_to hp hX hnu (by omega) hkx hA3 (by decide)
    (fun o' h1 h2 => pred_sync1 _ _ o' h1 h2)
  obtain ⟨u5, hu5, hA5⟩ := step_to hp hX hnu (by omega) hkx hA4 (by decide)
    (fun o' h1 h2 => pred_roleWord _ _ o' h1 h2)
  obtain ⟨u6, hu6, hA6⟩ := step_to hp hX hnu (by omega) hkx hA5 (by decide)
    (fun o' h1 h2 => pred_setMax _ _ o' h1 h2)
  obtain ⟨u7, hu7, hA7⟩ := step_to hp hX hnu (by omega) hkx hA6 (by decide)
    (fun o' h1 h2 => pred_join _ o' h1 (by rw [hv] at h2; exact h2))
  have down : ∀ j : Nat, ∀ hj : j < 64, ∀ u, u ≤ kx → At Q L X g ent u (Site.store ⟨j, hj⟩) →
      (∀ i : Fin 64, i.val ≤ j → ∃ u', u' ≤ u ∧ At Q L X g ent u' (Site.store i)) ∧
        (lead (g % L.block) = true → ∃ u', u' ≤ u ∧ At Q L X g ent u' Site.lse) := by
    intro j
    induction j with
    | zero =>
      intro hj u hu hA
      refine ⟨fun i hi => ⟨u, le_rfl, ?_⟩, fun hl => ?_⟩
      · have : i = ⟨0, hj⟩ := Fin.ext (by show i.val = 0; omega)
        rw [this]; exact hA
      · obtain ⟨u', hu', hA'⟩ := step_to hp hX hnu hu hkx hA (fun h => by cases h)
          (fun o' h1 h2 => pred_store0 _ o' h1 (by rw [hl] at h2; exact h2))
        exact ⟨u', by omega, hA'⟩
    | succ j ih =>
      intro hj u hu hA
      obtain ⟨u', hu', hA'⟩ := step_to hp hX hnu hu hkx hA (fun h => by cases h)
        (fun o' h1 h2 => pred_store _ _ ⟨j, by omega⟩ ⟨j + 1, hj⟩ rfl o' h1 h2)
      obtain ⟨c1, c2⟩ := ih (by omega) u' (by omega) hA'
      refine ⟨fun i hi => ?_, fun hl => ?_⟩
      · by_cases hij : i.val = j + 1
        · exact ⟨u, le_rfl, by have : i = ⟨j + 1, hj⟩ := Fin.ext hij; rw [this]; exact hA⟩
        · obtain ⟨u'', h1, h2⟩ := c1 i (by omega)
          exact ⟨u'', by omega, h2⟩
      · obtain ⟨u'', h1, h2⟩ := c2 hl
        exact ⟨u'', by omega, h2⟩
  obtain ⟨c1, c2⟩ := down 63 (by omega) u7 (by omega) hA7
  refine ⟨fun j => ?_, fun hl => ?_⟩
  · obtain ⟨u, h1, h2⟩ := c1 j (by have := j.isLt; omega)
    exact ⟨u, by omega, h2⟩
  · obtain ⟨u, h1, h2⟩ := c2 hl
    exact ⟨u, by omega, h2⟩

private def stChk (j : Nat) : Bool := match kernel.code[storePc j]? with
  | some ⟨_, .mem a⟩ => decide (Export.V5Ops.GlobalStore a (2380 + j) (1832 + j))
  | _ => false

private theorem stChk_all : ∀ j : Fin 64, stChk j.val = true := by decide +kernel

/-- **A store site's event is a write.** -/
private theorem store_kind (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) {k ent d}
    {ev : Event} (hs : Common.RoleView.AtEpilogue Q L X g k ent d)
    (get : X.get (g, k) = some ev) (clean : ∀ f, ev.kind ≠ .ub f) (j : Fin 64)
    (site : d.site = Site.store j) : ∃ a bs, ev = ⟨storePc j.val, .wr a bs⟩ := by
  obtain ⟨hpc, t, ins, o, -, hc, hf⟩ := Common.RoleView.atEpilogue_fired hp hX hs get clean
  rw [site] at hc hf hpc
  have hk := stChk_all j
  unfold stChk at hk
  rw [show Site.pc (Site.store j) = storePc j.val from rfl] at hc hf
  rw [hc] at hk
  obtain ⟨gd, op⟩ := ins
  cases op <;> simp only [] at hk <;> try contradiction
  obtain ⟨hr, hsp, hb, hkd, hsem, -, -, hsrc⟩ := of_decide_eq_true hk
  obtain ⟨acc, bs, hw⟩ :=
    Export.V5Ops.fires_st_kind hr (sp := .global) (by simpa using hsp) hb hkd hsem hsrc hf
    clean
  obtain ⟨pc, kd⟩ := ev
  change kd = _ at hw
  change pc = _ at hpc
  subst hw hpc
  exact ⟨acc, bs, rfl⟩

/-- **The LSE site's event is a write.** -/
private theorem lse_kind (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) {k ent d}
    {ev : Event} (hs : Common.RoleView.AtEpilogue Q L X g k ent d)
    (get : X.get (g, k) = some ev) (clean : ∀ f, ev.kind ≠ .ub f) (site : d.site = Site.lse) :
    ∃ a bs, ev = ⟨2682, .wr a bs⟩ := by
  obtain ⟨hpc, t, ins, o, -, hc, hf⟩ := Common.RoleView.atEpilogue_fired hp hX hs get clean
  rw [site] at hc hf hpc
  rw [show Site.pc Site.lse = 2682 from rfl] at hc hf hpc
  obtain ⟨mm, hmm, hgs⟩ : ∃ mm, ins.op = .mem mm ∧ Export.V5Ops.GlobalStore mm 2379 1831 := by
    rw [(show kernel.code[2682]? = _ from (code_at% 2682))] at hc
    obtain rfl := (Option.some.inj hc).symm
    exact ⟨_, rfl, by decide⟩
  rw [hmm] at hf
  obtain ⟨hr, hsp, hb, hkd, hsem, -, -, hsrc⟩ := hgs
  obtain ⟨acc, bs, hw⟩ :=
    Export.V5Ops.fires_st_kind hr (sp := .global) (by simpa using hsp) hb hkd hsem hsrc hf
    clean
  obtain ⟨pc, kd⟩ := ev
  change kd = _ at hw
  change pc = _ at hpc
  subst hw hpc
  exact ⟨acc, bs, rfl⟩

private theorem lead_iff : ∀ t : Fin 256, lead t.val = true ↔ t.val / 16 % 2 = 0 := by
  decide +kernel

/-- **A complete data lane whose row loads fired the stores of all its words**, and, when it
leads (bit 4 of its index clear), the LSE store. -/
public theorem store_visit (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (hc : Complete L X) (hcl : ¬ ClcCanceled L X g) (hg : g < L.threads)
    (lane : g % L.block < 128)
    (valid : Lib.QRowValid Q L (g / L.block) (Lib.rowM (g % L.block))) :
    (∀ j : Fin 64, ∃ k a bs, X.get (g, k) = some ⟨2751 + j.val + j.val / 2, .wr a bs⟩) ∧
      (g % L.block / 16 % 2 = 0 → ∃ k a bs, X.get (g, k) = some ⟨2682, .wr a bs⟩) := by
  obtain ⟨kx, pc, hk, he⟩ := Frame5.complete_exit_last hc hg hcl
  obtain ⟨rfl, ent, d, hs, hsite, hv⟩ :=
    Common.RoleView.atEpilogue_exit_valid hp hX hg lane valid he
  have hkx : kx ≤ (X.tr g).length := by omega
  have hnu : NoUbBefore X g kx := Frame5.noUbBefore_of_get hX he
  obtain ⟨c1, c2⟩ := visit_stores hp hX hnu hkx hv ⟨d, ⟨2855, .exit⟩, hs, hsite, he, rfl⟩
  have clean : ∀ u, u < kx → ∀ ev, X.get (g, u) = some ev → ∀ f, ev.kind ≠ .ub f := hnu
  refine ⟨fun j => ?_, fun hl => ?_⟩
  · obtain ⟨u, hu, d', ev, hs', hsite', get, -⟩ := c1 j
    obtain ⟨a, bs, hev⟩ := store_kind hp hX hs' get (clean u hu ev get) j hsite'
    exact ⟨u, a, bs, hev ▸ get⟩
  · have hl' : lead (g % L.block) = true :=
      (lead_iff ⟨g % L.block, by have := hp.block; omega⟩).2 hl
    obtain ⟨u, hu, d', ev, hs', hsite', get, -⟩ := c2 hl'
    obtain ⟨a, bs, hev⟩ := lse_kind hp hX hs' get (clean u hu ev get) hsite'
    exact ⟨u, a, bs, hev ▸ get⟩

end PTX.Kernels.InklingRelDecode.Proof.Epilogue.Export

end
end
