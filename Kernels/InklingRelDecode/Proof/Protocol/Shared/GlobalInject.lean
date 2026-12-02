-- SPDX-License-Identifier: Apache-2.0
-- domain: consistent
module

public import Kernels.InklingRelDecode.Proof.Contracts
public import Kernels.InklingRelDecode.Proof.Common.Export.V5Ops
public import Kernels.InklingRelDecode.Proof.Lib.Frame5
public import Kernels.InklingRelDecode.Proof.Lib.Strict5
public import Kernels.InklingRelDecode.Assumptions
import Lemmas.V5.Core.Exec
import Lemmas.Protocol.NamedBarSources
public import Lemmas.V5.Machine
public import Kernels.InklingRelDecode.Proof.Lib.Word32
public import Lemmas.Protocol.NamedBarPhaseKeys
import Kernels.InklingRelDecode.Proof.Common.WorkerRefStep
public import Kernels.InklingRelDecode.Proof.Common.Export.EpiEntry
public import Kernels.InklingRelDecode.Proof.Common.Staged.Early
import Kernels.InklingRelDecode.Proof.Softmax.Export.BarPolls
import Kernels.InklingRelDecode.Proof.Mma.CoverHist
public import Lemmas.Protocol.UnitNotify
public import Kernels.InklingRelDecode.Proof.Lib.TcOperands
public import Kernels.InklingRelDecode.Proof.Common.LaunchLane
import Lemmas.Protocol.NotifyBlocker
import Lemmas.Protocol.CountNth
public import Lemmas.V5.Domain.Trace
public import Kernels.InklingRelDecode.Proof.Loader.Export.BarCap
public import Lemmas.Protocol.SingleTmaRing.Hyp
import Lemmas.Order.ElectOrdinal
public import Kernels.InklingRelDecode.Proof.Protocol.Shared.FinalWitness
import Lemmas.Protocol.NamedBarGenLedger
public import Kernels.InklingRelDecode.Proof.Iface.Objects
import Kernels.InklingRelDecode.Proof.Startup.Export.AllocSteps
public import Kernels.InklingRelDecode.Proof.Softmax.Export.RescaleData
import Kernels.InklingRelDecode.Proof.Dispatch.Export.Mbar
import Kernels.InklingRelDecode.Proof.Lib.WarpVisits
import Kernels.InklingRelDecode.Proof.Softmax.PollStep
import Lemmas.Protocol.NamedBarLedger
public import Kernels.InklingRelDecode.Proof.Softmax.Soft.WinIn
import Kernels.InklingRelDecode.Proof.Prologue.ValueHist
public import Kernels.InklingRelDecode.Proof.Lib.RescaleSkip
public import Kernels.InklingRelDecode.Proof.Common.Export.TcLag

/-! ## Protocol.KV.Uses -/

section

public section
namespace PTX.Kernels.InklingRelDecode.Proof.Protocol.KV
open PTX MbarRow RowCert


@[expose] def Ring.offset : Ring → Fin 3 → Nat
  | .ready => Iface.kvReady
  | .empty => Iface.kvEmpty

@[expose] def Ring.obj (r : Ring) (L : Launch) (c : Nat) (s : Fin 3) : Loc :=
  ⟨.shared,c,L.sharedBase + r.offset s⟩

private theorem address {L : Launch} {c g : Nat} {s z : Fin 3} {r f : Ring}
    (h : r.obj L c s = loc L g (f.offset z)) : c = g / L.block ∧ r = f ∧ s = z := by
  obtain ⟨_,hc,ha⟩ := Loc.mk.inj h
  refine ⟨hc,?_⟩
  have hs := s.isLt
  have hz := z.isLt
  cases r <;> cases f <;>
    simp only [Ring.offset,Iface.kvReady,Iface.kvEmpty, Nat.add_left_cancel_iff] at ha
  all_goals first | exact ⟨rfl,Fin.ext (by omega)⟩ | omega

private theorem other {L : Launch} {c g off : Nat} {s : Fin 3} {r : Ring}
    (hi : 213280 ≤ off) (h : r.obj L c s = loc L g off) : False := by
  obtain ⟨_,_,ha⟩ := Loc.mk.inj h
  have hs := s.isLt
  cases r <;> simp only [Ring.offset,Iface.kvReady,Iface.kvEmpty] at ha <;> omega

/-- Exhaustive thread-side uses of the two rings. Prefix quantities refer to the issuing lane. -/
inductive Use (Q : Params) (L : Launch) (X : Execution) (c g k : Nat) (e : Event) :
    Ring → Fin 3 → Prop where
  | init {r s} (pc : ∃ j : Fin 12, e.pc = 134 + 4*j.val)
      (kind : e.kind = .mbInit (r.obj L c s) 1) : Use Q L X c g k e r s
  | preload {s} (pc : e.pc ∈ [193,237,279])
      (kind : Arrive e (Ring.ready.obj L c s) 65536) : Use Q L X c g k e .ready s
  | preloadCopy {s} (pc : e.pc ∈ preloadCopies s)
      (kind : Issue e (Ring.ready.obj L c s) 8192) : Use Q L X c g k e .ready s
  | emptyWait (pc : e.pc = 2374) (warp : g % L.block / 32 = 6)
      (kind : Wait e (Ring.empty.obj L c (slot3 (loaderRound Q L X g k)))
        (1 - loaderRound Q L X g k / 3 % 2)) :
      Use Q L X c g k e .empty (slot3 (loaderRound Q L X g k))
  | arrive (pc : e.pc = 2378) (warp : g % L.block / 32 = 6)
      (kind : Arrive e (Ring.ready.obj L c (slot3 (loaderRound Q L X g k - 1))) 65536) :
      Use Q L X c g k e .ready (slot3 (loaderRound Q L X g k - 1))
  | copy (pc : e.pc ∈ [2389,2391,2394,2396,2404,2406,2410,2412]) (warp : g % L.block / 32 = 6)
      (kind : Issue e (Ring.ready.obj L c (slot3 (loaderRound Q L X g k - 1))) 8192) :
      Use Q L X c g k e .ready (slot3 (loaderRound Q L X g k - 1))
  | readyWait (pc : e.pc = 2462) (warp : g % L.block / 32 = 7)
      (kind : Wait e (Ring.ready.obj L c (slot3 (roundAt X g k 2462)))
        (roundAt X g k 2462 / 3 % 2)) :
      Use Q L X c g k e .ready (slot3 (roundAt X g k 2462))
  | notify (pc : e.pc = 2546) (warp : g % L.block / 32 = 7)
      (kind : Commit e (Ring.empty.obj L c (slot3 (roundAt X g k 2510 - 1)))) :
      Use Q L X c g k e .empty (slot3 (roundAt X g k 2510 - 1))

theorem ring_use {Q L X c g k e r s} (rows : MbarRows Q L X) (hg : g < L.threads)
    (he : X.get (g,k) = some e) (hm : RowCert.MbarOf e (Ring.obj r L c s)) :
    Use Q L X c g k e r s := by
  cases mbar_use rows hg he hm with
  | startup _ h => cases h
  | dispatch _ h => cases h
  | prologue _ h =>
    cases h with
    | init j pc _ kind _ _ _ _ _ => exact .init ⟨j,pc⟩ kind
    | preloadArrive z pc hl kind =>
      obtain ⟨_,rfl,rfl⟩ := address (f := .ready) hl
      have hd : ∀ j : Fin 3, ([193,237,279] : List Nat)[j.val]! ∈ [193,237,279] := by decide
      exact .preload (pc ▸ hd _) kind
    | preloadCopy z pc hl kind =>
      obtain ⟨_,rfl,rfl⟩ := address (f := .ready) hl
      exact .preloadCopy pc kind
  | softmax _ h =>
    cases h with
    | pArrive _ _ hl _ => exact (other (by unfold Iface.pReady; omega) hl).elim
    | sWait _ hl _ => exact (other (by simp [Iface.sReady]) hl).elim
    | oWait _ hl _ => exact (other (by decide) hl).elim
  | epilogue _ h =>
    cases h with
    | finalWait _ hl _ => exact (other (by decide) hl).elim
  | loader hw h =>
    cases h with
    | emptyWait pc hl kind =>
      obtain ⟨_,rfl,rfl⟩ := address (f := .empty) hl
      exact .emptyWait pc hw.1 kind
    | readyArrive pc _ hl kind =>
      obtain ⟨_,rfl,rfl⟩ := address (f := .ready) hl
      exact .arrive pc hw.1 kind
    | readyCopy pc _ hl kind =>
      obtain ⟨_,rfl,rfl⟩ := address (f := .ready) hl
      exact .copy pc hw.1 kind
  | mma hw h =>
    cases h with
    | readyWait pc hl kind =>
      obtain ⟨_,rfl,rfl⟩ := address (f := .ready) hl
      exact .readyWait pc hw.1 kind
    | emptyCommit pc hl kind =>
      obtain ⟨_,rfl,rfl⟩ := address (f := .empty) hl
      exact .notify pc hw.1 kind
    | pWait _ hl _ => exact (other (by unfold Iface.pReady; omega) hl).elim
    | sCommit _ hl _ => exact (other (by simp [Iface.sReady]) hl).elim
    | doneCommit _ hl _ => exact (other (by decide) hl).elim
    | finalCommit _ hl _ => exact (other (by decide) hl).elim

end PTX.Kernels.InklingRelDecode.Proof.Protocol.KV

end
end

/-! ## Protocol.Mbar.InitFirst -/

section

public section
namespace PTX.Kernels.InklingRelDecode.Proof.Protocol.Mbar
open PTX MbarRow RowCert
open PTX.V5.Core (exists_nth eq_of_count_eq countP_take_mono countP_take_le_length nthEv
  countP_take_succ nthEv_unique exists_nthEv nthEv_spec nthEv_eq nthEv_lt_iff nthEv_spec_of_get
  nthEv_lt)

/-- The Prologue row identifies the initializer's election, count, ordinal and CTA. -/
theorem init_info {Q L X g k pc l n} (rows : MbarRows Q L X) (hg : g < L.threads)
    (he : X.get (g,k) = some ⟨pc,.mbInit l n⟩) :
    ∃ j : Fin 12, pc = 134 + 4*j.val ∧ l = loc L g (initOffset j) ∧ n = 1 ∧
      g % L.block < 32 ∧ (∃ i ep inst, X.get (g,i) = some ⟨ep,.elect 4294967295 inst (laneOf L g)⟩)
      ∧ ((X.tr g).take k).countP (fun a => a.pc == pc) = 0 := by
  cases mbar_use rows hg he (l := l) rfl with
  | startup _ h | dispatch _ h => cases h
  | prologue _ h =>
    cases h with
    | init j hp hl hk hw hel h0 _ _ =>
      obtain ⟨i,inst,_,hi⟩ := hel
      exact ⟨j,hp,hl,(Kind.mbInit.inj hk).2,hw,⟨i,_,inst,hi⟩,h0⟩
    | preloadArrive _ _ _ hk => cases hk
    | preloadCopy _ _ _ hk => obtain ⟨_,_,hk,_⟩ := hk; cases hk
  | loader _ h | mma _ h | softmax _ h | epilogue _ h =>
    cases h <;> simp_all [Wait,Commit,Arrive,Issue]

private theorem offset_inj : Function.Injective initOffset := by
  intro i j
  exact (by decide : ∀ i j : Fin 12, initOffset i = initOffset j → i = j) i j

theorem init_unique {Q L m X g h k j pc pc' l n n'} (rows : MbarRows Q L X)
    (hX : Consistent L kernel Assumptions.all m X)
    (ha : X.get (g,k) = some ⟨pc,.mbInit l n⟩) (hb : X.get (h,j) = some ⟨pc',.mbInit l n'⟩) :
    (g,k) = (h,j) ∧ n = 1 := by
  have hg := V5.Frame.lt_of_get hX ha
  have hh := V5.Frame.lt_of_get hX hb
  obtain ⟨i,rfl,hl,rfl,hw,⟨a,p,x,hea⟩,h0⟩ := init_info rows hg ha
  obtain ⟨i',rfl,hl',rfl,hw',⟨b,q,y,heb⟩,h0'⟩ := init_info rows hh hb
  obtain ⟨_,hc,hoff⟩ := Loc.mk.inj (hl.symm.trans hl')
  obtain rfl := offset_inj (Nat.add_left_cancel hoff)
  have sw : SameWarp L g h := ⟨⟨hg,hh,hc⟩,by omega⟩
  have hlane := hX.elect.2.2 (g,a) (h,b) _ _ _ _ _ _ _ hea heb sw
  change g % L.block % 32 = h % L.block % 32 at hlane
  rw [Nat.mod_eq_of_lt hw,Nat.mod_eq_of_lt hw'] at hlane
  have heq : g = h := by
    have hg' := Nat.div_add_mod g L.block
    rw [hc,hlane,Nat.div_add_mod] at hg'
    exact hg'.symm
  subst h
  let pred := fun a : Event => a.pc == 134 + 4*i.val
  have hk := nthEv_eq (p := pred) ha (by simp [pred])
  have hj := nthEv_eq (p := pred) hb (by simp [pred])
  rw [show ((X.tr g).take k).countP pred = 0 from h0] at hk
  rw [show ((X.tr g).take j).countP pred = 0 from h0'] at hj
  exact ⟨congrArg (g,·) (hk.symm.trans hj),rfl⟩

/-- Prologue and CTA barrier producer contracts. Every object user sees an initializer;
the named-barrier handoff publishes it to every noninitializing issuer. -/
structure InitRows (L : Launch) (X : Execution) : Prop where
  /-- The elected Prologue initializer's write is published before every other use. -/
  publication : ∀ {i e l}, X.get i=some e → RowCert.MbarOf e l →
    (∀ count, e.kind≠.mbInit l count) → ∃ v n, X.MbInit v l n ∧ InitPublished L X v i l

private theorem InitRows.existsAt {L X i e l} (hb : InitRows L X)
    (he : X.get i=some e) (use : RowCert.MbarOf e l) : ∃ v n, X.MbInit v l n := by
  by_cases ini : ∃ n, e.kind=.mbInit l n
  · obtain ⟨n,eq⟩ := ini
    obtain ⟨pc,k⟩ := e
    cases eq
    exact ⟨i,n,pc,he⟩
  · obtain ⟨v,n,hv,_⟩ := hb.publication he use (fun n h => ini ⟨n,h⟩)
    exact ⟨v,n,hv⟩

private theorem issuer {L m X l r} (hX : Consistent L kernel Assumptions.all m X)
    (hr : r ∈ X.objects l) : ∃ ev, X.get r.id.issuer = some ev ∧ RowCert.MbarOf ev l ∧
      ((∃ c, ev.kind = .mbInit l c) → ∃ n, r.action = .init n) := by
  cases AsyncCopy.record_source hX.tma.2.2.1 hr with
  | init hid he ha => exact hid ▸ ⟨_,he,rfl,fun _ => ⟨_,ha⟩⟩
  | arrive hid he _ | wait hid he _ | inval hid he _ | increment hid he _ =>
    rw [hid]; exact ⟨_,he,rfl,fun ⟨_,bad⟩ => by cases bad⟩
  | tensor hid he hm _ | bulk hid he hm _ _ =>
    rw [hid]; exact ⟨_,he,hm,fun ⟨_,bad⟩ => by cases bad⟩
  | arriveOn hid he hm _ _ => rw [hid]; exact ⟨_,he,hm.symm,fun ⟨_,bad⟩ => by cases bad⟩
  | commit hid he ht _ => rw [hid]; exact ⟨_,he,⟨_,ht⟩,fun ⟨_,bad⟩ => by cases bad⟩
  | clc hid he hm ht _ => rw [hid]; exact ⟨_,he,⟨_,ht,hm⟩,fun ⟨_,bad⟩ => by cases bad⟩

private theorem history_init {Q L m X l r} (hX : Consistent L kernel Assumptions.all m X)
    (rows : MbarRows Q L X) (hb : InitRows L X) (hr : r ∈ X.objects l) :
    ∃ i, X.MbInit i l 1 ∧ (∀ j pc n, X.get j=some ⟨pc,.mbInit l n⟩ → j=i ∧ n=1) ∧
      ∀ s ∈ X.objects l, (∀ n, s.action≠.init n) → InitPublished L X i s.id.issuer l := by
  obtain ⟨_,he,hu,_⟩ := issuer hX hr
  obtain ⟨⟨g,k⟩,n,pc,hi⟩ := hb.existsAt he hu
  obtain ⟨_,rfl⟩ := init_unique rows hX hi hi
  refine ⟨_,⟨pc,hi⟩,fun ⟨_,_⟩ _ _ h => init_unique rows hX h hi,?_⟩
  intro rec hrec hn
  obtain ⟨ev,hev,hm,hk⟩ := issuer hX hrec
  obtain ⟨⟨g',k'⟩,n,⟨p,hinit⟩,published⟩ := hb.publication hev hm (by
    intro n hk'
    obtain ⟨n',ha⟩ := hk ⟨n,hk'⟩
    exact hn n' ha)
  exact (init_unique rows hX hinit hi).1 ▸ published

/-- Every object with a log entry belongs to the CTA of one of the twelve initializers. -/
theorem record_loc {Q L m X l r} (hX : Consistent L kernel Assumptions.all m X)
    (rows : MbarRows Q L X) (hb : InitRows L X) (hr : r ∈ X.objects l) :
    ∃ c < L.grid, ∃ j : Fin 12, l=⟨.shared,c,L.sharedBase+initOffset j⟩ := by
  obtain ⟨⟨g,k⟩,⟨pc,get⟩,_,_⟩ := history_init hX rows hb hr
  have hg := V5.Frame.lt_of_get hX get
  obtain ⟨j,_,addr,_⟩ := init_info rows hg get
  exact ⟨_,Nat.div_lt_of_lt_mul (by simpa [Launch.threads,Nat.mul_comm] using hg),j,addr⟩

theorem initFirst {Q L m X} (hX : Consistent L kernel Assumptions.all m X)
    (rows : MbarRows Q L X) (hb : InitRows L X) (l : Loc) : PairTmaRing.InitFirst X l 1 := by
  intro r hr
  obtain ⟨_,init,unique,pub⟩ := history_init hX rows hb hr
  exact Lib.initFirst_of_published hX init (by decide) unique pub r hr

/-- All records belong to the same published initialization lifetime. -/
theorem published {Q L m X l r} (hX : Consistent L kernel Assumptions.all m X)
    (rows : MbarRows Q L X) (hb : InitRows L X) (hr : r ∈ X.objects l) :
    ObjectPublished L X l r := by
  obtain ⟨_,init,unique,pub⟩ := history_init hX rows hb hr
  exact Lib.objectPublished_of_init hX init (by decide) unique
    (fun _ _ ⟨_,he⟩ => Lib.no_inval hX he) pub r hr

end PTX.Kernels.InklingRelDecode.Proof.Protocol.Mbar

end
end

/-! ## Protocol.Alloc.Mbar -/

section

public section
namespace PTX.Kernels.InklingRelDecode.Proof.Protocol.Alloc
open PTX

/-- **An mbarrier operand is an object of the arena of a launched CTA**: the user has an
initializer, and the initializers are the twelve objects of their CTA. -/
theorem mbar_operand {Q L m' X e m} (hX : Consistent L kernel Assumptions.all m' X)
    (rows : MbarRows Q L X) (init : Mbar.InitRows L X) (hu : X.UsesMbar e m) :
    ∃ c < L.grid, ∃ j : Fin 12, m = ⟨.shared,c,L.sharedBase+MbarRow.initOffset j⟩ := by
  obtain ⟨ev,he,hm⟩ := RowCert.usesMbar_mbarOf hu
  have ⟨v,n,hv⟩ : ∃ v n, X.MbInit v m n := by
    by_cases ini : ∃ n, ev.kind = .mbInit m n
    · obtain ⟨n,eq⟩ := ini
      obtain ⟨pc,k⟩ := ev
      cases eq
      exact ⟨e,n,pc,he⟩
    · obtain ⟨v,n,hv,_⟩ := init.publication he hm (fun n h => ini ⟨n,h⟩)
      exact ⟨v,n,hv⟩
  obtain ⟨pc,get⟩ := hv
  obtain ⟨j,_,rfl,_⟩ := Mbar.init_info rows (V5.Frame.lt_of_get hX get) get
  exact ⟨_,NamedBar.cta_lt (V5.Frame.lt_of_get hX get),j,rfl⟩

end PTX.Kernels.InklingRelDecode.Proof.Protocol.Alloc

end
end

/-! ## Protocol.KV.PollCount -/

section

public section
namespace PTX.Kernels.InklingRelDecode.Proof.Protocol.KV
open PTX MbarRow RowCert
open PTX.V5 (okPoll okPolls)

/-- Visits to one slot among the first n polls of a sequence starting at block a. -/
@[expose] def visits (a n : Nat) (s : Fin 3) := (a+n+2-s.val)/3 - (a+2-s.val)/3

private theorem visit_step (a n : Nat) (s : Fin 3) :
    visits a (n+1) s = visits a n s + if (a+n)%3 = s.val then 1 else 0 := by
  unfold visits
  have hs := s.isLt
  split <;> omega

/-- Prefix induction comparing a PC counter with a single-slot counter. -/
theorem slot_count {es : List Event} {l : Loc} {pc a : Nat} {s : Fin 3}
    (classify : ∀ k e, es[k]? = some e →
      (okPoll l e = true ↔ V5.okPollAt pc e = true ∧
        (a + V5.pollRound pc (es.take k)) % 3 = s.val)) (k : Nat) :
    V5.okPolls l (es.take k) = visits a (V5.pollRound pc (es.take k)) s := by
  apply Lib.PollEvent.count_index (fun n => decide ((a+n)%3=s.val))
    (fun n => visits a n s) (by simp [visits])
  · intro n; simpa using visit_step a n s
  · simpa using classify

theorem use_cta {Q L X g k e r c s} (rows : MbarRows Q L X) (hg : g < L.threads)
    (he : X.get (g,k) = some e) (hm : RowCert.MbarOf e (Ring.obj r L c s)) : g / L.block = c := by
  cases mbar_use rows hg he hm with
  | startup _ h | dispatch _ h => cases h
  | prologue _ h | softmax _ h | epilogue _ h | loader _ h | mma _ h =>
    cases h <;> exact (congrArg Loc.cta (show r.obj L c s = loc L g _ from by assumption)).symm

/-- A wait naming a KV slot selects the worker warp, site, slot and parity. -/
theorem wait_info {Q L X g k pc q ok acq sc r c s} (rows : MbarRows Q L X) (hg : g < L.threads)
    (he : X.get (g,k) = some ⟨pc,.wait (Ring.obj r L c s) q ok acq sc⟩) :
    g / L.block = c ∧ acq = true ∧ sc = .cta ∧
      match r with
      | .empty => g % L.block / 32 = 6 ∧ pc = 2374 ∧ s = slot3 (loaderRound Q L X g k) ∧
          q = 1 - loaderRound Q L X g k / 3 % 2
      | .ready => g % L.block / 32 = 7 ∧ pc = 2462 ∧ s = slot3 (roundAt X g k 2462) ∧
          q = roundAt X g k 2462 / 3 % 2 := by
  have hc := use_cta rows hg he rfl
  refine ⟨hc,?_⟩
  have hu := ring_use rows hg he (r := r) (s := s) (by rfl)
  generalize hh : (Event.mk pc (.wait (Ring.obj r L c s) q ok acq sc)) = ev at hu
  cases hu with
  | init _ hk => cases hh; cases hk
  | preload _ hk | arrive _ _ hk => cases hh; cases hk
  | preloadCopy _ h | copy _ _ h => cases hh; obtain ⟨_,_,hk,_⟩ := h; cases hk
  | notify _ _ h => cases hh; obtain ⟨_,hk,_⟩ := h; cases hk
  | emptyWait hp hw h | readyWait hp hw h =>
    cases hh
    obtain ⟨b,hk⟩ := h
    obtain ⟨_,rfl,_,rfl,rfl⟩ := Kind.wait.inj hk
    exact ⟨rfl,rfl,hw,hp,rfl,rfl⟩

@[expose] def Ring.site : Ring → Nat | .ready => 2462 | .empty => 2374
@[expose] def Ring.warp : Ring → Nat | .ready => 7 | .empty => 6
@[expose] def Ring.start (Q : Params) (L : Launch) (c : Nat) : Ring → Nat
  | .ready => 0 | .empty => Iface.preloadCount Q L c

/-- Each of the two polling sites addresses exactly its ordinal slot. -/
theorem at_slot {Q L X g k r l q ok acq sc} (rows : MbarRows Q L X) (hg : g < L.threads)
    (hw : g % L.block / 32 = Ring.warp r)
    (he : X.get (g,k) = some ⟨r.site,.wait l q ok acq sc⟩) :
    l = r.obj L (g / L.block) (slot3 (r.start Q L (g / L.block) + roundAt X g k r.site)) := by
  cases r with
  | ready =>
    have hu := rows.mma hg he (show MmaAt L g 2462 from ⟨hw,by decide,by decide⟩) (l := l) rfl
    cases hu with
    | readyWait _ hl _ =>
      simpa only [Ring.start,Ring.site,Nat.zero_add,Ring.obj,Ring.offset,loc] using hl
    | pWait h _ _ | sCommit h _ _ | emptyCommit h _ _ | doneCommit h _ _ | finalCommit h _ _ =>
      simp [Ring.site] at h
  | empty =>
    have hat : LoaderAt L g 2374 := ⟨hw,by decide,by decide⟩
    have hu := rows.loader hg he hat (l := l) rfl
    cases hu with
    | emptyWait _ hl _ => exact hl
    | readyArrive h _ _ _ => cases h
    | readyCopy h _ _ _ => simp [Ring.site] at h

theorem poll_count {Q L X g r} (rows : MbarRows Q L X) (hg : g < L.threads)
    (hw : g % L.block / 32 = Ring.warp r) (s : Fin 3) (k : Nat) :
    V5.okPolls (r.obj L (g / L.block) s) ((X.tr g).take k) =
      visits (r.start Q L (g / L.block)) (roundAt X g k r.site) s := by
  apply slot_count
  intro j e he
  constructor
  · intro h
    obtain ⟨p,q,ac,sc,rfl⟩ := Lib.PollEvent.obj_iff.mp h
    obtain ⟨_,_,_,hi⟩ := wait_info rows hg he
    cases r <;> obtain ⟨_,rfl,rfl,_⟩ := hi
    all_goals
      exact ⟨Lib.PollEvent.at_iff.mpr ⟨_,_,_,_,rfl⟩,
        by simp [Ring.start,Ring.site,slot3,loaderRound,roundAt]⟩
  · rintro ⟨hp,hs⟩
    obtain ⟨l,q,ac,sc,rfl⟩ := Lib.PollEvent.at_iff.mp hp
    have hl := at_slot rows hg hw he
    have hslot : slot3 (r.start Q L (g / L.block) + roundAt X g j r.site) = s := Fin.ext hs
    rw [hslot] at hl
    exact Lib.PollEvent.obj_iff.mpr ⟨_,_,_,_,by rw [hl]⟩

/-- A preloaded empty slot starts one unit later in the MMA-to-loader notification history. -/
@[expose] def preload (Q : Params) (L : Launch) (c : Nat) (s : Fin 3) : Nat :=
  if s.val < Iface.preloadCount Q L c then 1 else 0

private theorem complement (a n : Nat) (ha : a ≤ 3) :
    (1 - (a+n)/3%2)%2 =
      (visits a n (slot3 (a+n)) + (1 - (if (a+n)%3 < a then 1 else 0)))%2 := by
  have hj : (a+n+2-(a+n)%3)/3 = (a+n)/3 := by omega
  unfold visits slot3
  dsimp only
  rw [hj]
  by_cases h : (a+n)%3 < a
  · simp only [h,↓reduceIte]
    have : (a+2-(a+n)%3)/3 = 1 := by omega
    rw [this]
    omega
  · simp only [h,↓reduceIte]
    have : (a+2-(a+n)%3)/3 = 0 := by omega
    rw [this]
    omega

theorem wait_parity {Q L X g k pc q ok acq sc r c s} (rows : MbarRows Q L X) (hg : g < L.threads)
    (he : X.get (g,k) = some ⟨pc,.wait (Ring.obj r L c s) q ok acq sc⟩) :
    q % 2 = (V5.okPolls (r.obj L c s) ((X.tr g).take k) +
      (match r with | .ready => 0 | .empty => 1 - preload Q L c s)) % 2 := by
  obtain ⟨rfl,_,_,hi⟩ := wait_info rows hg he
  cases r with
  | ready =>
    obtain ⟨hw,_,rfl,rfl⟩ := hi
    rw [poll_count (r := .ready) rows hg hw]
    simp only [Ring.start,Ring.site,visits,slot3,Nat.zero_add,Nat.add_zero]
    omega
  | empty =>
    obtain ⟨hw,_,rfl,rfl⟩ := hi
    rw [poll_count (r := .empty) rows hg hw]
    have ha : Iface.preloadCount Q L (g / L.block) ≤ 3 := Nat.min_le_left ..
    exact complement _ _ ha

end PTX.Kernels.InklingRelDecode.Proof.Protocol.KV

end
end

/-! ## Protocol.Mbar.Half -/

section

public section
namespace PTX.Kernels.InklingRelDecode.Proof.Protocol.Mbar
open PTX PTX.V5.Frame PTX.Kernels.InklingRelDecode.Proof.Frame5
open PTX.V5.Core (exists_nth eq_of_count_eq countP_take_mono countP_take_le_length nthEv
  countP_take_succ nthEv_unique exists_nthEv nthEv_spec nthEv_eq nthEv_lt_iff nthEv_spec_of_get
  nthEv_lt)

private theorem exits {Q L m X g k pc} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X)
    (he : X.get (g,k)=some ⟨pc,.exit⟩) :
    3≤((X.tr g).take k).countP (Execution.isBarId 0) := by
  obtain ⟨u,p,uk,get,ord⟩ := Export.exit_final_bar hp hX he
  have mono := V5.Core.countP_take_mono (Execution.isBarId 0) (X.tr g) uk
  rw [List.take_add_one,show (X.tr g)[u]? = _ from get,List.countP_append] at mono
  change _+1≤_ at mono
  omega

private theorem subgroup {Q L m} (hp : Pre Q L m) :
    Finset.range 4 ⊆ Finset.range (CtaBarrier.warps L.block) := by
  simp [CtaBarrier.warps,hp.block]

theorem half_handoff {Q L m X g h i k} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X)
    (same : SameCta L g h) (present : k<(X.tr h).length) (lg : g%L.block<128) (lh : h%L.block<128)
    (before : ((X.tr g).take (i+1)).countP (Execution.isBarId 0)=2)
    (after : 3≤((X.tr h).take k).countP (Execution.isBarId 0)) : baseCausality L X (g,i) (h,k) := by
  have member (x n : Nat) (low : x%L.block<128) :
      x%L.block/32 ∈ BarOrder.Phase.PhGroup L (Finset.range 4) 2 n := by
    unfold BarOrder.Phase.PhGroup
    split <;> simp [CtaBarrier.warps,hp.block] at * <;> omega
  apply BarOrder.Handoff.of_barPhased hX (Export.barZeroSources hp hX) (subgroup hp)
      (Finset.card_range _)
    (by simp [CtaBarrier.warps,hp.block]) (by simp [CtaBarrier.target]) (by simp [hp.block])
    (by decide) (N := 2) (fun _ _ _ _ he => exits hp hX he) same present
    (by omega) before.le (member _ _ lg) (member _ _ lh)

/-- A passed third arrival by a data warp also records the elected initializer's third arrival. -/
theorem half_member {Q L m X g h k pc cnt} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (he : X.get (g,k)=some ⟨pc,.bar 0 cnt .sync⟩)
    (ord : ((X.tr g).take k).countP (Execution.isBarId 0)=2) (pass : k+1<(X.tr g).length)
    (cta : h/L.block=g/L.block) (lg : g%L.block<128) (lh : h%L.block<128) :
    ∃ i p c, X.get (h,i)=some ⟨p,.bar 0 c .sync⟩ ∧
      ((X.tr h).take i).countP (Execution.isBarId 0)=2 := by
  obtain ⟨i,p,c,bar,eq⟩ := BarOrder.Phase.D_member_arrival (f := (g,k)) hX
    (Export.barZeroSources hp hX)
    (subgroup hp) (Finset.card_range _) (by simp [CtaBarrier.warps,hp.block])
    (by simp [CtaBarrier.target]) he pass (Finset.mem_range.mpr (by dsimp; omega)) cta
    (Finset.mem_range.mpr (by omega)) (by
      rintro ⟨j,px,exit⟩
      obtain ⟨i,p,c,mode,_,ev,eq⟩ := BarOrder.nth_bar (q := 2) (exits hp hX exit)
      obtain ⟨rfl,_⟩ := Lib.recorded_bar hX hp.block ev
      exact ⟨i,p,c,ev,eq.trans ord.symm⟩)
  exact ⟨i,p,c,bar,eq.trans ord⟩

end PTX.Kernels.InklingRelDecode.Proof.Protocol.Mbar

end
end

/-! ## Protocol.Shared.GlobalInject -/

section

public section
namespace PTX.Kernels.InklingRelDecode.Proof.Protocol.Shared
open PTX

/-- The pcs of the epilogue's global stores. -/
@[expose]
def IsStoreSite (pc : Nat) : Prop := pc = 2682 ∨ ∃ j : Fin 64, pc = 2751 + j.val + j.val / 2

/-- **Two epilogue stores that overlap are the stores of one thread at one site**, so of one
footprint. -/
theorem store_pair {Q L m X g k g' k' pc pc' a a' bs bs' l} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X)
    (he : X.get (g,k) = some ⟨pc,.wr a bs⟩) (he' : X.get (g',k') = some ⟨pc',.wr a' bs'⟩)
    (site : IsStoreSite pc) (site' : IsStoreSite pc') (ca : a.Covers l) (cb : a'.Covers l) :
    g = g' ∧ a.SameFootprint a' := by
  have hg := V5.Frame.lt_of_get hX he
  have hg' := V5.Frame.lt_of_get hX he'
  obtain ⟨lane,vt,sz,loc⟩ := Export.store_address hp hX hf he site
  obtain ⟨lane',vt',sz',loc'⟩ := Export.store_address hp hX hf he' site'
  have bx := (Lib.coordinate_bounds hp hg).1
  have bx' := (Lib.coordinate_bounds hp hg').1
  have by1 : (L.ctaidOf (g/L.block)).get .y < 2 := (Lib.coordinate_bounds hp hg).2.1
  have by1' : (L.ctaidOf (g'/L.block)).get .y < 2 := (Lib.coordinate_bounds hp hg').2.1
  have bz := (Lib.coordinate_bounds hp hg).2.2
  have bz' := (Lib.coordinate_bounds hp hg').2.2
  have tn := Lib.token_lt hp bz vt
  have tn' := Lib.token_lt hp bz' vt'
  have pos := hp.nTokPos
  have r1 := Lib.rowM_lt (g%L.block)
  have r2 := Lib.rowM_lt (g'%L.block)
  obtain ⟨hl1,hl2,hl3,hl4⟩ := ca
  obtain ⟨hm1,hm2,hm3,hm4⟩ := cb
  have hrowS := fun u => (Lib.rowM_lt u)
  set x := (L.ctaidOf (g/L.block)).get .x with hx_def
  set y := (L.ctaidOf (g/L.block)).get .y with hy_def
  set z := (L.ctaidOf (g/L.block)).get .z with hz_def
  set t := g%L.block with ht_def
  set x' := (L.ctaidOf (g'/L.block)).get .x with hx'_def
  set y' := (L.ctaidOf (g'/L.block)).get .y with hy'_def
  set z' := (L.ctaidOf (g'/L.block)).get .z with hz'_def
  set t' := g'%L.block with ht'_def
  rcases loc with ⟨j,hpc,hloc⟩ | ⟨hpc,hbit,hloc⟩ <;>
    rcases loc' with ⟨j',hpc',hloc'⟩ | ⟨hpc',hbit',hloc'⟩
  · rw [hloc] at hl3 hl4
    rw [hloc'] at hm3 hm4
    simp only [oLoc, heads, headDim, sz] at hl3 hl4 hm3 hm4
    have idx : (((x * Q.nTok + (Q.qStart z + Lib.tokM t)) * 12 + (y * 6 + Lib.rowM t % 6)) * 128 +
        (64 * (t/16%2) + j.val)) = (((x' * Q.nTok + (Q.qStart z' + Lib.tokM t')) * 12 +
        (y' * 6 + Lib.rowM t' % 6)) * 128 + (64 * (t'/16%2) + j'.val)) := by omega
    have eq : oLoc Q x (Q.qStart z + Lib.tokM t) (y * 6 + Lib.rowM t % 6) (64 * (t/16%2) + j.val) =
        oLoc Q x' (Q.qStart z' + Lib.tokM t') (y' * 6 + Lib.rowM t' % 6)
          (64 * (t'/16%2) + j'.val) := by
      simp only [oLoc, heads, headDim]
      rw [idx]
    have jl := j.isLt
    have jl' := j'.isLt
    obtain ⟨hs, hK, hh, hc⟩ := Lib.oLoc_inj pos tn tn' (by omega) (by omega)
      (by omega) (by omega) eq
    obtain ⟨hz, htok⟩ := Lib.request_of_token hp bz bz' vt vt' hK
    simp only [Lib.tokM] at htok
    have row : Lib.rowM t = Lib.rowM t' := by omega
    have hy : y = y' := by omega
    have gg := Lib.thread_of_row hp hg hg' lane lane' hs hy hz row (by omega)
    exact ⟨gg, (by rw [hloc, hloc']; exact eq), by rw [sz, sz']⟩
  · exfalso
    rw [hloc] at hl3 hl4
    rw [hloc'] at hm3 hm4
    have r1 := Lib.oLoc_range (Q := Q) x (Q.qStart z + Lib.tokM t) (y * 6 + Lib.rowM t % 6)
      (64 * (t/16%2) + j.val) bx tn (by simp only [heads]; omega)
      (by simp only [headDim]; have := j.isLt; omega)
    have r2 := Lib.lseLoc_range (Q := Q) x' (Q.qStart z' + Lib.tokM t')
      (y' * 6 + Lib.rowM t' % 6) bx' tn' (by simp only [heads]; omega)
    have ap := hp.oApartLse
    unfold Apart at ap
    simp only [oLoc, lseLoc, heads, headDim, sz, sz'] at hl3 hl4 hm3 hm4 r1 r2
    omega
  · exfalso
    rw [hloc] at hl3 hl4
    rw [hloc'] at hm3 hm4
    have r1 := Lib.lseLoc_range (Q := Q) x (Q.qStart z + Lib.tokM t) (y * 6 + Lib.rowM t % 6)
      bx tn (by simp only [heads]; omega)
    have r2 := Lib.oLoc_range (Q := Q) x' (Q.qStart z' + Lib.tokM t') (y' * 6 + Lib.rowM t' % 6)
      (64 * (t'/16%2) + j'.val) bx' tn' (by simp only [heads]; omega)
      (by simp only [headDim]; have := j'.isLt; omega)
    have ap := hp.oApartLse
    unfold Apart at ap
    simp only [oLoc, lseLoc, heads, headDim, sz, sz'] at hl3 hl4 hm3 hm4 r1 r2
    omega
  · rw [hloc] at hl3 hl4
    rw [hloc'] at hm3 hm4
    simp only [lseLoc, heads, sz] at hl3 hl4 hm3 hm4
    have idx : ((x * Q.nTok + (Q.qStart z + Lib.tokM t)) * 12 + (y * 6 + Lib.rowM t % 6)) =
        ((x' * Q.nTok + (Q.qStart z' + Lib.tokM t')) * 12 + (y' * 6 + Lib.rowM t' % 6)) := by
      omega
    have eq : lseLoc Q x (Q.qStart z + Lib.tokM t) (y * 6 + Lib.rowM t % 6) =
        lseLoc Q x' (Q.qStart z' + Lib.tokM t') (y' * 6 + Lib.rowM t' % 6) := by
      simp only [lseLoc, heads]
      rw [idx]
    obtain ⟨hs, hK, hh⟩ := Lib.lseLoc_inj pos tn tn' (by omega) (by omega) eq
    obtain ⟨hz, htok⟩ := Lib.request_of_token hp bz bz' vt vt' hK
    simp only [Lib.tokM] at htok
    have row : Lib.rowM t = Lib.rowM t' := by omega
    have hy : y = y' := by omega
    have gg := Lib.thread_of_row hp hg hg' lane lane' hs hy hz row (by omega)
    exact ⟨gg, (by rw [hloc, hloc']; exact eq), by rw [sz, sz']⟩

end PTX.Kernels.InklingRelDecode.Proof.Protocol.Shared

end
end

/-! ## Protocol.Warp.ScoreOrder -/

section

namespace PTX.Kernels.InklingRelDecode.Proof.Protocol.Warp
open PTX

/-- Two lanes of a Softmax warp at the score poll in different rounds: the lane in the
earlier round precedes the other lane's poll, by the shuffles of the round between them. -/
public theorem score_ordered {Q L m X g h k j l l' p p' ok ok' a a' sc sc'} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X) (hw : SameWarp L g h)
    (ge : X.get (g,k)=some ⟨1257,.wait l p ok a sc⟩)
    (hh : X.get (h,j)=some ⟨1257,.wait l' p' ok' a' sc'⟩)
    (lt : V5.pollRound 1257 ((X.tr g).take k)<V5.pollRound 1257 ((X.tr h).take j)) :
    V5.PollBefore L kernel X (g,k) (h,j) := by
  have len : j<(X.tr h).length := (List.getElem?_eq_some_iff.mp hh).1
  have x := Softmax.Export.score_shuffles hp hX hf ge
  have y := Softmax.Export.score_shuffles hp hX hf hh
  have cta : g/L.block=h/L.block := hw.1.2.2
  rw [cta] at x
  apply V5.Domain.meet_poll_shfl hX hw ge _ len
  have base := Lib.shflBase_lt lt
  omega

end PTX.Kernels.InklingRelDecode.Proof.Protocol.Warp

end

/-! ## Protocol.KV.Handoff -/

section

public section
namespace PTX.Kernels.InklingRelDecode.Proof.Protocol.KV
open PTX RowCert MbarRow

open Classical in
/-- The warp's elected issuer, defaulting to lane zero before an election. -/
@[expose] noncomputable def leader (L : Launch) (X : Execution) (c w : Nat) : Nat :=
  if h : ∃ g, g < L.threads ∧ g / L.block = c ∧ g % L.block / 32 = w ∧
      Elected (X.tr g) (laneOf L g) then h.choose else c * L.block + 32*w

theorem leader_eq {L m X g} (hX : Consistent L kernel Assumptions.all m X)
    (hg : g < L.threads) (won : Elected (X.tr g) (laneOf L g)) :
    leader L X (g / L.block) (g % L.block / 32) = g := by
  unfold leader
  split
  · rename_i h
    obtain ⟨hh,hc,hw,hel⟩ := h.choose_spec
    obtain ⟨e, he, mask, inst, hk⟩ := hel
    obtain ⟨e', he', mask', inst', hk'⟩ := won
    obtain ⟨k, h1⟩ := elect_of_mem he hk
    obtain ⟨k', h2⟩ := elect_of_mem he' hk'
    have hm := Lib.elect_full hX h1
    have hm' := Lib.elect_full hX h2
    subst mask mask'
    exact V5.Domain.selected_elect_thread_unique hX.elect h1 h2 ⟨⟨hh, hg, hc⟩, hw⟩ rfl rfl
  · rename_i hn
    exact False.elim (hn ⟨g,hg,rfl,rfl,won⟩)

/-- W, MMA election row: executing the guarded empty commit requires a winning election. -/
@[expose] def WonCommit (L : Launch) (X : Execution) : Prop :=
  ∀ {g k sp}, X.get (g,k) = some ⟨2546,.tc (.commit sp)⟩ → Elected (X.tr g) (laneOf L g)

theorem wonCommit {Q L m X} (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (hf : Follow Q L X) : WonCommit L X := by
  intro g k sp he
  obtain ⟨e,hm,hw⟩ := Mma.Export.elected hp hX hf he (fun _ => nofun)
    (by change 2546 ∈ _; decide)
  exact ⟨e,(List.take_sublist k _).subset hm,hw⟩

theorem empty_use {Q L X c g k e s} (rows : MbarRows Q L X) (hg : g < L.threads)
    (he : X.get (g,k) = some e) (hm : RowCert.MbarOf e (Ring.empty.obj L c s)) :
    e.kind = .mbInit (Ring.empty.obj L c s) 1 ∨
    (∃ q, Wait e (Ring.empty.obj L c s) q) ∨
    (e.pc = 2546 ∧ g % L.block / 32 = 7 ∧ Commit e (Ring.empty.obj L c s)) := by
  cases ring_use rows hg he hm with
  | init _ hk => exact .inl hk
  | emptyWait _ _ hk => exact .inr (.inl ⟨_,hk⟩)
  | notify pc hw hk => exact .inr (.inr ⟨pc,hw,hk⟩)

theorem empty_obj {Q L X m} (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (hf : Follow Q L X) (rows : MbarRows Q L X) (hi : Mbar.InitRows L X) (c : Nat) (s : Fin 3) :
    MbarRing.Notify.Obj X (Ring.empty.obj L c s) (leader L X c 7) (Ring.empty.obj L c s)
      (1 - preload Q L c s) := by
  refine MbarRing.Notify.Obj.of_commits hX (Mbar.initFirst hX rows hi _) ?_ ?_
    (fun he _ => Lib.no_copy hX he) (fun he _ => Lib.no_asyncArrive hX he)
    (Lib.no_clc hX) (Lib.no_inval hX) ?_ ?_ (by omega)
  · intro g k pc tx cnt rel sc he
    rcases empty_use rows (V5.Frame.lt_of_get hX he) he rfl with bad | ⟨_,_,bad⟩ | ⟨_,_,_,bad,_⟩
    all_goals cases bad
  · rintro ⟨g,k⟩ pc a sp he hm
    rcases empty_use rows (V5.Frame.lt_of_get hX he) he hm with bad | ⟨_,_,bad⟩ | ⟨_,_,_,bad,_⟩
    all_goals cases bad
  · rintro ⟨g,k⟩ pc sp rank he ht
    have hg := V5.Frame.lt_of_get hX he
    have hmo : RowCert.MbarOf ⟨pc,.tc (.commit sp)⟩ (Ring.empty.obj L c s) := ⟨rank,ht⟩
    rcases empty_use rows hg he hmo with bad | ⟨_,_,bad⟩ | ⟨hp,hw,sp',hk,hl,_⟩
    · cases bad
    · cases bad
    · obtain rfl : pc = 2546 := hp
      obtain rfl := TcKind.commit.inj (Kind.tc.inj hk)
      have hc := use_cta rows hg he hmo
      have hlane := leader_eq hX hg (wonCommit hp hX hf he)
      rw [hc,hw] at hlane
      exact ⟨hlane.symm,hl⟩
  · intro g k pc p ac sc he
    exact wait_parity rows (V5.Frame.lt_of_get hX he) he

end PTX.Kernels.InklingRelDecode.Proof.Protocol.KV

end
end

/-! ## Protocol.KV.CommitBudget -/

section

public section
namespace PTX.Kernels.InklingRelDecode.Proof.Protocol.KV
open PTX MbarRow
open PTX.V5 (okPolls)
open PTX.V5.Core (countP_take_mono countP_take_succ)
open PTX.V5.Domain (commitsTo)

theorem slot_of_commit {Q L m X g j p sp c s} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X)
    (he : X.get (g,j)=some ⟨p,.tc (.commit sp)⟩) (obj : sp.mbar=Ring.empty.obj L c s) :
    p=2546 ∧ g/L.block=c ∧ (V5.pollRound 2510 ((X.tr g).take j)-1)%3=s.val := by
  have warp := Mma.Export.commit_warp hp hX hf he
  obtain ⟨off,rfl,kinds⟩ := Mma.Export.commit hp hX hf warp he
  obtain ⟨_,cta,addr⟩ := Loc.mk.inj obj
  change L.sharedBase+off=L.sharedBase+Iface.kvEmpty s at addr
  have eq := Nat.add_left_cancel addr
  have bound := s.isLt
  rcases kinds with ⟨_,rfl⟩|⟨pc,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩
  all_goals simp only [Iface.kvEmpty,Iface.sReady,Iface.oDone,Iface.oFinal] at eq
  all_goals first | exact ⟨pc,cta,by omega⟩ | omega

/-- Each used empty-slot commit spends a distinct earlier ready poll of the same slot. -/
theorem commit_budget {Q L m X g k sp c s} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X)
    (rows : MbarRows Q L X) (words : RoleBytes L X)
    (he : X.get (g,k)=some ⟨2546,.tc (.commit sp)⟩) (obj : sp.mbar=Ring.empty.obj L c s) :
    ((X.tr g).take k).countP (commitsTo sp.mbar)+1 ≤
      V5.okPolls (Ring.ready.obj L c s) ((X.tr g).take k) := by
  classical
  have warp := Mma.Export.commit_warp hp hX hf he
  obtain ⟨_,rfl,_⟩ := slot_of_commit hp hX hf he obj
  let pv (j : Nat) := V5.pollRound 2510 ((X.tr g).take j)
  let ready (j : Nat) := V5.pollRound 2462 ((X.tr g).take j)
  let l := sp.mbar
  let uses := (Finset.range (k+1)).filter fun j => ((X.tr g)[j]?).any (commitsTo l)
  have info {j : Nat} (hj : j ∈ uses) :
      (∃ a, X.get (g,j)=some ⟨2546,.tc (.commit a)⟩) ∧
      0 < pv j ∧ pv j≤ready k ∧ (pv j-1)%3=s.val := by
    obtain ⟨lt,kind⟩ := Finset.mem_filter.mp hj
    have jk := Finset.mem_range.mp lt
    cases get : (X.tr g)[j]? with
    | none => rw [get] at kind; cases kind
    | some ev =>
      rw [get] at kind
      obtain ⟨a,eq,addr⟩ := MbarRing.Notify.commit_of_commitsTo kind
      obtain ⟨p,kd⟩ := ev
      cases eq
      obtain ⟨rfl,_,slot⟩ := slot_of_commit hp hX hf get (addr.trans obj)
      obtain ⟨pos,spent⟩ := Mma.Export.empty_poll_bounds hp hX hf warp get
      have le := countP_take_mono (V5.okPollAt 2462) (X.tr g) (show j≤k by omega)
      exact ⟨⟨_,get⟩,pos,spent.trans le,slot⟩
  have budget : uses.card ≤ (Finset.range (visits 0 (ready k) s)).card := by
    apply Finset.card_le_card_of_injOn (fun j => (pv j-1)/3)
    · intro j hj
      obtain ⟨_,pos,le,slot⟩ := info hj
      apply Finset.mem_range.mpr
      change (pv j-1)/3 < visits 0 (ready k) s
      unfold visits
      have := s.isLt
      omega
    · intro j hj v hv same
      obtain ⟨⟨_,first⟩,pos,_,slot⟩ := info hj
      obtain ⟨⟨_,last⟩,pos',_,slot'⟩ := info hv
      apply Mma.Export.empty_unique hp hX hf words warp first last
      change pv j=pv v
      change (pv j-1)/3=(pv v-1)/3 at same
      omega
  have cn := MbarRing.Slot.countP_take_card (X.tr g) (commitsTo l) (k+1)
  change _=uses.card at cn
  rw [←cn,countP_take_succ he (by simp [l,commitsTo]),Finset.card_range] at budget
  exact budget.trans_eq (poll_count (r := .ready) rows (V5.Frame.lt_of_get hX he) warp s k).symm

/-- **The empty commits of a prefix spend distinct early ordinals**: those before `k` of
slot `s`, all of ordinal at most `T`, number at most the visits of the first `T` ordinals. -/
theorem commits_visits {Q L m X g k T c s} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X) (words : RoleBytes L X)
    (warp : g%L.block/32=7) (cta : g/L.block=c)
    (bound : ∀ j, j<k → ∀ sp, X.get (g,j)=some ⟨2546,.tc (.commit sp)⟩ →
      V5.pollRound 2510 ((X.tr g).take j) ≤ T) :
    ((X.tr g).take k).countP (commitsTo (Ring.empty.obj L c s)) ≤ visits 0 T s := by
  classical
  subst cta
  let pv (j : Nat) := V5.pollRound 2510 ((X.tr g).take j)
  let l := Ring.empty.obj L (g/L.block) s
  let uses := (Finset.range k).filter fun j => ((X.tr g)[j]?).any (commitsTo l)
  have info {j : Nat} (hj : j ∈ uses) :
      (∃ a, X.get (g,j)=some ⟨2546,.tc (.commit a)⟩) ∧
      0 < pv j ∧ pv j≤T ∧ (pv j-1)%3=s.val := by
    obtain ⟨lt,kind⟩ := Finset.mem_filter.mp hj
    have jk := Finset.mem_range.mp lt
    cases get : (X.tr g)[j]? with
    | none => rw [get] at kind; cases kind
    | some ev =>
      rw [get] at kind
      obtain ⟨a,eq,addr⟩ := MbarRing.Notify.commit_of_commitsTo kind
      obtain ⟨p,kd⟩ := ev
      cases eq
      obtain ⟨rfl,_,slot⟩ := slot_of_commit hp hX hf get addr
      obtain ⟨pos,_⟩ := Mma.Export.empty_poll_bounds hp hX hf warp get
      exact ⟨⟨_,get⟩,pos,bound j jk _ get,slot⟩
  have budget : uses.card ≤ (Finset.range (visits 0 T s)).card := by
    apply Finset.card_le_card_of_injOn (fun j => (pv j-1)/3)
    · intro j hj
      obtain ⟨_,pos,le,slot⟩ := info hj
      apply Finset.mem_range.mpr
      change (pv j-1)/3 < visits 0 T s
      unfold visits
      have := s.isLt
      omega
    · intro j hj v hv same
      obtain ⟨⟨_,first⟩,pos,_,slot⟩ := info hj
      obtain ⟨⟨_,last⟩,pos',_,slot'⟩ := info hv
      apply Mma.Export.empty_unique hp hX hf words warp first last
      change pv j=pv v
      change (pv j-1)/3=(pv v-1)/3 at same
      omega
  have cn := MbarRing.Slot.countP_take_card (X.tr g) (commitsTo l) k
  change _=uses.card at cn
  rw [cn]
  simpa using budget

/-- **An MMA read has a ready poll beyond its empty commits**: if all commits before it have
ordinal at most `T`, and the issue sits after the ready poll of ordinal `n ≥ T` of slot `s`. -/
theorem read_credit {Q L m X g k T n c s} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X) (words : RoleBytes L X)
    (rows : MbarRows Q L X) (hg : g<L.threads)
    (warp : g%L.block/32=7) (cta : g/L.block=c)
    (bound : ∀ j, j<k → ∀ sp, X.get (g,j)=some ⟨2546,.tc (.commit sp)⟩ →
      V5.pollRound 2510 ((X.tr g).take j) ≤ T)
    (le : T ≤ n) (lt : n<V5.pollRound 2462 ((X.tr g).take k)) (slot : n%3=s.val) :
    ((X.tr g).take k).countP (commitsTo (Ring.empty.obj L c s))+1 ≤
      V5.okPolls (Ring.ready.obj L c s) ((X.tr g).take k) := by
  have commits := commits_visits (s := s) hp hX hf words warp cta bound
  subst cta
  have count := poll_count (r := .ready) rows hg warp s k
  change V5.okPolls _ _ = visits 0 (V5.pollRound 2462 ((X.tr g).take k)) s at count
  rw [count]
  unfold visits at commits ⊢
  have := s.isLt
  omega

end PTX.Kernels.InklingRelDecode.Proof.Protocol.KV

end
end

/-! ## Protocol.KV.Obj -/

section

public section
namespace PTX.Kernels.InklingRelDecode.Proof.Protocol.KV
open PTX

@[expose] def emptyLoc (L : Launch) (c : Nat) (s : Fin 3) : Loc :=
  ⟨.shared,c,L.sharedBase + Iface.kvEmpty s⟩

private theorem target_one {c off : Nat} {rank : Fin 16} {obj : Loc}
    (ht : TcCommit.target ⟨.one, ⟨.shared,c,off⟩, 1, c, 1⟩ rank = some obj) :
    rank = 0 ∧ obj = ⟨.shared,c,off⟩ := by
  unfold TcCommit.target at ht
  split at ht <;> try contradiction
  rename_i h
  obtain rfl : rank = 0 := Fin.ext (by have : rank.val < 1 := h.1; omega)
  exact ⟨rfl, (Option.some.inj ht).symm⟩

variable {Q : Params} {L : Launch} {m : Mem0} {X : Execution} {g k pc c : Nat}
  {sp : TcCommit.Spec} {s : Fin 3} {rank : Fin 16}

/-- The empty slot's notification is the PV commit of its own CTA, at rank zero.
Its ordinal is the ordinal of the P block that the producer just consumed. -/
theorem empty_commit (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (hF : Follow Q L X) (hw : g % L.block / 32 = 7)
    (he : X.get (g,k) = some ⟨pc,.tc (.commit sp)⟩)
    (ht : TcCommit.target sp rank = some (emptyLoc L c s)) :
    pc = 2546 ∧ g / L.block = c ∧ rank = 0 ∧ sp.mbar = emptyLoc L c s ∧
      s.val = (V5.pollRound 2510 ((X.tr g).take k) - 1) % 3 := by
  obtain ⟨off,rfl,hp'⟩ := Mma.Export.commit hp hX hF hw he
  obtain ⟨hr,ho⟩ := target_one ht
  obtain ⟨_,hc,ha⟩ := Loc.mk.inj ho
  change c = g / L.block at hc
  change L.sharedBase + (213248 + 8*s.val) = L.sharedBase + off at ha
  have hs := s.isLt
  rcases hp' with ⟨_,rfl⟩ | ⟨hpc,rfl⟩ | ⟨_,rfl⟩ | ⟨_,rfl⟩
  · unfold Iface.sReady at ha
    omega
  · exact ⟨hpc,hc.symm,hr,ho.symm,by dsimp [Iface.kvEmpty] at ha; omega⟩
  · unfold Iface.oDone at ha
    omega
  · unfold Iface.oFinal at ha
    omega

theorem no_ready_commit (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (hF : Follow Q L X) (hw : g % L.block / 32 = 7)
    (he : X.get (g,k) = some ⟨pc,.tc (.commit sp)⟩) :
    TcCommit.target sp rank ≠ some (Iface.kvReadyLoc L c s) := by
  intro ht
  obtain ⟨off,rfl,hp'⟩ := Mma.Export.commit hp hX hF hw he
  obtain ⟨_,ho⟩ := target_one ht
  obtain ⟨_,_,ha⟩ := Loc.mk.inj ho
  change L.sharedBase + (213216 + 8*s.val) = L.sharedBase + off at ha
  have hs := s.isLt
  rcases hp' with ⟨_,rfl⟩ | ⟨_,rfl⟩ | ⟨_,rfl⟩ | ⟨_,rfl⟩ <;>
    simp only [Iface.sReady, Iface.kvEmpty, Iface.oDone, Iface.oFinal] at ha <;> omega

end PTX.Kernels.InklingRelDecode.Proof.Protocol.KV

end
end

/-! ## Protocol.Warp.PollAgree -/

section

namespace PTX.Kernels.InklingRelDecode.Proof.Protocol.Warp
open PTX

variable {Q : Params} {L : Launch} {m : Mem0} {X : Execution} {g h k j pc p p' : Nat}
  {l l' : Loc} {ok a ok' a' : Bool} {sc sc' : MbarScope}

private theorem ordered (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (hf : Follow Q L X) (hw : SameWarp L g h) (high : 6≤g%L.block/32)
    (ge : X.get (g,k)=some ⟨pc,.wait l p ok a sc⟩)
    (hh : X.get (h,j)=some ⟨pc,.wait l' p' ok' a' sc'⟩)
    (lt : V5.pollRound pc ((X.tr g).take k)<V5.pollRound pc ((X.tr h).take j)) :
    V5.PollBefore L kernel X (g,k) (h,j) := by
  have len : j < (X.tr h).length := (List.getElem?_eq_some_iff.mp hh).1
  rcases Export.worker_poll_pc hp hX hf high ge with ⟨ld,rfl⟩|⟨mma,pcs⟩
  · have x := Loader.Export.poll_elections hp hX hf ld ge
    have y := Loader.Export.poll_elections hp hX hf (hw.2 ▸ ld) hh
    have ord : ElectOrdinal L X :=
      electOrdinal hX (ElectMutual.of_full (fun he => Lib.elect_full hX he))
    exact V5.Domain.meet_elect hX ord
      hw ge rfl rfl (by omega) len (fun he => Lib.elect_full hX he)
  · have x := Mma.Export.poll_shuffles hp hX hf mma ge (fun _ => nofun) pcs
    have y := Mma.Export.poll_shuffles hp hX hf (hw.2 ▸ mma) hh (fun _ => nofun) pcs
    apply V5.Domain.meet_poll_shfl hX hw ge _ len
    dsimp only at x y
    rw [hw.1.2.2] at x
    rcases pcs with rfl|rfl <;> simp at x y <;> omega

/-- The worker restriction of V5.PollSynced. A selected branch needs ordering only
when the two lanes observe different objects. -/
public theorem pollAgree (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (hf : Follow Q L X) (hw : SameWarp L g h) (high : 6≤g%L.block/32)
    (ge : X.get (g,k)=some ⟨pc,.wait l p ok a sc⟩)
    (hh : X.get (h,j)=some ⟨pc,.wait l' p' ok' a' sc'⟩)
    (diff : l≠l' ∨ Assumptions.all.any (·.uniPoll (pc+1))=false) :
    V5.PollBefore L kernel X (g,k) (h,j) ∨ V5.PollBefore L kernel X (h,j) (g,k) := by
  rcases Nat.lt_trichotomy (V5.pollRound pc ((X.tr g).take k))
      (V5.pollRound pc ((X.tr h).take j)) with lt|eq|gt
  · exact .inl (ordered hp hX hf hw high ge hh lt)
  · exfalso
    rcases Export.worker_poll_pc hp hX hf high ge with ⟨ld,rfl⟩|⟨mma,pcs⟩
    · have selected : Assumptions.all.any (·.uniPoll (2374+1))=true := by decide +kernel
      have x := (Loader.Export.poll hp hX hf ld (.inl ge)).1
      have y := (Loader.Export.poll hp hX hf (hw.2 ▸ ld) (.inl hh)).1
      simp only [Iface.kvEmpty,hw.1.2.2,eq] at x
      simp only [Iface.kvEmpty] at y
      exact diff.elim (fun ne => ne (x.trans y.symm)) (fun no => by simp [selected] at no)
    · obtain ⟨_,_,x⟩ := Mma.Export.poll hp hX hf mma pcs (.inl ge)
      obtain ⟨_,_,y⟩ := Mma.Export.poll hp hX hf (hw.2 ▸ mma) pcs (.inl hh)
      simp only [Iface.kvReadyLoc,Iface.kvReady,Iface.pReady,hw.1.2.2,eq] at x
      simp only [Iface.kvReadyLoc,Iface.kvReady,Iface.pReady] at y
      have eqObj : l=l' := by
        rcases x with ⟨a,b,_⟩|⟨a,b,_⟩ <;> rcases y with ⟨c,d,_⟩|⟨c,d,_⟩ <;>
          first | exact b.trans d.symm | omega
      have selected : Assumptions.all.any (·.uniPoll (pc+1))=true := by
        rcases pcs with rfl|rfl <;> decide +kernel
      exact diff.elim (fun ne => ne eqObj) (fun no => by simp [selected] at no)
  · exact .inr (ordered hp hX hf (V5.sameWarp_symm hw) (hw.2 ▸ high) hh ge gt)

end PTX.Kernels.InklingRelDecode.Proof.Protocol.Warp

end

/-! ## Protocol.KV.Decl -/

section

public section
namespace PTX.Kernels.InklingRelDecode.Proof.Protocol.KV
open PTX
open PTX.V5 (arrivesOn)

/-- Distinct missing preload issues receive distinct out-of-trace positions. -/
@[expose] noncomputable def position (X : Execution) (g : Nat) (f : Event → Bool) (n : Nat) :=
  if n < (X.tr g).countP f then nthEv X f g n else (X.tr g).length + n

theorem position_at {X g k f e} (he : Execution.get X (g,k) = some e) (hf : f e = true) :
    position X g f (((X.tr g).take k).countP f) = k := by
  have hn := nthEv_eq he hf
  have hl := (List.getElem?_eq_some_iff.mp he).1
  have hc := (nthEv_lt_iff (X := X) (p := f) (g := g)).mp (hn ▸ hl)
  simpa [position,hc] using hn

theorem position_injective (X : Execution) (g : Nat) (f : Event → Bool) :
    Function.Injective (position X g f) := by
  intro i j hij
  by_cases hi : i < (X.tr g).countP f <;> by_cases hj : j < (X.tr g).countP f
  all_goals simp only [position,hi,hj,↓reduceIte] at hij
  · obtain ⟨_,_,_,ci⟩ := nthEv_spec (X := X) hi
    obtain ⟨_,_,_,cj⟩ := nthEv_spec (X := X) hj
    rw [← ci,← cj,hij]
  · have := nthEv_lt_iff.mpr hi
    omega
  · have := nthEv_lt_iff.mpr hj
    omega
  · omega

@[expose]
noncomputable def preCopy (L : Launch) (X : Execution) (c : Nat) (s : Fin 3) (i : Fin 8) : EvId :=
  let g := leader L X c (i.val / 4)
  (g,position X g (issuesTo (Ring.ready.obj L c s)) (i.val % 4))

@[expose]
noncomputable def decl (Q : Params) (L : Launch) (X : Execution) (c : Nat) : SingleTmaRing.Decl :=
  { depth := 3, full := Ring.ready.obj L c, empty := Ring.empty.obj L c
    ap := c*L.block + 192, cp := leader L X c 6, cm := leader L X c 7
    n := 8, bytes := 8192, δ := preload Q L c
    pArr := fun s => (c*L.block,position X (c*L.block) (V5.arrivesOn (Ring.ready.obj L c s)) 0)
    pCp := preCopy L X c }

theorem leader_warp {Q L m X c w} (hp : Pre Q L m) (hc : c < L.grid) (hw : w < 8) :
    let g := leader L X c w
    g < L.threads ∧ g / L.block = c ∧ g % L.block / 32 = w := by
  unfold leader
  split
  · rename_i h
    obtain ⟨hg,hh,hr,_⟩ := h.choose_spec
    exact ⟨hg,hh,hr⟩
  · simp only [Launch.threads,hp.block]
    omega

theorem precopy_inj {Q L m X c} (hp : Pre Q L m) (hc : c < L.grid) (s : Fin 3) :
    Function.Injective (preCopy L X c s) := by
  intro i j h
  have ⟨hg,hk⟩ := Prod.mk.inj h
  obtain ⟨_,_,hwi⟩ := leader_warp (X := X) hp hc (by omega : i.val/4 < 8)
  obtain ⟨_,_,hwj⟩ := leader_warp (X := X) hp hc (by omega : j.val/4 < 8)
  rw [hg,hwj] at hwi
  rw [hg] at hk
  have hmod := position_injective _ _ _ hk
  apply Fin.ext
  omega

end PTX.Kernels.InklingRelDecode.Proof.Protocol.KV

end
end

/-! ## Protocol.KV.EmptyCount -/

section

public section

/-! # The empty commits before an issue are counted exactly

If every ordinal up to `T` has its empty commit before position `k`, and none has a larger
ordinal, the commits to slot `s` before `k` are those of the `T` first ordinals of the slot. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Protocol.KV
open PTX MbarRow
open PTX.V5.Domain (commitsTo)

theorem empty_count {Q L m X g k T c s} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X) (words : RoleBytes L X)
    (warp : g%L.block/32=7) (cta : g/L.block=c)
    (below : ∀ j, j<k → ∀ sp, X.get (g,j)=some ⟨2546,.tc (.commit sp)⟩ →
      V5.pollRound 2510 ((X.tr g).take j) ≤ T)
    (exist : ∀ o, 1 ≤ o → o ≤ T → ∃ j < k, ∃ sp,
      X.get (g,j)=some ⟨2546,.tc (.commit sp)⟩ ∧ V5.pollRound 2510 ((X.tr g).take j) = o) :
    ((X.tr g).take k).countP (commitsTo (Ring.empty.obj L c s)) = visits 0 T s := by
  classical
  refine le_antisymm (commits_visits hp hX hf words warp cta below) ?_
  have pick : ∀ u : Nat, u < visits 0 T s → ∃ j < k, ((X.tr g)[j]?).any
      (commitsTo (Ring.empty.obj L c s)) = true ∧
        V5.pollRound 2510 ((X.tr g).take j) = 3*u+s+1 := by
    intro u hu
    have := s.isLt
    unfold visits at hu
    obtain ⟨j,jk,sp,get,ord⟩ := exist (3*u+s+1) (by omega) (by omega)
    refine ⟨j,jk,?_,ord⟩
    obtain ⟨off,rfl,kinds⟩ := Mma.Export.commit hp hX hf warp get
    obtain ⟨-,addr⟩ : 2546 = 2546 ∧ off =
      Iface.kvEmpty ⟨(V5.pollRound 2510 ((X.tr g).take j) - 1) % 3,
      by omega⟩ := by
      rcases kinds with ⟨h,-⟩|h|⟨h,-⟩|⟨h,-⟩
      · cases h
      · exact h
      · cases h
      · cases h
    subst cta
    rw [show (X.tr g)[j]? = _ from get]
    simp only [Option.any_some, commitsTo, Ring.obj, Ring.offset, decide_eq_true_eq]
    rw [addr]
    congr 3
    ext
    simp only
    omega
  choose! J hJ using pick
  let uses := (Finset.range k).filter fun j => ((X.tr g)[j]?).any (commitsTo (Ring.empty.obj L c s))
  have card : (Finset.range (visits 0 T s)).card ≤ uses.card := by
    apply Finset.card_le_card_of_injOn J
    · intro u hu
      obtain ⟨lt,kind,-⟩ := hJ u (Finset.mem_range.mp hu)
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr lt,kind⟩
    · intro u hu v hv same
      obtain ⟨-,-,o1⟩ := hJ u (Finset.mem_range.mp hu)
      obtain ⟨-,-,o2⟩ := hJ v (Finset.mem_range.mp hv)
      have := o1.symm.trans (same ▸ o2)
      omega
  rw [MbarRing.Slot.countP_take_card]
  simpa using card

end PTX.Kernels.InklingRelDecode.Proof.Protocol.KV

end
end

/-! ## Protocol.KV.PacketBudget -/

section

public section
namespace PTX.Kernels.InklingRelDecode.Proof.Protocol.KV
open PTX MbarRow
open PTX.V5.Core (exists_nth eq_of_count_eq countP_take_mono countP_take_le_length nthEv
  countP_take_succ nthEv_unique exists_nthEv nthEv_spec nthEv_eq nthEv_lt_iff nthEv_spec_of_get
  nthEv_lt)


/-- Count events by their distinct packet site and slot visit. The trace may end in the
middle of the packet, and the first recurrent block need not use slot zero. -/
theorem packet_budget {Q L m X g k e s} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X)
    (rows : MbarRows Q L X) (words : RoleBytes L X) (warp : g%L.block/32=6)
    (he : X.get (g,k)=some e) (f : Event → Bool) (endUse : f e) (pcs : List Nat)
    (subset : ∀ p ∈ pcs, p ∈ [2378,2389,2391,2394,2396,2404,2406,2410,2412])
    (shape : ∀ {j v}, X.get (g,j)=some v → f v →
      let n := V5.pollRound 2374 ((X.tr g).take j)
      v.pc ∈ pcs ∧ (∀ z, v.kind≠.ub z) ∧ v.counts ∧ 0<n ∧
        (Iface.preloadCount Q L (g/L.block)+n-1)%3=s.val) :
    ((X.tr g).take k).countP f+1 ≤ pcs.toFinset.card *
      V5.okPolls (Ring.empty.obj L (g/L.block) s) ((X.tr g).take k) := by
  classical
  let n (j : Nat) := V5.pollRound 2374 ((X.tr g).take j)
  let pre := Iface.preloadCount Q L (g/L.block)
  let ordinal (j : Nat) := (pre+n j+2-s.val)/3-(pre+2-s.val)/3-1
  let used := (Finset.range (k+1)).filter fun j => ((X.tr g)[j]?).any f
  let pc (j : Nat) := ((X.tr g)[j]?.map Event.pc).getD 0
  have info {j : Nat} (mem : j ∈ used) : ∃ v, X.get (g,j)=some v ∧ f v ∧ pc j=v.pc ∧ j≤k := by
    obtain ⟨lt,ok⟩ := Finset.mem_filter.mp mem
    cases get : (X.tr g)[j]? with
    | none => rw [get] at ok; cases ok
    | some v =>
      rw [get] at ok
      exact ⟨v,get,ok,by simp [pc,get],Nat.le_of_lt_succ (Finset.mem_range.mp lt)⟩
  have upper : used.card ≤ (pcs.toFinset ×ˢ Finset.range (visits pre (n k) s)).card := by
    apply Finset.card_le_card_of_injOn (fun j => (pc j,ordinal j))
    · intro j hj
      obtain ⟨v,get,use,site,le⟩ := info hj
      obtain ⟨hit,_,_,pos,slot⟩ := shape get use
      apply Finset.mem_product.mpr
      refine ⟨List.mem_toFinset.mpr (show pc j ∈ pcs from site.symm ▸ hit),Finset.mem_range.mpr ?_⟩
      change 0<n j at pos
      change (pre+n j-1)%3=s.val at slot
      have mono : n j≤n k := countP_take_mono _ _ le
      change ordinal j < visits pre (n k) s
      unfold ordinal visits
      have := s.isLt
      omega
    · intro j hj i hi eq
      obtain ⟨v,get,use,site,_⟩ := info hj
      obtain ⟨w,get',use',site',_⟩ := info hi
      obtain ⟨hit,nu,counts,pos,slot⟩ := shape get use
      obtain ⟨_,nu',counts',pos',slot'⟩ := shape get' use'
      obtain ⟨pcEq,ordEq⟩ := Prod.mk.inj eq
      apply Loader.Export.packet_unique hp hX hf words warp get get' (subset _ hit)
        (site.symm.trans (pcEq.trans site')) nu nu' counts counts'
      change 0<n j at pos
      change 0<n i at pos'
      change (pre+n j-1)%3=s.val at slot
      change (pre+n i-1)%3=s.val at slot'
      change ordinal j=ordinal i at ordEq
      unfold ordinal at ordEq
      change n j=n i
      have := s.isLt
      omega
  have card := MbarRing.Slot.countP_take_card (X.tr g) f (k+1)
  change _=used.card at card
  rw [←card,countP_take_succ he endUse,Finset.card_product,Finset.card_range] at upper
  rw [poll_count (r := .empty) rows (V5.Frame.lt_of_get hX he) warp s k]
  exact upper

end PTX.Kernels.InklingRelDecode.Proof.Protocol.KV

end
end

/-! ## Protocol.Warp.PollSync -/

section

namespace PTX.Kernels.InklingRelDecode.Proof.Protocol.Warp
open PTX MbarRow

private theorem poll_object {Q L X g k pc l q ok a sc} (rows : MbarRows Q L X) (hg : g<L.threads)
    (he : X.get (g,k)=some ⟨pc,.wait l q ok a sc⟩) :
    (pc=1257 → l=loc L g (Iface.sReady (slot2 (roundAt X g k 1257)))) ∧
    (pc=2239 → l=loc L g Iface.oDone) ∧ (pc=2565 → l=loc L g Iface.oFinal) := by
  have use := mbar_use rows hg he (show RowCert.MbarOf ⟨pc,.wait l q ok a sc⟩ l from rfl)
  refine ⟨fun h => ?_,fun h => ?_,fun h => ?_⟩ <;> subst h <;>
    rcases use with ⟨_,u⟩|⟨_,u⟩|⟨_,u⟩|⟨_,u⟩|⟨_,u⟩|⟨_,u⟩|⟨_,u⟩ <;> cases u <;>
    first | assumption | omega | (exfalso; simp_all [RowCert.Arrive, RowCert.Issue])

/-- **Every pair of polls of two lanes of a warp is ordered when it needs to be**: the worker
warps by `pollAgree`, the Softmax warps' score poll by the shuffles between rounds, and the
done and final polls name one object, which the poll-agree assumption exempts. -/
public theorem poll_synced {Q L m X} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X) (rows : MbarRows Q L X) :
    V5.PollSynced L kernel Assumptions.all X := by
  intro g h k k' pc l l' p p' ok ok' acq acq' sc sc' hg hh hgh hw he he' hpb hd
  have cta : g/L.block=h/L.block := hw.1.2.2
  have sites := (Lib.poll_site hX he).1
  simp only [Lib.pollSites,List.mem_cons,List.not_mem_nil,or_false] at sites
  have place := rows.place hg he (show RowCert.MbarOf ⟨pc,.wait l p ok acq sc⟩ l from rfl)
  by_cases wk : pc=2374 ∨ pc=2462 ∨ pc=2510
  · have high : 6≤g%L.block/32 := by
      rcases place with a|a|a|a|a|a|a <;>
        simp only [StartupAt,PrologueAt,SoftmaxAt,EpilogueAt,DispatchAt,LoaderAt,MmaAt] at a <;>
        omega
    exact pollAgree hp hX hf hw high he he' hd
  have pcs : pc=1257 ∨ pc=2239 ∨ pc=2565 := by omega
  have same {n : Nat} (h1 : l=loc L g n) (h2 : l'=loc L h n) : l=l' := by
    rw [h1,h2]; simp only [loc,cta]
  have selected : Assumptions.all.any (·.uniPoll (pc+1))=true := by
    rcases pcs with rfl|rfl|rfl <;> decide +kernel
  have close (eq : l=l') : V5.PollBefore L kernel X (g,k) (h,k') ∨
      V5.PollBefore L kernel X (h,k') (g,k) := by
    rcases hd with ne|no
    · exact (ne eq).elim
    · rw [selected] at no; cases no
  rcases pcs with rfl|rfl|rfl
  · rcases Nat.lt_trichotomy (V5.pollRound 1257 ((X.tr g).take k))
        (V5.pollRound 1257 ((X.tr h).take k')) with lt|eq|gt
    · exact .inl (score_ordered hp hX hf hw he he' lt)
    · have o1 := (poll_object rows hg he).1 rfl
      have o2 := (poll_object rows hh he').1 rfl
      have r : roundAt X g k 1257=roundAt X h k' 1257 := eq
      rw [r] at o1
      exact close (same o1 o2)
    · exact .inr (score_ordered hp hX hf (V5.sameWarp_symm hw) he' he gt)
  · exact close (same ((poll_object rows hg he).2.1 rfl) ((poll_object rows hh he').2.1 rfl))
  · exact close (same ((poll_object rows hg he).2.2 rfl) ((poll_object rows hh he').2.2 rfl))

end PTX.Kernels.InklingRelDecode.Proof.Protocol.Warp

end

/-! ## Protocol.Warp.Leader -/

section

public section
namespace PTX.Kernels.InklingRelDecode.Proof.Protocol.Warp
open PTX

/-- The chosen producer wins all elections in its trace, also when that trace has none.
An observed election supplies the actual winning lane through its dependency on the mask. -/
theorem leader_wins {Q L m X c w} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hc : c<L.grid) (hw : w<8) :
    let y := KV.leader L X c w
    ElectLead L y (X.tr y) := by
  dsimp only
  let y := KV.leader L X c w
  obtain ⟨hy,cta,warp⟩ := KV.leader_warp (X := X) hp hc hw
  intro ev mem mask inst ld kind
  obtain ⟨j,he⟩ := elect_of_mem mem kind
  have member := (hX.elect.1 _ _ _ _ _ he).2.2
  obtain ⟨_,_,k,p,ld',rfl,partner⟩ := elect_ready hX he _ (elect_need_mem he member)
  let t := warpLane L y ld
  have hl : ld<32 := member.1
  have tid : laneOf L t=ld ∧ t/L.block=c ∧ t%L.block/32=w := by
    change y/L.block=c at cta
    change y%L.block/32=w at warp
    simp only [t,warpLane,laneOf,hp.block] at *
    omega
  have ht := (hX.elect.1 _ _ _ _ _ partner).1
  have same : SameWarp L y t := ⟨⟨hy,ht,cta.trans tid.2.1.symm⟩,warp.trans tid.2.2.symm⟩
  have eq := (hX.elect.2.1 _ _ _ _ _ _ _ _ _ he partner same).2.2.1
  have elect : Elected (X.tr t) (laneOf L t) :=
    ⟨_,List.mem_of_getElem? (show (X.tr t)[k]?=_ from partner),mask,inst,
      congrArg (Kind.elect mask inst) (eq.symm.trans tid.1.symm)⟩
  have sel := KV.leader_eq hX ht elect
  rw [tid.2.1,tid.2.2] at sel
  exact tid.1.symm.trans (congrArg (laneOf L) sel.symm)

end PTX.Kernels.InklingRelDecode.Proof.Protocol.Warp

end
end

/-! ## Protocol.KV.LoaderBudget -/

section

public section
namespace PTX.Kernels.InklingRelDecode.Proof.Protocol.KV
open PTX MbarRow

private theorem worker_use {Q L X g j v l} (rows : MbarRows Q L X) (lt : g<L.threads)
    (warp : g%L.block/32=6) (get : X.get (g,j)=some v) (obj : RowCert.MbarOf v l) :
    LoaderUse Q L X g j v l := by
  cases mbar_use rows lt get obj with
  | startup _ h | dispatch _ h => cases h
  | prologue h _ | softmax h _ | epilogue h _ | mma h _ => have := h.1; omega
  | loader _ h => exact h

private theorem slot {L g j c s} (addr : Ring.ready.obj L c s=loc L g (Iface.kvReady (slot3 j))) :
    j%3=s.val := by
  obtain ⟨_,_,h⟩ := Loc.mk.inj addr
  change L.sharedBase+Iface.kvReady s=L.sharedBase+Iface.kvReady (slot3 j) at h
  simp only [Iface.kvReady,slot3,Nat.add_left_cancel_iff] at h
  omega

private theorem issuer {Q L X g k c s n tx rel sc} (rows : MbarRows Q L X)
    (hg : g<L.threads)
    (he : X.get (g,k)=some ⟨2378,.arrive (Ring.ready.obj L c s) tx n rel sc⟩) :
    g%L.block/32=6 := by
  cases mbar_use rows hg he (l := Ring.ready.obj L c s) rfl with
  | startup _ h | dispatch _ h => cases h
  | prologue h _ | softmax h _ | epilogue h _ | mma h _ =>
    have bounds := h.2; dsimp only at bounds; omega
  | loader h _ => exact h.1

theorem arrival_budget {Q L m X g k c s tx n rel sc} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X)
    (rows : MbarRows Q L X) (words : RoleBytes L X)
    (he : X.get (g,k)=some ⟨2378,.arrive (Ring.ready.obj L c s) tx n rel sc⟩) :
    g=c*L.block+192 ∧ V5.arrivals (Ring.ready.obj L c s) ((X.tr g).take k)+1≤
      V5.okPolls (Ring.empty.obj L c s) ((X.tr g).take k) := by
  have lt := V5.Frame.lt_of_get hX he
  have warp := issuer rows lt he
  have cta := use_cta rows lt he (r := .ready) rfl
  have lane := Loader.Export.announce_lane hp hX hf warp he
  change g%L.block%32=0 at lane
  refine ⟨?_,?_⟩
  · have sum := Nat.div_add_mod g L.block
    rw [cta,Nat.mul_comm] at sum
    omega
  · let l := Ring.ready.obj L c s
    have budget := packet_budget (s := s) hp hX hf rows words warp he (V5.arrivesOn l)
      (by simp [l,V5.arrivesOn,sourceArrive]) [2378] (by decide) (by
        intro j v get use
        obtain ⟨p,kind⟩ := v
        cases kind <;> simp [V5.arrivesOn,sourceArrive] at use
        cases worker_use rows lt warp get (l := l) (use ▸ rfl) with
        | emptyWait _ _ h => obtain ⟨_,h⟩ := h; cases h
        | readyCopy _ _ _ h => obtain ⟨_,_,h,_⟩ := h; cases h
        | readyArrive pc pos addr _ => exact ⟨List.mem_singleton.mpr pc,by simp,rfl,pos,slot addr⟩)
    rw [cta] at budget
    simpa [V5.arrivals,l] using budget

private def copies := [2389,2391,2394,2396,2404,2406,2410,2412]

theorem issue_budget {Q L m X g k p a sp c s} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X)
    (rows : MbarRows Q L X) (words : RoleBytes L X) (warp : g%L.block/32=6)
    (he : X.get (g,k)=some ⟨p,.tensorIssue a sp⟩) (obj : sp.mbar=Ring.ready.obj L c s) :
    ((X.tr g).take k).countP (issuesTo sp.mbar)+1≤
      8*V5.okPolls (Ring.empty.obj L c s) ((X.tr g).take k) := by
  have lt := V5.Frame.lt_of_get hX he
  have cta := use_cta rows lt he obj
  have budget := packet_budget (s := s) hp hX hf rows words warp he (issuesTo sp.mbar)
    (by simp [issuesTo]) copies (by decide) (by
      intro j v get use
      obtain ⟨p,kind⟩ := v
      cases kind <;> simp [issuesTo] at use
      cases worker_use rows lt warp get (use.trans obj) with
      | emptyWait _ _ h => obtain ⟨_,h⟩ := h; cases h
      | readyArrive _ _ _ h => cases h
      | readyCopy pc pos addr _ => exact ⟨pc,by simp,rfl,pos,slot addr⟩)
  rw [cta] at budget
  exact budget

end PTX.Kernels.InklingRelDecode.Proof.Protocol.KV

end
end

/-! ## Protocol.KV.ReadUse -/

section

public section

/-! # The use of the ring slot an MMA reads is its block over three

Before the QK issue of block `b` (and before the PV issue of block `b - 1`), the lane returned the
slots of blocks `0 .. b - 2` exactly once each, so the read's slot `σ` has been returned `⌊n / 3⌋`
times for its block `n`. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Protocol.KV
open PTX PTX.V5.Frame PTX.Kernels.InklingRelDecode.Proof.Frame5 MbarRow
open PTX.V5.Domain (commitsTo)
open PTX.V5.Core (exists_nth eq_of_count_eq countP_take_mono countP_take_le_length nthEv
  countP_take_succ nthEv_unique exists_nthEv nthEv_spec nthEv_eq nthEv_lt_iff nthEv_spec_of_get
  nthEv_lt)

variable {Q : Params} {L : Launch} {m : Mem0} {X : Execution} {g k : Nat}

/-- Below a position `k` of an MMA event, a last PV step of ordinal `O` has the empty commit of
every ordinal up to `O` before `k`. -/
theorem commits_below (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (hf : Follow Q L X) (words : RoleBytes L X) (hu : NoUbOutside L X) {pc dst s acc mask}
    (he : X.get (g,k) = some ⟨pc,.tc (.mma dst s acc mask)⟩) {kt O : Nat} (lt : kt < k)
    (top : ∃ d s a m', X.get (g,kt) = some ⟨Lib.pvIssue 7,.tc (.mma d s a m')⟩ ∧
      V5.pollRound 2510 ((X.tr g).take kt) = O) :
    ∀ o, 1 ≤ o → o ≤ O → ∃ j < k, ∃ sp, X.get (g,j) = some ⟨2546,.tc (.commit sp)⟩ ∧
      V5.pollRound 2510 ((X.tr g).take j) = o := by
  have nu := noUbBefore_of_get hX he
  have len : k < (X.tr g).length := (List.getElem?_eq_some_iff.mp he).1
  have chain : ∀ n kt', kt' < k → (∃ d s a m', X.get (g,kt') = some ⟨Lib.pvIssue 7,
        .tc (.mma d s a m')⟩ ∧ V5.pollRound 2510 ((X.tr g).take kt') = n) →
      ∀ o, 1 ≤ o → o ≤ n → ∃ j < k, ∃ sp, X.get (g,j) = some ⟨2546,.tc (.commit sp)⟩ ∧
        V5.pollRound 2510 ((X.tr g).take j) = o := by
    intro n
    induction n with
    | zero => exact fun _ _ _ o h1 h2 => absurd h2 (by omega)
    | succ n ih =>
      intro kt' lt' ⟨d,s',a,m',get,ord⟩ o h1 h2
      by_cases ho : o = n + 1
      · subst ho
        obtain ⟨ev,hn⟩ : ∃ ev, X.get (g,kt'+1) = some ev :=
          ⟨_,List.getElem?_eq_getElem (by omega : kt'+1 < (X.tr g).length)⟩
        have clean : ∀ f, ev.kind ≠ .ub f := by
          rcases Nat.lt_or_ge (kt'+1) k with h | h
          · exact nu _ h _ hn
          · obtain rfl : kt'+1 = k := by omega
            obtain rfl := Option.some.inj (hn.symm.trans he)
            exact nofun
        obtain ⟨sp,rfl,same⟩ := Mma.Export.pv_commit_next hp hX hf get rfl hn clean
        refine ⟨kt'+1,?_,sp,hn,same.trans ord⟩
        rcases Nat.lt_or_ge (kt'+1) k with h | h
        · exact h
        · obtain rfl : kt'+1 = k := by omega
          cases Option.some.inj (hn.symm.trans he)
      · obtain ⟨-,-,-,last⟩ := Mma.Export.pv_prior hp hX hf words hu get (j := 7) rfl
        obtain ⟨kR,lt'',d',s'',a',m'',get',q⟩ := last (by omega)
        exact ih kR (by omega) ⟨_,_,_,_,get',by omega⟩ o h1 (by omega)
  obtain ⟨d,s',a,m',get,ord⟩ := top
  exact chain O kt lt ⟨d,s',a,m',get,ord⟩

/-- **The slot of a QK issue of block `b` was returned `b / 3` times.** -/
theorem qk_empty_count (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (hf : Follow Q L X) (words : RoleBytes L X) (hu : NoUbOutside L X)
    (base : ∀ {g k a bs}, X.get (g, k) = some ⟨13, .rd a bs⟩ →
      a.loc = ⟨.shared, g / L.block, L.sharedBase⟩ → a.size = 4 →
      bs = (V5.Core.b32 0).toBytes.map some)
    {pc dst s acc mask} (he : X.get (g,k) = some ⟨pc,.tc (.mma dst s acc mask)⟩)
    (qk : ∃ j : Fin 8, pc = Lib.qkIssue j) {b : Nat} {σ : Fin 3}
    (hb : V5.pollRound 2462 ((X.tr g).take k) = b + 1) (hσ : σ.val = b % 3) :
    ((X.tr g).take k).countP (commitsTo (Ring.empty.obj L (g / L.block) σ)) = b / 3 := by
  obtain ⟨b',-,hq,hp',warp,-⟩ := Mma.Export.qk_block hp hX hf base he qk
  have eq : b = b' := by omega
  subst eq
  obtain ⟨j,hj⟩ := qk
  rw [empty_count hp hX hf words warp rfl (T := b - 1) (fun j' lt _ _ => ?_) (fun o h1 h2 => ?_)]
  · have := σ.isLt
    unfold visits
    omega
  · have := countP_take_mono (V5.okPollAt 2510) (X.tr g) (Nat.le_of_lt lt)
    change V5.pollRound 2510 _ ≤ V5.pollRound 2510 _ at this
    omega
  · obtain ⟨kR,lt,d,s',a,m',get,q⟩ := Mma.Export.qk_last hp hX hf words hu he hj (by omega)
    exact commits_below hp hX hf words hu he lt (O := b - 1) ⟨d,s',a,m',get,by omega⟩ o h1 h2

/-- **The slot of a PV issue of block `b - 1` was returned `(b - 1) / 3` times.** -/
theorem pv_empty_count (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (hf : Follow Q L X) (words : RoleBytes L X) (hu : NoUbOutside L X)
    (base : ∀ {g k a bs}, X.get (g, k) = some ⟨13, .rd a bs⟩ →
      a.loc = ⟨.shared, g / L.block, L.sharedBase⟩ → a.size = 4 →
      bs = (V5.Core.b32 0).toBytes.map some)
    {pc dst s acc mask} (he : X.get (g,k) = some ⟨pc,.tc (.mma dst s acc mask)⟩)
    (pv : ∃ j : Fin 8, pc = Lib.pvIssue j) {b : Nat} {σ : Fin 3}
    (hb : V5.pollRound 2510 ((X.tr g).take k) = b) (hσ : σ.val = (b - 1) % 3) :
    ((X.tr g).take k).countP (commitsTo (Ring.empty.obj L (g / L.block) σ)) = (b - 1) / 3 := by
  obtain ⟨b',-,hp',h1,-,-,warp,-⟩ := Mma.Export.pv_block hp hX hf base he pv
  have eq : b = b' := by omega
  subst eq
  obtain ⟨j,hj⟩ := pv
  have inl : pc ∈ [2530,2533,2535,2537,2539,2541,2543,2545] := by
    subst hj
    fin_cases j <;> decide
  rw [empty_count hp hX hf words warp rfl (T := b - 1) (fun j' lt sp get => ?_)
    (fun o h1 h2 => ?_)]
  · have := σ.isLt
    unfold visits
    omega
  · have := Mma.Export.commit_ord_lt hp hX hf words warp get lt he inl
    omega
  · obtain ⟨-,-,-,last⟩ := Mma.Export.pv_prior hp hX hf words hu he hj
    obtain ⟨kR,lt,d,s',a,m',get,q⟩ := last (by omega)
    exact commits_below hp hX hf words hu he lt (O := b - 1)
      ⟨d,s',a,m',get,q.trans (by rw [hb])⟩ o h1 h2

end PTX.Kernels.InklingRelDecode.Proof.Protocol.KV

end
end

/-! ## Protocol.KV.Ready -/

section

public section
namespace PTX.Kernels.InklingRelDecode.Proof.Protocol.KV
open PTX RowCert MbarRow

private theorem arr_sites {Q L X g k pc tx n rel sc c s} (rows : MbarRows Q L X)
    (hg : g < L.threads) (he : X.get (g,k) = some ⟨pc,.arrive (Ring.ready.obj L c s) tx n rel sc⟩) :
    tx = 65536 ∧ n = 1 ∧ (pc = 2378 ∨ pc ∈ [193,237,279]) := by
  have hu := ring_use rows hg he (r := .ready) (s := s) rfl
  generalize h : Event.mk pc (.arrive (Ring.ready.obj L c s) tx n rel sc) = ev at hu
  cases hu with
  | init _ hk => cases h; cases hk
  | preload hp hk | arrive hp _ hk =>
    cases h
    obtain ⟨_,rfl,rfl,_,_⟩ := Kind.arrive.inj hk
    exact ⟨rfl,rfl,by first | exact .inl hp | exact .inr hp⟩
  | preloadCopy _ hx | copy _ _ hx => cases h; obtain ⟨_,_,hk,_⟩ := hx; cases hk
  | readyWait _ _ hx => cases h; obtain ⟨_,hk⟩ := hx; cases hk

private theorem issue_sites {Q L X g k pc a sp c s} (rows : MbarRows Q L X)
    (hg : g < L.threads) (he : X.get (g,k) = some ⟨pc,.tensorIssue a sp⟩)
    (hm : sp.mbar = Ring.ready.obj L c s) :
    TensorTransfer.bytes sp.descriptor = 8192 ∧ ((g % L.block / 32 = 6 ∧
      pc ∈ [2389,2391,2394,2396,2404,2406,2410,2412]) ∨ 27 ≤ pc ∧ pc < 574) := by
  have hu := ring_use rows hg he hm
  cases hu with
  | init _ hk | preload _ hk | arrive _ _ hk => cases hk
  | readyWait _ _ hx => obtain ⟨_,hk⟩ := hx; cases hk
  | preloadCopy hp hx =>
    obtain ⟨_,_,hk,_,hbytes⟩ := hx
    obtain ⟨_,rfl⟩ := Kind.tensorIssue.inj hk
    have bounds : ∀ j : Fin 3, ∀ p ∈ preloadCopies j, 27 ≤ p ∧ p < 574 := by decide
    exact ⟨hbytes,.inr (bounds _ _ hp)⟩
  | copy hpc hw hx =>
    obtain ⟨_,_,hk,_,hbytes⟩ := hx
    obtain ⟨_,rfl⟩ := Kind.tensorIssue.inj hk
    exact ⟨hbytes,.inl ⟨hw,hpc⟩⟩

theorem ring_events {Q L m X c} (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (hf : Follow Q L X) (rows : MbarRows Q L X) (hi : Mbar.InitRows L X)
    (hc : c < L.grid) :
    (decl Q L X c).Events L kernel Assumptions.all X .cta := by
  obtain ⟨ht6,hc6,hw6⟩ := leader_warp (X := X) hp hc (by decide : 6 < 8)
  obtain ⟨ht7,hc7,hw7⟩ := leader_warp (X := X) hp hc (by decide : 7 < 8)
  refine { δ_le := fun s => ?_, arrive := ?_, arrive_empty := ?_, issue := ?_, issue_empty := ?_,
           commit := ?_, commit_full := ?_, no_bulk := Lib.no_copy hX,
           no_arriveOn := Lib.no_asyncArrive hX, no_clc := Lib.no_clc hX,
           no_inval := Lib.no_inval hX,
           full_init := fun s => Mbar.initFirst hX rows hi _,
           empty_init := fun s => Mbar.initFirst hX rows hi _,
           full_parity := fun _ {_ _ _ _ _ _} he =>
             wait_parity (r := .ready) rows (V5.Frame.lt_of_get hX he) he,
           empty_parity := fun _ {_ _ _ _ _ _} he =>
             wait_parity (r := .empty) rows (V5.Frame.lt_of_get hX he) he,
           spins := fun _ _ _ _ _ _ he => (Lib.poll_site hX he).2, full_acq := ?_, empty_acq := ?_,
           cta := ?_, pre_cta := ?_, pre_ne := ?_, pre_inj := fun s _ => precopy_inj hp hc s }
  · change preload Q L c s ≤ 1
    unfold preload
    split <;> decide
  · intro s g k pc tx n rel sc he
    obtain ⟨rfl,rfl,hp'⟩ := arr_sites rows (V5.Frame.lt_of_get hX he) he
    refine ⟨by change 65536 = 8 * 8192; decide,rfl,?_⟩
    rcases hp' with rfl | hpc
    · exact .inl (arrival_budget hp hX hf rows
        (fun h => Protocol.Shared.role_bytes hp hX h) he)
    · have bounds : ∀ p ∈ [193,237,279], 27 ≤ p ∧ p < 574 := by decide
      obtain ⟨lo,hi'⟩ := bounds pc hpc
      obtain ⟨hcta,ht,hs,_,_,_,hz⟩ := rows.prologue.1.arrive lo hi' he
      have hg := Nat.div_add_mod g L.block
      rw [hcta,ht,Nat.add_zero,Nat.mul_comm] at hg
      refine .inr ⟨by change preload Q L c s = 1; simp [preload,hs],?_⟩
      subst g
      change X.get (_,k) = some ⟨pc,.arrive (Ring.ready.obj L c s) 65536 1 rel sc⟩ at he
      have hpos := position_at (f := V5.arrivesOn (Ring.ready.obj L c s)) he
        (by simp [V5.arrivesOn,sourceArrive])
      change ((X.tr _).take k).countP (V5.arrivesOn (Ring.ready.obj L c s)) = 0 at hz
      rw [hz] at hpos
      exact Prod.ext rfl hpos.symm
  · intro s g k pc tx n rel sc he
    rcases empty_use rows (V5.Frame.lt_of_get hX he) he rfl with hk | ⟨_,_,hk⟩ | ⟨_,_,_,hk,_⟩
    all_goals cases hk
  · intro s g k pc a sp he hm
    have hg := V5.Frame.lt_of_get hX he
    have hcta := use_cta rows hg he hm
    obtain ⟨hb,hp'⟩ := issue_sites rows hg he hm
    refine ⟨hb,?_⟩
    rcases hp' with ⟨hw,hpc⟩ | ⟨lo,hi'⟩
    · have hbud := issue_budget hp hX hf rows
        (fun h => Protocol.Shared.role_bytes hp hX h) hw he hm
      obtain ⟨ev,hev,hwin⟩ := Loader.Export.elected hp hX hf he (fun _ => nofun) hpc
      have hlead := leader_eq hX hg ⟨ev,(List.take_sublist k _).subset hev,hwin⟩
      rw [hw,hcta] at hlead
      exact .inl ⟨hlead.symm,hm ▸ hbud⟩
    · obtain ⟨_,hs,hw,hel,_,hcnt⟩ := rows.prologue.1.copy lo hi' he hm
      change sp.mbar = Ring.ready.obj L c s at hm
      let idx := ((X.tr g).take k).countP (issuesTo (Ring.ready.obj L c s))
      let w := g % L.block / 32
      have hidx : idx < 4 := hcnt
      have hw' : w < 2 := hw
      let i : Fin 8 := ⟨4*w+idx,by omega⟩
      have hdiv : i.val / 4 = w := by dsimp [i]; omega
      have hmod : i.val % 4 = idx := by dsimp [i]; omega
      have hel' : Elected (X.tr g) (laneOf L g) := by
        obtain ⟨ev,hev,rest⟩ := hel
        exact ⟨ev,(List.take_sublist k _).subset hev,rest⟩
      have hl : leader L X c w = g := hcta ▸ leader_eq hX hg hel'
      refine .inr ⟨by change preload Q L c s = 1; simp [preload,hs],i,?_⟩
      change (g,k) = preCopy L X c s i
      simp only [preCopy,hdiv,hmod,hl,Prod.mk.injEq,true_and]
      exact (position_at he (by simp [issuesTo,hm] : issuesTo (Ring.ready.obj L c s) _ = true)).symm
  · intro s g k pc a sp he hm
    rcases empty_use rows (V5.Frame.lt_of_get hX he) he hm with hk | ⟨_,_,hk⟩ | ⟨_,_,_,hk,_⟩
    all_goals cases hk
  · intro s g k pc sp rank he ht
    have hg := V5.Frame.lt_of_get hX he
    rcases empty_use rows hg he ⟨rank,ht⟩ with hk | ⟨_,_,hk⟩ | ⟨hpc,hw,_⟩
    · cases hk
    · cases hk
    · obtain ⟨rfl,hcta,hr,hm,_⟩ := empty_commit hp hX hf hw he ht
      have hl := leader_eq hX hg (wonCommit hp hX hf he)
      rw [hcta,hw] at hl
      exact ⟨hl.symm,hr,hm,commit_budget hp hX hf rows
        (fun h => Protocol.Shared.role_bytes hp hX h) he hm⟩
  · intro s g k pc sp rank he ht
    cases ring_use rows (V5.Frame.lt_of_get hX he) he (r := .ready) (s := s) ⟨rank,ht⟩ with
    | init _ hk | preload _ hk | arrive _ _ hk => cases hk
    | preloadCopy _ h | copy _ _ h => obtain ⟨_,_,hk,_⟩ := h; cases hk
    | readyWait _ _ h => obtain ⟨_,hk⟩ := h; cases hk
  · intro s g k pc q ac sc he
    obtain ⟨_,ha,hs,_⟩ := wait_info (r := .ready) rows (V5.Frame.lt_of_get hX he) he
    exact ⟨ha,hs⟩
  · intro s g k pc q ac sc he
    obtain ⟨_,ha,hs,_⟩ := wait_info (r := .empty) rows (V5.Frame.lt_of_get hX he) he
    exact ⟨ha,hs⟩
  · intro a
    change SameCta L (if a = 0 then c*L.block+192 else leader L X c 6) (leader L X c 7)
    split
    · refine ⟨?_,ht7,?_⟩ <;> simp only [Launch.threads,hp.block] at * <;> omega
    · exact ⟨ht6,ht7,hc6.trans hc7.symm⟩
  · intro s _ i
    have : i.val < 8 := i.isLt
    obtain ⟨ht,hc',_⟩ := leader_warp (X := X) hp hc (by omega : i.val / 4 < 8)
    exact ⟨ht,ht7,hc'.trans hc7.symm⟩
  · intro s _
    refine ⟨by change c*L.block ≠ c*L.block + 192; omega,?_⟩
    intro i h
    have : i.val < 8 := i.isLt
    obtain ⟨_,_,hw⟩ := leader_warp (X := X) hp hc (by omega : i.val / 4 < 8)
    change leader L X c (i.val/4) = leader L X c 6 at h
    rw [h,hw6] at hw
    omega

theorem ready_slot {Q L m X c} (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (hf : Follow Q L X) (rows : MbarRows Q L X) (hi : Mbar.InitRows L X)
    (hc : c < L.grid) (s : Fin 3) :
    SingleTmaRing.Hyp L kernel Assumptions.all X ((decl Q L X c).slot s) .cta :=
  SingleTmaRing.Decl.hyp hX (ring_events hp hX hf rows hi hc) s

end PTX.Kernels.InklingRelDecode.Proof.Protocol.KV

end
end

/-! ## Protocol.Shared.ScratchExit -/

section

public section
namespace PTX.Kernels.InklingRelDecode.Proof.Protocol.Shared
open PTX PTX.V5.Frame PTX.Kernels.InklingRelDecode.Proof.Frame5 PTX.CtaBarrier
open PTX.V5.Core (exists_nth eq_of_count_eq countP_take_mono countP_take_le_length nthEv
  countP_take_succ nthEv_unique exists_nthEv nthEv_spec nthEv_eq nthEv_lt_iff nthEv_spec_of_get
  nthEv_lt)

private theorem count_record {L m X key i pc cnt} (hX : Consistent L kernel Assumptions.all m X)
    (keyed : CtaBarK L X i key) (bar : X.IsBarrier i 0 cnt pc) :
    ∃ j s w lanes, (X.barriers (i.1/L.block))[j]?=some (.arrival 0 w cnt lanes) ∧
      At L.block (X.barriers (i.1/L.block)) j s ∧ (s.slots 0).generation=key/16 := by
  obtain ⟨lt,⟨_,_,get⟩,gen⟩ := keyed
  have eq := (Kind.bar.inj (Event.mk.inj (Option.some.inj (get.symm.trans bar))).2).1
  rw [eq] at gen
  obtain ⟨j,s,w,c,lanes,t,lookup,atJ,mem,phase,_⟩ := gen
  obtain ⟨_,_,p,mode,actual⟩ := (hX.ctaBar.2 _ (NamedBar.cta_lt lt)).2.1 _
    (List.mem_of_getElem? lookup) (t,i) mem
  have same := (Kind.bar.inj (Event.mk.inj (Option.some.inj (actual.symm.trans bar))).2).2.1
  exact ⟨j,s,w,lanes,same ▸ lookup,atJ,phase⟩

/-- Data peers at the same ordinal requested the same warp count. -/
theorem peer_target {Q L m X g h i j p q c d u v} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X)
    (one : X.IsBarrier (g,i) 0 c p) (last : X.IsBarrier (h,j) 0 d q)
    (passed : j+1<(X.tr h).length) (lg : g%L.block<128) (lh : h%L.block<128)
    (cta : g/L.block=h/L.block) (ord : barOrdinal X g i=barOrdinal X h j)
    (first : target L.block c=.ok u) (second : target L.block d=.ok v) : u=v := by
  obtain ⟨key,_,a,b,_⟩ := NamedBar.D_same_key (e := (g,i)) (f := (h,j)) hX
    (Export.barZeroSources hp hX)
    (by simp [warps,hp.block]) (Finset.card_range _) (by simp [warps,hp.block])
    (by simp [target])
    ⟨lt_of_get (g := g) (k := i) hX one,lt_of_get (g := h) (k := j) hX last,cta⟩ one last passed
    (Finset.mem_range.mpr (by dsimp; omega)) (Finset.mem_range.mpr (by dsimp; omega)) ord
  obtain ⟨i',s,w,ls,ai,asi,agi⟩ := count_record hX a one
  obtain ⟨j',t,v,ms,bj,btj,bgj⟩ := count_record hX b last
  dsimp only at ai asi bj btj
  rw [cta] at ai asi
  obtain ⟨_,_,_,run⟩ := hX.ctaBar.2 _ (NamedBar.cta_lt b.1)
  exact NamedBar.GenLedger.same_gen_target run ai asi agi bj btj bgj first second

/-- A counted data rendezvous cannot share its ordinal with a released final
full-CTA rendezvous. Both would be records of one generation whose requested
warp counts are respectively four and eight. -/
private theorem full_peer {Q L m X g h i j p q c} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X)
    (one : X.IsBarrier (g,i) 0 c p) (last : X.IsBarrier (h,j) 0 none q)
    (passed : j+1<(X.tr h).length) (lg : g%L.block<128) (lh : h%L.block<128)
    (cta : g/L.block=h/L.block) (ord : barOrdinal X g i=barOrdinal X h j) : c=none := by
  obtain ⟨_,bad|full|half⟩ := Lib.recorded_bar hX hp.block one
  · cases bad.1
  · exact full.2.1
  · have cn : c=some 128 := by simpa [BarRow.recCnt,hp.block] using half.2.1
    subst c
    have clash := peer_target hp hX one last passed lg lh cta ord
      (show target L.block (some 128)=.ok 4 by rw [hp.block]; rfl)
      (show target L.block none=.ok 8 by rw [hp.block]; rfl)
    contradiction

/-- Every data peer which has exited has passed more barrier-zero instances than any data lane
has before an event that precedes the final rendezvous in control flow, even if that lane has
since exited as well. The final generation cannot be an earlier counted generation. -/
theorem exit_ordinal {Q L m X g h k v pc e} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X)
    (get : X.get (g,k)=some e) (nu : ∀ f, e.kind≠.ub f) (early : Lib.afterFinal e.pc=0)
    (other : Lib.finalSync e.pc=false) (ex : X.get (h,v)=some ⟨pc,.exit⟩)
    (lg : g%L.block<128) (lh : h%L.block<128) (cta : g/L.block=h/L.block) :
    barOrdinal X g k < barOrdinal X h v := by
  obtain ⟨j,q,jv,last,late⟩ := Export.exit_final_bar hp hX ex
  have mono := V5.Core.countP_take_mono (Execution.isBarId 0) (X.tr h) (Nat.succ_le_of_lt jv)
  rw [List.take_add_one,show (X.tr h)[j]?=_ from last,List.countP_append] at mono
  change barOrdinal X h j+1≤barOrdinal X h v at mono
  by_contra! le
  obtain ⟨i,p,c,mode,ik,one,ord⟩ := BarOrder.nth_bar (mono.trans le)
  obtain ⟨rfl,_⟩ := Lib.recorded_bar hX hp.block one
  have pass : j+1<(X.tr h).length := by
    have vv : v<(X.tr h).length := (List.getElem?_eq_some_iff.mp ex).1
    omega
  obtain rfl := full_peer hp hX one last pass lg lh cta ord
  have sooner := Export.before_final_sync hp hX one (ord ▸ late) get nu early other
  omega

/-- Every data peer which has exited has passed more barrier-zero instances
than any data lane has before its scratch read, even if that reader has since
exited as well. -/
theorem scratch_exit_ordinal {Q L m X g h k v pc a bs} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X)
    (read : X.get (g,k)=some ⟨2252,.rd a bs⟩) (ex : X.get (h,v)=some ⟨pc,.exit⟩)
    (lg : g%L.block<128) (lh : h%L.block<128) (cta : g/L.block=h/L.block) :
    barOrdinal X g k < barOrdinal X h v :=
  exit_ordinal hp hX read (by simp) rfl rfl ex lg lh cta

end PTX.Kernels.InklingRelDecode.Proof.Protocol.Shared

end
end

/-! ## Protocol.Alloc.Access -/

section

public section
namespace PTX.Kernels.InklingRelDecode.Proof.Protocol.Alloc
open PTX PTX.Proof

variable {Q : Params} {L : Launch} {m : Mem0} {X : Execution}

/-- A byte of a launched CTA's shared window is allocated. -/
theorem shared_alloc (hp : Pre Q L m) {l : Loc} (hs : l.space = .shared) (hc : l.cta < L.grid)
    (lo : L.sharedBase ≤ l.addr) (hi : l.addr < L.sharedBase + sharedBytes) : m l ≠ none := by
  have h := hp.sharedAllocated l.cta hc (l.addr - L.sharedBase) (by omega)
  obtain ⟨s,c,x⟩ := l
  simp only at hs hc lo hi
  subst hs
  rwa [show L.sharedBase + (x - L.sharedBase) = x by omega] at h

/-- An input byte is allocated. -/
theorem input_alloc (hp : Pre Q L m) {l : Loc} (h : Iface.InInput Q l) : m l ≠ none := by
  obtain ⟨s,c,x⟩ := l
  obtain ⟨rfl,rfl,rd⟩ := h
  obtain ⟨b,hb⟩ := Shared.initialized hp rd
  rw [hb]
  nofun

theorem read_box (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    {g k pc a bs} (get : X.get (g,k) = some ⟨pc,.rd a bs⟩) (site : pc ∈ [13,2252,2340,2345,2423]) :
    a.loc.space = .shared ∧ a.loc.cta = g / L.block ∧ L.sharedBase ≤ a.loc.addr ∧
      a.loc.addr + a.size ≤ L.sharedBase + sharedBytes := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at site
  rcases site with rfl|rfl|rfl|pair
  · obtain ⟨loc,size⟩ := Startup.Export.base_address hp hX get
    rw [loc,size]
    exact ⟨rfl,rfl,le_rfl,by simp only [sharedBytes]; omega⟩
  · obtain ⟨loc,size⟩ := Softmax.Export.scratch_read hp hX get
    have := Nat.mod_lt (g%L.block) (by omega : 0 < 4)
    rw [loc,size]
    refine ⟨rfl,rfl,?_,?_⟩ <;> (dsimp only; (try simp only [sharedBytes]); omega)
  · obtain ⟨_,hi,size,loc⟩ := Dispatch.Export.role_address hp hX get
    rw [loc,size]
    refine ⟨rfl,rfl,?_,?_⟩ <;> (dsimp only; (try simp only [sharedBytes]); omega)
  · obtain ⟨j,_,loc,size⟩ := Export.pair_address hp hX get pair
    have := j.isLt
    rw [loc,size]
    refine ⟨rfl,rfl,?_,?_⟩ <;> (dsimp only; (try simp only [sharedBytes]); omega)

theorem tensor_read_space {s x y z loc} (h : TensorCopy.readLoc s x y z = some loc) :
    loc.space = .global := by
  rw [TensorCopy.readLoc_source] at h
  obtain ⟨slot,_,hs⟩ := Option.bind_eq_some_iff.mp h
  revert hs
  cases TensorCopy.source s slot with
  | fill => simp
  | global address => intro hs; rw [← Option.some.inj hs]

/-- **Every byte a read touches is allocated.** Global bytes are input bytes. -/
theorem read_alloc (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (hf : Follow Q L X) (gr : Iface.GlobalReads Q X) {ref a l} (r : X.Intent ref a false)
    (cov : a.Covers l) : m l ≠ none := by
  by_cases gl : l.space = .global
  · exact input_alloc hp (gr ref a l r cov gl)
  rcases Lib.read_intents hX r with ⟨⟨g,k⟩,pc,bs,rfl,get⟩|⟨⟨g,k⟩,isB,j,rfl,foot⟩|
    ⟨i,x,y,z,addr,sp,rfl,issue,loc,size⟩
  · have site : pc ∈ [13,2252,2340,2345,2423] := by
      by_cases sh : a.loc.space = .shared
      · exact Shared.shared_read_site hX get sh
      · have lc : a.loc.space = .local ∨ a.loc.space = .const := by
          have e := cov.1
          rw [← e] at sh ⊢
          cases h : l.space <;> simp_all
        have := Lib.load_off_space hX get lc
        simp only [List.mem_cons,List.not_mem_nil,or_false] at this ⊢
        omega
    obtain ⟨hs,hc,lo,hi⟩ := read_box hp hX get site
    obtain ⟨s',c',lo',hi'⟩ := cov
    exact shared_alloc hp (s'.trans hs) (c' ▸ hc ▸ NamedBar.cta_lt (V5.Frame.lt_of_get hX get))
      (by omega) (by omega)
  · obtain ⟨_,size,_⟩ := r
    obtain ⟨s',c',lo',hi'⟩ := cov
    rcases foot with ⟨dst,s,acc,mask,⟨pc,get⟩,byte⟩|⟨c,_,_,cp,_⟩
    · obtain ⟨_,_,tile⟩ := Mma.Export.operands_all hp hX hf get
      have box : a.loc.space = .shared ∧ a.loc.cta = g / L.block ∧ L.sharedBase ≤ a.loc.addr ∧
          a.loc.addr < L.sharedBase + 212992 := by
        cases isB
        · obtain ⟨sp,ct,lo,hi⟩ := tile .a j _ byte
          exact ⟨sp,ct,by omega,hi⟩
        · obtain ⟨sp,ct,lo,hi⟩ := tile .b j _ byte
          exact ⟨sp,ct,lo,by omega⟩
      obtain ⟨hs,hc,lo,hi⟩ := box
      exact shared_alloc hp (s'.trans hs) (c' ▸ hc ▸ NamedBar.cta_lt (V5.Frame.lt_of_get hX get))
        (by omega) (by simp only [sharedBytes]; omega)
    · exact (Lib.no_cp hX (g,k) c cp).elim
  · exact (gl (cov.1.trans (tensor_read_space loc))).elim

private theorem output_site {p} (h : p ∈ Shared.outputSites) : Shared.IsStoreSite p := by
  simp only [Shared.outputSites,List.mem_cons,List.mem_map,List.mem_range] at h
  rcases h with rfl | ⟨n,hn,rfl⟩
  · exact .inl rfl
  · exact .inr ⟨⟨n,hn⟩,rfl⟩

private theorem tensor_write_space (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    {g k pc addr sp x y z l} (get : X.get (g,k) = some ⟨pc,.tensorIssue addr sp⟩)
    (byte : TensorCopy.writeLoc sp x y z = some l) : l.space = .shared := by
  obtain ⟨⟨_,shared,_⟩,_⟩ := Shared.tensor_box hp hX get
  simp only [TensorCopy.writeLoc,Option.map_eq_some_iff] at byte
  obtain ⟨_,_,loc⟩ := byte
  rw [← loc]
  exact shared

/-- **Every byte a write touches is allocated.** Global bytes are the output bytes. -/
theorem write_alloc (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (hf : Follow Q L X) (placed : Shared.OutputPlaced Q X) {ref a l} (w : X.Intent ref a true)
    (cov : a.Covers l) : m l ≠ none := by
  obtain ⟨hs0,hc0,lo0,hi0⟩ := id cov
  by_cases gl : l.space = .global
  · obtain ⟨⟨g,k⟩,pc,bs,rfl,get,site⟩ := Shared.global_writer hp hX w (hs0.symm.trans gl)
    obtain ⟨_,_,_,loc⟩ := Export.store_address hp hX hf get (output_site site)
    have c0 : a.loc.cta = 0 := by
      rcases loc with ⟨_,_,h⟩|⟨_,_,h⟩ <;> rw [h] <;> rfl
    have rng := Shared.output_intent hp hX placed w cov gl
    obtain ⟨s,c,x⟩ := l
    simp only at gl hc0 rng
    subst gl
    obtain rfl : c = 0 := hc0.trans c0
    rcases rng with ⟨lo,hi⟩|⟨lo,hi⟩
    · have := hp.oAllocated (x - Q.oBase) (by omega)
      rwa [show Q.oBase + (x - Q.oBase) = x by omega] at this
    · have := hp.lseAllocated (x - Q.lseBase) (by omega)
      rwa [show Q.lseBase + (x - Q.lseBase) = x by omega] at this
  rcases Lib.write_intents hX w with ⟨⟨g,k⟩,pc,bs,rfl,get⟩|
    ⟨⟨g,k⟩,x,y,z,addr,sp,eq,⟨pc,issue⟩,byte,_⟩
  · have hs : a.loc.space = .shared := by
      rcases Shared.write_space hp hX get with h|h
      · exact h
      · exact (gl (hs0.trans h)).elim
    obtain ⟨_,rng⟩ := Shared.writer_at hp hX get hs lo0 hi0
    have cta : a.loc.cta = g / L.block := by
      obtain ⟨_,bad⟩|⟨_,_,_,_,code,fire⟩ := V5.Core.get_source hX get
      · cases bad
      exact Lib.code_write_cta code fire hs
    refine shared_alloc hp (hs0.trans hs) (hc0 ▸ cta ▸ NamedBar.cta_lt (V5.Frame.lt_of_get hX get))
      (by omega) ?_
    simp only [sharedBytes]
    rcases rng with h|h|h|h <;> omega
  · have async : ∀ g' k', ref ≠ .thread (g',k') := by
      rintro g' k' h
      rw [eq] at h
      cases h
    obtain ⟨g',k',_,_,_,_,_,_,σ,_,get,_,hc,slot,byte'⟩ :=
      Shared.copy_write_facts hp hX hf w cov async
    have ring := Iface.inSlot_kv σ.isLt slot
    exact shared_alloc hp (tensor_write_space hp hX get byte') (hc ▸ NamedBar.cta_lt
      (V5.Frame.lt_of_get hX get)) (by omega) (by simp only [sharedBytes]; omega)

end PTX.Kernels.InklingRelDecode.Proof.Protocol.Alloc

end
end

/-! ## Protocol.Shared.RoundOrder -/

section

public section
namespace PTX.Kernels.InklingRelDecode.Proof.Protocol.Shared
open PTX PTX.V5.Frame PTX.Kernels.InklingRelDecode.Proof.Frame5
open PTX.V5.Core (exists_nth eq_of_count_eq countP_take_mono countP_take_le_length nthEv
  countP_take_succ nthEv_unique exists_nthEv nthEv_spec nthEv_eq nthEv_lt_iff nthEv_spec_of_get
  nthEv_lt)

/-- **Rounds are ordered by their barrier-zero ordinals.** An event of a data lane, before the
final rendezvous, precedes every event of a data lane of its CTA that has passed more barrier-zero
instances: the later lane passed the instance of the earlier event's ordinal, and the earlier
lane arrives at it after the event. -/
theorem round_before {Q L m X g h u v ea eb} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (a : X.get (g,u)=some ea)
    (b : X.get (h,v)=some eb) (nu : ∀ f, ea.kind≠.ub f) (early : Lib.afterFinal ea.pc=0)
    (other : Lib.finalSync ea.pc=false) (plain : Execution.isBarId 0 ea=false)
    (lg : g%L.block<128) (lh : h%L.block<128) (cta : g/L.block=h/L.block)
    (lt : barOrdinal X g u<barOrdinal X h v) : baseCausality L X (g,u) (h,v) := by
  obtain ⟨i,p,c,md,ilt,eh,ord⟩ := BarOrder.nth_bar (X:=X) (g:=h) (f:=v) (q:=barOrdinal X g u)
    (id:=0) lt
  obtain ⟨rfl,-⟩ := Lib.recorded_bar hX hp.block eh
  have o : barOrdinal X h i=barOrdinal X g u := ord
  have len : v<(X.tr h).length := (List.getElem?_eq_some_iff.mp b).1
  obtain ⟨j,q,d,peer,eq⟩ := data_arrival hp hX (show X.IsBarrier (h,i) 0 c p from eh)
    (by omega) lh lg cta (fun k p ex => by
      rw [o]
      exact exit_ordinal hp hX a nu early other ex lg lg rfl)
  have e2 : barOrdinal X g j=barOrdinal X h i := eq
  have after : u<j := by
    rcases Nat.lt_trichotomy j u with lt'|rfl|gt
    · have mono := V5.Core.countP_take_mono (Execution.isBarId 0) (X.tr g) (Nat.succ_le_of_lt lt')
      rw [List.take_add_one,show (X.tr g)[j]?=_ from peer,List.countP_append] at mono
      change barOrdinal X g j+1≤barOrdinal X g u at mono
      omega
    · have : X.get (g,j)=some ⟨q,.bar 0 d .sync⟩ := peer
      rw [a] at this
      cases this
      simp [Execution.isBarId] at plain
    · exact gt
  have peerEv : X.get (g,j)=some ⟨q,.bar 0 d .sync⟩ := peer
  have ordEq : ((X.tr g).take j).countP (Execution.isBarId 0)=
      ((X.tr h).take i).countP (Execution.isBarId 0) := eq
  exact scratch_handoff hp hX peerEv eh cta lg lh ordEq after ilt len

end PTX.Kernels.InklingRelDecode.Proof.Protocol.Shared

end
end

/-! ## Protocol.Shared.ScratchEpoch -/

section

public section
namespace PTX.Kernels.InklingRelDecode.Proof.Protocol.Shared
open PTX PTX.V5.Frame PTX.Kernels.InklingRelDecode.Proof.Frame5
open PTX.V5.Core (exists_nth eq_of_count_eq countP_take_mono countP_take_le_length nthEv
  countP_take_succ nthEv_unique exists_nthEv nthEv_spec nthEv_eq nthEv_lt_iff nthEv_spec_of_get
  nthEv_lt)

/-- An actual reads-from edge cannot cross a later data-barrier generation backwards.
The final full rendezvous supplies the exit bound for every reader. -/
theorem scratch_epoch_upper {Q L m X g h k u a bs dst ys b} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X)
    (read : X.get (g,k)=some ⟨2252,.rd a bs⟩)
    (write : X.get (h,u)=some ⟨2250,.wr dst ys⟩)
    (rf : X.rf (.thread (g,k)) b=some (.thread (h,u))) (byte : b<a.size)
    (lg : g%L.block<128) (lh : h%L.block<128) (cta : h/L.block=g/L.block) :
    barOrdinal X h u ≤ barOrdinal X g k := by
  by_contra! late
  obtain ⟨i,p,c,mode,iu,bar,ord⟩ := BarOrder.nth_bar (Nat.succ_le_of_lt late)
  obtain ⟨rfl,_⟩ := Lib.recorded_bar hX hp.block bar
  change barOrdinal X h i=barOrdinal X g k at ord
  obtain ⟨j,q,d,peer,eq⟩ := data_arrival hp hX bar (by
    have len : u<(X.tr h).length := (List.getElem?_eq_some_iff.mp write).1
    omega) lh lg cta.symm (fun v q he => by
      rw [ord]
      exact scratch_exit_ordinal hp hX read he lg lg rfl)
  have after : k<j := by
    rcases Nat.lt_trichotomy j k with lt|rfl|gt
    · have mono := V5.Core.countP_take_mono (Execution.isBarId 0) (X.tr g) (Nat.succ_le_of_lt lt)
      rw [List.take_add_one,show (X.tr g)[j]?=_ from peer,List.countP_append] at mono
      change barOrdinal X g j+1≤barOrdinal X g k at mono
      omega
    · change X.get (g,j)=some ⟨q,.bar 0 d .sync⟩ at peer
      rw [read] at peer
      cases peer
    · exact gt
  have future := scratch_handoff hp hX peer bar cta.symm lg lh eq after iu
    (List.getElem?_eq_some_iff.mp write).1
  have rd : X.MemReads (.thread (g,k)) a bs := .inl ⟨_,read⟩
  exact hX.noFuture _ _ _ b _ rd byte rf (.direct (.inl future))

/-- The actual source cannot precede its own lane's store at the matching
publishing barrier. This removes all earlier writes, including older writes by
other lanes of the same warp, by choosing the reads-from lane itself. -/
theorem scratch_epoch_source {Q L m X g h k u a bs dst ys b} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X)
    (read : X.get (g,k)=some ⟨2252,.rd a bs⟩)
    (write : X.get (h,u)=some ⟨2250,.wr dst ys⟩)
    (rf : X.rf (.thread (g,k)) b=some (.thread (h,u))) (byte : b<a.size)
    (lg : g%L.block<128) (lh : h%L.block<128) (cta : h/L.block=g/L.block)
    (atGen : ∀ i p c, X.IsBarrier (h,i) 0 c p → barOrdinal X h i+1=barOrdinal X g k → p=2251) :
    X.IsBarrier (h,u+1) 0 (some 128) 2251 ∧ barOrdinal X h (u+1)+1=barOrdinal X g k := by
  have upper := scratch_epoch_upper hp hX read write rf byte lg lh cta
  obtain ⟨j,rfl,sync⟩ := Softmax.Export.read_sync hp hX read
  have count : barOrdinal X g (j+1)=barOrdinal X g j+1 := by
    unfold barOrdinal
    rw [List.take_add_one,show (X.tr g)[j]? = _ from sync,List.countP_append]
    rfl
  obtain ⟨i,p,c,bar,ord⟩ := data_arrival hp hX sync (List.getElem?_eq_some_iff.mp read).1
    lg lh cta (fun v p get => by
      have := scratch_exit_ordinal hp hX read get lg lh cta.symm
      omega)
  obtain rfl := atGen i p c bar (by omega)
  obtain ⟨v,acc,data,rfl,later⟩ := Softmax.Export.sync_store hp hX bar
  have vw : barOrdinal X h (v+1)=barOrdinal X h v := by
    unfold barOrdinal
    rw [List.take_add_one,show (X.tr h)[v]? = _ from later,List.countP_append]
    rfl
  have vu : v≤u := by
    by_contra! uv
    have rd : X.MemReads (.thread (g,j+1)) a bs := .inl ⟨_,read⟩
    have wr : X.MemWrites (.thread (h,v)) acc data := .inl ⟨_,later⟩
    have src := (hX.rf _ _ _ rd).2 b byte
    rw [rf] at src
    obtain ⟨other,_,mw,cov,_⟩ := src
    have same : other=dst := by
      rcases mw with ⟨_,get⟩|⟨_,_,get⟩
      all_goals rw [write] at get; cases get
      rfl
    subst other
    have one := Softmax.Export.scratch_store hp hX write
    have two := Softmax.Export.scratch_store hp hX later
    have covers : acc.Covers (a.loc.at b) := by
      simpa only [Acc.Covers,one.1,two.1,one.2,two.2] using cov
    have edge := scratch_handoff hp hX bar sync cta lh lg ord (Nat.lt_succ_self v)
      (Nat.lt_succ_self j) (List.getElem?_eq_some_iff.mp read).1
    have hidden := hX.hidden _ _ _ b (.thread (h,v)) acc data rd byte wr covers
      (.direct (.inl edge))
    rw [rf] at hidden
    exact hidden (.direct (.inl (.single (.inl (po_of_overlap (X := X) (a := dst) (b := acc)
      (.inr (.inl ⟨ys,⟨_,write⟩,rfl⟩)) (.inr (.inl ⟨data,⟨_,later⟩,rfl⟩))
        rfl uv ⟨_,cov,covers⟩)))))
  have uv : u≤v := by
    by_contra! after
    have diff : u≠v+1 := by
      rintro rfl
      change X.get _=_ at bar
      rw [write] at bar
      cases bar
    obtain ⟨z,vz,zu,mid⟩ := Softmax.Export.scratch_separated hp hX bar (by omega : v+1<u) write
    have bump {t p cnt} (ev : X.IsBarrier (h,t) 0 cnt p) :
        barOrdinal X h (t+1)=barOrdinal X h t+1 := by
      unfold barOrdinal
      rw [List.take_add_one,show (X.tr h)[t]?=_ from ev,List.countP_append]
      rfl
    have mono (a b : Nat) (le : a≤b) : barOrdinal X h a≤barOrdinal X h b :=
      V5.Core.countP_take_mono _ _ le
    have left := mono (v+2) z vz
    have right := mono (z+1) u zu
    have first := bump bar
    change barOrdinal X h (v+2)=barOrdinal X h (v+1)+1 at first
    have second := bump mid
    omega
  obtain rfl : u=v := Nat.le_antisymm uv vu
  obtain ⟨_,kind⟩ := Lib.recorded_bar hX hp.block bar
  have cnt : c=some 128 := by
    rcases kind with ⟨bad,_⟩|⟨_,_,bad⟩|⟨_,eq,_⟩
    · cases bad
    · exact (by decide : 2251 ∉ BarRow.fullZeroSites) bad |>.elim
    · simpa [BarRow.recCnt,hp.block] using eq
  exact ⟨cnt ▸ bar,by omega⟩

end PTX.Kernels.InklingRelDecode.Proof.Protocol.Shared

end
end

/-! ## Protocol.Shared.ScratchSample -/

section

public section
namespace PTX.Kernels.InklingRelDecode.Proof.Protocol.Shared
open PTX

/-- At this barrier ordinal the four data warps are publishing a scratch word. -/
@[expose] def PublishesAt (L : Launch) (X : Execution) (c n : Nat) : Prop :=
  ∀ h i p cnt, h/L.block=c → h%L.block<128 → X.IsBarrier (h,i) 0 cnt p →
    barOrdinal X h i=n → p=2251

/-- The source of a single byte of a scratch sample, with the publishing
event and ordinal of that very issuer. Different bytes can have different issuers. -/
structure ScratchByte (L : Launch) (X : Execution) (g k b : Nat) (a : Acc)
    (bs : List (Option Byte)) (n h u : Nat) (dst : Acc) (ys : List Byte) : Prop where
  cta : h/L.block=g/L.block
  low : h%L.block<128
  store : X.get (h,u)=some ⟨2250,.wr dst ys⟩
  rf : X.rf (.thread (g,k)) b=some (.thread (h,u))
  sync : X.IsBarrier (h,u+1) 0 (some 128) 2251
  epoch : barOrdinal X h (u+1)=n
  addr : dst.loc=a.loc
  size : dst.size=4
  value : bs[b]?=some ys[b]?

theorem scratch_sample {Q L m X g k a bs n b} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (read : X.get (g,k)=some ⟨2252,.rd a bs⟩)
    (ord : barOrdinal X g k=n+1) (pub : PublishesAt L X (g/L.block) n) (byte : b<a.size) :
    ∃ h u dst ys, ScratchByte L X g k b a bs n h u dst ys := by
  have lg := Softmax.Export.data_site hp hX read (by simp) (by dsimp; decide) (by dsimp; decide)
  let c := g/L.block
  let w := g%L.block%4
  let peer := c*L.block+32*w
  have small : w<4 := Nat.mod_lt _ (by decide)
  have ct : peer/L.block=c := by dsimp [peer]; rw [hp.block]; omega
  have low : peer%L.block<128 := by dsimp [peer]; rw [hp.block]; omega
  have warp : peer%L.block/32=w := by dsimp [peer]; rw [hp.block]; omega
  have atGen {t} (ct : t/L.block=c) (low : t%L.block<128) (i p cnt)
      (bar : X.IsBarrier (t,i) 0 cnt p) (same : barOrdinal X t i+1=barOrdinal X g k) : p=2251 :=
    pub t i p cnt ct low bar (by omega)
  obtain ⟨_,_,_,h,u,dst,ys,_,rf,get,cta,idx,val,_,_⟩ :=
    published_scratch_byte hp hX read byte lg low ct warp (atGen ct low)
      (fun j p he => (scratch_exit_ordinal hp hX read he lg low ct.symm).le)
  have lh := Softmax.Export.data_site hp hX get (by simp) (by dsimp; decide) (by dsimp; decide)
  obtain ⟨bar,count⟩ := scratch_epoch_source hp hX read get rf byte lg lh cta (atGen cta lh)
  obtain ⟨whereRead,_⟩ := Softmax.Export.scratch_read hp hX read
  obtain ⟨whereWrite,size⟩ := Softmax.Export.scratch_store hp hX get
  exact ⟨h,u,dst,ys,cta,lh,get,rf,bar,by omega,by rw [whereRead,whereWrite,cta,idx],size,val⟩

end PTX.Kernels.InklingRelDecode.Proof.Protocol.Shared

end
end

/-! ## Protocol.Shared.ScratchAgree -/

section

public section
namespace PTX.Kernels.InklingRelDecode.Proof.Protocol.Shared
open PTX

private theorem weak_store {L m X h u dst ys} (hX : Consistent L kernel Assumptions.all m X)
    (wr : X.get (h,u)=some ⟨2250,.wr dst ys⟩) : ¬ dst.Strong :=
  Softmax.Export.scratch_store_weak hX wr

/-- One reader excludes an order from its reads-from source to the other
reader's source: both stores were already published to this reader. -/
private theorem not_hidden {Q L m X g k b a bs n h u dst ys h' u' dst' ys'}
    (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (read : X.get (g,k)=some ⟨2252,.rd a bs⟩) (ord : barOrdinal X g k=n+1)
    (byte : b<a.size) (one : ScratchByte L X g k b a bs n h u dst ys)
    (store : X.get (h',u')=some ⟨2250,.wr dst' ys'⟩) (cta : h'/L.block=g/L.block)
    (sync : X.IsBarrier (h',u'+1) 0 (some 128) 2251) (epoch : barOrdinal X h' (u'+1)=n)
    (cov : dst'.Covers (a.loc.at b)) :
    ¬ ByteCausality L X (a.loc.at b) (.thread (h,u)) (.thread (h',u')) := by
  obtain ⟨j,rfl,wait⟩ := Softmax.Export.read_sync hp hX read
  have bump : barOrdinal X g (j+1)=barOrdinal X g j+1 := by
    unfold barOrdinal
    rw [List.take_add_one,show (X.tr g)[j]?=_ from wait,List.countP_append]
    rfl
  have lg := Softmax.Export.data_site hp hX read (by simp) (by dsimp; decide) (by dsimp; decide)
  have lh := Softmax.Export.data_site hp hX store (by simp) (by dsimp; decide) (by dsimp; decide)
  have edge := scratch_handoff hp hX sync wait cta lh lg (by omega : barOrdinal X h' (u'+1)=
    barOrdinal X g j) (Nat.lt_succ_self _) (Nat.lt_succ_self _)
    (List.getElem?_eq_some_iff.mp read).1
  have rd : X.MemReads (.thread (g,j+1)) a bs := .inl ⟨_,read⟩
  have wr : X.MemWrites (.thread (h',u')) dst' ys' := .inl ⟨_,store⟩
  have hidden := hX.hidden _ _ _ b _ _ _ rd byte wr cov (.direct (.inl edge))
  rwa [one.rf] at hidden

/-- Two stores of one scratch word in one round, from different lanes and unordered at a byte,
write the same bytes: the premise of the agreement of the scratch reads, which race freedom
(`StoreAgree.of_safe`) or the equal stores of a warp supply. -/
@[expose] def StoreAgree (L : Launch) (X : Execution) (n : Nat) : Prop :=
  ∀ {h u t v dst ys acc zs l}, X.get (h,u)=some ⟨2250,.wr dst ys⟩ →
    X.get (t,v)=some ⟨2250,.wr acc zs⟩ → barOrdinal X h u=n → barOrdinal X t v=n → h≠t →
    dst.Covers l →
    acc.Covers l → dst.SameFootprint acc →
    ¬ByteCausality L X l (.thread (h,u)) (.thread (t,v)) →
    ¬ByteCausality L X l (.thread (t,v)) (.thread (h,u)) → ys=zs

/-- A store is no barrier: the ordinal after it is the ordinal before it. -/
theorem ord_store {X : Execution} {h u dst ys} (get : X.get (h,u)=some ⟨2250,.wr dst ys⟩) :
    barOrdinal X h (u+1)=barOrdinal X h u := by
  unfold barOrdinal
  rw [List.take_add_one,show (X.tr h)[u]?=_ from get,List.countP_append]
  rfl

theorem StoreAgree.of_safe {L m X n} (hX : Consistent L kernel Assumptions.all m X)
    (safe : ¬Race L X) : StoreAgree L X n := by
  intro h u t v dst ys acc zs l one two _ _ ne hit hit' footprint hab hba
  by_contra diff
  apply safe
  refine ⟨.thread (h,u),.thread (t,v),dst,acc,l,⟨?_,true,true,
    .inr (.inl ⟨_,⟨_,one⟩,rfl⟩),
    .inr (.inl ⟨_,⟨_,two⟩,rfl⟩),.inl rfl,_,hit,hit'⟩,footprint,hit,?_,hab,hba,?_⟩
  · rintro eq
    cases eq
    exact ne rfl
  · rintro ⟨⟨i,j,ei,ej,st⟩|⟨strong,_⟩,_,_⟩
    · cases ei
      cases ej
      exact ne st
    · exact weak_store hX one strong.2.1
  · rintro ⟨_,_,_,values⟩
    exact diff (values _ _ (.inl ⟨_,one⟩) (.inl ⟨_,two⟩))

/-- Equal words for two reads of the same scratch slot in a published
generation. For each byte, different unordered writers have the same payload by
`StoreAgree`; either strict order would hide one of the actual source writes. -/
theorem scratch_reads_agree {Q L m X g k a bs g' k' a' bs' n}
    (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X) (agree : StoreAgree L X n)
    (read : X.get (g,k)=some ⟨2252,.rd a bs⟩) (peer : X.get (g',k')=some ⟨2252,.rd a' bs'⟩)
    (cta : g/L.block=g'/L.block) (slot : g%L.block%4=g'%L.block%4)
    (ord : barOrdinal X g k=n+1) (ord' : barOrdinal X g' k'=n+1)
    (pub : PublishesAt L X (g/L.block) n) : bs=bs' := by
  obtain ⟨loc,size⟩ := Softmax.Export.scratch_read hp hX read
  obtain ⟨loc',size'⟩ := Softmax.Export.scratch_read hp hX peer
  have addr : a.loc=a'.loc := by rw [loc,loc',cta,slot]
  have rd : X.MemReads (.thread (g,k)) a bs := .inl ⟨_,read⟩
  have rd' : X.MemReads (.thread (g',k')) a' bs' := .inl ⟨_,peer⟩
  have len := (hX.rf _ _ _ rd).1
  have len' := (hX.rf _ _ _ rd').1
  apply List.ext_getElem?
  intro b
  by_cases byte : b<4
  swap
  · rw [List.getElem?_eq_none (by omega),List.getElem?_eq_none (by omega)]
  obtain ⟨h,u,dst,ys,one⟩ := scratch_sample hp hX read ord pub (by omega : b<a.size)
  obtain ⟨t,v,acc,zs,two⟩ := scratch_sample hp hX peer ord' (cta ▸ pub) (by omega : b<a'.size)
  rw [one.value,two.value]
  suffices ys=zs by rw [this]
  by_cases same : h=t
  · subst t
    have ix := NamedBar.source_ordinal_unique one.sync two.sync (one.epoch.trans two.epoch.symm)
    have eq : u=v := by omega
    subst v
    exact (Kind.wr.inj (Event.mk.inj (Option.some.inj (one.store.symm.trans two.store))).2).2
  have hit : dst.Covers (a.loc.at b) := by
    simp [Acc.Covers,Loc.InRange,one.addr,one.size,Loc.at,byte]
  have hit' : acc.Covers (a.loc.at b) := by
    simp [Acc.Covers,Loc.InRange,two.addr,←addr,two.size,Loc.at,byte]
  have footprint : dst.SameFootprint acc :=
    ⟨one.addr.trans (addr.trans two.addr.symm),one.size.trans two.size.symm⟩
  have hab := not_hidden hp hX read ord (by omega) one two.store (two.cta.trans cta.symm)
    two.sync two.epoch hit'
  have hba := not_hidden hp hX peer ord' (by omega) two one.store (one.cta.trans cta)
    one.sync one.epoch (addr ▸ hit)
  rw [←addr] at hba
  exact agree one.store two.store ((ord_store one.store).symm.trans one.epoch)
    ((ord_store two.store).symm.trans two.epoch) same hit hit' footprint hab hba

end PTX.Kernels.InklingRelDecode.Proof.Protocol.Shared

end
end

/-! ## Protocol.Shared.ScratchFirst -/

section

public section
namespace PTX.Kernels.InklingRelDecode.Proof.Protocol.Shared
open PTX Softmax.Export

private theorem first_sync {Q L m X g j} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X)
    (get : X.IsBarrier (g,j) 0 (some 128) 2251)
    (score : V5.pollRound 1257 ((X.tr g).take (j+1))=2) :
    barOrdinal X g j=entryOrdinal Q L (g/L.block)+3 := by
  change X.get (g,j)=some ⟨2251,.bar 0 (some 128) .sync⟩ at get
  change ((X.tr g).take (j+1)).countP _=2 at score
  rw [List.take_add_one,show (X.tr g)[j]?=_ from get,List.countP_append] at score
  change V5.pollRound 1257 ((X.tr g).take j)+0=2 at score
  have n := round_barriers hp hX hf get (by simp) (by decide) (by decide)
    (n := 5) (by rw [Nat.add_zero] at score; rw [score]; rfl)
  have low := before_rescale hp hX get (by omega)
  have eq := physical_bar hp hX get (by simp) (by decide) (by decide)
  dsimp only at eq
  unfold barOrdinal
  omega

private theorem half_first {Q L m X g j p c} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X)
    (get : X.IsBarrier (g,j) 0 c p) (site : p∈BarRow.halfZeroSites)
    (ord : barOrdinal X g j=entryOrdinal Q L (g/L.block)+3) : p=2251 := by
  have bounds : ∀ q ∈ BarRow.halfZeroSites,
      (180≤q ∧ q<574) ∨ q∈[999,1012,2241,2251,2326] := by decide
  rcases bounds _ site with pre|soft
  · have low := Prologue.Export.preload_ordinal_bound hp hX get pre.1 pre.2
    change barOrdinal X g j≤entryOrdinal Q L (g/L.block) at low
    omega
  have range : 574<p ∧ p<2331 := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at soft
    omega
  change X.get (g,j)=some ⟨p,.bar 0 c .sync⟩ at get
  have eq := physical_bar hp hX get (by simp) range.1 range.2
  change barOrdinal X g j=_ at eq
  have low := before_rescale hp hX get (by omega)
  rw [low,Nat.add_zero] at eq
  have fixed : mandatory ((X.tr g).take j)=3 := by omega
  let r := V5.pollRound 1257 ((X.tr g).take j)
  have mismatch (u : Nat) (atP : mandatoryAt p r=some u) : u=5 := by
    have v := round_barriers hp hX hf get (by simp) range.1 range.2 atP
    omega
  simp only [List.mem_cons,List.not_mem_nil,or_false] at soft
  rcases soft with rfl|rfl|rfl|rfl|rfl
  · have := mismatch (4*(r-1)+2) rfl; omega
  · have := mismatch (4*(r-1)+3) rfl; omega
  · have := mismatch (4*(r-1)) rfl; omega
  · rfl
  · have := mismatch (4*(r-1)+2) rfl; omega

/-- The first scratch read (the second successful score wait) identifies a
publishing generation for every data warp in its CTA. -/
theorem first_publication {Q L m X g k a bs} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X)
    (read : X.get (g,k)=some ⟨2252,.rd a bs⟩) (round : V5.pollRound 1257 ((X.tr g).take k)=2) :
    let n := entryOrdinal Q L (g/L.block)+3
    barOrdinal X g k=n+1 ∧ PublishesAt L X (g/L.block) n := by
  obtain ⟨j,rfl,sync⟩ := Softmax.Export.read_sync hp hX read
  have epoch := first_sync hp hX hf sync round
  constructor
  · unfold barOrdinal
    rw [List.take_add_one,show (X.tr g)[j]?=_ from sync,List.countP_append]
    exact congrArg (·+1) epoch
  intro h i p c cta low peer ord
  obtain ⟨_,one|full|half⟩ := Lib.recorded_bar hX hp.block peer
  · cases one.1
  · obtain rfl := full.2.1
    have lg := data_site hp hX read (by simp) (by dsimp; decide) (by dsimp; decide)
    have clash := peer_target hp hX peer sync (List.getElem?_eq_some_iff.mp read).1
      low lg cta (ord.trans epoch.symm)
      (show CtaBarrier.target L.block none=.ok 8 by rw [hp.block]; rfl)
      (show CtaBarrier.target L.block (some 128)=.ok 4 by rw [hp.block]; rfl)
    contradiction
  · exact half_first hp hX hf peer half.2.2 (cta ▸ ord)

/-- Across all four Softmax warps, first-round readers of a single slot
receive identical bytes when their stores agree. -/
theorem scratch_first_agree {Q L m X g k a bs h j d ys}
    (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X)
    (agree : StoreAgree L X (entryOrdinal Q L (g/L.block)+3))
    (read : X.get (g,k)=some ⟨2252,.rd a bs⟩)
    (peer : X.get (h,j)=some ⟨2252,.rd d ys⟩) (cta : g/L.block=h/L.block)
    (slot : g%L.block%4=h%L.block%4) (round : V5.pollRound 1257 ((X.tr g).take k)=2)
    (round' : V5.pollRound 1257 ((X.tr h).take j)=2) : bs=ys := by
  obtain ⟨ord,pub⟩ := first_publication hp hX hf read round
  obtain ⟨ord',_⟩ := first_publication hp hX hf peer round'
  exact scratch_reads_agree hp hX agree read peer cta slot ord (cta ▸ ord') pub

end PTX.Kernels.InklingRelDecode.Proof.Protocol.Shared

end
end

/-! ## Protocol.Shared.ScratchLater -/

section

public section
namespace PTX.Kernels.InklingRelDecode.Proof.Protocol.Shared
open PTX Softmax.Export

/-- In every round a peer at the reader's publishing generation has the
identical site and score count whenever both prefixes have crossed the same
number of optional rendezvous. This identifies the induction on branch choices. -/
theorem scratch_peer_round {Q L m X g j a bs h i p c} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X)
    (read : X.get (g,j+1)=some ⟨2252,.rd a bs⟩)
    (peer : X.IsBarrier (h,i) 0 c p) (cta : h/L.block=g/L.block) (lh : h%L.block<128)
    (ord : barOrdinal X h i=barOrdinal X g j)
    (visits : ((X.tr h).take i).countP (fun e => e.pc==2326)=
      ((X.tr g).take j).countP (fun e => e.pc==2326)) :
    p=2251 ∧ V5.pollRound 1257 ((X.tr h).take i)=V5.pollRound 1257 ((X.tr g).take j) := by
  obtain ⟨j',jj,get⟩ := Softmax.Export.read_sync hp hX read
  have eq : j'=j := by omega
  subst j'
  let r := V5.pollRound 1257 ((X.tr g).take j)
  let t := V5.pollRound 1257 ((X.tr h).take i)
  have fixG := round_barriers hp hX hf get (by simp) (by decide) (by decide)
    (n := 4*(r-1)+1) rfl
  have physG := physical_bar hp hX get (by simp) (by decide) (by decide)
  change barOrdinal X g j=_ at physG
  obtain ⟨_,one|full|half⟩ := Lib.recorded_bar hX hp.block peer
  · cases one.1
  · obtain rfl := full.2.1
    have lg := Softmax.Export.data_site hp hX read (by simp) (by dsimp; decide) (by dsimp; decide)
    have clash := peer_target hp hX peer get (List.getElem?_eq_some_iff.mp read).1
      lh lg cta ord
      (show CtaBarrier.target L.block none=.ok 8 by rw [hp.block]; rfl)
      (show CtaBarrier.target L.block (some 128)=.ok 4 by rw [hp.block]; rfl)
    contradiction
  have casesPC : ∀ q ∈ BarRow.halfZeroSites,
      (180≤q ∧ q<574) ∨ q∈[999,1012,2241,2251,2326] := by decide
  rcases casesPC _ half.2.2 with pre|soft
  · have low := Prologue.Export.preload_ordinal_bound hp hX peer pre.1 pre.2
    change barOrdinal X h i≤entryOrdinal Q L (h/L.block) at low
    rw [cta] at low
    omega
  have range : 574<p ∧ p<2331 := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at soft
    omega
  change X.get (h,i)=some ⟨p,.bar 0 c .sync⟩ at peer
  have physH := physical_bar hp hX peer (by simp) range.1 range.2
  change barOrdinal X h i=_ at physH
  rw [cta,visits] at physH
  have matchPos (u : Nat) (pos : mandatoryAt p t=some u) :
      u=4*(r-1)+1 ∧ 2≤r := by
    have fixed := round_barriers hp hX hf peer (by simp) range.1 range.2 pos
    omega
  simp only [List.mem_cons,List.not_mem_nil,or_false] at soft
  rcases soft with rfl|rfl|rfl|rfl|rfl
  · have := matchPos (4*(t-1)+2) rfl; omega
  · have := matchPos (4*(t-1)+3) rfl; omega
  · have := matchPos (4*(t-1)) rfl; omega
  · have := matchPos (4*(t-1)+1) rfl
    exact ⟨rfl,show t=r by omega⟩
  · have := matchPos (4*(t-1)+2) rfl; omega

/-- The optional barrier is counted among actual barrier-zero events. Including
the event kind in the test makes the containment true even for synthetic events. -/
@[expose] def rescaleBar (e : Event) := Execution.isBarId 0 e && e.pc==2326

public theorem count_rescale_nu {Q L m X g k} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (nu : Frame5.NoUbBefore X g k) :
    ((X.tr g).take k).countP (fun x => x.pc==2326)=((X.tr g).take k).countP rescaleBar := by
  apply List.countP_congr
  intro x mem
  obtain ⟨j,jlt,atJ⟩ := List.mem_iff_getElem.mp mem
  have jk : j<k := by simp only [List.length_take] at jlt; omega
  have full : X.get (g,j)=some x := by
    change (X.tr g)[j]?=some x
    rw [←List.getElem?_take_of_lt jk]
    exact List.getElem?_eq_some_iff.mpr ⟨jlt,atJ⟩
  by_cases pos : x.pc=2326
  · have bar := Lib.zero_event hX hp.block full (nu j jk x full)
    rw [pos] at bar
    exact (by simp [rescaleBar,pos,bar,show Lib.zeroSite 2326=true by decide])
  · simp [rescaleBar,pos]

public theorem count_rescale {Q L m X g k e} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (get : X.get (g,k)=some e) :
    ((X.tr g).take k).countP (fun x => x.pc==2326)=((X.tr g).take k).countP rescaleBar :=
  count_rescale_nu hp hX (Frame5.noUbBefore_of_get hX get)

/-- If earlier generations agree on which ones were optional, the generation
immediately before this read publishes scratch in every participating lane.
Only strictly earlier generations occur in the induction hypothesis. -/
theorem scratch_next_publication {Q L m X g j a bs} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X)
    (read : X.get (g,j+1)=some ⟨2252,.rd a bs⟩)
    (earlier : ∀ h, h/L.block=g/L.block → h%L.block<128 → ∀ n<barOrdinal X g j,
      ordEv X (Execution.isBarId 0) rescaleBar h n=ordEv X (Execution.isBarId 0) rescaleBar g n) :
    PublishesAt L X (g/L.block) (barOrdinal X g j) := by
  intro h i p c cta lh peer ord
  obtain ⟨j',jj,get⟩ := Softmax.Export.read_sync hp hX read
  have eq : j'=j := by omega
  subst j'
  apply (scratch_peer_round hp hX hf read peer cta lh ord ?_).1
  rw [count_rescale hp hX peer,count_rescale hp hX get]
  have sub (z : Event) (test : rescaleBar z=true) : Execution.isBarId 0 z=true :=
    (Bool.and_eq_true_iff.mp test).1
  rw [countP_ordinal sub,countP_ordinal sub]
  change (List.range (barOrdinal X h i)).countP _=(List.range (barOrdinal X g j)).countP _
  rw [ord]
  exact List.countP_congr fun n mem => by rw [earlier h cta lh n (List.mem_range.mp mem)]

/-- Each observed byte of the first read is sourced at a store in the same
logical score round. No race-freedom assumption is required for provenance. -/
theorem first_round_source {Q L m X g k a bs b} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X)
    (read : X.get (g,k)=some ⟨2252,.rd a bs⟩) (round : V5.pollRound 1257 ((X.tr g).take k)=2)
    (byte : b<a.size) : ∃ h u dst ys,
      ScratchByte L X g k b a bs (entryOrdinal Q L (g/L.block)+3) h u dst ys ∧
      V5.pollRound 1257 ((X.tr h).take u)=2 := by
  obtain ⟨ord,pub⟩ := first_publication hp hX hf read round
  obtain ⟨h,u,dst,ys,src⟩ := scratch_sample hp hX read ord pub byte
  refine ⟨h,u,dst,ys,src,?_⟩
  have bar := physical_bar hp hX src.store (by simp) (by dsimp; decide) (by dsimp; decide)
  change barOrdinal X h u=_ at bar
  have same := src.epoch
  unfold barOrdinal at same
  rw [List.take_add_one,show (X.tr h)[u]?=_ from src.store,List.countP_append] at same
  change barOrdinal X h u+0=entryOrdinal Q L (g/L.block)+3 at same
  rw [src.cta] at bar
  have low := before_rescale hp hX src.store (by omega)
  let r := V5.pollRound 1257 ((X.tr h).take u)
  have pos := round_barriers hp hX hf src.store (by simp) (by dsimp; decide) (by dsimp; decide)
    (n := 4*(r-1)+1) rfl
  change r=2
  omega

end PTX.Kernels.InklingRelDecode.Proof.Protocol.Shared

end
end

/-! ## Protocol.Shared.RescaleOrdinal -/

section

public section
namespace PTX.Kernels.InklingRelDecode.Proof.Protocol.Shared
open PTX Softmax.Export
open PTX.V5.Core (countP_take_mono)

private theorem mandatory_step {es : List Event} {i : Nat} {e : Event}
    (get : es[i]?=some e) (pc : e.pc=2251) :
    mandatory (es.take (i+1))=mandatory (es.take i)+1 := by
  unfold mandatory
  rw [List.take_add_one,get]
  simp [pc]
  omega

private theorem mandatory_mono' (es : List Event) {j k : Nat} (le : j≤k) :
    mandatory (es.take j)≤mandatory (es.take k) := by
  unfold mandatory
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (countP_take_mono _ es le)
    (countP_take_mono _ es le)) (countP_take_mono _ es le)) (countP_take_mono _ es le)

private theorem position_2251 {Q L m X g i c} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X)
    (get : X.get (g,i)=some ⟨2251,.bar 0 c .sync⟩) :
    mandatory ((X.tr g).take i)+2=4*(V5.pollRound 1257 ((X.tr g).take i)-1)+1 :=
  round_barriers hp hX hf get (fun _ => nofun) (by show 574<2251; decide)
    (by show 2251<2331; decide) (by simp [mandatoryAt])

/-- In one lane, two publishing syncs in the same score round are one event. -/
theorem sync_unique {Q L m X g i i' c c'} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X)
    (one : X.get (g,i)=some ⟨2251,.bar 0 c .sync⟩) (two : X.get (g,i')=some ⟨2251,.bar 0 c' .sync⟩)
    (round : V5.pollRound 1257 ((X.tr g).take i)=V5.pollRound 1257 ((X.tr g).take i')) : i=i' := by
  have a := position_2251 hp hX hf one
  have b := position_2251 hp hX hf two
  rw [round] at a
  have step {i i' c} (one : X.get (g,i)=some ⟨2251,.bar 0 c .sync⟩) (lt : i < i')
      (eq : mandatory ((X.tr g).take i)=mandatory ((X.tr g).take i')) : False := by
    have s := mandatory_step (es := X.tr g) (i := i) one rfl
    have m := mandatory_mono' (X.tr g) (show i+1 ≤ i' from lt)
    omega
  rcases Nat.lt_trichotomy i i' with lt|eq|gt
  · exact (step one lt (by omega)).elim
  · exact eq
  · exact (step two gt (by omega)).elim

private theorem bar_count {X : Execution} {g u pc c} {md : BarMode}
    (get : X.get (g,u)=some ⟨pc,.bar 0 c md⟩) :
    ((X.tr g).take (u+1)).countP (Execution.isBarId 0)=
      ((X.tr g).take u).countP (Execution.isBarId 0)+1 := by
  have : (X.tr g)[u]?=some ⟨pc,.bar 0 c md⟩ := get
  rw [List.take_add_one,this,List.countP_append]
  simp [Execution.isBarId]

private theorem bar_round {X : Execution} {g u pc c} {md : BarMode}
    (get : X.get (g,u)=some ⟨pc,.bar 0 c md⟩) :
    V5.pollRound 1257 ((X.tr g).take (u+1))=V5.pollRound 1257 ((X.tr g).take u) := by
  have : (X.tr g)[u]?=some ⟨pc,.bar 0 c md⟩ := get
  unfold V5.pollRound
  rw [List.take_add_one,this,List.countP_append]
  simp [V5.okPollAt]

/-- The publishing sync, the scratch read and the two decision shuffles of a lane lie in one
barrier-zero ordinal. -/
theorem decision_sync {Q L m X g k a b c recv ok} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X)
    (get : X.get (g,k)=some ⟨2255,.shfl .bfly a b c recv ok⟩) :
    ∃ j u ac bs, k=j+2 ∧ X.get (g,j)=some ⟨2252,.rd ac bs⟩ ∧ u+1=j ∧
      X.get (g,u)=some ⟨2251,.bar 0 (some 128) .sync⟩ ∧
      barOrdinal X g j=barOrdinal X g u+1 ∧ barOrdinal X g k=barOrdinal X g j := by
  obtain ⟨j,ac,bs,p,ok1,rfl,rd,sh,-,-,-⟩ := rescale_data hp hX get
  obtain ⟨u,eq,sync⟩ := read_sync hp hX rd
  refine ⟨j,u,ac,bs,rfl,rd,eq,sync,?_,?_⟩
  · rw [←eq]
    exact bar_count sync
  · have a1 : (X.tr g)[j]?=some ⟨2252,.rd ac bs⟩ := rd
    have a2 : (X.tr g)[j+1]?=some ⟨2253,.shfl .bfly (Lib.loadWord bs) 2 31 p ok1⟩ := sh
    unfold barOrdinal
    rw [List.take_add_one,List.take_add_one,a1,a2]
    simp [List.countP_append,Execution.isBarId]

/-- Rescale visits agree below a barrier ordinal: the counts of the optional rendezvous before two
events at the same ordinal are equal. -/
theorem visits_equal {Q L m X g j h i e e'} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X)
    (get : X.get (g,j)=some e) (peer : X.get (h,i)=some e')
    (cta : h/L.block=g/L.block) (lh : h%L.block<128)
    (ord : barOrdinal X h i=barOrdinal X g j)
    (earlier : ∀ h, h/L.block=g/L.block → h%L.block<128 → ∀ n<barOrdinal X g j,
      ordEv X (Execution.isBarId 0) rescaleBar h n=ordEv X (Execution.isBarId 0) rescaleBar g n) :
    ((X.tr h).take i).countP (fun e => e.pc==2326)=
      ((X.tr g).take j).countP (fun e => e.pc==2326) := by
  rw [count_rescale hp hX peer,count_rescale hp hX get]
  have sub (z : Event) (test : rescaleBar z=true) : Execution.isBarId 0 z=true :=
    (Bool.and_eq_true_iff.mp test).1
  rw [countP_ordinal sub,countP_ordinal sub]
  change (List.range (barOrdinal X h i)).countP _=(List.range (barOrdinal X g j)).countP _
  rw [ord]
  exact List.countP_congr fun n mem => by rw [earlier h cta lh n (List.mem_range.mp mem)]

/-- A scratch read of a data lane with the same number of earlier shuffles as the read of the
lane `x` has the same barrier-zero ordinal. -/
theorem read_ordinal {Q L m X x j u ac bs q jq a' bs'} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X)
    (read : X.get (x,j)=some ⟨2252,.rd ac bs⟩) (hu : u+1=j)
    (sync : X.get (x,u)=some ⟨2251,.bar 0 (some 128) .sync⟩)
    (earlier : ∀ h, h/L.block=x/L.block → h%L.block<128 → ∀ n<barOrdinal X x u,
      ordEv X (Execution.isBarId 0) rescaleBar h n=ordEv X (Execution.isBarId 0) rescaleBar x n)
    (lx : x%L.block<128) (lq : q%L.block<128) (cta : q/L.block=x/L.block)
    (read' : X.get (q,jq)=some ⟨2252,.rd a' bs'⟩)
    (count : ((X.tr q).take jq).countP Execution.isShfl=((X.tr x).take j).countP Execution.isShfl) :
    barOrdinal X q jq=barOrdinal X x j := by
  subst hu
  have bump : barOrdinal X x (u+1)=barOrdinal X x u+1 := bar_count sync
  have len := (List.getElem?_eq_some_iff.mp read).1
  obtain ⟨iE,pE,cE,bar,ordE⟩ := data_arrival hp hX sync len lx lq cta (fun k p ex => by
    have := scratch_exit_ordinal hp hX read ex lx lq cta.symm
    omega)
  have barE : X.get (q,iE)=some ⟨pE,.bar 0 cE .sync⟩ := bar
  obtain ⟨pe,round⟩ := scratch_peer_round hp hX hf read bar cta lq ordE
    (visits_equal hp hX sync barE cta lq ordE earlier)
  subst pe
  obtain ⟨jq0,hj,syncq⟩ := read_sync hp hX read'
  subst hj
  have same := Softmax.Export.read_round hp hX hf read read' cta.symm count.symm
  rw [bar_round sync] at same
  rw [bar_round syncq] at same
  have idx := sync_unique hp hX hf barE syncq (by rw [round,same])
  subst idx
  have bq : barOrdinal X q (iE+1)=barOrdinal X q iE+1 := bar_count syncq
  omega

end PTX.Kernels.InklingRelDecode.Proof.Protocol.Shared

end
end

/-! ## Protocol.Shared.RescaleAgree -/

section

public section
namespace PTX.Kernels.InklingRelDecode.Proof.Protocol.Shared
open PTX Softmax.Export

/-- The quad's scratch reads of one lane are at the barrier-zero ordinal of its decision. -/
private theorem quad_reads {Q L m X x k a b c recv ok} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X)
    (get : X.get (x,k)=some ⟨2255,.shfl .bfly a b c recv ok⟩) (lx : x%L.block<128)
    (earlier : ∀ h, h/L.block=x/L.block → h%L.block<128 → ∀ n<barOrdinal X x k - 1,
      ordEv X (Execution.isBarId 0) rescaleBar h n=ordEv X (Execution.isBarId 0) rescaleBar x n) :
    ∃ bsOf : Nat → List (Option Byte),
      (∀ i<4, ∃ q jq ac, q/L.block=x/L.block ∧ q%L.block%4=i ∧ q%L.block<128 ∧
        X.get (q,jq)=some ⟨2252,.rd ac (bsOf i)⟩ ∧ barOrdinal X q jq=barOrdinal X x k) ∧
      Lib.rescaleSkip L a recv=Lib.rescaleSkip L
        (Lib.minWord (Lib.loadWord (bsOf 0)) (Lib.loadWord (bsOf 2)))
        (Lib.minWord (Lib.loadWord (bsOf 1)) (Lib.loadWord (bsOf 3))) := by
  have hb : L.block=256 := hp.block
  obtain ⟨j,u,ac,bs,rfl,rd,hu,sync,o1,o2⟩ := decision_sync hp hX get
  obtain ⟨bsOf,reads,skip⟩ := decision_four hp hX hf get lx
  refine ⟨bsOf,fun i hi => ?_,skip⟩
  obtain ⟨jq,acq,get',count⟩ := reads i hi
  have lq : (x-x%4+i)%L.block<128 := by rw [hb] at lx ⊢; omega
  have ord := read_ordinal hp hX hf rd hu sync (by
      intro h ch lh n lt
      exact earlier h ch lh n (by omega)) lx lq (by rw [hb]; omega) get'
    (by rw [count]; simp)
  exact ⟨x-x%4+i,jq,acq,by rw [hb]; omega,by rw [hb] at lx ⊢; omega,lq,get',by omega⟩

/-- Two data lanes of a CTA at second decision shuffles of one barrier ordinal take the same
decision, provided the rescale visits below that ordinal agree. -/
theorem decision_agree_by {Q L m X x y kx ky ax bx cx rx okx ay by' cy ry oky}
    (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X)
    (agree : ∀ n<barOrdinal X x kx, StoreAgree L X n)
    (gx : X.get (x,kx)=some ⟨2255,.shfl .bfly ax bx cx rx okx⟩)
    (gy : X.get (y,ky)=some ⟨2255,.shfl .bfly ay by' cy ry oky⟩)
    (lx : x%L.block<128) (ly : y%L.block<128) (cta : y/L.block=x/L.block)
    (ord : barOrdinal X y ky=barOrdinal X x kx)
    (earlierX : ∀ h, h/L.block=x/L.block → h%L.block<128 → ∀ n<barOrdinal X x kx - 1,
      ordEv X (Execution.isBarId 0) rescaleBar h n=ordEv X (Execution.isBarId 0) rescaleBar x n)
    (earlierY : ∀ h, h/L.block=y/L.block → h%L.block<128 → ∀ n<barOrdinal X y ky - 1,
      ordEv X (Execution.isBarId 0) rescaleBar h n=ordEv X (Execution.isBarId 0) rescaleBar y n) :
    Lib.rescaleSkip L ax rx=Lib.rescaleSkip L ay ry := by
  obtain ⟨bsX,readsX,skipX⟩ := quad_reads hp hX hf gx lx earlierX
  obtain ⟨bsY,readsY,skipY⟩ := quad_reads hp hX hf gy ly earlierY
  obtain ⟨j,u,ac,bs,rfl,rd,hu,sync,o1,o2⟩ := decision_sync hp hX gx
  have pub := scratch_next_publication hp hX hf (j:=u) (by rw [hu]; exact rd) (by
    intro h ch lh n lt
    exact earlierX h ch lh n (by omega))
  have same (i : Nat) (hi : i<4) : bsX i=bsY i := by
    obtain ⟨q,jq,acq,ctq,sq,lq,getq,ordq⟩ := readsX i hi
    obtain ⟨q',jq',acq',ctq',sq',lq',getq',ordq'⟩ := readsY i hi
    have pub' : PublishesAt L X (q/L.block) (barOrdinal X x u) := by rw [ctq]; exact pub
    exact scratch_reads_agree hp hX (agree _ (by omega)) getq getq'
      (ctq.trans (cta.symm.trans ctq'.symm)) (sq.trans sq'.symm) (by omega) (by omega) pub'
  rw [skipX,skipY,same 0 (by omega),same 1 (by omega),same 2 (by omega),same 3 (by omega)]

end PTX.Kernels.InklingRelDecode.Proof.Protocol.Shared

end
end

/-! ## Protocol.Shared.RescaleInduction -/

section

public section
namespace PTX.Kernels.InklingRelDecode.Proof.Protocol.Shared
open PTX Softmax.Export

/-- The data lanes of one CTA have the same optional rendezvous at every barrier ordinal
below `n`. -/
@[expose] def Uniform (L : Launch) (X : Execution) (c n : Nat) : Prop :=
  ∀ a b, a/L.block=c → a%L.block<128 → b/L.block=c → b%L.block<128 → ∀ n' < n,
    ordEv X (Execution.isBarId 0) rescaleBar a n'=ordEv X (Execution.isBarId 0) rescaleBar b n'

private theorem ordEv_bar {X : Execution} {g i pc c} {md : BarMode}
    (get : X.get (g,i)=some ⟨pc,.bar 0 c md⟩) :
    ordEv X (Execution.isBarId 0) rescaleBar g (barOrdinal X g i)=(pc==2326) := by
  rw [show barOrdinal X g i=((X.tr g).take i).countP (Execution.isBarId 0) from rfl,
    ordEv_eq get (by simp [Execution.isBarId])]
  simp [rescaleBar,Execution.isBarId]

private theorem soft_or_pro : ∀ q ∈ BarRow.halfZeroSites,
    (180≤q ∧ q<574) ∨ q∈[999,1012,2241,2251,2326] := by decide

/-- A data lane at the same barrier ordinal as a lane at the optional rendezvous is at it too. -/
theorem rescale_follow_by {Q L m X x y ix iy n cx cy pcY} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X)
    (agree : ∀ m<n, StoreAgree L X m) (uni : Uniform L X (x/L.block) n)
    (lx : x%L.block<128) (ly : y%L.block<128)
    (cta : y/L.block=x/L.block)
    (bx : X.get (x,ix)=some ⟨2326,.bar 0 cx .sync⟩) (ordx : barOrdinal X x ix=n)
    (byy : X.get (y,iy)=some ⟨pcY,.bar 0 cy .sync⟩) (half : pcY∈BarRow.halfZeroSites)
    (ordy : barOrdinal X y iy=n) : pcY=2326 := by
  obtain ⟨kx,a,b',c',recv,ok,hk,gx,skipF,cnt⟩ := rescale_source hp hX bx
  obtain ⟨j,u,ac,bs,rfl,rd,hu,sync,o1,o2⟩ := decision_sync hp hX gx
  have earlierX : ∀ h, h/L.block=x/L.block → h%L.block<128 → ∀ n' < barOrdinal X x ix,
      ordEv X (Execution.isBarId 0) rescaleBar h n'=ordEv X (Execution.isBarId 0) rescaleBar x n' :=
    fun h ch lh n' lt => uni h x ch lh rfl lx n' (by omega)
  have visits := visits_equal hp hX bx byy cta ly (by omega) earlierX
  have lo : 574<2326 := by decide
  have hi : 2326<2331 := by decide
  have px := physical_bar hp hX bx (by simp) lo hi
  have mx := rescale_mandatory hp hX bx rfl (by simp)
  have rx : mandatory ((X.tr x).take ix)+2=4*(V5.pollRound 1257 ((X.tr x).take ix)-1)+2 :=
    round_barriers hp hX hf bx (fun _ => nofun) lo hi (by simp [mandatoryAt])
  change barOrdinal X x ix=_ at px
  simp only [barOrdinal] at *
  rcases soft_or_pro pcY half with pro|soft
  · have bound := Prologue.Export.preload_ordinal_bound hp hX (show X.IsBarrier (y,iy) 0 cy pcY
      from byy) pro.1 pro.2
    rw [cta] at bound
    simp only [entryOrdinal] at px
    omega
  have range : 574<pcY ∧ pcY<2331 := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at soft
    omega
  have py := physical_bar hp hX byy (by simp) range.1 range.2
  change barOrdinal X y iy=_ at py
  rw [cta] at py
  simp only [barOrdinal] at py
  have ry (t : Nat) (site : mandatoryAt pcY (V5.pollRound 1257 ((X.tr y).take iy))=some t) :
      mandatory ((X.tr y).take iy)+2=t :=
    round_barriers hp hX hf byy (fun _ => nofun) range.1 range.2 site
  simp only [List.mem_cons,List.not_mem_nil,or_false] at soft
  rcases soft with rfl|rfl|rfl|rfl|rfl
  · have Meq : mandatory ((X.tr y).take iy)=mandatory ((X.tr x).take ix) := by
      simp only [entryOrdinal] at px py
      omega
    exfalso
    rcases bar20_source hp hX byy with ⟨ky,a2,b2,c2,r2,ok2,hky,gy,skipT,cnty⟩|
      ⟨u2,e,hu2,gu,isbar,pce,cnt2,-⟩|zero
    · have agree := decision_agree_by hp hX hf
        (fun m lt => agree m (by simp only [barOrdinal] at lt; omega)) gx gy lx ly cta
        (by simp only [barOrdinal]; omega)
        (fun h ch lh n' lt => uni h x ch lh rfl lx n' (by simp only [barOrdinal] at lt; omega))
        (fun h ch lh n' lt => uni h y (ch.trans cta) lh cta ly n' (by
          simp only [barOrdinal] at lt; omega))
      rw [skipF,skipT] at agree
      exact Bool.noConfusion agree
    · have a1 := ordEv_eq gu isbar (q := rescaleBar)
      have a2 : rescaleBar e=true := by simp [rescaleBar,isbar,pce]
      have b1 := ordEv_bar sync
      have key := uni y x cta ly rfl lx (barOrdinal X x u) (by simp only [barOrdinal]; omega)
      rw [a2] at a1
      rw [b1] at key
      have : ((X.tr y).take u2).countP (Execution.isBarId 0)=barOrdinal X x u := by
        simp only [barOrdinal]
        omega
      rw [this] at a1
      rw [a1] at key
      simp at key
    · omega
  · have := ry (4*(V5.pollRound 1257 ((X.tr y).take iy)-1)+3) (by simp [mandatoryAt])
    simp only [entryOrdinal] at px py
    omega
  · have := ry (4*(V5.pollRound 1257 ((X.tr y).take iy)-1)) (by simp [mandatoryAt])
    simp only [entryOrdinal] at px py
    omega
  · have := ry (4*(V5.pollRound 1257 ((X.tr y).take iy)-1)+1) (by simp [mandatoryAt])
    simp only [entryOrdinal] at px py
    omega
  · rfl

private theorem full_not_rescale : ∀ q ∈ BarRow.fullZeroSites, q≠2326 := by decide

/-- A barrier-zero arrival at one ordinal is full for every data lane, or counted for every
data lane, once one of them has passed it. -/
theorem same_kind {Q L m X g h i j pa pb ca cb} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X)
    (one : X.IsBarrier (h,j) 0 cb pb) (last : X.IsBarrier (g,i) 0 ca pa)
    (passed : i+1<(X.tr g).length) (lg : g%L.block<128) (lh : h%L.block<128)
    (cta : h/L.block=g/L.block) (ord : barOrdinal X h j=barOrdinal X g i) :
    (cb=none ∧ ca=none ∧ pb∈BarRow.fullZeroSites ∧ pa∈BarRow.fullZeroSites) ∨
    (pb∈BarRow.halfZeroSites ∧ pa∈BarRow.halfZeroSites) := by
  obtain ⟨_,one'|f1|h1⟩ := Lib.recorded_bar hX hp.block one
  · cases one'.1
  all_goals obtain ⟨_,one''|f2|h2⟩ := Lib.recorded_bar hX hp.block last
  all_goals try cases one''.1
  · exact .inl ⟨f1.2.1,f2.2.1,f1.2.2,f2.2.2⟩
  · have cn : ca=some 128 := by simpa [BarRow.recCnt,hp.block] using h2.2.1
    subst cn
    have clash := peer_target hp hX one last passed lh lg cta ord
      (show CtaBarrier.target L.block cb=.ok 8 by rw [f1.2.1,hp.block]; rfl)
      (show CtaBarrier.target L.block (some 128)=.ok 4 by rw [hp.block]; rfl)
    contradiction
  · have cn : cb=some 128 := by simpa [BarRow.recCnt,hp.block] using h1.2.1
    subst cn
    have clash := peer_target hp hX one last passed lh lg cta ord
      (show CtaBarrier.target L.block (some 128)=.ok 4 by rw [hp.block]; rfl)
      (show CtaBarrier.target L.block ca=.ok 8 by rw [f2.2.1,hp.block]; rfl)
    contradiction
  · exact .inr ⟨h1.2.2,h2.2.2⟩

/-- **The data lanes of a CTA agree on every optional rendezvous before a scratch read.** The
induction is over barrier-zero ordinals: the decisions of one round are the same function of
the four published words, the published words are the same by race freedom, and the decision
fixes whether the next ordinal is the optional one. -/
theorem rescale_agree_by {Q L m X g j e} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X)
    (agree : ∀ m<barOrdinal X g j, StoreAgree L X m) (get : X.get (g,j)=some e)
    (nu : ∀ f, e.kind≠.ub f) (early : Lib.afterFinal e.pc=0)
    (other : Lib.finalSync e.pc=false) (lg : g%L.block<128) :
    Uniform L X (g/L.block) (barOrdinal X g j) := by
  suffices ∀ N, N ≤ barOrdinal X g j → Uniform L X (g/L.block) N from this _ le_rfl
  intro N
  induction N with
  | zero =>
    intro _ x y _ _ _ _ n' lt
    omega
  | succ N ih =>
    intro hN
    have uni := ih (by omega)
    have key : ∀ h, h/L.block=g/L.block → h%L.block<128 →
        ordEv X (Execution.isBarId 0) rescaleBar h N=
          ordEv X (Execution.isBarId 0) rescaleBar g N := by
      intro h ch lh
      obtain ⟨iA,pA,cA,mdA,ilt,eA,ordA⟩ := BarOrder.nth_bar (X:=X) (g:=g) (f:=j) (q:=N)
        (id:=0) hN
      obtain ⟨rfl,-⟩ := Lib.recorded_bar hX hp.block eA
      have len : j<(X.tr g).length := (List.getElem?_eq_some_iff.mp get).1
      have passed : iA+1<(X.tr g).length := by omega
      have hN' : N+1≤((X.tr g).take j).countP (Execution.isBarId 0) := hN
      have ordA'' : ((X.tr g).take iA).countP (Execution.isBarId 0)=N := ordA
      obtain ⟨iH,pH,cH,barH,ordH⟩ := data_arrival hp hX (show X.IsBarrier (g,iA) 0 cA pA from eA)
        passed lg lh ch (fun k p ex => by
          have := exit_ordinal hp hX get nu early other ex lg lh ch.symm
          simp only [barOrdinal] at this ⊢
          omega)
      have eH : X.get (h,iH)=some ⟨pH,.bar 0 cH .sync⟩ := barH
      have fA := ordEv_bar eA
      have fH := ordEv_bar eH
      have ordA' : barOrdinal X g iA=N := ordA
      rw [ordA'] at fA
      rw [ordH,ordA'] at fH
      rw [fH,fA]
      rcases same_kind hp hX barH (show X.IsBarrier (g,iA) 0 cA pA from eA) passed lg lh ch ordH
        with ⟨-,-,fh,fa⟩|⟨hh,ha⟩
      · simp [full_not_rescale _ fh,full_not_rescale _ fa]
      · have uniH : Uniform L X (h/L.block) N := by rw [ch]; exact uni
        by_cases a2326 : pA=2326
        · subst a2326
          have := rescale_follow_by hp hX hf (fun m lt => agree m (by omega)) uni lg lh ch eA
            ordA' eH hh (ordH.trans ordA')
          rw [this]
        · by_cases h2326 : pH=2326
          · subst h2326
            have := rescale_follow_by hp hX hf (fun m lt => agree m (by omega)) uniH lh lg
              ch.symm eH (ordH.trans ordA') eA ha ordA'
            exact absurd this a2326
          · simp [a2326,h2326]
    intro x y hx lx hy ly n' lt
    by_cases below : n'<N
    · exact uni x y hx lx hy ly n' below
    · have : n'=N := by omega
      subst this
      rw [key x (hx.trans rfl) lx,key y hy ly]

theorem decision_agree {Q L m X x y kx ky ax bx cx rx okx ay by' cy ry oky}
    (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X)
    (safe : ¬Race L X)
    (gx : X.get (x,kx)=some ⟨2255,.shfl .bfly ax bx cx rx okx⟩)
    (gy : X.get (y,ky)=some ⟨2255,.shfl .bfly ay by' cy ry oky⟩)
    (lx : x%L.block<128) (ly : y%L.block<128) (cta : y/L.block=x/L.block)
    (ord : barOrdinal X y ky=barOrdinal X x kx)
    (earlierX : ∀ h, h/L.block=x/L.block → h%L.block<128 → ∀ n<barOrdinal X x kx - 1,
      ordEv X (Execution.isBarId 0) rescaleBar h n=ordEv X (Execution.isBarId 0) rescaleBar x n)
    (earlierY : ∀ h, h/L.block=y/L.block → h%L.block<128 → ∀ n<barOrdinal X y ky - 1,
      ordEv X (Execution.isBarId 0) rescaleBar h n=ordEv X (Execution.isBarId 0) rescaleBar y n) :
    Lib.rescaleSkip L ax rx=Lib.rescaleSkip L ay ry :=
  decision_agree_by hp hX hf (fun _ _ => StoreAgree.of_safe hX safe) gx gy lx ly cta ord
    earlierX earlierY

theorem rescale_follow {Q L m X x y ix iy n cx cy pcY} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X) (safe : ¬Race L X)
    (uni : Uniform L X (x/L.block) n) (lx : x%L.block<128) (ly : y%L.block<128)
    (cta : y/L.block=x/L.block)
    (bx : X.get (x,ix)=some ⟨2326,.bar 0 cx .sync⟩) (ordx : barOrdinal X x ix=n)
    (byy : X.get (y,iy)=some ⟨pcY,.bar 0 cy .sync⟩) (half : pcY∈BarRow.halfZeroSites)
    (ordy : barOrdinal X y iy=n) : pcY=2326 :=
  rescale_follow_by hp hX hf (fun _ _ => StoreAgree.of_safe hX safe) uni lx ly cta bx ordx byy
    half ordy

theorem rescale_agree {Q L m X g j e} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X) (safe : ¬Race L X)
    (get : X.get (g,j)=some e) (nu : ∀ f, e.kind≠.ub f) (early : Lib.afterFinal e.pc=0)
    (other : Lib.finalSync e.pc=false) (lg : g%L.block<128) :
    Uniform L X (g/L.block) (barOrdinal X g j) :=
  rescale_agree_by hp hX hf (fun _ _ => StoreAgree.of_safe hX safe) get nu early other lg

end PTX.Kernels.InklingRelDecode.Proof.Protocol.Shared

end
end

/-! ## Protocol.Bar.LoopLag -/

section

public section

/-! # The loop generations of barrier 0: a data lane with no more events is no later

The data lanes of a CTA agree on which of their barrier-zero events are optional rendezvous
(`Uniform`, from `rescale_agree`). So a lane with no more barrier-zero events than a lane at a
half-CTA rendezvous has no more fixed ones either, and no more optional ones than it. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Protocol.Bar
open PTX PTX.V5.Progress Protocol.Shared Export
open PTX.V5.Core (exists_nth eq_of_count_eq countP_take_mono countP_take_le_length nthEv
  countP_take_succ nthEv_unique exists_nthEv nthEv_spec nthEv_eq nthEv_lt_iff nthEv_spec_of_get
  nthEv_lt)

variable {Q : Params} {L : Launch} {m : Mem0} {X : Execution}

/-- The optional rendezvous of a prefix, by ordinal: the lane with fewer barrier-zero events has
the optional rendezvous of the other's earlier ones, and the others in its window. -/
private theorem window {x y jx jy : Nat}
    (hle : ((X.tr y).take jy).countP (Execution.isBarId 0) ≤
      ((X.tr x).take jx).countP (Execution.isBarId 0))
    (same : ∀ n < ((X.tr x).take jx).countP (Execution.isBarId 0),
      ordEv X (Execution.isBarId 0) rescaleBar y n = ordEv X (Execution.isBarId 0) rescaleBar x n) :
    ∃ W, ((X.tr x).take jx).countP rescaleBar = ((X.tr y).take jy).countP rescaleBar + W ∧
      W ≤ ((X.tr x).take jx).countP (Execution.isBarId 0) -
        ((X.tr y).take jy).countP (Execution.isBarId 0) ∧
      (W = ((X.tr x).take jx).countP (Execution.isBarId 0) -
        ((X.tr y).take jy).countP (Execution.isBarId 0) →
        ∀ n, ((X.tr y).take jy).countP (Execution.isBarId 0) ≤ n →
          n < ((X.tr x).take jx).countP (Execution.isBarId 0) →
          ordEv X (Execution.isBarId 0) rescaleBar x n = true) := by
  have hq : ∀ e, rescaleBar e = true → Execution.isBarId 0 e = true := fun e h => by
    simpa [rescaleBar] using (Bool.and_eq_true_iff.mp h).1
  rw [countP_ordinal hq, countP_ordinal hq]
  generalize ((X.tr x).take jx).countP (Execution.isBarId 0) = Nx at *
  generalize ((X.tr y).take jy).countP (Execution.isBarId 0) = Ny at *
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
  rw [List.range_add, List.countP_append]
  have eq : (List.range Ny).countP (ordEv X (Execution.isBarId 0) rescaleBar y) =
      (List.range Ny).countP (ordEv X (Execution.isBarId 0) rescaleBar x) :=
    List.countP_congr fun n hn => by rw [same n (by have := List.mem_range.mp hn; omega)]
  refine ⟨(List.range d).countP (fun k => ordEv X (Execution.isBarId 0) rescaleBar x (Ny + k)),
    by rw [eq, List.countP_map]; rfl, ?_, fun hW n h1 h2 => ?_⟩
  · rw [Nat.add_sub_cancel_left]
    exact List.countP_le_length.trans (by simp)
  · rw [Nat.add_sub_cancel_left] at hW
    have all := List.countP_eq_length.mp (hW.trans (by simp))
    have := all (n - Ny) (List.mem_range.mpr (by omega))
    simpa [Nat.add_sub_cancel' h1] using this

/-- **Two visits of the optional rendezvous are not at consecutive ordinals of a lane**, when the
earlier ordinal's event is a visit by the lane's agreement with another. -/
private theorem consecutive {Q L m X g j k} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X) (nug : NoUbLane X g)
    (he : X.get (g, j) = some ⟨2326, k⟩)
    (hN : 1 ≤ ((X.tr g).take j).countP (Execution.isBarId 0))
    (hv : ordEv X (Execution.isBarId 0) rescaleBar g
      (((X.tr g).take j).countP (Execution.isBarId 0) - 1) = true) : False := by
  obtain ⟨i1, e1, hlt, get1, bar1, cnt1⟩ := exists_nthEv (X := X) (p := Execution.isBarId 0)
    (g := g) (k := j) (n := ((X.tr g).take j).countP (Execution.isBarId 0) - 1) (by omega)
  have eq := ordEv_eq (q := rescaleBar) get1 bar1
  rw [cnt1, hv] at eq
  have pc : e1.pc = 2326 := by
    simpa [rescaleBar] using (Bool.and_eq_true_iff.mp eq.symm).2
  obtain ⟨p1, k1⟩ := e1
  change p1 = 2326 at pc
  subst pc
  exact no_two_visits hp hX hf nug get1 he hlt (by omega)

/-- The comparison of a data lane's prefix with a half-CTA rendezvous of another, with no more
barrier-zero events: no later, and equal only at the rendezvous's site with the whole window of
ordinals between them optional. -/
private theorem lag_at {g j y pc t} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X) (safe : ¬Race L X)
    (nu : ∀ y, NoUbLane X y) (hy : y < L.threads) (cta : y / L.block = g / L.block)
    (lg : g % L.block < 128) (ly : y % L.block < 128)
    (he : X.get (g, j) = some ⟨pc, .bar 0 (some 128) .sync⟩) (hh : pc ∈ BarRow.halfZeroSites)
    (same : ∀ n < ((X.tr g).take j).countP (Execution.isBarId 0),
      ordEv X (Execution.isBarId 0) rescaleBar y n = ordEv X (Execution.isBarId 0) rescaleBar g n)
    (ht : t ≤ (X.tr y).length) (hal : TcAlive Q L X y t)
    (hN : ((X.tr y).take t).countP (Execution.isBarId 0) ≤
      ((X.tr g).take j).countP (Execution.isBarId 0)) :
    timeAt (scheduleV Q L) X y t ≤ timeAt (scheduleV Q L) X g j ∧
      (timeAt (scheduleV Q L) X y t = timeAt (scheduleV Q L) X g j →
        (∀ e, X.get (y, t) = some e → e.pc = pc) ∧
        ∀ n, ((X.tr y).take t).countP (Execution.isBarId 0) ≤ n →
          n < ((X.tr g).take j).countP (Execution.isBarId 0) →
          ordEv X (Execution.isBarId 0) rescaleBar g n = true) := by
  obtain ⟨W, hW1, hW2, hW3⟩ := window hN same
  have vy := count_rescale_nu hp hX ((nu y).before t)
  have vg := count_rescale hp hX he
  have hV : ((X.tr y).take t).countP (Execution.isBarId 0) +
        ((X.tr g).take j).countP (fun e => e.pc == 2326) ≤
      ((X.tr g).take j).countP (Execution.isBarId 0) +
        ((X.tr y).take t).countP (fun e => e.pc == 2326) := by
    rw [vy, vg]; omega
  rcases loop_cmp hp hX hf hy (nu y) cta ly he hh ht hal hV with ⟨l1, l2⟩ | ⟨p2326, eq, post⟩
  · refine ⟨l1, fun h => ?_⟩
    obtain ⟨e1, e2⟩ := l2 h
    rw [vy, vg] at e2
    exact ⟨e1, hW3 (by omega)⟩
  · exfalso
    subst p2326
    rw [vy, vg] at eq
    have hW : W = ((X.tr g).take j).countP (Execution.isBarId 0) -
        ((X.tr y).take t).countP (Execution.isBarId 0) := by omega
    have nug := nu g
    by_cases lt : ((X.tr y).take t).countP (Execution.isBarId 0) <
        ((X.tr g).take j).countP (Execution.isBarId 0)
    · refine consecutive hp hX hf nug he (by omega) ?_
      exact hW3 hW _ (by omega) (by omega)
    · have heq : ((X.tr y).take t).countP (Execution.isBarId 0) =
          ((X.tr g).take j).countP (Execution.isBarId 0) := by omega
      rcases post with ⟨u, kd, gu, hc⟩ | ⟨v, a, b, c, r, ok, gv, skip, cv⟩
      · have bar : Execution.isBarId 0 ⟨2326, kd⟩ = true := by
          rw [Lib.zero_event hX hp.block gu ((nu y).kind gu)]
          show Lib.zeroSite 2326 = true
          decide +kernel
        have o := ordEv_eq (q := rescaleBar) gu bar
        have n1 : ((X.tr y).take u).countP (Execution.isBarId 0) =
            ((X.tr g).take j).countP (Execution.isBarId 0) - 1 := by omega
        rw [n1] at o
        have o' : ordEv X (Execution.isBarId 0) rescaleBar y
            (((X.tr g).take j).countP (Execution.isBarId 0) - 1) = true := by
          rw [o]; simp [rescaleBar, bar]
        refine consecutive hp hX hf nug he (by omega) ?_
        rw [← same _ (by omega)]
        exact o'
      · obtain ⟨kx, ax, bx, cx, recv, okx, hk, gsx, skipF, cnt⟩ := Softmax.Export.rescale_source
          hp hX he
        have uni : ∀ {x kx ax bx cx rx okx},
            X.get (x, kx) = some ⟨2255, .shfl .bfly ax bx cx rx okx⟩ → x % L.block < 128 →
            Uniform L X (x / L.block) (barOrdinal X x kx) := fun gs lane =>
          rescale_agree hp hX hf safe gs (fun _ => nofun)
            (by show Lib.afterFinal 2255 = 0; decide) (by show Lib.finalSync 2255 = false; decide)
            lane
        have uniX := uni gsx lg
        have uniY := uni gv ly
        have agree := decision_agree hp hX hf safe gsx gv lg ly cta
          (by simp only [barOrdinal] at cnt ⊢; omega)
          (fun h' ch lh n' lt => uniX h' g ch lh rfl lg n'
            (by simp only [barOrdinal] at lt ⊢; omega))
          (fun h' ch lh n' lt => uniY h' y ch lh rfl ly n'
            (by simp only [barOrdinal] at lt ⊢; omega))
        rw [skipF, skip] at agree
        exact Bool.noConfusion agree

private theorem half_early : ∀ p ∈ BarRow.halfZeroSites,
    Lib.afterFinal p = 0 ∧ Lib.finalSync p = false ∧ Lib.zeroSite p = true := by decide

/-- **A data lane with no more barrier-zero events than precede a half-CTA rendezvous has not
exited and is no later than it.** -/
public theorem loop_lag {g j y pc} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X) (safe : ¬Race L X)
    (nu : ∀ y, NoUbLane X y) (hy : y < L.threads) (cta : y / L.block = g / L.block)
    (lg : g % L.block < 128) (ly : y % L.block < 128)
    (he : X.get (g, j) = some ⟨pc, .bar 0 (some 128) .sync⟩)
    (hle : (X.tr y).countP (Execution.isBarId 0) ≤
      ((X.tr g).take j).countP (Execution.isBarId 0)) :
    (∀ k pc', X.get (y, k) ≠ some ⟨pc', .exit⟩) ∧
      threadTime (scheduleV Q L) X y ≤ timeAt (scheduleV Q L) X g j := by
  have hh : pc ∈ BarRow.halfZeroSites := by
    obtain ⟨_, r⟩ := Lib.recorded_bar hX hp.block he
    rcases r with one | full | half
    · cases one.1
    · exact absurd full.2.1 (by simp)
    · exact half.2.2
  obtain ⟨early, other, zero⟩ := half_early pc hh
  have uni := rescale_agree hp hX hf safe he (by simp) early other lg
  have same : ∀ n < ((X.tr g).take j).countP (Execution.isBarId 0),
      ordEv X (Execution.isBarId 0) rescaleBar y n =
        ordEv X (Execution.isBarId 0) rescaleBar g n :=
    fun n hn => uni y g cta ly rfl lg n hn
  refine ⟨fun k pc' ex => ?_, ?_⟩
  · have lt := exit_ordinal hp hX he (by simp) early other ex lg ly cta.symm
    have := List.Sublist.countP_le (p := Execution.isBarId 0) (List.take_sublist k (X.tr y))
    simp only [barOrdinal] at lt
    omega
  · rw [threadTime_eq_timeAt]
    rcases tc_time_cases hf hy (X.tr y).length with hal | h0 | ⟨hpos, hal, hteq⟩
    · exact (lag_at hp hX hf safe nu hy cta lg ly he hh same le_rfl hal
        (by rwa [List.take_length])).1
    · rw [h0]; exact Nat.zero_le _
    · have hN' : ((X.tr y).take ((X.tr y).length - 1)).countP (Execution.isBarId 0) ≤
          ((X.tr g).take j).countP (Execution.isBarId 0) :=
        (List.Sublist.countP_le (List.take_sublist _ _)).trans (by simpa using hle)
      obtain ⟨l1, l2⟩ := lag_at hp hX hf safe nu hy cta lg ly he hh same (by omega) hal hN'
      rw [hteq]
      by_cases hlt : timeAt (scheduleV Q L) X y ((X.tr y).length - 1) <
          timeAt (scheduleV Q L) X g j
      · omega
      · obtain ⟨pcs, win⟩ := l2 (by omega)
        obtain ⟨ev, gev⟩ : ∃ ev, X.get (y, (X.tr y).length - 1) = some ev :=
          ⟨_, List.getElem?_eq_getElem (show (X.tr y).length - 1 < (X.tr y).length by omega)⟩
        have evpc := pcs ev gev
        have bar : Execution.isBarId 0 ev = true := by
          rw [Lib.zero_event hX hp.block gev ((nu y).kind gev), evpc]
          exact zero
        have step := countP_take_succ (p := Execution.isBarId 0) gev bar
        rw [Nat.sub_add_cancel (by omega), List.take_length] at step
        have all := win _ le_rfl (by omega)
        have o := ordEv_eq (q := rescaleBar) gev bar
        rw [same _ (by omega), all] at o
        have p2326 : pc = 2326 := by
          have h2 : (Execution.isBarId 0 ev && ev.pc == 2326) = true := o.symm
          have h3 := beq_iff_eq.mp ((Bool.and_eq_true _ _).mp h2).2
          rw [← evpc]; exact h3
        subst p2326
        exfalso
        exact consecutive hp hX hf (nu g) he (by omega) (win _ (by omega) (by omega))

end PTX.Kernels.InklingRelDecode.Proof.Protocol.Bar

end
end

/-! ## Protocol.Shared.PeerRound -/

section

public section
namespace PTX.Kernels.InklingRelDecode.Proof.Protocol.Shared
open PTX Softmax.Export

private theorem bar_keeps {X : Execution} {g u pc c} {md : BarMode} (key : Nat)
    (get : X.get (g,u)=some ⟨pc,.bar 0 c md⟩) :
    V5.pollRound key ((X.tr g).take (u+1))=V5.pollRound key ((X.tr g).take u) := by
  have : (X.tr g)[u]?=some ⟨pc,.bar 0 c md⟩ := get
  unfold V5.pollRound
  rw [List.take_add_one,this,List.countP_append]
  simp [V5.okPollAt]

private theorem half_sites : ∀ q ∈ BarRow.halfZeroSites,
    (180≤q ∧ q<574) ∨ q∈[999,1012,2241,2251,2326] := by decide

/-- A data lane at the barrier-zero ordinal of lane zero's last rendezvous of a round is at that
rendezvous of the same round. -/
private theorem same_round {Q L m X x y ix iy n cx cy pcY} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X)
    (uni : Uniform L X (x/L.block) n) (lx : x%L.block<128) (ly : y%L.block<128)
    (cta : y/L.block=x/L.block) (passed : ix+1<(X.tr x).length)
    (bx : X.get (x,ix)=some ⟨1012,.bar 0 cx .sync⟩) (ordx : barOrdinal X x ix=n)
    (byy : X.get (y,iy)=some ⟨pcY,.bar 0 cy .sync⟩) (ordy : barOrdinal X y iy=n) :
    pcY=1012 ∧ V5.pollRound 1257 ((X.tr y).take iy)=V5.pollRound 1257 ((X.tr x).take ix) := by
  have lo : 574<1012 := by decide
  have hi : 1012<2331 := by decide
  have visits := visits_equal hp hX bx byy cta ly (by omega)
    (fun h ch lh n' lt => uni h x ch lh rfl lx n' (by omega))
  have px := physical_bar hp hX bx (by simp) lo hi
  have rx : mandatory ((X.tr x).take ix)+2=4*(V5.pollRound 1257 ((X.tr x).take ix)-1)+3 :=
    round_barriers hp hX hf bx (fun _ => nofun) lo hi (by simp [mandatoryAt])
  have posx := bar_polls hp hX hf bx (by simp)
  simp only [barOrdinal] at ordx ordy
  have half : pcY∈BarRow.halfZeroSites := by
    rcases same_kind hp hX byy bx passed lx ly cta (by simp only [barOrdinal]; omega) with
      ⟨-,none,-,bad⟩|⟨hh,-⟩
    · exact absurd bad (by decide)
    · exact hh
  rcases half_sites pcY half with pro|soft
  · have bound := Prologue.Export.preload_ordinal_bound hp hX (show X.IsBarrier (y,iy) 0 cy pcY
      from byy) pro.1 pro.2
    rw [cta] at bound
    simp only [entryOrdinal] at px
    omega
  have range : 574<pcY ∧ pcY<2331 := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at soft
    omega
  have py := physical_bar hp hX byy (by simp) range.1 range.2
  rw [cta] at py
  have ry (t : Nat) (site : mandatoryAt pcY (V5.pollRound 1257 ((X.tr y).take iy))=some t) :
      mandatory ((X.tr y).take iy)+2=t :=
    round_barriers hp hX hf byy (fun _ => nofun) range.1 range.2 site
  simp only [List.mem_cons,List.not_mem_nil,or_false] at soft
  simp only [entryOrdinal] at px py
  rcases soft with rfl|rfl|rfl|rfl|rfl
  · have := ry (4*(V5.pollRound 1257 ((X.tr y).take iy)-1)+2) (by simp [mandatoryAt])
    omega
  · have := ry (4*(V5.pollRound 1257 ((X.tr y).take iy)-1)+3) (by simp [mandatoryAt])
    have posy := bar_polls hp hX hf byy (by simp)
    exact ⟨rfl,by omega⟩
  · have := ry (4*(V5.pollRound 1257 ((X.tr y).take iy)-1)) (by simp [mandatoryAt])
    omega
  · have := ry (4*(V5.pollRound 1257 ((X.tr y).take iy)-1)+1) (by simp [mandatoryAt])
    omega
  · have := ry (4*(V5.pollRound 1257 ((X.tr y).take iy)-1)+2) (by simp [mandatoryAt])
    omega

/-- **A publication of lane zero is preceded, in every data lane of the CTA that is still running
or has finished, by the same round's polls.** The lane's rendezvous at the ordinal of lane zero's
last mandatory rendezvous of the round is in the same round. -/
public theorem peer_polls {Q L m X x g i l tx cnt rel sc} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X) (safe : ¬Race L X)
    (arr : X.get (x,i)=some ⟨1013,.arrive l tx cnt rel sc⟩) (lx : x%L.block<128)
    (lg : g%L.block<128) (cta : g/L.block=x/L.block) :
    let n := ((X.tr x).take i).countP (fun e : Event => e.pc==1013)
    n+1≤V5.pollRound 1257 (X.tr g) ∧ n≤V5.pollRound 2239 (X.tr g) := by
  obtain ⟨u,c,hu,bar⟩ := arrive_source hp hX arr
  obtain ⟨pn,ps⟩ := arrival_polls hp hX hf arr
  have len : i<(X.tr x).length := (List.getElem?_eq_some_iff.mp arr).1
  subst hu
  have uni := rescale_agree hp hX hf safe bar (fun _ => nofun) rfl rfl lx
  obtain ⟨j,p,c',barG,ord⟩ := data_arrival hp hX (show X.IsBarrier (x,u) 0 c 1012 from bar) len
    lx lg cta (fun k p ex => exit_ordinal hp hX bar (fun _ => nofun) rfl rfl ex lx lg cta.symm)
  have barG' : X.get (g,j)=some ⟨p,.bar 0 c' .sync⟩ := barG
  obtain ⟨rfl,round⟩ := same_round hp hX hf uni lx lg cta len bar rfl barG' ord
  rw [←bar_keeps 1257 bar] at round
  rw [ps] at round
  have posG := bar_polls hp hX hf barG' (by simp)
  have lenG : j≤(X.tr g).length := (List.getElem?_eq_some_iff.mp barG').1.le
  have a := V5.Core.countP_take_mono (V5.okPollAt 1257) (X.tr g) lenG
  have b := V5.Core.countP_take_mono (V5.okPollAt 2239) (X.tr g) lenG
  rw [List.take_length] at a b
  change V5.pollRound 1257 _≤V5.pollRound 1257 (X.tr g) at a
  change V5.pollRound 2239 _≤V5.pollRound 2239 (X.tr g) at b
  dsimp only
  omega

end PTX.Kernels.InklingRelDecode.Proof.Protocol.Shared

end
end

/-! ## Protocol.Tc.Agree -/

section

public section

/-! # ERR-ALIGNED, `tcgen05` collectives: the lanes of a warp agree

Two lanes of a warp at their `k`-th collective `tcgen05` event are at one pc. By induction on `k`:
the earlier collective events of the two lanes are at the same pcs, so the numbers of earlier events
at each data position agree and so do the paired Tensor Memory operations. Those counts fix the
position (`Lib.tcVec_cases`), but for the rescale decision: the O load and the P store of a round
follow the same events. A lane that loads O decided to rescale and one that stores P did not (or
rescaled and passed the store's wait), and the decisions of a CTA's data lanes agree. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Protocol.Tc
open PTX PTX.Tmem.Pair Protocol.Shared Softmax.Export
open PTX.V5.Core (exists_nth eq_of_count_eq countP_take_mono countP_take_le_length nthEv
  countP_take_succ nthEv_unique exists_nthEv nthEv_spec nthEv_eq nthEv_lt_iff nthEv_spec_of_get
  nthEv_lt)

variable {Q : Params} {L : Launch} {m : Mem0} {X : Execution}

theorem tc_count_agree {q : Event → Bool} (hqp : ∀ e, q e = true → isTcColl e = true)
    {x jx y jy k : Nat} (ox : ((X.tr x).take jx).countP isTcColl = k)
    (oy : ((X.tr y).take jy).countP isTcColl = k)
    (same : ∀ n < k, ordEv X isTcColl q x n = ordEv X isTcColl q y n) :
    ((X.tr x).take jx).countP q = ((X.tr y).take jy).countP q := by
  rw [countP_ordinal hqp,countP_ordinal hqp,ox,oy]
  exact List.countP_congr fun n mem => by rw [same n (List.mem_range.mp mem)]

theorem ord_same {q : Event → Bool} {x jx y jy k : Nat}
    (ox : k ≤ ((X.tr x).take jx).countP isTcColl) (oy : k ≤ ((X.tr y).take jy).countP isTcColl)
    (ih : ∀ n < k, ∀ {ix iy ex ey}, X.get (x,ix) = some ex → X.get (y,iy) = some ey →
      isTcColl ex = true → isTcColl ey = true → ((X.tr x).take ix).countP isTcColl = n →
      ((X.tr y).take iy).countP isTcColl = n → ex.pc = ey.pc)
    (agree : ∀ {ix iy ex ey}, X.get (x,ix) = some ex → X.get (y,iy) = some ey →
      isTcColl ex = true → isTcColl ey = true → ex.pc = ey.pc → q ex = q ey) :
    ∀ n < k, ordEv X isTcColl q x n = ordEv X isTcColl q y n := by
  intro n hn
  obtain ⟨ix,ex,-,gx,tx,cx⟩ := exists_nthEv (X := X) (p := isTcColl) (g := x) (k := jx) (n := n)
    (by omega)
  obtain ⟨iy,ey,-,gy,ty,cy⟩ := exists_nthEv (X := X) (p := isTcColl) (g := y) (k := jy) (n := n)
    (by omega)
  have a := ordEv_eq (q := q) gx tx
  have b := ordEv_eq (q := q) gy ty
  rw [cx] at a
  rw [cy] at b
  rw [a,b]
  exact agree gx gy tx ty (ih n hn gx gy tx ty cx cy)

theorem tc_false {e : Event} (h : isTcColl e = true) : ∀ f, e.kind ≠ .ub f := by
  obtain ⟨pc,k⟩ := e
  intro f eq
  change k = .ub f at eq
  subst eq
  simp [isTcColl] at h

private theorem count_succ_of_not {g j : Nat} {e : Event} {p : Event → Bool}
    (he : X.get (g,j) = some e) (hp : p e = false) :
    ((X.tr g).take (j+1)).countP p = ((X.tr g).take j).countP p := by
  have he' : (X.tr g)[j]? = some e := he
  rw [List.take_add_one,he',Option.toList_some,List.countP_append]
  simp [hp]

/-- **A lane at the O load of a rescale and a lane at the P store of the same round with the same
earlier events cannot be.** -/
private theorem clash (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (hf : Follow Q L X) (safe : ¬Race L X) {k x y jx jy i R : Nat} {kx ky : Kind}
    (w : SameWarp L x y)
    (gx : X.get (x,jx) = some ⟨2260,kx⟩) (gy : X.get (y,jy) = some ⟨1009,ky⟩)
    (tcx : isTcColl ⟨2260,kx⟩ = true) (tcy : isTcColl ⟨1009,ky⟩ = true)
    (ox : ((X.tr x).take jx).countP isTcColl = k) (oy : ((X.tr y).take jy).countP isTcColl = k)
    (ih : ∀ n < k, ∀ {x' y' ix iy ex ey}, SameWarp L x' y' → X.get (x',ix) = some ex →
      X.get (y',iy) = some ey → isTcColl ex = true → isTcColl ey = true →
      ((X.tr x').take ix).countP isTcColl = n → ((X.tr y').take iy).countP isTcColl = n →
      ex.pc = ey.pc)
    (pos : 1 ≤ i)
    (Nx : ((X.tr x).take jx).countP (Execution.isBarId 0) + 2 =
      3 + 5 * Iface.preloadCount Q L (x/L.block) + 4 * i + 2 + R)
    (Ny : ((X.tr y).take jy).countP (Execution.isBarId 0) + 2 =
      3 + 5 * Iface.preloadCount Q L (y/L.block) + 4 * i + 3 + R)
    (Rx : ((X.tr x).take jx).countP (fun e => e.pc == 2326) = R)
    (Ry : ((X.tr y).take jy).countP (fun e => e.pc == 2326) = R) : False := by
  have cta : x/L.block = y/L.block := w.1.2.2
  have lx : x%L.block < 128 := Export.tc_data_lane hp hX hf gx tcx
  have ly : y%L.block < 128 := Export.tc_data_lane hp hX hf gy tcy
  rw [← cta] at Ny
  obtain ⟨ux,a,b,c,r,ok,hux,gsx,skipF,cntx⟩ := ldO_source hp hX gx (tc_false tcx)
  obtain ⟨uy,e,huy,gey,pce,isb⟩ := tmemSt_source hp hX gy (tc_false tcy)
  obtain ⟨pe,ke⟩ := e
  change pe = 999 at pce
  subst pce
  cases ke <;> simp only [Execution.isBarId,Bool.false_eq_true] at isb
  rename_i id cnt md
  simp only [beq_iff_eq] at isb
  subst isb
  obtain ⟨hmd,-⟩ := Lib.recorded_bar hX hp.block gey
  subst hmd
  have stepy := countP_take_succ (p := Execution.isBarId 0) gey (by simp [Execution.isBarId])
  rw [huy] at stepy
  subst huy
  rcases bar20_source hp hX gey with ⟨kk,a2,b2,c2,r2,ok2,hkk,gys,skipT,cnty⟩|
    ⟨u2,e,hu2,gu,isbar,pce,cnt2,e2,e1,g2,p2,n2,g1,p1,n1⟩|zero
  · have uniX := rescale_agree hp hX hf safe gsx (fun _ => nofun)
      (by show Lib.afterFinal 2255=0; decide)
      (by show Lib.finalSync 2255=false; decide) lx
    have uniY := rescale_agree hp hX hf safe gys (fun _ => nofun)
      (by show Lib.afterFinal 2255=0; decide)
      (by show Lib.finalSync 2255=false; decide) ly
    have agree := decision_agree hp hX hf safe gsx gys lx ly cta.symm
      (by simp only [barOrdinal]; omega)
      (fun h ch lh n' lt => uniX h x ch lh rfl lx n' (by simp only [barOrdinal] at lt ⊢; omega))
      (fun h ch lh n' lt => uniY h y ch lh rfl ly n' (by simp only [barOrdinal] at lt ⊢; omega))
    rw [skipF,skipT] at agree
    exact Bool.noConfusion agree
  · have tc1 : isTcColl e1 = true := by
      rw [Lib.tcColl_event hX g1 n1]
      simp [p1,Lib.dataPcs]
    have c1 := countP_take_succ (p := isTcColl) g1 tc1
    rw [show u2+2+1 = uy by omega] at c1
    have c2 := count_succ_of_not (p := isTcColl) gey (by simp [isTcColl])
    obtain ⟨p1',kx'⟩ := e1
    change p1' = 2329 at p1
    subst p1
    -- the lane x made the same collective events, so its earlier one is the wait of the store
    have nubx := Frame5.noUbBefore_of_get hX gx
    obtain ⟨jx',ex',hlt,gx',tcx',cx'⟩ := exists_nthEv (X := X) (p := isTcColl) (g := x)
      (k := jx) (n := k-1) (by omega)
    have same := ih (k-1) (by omega) w gx' g1 tcx' tc1 cx' (by omega)
    obtain ⟨pex,kex⟩ := ex'
    change pex = 2329 at same
    subst same
    have lenx : jx < (X.tr x).length := (List.getElem?_eq_some_iff.mp gx).1
    rcases Nat.lt_or_ge (jx'+1) jx with lt1|ge1
    · obtain ⟨e1x,g1x⟩ : ∃ e, X.get (x,jx'+1) = some e :=
        ⟨_,List.getElem?_eq_getElem (show jx'+1 < (X.tr x).length by omega)⟩
      obtain ⟨p1x,nxt⟩ := Export.after_waitStO hp hX hf gx' (tc_false tcx') g1x (nubx _ lt1 _ g1x)
      have tc1x : isTcColl e1x = false := by
        have nu1 := nubx _ lt1 _ g1x
        have := Lib.tcColl_event hX g1x nu1
        have nres : isTmemOp e1x = false := by
          cases h : isTmemOp e1x
          · rfl
          · have := Export.tmem_event_pc hX g1x h
            simp only [Lib.resPcs,List.mem_cons,List.not_mem_nil,or_false] at this
            omega
        rw [this,nres,p1x]
        simp [Lib.dataPcs]
      obtain ⟨e2x,g2x⟩ : ∃ e, X.get (x,jx'+2) = some e :=
        ⟨_,List.getElem?_eq_getElem (show jx'+2 < (X.tr x).length by omega)⟩
      rcases Nat.lt_or_ge (jx'+2) jx with lt2|ge2
      · have p2x := nxt e2x g2x (nubx _ lt2 _ g2x)
        have tc2x : isTcColl e2x = true := by
          rw [Lib.tcColl_event hX g2x (nubx _ lt2 _ g2x),p2x]
          simp [Lib.dataPcs]
        have a1 := countP_take_succ (p := isTcColl) gx' tcx'
        have a2 := count_succ_of_not (p := isTcColl) g1x tc1x
        have a3 := nthEv_unique (p := isTcColl) gx tcx g2x tc2x (by
          rw [show jx'+2 = jx'+1+1 by rfl,a2,a1,cx']
          omega)
        omega
      · have : jx = jx'+2 := by omega
        subst this
        have p2x := nxt _ gx (tc_false tcx)
        change 2260 = 1009 at p2x
        omega
    · have : jx = jx'+1 := by omega
      subst this
      have := (Export.after_waitStO hp hX hf gx' (tc_false tcx') gx (tc_false tcx)).1
      change 2260 = 999 at this
      omega
  · have phys := physical_bar hp hX gey (fun _ => nofun) (by show 574 < 999; decide)
      (by show 999 < 2331; decide)
    have r2326 := count_succ_of_not (p := fun e : Event => e.pc == 2326) gey (by simp)
    simp only [entryOrdinal,zero] at phys
    rw [← cta] at phys
    omega

theorem pc_count_tc (hX : Consistent L kernel Assumptions.all m X) {g j P : Nat}
    (nub : Frame5.NoUbBefore X g j) (hP : P ∈ Lib.dataPcs) :
    ((X.tr g).take j).countP (fun e => e.pc == P) =
      ((X.tr g).take j).countP (fun e => e.pc == P && isTcColl e) := by
  apply List.countP_congr
  intro e mem
  obtain ⟨n,hn,rfl⟩ := List.getElem_of_mem mem
  rw [List.length_take] at hn
  have hnj : n < j := by omega
  have get : X.get (g,n) = some (((X.tr g).take j)[n]) := by
    change (X.tr g)[n]? = _
    rw [← List.getElem?_take_of_lt hnj]
    exact List.getElem?_eq_getElem _
  generalize ((X.tr g).take j)[n] = ev at *
  have res := Lib.tcColl_event hX get (nub n hnj ev get)
  simp only [Bool.and_eq_true,beq_iff_eq]
  constructor
  · intro h
    refine ⟨h,?_⟩
    rw [res,h]
    simp [hP]
  · exact fun h => h.1

theorem tmem_tc {e : Event} (h : isTmemOp e = true) : isTcColl e = true := by
  obtain ⟨pc,kd⟩ := e
  cases kd <;> simp only [isTmemOp,Bool.false_eq_true] at h
  rename_i k
  cases k <;> first | rfl | (simp at h)

theorem tmem_pc (hX : Consistent L kernel Assumptions.all m X) {i : EvId} {e : Event}
    (get : X.get i = some e) (tc : isTcColl e = true) :
    isTmemOp e = !decide (e.pc ∈ Lib.dataPcs) := by
  have res := Lib.tcColl_event hX get (tc_false tc)
  rw [tc] at res
  cases h : isTmemOp e
  · rw [h] at res
    simpa using res.symm
  · have := Export.tmem_event_pc hX get h
    simp only [Lib.resPcs,List.mem_cons,List.not_mem_nil,or_false] at this
    have : e.pc ∉ Lib.dataPcs := by
      simp only [Lib.dataPcs,List.mem_cons,List.not_mem_nil,or_false]
      omega
    simp [this]

private theorem agree_aux (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (hf : Follow Q L X) (safe : ¬Race L X) : ∀ k {x y jx jy px py kx ky}, SameWarp L x y →
    X.get (x,jx) = some ⟨px,kx⟩ → X.get (y,jy) = some ⟨py,ky⟩ → isTcColl ⟨px,kx⟩ = true →
    isTcColl ⟨py,ky⟩ = true → ((X.tr x).take jx).countP isTcColl = k →
    ((X.tr y).take jy).countP isTcColl = k → px = py := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro x y jx jy px py kx ky w gx gy tcx tcy ox oy
  have ihEv : ∀ n < k, ∀ {x' y' ix iy ex ey}, SameWarp L x' y' → X.get (x',ix) = some ex →
      X.get (y',iy) = some ey → isTcColl ex = true → isTcColl ey = true →
      ((X.tr x').take ix).countP isTcColl = n → ((X.tr y').take iy).countP isTcColl = n →
      ex.pc = ey.pc := by
    intro n hn x' y' ix iy ex ey sw a b c d e f
    obtain ⟨pa,ka⟩ := ex
    obtain ⟨pb,kb⟩ := ey
    exact ih n hn sw a b c d e f
  have ihxy := fun n hn {ix iy ex ey} => ihEv n hn (x' := x) (y' := y) w (ix := ix) (iy := iy)
    (ex := ex) (ey := ey)
  have cta : x/L.block = y/L.block := w.1.2.2
  have lanes : x%L.block/32 = y%L.block/32 := w.2
  have nubx := Frame5.noUbBefore_of_get hX gx
  have nuby := Frame5.noUbBefore_of_get hX gy
  have pcs : ∀ P ∈ Lib.dataPcs, ((X.tr x).take jx).countP (fun e => e.pc == P) =
      ((X.tr y).take jy).countP (fun e => e.pc == P) := by
    intro P hP
    rw [pc_count_tc hX nubx hP,pc_count_tc hX nuby hP]
    refine tc_count_agree (fun e h => by simpa using (Bool.and_eq_true_iff.mp h).2) ox oy
      (ord_same ox.ge oy.ge ihxy (fun _ _ tx ty h => by simp [h,tx,ty]))
  have tmem : tmemOps ((X.tr x).take jx) = tmemOps ((X.tr y).take jy) :=
    tc_count_agree (q := isTmemOp) (fun _ h => tmem_tc h) ox oy
      (ord_same ox.ge oy.ge ihxy (fun {ix iy ex ey} a b tx ty h => by
        rw [tmem_pc hX a tx,tmem_pc hX b ty,h]))
  obtain ⟨i,R,e',vx,cx,mx,l1,l2,l3,l4,l5,l6,bx⟩ := Export.tc_counts hp hX hf gx tcx
  obtain ⟨i',R',e'',vy,cy,my,k1,k2,k3,k4,k5,k6,by'⟩ := Export.tc_counts hp hX hf gy tcy
  obtain ⟨winx,a11x,a15x,othx⟩ := Export.tc_tmem hp hX hf gx tcx
  obtain ⟨winy,a11y,a15y,othy⟩ := Export.tc_tmem hp hX hf gy tcy
  have vec : Lib.tcVec px i R e' = Lib.tcVec py i' R' e'' := by
    rw [← vx,← vy]
    exact List.map_congr_left pcs
  have hx : Lib.TcFacts px i R e' (Lib.blocksOf Q L (x/L.block)) (tmemOps ((X.tr x).take jx))
      (decide (x%L.block/32 = 0)) :=
    ⟨mx,l1,l2,l3,l4,l5,l6,fun h => by simpa using winx h,a11x,a15x,fun h1 h2 => by
      simpa using othx h1 h2⟩
  have hy : Lib.TcFacts py i' R' e'' (Lib.blocksOf Q L (x/L.block)) (tmemOps ((X.tr x).take jx))
      (decide (x%L.block/32 = 0)) := by
    rw [tmem,cta,lanes]
    exact ⟨my,k1,k2,k3,k4,k5,k6,fun h => by simpa using winy h,a11y,a15y,fun h1 h2 => by
      simpa using othy h1 h2⟩
  rcases Lib.tcVec_cases hx hy vec with h|⟨rfl,rfl,hi,hR⟩|⟨rfl,rfl,hi,hR⟩
  · exact h
  · subst hi hR
    exfalso
    exact clash hp hX hf safe w gx gy tcx tcy ox oy ihEv (l2 (.inl rfl))
      (by simpa using bx (.inl rfl)) (by simpa using by' (.inr rfl)) cx cy
  · subst hi hR
    exfalso
    exact clash hp hX hf safe ⟨⟨w.1.2.1,w.1.1,w.1.2.2.symm⟩,w.2.symm⟩ gy gx tcy tcx oy ox ihEv
      (k2 (.inl rfl)) (by simpa using by' (.inl rfl)) (by simpa using bx (.inr rfl)) cy cx

/-- **Two lanes of a warp at their `k`-th collective `tcgen05` event are at one pc.** -/
public theorem tc_same_pc (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (hf : Follow Q L X) (safe : ¬Race L X) {x y jx jy px py kx ky} (w : SameWarp L x y)
    (gx : X.get (x,jx) = some ⟨px,kx⟩) (gy : X.get (y,jy) = some ⟨py,ky⟩)
    (tcx : isTcColl ⟨px,kx⟩ = true) (tcy : isTcColl ⟨py,ky⟩ = true)
    (ord : ((X.tr x).take jx).countP isTcColl = ((X.tr y).take jy).countP isTcColl) : px = py :=
  agree_aux hp hX hf safe _ w gx gy tcx tcy rfl ord.symm

end PTX.Kernels.InklingRelDecode.Proof.Protocol.Tc

end
end

/-! ## Protocol.Tc.Exit -/

section

public section

/-! # ERR-ALIGNED, `tcgen05` collectives: no lane exits early

A lane `f` that has exited with at most `k` collective events, while a lane `e` of its warp makes
its `k`-th, has made the same collective events as `e` below its own count (`tc_same_pc`). So `e`'s
earlier events cover `f`'s: its counts of the data positions and of the paired Tensor Memory
operations are at least `f`'s. But `f`'s exit has made every event of the loop and the epilogue, and
warp zero's three paired operations, which no event of `e` that is not past them can cover
(`Lib.tcExit_clash`). -/

namespace PTX.Kernels.InklingRelDecode.Proof.Protocol.Tc
open PTX PTX.Tmem.Pair

variable {Q : Params} {L : Launch} {m : Mem0} {X : Execution}

private theorem forall₂_map_le {l : List Nat} {a b : Nat → Nat} (h : ∀ P ∈ l, a P ≤ b P) :
    List.Forall₂ (· ≤ ·) (l.map a) (l.map b) := by
  induction l with
  | nil => exact .nil
  | cons P rest ih =>
    exact .cons (h P (.head _)) (ih fun Q hQ => h Q (.tail _ hQ))

/-- **No participant of a warp-collective `tcgen05` exits early.** -/
theorem not_exited (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (hf : Follow Q L X) (safe : ¬Race L X) : ¬ AlignedClass.tc.Exited L kernel X := by
  rintro ⟨⟨x,jx⟩,⟨y,jf⟩,⟨pe,ke⟩,w,gx,hm,-,⟨pcx,gf⟩,hle⟩
  change SameWarp L x y at w
  simp only [AlignedClass.exitMember,AlignedClass.member] at hm hle
  have tcx : isTcColl ⟨pe,ke⟩ = true := hm
  have cta : x/L.block = y/L.block := w.1.2.2
  have lanes : x%L.block/32 = y%L.block/32 := w.2
  have lx : x%L.block < 128 := Export.tc_data_lane hp hX hf gx tcx
  have ly : y%L.block < 128 := by omega
  have ordle : ((X.tr y).take jf).countP isTcColl ≤ ((X.tr x).take jx).countP isTcColl :=
    ((List.take_sublist _ _).countP_le).trans hle
  have nubf := Frame5.noUbBefore_of_get hX gf
  have nubx := Frame5.noUbBefore_of_get hX gx
  have wy : SameWarp L y x := ⟨⟨w.1.2.1,w.1.1,w.1.2.2.symm⟩,w.2.symm⟩
  have ih : ∀ n < ((X.tr y).take jf).countP isTcColl, ∀ {ix iy ex ey}, X.get (y,ix) = some ex →
      X.get (x,iy) = some ey → isTcColl ex = true → isTcColl ey = true →
      ((X.tr y).take ix).countP isTcColl = n → ((X.tr x).take iy).countP isTcColl = n →
      ex.pc = ey.pc := by
    intro n _ ix iy ex ey a b c d e f
    obtain ⟨pa,ka⟩ := ex
    obtain ⟨pb,kb⟩ := ey
    exact tc_same_pc hp hX hf safe wy a b c d (e.trans f.symm)
  have pcle : ∀ P ∈ Lib.dataPcs, ((X.tr y).take jf).countP (fun e => e.pc == P) ≤
      ((X.tr x).take jx).countP (fun e => e.pc == P) := by
    intro P hP
    rw [pc_count_tc hX nubf hP,pc_count_tc hX nubx hP]
    exact countP_le_of_ordinal (fun e h => by simpa using (Bool.and_eq_true_iff.mp h).2) ordle
      (ord_same le_rfl ordle ih (fun _ _ tx ty h => by simp [h,tx,ty]))
  have tmle : tmemOps ((X.tr y).take jf) ≤ tmemOps ((X.tr x).take jx) :=
    countP_le_of_ordinal (q := isTmemOp) (fun _ h => tmem_tc h) ordle
      (ord_same le_rfl ordle ih (fun {ix iy ex ey} a b tx ty h => by
        rw [tmem_pc hX a tx,tmem_pc hX b ty,h]))
  obtain ⟨Rf,ef,vf,hef,tmf⟩ := Export.exit_counts hp hX hf gf ly
  obtain ⟨i,R,e',vx,cx,mx,l1,l2,l3,l4,l5,l6,bx⟩ := Export.tc_counts hp hX hf gx tcx
  obtain ⟨winx,a11x,a15x,othx⟩ := Export.tc_tmem hp hX hf gx tcx
  rw [← cta] at vf hef
  have hle2 : List.Forall₂ (· ≤ ·) (Lib.tcVec 2851 (Lib.blocksOf Q L (x/L.block)) Rf ef)
      (Lib.tcVec pe i R e') := by
    rw [← vf,← vx]
    exact forall₂_map_le pcle
  have hx : Lib.TcFacts pe i R e' (Lib.blocksOf Q L (x/L.block)) (tmemOps ((X.tr x).take jx))
      (decide (x%L.block/32 = 0)) :=
    ⟨mx,l1,l2,l3,l4,l5,l6,fun h => by simpa using winx h,a11x,a15x,fun h1 h2 => by
      simpa using othx h1 h2⟩
  exact Lib.tcExit_clash hx hle2 hef (by simpa [lanes] using tmf) tmle

end PTX.Kernels.InklingRelDecode.Proof.Protocol.Tc

end
end

/-! ## Protocol.Tc.Operand -/

section

public section

/-! # ERR-ALIGNED, `tcgen05` collectives: the lanes of a warp agree on the operands

The word the warp's broadcast delivers is the same for every lane of the warp: the shuffles of the
lanes at one ordinal take the operand of the one shuffle of lane zero at that ordinal, since no
lane of the warp has exited before it. The address of a load or store is a function of the round
and that word (`Export.tc_operand`), and the round is fixed by the counts of the earlier data
events, which the lanes of a warp at one ordinal share. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Protocol.Tc
open PTX

variable {Q : Params} {L : Launch} {m : Mem0} {X : Execution}

private theorem broadcast_source (hb : L.block=256) {x y : Nat} (w : SameWarp L x y)
    (lx : x%L.block<128) :
    x-laneOf L x+(shflSource .idx (laneOf L x) 0 31).1=x-laneOf L x ∧
    y-laneOf L y+(shflSource .idx (laneOf L y) 0 31).1=x-laneOf L x ∧
    (x-laneOf L x)%L.block<128 ∧ (x-laneOf L x)/L.block=x/L.block ∧ y%L.block<128 := by
  have src (g : Nat) : (shflSource .idx (laneOf L g) 0 31).1=0 := by
    simp [shflSource]
  obtain ⟨⟨-,-,cta⟩,warp⟩ := w
  rw [src x,src y]
  simp only [laneOf,Nat.add_zero]
  rw [hb] at lx cta warp ⊢
  refine ⟨trivial,?_,?_,?_,?_⟩ <;> omega

/-- **The lanes of a warp that make the broadcast of one ordinal receive one word.** -/
theorem bcast_agree (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (hf : Follow Q L X) {x y n P wx wy} (site : P=1261 ∨ P=2603) (w : SameWarp L x y)
    (lx : x%L.block<128) (ax : Lib.ShflAt X x P n wx) (ay : Lib.ShflAt X y P n wy) : wx=wy := by
  obtain ⟨jx,a,ok,gx,cx⟩ := ax
  obtain ⟨jy,a',ok',gy,cy⟩ := ay
  obtain ⟨sx,sy,low,cta,ly⟩ := broadcast_source hp.block w lx
  obtain ⟨-,hx⟩ := hX.shfl x jx n P .idx a 0 31 wx ok gx ⟨⟨_,_,_,_,_,_,_,gx⟩,cx⟩
  obtain ⟨-,hy⟩ := hX.shfl y jy n P .idx a' 0 31 wy ok' gy ⟨⟨_,_,_,_,_,_,_,gy⟩,cy⟩
  rw [sx] at hx
  rw [sy] at hy
  rcases hx with ⟨j1,_,_,_,_,_,k1,g1⟩|ex
  swap
  · exact (Export.bcast_not_exited hp hX hf site gx cx low cta ex).elim
  rcases hy with ⟨j2,_,_,_,_,_,k2,g2⟩|ey
  swap
  · exact (Export.bcast_not_exited hp hX hf site gx cx low cta ey).elim
  obtain rfl := shflK_eq_of_ord k1 k2
  rw [g1] at g2
  simp only [Option.some.injEq,Event.mk.injEq,Kind.shfl.injEq] at g2
  obtain ⟨-,-,same,-⟩ := g2
  exact same

private theorem round_eq {pc i R e i' R' e' : Nat} (a : pc ∈ Lib.addrPcs)
    (h : Lib.tcVec pc i R e = Lib.tcVec pc i' R' e') : i = i' := by
  simp only [Lib.addrPcs,List.mem_cons,List.not_mem_nil,or_false] at a
  rcases a with rfl|rfl|rfl|rfl|rfl <;> simp [Lib.tcVec] at h <;> omega

private theorem static_off {cta pc i i' w w'} (h : pc ∉ Lib.addrPcs) :
    Lib.opStatic L cta pc i w = Lib.opStatic L cta pc i' w' := by
  simp only [Lib.addrPcs,List.mem_cons,List.not_mem_nil,or_false,not_or] at h
  obtain ⟨h1,h2,h3,h4,h5⟩ := h
  simp [Lib.opStatic,h1,h2,h3,h4,h5]

/-- **Two lanes of a warp at their `k`-th collective `tcgen05` event show the same static event.**
Their positions agree (`tc_same_pc`), so do the counts of their earlier data events, and with them
the round and, by the shuffle of the round, the word the warp's broadcast delivered. -/
theorem tc_static_agree (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (hf : Follow Q L X) (safe : ¬Race L X) (base : Iface.BaseRead L X) {x y jx jy px py kx ky}
    (w : SameWarp L x y) (gx : X.get (x,jx) = some ⟨px,.tc kx⟩)
    (gy : X.get (y,jy) = some ⟨py,.tc ky⟩) (tcx : isTcColl ⟨px,.tc kx⟩ = true)
    (tcy : isTcColl ⟨py,.tc ky⟩ = true)
    (ord : ((X.tr x).take jx).countP isTcColl = ((X.tr y).take jy).countP isTcColl) :
    tcStatic kx = tcStatic ky := by
  obtain rfl := tc_same_pc hp hX hf safe w gx gy tcx tcy ord
  obtain ⟨ix,wx,⟨Rx,ex,vx⟩,addrx,sx⟩ := Export.tc_operand hp hX hf base gx tcx
  obtain ⟨iy,wy,⟨Ry,ey,vy⟩,addry,sy⟩ := Export.tc_operand hp hX hf base gy tcy
  have cta : x/L.block=y/L.block := w.1.2.2
  rw [sx,sy,cta]
  by_cases a : px ∈ Lib.addrPcs
  · have nubx := Frame5.noUbBefore_of_get hX gx
    have nuby := Frame5.noUbBefore_of_get hX gy
    have ih : ∀ n < ((X.tr x).take jx).countP isTcColl, ∀ {ix iy ex ey}, X.get (x,ix) = some ex →
        X.get (y,iy) = some ey → isTcColl ex = true → isTcColl ey = true →
        ((X.tr x).take ix).countP isTcColl = n → ((X.tr y).take iy).countP isTcColl = n →
        ex.pc = ey.pc := by
      intro n _ ix iy ex ey a b c d e f
      obtain ⟨pa,ka⟩ := ex
      obtain ⟨pb,kb⟩ := ey
      exact tc_same_pc hp hX hf safe w a b c d (e.trans f.symm)
    have pcle : ∀ P ∈ Lib.dataPcs, ((X.tr x).take jx).countP (fun e => e.pc == P) =
        ((X.tr y).take jy).countP (fun e => e.pc == P) := by
      intro P hP
      rw [pc_count_tc hX nubx hP,pc_count_tc hX nuby hP]
      exact tc_count_agree (q := fun e : Event => e.pc == P && isTcColl e)
        (fun e h => (Bool.and_eq_true_iff.mp h).2) rfl ord.symm
        (ord_same le_rfl ord.le ih (fun _ _ tx ty h => by simp [h,tx,ty]))
    have vec : Lib.tcVec px ix Rx ex = Lib.tcVec px iy Ry ey := by
      rw [← vx,← vy]
      exact List.map_congr_left pcle
    obtain rfl := round_eq a vec
    have lx := Export.tc_data_lane hp hX hf gx tcx
    have ay := addry a
    rw [← cta] at ay
    have site : Lib.bcastPc px=1261 ∨ Lib.bcastPc px=2603 := by
      unfold Lib.bcastPc
      split_ifs <;> simp
    rw [bcast_agree hp hX hf site w lx (addrx a) ay]
  · exact static_off a

/-- **No two lanes of a warp diverge at a collective `tcgen05` event.** -/
theorem not_divergent (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (hf : Follow Q L X) (safe : ¬Race L X) (base : Iface.BaseRead L X) :
    ¬ AlignedClass.tc.Divergent L kernel X := by
  rintro ⟨⟨x,jx⟩,⟨y,jy⟩,pe,pf,ke,kf,w,he,hf',hme,hmf,hord,-,hne⟩
  obtain ⟨a,rfl⟩ := isTcColl_kind hme
  obtain ⟨b,rfl⟩ := isTcColl_kind hmf
  have tcx : isTcColl ⟨pe,.tc a⟩ = true := hme
  have tcy : isTcColl ⟨pf,.tc b⟩ = true := hmf
  have ord : ((X.tr x).take jx).countP isTcColl = ((X.tr y).take jy).countP isTcColl := hord
  have same := tc_same_pc hp hX hf safe w he hf' tcx tcy ord
  have static := tc_static_agree hp hX hf safe base w he hf' tcx tcy ord
  rcases hne with h|h
  · exact h same
  · exact h (by simp only [AlignedClass.operands,static])

end PTX.Kernels.InklingRelDecode.Proof.Protocol.Tc

end
end
