-- SPDX-License-Identifier: Apache-2.0
-- domain: consistent
module

public import Kernels.InklingRelDecode.Proof.Common.DataRefTrace
public import Kernels.InklingRelDecode.Proof.Common.Time
public import Kernels.InklingRelDecode.Proof.Common.WorkerLedger
public import Kernels.InklingRelDecode.Proof.Softmax.TmemLag

/-! ## Common.FinalCap -/

section

public section

/-! # The clock of every state against the final rendezvous

Every state before the final rendezvous of barrier 0 is no later than it, strictly unless it
stands at it, where it is exactly at the clock `finish + 292`. -/

namespace PTX.Kernels.InklingRelDecode.Proof
open PTX PTX.V5.Frame PTX.Kernels.InklingRelDecode.Proof.Frame5

noncomputable section

variable {Q : Params} {L : Launch} {m : Mem0} {X : Execution} {g : Nat}

/-- What a state before the final rendezvous says about its clock. -/
@[expose] def FinalCapAt (time pc : Nat) : Prop :=
  Lib.afterFinal pc = 0 → time ≤ Lib.Slots.finish + 292 ∧
    (Lib.finalSync pc = false → time < Lib.Slots.finish + 292) ∧
    (Lib.finalSync pc = true → time = Lib.Slots.finish + 292)

private theorem dispatch_final (d : Dispatch.D) (al : Dispatch.Allowed d) (n : Cls → Nat) (w x) :
    FinalCapAt (siteTime (Q := Q) (L := L) (g := g) (.inr ⟨.inl (.dispatch w x), .inl d⟩, n))
      d.site.pc := by
  unfold FinalCapAt
  obtain ⟨st, r⟩ := d
  rcases al with ⟨hr, hm⟩ | ⟨hr, hm⟩ <;> simp only at hr <;> subst hr <;>
    simp [Dispatch.round0, Dispatch.round1] at hm <;>
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [siteTime, siteClock, workerClock, dispatchClock, Dispatch.Site.pc, Lib.afterFinal,
      Lib.finalSync, Lib.Slots.publish, Lib.Slots.reuse, Lib.Slots.enter, Lib.Slots.finish,
      Lib.Slots.frame, Lib.Slots.stride]

private theorem pc_low {p t : Nat} (h : p < 2850) (ht : t ≤ Lib.Slots.finish + 284) :
    FinalCapAt t p := by
  intro _
  have a : Lib.finalSync p = false := by simp [Lib.finalSync]; omega
  exact ⟨by omega, fun _ => by omega, fun h => by simp [a] at h⟩

private theorem start_low (s : Startup.Site) : s.pc < 2850 := by
  cases s <;> first | decide | (rename_i r; cases r <;> decide)

private theorem loader_low (s : Loader.Site) : s.pc < 2850 := by
  cases s <;> repeat' first | decide +kernel | (rename_i j; revert j)

private theorem mma_low (s : Mma.Site) : s.pc < 2850 := by
  cases s <;> repeat' first | decide +kernel | (rename_i j; revert j)

private theorem epi_final (d : Epilogue.Control.D) :
    FinalCapAt (Epilogue.time d) d.site.pc := by
  intro h
  obtain ⟨s, v⟩ := d
  cases s
  case store k =>
    have := k.isLt
    simp [Epilogue.time, Epilogue.startTime, Epilogue.Site.position, Epilogue.Site.pc,
      Lib.afterFinal, Lib.finalSync, Epilogue.storePc] at h ⊢
    omega
  all_goals simp [Epilogue.time, Epilogue.startTime, Epilogue.Site.position,
    Epilogue.Site.pc, Lib.afterFinal, Lib.finalSync] at h ⊢

/-- **A state before the final rendezvous of barrier 0 is no later than it.** -/
theorem final_cap_state {k s} (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (hf : Follow Q L X) (words : RoleBytes L X) (hg : g < L.threads)
    (hk : k ≤ (X.tr g).length) (hs : V5.Frame.stateAt (thread Q L) X g k = some (some s))
    (nub : NoUbBefore X g k) :
    FinalCapAt (siteTime s) ((thread Q L g).pc s) := by
  have tbl := reached_table hf hg nub hs
  obtain ⟨rd, rl, rm⟩ := worker_rounds hp hX words hk hs nub
  obtain ⟨s, n⟩ := s
  rcases s with st | ⟨r, d⟩
  · exact pc_low (start_low st.site) (by
      have := (siteTime_startup (Q := Q) (L := L) (g := g) st n).1
      omega)
  rcases r with r | r
  swap
  · refine pc_low (show Startup.Entry.pc r < 2850 by cases r <;> decide) ?_
    simp [siteTime, siteClock]
  cases r with
  | dispatch w x =>
    rcases d with d | ⟨i, d⟩
    · exact dispatch_final d (rd w x d n rfl) n w x
    · cases i with
      | loader r0 =>
        obtain rfl := rl w x r0 d n rfl
        refine pc_low (loader_low d.site) ?_
        have := (Loader.time_bounds d).2
        simpa [siteTime, siteClock, workerClock] using this
      | mma r0 =>
        obtain rfl := rm w x r0 d n rfl
        refine pc_low (mma_low d.site) ?_
        have := (Mma.time_bounds (show Mma.Inv d from tbl.1.1)).2
        simpa [siteTime, siteClock, workerClock] using this
  | prologue w =>
    rcases d with d | ⟨ent, d | ⟨u, d⟩⟩
    · refine pc_low (by have := Prologue.Site.pc_range d.site; change d.site.pc < 2850; omega) ?_
      have := (Prologue.Export.regBand d).1
      change Prologue.time d ≤ _
      omega
    · refine pc_low (by
        change d.site.pc < 2850
        rcases Softmax.Site.pc_range d.site with r | e
        · omega
        · rw [e]; decide) ?_
      have := (Softmax.Export.time_le_finish tbl.1.1).1
      exact this.trans (Nat.le_add_right _ _)
    · exact epi_final d

end

end PTX.Kernels.InklingRelDecode.Proof

end
end

/-! ## Common.BarCmp -/

section

public section
namespace PTX.Kernels.InklingRelDecode.Proof.Softmax
open PTX Control

/-- **A Softmax state with no more fixed rendezvous than a half-CTA rendezvous is no later than
it**, strictly unless it is the same site of the same round, but for a state past the optional
rendezvous of its round, when the rendezvous is the optional one. -/
public theorem soft_bar_cmp {sh sE : Site} {ih iE lim : Nat} {vh vE : Carry}
    (hE : sE = .bar20 ∨ sE = .bar21 ∨ sE = .bar22 ∨ sE = .bar23 ∨ sE = .bar24)
    (fc : fixedCount ⟨sh, ih, vh⟩ ≤ fixedCount ⟨sE, iE, vE⟩)
    (epiH : sh = .epilogue → ih = lim) (loopE : iE < lim) :
    (time ⟨sh, ih, vh⟩ ≤ time ⟨sE, iE, vE⟩ ∧
      (time ⟨sh, ih, vh⟩ = time ⟨sE, iE, vE⟩ → sh = sE ∧ ih = iE)) ∨
    (sE = .bar24 ∧ ih = iE ∧ (sh = .stO ∨ sh = .waitStO ∨ sh = .bar20) ∧
      fixedCount ⟨sh, ih, vh⟩ = fixedCount ⟨sE, iE, vE⟩) := by
  unfold fixedCount at fc ⊢
  simp only at fc ⊢
  cases sh
  all_goals rcases hE with rfl | rfl | rfl | rfl | rfl
  all_goals simp (config := {decide := true}) [syncPosition, time, Site.position,
    Lib.Slots.softmax, Lib.Slots.frame, Lib.Slots.stride, Lib.Slots.enter, Lib.Slots.reuse,
    Lib.Slots.finish] at fc epiH ⊢
  all_goals omega

end PTX.Kernels.InklingRelDecode.Proof.Softmax

end
end

/-! ## Common.PreloadOrder -/

section

public section
namespace PTX.Kernels.InklingRelDecode.Proof
open PTX

private def gated (p : Nat) (s : Prologue.Site) : Bool :=
  match s.block with
  | some b => decide (b.val < p)
  | none => true

private def orderOk (p : Nat) : Bool :=
  Prologue.allSites.all fun s => Prologue.allSites.all fun s' =>
    !(gated p s && gated p s' && Prologue.preloadSync s &&
      decide (Prologue.preloadPosition p s' ≤ Prologue.preloadPosition p s)) ||
    (decide (Prologue.allSites.idxOf s' ≤ Prologue.allSites.idxOf s) &&
      (Prologue.allSites.idxOf s' != Prologue.allSites.idxOf s || s' == s))

private def posOk (p : Nat) : Bool :=
  Prologue.allSites.all fun s =>
    !(gated p s && Prologue.preloadSync s) || decide (Prologue.preloadPosition p s ≤ 2 + 5 * p)

private theorem pos_all : ∀ p < 4, posOk p = true := by decide +kernel

private def syncOk : Bool :=
  Prologue.allSites.all fun s => !decide (s.pc ∈ BarRow.halfZeroSites) || Prologue.preloadSync s

private theorem sync_all : syncOk = true := by decide +kernel

private theorem order_all : ∀ p < 4, orderOk p = true := by decide +kernel

private theorem mem_all (s : Prologue.Site) : s ∈ Prologue.allSites := by
  cases s <;> repeat' first | decide +kernel | (rename_i j; revert j)

private theorem gated_of {p s} (gs : ∀ b : Fin 3, s.block = some b → b.val < p) :
    gated p s = true := by
  unfold gated
  split
  · rename_i b hb; simpa using gs b hb
  · rfl

/-- A prologue site at a half-CTA rendezvous pc is a preload rendezvous. -/
theorem sync_of_half {s : Prologue.Site} (h : s.pc ∈ BarRow.halfZeroSites) :
    Prologue.preloadSync s = true := by
  have := List.all_eq_true.mp sync_all s (mem_all s)
  simpa [h] using this

/-- The preload count of a CTA is at most three. -/
theorem preload_le_three (Q : Params) (L : Launch) (c : Nat) : Iface.preloadCount Q L c ≤ 3 :=
  Nat.min_le_left _ _

/-- **Prologue sites with no more rendezvous than a rendezvous site are no later than it**, and
equal only if they are it. -/
theorem pro_cmp {p : Nat} (hp : p ≤ 3) {d d' : Prologue.Control.D}
    (gs : ∀ b : Fin 3, d.site.block = some b → b.val < p)
    (gs' : ∀ b : Fin 3, d'.site.block = some b → b.val < p)
    (sync : Prologue.preloadSync d.site = true)
    (le : Prologue.preloadPosition p d'.site ≤ Prologue.preloadPosition p d.site) :
    Prologue.allSites.idxOf d'.site ≤ Prologue.allSites.idxOf d.site ∧
      (Prologue.allSites.idxOf d'.site = Prologue.allSites.idxOf d.site → d'.site = d.site) := by
  have ok := order_all p (by omega)
  unfold orderOk at ok
  have h1 := List.all_eq_true.mp ok d.site (mem_all _)
  have h2 := List.all_eq_true.mp h1 d'.site (mem_all _)
  simp only [gated_of gs, gated_of gs', sync, le, Bool.and_self, decide_true, Bool.not_true,
    Bool.false_or, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, bne_iff_ne, ne_eq,
    beq_iff_eq] at h2
  obtain ⟨a, b⟩ := h2
  refine ⟨a, fun e => ?_⟩
  rcases b with b | b
  · exact absurd e b
  · exact b

/-- **A rendezvous site of a preloaded block is before the Softmax entry.** -/
theorem pro_pos_le {p : Nat} (hp : p ≤ 3) {d : Prologue.Control.D}
    (gs : ∀ b : Fin 3, d.site.block = some b → b.val < p)
    (sync : Prologue.preloadSync d.site = true) :
    Prologue.preloadPosition p d.site ≤ 2 + 5 * p := by
  have ok := List.all_eq_true.mp (pos_all p (by omega)) d.site (mem_all _)
  simpa [gated_of gs, sync] using ok

end PTX.Kernels.InklingRelDecode.Proof

end
end

/-! ## Common.ElectOrdinal -/

section

public section

/-! # The elections a data lane has made

A data lane makes twelve elections for the barrier initializations and four for each preloaded
block, all in the prologue; the Softmax and the epilogue make none. -/

namespace PTX.Kernels.InklingRelDecode.Proof
open PTX PTX.V5.Frame PTX.Kernels.InklingRelDecode.Proof.Frame5

private def elInv {Q L g} (p : Nat) : (thread Q L g).D → Prop
  | (.inl _,n) => n .elect=0
  | (.inr ⟨.inl (.prologue _),.inl d⟩,n) => n .elect=Prologue.electPosition p d.site
  | (.inr ⟨.inl (.prologue _),.inr _⟩,n) => n .elect=12+4*p
  | _ => True

private theorem start_at {Q L g n p} (s : Startup.D) (h : n .elect=0) :
    elInv (Q := Q) (L := L) (g := g) p
      (V5.SiteMachine.enter (Ref.Startup.machine Q L g).toDeferred (fragV Q L g)
      (T5.gatedExit Startup.enterOf (sel L g)) s,n) := by
  obtain ⟨s,t,v,w⟩ := s
  cases s <;> try exact h
  rename_i r
  cases r with
  | dp => exact h
  | worker => trivial

private theorem pro_at {Q L g w n p} (s : Prologue.Control.D)
    (z : n .elect=Prologue.electPosition p s.site) :
    elInv (Q := Q) (L := L) (g := g) p (.inr ⟨.inl (.prologue w),
      V5.SiteMachine.enter (Ref.Prologue.machine Q L g w) (fun e => softCode5 e L g)
        (dataExit5 Q L g w) s⟩,n) := by
  obtain ⟨s,a,b,c,d,e⟩ := s
  cases s <;> exact z

private theorem bump_elect (n : Cls → Nat) (e : Event) :
    V5.SiteMachine.bump cls n e .elect = n .elect + (isElectEv e).toNat := by
  change _ + (if isElectEv e then 1 else 0) = _; cases isElectEv e <;> rfl

private theorem no_elect {L m X i e} (hX : Consistent L kernel Assumptions.all m X)
    (get : X.get i = some e) (nu : ∀ f, e.kind ≠ .ub f) (off : Lib.canElect e.pc = false) :
    isElectEv e = false := by
  obtain ⟨f,bad⟩|⟨t,ins,o,_,code,fire⟩ := get_source hX get
  · exact (nu f bad).elim
  · exact (Lib.collective_at code fire).election off

private theorem startup_off (s : Startup.Site) : Lib.canElect s.pc=false := by
  cases s <;> first | decide +kernel | (rename_i r; cases r <;> decide +kernel)

private theorem soft_off_ElectOrdinal (s : Softmax.Site) : Lib.canElect s.pc=false := by
  cases s <;> repeat' first | decide +kernel | (rename_i j; revert j)

private theorem epi_off_ElectOrdinal (s : Epilogue.Site) : Lib.canElect s.pc=false := by
  cases s <;> repeat' first | decide +kernel | (rename_i j; revert j)

private theorem elect_at {Q L m X g k s} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hk : k≤(X.tr g).length)
    (hs : V5.Frame.stateAt (thread Q L) X g k=some (some s)) (nu : NoUbBefore X g k) :
    elInv (Q := Q) (L := L) (g := g) (Iface.preloadCount Q L (g/L.block)) s := by
  let p := Iface.preloadCount Q L (g/L.block)
  apply reference_induction (P := elInv p)
    (start_at _ (by rfl)) _ hk hs (prefix_ub_zero hs nu)
  rintro j ⟨old,n⟩ ev ⟨sn,nn⟩ get prev clean ih move
  have pc := Frame5.event_pcU (fun g hg => thread_sound hp hg) hX get prev clean
  obtain ⟨step, count⟩ := thread_counted_next move
  change nn = V5.SiteMachine.bump cls n ev at count
  subst nn
  rcases old with s|⟨r,d⟩
  · obtain ⟨_,go,rfl⟩ := thread_start_next step
    apply start_at
    change ev.pc=s.site.pc at pc
    rw [bump_elect, no_elect hX get clean (pc ▸ startup_off s.site)]
    exact ih
  obtain ⟨next,sub,rfl⟩ := thread_role_next step
  rcases r with r|r
  · cases r with
    | dispatch => trivial
    | prologue w =>
      change (dataCode5 Q L g w).next d ev = some (some next) at sub
      rcases d with s|⟨ent,s|⟨_,s⟩⟩
      · obtain ⟨dn,go,rfl⟩ := T5.branch_inl_some sub
        have hg := V5.Frame.lt_of_get hX get
        have hist := (data_ref_get hp hX get prev).1
        change ev.pc=s.site.pc at pc
        apply pro_at
        have cap : 180≤s.site.pc → min 3 (Prologue.Control.preload Q.splits
            ((L.ctaidOf (g/L.block)).get .x) s)=p := fun large =>
          Prologue.preload_count hp hg (hist.known.first (by omega))
            (hist.known.last (by omega)) (hist.known.seq (by omega))
        have cnt : Prologue.electPosition p dn.site = Prologue.electPosition p s.site +
            s.site.isElect.toNat := Prologue.elect_next go cap hist.block
        have kind : isElectEv ev = s.site.isElect := by
          by_cases e : s.site.isElect = true
          · obtain ⟨_,_,_,k⟩ := Prologue.elect_kind go e
            rw [e]; simp [isElectEv, k]
          · rw [Bool.not_eq_true] at e
            rw [e]
            exact no_elect hX get clean (pc ▸ Prologue.canElect_off s.site e)
        rw [bump_elect, kind, cnt]
        have z : n .elect=Prologue.electPosition p s.site := ih
        omega
      · obtain ⟨_,go,rfl⟩ := T5.branch_inr_some sub
        obtain ⟨dn,localStep,rfl⟩ := T5.branch_inl_some go
        change ev.pc=s.site.pc at pc
        change V5.SiteMachine.bump cls n ev .elect=12+4*p
        rw [bump_elect, no_elect hX get clean (pc ▸ soft_off_ElectOrdinal s.site)]
        exact ih
      · obtain ⟨_,go,rfl⟩ := T5.branch_inr_some sub
        obtain ⟨dn,localStep,rfl⟩ := T5.branch_inr_some go
        change ev.pc=s.site.pc at pc
        change V5.SiteMachine.bump cls n ev .elect=12+4*p
        rw [bump_elect, no_elect hX get clean (pc ▸ epi_off_ElectOrdinal s.site)]
        exact ih
  · cases sub

/-- A data lane in the prologue has made the elections before its site. -/
theorem elect_prologue {Q L m X g k w d n} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hk : k≤(X.tr g).length)
    (hs : V5.Frame.stateAt (thread Q L) X g k=some (some (proState w d n))) (nu : NoUbBefore X g
        k) :
    n .elect=Prologue.electPosition (Iface.preloadCount Q L (g/L.block)) d.site :=
  elect_at hp hX hk hs nu

/-- A lane in the startup has made no election. -/
theorem elect_startup {Q L m X g k s n} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hk : k≤(X.tr g).length)
    (hs : V5.Frame.stateAt (thread Q L) X g k=some (some (.inl s,n))) (nu : NoUbBefore X g k) :
    n .elect=0 :=
  elect_at hp hX hk hs nu

/-- A lane past the prologue has made all its elections, a lane in the startup none. -/
theorem elect_late {Q L m X g k w ent d n} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hk : k≤(X.tr g).length)
    (hs : V5.Frame.stateAt (thread Q L) X g k=some (some (softState w ent d n))) (nu : NoUbBefore
        X g k) :
    n .elect=12+4*Iface.preloadCount Q L (g/L.block) :=
  elect_at hp hX hk hs nu

/-- A lane in the epilogue has made all its elections. -/
theorem elect_epi {Q L m X g k w ent d n} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hk : k≤(X.tr g).length)
    (hs : V5.Frame.stateAt (thread Q L) X g k=some (some (epiState w ent d n))) (nu : NoUbBefore X
        g k) :
    n .elect=12+4*Iface.preloadCount Q L (g/L.block) :=
  elect_at hp hX hk hs nu

end PTX.Kernels.InklingRelDecode.Proof

end
end
