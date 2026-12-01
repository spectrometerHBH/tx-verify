-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.FlashAttn4Fwd.Proof.Ref.ThreadDef
public import Lemmas.V5.Machine
public import Lemmas.V5.ThreadKit
import Kernels.FlashAttn4Fwd.Proof.Ref.PrologueV5
import Kernels.FlashAttn4Fwd.Proof.Ref.StoreV5
import Kernels.FlashAttn4Fwd.Proof.Ref.LoaderV5
import Kernels.FlashAttn4Fwd.Proof.Ref.MmaV5Steps
import Kernels.FlashAttn4Fwd.Proof.Ref.MmaV5
import Kernels.FlashAttn4Fwd.Proof.Ref.SoftmaxV5Steps
import Kernels.FlashAttn4Fwd.Proof.Ref.CorrectionV5
import Mathlib.Tactic.FinCases

public section

/-! # A thread of the kernel as a site machine (soundness)

The thread's machine `code` (`ThreadDef.lean`) runs the prologue, then the role of the thread's
warp. Its obligations (`SiteMachine.Sound`) are the prologue's (`Prologue.site_ok`,
`Prologue.step`, `Prologue.start`), the roles' (`steps`, lifted through `Embeds.stepAt`) and the
roles' entries from the prologue's hand-off (`entry`): `sound`.

Along a thread's run the prologue keeps its run invariant (`Prologue.run`), a thread in a role
runs it on a warp of that role (`role_warp_run`), and every run invariant holds before each event
(`RunInv.holds`, `event_origin`). -/

/-! ### The prologue's run invariant -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof.Prologue
open PTX PTX.Proof PTX.Flow PTX.V5.Core

noncomputable section
set_option maxRecDepth 100000

theorem elects0_group : ∀ k : Fin 14, (Site.init (groupStart k)).elects0 = k.val + 1 ∧
    (afterGroup k).elects0 = k.val + 1 := by decide

theorem elects0_init : ∀ j : Fin 36, (initNext j).elects0 = (Site.init j).elects0 := by decide

variable {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat} {p : D} {t : TState} {e : Event}
  {ins : Instr} {o : Option TState}

/-- How a prologue transition moves the run's counters. -/
structure Moves (s s' : Site) : Prop where
  bound : s.bound ≤ s'.bound
  init : ∀ j, s = .init j → j.val < s'.bound
  late : s.late = true → s'.late = true
  late320 : s = .init320 → s'.late = true
  fences : s'.fences = s.fences + (if s = .fence0 ∨ s = .fence1 then 1 else 0)
  clusters : s'.clusters = s.clusters + (if s = .clArrive then 1 else 0)

theorem moves_afterGroup : ∀ k : Fin 14, Moves (.elect k) (afterGroup k) := by
  intro k
  fin_cases k <;> constructor <;>
    simp [Site.bound, Site.late, Site.fences, Site.clusters, afterGroup, groupStart]

theorem moves_elect : ∀ k : Fin 14, Moves (.elect k) (.init (groupStart k)) := by
  intro k
  fin_cases k <;> constructor <;>
    simp [Site.bound, Site.late, Site.fences, Site.clusters, groupStart]

theorem moves_init : ∀ j : Fin 36, Moves (.init j) (initNext j) := by
  intro j
  fin_cases j <;> constructor <;>
    simp [Site.bound, Site.late, Site.fences, Site.clusters, initNext, groupStart, afterGroup,
      groupOf, groupSize]

theorem moves {x : D ⊕ RoleKind} {p' : D} (hn : next L g p e = some (some x))
    (hx : x = .inl p') : Moves p.site p'.site := by
  subst hx
  obtain ⟨s⟩ := p
  obtain ⟨s'⟩ := p'
  cases s <;> simp only [next] at hn
  all_goals (repeat' split at hn) <;> simp_all
  all_goals subst_vars
  all_goals first
    | exact moves_init _ | exact moves_elect _ | exact moves_afterGroup _
    | (constructor <;> simp [Site.bound, Site.late, Site.fences, Site.clusters, groupStart])

theorem InitOk.mono {s s' : Site} {k : Kind} (h : InitOk L g s k) (hm : Moves s s') :
    InitOk L g s' k := by
  intro m c hk
  rcases h m c hk with ⟨j, hj, h1, h2, h3⟩ | ⟨hl, h1, h2, h3⟩
  · exact .inl ⟨j, lt_of_lt_of_le hj hm.bound, h1, h2, h3⟩
  · exact .inr ⟨hm.late hl, h1, h2, h3⟩

theorem EvOk.proKind {s : Site} {k : Kind} (h : EvOk L g s k) : ProKind k := by
  cases s <;> simp only [EvOk] at h <;> obtain ⟨_, _, _, _, _, _, rfl⟩ := h <;> trivial

theorem EvOk.fence {s : Site} {k : Kind} (h : EvOk L g s k) :
    isFence k = decide (s = .fence0 ∨ s = .fence1) := by
  cases s <;> simp only [EvOk] at h <;> obtain ⟨_, _, _, _, _, _, rfl⟩ := h <;> simp [isFence]

theorem EvOk.cluster {s : Site} {k : Kind} (h : EvOk L g s k) (hs : s ≠ .clWait) :
    isCluster k = decide (s = .clArrive) := by
  cases s <;> simp only [EvOk] at h <;> obtain ⟨_, _, _, _, _, _, rfl⟩ := h <;>
    first | exact absurd rfl hs | simp [isCluster]

/-- The initializing sites and their events. -/
theorem EvOk.init {s : Site} {k : Kind} (h : EvOk L g s k) (hk : isInit k = true) :
    (∃ j, s = .init j ∧
      k = .mbInit (FBar.loc L (ctaOf L g) (FBar.ofInit j)) (FBar.ofInit j).count) ∨
    (s = .init320 ∧ k = .mbInit (FBar.loc L (ctaOf L g) .dealloc) FBar.dealloc.count) := by
  cases s <;> simp only [EvOk] at h <;> obtain ⟨_, _, _, _, _, _, rfl⟩ := h <;>
    simp_all [isInit]

/-- Every election of the prologue has the full member mask. -/
theorem EvOk.mask {s : Site} {k : Kind} (h : EvOk L g s k) :
    ∀ mask inst ld, k = .elect mask inst ld → mask = 4294967295 := by
  intro mask inst ld hk
  subst hk
  cases s <;> simp_all [EvOk]

/-- The cluster-barrier operations are the arrival's and the wait's. -/
theorem EvOk.cluster_site {s : Site} {op : ClusterOp} (h : EvOk L g s (.cluster op)) :
    s = .clArrive ∨ s = .clWait := by
  cases s <;> simp_all [EvOk]

theorem Done.snoc {s : Site} {es : List Event} (h : Done L g s es) (e : Event) :
    Done L g s (es ++ [e]) :=
  ⟨fun hw j hj => by
    obtain ⟨x, hx, hk⟩ := h.1 hw j hj
    exact ⟨x, List.mem_append_left _ hx, hk⟩,
   fun hw hl => by
    obtain ⟨x, hx, hk⟩ := h.2 hw hl
    exact ⟨x, List.mem_append_left _ hx, hk⟩⟩

/-- `Done` at a site whose bound (for warp 0) and lateness (for warp 12) do not grow. -/
theorem Done.mono {s s' : Site} {es : List Event} (h : Done L g s es)
    (hb : warpOf L g = 0 → s'.bound ≤ s.bound)
    (hl : warpOf L g = 12 → s'.late = true → s.late = true) : Done L g s' es :=
  ⟨fun hw j hj => h.1 hw j (lt_of_lt_of_le hj (hb hw)), fun hw h' => h.2 hw (hl hw h')⟩

theorem bound_initNext : ∀ j : Fin 36, (initNext j).bound = j.val + 1 := by decide

theorem led_afterGroup : ∀ k : Fin 14, (afterGroup k).led = false := by decide

/-- A site reached after an election that returned the thread's lane: its predecessor was one,
or the event is that election. -/
theorem led_step {p' : D} (hn : next L g p e = some (some (.inl p'))) (hl : p'.site.led = true) :
    p.site.led = true ∨ ∃ mask inst, e.kind = .elect mask inst (laneOf L g) := by
  obtain ⟨s⟩ := p
  obtain ⟨s'⟩ := p'
  change s'.led = true at hl
  change s.led = true ∨ _
  cases s <;> simp only [next] at hn
  all_goals (repeat' split at hn) <;>
    simp only [Option.some.injEq, reduceCtorEq, Sum.inl.injEq, D.mk.injEq] at hn
  all_goals subst hn
  all_goals first
    | (left; rfl)
    | (rename_i hk hlane; right; exact ⟨_, _, by rw [hlane]; exact hk⟩)
    | (rw [led_afterGroup] at hl; cases hl)
    | (simp [Site.led] at hl)

/-- `Done` is kept along a step taken while every election returned the thread's lane. -/
theorem done_step {p' : D} {pre : List Event} (hJ : Done L g p.site pre)
    (hev : EvOk L g p.site e.kind) (hn : next L g p e = some (some (.inl p')))
    (hl : ElectLead L g (pre ++ [e])) : Done L g p'.site (pre ++ [e]) := by
  have hd := hJ.snoc e
  have he : e ∈ pre ++ [e] := List.mem_append_right _ (List.mem_singleton_self e)
  obtain ⟨s⟩ := p
  obtain ⟨s'⟩ := p'
  change Done L g s (pre ++ [e]) at hd
  change EvOk L g s e.kind at hev
  change Done L g s' (pre ++ [e])
  cases s <;> simp only [next] at hn
  all_goals (repeat' split at hn) <;>
    simp only [Option.some.injEq, reduceCtorEq, Sum.inl.injEq, D.mk.injEq] at hn
  all_goals subst hn
  all_goals first
    | exact hd.mono (fun _ => by decide) (fun _ => by decide)
    | exact hd.mono (fun _ => le_refl _) (fun _ h => h)
    | exact hd.mono (fun hw => absurd hw ‹_›) (fun _ => by decide)
    | exact hd.mono (fun _ => by decide) (fun hw => absurd hw ‹_›)
    | (rename_i hk hlane; exact absurd ((electLead_snoc_elect hk).mp hl).2.symm hlane)
    | exact ⟨fun _ j hj => absurd hj (by simp [Site.bound]), fun _ _ => ⟨e, he, hev⟩⟩
    | (rename_i j
       refine ⟨fun hw j' hj' => ?_, fun hw _ => hd.2 hw rfl⟩
       rw [bound_initNext] at hj'
       rcases Nat.lt_succ_iff_lt_or_eq.mp hj' with hj' | hj'
       · exact hd.1 hw j' hj'
       · obtain rfl := Fin.ext hj'
         exact ⟨e, he, hev⟩)

/-- The elections of a step of warp 0. -/
theorem elects0_step {p' : D} (hw : warpOf L g = 0) (hi : Inv L g p) (hev : EvOk L g p.site e.kind)
    (hn : next L g p e = some (some (.inl p'))) :
    p'.site.elects0 = p.site.elects0 + (if isElect e.kind then 1 else 0) := by
  obtain ⟨s⟩ := p
  obtain ⟨s'⟩ := p'
  simp only at hev hn ⊢
  cases s <;> simp only [next] at hn
  case elect12 => exact absurd (hi.warp12 (.inl rfl)) (by omega)
  case init320 => exact absurd (hi.warp12 (.inr rfl)) (by omega)
  case elect k =>
    simp only [EvOk] at hev
    obtain ⟨_, _, hev⟩ := hev
    rw [hev] at hn
    simp only [Option.some.injEq, Sum.inl.injEq, D.mk.injEq] at hn
    subst hn
    have hE : isElect e.kind = true := by rw [hev]; rfl
    simp only [hE, ↓reduceIte]
    split
    · exact (elects0_group k).1.trans (by simp [Site.elects0])
    · exact (elects0_group k).2.trans (by simp [Site.elects0])
  case init j =>
    simp only [Option.some.injEq, Sum.inl.injEq, D.mk.injEq] at hn
    subst hn
    simp only [EvOk] at hev
    rw [elects0_init]
    simp [isElect, hev]
  all_goals simp only [EvOk] at hev
  all_goals (repeat' split at hn) <;> simp only [Option.some.injEq, Sum.inl.injEq, D.mk.injEq,
    reduceCtorEq] at hn
  all_goals (try subst hn)
  all_goals (try obtain ⟨_, _, _, _, _, _, hev⟩ := hev)
  all_goals (try obtain ⟨_, hev⟩ := hev)
  all_goals simp_all [isElect, Site.elects0]

/-- The elections of a step of a warp other than 0. -/
theorem elects_step {p' : D} (hw : warpOf L g ≠ 0) (hi : Inv L g p) (hev : EvOk L g p.site e.kind)
    (hn : next L g p e = some (some (.inl p'))) :
    p'.site.elects (warpOf L g) =
      p.site.elects (warpOf L g) + (if isElect e.kind then 1 else 0) := by
  obtain ⟨s⟩ := p
  obtain ⟨s'⟩ := p'
  simp only at hev hn ⊢
  cases s <;> simp only [next] at hn
  case elect k => exact absurd (hi.warp0 (.inl ⟨k, rfl⟩)) hw
  case init j => exact absurd (hi.warp0 (.inr ⟨j, rfl⟩)) hw
  all_goals have h12 := hi.warp12
  all_goals simp only [EvOk] at hev h12
  all_goals (repeat' split at hn) <;> simp only [Option.some.injEq, Sum.inl.injEq, D.mk.injEq,
    reduceCtorEq, true_or, or_true, forall_const] at hn h12
  all_goals (try subst hn)
  all_goals (try obtain ⟨_, _, _, _, _, _, hev⟩ := hev)
  all_goals (try obtain ⟨_, _, hev⟩ := hev)
  all_goals (try obtain ⟨_, hev⟩ := hev)
  all_goals simp_all [isElect, Site.elects]

theorem Run.step {p p' : D} {pre : List Event} (hJ : Run L g p pre) (hi : Inv L g p)
    (hev : EvOk L g p.site e.kind) (hm : Moves p.site p'.site) (hs : p.site ≠ .clWait)
    (hn : next L g p e = some (some (.inl p'))) :
    Run L g p' (pre ++ [e]) := by
  have hmask : ElectMask 4294967295 (pre ++ [e]) := fun x hx mask inst ld hk => by
    rcases List.mem_append.mp hx with hx | hx
    · exact hJ.mask x hx mask inst ld hk
    · rw [List.mem_singleton.mp hx] at hk
      exact hev.mask mask inst ld hk
  have hled : p'.site.led = true → Elected (pre ++ [e]) (laneOf L g) := fun hl => by
    rcases led_step hn hl with hl' | ⟨mask, inst, hk⟩
    · obtain ⟨x, hx, mask, inst, hk⟩ := hJ.led hl'
      exact ⟨x, List.mem_append_left _ hx, mask, inst, hk⟩
    · exact ⟨e, List.mem_append_right _ (List.mem_singleton_self e), mask, inst, hk⟩
  have hdone : ElectLead L g (pre ++ [e]) → Done L g p'.site (pre ++ [e]) := fun hl =>
    done_step (hJ.done hl.of_snoc) hev hn hl
  obtain ⟨s⟩ := p
  simp only at hev hm hs
  have hnew : InitOk L g p'.site e.kind := by
    intro m c hk
    rcases hev.init (by rw [hk]; rfl) with ⟨j, rfl, he⟩ | ⟨rfl, he⟩ <;> rw [hk] at he <;> cases he
    · exact .inl ⟨j, hm.init j rfl, hi.warp0 (.inr ⟨j, rfl⟩), rfl, rfl⟩
    · exact .inr ⟨hm.late320 rfl, hi.warp12 (.inr rfl), rfl, rfl⟩
  have hcolls : warpOf L g ≠ 0 → (pre ++ [e]).countP (isElect ·.kind) =
      p'.site.elects (warpOf L g) := fun hw => by
    rw [List.countP_append, hJ.elects hw, elects_step hw hi hev hn]
    simp
  have hcolls0 : warpOf L g = 0 → (pre ++ [e]).countP (isElect ·.kind) =
      p'.site.elects0 := fun hw => by
    rw [List.countP_append, hJ.elects0 hw, elects0_step hw hi hev hn]
    simp
  refine ⟨fun x hx => ?_, fun x hx => ?_, ?_, ?_, ?_, ?_, hmask, hled, hdone, hcolls, hcolls0⟩
  · rcases List.mem_append.mp hx with hx | hx
    · exact hJ.kinds x hx
    · rw [List.mem_singleton.mp hx]; exact hev.proKind
  · rcases List.mem_append.mp hx with hx | hx
    · exact (hJ.inits x hx).mono hm
    · rw [List.mem_singleton.mp hx]; exact hnew
  · rw [List.filter_append, List.map_append, List.nodup_append]
    refine ⟨hJ.nodup, ((List.filter_sublist (l := [e])).map _).nodup (by simp), ?_⟩
    intro a ha b hb hab
    subst hab
    simp only [List.mem_map, List.mem_filter, List.mem_singleton] at ha hb
    obtain ⟨x, ⟨hx, hxi⟩, rfl⟩ := ha
    obtain ⟨y, ⟨rfl, hyi⟩, hyx⟩ := hb
    have hold := hJ.inits x hx
    rcases hev.init hyi with ⟨j, rfl, he⟩ | ⟨rfl, he⟩
    · rw [hyx] at he
      rcases hold _ _ he with ⟨j', hj', -, h1, -⟩ | ⟨-, hw12, -⟩
      · have hoff := congrArg FBar.off (FBar.loc_inj h1).1
        rw [FBar.off_ofInit, FBar.off_ofInit] at hoff
        simp only [Site.bound] at hj'
        omega
      · have := hi.warp0 (.inr ⟨_, rfl⟩)
        omega
    · rw [hyx] at he
      rcases hold _ _ he with ⟨j', hj', -⟩ | ⟨hl, -⟩
      · simp [Site.bound] at hj'
      · simp [Site.late] at hl
  · intro i hi' hinit
    by_cases hlt : i < pre.length
    · rw [List.getElem_append_left hlt] at hinit
      rw [List.take_append_of_le_length (Nat.le_of_lt hlt)]
      exact hJ.fenced i hlt hinit
    · have hi'' : i = pre.length := by simp at hi'; omega
      subst hi''
      rw [List.getElem_append_right (Nat.le_refl _)] at hinit
      simp only [Nat.sub_self, List.getElem_singleton] at hinit
      rw [List.take_append_of_le_length (Nat.le_refl _), List.take_length, hJ.fences]
      rcases hev.init hinit with ⟨j, rfl, -⟩ | ⟨rfl, -⟩ <;> simp [Site.fences]
  · rw [List.countP_append, hJ.fences, hm.fences]
    simp [hev.fence]
  · rw [List.countP_append, hJ.clusters, hm.clusters]
    simp [hev.cluster hs]

theorem run_nil : Run L g ⟨.shfl0⟩ [] :=
  ⟨by simp, by simp, by simp, by simp, rfl, rfl, fun _ h => absurd h List.not_mem_nil,
    fun h => absurd h (by decide), fun _ => ⟨fun _ _ h => absurd h (Nat.not_lt_zero _),
      fun _ h => absurd h (by decide)⟩, fun _ => rfl, fun _ => rfl⟩

/-- The prologue hands off at the cluster wait, to the role of the thread's warp. -/
theorem next_inr {k : RoleKind} (hn : next L g p e = some (some (.inr k))) :
    p.site = .clWait ∧ k = RoleKind.ofWarp (warpOf L g) := by
  obtain ⟨s⟩ := p
  cases s <;> simp only [next] at hn
  all_goals (repeat' split at hn) <;> simp_all

/-- The cluster wait leaves the prologue. -/
theorem next_clWait_inl {x : D ⊕ RoleKind} {p' : D} (hs : p.site = .clWait)
    (hn : next L g p e = some (some x)) : x ≠ .inl p' := by
  obtain ⟨s⟩ := p
  simp only at hs
  subst hs
  simp only [next, Option.some.injEq] at hn
  subst hn
  simp



/-- The event-shape table of the prologue: the site's event kind, or undefined behaviour after
which the machine does not continue. -/
@[expose] def Ev (L : Launch) (g : Nat) (p : D) (e : Event) : Prop :=
  EvOk L g p.site e.kind ∨ ((∃ f, e.kind = .ub f) ∧ ∀ x, next L g p e ≠ some (some x))

/-- **The event a prologue state fires is the event of its site.** -/
theorem site_event (hpre : Pre P L mem0) (h : AtD L g p t)
    (hc : kernel.code[p.site.pc]? = some ins)
    (hf : Fires p.site.pc (eventTmpl asms L g t ins.op) e o) : Ev L g p e :=
  event_cases hpre h hc hf

end
end PTX.Kernels.FlashAttn4Fwd.Proof.Prologue

/-! ### The composition -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof
open PTX PTX.Proof PTX.V5 PTX.V5.Core

noncomputable section
set_option maxRecDepth 100000

/-- A role machine `C`'s entry from the prologue's dispatch to role `k`: from the dispatch's
hand-off, local steps reach the machine's first state. -/
@[expose] def RoleEntry (L : Launch) (g : Nat) (k : RoleKind)
    (C : PTX.V5.SiteMachine .inline kernel asms L g) : Prop :=
  RoleKind.ofWarp (warpOf L g) = k → ∀ {t}, Entry L g k t →
    ∃ t', Relation.ReflTransGen (Tau kernel asms L g) t t' ∧ C.AtD C.init t' ∧ C.inv C.init

/-- An entry without local steps. -/
theorem RoleEntry.direct {L : Launch} {g : Nat} {k : RoleKind}
    {C : PTX.V5.SiteMachine .inline kernel asms L g}
    (h : RoleKind.ofWarp (warpOf L g) = k → ∀ {t}, Entry L g k t → C.AtD C.init t ∧ C.inv C.init) :
    RoleEntry L g k C := fun hk _ he => ⟨_, .refl, h hk he⟩

/-- The obligations of the roles composed into the thread's machine (the idle and store warps'
are proved here): each role's steps and its entry. -/
structure Roles (L : Launch) (g : Nat) : Prop where
  loader : ∀ d, (Loader.machine L g).StepAt d
  mma : ∀ d, (Mma.machine L g).StepAt d
  softmax : ∀ d, (Softmax.machine L g).StepAt d
  corr : ∀ d, (Correction.machine L g).StepAt d
  loaderEntry : RoleEntry L g .loader (Loader.machine L g)
  mmaEntry : RoleEntry L g .mma (Mma.machine L g)
  softmaxEntry : RoleEntry L g .softmax (Softmax.machine L g)
  corrEntry : RoleEntry L g .corr (Correction.machine L g)

variable {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat}

/-- The first state of the thread's role, reached by local steps from the dispatch's
hand-off. -/
theorem good_start (hpre : Pre P L mem0) (hg : g < L.threads) (hR : Roles L g) {r : Role}
    {t : TState} (hr : Role.start L g (RoleKind.ofWarp (warpOf L g)) = some r)
    (h : Entry L g (RoleKind.ofWarp (warpOf L g)) t) :
    ∃ t', Relation.ReflTransGen (Tau kernel asms L g) t t' ∧
      (code L g).Good (some (.inr r)) t' := by
  generalize hk : RoleKind.ofWarp (warpOf L g) = k at hr h
  cases k <;> simp only [Role.start, Option.some.injEq] at hr <;> subst hr
  · obtain ⟨t', hr, ha, hi⟩ := hR.loaderEntry hk h
    exact ⟨t', hr, ha, hi⟩
  · obtain ⟨t', hr, ha, hi⟩ := hR.mmaEntry hk h
    exact ⟨t', hr, ha, hi⟩
  · obtain ⟨ha, hi⟩ := Store.entry hpre hg hk h
    exact ⟨t, .refl, ha, hi⟩
  · obtain ⟨t', hr, ha, hi⟩ := hR.softmaxEntry hk h
    exact ⟨t', hr, ha, hi⟩
  · obtain ⟨t', hr, ha, hi⟩ := hR.corrEntry hk h
    exact ⟨t', hr, ha, hi⟩
  · obtain ⟨ha, hi⟩ := Idle.entry hpre hg hk h
    exact ⟨t, .refl, ha, hi⟩

/-- The prologue's obligations as the thread's. -/
theorem stepAt_prologue (hpre : Pre P L mem0) (hg : g < L.threads) (hR : Roles L g)
    (p : Prologue.D) : (code L g).StepAt (.inl p) where
  site _ := by
    obtain ⟨ins, hc, hl, hgd⟩ := Prologue.site_ok p.site
    exact ⟨ins, hc, hl, fun _ _ => by rw [hgd]; rfl⟩
  step := by
    intro t e u ins h hi hc hf
    have hc : kernel.code[p.site.pc]? = some ins := hc
    have hf : Fires p.site.pc (eventTmpl asms L g t ins.op) e (some u) := hf
    rcases Prologue.step hpre hg hi h hc hf with
      hn | ⟨d', t', hn, hr, ha, hi'⟩ | ⟨k, t', hn, hk, hr, he⟩ | ⟨hn, hd⟩
    · exact .inl (.inl (by simp [code, hn]))
    · exact .inl (.inr ⟨.inl d', t', by simp [code, hn, handoff], hr, ha, hi'⟩)
    · subst hk
      obtain ⟨r, hst⟩ : ∃ r, Role.start L g (RoleKind.ofWarp (warpOf L g)) = some r := by
        cases RoleKind.ofWarp (warpOf L g) <;> simp [Role.start]
      obtain ⟨t'', hr', hgood⟩ := good_start hpre hg hR hst he
      exact .inl (.inr ⟨.inr r, t'', by simp [code, hn, handoff, hst], hr.trans hr', hgood⟩)
    · exact .inr ⟨by simp [code, hn], hd⟩

/-- **Every thread is simulated by its machine**, given the roles' obligations. -/
theorem sound_of (hpre : Pre P L mem0) (hg : g < L.threads) (hR : Roles L g) :
    (code L g).Sound where
  start := by
    obtain ⟨t, hr, ht, hi⟩ := Prologue.start (g := g) hpre
    exact ⟨t, hr, ht, hi⟩
  steps := by
    rintro (p | (s | d | d | d | d | d))
    · exact stepAt_prologue hpre hg hR p
    · exact (embeds_idle L g).stepAt (Idle.steps hpre hg s)
    · exact (embeds_loader L g).stepAt (hR.loader d)
    · exact (embeds_mma L g).stepAt (hR.mma d)
    · exact (embeds_store L g).stepAt (Store.steps hpre hg d)
    · exact (embeds_softmax L g).stepAt (hR.softmax d)
    · exact (embeds_corr L g).stepAt (hR.corr d)

/-- The prologue's invariant in the thread's prologue states. -/
@[expose] def Prologue.RunJ (L : Launch) (g : Nat) : ThreadD → List Event → Prop
  | .inl p, es => Prologue.Run L g p es
  | .inr _, _ => True

/-- **The prologue's run invariant along a thread's run** (given the machine's soundness). -/
theorem Prologue.run_of (hpre : Pre P L mem0) (hC : (code L g).Sound) {es : List Event}
    (htr : (code L g).toMachine.Trace (some (code L g).init) es) :
    ∀ j p, (code L g).toMachine.after (some (code L g).init) (es.take j) = some (some (.inl p)) →
      Prologue.Run L g p (es.take j) := by
  have h := PTX.V5.Domain.SiteMachine.run_inv hC htr (Prologue.RunJ L g) Prologue.run_nil ?_
    (.inl rfl)
  · exact fun j p hp => h j (.inl p) hp
  intro d d' pre e t ins o hJ hat hinv hc hf hn
  rcases d with p | r
  · change (Prologue.next L g p e).map (Option.bind · (handoff L g)) = some (some d') at hn
    cases hx : Prologue.next L g p e with
    | none => rw [hx] at hn; cases hn
    | some x =>
      rw [hx] at hn
      cases x with
      | none => cases hn
      | some x =>
        cases x with
        | inl p' =>
          simp only [Option.map_some, Option.bind_some, handoff, Option.some.injEq] at hn
          subst hn
          have hat' : Prologue.AtD L g p t := hat
          exact Prologue.Run.step hJ hinv (Prologue.event_ok hpre hat' hc hf hx)
            (Prologue.moves hx rfl) (fun hs => Prologue.next_clWait_inl hs hx rfl) hx
        | inr k =>
          simp only [Option.map_some, Option.bind_some, handoff] at hn
          cases hk : Role.start L g k with
          | none => rw [hk] at hn; cases hn
          | some r =>
            rw [hk] at hn
            simp only [Option.map_some, Option.some.injEq] at hn
            subst hn
            trivial
  · obtain ⟨r', rfl, -⟩ := code_next_inr hn
    trivial

/-- A role state's role is that of the thread's warp. -/
@[expose] def RoleWarpJ (L : Launch) (g : Nat) : ThreadD → List Event → Prop
  | .inl _, _ => True
  | .inr r, _ => r.kind.Warp (warpOf L g)

/-- **Routing along a thread's run** (given the machine's soundness): a thread in a role runs it
on a warp of that role. -/
theorem role_warp_run_of (hpre : Pre P L mem0) (hC : (code L g).Sound) {es : List Event}
    (htr : (code L g).toMachine.Trace (some (code L g).init) es) :
    ∀ j r, (code L g).toMachine.after (some (code L g).init) (es.take j) = some (some (.inr r)) →
      r.kind.Warp (warpOf L g) := by
  have h := PTX.V5.Domain.SiteMachine.run_inv hC htr (RoleWarpJ L g) trivial ?_ (.inl rfl)
  · exact fun j r hr => h j (.inr r) hr
  intro d d' pre e t ins o _ _ _ _ _ hn
  rcases d with p | r
  · change (Prologue.next L g p e).map (Option.bind · (handoff L g)) = some (some d') at hn
    cases hx : Prologue.next L g p e with
    | none => rw [hx] at hn; cases hn
    | some x =>
      rw [hx] at hn
      cases x with
      | none => cases hn
      | some x =>
        cases x with
        | inl p' =>
          simp only [Option.map_some, Option.bind_some, handoff, Option.some.injEq] at hn
          subst hn
          trivial
        | inr k =>
          simp only [Option.map_some, Option.bind_some, handoff] at hn
          have hk : k = RoleKind.ofWarp (warpOf L g) := (Prologue.next_inr hx).2
          cases hst : Role.start L g k with
          | none => rw [hst] at hn; cases hn
          | some r =>
            rw [hst] at hn
            simp only [Option.map_some, Option.some.injEq] at hn
            subst hn
            show r.kind.Warp (warpOf L g)
            rw [Role.start_kind hst, hk]
            exact RoleKind.warp_ofWarp (warpOf_lt hpre g)
  · obtain ⟨r', rfl, hk⟩ := code_next_inr hn
    show r'.kind.Warp (warpOf L g)
    rwa [hk]

end
end PTX.Kernels.FlashAttn4Fwd.Proof

/-! ### The roles' obligations and soundness -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof
open PTX PTX.Proof PTX.V5 PTX.V5.Core

noncomputable section

variable {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat}

/-- **The roles' obligations**: the loader's, MMA warp's, softmax warps' and correction warps'
steps, and their entries from the prologue's hand-off. -/
theorem roles (hpre : Pre P L mem0) (hg : g < L.threads) : Roles L g where
  loader := Loader.steps hpre hg
  mma := Mma.steps hpre hg
  softmax := Softmax.steps hpre hg
  corr := Correction.steps hpre hg
  loaderEntry := RoleEntry.direct fun hk {_} he => Loader.entry hpre hg hk he
  mmaEntry := RoleEntry.direct fun hk {_} he => Mma.entry hpre hg hk he
  softmaxEntry := RoleEntry.direct fun hk {_} he => Softmax.entry hpre hg hk he
  corrEntry := RoleEntry.direct fun _ {_} he => Correction.entry he

/-- **Every thread is simulated by its machine** `code L g`. -/
theorem sound (hpre : Pre P L mem0) (hg : g < L.threads) : (code L g).Sound :=
  sound_of hpre hg (roles hpre hg)

/-- **The prologue's run invariant along a thread's run.** -/
theorem Prologue.run (hpre : Pre P L mem0) (hg : g < L.threads) {es : List Event}
    (htr : (code L g).toMachine.Trace (some (code L g).init) es) :
    ∀ j p, (code L g).toMachine.after (some (code L g).init) (es.take j) = some (some (.inl p)) →
      Prologue.Run L g p (es.take j) :=
  Prologue.run_of hpre (sound hpre hg) htr

/-- **Routing along a thread's run**: a thread in a role runs it on a warp of that role. -/
theorem role_warp_run (hpre : Pre P L mem0) (hg : g < L.threads) {es : List Event}
    (htr : (code L g).toMachine.Trace (some (code L g).init) es) :
    ∀ j r, (code L g).toMachine.after (some (code L g).init) (es.take j) = some (some (.inr r)) →
      r.kind.Warp (warpOf L g) :=
  role_warp_run_of hpre (sound hpre hg) htr

variable {X : Execution}

/-- **A run invariant holds at every state of a thread's run.** -/
theorem RunInv.holds (hpre : Pre P L mem0) (hX : Consistent L kernel asms mem0 X) {g k : Nat}
    (hg : g < L.threads) {J : ThreadD → List Event → Prop} (hJ : RunInv L g J) {d : ThreadD}
    (hk : k < (X.tr g).length) (hσ : St L X g k = some (some d)) :
    J d ((X.tr g).take k) :=
  RunInv.holds_of (fun _ hg => sound hpre hg) hX hg hJ hk hσ

/-- **The origin of an event**: an event other than undefined behaviour is fired by the state
of its thread's machine before it, where the run invariants hold. -/
theorem event_origin (hpre : Pre P L mem0) (hX : Consistent L kernel asms mem0 X)
    (ht : PTX.V5.Frame.Tracked (code L) X) {J : Nat → ThreadD → List Event → Prop}
    (hJ : ∀ g < L.threads, RunInv L g (J g)) {g k : Nat} {e : Event}
    (he : X.get (g, k) = some e) (hub : ∀ pc f, e ≠ ⟨pc, .ub f⟩) :
    ∃ d t ins o, St L X g k = some (some d) ∧ J g d ((X.tr g).take k) ∧
      (code L g).AtD d t ∧ (code L g).inv d ∧ kernel.code[(code L g).pc d]? = some ins ∧
      Fires ((code L g).pc d) (eventTmpl asms L g t ins.op) e o :=
  event_origin_of (fun _ hg => sound hpre hg) hX ht hJ he hub

end
end PTX.Kernels.FlashAttn4Fwd.Proof
