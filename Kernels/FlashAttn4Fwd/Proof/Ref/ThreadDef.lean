-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.FlashAttn4Fwd.Proof.Ref.PrologueDef
public import Kernels.FlashAttn4Fwd.Proof.Ref.StoreDef
public import Kernels.FlashAttn4Fwd.Proof.Ref.LoaderDef
public import Kernels.FlashAttn4Fwd.Proof.Ref.MmaDef
public import Kernels.FlashAttn4Fwd.Proof.Ref.SoftmaxDef
public import Kernels.FlashAttn4Fwd.Proof.Ref.CorrectionDef
public import Kernels.FlashAttn4Fwd.Proof.Support
public import Lemmas.V5.Frame
public import Lemmas.V5.Domain.Trace

public section

/-! # A thread of the kernel as a site machine (definitions)

Every thread runs the prologue and is then followed in its role. The prologue's hand-off names
the role by the warp index (`Prologue.next` at the cluster wait gives a `RoleKind`); the machine
continues in the role's first state (`Role.start`). A role's states, sites, concrete-state
predicate, invariant and successors are those of its own site machine (`Idle.machine`,
`Loader.machine`, `Mma.machine`, `Store.machine`, `Softmax.machine`, `Correction.machine`),
which sits inside the thread's (`Embeds`), so its obligations are the role's (`Embeds.stepAt`).

This file holds the definitions only (`Role`, the routing, `code`, `St`, `RunInv` and the
prologue's run invariant `Prologue.Run`), so that layers above can depend on it without the
roles' proofs; `Thread.lean` proves the machine sound (`sound`). -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof

open PTX PTX.Proof PTX.V5 PTX.V5.Core

noncomputable section

/-! ### The roles and the routing -/

/-- The state of a role. -/
inductive Role where
  | idle (s : Idle.D)
  | loader (d : Loader.D)
  | mma (d : Mma.D)
  | store (d : Store.D)
  | softmax (d : Softmax.D)
  | corr (d : Correction.D)

/-- The role of a state. -/
@[expose] def Role.kind : Role → RoleKind
  | .idle _ => .idle
  | .loader _ => .loader
  | .mma _ => .mma
  | .store _ => .store
  | .softmax _ => .softmax
  | .corr _ => .corr

/-- The first state of each role, that of its own site machine. -/
@[expose] def Role.start (_L : Launch) (_g : Nat) : RoleKind → Option Role
  | .idle => some (.idle Idle.start)
  | .loader => some (.loader Loader.start)
  | .mma => some (.mma Mma.start)
  | .store => some (.store Store.start)
  | .corr => some (.corr Correction.start)
  | .softmax => some (.softmax Softmax.start)

theorem Role.start_kind {L : Launch} {g : Nat} {k : RoleKind} {r : Role}
    (h : Role.start L g k = some r) : r.kind = k := by
  cases k <;> simp only [Role.start, Option.some.injEq] at h <;> subst h <;> rfl

theorem RoleKind.ofWarp_loader {w : Nat} : RoleKind.ofWarp w = .loader ↔ w = 14 := by
  unfold RoleKind.ofWarp; split_ifs <;> simp_all

theorem RoleKind.ofWarp_idle {w : Nat} : RoleKind.ofWarp w = .idle ↔ w = 15 := by
  unfold RoleKind.ofWarp; split_ifs <;> simp_all

theorem RoleKind.ofWarp_mma {w : Nat} : RoleKind.ofWarp w = .mma ↔ w = 12 := by
  unfold RoleKind.ofWarp; split_ifs <;> simp_all

theorem RoleKind.ofWarp_store {w : Nat} : RoleKind.ofWarp w = .store ↔ w = 13 := by
  unfold RoleKind.ofWarp; split_ifs <;> simp_all

theorem RoleKind.ofWarp_softmax {w : Nat} : RoleKind.ofWarp w = .softmax ↔ w < 8 := by
  unfold RoleKind.ofWarp; split_ifs <;> simp_all

theorem RoleKind.ofWarp_corr {w : Nat} (hw : w < 16) :
    RoleKind.ofWarp w = .corr ↔ 8 ≤ w ∧ w < 12 := by
  unfold RoleKind.ofWarp
  split_ifs <;> simp only [false_iff, true_iff, not_and, not_lt] <;> omega

/-- The warps of a role. -/
@[expose] def RoleKind.Warp : RoleKind → Nat → Prop
  | .loader, w => w = 14
  | .mma, w => w = 12
  | .store, w => w = 13
  | .softmax, w => w < 8
  | .corr, w => 8 ≤ w ∧ w < 12
  | .idle, w => w = 15

/-- A warp of the CTA goes to a role of its own warp index. -/
theorem RoleKind.warp_ofWarp {w : Nat} (hw : w < 16) : (RoleKind.ofWarp w).Warp w := by
  unfold RoleKind.ofWarp
  split_ifs <;> simp only [RoleKind.Warp] <;> omega

/-! ### The thread's machine -/

/-- A thread's abstract states: the prologue, then its role. -/
abbrev ThreadD := Prologue.D ⊕ Role

/-- The machine state after the prologue's successor: a prologue state, or the role's first
state. -/
@[expose] def handoff (L : Launch) (g : Nat) : Prologue.D ⊕ RoleKind → Option ThreadD
  | .inl p => some (.inl p)
  | .inr k => (Role.start L g k).map .inr

/-- The concrete-state predicate of a thread's state: the prologue's or the role's. -/
@[expose] def AtD (L : Launch) (g : Nat) : ThreadD → TState → Prop
  | .inl p, t => Prologue.AtD L g p t
  | .inr (.idle s), t => Idle.AtD L g s t
  | .inr (.loader d), t => Loader.AtD L g d t
  | .inr (.mma d), t => Mma.AtD L g d t
  | .inr (.store d), t => Store.AtD L g d t
  | .inr (.softmax d), t => Softmax.AtD L g d t
  | .inr (.corr d), t => Correction.AtD L g d t

/-- The site of a thread's state. -/
@[expose] def pcOf : ThreadD → Nat
  | .inl p => p.site.pc
  | .inr (.idle s) => s.site.pc
  | .inr (.loader d) => d.site.pc
  | .inr (.mma d) => d.site.pc
  | .inr (.store d) => d.site.pc
  | .inr (.softmax d) => d.site.pc
  | .inr (.corr d) => d.site.pc

theorem atD_pc {L : Launch} {g : Nat} {d : ThreadD} {t : TState} (h : AtD L g d t) :
    t.pc = pcOf d := by
  rcases d with p | (s | d | d | d | d | d)
  · exact Prologue.atD_pc h
  · exact Idle.atD_pc h
  · exact Loader.atD_pc h
  · exact Mma.atD_pc h
  · exact Store.atD_pc h
  · exact Softmax.atD_pc h
  · exact Correction.atD_pc h

theorem atD_fault {L : Launch} {g : Nat} {d : ThreadD} {t : TState} (h : AtD L g d t) :
    t.fault = none := by
  rcases d with p | (s | d | d | d | d | d)
  · exact Prologue.atD_fault h
  · exact Idle.atD_fault h
  · exact Loader.atD_fault h
  · exact Mma.atD_fault h
  · exact Store.atD_fault h
  · exact Softmax.atD_fault h
  · exact Correction.atD_fault h

/-- **A thread of the kernel as a site machine.** Reducible, so that its states are `ThreadD`
to `simp`. -/
@[expose, reducible] def code (L : Launch) (g : Nat) : PTX.V5.SiteMachine .inline kernel asms L g
    where
  D := ThreadD
  init := .inl ⟨.shfl0⟩
  pc := pcOf
  sub := fun
    | .inr (.mma d) => d.site.sub
    | .inr (.softmax d) => d.site.sub
    | .inr (.corr d) => d.site.sub
    | _ => 0
  AtD := AtD L g
  atD_pc := atD_pc
  atD_fault := atD_fault
  guardOk := fun d gd => ∀ t, AtD L g d t → guardHolds t gd = .ok true
  guardOk_sound := fun ha hg => hg _ ha
  inv := fun
    | .inl p => Prologue.Inv L g p
    | .inr (.idle s) => Idle.Inv L g s
    | .inr (.loader d) => Loader.Inv L g d
    | .inr (.mma d) => Mma.Inv L g d ∧ Mma.BaseOk d
    | .inr (.store d) => d.site = .setMaxReg ∨ Store.Inv L g d
    | .inr (.softmax d) => Softmax.Inv L g d
    | .inr (.corr d) => Correction.Inv L g d
  next := fun d e => match d with
    | .inl p => (Prologue.next L g p e).map (Option.bind · (handoff L g))
    | .inr (.idle s) => (Idle.next s e).map (Option.map (.inr ∘ .idle))
    | .inr (.loader d) => (Loader.next L g d e).map (Option.map (.inr ∘ .loader))
    | .inr (.mma d) => (Mma.next L g d e).map (Option.map (.inr ∘ .mma))
    | .inr (.store d) => (Store.next L g d e).map (Option.map (.inr ∘ .store))
    | .inr (.softmax d) => (Softmax.next L g d e).map (Option.map (.inr ∘ .softmax))
    | .inr (.corr d) => (Correction.next L g d e).map (Option.map (.inr ∘ .corr))

/-- The machine state of thread `g` before its `k`-th event. -/
abbrev St (L : Launch) (X : Execution) (g k : Nat) : Option (Option ThreadD) :=
  PTX.V5.Frame.stateAt (code L) X g k

/-- A role state's successor is a state of the same role. -/
theorem code_next_inr {L : Launch} {g : Nat} {r : Role} {e : Event} {d' : ThreadD}
    (h : (code L g).next (.inr r) e = some (some d')) : ∃ r', d' = .inr r' ∧ r'.kind = r.kind := by
  cases r <;> simp only [code, Option.map_eq_some_iff] at h
  all_goals
    obtain ⟨_, -, h⟩ := h
    simp only [Function.comp] at h
    obtain ⟨r', -, rfl⟩ := h
    exact ⟨_, rfl, rfl⟩

/-- A role's successor in the thread's machine is its own machine's. -/
theorem next_role {α : Type} {f : α → Role} (hf : Function.Injective f) {o : Option (Option α)}
    {a : α} (h : o.map (Option.map (Sum.inr ∘ f : α → ThreadD)) = some (some (.inr (f a)))) :
    o = some (some a) := by
  rcases o with _ | _ | b
  · cases h
  · cases h
  · simp only [Option.map_some, Option.some.injEq, Function.comp, Sum.inr.injEq] at h
    rw [hf h]

/-- A role's successor in the thread's machine: a state of the role, its own machine's. -/
theorem next_of_role {α : Type} {f : α → Role} {o : Option (Option α)} {d' : ThreadD}
    (h : o.map (Option.map (Sum.inr ∘ f : α → ThreadD)) = some (some d')) :
    ∃ a, d' = .inr (f a) ∧ o = some (some a) := by
  rcases o with _ | _ | b
  · cases h
  · cases h
  · simp only [Option.map_some, Option.some.injEq] at h
    exact ⟨b, h.symm, rfl⟩

theorem next_of_idle {L : Launch} {g : Nat} {s : Idle.D} {e : Event} {d' : ThreadD}
    (h : (code L g).next (.inr (.idle s)) e = some (some d')) :
    ∃ s', d' = .inr (.idle s') ∧ (Idle.machine L g).next s e = some (some s') :=
  next_of_role h

theorem next_of_loader {L : Launch} {g : Nat} {d : Loader.D} {e : Event} {d' : ThreadD}
    (h : (code L g).next (.inr (.loader d)) e = some (some d')) :
    ∃ x, d' = .inr (.loader x) ∧ (Loader.machine L g).next d e = some (some x) :=
  next_of_role h

theorem next_of_mma {L : Launch} {g : Nat} {d : Mma.D} {e : Event} {d' : ThreadD}
    (h : (code L g).next (.inr (.mma d)) e = some (some d')) :
    ∃ x, d' = .inr (.mma x) ∧ (Mma.machine L g).next d e = some (some x) :=
  next_of_role h

theorem next_of_store {L : Launch} {g : Nat} {d : Store.D} {e : Event} {d' : ThreadD}
    (h : (code L g).next (.inr (.store d)) e = some (some d')) :
    ∃ x, d' = .inr (.store x) ∧ (Store.machine L g).next d e = some (some x) :=
  next_of_role h

theorem next_of_softmax {L : Launch} {g : Nat} {d : Softmax.D} {e : Event} {d' : ThreadD}
    (h : (code L g).next (.inr (.softmax d)) e = some (some d')) :
    ∃ x, d' = .inr (.softmax x) ∧ (Softmax.machine L g).next d e = some (some x) :=
  next_of_role h

theorem next_of_corr {L : Launch} {g : Nat} {d : Correction.D} {e : Event} {d' : ThreadD}
    (h : (code L g).next (.inr (.corr d)) e = some (some d')) :
    ∃ x, d' = .inr (.corr x) ∧ (Correction.machine L g).next d e = some (some x) :=
  next_of_role h

/-- What a step of the thread's machine owes (the continuing case of `SiteMachine.StepAt.step`). -/
abbrev ThreadStep (L : Launch) (g : Nat) (d : ThreadD) (e : Event) (u : TState) : Prop :=
  (code L g).next d e = some none ∨ ∃ d' : ThreadD, ∃ t', (code L g).next d e = some (some d') ∧
    Relation.ReflTransGen (Tau kernel asms L g) u t' ∧ (code L g).Good (some d') t'

/-! ### A role's machine inside the thread's -/

/-- Machine `R` sits inside machine `C` along `f`: same sites, concrete-state predicates,
invariants, guards and successors. -/
structure Embeds {K : Kernel} {A : List Assumption} {L : Launch} {g : Nat}
    (R C : PTX.V5.SiteMachine .inline K A L g) (f : R.D → C.D) : Prop where
  pc : ∀ d, C.pc (f d) = R.pc d
  atD : ∀ d t, C.AtD (f d) t ↔ R.AtD d t
  inv : ∀ d, C.inv (f d) ↔ R.inv d
  guard : ∀ d gd, R.guardOk d gd → C.guardOk (f d) gd
  next : ∀ d e, C.next (f d) e = (R.next d e).map (Option.map f)

/-- A role's step obligations are the thread's at the role's states. -/
theorem Embeds.stepAt {K : Kernel} {A : List Assumption} {L : Launch} {g : Nat}
    {R C : PTX.V5.SiteMachine .inline K A L g} {f : R.D → C.D} (hE : Embeds R C f) {d : R.D}
    (h : R.StepAt d) : C.StepAt (f d) where
  site hi := by
    obtain ⟨ins, hc, hl, hg⟩ := h.site ((hE.inv d).mp hi)
    exact ⟨ins, by rw [hE.pc]; exact hc, hl, hE.guard d _ hg⟩
  step := by
    intro t e u ins ha hi hc hf
    rw [hE.pc] at hc hf
    rw [hE.next]
    rcases h.step ins ((hE.atD d t).mp ha) ((hE.inv d).mp hi) hc hf with
      (hn | ⟨d', t', hn, hr, ha', hi'⟩) | ⟨hn, hd⟩
    · exact .inl (.inl (by rw [hn]; rfl))
    · exact .inl (.inr ⟨f d', t', by rw [hn]; rfl, hr, (hE.atD d' t').mpr ha',
        (hE.inv d').mpr hi'⟩)
    · exact .inr ⟨by rw [hn]; rfl, hd⟩

theorem embeds_idle (L : Launch) (g : Nat) :
    Embeds (Idle.machine L g) (code L g) (.inr ∘ .idle) :=
  ⟨fun _ => rfl, fun _ _ => .rfl, fun _ => .rfl, fun _ _ h => h, fun _ _ => rfl⟩

theorem embeds_loader (L : Launch) (g : Nat) :
    Embeds (Loader.machine L g) (code L g) (.inr ∘ .loader) :=
  ⟨fun _ => rfl, fun _ _ => .rfl, fun _ => .rfl, fun _ _ h => h, fun _ _ => rfl⟩

theorem embeds_mma (L : Launch) (g : Nat) :
    Embeds (Mma.machine L g) (code L g) (.inr ∘ .mma) :=
  ⟨fun _ => rfl, fun _ _ => .rfl, fun _ => .rfl, fun _ _ h => h, fun _ _ => rfl⟩

theorem embeds_store (L : Launch) (g : Nat) :
    Embeds (Store.machine L g) (code L g) (.inr ∘ .store) :=
  ⟨fun _ => rfl, fun _ _ => .rfl, fun _ => .rfl, fun _ _ h => h, fun _ _ => rfl⟩

theorem embeds_softmax (L : Launch) (g : Nat) :
    Embeds (Softmax.machine L g) (code L g) (.inr ∘ .softmax) :=
  ⟨fun _ => rfl, fun _ _ => .rfl, fun _ => .rfl, fun _ _ h => h, fun _ _ => rfl⟩

theorem embeds_corr (L : Launch) (g : Nat) :
    Embeds (Correction.machine L g) (code L g) (.inr ∘ .corr) :=
  ⟨fun _ => rfl, fun _ _ => .rfl, fun _ => .rfl, fun _ _ h => h, fun _ _ => rfl⟩

/-! ### Run invariants -/

/-- `J` is a run invariant of thread `g`'s machine: it holds at the first state and every
continuing event keeps it. -/
structure RunInv (L : Launch) (g : Nat) (J : ThreadD → List Event → Prop) : Prop where
  init : J (code L g).init []
  step : ∀ {d d' : ThreadD} {pre : List Event} {e : Event} {t u : TState} {ins : Instr},
    J d pre → (code L g).AtD d t → (code L g).inv d →
    kernel.code[(code L g).pc d]? = some ins →
    Fires ((code L g).pc d) (eventTmpl asms L g t ins.op) e (some u) →
    (code L g).next d e = some (some d') → J d' (pre ++ [e])

section RunInv

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}

/-- A run invariant holds at the state before each event of a thread (given the machine's
soundness, `sound` in `Thread.lean`). -/
theorem RunInv.holds_of (hC : ∀ g < L.threads, (code L g).Sound)
    (hX : Consistent L kernel asms mem0 X) {g k : Nat} (hg : g < L.threads)
    {J : ThreadD → List Event → Prop} (hJ : RunInv L g J) {d : ThreadD}
    (hk : k < (X.tr g).length) (hσ : St L X g k = some (some d)) :
    J d ((X.tr g).take k) :=
  PTX.Flow.Code.run_inv_live (hC g hg) (PTX.V5.Frame.trace (C := code L) hC hX hg) J hJ.init
    hJ.step k hk d hσ

/-- **The origin of an event** (given the machine's soundness): in an execution whose threads
the machine follows, an event other than undefined behaviour is fired from the state before it,
at its site's instruction, with the state's concrete predicate, its invariant and every run
invariant. -/
theorem event_origin_of (hC : ∀ g < L.threads, (code L g).Sound)
    (hX : Consistent L kernel asms mem0 X) (ht : PTX.V5.Frame.Tracked (code L) X)
    {J : Nat → ThreadD → List Event → Prop} (hJ : ∀ g < L.threads, RunInv L g (J g))
    {g k : Nat} {e : Event} (he : X.get (g, k) = some e) (hub : ∀ pc f, e ≠ ⟨pc, .ub f⟩) :
    ∃ d t ins o, St L X g k = some (some d) ∧ J g d ((X.tr g).take k) ∧
      (code L g).AtD d t ∧ (code L g).inv d ∧ kernel.code[(code L g).pc d]? = some ins ∧
      Fires ((code L g).pc d) (eventTmpl asms L g t ins.op) e o := by
  have hg := PTX.V5.Frame.lt_of_get hX he
  have hk : k < (X.tr g).length := (List.getElem?_eq_some_iff.mp he).1
  obtain ⟨d, hσ⟩ := PTX.V5.Frame.event_state hC hX ht he hub
  obtain ⟨t, ins, o, hat, hi, hc, hf⟩ := PTX.V5.Frame.fired_site hC hX he hσ (.inl rfl)
  exact ⟨d, t, ins, o, hσ, RunInv.holds_of hC hX hg (hJ g hg) hk hσ, hat, hi, hc, hf⟩

end RunInv

end
end PTX.Kernels.FlashAttn4Fwd.Proof

/-! ### The prologue's run invariant -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof.Prologue
open PTX PTX.Proof PTX.Flow PTX.V5.Core

noncomputable section

/-- The kinds of the prologue's events. -/
@[expose] def ProKind : Kind → Prop
  | .shfl .. | .elect .. | .mbInit .. | .fenceMbarInit | .cluster _ => True
  | _ => False

@[expose] def isInit : Kind → Bool
  | .mbInit .. => true
  | _ => false

@[expose] def isFence : Kind → Bool
  | .fenceMbarInit => true
  | _ => false

@[expose] def isCluster : Kind → Bool
  | .cluster _ => true
  | _ => false

@[expose] def isElect : Kind → Bool
  | .elect .. => true
  | _ => false

/-- The elections before a site of a thread of warp `w ≠ 0`: warp 12's one election, before its
initialization of the handshake barrier. -/
@[expose] def Site.elects (w : Nat) : Site → Nat
  | .shfl0 | .shfl1 | .shfl2 | .elect12 => 0
  | .init320 => 1
  | _ => if w = 12 then 1 else 0

/-- Warp 0's elections before a site: one per election group passed (its fourteen elections, the
rank broadcast after the second). -/
@[expose] def Site.elects0 : Site → Nat
  | .elect k => k.val
  | .init j => (groupOf j).val + 1
  | .shfl3 => 2
  | .fence1 | .clArrive | .clWait => 14
  | _ => 0

/-- Warp 0's initializations before the site have indices below this bound. -/
@[expose] def Site.bound : Site → Nat
  | .elect e => (groupStart e).val
  | .init j => j.val
  | .shfl3 => 4
  | .fence1 | .clArrive | .clWait => 36
  | _ => 0

/-- The fences of the initializations before the site. -/
@[expose] def Site.fences : Site → Nat
  | .shfl0 | .shfl1 | .shfl2 | .elect12 | .init320 | .fence0 => 0
  | .clArrive | .clWait => 2
  | _ => 1

/-- The site is after warp 12's initialization of the handshake barrier. -/
@[expose] def Site.late : Site → Bool
  | .shfl0 | .shfl1 | .shfl2 | .elect12 | .init320 => false
  | _ => true

/-- The cluster-barrier operations before the site. -/
@[expose] def Site.clusters : Site → Nat
  | .clWait => 1
  | _ => 0

/-- The site is an initialization, reached after an election that returned the thread's lane. -/
@[expose] def Site.led : Site → Bool
  | .init _ | .init320 => true
  | _ => false

/-- The barriers of the thread's warp that the site has passed are initialized in `es`: warp
0's of index below the site's bound, warp 12's handshake barrier after `init320`. -/
@[expose] def Done (L : Launch) (g : Nat) (s : Site) (es : List Event) : Prop :=
  (warpOf L g = 0 → ∀ j : Fin 36, j.val < s.bound →
    ∃ e ∈ es, e.kind = .mbInit (FBar.loc L (ctaOf L g) (FBar.ofInit j)) (FBar.ofInit j).count) ∧
  (warpOf L g = 12 → s.late = true →
    ∃ e ∈ es, e.kind = .mbInit (FBar.loc L (ctaOf L g) .dealloc) FBar.dealloc.count)

/-- The barrier an initialization event names, with its count. -/
@[expose] def InitOk (L : Launch) (g : Nat) (s : Site) (k : Kind) : Prop :=
  ∀ m c, k = .mbInit m c →
    (∃ j : Fin 36, j.val < s.bound ∧ warpOf L g = 0 ∧
      m = FBar.loc L (ctaOf L g) (FBar.ofInit j) ∧ c = (FBar.ofInit j).count) ∨
    (s.late = true ∧ warpOf L g = 12 ∧ m = FBar.loc L (ctaOf L g) .dealloc ∧
      c = FBar.dealloc.count)

/-- **The prologue's run invariant.** Along a thread's run through the prologue: every event is
a shuffle, an election, a barrier initialization, a fence of the initializations or a
cluster-barrier operation; every initialization is of a barrier of the thread's own CTA with
its table count (warp 0's below the site's bound, warp 12's handshake barrier); no barrier is
initialized twice; every initialization precedes the second fence; the fences and
cluster-barrier operations so far are the site's; every election has the full member mask; at an
initialization site an election returned the thread's lane; while every election returned the
thread's lane, the thread initialized every barrier of its warp the site has passed. -/
structure Run (L : Launch) (g : Nat) (p : D) (es : List Event) : Prop where
  kinds : ∀ e ∈ es, ProKind e.kind
  inits : ∀ e ∈ es, InitOk L g p.site e.kind
  nodup : ((es.filter (isInit ·.kind)).map Event.kind).Nodup
  fenced : ∀ i (h : i < es.length), isInit es[i].kind = true →
    (es.take i).countP (isFence ·.kind) < 2
  fences : es.countP (isFence ·.kind) = p.site.fences
  clusters : es.countP (isCluster ·.kind) = p.site.clusters
  mask : ElectMask 4294967295 es
  led : p.site.led = true → Elected es (laneOf L g)
  done : ElectLead L g es → Done L g p.site es
  /-- A thread of a warp other than 0 makes the warp's fixed elections. -/
  elects : warpOf L g ≠ 0 → es.countP (isElect ·.kind) = p.site.elects (warpOf L g)
  /-- A thread of warp 0 makes one election per election group. -/
  elects0 : warpOf L g = 0 → es.countP (isElect ·.kind) = p.site.elects0

end
end PTX.Kernels.FlashAttn4Fwd.Proof.Prologue
