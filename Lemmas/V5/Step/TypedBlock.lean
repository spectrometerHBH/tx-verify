-- SPDX-License-Identifier: Apache-2.0
module

public import Lemmas.V5.Machine
public import Lemmas.V5.Cert.TypedRun
public import Lemmas.V5.Cert.SymExec

@[expose] public section

/-! # Typed continuations of event sites and exact paired conversions -/

namespace PTX.V5.Step

open PTX PTX.V5.Core PTX.V5.Cert

variable {K : Kernel} {A : List Assumption} {L : Launch} {g : Nat}
  {mode : SafetyMode} {C : SiteMachine mode K A L g}

/-- Register tags depend only on the register file. -/
theorem envTyped_of_regs_eq {env : List (Nat × VTag)} {t u : TState}
    (h : u.regs = t.regs) (ht : EnvTyped env t) : EnvTyped env u := by
  simpa only [EnvTyped, h] using ht

/-- Type a batch of event writes. The tags are reversed so the last write wins.
Use `envTyped_of_regs_eq` for accompanying PC or sub-step updates. -/
theorem envTyped_setRegs {env tags : List (Nat × VTag)} {vs : List Value} {t : TState}
    (ht : EnvTyped env t) (hv : List.Forall₂ (fun tag v => tag.2.sat v) tags vs) :
    EnvTyped (tags.reverse ++ env) (setRegs t (tags.map Prod.fst) vs) := by
  induction hv generalizing t env with
  | nil => exact ht
  | cons h _ ih =>
    rw [List.reverse_cons, List.append_assoc]
    exact ih (envTyped_of_regs_eq rfl (envTyped_next_setReg ht h))

/-- A checked local block. The checker accounts for guards, ideal and declining
floating-point operations, and registered local overrides and segment jumps. -/
structure TypedBlock (K : Kernel) (A : List Assumption) (L : Launch) (g : Nat)
    (startPc endPc : Nat) (envIn envOut : List (Nat × VTag)) where
  path : List (Nat × Instr)
  writes : List Nat
  ideal : List Assumption.FloatForm := []
  approx : List Assumption.ApproxForm := []
  decline : List Assumption.FloatForm := []
  rules : List (Nat × TypedLocalRule) := []
  siteInv : TState → Prop := fun _ => True
  code : checkCodeTable K path
  start : path.head?.map Prod.fst = some startPc ∨ path = []
  finish : endPc = startPc + typedPathSpan rules path
  accept : checkTypedIdealPathWith ideal approx envIn path writes envOut rules decline = true
  ruleSound : ∀ pc ins rule, (pc, ins) ∈ path → rules.lookup pc = some rule →
    rule.Sound A L g pc ins siteInv
  opSound : ∀ pc ins, (pc, ins) ∈ path → rules.lookup pc = none →
    ∀ s, s.pc = pc → TypedOpRules A L g s ins.op ideal decline approx

/-- Replay the certificate and retain the register frame of the whole block. -/
theorem TypedBlock.sound {startPc endPc : Nat} {envIn envOut : List (Nat × VTag)}
    (block : TypedBlock K A L g startPc endPc envIn envOut) {t : TState}
    (hpc : t.pc = startPc) (hf : t.fault = none) (ht : EnvTyped envIn t)
    (hInv : ∀ n u, n < block.path.length → run K A L g n t = some u → block.siteInv u) :
    ∃ t', run K A L g block.path.length t = some t' ∧ t'.pc = endPc ∧ t'.fault = none ∧
      EnvTyped envOut t' ∧ (∀ r, r ∉ block.writes → t'.regs r = t.regs r) := by
  have hchk : checkTypedIdealGoWith block.ideal block.approx startPc envIn block.writes
      block.path envOut block.rules block.decline = true := by
    have hstart := block.start
    have h := block.accept
    cases hp : block.path with
    | nil => simpa [hp, checkTypedIdealPathWith, checkTypedIdealGoWith] using h
    | cons p rest =>
      obtain ⟨pc, ins⟩ := p
      have he : pc = startPc := by simpa [hp] using hstart
      simpa [hp, he, checkTypedIdealPathWith] using h
  obtain ⟨t', hrun, hend, hf', ht', hframe⟩ :=
    runPath_typedIdealGo_rules_sound block.code hchk block.ruleSound block.opSound
      hInv hpc hf ht
  exact ⟨t', hrun, hend.trans block.finish.symm, hf', ht', hframe⟩

/-- A typed continuation selected by an event, such as a retry or a poll's fall-through. -/
inductive TypedSitePost (C : SiteMachine mode K A L g) (qt : C.D → List (Nat × VTag))
    (d : C.D) (e : Event) (u : TState) : Prop where
  | follow {d' : C.D} {startPc : Nat} {envIn : List (Nat × VTag)}
      (block : TypedBlock K A L g startPc (C.pc d') envIn (qt d')) :
      C.next d e = some (some d') → u.pc = startPc → u.fault = none → EnvTyped envIn u →
      (∀ n s, n < block.path.length → run K A L g n u = some s → block.siteInv s) →
      (∀ t', t'.pc = C.pc d' → t'.fault = none → EnvTyped (qt d') t' →
        (∀ r, r ∉ block.writes → t'.regs r = u.regs r) → C.AtD d' t' ∧ C.inv d') →
      TypedSitePost C qt d e u
  | here {d' : C.D} : C.next d e = some (some d') →
      C.AtD d' u ∧ EnvTyped (qt d') u → C.inv d' → TypedSitePost C qt d e u
  | unfollow : C.next d e = some none → TypedSitePost C qt d e u
  | dead : C.next d e = none → UbEnd K A L g u → TypedSitePost C qt d e u

/-- Fire any continuing event and apply one typed block certificate to its post-state.
Use `accept := by decide +kernel` on the block; the event-specific premises establish
its input tags and select the successor. Both safety modes use this proof. -/
theorem stepAt_typed {d : C.D} {ins : Instr} {qt : C.D → List (Nat × VTag)}
    (hc : K.code[C.pc d]? = some ins) (hl : ins.op.isLocal = false)
    (hg : C.inv d → C.guardOk d ins.guard)
    (hfire : ∀ {t e u}, C.AtD d t → C.inv d →
      Fires (C.pc d) (eventTmpl A L g t ins.op) e (some u) →
      TypedSitePost C qt d e u) : C.StepAt d := by
  refine ⟨fun hi => ⟨ins, hc, hl, hg hi⟩, ?_⟩
  intro t e u ins' ht hi hc' hf
  have h := Option.some.inj (hc'.symm.trans hc)
  subst ins'
  cases hfire ht hi hf with
  | follow block hn hpc hf ht hInv hland =>
    obtain ⟨t', hrun, hpc', hf', ht', hframe⟩ := block.sound hpc hf ht hInv
    obtain ⟨ha, hi'⟩ := hland t' hpc' hf' ht' hframe
    exact .inl (.inr ⟨_, t', hn, run_rtg hrun, SiteMachine.good_of_atD ha hi'⟩)
  | here hn ha hi' => exact .inl (.inr ⟨_, u, hn, .refl, SiteMachine.good_of_atD ha.1 hi'⟩)
  | unfollow hn => exact .inl (.inl hn)
  | dead hn hd => exact .inr ⟨hn, hd⟩

/-- The plain `cvt.rn.f16x2.f32 d, a, b` instruction. -/
abbrev cvtPairInstr (d a b : Nat) : CvtInstr :=
  { dst := .packed (.float .f16) 2, src := .float .f32, rnd := some .rn, d := d,
    srcs := [.reg a, .reg b] }

noncomputable def cvtPairCoreValue (a b : Exec Value) : Exec Value := do
  let va ← a
  let xa ← classify .f32 va
  let vb ← b
  let xb ← classify .f32 vb
  let hi ← cvtNum (cvtPairInstr 0 0 0) .f16 FloatFmt.f16.layout .rn false 1 xa
  let lo ← cvtNum (cvtPairInstr 0 0 0) .f16 FloatFmt.f16.layout .rn false 1 xb
  cvtPack .f16 FloatFmt.f16.layout lo hi

noncomputable def cvtPairReadIdeal (v : Exec Value) : Option (Exec EReal) :=
  match v with
  | .ok v => Assumption.readEReal .f32 v
  | .error f => some (.error f)

/-- Pack the second source in the low half, using Core when the ideal rule declines. -/
noncomputable def cvtPairValue (a b : Exec Value) : Exec Value :=
  (Assumption.bindRead (cvtPairReadIdeal a) fun x =>
    Assumption.bindRead (cvtPairReadIdeal b) fun y =>
      some (.ok (.pair (Assumption.erealValue .f16 y) (Assumption.erealValue .f16 x)))).getD
    (cvtPairCoreValue a b)

/-- The ideal conversion preserves both extended reals in their packed order. -/
theorem cvtPairValue_of_ideal {a b : Value} {x y : EReal}
    (ha : Assumption.readEReal .f32 a = some (.ok x))
    (hb : Assumption.readEReal .f32 b = some (.ok y)) :
    cvtPairValue (.ok a) (.ok b) =
      .ok (.pair (Assumption.erealValue .f16 y) (Assumption.erealValue .f16 x)) := by
  simp [cvtPairValue, cvtPairReadIdeal, Assumption.bindRead, ha, hb]

private theorem execLocal_cvtPair {t : TState} {d a b : Nat} :
    execLocal L g t (.cvt (cvtPairInstr d a b)) =
      (cvtPairCoreValue (readReg t a) (readReg t b)).map (PTX.next ∘ setReg t d) := by
  have hr : (Op.cvt (cvtPairInstr d a b)).rule = some .threadCvt := by
    simp [Op.rule, CvtInstr.rule, CvtInstr.exact]
  have hc : cvtNum (cvtPairInstr d a b) = cvtNum (cvtPairInstr 0 0 0) := rfl
  simp only [execLocal, hr]
  change _ = (cvtPairCoreValue (readReg t a) (readReg t b) >>= fun v =>
    pure (PTX.next (setReg t d v)))
  simp [execCvt, readCvtFloat, cvtScales, FType.layout?, FType.fmt?, cvtPack,
    CvtRnd.mode?, hc, cvtPairCoreValue, -bind_pure_comp, bind_assoc]

private theorem exec_cvtPair (hA : Assumption.IdealFor A .cvtRnF16x2F32)
    (hD : Assumption.DeclineCore A .cvtRnF16x2F32) {t : TState} {d a b : Nat} :
    execLocalA A L g t (.cvt (cvtPairInstr d a b)) =
      (cvtPairValue (readReg t a) (readReg t b)).map (PTX.next ∘ setReg t d) := by
  have hf : Assumption.FloatForm.ofOp (.cvt (cvtPairInstr d a b)) = some .cvtRnF16x2F32 := rfl
  have hI : Assumption.execIdealFloat L g t (.cvt (cvtPairInstr d a b)) =
      Assumption.bindRead (cvtPairReadIdeal (readReg t a)) fun x =>
        Assumption.bindRead (cvtPairReadIdeal (readReg t b)) fun y =>
          some (.ok (PTX.next (setReg t d
            (.pair (Assumption.erealValue .f16 y) (Assumption.erealValue .f16 x))))) := rfl
  unfold cvtPairValue
  rcases hx : cvtPairReadIdeal (readReg t a) with _ | (e | x)
  · rw [hD L g t _ hf (by rw [hI, hx]; rfl), execLocal_cvtPair]; rfl
  · rw [hA L g t _ hf _ (by rw [hI, hx]; rfl)]; rfl
  · rcases hy : cvtPairReadIdeal (readReg t b) with _ | (e | y)
    · rw [hD L g t _ hf (by rw [hI, hx, hy]; rfl), execLocal_cvtPair]; rfl
    · rw [hA L g t _ hf _ (by rw [hI, hx, hy]; rfl)]; rfl
    · rw [hA L g t _ hf _ (by rw [hI, hx, hy]; rfl)]; rfl

/-- Build the code table for consecutive conversions, each listed as `(dst, hi, lo)`. -/
def cvtPairPath : Nat → List (Nat × Nat × Nat) → List (Nat × Instr)
  | _, [] => []
  | pc, (d, a, b) :: rest => (pc, ⟨none, .cvt (cvtPairInstr d a b)⟩) ::
      cvtPairPath (pc + 1) rest

/-- Evaluate the block on the register file in program order, retaining untouched registers.
A later conversion can consume a result or write the same destination again. -/
noncomputable def cvtPairBlockRegs : List (Nat × Nat × Nat) → (Nat → Option Value) →
    Exec (Nat → Option Value)
  | [], regs => .ok regs
  | (d, a, b) :: rest, regs => do
    let v ← cvtPairValue (readReg {regs := regs} a) (readReg {regs := regs} b)
    cvtPairBlockRegs rest (Function.update regs d (some v))

/-- Registers outside the destination column keep their original values. -/
theorem cvtPairBlock_frame {cs : List (Nat × Nat × Nat)} {regs regs' : Nat → Option Value}
    (h : cvtPairBlockRegs cs regs = .ok regs') {r : Nat} (hr : r ∉ cs.map Prod.fst) :
    regs' r = regs r := by
  induction cs generalizing regs with
  | nil =>
    cases h
    rfl
  | cons c cs ih =>
    obtain ⟨d, a, b⟩ := c
    simp only [List.map_cons, List.mem_cons, not_or] at hr
    cases hv : cvtPairValue (readReg {regs := regs} a) (readReg {regs := regs} b) with
    | error f => simp [cvtPairBlockRegs, hv, bind, Except.bind] at h
    | ok v =>
      simp only [cvtPairBlockRegs, hv, bind, Except.bind] at h
      simpa [Function.update, hr.1] using ih h hr.2

private theorem cvtPairBlock_outcome (hA : Assumption.IdealFor A .cvtRnF16x2F32)
    (hD : Assumption.DeclineCore A .cvtRnF16x2F32) (cs : List (Nat × Nat × Nat))
    (t : TState) (hf : t.fault = none) :
    execPathOutcome A L g (cvtPairPath t.pc cs) t = some
      (match cvtPairBlockRegs cs t.regs with
      | .ok regs => .ok {t with pc := t.pc + cs.length, regs := regs}
      | .error f => .ub f) := by
  induction cs generalizing t with
  | nil =>
    cases t
    rfl
  | cons c cs ih =>
    obtain ⟨d, a, b⟩ := c
    have he := exec_cvtPair (L := L) (g := g) (t := t) (d := d) (a := a) (b := b) hA hD
    have hl : (Op.cvt (cvtPairInstr d a b)).isLocal = true := rfl
    simp only [cvtPairPath, execPathOutcome, ↓reduceIte, execInstrOutcome, hf,
      guardHolds, hl, pure, Except.pure, he, cvtPairBlockRegs]
    have hread (r : Nat) : readReg {regs := t.regs} r = readReg t r := rfl
    simp only [hread]
    cases hv : cvtPairValue (readReg t a) (readReg t b) with
    | error f => rfl
    | ok v =>
      have htail := ih (PTX.next (setReg t d v)) hf
      simpa [PTX.next, setReg, hf, hv, Except.map, Functor.map, bind, Except.bind, Nat.add_assoc,
        Nat.add_comm 1 cs.length] using htail

/-- Run the conversion chain to the exact register file and PC, or reach its computed fault. -/
theorem cvtPairBlock_sound (hA : Assumption.IdealFor A .cvtRnF16x2F32)
    (hD : Assumption.DeclineCore A .cvtRnF16x2F32) {cs : List (Nat × Nat × Nat)}
    {pc : Nat} {t : TState} (hc : checkCodeTable K (cvtPairPath pc cs))
    (hp : t.pc = pc) (hf : t.fault = none) :
    match cvtPairBlockRegs cs t.regs with
    | .ok regs => Relation.ReflTransGen (Tau K A L g) t
        {t with pc := pc + cs.length, regs := regs}
    | .error f =>
      ∃ u, Relation.ReflTransGen (Tau K A L g) t u ∧ out K A L g u = .ev (.ub f) := by
  subst pc
  have h := runPathOutcome_sound hc (cvtPairBlock_outcome (L := L) (g := g) hA hD cs t hf)
  cases hv : cvtPairBlockRegs cs t.regs <;> simpa only [hv] using h

/-! ## BF16 paired conversions -/

/-- The plain `cvt.rn.bf16x2.f32 d, a, b` instruction. -/
abbrev cvtBf16PairInstr (d a b : Nat) : CvtInstr :=
  { dst := .packed (.float .bf16) 2, src := .float .f32, rnd := some .rn, d := d,
    srcs := [.reg a, .reg b] }

/-- No ideal or approximate form names the BF16 pair conversion, so Core decides it. -/
theorem cvtBf16Pair_noForm (d a b : Nat) :
    Assumption.FloatForm.ofOp (.cvt (cvtBf16PairInstr d a b)) = none ∧
      Assumption.ApproxForm.ofOp (.cvt (cvtBf16PairInstr d a b)) = none := ⟨rfl, rfl⟩

/-- Core's value for `cvt.rn.bf16x2.f32`, the second source in the low half. -/
noncomputable def cvtBf16PairCoreValue (a b : Exec Value) : Exec Value := do
  let va ← a
  let xa ← classify .f32 va
  let vb ← b
  let xb ← classify .f32 vb
  let hi ← cvtNum (cvtBf16PairInstr 0 0 0) .bf16 FloatFmt.bf16.layout .rn false 1 xa
  let lo ← cvtNum (cvtBf16PairInstr 0 0 0) .bf16 FloatFmt.bf16.layout .rn false 1 xb
  cvtPack .bf16 FloatFmt.bf16.layout lo hi

private theorem execLocal_cvtBf16Pair {t : TState} {d a b : Nat} :
    execLocal L g t (.cvt (cvtBf16PairInstr d a b)) =
      (cvtBf16PairCoreValue (readReg t a) (readReg t b)).map (PTX.next ∘ setReg t d) := by
  have hr : (Op.cvt (cvtBf16PairInstr d a b)).rule = some .threadCvt := by
    simp [Op.rule, CvtInstr.rule, CvtInstr.exact]
  have hc : cvtNum (cvtBf16PairInstr d a b) = cvtNum (cvtBf16PairInstr 0 0 0) := rfl
  simp only [execLocal, hr]
  change _ = (cvtBf16PairCoreValue (readReg t a) (readReg t b) >>= fun v =>
    pure (PTX.next (setReg t d v)))
  simp [execCvt, readCvtFloat, cvtScales, FType.layout?, FType.fmt?, cvtPack,
    CvtRnd.mode?, hc, cvtBf16PairCoreValue, -bind_pure_comp, bind_assoc]

/-- Build the code table for consecutive BF16 conversions, each listed as `(dst, hi, lo)`. -/
def cvtBf16PairPath : Nat → List (Nat × Nat × Nat) → List (Nat × Instr)
  | _, [] => []
  | pc, (d, a, b) :: rest => (pc, ⟨none, .cvt (cvtBf16PairInstr d a b)⟩) ::
      cvtBf16PairPath (pc + 1) rest

/-- Evaluate the BF16 block on the register file in program order. -/
noncomputable def cvtBf16PairBlockRegs : List (Nat × Nat × Nat) → (Nat → Option Value) →
    Exec (Nat → Option Value)
  | [], regs => .ok regs
  | (d, a, b) :: rest, regs => do
    let v ← cvtBf16PairCoreValue (readReg {regs := regs} a) (readReg {regs := regs} b)
    cvtBf16PairBlockRegs rest (Function.update regs d (some v))

/-- Registers outside the destination column keep their original values. -/
theorem cvtBf16PairBlock_frame {cs : List (Nat × Nat × Nat)} {regs regs' : Nat → Option Value}
    (h : cvtBf16PairBlockRegs cs regs = .ok regs') {r : Nat} (hr : r ∉ cs.map Prod.fst) :
    regs' r = regs r := by
  induction cs generalizing regs with
  | nil =>
    cases h
    rfl
  | cons c cs ih =>
    obtain ⟨d, a, b⟩ := c
    simp only [List.map_cons, List.mem_cons, not_or] at hr
    cases hv : cvtBf16PairCoreValue (readReg {regs := regs} a) (readReg {regs := regs} b) with
    | error f => simp [cvtBf16PairBlockRegs, hv, bind, Except.bind] at h
    | ok v =>
      simp only [cvtBf16PairBlockRegs, hv, bind, Except.bind] at h
      simpa [Function.update, hr.1] using ih h hr.2

private theorem cvtBf16PairBlock_outcome
    (hCore : ∀ t d a b, execLocalA A L g t (.cvt (cvtBf16PairInstr d a b)) =
      execLocal L g t (.cvt (cvtBf16PairInstr d a b)))
    (cs : List (Nat × Nat × Nat)) (t : TState) (hf : t.fault = none) :
    execPathOutcome A L g (cvtBf16PairPath t.pc cs) t = some
      (match cvtBf16PairBlockRegs cs t.regs with
      | .ok regs => .ok {t with pc := t.pc + cs.length, regs := regs}
      | .error f => .ub f) := by
  induction cs generalizing t with
  | nil =>
    cases t
    rfl
  | cons c cs ih =>
    obtain ⟨d, a, b⟩ := c
    have he : execLocalA A L g t (.cvt (cvtBf16PairInstr d a b)) =
        (cvtBf16PairCoreValue (readReg t a) (readReg t b)).map (PTX.next ∘ setReg t d) :=
      (hCore t d a b).trans execLocal_cvtBf16Pair
    have hl : (Op.cvt (cvtBf16PairInstr d a b)).isLocal = true := rfl
    simp only [cvtBf16PairPath, execPathOutcome, ↓reduceIte, execInstrOutcome, hf,
      guardHolds, hl, pure, Except.pure, he, cvtBf16PairBlockRegs]
    have hread (r : Nat) : readReg {regs := t.regs} r = readReg t r := rfl
    simp only [hread]
    cases hv : cvtBf16PairCoreValue (readReg t a) (readReg t b) with
    | error f => rfl
    | ok v =>
      have htail := ih (PTX.next (setReg t d v)) hf
      simpa [PTX.next, setReg, hf, hv, Except.map, Functor.map, bind, Except.bind, Nat.add_assoc,
        Nat.add_comm 1 cs.length] using htail

/-- **BF16 mirror of `cvtPairBlock_sound`**: a chain of `cvt.rn.bf16x2.f32` runs by Core's rule
to the exact register file and PC, or reaches its computed fault. `hCore` is the dispatch law
(no assumption overrides the conversion), e.g. from `execLocalA_eq_execLocal_of_not_mem`. -/
theorem cvtBf16PairBlock_sound
    (hCore : ∀ t d a b, execLocalA A L g t (.cvt (cvtBf16PairInstr d a b)) =
      execLocal L g t (.cvt (cvtBf16PairInstr d a b)))
    {cs : List (Nat × Nat × Nat)} {pc : Nat} {t : TState}
    (hc : checkCodeTable K (cvtBf16PairPath pc cs)) (hp : t.pc = pc) (hf : t.fault = none) :
    match cvtBf16PairBlockRegs cs t.regs with
    | .ok regs => Relation.ReflTransGen (Tau K A L g) t
        {t with pc := pc + cs.length, regs := regs}
    | .error f =>
      ∃ u, Relation.ReflTransGen (Tau K A L g) t u ∧ out K A L g u = .ev (.ub f) := by
  subst pc
  have h := runPathOutcome_sound hc (cvtBf16PairBlock_outcome (L := L) (g := g) hCore cs t hf)
  cases hv : cvtBf16PairBlockRegs cs t.regs <;> simpa only [hv] using h

/-! ## Dequantization chunks -/

/-- `cvt.rn.bf16x2.e4m3x2 d, a`. -/
abbrev dequantE4m3Instr (d a : Nat) : CvtInstr :=
  { dst := .packed (.float .bf16) 2, src := .packed (.float .e4m3) 2, rnd := some .rn, d := d,
    srcs := [.reg a] }

/-- `cvt.rn.bf16x2.ue8m0x2 d, a`. -/
abbrev dequantUe8m0Instr (d a : Nat) : CvtInstr :=
  { dst := .packed (.float .bf16) 2, src := .packed (.float .ue8m0) 2, rnd := some .rn, d := d,
    srcs := [.reg a] }

/-- `mul.rn.bf16x2 d, a, b`. -/
abbrev dequantMulInstr (d a b : Nat) : FloatInstr :=
  { op := .mul, ty := ⟨.bf16, 2⟩, rnd := some .rn, dsts := [some d], srcs := [.reg a, .reg b] }

/-- `prmt.b32 d, a, b, sel` with an immediate selector. -/
abbrev dequantPrmtInstr (d a b : Nat) (sel : Int) : IntInstr :=
  { op := .prmt none, ty := .int .b 32, dsts := [some d], srcs := [.reg a, .reg b, .imm sel] }

/-- `mov.b128 d, {r0, r1, r2, r3}`. -/
abbrev dequantMovInstr (d : Nat) (rs : List Nat) : MoveInstr :=
  { kind := .pack, ty := .int .b 128, dsts := [some d], srcs := rs.map .reg }

/-- One dequantization step. -/
inductive DequantStep where
  | e4m3 (d a : Nat)
  | ue8m0 (d a : Nat)
  | mul (d a b : Nat)
  | prmt (d a b : Nat) (sel : Int)
  | mov (d : Nat) (rs : List Nat)

/-- The decoded operation of a dequantization step. -/
def DequantStep.op : DequantStep → Op
  | .e4m3 d a => .cvt (dequantE4m3Instr d a)
  | .ue8m0 d a => .cvt (dequantUe8m0Instr d a)
  | .mul d a b => .float (dequantMulInstr d a b)
  | .prmt d a b sel => .int (dequantPrmtInstr d a b sel)
  | .mov d rs => .move (dequantMovInstr d rs)

/-- Every dequantization step is local. -/
theorem DequantStep.isLocal (s : DequantStep) : s.op.isLocal = true := by
  cases s with
  | mov d rs =>
    have h : (rs.map Opnd.reg).filterMap Opnd.varying? = [] := by
      simp [Opnd.varying?]
    simp [DequantStep.op, Op.isLocal, Op.varyingSregs, h]
  | _ => rfl

/-- No ideal or approximate form names a dequantization step: each runs Core's rule unless a
segment or local override intervenes. -/
theorem DequantStep.noForm (s : DequantStep) :
    Assumption.FloatForm.ofOp s.op = none ∧ Assumption.ApproxForm.ofOp s.op = none := by
  cases s <;> exact ⟨rfl, rfl⟩

/-- The code table of an unguarded dequantization chunk. -/
def dequantChunk : Nat → List DequantStep → List (Nat × Instr)
  | _, [] => []
  | pc, s :: rest => (pc, ⟨none, s.op⟩) :: dequantChunk (pc + 1) rest

/-- Run a dequantization chunk by Core's rule, short-circuiting on the first fault. -/
noncomputable def dequantChunkOutcome (L : Launch) (g : Nat) :
    List DequantStep → TState → PathOutcome
  | [], t => .ok t
  | s :: rest, t =>
    match execLocal L g t s.op with
    | .ok t1 => dequantChunkOutcome L g rest t1
    | .error f => .ub f

/-- **Dequantization chunk**: the chunk's Core outcome (`dequantChunkOutcome`) is the path
outcome, provided Core steps advance the PC by one without setting a fault (`hstep`) and no
assumption overrides the chunk (`hCore`). -/
theorem dequantChunk_execPathOutcome
    (hCore : ∀ t (s : DequantStep), execLocalA A L g t s.op = execLocal L g t s.op)
    (hstep : ∀ t u (s : DequantStep), t.fault = none → execLocal L g t s.op = .ok u →
      u.pc = t.pc + 1 ∧ u.fault = none) :
    ∀ (ss : List DequantStep) (t : TState), t.fault = none →
      execPathOutcome A L g (dequantChunk t.pc ss) t = some (dequantChunkOutcome L g ss t)
  | [], t, _ => by simp [dequantChunk, execPathOutcome, dequantChunkOutcome]
  | s :: rest, t, hf => by
    simp only [dequantChunk, execPathOutcome, ↓reduceIte, execInstrOutcome, hf,
      guardHolds, DequantStep.isLocal, hCore, dequantChunkOutcome, pure, Except.pure]
    cases he : execLocal L g t s.op with
    | error f => rfl
    | ok u =>
      obtain ⟨hp, hfu⟩ := hstep t u s hf he
      have := dequantChunk_execPathOutcome hCore hstep rest u hfu
      rw [hp] at this
      simpa using this

/-- **Soundness of a dequantization chunk**: run to the Core outcome, or reach its fault. -/
theorem dequantChunk_sound
    (hCore : ∀ t (s : DequantStep), execLocalA A L g t s.op = execLocal L g t s.op)
    (hstep : ∀ t u (s : DequantStep), t.fault = none → execLocal L g t s.op = .ok u →
      u.pc = t.pc + 1 ∧ u.fault = none)
    {ss : List DequantStep} {pc : Nat} {t : TState}
    (hc : checkCodeTable K (dequantChunk pc ss)) (hp : t.pc = pc) (hf : t.fault = none) :
    match dequantChunkOutcome L g ss t with
    | .ok t' => Relation.ReflTransGen (Tau K A L g) t t'
    | .ub f => ∃ u, Relation.ReflTransGen (Tau K A L g) t u ∧ out K A L g u = .ev (.ub f) := by
  subst pc
  exact runPathOutcome_sound hc (dequantChunk_execPathOutcome hCore hstep ss t hf)

end PTX.V5.Step
