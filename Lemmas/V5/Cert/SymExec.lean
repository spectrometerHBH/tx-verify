-- SPDX-License-Identifier: Apache-2.0
module

public import Lemmas.V5.Cert.CodeCert
public import Lemmas.Assumption.Facts
public import Lemmas.V5.Core.Exec
public import Lemmas.V5.Core.Values

@[expose] public section

/-! # Pure-PCC v5.2 reflective symbolic execution engine

Builds on lightweight `O(N)` `Lemmas.V5.Cert.CodeCert` to provide 100% instruction-general
symbolic execution over `Core.Isa.Op` and arbitrary `A : List Assumption`:
* Complete dispatch over all 10 `Core.execLocal` rules (kernel-checked exhaustive).
* Arbitrary `List Assumption` support (`execLocalA_of_noSeg_noRule`, `execInstr_segment`).
* Flat sorted `RegMap` (`toRegs`, `toRegsOver`, `insReg`) + `FootprintRun` automatic frame
  preservation for untouched registers.
* `AtVector` (`sub`, `acc`) + compositional `execPath_append` / `runPath_comp`.
* `SymOutcomeRun` (`PathOutcome`, `execPathOutcome`) for fallible abstract values. -/

namespace PTX.V5.Cert
open PTX PTX.Proof PTX.V5.Core

/-! ## 1. Site-Certificate Bridges to Guard Facts -/

/-- The guard of a site holds under register facts `F` (same body as `Flow.Code.GuardTrue`,
so results unfold to it definitionally). -/
def SiteGuardTrue (F : List (Nat × Value)) : Option (Nat × Bool) → Prop
  | none => True
  | some (p, neg) => (p, Value.pred (!neg)) ∈ F

theorem checkSites_unguarded_site_ok {K : Kernel} {sites : List SiteEntry}
    (h : checkSites K sites = true) {e : SiteEntry} (he : e ∈ sites) (hg : e.guard = none)
    (F : List (Nat × Value)) :
    ∃ ins, K.code[e.pc]? = some ins ∧ ins.op.isLocal = false ∧ SiteGuardTrue F ins.guard := by
  obtain ⟨ins, hc, hloc, -, hgd⟩ := checkSites_sound h he
  exact ⟨ins, hc, hloc, by rw [hgd, hg]; trivial⟩

theorem checkSites_unguarded_at {K : Kernel} {sites : List SiteEntry}
    (h : checkSites K sites = true) {i : Nat} {e : SiteEntry}
    (hi : sites[i]? = some e) (hg : e.guard = none) (F : List (Nat × Value)) :
    ∃ ins, K.code[e.pc]? = some ins ∧ ins.op.isLocal = false ∧ SiteGuardTrue F ins.guard :=
  checkSites_unguarded_site_ok h (List.mem_of_getElem? hi) hg F

theorem checkSitesLinear_unguarded_at {K : Kernel} {sites : List SiteEntry}
    (h : checkSitesLinear K sites = true) {i : Nat} {e : SiteEntry}
    (hi : sites[i]? = some e) (hg : e.guard = none) (F : List (Nat × Value)) :
    ∃ ins, K.code[e.pc]? = some ins ∧ ins.op.isLocal = false ∧ SiteGuardTrue F ins.guard := by
  obtain ⟨ins, hc, hloc, -, hgd⟩ := checkSitesLinear_sound h (List.mem_of_getElem? hi)
  exact ⟨ins, hc, hloc, by rw [hgd, hg]; trivial⟩

theorem checkSitesLinear_guarded_at {K : Kernel} {sites : List SiteEntry}
    (h : checkSitesLinear K sites = true) {i p : Nat} {neg : Bool} {e : SiteEntry}
    (hi : sites[i]? = some e) (hg : e.guard = some (p, neg)) {F : List (Nat × Value)}
    (hp : (p, Value.pred (!neg)) ∈ F) :
    ∃ ins, K.code[e.pc]? = some ins ∧ ins.op.isLocal = false ∧ SiteGuardTrue F ins.guard := by
  obtain ⟨ins, hc, hloc, -, hgd⟩ := checkSitesLinear_sound h (List.mem_of_getElem? hi)
  exact ⟨ins, hc, hloc, by rw [hgd, hg]; exact hp⟩

/-! ## 2. Exhaustive Core Local-Rule Dispatch (All 10 Rules + Arbitrary Assumptions) -/

noncomputable section

theorem execLocal_float {L : Launch} {g : Nat} {t : TState} {f : FloatInstr}
    (h : f.rule = some .threadFloat) : execLocal L g t (.float f) = execFloat L g t f := by
  simp only [execLocal, Op.rule, h]

theorem execLocal_prefetch {L : Launch} {g : Nat} {t : TState} {c : AddrInstr}
    (h : c.rule = some .threadPrefetch) : execLocal L g t (.addr c) = execPrefetch L g t c := by
  simp only [execLocal, Op.rule, h]

theorem execLocal_misc_policy {L : Launch} {g : Nat} {t : TState} {m : MiscInstr}
    (h : m.rule = some .threadCachePolicy) : execLocal L g t (.misc m) = execMisc L g t m := by
  simp only [execLocal, Op.rule, h]

theorem execLocal_misc_noEffect {L : Launch} {g : Nat} {t : TState} {m : MiscInstr}
    (h : m.rule = some .threadNoEffect) : execLocal L g t (.misc m) = execMisc L g t m := by
  simp only [execLocal, Op.rule, h]

theorem execLocal_tensorMapPrefetch {L : Launch} {g : Nat} {t : TState}
    {gen : Bool} {w : Nat} {a : Opnd} :
    execLocal L g t (.prefetchTensorMap gen w a) =
      execTensorMapPrefetch L g t (.prefetchTensorMap gen w a) := rfl

theorem execLocal_bra {L : Launch} {g : Nat} {t : TState} {target : Nat} {uni : Bool} :
    execLocal L g t (.bra target uni) = pure { t with pc := target } := rfl

theorem execLocal_brx {L : Launch} {g : Nat} {t : TState} {idx : Opnd} {targets : List Nat}
    {uni : Bool} :
    execLocal L g t (.brx idx targets uni) = execBranch L g t (.brx idx targets uni) := rfl

/-- Reduce `execLocalA` to Core `execLocal` when no assumption claims a segment or local rule. -/
theorem execLocalA_of_noSeg_noRule {A : List Assumption} {L : Launch} {g : Nat} {t : TState}
    {op : Op} (hseg : ∀ a ∈ A, a.segmentRule L g t = none)
    (hloc : ∀ a ∈ A, a.localRule L g t op = none) :
    execLocalA A L g t op = execLocal L g t op := by
  rw [execLocalA_noSegment hseg, execLocalRule_of_none hloc]

/-! ### Fast `Assumption` (`idealReal`, `approxExact`, `clusterScopeMbarAt`) dispatch & bypass -/

@[simp] theorem floatForm_ofOp_int (i : IntInstr) :
    Assumption.FloatForm.ofOp (.int i) = none := rfl
@[simp] theorem floatForm_ofOp_move (m : MoveInstr) :
    Assumption.FloatForm.ofOp (.move m) = none := rfl
@[simp] theorem floatForm_ofOp_addr (c : AddrInstr) :
    Assumption.FloatForm.ofOp (.addr c) = none := rfl
@[simp] theorem floatForm_ofOp_misc (m : MiscInstr) :
    Assumption.FloatForm.ofOp (.misc m) = none := rfl
@[simp] theorem floatForm_ofOp_bra (target : Nat) (u : Bool) :
    Assumption.FloatForm.ofOp (.bra target u) = none := rfl
@[simp] theorem floatForm_ofOp_brx (x : Opnd) (ts : List Nat) (u : Bool) :
    Assumption.FloatForm.ofOp (.brx x ts u) = none := rfl
@[simp] theorem floatForm_ofOp_mem (m : MemAccess) :
    Assumption.FloatForm.ofOp (.mem m) = none := rfl
@[simp] theorem floatForm_ofOp_prefetchTensorMap (gen : Bool) (w : Nat) (a : Opnd) :
    Assumption.FloatForm.ofOp (.prefetchTensorMap gen w a) = none := rfl

@[simp] theorem approxForm_ofOp_int (i : IntInstr) :
    Assumption.ApproxForm.ofOp (.int i) = none := rfl
@[simp] theorem approxForm_ofOp_move (m : MoveInstr) :
    Assumption.ApproxForm.ofOp (.move m) = none := rfl
@[simp] theorem approxForm_ofOp_addr (c : AddrInstr) :
    Assumption.ApproxForm.ofOp (.addr c) = none := rfl
@[simp] theorem approxForm_ofOp_misc (m : MiscInstr) :
    Assumption.ApproxForm.ofOp (.misc m) = none := rfl
@[simp] theorem approxForm_ofOp_bra (target : Nat) (u : Bool) :
    Assumption.ApproxForm.ofOp (.bra target u) = none := rfl
@[simp] theorem approxForm_ofOp_brx (x : Opnd) (ts : List Nat) (u : Bool) :
    Assumption.ApproxForm.ofOp (.brx x ts u) = none := rfl
@[simp] theorem approxForm_ofOp_mem (m : MemAccess) :
    Assumption.ApproxForm.ofOp (.mem m) = none := rfl
@[simp] theorem approxForm_ofOp_cvt (c : CvtInstr) :
    Assumption.ApproxForm.ofOp (.cvt c) = none := rfl
@[simp] theorem approxForm_ofOp_prefetchTensorMap (gen : Bool) (w : Nat) (a : Opnd) :
    Assumption.ApproxForm.ofOp (.prefetchTensorMap gen w a) = none := rfl

@[simp] theorem idealReal_localRule_of_none {name why : String} {s : Assumption.IdealScope}
    {L : Launch} {g : Nat} {t : TState} {op : Op} (h : Assumption.FloatForm.ofOp op = none) :
    (Assumption.idealReal name s why).localRule L g t op = none := by
  simp [Assumption.idealReal, h]

@[simp] theorem approxExact_localRule_of_none {name why : String}
    {fs : List Assumption.ApproxForm} {L : Launch} {g : Nat} {t : TState} {op : Op}
    (h : Assumption.ApproxForm.ofOp op = none) :
    (Assumption.approxExact name fs why).localRule L g t op = none := by
  simp [Assumption.approxExact, h]

@[simp] theorem clusterScopeMbarAt_localRule {name why : String} {sites : List Nat}
    {L : Launch} {g : Nat} {t : TState} {op : Op} :
    (Assumption.clusterScopeMbarAt name sites why).localRule L g t op = none := rfl

/-- Peel off a head assumption that claims neither a segment nor a local rule at `op`. -/
theorem execLocalA_cons_skip {a : Assumption} {A : List Assumption} {L : Launch} {g : Nat}
    {t : TState} {op : Op}
    (hseg : a.segmentRule L g t = none) (hloc : a.localRule L g t op = none) :
    execLocalA (a :: A) L g t op = execLocalA A L g t op := by
  simp [execLocalA, execLocalRule, hseg, hloc]

/-- Head `approxExact` decides `execLocalA` on a form it names when `A'` is segment-free and
`execApproxExact` accepts the operands. -/
theorem execLocalA_approxExact {name why : String} {fs : List Assumption.ApproxForm}
    {A' : List Assumption} {L : Launch} {g : Nat} {t : TState} {op : Op}
    {f : Assumption.ApproxForm} (hf : Assumption.ApproxForm.ofOp op = some f) (hs : f ∈ fs)
    (hA' : ∀ a ∈ A', a.segmentRule L g t = none) {e : Exec TState}
    (he : Assumption.execApproxExact t op = some e) :
    execLocalA (Assumption.approxExact name fs why :: A') L g t op = e := by
  have hseg : ∀ a ∈ Assumption.approxExact name fs why :: A', a.segmentRule L g t = none := by
    intro a ha
    rcases List.mem_cons.mp ha with rfl | ha
    · rfl
    · exact hA' a ha
  rw [execLocalA_noSegment hseg]
  simp only [execLocalRule, List.findSome?_cons,
    Assumption.approxExact_localRule_of hf hs, he]

/-- Kernel-checked exhaustiveness witness: every `execLocal` branch that does not return `noRule`
is covered by our dispatch lemmas above. -/
theorem execLocal_exhaustive_check (L : Launch) (g : Nat) (t : TState) (op : Op) :
    (∃ i, op = .int i ∧ i.rule = some .threadInt ∧ execLocal L g t op = execInt L g t i) ∨
    (∃ f, op = .float f ∧ f.rule = some .threadFloat ∧ execLocal L g t op = execFloat L g t f) ∨
    (op.rule = some .threadMove ∧ execLocal L g t op = execMove L g t op) ∨
    (∃ c, op = .cvt c ∧ c.rule = some .threadCvt ∧ execLocal L g t op = execCvt L g t c) ∨
    (∃ c, op = .addr c ∧ c.rule = some .threadCvta ∧ execLocal L g t op = execCvta L g t c) ∨
    (∃ c, op = .addr c ∧ c.rule = some .threadSharedPointer ∧
      execLocal L g t op = execSharedAddress L g t c) ∨
    (∃ c, op = .addr c ∧ c.rule = some .threadPrefetch ∧
      execLocal L g t op = execPrefetch L g t c) ∨
    (∃ m, op = .misc m ∧ (m.rule = some .threadCachePolicy ∨ m.rule = some .threadNoEffect) ∧
      execLocal L g t op = execMisc L g t m) ∨
    (op.rule = some .threadTensorMapPrefetch ∧
      execLocal L g t op = execTensorMapPrefetch L g t op) ∨
    (op.rule = some .threadBranch ∧ execLocal L g t op = execBranch L g t op) ∨
    execLocal L g t op = throw .noRule := by
  unfold execLocal
  split
  · rename_i i h; exact .inl ⟨i, rfl, h, rfl⟩
  · rename_i f h; exact .inr (.inl ⟨f, rfl, h, rfl⟩)
  · rename_i h; exact .inr (.inr (.inl ⟨h, rfl⟩))
  · rename_i c h; exact .inr (.inr (.inr (.inl ⟨c, rfl, h, rfl⟩)))
  · rename_i c h; exact .inr (.inr (.inr (.inr (.inl ⟨c, rfl, h, rfl⟩))))
  · rename_i c h; exact .inr (.inr (.inr (.inr (.inr (.inl ⟨c, rfl, h, rfl⟩)))))
  · rename_i c h; exact .inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨c, rfl, h, rfl⟩))))))
  · rename_i m h; exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨m, rfl, .inl h, rfl⟩)))))))
  · rename_i m h; exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨m, rfl, .inr h, rfl⟩)))))))
  · rename_i h; exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨h, rfl⟩))))))))
  · rename_i h; exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨h, rfl⟩)))))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr rfl)))))))))

/-! ## 3. Instruction-General Path Runner (`GenericRun`) -/

/-- Execute one concrete instruction `ins` via Core's `guardHolds`, `skip`, and `execLocalA`. -/
def execInstr (A : List Assumption) (L : Launch) (g : Nat) (ins : Instr) (t : TState) :
    Option TState :=
  match t.fault with
  | some _ => none
  | none =>
    match guardHolds t ins.guard with
    | .error _ => none
    | .ok false => some (skip t)
    | .ok true =>
      if ins.op.isLocal then
        match execLocalA A L g t ins.op with | .ok t' => some t' | .error _ => none
      else none

theorem execInstr_unguarded {A : List Assumption} {L : Launch} {g : Nat} {op : Op}
    {t t' : TState} (hf : t.fault = none) (hloc : op.isLocal = true)
    (hex : execLocalA A L g t op = .ok t') :
    execInstr A L g ⟨none, op⟩ t = some t' := by
  simp [execInstr, hf, guardHolds, hloc, hex, pure, Except.pure]

/-- Execute a multi-instruction assumption segment (`Assumption.segmentRule`) in one step. -/
theorem execInstr_segment {A : List Assumption} {L : Launch} {g : Nat} {op : Op}
    {t t' : TState} (hf : t.fault = none) (hloc : op.isLocal = true)
    (hseg : A.findSome? (fun a => a.segmentRule L g t) = some (.ok t')) :
    execInstr A L g ⟨none, op⟩ t = some t' :=
  execInstr_unguarded hf hloc (by simp [execLocalA, hseg])

theorem execInstr_guarded_false {A : List Assumption} {L : Launch} {g : Nat}
    {p : Nat} {neg : Bool} {op : Op} {t : TState} {b : Bool}
    (hf : t.fault = none) (hr : t.regs p = some (.pred b)) (hb : (b != neg) = false) :
    execInstr A L g ⟨some (p, neg), op⟩ t = some (skip t) := by
  simp [execInstr, hf, guardHolds, readReg, hr, hb, bind, Except.bind, pure, Except.pure]

theorem skip_mk (pc : Nat) (regs : Nat → Option Value) (cf : Option Bool)
    (sub : Nat) (acc : List Value) (fault : Option Fault) :
    skip ⟨pc, regs, cf, sub, acc, fault⟩ = ⟨pc + 1, regs, cf, 0, [], fault⟩ := rfl

theorem next_mk (pc : Nat) (regs : Nat → Option Value) (cf : Option Bool)
    (sub : Nat) (acc : List Value) (fault : Option Fault) :
    PTX.next ⟨pc, regs, cf, sub, acc, fault⟩ = ⟨pc + 1, regs, cf, sub, acc, fault⟩ := rfl

theorem execInstr_guarded_true {A : List Assumption} {L : Launch} {g : Nat}
    {p : Nat} {neg : Bool} {op : Op} {t t' : TState} {b : Bool}
    (hf : t.fault = none) (hr : t.regs p = some (.pred b)) (hb : (b != neg) = true)
    (hloc : op.isLocal = true) (hex : execLocalA A L g t op = .ok t') :
    execInstr A L g ⟨some (p, neg), op⟩ t = some t' := by
  simp [execInstr, hf, guardHolds, readReg, hr, hb, hloc, hex,
    bind, Except.bind, pure, Except.pure]

theorem execInstr_guarded_skip {A : List Assumption} {L : Launch} {g : Nat}
    {p : Nat} {neg : Bool} {op : Op} {t : TState}
    (hf : t.fault = none) (hr : t.regs p = some (.pred neg)) :
    execInstr A L g ⟨some (p, neg), op⟩ t = some (skip t) :=
  execInstr_guarded_false hf hr (by cases neg <;> rfl)

theorem execInstr_guarded_skip_mk {A : List Assumption} {L : Launch} {g pc p : Nat}
    {neg : Bool} {op : Op} {regs : Nat → Option Value} {cf : Option Bool}
    {sub : Nat} {acc : List Value} (hr : regs p = some (.pred neg)) :
    execInstr A L g ⟨some (p, neg), op⟩ ⟨pc, regs, cf, sub, acc, none⟩ =
      some ⟨pc + 1, regs, cf, 0, [], none⟩ :=
  execInstr_guarded_skip rfl hr

theorem execInstr_guarded_take {A : List Assumption} {L : Launch} {g : Nat}
    {p : Nat} {neg : Bool} {op : Op} {t t' : TState}
    (hf : t.fault = none) (hr : t.regs p = some (.pred (!neg)))
    (hloc : op.isLocal = true) (hex : execLocalA A L g t op = .ok t') :
    execInstr A L g ⟨some (p, neg), op⟩ t = some t' :=
  execInstr_guarded_true hf hr (by cases neg <;> rfl) hloc hex

/-- Execute a verified path of `(pc, ins)` pairs (straight-line, guarded, or branching). -/
def execPath (A : List Assumption) (L : Launch) (g : Nat) :
    List (Nat × Instr) → TState → Option TState
  | [], t => some t
  | (pc, ins) :: rest, t =>
    if t.pc = pc then (execInstr A L g ins t).bind (execPath A L g rest) else none

@[simp] theorem execPath_nil (A : List Assumption) (L : Launch) (g : Nat) (t : TState) :
    execPath A L g [] t = some t := rfl

theorem execPath_cons_some {A : List Assumption} {L : Launch} {g pc : Nat} {ins : Instr}
    {rest : List (Nat × Instr)} {t t1 : TState} (hpc : t.pc = pc)
    (h1 : execInstr A L g ins t = some t1) :
    execPath A L g ((pc, ins) :: rest) t = execPath A L g rest t1 := by
  simp [execPath, hpc, h1]

theorem execPath_step {A : List Assumption} {L : Launch} {g pc : Nat} {ins : Instr}
    {rest : List (Nat × Instr)} {t t1 t' : TState} (hpc : t.pc = pc)
    (h1 : execInstr A L g ins t = some t1) (hrest : execPath A L g rest t1 = some t') :
    execPath A L g ((pc, ins) :: rest) t = some t' := by
  rw [execPath_cons_some hpc h1]; exact hrest

theorem execPath_append {A : List Assumption} {L : Launch} {g : Nat} :
    ∀ (p1 p2 : List (Nat × Instr)) (t : TState),
      execPath A L g (p1 ++ p2) t = (execPath A L g p1 t).bind (execPath A L g p2)
  | [], _, _ => rfl
  | (pc, ins) :: rest, p2, t => by
    simp only [List.cons_append, execPath]
    split
    · cases execInstr A L g ins t with
      | none => rfl
      | some t1 => simp [execPath_append rest p2 t1]
    · rfl

/-! ## 4. Flat Sorted Register Map (`toRegs`, `toRegsOver`, `insReg`) -/

/-- Flat association-list register map (eliminates quadratic `Function.update_of_ne`). -/
def toRegs : List (Nat × Value) → Nat → Option Value
  | [], _ => none
  | (k, v) :: rest, r => if r == k then some v else toRegs rest r

@[simp] theorem toRegs_nil (r : Nat) : toRegs [] r = none := rfl
@[simp] theorem toRegs_cons (k : Nat) (v : Value) (rest : List (Nat × Value)) (r : Nat) :
    toRegs ((k, v) :: rest) r = if r == k then some v else toRegs rest r := rfl

/-- Flat association-list register overlay on top of an arbitrary base register file. -/
def toRegsOver : List (Nat × Value) → (Nat → Option Value) → Nat → Option Value
  | [], base, r => base r
  | (k, v) :: rest, base, r => if r == k then some v else toRegsOver rest base r

@[simp] theorem toRegsOver_nil (base : Nat → Option Value) (r : Nat) :
    toRegsOver [] base r = base r := rfl
@[simp] theorem toRegsOver_cons (k : Nat) (v : Value) (rest : List (Nat × Value))
    (base : Nat → Option Value) (r : Nat) :
    toRegsOver ((k, v) :: rest) base r = if r == k then some v else toRegsOver rest base r := rfl

/-- Sorted insert/overwrite into a `(regId, Value)` association list. -/
def insReg (r : Nat) (v : Value) : List (Nat × Value) → List (Nat × Value)
  | [] => [(r, v)]
  | (k, w) :: rest =>
    if r < k then (r, v) :: (k, w) :: rest
    else if r == k then (r, v) :: rest
    else (k, w) :: insReg r v rest

theorem init_regs_toRegs : ({} : TState).regs = toRegs [] := rfl

theorem init_tstate_toRegs : ({} : TState) = ⟨0, toRegs [], none, 0, [], none⟩ := rfl

@[simp] theorem update_toRegsOver (m : List (Nat × Value)) (base : Nat → Option Value)
    (r : Nat) (v : Value) :
    Function.update (toRegsOver m base) r (some v) = toRegsOver (insReg r v m) base := by
  induction m with
  | nil => funext x; by_cases h : x = r <;> simp [insReg, toRegsOver, Function.update, h]
  | cons kv rest ih =>
    funext x; obtain ⟨k, w⟩ := kv; simp only [insReg]
    split_ifs with hlt heq
    · by_cases hx : x = r <;> simp [toRegsOver, Function.update, hx]
    · obtain rfl := beq_iff_eq.mp heq
      by_cases hx : x = r <;> simp [toRegsOver, Function.update, hx]
    · have hne : r ≠ k := fun h => heq (beq_iff_eq.mpr h)
      by_cases hx : x = k
      · subst hx; simp [toRegsOver, Function.update, hne.symm]
      · by_cases hxr : x = r <;> simp [toRegsOver, Function.update, hx, hxr, hne, ← ih]

theorem setReg_over (t : TState) (r : Nat) (v : Value) :
    setReg t r v = { t with regs := toRegsOver [(r, v)] t.regs } := by
  change { t with regs := Function.update (toRegsOver [] t.regs) r (some v) } = _; simp [insReg]

private theorem toRegs_eq_over (m : List (Nat × Value)) :
    toRegs m = toRegsOver m (fun _ => none) := by
  funext x; induction m with
  | nil => rfl
  | cons kv rest ih => obtain ⟨k, w⟩ := kv; simp [toRegs, toRegsOver, ih]

@[simp] theorem update_toRegs (m : List (Nat × Value)) (r : Nat) (v : Value) :
    Function.update (toRegs m) r (some v) = toRegs (insReg r v m) := by
  simp only [toRegs_eq_over, update_toRegsOver]

theorem setReg_toRegs (t : TState) (m : List (Nat × Value)) (r : Nat) (v : Value)
    (h : t.regs = toRegs m) : setReg t r v = { t with regs := toRegs (insReg r v m) } := by
  simp [setReg, h]

@[simp] theorem setReg_mk_toRegs (pc : Nat) (m : List (Nat × Value)) (cf : Option Bool)
    (sub : Nat) (acc : List Value) (fault : Option Fault) (r : Nat) (v : Value) :
    setReg ⟨pc, toRegs m, cf, sub, acc, fault⟩ r v =
      ⟨pc, toRegs (insReg r v m), cf, sub, acc, fault⟩ := by
  simp [setReg]

@[simp] theorem setReg_mk_toRegsOver (pc : Nat) (m : List (Nat × Value))
    (base : Nat → Option Value) (cf : Option Bool) (sub : Nat) (acc : List Value)
    (fault : Option Fault) (r : Nat) (v : Value) :
    setReg ⟨pc, toRegsOver m base, cf, sub, acc, fault⟩ r v =
      ⟨pc, toRegsOver (insReg r v m) base, cf, sub, acc, fault⟩ := by
  simp [setReg]

/-- Register-file satisfaction of an association list of `(reg, value)` facts. -/
def Holds (regs : Nat → Option Value) : List (Nat × Value) → Prop
  | [] => True
  | (r, v) :: rest => regs r = some v ∧ Holds regs rest

/-- Thread state at `pc` with empty sub-step/acc/fault and register facts `F`. -/
def At (t : TState) (pc : Nat) (F : List (Nat × Value)) : Prop :=
  t.pc = pc ∧ t.sub = 0 ∧ t.acc = [] ∧ t.fault = none ∧ Holds t.regs F

/-- If `R` already satisfies every `(k, v) ∈ m`, then `toRegsOver m R = R` (footprint entry). -/
theorem toRegsOver_eq_of_holds {R : Nat → Option Value} {m : List (Nat × Value)}
    (h : Holds R m) : toRegsOver m R = R := by
  funext r
  induction m with
  | nil => rfl
  | cons kv rest ih =>
    obtain ⟨k, v⟩ := kv
    obtain ⟨hkv, hrest⟩ := h
    simp only [toRegsOver_cons]
    split
    · rename_i heq; have hrk : r = k := beq_iff_eq.mp heq; subst hrk; exact hkv.symm
    · exact ih hrest

/-- Frame property of `toRegsOver`: any register not in `m.map Prod.fst` keeps its `base` value. -/
theorem toRegsOver_frame {m : List (Nat × Value)} {base : Nat → Option Value} {r : Nat}
    (hr : r ∉ m.map Prod.fst) : toRegsOver m base r = base r := by
  induction m with
  | nil => rfl
  | cons kv rest ih =>
    obtain ⟨k, v⟩ := kv
    simp only [List.map_cons, List.mem_cons, not_or] at hr
    simp only [toRegsOver_cons, beq_eq_false_iff_ne.mpr hr.1, Bool.false_eq_true, ↓reduceIte]
    exact ih hr.2

/-! ## 5. Soundness, Composition, and Footprint-Scoped Frame Execution -/

theorem tauStep_of_execInstr {K : Kernel} {A : List Assumption} {L : Launch} {g pc : Nat}
    {ins : Instr} {t t1 : TState} (hcode : K.code[pc]? = some ins) (hpc : t.pc = pc)
    (hev : execInstr A L g ins t = some t1) : tauStep K A L g t = some t1 := by
  unfold execInstr at hev; unfold tauStep out
  cases hf : t.fault with
  | some _ => simp [hf] at hev
  | none =>
    simp only [hf, hpc, hcode] at hev ⊢
    cases hg : guardHolds t ins.guard with
    | error _ => simp [hg] at hev
    | ok b =>
      cases b with
      | false => simp only [hg, Option.some.injEq] at hev; subst hev; rfl
      | true =>
        simp only [hg] at hev ⊢
        cases hl : ins.op.isLocal with
        | false => simp [hl] at hev
        | true =>
          simp only [hl, ↓reduceIte] at hev ⊢
          cases hx : execLocalA A L g t ins.op with
          | error _ => simp [hx] at hev
          | ok _ => simp only [hx, Option.some.injEq] at hev; subst hev; rfl

/-- **Instruction-general soundness of `execPath`**: one `checkCodeTable K path` (or `O(N)`
`checkCodeTable_of_extractAt`) proves `run K A L g path.length t = some t'`. -/
theorem runPath_generic {K : Kernel} {A : List Assumption} {L : Launch} {g : Nat} :
    ∀ {path : List (Nat × Instr)} {t t' : TState},
      checkCodeTable K path → execPath A L g path t = some t' →
      run K A L g path.length t = some t'
  | [], _, _, _, hev => by simp only [execPath, Option.some.injEq] at hev; subst hev; rfl
  | (pc, ins) :: rest, t, t', htbl, hev => by
    have hhead : K.code[pc]? = some ins := codeTable_getElem? htbl (by simp)
    have hrest : checkCodeTable K rest := by
      simp only [checkCodeTable, List.map_cons, List.cons.injEq] at htbl; exact htbl.2
    simp only [execPath] at hev
    split at hev
    · rename_i hpc
      cases h1 : execInstr A L g ins t with
      | none => simp [h1] at hev
      | some t1 =>
        simp only [h1, Option.bind_some] at hev
        simp only [List.length_cons, run, tauStep_of_execInstr hhead hpc h1, Option.bind_some]
        exact runPath_generic hrest hev
    · simp at hev

/-- **`At` soundness of `execPath`**. -/
theorem runPath_at {K : Kernel} {A : List Assumption} {L : Launch} {g endPc : Nat}
    {path : List (Nat × Instr)} {t t' : TState} {G : List (Nat × Value)}
    (htbl : checkCodeTable K path) (hev : execPath A L g path t = some t')
    (hAt : At t' endPc G) :
    ∃ t1, run K A L g path.length t = some t1 ∧ At t1 endPc G :=
  ⟨t', runPath_generic htbl hev, hAt⟩

/-- **Generalized `AtVector` soundness** (supports non-zero `sub`/`acc` for `tcLdWait`/vectors). -/
theorem runPath_atVec {K : Kernel} {A : List Assumption} {L : Launch} {g endPc sub1 : Nat}
    {acc1 : List Value} {path : List (Nat × Instr)} {t t' : TState} {G : List (Nat × Value)}
    (htbl : checkCodeTable K path) (hev : execPath A L g path t = some t')
    (hpc : t'.pc = endPc) (hsub : t'.sub = sub1) (hacc : t'.acc = acc1) (hf : t'.fault = none)
    (hG : Holds t'.regs G) :
    ∃ t1, run K A L g path.length t = some t1 ∧
      t1.pc = endPc ∧ t1.sub = sub1 ∧ t1.acc = acc1 ∧ t1.fault = none ∧ Holds t1.regs G :=
  ⟨t', runPath_generic htbl hev, hpc, hsub, hacc, hf, hG⟩

/-- **Compositional multi-path `ReflTransGen (Tau ...)`**: chain two verified paths without
concatenating their AST lists. -/
theorem runPath_comp {K : Kernel} {A : List Assumption} {L : Launch} {g : Nat}
    {p1 p2 : List (Nat × Instr)} {t0 t1 t2 : TState}
    (ht1 : checkCodeTable K p1) (h1 : execPath A L g p1 t0 = some t1)
    (ht2 : checkCodeTable K p2) (h2 : execPath A L g p2 t1 = some t2) :
    Relation.ReflTransGen (Tau K A L g) t0 t2 :=
  (run_rtg (runPath_generic ht1 h1)).trans (run_rtg (runPath_generic ht2 h2))

/-- **Footprint-scoped execution with automatic frame preservation**: evaluate `path` over ONLY
the read registers `init` (`toRegsOver init t.regs`), obtaining both `Holds t'.regs out` AND
automatic preservation `∀ r ∉ out.map Prod.fst, t'.regs r = t.regs r` without ever touching
the other 100+ live registers! -/
theorem runPath_footprint {K : Kernel} {A : List Assumption} {L : Launch} {g startPc endPc : Nat}
    {path : List (Nat × Instr)} {t : TState} {init out : List (Nat × Value)}
    {cf' : Option Bool} {sub' : Nat} {acc' : List Value}
    (htbl : checkCodeTable K path)
    (hpc : t.pc = startPc) (hf : t.fault = none) (hinit : Holds t.regs init)
    (hev : execPath A L g path ⟨startPc, toRegsOver init t.regs, t.cf, t.sub, t.acc, none⟩ =
      some ⟨endPc, toRegsOver out t.regs, cf', sub', acc', none⟩) :
    ∃ t', run K A L g path.length t = some t' ∧
      t'.pc = endPc ∧ t'.sub = sub' ∧ t'.acc = acc' ∧ t'.fault = none ∧
      t'.regs = toRegsOver out t.regs ∧
      (∀ r, r ∉ out.map Prod.fst → t'.regs r = t.regs r) := by
  have ht_eq : t = ⟨startPc, toRegsOver init t.regs, t.cf, t.sub, t.acc, none⟩ := by
    rcases t with ⟨pc, regs, cf, sub, acc, fault⟩
    simp only at hpc hf hinit
    subst hpc hf
    rw [toRegsOver_eq_of_holds hinit]
  have hrun := runPath_generic htbl (ht_eq.symm ▸ hev)
  exact ⟨_, hrun, rfl, rfl, rfl, rfl, rfl, fun r hr => toRegsOver_frame hr⟩

theorem runPath_pcs {K : Kernel} {A : List Assumption} {L : Launch} {g endPc : Nat}
    {pcs : List Nat} {t t' : TState} {G : List (Nat × Value)}
    (hev : execPath A L g (pathOfPcs K pcs) t = some t') (hAt : At t' endPc G) :
    ∃ t1, run K A L g (pathOfPcs K pcs).length t = some t1 ∧ At t1 endPc G :=
  runPath_at (checkCodeTable_pathOfPcs K pcs) hev hAt

theorem runPath_seg {K : Kernel} {A : List Assumption} {L : Launch} {g startPc endPc : Nat}
    {path : List (Nat × Instr)} {F G : List (Nat × Value)}
    (htbl : checkCodeTable K path)
    (heval : ∀ t, At t startPc F → ∃ t', execPath A L g path t = some t' ∧ At t' endPc G) :
    ∀ t, At t startPc F → ∃ t', run K A L g path.length t = some t' ∧ At t' endPc G := by
  intro t hAt; obtain ⟨t', hev, hG⟩ := heval t hAt; exact runPath_at htbl hev hG

theorem runPath_pcs_seg {K : Kernel} {A : List Assumption} {L : Launch} {g startPc endPc : Nat}
    {pcs : List Nat} {F G : List (Nat × Value)}
    (heval : ∀ t, At t startPc F →
      ∃ t', execPath A L g (pathOfPcs K pcs) t = some t' ∧ At t' endPc G) :
    ∀ t, At t startPc F →
      ∃ t', run K A L g (pathOfPcs K pcs).length t = some t' ∧ At t' endPc G :=
  runPath_seg (checkCodeTable_pathOfPcs K pcs) heval

theorem runPath_range_at {K : Kernel} {A : List Assumption} {L : Launch} {g lo n endPc : Nat}
    {t t' : TState} {G : List (Nat × Value)}
    (hev : execPath A L g (pathOfPcs K (List.range' lo n)) t = some t') (hAt : At t' endPc G) :
    ∃ t1, run K A L g (pathOfPcs K (List.range' lo n)).length t = some t1 ∧ At t1 endPc G :=
  runPath_pcs hev hAt

/-! ## 6. Fallible Abstract-Value Outcome Runner (`SymOutcomeRun`)

Handles straight-line local chains over abstract memory-loaded `Value`s where any step may either
succeed (`ok t'`) or fault (`ub f`), 100% instruction-general over `Core.execLocalA`. -/

/-- Outcome of stepping a local path on abstract values: reaches `ok t'` or faults with `ub f`. -/
inductive PathOutcome where
  | ok (t : TState)
  | ub (f : Fault)

/-- Step one local instruction, preserving both success and UB fault outcomes. -/
def execInstrOutcome (A : List Assumption) (L : Launch) (g : Nat) (ins : Instr) (t : TState) :
    Option PathOutcome :=
  match t.fault with
  | some f => some (.ub f)
  | none =>
    match guardHolds t ins.guard with
    | .error f => some (.ub f)
    | .ok false => some (.ok (skip t))
    | .ok true =>
      if ins.op.isLocal then
        match execLocalA A L g t ins.op with
        | .ok t' => some (.ok t')
        | .error f => some (.ub f)
      else none

/-- Step a local path on abstract values, short-circuiting on the first UB fault. -/
def execPathOutcome (A : List Assumption) (L : Launch) (g : Nat) :
    List (Nat × Instr) → TState → Option PathOutcome
  | [], t => some (.ok t)
  | (pc, ins) :: rest, t =>
    if t.pc = pc then
      match execInstrOutcome A L g ins t with
      | none => none
      | some (.ub f) => some (.ub f)
      | some (.ok t1) => execPathOutcome A L g rest t1
    else none

theorem out_of_execInstrOutcome_ub {K : Kernel} {A : List Assumption} {L : Launch} {g pc : Nat}
    {ins : Instr} {t : TState} {f : Fault}
    (hcode : K.code[pc]? = some ins) (hpc : t.pc = pc)
    (hev : execInstrOutcome A L g ins t = some (.ub f)) :
    out K A L g t = .ev (.ub f) := by
  unfold execInstrOutcome at hev; unfold out
  cases hf : t.fault with
  | some f0 =>
    simp only [hf, Option.some.injEq, PathOutcome.ub.injEq] at hev
    subst hev; rfl
  | none =>
    simp only [hf, hpc, hcode] at hev ⊢
    cases hg : guardHolds t ins.guard with
    | error f0 =>
      simp only [hg, Option.some.injEq, PathOutcome.ub.injEq] at hev
      subst hev; rfl
    | ok b =>
      cases b with
      | false => simp [hg] at hev
      | true =>
        simp only [hg] at hev ⊢
        cases hl : ins.op.isLocal with
        | false => simp [hl] at hev
        | true =>
          simp only [hl, ↓reduceIte] at hev ⊢
          cases hx : execLocalA A L g t ins.op with
          | ok _ => simp [hx] at hev
          | error f0 =>
            simp only [hx, Option.some.injEq, PathOutcome.ub.injEq] at hev
            subst hev; rfl

theorem tauStep_of_execInstrOutcome_ok {K : Kernel} {A : List Assumption} {L : Launch} {g pc : Nat}
    {ins : Instr} {t t1 : TState}
    (hcode : K.code[pc]? = some ins) (hpc : t.pc = pc)
    (hev : execInstrOutcome A L g ins t = some (.ok t1)) :
    tauStep K A L g t = some t1 := by
  unfold execInstrOutcome at hev; unfold tauStep out
  cases hf : t.fault with
  | some _ => simp [hf] at hev
  | none =>
    simp only [hf, hpc, hcode] at hev ⊢
    cases hg : guardHolds t ins.guard with
    | error _ => simp [hg] at hev
    | ok b =>
      cases b with
      | false => simp only [hg, Option.some.injEq, PathOutcome.ok.injEq] at hev; subst hev; rfl
      | true =>
        simp only [hg] at hev ⊢
        cases hl : ins.op.isLocal with
        | false => simp [hl] at hev
        | true =>
          simp only [hl, ↓reduceIte] at hev ⊢
          cases hx : execLocalA A L g t ins.op with
          | error _ => simp [hx] at hev
          | ok _ => simp only [hx, Option.some.injEq, PathOutcome.ok.injEq] at hev; subst hev; rfl

/-- **Soundness of `execPathOutcome`**: `.ok t'` yields `ReflTransGen (Tau ...) t t'`, while
`.ub f` yields `Machine.Dead` (reaching a `.ub f` event in finitely many local steps). -/
theorem runPathOutcome_sound {K : Kernel} {A : List Assumption} {L : Launch} {g : Nat} :
    ∀ {path : List (Nat × Instr)} {t : TState} {res : PathOutcome},
      checkCodeTable K path → execPathOutcome A L g path t = some res →
      match res with
      | .ok t' => Relation.ReflTransGen (Tau K A L g) t t'
      | .ub f => ∃ u, Relation.ReflTransGen (Tau K A L g) t u ∧ out K A L g u = .ev (.ub f)
  | [], t, res, _, hev => by
    simp only [execPathOutcome, Option.some.injEq] at hev; subst hev; exact .refl
  | (pc, ins) :: rest, t, res, htbl, hev => by
    have hhead : K.code[pc]? = some ins := codeTable_getElem? htbl (by simp)
    have hrest : checkCodeTable K rest := by
      simp only [checkCodeTable, List.map_cons, List.cons.injEq] at htbl; exact htbl.2
    simp only [execPathOutcome] at hev
    split at hev
    · rename_i hpc
      cases h1 : execInstrOutcome A L g ins t with
      | none => simp [h1] at hev
      | some o =>
        cases o with
        | ub f =>
          simp only [h1, Option.some.injEq] at hev; subst hev
          exact ⟨t, .refl, out_of_execInstrOutcome_ub hhead hpc h1⟩
        | ok t1 =>
          simp only [h1] at hev
          have htau : Tau K A L g t t1 := by
            have := tauStep_of_execInstrOutcome_ok hhead hpc h1
            unfold tauStep at this
            cases ho : out K A L g t with
            | tau u => simp only [ho, Option.some.injEq] at this; subst this; exact ho
            | ev _ => simp [ho] at this
          have ih := runPathOutcome_sound hrest hev
          cases res with
          | ok t' => exact .head htau ih
          | ub f =>
            obtain ⟨u, htu, hou⟩ := ih
            exact ⟨u, .head htau htu, hou⟩
    · simp at hev

/-- **Footprint-scoped `execPathOutcome`**: evaluate `execPathOutcome` over ONLY the read
registers `init` (`toRegsOver init t.regs`), handling both `.ok t'` and `.ub f` without touching
other live registers. -/
theorem runPathOutcome_footprint {K : Kernel} {A : List Assumption} {L : Launch}
    {g startPc : Nat} {path : List (Nat × Instr)} {t : TState} {init : List (Nat × Value)}
    {res : PathOutcome}
    (htbl : checkCodeTable K path)
    (hpc : t.pc = startPc) (hf : t.fault = none) (hinit : Holds t.regs init)
    (hev : execPathOutcome A L g path
        ⟨startPc, toRegsOver init t.regs, t.cf, t.sub, t.acc, none⟩ = some res) :
    match res with
    | .ok t' => Relation.ReflTransGen (Tau K A L g) t t'
    | .ub f => ∃ u, Relation.ReflTransGen (Tau K A L g) t u ∧ out K A L g u = .ev (.ub f) := by
  have ht_eq : t = ⟨startPc, toRegsOver init t.regs, t.cf, t.sub, t.acc, none⟩ := by
    rcases t with ⟨pc, regs, cf, sub, acc, fault⟩
    simp only at hpc hf hinit
    subst hpc hf
    rw [toRegsOver_eq_of_holds hinit]
  have h := runPathOutcome_sound htbl (ht_eq.symm ▸ hev)
  cases res <;> exact h

/-- Execute a contiguous list of unguarded local instructions using Core's `execLocalA`. -/
def execSlice (A : List Assumption) (L : Launch) (g : Nat) :
    List Instr → TState → Option TState
  | [], t => some t
  | ins :: rest, t =>
    match execLocalA A L g t ins.op with
    | .ok t1 =>
      if t1.pc = t.pc + 1 ∧ t1.fault = none then execSlice A L g rest t1 else none
    | .error _ => none

/-- **Instruction-general soundness of `execSlice`** via `checkCodeSlice` + `all` check. -/
theorem runSlice_generic {K : Kernel} {A : List Assumption} {L : Launch} {g : Nat} :
    ∀ {lo : Nat} {expected : List Instr} {t t' : TState},
      checkCodeSlice K lo expected →
      expected.all (fun ins => ins.guard.isNone && ins.op.isLocal) = true →
      t.pc = lo → t.fault = none → execSlice A L g expected t = some t' →
      run K A L g expected.length t = some t'
  | _, [], _, _, _, _, _, _, hev => by
    simp only [execSlice, Option.some.injEq] at hev; subst hev; rfl
  | lo, ins :: rest, t, t', hslice, hall, hpc, hf, hev => by
    have hhead : K.code[lo]? = some ins := by simpa using codeSlice_at hslice (i := 0) rfl
    have hrest : checkCodeSlice K (lo + 1) rest := by
      unfold checkCodeSlice; apply List.ext_getElem?; intro j
      by_cases hj : j < rest.length
      · rw [List.getElem?_take_of_lt hj, List.getElem?_drop,
          show lo + 1 + j = lo + (j + 1) by omega,
          codeSlice_getElem? hslice (i := j + 1) (by simp; omega)]
        simp [List.getElem?_eq_getElem hj]
      · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by omega)]
    simp only [List.all_cons, Bool.and_eq_true] at hall
    obtain ⟨⟨hguard, hloc⟩, hall_rest⟩ := hall
    obtain ⟨op, rfl⟩ : ∃ op, ins = ⟨none, op⟩ := by
      cases ins with
      | mk gd op => cases gd with | none => exact ⟨op, rfl⟩ | some _ => cases hguard
    simp only [execSlice] at hev
    cases hex : execLocalA A L g t op with
    | error _ => simp [hex] at hev
    | ok t1 =>
      simp only [hex] at hev
      split at hev
      · rename_i hstep
        have htau : tauStep K A L g t = some t1 := by
          simp only [tauStep, out, hf, hpc, hhead, guardHolds, hloc, ↓reduceIte, hex]; rfl
        simp only [List.length_cons, run, htau, Option.bind_some]
        exact runSlice_generic hrest hall_rest (by omega) hstep.2 hev
      · simp at hev

end

end PTX.V5.Cert
