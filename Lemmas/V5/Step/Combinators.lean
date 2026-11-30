-- SPDX-License-Identifier: Apache-2.0
module

public import Lemmas.V5.Machine
public import Lemmas.V5.Core.Tmpl
public import Lemmas.V5.Cert.UnrollCheck

@[expose] public section

/-! # One-shot `SiteMachine.StepAt` constructors (`Step.Combinators`)

Event-site builders for `PTX.V5.SiteMachine mode` that work uniformly for `mode = .inline` and
`mode = .deferred`: `StepAt` quantifies over the site's own `eventTmpl` in both modes, so a
template equation (`tmplOk`) or a `Fires` characterization is mode-independent, and the trailing
local path is discharged by one `checkCodeTable` certificate plus one `execPath` evaluation
(`runPath_generic`). Site families (`Fin N`, `UnrollSpec` rows) use the same builders under a
binder; `unroll_code` / `unroll_table` project one `checkUnrollCode` certificate per row.

* `Post`, `Lands`: post-event obligations (stop, trailing path, UB end) and their intro rules
  (`Post.lands`, `Post.here`, `Post.fault`, `Post.faultDeferred`, `Post.ite`).
* `stepAt_of_post`, `stepAt_of_event_path` (master), `stepAt_shape` (continuation shapes).
* `stepAt_next`, `stepAt_advance` (fixed continuation `PTX.next t`, via `tmplCont`).
* `stepAt_poll`, `stepAt_wait` (`mbarWait` / `elect` / `vote`: branch on `ok : Bool`).
* `stepAt_ite` (event whose trailing path meets a guarded `@p event`: fire or skip).
* `stepAt_write1`, `stepAt_writeVec` (`ld`, `shfl`, `clcQuery`, `tcLd`, `tcAlloc`).
* `stepAt_store`, `stepAt_vecStore`, `stepAt_tcSt`, `stepAt_tcStWait` (`st`, `tcgen05.st`).
* `stepAt_vecLoad` (multi-substep `ld.global[.nc].vN` with `t.sub` / `t.acc`).
* `stepAt_exit`, `stepAt_noCont` (`ret` / `exit` / UB sites). -/

namespace PTX.V5.Step

open PTX PTX.V5 PTX.V5.Core PTX.V5.Cert

noncomputable section

variable {mode : SafetyMode} {K : Kernel} {A : List Assumption} {L : Launch} {g : Nat}
  {C : SiteMachine mode K A L g} {d d' : C.D} {e : Event} {u : TState} {ins : Instr}
  {path : List (Nat × Instr)}

/-! ## 1. Code tables and site families -/

theorem checkCodeTable_append {p1 p2 : List (Nat × Instr)} (h1 : checkCodeTable K p1)
    (h2 : checkCodeTable K p2) : checkCodeTable K (p1 ++ p2) := by
  unfold checkCodeTable at *
  rw [List.map_append, List.map_append, h1, h2]

theorem checkCodeTable_cons {pc : Nat} (hc : K.code[pc]? = some ins) (h : checkCodeTable K path) :
    checkCodeTable K ((pc, ins) :: path) := by
  unfold checkCodeTable at *
  simp only [List.map_cons, hc, h]

theorem checkCodeTable_nil : checkCodeTable K [] := rfl

/-- The code at a site of row `r` of an unrolled family. -/
theorem unroll_code {Row : Type} {spec : UnrollSpec Row} (h : checkUnrollCode K spec) {r : Row}
    (hr : r ∈ spec.rows) {pc : Nat} (hm : (pc, ins) ∈ spec.tmpl r) : K.code[pc]? = some ins :=
  codeTable_getElem? (checkUnrollCode_row h hr) hm

/-- The code table of row `r` of an unrolled family, as a trailing path certificate. -/
theorem unroll_table {Row : Type} {spec : UnrollSpec Row} (h : checkUnrollCode K spec) {r : Row}
    (hr : r ∈ spec.rows) : checkCodeTable K (spec.tmpl r) :=
  checkUnrollCode_row h hr

/-! ## 2. Post-event obligations -/

/-- From `u`, the trailing `path` reaches a concrete state of `d'`. -/
def Lands (C : SiteMachine mode K A L g) (path : List (Nat × Instr)) (d' : C.D) (u : TState) :
    Prop :=
  ∃ t', execPath A L g path u = some t' ∧ C.AtD d' t' ∧ C.inv d'

/-- What must hold after site `d` fires `e` and continues at `u`: the machine stops following,
a certified trailing path reaches a `Good` state of the successor, or `u` runs into UB. -/
def Post (C : SiteMachine mode K A L g) (d : C.D) (e : Event) (u : TState) : Prop :=
  C.next d e = some none ∨
  (∃ d' path t', C.next d e = some (some d') ∧ checkCodeTable K path ∧
    execPath A L g path u = some t' ∧ C.Good (some d') t') ∨
  (C.next d e = none ∧ UbEnd K A L g u)

theorem Post.stop (h : C.next d e = some none) : Post C d e u := .inl h

theorem Post.good {t' : TState} (hn : C.next d e = some (some d')) (ht : checkCodeTable K path)
    (hx : execPath A L g path u = some t') (hg : C.Good (some d') t') : Post C d e u :=
  .inr (.inl ⟨d', path, t', hn, ht, hx, hg⟩)

theorem Post.lands (hn : C.next d e = some (some d')) (ht : checkCodeTable K path)
    (hl : Lands C path d' u) : Post C d e u := by
  obtain ⟨t', hx, ha, hi⟩ := hl
  exact .good hn ht hx (SiteMachine.good_of_atD ha hi)

theorem Post.here (hn : C.next d e = some (some d')) (ha : C.AtD d' u) (hi : C.inv d') :
    Post C d e u :=
  .lands (path := []) hn checkCodeTable_nil ⟨u, rfl, ha, hi⟩

theorem Post.dead (hn : C.next d e = none) (hd : UbEnd K A L g u) : Post C d e u :=
  .inr (.inr ⟨hn, hd⟩)

theorem out_fault {t : TState} {f : Fault} (hf : t.fault = some f) :
    out K A L g t = .ev (.ub f) := by
  simp [out, hf]

/-- A faulted continuation of an unfollowed event is a UB end. -/
theorem Post.fault {f : Fault} (hn : C.next d e = none) (hf : u.fault = some f) : Post C d e u :=
  .dead hn ⟨u, f, .refl, out_fault hf⟩

/-- In `.deferred` mode a faulted continuation is `Good` for any followed successor. -/
theorem Post.faultDeferred {C : SiteMachine .deferred K A L g} {d d' : C.D} {f : Fault}
    (hn : C.next d e = some (some d')) (hf : u.fault = some f) : Post C d e u :=
  .good (path := []) hn checkCodeTable_nil rfl (.inr ⟨f, out_fault hf⟩)

/-- A trailing path meets a guarded `@p op` at `gpc` whose predicate value `b` is known: if the
guard holds the machine resumes at the guarded site `dT`; otherwise the instruction is skipped
locally (`execInstr_guarded_false`) and the path continues with `rest` to `dF`. -/
theorem Post.ite {gpc p : Nat} {neg b : Bool} {gop : Op} {pre rest : List (Nat × Instr)}
    {t1 : TState} {dT dF : C.D}
    (hgc : K.code[gpc]? = some ⟨some (p, neg), gop⟩) (hpre : checkCodeTable K pre)
    (hrest : checkCodeTable K rest) (hx : execPath A L g pre u = some t1) (hpc : t1.pc = gpc)
    (hf : t1.fault = none) (hr : t1.regs p = some (.pred b))
    (hT : (b != neg) = true → C.next d e = some (some dT) ∧ C.AtD dT t1 ∧ C.inv dT)
    (hF : (b != neg) = false → C.next d e = some (some dF) ∧ Lands C rest dF (skip t1)) :
    Post C d e u := by
  cases hb : (b != neg)
  · obtain ⟨hn, t2, hx2, ha, hi⟩ := hF hb
    refine .lands (path := pre ++ (gpc, ⟨some (p, neg), gop⟩) :: rest) hn
      (checkCodeTable_append hpre (checkCodeTable_cons hgc hrest)) ⟨t2, ?_, ha, hi⟩
    rw [execPath_append, hx, Option.bind_some,
      execPath_cons_some hpc (execInstr_guarded_false hf hr hb), hx2]
  · obtain ⟨hn, ha, hi⟩ := hT hb
    exact .lands hn hpre ⟨t1, hx, ha, hi⟩

/-! ## 3. Master combinators -/

/-- **Master combinator**: a non-local site whose every continuing firing satisfies `Post`. -/
theorem stepAt_of_post (hcode : K.code[C.pc d]? = some ins) (hloc : ins.op.isLocal = false)
    (hguard : C.guardOk d ins.guard)
    (hpost : ∀ {t e u}, C.AtD d t → C.inv d →
      Fires (C.pc d) (eventTmpl A L g t ins.op) e (some u) → Post C d e u) :
    C.StepAt d where
  site := fun _ => ⟨ins, hcode, hloc, hguard⟩
  step := by
    intro t e u ins' ha hi hc hf
    obtain rfl : ins' = ins := Option.some.inj (hc.symm.trans hcode)
    rcases hpost ha hi hf with hn | ⟨d', path, t', hn, ht, hx, hg⟩ | hd
    · exact .inl (.inl hn)
    · exact .inl (.inr ⟨d', t', hn, run_rtg (runPath_generic ht hx), hg⟩)
    · exact .inr hd

/-- **Master combinator, template-first**: `tmplOk` fixes the site's template to `M t` (both
modes), and every continuing firing of `M t` satisfies `Post`. -/
theorem stepAt_of_event_path {M : TState → Tmpl} (hcode : K.code[C.pc d]? = some ins)
    (hloc : ins.op.isLocal = false) (hguard : C.guardOk d ins.guard)
    (htmpl : ∀ {t}, C.AtD d t → C.inv d → eventTmpl A L g t ins.op = M t)
    (hpost : ∀ {t e u}, C.AtD d t → C.inv d → Fires (C.pc d) (M t) e (some u) →
      Post C d e u) :
    C.StepAt d :=
  stepAt_of_post hcode hloc hguard fun ha hi hf => hpost ha hi (htmpl ha hi ▸ hf)

/-- Continuation-shape combinator: every continuing firing lands at `post t x` for a witness `x`
with side facts `P t e x`. -/
theorem stepAt_shape {ι : Type} {post : TState → ι → TState}
    {P : TState → Event → ι → Prop}
    (hcode : K.code[C.pc d]? = some ins) (hloc : ins.op.isLocal = false)
    (hguard : C.guardOk d ins.guard)
    (hfire : ∀ {t e u}, C.AtD d t → C.inv d →
      Fires (C.pc d) (eventTmpl A L g t ins.op) e (some u) → ∃ x, P t e x ∧ u = post t x)
    (hpost : ∀ {t e x}, C.AtD d t → C.inv d → P t e x →
      Fires (C.pc d) (eventTmpl A L g t ins.op) e (some (post t x)) → Post C d e (post t x)) :
    C.StepAt d :=
  stepAt_of_post hcode hloc hguard fun ha hi hf => by
    obtain ⟨x, hp, rfl⟩ := hfire ha hi hf
    exact hpost ha hi hp hf

/-! ## 4. Advancing sites (`u = PTX.next t`) -/

/-- The fixed continuation of a template that returns no value. -/
def tmplCont : Tmpl → Option TState
  | .setMaxReg _ _ t | .warpBar _ t | .write _ _ t | .bar _ t _ _ | .cluster _ t
  | .clcQuery _ _ t | .clcIssue _ _ t | .tensorIssue _ _ t | .tensorStore _ _ t | .bulkCommit t
  | .bulkWait _ _ t | .mbInit _ _ t | .mbInval _ t | .fence _ _ t | .fenceProxy _ _ t
  | .fenceMbarInit t | .arrive _ _ t _ _ _ | .copy _ t | .bulkPrefetch _ t | .asyncCommit t
  | .asyncWait _ t | .asyncArrive _ _ t | .tc _ t | .tcAllocStore _ t
  | .tensorPrefetch _ _ t => some t
  | _ => none

theorem fires_cont {pc : Nat} {m : Tmpl} {v : TState} (hm : tmplCont m = some v)
    (hf : Fires pc m e (some u)) : u = v := by
  cases m <;> simp only [tmplCont, reduceCtorEq, Option.some.injEq] at hm <;>
    simp only [Fires] at hf <;> subst hm
  all_goals first
    | exact Option.some.inj hf.2
    | (obtain ⟨_, _, _, hu⟩ := hf; exact Option.some.inj hu)
    | (obtain ⟨_, _, hu⟩ := hf; exact Option.some.inj hu)

/-- Site whose continuing firings land at `PTX.next t`, then run `path` to `d'`. -/
theorem stepAt_next (hcode : K.code[C.pc d]? = some ins) (hloc : ins.op.isLocal = false)
    (hguard : C.guardOk d ins.guard) (htbl : checkCodeTable K path)
    (hfire : ∀ {t e u}, C.AtD d t → C.inv d →
      Fires (C.pc d) (eventTmpl A L g t ins.op) e (some u) → u = PTX.next t)
    (hstep : ∀ {t e}, C.AtD d t → C.inv d →
      Fires (C.pc d) (eventTmpl A L g t ins.op) e (some (PTX.next t)) →
      C.next d e = some (some d') ∧ Lands C path d' (PTX.next t)) :
    C.StepAt d :=
  stepAt_shape (post := fun t (_ : Unit) => PTX.next t) (P := fun _ _ _ => True) hcode hloc
    hguard (fun ha hi hf => ⟨(), trivial, hfire ha hi hf⟩)
    (fun ha hi _ hf => (hstep ha hi hf).elim fun hn hl => .lands hn htbl hl)

/-- **Advancing site** (`mbarArrive`, `barSync[N]`, `barArrive`, `cpTensor[Store]`, `cpAsync*`,
`bulkCommit`, `bulkWait`, `tcMma`, `tcCommit`, `tcWait*`, `tcCp`, `tcFence*`, `clcTryCancel`,
`fence`, `tcDealloc`, `tcRelinquish`, `setMaxReg`): the template's fixed continuation is
`PTX.next t`; one trailing `path` reaches `d'`. -/
theorem stepAt_advance (hcode : K.code[C.pc d]? = some ins) (hloc : ins.op.isLocal = false)
    (hguard : C.guardOk d ins.guard) (htbl : checkCodeTable K path)
    (hadv : ∀ {t}, C.AtD d t → C.inv d →
      tmplCont (eventTmpl A L g t ins.op) = some (PTX.next t))
    (hstep : ∀ {t e}, C.AtD d t → C.inv d →
      Fires (C.pc d) (eventTmpl A L g t ins.op) e (some (PTX.next t)) →
      C.next d e = some (some d') ∧ Lands C path d' (PTX.next t)) :
    C.StepAt d :=
  stepAt_next hcode hloc hguard htbl (fun ha hi hf => fires_cont (hadv ha hi) hf) hstep

/-! ## 5. Polls (`mbarWait`, `elect`, `vote`) -/

/-- **Poll site**: a firing writes `ok : Bool` (continuation `post t ok`); `ok = true` runs
`pathOk` to `dOk`, `ok = false` runs `pathFail` to `dFail`. -/
theorem stepAt_poll {post : TState → Bool → TState} {dOk dFail : C.D}
    {pathOk pathFail : List (Nat × Instr)}
    (hcode : K.code[C.pc d]? = some ins) (hloc : ins.op.isLocal = false)
    (hguard : C.guardOk d ins.guard)
    (htOk : checkCodeTable K pathOk) (htFail : checkCodeTable K pathFail)
    (hfire : ∀ {t e u}, C.AtD d t → C.inv d →
      Fires (C.pc d) (eventTmpl A L g t ins.op) e (some u) →
      ∃ ok, C.next d e = some (some (cond ok dOk dFail)) ∧ u = post t ok)
    (hOk : ∀ {t}, C.AtD d t → C.inv d → Lands C pathOk dOk (post t true))
    (hFail : ∀ {t}, C.AtD d t → C.inv d → Lands C pathFail dFail (post t false)) :
    C.StepAt d :=
  stepAt_shape (P := fun _ e ok => C.next d e = some (some (cond ok dOk dFail))) hcode hloc
    hguard hfire fun {_ _ ok} ha hi hn _ => by
      cases ok
      · exact .lands hn htFail (hFail ha hi)
      · exact .lands hn htOk (hOk ha hi)

/-- **`mbarrier.try_wait` site**: template-first poll writing predicate register `p`. -/
theorem stepAt_wait {p : Nat} {dOk dFail : C.D} {pathOk pathFail : List (Nat × Instr)}
    (hcode : K.code[C.pc d]? = some ins) (hloc : ins.op.isLocal = false)
    (hguard : C.guardOk d ins.guard)
    (htOk : checkCodeTable K pathOk) (htFail : checkCodeTable K pathFail)
    (htmpl : ∀ {t}, C.AtD d t → C.inv d → ∃ m q acq sc,
      eventTmpl A L g t ins.op = .wait m q (fun ok => PTX.next (setReg t p (.pred ok))) acq sc)
    (hnext : ∀ {t m q ok acq sc}, C.AtD d t → C.inv d →
      eventTmpl A L g t ins.op = .wait m q (fun ok => PTX.next (setReg t p (.pred ok))) acq sc →
      C.next d ⟨C.pc d, .wait m q ok acq sc⟩ = some (some (cond ok dOk dFail)))
    (hOk : ∀ {t}, C.AtD d t → C.inv d →
      Lands C pathOk dOk (PTX.next (setReg t p (.pred true))))
    (hFail : ∀ {t}, C.AtD d t → C.inv d →
      Lands C pathFail dFail (PTX.next (setReg t p (.pred false)))) :
    C.StepAt d :=
  stepAt_poll (post := fun t ok => PTX.next (setReg t p (.pred ok))) hcode hloc hguard htOk
    htFail (fun ha hi hf => by
      obtain ⟨m, q, acq, sc, htm⟩ := htmpl ha hi
      rw [htm] at hf
      obtain ⟨ok, rfl, hu⟩ := hf
      exact ⟨ok, hnext ha hi htm, Option.some.inj hu⟩) hOk hFail

/-! ## 6. Guarded event in the trailing path (`@p event`) -/

/-- **Guarded-event combinator**: after `d` fires (landing at `PTX.next t`), the trailing path
`pre` reaches a guarded `@p op` at `gpc` with known predicate value `b`. If the guard holds the
machine resumes at the guarded event site `dT` (closed by any combinator, its guard now true);
otherwise the instruction is a local skip and `rest` continues to `dF`. -/
theorem stepAt_ite {gpc p : Nat} {neg : Bool} {gop : Op} {pre rest : List (Nat × Instr)}
    {dT dF : C.D} (hcode : K.code[C.pc d]? = some ins) (hloc : ins.op.isLocal = false)
    (hguard : C.guardOk d ins.guard) (hgc : K.code[gpc]? = some ⟨some (p, neg), gop⟩)
    (hpre : checkCodeTable K pre) (hrest : checkCodeTable K rest)
    (hfire : ∀ {t e u}, C.AtD d t → C.inv d →
      Fires (C.pc d) (eventTmpl A L g t ins.op) e (some u) → u = PTX.next t)
    (hstep : ∀ {t e}, C.AtD d t → C.inv d →
      Fires (C.pc d) (eventTmpl A L g t ins.op) e (some (PTX.next t)) →
      ∃ t1 b, execPath A L g pre (PTX.next t) = some t1 ∧ t1.pc = gpc ∧ t1.fault = none ∧
        t1.regs p = some (.pred b) ∧
        ((b != neg) = true → C.next d e = some (some dT) ∧ C.AtD dT t1 ∧ C.inv dT) ∧
        ((b != neg) = false → C.next d e = some (some dF) ∧ Lands C rest dF (skip t1))) :
    C.StepAt d :=
  stepAt_of_post hcode hloc hguard fun ha hi hf => by
    obtain rfl := hfire ha hi hf
    obtain ⟨t1, b, hx, hpc, hf1, hr, hT, hF⟩ := hstep ha hi hf
    exact .ite hgc hpre hrest hx hpc hf1 hr hT hF

/-! ## 7. Value-returning sites (`ld`, `shfl`, `clcQuery`, `tcLd`, `tcAlloc`) -/

theorem setRegs_next (t : TState) :
    ∀ (rs : List Nat) (vs : List Value), setRegs (PTX.next t) rs vs = PTX.next (setRegs t rs vs)
  | [], _ => rfl
  | _ :: _, [] => rfl
  | r :: rs, v :: vs => setRegs_next (setReg t r v) rs vs

theorem setRegs_single (t : TState) (r : Nat) (v : Value) : setRegs t [r] [v] = setReg t r v :=
  rfl

/-- **Vector-write site**: a firing writes values `vs` (`vs.length = rs.length`) to `rs` and
advances; one trailing `path` reaches `d'`. -/
theorem stepAt_writeVec {rs : List Nat} (hcode : K.code[C.pc d]? = some ins)
    (hloc : ins.op.isLocal = false) (hguard : C.guardOk d ins.guard)
    (htbl : checkCodeTable K path)
    (hfire : ∀ {t e u}, C.AtD d t → C.inv d →
      Fires (C.pc d) (eventTmpl A L g t ins.op) e (some u) →
      ∃ vs, vs.length = rs.length ∧ u = setRegs (PTX.next t) rs vs)
    (hstep : ∀ {t e vs}, C.AtD d t → C.inv d → vs.length = rs.length →
      Fires (C.pc d) (eventTmpl A L g t ins.op) e (some (setRegs (PTX.next t) rs vs)) →
      C.next d e = some (some d') ∧ Lands C path d' (setRegs (PTX.next t) rs vs)) :
    C.StepAt d :=
  stepAt_shape (P := fun _ _ (vs : List Value) => vs.length = rs.length) hcode hloc hguard hfire
    fun ha hi hl hf => (hstep ha hi hl hf).elim fun hn hl => .lands hn htbl hl

/-- **Scalar-write site**: a firing writes one value `v` to `r` and advances. -/
theorem stepAt_write1 {r : Nat} (hcode : K.code[C.pc d]? = some ins)
    (hloc : ins.op.isLocal = false) (hguard : C.guardOk d ins.guard)
    (htbl : checkCodeTable K path)
    (hfire : ∀ {t e u}, C.AtD d t → C.inv d →
      Fires (C.pc d) (eventTmpl A L g t ins.op) e (some u) → ∃ v, u = setReg (PTX.next t) r v)
    (hstep : ∀ {t e v}, C.AtD d t → C.inv d →
      Fires (C.pc d) (eventTmpl A L g t ins.op) e (some (setReg (PTX.next t) r v)) →
      C.next d e = some (some d') ∧ Lands C path d' (setReg (PTX.next t) r v)) :
    C.StepAt d :=
  stepAt_shape (P := fun _ _ _ => True) hcode hloc hguard
    (fun ha hi hf => (hfire ha hi hf).elim fun v hu => ⟨v, trivial, hu⟩)
    fun ha hi _ hf => (hstep ha hi hf).elim fun hn hl => .lands hn htbl hl

/-! ## 8. Stores (`st`, `st.v4`, `tcgen05.st`) -/

/-- **Vector store site** (`st.global.v4`, `st.shared.v4`): sub-step `t.sub` writes element
`t.sub`; a middle element resumes at `dMid` (same pc, `sub + 1`), the last one advances and runs
`path` to `d'`. -/
theorem stepAt_vecStore {gd : Option (Nat × Bool)} {m : MemAccess} {dMid : C.D}
    (hcode : K.code[C.pc d]? = some ⟨gd, .mem m⟩) (hk : m.kind = .store)
    (hloc : (Op.mem m).isLocal = false) (hguard : C.guardOk d gd)
    (htbl : checkCodeTable K path)
    (hmid : ∀ {t e}, C.AtD d t → C.inv d → t.sub + 1 < m.srcs.length →
      Fires (C.pc d) (eventTmpl A L g t (.mem m)) e (some { t with sub := t.sub + 1 }) →
      C.next d e = some (some dMid) ∧ C.AtD dMid { t with sub := t.sub + 1 } ∧ C.inv dMid)
    (hlast : ∀ {t e}, C.AtD d t → C.inv d → ¬ t.sub + 1 < m.srcs.length →
      Fires (C.pc d) (eventTmpl A L g t (.mem m)) e (some { t with pc := t.pc + 1, sub := 0 }) →
      C.next d e = some (some d') ∧ Lands C path d' { t with pc := t.pc + 1, sub := 0 }) :
    C.StepAt d :=
  stepAt_of_post (ins := ⟨gd, .mem m⟩) hcode hloc hguard fun {t _ _} ha hi hf => by
    obtain ⟨_, _, -, rfl⟩ := fires_st hk hf
    unfold afterStore at hf ⊢
    split <;> rename_i hs
    · obtain ⟨hn, ha', hi'⟩ := hmid ha hi hs (by simpa [hs] using hf)
      exact .here hn ha' hi'
    · obtain ⟨hn, hl⟩ := hlast ha hi hs (by simpa [hs] using hf)
      exact .lands hn htbl hl

/-- **Scalar store site** (`st.global`, `st.shared`, `st.local`): one source, advances. -/
theorem stepAt_store {gd : Option (Nat × Bool)} {m : MemAccess}
    (hcode : K.code[C.pc d]? = some ⟨gd, .mem m⟩) (hk : m.kind = .store)
    (hlen : m.srcs.length = 1) (hloc : (Op.mem m).isLocal = false) (hguard : C.guardOk d gd)
    (htbl : checkCodeTable K path)
    (hstep : ∀ {t e}, C.AtD d t → C.inv d →
      Fires (C.pc d) (eventTmpl A L g t (.mem m)) e (some { t with pc := t.pc + 1, sub := 0 }) →
      C.next d e = some (some d') ∧ Lands C path d' { t with pc := t.pc + 1, sub := 0 }) :
    C.StepAt d :=
  stepAt_vecStore (dMid := d) hcode hk hloc hguard htbl
    (fun _ _ hs => absurd hs (by omega)) fun ha hi _ hf => hstep ha hi hf

/-- **`tcgen05.st` site** (no `tcStWaitLd` assumption at the site): advances. -/
theorem stepAt_tcSt {gd : Option (Nat × Bool)} {ta : Nat} {ss : List Opnd} {sh : TcShape}
    (hcode : K.code[C.pc d]? = some ⟨gd, .tcSt ta ss sh⟩) (hguard : C.guardOk d gd)
    (htbl : checkCodeTable K path)
    (hw : ∀ {t}, C.AtD d t → C.inv d → A.any (·.tcStWaitLd t.pc) = false)
    (hstep : ∀ {t e}, C.AtD d t → C.inv d →
      Fires (C.pc d) (eventTmpl A L g t (.tcSt ta ss sh)) e (some (PTX.next t)) →
      C.next d e = some (some d') ∧ Lands C path d' (PTX.next t)) :
    C.StepAt d :=
  stepAt_next (ins := ⟨gd, .tcSt ta ss sh⟩) hcode rfl hguard htbl
    (fun ha hi hf => (fires_tcSt hf (hw ha hi)).elim fun _ h => h.elim fun _ h => h.2) hstep

/-- **`tcgen05.st` site with a `tcStWaitLd` load wait**: sub-step 0 issues `wait::ld` and resumes
at `dSt` (same pc, `sub = 1`); a non-zero sub-step stores and advances to `PTX.next` of the
state with `sub := 0`, then runs `path` to `d'`. -/
theorem stepAt_tcStWait {gd : Option (Nat × Bool)} {ta : Nat} {ss : List Opnd} {sh : TcShape}
    {dSt : C.D} (hcode : K.code[C.pc d]? = some ⟨gd, .tcSt ta ss sh⟩) (hguard : C.guardOk d gd)
    (htbl : checkCodeTable K path) (hb : L.block % 32 = 0)
    (hw : ∀ {t}, C.AtD d t → C.inv d → A.any (·.tcStWaitLd t.pc) = true)
    (hwait : ∀ {t e}, C.AtD d t → C.inv d → t.sub = 0 → e = ⟨C.pc d, .tc .waitLd⟩ →
      C.next d e = some (some dSt) ∧ C.AtD dSt { t with sub := 1 } ∧ C.inv dSt)
    (hstep : ∀ {t e}, C.AtD d t → C.inv d → t.sub ≠ 0 →
      Fires (C.pc d) (eventTmpl A L g t (.tcSt ta ss sh)) e
        (some (PTX.next { t with sub := 0 })) →
      C.next d e = some (some d') ∧ Lands C path d' (PTX.next { t with sub := 0 })) :
    C.StepAt d :=
  stepAt_of_post (ins := ⟨gd, .tcSt ta ss sh⟩) hcode rfl hguard fun {t e u} ha hi hf => by
    by_cases hs : t.sub = 0
    · have hf' := hf
      rw [eventTmpl_tcSt_wait (hw ha hi) hs hb] at hf'
      obtain ⟨he, hu⟩ := hf'
      cases Option.some.inj hu
      obtain ⟨hn, ha', hi'⟩ := hwait ha hi hs he
      exact .here hn ha' hi'
    · have hf' := hf
      rw [eventTmpl_tcSt_afterWait (hw ha hi) hs] at hf'
      have h0 : Fires (C.pc d) (eventTmpl [] L g { t with sub := 0 } (.tcSt ta ss sh)) e
          (some u) := by
        rwa [eventTmpl_tcSt_noWait rfl]
      obtain ⟨_, _, -, rfl⟩ := fires_tcSt h0 rfl
      obtain ⟨hn, hl⟩ := hstep ha hi hs hf
      exact .lands hn htbl hl

/-! ## Tensor memory sub-steps -/

/-- A hooked load writes the registers and leaves the thread at sub-step 1 of the same pc. -/
theorem stepAt_tcLdLoad {gd : Option (Nat × Bool)} {ds : List Nat} {ta : Nat} {sh : TcShape}
    (hcode : K.code[C.pc d]? = some ⟨gd, .tcLd ds ta sh none⟩) (hguard : C.guardOk d gd)
    (hsh : ∀ s, sh ≠ .packed16 s)
    (hload : ∀ {t}, C.AtD d t → C.inv d →
      A.any (·.tcLdWait t.pc) = true ∧ t.sub = 0 ∧
      ∃ a, t.regs ta = some (b32 a) ∧ a < 2 ^ 32)
    (hstep : ∀ {t a vals}, C.AtD d t → C.inv d → t.regs ta = some (b32 a) →
      vals.length = ds.length → Post C d ⟨C.pc d, .tc (.ld a vals sh)⟩
        { setRegs (PTX.next t) ds vals with pc := t.pc, sub := 1 }) :
    C.StepAt d :=
  stepAt_of_post (ins := ⟨gd, .tcLd ds ta sh none⟩) hcode rfl hguard fun ha hi hf => by
    obtain ⟨hw, hsub, a, hr, haddr⟩ := hload ha hi
    obtain ⟨vals, hlen, rfl, rfl⟩ := fires_tcLd_load hsh hw hsub hr haddr hf
    exact hstep ha hi hr hlen

/-- The wait of a hooked load advances and clears the sub-step. -/
theorem stepAt_tcLdWait {gd : Option (Nat × Bool)} {ds : List Nat} {ta : Nat} {sh : TcShape}
    {red : Option TcLdRed} (hcode : K.code[C.pc d]? = some ⟨gd, .tcLd ds ta sh red⟩)
    (hguard : C.guardOk d gd)
    (hwait : ∀ {t}, C.AtD d t → C.inv d → A.any (·.tcLdWait t.pc) = true ∧ t.sub ≠ 0)
    (hstep : ∀ {t}, C.AtD d t → C.inv d →
      Post C d ⟨C.pc d, .tc .waitLd⟩ { PTX.next t with sub := 0 }) :
    C.StepAt d :=
  stepAt_of_post (ins := ⟨gd, .tcLd ds ta sh red⟩) hcode rfl hguard fun ha hi hf => by
    obtain ⟨hw, hsub⟩ := hwait ha hi
    obtain ⟨rfl, rfl⟩ := fires_tcLd_wait hw hsub hf
    exact hstep ha hi

/-- The store of a hooked `tcgen05.st` advances and clears the sub-step. -/
theorem stepAt_tcStStore {gd : Option (Nat × Bool)} {ta : Nat} {ss : List Opnd} {sh : TcShape}
    (hcode : K.code[C.pc d]? = some ⟨gd, .tcSt ta ss sh⟩) (hguard : C.guardOk d gd)
    (hstore : ∀ {t}, C.AtD d t → C.inv d → A.any (·.tcStWaitLd t.pc) = true ∧ t.sub ≠ 0)
    (hstep : ∀ {t a vals}, C.AtD d t → C.inv d →
      Fires (C.pc d) (eventTmpl A L g t (.tcSt ta ss sh)) ⟨C.pc d, .tc (.st a vals sh)⟩
        (some { PTX.next t with sub := 0 }) →
      Post C d ⟨C.pc d, .tc (.st a vals sh)⟩ { PTX.next t with sub := 0 }) :
    C.StepAt d :=
  stepAt_of_post (ins := ⟨gd, .tcSt ta ss sh⟩) hcode rfl hguard fun {t e u} ha hi hf => by
    obtain ⟨hw, hsub⟩ := hstore ha hi
    have hf' : Fires (C.pc d) (eventTmpl [] L g { t with sub := 0 } (.tcSt ta ss sh)) e
        (some u) := by
      rwa [eventTmpl_tcSt_noWait rfl, ← eventTmpl_tcSt_afterWait hw hsub]
    obtain ⟨_, _, rfl, rfl⟩ := fires_tcSt hf' rfl
    exact hstep (t := t) ha hi hf

/-- Allocation request. Lane zero stays at the instruction to publish the allocated column. -/
theorem stepAt_tcAlloc {gd : Option (Nat × Bool)} {group : CtaGroup} {base : Nat} {off : Int}
    {nc : Opnd} (hcode : K.code[C.pc d]? = some ⟨gd, .tcAlloc group base off nc⟩)
    (hguard : C.guardOk d gd)
    (htmpl : ∀ {t}, C.AtD d t → C.inv d → ∃ dst cols,
      eventTmpl A L g t (.tcAlloc group base off nc) =
        .tc (.resource group (some dst) (.alloc cols))
          (if laneOf L g = 0 then { t with sub := 1 } else PTX.next t))
    (hstep : ∀ {t dst cols}, C.AtD d t → C.inv d →
      Fires (C.pc d) (eventTmpl A L g t (.tcAlloc group base off nc))
        ⟨C.pc d, .tc (.resource group (some dst) (.alloc cols))⟩
        (some (if laneOf L g = 0 then { t with sub := 1 } else PTX.next t)) →
      Post C d ⟨C.pc d, .tc (.resource group (some dst) (.alloc cols))⟩
        (if laneOf L g = 0 then { t with sub := 1 } else PTX.next t)) :
    C.StepAt d :=
  stepAt_of_post (ins := ⟨gd, .tcAlloc group base off nc⟩) hcode rfl hguard fun ha hi hf => by
    obtain ⟨dst, cols, ht⟩ := htmpl ha hi
    have hf' := ht ▸ hf
    obtain ⟨rfl, hu⟩ := hf'
    cases Option.some.inj hu
    exact hstep ha hi hf

/-- The allocation result is published as a shared write of a 16-bit column in a 32-bit slot. -/
theorem stepAt_tcAllocStore {gd : Option (Nat × Bool)} {group : CtaGroup} {base : Nat} {off : Int}
    {nc : Opnd} (hcode : K.code[C.pc d]? = some ⟨gd, .tcAlloc group base off nc⟩)
    (hguard : C.guardOk d gd)
    (htmpl : ∀ {t}, C.AtD d t → C.inv d → ∃ dst,
      eventTmpl A L g t (.tcAlloc group base off nc) =
        .tcAllocStore dst { PTX.next t with sub := 0 })
    (hstep : ∀ {t dst col}, C.AtD d t → C.inv d → col < 2 ^ 16 →
      Fires (C.pc d) (eventTmpl A L g t (.tcAlloc group base off nc))
        ⟨C.pc d, .wr { loc := dst, size := 4 } (b32 col).toBytes⟩
        (some { PTX.next t with sub := 0 }) →
      Post C d ⟨C.pc d, .wr { loc := dst, size := 4 } (b32 col).toBytes⟩
        { PTX.next t with sub := 0 }) :
    C.StepAt d :=
  stepAt_of_post (ins := ⟨gd, .tcAlloc group base off nc⟩) hcode rfl hguard fun ha hi hf => by
    obtain ⟨dst, ht⟩ := htmpl ha hi
    have hf' := ht ▸ hf
    obtain ⟨col, hcol, rfl, hu⟩ := hf'
    cases Option.some.inj hu
    exact hstep ha hi hcol hf

/-- Election exposes both its dynamic instance and the elected lane to the postcondition. -/
theorem stepAt_elect_leader {post : TState → Nat → TState}
    (hcode : K.code[C.pc d]? = some ins) (hloc : ins.op.isLocal = false)
    (hguard : C.guardOk d ins.guard)
    (htmpl : ∀ {t}, C.AtD d t → C.inv d →
      ∃ mask, eventTmpl A L g t ins.op = .elect mask (post t))
    (hstep : ∀ {t mask inst leader}, C.AtD d t → C.inv d →
      Fires (C.pc d) (eventTmpl A L g t ins.op) ⟨C.pc d, .elect mask inst leader⟩
        (some (post t leader)) →
      Post C d ⟨C.pc d, .elect mask inst leader⟩ (post t leader)) :
    C.StepAt d :=
  stepAt_of_post hcode hloc hguard fun ha hi hf => by
    obtain ⟨mask, ht⟩ := htmpl ha hi
    have hf' := ht ▸ hf
    obtain ⟨inst, leader, rfl, hu⟩ := hf'
    cases Option.some.inj hu
    exact hstep ha hi hf

/-! ## 9. Multi-substep vector loads (`ld.global[.nc].vN`) -/

/-- A vector access load accumulates extended values and handles reconstruction faults. -/
theorem stepAt_vecAccessLoad {ext : MemExt} {w : Nat} {ds : List Nat} {dMid : C.D}
    (hcode : K.code[C.pc d]? = some ins)
    (hloc : ins.op.isLocal = false) (hguard : C.guardOk d ins.guard)
    (htbl : checkCodeTable K path)
    (htmpl : ∀ {t}, C.AtD d t → C.inv d → ∃ a,
      eventTmpl A L g t ins.op = .read a (afterAccessLoad t ext w ds) ∨
      eventTmpl A L g t ins.op = .readNC a (afterAccessLoad t ext w ds))
    (hbad : ∀ {t e f}, C.AtD d t → C.inv d →
      Fires (C.pc d) (eventTmpl A L g t ins.op) e (some { t with fault := some f }) →
      Post C d e { t with fault := some f })
    (hmid : ∀ {t e v}, C.AtD d t → C.inv d → t.sub + 1 < ds.length →
      Fires (C.pc d) (eventTmpl A L g t ins.op) e
        (some { t with sub := t.sub + 1, acc := t.acc ++ [v] }) →
      C.next d e = some (some dMid) ∧
        C.AtD dMid { t with sub := t.sub + 1, acc := t.acc ++ [v] } ∧ C.inv dMid)
    (hlast : ∀ {t e v}, C.AtD d t → C.inv d → ¬ t.sub + 1 < ds.length →
      Fires (C.pc d) (eventTmpl A L g t ins.op) e
        (some { setRegs t ds (t.acc ++ [v]) with pc := t.pc + 1, sub := 0, acc := [] }) →
      C.next d e = some (some d') ∧
        Lands C path d' { setRegs t ds (t.acc ++ [v]) with pc := t.pc + 1, sub := 0, acc := [] }) :
    C.StepAt d :=
  stepAt_of_post hcode hloc hguard fun {t e u} ha hi hf => by
    have hu : ∃ bs : List (Option Byte), u = afterAccessLoad t ext w ds bs := by
      obtain ⟨a, htm | htm⟩ := htmpl ha hi <;> rw [htm] at hf <;>
        obtain ⟨bs, -, -, hu⟩ := hf <;> exact ⟨bs, Option.some.inj hu⟩
    obtain ⟨bs, rfl⟩ := hu
    unfold afterAccessLoad at hf ⊢
    split <;> rename_i v hv
    · exact hbad ha hi (by simpa [hv] using hf)
    · split <;> rename_i hs
      · obtain ⟨hn, ha', hi'⟩ := hmid ha hi hs (by simpa [hv, hs] using hf)
        exact .here hn ha' hi'
      · obtain ⟨hn, hl⟩ := hlast ha hi hs (by simpa [hv, hs] using hf)
        exact .lands hn htbl hl

private theorem afterAccessLoad_same (t : TState) (w : Nat) (ds : List Nat) :
    afterAccessLoad t .same w ds = afterLoad t ds := by
  funext bs
  unfold afterAccessLoad afterLoad
  cases rebuild 3 bs <;> rfl

/-- **Vector load site**: the template reads element `t.sub` into `afterLoad t ds`. A middle
element resumes at `dMid` (same pc, `sub + 1`, `acc ++ [v]`); the last one writes all of `ds`,
advances, and runs `path` to `d'`; a failed rebuild is a faulted continuation (`hbad`, closed by
`Post.fault` / `Post.faultDeferred`). Covers scalar loads (`ds = [r]`). -/
theorem stepAt_vecLoad {ds : List Nat} {dMid : C.D} (hcode : K.code[C.pc d]? = some ins)
    (hloc : ins.op.isLocal = false) (hguard : C.guardOk d ins.guard)
    (htbl : checkCodeTable K path)
    (htmpl : ∀ {t}, C.AtD d t → C.inv d → ∃ a,
      eventTmpl A L g t ins.op = .read a (afterLoad t ds) ∨
      eventTmpl A L g t ins.op = .readNC a (afterLoad t ds))
    (hbad : ∀ {t e f}, C.AtD d t → C.inv d →
      Fires (C.pc d) (eventTmpl A L g t ins.op) e (some { t with fault := some f }) →
      Post C d e { t with fault := some f })
    (hmid : ∀ {t e v}, C.AtD d t → C.inv d → t.sub + 1 < ds.length →
      Fires (C.pc d) (eventTmpl A L g t ins.op) e
        (some { t with sub := t.sub + 1, acc := t.acc ++ [v] }) →
      C.next d e = some (some dMid) ∧
        C.AtD dMid { t with sub := t.sub + 1, acc := t.acc ++ [v] } ∧ C.inv dMid)
    (hlast : ∀ {t e v}, C.AtD d t → C.inv d → ¬ t.sub + 1 < ds.length →
      Fires (C.pc d) (eventTmpl A L g t ins.op) e
        (some { setRegs t ds (t.acc ++ [v]) with pc := t.pc + 1, sub := 0, acc := [] }) →
      C.next d e = some (some d') ∧
        Lands C path d' { setRegs t ds (t.acc ++ [v]) with pc := t.pc + 1, sub := 0, acc := [] }) :
    C.StepAt d :=
  stepAt_vecAccessLoad (ext := .same) (w := 0) hcode hloc hguard htbl
    (fun ha hi => by simpa only [afterAccessLoad_same] using htmpl ha hi) hbad hmid hlast

/-- A scalar access load handles byte reconstruction and extension before the trailing path. -/
theorem stepAt_accessLoad {ext : MemExt} {w r : Nat} (hcode : K.code[C.pc d]? = some ins)
    (hloc : ins.op.isLocal = false) (hguard : C.guardOk d ins.guard)
    (htbl : checkCodeTable K path)
    (htmpl : ∀ {t}, C.AtD d t → C.inv d → ∃ a,
      eventTmpl A L g t ins.op = .read a (afterAccessLoad t ext w [r]) ∨
      eventTmpl A L g t ins.op = .readNC a (afterAccessLoad t ext w [r]))
    (hbad : ∀ {t e f}, C.AtD d t → C.inv d →
      Fires (C.pc d) (eventTmpl A L g t ins.op) e (some { t with fault := some f }) →
      Post C d e { t with fault := some f })
    (hstep : ∀ {t e v}, C.AtD d t → C.inv d →
      Fires (C.pc d) (eventTmpl A L g t ins.op) e
        (some { setRegs t [r] (t.acc ++ [v]) with pc := t.pc + 1, sub := 0, acc := [] }) →
      C.next d e = some (some d') ∧
        Lands C path d' { setRegs t [r] (t.acc ++ [v]) with pc := t.pc + 1, sub := 0, acc := [] }) :
    C.StepAt d :=
  stepAt_vecAccessLoad (dMid := d) hcode hloc hguard htbl htmpl hbad
    (fun _ _ hs => absurd hs (by simp at hs)) fun ha hi _ hf => hstep ha hi hf

/-! ## 10. Exit sites -/

/-- A site none of whose firings continues (`exit`, `ret`, UB) has no step obligation. -/
theorem stepAt_noCont (hcode : K.code[C.pc d]? = some ins) (hloc : ins.op.isLocal = false)
    (hguard : C.guardOk d ins.guard)
    (hnone : ∀ {t e u}, C.AtD d t → C.inv d →
      ¬ Fires (C.pc d) (eventTmpl A L g t ins.op) e (some u)) :
    C.StepAt d :=
  stepAt_of_post hcode hloc hguard fun ha hi hf => absurd hf (hnone ha hi)

/-- **Exit site** (`ret` / `exit`): the `exit` template never continues. -/
theorem stepAt_exit (hcode : K.code[C.pc d]? = some ins) (hop : ins.op = .ret ∨ ins.op = .exit)
    (hguard : C.guardOk d ins.guard) : C.StepAt d :=
  stepAt_noCont hcode (by rcases hop with h | h <;> rw [h] <;> rfl) hguard fun _ _ hf => by
    rcases hop with h | h <;> rw [h] at hf <;> exact absurd hf.2 (by simp)

/-- A trap yields the terminal trap fault. -/
theorem stepAt_trap (hcode : K.code[C.pc d]? = some ins) (hop : ins.op = .trap)
    (hguard : C.guardOk d ins.guard) : C.StepAt d :=
  stepAt_noCont hcode (by rw [hop]; rfl) hguard fun _ _ hf => by
    rw [hop] at hf
    exact absurd hf.2 (by simp)

end

end PTX.V5.Step
