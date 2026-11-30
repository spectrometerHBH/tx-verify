-- SPDX-License-Identifier: Apache-2.0
module

public import Lemmas.V5.Step.Combinators
public import Lemmas.V5.Step.TypedBlock
public import Lemmas.V5.Step.Matrix
public import Lemmas.V5.SiteStep.Sync
public import Lemmas.V5.SiteStep.Tc
public import Lemmas.V5.Glue
public import Lemmas.V5.NotEvent
public import Lemmas.V5.Arith
public import Lemmas.V5.Domain.LocalMem
public import Tactics.PccClose
public import Tactics.KernelRfl
public import Kernels.InklingRelDecode.Data.Decoded
public import Kernels.InklingRelDecode.Assumptions
public import Kernels.FlashMlaSparseDecodeH64.Data.Decoded
public import Kernels.FlashMlaSparseDecodeH64.Assumptions
public import Kernels.FlashKdaFwd.Data.Decoded
public import Kernels.FlashKdaFwd.Assumptions
public import Kernels.FlashAttn4Fwd.Data.Decoded
public import Kernels.FlashAttn4Fwd.Assumptions
public import Kernels.TmlFa4Fwd.Data.Decoded
public import Kernels.TmlFa4Fwd.Assumptions

@[expose] public section

/-! # Cross-kernel coverage of the Pure-PCC V5 library

Real instruction slices of the five other large kernels, read from their `Data/Decoded.lean`
(`kernel_rfl` / `decide +kernel` against `Decoded.kernel`) and stepped with `Lemmas/V5/` and
`Tactics/` only, under each kernel's own assumption definitions:

1. `InklingRelDecode` (`.deferred`): the row-minimum butterfly (PTX 2242–2250) by `stepAt_typed`
   on a `Glue.refine` machine with declining `min.f32` (`VTag.floatData`); the softmax exponent
   block (PTX 1849–2233, 304 path entries) with the 16 `swExp2` `segmentRule` instances as
   `TypedLocalRule`s, accepted by one `decide +kernel`. The unrounded subtraction at PTX 1842
   and the 64 unrounded multiplies at PTX 2262–2325 run through the ideal-real profile.
2. `FlashMlaSparseDecodeH64` (`.deferred`): `ld.global.nc.v2.s32` (PTX 2429) by
   `stepAt_vecLoad` (sub-step 0, `acc`) and `stepAt_typed` (sub-step 1 and the typed index
   arithmetic to the poll at 2446); `tcgen05.cp` (PTX 1936) by `stepAt_next` +
   `pcc_unroll_run`; a `checkSliceExcludes` store-freedom certificate for PTX 2429–2446.
3. `FlashKdaFwd` (`.inline`): `elect.sync` and `@%p mov` with a symbolic predicate
   (PTX 52–54, `pcc_unroll_run`); `mma.sync.m16n8k16` (PTX 2200) by `Step.Matrix.stepAt_mma`;
   the `sharedBits` swizzle (PTX 423–425) through the kernel-local `localRule`.
4. `FlashAttn4Fwd` (`.inline`): the guarded `@%p5355 tcgen05.mma` chain (PTX 657–664) by
   `stepAt_ite`, `tcgen05.st` (PTX 2547) by `stepAt_tcSt`, `bar.arrive` and `ret`
   (PTX 4895–4896), and the packed `fma.rn.f32x2` block (PTX 1866–1964) by `TypedBlock` for
   both real scores and dead-lane score words.
5. `TmlFa4Fwd` (`.deferred`): eight `cp.async` rows (PTX 551 + 8k) as one `UnrollSpec`
   certificate with a symbolic-register trailing `setp` run by `pcc_unroll_run`;
   `cp.async.commit_group` (PTX 673) by `stepAt_advance`; the `.local` spill store (PTX 534) and
   its taken loop back-edge. -/

namespace PTX.Tests.UniversalCoverage
open PTX PTX.V5 PTX.V5.Core PTX.V5.Cert PTX.V5.Step

theorem floatForm_none_of_approx {op : Op} {f : Assumption.ApproxForm}
    (h : Assumption.ApproxForm.ofOp op = some f) : Assumption.FloatForm.ofOp op = none := by
  cases op with
  | float fi =>
    simp only [Assumption.ApproxForm.ofOp] at h
    simp only [Assumption.FloatForm.ofOp]
    split_ifs at h
    split at h <;> simp_all
  | _ => simp [Assumption.ApproxForm.ofOp] at h

def shflBfly (d a : Nat) (b : Int) : Instr :=
  { guard := none
    op := .warp { kind := WarpKind.shfl ShflMode.bfly, ty := some (DType.int .b 32)
                  dsts := [some d], srcs := [.reg a, .imm b, .imm 31]
                  mask := some (.imm (-1)) } }

theorem fires_shflBfly {A : List Assumption} {L : Launch} {g pc d a : Nat} {b : Int}
    {t u : TState} {e : Event}
    (hf : Fires pc (eventTmpl A L g t (shflBfly d a b).op) e (some u)) :
    ∃ av bv cv recv ok, e = ⟨pc, .shfl .bfly av bv cv recv ok⟩ ∧
      u = PTX.next (setReg t d recv) := by
  simp only [shflBfly, eventTmpl, warpTmpl] at hf
  simp only [WarpInstr.rule] at hf
  simp only [List.head?, Option.join, shflTmpl] at hf
  split at hf
  · split_ifs at hf
    · obtain ⟨recv, ok, he, hu⟩ := hf
      exact ⟨_, _, _, recv, ok, he, Option.some.inj hu⟩
    all_goals simp [Fires] at hf
  all_goals simp [Fires] at hf

/-! ## 1. `InklingRelDecode` -/

namespace Inkling
open PTX.Kernels.InklingRelDecode PTX.Kernels.InklingRelDecode.Assumptions

abbrev K : Kernel := Decoded.kernel

/-- The kernel's ideal-real, approximate-as-exact and software-`exp2` assumptions, in the order
of `Assumptions.all`. -/
noncomputable abbrev AI : List Assumption := [idealArith, approx, swExp2 K]

def idealI : List Assumption.FloatForm :=
  [.add .f32, .mul .f32, .fma .f32, .subRn .f32, .mulF32x2, .addRnF32x2, .fmaRnF32x2, .min .f32,
    .max .f32, .setp .f32, .setpInf .f32]

def approxI : List Assumption.ApproxForm := [.ex2 .f32, .rcp .f32]

theorem segNone {L : Launch} {g : Nat} {t : TState} (h : t.pc ∉ emuSites) :
    ∀ a ∈ AI, a.segmentRule L g t = none := by
  intro a ha
  simp only [AI, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl
  · rfl
  · rfl
  · simp [swExp2, h]

/-- Every ordinary instruction outside the 16 `swExp2` sites obeys the kernel's dispatch. -/
theorem opRules {L : Launch} {g : Nat} {s : TState} {op : Op} (h : s.pc ∉ emuSites) :
    TypedOpRules AI L g s op idealI idealI approxI where
  idealAt f hf op' hof e he := by
    rw [execLocalA_noSegment (segNone h)]
    have : idealArith.localRule L g s op' = some e := by
      unfold idealArith
      rw [Assumption.idealReal_localRule_of hof hf, he]
    simp [execLocalRule, this]
  approxAt f hf hof e he := by
    rw [execLocalA_noSegment (segNone h)]
    have h1 : idealArith.localRule L g s op = none := by
      simp [idealArith, Assumption.idealReal, floatForm_none_of_approx hof]
    have h2 : approx.localRule L g s op = some e := by
      unfold approx
      rw [Assumption.approxExact_localRule_of (fs := [.ex2 .f32, .rcp .f32]) hof hf, he]
    simp [execLocalRule, h1, h2]
  declineAt f hf hof hn := by
    rw [execLocalA_noSegment (segNone h)]
    apply execLocalRule_of_none
    intro a ha
    simp only [AI, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl
    · simp [idealArith, Assumption.idealReal, hof, hn]
    · cases ha : Assumption.ApproxForm.ofOp op with
      | none => simp [approx, Assumption.approxExact, ha]
      | some f' => simp [floatForm_none_of_approx ha] at hof
    · rfl
  core hf ha := by
    rw [execLocalA_noSegment (segNone h)]
    apply execLocalRule_of_none
    intro a hm
    simp only [AI, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl
    · simp [idealArith, Assumption.idealReal, hf]
    · simp [approx, Assumption.approxExact, ha]
    · rfl

/-- PTX 1842 subtracts without an explicit rounding modifier. -/
def unroundedSub : Instr :=
  ⟨none, .float {
    op := .sub, ty := ⟨.f32, 1⟩, dsts := [some 1524], srcs := [.reg 1914, .reg 1523] }⟩

noncomputable def unroundedSubBlock (L : Launch) (g : Nat) :
    TypedBlock K AI L g 1842 1843
      [(1914, .floatNonzero .f32), (1523, .float .f32)] [(1524, .float .f32)] where
  path := [(1842, unroundedSub)]
  writes := [1524]
  ideal := idealI
  approx := approxI
  decline := idealI
  code := by kernel_rfl
  start := .inl rfl
  finish := rfl
  accept := by decide +kernel
  ruleSound := by simp
  opSound := by
    intro pc ins hm _ t hp
    have he : pc = 1842 := (List.mem_singleton.mp hm |> congrArg Prod.fst)
    exact opRules (by rw [hp, he]; decide +kernel)

def unroundedMulPath : List (Nat × Instr) := pathOfPcs K (List.range' 2262 64)

def unroundedMulIn : List (Nat × VTag) :=
  (507, .floatNonzero .f32) :: (List.range' 1547 64).map (·, .float .f32)

def unroundedMulOut : List (Nat × VTag) :=
  (List.range' 1612 64).map (·, .float .f32)

theorem unroundedMulCode :
    unroundedMulPath = (List.range 64).map (fun i => (2262 + i,
      ⟨none, .float {
        op := .mul, ty := ⟨.f32, 1⟩, dsts := [some (1612 + i)],
        srcs := [.reg 507, .reg (1547 + i)] }⟩)) := by
  kernel_rfl

noncomputable def unroundedMulBlock (L : Launch) (g : Nat) :
    TypedBlock K AI L g 2262 2326 unroundedMulIn unroundedMulOut where
  path := unroundedMulPath
  writes := List.range' 1612 64
  ideal := idealI
  approx := approxI
  decline := idealI
  code := checkCodeTable_pathOfPcs K _
  start := .inl (by kernel_rfl)
  finish := by kernel_rfl
  accept := by decide +kernel
  ruleSound := by simp
  opSound := by
    intro pc ins hm _ t hp
    have hpc : pc ∈ unroundedMulPath.map Prod.fst := List.mem_map_of_mem hm
    have hs : ∀ p ∈ unroundedMulPath.map Prod.fst, p ∉ emuSites := by decide +kernel
    exact opRules (hp ▸ hs pc hpc)

theorem unrounded_sub_run {L : Launch} {g : Nat} {t : TState}
    (hpc : t.pc = 1842) (hf : t.fault = none)
    (ht : EnvTyped [(1914, .floatNonzero .f32), (1523, .float .f32)] t) :
    ∃ u, run K AI L g 1 t = some u ∧ u.pc = 1843 ∧ u.fault = none ∧
      EnvTyped [(1524, .float .f32)] u ∧ (∀ r, r ≠ 1524 → u.regs r = t.regs r) := by
  obtain ⟨u, hr, hp, hfu, hu, hframe⟩ :=
    (unroundedSubBlock L g).sound hpc hf ht (fun _ _ _ _ => trivial)
  exact ⟨u, hr, hp, hfu, hu, fun r h => hframe r (fun hm => h (List.mem_singleton.mp hm))⟩

theorem unrounded_mul_run {L : Launch} {g : Nat} {t : TState}
    (hpc : t.pc = 2262) (hf : t.fault = none) (ht : EnvTyped unroundedMulIn t) :
    ∃ u, run K AI L g (unroundedMulBlock L g).path.length t = some u ∧ u.pc = 2326 ∧
      u.fault = none ∧ EnvTyped unroundedMulOut u ∧
      (∀ r, r ∉ (unroundedMulBlock L g).writes → u.regs r = t.regs r) :=
  (unroundedMulBlock L g).sound hpc hf ht fun _ _ _ _ => trivial

/-! ### 1a. Row-minimum butterfly (PTX 2242–2250): `stepAt_typed` + `Glue.refine` + decline -/

def minF32 (d a b : Nat) : Instr :=
  { guard := none
    op := .float { op := .min, ty := ⟨.f32, 1⟩, dsts := [some d], srcs := [.reg a, .reg b] } }

/-- PTX 2242–2249, the softmax warps' cross-lane minimum (`shfl.sync.bfly` + `min.f32`). -/
def redSlice : List Instr :=
  [shflBfly 1535 507 8, minF32 1536 507 1535, shflBfly 1537 1536 4, minF32 1538 1536 1537,
    shflBfly 1539 1538 2, minF32 1540 1538 1539, shflBfly 1541 1540 1, minF32 1534 1540 1541]

theorem redSlice_ok : checkCodeSlice K 2242 redSlice := by kernel_rfl

def redSrc (k : Fin 4) : Nat := [507, 1536, 1538, 1540].getD k 0
def redRecv (k : Fin 4) : Nat := [1535, 1537, 1539, 1541].getD k 0
def redDst (k : Fin 4) : Nat := [1536, 1538, 1540, 1534].getD k 0
def redLane (k : Fin 4) : Int := [8, 4, 2, 1].getD k 0
def redPc (k : Fin 4) : Nat := 2242 + 2 * k.1

theorem red_code (k : Fin 4) :
    K.code[redPc k]? = some (shflBfly (redRecv k) (redSrc k) (redLane k)) ∧
    K.code[redPc k + 1]? = some (minF32 (redDst k) (redSrc k) (redRecv k)) := by
  have h1 := codeSlice_getElem? redSlice_ok (i := 2 * k.1) (by simp [redSlice]; omega)
  have h2 := codeSlice_getElem? redSlice_ok (i := 2 * k.1 + 1) (by simp [redSlice]; omega)
  fin_cases k <;> exact ⟨h1, h2⟩

inductive RedSt where
  | red (k : Fin 4)
  | store

def RedSt.pc : RedSt → Nat
  | .red k => redPc k
  | .store => 2250

def redSucc (k : Fin 4) : RedSt := if h : k.1 + 1 < 4 then .red ⟨k.1 + 1, h⟩ else .store

/-- Data tags: the shuffled operand of each round, then the reduced minimum. -/
def redTags : RedSt → List (Nat × VTag)
  | .red k => [(redSrc k, .floatData .f32)]
  | .store => [(1534, .floatData .f32)]

open Classical in
/-- Follow a lane while the received word is 4-byte data (a live or a dead lane's value). -/
noncomputable def redNext : RedSt → Event → Option (Option RedSt)
  | .red k, ⟨_, .shfl _ _ _ _ recv _⟩ =>
    if (VTag.floatData .f32).sat recv then some (some (redSucc k)) else some none
  | _, _ => some none

/-- The control machine: position and fault freedom only. -/
noncomputable def redCtl (L : Launch) (g : Nat) : SiteMachine .deferred K AI L g where
  D := RedSt
  init := .red 0
  pc := RedSt.pc
  AtD d t := t.pc = d.pc ∧ t.fault = none
  atD_pc h := h.1
  atD_fault h := h.2
  guardOk_sound _ h := by subst h; rfl
  inv _ := True
  next := redNext

/-- `Glue.refine`: control `CtlAt` layered with the data tags `DataAt`. -/
noncomputable abbrev redMach (L : Launch) (g : Nat) : SiteMachine .deferred K AI L g :=
  Glue.refine (redCtl L g) (fun d t => EnvTyped (redTags d) t) (fun _ => True)

def redIn (k : Fin 4) : List (Nat × VTag) :=
  [(redRecv k, .floatData .f32), (redSrc k, .floatData .f32)]

/-- All four rounds type-check through the declining `min.f32` Core fallback. -/
theorem red_accept : ∀ k : Fin 4, checkTypedIdealPathWith idealI approxI (redIn k)
    [(redPc k + 1, minF32 (redDst k) (redSrc k) (redRecv k))] [redDst k]
    (redTags (redSucc k)) [] idealI = true := by
  decide +kernel

/-- The one-instruction typed block of round `k`. -/
noncomputable def redBlock (L : Launch) (g : Nat) (k : Fin 4) :
    TypedBlock K AI L g (redPc k + 1) (redSucc k).pc (redIn k) (redTags (redSucc k)) where
  path := [(redPc k + 1, minF32 (redDst k) (redSrc k) (redRecv k))]
  writes := [redDst k]
  ideal := idealI
  approx := approxI
  decline := idealI
  code := checkCodeTable_cons (red_code k).2 checkCodeTable_nil
  start := .inl rfl
  finish := by fin_cases k <;> rfl
  accept := red_accept k
  ruleSound := by simp
  opSound _ _ hm _ s hs := opRules (by
    simp only [List.mem_singleton, Prod.mk.injEq] at hm
    rw [hs, hm.1]; fin_cases k <;> decide)

theorem red_stepAt {L : Launch} {g : Nat} (k : Fin 4) : (redMach L g).StepAt (.red k) := by
  refine stepAt_typed (qt := redTags) (red_code k).1 rfl (fun _ => rfl) ?_
  intro t e u ⟨⟨hpc, hf⟩, ht⟩ _ hfire
  obtain ⟨av, bv, cv, recv, ok, rfl, rfl⟩ := fires_shflBfly hfire
  by_cases hr : (VTag.floatData .f32).sat recv
  · refine .follow (redBlock L g k) (by simp [redCtl, redNext, hr]) ?_ ?_ ?_
      (fun _ _ _ _ => trivial) ?_
    · simp [PTX.next, setReg, hpc, RedSt.pc]
    · simpa [PTX.next, setReg] using hf
    · exact envTyped_next_setReg ht hr
    · intro t' hp hf' ht' _
      exact ⟨⟨⟨hp, hf'⟩, ht'⟩, trivial, trivial⟩
  · exact .unfollow (by simp [redCtl, redNext, hr])

/-! ### 1b. Softmax exponentials (PTX 1849–2233): 16 `swExp2` segments in one certificate -/

theorem lookup_map_self {β : Type} (f : Nat → β) :
    ∀ (l : List Nat) (pc : Nat), (l.map fun p => (p, f p)).lookup pc =
      if pc ∈ l then some (f pc) else none
  | [], _ => rfl
  | p :: l, pc => by
    by_cases h : pc = p
    · subst h; simp
    · have hb : (pc == p) = false := by simpa using h
      simp [List.lookup, hb, h, lookup_map_self f l pc]

def emuAsg (pc : Nat) : List (EmuSlot × Nat) := (matchEmu emuBody (K.code.drop pc) []).getD []

/-- The `swExp2` segment as a typed transfer: a real input, a real output, six temporaries. -/
def emuRule (pc : Nat) : TypedLocalRule where
  length := 11
  needs := [(emuReg (emuAsg pc) .x, .float .f32)]
  outputs := [(emuReg (emuAsg pc) .y, .float .f32)]
  clobbers := [EmuSlot.c, .r, .rb, .f, .p, .e].map (emuReg (emuAsg pc))

def emuRules : List (Nat × TypedLocalRule) := emuSites.map fun pc => (pc, emuRule pc)

/-- The 16 instances match `_EX2_EMU_ASM` in the decoded program. -/
theorem emu_match : ∀ pc ∈ emuSites, (matchEmu emuBody (K.code.drop pc) []).isSome = true := by
  decide +kernel

/-- A segment needs the thread between sub-steps (`swExp2` is gated on `sub = 0 ∧ acc = []`). -/
def subAcc (t : TState) : Prop := t.sub = 0 ∧ t.acc = []

/-- The state after one `swExp2` instance on the real input `x`. -/
noncomputable def emuOut (asg : List (EmuSlot × Nat)) (t : TState) (x : ℝ) : TState :=
  { t with
    regs := Function.update
      (emuWrites.foldl (fun rs s => Function.update rs (emuReg asg s) none) t.regs)
      (emuReg asg .y) (some (.float .f32 (if (x : EReal) = ⊥ then 0 else
        Real.rpow 2 (x : EReal).toReal)))
    pc := t.pc + emuBody.length
    sub := 0
    acc := [] }

theorem emuRule_sound {L : Launch} {g pc : Nat} {ins : Instr} (hpc : pc ∈ emuSites) :
    (emuRule pc).Sound AI L g pc ins subAcc := by
  apply TypedLocalRule.sound_of_segment
  intro t htp hf ⟨hs, ha⟩ ht
  obtain ⟨asg, hasg⟩ := Option.isSome_iff_exists.mp (emu_match pc hpc)
  have hea : emuAsg pc = asg := by simp [emuAsg, hasg]
  simp only [emuRule, hea] at ht ⊢
  obtain ⟨_, hx, x, rfl⟩ := ht (emuReg asg .x) (.float .f32) (by simp)
  have hseg : AI.findSome? (fun a => a.segmentRule L g t) = (swExp2 K).segmentRule L g t := by
    simp only [AI, List.findSome?_cons, idealArith, approx, Assumption.idealReal_segmentRule,
      Assumption.approxExact_segmentRule, List.findSome?_nil]
    cases (swExp2 K).segmentRule L g t <;> rfl
  have hsw : (swExp2 K).segmentRule L g t = execEmu asg t := by
    simp [swExp2, htp, hpc, hs, ha, hasg]
  have hexe : execEmu asg t = some (.ok (emuOut asg t x)) := by
    simp only [execEmu, Assumption.readERealOpnd, readReg, hx, Assumption.readEReal,
      Assumption.bindRead, emuOut]
    rfl
  refine ⟨emuOut asg t x, hseg.trans (hsw.trans hexe), by simp [emuOut, htp, emuBody], hf, ?_,
    ?_⟩
  · intro r tg hl
    simp only [List.lookup_cons, List.lookup_nil] at hl
    split at hl
    · rename_i h
      cases hl
      rw [beq_iff_eq.mp h]
      exact ⟨_, Function.update_self _ _ _, _, rfl⟩
    · cases hl
  · intro r hr
    simp only [TypedLocalRule.writes, List.map_cons, List.map_nil, List.cons_append,
      List.nil_append, List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    simp [emuOut, emuWrites, hr]

def smPcs : List Nat := List.range' 1849 64 ++ emuSites ++ List.range' 2089 145

def smPath : List (Nat × Instr) := pathOfPcs K smPcs

/-- Live-in tags: two lane predicates, the scale, the old maximum and the 64 scores. -/
def smIn : List (Nat × VTag) :=
  [(179, .pred), (180, .pred)] ++ ([498, 1526] ++ List.range' 1415 84).map (·, .float .f32)

def smWrites : List Nat :=
  (smPath.flatMap fun e => instrWrites e.2) ++ emuRules.flatMap fun e => e.2.writes

/-- One kernel check for the whole 304-entry block (385 source instructions). -/
theorem sm_accept : checkTypedIdealPathWith idealI approxI smIn smPath smWrites
    [(1529, .float .f32)] emuRules idealI = true := by
  decide +kernel

noncomputable def smBlock (L : Launch) (g : Nat) :
    TypedBlock K AI L g 1849 2234 smIn [(1529, .float .f32)] where
  path := smPath
  writes := smWrites
  ideal := idealI
  approx := approxI
  decline := idealI
  rules := emuRules
  siteInv := subAcc
  code := checkCodeTable_pathOfPcs K smPcs
  start := .inl (by kernel_rfl)
  finish := by kernel_rfl
  accept := sm_accept
  ruleSound pc ins _ r hr := by
    rw [emuRules, lookup_map_self] at hr
    split at hr
    · cases hr; exact emuRule_sound (by assumption)
    · cases hr
  opSound pc ins _ hr s hs := opRules (by
    rw [emuRules, lookup_map_self] at hr
    split at hr
    · cases hr
    · rwa [hs])

/-- Pass 1 of the softmax: from scores to the row sum's last addend at the next shuffle. -/
theorem softmax_run {L : Launch} {g : Nat} {t : TState} (hpc : t.pc = 1849)
    (hf : t.fault = none) (ht : EnvTyped smIn t)
    (hInv : ∀ n u, n < (smBlock L g).path.length → run K AI L g n t = some u → subAcc u) :
    ∃ t', run K AI L g (smBlock L g).path.length t = some t' ∧ t'.pc = 2234 ∧
      t'.fault = none ∧ EnvTyped [(1529, .float .f32)] t' ∧
      (∀ r, r ∉ (smBlock L g).writes → t'.regs r = t.regs r) :=
  (smBlock L g).sound hpc hf ht hInv

end Inkling

theorem setRegs_fault {t : TState} : ∀ {ds : List Nat} {vs : List Value},
    (setRegs t ds vs).fault = t.fault
  | [], _ => rfl
  | _ :: _, [] => rfl
  | d :: ds, v :: vs => by rw [setRegs, setRegs_fault (t := setReg t d v)]; rfl

theorem setRegs_regs_of_not_mem {t : TState} {r : Nat} :
    ∀ {ds : List Nat} {vs : List Value}, r ∉ ds → (setRegs t ds vs).regs r = t.regs r
  | [], _, _ => rfl
  | _ :: _, [], _ => rfl
  | d :: ds, v :: vs, h => by
    simp only [List.mem_cons, not_or] at h
    rw [setRegs]
    rw [setRegs_regs_of_not_mem (t := setReg t d v) h.2]
    simp [setReg, Function.update, h.1]

/-- A weak non-coherent global vector load reads element `t.sub` (`.readNC`). -/
theorem tmpl_ncVec {A : List Assumption} {L : Launch} {g : Nat} {t : TState} {m : MemAccess}
    {base bw addr : Nat} (hr : m.rule = some .threadAccess) (hl : m.locSpace? = some .global)
    (hb : m.addr.base = .reg base bw) (hk : m.kind = .load) (hs : m.sem = .weak)
    (hnc : m.nc = true) (hoff : m.addr.off = 0) (hreg : t.regs base = some (Core.b64 addr))
    (ha : addr < 2 ^ 64) (hw : 0 < m.elem.width / 8)
    (hal : addr % (m.elem.width / 8 * m.regs.length) = 0) (hA : A.any (·.ncLoads t.pc) = true) :
    ∃ a, eventTmpl A L g t (.mem m) = .readNC a (afterLoad t m.regs) := by
  simp only [eventTmpl]
  rw [memTmpl_direct_weakLoad hr hl hb hk hs, hnc, hoff]
  unfold loadTmpl
  rw [Core.effAddr_global hreg ha]
  simp only [bind, Except.bind]
  rw [Core.elemAcc_ok hw hal]
  simp [hA]

/-! ## 2. `FlashMlaSparseDecodeH64` -/

namespace Mla
open PTX.Kernels.FlashMlaSparseDecodeH64 PTX.Kernels.FlashMlaSparseDecodeH64.Assumptions

abbrev K : Kernel := Decoded.kernel

/-- The ideal-real, approximate-as-exact and `.nc` read-only assumptions of `Assumptions.all`. -/
noncomputable abbrev AM : List Assumption := [idealArith, approx, ncReadOnly]

/-- PTX 2429: `ld.global.nc.v2.s32 {%r2976, %r2975}, [%rd4029]` (sparse index pair). -/
def ldNcM : MemAccess :=
  { kind := .load, space := some .global, sem := .weak, elem := .int .s 32, vec := 2, nc := true
    addr := { base := .reg 4029 64, off := 0 }, dsts := [some 2976, some 2975] }

def ldNc : Instr := { guard := none, op := .mem ldNcM }

theorem ldNc_code : K.code[2429]? = some ldNc := by kernel_rfl

/-- The trailing index arithmetic (PTX 2430–2445) up to the `kv_full` poll at 2446. -/
def tailPath : List (Nat × Instr) := pathOfPcs K (List.range' 2430 16)

def tailIn : List (Nat × VTag) :=
  [(500, .bits 32), (2971, .bits 32), (2974, .bits 32), (2973, .bits 32), (497, .nonzero 32),
    (456, .bits 16), (2977, .bits 32)]

def tailOut : List (Nat × VTag) := [(585, .bits 32), (586, .bits 32)]

def tailWrites : List Nat := tailPath.flatMap fun e => instrWrites e.2

theorem tail_accept : checkTypedIdealPathWith [] [] tailIn tailPath tailWrites tailOut = true := by
  decide +kernel

theorem opRules {L : Launch} {g : Nat} {s : TState} {op : Op}
    (hf : Assumption.FloatForm.ofOp op = none) (ha : Assumption.ApproxForm.ofOp op = none) :
    execLocalA AM L g s op = execLocal L g s op := by
  rw [execLocalA_noSegment (by
    intro a hm
    simp only [AM, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl <;> rfl)]
  apply execLocalRule_of_none
  intro a hm
  simp only [AM, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl
  · simp [idealArith, Assumption.idealReal, hf]
  · simp [approx, Assumption.approxExact, ha]
  · rfl

noncomputable def tailBlock (L : Launch) (g : Nat) :
    TypedBlock K AM L g 2430 2446 tailIn tailOut where
  path := tailPath
  writes := tailWrites
  code := checkCodeTable_pathOfPcs K _
  start := .inl (by kernel_rfl)
  finish := by kernel_rfl
  accept := tail_accept
  ruleSound := by simp
  opSound _ _ _ _ s _ := ⟨by simp, by simp, by simp, fun hf ha => opRules hf ha⟩

theorem envTyped_frame {env : List (Nat × VTag)} {t u : TState} (ht : EnvTyped env t)
    (h : ∀ r, (env.lookup r).isSome → u.regs r = t.regs r) : EnvTyped env u := by
  intro r tg hl
  rw [h r (by simp [hl])]
  exact ht r tg hl

def tcCpI (ta sd : Nat) : Instr :=
  { guard := none, op := .tcCp .one .s128x256b ta (.reg sd) none }

def addS64 (d a : Nat) (c : Int) : Instr :=
  { guard := none
    op := .int { op := .add, ty := .int .s 64, dsts := [some d], srcs := [.reg a, .imm c] } }

def movImm (d : Nat) (c : Int) : Instr :=
  { guard := none
    op := .move { kind := .scalar, ty := .int .b 32, dsts := [some d], srcs := [.imm c] } }

/-- PTX 1936–1938: the first `tcgen05.cp.128x256b` of the scale-factor copy and its successor's
descriptor arithmetic. -/
def cpPath : List (Nat × Instr) :=
  [(1937, addS64 3061 3076 4611756662049538050), (1938, movImm 829 264)]

theorem cp_code : K.code[1936]? = some (tcCpI 820 3060) := by kernel_rfl

theorem cpPath_ok : checkCodeTable K cpPath := by kernel_rfl

inductive MlaSt where
  | ld (j : Fin 2)
  | wait
  | cp
  | cpNext

def MlaSt.pc : MlaSt → Nat
  | .ld _ => 2429
  | .wait => 2446
  | .cp => 1936
  | .cpNext => 1939

/-- The index load's address register: a global address aligned to the 8-byte vector. -/
def LdAddr (t : TState) : Prop :=
  ∃ a, t.regs 4029 = some (Core.b64 a) ∧ a < 2 ^ 64 ∧ a % 8 = 0

def MlaSt.At : MlaSt → TState → Prop
  | .ld j, t => t.pc = 2429 ∧ t.fault = none ∧ t.sub = j ∧ LdAddr t ∧ EnvTyped tailIn t
  | .wait, t => t.pc = 2446 ∧ t.fault = none ∧ EnvTyped tailOut t
  | .cp, t => t.pc = 1936 ∧ t.fault = none ∧ ∃ x, t.regs 3076 = some (.bits 64 x)
  | .cpNext, t => t.pc = 1939 ∧ t.fault = none ∧ ∃ x, t.regs 3061 = some (.bits 64 x)

/-- The second element follows when its bytes rebuild a value; otherwise the lane faults. -/
noncomputable def mlaNext : MlaSt → Event → Option (Option MlaSt)
  | .ld j, e =>
    if j.1 = 0 then some (some (.ld 1)) else
    match e.kind with
    | .nc _ bs =>
      match rebuild 3 bs with
      | .ok _ => some (some .wait)
      | .error _ => none
    | _ => some none
  | .cp, _ => some (some .cpNext)
  | _, _ => some none

noncomputable def mach (L : Launch) (g : Nat) : SiteMachine .deferred K AM L g where
  D := MlaSt
  init := .cp
  pc := MlaSt.pc
  sub
    | .ld j => j
    | _ => 0
  AtD := MlaSt.At
  atD_pc {d _} h := by cases d <;> exact h.1
  atD_fault {d _} h := by cases d <;> exact h.2.1
  guardOk_sound _ h := by subst h; rfl
  inv _ := True
  next := mlaNext

def mlaTags : MlaSt → List (Nat × VTag)
  | .wait => tailOut
  | _ => []

theorem ncAt : AM.any (·.ncLoads 2429) = true := by decide +kernel

/-- Sub-step 0 of the vector load: `stepAt_vecLoad` (middle element, `acc`). -/
theorem ld0_stepAt {L : Launch} {g : Nat} : (mach L g).StepAt (.ld 0) := by
  refine stepAt_vecLoad (ds := [2976, 2975]) (dMid := .ld 1) (d' := .wait) (path := [])
    ldNc_code rfl rfl checkCodeTable_nil ?_ ?_ ?_ ?_
  · rintro t ⟨hpc, -, -, ⟨a, hr, ha, hal⟩, -⟩ -
    obtain ⟨m, hm⟩ := tmpl_ncVec (A := AM) (L := L) (g := g)
      (m := ldNcM) rfl rfl rfl rfl rfl rfl rfl
      hr ha (by decide) hal (by rw [hpc]; exact ncAt)
    exact ⟨m, .inr hm⟩
  · intro t e f _ _ _
    exact Post.faultDeferred rfl rfl
  · rintro t e v ⟨hpc, hf, hs, haddr, ht⟩ - - -
    exact ⟨rfl, ⟨hpc, hf, by simp [hs], haddr, ht⟩, trivial⟩
  · rintro t e v ⟨-, -, hs, -⟩ - hn
    exact absurd (by simp [hs]) hn

theorem tailIn_keys : ∀ r, (tailIn.lookup r).isSome → r ∉ [2976, 2975] := by
  intro r h hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl <;> revert h <;> decide

/-- Sub-step 1: the last element writes both registers; the typed tail reaches the poll. -/
theorem ld1_stepAt {L : Launch} {g : Nat} : (mach L g).StepAt (.ld 1) := by
  refine stepAt_typed (qt := mlaTags) ldNc_code rfl (fun _ => rfl) ?_
  rintro t e u ⟨hpc, hf, hs, ⟨a, hr, ha, hal⟩, ht⟩ - hfire
  obtain ⟨m, hm⟩ := tmpl_ncVec (A := AM) (L := L) (g := g) (m := ldNcM) rfl rfl rfl rfl rfl rfl
    rfl hr ha (by decide) hal (by rw [hpc]; exact ncAt)
  rw [show ldNc.op = .mem ldNcM from rfl, hm] at hfire
  obtain ⟨bs, -, rfl, hu⟩ := hfire
  cases hu
  unfold afterLoad
  cases hrb : rebuild 3 bs with
  | error f => exact .dead (by simp [mach, mlaNext, hrb]) (Core.Machine.dead_of_fault rfl)
  | ok v =>
    have hns : ¬ (t.sub + 1 < (MemAccess.regs ldNcM).length) := by simp [hs, ldNcM, MemAccess.regs]
    simp only [hns, ↓reduceIte]
    refine .follow (d' := .wait) (tailBlock L g) (by simp [mach, mlaNext, hrb]) (by simp [hpc])
      ?_ ?_
      (fun _ _ _ _ => trivial) ?_
    · simpa [setRegs_fault] using hf
    · exact envTyped_frame ht fun r hk => setRegs_regs_of_not_mem (tailIn_keys r hk)
    · intro t' hp hf' ht' _
      exact ⟨⟨hp, hf', ht'⟩, trivial⟩

/-- A `tcgen05.cp` site (`stepAt_next` + `fires_tcCp`) and its descriptor arithmetic run by
`pcc_unroll_run`. -/
theorem cp_stepAt {L : Launch} {g : Nat} : (mach L g).StepAt .cp := by
  refine stepAt_next (path := cpPath) (d' := .cpNext) cp_code rfl rfl cpPath_ok
    (fun _ _ hf => (Core.fires_tcCp hf).choose_spec.2) ?_
  rintro t e ⟨hpc, hf, x, hx⟩ - -
  refine ⟨rfl, ?_⟩
  apply Exists.intro
  constructor
  · simp only [cpPath, addS64, movImm]
    pcc_unroll_run [hx, hpc, PTX.next, AM, idealArith, approx, ncReadOnly,
      Assumption.ncReadOnly]
  · refine ⟨⟨by simp, by simp, ?_⟩, trivial⟩
    pcc_read_eval []
    exact ⟨_, rfl⟩

/-! NotEvent: no instruction of PTX 2429–2446 writes memory. -/

def isWr : EventClass → Bool
  | .store | .matrix | .tcAlloc => true
  | _ => false

def tailSlice : List Instr := (K.code.drop 2429).take 18

theorem tailSlice_ok : checkCodeSlice K 2429 tailSlice := by kernel_rfl

theorem tail_excl : checkSliceExcludes tailSlice isWr = true := by decide +kernel

theorem tail_noWrite {L : Launch} {g pc : Nat} {t : TState} {ins : Instr} {e : Event}
    {o : Option TState} (hc : K.code[pc]? = some ins) (hlo : 2429 ≤ pc) (hhi : pc < 2447)
    (hf : Fires pc (eventTmpl AM L g t ins.op) e o) : ¬ ∃ a bs, e.kind = .wr a bs :=
  not_event_of_slice (pred := fun k => ∃ a bs, k = .wr a bs) tailSlice_ok tail_excl
    (by rintro c k hin ⟨_, _, rfl⟩; cases c <;> simp_all [EventInClass, isWr])
    hlo (by rw [show tailSlice.length = 18 by decide +kernel]; omega) hc hf

end Mla

/-! ## 3. `FlashKdaFwd` -/

namespace Kda
open PTX.Kernels.FlashKdaFwd PTX.Kernels.FlashKdaFwd.Assumptions

abbrev K : Kernel := Decoded.kernel

/-- The ideal-real, approximate, BF16-narrowing and shared-pointer-bits assumptions. -/
noncomputable abbrev AK : List Assumption := [idealArith, approx, narrow, sharedBits]

/-- PTX 52: `elect.sync %r3417|%p3418, %r334` of the load pipeline's producer. -/
def electI : Instr :=
  { guard := none
    op := .warp ⟨.elect, none, [some 3417, some 3418], [], some (.reg 334)⟩ }

def movS32 (gd : Option (Nat × Bool)) (d : Nat) (src : Opnd) : Instr :=
  { guard := gd
    op := .move { kind := .scalar, ty := .int .s 32, dsts := [some d], srcs := [src] } }

/-- PTX 53–54: `@%p3418 mov.s32 %r333, 1; mov.s32 %r332, %r3417`. -/
def electTail : List (Nat × Instr) :=
  [(53, movS32 (some (3418, false)) 333 (.imm 1)), (54, movS32 none 332 (.reg 3417))]

theorem elect_code : K.code[52]? = some electI := by kernel_rfl

theorem electTail_ok : checkCodeTable K electTail := by kernel_rfl

def mmaSpec : MmaSpec :=
  { m := 16, n := 8, k := 16
    types := { a := .float .bf16, b := .float .bf16, c := .float .f32, d := .float .f32 } }

/-- PTX 2200: `mma.sync.aligned.m16n8k16.row.col.f32.bf16.bf16.f32` (zero accumulator). -/
def mmaI : MatrixInstr :=
  { op := .mma mmaSpec, dsts := [1188, 1189, 1190, 1191]
    srcs := [.reg 1162, .reg 1163, .reg 1164, .reg 1165, .reg 1166, .reg 1167, .reg 1168,
      .reg 1168, .reg 1168, .reg 1168] }

theorem mma_code : K.code[2200]? = some ⟨none, .matrix mmaI⟩ := by kernel_rfl

inductive KdaSt where
  | elect
  | shfl
  | mma
  | mma2

def KdaSt.pc : KdaSt → Nat
  | .elect => 52
  | .shfl => 55
  | .mma => 2200
  | .mma2 => 2201

def KdaSt.At (L : Launch) (g : Nat) : KdaSt → TState → Prop
  | .elect, t => t.pc = 52 ∧ t.fault = none ∧ t.sub = 0 ∧ t.acc = [] ∧
      (∃ bits, readBits L g t 32 (.reg 334) = .ok bits ∧
        electMember bits.toNat (laneOf L g)) ∧
      ∃ v, t.regs 333 = some v
  | .shfl, t => t.pc = 55 ∧ t.fault = none ∧ ∃ x, t.regs 332 = some (.bits 32 x)
  | .mma, t => t.pc = 2200 ∧ t.fault = none ∧ ∃ own, mmaOwn L g t mmaSpec mmaI.srcs = .ok own
  | .mma2, t => t.pc = 2201 ∧ t.fault = none ∧ True

/-- The received fragments rebuild four accumulator registers. -/
def RecvOk (recv : List (Option Byte)) : Prop :=
  (afterMatrix {} (MmaSpec.regBits mmaSpec.types.d) mmaI.dsts recv).fault = none

open Classical in
noncomputable def kdaNext : KdaSt → Event → Option (Option KdaSt)
  | .elect, _ => some (some .shfl)
  | .mma, ⟨_, .matrix _ _ recv⟩ => if RecvOk recv then some (some .mma2) else none
  | _, _ => some none

noncomputable def mach (L : Launch) (g : Nat) : SiteMachine .inline K AK L g where
  D := KdaSt
  init := .elect
  pc := KdaSt.pc
  AtD := KdaSt.At L g
  atD_pc {d _} h := by cases d <;> exact h.1
  atD_fault {d _} h := by cases d <;> exact h.2.1
  guardOk_sound _ h := by subst h; rfl
  inv _ := True
  next := kdaNext

/-- `elect.sync` (master `stepAt_of_post`) whose trailing `@%p mov` has a symbolic predicate,
stepped by `pcc_unroll_run` (`execInstr_guarded_sym`). -/
theorem elect_stepAt {L : Launch} {g : Nat} : (mach L g).StepAt .elect := by
  refine stepAt_of_post elect_code rfl rfl ?_
  rintro ⟨tpc, tregs, tcf, tsub, tacc, tf⟩ e u ⟨hpc, hf, hs, ha, ⟨bits, hm, hmem⟩, v, hv⟩ -
    hfire
  obtain ⟨inst, leader, rfl, hu⟩ := site_elect (A := AK) elect_code elect_code hm hmem hfire
  cases hu
  simp only at hpc hf hs ha hv
  subst hpc hf hs ha
  refine Post.lands (d' := KdaSt.shfl) rfl electTail_ok ?_
  apply Exists.intro
  constructor
  · simp only [electTail, movS32]
    pcc_unroll_run [hv, PTX.next, setReg, Function.update_apply, AK, idealArith, approx, narrow,
      narrowOperands, sharedBits,
      sharedBitsRule, swizzleShift, swizzleXor]
  · refine ⟨⟨rfl, rfl, ?_⟩, trivial⟩
    pcc_read_eval []
    exact ⟨_, rfl⟩

theorem setRegs_pc {t : TState} : ∀ {ds : List Nat} {vs : List Value},
    (setRegs t ds vs).pc = t.pc
  | [], _ => rfl
  | _ :: _, [] => rfl
  | d :: ds, v :: vs => by rw [setRegs, setRegs_pc (t := setReg t d v)]; rfl

/-- A matrix receive either rebuilds all registers (from any start state) or faults. -/
theorem afterMatrix_cases (t : TState) (w : Nat) (ds : List Nat) (recv : List (Option Byte)) :
    (∃ vs, afterMatrix t w ds recv = PTX.next (setRegs { t with sub := 0, acc := [] } ds vs) ∧
      afterMatrix {} w ds recv =
        PTX.next (setRegs { ({} : TState) with sub := 0, acc := [] } ds vs))
    ∨ ∃ f, (afterMatrix t w ds recv).fault = some f ∧
      (afterMatrix {} w ds recv).fault = some f := by
  unfold afterMatrix
  dsimp only
  split
  · split
    · exact .inl ⟨_, rfl, rfl⟩
    · exact .inr ⟨_, rfl, rfl⟩
  · exact .inr ⟨_, rfl, rfl⟩

/-- `mma.sync` via `Step.Matrix.stepAt_mma`: four received accumulator registers or a fault. -/
theorem mma_stepAt {L : Launch} {g : Nat} (hb : L.block % 32 = 0) : (mach L g).StepAt .mma := by
  refine stepAt_mma (s := mmaSpec) (path := []) mma_code (fun _ => rfl) hb rfl rfl
    checkCodeTable_nil ?_ ?_
  · rintro t ⟨-, -, own, h⟩ -
    exact ⟨own, h⟩
  · rintro t own ⟨hpc, hf, -⟩ - - recv
    rcases afterMatrix_cases t (MmaSpec.regBits mmaSpec.types.d) mmaI.dsts recv with
      ⟨vs, h1, h2⟩ | ⟨f, h1, h2⟩
    · have hr : RecvOk recv := by
        simp only [RecvOk, h2, PTX.next, setRegs_fault]
      rw [h1]
      refine .follow (d' := KdaSt.mma2) (by simp [mach, kdaNext, hr]) rfl ⟨?_, ?_, trivial⟩
        trivial
      · simp [PTX.next, setRegs_pc, hpc]
      · simp [PTX.next, setRegs_fault, hf]
    · have hr : ¬ RecvOk recv := by simp [RecvOk, h2]
      exact .of_fault (by simp [mach, kdaNext, hr]) h1

def intI (op : IntOp) (ty : DType) (d : Nat) (srcs : List Opnd) : Instr :=
  { guard := none, op := .int { op := op, ty := ty, dsts := [some d], srcs := srcs } }

/-- PTX 423–425: CuTe's `Swizzle<1,4,3>` on a generic shared pointer of the FP32 state. -/
def swzPath : List (Nat × Instr) :=
  [(423, intI .shr (.int .u 64) 2297 [.reg 2296, .imm 3]),
    (424, intI .and (.int .b 64) 2298 [.reg 2297, .imm 16]),
    (425, intI .xor (.int .b 64) 2299 [.reg 2298, .reg 2296])]

theorem swzPath_ok : checkCodeTable K swzPath := by kernel_rfl

/-- The kernel-local shift and XOR keep the pointer's shared-space tag through PTX 423–425. -/
theorem swizzle_run {L : Launch} {g : Nat} {t : TState} {o c : Nat} {off : BitVec 64}
    (hpc : t.pc = 423) (hf : t.fault = none)
    (hp : t.regs 2296 = some (.ptr 64 true (.shared o c) off))
    (hb : (off >>> 3) &&& 16#64 = 0) :
    ∃ t', execPath AK L g swzPath t = some t' ∧ t'.pc = 426 ∧
      t'.regs 2299 = some (.ptr 64 true (.shared o c) off) := by
  apply Exists.intro
  refine ⟨?_, ?_, ?_⟩
  · simp only [swzPath, intI]
    pcc_unroll_run [AK, idealArith, approx, narrow, narrowOperands, sharedBits, sharedBitsRule,
      swizzleShift, swizzleXor, Assumption.FloatForm.ofOp, Assumption.ApproxForm.ofOp,
      hp, hpc, Arith.truncBits_64, hb]
  · rfl
  · rfl

end Kda

/-! ## 4. `FlashAttn4Fwd` -/

namespace Fa4
open PTX.Kernels.FlashAttn4Fwd PTX.Kernels.FlashAttn4Fwd.Assumptions

abbrev K : Kernel := Decoded.kernel

noncomputable abbrev AF : List Assumption := [idealArith, approx]

/-- PTX 657–664: the eight `@%p5355 tcgen05.mma.cta_group::2.kind::f16` of `S = Q Kᵀ`. -/
def faMma (k : Nat) : Instr :=
  { guard := some (5355, false)
    op := .tcMma { group := .two, kind := .f16, d := 5357, a := .smem (.reg (5343 + k))
                   bdesc := .reg (5363 + k), idesc := .reg 5351, mask := List.replicate 8 (.imm 0)
                   enableD := .imm (if k = 0 then 0 else 1) } }

theorem faMma_code : ∀ k : Fin 8, K.code[657 + k.1]? = some (faMma k.1) := by
  intro k; fin_cases k <;> kernel_rfl

/-- Any continuing `tcgen05.mma` event resumes at the next instruction. -/
theorem fires_tcMma_next {A : List Assumption} {L : Launch} {g pc : Nat} {t u : TState}
    {e : Event} {m : TcMmaInstr} (hf : Fires pc (eventTmpl A L g t (.tcMma m)) e (some u)) :
    u = PTX.next t := by
  have hm : EventFrame.CallbackFrame (fun x => x = PTX.next t)
      (eventTmpl A L g t (.tcMma m)) := by
    simp only [eventTmpl, tcTmpl]
    unfold mmaTmpl
    split
    all_goals first
      | exact True.intro
      | (apply EventFrame.ofExec_frame
         all_goals repeat' first
           | rfl
           | exact True.intro
           | (apply EventFrame.allOk_bind; intro v)
           | split)
  exact EventFrame.callbackFrame_fires (P := fun x => x = PTX.next t) hm hf

/-- PTX 2547: the sources of the last `tcgen05.st.32x32b` of the rescaled `O` tile, read from the
decoded program. -/
def stSrcs : List Opnd :=
  match (K.code[2547]?).map Instr.op with
  | some (.tcSt _ ss _) => ss
  | _ => []

theorem st_code : K.code[2547]? = some ⟨none, .tcSt 1095 stSrcs .s32x32b⟩ := by kernel_rfl

theorem arrive_code : K.code[4895]? = some ⟨none, .barArrive (.imm 2) (.imm 416) true⟩ := by
  kernel_rfl

theorem ret_code : K.code[4896]? = some ⟨none, .ret⟩ := by kernel_rfl

inductive FaSt where
  | mma (k : Fin 8)
  | elect
  | st
  | waitSt
  | arrive
  | done

def FaSt.pc : FaSt → Nat
  | .mma k => 657 + k.1
  | .elect => 665
  | .st => 2547
  | .waitSt => 2548
  | .arrive => 4895
  | .done => 4896

def FaSt.At : FaSt → TState → Prop
  | .mma k, t => t.pc = 657 + k.1 ∧ t.fault = none ∧ t.regs 5355 = some (.pred true)
  | d, t => t.pc = d.pc ∧ t.fault = none ∧ True

def FaSt.guard : FaSt → Option (Nat × Bool) → Prop
  | .mma _, gd => gd = some (5355, false)
  | _, gd => gd = none

def faNext : FaSt → Event → Option (Option FaSt)
  | .mma k, _ => some (some (if h : k.1 + 1 < 8 then .mma ⟨k.1 + 1, h⟩ else .elect))
  | .st, _ => some (some .waitSt)
  | .arrive, _ => some (some .done)
  | _, _ => some none

noncomputable def mach (L : Launch) (g : Nat) : SiteMachine .inline K AF L g where
  D := FaSt
  init := .mma 0
  pc := FaSt.pc
  AtD := FaSt.At
  atD_pc {d _} h := by cases d <;> exact h.1
  atD_fault {d _} h := by cases d <;> exact h.2.1
  guardOk := FaSt.guard
  guardOk_sound {d _ _} h hg := by
    cases d <;> simp only [FaSt.guard] at hg <;> subst hg
    · simp [guardHolds, readReg, h.2.2, pure, Except.pure, bind, Except.bind]
    all_goals rfl
  inv _ := True
  next := faNext

/-- A guarded `@%p5355 tcgen05.mma` whose successor is guarded by the same predicate:
`stepAt_ite` with an empty `pre` (fire branch at the next MMA, skip branch impossible). -/
theorem mma_stepAt {L : Launch} {g : Nat} (k : Fin 7) : (mach L g).StepAt (.mma k.castSucc) := by
  have hc := faMma_code k.castSucc
  have hg := faMma_code k.succ
  refine stepAt_ite (gpc := 657 + (k.1 + 1)) (pre := []) (rest := []) (dT := .mma k.succ)
    (dF := .elect) hc rfl rfl (p := 5355) (neg := false) (gop := (faMma (k.1 + 1)).op)
    (hg.trans rfl) checkCodeTable_nil checkCodeTable_nil
    (fun _ _ hf => fires_tcMma_next hf) ?_
  rintro t e ⟨hpc, hf, hp⟩ - -
  refine ⟨_, true, rfl, by simp [PTX.next, hpc]; omega, hf, hp, fun _ => ?_, fun h => ?_⟩
  · refine ⟨by
    simp only [mach, faNext, Fin.val_castSucc]
    split
    · rfl
    · omega, ⟨by simp [PTX.next, hpc]; omega, hf, hp⟩, trivial⟩
  · simp at h

/-- The last MMA of the chain falls through to the commit's `elect.sync` (`stepAt_next`). -/
theorem mma_last {L : Launch} {g : Nat} : (mach L g).StepAt (.mma 7) := by
  refine stepAt_next (path := []) (d' := .elect) (faMma_code 7) rfl rfl checkCodeTable_nil
    (fun _ _ hf => fires_tcMma_next hf) ?_
  rintro t e ⟨hpc, hf, -⟩ - -
  exact ⟨rfl, _, rfl, ⟨by simp [PTX.next, hpc, FaSt.pc], hf, trivial⟩, trivial⟩

/-- `tcgen05.st` (`stepAt_tcSt`, no `tcStWaitLd` hook in `AF`) followed by `tcgen05.wait::st`. -/
theorem st_stepAt {L : Launch} {g : Nat} : (mach L g).StepAt .st := by
  refine stepAt_tcSt (path := []) (d' := .waitSt) st_code rfl checkCodeTable_nil
    (fun _ _ => by simp [AF, idealArith, approx, Assumption.idealReal, Assumption.approxExact])
    ?_
  rintro t e ⟨hpc, hf, -⟩ - -
  exact ⟨rfl, _, rfl, ⟨by simp [PTX.next, hpc, FaSt.pc], hf, trivial⟩, trivial⟩

/-- The softmax warpgroup's final `bar.arrive 2, 416` (`stepAt_next` + `fires_async_next`). -/
theorem arrive_stepAt {L : Launch} {g : Nat} : (mach L g).StepAt .arrive := by
  refine stepAt_next (path := []) (d' := .done) arrive_code rfl rfl checkCodeTable_nil
    (fun _ _ hf => Core.fires_async_next (op := .barArrive (.imm 2) (.imm 416) true) trivial hf) ?_
  rintro t e ⟨hpc, hf, -⟩ - -
  exact ⟨rfl, _, rfl, ⟨by simp [PTX.next, hpc, FaSt.pc], hf, trivial⟩, trivial⟩

theorem done_stepAt {L : Launch} {g : Nat} : (mach L g).StepAt .done :=
  stepAt_exit ret_code (.inl rfl) rfl

/-! ### 4b. Packed `.f32x2` exponent-argument block (PTX 1866–1964, `TypedRun`) -/

def idealF : List Assumption.FloatForm :=
  [.add .f32, .mul .f32, .subRn .f32, .addRnF32x2, .subRnF32x2, .fmaRnF32x2, .mulF32x2, .max .f32,
    .setp .f32, .setpInf .f32, .cvtRnF16x2F32]

theorem opRules {L : Launch} {g : Nat} {s : TState} {op : Op} :
    TypedOpRules AF L g s op idealF idealF [] where
  idealAt f hf op' hof e he := by
    rw [execLocalA_noSegment (by
      intro a hm
      simp only [AF, List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl <;> rfl)]
    have : idealArith.localRule L g s op' = some e := by
      unfold idealArith
      rw [Assumption.idealReal_localRule_of hof hf, he]
    simp [execLocalRule, this]
  approxAt _ hf := by simp at hf
  declineAt f hf hof hn := by
    rw [execLocalA_noSegment (by
      intro a hm
      simp only [AF, List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl <;> rfl)]
    apply execLocalRule_of_none
    intro a ha
    simp only [AF, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl
    · simp [idealArith, Assumption.idealReal, hof, hn]
    · cases ha : Assumption.ApproxForm.ofOp op with
      | none => simp [approx, Assumption.approxExact, ha]
      | some f' => simp [floatForm_none_of_approx ha] at hof
  core hf ha := by
    rw [execLocalA_noSegment (by
      intro a hm
      simp only [AF, List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl <;> rfl)]
    apply execLocalRule_of_none
    intro a hm
    simp only [AF, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl
    · simp [idealArith, Assumption.idealReal, hf]
    · simp [approx, Assumption.approxExact, ha]

def fmaPath : List (Nat × Instr) := pathOfPcs K (List.range' 1866 99)

/-- The 64 scores packed in pairs, read by the path's `mov.b64 {lo, hi}` packs. -/
def fmaScores : List Nat :=
  (fmaPath.flatMap fun e => match e.2.op with
    | .move m => if m.kind == .pack then m.srcs.filterMap (fun | .reg r => some r | _ => none)
      else []
    | _ => []).filter (· != 1685)

def fmaIn (score : VTag) : List (Nat × VTag) :=
  [(1685, .float .f32), (4109, .floatPair .f32)] ++ fmaScores.map (·, score)

def fmaWrites : List Nat := fmaPath.flatMap fun e => instrWrites e.2

def fmaOut : List (Nat × VTag) := [(1748, .float .f32), (1749, .float .f32)]

/-- Live lanes: 32 ideal `fma.rn.f32x2` with packing and unpacking type-check in one pass. -/
theorem fma_accept :
    checkTypedIdealPathWith idealF [] (fmaIn (.float .f32)) fmaPath fmaWrites fmaOut [] idealF =
      true := by
  decide +kernel

/-- A dead score word has a concrete FP32 encoding, and FMA may produce an opaque NaN. -/
def fmaDeadOut : List (Nat × VTag) := fmaOut.map fun (r, _) => (r, .floatData .f32)

/-- An arbitrary `.dat 4` could be a slice whose pack reconstructs a non-FP32 pair. -/
theorem fmaDead_dat_rejected :
    checkTypedIdealPathWith idealF [] (fmaIn (.dat 4)) fmaPath fmaWrites fmaDeadOut [] idealF =
      false := by
  decide +kernel

noncomputable def fmaDeadBlock (L : Launch) (g : Nat) :
    TypedBlock K AF L g 1866 1965 (fmaIn (.bits 32)) fmaDeadOut where
  path := fmaPath
  writes := fmaWrites
  ideal := idealF
  decline := idealF
  code := checkCodeTable_pathOfPcs K _
  start := .inl (by kernel_rfl)
  finish := by kernel_rfl
  accept := by decide +kernel
  ruleSound := by simp
  opSound _ _ _ _ _ _ := opRules

theorem fmaDead_run {L : Launch} {g : Nat} {t : TState}
    (hpc : t.pc = 1866) (hf : t.fault = none) (ht : EnvTyped (fmaIn (.bits 32)) t) :
    ∃ u, run K AF L g (fmaDeadBlock L g).path.length t = some u ∧ u.pc = 1965 ∧
      u.fault = none ∧ EnvTyped fmaDeadOut u ∧
      (∀ r, r ∉ (fmaDeadBlock L g).writes → u.regs r = t.regs r) :=
  (fmaDeadBlock L g).sound hpc hf ht fun _ _ _ _ => trivial

noncomputable def fmaBlock (L : Launch) (g : Nat) :
    TypedBlock K AF L g 1866 1965 (fmaIn (.float .f32)) fmaOut where
  path := fmaPath
  writes := fmaWrites
  ideal := idealF
  decline := idealF
  code := checkCodeTable_pathOfPcs K _
  start := .inl (by kernel_rfl)
  finish := by kernel_rfl
  accept := fma_accept
  ruleSound := by simp
  opSound _ _ _ _ _ _ := opRules

theorem fma_run {L : Launch} {g : Nat} {t : TState} (hpc : t.pc = 1866) (hf : t.fault = none)
    (ht : EnvTyped (fmaIn (.float .f32)) t) :
    ∃ t', run K AF L g (fmaBlock L g).path.length t = some t' ∧ t'.pc = 1965 ∧
      t'.fault = none ∧ EnvTyped fmaOut t' ∧
      (∀ r, r ∉ (fmaBlock L g).writes → t'.regs r = t.regs r) :=
  (fmaBlock L g).sound hpc hf ht fun _ _ _ _ => trivial

end Fa4

/-! ## 5. `TmlFa4Fwd` -/

namespace Tml
open PTX.Kernels.TmlFa4Fwd PTX.Kernels.TmlFa4Fwd.Assumptions

abbrev K : Kernel := Decoded.kernel

noncomputable abbrev AT : List Assumption := [idealArith, approx]

/-- The `cp.async` sites of the K/V tile loader: the second copy of row `k` (PTX 551 + 8k). -/
def cpPc (k : Fin 8) : Nat := 551 + 8 * k.1

def cpOp (k : Fin 8) : Op := ((K.code[cpPc k]?).map Instr.op).getD .trap

def isCpAsync : Op → Bool
  | .cpAsync .. => true
  | _ => false

theorem asyncAdvances {op : Op} (h : isCpAsync op = true) : Core.AsyncAdvancesOp op := by
  cases op <;> simp_all [isCpAsync, Core.AsyncAdvancesOp]

theorem cpAsync_nonLocal {op : Op} (h : isCpAsync op = true) : op.isLocal = false := by
  cases op <;> simp_all [isCpAsync, Op.isLocal]

theorem cp_code : ∀ k : Fin 8,
    K.code[cpPc k]? = some ⟨none, cpOp k⟩ ∧ isCpAsync (cpOp k) = true := by
  intro k
  fin_cases k <;> exact ⟨by kernel_rfl, by kernel_rfl⟩

/-- Row `k` of the unrolled family: `setp.gt.s32 %p(125+k), %r1852, 8(k+1)`. -/
def setpI (k : Fin 8) : Instr :=
  { guard := none
    op := .int { op := .setp .gt none, ty := .int .s 32, dsts := [some (125 + k.1)]
                 srcs := [.reg 1852, .imm (8 * (k.1 + 1))] } }

def spec : UnrollSpec (Fin 8) where
  tmpl k := [(cpPc k + 1, setpI k)]
  rows := List.finRange 8

/-- One certificate for all eight rows. -/
theorem spec_code : checkUnrollCode K spec := by kernel_rfl

theorem commit_code : K.code[673]? = some ⟨none, .cpAsyncCommit⟩ := by kernel_rfl

inductive TmlSt where
  | cp (k : Fin 8)
  | shfl (k : Fin 8)
  | commit
  | arrive
  | spill
  | reload

def TmlSt.pc : TmlSt → Nat
  | .cp k => cpPc k
  | .shfl k => cpPc k + 2
  | .commit => 673
  | .arrive => 674
  | .spill => 534
  | .reload => 525

/-- The first iteration of the spill loop: `%p5` holds, `%rd7295` is a `.local` pointer. -/
def SpillAt (t : TState) : Prop :=
  t.regs 5 = some (.pred true) ∧
    ∃ gen o off, t.regs 7295 = some (.ptr 64 gen (.local o) off) ∧
    (off.toNat : Int) + 4 < 2 ^ 32

def TmlSt.At : TmlSt → TState → Prop
  | .cp k, t => t.pc = cpPc k ∧ t.fault = none ∧ ∃ x, t.regs 1852 = some (.bits 32 x)
  | .shfl k, t =>
    t.pc = cpPc k + 2 ∧ t.fault = none ∧ ∃ b, t.regs (125 + k.1) = some (.pred b)
  | .spill, t => t.pc = 534 ∧ t.fault = none ∧ SpillAt t
  | .reload, t => t.pc = 525 ∧ t.fault = none ∧ ∃ v, t.regs 7536 = some v
  | d, t => t.pc = d.pc ∧ t.fault = none ∧ True

def tmlNext : TmlSt → Event → Option (Option TmlSt)
  | .cp k, _ => some (some (.shfl k))
  | .commit, _ => some (some .arrive)
  | _, _ => some none

noncomputable def mach (L : Launch) (g : Nat) : SiteMachine .deferred K AT L g where
  D := TmlSt
  init := .cp 0
  pc := TmlSt.pc
  AtD := TmlSt.At
  atD_pc {d _} h := by cases d <;> exact h.1
  atD_fault {d _} h := by cases d <;> exact h.2.1
  guardOk_sound _ h := by subst h; rfl
  inv _ := True
  next := tmlNext

/-- Row `k` of the `cp.async` family: `fires_async_next` + the row's trailing `setp`, run by
`pcc_unroll_run` with a symbolic destination `%p(125+k)` and immediate `8(k+1)`. -/
theorem cp_stepAt {L : Launch} {g : Nat} (k : Fin 8) : (mach L g).StepAt (.cp k) := by
  obtain ⟨hc, hcp⟩ := cp_code k
  refine stepAt_next (path := spec.tmpl k) (d' := .shfl k) hc (cpAsync_nonLocal hcp) rfl
    (unroll_table spec_code (List.mem_finRange k))
    (fun _ _ hf => Core.fires_async_next (asyncAdvances hcp) hf) ?_
  rintro t e ⟨hpc, hf, x, hx⟩ - -
  refine ⟨rfl, ?_⟩
  apply Exists.intro
  constructor
  · simp only [spec, setpI]
    pcc_unroll_run [hx, hpc, PTX.next, AT, idealArith, approx]
  · refine ⟨⟨by simp, by simp, ?_⟩, trivial⟩
    pcc_read_eval []
    exact ⟨_, rfl⟩

/-- The `cp.async.commit_group` that closes the K/V tile (`stepAt_advance`). -/
theorem commit_stepAt {L : Launch} {g : Nat} : (mach L g).StepAt .commit := by
  refine stepAt_advance (path := []) (d' := .arrive) commit_code rfl rfl checkCodeTable_nil
    (fun _ _ => by rw [Core.cpAsyncCommit_tmpl]; rfl) ?_
  rintro t e ⟨hpc, hf, -⟩ - -
  exact ⟨rfl, _, rfl, ⟨by simp [PTX.next, hpc, TmlSt.pc], hf, trivial⟩, trivial⟩

/-! ### 5b. `.local` spill store (PTX 534) and its loop back-edge to the reload at 525 -/

def spillM : MemAccess :=
  { kind := .store, space := some .local, sem := .weak, elem := .int .b 64
    addr := { base := .reg 7545 64, off := 0 }, srcs := [.reg 7543] }

theorem spill_code : K.code[534]? = some ⟨none, .mem spillM⟩ := by kernel_rfl

def movI (ty : DType) (d : Nat) (c : Int) : Instr :=
  { guard := none, op := .move { kind := .scalar, ty := ty, dsts := [some d], srcs := [.imm c] } }

/-- PTX 535–537, 522–524: `mov.b64 %rd9535, 1; mov.pred %p773, 0; @%p5 bra 522;
mov.pred %p5, %p773; shl.b64 %rd7535, %rd9535, 2; add.s64 %rd7536, %rd7295, %rd7535`. -/
def movR (ty : DType) (d a : Nat) : Instr :=
  { guard := none, op := .move { kind := .scalar, ty := ty, dsts := [some d], srcs := [.reg a] } }

def intOp (op : IntOp) (ty : DType) (d : Nat) (srcs : List Opnd) : Instr :=
  { guard := none, op := .int { op := op, ty := ty, dsts := [some d], srcs := srcs } }

def spillPath : List (Nat × Instr) :=
  [(535, movI (.int .b 64) 9535 1), (536, movI .pred 773 0),
    (537, { guard := some (5, false), op := .bra 522 false }), (522, movR .pred 5 773),
    (523, intOp .shl (.int .b 64) 7535 [.reg 9535, .imm 2]),
    (524, intOp .add (.int .s 64) 7536 [.reg 7295, .reg 7535])]

theorem spillPath_ok : checkCodeTable K spillPath := by kernel_rfl

/-- `st.local.b64`: the spill site's continuation is Core's `afterStore` (generic `fires_st`,
which also covers `.local`, unlike the direct global/shared template lemmas). -/
theorem spill_fires {L : Launch} {g : Nat} {t u : TState} {e : Event}
    (hf : Fires 534 (eventTmpl AT L g t (.mem spillM)) e (some u)) :
    ∃ r bs, e = ⟨534, .wr r bs⟩ ∧ u = { t with pc := t.pc + 1, sub := 0 } := by
  obtain ⟨r, bs, he, rfl⟩ := Core.fires_st rfl hf
  refine ⟨r, bs, he, ?_⟩
  simp [afterStore, spillM]

/-- The spill site in the machine: the loop back-edge is followed by a separate machine state. -/
theorem spill_stepAt {L : Launch} {g : Nat} : (mach L g).StepAt .spill :=
  stepAt_of_post spill_code rfl rfl fun _ _ _ => .stop rfl

/-- From the spill's continuation, `pcc_unroll_step` runs `mov.b64`, `mov.pred`, the taken
back-edge `@%p5 bra 522` (predicate from the state), `mov.pred` and `shl.b64`. -/
theorem spill_backedge {L : Launch} {g : Nat} {t : TState} (hpc : t.pc = 534)
    (hf : t.fault = none) (hp5 : t.regs 5 = some (.pred true)) :
    ∃ t', execPath AT L g (spillPath.take 5) { t with pc := t.pc + 1, sub := 0 } = some t' ∧
      t'.pc = 524 ∧
      ∃ x, t'.regs 7535 = some (.bits 64 x) := by
  apply Exists.intro
  refine ⟨?_, ?_, ?_⟩
  · simp only [spillPath, movI, movR, intOp, List.take]
    rw [execPath_over (by exact hf)]
    iterate 5 pcc_unroll_step [hp5, hpc, AT, idealArith, approx]
    rfl
  · rfl
  · exact ⟨_, rfl⟩

/-- PTX 524 preserves the local pointer's owner and advances its offset by four bytes. -/
theorem local_address_run {L : Launch} {g owner : Nat} {t : TState}
    (hpc : t.pc = 524) (hf : t.fault = none)
    (hp : t.regs 7295 = some (.ptr 64 true (.local owner) 64#64))
    (hd : t.regs 7535 = some (.bits 64 4#64)) :
    ∃ u, execPath AT L g (spillPath.drop 5) t = some u ∧ u.pc = 525 ∧
      u.regs 7536 = some (.ptr 64 true (.local owner) 68#64) := by
  have hsign : toSigned 64 4#64 = 4 := by decide +kernel
  apply Exists.intro
  refine ⟨?_, ?_, ?_⟩
  · simp only [spillPath, intOp, List.drop]
    pcc_unroll_run [AT, idealArith, approx, hp, hd, hpc, hsign, Arith.truncBits_64]
  · rfl
  · rfl

end Tml

/-! ## 6. Stage 2.1 Base-Layer Regressions -/

namespace Stage21

/-! ### 6a. `VTag.floatOrNegInf`: `-∞`-aware `selp.f32`/`add.rn.f32`/`max.f32` (no decline) -/

def negInfIdeal : List Assumption.FloatForm := [.add .f32, .max .f32]

noncomputable abbrev ANegInf : List Assumption :=
  [Assumption.idealReal "negInfIdeal" { float := negInfIdeal } "regression"]

def negInfCode : List Instr :=
  [⟨none, .int {
      op := .selp, ty := .float .f32, dsts := [some 2],
      srcs := [.reg 1, .f32imm 0xFF800000, .reg 0] }⟩,
    ⟨none, .float {
      op := .add, ty := ⟨.f32, 1⟩, rnd := some .rn, dsts := [some 3],
      srcs := [.reg 2, .reg 1] }⟩,
    ⟨none, .float {
      op := .max, ty := ⟨.f32, 1⟩, dsts := [some 4],
      srcs := [.reg 3, .reg 1] }⟩]

def negInfK : Kernel := { name := "negInf", params := [], code := negInfCode }

def negInfPath : List (Nat × Instr) :=
  (List.range 3).map fun i => (i, negInfCode.getD i ⟨none, .trap⟩)

def negInfIn : List (Nat × VTag) := [(0, .pred), (1, .float .f32)]
def negInfOut : List (Nat × VTag) := [(2, .floatOrNegInf), (3, .floatOrNegInf), (4, .floatOrNegInf)]

/-- `decline := []` certifies that `-∞`-aware `add.f32` and `max.f32` never decline. -/
theorem negInf_accept :
    checkTypedIdealPathWith negInfIdeal [] negInfIn negInfPath [2, 3, 4] negInfOut [] [] =
      true := by
  decide +kernel

noncomputable def negInfBlock (L : Launch) (g : Nat) :
    TypedBlock negInfK ANegInf L g 0 3 negInfIn negInfOut where
  path := negInfPath
  writes := [2, 3, 4]
  ideal := negInfIdeal
  code := by kernel_rfl
  start := .inl rfl
  finish := rfl
  accept := negInf_accept
  ruleSound := by simp
  opSound _ _ _ _ s _ :=
    { idealAt := fun f hf op' hof e he => by
        rw [execLocalA_noSegment (fun a ha => by
          rcases List.mem_singleton.mp ha with rfl; rfl)]
        have h1 : (Assumption.idealReal "negInfIdeal" { float := negInfIdeal }
            "regression").localRule L g s op' = some e := by
          rw [Assumption.idealReal_localRule_of hof hf, he]
        simp [ANegInf, execLocalRule, h1]
      approxAt := fun _ hf => by simp at hf
      declineAt := fun _ hf => by simp at hf
      core := fun hf _ => by
        rw [execLocalA_noSegment (fun a ha => by
          rcases List.mem_singleton.mp ha with rfl; rfl)]
        apply execLocalRule_of_none
        intro a ha
        rcases List.mem_singleton.mp ha with rfl
        simp [Assumption.idealReal, hf] }

theorem negInf_run {L : Launch} {g : Nat} {t : TState} (hpc : t.pc = 0) (hf : t.fault = none)
    (ht : EnvTyped negInfIn t) :
    ∃ u, run negInfK ANegInf L g 3 t = some u ∧ u.pc = 3 ∧ u.fault = none ∧
      EnvTyped negInfOut u ∧ (∀ r, r ∉ [2, 3, 4] → u.regs r = t.regs r) :=
  (negInfBlock L g).sound hpc hf ht fun _ _ _ _ => trivial

/-! ### 6b. `TypedRun` extensions: `prmt`, `popc`, `localSym`, `mov.b128` pack, sink unpack,
`griddepcontrol` -/

def extCode : List Instr :=
  [⟨none, .int {
      op := .prmt none, ty := .int .b 32, dsts := [some 10],
      srcs := [.reg 1, .reg 2, .reg 3] }⟩,
    ⟨none, .int { op := .popc, ty := .int .b 32, dsts := [some 11], srcs := [.reg 10] }⟩,
    ⟨none, .move {
      kind := .scalar, ty := .int .b 64, dsts := [some 12],
      srcs := [.localSym 0] }⟩,
    ⟨none, .move {
      kind := .pack, ty := .int .b 128, dsts := [some 13],
      srcs := [.reg 4, .reg 12] }⟩,
    ⟨none, .move {
      kind := .unpack, ty := .int .b 64, dsts := [some 14, none],
      srcs := [.reg 4] }⟩,
    ⟨none, .misc (.gridDep true)⟩]

def extK : Kernel := { name := "ext", params := [], code := extCode }

def extPath : List (Nat × Instr) :=
  (List.range 6).map fun i => (i, extCode.getD i ⟨none, .trap⟩)

def extIn : List (Nat × VTag) :=
  [(1, .bits 32), (2, .bits 32), (3, .bits 32), (4, .bits 64)]

def extOut : List (Nat × VTag) :=
  [(10, .bits 32), (11, .bits 32), (12, .bits 64), (13, .dat 16), (14, .bits 32)]

theorem ext_accept :
    checkTypedIdealPathWith [] [] extIn extPath [10, 11, 12, 13, 14] extOut = true := by
  decide +kernel

noncomputable def extBlock (L : Launch) (g : Nat) :
    TypedBlock extK [] L g 0 6 extIn extOut where
  path := extPath
  writes := [10, 11, 12, 13, 14]
  code := by kernel_rfl
  start := .inl rfl
  finish := rfl
  accept := ext_accept
  ruleSound := by simp
  opSound _ _ _ _ _ _ :=
    ⟨by simp, by simp, by simp, fun hf _ => execLocalA_eq_execLocal_of_plainNonFloat hf⟩

theorem ext_run {L : Launch} {g : Nat} {t : TState} (hpc : t.pc = 0) (hf : t.fault = none)
    (ht : EnvTyped extIn t) :
    ∃ u, run extK [] L g 6 t = some u ∧ u.pc = 6 ∧ u.fault = none ∧
      EnvTyped extOut u ∧ (∀ r, r ∉ [10, 11, 12, 13, 14] → u.regs r = t.regs r) :=
  (extBlock L g).sound hpc hf ht fun _ _ _ _ => trivial

/-! ### 6c. 2D/3D grid SReg lemmas & signed `div.s32` in `Lemmas.V5.Arith` -/

theorem grid_sreg_3d_2d {L : Launch} (g : Nat)
    (h1d : L.ntid.y = 1 ∧ L.ntid.z = 1) (hb : L.ntid.prod = L.block)
    (hs : L.clusterSize.val = 1) (hd : L.clusterNctaid = ⟨1, 1, 1⟩)
    (hp : L.clusterPlaces = ClusterPlace.uniform L.nctaid L.clusterNctaid)
    (hz : L.nctaid.z = 1) :
    sregValue L g ⟨.tid, some .x⟩ = some (g % L.block) ∧
    sregValue L g ⟨.ctaid, some .x⟩ = some (g / L.block / L.nctaid.y) ∧
    sregValue L g ⟨.ctaid, some .y⟩ = some (g / L.block % L.nctaid.y) ∧
    sregValue L g ⟨.ctaid, some .z⟩ = some (g / L.block % L.nctaid.z) :=
  ⟨Arith.sreg_tid_x_1d g h1d hb,
    Arith.sreg_ctaid_x_2d g hs hd hp hz,
    Arith.sreg_ctaid_y_2d g hs hd hp hz,
    Arith.sreg_ctaid_z_3d g hs hd hp⟩

theorem div_s32_smoke {a b : Nat} (ha : a < 2 ^ 31) (hb0 : 0 < b) (hb : b < 2 ^ 31) :
    intDiv .s 32 (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = .ok ((a / b : Nat) : Int) :=
  Arith.intDiv_s32 ha hb0 hb

/-! ### 6d. `PlainNonFloatOffSeg` and `step_pairEvenAt` in `Lemmas.V5.Core.Exec` -/

def peInstr (d a : Nat) : Instr :=
  ⟨none, .int ⟨.and, .int .b 32, false, [some d], [.reg a, .imm Assumption.peerBitMask]⟩⟩

noncomputable abbrev peAssumps (K : Kernel) : List Assumption :=
  [Assumption.idealReal "id" { float := [.add .f32] } "test",
    Assumption.approxExact "ap" [.ex2 .f32] "test",
    Assumption.pairEvenAt K "pe" [10] "test"]

theorem offSeg_plain_dispatch {K : Kernel} {L : Launch} {g : Nat} {t : TState}
    (hpc : t.pc = 5) :
    execLocalA (peAssumps K) L g t
      (.int ⟨.add, .int .u 32, false, [some 1], [.reg 2, .imm 1]⟩) =
      execLocal L g t (.int ⟨.add, .int .u 32, false, [some 1], [.reg 2, .imm 1]⟩) :=
  Core.execLocalA_eq_execLocal_of_not_mem (A := peAssumps K) (hpc := by simp [hpc])

theorem pairEven_tau_smoke {K : Kernel} {L : Launch} {g d a w even : Nat} {t : TState}
    {x : BitVec 64} (hf : t.fault = none) (hpc : t.pc = 10) (hsub : t.sub = 0)
    (hc : K.code[10]? = some (peInstr d a)) (hr : t.regs a = some (.bits w x))
    (hoff : (truncBits 32 x).toNat < 2 ^ 24)
    (hcl : L.clusterSizeOf (g / L.block) % 2 = 0)
    (hp : L.peerCta (g / L.block) (L.rankOfCta (g / L.block) / 2 * 2) = some even) :
    Tau K (peAssumps K) L g t
      (PTX.next (setReg t d (.ptr 32 false (.shared (g / L.block) even)
        (BitVec.ofNat 64 (truncBits 32 x).toNat)))) := by
  have h1 : Core.SegFreeAt
      [Assumption.idealReal "id" { float := [.add .f32] } "test",
        Assumption.approxExact "ap" [.ex2 .f32] "test"] L g t := by
    intro b hb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl <;> rfl
  exact Core.step_pairEvenAt (A₁ := [Assumption.idealReal "id" { float := [.add .f32] } "test",
    Assumption.approxExact "ap" [.ex2 .f32] "test"]) (A₂ := [])
    hf h1 (by simp [hpc]) hsub (by simpa [hpc, peInstr] using hc) hr hoff hcl hp

/-! ### 6e. `LocalMem.local_write_owner` and `local_read_from_lastStore` smoke check -/

theorem local_write_owner_smoke {K : Kernel} {A : List Assumption} {L : Launch}
    {mem0 : Mem0} {X : Execution} (hX : Consistent L K A mem0 X)
    {w : AsyncCopy.Ref} {a : Acc} {bs : List Byte} {l : Loc}
    (hw : X.MemWrites w a bs) (hl : l.space = .local) (hc : a.Covers l) :
    ∃ j, w = .thread (l.cta, j) ∧ X.Access (l.cta, j) a true :=
  Domain.local_write_owner hX hw hl hc

theorem local_read_lastStore_smoke {K : Kernel} {A : List Assumption} {L : Launch}
    {mem0 : Mem0} {X : Execution} (hX : Consistent L K A mem0 X)
    {g base k0 k1 : Nat} {v : BitVec 64} {bs : List (Option Byte)} {dst a : Acc}
    (hwe : k0 < k1)
    (hdst : dst.loc = ⟨.local, g, base⟩ ∧ dst.size = 4)
    (ha : a.loc = ⟨.local, g, base⟩ ∧ a.size = 4)
    (hw : X.Writes (g, k0) dst (Value.bits 32 v).toBytes)
    (hr : X.Reads (g, k1) a bs)
    (hno : ∀ j d, k0 < j → j < k1 → X.Access (g, j) d true →
      ∀ k < 4, ¬ d.Covers ⟨.local, g, base + k⟩) :
    rebuild 3 bs = .ok (.bits 32 v) :=
  Domain.local_read_from_lastStore hX hwe hdst ha hw hr hno

end Stage21
end PTX.Tests.UniversalCoverage
