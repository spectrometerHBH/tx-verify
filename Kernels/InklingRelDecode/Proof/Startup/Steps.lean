-- SPDX-License-Identifier: Apache-2.0
module

import Kernels.InklingRelDecode.Proof.Lib.Segments

public import Kernels.InklingRelDecode.Proof.Startup.Machine
public import Lemmas.Flow.ParamObject
public import Kernels.InklingRelDecode.Proof.Startup.Shape
public import Lemmas.Flow.Step.SiteCases
public import Lemmas.Flow.Step.Alloc
public import Lemmas.Flow.SegPieces
import Lemmas.Flow.TmplOkMore
import Lemmas.Flow.TmplOkSync
import Lemmas.Flow.SharedSymOk
import Lemmas.Flow.AllocTmpl
import Lemmas.Flow.NoUbSites
import Kernels.InklingRelDecode.Proof.Cert.Code0

public section

namespace PTX.Kernels.InklingRelDecode.Proof.Startup
open PTX PTX.Proof PTX.Flow

theorem asms_localRule_mem {L : Launch} {g : Nat} {t : TState} {ma : MemAccess} :
    ∀ a ∈ Assumptions.all, a.localRule L g t (.mem ma) = none := by
  intro a ha
  simp only [Assumptions.all, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  rotate_right
  · rfl
  · exact Assumption.idealReal_localRule_none fun f h => by
      simp [Assumption.FloatForm.ofOp] at h
  · exact Assumption.approxExact_localRule_none fun f h => by
      simp [Assumption.ApproxForm.ofOp] at h
  all_goals first | rfl | simp [Assumptions.lg2Exact, Assumptions.divFullExact,
    Assumptions.negExact]

theorem asms_localRule_bra {L : Launch} {g : Nat} {t : TState} {target : Nat} {uni : Bool} :
    ∀ a ∈ Assumptions.all, a.localRule L g t (.bra target uni) = none := by
  intro a ha
  simp only [Assumptions.all, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  rotate_right
  · rfl
  · exact Assumption.idealReal_localRule_none fun f h => by
      simp [Assumption.FloatForm.ofOp] at h
  · exact Assumption.approxExact_localRule_none fun f h => by
      simp [Assumption.ApproxForm.ofOp] at h
  all_goals first | rfl | simp [Assumptions.lg2Exact, Assumptions.divFullExact,
    Assumptions.negExact]

theorem at_set_live {pc d : Nat} {t : TState} {vreg : Nat → Value} {v : Value}
    (h : At t pc (factsFrom (Flow.live pc) vreg)) (hv : vreg d = v)
    (hl : ∀ r ∈ Flow.live (pc + 1), r = d ∨ r ∈ Flow.live pc) :
    At (PTX.next (setReg t d v)) (pc + 1) (factsFrom (Flow.live (pc + 1)) vreg) := by
  obtain ⟨hpc, hsub, hacc, hf, hregs⟩ := h
  refine ⟨congrArg (· + 1) hpc, hsub, hacc, hf, holds_of_pointwise fun r hr => ?_⟩
  rcases hl r hr with rfl | hr'
  · simp [setReg, PTX.next, hv]
  · by_cases hd : r = d
    · subst hd
      simp [setReg, PTX.next, hv]
    · simp only [setReg, PTX.next, Function.update_of_ne hd]
      exact holds_mem hregs (mem_factsFrom hr')

/-- `ld.param` of a scalar parameter as a segment of one step. -/
theorem seg_ldParam {L : Launch} {g pc d w : Nat} {vreg : Nat → Value} {p : String} {x : BitVec 64}
    {ty : DType}
    (hc : kernel.code[pc]? = some ⟨none, .mem
      { kind := .load, space := some .param, sem := .weak, elem := ty,
        addr := ⟨.param p false, 0⟩, dsts := [some d] }⟩)
    (hw : ty.width = w) (hx : L.params p = some x) (hsf : Assumption.SegFreePc Assumptions.all pc)
    (hv : vreg d = .bits w (truncBits w x))
    (hl : ∀ r ∈ Flow.live (pc + 1), r = d ∨ r ∈ Flow.live pc)
    (hm : MemAccess.rule
      { kind := .load, space := some .param, sem := .weak, elem := ty,
        addr := ⟨.param p false, 0⟩, dsts := [some d] } = some .threadMove := by rfl) :
    Seg kernel Assumptions.all L g 1 pc (factsFrom (Flow.live pc) vreg) (pc + 1)
      (factsFrom (Flow.live (pc + 1)) vreg) := by
  intro t h
  refine ⟨_, run_local hc rfl h
    (exec_ldParam hx (Assumption.SegFreePc.of_eq h.1 hsf) asms_localRule_mem hw hm), ?_⟩
  exact at_set_live h hv hl

end PTX.Kernels.InklingRelDecode.Proof.Startup
end

public section

/-! # The startup's sites are not undefined behaviour, and the startup dies only on the base word

The template of a site of the startup is not undefined behaviour at a state that holds its facts
(`safe_site`); the startup does not die on an event that is no undefined behaviour, given the base
word's load read the zero word (`live_site`). -/

namespace PTX.Kernels.InklingRelDecode.Proof.Startup
open PTX PTX.Proof PTX.Flow
open PTX.Kernels.InklingRelDecode

noncomputable section
set_option maxRecDepth 100000

variable {Q : Params} {L : Launch} {g : Nat}

/-- A register the site's facts name holds the state's value. -/
private theorem reg_at {d : D} {t : TState} (hat : (code Q L g).AtD d t) {r : Nat}
    (hr : r ∈ Flow.live d.site.pc) : t.regs r = some (valueOf Q L g d r) :=
  by obtain ⟨-, -, -, -, hF⟩ := hat; exact holds_mem hF (Flow.mem_factsFrom hr)

private theorem tcAlloc_imm_ok {A : List Assumption} {L : Launch} {g : Nat} {t : TState}
    {grp : CtaGroup} {base a : Nat} (hb : L.block % 32 = 0)
    (hr : t.regs base = some (b32 a)) (ha : a < 2 ^ 32) (h4 : a % 4 = 0) (f : Fault) :
    eventTmpl A L g t (.tcAlloc grp base 0 (.imm 512)) ≠ .ub f := by
  simp only [eventTmpl, tcTmpl, effAddr_b32 hr ha, readBits, hb, bind, Except.bind,
    pure, Except.pure]
  rw [show (truncBits 32 (BitVec.ofInt 64 512)).toNat = 512 by decide]
  by_cases hs : t.sub = 0 <;> simp [Tmem.validColumns, h4, hs, ofExec]


private theorem base_reg {d : D} {t : TState} (hS : SharedOk L) (hat : (code Q L g).AtD d t)
    (hr : 534 ∈ Flow.live d.site.pc) : t.regs 534 = some (b32 L.sharedBase) := by
  rw [reg_at hat hr]
  have h := hS.2
  simp only [valueOf, values, Startup.table, PTX.Flow.lookupLit, baseW, trunc32, b32,
    Nat.add_zero, Nat.mod_eq_of_lt (show L.sharedBase < 2 ^ 32 by omega)]
  rfl

/-- **The template of a site of the startup is not undefined behaviour**, at a state that holds
its facts. -/
theorem safe_site (hb : L.block % 32 = 0) (hS : SharedOk L) {d : D} {t : TState}
    {ins : Instr}
    (hat : (code Q L g).AtD d t) (hx : ∀ r, d.site ≠ .enter r)
    (hc : kernel.code[d.site.pc]? = some ins) (f : Fault) :
    eventTmpl Assumptions.all L g t ins.op ≠ .ub f := by
  obtain ⟨s, tm, x, bw⟩ := d
  have hsub : t.sub = Site.sub s := hat.2.1
  have al : L.sharedBase % 4 = 0 := by have := hS.1; omega
  have al' : L.sharedBase < 2 ^ 32 := by have := hS.2; omega
  cases s with
  | alloc =>
    obtain rfl := Option.some.inj (hc.symm.trans Flow.code_11)
    exact tcAlloc_imm_ok hb (base_reg hS hat (by show 534 ∈ Flow.live 11; decide)) al' al f
  | allocWr =>
    obtain rfl := Option.some.inj (hc.symm.trans Flow.code_11)
    exact tcAlloc_imm_ok hb (base_reg hS hat (by show 534 ∈ Flow.live 11; decide)) al' al f
  | bar0 =>
    obtain rfl := Option.some.inj (hc.symm.trans Flow.code_12)
    exact barSync_imm_ok (by decide) f
  | bar1 =>
    obtain rfl := Option.some.inj (hc.symm.trans Flow.code_14)
    exact barSync_imm_ok (by decide) f
  | ld0 =>
    obtain rfl := Option.some.inj (hc.symm.trans Flow.code_13)
    refine ldSharedSym_ok (o := 0) rfl rfl rfl rfl rfl rfl (by decide) rfl (by decide) ?_ f
    have h1 := hS.1
    have h2 := hS.2
    simp only [wrapAddr, truncBits, DType.width]
    simp
    omega
  | relinq =>
    obtain rfl := Option.some.inj (hc.symm.trans Flow.code_15)
    exact plainOk_tmpl hb rfl f
  | shfl =>
    obtain rfl := Option.some.inj (hc.symm.trans Flow.code_17)
    have h464 : t.regs 464 = some (b32 (warpOf L g)) := by
      rw [reg_at hat (by show 464 ∈ Flow.live 17; decide)]; rfl
    exact shfl_imm_ok (d := 465) (p := none) (b := 0) (c := 31) (Or.inr rfl) hb h464 f
  | enter r => exact absurd rfl (hx r)


/-- **The startup does not die on an event that is no undefined behaviour**: the event has its
site's shape, and the base word's load read the zero word. -/
theorem live_site {d : D} {v : Event} (hx : ∀ r, d.site ≠ .enter r) (hev : Ev L g d v)
    (base : d.site = .ld0 → ∀ ac bs, v = ⟨13, .rd ac bs⟩ → ac.loc = ⟨.shared, g / L.block,
      L.sharedBase⟩ → ac.size = 4 → bs = (b32 0).toBytes.map some) :
    succ L g d v ≠ none := by
  obtain ⟨s, tm, x, bw⟩ := d
  cases s with
  | alloc => simp [succ]
  | allocWr => simp [succ]
  | bar0 => simp [succ]
  | bar1 => simp [succ]
  | relinq => simp [succ]
  | ld0 =>
    simp only [Ev] at hev
    obtain ⟨ac, bs, rfl, hl, hsz, -⟩ := hev
    have hb := base rfl ac bs rfl hl hsz
    subst hb
    simp [succ, rebuild_b32]
    cases word32 (b32 0) <;> simp
  | shfl =>
    simp only [Ev] at hev
    obtain ⟨recv, ok, rfl⟩ := hev
    simp only [succ]
    split <;> simp_all
  | enter r => exact absurd rfl (hx r)


end
end PTX.Kernels.InklingRelDecode.Proof.Startup
end

public section

/-! # The startup's obligations

Every state of the startup machine other than its exits satisfies its step obligation: the
barriers, the base word's load and the relinquish by `site_cases`, the allocation's two sub-steps by
the library's `step_alloc`, `step_allocWr`, and the second barrier and the shuffle by hand (a guard
or a branch on a value the evaluation needs as a literal). -/

namespace PTX.Kernels.InklingRelDecode.Proof.Startup
open PTX PTX.Proof PTX.Flow
open PTX.Kernels.InklingRelDecode

noncomputable section
set_option maxRecDepth 100000
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

variable {Q : Params} {L : Launch} {m : Mem0} {g : Nat}

/-- A computed value equals the table's. -/
macro "st_close" : tactic => `(tactic| (
  try simp only [valueOf, values, Startup.table, PTX.Flow.lookupLit, Option.getD_some,
    Option.getD_none]
  all_goals first
    | rfl
    | (simp only [b32]; done)
    | fail "st_close"))

/-- A closed fact about the registers a site names. -/
macro "live_dec" : tactic =>
  `(tactic| (simp only [Site.live, Site.pc, reduceCtorEq, ↓reduceIte]; decide))

macro "st_seg" : tactic => `(tactic| (intro t h; seg_fp h using st_close))

/-- The table's thread facts. -/
theorem p3_val (d : D) : valueOf Q L g d 3 = .pred (decide (g % L.block < 32)) := rfl

theorem stepAt_alloc (d : D) (hs : d.site = .alloc) : (code Q L g).StepAt d := by
  obtain ⟨s, tm, x, bw⟩ := d
  subst hs
  refine Code.StepAt.of (fun hi => ⟨_, Flow.code_11, rfl, ?_⟩) ?_
  · exact Code.guardTrue_factsFrom (by live_dec)
      (by simp [valueOf, values, Startup.table,
      PTX.Flow.lookupLit, hi (.inl rfl)])
  · refine Code.step_alloc (dw := ⟨.allocWr, tm, x, bw⟩) (dn := ⟨.bar0, tm, x, bw⟩) Flow.code_11
      rfl rfl
      (fun h _ => by simp [code, succ, h]) (fun h _ => by simp [code, succ, h]) rfl rfl rfl rfl
      (fun hi h => hi (.inl rfl)) ⟨fun _ => ⟨0, ?_⟩, rfl, rfl, fun _ h => by simp at h⟩
    exact (Seg.refl _ _).weaken_end fun _ h =>
      holds_factsFrom_mono h (by live_dec)

theorem stepAt_allocWr (d : D) (hs : d.site = .allocWr) : (code Q L g).StepAt d := by
  obtain ⟨s, tm, x, bw⟩ := d
  subst hs
  refine Code.StepAt.of (fun hi => ⟨_, Flow.code_11, rfl, ?_⟩) ?_
  · exact Code.guardTrue_factsFrom (by live_dec)
      (by simp [valueOf, values, Startup.table,
      PTX.Flow.lookupLit, hi (.inr (.inl rfl))])
  · refine Code.step_allocWr (dn := ⟨.bar0, tm, x, bw⟩) Flow.code_11 rfl rfl
      (fun _ => by simp [code, succ]) ⟨fun _ => ⟨0, ?_⟩, rfl, rfl, fun _ h => by simp at h⟩
    exact (Seg.refl _ _).weaken_end fun _ h =>
      holds_factsFrom_mono h (by live_dec)

theorem stepAt_bar0 (d : D) (hs : d.site = .bar0) : (code Q L g).StepAt d := by
  obtain ⟨s, tm, x, bw⟩ := d
  subst hs
  refine Code.StepAt.of (fun _ => ⟨_, Flow.code_12, rfl, trivial⟩) ?_
  exact Code.step_issue Flow.code_12 (by intro _ _ _; advances)
    (dn := ⟨.ld0, tm, x, bw⟩) (fun _ => by simp [code, succ]) rfl rfl
    ⟨fun _ => ⟨0, (Seg.refl _ _).weaken_end fun _ h => holds_factsFrom_mono h
      (by live_dec)⟩, rfl, rfl, fun _ h => by simp at h⟩

/-- A register named at pc 14 other than the base word's is named at pc 13. -/
theorem live14_13 (r : Nat) (hr : r ∈ Flow.live 14) (hr4 : r ≠ 463) : r ∈ Flow.live 13 := by
  have : ∀ r ∈ Flow.live 14, r = 463 ∨ r ∈ Flow.live 13 := by decide
  exact (this r hr).resolve_left hr4

theorem stepAt_ld0 (d : D) (hs : d.site = .ld0) : (code Q L g).StepAt d := by
  obtain ⟨s, tm, x, bw⟩ := d
  subst hs
  refine Code.StepAt.of (fun _ => ⟨_, Flow.code_13, rfl, trivial⟩) ?_
  refine Code.step_load_sel (r := 463)
    (nv := fun v => some (some ⟨.bar1, (word32 v).getD 0, x, v⟩)) Flow.code_13
    rfl rfl rfl rfl
    (fun _ bs v hv => by simp only [code, succ, hv]; cases word32 v <;> rfl)
    (fun _ bs f hv => .inl (by simp [code, succ, hv]))
    rfl rfl (fun v => by simp) ?_
  have hk : ∀ r ∈ Flow.live 13,
      r ∈ [3, 462, 528, 529, 530, 531, 532, 534, 1949, 2020] := by decide
  intro v d' hv
  simp only [Option.some.injEq] at hv
  subst hv
  refine ⟨fun _ => ⟨0, (Seg.refl _ _).weaken_end fun R h => ?_⟩, rfl, rfl,
    fun _ h => by simp at h⟩
  apply holds_of_pointwise
  intro r hr
  change r ∈ Flow.live 14 at hr
  by_cases hr4 : r = 463
  · subst hr4
    exact holds_mem h (List.mem_cons_self ..)
  · have hl := live14_13 r hr hr4
    refine holds_mem h (List.mem_cons_of_mem _ ?_)
    refine List.mem_filter.mpr ⟨?_, by simpa using hr4⟩
    have hv : valueOf Q L g ⟨.bar1, (word32 v).getD 0, x, v⟩ r =
        valueOf Q L g ⟨.ld0, tm, x, bw⟩ r := by
      have := hk r hl
      simp only [List.mem_cons, List.not_mem_nil, or_false] at this
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    rw [hv]
    exact Flow.mem_factsFrom hl

/-- The facts at a program counter, with the words of a state. -/
abbrev F (Q : Params) (L : Launch) (g : Nat) (pc : Nat) (d : D) : List (Nat × Value) :=
  Flow.factsFrom (Flow.live pc) (valueOf Q L g d)

/-- `shr.u32 %r3, %r1, 5` (pc 16): the warp index. -/
theorem seg_shr (hb : g % L.block < 256) (d : D) :
    Seg kernel Assumptions.all L g 1 16 (F Q L g 16 d) 17 (F Q L g 17 d) := by
  intro t h
  seg_fp h using
    try simp only [valueOf, values, Startup.table, PTX.Flow.lookupLit, Option.getD_some]
    all_goals simp only [Startup.warpOf]
    all_goals nf_simp [PTX.compare, decide_eq_decide, ne_eq, decide_eq_false_iff_not,
      decide_eq_true_eq]
    all_goals omega

/-- The facts at pc 16 from those at 14 or 15. -/
theorem F_16 (pc : Nat) (hpc : pc = 14 ∨ pc = 15) (d : D) :
    ∀ R, Holds R (F Q L g pc d) → Holds R (F Q L g 16 d) := by
  intro R h
  refine holds_factsFrom_mono h ?_
  rcases hpc with rfl | rfl <;> decide

theorem stepAt_bar1 (hb : g % L.block < 256) (d : D) (hs : d.site = .bar1) :
    (code Q L g).StepAt d := by
  obtain ⟨s, tm, x, bw⟩ := d
  subst hs
  refine Code.StepAt.of (fun _ => ⟨_, Flow.code_14, rfl, trivial⟩) ?_
  by_cases hl : g % L.block < 32
  · refine Code.step_issue Flow.code_14 (by intro _ _ _; advances)
      (dn := ⟨.relinq, tm, x, bw⟩) (fun _ => by simp [code, succ, hl]) rfl rfl
      ⟨fun _ => ⟨0, (Seg.refl _ _).weaken_end fun _ h => holds_factsFrom_mono h
        (by live_dec)⟩, rfl, rfl, fun _ _ => hl⟩
  · refine Code.step_issue Flow.code_14 (by intro _ _ _; advances)
      (dn := ⟨.shfl, tm, x, bw⟩) (fun _ => by simp [code, succ, hl]) rfl rfl
      ⟨fun _ => ⟨2, ?_⟩, rfl, rfl, fun _ h => by simp at h⟩
    have hp3 : (3, Value.pred false) ∈ F Q L g 14 ⟨.bar1, tm, x, bw⟩ := by
      have h := Flow.mem_factsFrom (val := valueOf Q L g ⟨.bar1, tm, x, bw⟩)
        (show 3 ∈ Flow.live 14 by decide)
      simpa [valueOf, values, Startup.table, PTX.Flow.lookupLit, hl] using h
    exact (Seg.guardSkip Flow.code_15 hp3 rfl).comp
      ((seg_shr hb _).weaken_start (F_16 14 (.inl rfl) _))

theorem stepAt_relinq (hb : g % L.block < 256) (d : D) (hs : d.site = .relinq) :
    (code Q L g).StepAt d := by
  obtain ⟨s, tm, x, bw⟩ := d
  subst hs
  refine Code.StepAt.of (fun hi => ⟨_, Flow.code_15, rfl, ?_⟩) ?_
  · exact Code.guardTrue_factsFrom (by live_dec)
      (by simp [valueOf, values, Startup.table,
      PTX.Flow.lookupLit, hi (.inr (.inr rfl))])
  · exact Code.step_issue Flow.code_15 (fun hf => fires_tcRelinquish_next hf)
      (dn := ⟨.shfl, tm, x, bw⟩) (fun _ => by simp [code, succ]) rfl rfl
      ⟨fun _ => ⟨1, (seg_shr hb _).weaken_start (F_16 15 (.inr rfl) _)⟩, rfl, rfl,
        fun _ h => by simp at h⟩

/-! ### The shuffle and the branch on the received word -/

theorem sub20 : ∀ r ∈ Flow.live 20, r ∈ Flow.live 17 := by decide

/-- `setp.lt.u32 %p4, %r4, 4` (pc 18) on the received word. -/
theorem seg_p4 (d : D) (x : BitVec 64) :
    Seg kernel Assumptions.all L g 1 18 ((465, .bits 32 x) :: F Q L g 17 d) 19
      ((4, .pred (Arith32.scmpi .lt .u x 4)) :: (465, .bits 32 x) :: F Q L g 17 d) := by
  intro t h
  seg_fp h using rfl

/-- The seven parameter loads of pc 20 to 26, to the prologue's first facts. -/
theorem seg_params (hp : Pre Q L m) (d : D) :
    Seg kernel Assumptions.all L g 7 20 (F Q L g 20 d) 27 (F Q L g 27 d) := by
  obtain ⟨bits, -, hb, -⟩ := hp.paramScale
  have h15 : L.params (param "15") = some ((L.params (param "15")).getD 0) := by rw [hb]; rfl
  have h20 : Seg kernel Assumptions.all L g 1 20 (F Q L g 20 d) 21 (F Q L g 21 d) :=
    seg_ldParam Flow.code_20 rfl hp.paramStrideRel (segFree (by decide)) rfl (by decide)
  have h21 : Seg kernel Assumptions.all L g 1 21 (F Q L g 21 d) 22 (F Q L g 22 d) :=
    seg_ldParam Flow.code_21 rfl hp.paramStrideQ (segFree (by decide)) rfl (by decide)
  have h22 : Seg kernel Assumptions.all L g 1 22 (F Q L g 22 d) 23 (F Q L g 23 d) :=
    seg_ldParam Flow.code_22 rfl h15 (segFree (by decide)) rfl (by decide)
  have h23 : Seg kernel Assumptions.all L g 1 23 (F Q L g 23 d) 24 (F Q L g 24 d) :=
    seg_ldParam Flow.code_23 rfl hp.paramCu (segFree (by decide)) rfl (by decide)
  have h24 : Seg kernel Assumptions.all L g 1 24 (F Q L g 24 d) 25 (F Q L g 25 d) :=
    seg_ldParam Flow.code_24 rfl hp.paramSeq (segFree (by decide)) rfl (by decide)
  have h25 : Seg kernel Assumptions.all L g 1 25 (F Q L g 25 d) 26 (F Q L g 26 d) :=
    seg_ldParam Flow.code_25 rfl hp.paramRel (segFree (by decide)) rfl (by decide)
  have h26 : Seg kernel Assumptions.all L g 1 26 (F Q L g 26 d) 27 (F Q L g 27 d) :=
    seg_ldParam Flow.code_26 rfl hp.paramQ (segFree (by decide)) rfl (by decide)
  exact h20.comp (h21.comp (h22.comp (h23.comp (h24.comp (h25.comp h26)))))

theorem stepAt_shfl (hp : Pre Q L m) (d : D) (hs : d.site = .shfl) : (code Q L g).StepAt d := by
  obtain ⟨s, tm, x0, bw⟩ := d
  subst hs
  refine Code.StepAt.of (fun _ => ⟨_, Flow.code_17, rfl, trivial⟩) ?_
  refine Code.step_shfl_sel (r := 465)
    (nv := fun v => succ L g ⟨.shfl, tm, x0, bw⟩ ⟨17, .shfl .idx (b32 0) 0 31 v true⟩)
    Flow.code_17 ?_ (fun _ _ _ _ _ _ => rfl) rfl rfl ?_ ?_
  · intro q hq he
    simp only [facts, Flow.factsFrom, List.mem_map] at hq
    obtain ⟨r, hr, rfl⟩ := hq
    subst he
    exact absurd hr (by live_dec)
  · intro v
    simp only [succ]
    split <;> simp
  · intro v d' hv
    simp only [succ] at hv
    split at hv
    · rename_i x
      simp only [Option.some.injEq] at hv
      subst hv
      refine ⟨fun _ => ?_, rfl, rfl, fun _ h => by simp at h⟩
      have h18 := seg_p4 (Q := Q) (L := L) (g := g) ⟨.shfl, tm, x0, bw⟩ x
      cases hc : Arith32.scmpi .lt .u x 4 <;> rw [hc] at h18
      · -- the workers' path: pc 2331, 2332 to the dispatch loop's head
        have hb := Seg.braNot (K := kernel) (A := Assumptions.all) (L := L) (g := g)
          (pick := false)
          (F := (4, .pred false) :: (465, .bits 32 x) :: F Q L g 17 ⟨.shfl, tm, x0, bw⟩)
          Flow.code_19
          (List.mem_cons_self ..)
          (fun _ _ => asms_localRule_bra) (segFree (by decide))
        have hw : Seg kernel Assumptions.all L g 2 2331
            ((4, .pred false) :: (465, .bits 32 x) :: F Q L g 17 ⟨.shfl, tm, x0, bw⟩) 2337
            (F Q L g 2337 ⟨.enter .worker, tm, x, bw⟩) := by
          intro t h
          seg_fp h using st_close
        simp only [Bool.false_eq_true, ↓reduceIte] at hb
        simp only [entryOf, hc, Bool.false_eq_true, ↓reduceIte, facts, Site.pc, Entry.pc]
        exact ⟨_, (h18.comp hb).comp hw⟩
      · have hb := Seg.braNot (K := kernel) (A := Assumptions.all) (L := L) (g := g)
          (pick := true)
          (F := (4, .pred true) :: (465, .bits 32 x) :: F Q L g 17 ⟨.shfl, tm, x0, bw⟩)
          Flow.code_19
          (List.mem_cons_self ..)
          (fun _ _ => asms_localRule_bra) (segFree (by decide))
        simp only [↓reduceIte] at hb
        simp only [entryOf, hc, ↓reduceIte, facts, Site.pc, Entry.pc]
        refine ⟨_, ((h18.comp hb).comp ((seg_params hp ⟨.enter .dp, tm, x, bw⟩).weaken_start ?_))⟩
        · intro R h
          apply holds_of_pointwise
          intro r hr
          have hv : valueOf Q L g ⟨.enter .dp, tm, x, bw⟩ r =
              valueOf Q L g ⟨.shfl, tm, x0, bw⟩ r := by
            have hk : ∀ a ∈ Flow.live 20, (a == 465) = false ∧ (a == 466) = false := by decide
            obtain ⟨ha, hb'⟩ := hk r hr
            simp only [valueOf, values, List.lookup_cons, ha, hb']
          rw [hv]
          exact holds_mem h (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
            (Flow.mem_factsFrom (sub20 r hr))))
    · cases hv

end
end PTX.Kernels.InklingRelDecode.Proof.Startup
end
