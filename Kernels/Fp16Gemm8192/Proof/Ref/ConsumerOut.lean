-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.Fp16Gemm8192.Data.TensorMaps
public import Kernels.Fp16Gemm8192.Proof.Contracts
public import Kernels.Fp16Gemm8192.Proof.Ref.ClcTrace
public import Kernels.Fp16Gemm8192.Proof.Ref.CodeInst
public import Kernels.Fp16Gemm8192.Proof.Ref.Machine
public import Kernels.Fp16Gemm8192.Proof.Ref.RingTrace
public import Kernels.Fp16Gemm8192.Proof.Ref.SchedulerTrace
public import Kernels.Fp16Gemm8192.Proof.Rings
public import Kernels.Fp16Gemm8192.Proof.Support
public import Lemmas.Hw.CtaBarrier.CtaBarrierIdSourceCount
public import Lemmas.V5.Frame
import Kernels.Fp16Gemm8192.Proof.Cert.Shard4
import Kernels.Fp16Gemm8192.Proof.Ref.ConsumerV5Epilogue
import Kernels.Fp16Gemm8192.Proof.Ref.ConsumerV5Load
import Kernels.Fp16Gemm8192.Proof.Ref.MmaCounts
import Kernels.Fp16Gemm8192.Proof.Ref.PrologueTrace
import Lemmas.V5.NotEvent

public section

/-! ## ConsumerOut -/
namespace PTX.Kernels.Fp16Gemm8192.Proof
open PTX PTX.Proof PTX.V5 PTX.V5.Core PTX.V5.Domain
noncomputable section
@[expose]
def barOp (op : Op) : Bool :=
  match opEventClass op with
  | .barSync | .barArrive => true
  | _ => false

@[expose]
def bulkCommitOp (op : Op) : Bool :=
  decide (opEventClass op = .bulkCommit)

theorem fires_bar_op {A : List Assumption} {L : Launch} {g pc : Nat}
    {t : TState} {op : Op} {e : Event} {o : Option TState}
    (hf : Fires pc (eventTmpl A L g t op) e o)
    {id : Nat} {c : Option Nat} {m : BarMode} (hk : e.kind = .bar id c m) :
    barOp op = true := by
  have hc := fires_eventClass hf
  rw [hk] at hc
  cases m <;> cases hcls : opEventClass op <;> simp [hcls, EventInClass, barOp] at hc ⊢

theorem fires_bulkCommit_op {A : List Assumption} {L : Launch} {g pc : Nat}
    {t : TState} {op : Op} {e : Event} {o : Option TState}
    (hf : Fires pc (eventTmpl A L g t op) e o) (hk : e.kind = .bulkCommit) :
    bulkCommitOp op = true := by
  have hc := fires_eventClass hf
  rw [hk] at hc
  cases hcls : opEventClass op <;> simp [hcls, EventInClass, bulkCommitOp] at hc ⊢

/-- The kernel's named barriers are at its barrier sites (decided on the code). -/
theorem kernel_bar_pcs : OpPcs kernel.code barOp Ref.refBarPcs = true :=
  OpPcsFast.opPcs (by decide +kernel)

/-- The kernel's bulk commits are at its commit sites (decided on the code). -/
theorem kernel_commit_pcs : OpPcs kernel.code bulkCommitOp Ref.refBulkCommitPcs = true :=
  OpPcsFast.opPcs (by decide +kernel)

namespace Consumer
variable {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat}
theorem counts_snoc (es : List Event) (e : Event) :
    outBars L g (es ++ [e]) = outBars L g es + (if isOutBar L g e then 1 else 0) ∧
    commits (es ++ [e]) = commits es + (if isCommit e then 1 else 0) := by
  simp [outBars, commits, List.countP_append]

theorem OutRel.keep {d d' : D} {es : List Event} {e : Event} (h : OutRel L g d es)
    (hb : isOutBar L g e = false) (hc : isCommit e = false) (hp : d'.outPhase = d.outPhase)
    (hl : d'.outLag = d.outLag) : OutRel L g d' (es ++ [e]) := by
  obtain ⟨h1, h2⟩ := counts_snoc (L := L) (g := g) es e
  simp only [hb, hc, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at h1 h2
  unfold OutRel
  rw [h1, h2, hp, hl]
  exact h

/-- A named barrier of a consumer is at its group's CLC barrier or a slice's barrier. -/
theorem bar_site {d : D} {t : TState} {ins : Instr} {e : Event} {o : Option TState}
    (hc : kernel.code[d.site.pc]? = some ins)
    (hf : Fires d.site.pc (eventTmpl Prod L g t ins.op) e o) {id : Nat} {c : Option Nat}
    {m : BarMode} (hk : e.kind = .bar id c m) :
    d.site = .clcBar ∨ (∃ k, d.site = .barA k) ∨ ∃ k, d.site = .barB k := by
  have hpc := OpPcs.mem kernel_bar_pcs hc (fires_bar_op hf hk)
  clear hc hf hk
  site_of_pc d hpc

private theorem code_barA : ∀ k : Fin 8,
    kernel.code[(Site.barA k).pc]? = some Cert.Shard4.instr_bar_4
  | 0 => Cert.Shard4.code_bar_4 | 1 => Cert.Shard4.code_bar_6
  | 2 => Cert.Shard4.code_bar_8 | 3 => Cert.Shard4.code_bar_10
  | 4 => Cert.Shard4.code_bar_12 | 5 => Cert.Shard4.code_bar_14
  | 6 => Cert.Shard4.code_bar_16 | 7 => Cert.Shard4.code_bar_18

private theorem code_barB : ∀ k : Fin 8,
    kernel.code[(Site.barB k).pc]? = some Cert.Shard4.instr_bar_4
  | 0 => Cert.Shard4.code_bar_5 | 1 => Cert.Shard4.code_bar_7
  | 2 => Cert.Shard4.code_bar_9 | 3 => Cert.Shard4.code_bar_11
  | 4 => Cert.Shard4.code_bar_13 | 5 => Cert.Shard4.code_bar_15
  | 6 => Cert.Shard4.code_bar_17 | 7 => Cert.Shard4.code_bar_19

/-- A slice's barrier is an arrival on the group's output barrier, counting its 128 threads. -/
theorem out_bar_event (hpre : Pre P L mem0) {d : D} {t : TState} {ins : Instr} {e : Event}
    {o : Option TState} (hat : (code L g).AtD (.inr (.cons d)) t)
    (hc : kernel.code[d.site.pc]? = some ins)
    (hf : Fires d.site.pc (eventTmpl Prod L g t ins.op) e o) {k : Fin 8}
    (hs : d.site = .barA k ∨ d.site = .barB k) :
    e = ⟨d.site.pc, .bar (outId L g) (some 128)⟩ := by
  have hblock := hpre.block
  have htid : tidOf L g < 384 := by rw [← hblock]; exact Nat.mod_lt _ (by omega)
  obtain ⟨site, mm, n, m', n', cp, ap, resp, x, acc, base⟩ := d
  simp only at hs hc hf hat ⊢
  rcases hs with rfl | rfl
  · obtain rfl := Option.some.inj (hc.symm.trans (code_barA k))
    have h435 : t.regs 435 = some (PTX.V5.Core.b32 (tidOf L g / 32 / 4 + 10)) := by
      have hreg : rOutBarId = 435 := by decide +kernel
      rw [← hreg]; exact hat.2.2.2.2.2.1.2.2.1
    exact fires_barN (id := tidOf L g / 32 / 4 + 10) (n := 128) h435 (by omega) (by decide)
      (by decide) (by decide) (by omega) hf
  · obtain rfl := Option.some.inj (hc.symm.trans (code_barB k))
    have h435 : t.regs 435 = some (PTX.V5.Core.b32 (tidOf L g / 32 / 4 + 10)) := by
      have hreg : rOutBarId = 435 := by decide +kernel
      rw [← hreg]; exact hat.2.2.2.2.2.1.2.2.1
    exact fires_barN (id := tidOf L g / 32 / 4 + 10) (n := 128) h435 (by omega) (by decide)
      (by decide) (by decide) (by omega) hf

/-- The group's CLC barrier is an arrival on its CLC barrier, counting its 128 threads. -/
theorem clcBar_event (hpre : Pre P L mem0) {d : D} {t : TState} {ins : Instr} {e : Event}
    {o : Option TState} (hat : (code L g).AtD (.inr (.cons d)) t)
    (hc : kernel.code[d.site.pc]? = some ins)
    (hf : Fires d.site.pc (eventTmpl Prod L g t ins.op) e o) (hs : d.site = .clcBar) :
    e = ⟨d.site.pc, .bar (tidOf L g / 32 / 4 + 1) (some 128)⟩ := by
  have hblock := hpre.block
  have htid : tidOf L g < 384 := by rw [← hblock]; exact Nat.mod_lt _ (by omega)
  obtain ⟨site, mm, n, m', n', cp, ap, resp, x, acc, base⟩ := d
  simp only at hs hc hf hat ⊢
  subst hs
  obtain rfl := Option.some.inj (hc.symm.trans Cert.Shard4.code_bar_3)
  have h145 : t.regs 145 = some (PTX.V5.Core.b32 (tidOf L g / 32 / 4 + 1)) := by
    have hreg : rClcBarId = 145 := by decide +kernel
    rw [← hreg]; exact hat.2.2.2.2.2.1.2.1
  exact fires_barN (id := tidOf L g / 32 / 4 + 1) (n := 128) h145 (by omega) (by decide)
    (by decide) (by decide) (by omega) hf

theorem out_step (hpre : Pre P L mem0) {d d' : D} {t : TState} {ins : Instr} {e : Event}
    {o : Option TState} {pre : List Event} (hat : (code L g).AtD (.inr (.cons d)) t)
    (hc : kernel.code[d.site.pc]? = some ins)
    (hf : Fires d.site.pc (eventTmpl Prod L g t ins.op) e o) (hn : next L g d e = some (some d'))
    (hq : OutRel L g d pre) : OutRel L g d' (pre ++ [e]) := by
  have hNB : (∀ k, d.site ≠ .barA k) → (∀ k, d.site ≠ .barB k) → isOutBar L g e = false := by
    intro hA hB
    by_cases hbar : ∃ id c m, e.kind = .bar id c m
    · obtain ⟨id, c, m, hk⟩ := hbar
      rcases bar_site hc hf hk with hs | ⟨k, hs⟩ | ⟨k, hs⟩
      · rw [clcBar_event hpre hat hc hf hs]; simp [isOutBar]
      · exact absurd hs (hA k)
      · exact absurd hs (hB k)
    · unfold isOutBar
      split
      · rename_i id c m hk
        exact absurd ⟨id, c, m, hk⟩ hbar
      · rfl
  have hNC : (∀ k, d.site ≠ .commit k) → isCommit e = false := by
    intro hC
    by_cases hcm : e.kind = .bulkCommit
    · have hpc := OpPcs.mem kernel_commit_pcs hc (fires_bulkCommit_op hf hcm)
      obtain ⟨k, hs⟩ : ∃ k, d.site = .commit k := by
        clear hat hn hq hNB hC hc hf hcm
        site_of_pc d hpc
      exact absurd hs (hC k)
    · unfold isCommit
      split
      · rename_i hk
        exact absurd hk hcm
      · rfl
  obtain ⟨hb1, hc1⟩ := counts_snoc (L := L) (g := g) pre e
  obtain ⟨h1, h2⟩ := hq
  obtain ⟨site, mm, n, m', n', cp, ap, resp, x, acc, base⟩ := d
  cases site
  case barA k =>
    have he := out_bar_event hpre hat hc hf (k := k) (.inl rfl)
    subst he
    simp only [next, Option.some.injEq] at hn
    subst hn
    simp only [isOutBar, decide_true, ↓reduceIte, isCommit, Bool.false_eq_true,
      Nat.add_zero] at hb1 hc1
    simp only [D.outPhase, D.outLag] at h1 h2
    refine ⟨?_, ?_⟩ <;> simp only [D.outPhase, D.outLag, hb1, hc1] <;> omega
  case barB k =>
    have he := out_bar_event hpre hat hc hf (k := k) (.inr rfl)
    subst he
    simp only [isOutBar, decide_true, ↓reduceIte, isCommit, Bool.false_eq_true,
      Nat.add_zero] at hb1 hc1
    simp only [D.outPhase, D.outLag] at h1 h2
    simp only [next] at hn
    split_ifs at hn <;> simp only [Option.some.injEq] at hn <;> subst hn <;>
      refine ⟨?_, ?_⟩ <;> simp only [D.outPhase, D.outLag, hb1, hc1] <;> omega
  case commit k =>
    have he : e = ⟨(Site.commit k).pc, .bulkCommit⟩ := by
      rw [tmpl_commit k hc] at hf
      exact hf.1
    subst he
    simp only [isOutBar, Bool.false_eq_true, ↓reduceIte, isCommit, Nat.add_zero] at hb1 hc1
    simp only [D.outPhase, D.outLag] at h1 h2
    simp only [next] at hn
    split_ifs at hn <;> simp only [Option.some.injEq] at hn <;> subst hn <;>
      refine ⟨?_, ?_⟩ <;> simp only [D.outPhase, D.outLag, hb1, hc1] <;> omega
  all_goals have hb := hNB (fun _ h => by cases h) (fun _ h => by cases h)
  all_goals have hcm := hNC (fun _ h => by cases h)
  all_goals clear hNB hNC hat hc hf
  all_goals refine OutRel.keep ⟨h1, h2⟩ hb hcm ?_ ?_
  all_goals simp only [next] at hn
  clc_sweep hn
  all_goals simp [D.outPhase, D.outLag]

/-- The output barrier arrivals and the accumulator releases of a consumer: each release of an
accumulator (`accArrive`) starts an epilogue of sixteen barrier arrivals, so its arrivals, plus the
sixteen of the epilogue in progress, are sixteen per release plus the slice's position
(`D.outPhase`); and a state that has started an epilogue (`D.started`) has had a release. -/
@[expose]
def OutTile (L : Launch) (g : Nat) (d : D) (es : List Event) : Prop :=
  outBars L g es + 16 * d.inEpi = 16 * arrivals (accEmpty L g (accIdx L g)) es + d.outPhase ∧
    d.started ≤ arrivals (accEmpty L g (accIdx L g)) es

/-- A consumer arrives on its accumulator's empty barrier only at its accumulator release. -/
theorem arrives_acc_site (hpre : Pre P L mem0) (hg : g < L.threads) {d : D} {t : TState}
    {ins : Instr} {e : Event} {o : Option TState}
    (hat : (code L g).AtD (.inr (.cons d)) t) (hc : kernel.code[d.site.pc]? = some ins)
    (hf : Fires d.site.pc (eventTmpl Prod L g t ins.op) e o) :
    arrivesOn (accEmpty L g (accIdx L g)) e = true → d.site = .accArrive := by
  have hw := group_lt (g := g) hpre
  intro har
  obtain ⟨tx, n, rel, sc, hk⟩ := arrivesOn_form har
  rcases arrive_site hpre hg hat hc hf hk with ⟨h1, -⟩ | ⟨-, hl⟩
  · exact h1
  · simp only [Bar.loc, Bar.off, accIdx] at hl
    omega

theorem tile_step (hpre : Pre P L mem0) (hg : g < L.threads) {d d' : D} {t : TState}
    {ins : Instr} {e : Event} {o : Option TState} {pre : List Event}
    (hat : (code L g).AtD (.inr (.cons d)) t) (hc : kernel.code[d.site.pc]? = some ins)
    (hf : Fires d.site.pc (eventTmpl Prod L g t ins.op) e o) (hn : next L g d e = some (some d'))
    (hq : OutTile L g d pre) : OutTile L g d' (pre ++ [e]) := by
  have hR := arrives_acc_site hpre hg hat hc hf
  have hR0 : d.site ≠ .accArrive → arrivesOn (accEmpty L g (accIdx L g)) e = false :=
    fun hs => Bool.eq_false_iff.mpr fun h' => hs (hR h')
  have hNB : (∀ k, d.site ≠ .barA k) → (∀ k, d.site ≠ .barB k) → isOutBar L g e = false := by
    intro hA hB
    by_cases hbar : ∃ id c m, e.kind = .bar id c m
    · obtain ⟨id, c, m, hk⟩ := hbar
      rcases bar_site hc hf hk with hs | ⟨k, hs⟩ | ⟨k, hs⟩
      · rw [clcBar_event hpre hat hc hf hs]; simp [isOutBar]
      · exact absurd hs (hA k)
      · exact absurd hs (hB k)
    · unfold isOutBar
      split
      · rename_i id c m hk
        exact absurd ⟨id, c, m, hk⟩ hbar
      · rfl
  obtain ⟨hb1, -⟩ := counts_snoc (L := L) (g := g) pre e
  unfold OutTile at hq ⊢
  rw [hb1, arrivals_snoc]
  obtain ⟨site, mm, n, m', n', cp, ap, resp, x, acc, base⟩ := d
  cases site
  case barA k =>
    have he := out_bar_event hpre hat hc hf (k := k) (.inl rfl)
    subst he
    have ha := hR0 (by simp)
    simp only [next, Option.some.injEq] at hn
    subst hn
    simp only [isOutBar, decide_true, ↓reduceIte, ha, Bool.false_eq_true, Nat.add_zero] at hq ⊢
    simp only [D.outPhase, D.inEpi, D.started] at hq ⊢
    refine ⟨by omega, by omega⟩
  case barB k =>
    have he := out_bar_event hpre hat hc hf (k := k) (.inr rfl)
    subst he
    have ha := hR0 (by simp)
    simp only [isOutBar, decide_true, ↓reduceIte, ha, Bool.false_eq_true, Nat.add_zero] at hq ⊢
    simp only [D.outPhase, D.inEpi, D.started] at hq
    simp only [next] at hn
    split_ifs at hn <;> simp only [Option.some.injEq] at hn <;> subst hn <;>
      simp only [D.outPhase, D.inEpi, D.started] <;> refine ⟨by omega, by omega⟩
  case accArrive =>
    obtain ⟨rel, sc, rfl⟩ := accArrive_event hpre hg rfl hat hc hf
    have hb := hNB (fun _ h => by cases h) (fun _ h => by cases h)
    simp only [next, Option.some.injEq] at hn
    subst hn
    simp only [hb, arrivesOn_arrive rfl, decide_true, ↓reduceIte, Bool.false_eq_true,
      Nat.add_zero] at hq ⊢
    simp only [D.outPhase, D.inEpi, D.started] at hq ⊢
    refine ⟨by omega, by omega⟩
  case commit k =>
    have hb := hNB (fun _ h => by cases h) (fun _ h => by cases h)
    have ha := hR0 (by simp)
    simp only [hb, ha, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hq ⊢
    simp only [D.outPhase, D.inEpi, D.started] at hq
    simp only [next] at hn
    split_ifs at hn <;> simp only [Option.some.injEq] at hn <;> subst hn <;>
      simp only [D.outPhase, D.inEpi, D.started] <;> refine ⟨by omega, by omega⟩
  all_goals have hb := hNB (fun _ h => by cases h) (fun _ h => by cases h)
  all_goals have ha := hR0 (by simp)
  all_goals clear hNB hR hR0 hat hc hf
  all_goals simp only [hb, ha, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hq ⊢
  all_goals simp only [next] at hn
  all_goals revert hq
  clc_sweep hn
  all_goals first
    | (simp [D.outPhase, D.inEpi, D.started]; done)
    | (simp [D.outPhase, D.inEpi, D.started]; intros; omega)
end Consumer

variable {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat}
/-- No prologue event is a barrier arrival or a bulk commit. -/
theorem prologue_no_bar {p : Prologue.D} {t : TState} {ins : Instr} {e : Event}
    {o : Option TState} (hc : kernel.code[p.site.pc]? = some ins)
    (hf : Fires p.site.pc (eventTmpl Prod L g t ins.op) e o) :
    Consumer.isOutBar L g e = false ∧ isCommit e = false := by
  obtain ⟨site, w⟩ := p
  simp only at hc hf
  constructor
  · unfold Consumer.isOutBar; split
    · rename_i id c m hk
      have hpc := OpPcs.mem kernel_bar_pcs hc (fires_bar_op hf hk)
      clear hc hf hk; exfalso; revert hpc
      cases site <;> simp only [Prologue.Site.pc] <;> decide +revert
    · rfl
  · unfold isCommit; split
    · rename_i hk
      have hpc := OpPcs.mem kernel_commit_pcs hc (fires_bulkCommit_op hf hk)
      clear hc hf hk; exfalso; revert hpc
      cases site <;> simp only [Prologue.Site.pc] <;> decide +revert
    · rfl
end
end PTX.Kernels.Fp16Gemm8192.Proof

/-! ## ConsumerBar -/
namespace PTX.Kernels.Fp16Gemm8192.Proof
open PTX PTX.Proof PTX.V5 PTX.V5.Core PTX.V5.Domain
noncomputable section
namespace Consumer
variable {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat}
private theorem code_barA_bar : ∀ k : Fin 8,
    kernel.code[(Site.barA k).pc]? = some Cert.Shard4.instr_bar_4
  | 0 => Cert.Shard4.code_bar_4 | 1 => Cert.Shard4.code_bar_6
  | 2 => Cert.Shard4.code_bar_8 | 3 => Cert.Shard4.code_bar_10
  | 4 => Cert.Shard4.code_bar_12 | 5 => Cert.Shard4.code_bar_14
  | 6 => Cert.Shard4.code_bar_16 | 7 => Cert.Shard4.code_bar_18

private theorem code_barB_bar : ∀ k : Fin 8,
    kernel.code[(Site.barB k).pc]? = some Cert.Shard4.instr_bar_4
  | 0 => Cert.Shard4.code_bar_5 | 1 => Cert.Shard4.code_bar_7
  | 2 => Cert.Shard4.code_bar_9 | 3 => Cert.Shard4.code_bar_11
  | 4 => Cert.Shard4.code_bar_13 | 5 => Cert.Shard4.code_bar_15
  | 6 => Cert.Shard4.code_bar_17 | 7 => Cert.Shard4.code_bar_19

/-- At a named barrier site the arrival's template is the arrival on the site's barrier. -/
theorem bar_tmpl (hpre : Pre P L mem0) {d : D} {t : TState}
    (hat : (code L g).AtD (.inr (.cons d)) t)
    (hs : d.site = .clcBar ∨ (∃ k, d.site = .barA k) ∨ ∃ k, d.site = .barB k) :
    ∃ ins id t', kernel.code[d.site.pc]? = some ins ∧
      eventTmpl Prod L g t ins.op = .bar id t' (some 128) := by
  have hblock := hpre.block
  have htid : tidOf L g < 384 := by rw [← hblock]; exact Nat.mod_lt _ (by omega)
  obtain ⟨site, mm, n, m', n', cp, ap, resp, x, acc, base⟩ := d
  simp only at hs hat ⊢
  rcases hs with rfl | ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have h145 : t.regs 145 = some (PTX.V5.Core.b32 (tidOf L g / 32 / 4 + 1)) := by
      have hreg : rClcBarId = 145 := by decide +kernel
      rw [← hreg]; exact hat.2.2.2.2.2.1.2.1
    obtain ⟨t', ht'⟩ := tmpl_barN (A := Prod) (L := L) (g := g) (t := t) (r := 145)
      (id := tidOf L g / 32 / 4 + 1) (n := 128) h145 (by omega) (by decide) (by decide)
      (by decide) (by omega)
    exact ⟨_, _, t', Cert.Shard4.code_bar_3, ht'⟩
  · have h435 : t.regs 435 = some (PTX.V5.Core.b32 (tidOf L g / 32 / 4 + 10)) := by
      have hreg : rOutBarId = 435 := by decide +kernel
      rw [← hreg]; exact hat.2.2.2.2.2.1.2.2.1
    obtain ⟨t', ht'⟩ := tmpl_barN (A := Prod) (L := L) (g := g) (t := t) (r := 435)
      (id := tidOf L g / 32 / 4 + 10) (n := 128) h435 (by omega) (by decide) (by decide)
      (by decide) (by omega)
    exact ⟨_, _, t', code_barA_bar k, ht'⟩
  · have h435 : t.regs 435 = some (PTX.V5.Core.b32 (tidOf L g / 32 / 4 + 10)) := by
      have hreg : rOutBarId = 435 := by decide +kernel
      rw [← hreg]; exact hat.2.2.2.2.2.1.2.2.1
    obtain ⟨t', ht'⟩ := tmpl_barN (A := Prod) (L := L) (g := g) (t := t) (r := 435)
      (id := tidOf L g / 32 / 4 + 10) (n := 128) h435 (by omega) (by decide) (by decide)
      (by decide) (by omega)
    exact ⟨_, _, t', code_barB_bar k, ht'⟩
end Consumer

/-- **A consumer at a named barrier can arrive on it.** -/
theorem cons_bar_fire {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat} (hpre : Pre P L mem0)
    (hg : g < L.threads) {es : List Event} {c : Consumer.D} {t : TState}
    (hσ : (code L g).toMachine.after (some (code L g).init) es = some (some (.inr (.cons c))))
    (hs : c.site = .clcBar ∨ (∃ k, c.site = .barA k) ∨ ∃ k, c.site = .barB k)
    (hr : Run kernel Prod L g {} es (some t)) :
    ∃ t1 u id, Relation.ReflTransGen (Tau kernel Prod L g) t t1 ∧
      EStep kernel Prod L g t1 ⟨t1.pc, .bar id (some 128)⟩ (some u) := by
  obtain ⟨t1, hl, hgood⟩ := SiteMachine.end_good (sound hpre hg) hr hσ
  have hout := SiteMachine.out_eq_of (sound hpre hg) hgood
  obtain ⟨ins, id, t', hc, ht'⟩ := Consumer.bar_tmpl hpre hgood.1 hs
  change kernel.code[(code L g).pc (.inr (.cons c))]? = some ins at hc
  simp only [SiteMachine.tmpl, hc, ht'] at hout
  exact ⟨t1, t', id, hl, _, hout, rfl, rfl⟩
end
end PTX.Kernels.Fp16Gemm8192.Proof

/-! ## ConsumerClc -/
namespace PTX.Kernels.Fp16Gemm8192.Proof
open PTX PTX.Proof PTX.V5 PTX.V5.Core PTX.V5.Domain
noncomputable section
set_option maxRecDepth 100000
/-- The CLC counts along a thread's run: the prologue has no poll and no named barrier event of the
group's CLC barrier id; a consumer's successful polls of its CTA's CLC response barrier are its
arrivals on that id plus the response it holds, and are its accumulator arrivals plus its open task
(`Consumer.tileOpen`); it polls no accumulator of another accumulator than its own. Other roles
carry no count. -/
@[expose]
def ClcPollInv (L : Launch) (g : Nat) : ThreadD → List Event → Prop
  | .inl _, es => Quiet es ∧ es.countP (Execution.isBarId (Consumer.tidOf L g / 32 / 4 + 1)) = 0
  | .inr (.cons c), es =>
      okPolls (clcResp L g) es =
        es.countP (Execution.isBarId (Consumer.tidOf L g / 32 / 4 + 1)) + c.clcHold ∧
      okPolls (clcResp L g) es =
        arrivals (Consumer.accEmpty L g (Consumer.accIdx L g)) es + Consumer.tileOpen c ∧
      ∀ j, j < 2 → j ≠ Consumer.accIdx L g → okPolls (Consumer.accFull L g j) es = 0
  | _, _ => True

variable {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat}
/-- No prologue event is a named barrier event (decided on the code). -/
theorem prologue_no_barId {p : Prologue.D} {t : TState} {ins : Instr} {e : Event} {o :
    Option TState}
    (id : Nat) (hc : kernel.code[p.site.pc]? = some ins)
    (hf : Fires p.site.pc (eventTmpl Prod L g t ins.op) e o) :
    Execution.isBarId id e = false := by
  obtain ⟨site, w⟩ := p
  simp only at hc hf
  unfold Execution.isBarId
  split
  · rename_i id' c hk
    have hpc := OpPcs.mem kernel_bar_pcs hc (fires_bar_op hf hk)
    clear hc hf hk
    exfalso
    revert hpc
    cases site <;> simp only [Prologue.Site.pc] <;> decide +revert
  · rfl

namespace Consumer
/-- Only the CLC barrier site of a consumer fires a named barrier event with the group's CLC
barrier id; its output barrier events carry the output id. -/
theorem isBarId_clcBar (hpre : Pre P L mem0) {d : D} {t : TState} {ins : Instr} {e : Event}
    {o : Option TState} (hat : (code L g).AtD (.inr (.cons d)) t)
    (hc : kernel.code[d.site.pc]? = some ins)
    (hf : Fires d.site.pc (eventTmpl Prod L g t ins.op) e o)
    (hb : Execution.isBarId (tidOf L g / 32 / 4 + 1) e = true) : d.site = .clcBar := by
  unfold Execution.isBarId at hb
  split at hb
  · rename_i id c m hk
    have hid : id = tidOf L g / 32 / 4 + 1 := by simpa using hb
    have h10 : outId L g = tidOf L g / 32 / 4 + 10 := rfl
    rcases bar_site hc hf hk with hs | ⟨k, hs⟩ | ⟨k, hs⟩
    · exact hs
    · have he := out_bar_event hpre hat hc hf (.inl hs)
      rw [he] at hk
      cases hk
      omega
    · have he := out_bar_event hpre hat hc hf (.inr hs)
      rw [he] at hk
      cases hk
      omega
  · cases hb

/-- One consumer step: the poll it makes raises the response it holds, its CLC barrier arrival
releases it, and every other step keeps both counts. -/
theorem clc_key (hpre : Pre P L mem0) (hg : g < L.threads) {d d' : D} {t : TState}
    {ins : Instr} {e : Event} {o : Option TState} (hi : Inv d)
    (hat : (code L g).AtD (.inr (.cons d)) t) (hc : kernel.code[d.site.pc]? = some ins)
    (hf : Fires d.site.pc (eventTmpl Prod L g t ins.op) e o)
    (hn : Consumer.next L g d e = some (some d')) :
    d.clcHold + (if okPoll (clcResp L g) e then 1 else 0) =
      (if Execution.isBarId (tidOf L g / 32 / 4 + 1) e then 1 else 0) + d'.clcHold := by
  obtain ⟨hW, hA⟩ := clc_sites hpre hg hi hat hc hf
  obtain ⟨hok, -⟩ := clc_off hW hA
  have hbar : d.site ≠ .clcBar → Execution.isBarId (tidOf L g / 32 / 4 + 1) e = false :=
    fun hs => Bool.eq_false_iff.mpr fun h => hs (isBarId_clcBar hpre hat hc hf h)
  obtain ⟨site, mm, n, m', n', cp, ap, resp, x, acc, base⟩ := d
  cases site
  case clcWait =>
    obtain ⟨p, ok, acq, sc, -, rfl⟩ := clcWait_event hpre rfl hat hc hf
    obtain ⟨h1, -⟩ := okPoll_clc (L := L) (g := g) (pc := Site.clcWait.pc) (p := p) (ok := ok)
      (acq := acq) (sc := sc)
    simp only [Consumer.next, Option.some.injEq] at hn
    subst hn
    cases ok <;> simp [h1, Execution.isBarId, D.clcHold]
  case clcBar =>
    have hB : Execution.isBarId (tidOf L g / 32 / 4 + 1) e = true := by
      rw [clcBar_event hpre hat hc hf rfl]
      simp [Execution.isBarId]
    have hO : okPoll (clcResp L g) e = false := hok (by simp)
    simp only [Consumer.next] at hn
    split_ifs at hn <;> simp only [Option.some.injEq] at hn <;> subst hn <;>
      simp [D.clcHold, hO, hB]
  all_goals (clear hat hc hf hW hA; dsimp only at hok hbar)
  all_goals simp only [ne_eq, reduceCtorEq, not_false_eq_true, forall_const] at hok hbar
  all_goals simp only [Consumer.next] at hn
  clc_sweep hn
  all_goals simp [D.clcHold, hok, hbar]

/-- A consumer's step polls no accumulator-full barrier of another accumulator than its own. -/
theorem okPoll_accFull_other (hpre : Pre P L mem0) {d : D} {t : TState} {ins : Instr} {e : Event}
    {o : Option TState} (hi : Inv d) (h : AtD L g d t)
    (hc : kernel.code[d.site.pc]? = some ins)
    (hf : Fires d.site.pc (eventTmpl Prod L g t ins.op) e o)
    {j : Nat} (hj2 : j < 2) (hj : j ≠ accIdx L g) : okPoll (accFull L g j) e = false := by
  refine Bool.eq_false_iff.mpr fun h' => hj ?_
  obtain ⟨p, acq, sc, hk⟩ := okPoll_wait_form h'
  rcases wait_site hpre hi h hc hf hk with ⟨-, hm, -⟩ | ⟨-, hm, -⟩
  · have := congrArg Loc.addr hm
    simp only [Bar.loc, Bar.off] at this
    omega
  · simp only [Bar.loc, Bar.off] at hm
    omega

/-- Only a consumer's response poll and its accumulator arrival move its open task. -/
theorem tileOpen_next_of_ne {L : Launch} {g : Nat} {d d' : D} {e : Event} (hs : d.site ≠ .clcWait)
    (ha : d.site ≠ .accArrive) (hn : Consumer.next L g d e = some (some d')) :
    tileOpen d' = tileOpen d := by
  obtain ⟨site, mm, n, m', n', cp, ap, resp, x, acc, base⟩ := d
  simp only at hs ha
  cases site <;> simp only [Consumer.next] at hn <;> clc_sweep hn <;>
    first | exact absurd rfl hs | exact absurd rfl ha | simp [tileOpen]

/-- A consumer's step opens its task with a successful response poll and closes it with its
accumulator arrival, and moves its response count and its arrival count alike. -/
theorem tile_key (hpre : Pre P L mem0) (hg : g < L.threads) {d d' : D} {t : TState} {ins : Instr}
    {e : Event} {o : Option TState} (hi : Inv d) (ht : Consumer.tidOf L g < 256)
    (hat : (code L g).AtD (.inr (.cons d)) t)
    (hc : kernel.code[d.site.pc]? = some ins)
    (hf : Fires d.site.pc (eventTmpl Prod L g t ins.op) e o)
    (hn : Consumer.next L g d e = some (some d')) :
    (if okPoll (clcResp L g) e then 1 else 0) + tileOpen d =
      (if arrivesOn (accEmpty L g (accIdx L g)) e then 1 else 0) + tileOpen d' := by
  by_cases hs : d.site = .clcWait
  · obtain ⟨p, ok, acq, sc, -, he⟩ := clcWait_event hpre hs hat hc hf
    obtain ⟨hok, -⟩ := okPoll_clc (L := L) (g := g) (pc := d.site.pc) (p := p) (ok := ok)
      (acq := acq) (sc := sc)
    have har : ∀ (pc : Nat) (l : Loc) (p : Nat) (ok acq : Bool) (sc : MbarScope),
        arrivesOn (accEmpty L g (accIdx L g)) (⟨pc, .wait l p ok acq sc⟩ : Event) = false :=
      fun _ _ _ _ _ _ => by simp [arrivesOn, sourceArrive]
    subst he
    simp only [Consumer.next, hs] at hn
    cases ok <;> simp only [Option.some.injEq, Bool.false_eq_true, ↓reduceIte] at hn <;>
      subst hn <;>
      simp only [hok, har, Bool.false_eq_true, ↓reduceIte] <;>
      simp [tileOpen, hs]
  by_cases ha : d.site = .accArrive
  · obtain ⟨rel, sc, he⟩ := accArrive_event hpre hg ha hat hc hf
    subst he
    simp only [Consumer.next, ha, Option.some.injEq] at hn
    subst hn
    have hk : okPoll (clcResp L g) (⟨d.site.pc, .arrive (accEmpty L g (accIdx L g)) 0 1 rel sc⟩ :
        Event) = false := okPoll_notWait fun l p ok acq sc h => by cases h
    rw [hk, arrivesOn_arrive rfl]
    simp [tileOpen, ha]
  have hW : okPoll (clcResp L g) e = false := by
    refine Bool.eq_false_iff.mpr fun h' => hs ?_
    obtain ⟨p, acq, sc, hk⟩ := okPoll_wait_form h'
    exact ((clc_sites hpre hg hi hat hc hf).1 p true acq sc hk).1
  have hA : arrivesOn (accEmpty L g (accIdx L g)) e = false := by
    refine Bool.eq_false_iff.mpr fun h' => ha ?_
    obtain ⟨tx, c, rel, sc, hk⟩ := arrivesOn_form h'
    rcases arrive_site hpre hg hat hc hf hk with ⟨h1, -⟩ | ⟨-, hl⟩
    · exact h1
    · simp only [Bar.loc, Bar.off, accIdx] at hl
      omega
  simp [hW, hA, tileOpen_next_of_ne hs ha hn]
end Consumer

/-- Along a thread's run its CLC counts hold (`ClcPollInv`). -/
theorem clcPoll_inv (hpre : Pre P L mem0) (hg : g < L.threads) {es : List Event}
    (htr : (code L g).toMachine.Trace (some (code L g).init) es) :
    ∀ j d, (code L g).toMachine.after (some (code L g).init) (es.take j) = some (some d) →
      ClcPollInv L g d (es.take j) := by
  refine SiteMachine.run_inv (sound hpre hg) htr (ClcPollInv L g) ⟨quiet_nil, rfl⟩ ?_ (.inl rfl)
  intro d d' pre e t ins o hq hat hinv hc hf hn
  rcases d with p | (l | m | sd | cs)
  · obtain ⟨hq1, hq2⟩ := hq
    have hb : (pre ++ [e]).countP (Execution.isBarId (Consumer.tidOf L g / 32 / 4 + 1)) = 0 := by
      simp [List.countP_append, hq2, prologue_no_barId (Consumer.tidOf L g / 32 / 4 + 1) hc hf]
    have hq' : Quiet (pre ++ [e]) := hq1.snoc (Prologue.fires_quiet hc hf)
    change Prologue.next L g p e = some (some d') at hn
    rcases d' with p' | (l' | m' | sd' | cs')
    · exact ⟨hq', hb⟩
    all_goals try trivial
    obtain rfl := Prologue.next_cons hn
    have h0 : Prologue.consStart.clcHold = 0 := rfl
    have h3 : Consumer.tileOpen Prologue.consStart = 0 := rfl
    have h1 := (hq' (clcResp L g)).1
    have h2 := (hq' (Consumer.accEmpty L g (Consumer.accIdx L g))).2.1
    show okPolls (clcResp L g) (pre ++ [e]) =
        (pre ++ [e]).countP (Execution.isBarId (Consumer.tidOf L g / 32 / 4 + 1)) +
          Prologue.consStart.clcHold ∧
      okPolls (clcResp L g) (pre ++ [e]) =
        arrivals (Consumer.accEmpty L g (Consumer.accIdx L g)) (pre ++ [e]) +
          Consumer.tileOpen Prologue.consStart ∧
      ∀ j, j < 2 → j ≠ Consumer.accIdx L g → okPolls (Consumer.accFull L g j) (pre ++ [e]) = 0
    refine ⟨?_, ?_, fun j _ _ => (hq' _).1⟩
    · rw [hb, h0]
      omega
    · rw [h2, h3, h1]
  · obtain ⟨l', -, rfl⟩ := next_of_loader hn; trivial
  · obtain ⟨m', -, rfl⟩ := next_of_mma hn; trivial
  · obtain ⟨s', -, rfl⟩ := next_of_sched hn; trivial
  · obtain ⟨c', hc', rfl⟩ := next_of_cons hn
    obtain ⟨hq1, hq2, hq3⟩ := hq
    have hk := Consumer.clc_key hpre hg hinv.1 hat hc hf hc'
    have ht := Consumer.tile_key hpre hg hinv.1 hinv.2.1 hat hc hf hc'
    have hz : ∀ j, j < 2 → j ≠ Consumer.accIdx L g → okPoll (Consumer.accFull L g j) e = false :=
      fun j hj hn => Consumer.okPoll_accFull_other hpre hinv.1 hat hc hf hj hn
    show okPolls (clcResp L g) (pre ++ [e]) =
        (pre ++ [e]).countP (Execution.isBarId (Consumer.tidOf L g / 32 / 4 + 1)) + c'.clcHold ∧
      okPolls (clcResp L g) (pre ++ [e]) =
        arrivals (Consumer.accEmpty L g (Consumer.accIdx L g)) (pre ++ [e]) +
          Consumer.tileOpen c' ∧
      ∀ j, j < 2 → j ≠ Consumer.accIdx L g → okPolls (Consumer.accFull L g j) (pre ++ [e]) = 0
    refine ⟨?_, ?_, ?_⟩
    · rw [okPolls_snoc, List.countP_append, List.countP_singleton]
      omega
    · rw [okPolls_snoc, arrivals_snoc]
      omega
    · intro j hj hn
      rw [okPolls_snoc, hz j hj hn, hq3 j hj hn]
      simp

/-- A consumer's successful polls of its CTA's CLC response barrier are its arrivals on its group's
CLC barrier, plus the response it holds (`Consumer.D.clcHold`). -/
theorem cons_clc {X : Execution} (hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X)
    (hg : g < L.threads) {k : Nat} {c : Consumer.D}
    (hσ : V5.Frame.stateAt (code L) X g k = some (some (.inr (.cons c)))) :
    okPolls (Bar.loc L (g / L.block) ⟨.clc, 0, true⟩) ((X.tr g).take k) =
      ((X.tr g).take k).countP (Execution.isBarId (Consumer.tidOf L g / 32 / 4 + 1)) + c.clcHold :=
        by
  have htr := V5.Frame.trace (fun _ => sound hpre) hX hg
  obtain ⟨h1, -, -⟩ := clcPoll_inv hpre hg htr k _ hσ
  exact h1

/-- A consumer at the end of its trace: its successful accumulator-full polls and its open task are
its successful response polls, less the accumulator it holds, plus the open task of the response
it polls (`Consumer.tileOpen`): each task is one response poll, one accumulator poll and one
accumulator arrival. -/
theorem cons_tiles {X : Execution} (hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X)
    (hg : g < L.threads) {c : Consumer.D}
    (hσ : V5.Frame.stateAt (code L) X g (X.tr g).length = some (some (.inr (.cons c)))) :
    consCount L g (X.tr g) + Consumer.tileOpen c =
      okPolls (Bar.loc L (g / L.block) ⟨.clc, 0, true⟩) (X.tr g) + Consumer.holds c := by
  have htr := V5.Frame.trace (fun _ => sound hpre) hX hg
  have hT := clcPoll_inv hpre hg htr (X.tr g).length _ hσ
  have hA := Consumer.accInv hpre hg htr (X.tr g).length _ hσ
  rw [List.take_length] at hT hA
  obtain ⟨-, hT2, hO⟩ := hT
  obtain ⟨hC, -, -⟩ := hA
  have hacc : Consumer.accIdx L g < 2 := by
    have hw := role_warp hpre hX hg (X.tr g).length le_rfl (.cons c) hσ
    simp only [roleWarp, Prologue.warpOf, Consumer.accIdx, Consumer.tidOf] at hw ⊢
    omega
  have hsum : consCount L g (X.tr g) =
      okPolls (Consumer.accFull L g (Consumer.accIdx L g)) (X.tr g) := by
    unfold consCount
    rw [Finset.sum_eq_single (⟨Consumer.accIdx L g, hacc⟩ : Fin 2)]
    · intro b _ hb
      exact hO b b.isLt fun h => hb (Fin.ext h)
    · intro h
      exact absurd (Finset.mem_univ _) h
  have hC1 := hC (Consumer.accIdx L g) hacc
  simp only [↓reduceIte] at hC1
  have hT3 : okPolls (Bar.loc L (g / L.block) ⟨.clc, 0, true⟩) (X.tr g) =
      arrivals (Consumer.accEmpty L g (Consumer.accIdx L g)) (X.tr g) + Consumer.tileOpen c := hT2
  rw [hsum, hC1, hT3]
  omega

/-- A consumer's CLC barrier arrival follows a proxy fence after its latest successful poll of its
CTA's CLC response barrier. -/
theorem cons_clc_fence {X : Execution} (hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X)
    (hg : g < L.threads) {k : Nat} {e : Event} (he : X.get (g, k) = some e) {c : Consumer.D}
    (hσ : V5.Frame.stateAt (code L) X g k = some (some (.inr (.cons c)))) (hs : c.site = .clcBar) :
    ∃ j f, j < k ∧ X.get (g, j) = some f ∧
      f.kind = .fenceProxy (.async (some (.shared .cta))) none ∧
      okPolls (Bar.loc L (g / L.block) ⟨.clc, 0, true⟩) ((X.tr g).take j) =
        okPolls (Bar.loc L (g / L.block) ⟨.clc, 0, true⟩) ((X.tr g).take k) := by
  have htr := V5.Frame.trace (fun _ => sound hpre) hX hg
  obtain ⟨-, hm, -⟩ := clcInv hpre hg htr k _ hσ
  obtain ⟨j, f, hj, hfj, hfe, hcount⟩ :=
    hm (by simp [Prologue.Role.clcFenced, Consumer.D.clcFenced, hs])
  have hk' : k ≤ (X.tr g).length := (List.getElem?_eq_some_iff.mp he).1.le
  simp only [List.length_take, Nat.min_eq_left hk'] at hj
  refine ⟨j, f, hj, ?_, ?_, ?_⟩
  · rwa [List.getElem?_take_of_lt hj] at hfj
  · unfold isFence at hfe
    split at hfe
    · assumption
    · cases hfe
  · rwa [List.take_take, Nat.min_eq_left hj.le] at hcount

/-- A consumer's acknowledgement arrival on the CLC acknowledgement barrier happens at a state
holding no CLC response (its `clcHold` is 0). -/
theorem ack_hold {X : Execution} (hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X)
    (hg : g < L.threads) {k : Nat} {e : Event} (he : X.get (g, k) = some e) {c : Consumer.D}
    (hσ : V5.Frame.stateAt (code L) X g k = some (some (.inr (.cons c)))) {tx n : Nat} {rel : Bool}
    {sc : MbarScope} (ha : e.kind = .arrive (clcAck L g) tx n rel sc) : c.clcHold = 0 := by
  obtain ⟨t, ins, o, hat, hinv, hc, hfire⟩ :=
    V5.Frame.fired_site (fun _ => sound hpre) hX he hσ (.inl rfl)
  have hs := (Consumer.clc_sites hpre hg hinv.1 hat hc hfire).2 tx n rel sc ha
  simp [Consumer.D.clcHold, hs]
end
end PTX.Kernels.Fp16Gemm8192.Proof

/-! ## ConsumerOutEvents -/
namespace PTX.Kernels.Fp16Gemm8192.Proof
open PTX PTX.Proof PTX.V5 PTX.V5.Core PTX.V5.Domain
noncomputable section
namespace Consumer
variable {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat}
/-- A slice's drain waits for the reads of all but the latest bulk group. -/
theorem drain_event {d : D} {t : TState} {ins : Instr} {e : Event} {o : Option TState}
    (hc : kernel.code[d.site.pc]? = some ins)
    (hf : Fires d.site.pc (eventTmpl Prod L g t ins.op) e o) {k : Fin 8} (hs : d.site = .drain k) :
    e = ⟨d.site.pc, .bulkWait .read 1⟩ := by
  obtain ⟨site, mm, n, m', n', cp, ap, resp, x, acc, base⟩ := d
  simp only at hs hc hf ⊢
  subst hs
  rw [tmpl_drain k hc] at hf
  exact hf.1

/-- The final drain waits for every bulk group to complete. -/
theorem finalDrain_event {d : D} {t : TState} {ins : Instr} {e : Event} {o : Option TState}
    (hc : kernel.code[d.site.pc]? = some ins)
    (hf : Fires d.site.pc (eventTmpl Prod L g t ins.op) e o) (hs : d.site = .finalDrain) :
    e = ⟨d.site.pc, .bulkWait .full 0⟩ := by
  obtain ⟨site, mm, n, m', n', cp, ap, resp, x, acc, base⟩ := d
  simp only at hs hc hf ⊢
  subst hs
  rw [tmpl_finalDrain hc] at hf
  exact hf.1

/-- The register holding the address of chunk `i` of a slice of parity `b`. -/
@[expose]
def storeBase (b i : Nat) : Nat :=
  (if b = 0 then [573, 578, 583, 588] else [601, 606, 611, 616]).getD
    i 0

/-- Element `el` of chunk `i` of slice `k`'s stores writes four staging bytes: the event is a write
or undefined behaviour, and a write is of four bytes at the element's footprint. -/
theorem store_event_all (hpre : Pre P L mem0) {d : D} {t : TState} {ins : Instr} {e : Event}
    {o : Option TState} (hat : (code L g).AtD (.inr (.cons d)) t) (htid : tidOf L g < 256)
    (hc : kernel.code[d.site.pc]? = some ins)
    (hf : Fires d.site.pc (eventTmpl Prod L g t ins.op) e o) {k : Fin 8} {i el : Fin 4}
    (hs : d.site = .store k i el) :
    ((∃ a bs, e.kind = .wr a bs) ∨ ∃ f, e.kind = .ub f) ∧
    ∀ a bs, e.kind = .wr a bs →
      (a.loc = ⟨.shared, g / L.block, L.sharedBase + stagingOff (tidOf L g) (k.val % 2) i el⟩ ∧
        a.size = 4) ∧ bs.length = 4 := by
  rw [tmpl_store k i el hpre htid hs hat hc] at hf
  obtain ⟨rfl, -⟩ := hf
  refine ⟨.inl ⟨_, _, rfl⟩, fun a bs hk => ?_⟩
  cases hk
  exact ⟨⟨rfl, rfl⟩, by simp [storeWord, Value.toBytes, cvtPairV_bytes]⟩

theorem store_event (hpre : Pre P L mem0) {d : D} {t : TState} {ins : Instr} {e : Event}
    {o : Option TState} (hat : (code L g).AtD (.inr (.cons d)) t) (htid : tidOf L g < 256)
    (hc : kernel.code[d.site.pc]? = some ins)
    (hf : Fires d.site.pc (eventTmpl Prod L g t ins.op) e o) {k : Fin 8} {i el : Fin 4}
    (hs : d.site = .store k i el) :
    ∀ a bs, e.kind = .wr a bs →
      a.loc = ⟨.shared, g / L.block, L.sharedBase + stagingOff (tidOf L g) (k.val % 2) i el⟩ ∧
        a.size = 4 :=
  fun a bs hk => ((store_event_all hpre hat htid hc hf hs).2 a bs hk).1

/-- The register holding the staging buffer of slice parity `b`, the TMA store's source. -/
@[expose]
def tmaSrc (b : Nat) : Nat := if b = 0 then 596 else 624

/-- The register holding the output tensor map's address at slice `k`. -/
@[expose]
def tmaMap (k : Nat) : Nat :=
  [907, 909, 911, 913, 915, 917, 919, 921].getD k 0

private theorem code_tma_check : ∀ k : Fin 8,
    (kernel.code[Ref.refPcs.consPc (.tma k)]?).any (fun ins =>
      match ins.op with
      | .cpTensorStore (.reg m) _ s 0 _ .tile none =>
        decide (m = rTmaMap k) &&
        decide (s = rStageBase ⟨k.val % 2, Nat.mod_lt _ (by decide)⟩)
      | _ => false) = true := by
  decide +kernel

theorem code_tma_shape {k : Fin 8} {ins : Instr}
    (hc : kernel.code[Ref.refPcs.consPc (.tma k)]? = some ins) :
    ∃ cs pol, ins.op = .cpTensorStore (.reg (rTmaMap k)) cs
      (rStageBase ⟨k.val % 2, Nat.mod_lt _ (by decide)⟩) 0 pol .tile none := by
  have h := code_tma_check k
  rw [hc, Option.any_some] at h
  split at h
  · rename_i m cs s pol hmatch
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨cs, pol, hmatch⟩
  · cases h

/-- A slice's TMA store writes the output through the output tensor map from the staging buffer
of the slice's parity. -/
theorem tma_event (hpre : Pre P L mem0) {d : D} {t : TState} {ins : Instr} {e : Event}
    {o : Option TState} (hat : (code L g).AtD (.inr (.cons d)) t) (htid : tidOf L g < 256)
    (hc : kernel.code[d.site.pc]? = some ins)
    (hf : Fires d.site.pc (eventTmpl Prod L g t ins.op) e o) {k : Fin 8} (hs : d.site = .tma k) :
    ∀ a s, e.kind = .tensorStore a s → a = P.dMap ∧
      (⟨s.outer, s.descriptor⟩ : Σ n, TensorDescriptor.Descriptor n) =
        ⟨1, Fp16Gemm8192.mapD P.dBase P.dClass⟩ ∧
      s.sharedBase = ⟨.shared, g / L.block, L.sharedBase + stagingBase (tidOf L g) (k.val % 2)⟩ :=
        by
  have hbase := hpre.sharedRange
  unfold sharedBytes at hbase
  intro a s hk
  obtain ⟨site, mm, n, m', n', cp, ap, resp, x, acc, base⟩ := d
  simp only at hs hc hf hat ⊢
  subst hs
  obtain ⟨cs, pol, hop⟩ := code_tma_shape hc
  rw [hop] at hf
  have hmap : t.regs (rTmaMap k) = some (.ptr 64 true (.param "gemm_kernel_param_2") 0) :=
    hat.2.2.2.2.2.2.2.2.1
  have hsrc : t.regs (rStageBase ⟨k.val % 2, Nat.mod_lt _ (by decide)⟩) =
      some (Core.b32 (L.sharedBase + stagingBase (tidOf L g) (k.val % 2))) := by
    have hk2 : k.val % 2 = 0 ∨ k.val % 2 = 1 := by omega
    rcases hk2 with hk0 | hk1
    · have h0 : (⟨k.val % 2, Nat.mod_lt _ (by decide)⟩ : Fin 2) = 0 := Fin.ext hk0
      rw [h0, hk0]
      simpa [stagingBase, Nat.add_assoc] using hat.2.2.2.2.2.1.2.2.2.2.2.2.1
    · have h1 : (⟨k.val % 2, Nat.mod_lt _ (by decide)⟩ : Fin 2) = 1 := Fin.ext hk1
      rw [h1, hk1]
      have h' : L.sharedBase + 205824 + 16384 * (tidOf L g / 32 / 4) =
          L.sharedBase + stagingBase (tidOf L g) 1 := by unfold stagingBase; omega
      simpa [h'] using hat.2.2.2.2.2.1.2.2.2.2.2.2.2.1
  obtain ⟨hma, ⟨dsc, hd, hdesc⟩, hsh⟩ := fires_cpTensorStore_spec hf a s hk
  have hlt : L.sharedBase + stagingBase (tidOf L g) (k.val % 2) < 2 ^ 32 := by
    simp only [stagingBase]; omega
  have hsh' : sharedEffAddr L g t false (rStageBase ⟨k.val % 2, Nat.mod_lt _ (by decide)⟩) 0 =
      .ok ⟨.shared, g / L.block, L.sharedBase + stagingBase (tidOf L g) (k.val % 2)⟩ :=
    effAddr_b32 hsrc hlt
  rw [hsh'] at hsh
  have ha : a = P.dMap := by
    have h1 := hpre.mapAlignment.2.2
    have h2 := hpre.mapRange.2.2
    have hb : ({ name := "gemm_kernel_param_2", elementBits := 8, count := 128, alignment := 128 } :
        ParamObjectDecl).bytes = 128 := rfl
    simp [tensorMapAddress, readValue, readReg, hmap, hpre.paramD, mapParam, h1, bind,
      Except.bind, pure, Except.pure] at hma
    rw [hb, ite_eq_left ⟨le_refl _, by simpa using h2⟩] at hma
    exact (Except.ok.inj hma).symm
  subst ha
  rw [hpre.mapD] at hd
  refine ⟨rfl, ?_, (Except.ok.inj hsh).symm⟩
  simp only [TensorMode.transfer] at hdesc
  rw [hdesc]
  exact (Option.some.inj hd).symm

/-- A slice's TMA store specification is valid, with no row coordinates and no reduction. -/
theorem tma_valid {d : D} {t : TState} {ins : Instr} {e : Event} {o : Option TState}
    (hc : kernel.code[d.site.pc]? = some ins)
    (hf : Fires d.site.pc (eventTmpl Prod L g t ins.op) e o) {k : Fin 8} (hs : d.site = .tma k) :
    ∀ a s, e.kind = .tensorStore a s →
      TensorStore.Valid (g / L.block) s ∧ s.rows = none ∧ s.reduce = none := by
  intro a s hk
  obtain ⟨site, mm, n, m', n', cp, ap, resp, x, acc, base⟩ := d
  simp only at hs hc hf
  subst hs
  obtain ⟨cs, pol, hop⟩ := code_tma_shape hc
  rw [hop] at hf
  exact fires_cpTensorStore_form hf a s hk

/-- At a slice's TMA store the thread's latest event is its proxy fence. -/
@[expose]
def FenceRel (es : List Event) (d : D) : Prop :=
  ∀ k, d.site = .tma k →
    ∃ pc, es.getLast? = some ⟨pc, .fenceProxy (.async (some (.shared .cta))) none⟩

theorem fenceRel_step {d d' : D} {t : TState} {ins : Instr} {e : Event} {o : Option TState}
    {pre : List Event} (hc : kernel.code[d.site.pc]? = some ins)
    (hf : Fires d.site.pc (eventTmpl Prod L g t ins.op) e o) (hn : next L g d e = some (some d')) :
    FenceRel (pre ++ [e]) d' := by
  intro k hk
  obtain ⟨site, mm, n, m', n', cp, ap, resp, x, acc, base⟩ := d
  cases site
  case fence j =>
    simp only at hc hf
    rw [tmpl_fence j hc] at hf
    obtain ⟨rfl, -⟩ := hf
    exact ⟨(Site.fence j).pc, by simp⟩
  all_goals exfalso
  all_goals clear hc hf
  all_goals simp only [next] at hn
  clc_sweep hn
  all_goals simp_all

/-- Every byte a store through the output map reads lies in the 8 KB box at its shared base. -/
theorem mapD_readLoc {b : Nat} {cls : TensorDescriptor.AllocationClass} {s : TensorStore.Spec}
    (hd : (⟨s.outer, s.descriptor⟩ : Σ n, TensorDescriptor.Descriptor n) =
      ⟨1, Fp16Gemm8192.mapD b cls⟩) {x y k : Nat} {l : Loc}
    (h : TensorStore.readLoc s x y k = some l) :
    l.space = s.sharedBase.space ∧ l.cta = s.sharedBase.cta ∧ s.sharedBase.addr ≤ l.addr ∧
      l.addr < s.sharedBase.addr + 8192 := by
  obtain ⟨⟨outer, desc, origin, sb, rows⟩, red⟩ := s
  simp only [Sigma.mk.injEq] at hd
  obtain ⟨rfl, hdesc⟩ := hd
  cases hdesc
  simp only [TensorStore.readLoc, TensorTransfer.slotAt, Option.map_eq_some_iff] at h
  obtain ⟨slot, hslot, rfl⟩ := h
  split_ifs at hslot with hx hy hb
  cases hslot
  simp only [Fp16Gemm8192.mapD, encodeTiled, TensorTile.count, TensorTile.step, TensorTile.rows,
    TensorTile.rowsOf, TensorDescriptor.Format.bytes] at hx hy hb
  have hbd := swizzle_offset_bounds .b64 sb.addr
    (TensorTile.linearByte (Fp16Gemm8192.mapD b cls).box 2 .b64 x y k)
  simp only [TensorBox.sharedLoc, TensorTile.sharedByte]
  simp only [Fp16Gemm8192.mapD, encodeTiled, TensorTile.linearByte, TensorTile.rowBytes,
    TensorTile.swizzleWidth, TensorDescriptor.Format.bytes] at hbd ⊢
  simp [TensorTile.count, TensorTile.step,
    Fin.succ_zero_eq_one] at hx hy hbd ⊢
  omega

/-- The drains of a consumer's trace. At a slice's first barrier its latest event is its drain; at
its final drain its latest event is the last slice's bulk commit; and past its final drain (from
its exit barrier on), the final drain's wait for every bulk group (`bulkWait .full 0`), right after
that commit, is an event of the trace and no tensor store follows it. -/
@[expose]
def DrainRel (es : List Event) (d : D) : Prop :=
  (∀ k, d.site = .barA k → ∃ pc, es.getLast? = some ⟨pc, .bulkWait .read 1⟩) ∧
  (d.site = .finalDrain → ∃ pc, es.getLast? = some ⟨pc, .bulkCommit⟩) ∧
  (d.drained = true → ∃ j pc pc', 0 < j ∧ es[j]? = some ⟨pc, .bulkWait .full 0⟩ ∧
    es[j - 1]? = some ⟨pc', .bulkCommit⟩ ∧ ∀ i, j ≤ i → ∀ e a s, es[i]? = some e →
      e.kind ≠ .tensorStore a s)

/-- The slice and the number of staging stores a state has made in it: the position of a store site
(the stores before it), and sixteen at the slice's second barrier. -/
@[expose]
def D.storePos (d : D) : Option (Fin 8 × Nat) :=
  match d.site with
  | .store k i el => some (k, 4 * i.val + el.val)
  | .barB k => some (k, 16)
  | _ => none

/-- On a trace without undefined behaviour, the staging stores of the slice a thread is in are its
latest events: element `m` of the slice (chunk `m / 4`, element `m % 4`) is the write of that
element's four bytes. -/
@[expose]
def StoreRel (L : Launch) (g : Nat) (d : D) (es : List Event) : Prop :=
  (∀ e ∈ es, ∀ f, e.kind ≠ .ub f) → ∀ k n, d.storePos = some (k, n) → n ≤ es.length ∧
    ∀ m, m < n → ∃ pc a bs, es[es.length - n + m]? = some ⟨pc, .wr a bs⟩ ∧
      a.loc = ⟨.shared, g / L.block,
        L.sharedBase + stagingOff (tidOf L g) (k.val % 2) (m / 4) (m % 4)⟩ ∧
      a.size = 4 ∧ bs.length = 4

theorem storeRel_step (hpre : Pre P L mem0) {d d' : D} {t : TState} {ins : Instr} {e : Event}
    {o : Option TState} {pre : List Event} (hat : (code L g).AtD (.inr (.cons d)) t)
    (htid : tidOf L g < 256) (hc : kernel.code[d.site.pc]? = some ins)
    (hf : Fires d.site.pc (eventTmpl Prod L g t ins.op) e o) (hn : next L g d e = some (some d'))
    (hq : StoreRel L g d pre) : StoreRel L g d' (pre ++ [e]) := by
  intro hnu k n hpos
  have hnu' : ∀ x ∈ pre, ∀ f, x.kind ≠ .ub f :=
    fun x hx f => hnu x (List.mem_append_left _ hx) f
  have hne : ∀ f, e.kind ≠ .ub f :=
    fun f => hnu e (List.mem_append_right _ (List.mem_singleton.mpr rfl)) f
  obtain ⟨site, mm, n0, m', n', cp, ap, resp, x, acc, base⟩ := d
  cases site
  case store k0 i el =>
    obtain ⟨hk, hall⟩ := store_event_all hpre hat htid hc hf (k := k0) (i := i) (el := el) rfl
    obtain ⟨a, bs, hkind⟩ : ∃ a bs, e.kind = .wr a bs :=
      hk.resolve_right (by rintro ⟨f, hf'⟩; exact hne f hf')
    obtain ⟨⟨hloc, hsize⟩, hlen⟩ := hall a bs hkind
    obtain ⟨hle, hst⟩ := hq hnu' k0 (4 * i.val + el.val) rfl
    have hi := i.isLt
    have hel := el.isLt
    have hpos' : n = 4 * i.val + el.val + 1 ∧ k = k0 := by
      simp only [next] at hn
      split_ifs at hn <;> simp only [Option.some.injEq] at hn <;> subst hn <;>
        simp only [D.storePos, Option.some.injEq, Prod.mk.injEq] at hpos <;> omega
    obtain ⟨hn1, hk1⟩ := hpos'
    subst hn1 hk1
    obtain ⟨epc, ek⟩ := e
    simp only at hkind
    subst hkind
    refine ⟨by simp only [List.length_append, List.length_singleton]; omega, fun m hm => ?_⟩
    have hidx : (pre ++ [(⟨epc, .wr a bs⟩ : Event)]).length - (4 * i.val + el.val + 1) + m =
        pre.length - (4 * i.val + el.val) + m := by
      simp only [List.length_append, List.length_singleton]; omega
    rw [hidx]
    by_cases hm' : m < 4 * i.val + el.val
    · obtain ⟨pc, a', bs', h1, h2, h3, h4⟩ := hst m hm'
      refine ⟨pc, a', bs', ?_, h2, h3, h4⟩
      rw [List.getElem?_append_left (by omega)]
      exact h1
    · have hmeq : m = 4 * i.val + el.val := by omega
      refine ⟨epc, a, bs, ?_, ?_, hsize, hlen⟩
      · rw [show pre.length - (4 * i.val + el.val) + m = pre.length by omega]
        simp
      · rw [hloc, hmeq]
        simp only [Loc.mk.injEq, true_and]
        congr 2 <;> omega
  case barA k0 =>
    simp only [next, Option.some.injEq] at hn
    subst hn
    simp only [D.storePos, Option.some.injEq, Prod.mk.injEq] at hpos
    obtain ⟨-, rfl⟩ := hpos
    exact ⟨Nat.zero_le _, fun m hm => absurd hm (Nat.not_lt_zero _)⟩
  all_goals exfalso
  all_goals clear hq hc hf hat hnu hnu' hne
  all_goals simp only [next] at hn
  clc_sweep hn
  all_goals simp_all [D.storePos]

/-- The latest events of a thread at its proxy fence and at its TMA store: the output barrier
arrival (the fence follows it directly), then the fence. -/
@[expose]
def BarRel (L : Launch) (g : Nat) (d : D) (es : List Event) : Prop :=
  (∀ k, d.site = .fence k →
      ∃ pc, es.getLast? = some ⟨pc, .bar (outId L g) (some 128)⟩) ∧
    ∀ k, d.site = .tma k →
      2 ≤ es.length ∧ ∃ pc, es[es.length - 2]? = some ⟨pc, .bar (outId L g) (some 128)⟩

theorem barRel_step (hpre : Pre P L mem0) {d d' : D} {t : TState} {ins : Instr} {e : Event}
    {o : Option TState} {pre : List Event} (hat : (code L g).AtD (.inr (.cons d)) t)
    (hc : kernel.code[d.site.pc]? = some ins)
    (hf : Fires d.site.pc (eventTmpl Prod L g t ins.op) e o) (hn : next L g d e = some (some d'))
    (hq : BarRel L g d pre) : BarRel L g d' (pre ++ [e]) := by
  refine ⟨fun k hk => ?_, fun k hk => ?_⟩
  · obtain ⟨site, mm, n0, m', n', cp, ap, resp, x, acc, base⟩ := d
    cases site
    case barB k0 =>
      have he := out_bar_event hpre hat hc hf (k := k0) (.inr rfl)
      subst he
      exact ⟨_, List.getLast?_concat⟩
    all_goals exfalso
    all_goals clear hq hc hf hat
    all_goals simp only [next] at hn
    clc_sweep hn
    all_goals simp_all
  · obtain ⟨site, mm, n0, m', n', cp, ap, resp, x, acc, base⟩ := d
    cases site
    case fence k0 =>
      obtain ⟨pc, hl⟩ := hq.1 k0 rfl
      have hlen : 0 < pre.length := List.length_pos_of_ne_nil (by rintro rfl; simp at hl)
      refine ⟨by simp only [List.length_append, List.length_singleton]; omega, pc, ?_⟩
      rw [show (pre ++ [e]).length - 2 = pre.length - 1 by simp,
        List.getElem?_append_left (by omega), ← List.getLast?_eq_getElem?]
      exact hl
    all_goals exfalso
    all_goals clear hq hc hf hat
    all_goals simp only [next] at hn
    clc_sweep hn
    all_goals simp_all
end Consumer
end
end PTX.Kernels.Fp16Gemm8192.Proof

/-! ## ConsumerBulk -/
namespace PTX.Kernels.Fp16Gemm8192.Proof
open PTX PTX.Proof PTX.V5 PTX.V5.Core PTX.V5.Domain
noncomputable section
namespace Consumer
private theorem code_drain_op : ∀ k : Fin 8,
    kernel.code[(Site.drain k).pc]? = some Cert.Shard4.instr_bulkCopy_24
  | 0 => Cert.Shard4.code_bulkCopy_24 | 1 => Cert.Shard4.code_bulkCopy_27
  | 2 => Cert.Shard4.code_bulkCopy_30 | 3 => Cert.Shard4.code_bulkCopy_33
  | 4 => Cert.Shard4.code_bulkCopy_36 | 5 => Cert.Shard4.code_bulkCopy_39
  | 6 => Cert.Shard4.code_bulkCopy_42 | 7 => Cert.Shard4.code_bulkCopy_45

/-- The instruction at a drain site is a bulk-group wait. -/
theorem bulk_op {d : D} {ins : Instr} (hc : kernel.code[d.site.pc]? = some ins)
    (hs : (∃ k, d.site = .drain k) ∨ d.site = .finalDrain) :
    ∃ mode n, ins.op = .bulkWait mode n := by
  obtain ⟨site, mm, n, m', n', cp, ap, resp, x, acc, base⟩ := d
  simp only at hs hc ⊢
  rcases hs with ⟨k, rfl⟩ | rfl
  · obtain rfl := Option.some.inj (hc.symm.trans (code_drain_op k))
    exact ⟨_, _, rfl⟩
  · obtain rfl := Option.some.inj (hc.symm.trans Cert.Shard4.code_bulkCopy_48)
    exact ⟨_, _, rfl⟩
end Consumer

/-- **A consumer at a drain can perform its bulk-group wait.** -/
theorem cons_bulk_fire {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat} (hpre : Pre P L mem0)
    (hg : g < L.threads) {es : List Event} {c : Consumer.D} {t : TState}
    (hσ : (code L g).toMachine.after (some (code L g).init) es = some (some (.inr (.cons c))))
    (hs : (∃ k, c.site = .drain k) ∨ c.site = .finalDrain)
    (hr : Run kernel Prod L g {} es (some t)) :
    ∃ t1 u mode n, Relation.ReflTransGen (Tau kernel Prod L g) t t1 ∧
      EStep kernel Prod L g t1 ⟨t1.pc, .bulkWait mode n⟩ (some u) := by
  obtain ⟨t1, hl, hgood⟩ := SiteMachine.end_good (sound hpre hg) hr hσ
  have hout := SiteMachine.out_eq_of (sound hpre hg) hgood
  obtain ⟨ins, hc, -⟩ := ((sound hpre hg).steps (.inr (.cons c))).site hgood.2
  obtain ⟨mode, n, hop⟩ := Consumer.bulk_op (d := c) hc hs
  simp only [SiteMachine.tmpl, hc, hop] at hout
  exact ⟨t1, next t1, mode, n, hl, _, hout, rfl, rfl⟩
end
end PTX.Kernels.Fp16Gemm8192.Proof

/-! ## ConsumerStoreBytes -/
namespace PTX.Kernels.Fp16Gemm8192.Proof
open PTX PTX.Proof PTX.V5 PTX.V5.Core PTX.V5.Domain
noncomputable section
namespace Consumer
variable {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat}
/-- **A staging store writes its packed halves.** -/
theorem store_bytes {d : D} {t : TState} {ins : Instr} {e : Event} {o : Option TState}
    (hat : (code L g).AtD (.inr (.cons d)) t) (htid : tidOf L g < 256) (hpre : Pre P L mem0)
    (hc : kernel.code[d.site.pc]? = some ins)
    (hf : Fires d.site.pc (eventTmpl Prod L g t ins.op) e o) {k : Fin 8} {i el : Fin 4}
    (hs : d.site = .store k i el) :
    ∀ a bs, e.kind = .wr a bs → bs = (storeWord d.acc k i el).toBytes := by
  intro a bs hk
  rw [tmpl_store k i el hpre htid hs hat hc] at hf
  obtain ⟨rfl, -⟩ := hf
  cases hk
  rfl
end Consumer
end
end PTX.Kernels.Fp16Gemm8192.Proof

/-! ## ConsumerStoreTile -/
namespace PTX.Kernels.Fp16Gemm8192.Proof
open PTX PTX.Proof PTX.V5 PTX.V5.Core PTX.V5.Domain
noncomputable section
/-- A 32-bit value below `2 ^ 31` reads back as itself. -/
theorem toInt_ofNat_small {v : Nat} (h : v < 2 ^ 31) : (BitVec.ofNat 32 v).toInt = v := by
  exact Core.toInt_ofNat_lt32 h

/-- **A TMA store's origin** is the values of its two coordinate registers. -/
theorem fires_store_origin {A : List Assumption} {L : Launch} {g : Nat} {t : TState} {map : Opnd}
    {r0 r1 src : Nat} {off : Int} {policy : Option Opnd} {mode : TensorMode}
    {reduce : Option AtomOp} {pc : Nat} {e : Event} {o : Option TState} {v0 v1 : Nat}
    (hf : Fires pc (eventTmpl A L g t (.cpTensorStore map [.reg r0, .reg r1] src off policy mode
      reduce)) e o)
    (h0 : t.regs r0 = some (Core.b32 v0)) (h1 : t.regs r1 = some (Core.b32 v1))
    (hv0 : v0 < 2 ^ 31) (hv1 : v1 < 2 ^ 31) :
    ∀ a s, e.kind = .tensorStore a s → (mode = .tile → s.rows = none) ∧ s.reduce = reduce ∧
      ∀ i : Fin (s.outer + 1),
        s.origin i = if i.val = 0 then (v0 : Int) else if i.val = 1 then (v1 : Int) else 0 := by
  intro a s hk
  simp only [eventTmpl, tensorStoreTmpl] at hf
  cases hs : tensorStoreSpec L g t map [.reg r0, .reg r1] src off policy mode reduce with
  | error f =>
    simp only [hs, bind, Except.bind, ofExec, Fires] at hf
    rw [hf.1] at hk
    cases hk
  | ok r =>
    obtain ⟨a', s'⟩ := r
    simp only [hs, bind, Except.bind, pure, Except.pure, ofExec, Fires] at hf
    rw [hf.1] at hk
    cases hk
    unfold tensorStoreSpec at hs
    simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw,
      List.mapM_cons, List.mapM_nil, readBits_b32 h0 (by omega), readBits_b32 h1 (by omega)] at hs
    rcases hm : tensorMap L g t map [.reg r0, .reg r1] mode with f | ⟨a'', outer, d⟩ <;>
      rw [hm] at hs
    · cases hs
    rcases hsrc : sharedEffAddr L g t false src off with f | sl <;> simp only [hsrc] at hs
    all_goals repeat' (split at hs <;> (try (cases hs; done)))
    all_goals cases hs
    all_goals refine ⟨fun h => by subst h; rfl, rfl, fun i => ?_⟩
    all_goals rcases i with ⟨_ | _ | i, hi⟩
    all_goals first
      | (change (BitVec.ofNat 32 (BitVec.ofNat 64 v0).toNat).toInt = (v0 : Int)
         rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), toInt_ofNat_small hv0])
      | (change (BitVec.ofNat 32 (BitVec.ofNat 64 v1).toNat).toInt = (v1 : Int)
         rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), toInt_ofNat_small hv1])
      | rfl

namespace Consumer
variable {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat}
private theorem code_tma_coords : ∀ k : Fin 8,
    (kernel.code[Ref.refPcs.consPc (.tma k)]?).any (fun ins =>
      match ins.op with
      | .cpTensorStore _ [.reg c0, .reg c1] _ _ _ .tile none =>
        decide (c0 = rTmaC1 k) && decide (c1 = rTmaC2 k)
      | _ => false) = true := by
  decide +kernel

private theorem code_tma_coords_shape {k : Fin 8} {ins : Instr}
    (hc : kernel.code[Ref.refPcs.consPc (.tma k)]? = some ins) :
    ∃ map src off pol, ins.op =
      .cpTensorStore map [.reg (rTmaC1 k), .reg (rTmaC2 k)] src off pol .tile none := by
  have h := code_tma_coords k
  rw [hc, Option.any_some] at h
  split at h
  · rename_i map c0 c1 src off pol hmatch
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨map, src, off, pol, hmatch⟩
  · cases h

/-- **The origin of slice `k`'s TMA store**: column `256 n + 32 k`, row `512 m + 128 q + 256 r`. -/
theorem tma_origin {d : D} {t : TState} {ins : Instr} {e : Event} {o : Option TState}
    (hat : (code L g).AtD (.inr (.cons d)) t) (hi : Inv d) (htid : tidOf L g < 256)
    (hc : kernel.code[d.site.pc]? = some ins)
    (hf : Fires d.site.pc (eventTmpl Prod L g t ins.op) e o) {k : Fin 8} (hs : d.site = .tma k) :
    ∀ a s, e.kind = .tensorStore a s → s.rows = none ∧ s.reduce = none ∧ ∀ i : Fin (s.outer + 1),
      s.origin i = if i.val = 0 then ((256 * d.n + 32 * k.val : Nat) : Int)
        else if i.val = 1 then
          ((512 * d.m + 128 * (tidOf L g / 32 / 4) + 256 * (g / L.block % 2) : Nat) : Int)
        else 0 := by
  have hm := hi.m
  have hn := hi.n
  have hk32 := k.isLt
  have hq : tidOf L g / 32 / 4 < 2 := by omega
  have hr : g / L.block % 2 < 2 := Nat.mod_lt _ (by norm_num)
  obtain ⟨site, mm, n, m', n', cp, ap, resp, x, acc, base⟩ := d
  simp only at hs hc hf hat hm hn ⊢
  subst hs
  intro a s hk
  obtain ⟨map, src, off, pol, hop⟩ := code_tma_coords_shape hc
  rw [hop] at hf
  obtain ⟨-, hc1, hc2, -⟩ := hat.2.2.2.2.2.2.2.2
  dsimp only at hc1 hc2
  obtain ⟨hrow, hred, ho⟩ := fires_store_origin hf hc1 hc2 (by omega) (by omega) a s hk
  exact ⟨hrow rfl, hred, ho⟩
end Consumer
end
end PTX.Kernels.Fp16Gemm8192.Proof

/-! ## ConsumerTc -/
namespace PTX.Kernels.Fp16Gemm8192.Proof
open PTX PTX.Proof PTX.V5 PTX.V5.Core PTX.V5.Domain
noncomputable section
@[expose] def tcDataOp : Op → Bool
  | .tcLd .. | .tcWaitLd | .tcSt .. | .tcWaitSt => true
  | _ => false

theorem fires_tcData_op {A : List Assumption} {L : Launch} {g : Nat} {t : TState} {op : Op}
    {pc : Nat} {e : Event} {o : Option TState} (hf : Fires pc (eventTmpl A L g t op) e o)
    (hd : isTcData e = true) : tcDataOp op = true := by
  have hcls := fires_eventClass hf
  have hok : opEventClass op = .tcLd ∨ opEventClass op = .tcWaitLd ∨
      opEventClass op = .tcSt ∨ opEventClass op = .tcWaitSt := by
    cases he : e.kind <;> simp [isTcData, he] at hd
    rename_i tk
    cases tk <;> simp at hd
    all_goals
      rw [he] at hcls
      cases hc : opEventClass op <;> simp [hc, EventInClass] at hcls ⊢
  cases op with
  | mem a => cases hk : a.kind <;> simp [opEventClass, hk] at hok
  | warp w => cases hk : w.kind with
    | vote m _ => cases m <;> simp [opEventClass, hk] at hok
    | _ => simp [opEventClass, hk] at hok
  | fence f => cases f <;> simp [opEventClass] at hok
  | _ => simp [opEventClass, tcDataOp] at hok ⊢

/-- The kernel's Tensor Memory loads, stores and waits are at its load and wait sites (decided on
the code, in one pass). -/
theorem kernel_tcData_pcs :
    OpPcsFast kernel.code tcDataOp Ref.refTcDataPcs = true := by
  decide +kernel

/-- A thread's warp-collective Tensor Memory data events. -/
@[expose]
def dataOps (es : List Event) : Nat := es.countP isTcData

theorem dataOps_snoc (es : List Event) (e : Event) :
    dataOps (es ++ [e]) = dataOps es + if isTcData e then 1 else 0 := by
  simp [dataOps, List.countP_append]

/-- No prologue event is a Tensor Memory data event. -/
theorem Prologue.not_tcData {L : Launch} {g : Nat} {p : Prologue.D} {t : TState} {ins : Instr}
    {e : Event} {o : Option TState} (hc : kernel.code[p.site.pc]? = some ins)
    (hf : Fires p.site.pc (eventTmpl Prod L g t ins.op) e o) : isTcData e = false := by
  cases hd : isTcData e
  · rfl
  · exfalso
    have hpc := OpPcsFast.mem kernel_tcData_pcs hc (fires_tcData_op hf hd)
    obtain ⟨site, w⟩ := p
    simp only at hpc
    clear hc hf hd
    revert hpc
    cases site <;> simp only [Prologue.Site.pc] <;> decide +revert

namespace Consumer
variable {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat}
/-- The data events and the accumulator releases of a consumer: thirty-two data events per
release, plus the position in the tile being loaded. -/
@[expose]
def TcTile (L : Launch) (g : Nat) (d : D) (es : List Event) : Prop :=
  dataOps es = 32 * arrivals (accEmpty L g (accIdx L g)) es + d.tcPos

/-- A data event of a consumer is at a load or a wait. -/
theorem data_site {d : D} {t : TState} {ins : Instr} {e : Event} {o : Option TState}
    (hc : kernel.code[d.site.pc]? = some ins)
    (hf : Fires d.site.pc (eventTmpl Prod L g t ins.op) e o) (hd : isTcData e = true) :
    (∃ j, d.site = .load j) ∨ ∃ j, d.site = .loadWait j := by
  have hpc := OpPcsFast.mem kernel_tcData_pcs hc (fires_tcData_op hf hd)
  clear hc hf hd
  site_of_pc d hpc

theorem tc_step (hpre : Pre P L mem0) (hg : g < L.threads) {d d' : D} {t : TState}
    {ins : Instr} {e : Event} {o : Option TState} {pre : List Event}
    (hat : (code L g).AtD (.inr (.cons d)) t) (hc : kernel.code[d.site.pc]? = some ins)
    (hf : Fires d.site.pc (eventTmpl Prod L g t ins.op) e o) (hn : next L g d e = some (some d'))
    (hq : TcTile L g d pre) : TcTile L g d' (pre ++ [e]) := by
  have hR := arrives_acc_site hpre hg hat hc hf
  have hR0 : d.site ≠ .accArrive → arrivesOn (accEmpty L g (accIdx L g)) e = false :=
    fun hs => Bool.eq_false_iff.mpr fun h' => hs (hR h')
  have hD0 : (∀ j, d.site ≠ .load j) → (∀ j, d.site ≠ .loadWait j) → isTcData e = false := by
    intro h1 h2
    cases hd : isTcData e
    · rfl
    · rcases data_site hc hf hd with ⟨j, hj⟩ | ⟨j, hj⟩
      · exact absurd hj (h1 j)
      · exact absurd hj (h2 j)
  have hblk : L.block % 32 = 0 := by rw [hpre.block]
  unfold TcTile at hq ⊢
  rw [dataOps_snoc, arrivals_snoc]
  obtain ⟨site, mm, n, m', n', cp, ap, resp, x, acc, base⟩ := d
  cases site
  case load j =>
    have ha := hR0 (by simp)
    simp only [next] at hn
    split at hn
    · rename_i vals hk
      simp only [Option.some.injEq] at hn
      subst hn
      have hd : isTcData e = true := by simp [isTcData, hk]
      simp only [hd, ha, ↓reduceIte, Bool.false_eq_true, D.tcPos, Nat.add_zero] at hq ⊢
      omega
    · cases hn
  case loadWait j =>
    have ha := hR0 (by simp)
    have hd : isTcData e = true := by
      have htmpl := tmpl_loadWait (g := g) (t := t) j hpre rfl hc
      rw [htmpl] at hf
      obtain ⟨rfl, -⟩ := hf
      rfl
    simp only [next] at hn
    simp only [hd, ha, ↓reduceIte, Bool.false_eq_true, Nat.add_zero] at hq ⊢
    simp only [D.tcPos] at hq
    split_ifs at hn <;> simp only [Option.some.injEq] at hn <;> subst hn <;>
      simp only [D.tcPos] <;> omega
  case accArrive =>
    obtain ⟨rel, sc, rfl⟩ := accArrive_event hpre hg rfl hat hc hf
    have hd : isTcData ⟨(Site.accArrive).pc, .arrive (accEmpty L g (accIdx L g)) 0 1 rel sc⟩ =
        false := by simp [isTcData]
    simp only [next, Option.some.injEq] at hn
    subst hn
    simp only [hd, arrivesOn_arrive rfl, decide_true, ↓reduceIte, Bool.false_eq_true,
      Nat.add_zero, D.tcPos] at hq ⊢
    omega
  all_goals have hd := hD0 (fun _ h => by cases h) (fun _ h => by cases h)
  all_goals have ha := hR0 (by simp)
  all_goals clear hD0 hR hR0 hat hc hf
  all_goals simp only [hd, ha, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hq ⊢
  all_goals simp only [next] at hn
  all_goals revert hq
  clc_sweep hn
  all_goals simp [D.tcPos]
end Consumer
end
end PTX.Kernels.Fp16Gemm8192.Proof

/-! ## ConsumerTiles -/
namespace PTX.Kernels.Fp16Gemm8192.Proof
open PTX PTX.Proof PTX.V5 PTX.V5.Core PTX.V5.Domain
noncomputable section
set_option maxRecDepth 100000
namespace Consumer
variable {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat}
/-- **The tiles along a consumer's run.** -/
@[expose]
def TileRel (L : Launch) (g : Nat) (d : D) (es : List Event) : Prop :=
  (d.site = .setMaxReg → okPolls (clcResp L g) es = 0) ∧
  (d.site ≠ .setMaxReg → TileAt L g es (epoch L g d es) d.m d.n) ∧
  (1 ≤ d.clcStage → okPolls (clcResp L g) (es.take (es.length - d.clcStage)) + 1 =
    okPolls (clcResp L g) es) ∧
  (d.afterQuery = true → ReadClaim L g es (okPolls (clcResp L g) es - 1) d.x) ∧
  (d.afterBar = true → d.m' = (nextTile d).1 ∧ d.n' = (nextTile d).2) ∧
  (∀ k, d.site = .fence k ∨ d.site = .tma k → first L g = true)

/-- The response the latest successful poll's read holds, as the queries see it. -/
theorem query_claim {es : List Event} {n : Nat} {rr : ClcResponse}
    (hq : QueryRel L g n (.clc rr) es) (hn : 2 ≤ n)
    (hc : okPolls (clcResp L g) (es.take (es.length - n)) + 1 = okPolls (clcResp L g) es) :
    ReadClaim L g es (okPolls (clcResp L g) es - 1)
      ((rr.firstCta.map fun c => c.1.toNat).getD Loader.none32) := by
  obtain ⟨j, pc, p, acq, sc, pcr, a, bs, rr', hjn, hj, hj1, -, -, hrr, hv⟩ := hq.2 hn
  cases hv
  refine ⟨j, pc, p, acq, sc, pcr, a, bs, rr, hj, ?_, hj1, hrr, rfl⟩
  rw [show es.length - n = j by omega] at hc
  omega

/-- A consumer's event other than at its response poll is no successful response poll. -/
theorem not_okPoll (hpre : Pre P L mem0) (hg : g < L.threads) {d : D} {t : TState} {ins : Instr}
    {e : Event} {o : Option TState} (hi : Inv d) (h : AtD L g d t)
    (hc : kernel.code[d.site.pc]? = some ins)
    (hf : Fires d.site.pc (eventTmpl Prod L g t ins.op) e o) (hs : d.site ≠ .clcWait) :
    okPoll (clcResp L g) e = false := by
  cases hp : okPoll (clcResp L g) e
  · rfl
  · obtain ⟨p, acq, sc, hk⟩ := okPoll_wait_form hp
    exact absurd ((clc_sites hpre hg hi h hc hf).1 p true acq sc hk).1 hs

/-- A step that keeps the tile, the claimed CTA and the next tile, away from the response
poll. -/
theorem TileRel.frame {d d' : D} {pre : List Event} {e : Event} (hq : TileRel L g d pre)
    (hp : okPoll (clcResp L g) e = false) (hs : d.site ≠ .setMaxReg) (hs' : d'.site ≠ .setMaxReg)
    (hw : d.site ≠ .clcWait) (hw' : d'.site ≠ .clcWait) (hm : d'.m = d.m) (hn : d'.n = d.n)
    (hx : d'.x = d.x) (hm' : d'.m' = d.m') (hn' : d'.n' = d.n')
    (hq1 : d'.afterQuery = true → d.afterQuery = true)
    (hb1 : d'.afterBar = true → d.afterBar = true) (hst : d'.clcStage = 0)
    (h6 : ∀ k, d'.site = .fence k ∨ d'.site = .tma k → first L g = true) :
    TileRel L g d' (pre ++ [e]) := by
  obtain ⟨-, h2, -, h4, h5, -⟩ := hq
  have hpo : okPolls (clcResp L g) (pre ++ [e]) = okPolls (clcResp L g) pre := by
    rw [okPolls_snoc, hp]; simp
  have hep : epoch L g d' (pre ++ [e]) = epoch L g d pre := by
    simp only [epoch, hw, hw', ↓reduceIte, hpo]
  refine ⟨fun h => absurd h hs', fun _ => ?_, fun h => by rw [hst] at h; omega, fun h => ?_,
    fun h => ?_, ?_⟩
  · rw [hep, hm, hn]; exact (h2 hs).snoc e
  · rw [hpo, hx]; exact (h4 (hq1 h)).snoc e
  · have := h5 (hb1 h)
    simp only [nextTile, hm, hn, hx, hm', hn'] at this ⊢
    exact this
  · exact h6

/-- **One step of a consumer's run keeps its tiles.** -/
theorem tileRel_step (hpre : Pre P L mem0) (hg : g < L.threads) {d d' : D} {t : TState}
    {ins : Instr} {e : Event} {o : Option TState} {pre : List Event} (hi : Inv d)
    (hat : (code L g).AtD (.inr (.cons d)) t) (hc : kernel.code[d.site.pc]? = some ins)
    (hf : Fires d.site.pc (eventTmpl Prod L g t ins.op) e o) (hn : next L g d e = some (some d'))
    (hq : TileRel L g d pre) (hqr : QueryRel L g d.clcStage d.resp pre) :
    TileRel L g d' (pre ++ [e]) := by
  have hqs := fun {q : ClcQuery} {r : ClcResponse} (hk : e.kind = .clcQuery q r) =>
    query_site hat hc hf hk
  have hp : d.site ≠ .clcWait → okPoll (clcResp L g) e = false :=
    not_okPoll hpre hg hi hat hc hf
  obtain ⟨site, mm, n, m', n', cp, ap, resp, x, acc, base⟩ := d
  cases site
  case setMaxReg =>
    simp only [next, Option.some.injEq] at hn
    subst hn
    have hpo : okPolls (clcResp L g) (pre ++ [e]) = 0 := by
      rw [okPolls_snoc, hp (by simp), hq.1 rfl]; simp
    refine ⟨fun h => by simp at h, fun _ => ?_, fun h => by simp [D.clcStage] at h,
      fun h => by simp [D.afterQuery] at h, fun h => by simp [D.afterBar] at h, fun k hk => by
        simp at hk⟩
    simp only [epoch, ↓reduceIte, hpo]
    exact .inl ⟨rfl, rfl, rfl⟩
  case clcWait =>
    obtain ⟨p, ok, acq, sc, -, rfl⟩ := clcWait_event hpre rfl hat hc hf
    simp only [next] at hn
    have hloc : (⟨.shared, g / L.block, L.sharedBase + 104⟩ : Loc) = clcResp L g := rfl
    cases ok <;> simp only [Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hn <;> subst hn
    · have hpo : okPolls (clcResp L g) (pre ++ [⟨Site.clcWait.pc, .wait ⟨.shared, g / L.block,
          L.sharedBase + 104⟩ p false acq sc⟩]) = okPolls (clcResp L g) pre := by
        rw [okPolls_snoc, okPoll_wait rfl]; simp
      obtain ⟨h1, h2, -, -, -, -⟩ := hq
      refine ⟨fun h => by simp at h, fun _ => ?_, fun h => by simp [D.clcStage] at h,
        fun h => by simp [D.afterQuery] at h, fun h => by simp [D.afterBar] at h, fun k hk => by
          simp at hk⟩
      simp only [epoch, ↓reduceIte, hpo]
      exact (h2 (by simp)).snoc _
    · have hpo : okPolls (clcResp L g) (pre ++ [⟨Site.clcWait.pc, .wait ⟨.shared, g / L.block,
          L.sharedBase + 104⟩ p true acq sc⟩]) = okPolls (clcResp L g) pre + 1 := by
        rw [okPolls_snoc, okPoll_wait rfl, hloc]; simp
      obtain ⟨h1, h2, -, -, -, -⟩ := hq
      refine ⟨fun h => by simp at h, fun _ => ?_, fun _ => ?_,
        fun h => by simp [D.afterQuery] at h, fun h => by simp [D.afterBar] at h, fun k hk => by
          simp at hk⟩
      · simp only [epoch, hpo]
        have := (h2 (by simp)).snoc
          ⟨Site.clcWait.pc, .wait ⟨.shared, g / L.block, L.sharedBase + 104⟩ p true acq sc⟩
        simp only [epoch, ↓reduceIte, Nat.sub_zero] at this
        simpa [D.clcStage] using this
      · simp only [D.clcStage, List.length_append, List.length_singleton, Nat.add_sub_cancel,
          List.take_left', hpo]
  case clcLoad =>
    simp only [next] at hn
    split at hn
    · simp only [Option.map_eq_some_iff, Option.some.injEq] at hn
      obtain ⟨rr, -, rfl⟩ := hn
      have hpo : okPolls (clcResp L g) (pre ++ [e]) = okPolls (clcResp L g) pre := by
        rw [okPolls_snoc, hp (by simp)]; simp
      obtain ⟨h1, h2, h3, -, -, -⟩ := hq
      refine ⟨fun h => by simp at h, fun _ => ?_, fun _ => ?_,
        fun h => by simp [D.afterQuery] at h, fun h => by simp [D.afterBar] at h, fun k hk => by
          simp at hk⟩
      · simpa [epoch, hpo] using (h2 (by simp)).snoc e
      · have h3' := h3 (by simp [D.clcStage])
        simp only [D.clcStage] at h3' ⊢
        rw [hpo, ← h3', List.length_append, List.length_singleton,
          List.take_append_of_le_length (by omega), show pre.length + 1 - 2 = pre.length - 1 by
            omega]
    · cases hn
  case clcStatus =>
    simp only [next] at hn
    split at hn
    · rename_i q r hk
      simp only [Option.some.injEq] at hn
      subst hn
      have hpo : okPolls (clcResp L g) (pre ++ [e]) = okPolls (clcResp L g) pre := by
        rw [okPolls_snoc, hp (by simp)]; simp
      obtain ⟨h1, h2, h3, -, -, -⟩ := hq
      have he2 : TileAt L g (pre ++ [e]) (epoch L g ⟨.clcStatus, mm, n, m', n', cp, ap, resp, x,
        acc, base⟩ pre) mm n :=
        (h2 (by simp)).snoc e
      split_ifs with hfc
      · refine ⟨fun h => by simp at h, fun _ => ?_, fun _ => ?_,
          fun h => by simp [D.afterQuery] at h, fun h => by simp [D.afterBar] at h, fun k hk => by
            simp at hk⟩
        · simpa [epoch, hpo] using he2
        · have h3' := h3 (by simp [D.clcStage])
          simp only [D.clcStage] at h3' ⊢
          rw [hpo, ← h3', List.length_append, List.length_singleton,
            List.take_append_of_le_length (by omega),
            show pre.length + 1 - 3 = pre.length - 2 by omega]
      · refine ⟨fun h => by simp at h, fun _ => ?_, fun h => by simp [D.clcStage] at h,
          fun _ => ?_, fun h => by simp [D.afterBar] at h, fun k hk => by simp at hk⟩
        · simpa [epoch, hpo] using he2
        · obtain ⟨-, hr⟩ := hqs hk
          obtain ⟨j, pc, p, acq, sc, pcr, a, bs, rr, -, -, -, -, -, -, hv⟩ := hqr.2 (le_refl 2)
          simp only at hv
          subst hv
          have hrr := hr rr rfl
          subst hrr
          have hnone : r.firstCta = none := by
            cases hh : r.firstCta
            · rfl
            · simp [hh] at hfc
          have hcl := query_claim (n := 2) hqr (le_refl 2) (h3 (by simp [D.clcStage]))
          rw [hnone] at hcl
          rw [hpo]
          exact hcl.snoc e
    · cases hn
  case clcFirst =>
    simp only [next] at hn
    split at hn
    · rename_i q r hk
      simp only [Option.some.injEq] at hn
      subst hn
      have hpo : okPolls (clcResp L g) (pre ++ [e]) = okPolls (clcResp L g) pre := by
        rw [okPolls_snoc, hp (by simp)]; simp
      obtain ⟨h1, h2, h3, -, -, -⟩ := hq
      refine ⟨fun h => by simp at h, fun _ => ?_, fun h => by simp [D.clcStage] at h,
        fun _ => ?_, fun h => by simp [D.afterBar] at h, fun k hk => by simp at hk⟩
      · simpa [epoch, hpo] using (h2 (by simp)).snoc e
      · obtain ⟨-, hr⟩ := hqs hk
        obtain ⟨j, pc, p, acq, sc, pcr, a, bs, rr, -, -, -, -, -, -, hv⟩ :=
          hqr.2 (by simp [D.clcStage])
        simp only at hv
        subst hv
        have hrr := hr rr rfl
        subst hrr
        rw [hpo]
        exact (query_claim (n := 3) hqr (by omega) (h3 (by simp [D.clcStage]))).snoc e
    · cases hn
  case clcBar =>
    simp only [next] at hn
    split_ifs at hn <;> simp only [Option.some.injEq] at hn <;> subst hn
    · exact TileRel.frame hq (hp (by simp)) (by simp) (by simp) (by simp) (by simp) rfl rfl rfl rfl
        rfl (by simp [D.afterQuery]) (by simp [D.afterBar]) (by simp [D.clcStage])
        (fun k hk => by simp at hk)
    · have hpo : okPolls (clcResp L g) (pre ++ [e]) = okPolls (clcResp L g) pre := by
        rw [okPolls_snoc, hp (by simp)]; simp
      obtain ⟨-, h2, -, h4, -, -⟩ := hq
      refine ⟨fun h => by simp at h, fun _ => ?_, fun h => by simp [D.clcStage] at h,
        fun _ => ?_, fun _ => ⟨rfl, rfl⟩, fun k hk => by simp at hk⟩
      · simpa [epoch, hpo] using (h2 (by simp)).snoc e
      · rw [hpo]; exact (h4 rfl).snoc e
  case ack =>
    simp only [next, Option.some.injEq] at hn
    subst hn
    have hpo : okPolls (clcResp L g) (pre ++ [e]) = okPolls (clcResp L g) pre := by
      rw [okPolls_snoc, hp (by simp)]; simp
    obtain ⟨-, h2, -, h4, -, -⟩ := hq
    refine ⟨fun h => by simp at h, fun _ => ?_, fun h => by simp [D.clcStage] at h,
      fun _ => ?_, fun _ => ⟨rfl, rfl⟩, fun k hk => by simp at hk⟩
    · simpa [epoch, hpo] using (h2 (by simp)).snoc e
    · rw [hpo]; exact (h4 rfl).snoc e
  case commit k =>
    simp only [next] at hn
    split_ifs at hn with hk hx <;> simp only [Option.some.injEq] at hn <;> subst hn
    · exact TileRel.frame hq (hp (by simp)) (by simp) (by simp) (by simp) (by simp) rfl rfl rfl rfl
        rfl (by simp [D.afterQuery]) (by simp [D.afterBar]) (by simp [D.clcStage])
        (fun k hk => by simp at hk)
    · exact TileRel.frame hq (hp (by simp)) (by simp) (by simp) (by simp) (by simp) rfl rfl rfl rfl
        rfl (by simp [D.afterQuery]) (by simp [D.afterBar]) (by simp [D.clcStage])
        (fun k hk => by simp at hk)
    · have hpo : okPolls (clcResp L g) (pre ++ [e]) = okPolls (clcResp L g) pre := by
        rw [okPolls_snoc, hp (by simp)]; simp
      obtain ⟨-, -, -, h4, h5, -⟩ := hq
      have hr := h4 rfl
      obtain ⟨hm', hn'⟩ := h5 rfl
      simp only [nextTile, hx, ↓reduceIte] at hm' hn'
      refine ⟨fun h => by simp at h, fun _ => ?_, fun h => by simp [D.clcStage] at h,
        fun h => by simp [D.afterQuery] at h, fun h => by simp [D.afterBar] at h, fun k hk => by
          simp at hk⟩
      simp only [epoch, ↓reduceIte, Nat.sub_zero, hpo]
      exact .inr ⟨x, by have := hr.lt; omega, hr.snoc e, hx, hm', hn'⟩
  all_goals simp only [next] at hn
  all_goals (repeat' split at hn)
  all_goals first
    | (simp only [Option.some.injEq] at hn
       subst hn
       exact TileRel.frame hq (hp (by simp)) (by simp) (by simp) (by simp) (by simp) rfl rfl rfl
        rfl rfl (by simp [D.afterQuery]) (by simp [D.afterBar]) (by simp [D.clcStage])
        (by first
          | (intro k _; assumption)
          | (intro k _; exact hq.2.2.2.2.2 _ (.inl rfl))
          | (intro k hk; simp at hk)))
    | cases hn
end Consumer
end
end PTX.Kernels.Fp16Gemm8192.Proof

/-! ## ConsumerVals -/
namespace PTX.Kernels.Fp16Gemm8192.Proof
open PTX PTX.Proof PTX.V5 PTX.V5.Core PTX.V5.Domain
noncomputable section
namespace Consumer
variable {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat}
/-- The chunks of the tile a state holds as loaded: those before the load it is at, through the
load it waits for, and all sixteen from the release through the epilogue. -/
@[expose]
def D.loaded (d : D) : Nat := match d.site with
  | .load j => j.val
  | .loadWait j => j.val + 1
  | .accArrive | .drain _ | .barA _ | .store .. | .barB _ | .fence _ | .tma _ | .commit _ => 16
  | _ => 0

/-- The values of a consumer's run: its loaded entries are its loads' words, and on a trace without
undefined behaviour the slice's staging stores wrote their packed halves. -/
@[expose]
def ValRel (L : Launch) (g : Nat) (d : D) (es : List Event) : Prop :=
  (∀ ch, ch < d.loaded → ∃ kl pc vals, kl < es.length ∧
    es[kl]? = some ⟨pc, .tc (.ld (256 * accIdx L g + 16 * ch) vals .s32x32b)⟩ ∧
    (∀ w, w < 16 → vals[w]? = some (d.acc (16 * ch + w))) ∧
    arrivals (accEmpty L g (accIdx L g)) (es.take kl) + d.inEpi =
      arrivals (accEmpty L g (accIdx L g)) es) ∧
  ((∀ e ∈ es, ∀ f, e.kind ≠ .ub f) → ∀ k n, d.storePos = some (k, n) → n ≤ es.length ∧
    ∀ m, m < n → ∃ pc a bs, es[es.length - n + m]? = some ⟨pc, .wr a bs⟩ ∧
      bs = (storeWord d.acc k (m / 4) (m % 4)).toBytes)

/-- A step that is not a load keeps the accumulator; the loaded chunks shrink or stay, and while
some are held the epilogue flag stays, except at the release. -/
theorem next_vals {d d' : D} {e : Event} (hn : next L g d e = some (some d'))
    (hs : ∀ j, d.site ≠ .load j) :
    d'.acc = d.acc ∧ (0 < d'.loaded → d'.loaded ≤ d.loaded ∧
      (d'.inEpi = d.inEpi ∨ d.site = .accArrive)) := by
  obtain ⟨site, mm, n, m', n', cp, ap, resp, x, acc, base⟩ := d
  cases site
  case load j => exact absurd rfl (hs j)
  all_goals simp only [next] at hn
  all_goals clc_sweep hn
  all_goals simp_all [D.loaded, D.inEpi]

/-- An arrival on the accumulator's empty barrier is the release's. -/
theorem arrivals_frame {d : D} {t : TState} {ins : Instr} {e : Event} {o : Option TState}
    (hpre : Pre P L mem0) (hg : g < L.threads) (hat : (code L g).AtD (.inr (.cons d)) t)
    (hc : kernel.code[d.site.pc]? = some ins)
    (hf : Fires d.site.pc (eventTmpl Prod L g t ins.op) e o) (hs : d.site ≠ .accArrive)
    (pre : List Event) :
    arrivals (accEmpty L g (accIdx L g)) (pre ++ [e]) = arrivals (accEmpty L g (accIdx L g)) pre :=
      by
  have hR := arrives_acc_site hpre hg hat hc hf
  have h0 : arrivesOn (accEmpty L g (accIdx L g)) e = false :=
    Bool.eq_false_iff.mpr fun h' => hs (hR h')
  rw [arrivals_snoc, h0]
  simp

/-- One step of a consumer's run keeps its values. -/
theorem valRel_step (hpre : Pre P L mem0) (hg : g < L.threads) {d d' : D} {t : TState}
    {ins : Instr} {e : Event} {o : Option TState} {pre : List Event}
    (hat : (code L g).AtD (.inr (.cons d)) t) (htid : tidOf L g < 256)
    (hc : kernel.code[d.site.pc]? = some ins)
    (hf : Fires d.site.pc (eventTmpl Prod L g t ins.op) e o) (hn : next L g d e = some (some d'))
    (hq : ValRel L g d pre) : ValRel L g d' (pre ++ [e]) := by
  obtain ⟨hL, hS⟩ := hq
  have hlen : (pre ++ [e]).length = pre.length + 1 := by simp
  have hidx : ∀ kl, kl < pre.length → (pre ++ [e])[kl]? = pre[kl]? :=
    fun kl h => List.getElem?_append_left h
  have htake : ∀ kl, kl ≤ pre.length → (pre ++ [e]).take kl = pre.take kl :=
    fun kl h => List.take_append_of_le_length h
  refine ⟨fun ch hch => ?_, ?_⟩
  · by_cases hld : ∃ j, d.site = .load j
    · -- the load: chunk `j` is this event
      obtain ⟨j, hj⟩ := hld
      obtain ⟨site, mm, n, m', n', cp, ap, resp, x, acc, base⟩ := d
      simp only at hj
      subst hj
      simp only [next] at hn
      split at hn
      · rename_i vals sh hk
        simp only [Option.some.injEq] at hn
        subst hn
        obtain ⟨kfn, htmpl⟩ := tmpl_load j hpre htid rfl hat hc
        rw [htmpl] at hf
        obtain ⟨vals', hlv', he', -⟩ := hf
        have hlv : vals.length = 16 := by
          rw [he'] at hk
          simp only [Kind.tc.injEq, TcKind.ld.injEq] at hk
          obtain ⟨-, rfl, -⟩ := hk
          exact hlv'
        have hA := arrivals_frame hpre hg hat hc (by rw [htmpl]; exact ⟨vals', hlv', he', rfl⟩)
          (by simp) pre
        simp only [D.loaded] at hch
        rcases Nat.lt_or_ge ch j.val with hlt | hge
        · obtain ⟨kl, pc, vs, hkl, h1, h2, h3⟩ := hL ch (by simpa [D.loaded] using hlt)
          refine ⟨kl, pc, vs, by omega, by rw [hidx kl hkl]; exact h1, fun w hw => ?_, ?_⟩
          · rw [h2 w hw]
            simp only [loadAcc]
            rw [ite_eq_right_iff.mpr (fun h => absurd h (by omega))]
          · rw [htake kl hkl.le, hA]
            simpa [D.inEpi] using h3
        · obtain rfl : ch = j.val := by omega
          refine ⟨pre.length, e.pc, vals, by omega, ?_, fun w hw => ?_, ?_⟩
          · rw [List.getElem?_append_right le_rfl]
            simp only [Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq]
            rw [he'] at hk ⊢
            simp only [Kind.tc.injEq, TcKind.ld.injEq] at hk
            obtain ⟨rfl, rfl, rfl⟩ := hk
            rfl
          · have hw' : 16 * j.val ≤ 16 * j.val + w ∧ 16 * j.val + w < 16 * j.val + 16 := by omega
            simp only [loadAcc, hw', and_self, ↓reduceIte,
              show 16 * j.val + w - 16 * j.val = w by omega,
              List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show w < vals.length by omega)]
            rfl
          · rw [htake _ le_rfl, hA]
            simp [D.inEpi]
      · cases hn
    · push Not at hld
      obtain ⟨hacc, hsh⟩ := next_vals hn hld
      obtain ⟨hle, hepi⟩ := hsh (by omega)
      obtain ⟨kl, pc, vs, hkl, h1, h2, h3⟩ := hL ch (by omega)
      refine ⟨kl, pc, vs, by omega, by rw [hidx kl hkl]; exact h1, fun w hw => by
        rw [h2 w hw, hacc], ?_⟩
      rw [htake kl hkl.le]
      rcases hepi with hepi | hacs
      · rw [hepi, arrivals_frame hpre hg hat hc hf (by
          intro h
          obtain ⟨site, mm, n, m', n', cp, ap, resp, x, acc, base⟩ := d
          simp only at h hn hepi
          subst h
          simp only [next, Option.some.injEq] at hn
          subst hn
          simp [D.inEpi] at hepi) pre]
        exact h3
      · obtain ⟨rel, sc, rfl⟩ := accArrive_event hpre hg hacs hat hc hf
        obtain ⟨site, mm, n, m', n', cp, ap, resp, x, acc, base⟩ := d
        simp only at hacs h3 hn
        subst hacs
        simp only [next, Option.some.injEq] at hn
        subst hn
        rw [arrivals_snoc]
        simp only [D.inEpi, arrivesOn, sourceArrive] at h3 ⊢
        simp
        omega
  · intro hnu k n hpos
    have hnu' : ∀ x ∈ pre, ∀ f, x.kind ≠ .ub f :=
      fun x hx f => hnu x (List.mem_append_left _ hx) f
    have hne : ∀ f, e.kind ≠ .ub f :=
      fun f => hnu e (List.mem_append_right _ (List.mem_singleton.mpr rfl)) f
    obtain ⟨site, mm, n0, m', n', cp, ap, resp, x, acc, base⟩ := d
    cases site
    case store k0 i el =>
      obtain ⟨hk, -⟩ := store_event_all hpre hat htid hc hf (k := k0) (i := i) (el := el) rfl
      obtain ⟨a, bs, hkind⟩ : ∃ a bs, e.kind = .wr a bs :=
        hk.resolve_right (by rintro ⟨f, hf'⟩; exact hne f hf')
      have hbs := store_bytes hat htid hpre hc hf (k := k0) (i := i) (el := el) rfl a bs hkind
      obtain ⟨hle, hst⟩ := hS hnu' k0 (4 * i.val + el.val) rfl
      have hi := i.isLt
      have hel := el.isLt
      have hpos' : n = 4 * i.val + el.val + 1 ∧ k = k0 ∧ d'.acc = acc := by
        simp only [next] at hn
        split_ifs at hn <;> simp only [Option.some.injEq] at hn <;> subst hn <;>
          simp only [D.storePos, Option.some.injEq, Prod.mk.injEq] at hpos <;>
          exact ⟨by omega, by omega, rfl⟩
      obtain ⟨hn1, hk1, hacc⟩ := hpos'
      subst hn1 hk1
      rw [hacc]
      obtain ⟨epc, ek⟩ := e
      simp only at hkind
      subst hkind
      refine ⟨by simp only [List.length_append, List.length_singleton]; omega, fun m hm => ?_⟩
      have hidx : (pre ++ [(⟨epc, .wr a bs⟩ : Event)]).length - (4 * i.val + el.val + 1) + m =
          pre.length - (4 * i.val + el.val) + m := by
        simp only [List.length_append, List.length_singleton]; omega
      rw [hidx]
      by_cases hm' : m < 4 * i.val + el.val
      · obtain ⟨pc, a', bs', h1, h2⟩ := hst m hm'
        refine ⟨pc, a', bs', ?_, h2⟩
        rw [List.getElem?_append_left (by omega)]
        exact h1
      · have hmeq : m = 4 * i.val + el.val := by omega
        refine ⟨epc, a, bs, ?_, ?_⟩
        · rw [show pre.length - (4 * i.val + el.val) + m = pre.length by omega]
          simp
        · rw [hbs, hmeq, show (4 * i.val + el.val) / 4 = i.val by omega,
            show (4 * i.val + el.val) % 4 = el.val by omega]
    case barA k0 =>
      simp only [next, Option.some.injEq] at hn
      subst hn
      simp only [D.storePos, Option.some.injEq, Prod.mk.injEq] at hpos
      obtain ⟨-, rfl⟩ := hpos
      exact ⟨Nat.zero_le _, fun m hm => absurd hm (Nat.not_lt_zero _)⟩
    all_goals exfalso
    all_goals clear hS hc hf hat hnu hnu' hne hL
    all_goals simp only [next] at hn
    clc_sweep hn
    all_goals simp_all [D.storePos]
end Consumer
end
end PTX.Kernels.Fp16Gemm8192.Proof

/-! ## ConsumerOutFacts -/
namespace PTX.Kernels.Fp16Gemm8192.Proof
open PTX PTX.Proof PTX.V5 PTX.V5.Core PTX.V5.Domain
noncomputable section
/-- The kernel's stores are its staging stores and the allocation write (decided on the code). -/
private theorem kernel_write_pcs :
    OpPcs kernel.code writeOp
      ((List.finRange 8).flatMap (fun k =>
        (List.finRange 4).flatMap (fun i =>
          (List.finRange 4).map (fun el => Ref.refPcs.consPc (.store k i el)))) ++
        [Ref.refPcs.proPc .alloc]) = true :=
  OpPcsFast.opPcs (by decide +kernel)

/-- The kernel's tensor stores are its slices' TMA stores (decided on the code). -/
private theorem kernel_tensorStore_pcs :
    OpPcs kernel.code tensorStoreOp
      ((List.finRange 8).map (fun k => Ref.refPcs.consPc (.tma k))) = true :=
  OpPcsFast.opPcs (by decide +kernel)

private def bulkWaitOp (op : Op) : Bool := decide (opEventClass op = .bulkWait)

private theorem fires_bulkWait_op {A : List Assumption} {L : Launch} {g pc : Nat}
    {t : TState} {op : Op} {e : Event} {o : Option TState}
    (hf : Fires pc (eventTmpl A L g t op) e o) {m : BulkGroup.WaitMode} {r : Nat}
    (hk : e.kind = .bulkWait m r) : bulkWaitOp op = true := by
  have hcls := fires_eventClass hf
  rw [hk] at hcls
  cases hc : opEventClass op <;> simp [hc, EventInClass, bulkWaitOp] at hcls ⊢

/-- The kernel's bulk waits are its drains (decided on the code). -/
private theorem kernel_bulkWait_pcs :
    OpPcs kernel.code bulkWaitOp
      ((List.finRange 8).map (fun k => Ref.refPcs.consPc (.drain k)) ++
        [Ref.refPcs.consPc .finalDrain]) = true :=
  OpPcsFast.opPcs (by decide +kernel)

namespace Consumer
variable {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat}
/-- A consumer's stores, TMA stores and bulk waits are at its staging stores, its TMA stores and
its drains (decided on the code). -/
theorem out_site {d : D} {t : TState} {ins : Instr} {e : Event} {o : Option TState}
    (hc : kernel.code[d.site.pc]? = some ins)
    (hf : Fires d.site.pc (eventTmpl Prod L g t ins.op) e o) :
    (∀ a bs, e.kind = .wr a bs → ∃ k i el, d.site = .store k i el) ∧
      (∀ a sp, e.kind = .tensorStore a sp → ∃ k, d.site = .tma k) ∧
      ∀ m r, e.kind = .bulkWait m r → (∃ k, d.site = .drain k) ∨ d.site = .finalDrain := by
  refine ⟨fun a bs hk => ?_, fun a sp hk => ?_, fun m r hk => ?_⟩
  · have hpc := OpPcs.mem kernel_write_pcs hc (fires_write_op hf hk)
    clear hc hf hk; site_of_pc d hpc
  · have hpc := OpPcs.mem kernel_tensorStore_pcs hc (fires_tensorStore_op hf hk)
    clear hc hf hk; site_of_pc d hpc
  · have hpc := OpPcs.mem kernel_bulkWait_pcs hc (fires_bulkWait_op hf hk)
    clear hc hf hk; site_of_pc d hpc

theorem drainRel_step {d d' : D} {t : TState} {ins : Instr} {e : Event} {o : Option TState}
    {pre : List Event} (hc : kernel.code[d.site.pc]? = some ins)
    (hf : Fires d.site.pc (eventTmpl Prod L g t ins.op) e o) (hn : next L g d e = some (some d'))
    (hq : DrainRel pre d) : DrainRel (pre ++ [e]) d' := by
  obtain ⟨hq1, hq2, hq3⟩ := hq
  refine ⟨?_, ?_, ?_⟩
  · intro k hk
    obtain ⟨site, mm, n, m', n', cp, ap, resp, x, acc, base⟩ := d
    cases site
    case drain j =>
      have := drain_event hc hf (k := j) rfl
      rw [this]
      exact ⟨_, List.getLast?_concat⟩
    all_goals exfalso
    all_goals clear hc hf hq1 hq2 hq3
    all_goals simp only [next] at hn
    clc_sweep hn
    all_goals simp_all
  · intro hk
    obtain ⟨site, mm, n, m', n', cp, ap, resp, x, acc, base⟩ := d
    cases site
    case commit j =>
      have he : e = ⟨(Site.commit j).pc, .bulkCommit⟩ := by
        rw [tmpl_commit j hc] at hf
        exact hf.1
      rw [he]
      exact ⟨_, List.getLast?_concat⟩
    all_goals exfalso
    all_goals clear hc hf hq1 hq2 hq3
    all_goals simp only [next] at hn
    clc_sweep hn
    all_goals simp_all
  · intro hk
    obtain ⟨site, mm, n, m', n', cp, ap, resp, x, acc, base⟩ := d
    cases site
    case finalDrain =>
      have he := finalDrain_event hc hf rfl
      obtain ⟨pc, hlast⟩ := hq2 rfl
      have hne : pre ≠ [] := by
        rintro rfl
        simp at hlast
      have hpos : 0 < pre.length := List.length_pos_iff.mpr hne
      refine ⟨pre.length, (Site.finalDrain).pc, pc, hpos, ?_, ?_, ?_⟩
      · rw [List.getElem?_append_right (le_refl _), he]
        simp
      · rw [List.getElem?_append_left (by omega), ← List.getLast?_eq_getElem?]
        exact hlast
      · intro i hi e' a s he'
        have hi' : i = pre.length := by
          have := (List.getElem?_eq_some_iff.mp he').1
          simp only [List.length_append, List.length_singleton] at this
          omega
        subst hi'
        rw [List.getElem?_append_right (le_refl _)] at he'
        simp only [Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq] at he'
        subst he'
        intro hk'
        rw [he] at hk'
        cases hk'
    case exitArrive | exitWait | relinquish | ldBase | dealloc =>
      obtain ⟨j, pc, pc', hj, h1, h2, h3⟩ := hq3 rfl
      have hjl : j < pre.length := (List.getElem?_eq_some_iff.mp h1).1
      refine ⟨j, pc, pc', hj, ?_, ?_, ?_⟩
      · rw [List.getElem?_append_left hjl]
        exact h1
      · rw [List.getElem?_append_left (by omega)]
        exact h2
      · intro i hi e' a s he'
        by_cases hil : i < pre.length
        · rw [List.getElem?_append_left hil] at he'
          exact h3 i hi e' a s he'
        · have hi' : i = pre.length := by
            have := (List.getElem?_eq_some_iff.mp he').1
            simp only [List.length_append, List.length_singleton] at this
            omega
          subst hi'
          rw [List.getElem?_append_right (le_refl _)] at he'
          simp only [Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq] at he'
          subst he'
          intro hk'
          obtain ⟨k', hk''⟩ := (out_site hc hf).2.1 a s hk'
          cases hk''
    all_goals exfalso
    all_goals clear hc hf hq1 hq2 hq3
    all_goals simp only [next] at hn
    clc_sweep hn
    all_goals simp_all [D.drained]

theorem TmaRel.keep {d d' : D} {es : List Event} {e : Event} (h : TmaRel L g d es)
    (hs : isTensorStore e = false) (hc : isCommit e = false) (hp : d'.tmaPend = d.tmaPend)
    (hf : ∀ k, d'.site = .fence k ∨ d'.site = .tma k → first L g = true) :
    TmaRel L g d' (es ++ [e]) := by
  refine ⟨hf, fun hnu => ?_⟩
  rw [storeIssues_snoc, (counts_snoc (L := L) (g := g) es e).2, hs, hc, hp]
  simpa using h.2 fun x hx => hnu x (List.mem_append_left _ hx)

theorem tmaRel_step {d d' : D} {t : TState} {ins : Instr} {e : Event} {o : Option TState}
    {pre : List Event} (hc : kernel.code[d.site.pc]? = some ins)
    (hf : Fires d.site.pc (eventTmpl Prod L g t ins.op) e o) (hn : next L g d e = some (some d'))
    (hq : TmaRel L g d pre) : TmaRel L g d' (pre ++ [e]) := by
  have hS : (∀ k, d.site ≠ .tma k) → isTensorStore e = false := by
    intro hT
    unfold isTensorStore
    split
    · rename_i a sp hk
      obtain ⟨k, hs⟩ := (out_site hc hf).2.1 a sp hk
      exact absurd hs (hT k)
    · rfl
  have hC : (∀ k, d.site ≠ .commit k) → isCommit e = false := by
    intro hT
    unfold isCommit
    split
    · rename_i hk
      have hpc := OpPcs.mem kernel_commit_pcs hc (fires_bulkCommit_op hf hk)
      obtain ⟨k, hs⟩ : ∃ k, d.site = .commit k := by
        clear hn hq hT hc hf hk hS
        site_of_pc d hpc
      exact absurd hs (hT k)
    · rfl
  obtain ⟨hq1, hq2⟩ := hq
  obtain ⟨site, mm, n, m', n', cp, ap, resp, x, acc, base⟩ := d
  cases site
  case tma k =>
    have hfirst := hq1 k (.inr rfl)
    have hcm := hC (fun _ h => by cases h)
    simp only [next, Option.some.injEq] at hn
    subst hn
    refine ⟨fun _ h => by simp at h, fun hnu => ?_⟩
    obtain ⟨cs, pol, hop⟩ := code_tma_shape hc
    rw [hop] at hf
    have hst : isTensorStore e = true := by
      rcases fires_cpTensorStore_kind hf with ⟨a, sp, hk⟩ | ⟨f, hk⟩
      · simp [isTensorStore, hk]
      · exact absurd hk (hnu e (List.mem_append_right _ (List.mem_singleton.mpr rfl)) f)
    rw [storeIssues_snoc, (counts_snoc (L := L) (g := g) pre e).2, hst, hcm,
      hq2 fun x hx => hnu x (List.mem_append_left _ hx)]
    simp [hfirst, D.tmaPend]
  case commit k =>
    have he : e = ⟨(Site.commit k).pc, .bulkCommit⟩ := by
      rw [tmpl_commit k hc] at hf
      exact hf.1
    subst he
    refine ⟨fun k' hk' => ?_, fun hnu => ?_⟩
    · simp only [next] at hn
      split_ifs at hn <;> simp only [Option.some.injEq] at hn <;> subst hn <;> simp at hk'
    · have h2 := hq2 fun x hx => hnu x (List.mem_append_left _ hx)
      rw [storeIssues_snoc, (counts_snoc (L := L) (g := g) pre _).2]
      simp only [isTensorStore, isCommit, Bool.false_eq_true, ↓reduceIte, Nat.add_zero, D.tmaPend]
        at h2 ⊢
      simp only [next] at hn
      split_ifs at hn <;> simp only [Option.some.injEq] at hn <;> subst hn <;>
        split_ifs at h2 ⊢ <;> omega
  case barB k =>
    have hs := hS (fun _ h => by cases h)
    have hcm := hC (fun _ h => by cases h)
    simp only [next] at hn
    split_ifs at hn with hfirst <;> simp only [Option.some.injEq] at hn <;> subst hn
    · exact TmaRel.keep ⟨hq1, hq2⟩ hs hcm (by simp [D.tmaPend]) fun _ _ => hfirst
    · refine ⟨fun _ h => by simp at h, fun hnu => ?_⟩
      rw [storeIssues_snoc, (counts_snoc (L := L) (g := g) pre e).2, hs, hcm]
      have h2 := hq2 fun x hx => hnu x (List.mem_append_left _ hx)
      simp only [hfirst, Bool.false_eq_true, ↓reduceIte] at h2 ⊢
      simpa using h2
  case fence k =>
    have hs := hS (fun _ h => by cases h)
    have hcm := hC (fun _ h => by cases h)
    simp only [next, Option.some.injEq] at hn
    subst hn
    exact TmaRel.keep ⟨hq1, hq2⟩ hs hcm (by simp [D.tmaPend]) fun _ _ => hq1 k (.inl rfl)
  all_goals have hs := hS (fun _ h => by cases h)
  all_goals have hcm := hC (fun _ h => by cases h)
  all_goals clear hS hC hc hf
  all_goals refine TmaRel.keep ⟨hq1, hq2⟩ hs hcm ?_ ?_
  all_goals simp only [next] at hn
  all_goals clear hq1 hq2 hs hcm
  clc_sweep hn
  all_goals simp [D.tmaPend]
end Consumer

variable {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat}
/-- No prologue event is a tensor store. -/
theorem prologue_no_store {p : Prologue.D} {t : TState} {ins : Instr} {e : Event}
    {o : Option TState} (hc : kernel.code[p.site.pc]? = some ins)
    (hf : Fires p.site.pc (eventTmpl Prod L g t ins.op) e o) : isTensorStore e = false := by
  obtain ⟨site, w⟩ := p
  simp only at hc hf
  unfold isTensorStore
  split
  · rename_i a sp hk
    have hpc := OpPcs.mem kernel_tensorStore_pcs hc (fires_tensorStore_op hf hk)
    clear hc hf hk
    exfalso
    revert hpc
    cases site <;> simp only [Prologue.Site.pc] <;> decide +revert
  · rfl

/-- The run invariant of a consumer's thread: a prologue state has no output barrier arrival, no
commit and no tensor store, and a consumer state has its output counts (`OutRel`), its CLC query,
its exit read when it is doomed, its fence and drain relations, its TMA stores (`TmaRel`) and its
reads of responses (`ReadInv`). -/
@[expose]
def ConsInv (L : Launch) (g : Nat) : ThreadD → List Event → Prop
  | .inl _, es => Consumer.outBars L g es = 0 ∧ commits es = 0 ∧ Quiet es ∧ dataOps es = 0 ∧
      storeIssues es = 0
  | .inr (.cons c), es => Consumer.OutRel L g c es ∧ QueryRel L g c.clcStage c.resp es ∧
      (c.doomed → FailRead L g es) ∧ Consumer.FenceRel es c ∧ Consumer.DrainRel es c ∧
      Consumer.OutTile L g c es ∧ Consumer.TcTile L g c es ∧
      (Consumer.StoreRel L g c es ∧ Consumer.ValRel L g c es) ∧
      Consumer.BarRel L g c es ∧ Consumer.TileRel L g c es ∧ Consumer.TmaRel L g c es ∧
      Consumer.ReadInv L g c es
  | _, _ => True

theorem consInv (hpre : Pre P L mem0) (hg : g < L.threads) {es : List Event}
    (htr : (code L g).toMachine.Trace (some (code L g).init) es) :
    ∀ j d, (code L g).toMachine.after (some (code L g).init) (es.take j) = some (some d) →
      ConsInv L g d (es.take j) := by
  refine SiteMachine.run_inv (sound hpre hg) htr (ConsInv L g)
    ⟨rfl, rfl, quiet_nil, rfl, rfl⟩ ?_ (.inl rfl)
  intro d d' pre e t ins o hq hat hinv hc hf hn
  rcases d with p | (l | m | sd | cs)
  · obtain ⟨hb, hcm⟩ := prologue_no_bar hc hf
    obtain ⟨h1, h2⟩ := Consumer.counts_snoc (L := L) (g := g) pre e
    simp only [hb, hcm, hq.1, hq.2.1, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at h1 h2
    have hq' : Quiet (pre ++ [e]) := hq.2.2.1.snoc (Prologue.fires_quiet hc hf)
    have hst : storeIssues (pre ++ [e]) = 0 := by
      rw [storeIssues_snoc, prologue_no_store hc hf, hq.2.2.2.2]
      rfl
    change Prologue.next L g p e = some (some d') at hn
    rcases d' with p' | (l' | m' | sd' | cs')
    · exact ⟨h1, h2, hq', by
        rw [dataOps_snoc, Prologue.not_tcData hc hf]; simpa using hq.2.2.2.1, hst⟩
    all_goals try trivial
    rw [Prologue.next_cons hn]
    refine ⟨⟨by rw [h1]; rfl, by rw [h1, h2]; rfl⟩, QueryRel.zero,
      fun h => by simp [Consumer.D.doomed, Prologue.consStart] at h,
      fun k hk => by simp [Prologue.consStart] at hk,
      ⟨fun k hk => by simp [Prologue.consStart] at hk,
        fun hk => by simp [Prologue.consStart] at hk,
        fun hk => by simp [Prologue.consStart, Consumer.D.drained] at hk⟩, ?_, ?_,
      ⟨fun _ k n hpos => by simp [Consumer.D.storePos, Prologue.consStart] at hpos,
        fun ch hch => by simp [Consumer.D.loaded, Prologue.consStart] at hch,
        fun _ k n hpos => by simp [Consumer.D.storePos, Prologue.consStart] at hpos⟩,
      ⟨fun k hk => by simp [Prologue.consStart] at hk,
        fun k hk => by simp [Prologue.consStart] at hk⟩,
      ⟨fun _ => (hq' _).1, fun h => absurd rfl h, fun h => by simp [Consumer.D.clcStage,
        Prologue.consStart] at h, fun h => by simp [Consumer.D.afterQuery, Prologue.consStart] at h,
        fun h => by simp [Consumer.D.afterBar, Prologue.consStart] at h,
        fun k hk => by simp [Prologue.consStart] at hk⟩,
      ⟨fun k hk => by simp [Prologue.consStart] at hk, fun _ => by
        rw [hst, h2]
        split <;> rfl⟩,
      ⟨FailRel.of_quiet (hq' _).1, fun h => by simp [Prologue.consStart] at h,
        fun h => by simp [Prologue.consStart] at h⟩⟩
    · simp [Consumer.OutTile, h1, (hq' (Consumer.accEmpty L g (Consumer.accIdx L g))).2.1,
        Consumer.D.inEpi, Consumer.D.outPhase, Consumer.D.started, Prologue.consStart]
    · simp [Consumer.TcTile, dataOps_snoc, Prologue.not_tcData hc hf, hq.2.2.2.1,
        (hq' (Consumer.accEmpty L g (Consumer.accIdx L g))).2.1, Consumer.D.tcPos,
        Prologue.consStart]
  · obtain ⟨l', -, rfl⟩ := next_of_loader hn; trivial
  · obtain ⟨m', -, rfl⟩ := next_of_mma hn; trivial
  · obtain ⟨s', -, rfl⟩ := next_of_sched hn; trivial
  · obtain ⟨c', hc', rfl⟩ := next_of_cons hn
    obtain ⟨hinv1, htid, -⟩ := hinv
    exact ⟨Consumer.out_step hpre hat hc hf hc' hq.1,
      Consumer.query_step hpre hat hc hf hc' hq.2.1,
      Consumer.exit_step hat hc hf hc' hq.2.1 hq.2.2.1,
      Consumer.fenceRel_step hc hf hc', Consumer.drainRel_step hc hf hc' hq.2.2.2.2.1,
      Consumer.tile_step hpre hg hat hc hf hc' hq.2.2.2.2.2.1,
      Consumer.tc_step hpre hg hat hc hf hc' hq.2.2.2.2.2.2.1,
      ⟨Consumer.storeRel_step hpre hat htid hc hf hc' hq.2.2.2.2.2.2.2.1.1,
        Consumer.valRel_step hpre hg hat htid hc hf hc' hq.2.2.2.2.2.2.2.1.2⟩,
      Consumer.barRel_step hpre hat hc hf hc' hq.2.2.2.2.2.2.2.2.1,
      Consumer.tileRel_step hpre hg hinv1 hat hc hf hc' hq.2.2.2.2.2.2.2.2.2.1 hq.2.1,
      Consumer.tmaRel_step hc hf hc' hq.2.2.2.2.2.2.2.2.2.2.1,
      Consumer.read_step hpre hg hinv1 hat hc hf hc' hq.2.2.2.2.2.2.2.2.2.2.2⟩

/-- A consumer's reads of responses at a state of its run (`ReadInv`). -/
theorem Consumer.readInv_of {X : Execution} (hpre : Pre P L mem0)
    (hX : Consistent L kernel Prod mem0 X) (hg : g < L.threads) {k : Nat} {c : Consumer.D}
    (hσ : (code L g).toMachine.after (some (code L g).init) ((X.tr g).take k) =
      some (some (.inr (.cons c)))) : Consumer.ReadInv L g c ((X.tr g).take k) :=
  (consInv hpre hg (V5.Frame.trace (fun _ => sound hpre) hX hg) k _ hσ).2.2.2.2.2.2.2.2.2.2.2

/-- **A consumer at its response wait has read no non-claiming response after a successful
response poll**: each read after a successful poll of its CTA's response barrier names a response
that claims a CTA, while the thread waits for its next response. -/
theorem Consumer.fail_wait {X : Execution} (hpre : Pre P L mem0)
    (hX : Consistent L kernel Prod mem0 X) (hg : g < L.threads) {c : Consumer.D}
    (hσ : (code L g).toMachine.after (some (code L g).init) (X.tr g) =
      some (some (.inr (.cons c))))
    (hs : c.site = .clcWait) :
    ∀ j pc p acq sc pcr src bs rr, (X.tr g)[j]? = some ⟨pc, .wait (clcResp L g) p true acq sc⟩ →
      (X.tr g)[j + 1]? = some ⟨pcr, .rd src bs⟩ → src.loc = respLoc L g → src.size = 16 →
      responseOf bs = some rr → Loader.claims rr := by
  have h := Consumer.readInv_of hpre hX hg (k := (X.tr g).length)
    (by rw [List.take_length]; exact hσ)
  rw [List.take_length] at h
  intro j pc p acq sc pcr src bs rr ha hb hl hs' hr
  by_contra hc
  have h3 := (h.1.1 j pc p acq sc pcr src bs rr ha hb hl hs' hr hc).2
  simp [Consumer.NcSite, hs] at h3

/-- A consumer's output events along an execution: its output barrier arrivals and commits
(`OutRel`), its staging stores, its TMA stores (each right after its proxy fence), its drains
and its barriers. -/
theorem cons_out_facts {X : Execution} (hpre : Pre P L mem0)
    (hX : Consistent L kernel Prod mem0 X) (hg : g < L.threads) {k : Nat} {e : Event}
    (he : X.get (g, k) = some e) {c : Consumer.D}
    (hσ : (code L g).toMachine.after (some (code L g).init) ((X.tr g).take k) =
      some (some (.inr (.cons c)))) (htid : Consumer.tidOf L g < 256) :
    Consumer.OutRel L g c ((X.tr g).take k) ∧
    (∀ a bs, e.kind = .wr a bs → ∃ s i el, c.site = .store s i el ∧
      a.loc = ⟨.shared, g / L.block, L.sharedBase +
        Consumer.stagingOff (Consumer.tidOf L g) (s.val % 2) i el⟩ ∧
      a.size = 4) ∧
    (∀ a sp, e.kind = .tensorStore a sp → ∃ s, c.site = .tma s ∧ a = P.dMap ∧
      (⟨sp.outer, sp.descriptor⟩ : Σ n, TensorDescriptor.Descriptor n) =
        ⟨1, Fp16Gemm8192.mapD P.dBase P.dClass⟩ ∧
      sp.sharedBase = ⟨.shared, g / L.block, L.sharedBase +
        Consumer.stagingBase (Consumer.tidOf L g) (s.val % 2)⟩ ∧
      (∀ x y b l, TensorStore.readLoc sp x y b = some l → l.space = .shared ∧
        l.cta = g / L.block ∧
        L.sharedBase + Consumer.stagingBase (Consumer.tidOf L g) (s.val % 2) ≤ l.addr ∧
        l.addr < L.sharedBase + Consumer.stagingBase (Consumer.tidOf L g) (s.val % 2) + 8192) ∧
      ∃ pc, 0 < k ∧ X.get (g, k - 1) = some ⟨pc, .fenceProxy (.async (some (.shared .cta))) none⟩) ∧
    (∀ m r, e.kind = .bulkWait m r → (∃ s, c.site = .drain s ∧ m = .read ∧ r = 1) ∨
      (c.site = .finalDrain ∧ m = .full ∧ r = 0)) ∧
    (∀ id cnt, e.kind = .bar id cnt →
      (c.site = .clcBar ∧ id = Consumer.tidOf L g / 32 / 4 + 1 ∧ cnt = some 128) ∨
      ((∃ s, c.site = .barA s ∨ c.site = .barB s) ∧ id = Consumer.outId L g ∧ cnt = some 128)) ∧
    (∀ s, c.site = .barA s → ∃ pc, 0 < k ∧ X.get (g, k - 1) = some ⟨pc, .bulkWait .read 1⟩) := by
  have htr := V5.Frame.trace (fun _ => sound hpre) hX hg
  obtain ⟨t, ins, o, hat, -, hc, hfire⟩ :=
    V5.Frame.fired_site (fun _ => sound hpre) hX he hσ (.inl rfl)
  change kernel.code[c.site.pc]? = some ins at hc
  change Fires c.site.pc (eventTmpl Prod L g t ins.op) e o at hfire
  obtain ⟨hout, -, -, hfen, hdrn, -, -⟩ : ConsInv L g (.inr (.cons c)) ((X.tr g).take k) :=
    consInv hpre hg htr k _ hσ
  obtain ⟨wrS, tnS, bwS⟩ := Consumer.out_site hc hfire
  have hk' : k ≤ (X.tr g).length := (List.getElem?_eq_some_iff.mp he).1.le
  refine ⟨hout, fun a bs hk => ?_, fun a sp hk => ?_, fun m r hk => ?_, fun id cnt hk => ?_,
    fun s hs => ?_⟩
  · obtain ⟨s, i, el, hs⟩ := wrS a bs hk
    exact ⟨s, i, el, hs, Consumer.store_event hpre hat htid hc hfire hs a bs hk⟩
  · obtain ⟨s, hs⟩ := tnS a sp hk
    obtain ⟨h1, h2, h3⟩ := Consumer.tma_event hpre hat htid hc hfire hs a sp hk
    obtain ⟨pc, hl⟩ := hfen s hs
    have hpos : 0 < k := Nat.pos_of_ne_zero (by rintro rfl; simp at hl)
    refine ⟨s, hs, h1, h2, h3, fun x y b l hl' => ?_, pc, hpos, ?_⟩
    · have := Consumer.mapD_readLoc h2 hl'
      rw [h3] at this
      exact this
    rw [List.getLast?_eq_getElem?, List.length_take, Nat.min_eq_left hk',
      List.getElem?_take_of_lt (by omega)] at hl
    exact hl
  · rcases bwS m r hk with ⟨s, hs⟩ | hs
    · rw [Consumer.drain_event hc hfire hs] at hk; cases hk; exact .inl ⟨s, hs, rfl, rfl⟩
    · rw [Consumer.finalDrain_event hc hfire hs] at hk; cases hk; exact .inr ⟨hs, rfl, rfl⟩
  · rcases Consumer.bar_site hc hfire hk with hs | ⟨s, hs⟩ | ⟨s, hs⟩
    · rw [Consumer.clcBar_event hpre hat hc hfire hs] at hk; cases hk
      exact .inl ⟨hs, rfl, rfl⟩
    · rw [Consumer.out_bar_event hpre hat hc hfire (.inl hs)] at hk; cases hk
      exact .inr ⟨⟨s, .inl hs⟩, rfl, rfl⟩
    · rw [Consumer.out_bar_event hpre hat hc hfire (.inr hs)] at hk; cases hk
      exact .inr ⟨⟨s, .inr hs⟩, rfl, rfl⟩
  · obtain ⟨pc, hl⟩ := hdrn.1 s hs
    have hpos : 0 < k := Nat.pos_of_ne_zero (by rintro rfl; simp at hl)
    refine ⟨pc, hpos, ?_⟩
    rw [List.getLast?_eq_getElem?, List.length_take, Nat.min_eq_left hk',
      List.getElem?_take_of_lt (by omega)] at hl
    exact hl

/-- A consumer's exit follows a successful poll of its CTA's response barrier and the read,
right after it, of a response that claims no CTA. -/
theorem consumer_exit {X : Execution} (hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X)
    (hg : g < L.threads) {k : Nat} {e : Event} (he : X.get (g, k) = some e) {c : Consumer.D}
    (hσ : (code L g).toMachine.after (some (code L g).init) ((X.tr g).take k) =
      some (some (.inr (.cons c)))) (hk : e.kind = .exit) :
    ∃ j pc p acq sc pcr, ∃ src : Acc, ∃ bs rr, j + 1 < k ∧
      X.get (g, j) = some ⟨pc, .wait (clcResp L g) p true acq sc⟩ ∧
      X.get (g, j + 1) = some ⟨pcr, .rd src bs⟩ ∧
      src.loc = respLoc L g ∧ src.size = 16 ∧ responseOf bs = some rr ∧
      ¬ Loader.claims rr := by
  have htr := V5.Frame.trace (fun _ => sound hpre) hX hg
  obtain ⟨t, ins, o, -, -, hc, hfire⟩ :=
    V5.Frame.fired_site (fun _ => sound hpre) hX he hσ (.inl rfl)
  have hs := Consumer.exit_site hc hfire hk
  obtain ⟨j, pc, p, acq, sc, pcr, src, bs, rr, hw, hr, h1, h2, h3, h4⟩ :=
    (consInv hpre hg htr k _ hσ).2.2.1 (by simp [Consumer.D.doomed, hs])
  have hk' : k ≤ (X.tr g).length := (List.getElem?_eq_some_iff.mp he).1.le
  have hl : j + 1 < k := by
    have := (List.getElem?_eq_some_iff.mp hr).1
    simp only [List.length_take, Nat.min_eq_left hk'] at this
    exact this
  rw [List.getElem?_take_of_lt (by omega)] at hw
  rw [List.getElem?_take_of_lt hl] at hr
  exact ⟨j, pc, p, acq, sc, pcr, src, bs, rr, hl, hw, hr, h1, h2, h3, h4⟩

/-- A consumer's exit follows its final drain: the bulk wait for every group, right after a bulk
commit, before which every tensor store of the thread lies. -/
theorem cons_exit_drain_fact {X : Execution} (hpre : Pre P L mem0)
    (hX : Consistent L kernel Prod mem0 X) (hg : g < L.threads) {k pc : Nat}
    (he : X.get (g, k) = some ⟨pc, .exit⟩) {c : Consumer.D}
    (hσ : (code L g).toMachine.after (some (code L g).init) ((X.tr g).take k) =
      some (some (.inr (.cons c)))) :
    ∃ j pcw pcc, 0 < j ∧ j < k ∧ X.get (g, j) = some ⟨pcw, .bulkWait .full 0⟩ ∧
      X.get (g, j - 1) = some ⟨pcc, .bulkCommit⟩ ∧
      ∀ i, j ≤ i → i < k → ∀ pc' a s, X.get (g, i) ≠ some ⟨pc', .tensorStore a s⟩ := by
  have htr := V5.Frame.trace (fun _ => sound hpre) hX hg
  obtain ⟨t, ins, o, -, -, hc, hfire⟩ :=
    V5.Frame.fired_site (fun _ => sound hpre) hX he hσ (.inl rfl)
  have hs := Consumer.exit_site hc hfire rfl
  obtain ⟨j, pcw, pcc, hj, h1, h2, h3⟩ :=
    ((consInv hpre hg htr k _ hσ).2.2.2.2.1).2.2 (by simp [Consumer.D.drained, hs])
  have hk : k < (X.tr g).length := (List.getElem?_eq_some_iff.mp he).1
  have hjk : j < k := by
    have := (List.getElem?_eq_some_iff.mp h1).1
    simp only [List.length_take] at this
    omega
  refine ⟨j, pcw, pcc, hj, hjk, ?_, ?_, ?_⟩
  · have := h1
    rw [List.getElem?_take_of_lt hjk] at this
    exact this
  · have := h2
    rw [List.getElem?_take_of_lt (by omega)] at this
    exact this
  · intro i hi hik pc' a s hget
    have hget' : ((X.tr g).take k)[i]? = some ⟨pc', .tensorStore a s⟩ := by
      rw [List.getElem?_take_of_lt hik]
      exact hget
    exact h3 i hi _ a s hget' rfl

/-- Only consumers arrive on named barriers: no other state is at a barrier. -/
theorem bar_role {X : Execution} (hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X)
    {k : Nat} {e : Event} (he : X.get (g, k) = some e) {d : ThreadD}
    (hσ : (code L g).toMachine.after (some (code L g).init) ((X.tr g).take k) = some (some d))
    {id : Nat} {cnt : Option Nat} (hk : e.kind = .bar id cnt) : ∃ c, d = .inr (.cons c) := by
  obtain ⟨t, ins, o, -, -, hc, hfire⟩ :=
    V5.Frame.fired_site (fun _ => sound hpre) hX he hσ (.inl rfl)
  have hpc := OpPcs.mem kernel_bar_pcs hc (fires_bar_op hfire hk)
  clear hc hfire hσ
  rcases d with ⟨site, w⟩ | (⟨site, m, n, q, cp, r, x⟩ | ⟨site, w, q, fp, ap, cp, r, x⟩ |
      ⟨site, ap, cp, r, x⟩ | c)
  · exfalso; change site.pc ∈ _ at hpc; revert hpc
    cases site <;> simp only [Prologue.Site.pc] <;> decide +revert
  · exfalso; change site.pc ∈ _ at hpc; revert hpc
    cases site <;> simp only [Loader.Site.pc] <;> decide +revert
  · exfalso; change site.pc ∈ _ at hpc; revert hpc
    cases site <;> simp only [Mma.Site.pc] <;> decide +revert
  · exfalso; change site.pc ∈ _ at hpc; revert hpc
    cases site <;> simp only [Scheduler.Site.pc] <;> decide +revert
  · exact ⟨c, rfl⟩

/-- A bulk-group wait is a consumer's (its sites are the consumer's drain waits). -/
theorem bulk_role {X : Execution} (hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X)
    {k : Nat} {e : Event} (he : X.get (g, k) = some e) {d : ThreadD}
    (hσ : (code L g).toMachine.after (some (code L g).init) ((X.tr g).take k) = some (some d))
    {m : BulkGroup.WaitMode} {r : Nat} (hk : e.kind = .bulkWait m r) : ∃ c, d = .inr (.cons c) := by
  obtain ⟨t, ins, o, -, -, hc, hfire⟩ :=
    V5.Frame.fired_site (fun _ => sound hpre) hX he hσ (.inl rfl)
  have hpc := OpPcs.mem kernel_bulkWait_pcs hc (fires_bulkWait_op hfire hk)
  clear hc hfire hσ
  rcases d with ⟨site, w⟩ | (⟨site, m, n, q, cp, r, x⟩ | ⟨site, w, q, fp, ap, cp, r, x⟩ |
      ⟨site, ap, cp, r, x⟩ | c)
  · exfalso; change site.pc ∈ _ at hpc; revert hpc
    cases site <;> simp only [Prologue.Site.pc] <;> decide +revert
  · exfalso; change site.pc ∈ _ at hpc; revert hpc
    cases site <;> simp only [Loader.Site.pc] <;> decide +revert
  · exfalso; change site.pc ∈ _ at hpc; revert hpc
    cases site <;> simp only [Mma.Site.pc] <;> decide +revert
  · exfalso; change site.pc ∈ _ at hpc; revert hpc
    cases site <;> simp only [Scheduler.Site.pc] <;> decide +revert
  · exact ⟨c, rfl⟩
end
end PTX.Kernels.Fp16Gemm8192.Proof

/-! ## GlobalWrites -/
namespace PTX.Kernels.Fp16Gemm8192.Proof
open PTX PTX.Proof PTX.V5 PTX.V5.Core PTX.V5.Domain
noncomputable section
set_option maxRecDepth 100000
variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}
/-- The kernel's stores all name shared memory (decided on the code). -/
theorem kernel_stores_shared :
    kernel.code.all (fun ins => (storeSpace ins.op == none || storeSpace ins.op == some .shared) &&
      !dynamicAccess ins.op) = true := by
  decide +kernel

/-- **A thread writes shared memory.** -/
theorem write_shared_fact (hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X)
    {g k : Nat} {e : Event} {d : ThreadD} {a : Acc} {bs : List Byte}
    (he : X.get (g, k) = some e) (hσ : V5.Frame.stateAt (code L) X g k = some (some d))
    (hk : e.kind = .wr a bs) : a.loc.space = .shared := by
  obtain ⟨t, ins, o, -, -, hc, hfire⟩ :=
    V5.Frame.fired_site (fun _ => sound hpre) hX he hσ (.inl rfl)
  have hall := List.all_eq_true.mp kernel_stores_shared ins (List.mem_of_getElem? hc)
  simp only [Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at hall
  rcases fires_write_space hfire hk with hsp | hd
  · rw [hsp] at hall
    simpa using hall.1
  · simp [hd] at hall

/-- The positions of the consumer's TMA stores. -/
@[expose]
def storePcs : List Nat := Ref.refStorePcs

theorem kernel_store_pcs : OpPcsFast kernel.code tensorStoreOp storePcs = true := by
  decide +kernel

/-- A state at a TMA store position is a consumer at a TMA store. -/
theorem store_state {d : ThreadD} {g : Nat} (h : (code L g).pc d ∈ storePcs) :
    ∃ c k, d = .inr (.cons c) ∧ c.site = .tma k := by
  rcases d with ⟨site, w⟩ | (⟨site, m, n, q, cp, r, x⟩ | ⟨site, w, q, fp, ap, cp, r, x⟩ |
      ⟨site, ap, cp, r, x⟩ | ⟨site, mm, n, m', n', cp, ap, resp, x, acc, base⟩)
  all_goals change site.pc ∈ _ at h
  all_goals (cases site <;> first
    | exact ⟨_, _, rfl, rfl⟩
    | (exfalso; clear * - h; revert h; decide +kernel +revert))

/-- **The TMA stores write through the output map.** A tensor store reads the map held as the
third parameter. -/
theorem store_map_fact (hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X)
    {g k : Nat} {e : Event} {d : ThreadD} {a : Nat} {sp : TensorStore.Spec}
    (he : X.get (g, k) = some e) (hσ : V5.Frame.stateAt (code L) X g k = some (some d))
    (hk : e.kind = .tensorStore a sp) :
    L.paramObjects "gemm_kernel_param_2" = some (mapParam "gemm_kernel_param_2", a) ∧
      L.tensorMaps a = some ⟨sp.outer, sp.descriptor⟩ := by
  obtain ⟨t, ins, o, hat, hinv, hc, hfire⟩ :=
    V5.Frame.fired_site (fun _ => sound hpre) hX he hσ (.inl rfl)
  obtain ⟨c, s, rfl, hs⟩ :=
    store_state (OpPcsFast.mem kernel_store_pcs hc (fires_tensorStore_op hfire hk))
  obtain ⟨rfl, hdesc, -⟩ := Consumer.tma_event hpre hat hinv.2.1 hc hfire hs a sp hk
  refine ⟨hpre.paramD, ?_⟩
  rw [hpre.mapD, hdesc]

end
end PTX.Kernels.Fp16Gemm8192.Proof

/-! ## ConsumerStoreFacts -/
namespace PTX.Kernels.Fp16Gemm8192.Proof
open PTX PTX.Proof PTX.V5 PTX.V5.Core PTX.V5.Domain
noncomputable section
set_option maxRecDepth 100000
variable {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat}
/-- A consumer thread is in one of the two consumer warp groups. -/
theorem cons_tid_lt {X : Execution} (hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X)
    (hg : g < L.threads) {k : Nat} (hk : k ≤ (X.tr g).length) {c : Consumer.D}
    (hσ : (code L g).toMachine.after (some (code L g).init) ((X.tr g).take k) =
      some (some (.inr (.cons c)))) : Consumer.tidOf L g < 256 := by
  have hrw := role_warp hpre hX hg _ hk _ hσ
  simp only [roleWarp, Prologue.warpOf] at hrw
  simp only [Consumer.tidOf]
  omega

/-- A thread at a slice's second output barrier, on a trace without undefined behaviour, has just
made
the slice's sixteen staging stores: element `m` is the write, at index `k - 16 + m`, of the four
bytes of chunk `m / 4` and element `m % 4` of the staging buffer of the slice's parity. -/
theorem cons_slice_stores_fact {X : Execution} (hpre : Pre P L mem0)
    (hX : Consistent L kernel Prod mem0 X) (hg : g < L.threads) {k : Nat}
    (hk : k < (X.tr g).length) {c : Consumer.D} {s : Fin 8}
    (hσ : (code L g).toMachine.after (some (code L g).init) ((X.tr g).take k) =
      some (some (.inr (.cons c))))
    (hs : c.site = .barB s) (hub : ∀ j pc f, X.get (g, j) ≠ some ⟨pc, .ub f⟩) :
    16 ≤ k ∧ ∀ m, m < 16 → ∃ pc a bs, X.get (g, k - 16 + m) = some ⟨pc, .wr a bs⟩ ∧
      a.loc = ⟨.shared, g / L.block, L.sharedBase +
        Consumer.stagingOff (Consumer.tidOf L g) (s.val % 2) (m / 4) (m % 4)⟩ ∧
      a.size = 4 ∧ bs.length = 4 := by
  have htr := V5.Frame.trace (fun _ => sound hpre) hX hg
  obtain ⟨-, -, -, -, -, -, -, hS, -⟩ : ConsInv L g (.inr (.cons c)) ((X.tr g).take k) :=
    consInv hpre hg htr k _ hσ
  have hnu : ∀ e ∈ (X.tr g).take k, ∀ f, e.kind ≠ .ub f := by
    intro e he f hef
    obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp he
    have hjk : j < k := by
      have := (List.getElem?_eq_some_iff.mp hj).1
      simp only [List.length_take] at this
      omega
    rw [List.getElem?_take_of_lt hjk] at hj
    obtain ⟨pc, kd⟩ := e
    simp only at hef
    subst hef
    exact hub j pc f hj
  obtain ⟨hle, hst⟩ := hS.1 hnu s 16 (by simp [Consumer.D.storePos, hs])
  have hlen : ((X.tr g).take k).length = k := by
    simp only [List.length_take]; omega
  rw [hlen] at hle hst
  refine ⟨hle, fun m hm => ?_⟩
  obtain ⟨pc, a, bs, h1, h2, h3, h4⟩ := hst m hm
  refine ⟨pc, a, bs, ?_, h2, h3, h4⟩
  rw [List.getElem?_take_of_lt (by omega)] at h1
  exact h1

/-- A thread at its TMA store has made, as its two latest events, its output barrier arrival and its
proxy fence. -/
theorem cons_tma_prev_fact {X : Execution} (hpre : Pre P L mem0)
    (hX : Consistent L kernel Prod mem0 X) (hg : g < L.threads) {k : Nat}
    (hk : k < (X.tr g).length) {c : Consumer.D} {s : Fin 8}
    (hσ : (code L g).toMachine.after (some (code L g).init) ((X.tr g).take k) =
      some (some (.inr (.cons c)))) (hs : c.site = .tma s) :
    2 ≤ k ∧ (∃ pc, X.get (g, k - 2) = some ⟨pc, .bar (Consumer.outId L g) (some 128)⟩) ∧
      ∃ pc, X.get (g, k - 1) = some ⟨pc, .fenceProxy (.async (some (.shared .cta))) none⟩ := by
  have htr := V5.Frame.trace (fun _ => sound hpre) hX hg
  obtain ⟨-, -, -, hfen, -, -, -, -, hbar, -⟩ : ConsInv L g (.inr (.cons c)) ((X.tr g).take k) :=
    consInv hpre hg htr k _ hσ
  have hlen : ((X.tr g).take k).length = k := by
    simp only [List.length_take]; omega
  obtain ⟨hl2, pcb, hb⟩ := hbar.2 s hs
  obtain ⟨pcf, hf⟩ := hfen s hs
  rw [hlen] at hl2 hb
  refine ⟨hl2, ⟨pcb, ?_⟩, ⟨pcf, ?_⟩⟩
  · rw [List.getElem?_take_of_lt (by omega)] at hb
    exact hb
  · rw [List.getLast?_eq_getElem?, hlen, List.getElem?_take_of_lt (by omega)] at hf
    exact hf

/-- A tensor store is a consumer's slice's: valid, through the output map, from the staging buffer
of
the slice's parity. -/
theorem cons_tma_fact {X : Execution} (hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X)
    {k pc a : Nat} {sp : TensorStore.Spec} {d : ThreadD}
    (he : X.get (g, k) = some ⟨pc, .tensorStore a sp⟩)
    (hσ : (code L g).toMachine.after (some (code L g).init) ((X.tr g).take k) =
      some (some d)) :
    ∃ (c : Consumer.D) (s : Fin 8), d = .inr (.cons c) ∧ c.site = .tma s ∧
      TensorStore.Valid (g / L.block) sp ∧
      ∃ b cls origin, sp = ⟨⟨1, Fp16Gemm8192.mapD b cls, origin,
        ⟨.shared, g / L.block, L.sharedBase +
          Consumer.stagingBase (Consumer.tidOf L g) (s.val % 2)⟩,
        none⟩, none⟩ := by
  obtain ⟨t, ins, o, hat, hinv, hc, hfire⟩ :=
    V5.Frame.fired_site (fun _ => sound hpre) hX he hσ (.inl rfl)
  obtain ⟨c, s, rfl, hs⟩ :=
    store_state (OpPcsFast.mem kernel_store_pcs hc (fires_tensorStore_op hfire rfl))
  obtain ⟨-, htid, -⟩ := hinv
  change kernel.code[c.site.pc]? = some ins at hc
  change Fires c.site.pc (eventTmpl Prod L g t ins.op) ⟨pc, .tensorStore a sp⟩ o at hfire
  obtain ⟨-, h2, h3⟩ := Consumer.tma_event hpre hat htid hc hfire hs a sp rfl
  obtain ⟨hv, hrows, hred⟩ := Consumer.tma_valid hc hfire hs a sp rfl
  refine ⟨c, s, rfl, hs, hv, P.dBase, P.dClass, ?_⟩
  obtain ⟨⟨outer, desc, origin, sb, rows⟩, red⟩ := sp
  simp only [Sigma.mk.injEq] at h2
  obtain ⟨rfl, hdesc⟩ := h2
  cases hdesc
  simp only at hrows hred h3
  subst hrows hred
  exact ⟨origin, by rw [h3]⟩

/-- A consumer's write has as many bytes as its footprint. -/
theorem cons_write_len_fact {X : Execution} (hpre : Pre P L mem0)
    (hX : Consistent L kernel Prod mem0 X) (hg : g < L.threads) {k pc : Nat} {a : Acc}
    {bs : List Byte} {c : Consumer.D} (he : X.get (g, k) = some ⟨pc, .wr a bs⟩)
    (hσ : (code L g).toMachine.after (some (code L g).init) ((X.tr g).take k) =
      some (some (.inr (.cons c)))) : bs.length = a.size := by
  have hk' : k ≤ (X.tr g).length := (List.getElem?_eq_some_iff.mp he).1.le
  have htid := cons_tid_lt hpre hX hg hk' hσ
  obtain ⟨t, ins, o, hat, -, hc, hfire⟩ :=
    V5.Frame.fired_site (fun _ => sound hpre) hX he hσ (.inl rfl)
  change kernel.code[c.site.pc]? = some ins at hc
  change Fires c.site.pc (eventTmpl Prod L g t ins.op) ⟨pc, .wr a bs⟩ o at hfire
  obtain ⟨wrS, -, -⟩ := Consumer.out_site hc hfire
  obtain ⟨s, i, el, hs⟩ := wrS a bs rfl
  obtain ⟨⟨-, hsize⟩, hlen⟩ := (Consumer.store_event_all hpre hat htid hc hfire hs).2 a bs rfl
  rw [hlen, hsize]
end
end PTX.Kernels.Fp16Gemm8192.Proof

/-! ## ConsumerValFacts -/
namespace PTX.Kernels.Fp16Gemm8192.Proof
open PTX PTX.Proof PTX.V5 PTX.V5.Core PTX.V5.Domain
noncomputable section
variable {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat}
/-- **A slice's values.** At a slice's second output barrier, on a trace without undefined
behaviour: element `m` of the slice's staging stores wrote the packed halves of accumulator entries
`32 s + 8 (m / 4) + 2 (m % 4)` and the next; each entry of chunk `ch` is word `w` of a load of the
chunk made one accumulator arrival before; and the output barrier arrivals are sixteen per
accumulator arrival, less the slice's remaining fifteen less `2 s`. -/
theorem cons_slice_values_fact {X : Execution} (hpre : Pre P L mem0)
    (hX : Consistent L kernel Prod mem0 X) (hg : g < L.threads) {k : Nat}
    (hk : k < (X.tr g).length) {c : Consumer.D} {s : Fin 8}
    (hσ : (code L g).toMachine.after (some (code L g).init) ((X.tr g).take k) =
      some (some (.inr (.cons c))))
    (hs : c.site = .barB s) (hub : ∀ j pc f, X.get (g, j) ≠ some ⟨pc, .ub f⟩) :
    (∀ m, m < 16 → ∃ pc a bs, X.get (g, k - 16 + m) = some ⟨pc, .wr a bs⟩ ∧
      bs = (Consumer.storeWord c.acc s (m / 4) (m % 4)).toBytes) ∧
    (∀ ch, ch < 16 → ∃ kl pc vals, kl < k ∧
      X.get (g, kl) =
        some ⟨pc, .tc (.ld (256 * (Consumer.tidOf L g / 32 / 4) + 16 * ch) vals .s32x32b)⟩ ∧
      (∀ w, w < 16 → vals[w]? = some (c.acc (16 * ch + w))) ∧
      arrivals (Bar.loc L (2 * (g / L.block / 2)) ⟨.acc, Consumer.tidOf L g / 32 / 4, false⟩)
          ((X.tr g).take kl) + 1 =
        arrivals (Bar.loc L (2 * (g / L.block / 2)) ⟨.acc, Consumer.tidOf L g / 32 / 4, false⟩)
          ((X.tr g).take k)) ∧
    Consumer.outBars L g ((X.tr g).take k) + 16 =
      16 * arrivals (Bar.loc L (2 * (g / L.block / 2)) ⟨.acc, Consumer.tidOf L g / 32 / 4, false⟩)
        ((X.tr g).take k) + (2 * s.val + 1) := by
  have htr := V5.Frame.trace (fun _ => sound hpre) hX hg
  obtain ⟨-, -, -, -, -, hO, -, ⟨-, hL, hS⟩, -⟩ : ConsInv L g (.inr (.cons c)) ((X.tr g).take k) :=
    consInv hpre hg htr k _ hσ
  have hnu : ∀ e ∈ (X.tr g).take k, ∀ f, e.kind ≠ .ub f := by
    intro e he f hef
    obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp he
    have hjk : j < k := by
      have := (List.getElem?_eq_some_iff.mp hj).1
      simp only [List.length_take] at this
      omega
    rw [List.getElem?_take_of_lt hjk] at hj
    obtain ⟨pc, kd⟩ := e
    simp only at hef
    subst hef
    exact hub j pc f hj
  have hlen : ((X.tr g).take k).length = k := by
    simp only [List.length_take]; omega
  obtain ⟨-, hst⟩ := hS hnu s 16 (by simp [Consumer.D.storePos, hs])
  rw [hlen] at hst
  refine ⟨fun m hm => ?_, fun ch hch => ?_, ?_⟩
  · obtain ⟨pc, a, bs, h1, h2⟩ := hst m hm
    refine ⟨pc, a, bs, ?_, h2⟩
    have hk16 : k - 16 + m < k := by
      have := (List.getElem?_eq_some_iff.mp h1).1
      rw [hlen] at this
      exact this
    rw [List.getElem?_take_of_lt hk16] at h1
    exact h1
  · obtain ⟨kl, pc, vals, hkl, h1, h2, h3⟩ := hL ch (by simp [Consumer.D.loaded, hs]; omega)
    rw [hlen] at hkl
    rw [List.getElem?_take_of_lt hkl] at h1
    rw [List.take_take, Nat.min_eq_left hkl.le] at h3
    simp only [Consumer.D.inEpi, hs] at h3
    exact ⟨kl, pc, vals, hkl, h1, h2, h3⟩
  · have h := hO.1
    simp only [Consumer.D.inEpi, Consumer.D.outPhase, hs] at h
    omega

/-- **A TMA store's tile counts.** At a consumer's TMA store of slice `s`, its output barrier
arrivals are sixteen per accumulator arrival, less fourteen less `2 s`, and its successful response
polls are its accumulator arrivals. -/
theorem cons_tma_epoch_fact {X : Execution} (hpre : Pre P L mem0)
    (hX : Consistent L kernel Prod mem0 X) (hg : g < L.threads) {k : Nat} {c : Consumer.D}
    {s : Fin 8}
    (hσ : (code L g).toMachine.after (some (code L g).init) ((X.tr g).take k) =
      some (some (.inr (.cons c))))
    (hs : c.site = .tma s) :
    Consumer.outBars L g ((X.tr g).take k) + 16 =
      16 * arrivals (Bar.loc L (2 * (g / L.block / 2)) ⟨.acc, Consumer.tidOf L g / 32 / 4, false⟩)
        ((X.tr g).take k) + (2 * s.val + 2) ∧
    okPolls (Bar.loc L (g / L.block) ⟨.clc, 0, true⟩) ((X.tr g).take k) =
      arrivals (Bar.loc L (2 * (g / L.block / 2)) ⟨.acc, Consumer.tidOf L g / 32 / 4, false⟩)
        ((X.tr g).take k) := by
  have htr := V5.Frame.trace (fun _ => sound hpre) hX hg
  obtain ⟨-, -, -, -, -, hO, -⟩ : ConsInv L g (.inr (.cons c)) ((X.tr g).take k) :=
    consInv hpre hg htr k _ hσ
  obtain ⟨-, hP, -⟩ := clcPoll_inv hpre hg htr k _ hσ
  refine ⟨?_, ?_⟩
  · have h := hO.1
    simp only [Consumer.D.inEpi, Consumer.D.outPhase, hs] at h
    omega
  · simp only [Consumer.tileOpen, hs, Nat.add_zero] at hP
    exact hP
end
end PTX.Kernels.Fp16Gemm8192.Proof

/-! ## ConsumerTileFacts -/
namespace PTX.Kernels.Fp16Gemm8192.Proof
open PTX PTX.Proof PTX.V5 PTX.V5.Core PTX.V5.Domain
noncomputable section
variable {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat}
/-- **A tensor store's tile.** -/
theorem store_tile_fact {X : Execution} (hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X)
    {k pc a : Nat} {sp : TensorStore.Spec} {c : Consumer.D} (hg : g < L.threads)
    (he : X.get (g, k) = some ⟨pc, .tensorStore a sp⟩)
    (hσ : V5.Frame.stateAt (code L) X g k = some (some (.inr (.cons c)))) :
    ∃ s : Fin 8, c.site = .tma s ∧ Consumer.first L g = true ∧ c.m < 16 ∧ c.n < 32 ∧
      sp.rows = none ∧ sp.reduce = none ∧ (∀ i : Fin (sp.outer + 1), sp.origin i =
        if i.val = 0 then ((256 * c.n + 32 * s.val : Nat) : Int)
        else if i.val = 1 then
          ((512 * c.m + 128 * (Consumer.tidOf L g / 32 / 4) + 256 * (g / L.block % 2) : Nat) : Int)
        else 0) ∧
      Consumer.TileAt L g ((X.tr g).take k) (okPolls (clcResp L g) ((X.tr g).take k) - 1) c.m c.n :=
        by
  obtain ⟨t, ins, o, hat, hinv, hc, hf⟩ :=
    V5.Frame.fired_site (fun _ => sound hpre) hX he hσ (.inl rfl)
  obtain ⟨s, hs⟩ := (Consumer.out_site hc hf).2.1 a sp rfl
  have htr := V5.Frame.trace (fun _ => sound hpre) hX hg
  have hti := (consInv hpre hg htr k _ hσ).2.2.2.2.2.2.2.2.2.1
  have hti2 := hti.2.1 (by rw [hs]; simp)
  simp only [Consumer.epoch, hs, reduceCtorEq, ↓reduceIte] at hti2
  obtain ⟨hrow, hred, ho⟩ := Consumer.tma_origin hat hinv.1 hinv.2.1 hc hf hs a sp rfl
  exact ⟨s, hs, hti.2.2.2.2.2 s (.inr hs), hinv.1.m, hinv.1.n, hrow, hred, ho, hti2⟩
end
end PTX.Kernels.Fp16Gemm8192.Proof

/-! ## ConsumerBars -/
namespace PTX.Kernels.Fp16Gemm8192.Proof
open PTX PTX.Proof PTX.V5 PTX.V5.Core PTX.V5.Domain
noncomputable section
variable {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat}
/-- **A consumer's barrier arrivals at its trace's end.** -/
theorem cons_bars_fact {X : Execution} (hpre : Pre P L mem0)
    (hX : Consistent L kernel Prod mem0 X) (hg : g < L.threads) {c : Consumer.D}
    (hσ : V5.Frame.stateAt (code L) X g (X.tr g).length = some (some (.inr (.cons c)))) :
    (X.tr g).countP (Execution.isBarId (Consumer.tidOf L g / 32 / 4 + 1)) + c.clcHold +
        Consumer.holds c = consCount L g (X.tr g) + Consumer.tileOpen c ∧
      Consumer.outBars L g (X.tr g) + 16 * (Consumer.holds c + c.inEpi) =
        16 * consCount L g (X.tr g) + c.outPhase ∧
      c.started + Consumer.holds c ≤ consCount L g (X.tr g) := by
  have h1 := cons_clc hpre hX hg hσ
  rw [List.take_length] at h1
  have h2 := cons_tiles hpre hX hg hσ
  have htr := V5.Frame.trace (fun _ => sound hpre) hX hg
  have h3 := consInv hpre hg htr (X.tr g).length _ hσ
  rw [List.take_length] at h3
  have h4 : Consumer.OutTile L g c (X.tr g) := h3.2.2.2.2.2.1
  have h5 := Consumer.cons_acc_count hpre hX hg hσ
  unfold Consumer.OutTile at h4
  refine ⟨by omega, by omega, by omega⟩

/-- **A consumer's barrier arrivals along its run.** At any prefix, its arrivals on its group's CLC
barrier, with the response it holds, are its tiles plus its open task, and its arrivals on its
output
barrier, with the sixteen of its epilogue in progress, are sixteen per tile plus its slice's
position. -/
theorem cons_bar_phase_fact {X : Execution} (hpre : Pre P L mem0)
    (hX : Consistent L kernel Prod mem0 X) (hg : g < L.threads) {k : Nat} {c : Consumer.D}
    (hσ : V5.Frame.stateAt (code L) X g k = some (some (.inr (.cons c)))) :
    ∃ q, ((X.tr g).take k).countP (Execution.isBarId (Consumer.tidOf L g / 32 / 4 + 1)) +
        c.clcHold = q + Consumer.tileOpen c ∧
      Consumer.outBars L g ((X.tr g).take k) + 16 * c.inEpi = 16 * q + c.outPhase := by
  have htr := V5.Frame.trace (fun _ => sound hpre) hX hg
  obtain ⟨h1, h2, -⟩ := clcPoll_inv hpre hg htr k _ hσ
  have h3 := consInv hpre hg htr k _ hσ
  have h4 : Consumer.OutTile L g c ((X.tr g).take k) := h3.2.2.2.2.2.1
  unfold Consumer.OutTile at h4
  exact ⟨arrivals (Consumer.accEmpty L g (Consumer.accIdx L g)) ((X.tr g).take k), by omega,
    by omega⟩

/-- **A consumer's response reads before an event of its trace.** A response read right after a
successful poll that is not the latest one there names a response that claims a CTA. -/
theorem cons_claims_fact {X : Execution} (hpre : Pre P L mem0)
    (hX : Consistent L kernel Prod mem0 X) (hg : g < L.threads) {k : Nat} {c : Consumer.D}
    (hσ : V5.Frame.stateAt (code L) X g k = some (some (.inr (.cons c)))) :
    ∀ j pc p acq sc pcr src bs rr, ((X.tr g).take k)[j]? =
        some ⟨pc, .wait (clcResp L g) p true acq sc⟩ →
      ((X.tr g).take k)[j + 1]? = some ⟨pcr, .rd src bs⟩ → src.loc = respLoc L g →
      src.size = 16 → responseOf bs = some rr →
      okPolls (clcResp L g) (((X.tr g).take k).take j) + 1 <
        okPolls (clcResp L g) ((X.tr g).take k) →
      Loader.claims rr := by
  have h' := Consumer.readInv_of hpre hX hg hσ
  intro j pc p acq sc pcr src bs rr ha hb hl hs hr hlt
  by_contra hc
  have h3 := (h'.1.1 j pc p acq sc pcr src bs rr ha hb hl hs hr hc).1
  omega

/-- **A consumer's state after a named barrier arrival is in its task loop**: the barrier sites'
successors are the acknowledgement, the accumulator poll, a slice's stores, fence, TMA store and
commit. -/
theorem cons_after_bar_fact {X : Execution} (hpre : Pre P L mem0)
    (hX : Consistent L kernel Prod mem0 X) (hg : g < L.threads) {k : Nat} {e : Event} {id : Nat}
    {cnt : Option Nat} {c0 c : Consumer.D} (he : X.get (g, k) = some e)
    (hk : e.kind = .bar id cnt) (hσ0 :
      V5.Frame.stateAt (code L) X g k = some (some (.inr (.cons c0))))
    (hσ1 : V5.Frame.stateAt (code L) X g (k + 1) = some (some (.inr (.cons c)))) :
    Consumer.exitOff c = none ∧ c.site ≠ .setMaxReg := by
  have hrw := role_warp hpre hX hg k (len_of_get he).le _ hσ0
  have htid : Consumer.tidOf L g < 256 := by
    simp only [roleWarp, Prologue.warpOf] at hrw
    simp only [Consumer.tidOf]
    omega
  obtain ⟨-, -, -, -, h5, -⟩ := cons_out_facts hpre hX hg he hσ0 htid
  have hnext : V5.Frame.stateAt (code L) X g (k + 1) = (Consumer.next L g c0 e).map
      (Option.map fun c' => (Sum.inr (Prologue.Role.cons c') : ThreadD)) := by
    rw [V5.Frame.stateAt_succ he, hσ0]
    rfl
  rw [hnext] at hσ1
  obtain ⟨site, mm, n, m', n', cp, ap, resp, x, acc, base⟩ := c0
  rcases h5 id cnt hk with ⟨hs, -⟩ | ⟨⟨s, hs | hs⟩, -⟩ <;> simp only at hs <;> subst hs <;>
    simp only [Consumer.next] at hσ1 <;> (try split_ifs at hσ1) <;>
    simp at hσ1 <;> subst hσ1 <;> simp [Consumer.exitOff]
end
end PTX.Kernels.Fp16Gemm8192.Proof

/-! ## ConsumerLoadWords -/
namespace PTX.Kernels.Fp16Gemm8192.Proof
open PTX PTX.Proof PTX.V5 PTX.V5.Core PTX.V5.Domain
noncomputable section
variable {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat}
/-- **A data event is a consumer's**, at a load or at a load's wait. -/
theorem data_role {X : Execution} (hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X)
    (hg : g < L.threads) {k : Nat} {e : Event} (he : X.get (g, k) = some e) {d : ThreadD}
    (hσ : V5.Frame.stateAt (code L) X g k = some (some d)) (hd : isTcData e = true) :
    ∃ c, d = .inr (.cons c) ∧ ((∃ j, c.site = .load j) ∨ ∃ j, c.site = .loadWait j) := by
  obtain ⟨o, hf⟩ := (V5.Frame.trace (fun _ => sound hpre) hX hg).fired_at he hσ
  obtain ⟨t, ins, -, -, hc, hfire⟩ := SiteMachine.fired_site (sound hpre hg) hf (.inl rfl)
  have hpc := OpPcsFast.mem kernel_tcData_pcs hc (fires_tcData_op hfire hd)
  rcases d with p | (⟨site, m, n, q, cp, r, x⟩ | ⟨site, w, q, fp, ap, cp, r, x⟩ |
      ⟨site, ap, cp, r, x⟩ | c)
  · exfalso
    change kernel.code[p.site.pc]? = some ins at hc
    change Fires p.site.pc (eventTmpl Prod L g t ins.op) e o at hfire
    exact absurd hd (by simp [Prologue.not_tcData hc hfire])
  · exfalso; change site.pc ∈ _ at hpc; clear hc hfire hf hσ; revert hpc
    cases site <;> simp only [Loader.Site.pc] <;> decide +revert
  · exfalso; change site.pc ∈ _ at hpc; clear hc hfire hf hσ; revert hpc
    cases site <;> simp only [Mma.Site.pc] <;> decide +revert
  · exfalso; change site.pc ∈ _ at hpc; clear hc hfire hf hσ; revert hpc
    cases site <;> simp only [Scheduler.Site.pc] <;> decide +revert
  · change kernel.code[c.site.pc]? = some ins at hc
    change Fires c.site.pc (eventTmpl Prod L g t ins.op) e o at hfire
    exact ⟨c, rfl, Consumer.data_site hc hfire hd⟩

/-- A data event of a Tensor Memory load instruction is the load. -/
theorem fires_tcLd_data {A : List Assumption} {t : TState} {ds : List Nat} {ta : Nat}
    {pc : Nat} {e : Event} {o : Option TState}
    (hf : Fires pc (eventTmpl A L g t (.tcLd ds ta)) e o) (hd : isTcData e = true)
    (hw : A.any (·.tcLdWait t.pc) = false := by v5_hooks_off) :
    ∃ a vals, e = ⟨pc, .tc (.ld a vals .s32x32b)⟩ := by
  rw [eventTmpl_tcLd_noWait hw] at hf
  simp only [tcTmpl] at hf
  cases ha : readBits L g t 32 (.reg ta) with
  | error f =>
    simp [ofExec, ha, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at hf
    split_ifs at hf <;> simp only [Fires] at hf <;> obtain ⟨rfl, -⟩ := hf <;>
      simp [isTcData] at hd
  | ok a =>
    simp [ofExec, ha, bind, Except.bind, pure, Except.pure, throw, throwThe,
      MonadExceptOf.throw] at hf
    split_ifs at hf <;> simp only [Fires] at hf
    all_goals first
      | (obtain ⟨rfl, -⟩ := hf; simp [isTcData] at hd)
      | (obtain ⟨vals, -, rfl, -⟩ := hf
         exact ⟨_, vals, rfl⟩)

/-- **The step into a load's wait is the load**: the wait's accumulator holds the load's words
in the load's chunk. -/
theorem Consumer.next_loadWait {c c' : Consumer.D} {e : Event} {j : Fin 16}
    (hn : Consumer.next L g c e = some (some c')) (hs : c'.site = .loadWait j) :
    c.site = .load j ∧ ∃ a vals sh, e.kind = .tc (.ld a vals sh) ∧
      c'.acc = Consumer.loadAcc c.acc j.val vals := by
  obtain ⟨site, mm, n, m', n', cp, ap, resp, x, acc, base⟩ := c
  cases site <;> simp only [Consumer.next] at hn
  all_goals repeat' (first | split_ifs at hn | split at hn)
  all_goals (try simp only [Option.some.injEq, reduceCtorEq] at hn)
  all_goals (try (simp only [Option.map_eq_some_iff, Option.some.injEq] at hn
                  obtain ⟨_, -, rfl⟩ := hn))
  all_goals (try subst hn)
  all_goals simp_all

/-- A single-precision float, or the zero word, reads as a single-precision float. -/
theorem f32_word_ok {v : Value} (h : (∃ r, v = .float .f32 r) ∨ v = PTX.V5.Core.b32 0) :
    (valFloat .f32 v).toBool = true := by
  rcases h with ⟨r, rfl⟩ | rfl
  · simp [valFloat, pure, Except.pure, Except.toBool]
  · simp [valFloat_z0, Except.toBool]

/-- **A consumer's data event leaves its machine running**, at a consumer's state, when every word
its earlier loads returned is a single-precision float. -/
theorem data_live {X : Execution} (hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X)
    (hg : g < L.threads) {k : Nat} {e : Event} (he : X.get (g, k) = some e) {d : ThreadD}
    (hσ : V5.Frame.stateAt (code L) X g k = some (some d)) (hd : isTcData e = true)
    (hwords : ∀ k' pc a vals sh, k' < k → X.get (g, k') = some ⟨pc, .tc (.ld a vals sh)⟩ →
      ∀ v ∈ vals, ∃ r, v = .float .f32 r) :
    ∃ c', V5.Frame.stateAt (code L) X g (k + 1) = some (some (.inr (.cons c'))) := by
  obtain ⟨c, rfl, hs⟩ := data_role hpre hX hg he hσ hd
  have hsucc := V5.Frame.stateAt_succ (C := code L) (X := X) (g := g) (k := k) he
  rw [hσ] at hsucc
  rw [hsucc]
  change ∃ c', (Consumer.next L g c e).map (Option.map (Sum.inr ∘ Prologue.Role.cons)) =
    some (some (.inr (.cons c')))
  rcases hs with ⟨j, hj⟩ | ⟨j, hj⟩
  · have htr := V5.Frame.trace (fun _ => sound hpre) hX hg
    obtain ⟨t, ins, o, -, -, hc, hfire⟩ :=
      V5.Frame.fired_site (fun _ => sound hpre) hX he hσ (.inl rfl)
    change kernel.code[c.site.pc]? = some ins at hc
    change Fires c.site.pc (eventTmpl Prod L g t ins.op) e o at hfire
    rw [hj] at hc hfire
    obtain ⟨ds, ta, -, hcl⟩ := Consumer.code_load_spec j
    obtain rfl := Option.some.inj (hc.symm.trans hcl)
    obtain ⟨_, vals, rfl⟩ := fires_tcLd_data hfire hd
    obtain ⟨site, mm, n, m', n', cp, ap, resp, x, acc, base⟩ := c
    simp only at hj
    subst hj
    simp [Consumer.next]
  · -- the state before the wait is the load's
    cases k with
    | zero =>
      simp only [V5.Frame.stateAt, List.take_zero, Machine.after] at hσ
      cases hσ
    | succ k =>
      obtain ⟨e', he'⟩ : ∃ e', X.get (g, k) = some e' := by
        have hlt : k + 1 < (X.tr g).length := len_of_get he
        exact ⟨_, List.getElem?_eq_getElem (show k < (X.tr g).length by omega)⟩
      have hprev := V5.Frame.stateAt_succ (C := code L) (X := X) (g := g) (k := k) he'
      rw [hσ] at hprev
      cases hσ' : V5.Frame.stateAt (code L) X g k with
      | none => rw [hσ'] at hprev; cases hprev
      | some σ' =>
        rw [hσ'] at hprev
        cases σ' with
        | none => cases hprev
        | some d' =>
          have hn : (code L g).next d' e' = some (some (.inr (.cons c))) := hprev.symm
          have hwait : ∃ c', Consumer.next L g c' e' = some (some c) := by
            rcases d' with p | (l | m | s | c')
            · have := Prologue.next_cons (L := L) (g := g) (p := p) (e := e') hn
              rw [this] at hj
              cases hj
            · obtain ⟨_, -, h'⟩ := next_of_loader hn; cases h'
            · obtain ⟨_, -, h'⟩ := next_of_mma hn; cases h'
            · obtain ⟨_, -, h'⟩ := next_of_sched hn; cases h'
            · obtain ⟨c'', hn', h'⟩ := next_of_cons hn
              cases h'
              exact ⟨c', hn'⟩
          obtain ⟨c', hn'⟩ := hwait
          obtain ⟨-, a, vals, sh, hk, hacc⟩ := Consumer.next_loadWait hn' hj
          obtain ⟨pc', k'⟩ := e'
          simp only at hk
          subst hk
          have hw := hwords k pc' a vals sh (by omega) he'
          have hent : ∀ i, 16 * j.val ≤ i → i < 16 * j.val + 16 →
              ∃ r, valFloat .f32 (c.acc i) = .ok r := by
            intro i hi1 hi2
            have hb : (valFloat .f32 (c.acc i)).toBool = true := by
              rw [hacc]
              unfold Consumer.loadAcc
              simp only [hi1, hi2, and_self, ↓reduceIte]
              apply f32_word_ok
              by_cases hl : i - 16 * j.val < vals.length
              · refine .inl (hw _ ?_)
                rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl, Option.getD_some]
                exact List.getElem_mem hl
              · refine .inr ?_
                rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega),
                  Option.getD_none]
            cases hv : valFloat .f32 (c.acc i) with
            | ok r => exact ⟨r, rfl⟩
            | error f => rw [hv] at hb; cases hb
          have hok : Consumer.chunkOk c.acc j = true := by
            unfold Consumer.chunkOk
            refine List.all_eq_true.mpr fun p _ => ?_
            have hp := p.isLt
            obtain ⟨xa, hxa⟩ := hent (16 * j.val + 2 * p.val + 1) (by omega) (by omega)
            obtain ⟨xb, hxb⟩ := hent (16 * j.val + 2 * p.val) (by omega) (by omega)
            simp [cvtPairE_of_valFloat hxa hxb, Except.toBool]
          obtain ⟨site, mm, n, m', n', cp, ap, resp, x, acc, base⟩ := c
          simp only at hj hok
          subst hj
          simp only [Consumer.next, CodeParams.chunkOk, hok, ↓reduceIte]
          split <;> simp

end
end PTX.Kernels.Fp16Gemm8192.Proof

/-! ## AccSides -/
namespace PTX.Kernels.Fp16Gemm8192.Proof
open PTX PTX.Proof PTX.V5 PTX.V5.Core PTX.V5.Domain
noncomputable section
variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution} {g : Nat}
/-- **An MMA holds its buffer's accumulator.** -/
theorem mma_acc_batch_fact (hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X)
    (hg : g < L.threads) {k : Nat} {e : Event} {d : ThreadD} {dst : Nat}
    {sp : TcMma.OperandSpec} {acc : Bool} {mask : List Nat} (he : X.get (g, k) = some e)
    (hσ : V5.Frame.stateAt (code L) X g k = some (some d)) (hk : e.kind = .tc (.mma dst sp acc
      mask)) :
    (g % L.block / 32 = 8 ∨ g % L.block / 32 = 9) ∧ g / L.block % 2 = 0 ∧
      ((X.tr g).take k).countP
          (commitsTo (Bar.loc L (g / L.block) ⟨.acc, g % L.block / 32 % 2, true⟩)) + 1 =
        okPolls (Bar.loc L (g / L.block) ⟨.acc, g % L.block / 32 % 2, false⟩)
          ((X.tr g).take k) := by
  have htr := V5.Frame.trace (fun _ => sound hpre) hX hg
  obtain ⟨m, s, j, rfl, hs, hlead, -, -⟩ := mma_issue_fact hpre hX hg he hσ hk
  have hw := role_warp hpre hX hg k (List.getElem?_eq_some_iff.mp he).1.le _ hσ
  simp only [roleWarp] at hw
  have hC : Mma.Counts L g m ((X.tr g).take k) := threadCounts_run hpre hg htr k _ hσ
  have h := hC.acc (m.w % 2) (Nat.mod_lt _ (by decide))
  simp only [↓reduceIte, Mma.holdsAcc, hs] at h
  have hww : m.w = g % L.block / 32 := hw.1
  rw [hww] at h
  exact ⟨hw.2, hlead, h⟩

private theorem fires_tcWaitLd {A : List Assumption} {L : Launch} {g pc : Nat} {t : TState}
    {e : Event} {o : Option TState} (hblk : L.block % 32 = 0)
    (hf : Fires pc (eventTmpl A L g t .tcWaitLd) e o) : e = ⟨pc, .tc .waitLd⟩ := by
  simp only [eventTmpl, tcTmpl, hblk, ↓reduceIte, Fires] at hf; exact hf.1

/-- **A load holds its consumer's accumulator, and is followed by its wait.** -/
theorem cons_load_fact (hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X)
    (hg : g < L.threads) {k pc a : Nat} {vals : List Value}
    (he : X.get (g, k) = some ⟨pc, .tc (.ld a vals .s32x32b)⟩) {d : ThreadD}
    (hσ : V5.Frame.stateAt (code L) X g k = some (some d)) :
    g % L.block / 32 < 8 ∧
      okPolls (Bar.loc L (g / L.block) ⟨.acc, g % L.block / 32 / 4, true⟩) ((X.tr g).take k) =
        arrivals (Bar.loc L (2 * (g / L.block / 2)) ⟨.acc, g % L.block / 32 / 4, false⟩)
          ((X.tr g).take k) + 1 ∧
      (k + 1 < (X.tr g).length → X.WaitLd (g, k + 1)) := by
  have htr := V5.Frame.trace (fun _ => sound hpre) hX hg
  have hblk : L.block % 32 = 0 := by rw [hpre.block]
  obtain ⟨c, rfl, hs⟩ := data_role hpre hX hg he hσ rfl
  -- the site is a load: a wait fires a wait event
  obtain ⟨t, ins, o, -, -, hc, hfire⟩ :=
    V5.Frame.fired_site (fun _ => sound hpre) hX he hσ (.inl rfl)
  change kernel.code[c.site.pc]? = some ins at hc
  change Fires c.site.pc (eventTmpl Prod L g t ins.op) _ o at hfire
  obtain ⟨j, hj⟩ : ∃ j, c.site = .load j := by
    rcases hs with ⟨j, hj⟩ | ⟨j, hj⟩
    · exact ⟨j, hj⟩
    · rw [hj] at hc hfire
      obtain rfl := Option.some.inj (hc.symm.trans (Consumer.code_wait j))
      have := fires_tcWaitLd hblk hfire
      simp at this
  have hw := role_warp hpre hX hg k (List.getElem?_eq_some_iff.mp he).1.le _ hσ
  simp only [roleWarp, Prologue.warpOf] at hw
  have hrel : Consumer.ConsRel L g c ((X.tr g).take k) := Consumer.accInv hpre hg htr k _ hσ
  have h1 := hrel.1 (Consumer.accIdx L g) (by simp only [Consumer.accIdx, Consumer.tidOf]; omega)
  simp only [↓reduceIte, Consumer.holds, hj] at h1
  refine ⟨hw, h1, fun hlt => ?_⟩
  -- the state after the load is its wait
  have hsucc := V5.Frame.stateAt_succ (C := code L) (X := X) (g := g) (k := k) he
  rw [hσ] at hsucc
  obtain ⟨e', he'⟩ : ∃ e', X.get (g, k + 1) = some e' := ⟨_, List.getElem?_eq_getElem hlt⟩
  have hσ1 : V5.Frame.stateAt (code L) X g (k + 1) =
      some (some (.inr (.cons
        { c with site := .loadWait j, acc := Consumer.loadAcc c.acc j.val vals }))) := by
    rw [hsucc]
    obtain ⟨site, mm, n, m', n', cp, ap, resp, x, acc, base⟩ := c
    simp only at hj
    subst hj
    rfl
  obtain ⟨t', ins', o', -, -, hc', hfire'⟩ :=
    V5.Frame.fired_site (fun _ => sound hpre) hX he' hσ1 (.inl rfl)
  change kernel.code[(Consumer.Site.loadWait j).pc]? = some ins' at hc'
  change Fires (Consumer.Site.loadWait j).pc (eventTmpl Prod L g t' ins'.op) e' o' at hfire'
  obtain rfl := Option.some.inj (hc'.symm.trans (Consumer.code_wait j))
  rw [fires_tcWaitLd hblk hfire'] at he'
  exact ⟨_, he'⟩
end
end PTX.Kernels.Fp16Gemm8192.Proof

/-! ## ConsumerTcFact -/
namespace PTX.Kernels.Fp16Gemm8192.Proof
open PTX PTX.Proof PTX.V5 PTX.V5.Core PTX.V5.Domain
noncomputable section
variable {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat}
/-- A thread's warp-collective `tcgen05` events are its paired Tensor Memory operations and its data
events. -/
theorem tcColl_count (es : List Event) : es.countP isTcColl = tmemOps es + dataOps es := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    simp only [List.countP_cons, tmemOps, dataOps] at ih ⊢
    obtain ⟨pc, k⟩ := e
    cases k <;> first
      | (simp [isTcColl, isTmemOp, isTcData]; omega)
      | rename_i k
        cases k <;> simp [isTcColl, isTmemOp, isTcData] <;> omega

/-- **A consumer's warp-collective `tcgen05` events at its trace's end.** -/
theorem cons_tc_fact {X : Execution} (hpre : Pre P L mem0)
    (hX : Consistent L kernel Prod mem0 X) (hg : g < L.threads) {c : Consumer.D}
    (hσ : V5.Frame.stateAt (code L) X g (X.tr g).length = some (some (.inr (.cons c)))) :
    (X.tr g).countP isTcColl + 32 * Consumer.holds c =
      tmemOps (X.tr g) + 32 * consCount L g (X.tr g) + c.tcPos := by
  have htr := V5.Frame.trace (fun _ => sound hpre) hX hg
  have h3 := consInv hpre hg htr (X.tr g).length _ hσ
  rw [List.take_length] at h3
  have h4 : Consumer.TcTile L g c (X.tr g) := h3.2.2.2.2.2.2.1
  have h5 := Consumer.cons_acc_count hpre hX hg hσ
  unfold Consumer.TcTile at h4
  rw [tcColl_count]
  omega

/-- **A consumer's state after a data event is in its task loop**: the successors of a load and of
a wait are a wait, a load and the accumulator release; no other role's state and no prologue state
fires a data event. -/
theorem cons_after_tc_fact {X : Execution} (hpre : Pre P L mem0)
    (hX : Consistent L kernel Prod mem0 X) {k : Nat} {e : Event}
    {d0 : ThreadD} {c : Consumer.D} (he : X.get (g, k) = some e) (hd : isTcData e = true)
    (hσ0 : V5.Frame.stateAt (code L) X g k = some (some d0))
    (hσ1 : V5.Frame.stateAt (code L) X g (k + 1) = some (some (.inr (.cons c)))) :
    Consumer.exitOff c = none ∧ c.site ≠ .setMaxReg := by
  obtain ⟨t, ins, o, hat, -, hc, hfire⟩ :=
    V5.Frame.fired_site (fun _ => sound hpre) hX he hσ0 (.inl rfl)
  have hn : (code L g).next d0 e = some (some (.inr (.cons c))) := by
    have h1 := V5.Frame.stateAt_succ (C := code L) he
    rw [hσ0] at h1
    rw [h1] at hσ1
    exact hσ1
  rcases d0 with p | (l | m | s | c0)
  · change kernel.code[p.site.pc]? = some ins at hc
    change Fires p.site.pc (eventTmpl Prod L g t ins.op) e o at hfire
    exact absurd hd (by simp [Prologue.not_tcData hc hfire])
  · obtain ⟨l', -, h'⟩ := next_of_loader hn; cases h'
  · obtain ⟨m', -, h'⟩ := next_of_mma hn; cases h'
  · obtain ⟨s', -, h'⟩ := next_of_sched hn; cases h'
  · obtain ⟨c', hn', h'⟩ := next_of_cons hn
    cases h'
    change kernel.code[c0.site.pc]? = some ins at hc
    change Fires c0.site.pc (eventTmpl Prod L g t ins.op) e o at hfire
    have hs := Consumer.data_site hc hfire hd
    obtain ⟨site, mm, n, m', n', cp, ap, resp, x, acc, base⟩ := c0
    rcases hs with ⟨s, hs⟩ | ⟨s, hs⟩ <;> simp only at hs <;> subst hs <;>
      simp only [Consumer.next] at hn' <;> (try split_ifs at hn') <;>
      (try split at hn') <;> simp at hn' <;> subst hn' <;> simp [Consumer.exitOff]

/-- **A consumer at a load's wait fires the wait**: its run reaches the wait instruction, whose
template is the wait event (the block is a multiple of the warp size). -/
theorem cons_wait_fire_fact (hpre : Pre P L mem0) (hg : g < L.threads) {c : Consumer.D} {t : TState}
    (hσ : V5.Frame.stateAt (code L) X g (X.tr g).length = some (some (.inr (.cons c))))
    (hs : ∃ j, c.site = .loadWait j) (hr : Run kernel Prod L g {} (X.tr g) (some t)) :
    ∃ t1 u, Relation.ReflTransGen (Tau kernel Prod L g) t t1 ∧
      EStep kernel Prod L g t1 ⟨t1.pc, .tc .waitLd⟩ (some u) := by
  have hσ' : (code L g).toMachine.after (some (code L g).init) (X.tr g) =
    some (some (.inr (.cons c))) := by
    have h := hσ
    simp only [V5.Frame.stateAt, List.take_length] at h
    exact h
  obtain ⟨t1, hl, hgood⟩ := SiteMachine.end_good (sound hpre hg) hr hσ'
  have hout := SiteMachine.out_eq_of (sound hpre hg) hgood
  obtain ⟨ins, hc, -, -⟩ := ((sound hpre hg).steps _).site hgood.2
  obtain ⟨j, hj⟩ := hs
  simp only [SiteMachine.tmpl, hc] at hout
  change kernel.code[c.site.pc]? = some ins at hc
  rw [hj] at hc
  obtain rfl := Option.some.inj (hc.symm.trans (Consumer.code_wait j))
  have hblk : L.block % 32 = 0 := by rw [hpre.block]
  refine ⟨t1, next t1, hl, _, hout, ?_⟩
  simp [eventTmpl, tcTmpl, hblk, ofExec, pure, Except.pure, Fires]
end
end PTX.Kernels.Fp16Gemm8192.Proof
