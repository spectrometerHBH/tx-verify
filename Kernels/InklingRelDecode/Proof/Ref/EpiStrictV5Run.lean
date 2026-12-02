-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.InklingRelDecode.Proof.Ref.EpiFloatV5
public import Kernels.InklingRelDecode.Proof.Ref.Epilogue
import Kernels.InklingRelDecode.Proof.Cert.Paths5
import Tactics.PccClose
import Tactics.KernelRfl
public import Kernels.InklingRelDecode.Proof.Ref.SoftmaxStrictV5ShFacts
public import Kernels.InklingRelDecode.Proof.Ref.SoftmaxVals
public import Kernels.InklingRelDecode.Proof.Ref.SoftmaxV5Ev
public import Lemmas.V5.SiteStep.Sync
public import Lemmas.V5.SiteStep.Tma
public import Lemmas.V5.SiteStep.Mem
public import Lemmas.V5.SiteStep.Tc
public import Kernels.InklingRelDecode.Proof.Ref.SoftmaxValsV5
import Lemmas.V5.Step.OutRun
public import Kernels.InklingRelDecode.Proof.Ref.SoftmaxValsV5Blk
public import Kernels.InklingRelDecode.Proof.Ref.SoftmaxV5

/-! ## Ref.EpiStrictV5Run -/

section

public section

/-! # The strict local runs of the epilogue's floating data (`Ref/EpiStrictV5Run.lean`)

The lossy runs of `Ref/EpilogueV5.lean` step over the floating payload (`havoc_span`); here the
same spans are strict runs (`SRun`) that also carry the floating registers' data facts
(`D32r`, `D64r`, `B4r`, `Pr`):

* `srun_entry` (pcs 2567 to 2599): the pack of the zero word, the row-sum test (`EpiFloat.setp`)
  and the 31 copies of the zero pair;
* `srun_rcp` (2601, 2602): the selected row sum and its reciprocal (`EpiFloat.rcp`);
* `srun_tm` (2604 to 2606): the TMEM address of the O row, evaluated;
* `srun_norm` (2609 to 2673): the packs of the loaded words and the normalizing products
  (`EpiFloat.mul`).

A run that reads a fact `R` of the lane carries `LaneR R` (every state reached by local steps
has `R`), which local steps keep (`SRun.keepR`). -/

namespace PTX.Kernels.InklingRelDecode.Proof.Ref.Epilogue
open PTX PTX.V5 PTX.V5.Core PTX.V5.Cert PTX.Proof Proof.Epilogue

noncomputable section
set_option linter.constructorNameAsVariable false

variable {e : Entry} {L : Launch} {g : Nat}

/-! ## Strict runs with a fact of the lane -/

/-- Every state that local steps reach from `t` has `R`. -/
@[expose] def LaneR (L : Launch) (g : Nat) (R : TState → Prop) (t : TState) : Prop :=
  ∀ t', Relation.ReflTransGen (Tau kernel Assumptions.all L g) t t' → R t'

theorem LaneR.tau {R : TState → Prop} {t t' : TState} (h : LaneR L g R t)
    (ht : Relation.ReflTransGen (Tau kernel Assumptions.all L g) t t') : LaneR L g R t' :=
  fun s hs => h s (ht.trans hs)

theorem LaneR.here {R : TState → Prop} {t : TState} (h : LaneR L g R t) : R t := h t .refl

/-- A strict run keeps the lane's fact. -/
theorem SRun.keepR {R : TState → Prop} {P Q : TState → Prop} (h : SRun L g P Q) :
    SRun L g (fun t => P t ∧ LaneR L g R t) (fun t => Q t ∧ LaneR L g R t) := by
  intro u ⟨hu, hr⟩
  obtain ⟨p, t', hc, hx, hq⟩ := h u hu
  exact ⟨p, t', hc, hx, hq, hr.tau (run_rtg (runPath_generic hc hx))⟩

/-- A strict run whose first piece reads the lane's fact. -/
theorem SRun.thenR {R : TState → Prop} {P Q S : TState → Prop}
    (h1 : SRun L g (fun t => P t ∧ LaneR L g R t) Q) (h2 : SRun L g Q S) :
    SRun L g (fun t => P t ∧ LaneR L g R t) (fun t => S t ∧ LaneR L g R t) := by
  intro u hu
  obtain ⟨p, t', hc, hx, hq⟩ := (h1.trans h2) u hu
  exact ⟨p, t', hc, hx, hq, hu.2.tau (run_rtg (runPath_generic hc hx))⟩

/-- One certified unguarded local instruction, evaluated under the kernel's assumptions. -/
theorem SRun.local {P Q : TState → Prop} {pc : Nat} {op : Op}
    (hc : kernel.code[pc]? = some ⟨none, op⟩) (hl : op.isLocal = true)
    (h : ∀ u, P u → u.pc = pc ∧ u.fault = none ∧
      ∃ t', execLocalA Assumptions.all L g u op = .ok t' ∧ Q t') :
    SRun L g P Q := by
  refine SRun.exact (path := [(pc, ⟨none, op⟩)])
    (Step.checkCodeTable_cons hc Step.checkCodeTable_nil) fun u hu => ?_
  obtain ⟨hpc, hf, t', hx, hq⟩ := h u hu
  refine ⟨t', ?_, hq⟩
  rw [execPath_cons_some hpc (execInstr_unguarded hf hl hx)]
  rfl

/-! ## Register facts -/

/-- The register holds an `.f32` datum of four bytes. -/
@[expose] def D32r (regs : Nat → Option Value) (r : Nat) : Prop := ∃ x, regs r = some x ∧ D32 x

/-- The register holds a 64-bit datum. -/
@[expose] def D64r (regs : Nat → Option Value) (r : Nat) : Prop := ∃ x, regs r = some x ∧ D64 x

/-- The register holds a value of four bytes. -/
@[expose] def B4r (regs : Nat → Option Value) (r : Nat) : Prop :=
  ∃ x, regs r = some x ∧ x.bytes = 4

/-- The register holds a predicate. -/
@[expose] def Pr (regs : Nat → Option Value) (r : Nat) : Prop := ∃ b, regs r = some (.pred b)

/-- The 32 normalized pairs (registers 2479 to 2510) are 64-bit data. -/
@[expose] def D64all (regs : Nat → Option Value) : Prop := ∀ i < 32, D64r regs (2479 + i)

section Upd
variable {regs : Nat → Option Value} {d r : Nat} {v : Value}

theorem upd_ne (h : r ≠ d) : Function.update regs d (some v) r = regs r :=
  Function.update_of_ne h _ _

theorem D32r.upd (h : D32r regs r) (hd : r ≠ d) : D32r (Function.update regs d (some v)) r := by
  rw [D32r, upd_ne hd]; exact h

theorem D64r.upd (h : D64r regs r) (hd : r ≠ d) : D64r (Function.update regs d (some v)) r := by
  rw [D64r, upd_ne hd]; exact h

theorem B4r.upd (h : B4r regs r) (hd : r ≠ d) : B4r (Function.update regs d (some v)) r := by
  rw [B4r, upd_ne hd]; exact h

theorem Pr.upd (h : Pr regs r) (hd : r ≠ d) : Pr (Function.update regs d (some v)) r := by
  rw [Pr, upd_ne hd]; exact h

theorem D64all.upd (h : D64all regs) (hd : d < 2479 ∨ 2511 ≤ d) :
    D64all (Function.update regs d (some v)) :=
  fun i hi => (h i hi).upd (by omega)

theorem keep_upd (h : Keep e L g regs) (hd : d ∉ keepS) :
    Keep e L g (Function.update regs d (some v)) :=
  stable_keep _ _ h fun _ hr => upd_ne (by rintro rfl; exact hd hr)

theorem entry_upd (h : EntryRegs e L g regs) (hd : d ∉ entryS) :
    EntryRegs e L g (Function.update regs d (some v)) :=
  stable_entry _ _ h fun _ hr => upd_ne (by rintro rfl; exact hd hr)

theorem upd_self : Function.update regs d (some v) d = some v := Function.update_self _ _ _

end Upd

/-- Two `.f32` data of four bytes pack to a 64-bit datum. -/
theorem join_d32 {x y : Value} (hx : D32 x) (hy : D32 y) : D64 (joinValue x y) := by
  unfold joinValue
  split
  · exact absurd rfl (hx.2.2 _ _ _)
  · rename_i w a w' b
    split_ifs with hc
    · obtain ⟨rfl, h2⟩ := hc
      have h4 : w / 8 = 4 := by simpa [Value.bytes] using hx.2.1
      have hw : w = 32 := by omega
      subst hw
      exact .inl ⟨_, rfl⟩
    · exact .inr ⟨_, _, rfl, hx, hy⟩
  · exact .inr ⟨_, _, rfl, hx, hy⟩

/-- A zero word reads as a predicate-free 64-bit pattern when packed twice. -/
theorem join_zero : D64 (joinValue (b32 0) (b32 0)) := .inl ⟨_, rfl⟩

/-! ## The instructions of the spans -/

/-- `mov.b64 d, {a, b}`. -/
abbrev packI (d a b : Nat) : MoveInstr :=
  { kind := .pack, ty := .int .b 64, dsts := [some d], srcs := [.reg a, .reg b] }

/-- `mov.b64 d, a`. -/
abbrev movI (d a : Nat) : MoveInstr :=
  { kind := .scalar, ty := .int .b 64, dsts := [some d], srcs := [.reg a] }

/-- `mov.b64 {lo, hi}, a`. -/
abbrev unpackI (lo hi a : Nat) : MoveInstr :=
  { kind := .unpack, ty := .int .b 64, dsts := [some lo, some hi], srcs := [.reg a] }

theorem exec_packI {t : TState} {d a b : Nat} {x y : Value}
    (he : Assumptions.emuSites.contains t.pc = false) (ha : t.regs a = some x)
    (hb : t.regs b = some y) (hx : x.bytes = 4) (hy : y.bytes = 4) :
    execLocalA Assumptions.all L g t (.move (packI d a b)) =
      .ok (PTX.next (setReg t d (joinValue x y))) := by
  rw [execLocalA_all he rfl]
  exact exec_pack rfl rfl rfl rfl rfl ha hb hx hy

theorem exec_movI {t : TState} {d a : Nat} {x : Value}
    (he : Assumptions.emuSites.contains t.pc = false) (ha : t.regs a = some x)
    (hx : x.bytes = 8) :
    execLocalA Assumptions.all L g t (.move (movI d a)) = .ok (PTX.next (setReg t d x)) := by
  rw [execLocalA_all he rfl]
  exact exec_move64 rfl rfl rfl rfl rfl ha hx

theorem exec_unpackI {t : TState} {lo hi a : Nat} {x : Value}
    (he : Assumptions.emuSites.contains t.pc = false) (ha : t.regs a = some x) (hx : D64 x) :
    execLocalA Assumptions.all L g t (.move (unpackI lo hi a)) =
      .ok (PTX.next (setReg (setReg t lo (splitValue 64 x).1) hi (splitValue 64 x).2)) := by
  rw [execLocalA_all he rfl]
  exact exec_unpack rfl rfl rfl rfl rfl ha hx

/-! ## Code facts -/

theorem emu_epi {pc : Nat} (h : 2560 ≤ pc) : Assumptions.emuSites.contains pc = false := by
  have hlt : ∀ x ∈ Assumptions.emuSites, x < 2560 := by decide +kernel
  rw [Bool.eq_false_iff]
  intro hc
  have := hlt pc (List.contains_iff_mem.mp hc)
  omega

/-- The instruction at `pc` is unguarded and local. -/
@[expose] def ulocal (pc : Nat) : Bool :=
  match kernel.code[pc]? with
  | some ⟨none, op⟩ => op.isLocal
  | _ => false

theorem ulocal_fetch {pc : Nat} (h : ulocal pc = true) :
    ∃ op, kernel.code[pc]? = some ⟨none, op⟩ ∧ op.isLocal = true := by
  unfold ulocal at h
  split at h
  · rename_i op hc
    exact ⟨op, hc, h⟩
  · cases h

theorem st_next {pc : Nat} {R : (Nat → Option Value) → Prop} {u : TState} {d : Nat} {v : Value}
    (hpc : u.pc = pc) (hs : u.sub = 0) (ha : u.acc = []) (hf : u.fault = none)
    (hR : R (Function.update u.regs d (some v))) : St (pc + 1) R (PTX.next (setReg u d v)) :=
  ⟨by simp [PTX.next, setReg, hpc], hs, ha, hf, hR⟩

/-- The instruction at `pc` is the unguarded move `m`. -/
@[expose] def movAt (pc : Nat) (m : MoveInstr) : Bool :=
  match kernel.code[pc]? with
  | some ⟨none, .move m'⟩ => decide (m' = m)
  | _ => false

theorem movAt_code {pc : Nat} {m : MoveInstr} (h : movAt pc m = true) :
    kernel.code[pc]? = some ⟨none, .move m⟩ := by
  unfold movAt at h
  split at h
  · rename_i m' hc
    rw [hc, of_decide_eq_true h]
  · cases h

/-- The instruction at `pc` is the unguarded integer instruction `i`. -/
@[expose] def intAt (pc : Nat) (i : IntInstr) : Bool :=
  match kernel.code[pc]? with
  | some ⟨none, .int i'⟩ => decide (i' = i)
  | _ => false

theorem intAt_code {pc : Nat} {i : IntInstr} (h : intAt pc i = true) :
    kernel.code[pc]? = some ⟨none, .int i⟩ := by
  unfold intAt at h
  split at h
  · rename_i i' hc
    rw [hc, of_decide_eq_true h]
  · cases h

private theorem c2567 : kernel.code[2567]? = some ⟨none, .move (packI 2479 1760 1760)⟩ :=
  movAt_code (by decide +kernel)

private theorem c_movs' : ∀ i < 31, movAt (2569 + i) (movI (2480 + i) 2479) = true := by
  decide +kernel

private theorem c_movs (i : Nat) (h : i < 31) :
    kernel.code[2569 + i]? = some ⟨none, .move (movI (2480 + i) 2479)⟩ :=
  movAt_code (c_movs' i h)

/-- `selp.f32 %r1762, 1.0, %r1915, %p178` (pc 2601). -/
abbrev selpRcp : IntInstr :=
  { op := .selp, ty := .float .f32, sat := false, dsts := [some 1762],
    srcs := [.f32imm 1065353216, .reg 1915, .reg 178] }

private theorem c2601 : kernel.code[2601]? = some ⟨none, .int selpRcp⟩ :=
  intAt_code (by decide +kernel)

private theorem c_packs' : ∀ i < 32,
    movAt (2609 + i) (packI (2346 + i) (1763 + 2 * i) (1764 + 2 * i)) = true := by
  decide +kernel

private theorem c_packs (i : Nat) (h : i < 32) :
    kernel.code[2609 + i]? = some ⟨none, .move (packI (2346 + i) (1763 + 2 * i) (1764 + 2 * i))⟩ :=
  movAt_code (c_packs' i h)

private theorem c2641 : kernel.code[2641]? = some ⟨none, .move (packI 2378 1761 1761)⟩ :=
  movAt_code (by decide +kernel)

private theorem u_muls : ∀ i < 32, ulocal (2642 + i) = true := by decide +kernel

/-! ## pcs 2567 to 2599: the zero pairs and the row-sum test -/

/-- The entry registers with the row sum and the LSE word. -/
@[expose] def R0 (e : Entry) (L : Launch) (g : Nat) (regs : Nat → Option Value) : Prop :=
  EntryRegs e L g regs ∧ D32r regs 1915 ∧ D32r regs 524

/-- After the `n + 1` first zero pairs. -/
@[expose] def Rm (e : Entry) (L : Launch) (g : Nat) (n : Nat) (regs : Nat → Option Value) :
    Prop :=
  R0 e L g regs ∧ Pr regs 178 ∧ ∀ j < n + 1, D64r regs (2479 + j)

private theorem entryS_movs : ∀ i < 31, 2480 + i ∉ entryS := by decide +kernel

private theorem srun_movs : ∀ n, n ≤ 31 →
    SRun L g (St 2569 (Rm e L g 0)) (St (2569 + n) (Rm e L g n))
  | 0, _ => SRun.of_imp fun _ h => h
  | n + 1, hn => by
    refine (srun_movs n (by omega)).trans ?_
    refine SRun.local (c_movs n (by omega)) rfl fun u ⟨hpc, hs, ha, hf, ⟨hE, h1915, h524⟩,
      h178, hD⟩ => ?_
    obtain ⟨x, hx, hdx⟩ := hD 0 (by omega)
    refine ⟨hpc, hf, _, exec_movI (by rw [hpc]; exact emu_epi (by omega)) hx hdx.bytes, ?_⟩
    rw [show 2569 + (n + 1) = 2569 + n + 1 by omega]
    refine st_next hpc hs ha hf ⟨⟨entry_upd hE (entryS_movs n (by omega)),
      h1915.upd (by omega), h524.upd (by omega)⟩, h178.upd (by omega), fun j hj => ?_⟩
    by_cases hjn : j = n + 1
    · subst hjn
      exact ⟨x, by rw [show 2479 + (n + 1) = 2480 + n by omega]; exact upd_self, hdx⟩
    · exact (hD j (by omega)).upd (by omega)

/-- **pcs 2567 to 2599**: the zero pair, the row-sum test and the copies of the zero pair. -/
theorem srun_entry (hF : EpiFloat L g R) :
    SRun L g (St 2567 (R0 e L g))
      (St 2600 (fun regs => R0 e L g regs ∧ Pr regs 178 ∧ D64all regs)) := by
  have h1 : SRun L g (St 2567 (R0 e L g))
      (St 2568 (fun regs => R0 e L g regs ∧ D64r regs 2479)) := by
    refine SRun.local c2567 rfl fun u ⟨hpc, hs, ha, hf, ⟨hE, h1915, h524⟩⟩ => ?_
    have h1760 : u.regs 1760 = some (b32 0) := by
      have := hE.2.2.2; rwa [rZero_eq] at this
    refine ⟨hpc, hf, _, exec_packI (by rw [hpc]; decide +kernel) h1760 h1760 rfl rfl, ?_⟩
    exact st_next hpc hs ha hf ⟨⟨entry_upd hE (by decide +kernel), h1915.upd (by omega),
      h524.upd (by omega)⟩, _, upd_self, join_zero⟩
  have h2 : SRun L g (St 2568 (fun regs => R0 e L g regs ∧ D64r regs 2479))
      (St 2569 (Rm e L g 0)) := by
    obtain ⟨op, hc, hl⟩ := ulocal_fetch (show ulocal 2568 = true by decide +kernel)
    refine SRun.local hc hl fun u ⟨hpc, hs, ha, hf, ⟨⟨hE, h1915, h524⟩, h2479⟩⟩ => ?_
    obtain ⟨b, hb⟩ := hF.setp u _ hpc hf hc h1915
    refine ⟨hpc, hf, _, hb, ?_⟩
    exact st_next hpc hs ha hf ⟨⟨entry_upd hE (by decide +kernel), h1915.upd (by omega),
      h524.upd (by omega)⟩, ⟨b, upd_self⟩, fun j hj => by
        obtain rfl : j = 0 := by omega
        exact h2479.upd (by omega)⟩
  refine h1.trans (h2.trans ((srun_movs 31 le_rfl).mono ?_))
  rintro t ⟨hpc, hs, ha, hf, h0, h178, hD⟩
  exact ⟨hpc, hs, ha, hf, h0, h178, fun i hi => hD i (by omega)⟩

/-! ## pcs 2601 and 2602: the reciprocal of the row sum -/

/-- The registers the normalization reads: the reciprocal, the LSE word and the row-sum test. -/
@[expose] def FS (regs : Nat → Option Value) : Prop :=
  D32r regs 1761 ∧ D32r regs 524 ∧ Pr regs 178

private theorem readValue_one {t : TState} :
    ∃ a, readValue L g t 32 (.f32imm 1065353216) = .ok (.bits 32 a) := ⟨_, rfl⟩

/-- **pcs 2601 and 2602**: the selected row sum and its reciprocal. -/
theorem srun_rcp {R : TState → Prop} (hF : EpiFloat L g R) :
    SRun L g (fun t => St 2601 (fun regs => Keep e L g regs ∧ D32r regs 1915 ∧ D32r regs 524 ∧
      Pr regs 178) t ∧ LaneR L g R t) (St 2603 (fun regs => Keep e L g regs ∧ FS regs)) := by
  have h1 : SRun L g (St 2601 (fun regs => Keep e L g regs ∧ D32r regs 1915 ∧ D32r regs 524 ∧
      Pr regs 178)) (St 2602 (fun regs => Keep e L g regs ∧ D32r regs 524 ∧ Pr regs 178 ∧
        ∃ x, regs 1762 = some x ∧ (D32 x ∨ ∃ a, x = .bits 32 a))) := by
    refine SRun.local c2601 rfl fun u ⟨hpc, hs, ha, hf, hk, h1915, h524, ⟨b, h178⟩⟩ => ?_
    have hv : ∃ v, readValue L g u 32 (if b then .f32imm 1065353216 else .reg 1915) = .ok v ∧
        v.bytes = 4 ∧ (D32 v ∨ ∃ a, v = .bits 32 a) := by
      cases b
      · obtain ⟨x, hx, hd⟩ := h1915
        exact ⟨x, by simp [readValue, readReg, hx, pure, Except.pure], hd.2.1, .inl hd⟩
      · obtain ⟨a, ha⟩ := readValue_one (L := L) (g := g) (t := u)
        exact ⟨_, ha, rfl, .inr ⟨a, rfl⟩⟩
    obtain ⟨v, hrv, hb4, hd⟩ := hv
    refine ⟨hpc, hf, PTX.next (setReg u 1762 v), ?_, ?_⟩
    · rw [execLocalA_all (by rw [hpc]; decide +kernel) rfl]
      exact exec_selp rfl rfl rfl rfl rfl h178 hrv hb4
    · exact st_next hpc hs ha hf ⟨keep_upd hk (by decide +kernel), h524.upd (by omega),
        ⟨b, by rw [upd_ne (by omega)]; exact h178⟩, v, upd_self, hd⟩
  refine (SRun.keepR h1).trans ?_
  obtain ⟨op, hc, hl⟩ := ulocal_fetch (show ulocal 2602 = true by decide +kernel)
  refine SRun.local hc hl fun u ⟨⟨hpc, hs, ha, hf, hk, h524, h178, h1762⟩, hR⟩ => ?_
  obtain ⟨v, hx, hdv⟩ := hF.rcp u _ hR.here hpc hf hc h1762
  refine ⟨hpc, hf, _, hx, ?_⟩
  exact st_next hpc hs ha hf ⟨keep_upd hk (by decide +kernel), ⟨v, upd_self, hdv⟩,
    h524.upd (by omega), h178.upd (by omega)⟩

/-! ## pcs 2609 to 2673: the packs of the O row and the normalizing products -/

/-- After the `n` first packs of the loaded words. -/
@[expose] def Rp (e : Entry) (L : Launch) (g : Nat) (n : Nat) (regs : Nat → Option Value) :
    Prop :=
  Keep e L g regs ∧ FS regs ∧ (∀ i < 64, D32r regs (1763 + i)) ∧ ∀ j < n, D64r regs (2346 + j)

private theorem keepS_packs : ∀ i < 32, 2346 + i ∉ keepS := by decide +kernel

private theorem srun_packs : ∀ n, n ≤ 32 →
    SRun L g (St 2609 (Rp e L g 0)) (St (2609 + n) (Rp e L g n))
  | 0, _ => SRun.of_imp fun _ h => h
  | n + 1, hn => by
    refine (srun_packs n (by omega)).trans ?_
    refine SRun.local (c_packs n (by omega)) rfl fun u ⟨hpc, hs, ha, hf, hk, ⟨h1761, h524,
      h178⟩, hW, hD⟩ => ?_
    obtain ⟨x, hx, hdx⟩ := hW (2 * n) (by omega)
    obtain ⟨y, hy, hdy⟩ := hW (2 * n + 1) (by omega)
    rw [show 1763 + (2 * n + 1) = 1764 + 2 * n by omega] at hy
    refine ⟨hpc, hf, _, exec_packI (by rw [hpc]; exact emu_epi (by omega)) hx hy hdx.2.1
      hdy.2.1, ?_⟩
    rw [show 2609 + (n + 1) = 2609 + n + 1 by omega]
    refine st_next hpc hs ha hf ⟨keep_upd hk (keepS_packs n (by omega)),
      ⟨h1761.upd (by omega), h524.upd (by omega), h178.upd (by omega)⟩,
      fun i hi => (hW i hi).upd (by omega), fun j hj => ?_⟩
    by_cases hjn : j = n
    · subst hjn
      exact ⟨_, upd_self, join_d32 hdx hdy⟩
    · exact (hD j (by omega)).upd (by omega)

/-- The packed words and the packed reciprocal. -/
@[expose] def Rq (e : Entry) (L : Launch) (g : Nat) (regs : Nat → Option Value) : Prop :=
  Keep e L g regs ∧ D32r regs 524 ∧ Pr regs 178 ∧ (∀ j < 32, D64r regs (2346 + j)) ∧
    D64r regs 2378

/-- After the `n` first products. -/
@[expose] def Rmul (e : Entry) (L : Launch) (g : Nat) (n : Nat) (regs : Nat → Option Value) :
    Prop :=
  Rq e L g regs ∧ ∀ j < n, D64r regs (2510 - j)

private theorem keepS_muls : ∀ i < 32, 2510 - i ∉ keepS := by decide +kernel

private theorem srun_muls {R : TState → Prop} (hF : EpiFloat L g R) : ∀ n, n ≤ 32 →
    SRun L g (fun t => St 2642 (Rmul e L g 0) t ∧ LaneR L g R t)
      (fun t => St (2642 + n) (Rmul e L g n) t ∧ LaneR L g R t)
  | 0, _ => SRun.of_imp fun _ h => h
  | n + 1, hn => by
    refine (srun_muls hF n (by omega)).trans (SRun.thenR ?_ (SRun.of_imp fun _ h => h))
    obtain ⟨op, hc, hl⟩ := ulocal_fetch (u_muls n (by omega))
    refine SRun.local hc hl fun u ⟨⟨hpc, hs, ha, hf, ⟨hk, h524, h178, hW, h2378⟩, hD⟩, hR⟩ => ?_
    have hy := hW (31 - n) (by omega)
    rw [show 2346 + (31 - n) = 5019 - (2642 + n) by omega] at hy
    obtain ⟨v, hx, hdv⟩ := hF.mul (2642 + n) u _ (by omega) (by omega) hR.here hpc hf hc h2378 hy
    refine ⟨hpc, hf, _, hx, ?_⟩
    rw [show 2642 + (n + 1) = 2642 + n + 1 by omega]
    refine st_next hpc hs ha hf ⟨⟨keep_upd hk ?_, h524.upd (by omega), h178.upd (by omega),
      fun j hj => (hW j hj).upd (by omega), h2378.upd (by omega)⟩, fun j hj => ?_⟩
    · rw [show 5152 - (2642 + n) = 2510 - n by omega]
      exact keepS_muls n (by omega)
    · by_cases hjn : j = n
      · subst hjn
        exact ⟨v, by rw [show 5152 - (2642 + j) = 2510 - j by omega]; exact upd_self, hdv⟩
      · exact (hD j (by omega)).upd (by omega)

/-- The facts of the store gate: the LSE word, the row-sum test and the 32 pairs. -/
@[expose] def G (regs : Nat → Option Value) : Prop := D32r regs 524 ∧ Pr regs 178 ∧ D64all regs

/-- **pcs 2609 to 2673**: the packs of the loaded O row and the normalizing products. -/
theorem srun_norm {R : TState → Prop} (hF : EpiFloat L g R) :
    SRun L g (fun t => St 2609 (Rp e L g 0) t ∧ LaneR L g R t)
      (St 2674 (fun regs => Keep e L g regs ∧ G regs)) := by
  have h2641 : SRun L g (St 2641 (Rp e L g 32)) (St 2642 (Rmul e L g 0)) := by
    refine SRun.local c2641 rfl fun u ⟨hpc, hs, ha, hf, hk, ⟨h1761, h524, h178⟩, hW, hD⟩ => ?_
    obtain ⟨x, hx, hdx⟩ := h1761
    refine ⟨hpc, hf, _, exec_packI (by rw [hpc]; decide +kernel) hx hx hdx.2.1 hdx.2.1, ?_⟩
    exact st_next hpc hs ha hf ⟨⟨keep_upd hk (by decide +kernel), h524.upd (by omega),
      h178.upd (by omega), fun j hj => (hD j hj).upd (by omega), _, upd_self,
      join_d32 hdx hdx⟩, fun j hj => absurd hj (by omega)⟩
  refine ((SRun.keepR ((srun_packs 32 le_rfl).trans h2641)).trans
    (srun_muls hF 32 le_rfl)).mono ?_
  rintro t ⟨⟨hpc, hs, ha, hf, ⟨hk, h524, h178, -, -⟩, hD⟩, -⟩
  refine ⟨hpc, hs, ha, hf, hk, h524, h178, fun i hi => ?_⟩
  have := hD (31 - i) (by omega)
  rwa [show 2510 - (31 - i) = 2479 + i by omega] at this

/-! ## pcs 2604 to 2606: the TMEM address of the O row -/

/-- The TMEM address of the O row of a lane whose broadcast word is its warp index. -/
@[expose] def tmAddr (L : Launch) (g : Nat) : Nat := 256 + tidOf L g / 32 * 2 ^ 21

/-- The registers at the shuffle's continuation, with the received word. -/
@[expose] def RecvF (e : Entry) (L : Launch) (g : Nat) (regs : Nat → Option Value) : Prop :=
  Keep e L g regs ∧ regs 1828 = some (b32 (tidOf L g / 32)) ∧ FS regs

theorem stable_recvF : Stable (1828 :: 1761 :: 524 :: 178 :: keepS) (RecvF e L g) := by
  intro regs regs' ⟨hk, h1828, h1761, h524, h178⟩ hS
  have e1 : regs' 1761 = regs 1761 := hS _ (by simp)
  have e2 : regs' 524 = regs 524 := hS _ (by simp)
  have e3 : regs' 178 = regs 178 := hS _ (by simp)
  exact ⟨stable_keep _ _ hk fun r hr => hS r (by simp [hr]), (hS _ (by simp)).trans h1828,
    by rw [D32r, e1]; exact h1761, by rw [D32r, e2]; exact h524, by rw [Pr, e3]; exact h178⟩

local macro "tm_read" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| simp only [PTX.V5.Tactics.reduceToRegs, PTX.V5.Tactics.reduceToRegsOver,
      PTX.V5.Tactics.reduceToRegsSym, PTX.V5.Tactics.reduceToRegsOverSym, Nat.reduceBEq,
      Bool.false_eq_true, beq_self_eq_true, ↓reduceIte, $ts,*])

/-- **pcs 2604 to 2606**: the TMEM address `base + 256 + (warp % 4) << 21` of the O row, with the
zero TMEM base. -/
theorem srun_tm (hb : e.base = b32 0) (hlane : tidOf L g < 128) :
    SRun L g (St 2604 (RecvF e L g))
      (St 2607 (fun regs => RecvF e L g regs ∧ regs 1827 = some (b32 (tmAddr L g)))) := by
  refine SRun.plain (path := Cert.Paths5.path_entry_342) Cert.Paths5.path_entry_342_ok
    (by decide +kernel) ?_
  rintro ⟨pc, rr, cf, sub, acc, fault⟩ ⟨hpc, hsub, hacc, hf, hR⟩
  obtain rfl : pc = 2604 := hpc
  obtain rfl : sub = 0 := hsub
  obtain rfl : acc = [] := hacc
  obtain rfl : fault = none := hf
  dsimp only at hR
  have h1828 := hR.2.1
  have h491 : rr 491 = some (b32 256) := by
    have := hR.1.2.2.2.2.2.1
    rw [rTmBase_eq, hb] at this
    rw [this]
    rfl
  have hq : tidOf L g / 32 < 4 := by omega
  unfold tmAddr
  generalize tidOf L g / 32 = q at hq h1828
  apply Exists.intro; constructor
  · change execPath [] L g _ ⟨2604, toRegsOver [] rr, cf, 0, [], none⟩ = _
    simp only [Cert.Paths5.path_entry_342]
    pcc_unroll_run [h1828, h491, PTX.intResult, PTX.DType.intLanes?]
  · refine ⟨rfl, rfl, rfl, rfl, stable_over stable_recvF
      (by simp only [List.map_cons, List.map_nil]; decide +kernel) hR, ?_⟩
    tm_read []
    obtain rfl | rfl | rfl | rfl : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 := by omega
    all_goals decide

/-! ## The data facts at the sites -/

/-- The unpacked words the stores from the `j`-th on read, and the pairs still to unpack. -/
@[expose] def SQ (j : Nat) (regs : Nat → Option Value) : Prop :=
  D64all regs ∧ ∀ k < 64, j ≤ k → k < 2 * (j / 2) + 2 → B4r regs (1832 + k)

/-- **The data facts of the epilogue's sites**: the row sum and the LSE word at the poll, the
reciprocal, the LSE word and the row-sum test at the shuffle and the load (with the O row's TMEM
address at the load), the loaded words at the load wait, the LSE word and the pairs at the LSE
store, and the words of the output stores. -/
@[expose] def TQ (L : Launch) (g : Nat) (t : TState) : Prop :=
  (t.pc = 2565 → D32r t.regs 1915 ∧ D32r t.regs 524) ∧
  (t.pc = 2603 → FS t.regs) ∧
  (t.pc = 2607 → FS t.regs ∧ t.regs 1827 = some (b32 (tmAddr L g))) ∧
  (t.pc = 2608 → FS t.regs ∧ ∀ i < 64, D32r t.regs (1763 + i)) ∧
  (t.pc = 2682 → B4r t.regs 1831 ∧ D64all t.regs) ∧
  (∀ j : Fin 64, t.pc = storePc j → SQ j t.regs)

theorem storePc_ge (j : Nat) : 2751 ≤ storePc j := by unfold storePc; omega

theorem storePc_lt {j : Nat} (h : j < 64) : storePc j < 2846 := by unfold storePc; omega

theorem storePc_inj {j k : Nat} (h : storePc j = storePc k) : j = k := by
  unfold storePc at h; omega

/-- A state off the sites with data facts. -/
theorem TQ.other {t : TState} (h1 : t.pc ≠ 2565) (h2 : t.pc ≠ 2603) (h3 : t.pc ≠ 2607)
    (h4 : t.pc ≠ 2608) (h5 : t.pc ≠ 2682) (h6 : t.pc < 2751 ∨ 2846 ≤ t.pc) : TQ L g t :=
  ⟨fun h => absurd h h1, fun h => absurd h h2, fun h => absurd h h3, fun h => absurd h h4,
    fun h => absurd h h5, fun j h => by
      have := storePc_ge j; have := storePc_lt j.isLt; omega⟩

theorem TQ.wait {t : TState} (hpc : t.pc = 2565) (h : D32r t.regs 1915 ∧ D32r t.regs 524) :
    TQ L g t :=
  ⟨fun _ => h, fun h' => by omega, fun h' => by omega, fun h' => by omega, fun h' => by omega,
    fun j h' => by have := storePc_ge j; omega⟩

theorem TQ.shfl {t : TState} (hpc : t.pc = 2603) (h : FS t.regs) : TQ L g t :=
  ⟨fun h' => by omega, fun _ => h, fun h' => by omega, fun h' => by omega, fun h' => by omega,
    fun j h' => by have := storePc_ge j; omega⟩

theorem TQ.load {t : TState} (hpc : t.pc = 2607)
    (h : FS t.regs ∧ t.regs 1827 = some (b32 (tmAddr L g))) : TQ L g t :=
  ⟨fun h' => by omega, fun h' => by omega, fun _ => h, fun h' => by omega, fun h' => by omega,
    fun j h' => by have := storePc_ge j; omega⟩

theorem TQ.waitLd {t : TState} (hpc : t.pc = 2608)
    (h : FS t.regs ∧ ∀ i < 64, D32r t.regs (1763 + i)) : TQ L g t :=
  ⟨fun h' => by omega, fun h' => by omega, fun h' => by omega, fun _ => h, fun h' => by omega,
    fun j h' => by have := storePc_ge j; omega⟩

theorem TQ.lse {t : TState} (hpc : t.pc = 2682) (h : B4r t.regs 1831 ∧ D64all t.regs) :
    TQ L g t :=
  ⟨fun h' => by omega, fun h' => by omega, fun h' => by omega, fun h' => by omega, fun _ => h,
    fun j h' => by have := storePc_ge j; omega⟩

theorem TQ.store {t : TState} {j : Fin 64} (hpc : t.pc = storePc j) (h : SQ j t.regs) :
    TQ L g t := by
  have h1 := storePc_ge j
  refine ⟨fun h' => by omega, fun h' => by omega, fun h' => by omega, fun h' => by omega,
    fun h' => by omega, fun k hk => ?_⟩
  obtain rfl : k = j := Fin.ext (storePc_inj (hk.symm.trans hpc))
  exact h

/-! ## The store gate -/

theorem stable_G : Stable floatS G := by
  intro regs regs' ⟨h524, h178, hD⟩ hS
  refine ⟨by rw [D32r, hS 524 (by decide)]; exact h524,
    by rw [Pr, hS 178 (by decide)]; exact h178, fun i hi => ?_⟩
  rw [D64r, hS _ (by simp [floatS]; omega)]
  exact hD i hi

theorem stable_GB : Stable floatS (fun regs => G regs ∧ B4r regs 1831) := by
  intro regs regs' ⟨hg, hb⟩ hS
  exact ⟨stable_G _ _ hg hS, by rw [B4r, hS 1831 (by decide)]; exact hb⟩

theorem stable_D64all : Stable floatS D64all := by
  intro regs regs' hD hS i hi
  rw [D64r, hS _ (by simp [floatS]; omega)]
  exact hD i hi

/-- `selp.b32 %r1831, -inf, %r524, %p178` (pc 2680). -/
abbrev selpLse : IntInstr :=
  { op := .selp, ty := .int .b 32, sat := false, dsts := [some 1831],
    srcs := [.imm (-8388608), .reg 524, .reg 178] }

private theorem c2680 : kernel.code[2680]? = some ⟨none, .int selpLse⟩ :=
  intAt_code (by decide +kernel)

/-- pc 2680: the LSE word or `-inf`. -/
theorem srun_lse :
    SRun L g (St 2680 (fun r => Gate3 e L g r ∧ G r))
      (St 2681 (fun r => Gate3 e L g r ∧ G r ∧ B4r r 1831)) := by
  refine SRun.local c2680 rfl fun u ⟨hpc, hs, ha, hf, hg, ⟨x, h524, hx⟩, ⟨b, h178⟩, hD⟩ => ?_
  have hv : ∃ v, readValue L g u 32 (if b then .imm (-8388608) else .reg 524) = .ok v ∧
      v.bytes = 4 := by
    cases b
    · exact ⟨x, by simp [readValue, readReg, h524, pure, Except.pure], hx.2.1⟩
    · exact ⟨_, rfl, rfl⟩
  obtain ⟨v, hrv, hb4⟩ := hv
  refine ⟨hpc, hf, PTX.next (setReg u 1831 v), ?_, ?_⟩
  · rw [execLocalA_all (by rw [hpc]; decide +kernel) rfl]
    exact exec_selp rfl rfl rfl rfl rfl h178 hrv hb4
  · exact st_next hpc hs ha hf ⟨stable_gate3 _ _ hg fun r hr => upd_ne (by
      rintro rfl; revert hr; decide +kernel), ⟨⟨x, by rw [upd_ne (by omega)]; exact h524, hx⟩,
      ⟨b, by rw [upd_ne (by omega)]; exact h178⟩, hD.upd (by omega)⟩, v, upd_self, hb4⟩

/-! ## The output addresses and the unpacks -/

theorem st_next2 {pc : Nat} {R : (Nat → Option Value) → Prop} {u : TState} {d d' : Nat}
    {v v' : Value} (hpc : u.pc = pc) (hs : u.sub = 0) (ha : u.acc = []) (hf : u.fault = none)
    (hR : R (Function.update (Function.update u.regs d (some v)) d' (some v'))) :
    St (pc + 1) R (PTX.next (setReg (setReg u d v) d' v')) :=
  ⟨by simp [PTX.next, setReg, hpc], hs, ha, hf, hR⟩

/-- An unpack of the pair `2479 + i` into the words `lo` and `lo + 1` (pc `pc`) keeps a register
predicate that reads the store registers. -/
theorem srun_unpack {R : (Nat → Option Value) → Prop} (hR : Stable storeS R) {pc lo i : Nat}
    (hc : kernel.code[pc]? = some ⟨none, .move (unpackI lo (lo + 1) (2479 + i))⟩)
    (hpc : 2560 ≤ pc) (hi : i < 32) (hlo : 1832 ≤ lo) (hlo' : lo + 1 < 1896)
    (hS : ∀ r ∈ storeS, r ≠ lo ∧ r ≠ lo + 1) :
    SRun L g (St pc (fun r => R r ∧ D64all r))
      (St (pc + 1) (fun r => R r ∧ D64all r ∧ B4r r lo ∧ B4r r (lo + 1))) := by
  refine SRun.local hc rfl fun u ⟨hpc', hs, ha, hf, hr, hD⟩ => ?_
  obtain ⟨x, hx, hdx⟩ := hD i hi
  obtain ⟨h1, h2⟩ := split_bytes hdx
  refine ⟨hpc', hf, _, exec_unpackI (by rw [hpc']; exact emu_epi hpc) hx hdx, ?_⟩
  refine st_next2 hpc' hs ha hf ⟨hR _ _ hr fun r hr' => ?_, fun j hj => ?_,
    ⟨_, by rw [upd_ne (by omega)]; exact upd_self, h1⟩, ⟨_, upd_self, h2⟩⟩
  · rw [upd_ne (hS r hr').2, upd_ne (hS r hr').1]
  · exact ((hD j hj).upd (by omega)).upd (by omega)

private theorem storeS_lt : ∀ r ∈ storeS, r < 1832 ∨ 2379 < r := by decide +kernel

private theorem storeS_ne {lo : Nat} (h1 : 1832 ≤ lo) (h2 : lo + 1 < 1896) :
    ∀ r ∈ storeS, r ≠ lo ∧ r ≠ lo + 1 := fun r hr => by
  have := storeS_lt r hr; omega

private theorem c2750 : kernel.code[2750]? = some ⟨none, .move (unpackI 1832 (1832 + 1)
    (2479 + 0))⟩ := movAt_code (by decide +kernel)

/-- **The output addresses** (pcs 2683 to 2750) with the first pair unpacked. -/
theorem srun_addr :
    SRun L g (St 2683 (fun r => AddrIn e L g r ∧ D64all r))
      (St 2751 (fun r => StoreRegs e L g 0 r ∧ SQ 0 r)) := by
  refine (run_rowAddrF stable_D64all).trans ((run_addsF stable_D64all 64 (by decide)
    (by decide)).trans ?_)
  refine (SRun.of_imp fun t ⟨hpc, hs, ha, hf, ⟨⟨h3, h463⟩, h175, hk⟩, hD⟩ =>
    (⟨hpc, hs, ha, hf, ⟨⟨h3, h463⟩, h175, fun k _ => hk k k.isLt⟩, hD⟩ :
      St 2750 (fun r => StoreRegs e L g 0 r ∧ D64all r) t)).trans ?_
  refine (srun_unpack stable_store c2750 (by decide) (by decide) le_rfl (by decide)
    (storeS_ne le_rfl (by decide))).mono ?_
  rintro t ⟨hpc, hs, ha, hf, hr, hD, h1, h2⟩
  refine ⟨hpc, hs, ha, hf, hr, hD, fun k _ _ hk => ?_⟩
  obtain rfl | rfl : k = 0 ∨ k = 1 := by omega
  · exact h1
  · exact h2

private theorem gap_checks' : ∀ j : Fin 63, (storePc j + 1 = storePc (j + 1) ∧ j.val % 2 = 0) ∨
    (storePc j + 2 = storePc (j + 1) ∧ j.val % 2 = 1 ∧
      movAt (storePc j + 1) (unpackI (1833 + j) (1833 + j + 1) (2479 + (j + 1) / 2)) = true) := by
  decide +kernel

/-- **From after the store `j` to the store `j + 1`**: nothing, or the unpack of the next
pair. -/
theorem srun_gap {R : (Nat → Option Value) → Prop} (hR : Stable storeS R) (j : Nat)
    (hj : j < 63) :
    SRun L g (St (storePc j + 1) (fun r => R r ∧ SQ j r))
      (St (storePc (j + 1)) (fun r => R r ∧ SQ (j + 1) r)) := by
  rcases gap_checks' ⟨j, hj⟩ with ⟨h, h2⟩ | ⟨h1, h2, h3⟩
  · dsimp only at h h2
    refine SRun.of_imp fun t ⟨hpc, hs, ha, hf, hr, hD, hB⟩ => ⟨h ▸ hpc, hs, ha, hf, hr, hD,
      fun k hk h1 h2' => hB k hk (by omega) (by omega)⟩
  · dsimp only at h1 h2 h3
    have hlo : 1832 + (j + 1) = 1833 + j := by omega
    refine (SRun.of_imp fun t ⟨hpc, hs, ha, hf, hr, hD, _⟩ =>
      (⟨hpc, hs, ha, hf, hr, hD⟩ : St (storePc j + 1) (fun r => R r ∧ D64all r) t)).trans ?_
    refine ((srun_unpack hR (movAt_code h3) (by have := storePc_ge j; omega) (by omega)
      (by omega) (by omega) (storeS_ne (by omega) (by omega))).mono ?_)
    rintro t ⟨hpc, hs, ha, hf, hr, hD, hb1, hb2⟩
    refine ⟨by rw [hpc]; omega, hs, ha, hf, hr, hD, fun k _ hk1 hk2 => ?_⟩
    obtain rfl | rfl : k = j + 1 ∨ k = j + 2 := by omega
    · rw [hlo]; exact hb1
    · rw [show 1832 + (j + 2) = 1833 + j + 1 by omega]; exact hb2

/-- **The stores of an invalid row** are skipped down to the closing barrier (pc 2846). -/
theorem srun_skips : ∀ n j : Nat, j + n = 63 →
    SRun L g (St (storePc j) (fun r => SkipRegs e L g r ∧ SQ j r))
      (St (Site.pc .join) (fun r => SkipRegs e L g r ∧ SQ 63 r))
  | n, j, h => by
    have hj : j < 64 := by omega
    obtain ⟨a, hc, -, -, -⟩ := store_fetch (store_checks ⟨j, hj⟩)
    have hskip : SRun L g (St (storePc j) (fun r => SkipRegs e L g r ∧ SQ j r))
        (St (storePc j + 1) (fun r => SkipRegs e L g r ∧ SQ j r)) :=
      sskip_one hc fun regs h => ⟨false, h.1.2, rfl⟩
    refine hskip.trans ?_
    match n, h with
    | 0, h =>
      obtain rfl : j = 63 := by omega
      exact SRun.of_imp fun t ht => ht
    | n + 1, h =>
      exact (srun_gap stable_skip j (by omega)).trans (srun_skips n (j + 1) (by omega))

end
end PTX.Kernels.InklingRelDecode.Proof.Ref.Epilogue

end
end

/-! ## Ref.SoftmaxStrictV5Path -/

section

public section

/-! # The typed invariant along local runs of the softmax (pure V5)

`inv_path`: the invariant `Inv` survives the local steps of a run whose states have the lane
facts. `ub_event`: a state of the invariant whose outcome is undefined behaviour is at an event
instruction whose guard holds, and the event's template is the undefined behaviour (a local
instruction, a guard and a fault are never undefined behaviour there). -/

namespace PTX.Kernels.InklingRelDecode.Proof.Ref.SoftmaxStrict
open PTX PTX.V5 PTX.V5.Core

noncomputable section

variable {L : Launch} {g : Nat}

/-- The lane facts of every state of the local runs from `u`. -/
@[expose] def TauLane (L : Launch) (g : Nat) (u : TState) : Prop :=
  ∀ v, Relation.ReflTransGen (Tau kernel Assumptions.all L g) u v → LaneR L g v

theorem TauLane.here {u : TState} (h : TauLane L g u) : LaneR L g u := h u .refl

theorem TauLane.trans {u v : TState} (h : TauLane L g u)
    (hv : Relation.ReflTransGen (Tau kernel Assumptions.all L g) u v) : TauLane L g v :=
  fun w hw => h w (hv.trans hw)

/-- **The invariant along a local run** whose states have the lane facts. -/
theorem inv_path (hR : RulesOk L g) {u x : TState} (hi : Inv L u) (hP : TauLane L g u)
    (h : Relation.ReflTransGen (Tau kernel Assumptions.all L g) u x) : Inv L x := by
  induction h with
  | refl => exact hi
  | tail hab hbc ih => exact tau_inv hR ih (hP _ hab) hbc

theorem code_inDom {pc : Nat} (h : inDom pc = true) : ∃ ins, kernel.code[pc]? = some ins := by
  have hlt : pc < kernel.code.length := by
    have hk : 2565 < kernel.code.length := by decide +kernel
    unfold inDom at h
    simp only [Bool.and_eq_true, Bool.or_eq_true, Nat.ble_eq, Nat.blt_eq] at h
    omega
  exact ⟨_, List.getElem?_eq_getElem hlt⟩

/-- **Undefined behaviour at a state of the invariant is an event's**: the instruction is an
event whose guard holds and whose template is the undefined behaviour. -/
theorem ub_event (hR : RulesOk L g) {x : TState} (hi : Inv L x) (hl : LaneR L g x) {f : Fault}
    (hu : out kernel Assumptions.all L g x = .ev (.ub f)) :
    ∃ ins, kernel.code[x.pc]? = some ins ∧ ins.op.isLocal = false ∧
      guardHolds x ins.guard = .ok true ∧
      eventTmpl Assumptions.all L g x ins.op = .ub f := by
  obtain ⟨ins, hc⟩ := code_inDom hi.1
  have hf : x.fault = none := hi.2.1
  cases hloc : ins.op.isLocal with
  | true =>
    obtain ⟨u, hu'⟩ := tau_ok hR hi hl hc hloc
    rw [hu] at hu'
    cases hu'
  | false =>
    have hfa := okIns_of hc hi.1
    have hgd : ∃ b, guardHolds x ins.guard = .ok b := by
      unfold okIns at hfa
      simp only [hloc, Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true, beq_iff_eq] at hfa
      rcases hfa with h25 | hev
      · have h0 : (kernel.code[2565]?).map (·.guard) = some none := by decide +kernel
        rw [← h25, hc] at h0
        simp only [Option.map_some, Option.some.injEq] at h0
        exact ⟨true, by rw [h0]; rfl⟩
      · simp only [okEvent, Bool.and_eq_true] at hev
        exact guard_ok hi.2.2.2.2.1 hev.1.1.1.1.2
    obtain ⟨b, hb⟩ := hgd
    cases b with
    | false => simp [out, hf, hc, hb] at hu
    | true =>
      refine ⟨ins, hc, hloc, hb, ?_⟩
      rw [out_event hf hc hb hloc] at hu
      exact Out.ev.inj hu

/-- The event of a state is safe: no instruction there has an undefined-behaviour template. -/
@[expose] def SafeAt (L : Launch) (g : Nat) (t : TState) : Prop :=
  ∀ ins, kernel.code[t.pc]? = some ins → ∀ f, eventTmpl Assumptions.all L g t ins.op ≠ .ub f

/-- **No undefined behaviour after `u`**: the local runs from a state of the invariant whose
stop state `t'` has a safe event reach no undefined behaviour. -/
theorem no_ub_from (hR : RulesOk L g) {u t' x : TState} (hi : Inv L u) (hP : TauLane L g u)
    (ht' : Relation.ReflTransGen (Tau kernel Assumptions.all L g) u t')
    (hs : Stops kernel Assumptions.all L g t') (hsafe : SafeAt L g t')
    (hx : Relation.ReflTransGen (Tau kernel Assumptions.all L g) u x) {f : Fault}
    (hu : out kernel Assumptions.all L g x = .ev (.ub f)) : False := by
  obtain ⟨ins, hc, -, -, he⟩ := ub_event hR (inv_path hR hi hP hx) (hP x hx) hu
  obtain rfl := stop_unique hx ht' ⟨_, hu⟩ hs
  exact hsafe ins hc f he

theorem not_dead (hR : RulesOk L g) {u t' : TState} (hi : Inv L u) (hP : TauLane L g u)
    (ht' : Relation.ReflTransGen (Tau kernel Assumptions.all L g) u t')
    (hs : Stops kernel Assumptions.all L g t') (hsafe : SafeAt L g t') :
    ¬ Machine.Dead (K := kernel) (A := Assumptions.all) (L := L) (g := g) u := by
  rintro ⟨x, f, hx, hu⟩
  exact no_ub_from hR hi hP ht' hs hsafe hx hu

end
end PTX.Kernels.InklingRelDecode.Proof.Ref.SoftmaxStrict

end
end

/-! ## Ref.SoftmaxStrictV5SafeA -/

section

public section

/-! # Templates of the softmax's events that are not undefined behaviour (pure V5)

The launch facts the softmax's events need (`SoftLaunch`), the warp's lane group a broadcast word
names (`Names`), and the event templates of the instruction shapes of the softmax's sites that
are not undefined behaviour given the registers they read: the global bias loads through an even
64-bit word, the full-mask shuffles of a four-byte word, the mbarrier polls and arrival, the
named barriers, the Tensor Memory loads and stores, and the shared word store and load. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Ref.SoftmaxStrict
open PTX PTX.V5 PTX.V5.Core PTX.V5.Cert

noncomputable section

/-- The launch facts the softmax's events need. -/
structure SoftLaunch (L : Launch) : Prop where
  block : L.block % 32 = 0
  align : L.sharedBase % 1024 = 0
  room : L.sharedBase + 213344 ≤ 2 ^ 32

/-- The warp's lane group: the broadcast word selects the warp's lane quarter. -/
@[expose] def Names (L : Launch) (g : Nat) (v : Value) : Prop :=
  Ref.Softmax.offOf v = g % L.block / 32 % 4 * 2 ^ 21

variable {L : Launch} {g : Nat} {t : TState} {ins : Instr}

theorem offOf_names {v : Value} (h : Names L g v) :
    Ref.Softmax.offOf v = g % L.block / 32 % 4 * 2 ^ 21 := h

/-- A word whose low two bits are the warp's quarter names it. -/
theorem names_b32 {x : Nat} (hx : x % 4 = g % L.block / 32 % 4) : Names L g (b32 x) := by
  simp only [Names, Ref.Softmax.offOf, Softmax.Control.bitsOf, b32, Option.getD_some,
    BitVec.toNat_ofNat]
  have : x % 2 ^ 64 % 4 = x % 4 := Nat.mod_mod_of_dvd _ (by decide)
  omega

theorem u32_lt {n : Nat} (h : n < 2 ^ 32) : Ref.Softmax.u32 n = b32 n := by
  simp only [Ref.Softmax.u32, Nat.mod_eq_of_lt h]

/-! ## Register facts from the typed invariant -/

theorem tag_of {pc r : Nat} {tg : VTag} (hT : TabOk pc t) (h : tagAt r pc = some tg) :
    ∃ v, t.regs r = some v ∧ tg.sat v := hT r tg h

theorem fd_bytes {v : Value} (h : (VTag.floatData .f32).sat v) : v.bytes = 4 := by
  rcases h with ⟨h, -⟩ | rfl
  · exact h
  · rfl

theorem b32_bytes {v : Value} (h : (VTag.bits 32).sat v) : v.bytes = 4 := by
  obtain ⟨x, rfl⟩ := h
  rfl

/-- A register of a four-byte tag: `.f32` data, a 32-bit word or four data bytes. -/
@[expose] def tag4 : Option VTag → Bool
  | some (.floatData .f32) | some (.bits 32) | some (.dat 4) => true
  | _ => false

theorem tag4_ok {pc r : Nat} (hT : TabOk pc t) (h : tag4 (tagAt r pc) = true) :
    ∃ v, t.regs r = some v ∧ v.bytes = 4 := by
  unfold tag4 at h
  split at h
  · rename_i hk
    obtain ⟨v, hv, hs⟩ := tag_of hT hk
    exact ⟨v, hv, fd_bytes hs⟩
  · rename_i hk
    obtain ⟨v, hv, hs⟩ := tag_of hT hk
    exact ⟨v, hv, b32_bytes hs⟩
  · rename_i hk
    obtain ⟨v, hv, hs⟩ := tag_of hT hk
    exact ⟨v, hv, hs.1⟩
  · cases h

/-! ## Global bias loads -/

/-- The code at `pc` is a weak 16-bit global load into one register through register `base`. -/
@[expose] def gld16 (pc base : Nat) : Bool :=
  match kernel.code[pc]? with
  | some ⟨_, .mem a⟩ =>
    a.rule == some .threadAccess && a.locSpace? == some .global &&
      a.addr.base == .reg base 64 && a.kind == .load && a.sem == .weak && a.nc == false &&
      a.addr.off == 0 && a.regs.length == 1 && a.elem.width == 16
  | _ => false

/-- **A 16-bit global load through an even 64-bit word is not undefined behaviour.** -/
theorem gld16_ok {pc base : Nat} (hc : kernel.code[pc]? = some ins) (h : gld16 pc base = true)
    (hsub : t.sub = 0) (he : EvenReg t base) (f : Fault) :
    eventTmpl Assumptions.all L g t ins.op ≠ .ub f := by
  unfold gld16 at h
  rw [hc] at h
  split at h
  · rename_i gd a hins
    obtain rfl := Option.some.inj hins
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩ := h
    obtain ⟨d, hd⟩ := List.length_eq_one_iff.mp h8
    obtain ⟨x, hx, hev⟩ := he
    have hr : t.regs base = some (b64 x.toNat) := by
      rw [hx]; simp [b64]
    rw [tmpl_load_global (A := Assumptions.all) (L := L) (g := g) hc hc h1 h2 h3 h4 h5 h6 h7 hd
      hsub hr x.isLt (by rw [h9]; decide) (by rw [h9]; omega)]
    intro h; cases h
  · cases h

/-! ## Shuffles, barriers, polls and the arrival -/

theorem mask_full : readBits L g t 32 (.imm (-1)) = .ok (BitVec.ofNat 64 (2 ^ 32 - 1)) := by
  simp only [readBits, pure, Except.pure, Except.ok.injEq]
  decide

/-- **A full-mask shuffle of a four-byte word is not undefined behaviour.** -/
theorem shfl_ok {pc : Nat} {gd : Option (Nat × Bool)} {m : ShflMode} {d r : Nat} {b c : Opnd}
    {bv cv : BitVec 64} {v : Value} (hb32 : L.block % 32 = 0) (hc : kernel.code[pc]? = some ins)
    (hcode : kernel.code[pc]? = some ⟨gd, .warp ⟨.shfl m, some (.int .b 32), [some d],
      [.reg r, b, c], some (.imm (-1))⟩⟩)
    (hv : t.regs r = some v) (hby : v.bytes = 4) (hb : readBits L g t 32 b = .ok bv)
    (hcv : readBits L g t 32 c = .ok cv) (f : Fault) :
    eventTmpl Assumptions.all L g t ins.op ≠ .ub f := by
  rw [tmpl_shfl (p := none) hc hcode mask_full (by decide) hb32
    (by simp [readValue, readReg, hv, pure, Except.pure]) hby hb hcv]
  intro h; cases h

/-- **A `bar.sync 0, 128` is not undefined behaviour.** -/
theorem barN_ok {pc : Nat} {gd : Option (Nat × Bool)} (hc : kernel.code[pc]? = some ins)
    (hcode : kernel.code[pc]? = some ⟨gd, .barSyncN (.imm 0) (.imm 128) true⟩) (f : Fault) :
    eventTmpl Assumptions.all L g t ins.op ≠ .ub f := by
  rw [tmpl_bar_sync_n hc hcode (PTX.V5.Core.readBits_imm (n := 0) (by decide)) (by decide)
    (PTX.V5.Core.readBits_imm (n := 128) (by decide)) (by decide)]
  intro h; cases h

/-- **A `bar.sync 1` is not undefined behaviour.** -/
theorem bar1_ok {pc : Nat} {gd : Option (Nat × Bool)} (hc : kernel.code[pc]? = some ins)
    (hcode : kernel.code[pc]? = some ⟨gd, .barSync (.imm 1) false⟩) (f : Fault) :
    eventTmpl Assumptions.all L g t ins.op ≠ .ub f := by
  rw [tmpl_bar_sync hc hcode (PTX.V5.Core.readBits_imm (n := 1) (by decide)) (by decide)]
  intro h; cases h

/-- **A poll of an aligned shared mbarrier with a 32-bit word parity is not undefined
behaviour.** -/
theorem wait_ok {pc p r q : Nat} {gd : Option (Nat × Bool)} {acq : Bool} {sc : MbarScope}
    {a x : Nat} (hc : kernel.code[pc]? = some ins)
    (hcode : kernel.code[pc]? = some ⟨gd, .mbarWait p r 0 (.reg q) acq sc⟩)
    (hr : t.regs r = some (b32 a)) (ha : a < 2 ^ 32) (hal : a % 8 = 0)
    (hq : t.regs q = some (b32 x)) (hx : x < 2 ^ 32) (f : Fault) :
    eventTmpl Assumptions.all L g t ins.op ≠ .ub f := by
  obtain ⟨sc', h⟩ := tmpl_mbar_wait_at (A := Assumptions.all) hc hcode (mbarLoc_b32 hr ha hal)
    (readBits_b32 hq hx)
  rw [h]
  intro h; cases h

/-- **An arrival at an aligned shared mbarrier is not undefined behaviour.** -/
theorem arrive_ok {pc r a : Nat} {gd : Option (Nat × Bool)} (hc : kernel.code[pc]? = some ins)
    (hcode : kernel.code[pc]? = some
      ⟨gd, .mbarArrive r 0 (.imm 0) (.imm 1) false true .cta none⟩)
    (hr : t.regs r = some (b32 a)) (ha : a < 2 ^ 32) (hal : a % 8 = 0) (f : Fault) :
    eventTmpl Assumptions.all L g t ins.op ≠ .ub f := by
  obtain ⟨sc', h⟩ := tmpl_mbar_arrive (A := Assumptions.all) (L := L) (g := g) (tx := 0)
    (count := 1) hc hcode hr ha hal (by decide) (by decide)
  rw [h]
  intro h; cases h

/-! ## Tensor Memory -/

/-- A column and the warp's lane group name a supported address of a `16x32bx2` access. -/
theorem tcAddr_ok {off col : Nat} (hc : col + off < 2 ^ 16) :
    tcDataAddressOk L g (.s16x32bx2 off) (col + g % L.block / 32 % 4 * 2 ^ 21) = true := by
  have key : ∀ q, q < 4 → q = g % L.block / 32 % 4 →
      tcDataAddressOk L g (.s16x32bx2 off) (col + q * 2 ^ 21) = true := by
    intro q hq hqd
    simp only [tcDataAddressOk, TcShape.splitOk, tmemLaneFieldOk, laneBase, TcShape.lanes,
      Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, ← hqd]
    have hA : (col + q * 2 ^ 21) % 2 ^ 16 = col := by omega
    have hB : (col + q * 2 ^ 21) / 2 ^ 16 = q * 32 := by omega
    rw [hA, hB]
    exact ⟨by omega, by norm_num, Or.inr ⟨by omega, by omega⟩⟩
  exact key _ (Nat.mod_lt _ (by norm_num)) rfl

theorem q_lt (L : Launch) (g : Nat) : g % L.block / 32 % 4 < 4 := Nat.mod_lt _ (by norm_num)

/-- **A `16x32bx2` Tensor Memory load of 64 registers is not undefined behaviour.** -/
theorem tcLd_ok {pc ta col : Nat} {ds : List Nat} {gd : Option (Nat × Bool)}
    (hb32 : L.block % 32 = 0) (hc : kernel.code[pc]? = some ins)
    (hcode : kernel.code[pc]? = some ⟨gd, .tcLd ds ta (.s16x32bx2 64) none⟩)
    (hn : ds.length = 64) (hcol : col + 64 < 2 ^ 16)
    (hr : t.regs ta = some (b32 (col + g % L.block / 32 % 4 * 2 ^ 21))) (f : Fault) :
    eventTmpl Assumptions.all L g t ins.op ≠ .ub f := by
  have hq := q_lt L g
  rw [tmpl_tc_ld hc hcode (Ref.Softmax.no_tcLdWait t.pc) (fun s h => by cases h) hb32 hr
    (by omega) (by rw [hn]; decide) (tcAddr_ok (by omega))]
  intro h; cases h

/-- Registers of four bytes read as a list of four-byte values. -/
theorem mapM_ok : ∀ {ss : List Opnd},
    (∀ o ∈ ss, ∃ r v, o = .reg r ∧ t.regs r = some v ∧ v.bytes = 4) →
    ∃ vals, ss.mapM (readValue L g t 32) = .ok vals ∧ vals.all (·.bytes = 4) = true
  | [], _ => ⟨[], rfl, rfl⟩
  | o :: ss, h => by
    obtain ⟨r, v, rfl, hv, hb⟩ := h _ List.mem_cons_self
    obtain ⟨vals, hm, ha⟩ := mapM_ok (ss := ss) (fun o' ho' => h o' (List.mem_cons_of_mem _ ho'))
    refine ⟨v :: vals, ?_, ?_⟩
    · simp [List.mapM_cons, readValue, readReg, hv, hm, bind, Except.bind, pure, Except.pure]
    · simp only [List.all_cons, hb, decide_true, Bool.true_and]
      exact ha

/-- **A `16x32bx2` Tensor Memory store of four-byte registers is not undefined behaviour.** -/
theorem tcSt_ok {pc ta col n : Nat} {ss : List Opnd} {gd : Option (Nat × Bool)}
    (hb32 : L.block % 32 = 0) (hc : kernel.code[pc]? = some ins)
    (hcode : kernel.code[pc]? = some ⟨gd, .tcSt ta ss (.s16x32bx2 n)⟩)
    (hn : (TcShape.s16x32bx2 n).countOk ss.length = true) (hcol : col + n < 2 ^ 16)
    (hr : t.regs ta = some (b32 (col + g % L.block / 32 % 4 * 2 ^ 21)))
    (hs : ∀ o ∈ ss, ∃ r v, o = .reg r ∧ t.regs r = some v ∧ v.bytes = 4) (f : Fault) :
    eventTmpl Assumptions.all L g t ins.op ≠ .ub f := by
  have hq := q_lt L g
  obtain ⟨vals, hv, h4⟩ := mapM_ok (L := L) (g := g) hs
  rw [tmpl_tc_st hc hcode (Ref.Softmax.no_tcStWait t.pc) (fun s h => by cases h) hb32 hn hr
    (by omega) (tcAddr_ok (by omega)) hv h4]
  intro h; cases h

end
end PTX.Kernels.InklingRelDecode.Proof.Ref.SoftmaxStrict

end
end

/-! ## Ref.SoftmaxStrictV5Safe -/

section

public section

/-! # No site of the native softmax is undefined behaviour (pure V5)

`safe_site`: at a concrete state of the native softmax control machine (`Ref.Softmax.AtD`) that
holds the typed invariant `Inv`, the event template of every site but the hand-off to the
epilogue is not undefined behaviour.

What the template reads comes from:
* the control registers of `AtD`: the `s_ready` poll's address and phase (`RoundRegs`), the
  `o_done` phase, and the Tensor Memory addresses over a zero base word (`Late`), whose lane
  quarter the broadcast word of the carry names (`Names`, at the four Tensor Memory sites);
* the frame of `AtD`: the `o_done` mbarrier address `%r623`, an input of the prologue (`hO`);
* the address table of the softmax value machine (`SoftmaxVals.adAt`, `hA`): the scratch store
  and read addresses `%r1533`, `%r500` and the `p_ready` arrival address `%r1709`;
* the typed invariant: the tags of the shuffled words and the stored Tensor Memory words
  (`TabOk`), and the even 64-bit bias pointers of the global loads (`EvOk`). -/

namespace PTX.Kernels.InklingRelDecode.Proof.Ref.SoftmaxStrict
open PTX PTX.V5 PTX.V5.Core PTX.V5.Cert

noncomputable section
set_option maxRecDepth 100000

/-! ## The instructions of the sites -/

theorem c574 : kernel.code[574]? = some ⟨none, .setMaxReg true 256⟩ := by kernel_rfl
theorem c575 : kernel.code[575]? = some ⟨none, .barSync (.imm 1) false⟩ := by kernel_rfl
theorem c1257 : kernel.code[1257]? = some ⟨none, .mbarWait 2511 874 0 (.reg 875) true .cta⟩ := by
  kernel_rfl
theorem c2239 : kernel.code[2239]? = some ⟨none, .mbarWait 2608 623 0 (.reg 1532) true .cta⟩ :=
  by kernel_rfl
theorem c1013 : kernel.code[1013]? =
    some ⟨some (177, false), .mbarArrive 1709 0 (.imm 0) (.imm 1) false true .cta none⟩ := by
  kernel_rfl

/-- A full-mask `shfl.sync.b32` of mode `m` from `r` to `d` with lane operand `b`. -/
abbrev shflI (m : ShflMode) (d r : Nat) (b : Int) : Instr :=
  ⟨none, .warp ⟨.shfl m, some (.int .b 32), [some d], [.reg r, .imm b, .imm 31],
    some (.imm (-1))⟩⟩

theorem c1261 : kernel.code[1261]? = some (shflI .idx 944 464 0) := by kernel_rfl
theorem c1838 : kernel.code[1838]? = some (shflI .bfly 1521 1520 16) := by kernel_rfl
theorem c2234 : kernel.code[2234]? = some (shflI .bfly 1530 1529 16) := by kernel_rfl
theorem c2242 : kernel.code[2242]? = some (shflI .bfly 1535 507 8) := by kernel_rfl
theorem c2244 : kernel.code[2244]? = some (shflI .bfly 1537 1536 4) := by kernel_rfl
theorem c2246 : kernel.code[2246]? = some (shflI .bfly 1539 1538 2) := by kernel_rfl
theorem c2248 : kernel.code[2248]? = some (shflI .bfly 1541 1540 1) := by kernel_rfl
theorem c2253 : kernel.code[2253]? = some (shflI .bfly 1543 1542 2) := by kernel_rfl
theorem c2255 : kernel.code[2255]? = some (shflI .bfly 1545 1544 1) := by kernel_rfl

/-- The named barrier of the softmax's warpgroup. -/
abbrev barI : Instr := ⟨none, .barSyncN (.imm 0) (.imm 128) true⟩

theorem c999 : kernel.code[999]? = some barI := by kernel_rfl
theorem c1012 : kernel.code[1012]? = some barI := by kernel_rfl
theorem c2241 : kernel.code[2241]? = some barI := by kernel_rfl
theorem c2251 : kernel.code[2251]? = some barI := by kernel_rfl
theorem c2326 : kernel.code[2326]? = some barI := by kernel_rfl

theorem c1298 : kernel.code[1298]? = some ⟨none, .tcWaitLd⟩ := by kernel_rfl
theorem c2261 : kernel.code[2261]? = some ⟨none, .tcWaitLd⟩ := by kernel_rfl
theorem c1010 : kernel.code[1010]? = some ⟨none, .tcWaitSt⟩ := by kernel_rfl
theorem c2329 : kernel.code[2329]? = some ⟨none, .tcWaitSt⟩ := by kernel_rfl

theorem c1265 : kernel.code[1265]? = some
    ⟨none, .tcLd ((List.range 64).map (876 + ·)) 1676 (.s16x32bx2 64) none⟩ := by kernel_rfl
theorem c2260 : kernel.code[2260]? = some
    ⟨none, .tcLd ((List.range 64).map (1547 + ·)) 1611 (.s16x32bx2 64) none⟩ := by kernel_rfl
theorem c1009 : kernel.code[1009]? = some ⟨some (172, false),
    .tcSt 1676 ((List.range 32).map fun k => .reg (1677 + k)) (.s16x32bx2 32)⟩ := by kernel_rfl
theorem c2328 : kernel.code[2328]? = some ⟨some (171, false),
    .tcSt 1611 ((List.range 64).map fun k => .reg (1612 + k)) (.s16x32bx2 64)⟩ := by kernel_rfl

/-- A weak 32-bit `.shared::cta` access of the softmax's scratch words. -/
abbrev sharedA (k : MemKind) (base : Nat) (off : Int) (ds : List (Option Nat))
    (ss : List Opnd) : MemAccess :=
  { kind := k, space := some (.shared .cta), sem := .weak, scope := none, elem := .int .b 32,
    vec := 1, ext := .same, nc := false, noftz := false,
    hints := { cop := none, l1 := none, l2 := none, prefetch := none, policy := none },
    addr := { base := .reg base 32, off := off }, dsts := ds, srcs := ss, mmio := false }

theorem c2250 : kernel.code[2250]? =
    some ⟨none, .mem (sharedA .store 1533 0 [] [.reg 1534])⟩ := by kernel_rfl
theorem c2252 : kernel.code[2252]? =
    some ⟨none, .mem (sharedA .load 500 212992 [some 1542] [])⟩ := by kernel_rfl

/-! ## Tables -/

theorem pre_gld : ∀ j : Fin 64, gld16 (680 + 2 * j.val) (2141 + j.val) = true := by
  decide +kernel
theorem nxt_gld : ∀ j : Fin 64, gld16 (1124 + 2 * j.val) (2211 + j.val) = true := by
  decide +kernel
theorem pre_even : ∀ j : Fin 64, evenAt (2141 + j.val) (680 + 2 * j.val) = true := by
  decide +kernel
theorem nxt_even : ∀ j : Fin 64, evenAt (2211 + j.val) (1124 + 2 * j.val) = true := by
  decide +kernel

theorem shfl_tags : tag4 (tagAt 464 1261) && tag4 (tagAt 1520 1838) && tag4 (tagAt 1529 2234) &&
    tag4 (tagAt 507 2242) && tag4 (tagAt 1536 2244) && tag4 (tagAt 1538 2246) &&
    tag4 (tagAt 1540 2248) && tag4 (tagAt 1542 2253) && tag4 (tagAt 1544 2255) &&
    tag4 (tagAt 1534 2250) = true := by
  decide +kernel

theorem st1009_tags : ∀ k : Fin 32, tag4 (tagAt (1677 + k.val) 1009) = true := by decide +kernel
theorem st2328_tags : ∀ k : Fin 64, tag4 (tagAt (1612 + k.val) 2328) = true := by decide +kernel

/-- The registers of a store's sources hold four-byte words. -/
theorem srcs4 {t : TState} {pc base n : Nat} (hT : TabOk pc t)
    (h : ∀ k : Fin n, tag4 (tagAt (base + k.val) pc) = true) :
    ∀ o ∈ (List.range n).map (fun k => Opnd.reg (base + k)),
      ∃ r v, o = .reg r ∧ t.regs r = some v ∧ v.bytes = 4 := by
  intro o ho
  obtain ⟨k, hk, rfl⟩ := List.mem_map.mp ho
  obtain ⟨v, hv, hb⟩ := tag4_ok hT (h ⟨k, List.mem_range.mp hk⟩)
  exact ⟨_, v, rfl, hv, hb⟩

/-! ## The sites -/

variable {e : Ref.Softmax.Entry} {L : Launch} {g : Nat} {R0 : Nat → Option Value}
  {t : TState} {ins : Instr} {i : Nat} {v : Softmax.Control.Carry}

/-- The tags of a state of the invariant at the pc of its site. -/
theorem tab_at {d : Ref.Softmax.D} (hat : Ref.Softmax.AtD e L g R0 d t) (hi : Inv L t) :
    TabOk (Ref.Softmax.Site.pc d.site) t := by
  have h := hi.2.2.2.2.1
  rwa [hat.1] at h

theorem even_at {d : Ref.Softmax.D} (hat : Ref.Softmax.AtD e L g R0 d t) (hi : Inv L t) :
    EvOk (Ref.Softmax.Site.pc d.site) t := by
  have h := hi.2.2.2.2.2.1
  rwa [hat.1] at h

theorem shfl_site {pc d r : Nat} {m : ShflMode} {b : Int} (hb0 : 0 ≤ b) (hb1 : b < 32)
    (hl : SoftLaunch L) (hT : TabOk pc t) (htag : tag4 (tagAt r pc) = true)
    (hc : kernel.code[pc]? = some ins) (hcode : kernel.code[pc]? = some (shflI m d r b))
    (f : Fault) : eventTmpl Assumptions.all L g t ins.op ≠ .ub f := by
  obtain ⟨w, hw, hby⟩ := tag4_ok hT htag
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hb0
  exact shfl_ok hl.block hc hcode hw hby (PTX.V5.Core.readBits_imm (n := n) (by omega))
    (PTX.V5.Core.readBits_imm (n := 31) (by decide)) f

theorem safe_waitS (hl : SoftLaunch L) (hat : Ref.Softmax.AtD e L g R0 ⟨.waitS, i, v⟩ t)
    (hc : kernel.code[1257]? = some ins) (f : Fault) :
    eventTmpl Assumptions.all L g t ins.op ≠ .ub f := by
  obtain ⟨-, h874, h875⟩ := hat.2.2.2.2.2.1.2.2.1
  have h0 := hl.room
  have h1 : L.sharedBase + i % 2 * 8 + 213280 < 2 ^ 32 := by omega
  rw [u32_lt h1] at h874
  have := hl.align
  exact wait_ok hc c1257 h874 h1 (by omega) h875 (by omega) f

theorem safe_waitO (hl : SoftLaunch L)
    (hO : R0 623 = some (Ref.Softmax.u32 (L.sharedBase + 213312)))
    (hat : Ref.Softmax.AtD e L g R0 ⟨.waitO, i, v⟩ t)
    (hc : kernel.code[2239]? = some ins) (f : Fault) :
    eventTmpl Assumptions.all L g t ins.op ≠ .ub f := by
  have h1532 := hat.2.2.2.2.2.1.2.2.2.2
  have h623 : t.regs 623 = R0 623 :=
    hat.2.2.2.2.1 623 (Ref.Softmax.input_fresh (by simp))
  rw [hO] at h623
  have h0 := hl.room
  have h1 : L.sharedBase + 213312 < 2 ^ 32 := by omega
  rw [u32_lt h1] at h623
  have := hl.align
  exact wait_ok hc c2239 h623 h1 (by omega) h1532 (by omega) f

theorem safe_arrive (hl : SoftLaunch L)
    (hA : ∀ a ∈ SoftmaxVals.adAt t.pc, a.holds e L g t.regs)
    (hat : Ref.Softmax.AtD e L g R0 ⟨.arrive, i, v⟩ t)
    (hc : kernel.code[1013]? = some ins) (f : Fault) :
    eventTmpl Assumptions.all L g t ins.op ≠ .ub f := by
  have hpc : t.pc = 1013 := hat.1
  obtain ⟨x, -, -, h1709⟩ : SoftmaxVals.AA.holds e L g .c1709 t.regs :=
    hA .c1709 (by rw [hpc]; decide +kernel)
  have h0 := hl.room
  have h1 : L.sharedBase + x % 2 * 8 + 213296 < 2 ^ 32 := by omega
  rw [u32_lt h1] at h1709
  have := hl.align
  exact arrive_ok hc c1013 h1709 h1 (by omega) f

theorem safe_store10 (hl : SoftLaunch L) (hi : Inv L t)
    (hA : ∀ a ∈ SoftmaxVals.adAt t.pc, a.holds e L g t.regs)
    (hat : Ref.Softmax.AtD e L g R0 ⟨.store10, i, v⟩ t)
    (hc : kernel.code[2250]? = some ins) (f : Fault) :
    eventTmpl Assumptions.all L g t ins.op ≠ .ub f := by
  have hpc : t.pc = 2250 := hat.1
  have h1533 : t.regs 1533 =
      some (Ref.Softmax.u32 (L.sharedBase + 212992 + g % L.block / 32 % 4 * 4)) :=
    hA .a1533 (by rw [hpc]; decide +kernel)
  have h0 := hl.room
  have h1 : L.sharedBase + 212992 + g % L.block / 32 % 4 * 4 < 2 ^ 32 := by omega
  rw [u32_lt h1] at h1533
  have := hl.align
  obtain ⟨w, hw, hby⟩ := tag4_ok (tab_at hat hi) (r := 1534) (by
    have h := shfl_tags
    simp only [Bool.and_eq_true] at h
    exact h.2)
  have hsv : storeValue 32 w = .ok w := storeValue_of_bytes hby
  rw [tmpl_store_shared hc c2250 rfl rfl rfl rfl rfl rfl rfl hat.2.1 h1533 h1 (by decide)
    (show (L.sharedBase + 212992 + g % L.block / 32 % 4 * 4) % (32 / 8) = 0 by omega) hw]
  simp only [DType.width, hsv]
  intro h; cases h

theorem safe_ldL (hl : SoftLaunch L)
    (hA : ∀ a ∈ SoftmaxVals.adAt t.pc, a.holds e L g t.regs)
    (hat : Ref.Softmax.AtD e L g R0 ⟨.ldL, i, v⟩ t)
    (hc : kernel.code[2252]? = some ins) (f : Fault) :
    eventTmpl Assumptions.all L g t ins.op ≠ .ub f := by
  have hpc : t.pc = 2252 := hat.1
  have h500 : t.regs 500 = some (Ref.Softmax.u32 (L.sharedBase + g % L.block % 4 * 4)) :=
    hA .a500 (by rw [hpc]; decide +kernel)
  have h0 := hl.room
  have h1 : L.sharedBase + g % L.block % 4 * 4 < 2 ^ 32 := by omega
  rw [u32_lt h1] at h500
  have := hl.align
  rw [tmpl_load_shared_vec (ds := [1542]) (off := 212992) hc c2252 rfl rfl rfl rfl rfl rfl rfl
    rfl h500 (by omega) (by decide)
    (show (L.sharedBase + g % L.block % 4 * 4 + 212992) % (32 / 8 * 1) = 0 by omega)]
  intro h; cases h

theorem safe_ldS (hl : SoftLaunch L) (hb : e.base = b32 0) (hx : Names L g v.base)
    (hat : Ref.Softmax.AtD e L g R0 ⟨.ldS, i, v⟩ t)
    (hc : kernel.code[1265]? = some ins) (f : Fault) :
    eventTmpl Assumptions.all L g t ins.op ≠ .ub f := by
  have h := hat.2.2.2.2.2.1.2.2.2.2 hb
  rw [offOf_names hx] at h
  exact tcLd_ok hl.block hc c1265 (by simp) (by omega) h f

theorem safe_ldO (hl : SoftLaunch L) (hb : e.base = b32 0) (hx : Names L g v.base)
    (hat : Ref.Softmax.AtD e L g R0 ⟨.ldO, i, v⟩ t)
    (hc : kernel.code[2260]? = some ins) (f : Fault) :
    eventTmpl Assumptions.all L g t ins.op ≠ .ub f := by
  have h := hat.2.2.2.2.2.1.2.2.2.2 hb
  rw [offOf_names hx] at h
  exact tcLd_ok hl.block hc c2260 (by simp) (by omega) h f

theorem safe_tmemSt (hl : SoftLaunch L) (hb : e.base = b32 0) (hx : Names L g v.base)
    (hi : Inv L t) (hat : Ref.Softmax.AtD e L g R0 ⟨.tmemSt, i, v⟩ t)
    (hc : kernel.code[1009]? = some ins) (f : Fault) :
    eventTmpl Assumptions.all L g t ins.op ≠ .ub f := by
  have h := hat.2.2.2.2.2.1.2.2.2.2 hb
  rw [offOf_names hx] at h
  exact tcSt_ok hl.block hc c1009 (by rw [List.length_map, List.length_range]; decide)
    (by omega) h (srcs4 (tab_at hat hi) st1009_tags) f

theorem safe_stO (hl : SoftLaunch L) (hb : e.base = b32 0) (hx : Names L g v.base)
    (hi : Inv L t) (hat : Ref.Softmax.AtD e L g R0 ⟨.stO, i, v⟩ t)
    (hc : kernel.code[2328]? = some ins) (f : Fault) :
    eventTmpl Assumptions.all L g t ins.op ≠ .ub f := by
  have h := hat.2.2.2.2.2.1.2.2.2.2 hb
  rw [offOf_names hx] at h
  exact tcSt_ok hl.block hc c2328 (by rw [List.length_map, List.length_range]; decide)
    (by omega) h (srcs4 (tab_at hat hi) st2328_tags) f

theorem safe_pre {j : Fin 64} (hi : Inv L t) (hat : Ref.Softmax.AtD e L g R0 ⟨.pre j, i, v⟩ t)
    (hc : kernel.code[680 + 2 * j.val]? = some ins) (f : Fault) :
    eventTmpl Assumptions.all L g t ins.op ≠ .ub f :=
  gld16_ok hc (pre_gld j) hat.2.1 (even_at hat hi _ (pre_even j)) f

theorem safe_nxt {j : Fin 64} (hi : Inv L t) (hat : Ref.Softmax.AtD e L g R0 ⟨.nxt j, i, v⟩ t)
    (hc : kernel.code[1124 + 2 * j.val]? = some ins) (f : Fault) :
    eventTmpl Assumptions.all L g t ins.op ≠ .ub f :=
  gld16_ok hc (nxt_gld j) hat.2.1 (even_at hat hi _ (nxt_even j)) f

theorem plain_site {pc : Nat} {op : Op} (hl : SoftLaunch L) (hc : kernel.code[pc]? = some ins)
    (hcode : kernel.code[pc]? = some ⟨none, op⟩) (hp : plainOk op = true) (f : Fault) :
    eventTmpl Assumptions.all L g t ins.op ≠ .ub f := by
  obtain rfl := Option.some.inj (hc.symm.trans hcode)
  exact plainOk_tmpl hl.block hp f

/-- **No site of the native softmax but the hand-off to the epilogue is undefined behaviour.**
The Tensor Memory sites need the broadcast word of the carry to name the warp's lane group; the
`o_done` poll needs the prologue's mbarrier word `%r623`; the scratch store and read and the
`p_ready` arrival need the address table of the softmax value machine. -/
theorem safe_site {d : Ref.Softmax.D} (hl : SoftLaunch L) (hb : e.base = b32 0)
    (hO : R0 623 = some (Ref.Softmax.u32 (L.sharedBase + 213312)))
    (hA : ∀ a ∈ SoftmaxVals.adAt t.pc, a.holds e L g t.regs)
    (hat : Ref.Softmax.AtD e L g R0 d t) (hi : Inv L t) (hs : d.site ≠ .epilogue)
    (hx : (d.site = .ldS ∨ d.site = .ldO ∨ d.site = .stO ∨ d.site = .tmemSt) →
      Names L g d.held.base)
    (hc : kernel.code[Ref.Softmax.Site.pc d.site]? = some ins) (f : Fault) :
    eventTmpl Assumptions.all L g t ins.op ≠ .ub f := by
  rcases d with ⟨s, i, v⟩
  have hT := tab_at hat hi
  have tags := shfl_tags
  simp only [Bool.and_eq_true] at tags
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨t1, t2⟩, t3⟩, t4⟩, t5⟩, t6⟩, t7⟩, t8⟩, t9⟩, -⟩ := tags
  cases s with
  | setMaxReg => exact plain_site hl hc c574 (by decide) f
  | bar0 => exact bar1_ok hc c575 f
  | pre j => exact safe_pre hi hat hc f
  | nxt j => exact safe_nxt hi hat hc f
  | waitS => exact safe_waitS hl hat hc f
  | shfl4 => exact shfl_site (by decide) (by decide) hl hT t1 hc c1261 f
  | ldS => exact safe_ldS hl hb (hx (.inl rfl)) hat hc f
  | waitLd => exact plain_site hl hc c1298 rfl f
  | shfl5 => exact shfl_site (by decide) (by decide) hl hT t2 hc c1838 f
  | shfl6 => exact shfl_site (by decide) (by decide) hl hT t3 hc c2234 f
  | waitO => exact safe_waitO hl hO hat hc f
  | bar22 => exact barN_ok hc c2241 f
  | shfl7 => exact shfl_site (by decide) (by decide) hl hT t4 hc c2242 f
  | shfl8 => exact shfl_site (by decide) (by decide) hl hT t5 hc c2244 f
  | shfl9 => exact shfl_site (by decide) (by decide) hl hT t6 hc c2246 f
  | shfl10 => exact shfl_site (by decide) (by decide) hl hT t7 hc c2248 f
  | store10 => exact safe_store10 hl hi hA hat hc f
  | bar23 => exact barN_ok hc c2251 f
  | ldL => exact safe_ldL hl hA hat hc f
  | shfl11 => exact shfl_site (by decide) (by decide) hl hT t8 hc c2253 f
  | shfl12 => exact shfl_site (by decide) (by decide) hl hT t9 hc c2255 f
  | ldO => exact safe_ldO hl hb (hx (.inr (.inl rfl))) hat hc f
  | waitLdO => exact plain_site hl hc c2261 rfl f
  | bar24 => exact barN_ok hc c2326 f
  | stO => exact safe_stO hl hb (hx (.inr (.inr (.inl rfl)))) hi hat hc f
  | waitStO => exact plain_site hl hc c2329 rfl f
  | bar20 => exact barN_ok hc c999 f
  | tmemSt => exact safe_tmemSt hl hb (hx (.inr (.inr (.inr rfl)))) hi hat hc f
  | tmemWait => exact plain_site hl hc c1010 rfl f
  | bar21 => exact barN_ok hc c1012 f
  | arrive => exact safe_arrive hl hA hat hc f
  | epilogue => exact absurd rfl hs

end
end PTX.Kernels.InklingRelDecode.Proof.Ref.SoftmaxStrict

end
end

/-! ## Ref.SoftmaxValsV5Sum -/

section

public section

/-! # The running sum over the softmax value machine (`Ref/SoftmaxValsV5Sum.lean`)

The running sum's facts `lF` (`Ref/SoftmaxVals.lean`): register 1915 holds the running sum at
every site of the loop, and register 1531 the round's row sum from its addition (pc 2235) to the
update of the running sum (pc 950). `sumStep` proves that they hold after every step of the value
machine `machine e L g R0`:

* the sites before the loop have none; the entry barrier and the last preload lead to the
  initialisation of pc 944 (`sum_zero_after_start`);
* the sites of the loop keep registers 1915 and 1531 (closed sets of pcs, `sumSite`);
* the three events that leave a round (`.shfl6`, `.shfl12`, `.waitStO`) reach the round's next
  event, or the barrier of pc 999 through the fused update of pc 950 (`crossTail`); the shuffle of
  pc 2234 adds the two halves of the row sum at pc 2235. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Ref.SoftmaxVals
open PTX PTX.V5 PTX.V5.Core PTX.EventFrame
open PTX.Kernels.InklingRelDecode.Proof.Softmax PTX.Kernels.InklingRelDecode.Proof.Softmax.Data
open PTX.Kernels.InklingRelDecode.Proof.Ref.Softmax (EvPost Plain writesOf insAt)

noncomputable section

variable {e : Entry} {L : Launch} {g : Nat} {R0 : Nat → Option Value}

/-- **The running sum's step** of a state: from a state with its facts, the stop of the
successor holds the successor's facts. -/
@[expose] def SumStep (e : Entry) (L : Launch) (g : Nat) (R0 : Nat → Option Value) (d : D) :
    Prop :=
  ∀ {t ev u d' t'} (ins : Instr), (machine e L g R0).AtD d t → SumAt d t.regs →
    kernel.code[(machine e L g R0).pc d]? = some ins →
    Fires ((machine e L g R0).pc d) (eventTmpl Assumptions.all L g t ins.op) ev (some u) →
    succ e L g d ev = some (some d') →
    Relation.ReflTransGen (Tau kernel Assumptions.all L g) u t' →
    (machine e L g R0).AtD d' t' → SumAt d' t'.regs

/-! ## Faults and words -/

private theorem rtg_fault {u t : TState} {f : Fault} (hu : u.fault = some f)
    (hr : Relation.ReflTransGen (Tau kernel Assumptions.all L g) u t) : t = u := by
  rcases Relation.ReflTransGen.cases_head hr with rfl | ⟨x, hx, -⟩
  · rfl
  · simp [Tau, out, hu] at hx

/-- The sites whose events change the running sum or the round's row sum. -/
@[expose] def sumB : Site → Bool
  | .shfl6 | .shfl12 | .waitStO | .bar0 | .pre _ => false
  | _ => true

/-- The running sum and the row sum do not change at the event of the other sites. -/
theorem record_lps {d : D} (ev : Event) (z : Site) (h : sumB d.c.site = true) :
    (record L d ev z).l = d.v.l ∧ (record L d ev z).ps = d.v.ps := by
  unfold record
  split <;> simp_all [sumB] <;> split <;> simp

/-! ## The sites of the loop -/

/-- **The running sum's step of a site whose successors keep the sums.** -/
theorem sum_frame {d : D} {ins : Instr} (ivs : List (Nat × Nat)) (keep : List Nat)
    (hcode : kernel.code[Ref.Softmax.Site.pc d.c.site]? = some ins)
    (hfr : ∀ t, Plain t → CallbackFrame (EvPost t (writesOf ins.op))
      (eventTmpl Assumptions.all L g t ins.op))
    (hc : Closed ivs keep = true) (h1 : okPc ivs (Ref.Softmax.Site.pc d.c.site + 1) = true)
    (hsub : ∀ ev d', succ e L g d ev = some (some d') →
      ∀ p ∈ lF d', p ∈ lF d ∧ p.1 ∈ keep ∧ p.1 ∉ writesOf ins.op) :
    SumStep e L g R0 d := by
  intro t ev u d' t' ins' hat hS hc' hf hn hr hat'
  obtain rfl : ins' = ins := Option.some.inj (hc'.symm.trans hcode)
  obtain ⟨⟨hpc, hs, ha, hft, -⟩, -⟩ := hat
  have hev : EvPost t (writesOf ins'.op) u := callbackFrame_fires (hfr t ⟨hs, ha, hft⟩) hf
  rcases hev with ⟨f, hfu⟩ | ⟨hupc, hus, hua, -, hreg⟩
  · obtain rfl := rtg_fault hfu hr
    have := (machine e L g R0).atD_fault hat'
    rw [hfu] at this
    cases this
  · intro p hp
    obtain ⟨hp1, hk, hw⟩ := hsub ev d' hn p hp
    have hok : okPc ivs u.pc = true := by
      rw [hupc, hpc]; exact h1
    rw [closed_run hc hok hus hua hr p.1 hk, hreg p.1 hw]
    exact hS p hp1

/-- The successors' sums are the site's, at registers the event does not write. -/
theorem sum_sub {d : D} {op : Op} (zs : List Site) (keep : List Nat)
    (hz : ∀ ev c', Control.next e L g d.c ev = some (some c') → c'.site ∈ zs)
    (hv : sumB d.c.site = true)
    (hF : ∀ v, ∀ z ∈ zs, ∀ x ∈ lFS z v, x ∈ lFS d.c.site v ∧ x.1 ∈ keep)
    (hw : keep.all (fun r => !(writesOf op).contains r) = true) :
    ∀ ev d', succ e L g d ev = some (some d') →
      ∀ p ∈ lF d', p ∈ lF d ∧ p.1 ∈ keep ∧ p.1 ∉ writesOf op := by
  intro ev d' hn p hp
  obtain ⟨c', hc, rfl⟩ := succ_inv hn
  have hzs := hz ev c' hc
  obtain ⟨hl, hps⟩ := record_lps (L := L) (d := d) ev c'.site hv
  have hvs : record L d ev c'.site = { d.v with l := d.v.l, ps := d.v.ps } ∨ True := .inr trivial
  clear hvs
  change p ∈ lFS c'.site (record L d ev c'.site) at hp
  have hp' : p ∈ lFS c'.site d.v := by
    have key : ∀ (s : Site) (v w : Vals), v.l = w.l → v.ps = w.ps → lFS s v = lFS s w := by
      intro s v w h1 h2
      cases s <;> simp [lFS, h1, h2]
    rwa [key c'.site _ d.v hl hps] at hp
  obtain ⟨h1, h2⟩ := hF d.v _ hzs p hp'
  refine ⟨h1, h2, fun hm => ?_⟩
  have := List.all_eq_true.mp hw _ h2
  simp only [Bool.not_eq_eq_eq_not, Bool.not_true] at this
  rw [List.contains_iff_mem.mpr hm] at this
  cases this

/-- **The running sum's step of a frame site** `s` with the successor sites `zs`. -/
theorem sum_site {d : D} {s : Site} (hs : d.c.site = s) (zs : List Site)
    (ivs : List (Nat × Nat)) (keep : List Nat)
    (hcode : (Ref.Softmax.slook (Ref.Softmax.Site.pc s)).isSome = true)
    (hev : evB (insAt (Ref.Softmax.Site.pc s)).op = true)
    (hc : Closed ivs keep = true)
    (h1 : okPc ivs (Ref.Softmax.Site.pc s + 1) = true)
    (hw : keep.all (fun r => !(writesOf (insAt (Ref.Softmax.Site.pc s)).op).contains r) = true)
    (hv : sumB s = true)
    (hz : ∀ ev c', Control.next e L g d.c ev = some (some c') → c'.site ∈ zs)
    (hF : ∀ v, ∀ z ∈ zs, ∀ x ∈ lFS z v, x ∈ lFS s v ∧ x.1 ∈ keep) :
    SumStep e L g R0 d := by
  subst hs
  exact sum_frame ivs keep (Ref.Softmax.code_at hcode) (fun t hp => ev_of hev hp) hc h1
    (sum_sub zs keep hz hv hF hw)

set_option hygiene false in
/-- The running sum's step of a frame site: the site, its successors, the closed pcs and the
kept registers. -/
macro "sum_frame" "(" s:term "," zs:term "," S:term "," K:term ")" : tactic => `(tactic| (
  apply sum_site (s := $s) (zs := $zs) (keep := $K) hs $S (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl
  · intro ev c' h
    simp only [Proof.Softmax.Control.next, hs] at h
    (try split at h) <;> first | (simp at h; done) |
      (simp only [Option.some.injEq] at h; subst h; (try split) <;>
        simp [Proof.Softmax.Control.advance, Proof.Softmax.Control.loopSite] <;>
        split_ifs <;> simp_all)
  · intro v z hz x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> simp_all [lFS, psB] <;>
      (rcases hx with rfl | rfl <;> simp)))

section Frames
variable {d : D}

theorem sum_waitS (hs : d.c.site = .waitS) : SumStep e L g R0 d := by
  sum_frame (.waitS, [.shfl4, .waitS], [(1258, 3)], [1915])

theorem sum_shfl4 (hs : d.c.site = .shfl4) : SumStep e L g R0 d := by
  sum_frame (.shfl4, [.ldS], [(1262, 3)], [1915])

theorem sum_ldS (hs : d.c.site = .ldS) : SumStep e L g R0 d := by
  sum_frame (.ldS, [.waitLd], [(1266, 32)], [1915])

theorem sum_waitLd (hs : d.c.site = .waitLd) : SumStep e L g R0 d := by
  sum_frame (.waitLd, [.shfl5], [(1299, 539)], [1915])

theorem sum_shfl5 (hs : d.c.site = .shfl5) : SumStep e L g R0 d := by
  sum_frame (.shfl5, [.shfl6], [(1839, 395)], [1915])

theorem sum_waitO (hs : d.c.site = .waitO) : SumStep e L g R0 d := by
  sum_frame (.waitO, [.bar22, .waitO], [(2240, 1)], [1915, 1531])

theorem sum_bar22 (hs : d.c.site = .bar22) : SumStep e L g R0 d := by
  sum_frame (.bar22, [.shfl7], [], [1915, 1531])

theorem sum_shfl7 (hs : d.c.site = .shfl7) : SumStep e L g R0 d := by
  sum_frame (.shfl7, [.shfl8], [(2243, 1)], [1915, 1531])

theorem sum_shfl8 (hs : d.c.site = .shfl8) : SumStep e L g R0 d := by
  sum_frame (.shfl8, [.shfl9], [(2245, 1)], [1915, 1531])

theorem sum_shfl9 (hs : d.c.site = .shfl9) : SumStep e L g R0 d := by
  sum_frame (.shfl9, [.shfl10], [(2247, 1)], [1915, 1531])

theorem sum_shfl10 (hs : d.c.site = .shfl10) : SumStep e L g R0 d := by
  sum_frame (.shfl10, [.store10], [(2249, 1)], [1915, 1531])

theorem sum_store10 (hs : d.c.site = .store10) : SumStep e L g R0 d := by
  sum_frame (.store10, [.bar23], [], [1915, 1531])

theorem sum_bar23 (hs : d.c.site = .bar23) : SumStep e L g R0 d := by
  sum_frame (.bar23, [.ldL], [], [1915, 1531])

theorem sum_ldL (hs : d.c.site = .ldL) : SumStep e L g R0 d := by
  sum_frame (.ldL, [.shfl11], [], [1915, 1531])

theorem sum_shfl11 (hs : d.c.site = .shfl11) : SumStep e L g R0 d := by
  sum_frame (.shfl11, [.shfl12], [(2254, 1)], [1915, 1531])

theorem sum_ldO (hs : d.c.site = .ldO) : SumStep e L g R0 d := by
  sum_frame (.ldO, [.waitLdO], [], [1915, 1531])

theorem sum_waitLdO (hs : d.c.site = .waitLdO) : SumStep e L g R0 d := by
  sum_frame (.waitLdO, [.bar24], [(2262, 64)], [1915, 1531])

theorem sum_bar24 (hs : d.c.site = .bar24) : SumStep e L g R0 d := by
  sum_frame (.bar24, [.stO], [(2327, 2)], [1915, 1531])

theorem sum_stO (hs : d.c.site = .stO) : SumStep e L g R0 d := by
  sum_frame (.stO, [.waitStO], [(2328, 1)], [1915, 1531])

theorem sum_bar20 (hs : d.c.site = .bar20) : SumStep e L g R0 d := by
  sum_frame (.bar20, [.tmemSt], [(1000, 10)], [1915])

theorem sum_tmemSt (hs : d.c.site = .tmemSt) : SumStep e L g R0 d := by
  sum_frame (.tmemSt, [.tmemWait], [(1009, 1)], [1915])

theorem sum_tmemWait (hs : d.c.site = .tmemWait) : SumStep e L g R0 d := by
  sum_frame (.tmemWait, [.bar21], [(1011, 1)], [1915])

theorem sum_bar21 (hs : d.c.site = .bar21) : SumStep e L g R0 d := by
  sum_frame (.bar21, [.arrive, .nxt 0, .waitS, .epilogue], [(1013, 244), (2560, 5)], [1915])

theorem sum_arrive (hs : d.c.site = .arrive) : SumStep e L g R0 d := by
  sum_frame (.arrive, [.nxt 0, .waitS, .epilogue], [(1013, 244), (2560, 5)], [1915])

end Frames

/-! ## The sites with no running sum after them -/

/-- A state whose successors hold no running-sum facts. -/
theorem sum_none {d : D} (h : ∀ ev c', Control.next e L g d.c ev = some (some c') →
    ∀ v, lFS c'.site v = []) : SumStep e L g R0 d := by
  intro t ev u d' t' ins _ _ _ _ hn _ _ p hp
  obtain ⟨c', hc, rfl⟩ := succ_inv hn
  change p ∈ lFS c'.site _ at hp
  rw [h ev c' hc] at hp
  cases hp

theorem sum_setMaxReg {d : D} (hs : d.c.site = .setMaxReg) : SumStep e L g R0 d :=
  sum_none fun ev c' h v => by
    simp only [Proof.Softmax.Control.next, hs, Option.some.injEq] at h
    subst h
    rfl

theorem sum_pre {d : D} {j : Fin 64} (hs : d.c.site = .pre j) (hj : j.val + 1 < 64) :
    SumStep e L g R0 d :=
  sum_none fun ev c' h v => by
    simp only [Proof.Softmax.Control.next, hs, hj, ↓reduceDIte, Option.some.injEq] at h
    subst h
    rfl

theorem sum_epilogue {d : D} (hs : d.c.site = .epilogue) : SumStep e L g R0 d := by
  intro t ev u d' t' ins _ _ _ _ hn
  obtain ⟨c', hnc, -⟩ := succ_inv hn
  simp [Proof.Softmax.Control.next, hs] at hnc

private theorem nxt_checks : ∀ j : Fin 64,
    (Ref.Softmax.slook (1124 + 2 * j.val)).isSome = true ∧
    evB (insAt (1124 + 2 * j.val)).op = true ∧ okPc nxtIvs (1124 + 2 * j.val + 1) = true ∧
    ([1915].all fun r => !(writesOf (insAt (1124 + 2 * j.val)).op).contains r) = true := by
  decide +kernel

private theorem nxt_closed : Closed nxtIvs [1915] = true := by decide +kernel
private theorem nxt63_closed : Closed [(1250, 7)] [1915] = true := by decide +kernel

theorem sum_nxt {d : D} {j : Fin 64} (hs : d.c.site = .nxt j) : SumStep e L g R0 d := by
  obtain ⟨h1, h2, h3, h5⟩ := nxt_checks j
  by_cases h : j.val + 1 < 64
  · apply sum_site (s := .nxt j) (zs := [.nxt ⟨j.val + 1, h⟩]) hs nxtIvs [1915] h1 h2
      nxt_closed h3 h5 rfl
    · intro ev c' hc
      simp only [Proof.Softmax.Control.next, hs, h, ↓reduceDIte, Option.some.injEq] at hc
      subst hc
      simp
    · intro v z hz x hx
      simp only [List.mem_singleton] at hz
      subst hz
      simp_all [lFS, psB]
  · obtain rfl : j = 63 := Fin.ext (by omega)
    apply sum_site (s := .nxt 63) (zs := [.waitS]) hs [(1250, 7)] [1915] h1 h2 nxt63_closed
      (by decide +kernel) h5 rfl
    · intro ev c' hc
      simp only [Proof.Softmax.Control.next, hs, h, ↓reduceDIte, Option.some.injEq] at hc
      subst hc
      simp
    · intro v z hz x hx
      simp only [List.mem_singleton] at hz
      subst hz
      simp_all [lFS, psB]

/-! ## The start of the loop: the sum is zero from pc 944 -/

/-- The running sum at a site of the loop after the entry barrier or the last preload. -/
private theorem sum_loop_zero {d : D} {ev : Event} {c' : Control.D} {t' : TState}
    (hl : loopB c'.site) (hr : (record L d ev c'.site).l = b32 0)
    (hpc : t'.pc = Ref.Softmax.Site.pc c'.site) (h0 : 944 < t'.pc → t'.regs 1915 = some (b32 0)) :
    SumAt ⟨c', record L d ev c'.site⟩ t'.regs := by
  intro p hp
  change p ∈ lFS c'.site _ at hp
  rcases hl with h | h | h <;> rw [h] at hp hpc hr <;>
    simp only [lFS, psB, Bool.false_eq_true, ↓reduceIte, List.mem_cons, List.not_mem_nil,
      or_false, List.not_mem_nil] at hp
  · subst hp
    rw [hr]
    exact h0 (by rw [hpc]; decide)
  · subst hp
    rw [hr]
    exact h0 (by rw [hpc]; decide)

theorem sum_bar0 {d : D} (hs : d.c.site = .bar0) : SumStep e L g R0 d := by
  intro t ev u d' t' ins hat _ hc hf hn hr hat'
  have hpc : t.pc = 575 := by rw [hat.1.1, hs]; rfl
  have hcode : kernel.code[Ref.Softmax.Site.pc d.c.site]? = some ⟨none, .barSync (.imm 1) false⟩ :=
    hs ▸ (by kernel_rfl : kernel.code[575]? = some ⟨none, .barSync (.imm 1) false⟩)
  obtain rfl := Option.some.inj (hc.symm.trans hcode)
  have hu : u = PTX.next t := Option.some.inj hf.2
  subst u
  obtain ⟨c', hnc, rfl⟩ := succ_inv hn
  have hpc' := (machine e L g R0).atD_pc hat'
  change t'.pc = Ref.Softmax.Site.pc c'.site at hpc'
  by_cases hl : loopB c'.site
  · have hrec : (record L d ev c'.site).l = b32 0 := by
      simp only [record, hs, hl, ↓reduceIte]
    refine sum_loop_zero hl hrec hpc' fun h944 => ?_
    exact sum_zero_after_start (u := PTX.next t) (.inl (by simp [PTX.next, hpc]))
      ⟨hat.1.2.1, hat.1.2.2.1, hat.1.2.2.2.1⟩ hr h944
  · intro p hp
    change p ∈ lFS c'.site _ at hp
    simp only [Proof.Softmax.Control.next, hs, Option.some.injEq] at hnc
    subst hnc
    revert hl hp
    simp only [Proof.Softmax.Control.loopSite, loopB]
    split_ifs <;> simp [lFS]

private theorem pre63_facts : (Ref.Softmax.slook 806).isSome = true ∧ evB (insAt 806).op = true ∧
    ∃ a, (insAt 806).op = .mem a ∧ Ref.Softmax.isLoad1 (.mem a) = true ∧ a.nc = false := by
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  have hm : (match (insAt 806).op with
      | .mem a => Ref.Softmax.isLoad1 (.mem a) && !a.nc
      | _ => false) = true := by decide +kernel
  revert hm
  cases (insAt 806).op with
  | mem a =>
    intro hm
    simp only [Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at hm
    exact ⟨a, rfl, hm.1, hm.2⟩
  | _ => intro hm; exact absurd hm (by simp)

theorem sum_pre63 {d : D} (hs : d.c.site = .pre 63) : SumStep e L g R0 d := by
  obtain ⟨hcode, hev, a, hop, hld, hnc⟩ := pre63_facts
  intro t ev u d' t' ins hat _ hc hf hn hr hat'
  have hpc0 : (machine e L g R0).pc d = 806 := by
    change Ref.Softmax.Site.pc d.c.site = _; rw [hs]; rfl
  rw [hpc0, Ref.Softmax.code_at hcode] at hc
  obtain rfl := (Option.some.inj hc).symm
  rw [hpc0] at hf
  obtain ⟨⟨hpc, hs0, ha0, hft, -⟩, -⟩ := hat
  have hpc' : t.pc = 806 := by rw [hpc, hs]; rfl
  obtain ⟨acc, bs, rfl⟩ := load_rd hld hnc (hop ▸ hf)
  have hev' : EvPost t (writesOf (insAt 806).op) u :=
    callbackFrame_fires (ev_of hev ⟨hs0, ha0, hft⟩) hf
  obtain ⟨c', hnc, rfl⟩ := succ_inv hn
  have hpcT := (machine e L g R0).atD_pc hat'
  change t'.pc = Ref.Softmax.Site.pc c'.site at hpcT
  simp only [Proof.Softmax.Control.next, hs, Option.some.injEq] at hnc
  subst hnc
  have hloop : loopB (Proof.Softmax.Control.loopSite e (g % L.block) d.c.i) := by
    simp only [loopB, Proof.Softmax.Control.loopSite]
    split_ifs <;> simp
  rcases hev' with ⟨f, hfu⟩ | ⟨hupc, hus, hua, hfu, -⟩
  · obtain rfl := rtg_fault hfu hr
    have := (machine e L g R0).atD_fault hat'
    rw [hfu] at this
    cases this
  refine sum_loop_zero hloop ?_ hpcT fun h944 =>
    sum_zero_after_start (.inr (by rw [hupc, hpc'])) ⟨hus, hua, hfu⟩ hr h944
  simp [record, hs, hloop]

/-! ## The fused update of the running sum (pc 950) and the row sum (pc 2235) -/

private theorem sum_float_rule {t : TState} {f : FloatInstr} (hpc : t.pc = 950 ∨ t.pc = 2235) :
    execLocalA Assumptions.all L g t (.float f) =
      ((Assumptions.idealArith.localRule L g t (.float f)).orElse fun _ =>
        Assumptions.approx.localRule L g t (.float f)).getD
        (execLocal L g t (.float f)) := by
  have hc : Assumptions.emuSites.contains t.pc = false ∧ t.pc ∉ Assumptions.lg2Sites ∧
      t.pc ∉ Assumptions.divFullSites ∧ t.pc ∉ Assumptions.negSites := by
    rcases hpc with h | h <;> rw [h] <;> decide
  obtain ⟨hseg, n1, n2, n3⟩ := hc
  rw [execLocalA_noSegment (Ref.Softmax.segFree_all hseg)]
  have r1 : (Assumptions.swExp2 kernel).localRule L g t (.float f) = none := rfl
  have r2 : Assumptions.commitOrder.localRule L g t (.float f) = none := rfl
  have r3 : Assumptions.pollAgree.localRule L g t (.float f) = none := rfl
  have r4 : Assumptions.setMaxNRegSync.localRule L g t (.float f) = none := rfl
  have r5 : Assumptions.inputReadOnly.localRule L g t (.float f) = none := rfl
  cases h1 : Assumptions.idealArith.localRule L g t (.float f) <;>
    cases h2 : Assumptions.approx.localRule L g t (.float f) <;>
    simp [execLocalRule, Assumptions.all, List.findSome?, h1, h2, r1, r2, r3, r4, r5,
      Assumptions.lg2Exact, Assumptions.divFullExact, Assumptions.negExact,
      Assumptions.bf16Exact, n1, n2, n3]

private abbrev addInstr : FloatInstr :=
  { Ref.Vals.addI false with dsts := [some 1531], srcs := [.reg 1529, .reg 1530] }

private theorem add_code : kernel.code[2235]? = some ⟨none, .float addInstr⟩ := by kernel_rfl

private theorem add_exec {t : TState} {a b : Value} (hpc : t.pc = 2235)
    (ha : t.regs 1529 = some a) (hb : t.regs 1530 = some b) :
    execLocalA Assumptions.all L g t (.float addInstr) =
      (Ref.Vals.floatE (Ref.Vals.addI false) [a, b]).map
        fun v => PTX.next (setReg t 1531 v) := by
  let ideal := Ref.Vals.idealVal (Ref.Vals.addI false) [a, b]
  have hf : Assumption.execIdealFloat L g t (.float addInstr) =
      ideal.map (Except.map fun v => PTX.next (setReg t 1531 v)) := by
    unfold ideal Assumption.execIdealFloat Ref.Vals.idealVal
    simp only [Assumption.readERealOpnd, readReg, ha, hb, Except.pure, pure,
      V5.Step.bindRead_map, Option.map_map]
    rfl
  rw [sum_float_rule (.inr hpc)]
  have hform : Assumption.FloatForm.ofOp (.float addInstr) = some (.add .f32) := rfl
  have happrox : Assumptions.approx.localRule L g t (.float addInstr) = none := rfl
  unfold Ref.Vals.floatE
  cases hr : ideal with
  | some r =>
    rw [hr] at hf
    change Ref.Vals.idealVal _ [a, b] = some r at hr
    simp [Assumptions.idealArith, Assumption.idealReal, hform, hf, hr]
  | none =>
    rw [hr] at hf
    change Ref.Vals.idealVal _ [a, b] = none at hr
    simp [Assumptions.idealArith, Assumption.idealReal, hform, hf, hr, happrox]
    rw [V5.Cert.execLocal_float rfl]
    simp [execFloat, addInstr, Ref.Vals.addI, Ref.Vals.ty1, Ref.Vals.coreFloat, boolCombine,
      readValue, readReg, ha, hb, FloatFmt.bytes, pure, Except.pure, bind, Except.bind]
    cases classify .f32 (floatLane ⟨.f32, 1⟩ a 0) <;>
      cases classify .f32 (floatLane ⟨.f32, 1⟩ b 0) <;> rfl

private abbrev fmaInstr : FloatInstr :=
  { Ref.Vals.fmaI .rn false with dsts := [some 1915], srcs := [.reg 1915, .reg 507, .reg 1531] }

private theorem fma_code : kernel.code[950]? = some ⟨none, .float fmaInstr⟩ := by kernel_rfl

private theorem fma_exec {t : TState} {a b c : Value} (hpc : t.pc = 950)
    (ha : t.regs 1915 = some a) (hb : t.regs 507 = some b) (hc : t.regs 1531 = some c) :
    execLocalA Assumptions.all L g t (.float fmaInstr) =
      (Ref.Vals.floatE (Ref.Vals.fmaI .rn false) [a, b, c]).map
        fun v => PTX.next (setReg t 1915 v) := by
  let ideal := Ref.Vals.idealVal (Ref.Vals.fmaI .rn false) [a, b, c]
  have hf : Assumption.execIdealFloat L g t (.float fmaInstr) =
      ideal.map (Except.map fun v => PTX.next (setReg t 1915 v)) := by
    unfold ideal Assumption.execIdealFloat Ref.Vals.idealVal
    simp only [Assumption.readERealOpnd, readReg, ha, hb, hc, Except.pure, pure,
      V5.Step.bindRead_map, Option.map_map]
    rfl
  rw [sum_float_rule (.inl hpc)]
  have hform : Assumption.FloatForm.ofOp (.float fmaInstr) = some (.fma .f32) := rfl
  have happrox : Assumptions.approx.localRule L g t (.float fmaInstr) = none := rfl
  unfold Ref.Vals.floatE
  cases hr : ideal with
  | some r =>
    rw [hr] at hf
    change Ref.Vals.idealVal _ [a, b, c] = some r at hr
    simp [Assumptions.idealArith, Assumption.idealReal, hform, hf, hr]
  | none =>
    rw [hr] at hf
    change Ref.Vals.idealVal _ [a, b, c] = none at hr
    simp [Assumptions.idealArith, Assumption.idealReal, hform, hf, hr, happrox]
    rw [V5.Cert.execLocal_float rfl]
    simp [execFloat, fmaInstr, Ref.Vals.fmaI, Ref.Vals.ty1, Ref.Vals.coreFloat, boolCombine,
      readValue, readReg, ha, hb, hc, FloatFmt.bytes, pure, Except.pure, bind, Except.bind]
    cases classify .f32 (floatLane ⟨.f32, 1⟩ a 0) with
    | error e => rfl
    | ok x =>
      cases classify .f32 (floatLane ⟨.f32, 1⟩ b 0) with
      | error e => rfl
      | ok y =>
        cases classify .f32 (floatLane ⟨.f32, 1⟩ c 0) with
        | error e => rfl
        | ok z =>
          dsimp only
          rw [show fmaInstr.lane [x, y, z] = (Ref.Vals.fmaI .rn false).lane [x, y, z] from rfl]
          cases (Ref.Vals.fmaI .rn false).lane [x, y, z] with
          | none => rfl
          | some o => cases o <;> rfl

/-- A local step of an unguarded local instruction is its outcome. -/
private theorem tau_local {s x : TState} {op : Op}
    (hc : kernel.code[s.pc]? = some ⟨none, op⟩) (hl : op.isLocal = true) (hf : s.fault = none)
    (ht : Tau kernel Assumptions.all L g s x) :
    execLocalA Assumptions.all L g s op = .ok x := by
  unfold Tau out at ht
  simp only [hf, hc, guardHolds, pure, Except.pure, hl, ↓reduceIte] at ht
  cases he : execLocalA Assumptions.all L g s op with
  | error f => rw [he] at ht; cases ht
  | ok y => rw [he] at ht; exact congrArg _ (Out.tau.inj ht)

private theorem ok_of_map {r : Exec Value} {f : Value → TState} {x : TState}
    (h : r.map f = .ok x) : ∃ v, r = .ok v ∧ x = f v := by
  cases r with
  | error e => cases h
  | ok v => exact ⟨v, rfl, (Except.ok.inj h).symm⟩

private theorem upd_tail : ClosedX [(951, 48)] [999] [] [1915] = true := by decide +kernel

/-- **The run from a round's last event**: to the round's next event at `zpc`, keeping the
sums, or to the barrier of pc 999 through the fused update of pc 950. -/
theorem crossTail {ivs : List (Nat × Nat)} {zpc : Nat} {u t' : TState} {l a p : Value}
    (hc : ClosedX ivs [zpc] [950] [1915, 507, 1531] = true)
    (hz : inIvs ivs 999 = false ∧ 999 < zpc)
    (hin : inIvs ivs u.pc = true) (hp : PlainS u)
    (h1 : u.regs 1915 = some l) (h2 : u.regs 507 = some a) (h3 : u.regs 1531 = some p)
    (hr : Relation.ReflTransGen (Tau kernel Assumptions.all L g) u t') :
    (t'.pc = zpc → t'.regs 1915 = some l ∧ t'.regs 1531 = some p) ∧
      (t'.pc = 999 → t'.regs 1915 = some (Lib.lStep l a p)) := by
  rcases closedX_run hc (by simp [hin]) hp hr with ⟨hin', hk⟩ | ⟨s1, hr1, hx1, hp1, hk1⟩
  · refine ⟨fun _ => ⟨(hk 1915 (by simp)).trans h1, (hk 1531 (by simp)).trans h3⟩,
      fun h999 => ?_⟩
    rw [h999, hz.1] at hin'
    simp at hin'
    omega
  have hs1 : s1.pc = 950 := by simpa using hx1
  rcases Relation.ReflTransGen.cases_head hr1 with rfl | ⟨x, hx, hrx⟩
  · exact ⟨fun h => by omega, fun h => by omega⟩
  have hex := tau_local (hs1 ▸ fma_code) rfl hp1.2.2 hx
  rw [fma_exec hs1 ((hk1 1915 (by simp)).trans h1) ((hk1 507 (by simp)).trans h2)
    ((hk1 1531 (by simp)).trans h3)] at hex
  obtain ⟨v, hv, rfl⟩ := ok_of_map hex
  have hl : Lib.lStep l a p = v := by
    simp only [Lib.lStep, hv, Ref.Vals.okVal]
  have hnx : (PTX.next (setReg s1 1915 v)).pc = 951 := by
    simp [PTX.next, setReg, hs1]
  rcases closedX_run (s := PTX.next (setReg s1 1915 v)) upd_tail (by rw [hnx]; decide)
    ⟨hp1.1, hp1.2.1, hp1.2.2⟩ hrx with ⟨hin', hk⟩ | ⟨_, _, hx2, _⟩
  · refine ⟨fun h => ?_, fun _ => ?_⟩
    · rw [h] at hin'
      simp [inIvs] at hin'
      omega
    · rw [hk 1915 (by simp), ← hl]
      simp [PTX.next, setReg]
  · simp at hx2

/-- The successor's sums after an event that leaves the round. -/
private theorem cross_succ {d : D} {ev : Event} {c' : Control.D} {t' : TState} {zs : Site}
    {q : Value} (hzs : Ref.Softmax.Site.pc zs ≠ 999) (hps : psB zs = true)
    (hz : c'.site = .bar20 ∨ c'.site = zs)
    (hrec : (c'.site = .bar20 →
        (record L d ev c'.site).l = Lib.lStep d.v.l (Lib.alphaVal (scaleW L) d.v.m d.v.mx 507) q) ∧
      (c'.site ≠ .bar20 → (record L d ev c'.site).l = d.v.l ∧ (record L d ev c'.site).ps = q))
    (hpc : t'.pc = Ref.Softmax.Site.pc c'.site)
    (hT : (t'.pc = Ref.Softmax.Site.pc zs → t'.regs 1915 = some d.v.l ∧ t'.regs 1531 = some q) ∧
      (t'.pc = 999 → t'.regs 1915 =
        some (Lib.lStep d.v.l (Lib.alphaVal (scaleW L) d.v.m d.v.mx 507) q))) :
    SumAt ⟨c', record L d ev c'.site⟩ t'.regs := by
  intro x hx
  change x ∈ lFS c'.site _ at hx
  rcases hz with h | h
  · have hr1 := hrec.1 h
    rw [h] at hx hpc hr1
    simp only [lFS, psB, Bool.false_eq_true, ↓reduceIte, List.mem_cons, List.not_mem_nil,
      or_false] at hx
    subst hx
    rw [hr1]
    exact hT.2 hpc
  · have hne : c'.site ≠ .bar20 := by
      intro hb
      rw [hb] at h
      subst h
      exact hzs rfl
    obtain ⟨hl, hq⟩ := hrec.2 hne
    rw [h] at hx hpc hl hq
    have hx' : x ∈ [(1915, d.v.l), (1531, q)] := by
      rw [← hl, ← hq]
      cases zs <;> simp_all [lFS]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx'
    rcases hx' with rfl | rfl
    · exact (hT.1 hpc).1
    · exact (hT.1 hpc).2

/-- The running sum and the factor at a site of the round. -/
private theorem round_regs {d : D} {t : TState} (hat : (machine e L g R0).AtD d t)
    (hS : SumAt d t.regs) (hs : d.c.site = .shfl6 ∨ d.c.site = .shfl12 ∨ d.c.site = .waitStO) :
    t.regs 1915 = some d.v.l ∧
      t.regs 507 = some (Lib.alphaVal (scaleW L) d.v.m d.v.mx 507) ∧
      (d.c.site ≠ .shfl6 → t.regs 1531 = some d.v.ps) := by
  have hD := hat.2
  refine ⟨hS (1915, d.v.l) ?_, hD (507, Lib.alphaVal (scaleW L) d.v.m d.v.mx 507) ?_,
    fun h => hS (1531, d.v.ps) ?_⟩
  · change _ ∈ lFS d.c.site d.v
    rcases hs with h | h | h <;> rw [h] <;> simp [lFS]
  · change _ ∈ dFS L d.c.site d.v
    rcases hs with h | h | h <;> rw [h] <;> simp [dFS, inRound, alphaFacts]
  · change _ ∈ lFS d.c.site d.v
    rcases hs with h' | h' | h'
    · exact absurd h' h
    all_goals rw [h']; simp [lFS, psB]

/-- **The running sum's step of the shuffle of pc 2255 and the wait of pc 2329.** -/
theorem sum_cross {d : D} {s zs : Site} (hs : d.c.site = s) (hs' : s = .shfl12 ∨ s = .waitStO)
    (ivs : List (Nat × Nat))
    (hcode : (Ref.Softmax.slook (Ref.Softmax.Site.pc s)).isSome = true)
    (hev : evB (insAt (Ref.Softmax.Site.pc s)).op = true)
    (hc : ClosedX ivs [Ref.Softmax.Site.pc zs] [950] [1915, 507, 1531] = true)
    (hz9 : inIvs ivs 999 = false ∧ 999 < Ref.Softmax.Site.pc zs)
    (h1 : inIvs ivs (Ref.Softmax.Site.pc s + 1) = true)
    (hw : ([1915, 507, 1531].all
      fun r => !(writesOf (insAt (Ref.Softmax.Site.pc s)).op).contains r) = true)
    (hps : psB zs = true)
    (hz : ∀ ev c', Control.next e L g d.c ev = some (some c') → c'.site = .bar20 ∨ c'.site = zs) :
    SumStep e L g R0 d := by
  intro t ev u d' t' ins hat hS hc' hf hn hr hat'
  have hpc0 : (machine e L g R0).pc d = Ref.Softmax.Site.pc s := by
    change Ref.Softmax.Site.pc d.c.site = _; rw [hs]
  rw [hpc0, Ref.Softmax.code_at hcode] at hc'
  obtain rfl := (Option.some.inj hc').symm
  rw [hpc0] at hf
  obtain ⟨hl, ha, hp⟩ := round_regs hat hS (by rcases hs' with h | h <;> rw [hs, h] <;> simp)
  have hp' := hp (by rcases hs' with h | h <;> rw [hs, h] <;> decide)
  obtain ⟨⟨hpc, hs0, ha0, hft, -⟩, -⟩ := hat
  have hev' : EvPost t (writesOf (insAt (Ref.Softmax.Site.pc s)).op) u :=
    callbackFrame_fires (ev_of hev ⟨hs0, ha0, hft⟩) hf
  rcases hev' with ⟨f, hfu⟩ | ⟨hupc, hus, hua, hfu, hreg⟩
  · obtain rfl := rtg_fault hfu hr
    have := (machine e L g R0).atD_fault hat'
    rw [hfu] at this
    cases this
  have hkeep : ∀ r ∈ [1915, 507, 1531], u.regs r = t.regs r :=
    fun r hr => hreg r (by have := List.all_eq_true.mp hw r hr; simpa using this)
  have hT := crossTail hc hz9 (by rw [hupc, hpc, hs]; exact h1) ⟨hus, hua, hfu⟩
    ((hkeep 1915 (by simp)).trans hl) ((hkeep 507 (by simp)).trans ha)
    ((hkeep 1531 (by simp)).trans hp') hr
  obtain ⟨c', hnc, rfl⟩ := succ_inv hn
  have hpcT := (machine e L g R0).atD_pc hat'
  change t'.pc = Ref.Softmax.Site.pc c'.site at hpcT
  refine cross_succ (zs := zs) (q := d.v.ps) (by omega) hps (hz ev c' hnc) ?_ hpcT hT
  constructor <;> intro hb <;> rcases hs' with h | h <;> rw [h] at hs <;>
    simp [record, hs, hb]

theorem sum_shfl12 {d : D} (hs : d.c.site = .shfl12) : SumStep e L g R0 d := by
  refine sum_cross (zs := .ldO) hs (.inl rfl) [(2256, 4), (949, 1)] (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) rfl ?_
  intro ev c' h
  simp only [Proof.Softmax.Control.next, hs] at h
  split at h
  · simp only [Option.some.injEq] at h
    subst h
    split <;> simp
  · cases h

theorem sum_waitStO {d : D} (hs : d.c.site = .waitStO) : SumStep e L g R0 d := by
  refine sum_cross (zs := .waitO) hs (.inr rfl) [(2330, 1), (949, 1)] (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) rfl ?_
  intro ev c' h
  simp only [Proof.Softmax.Control.next, hs, Option.some.injEq] at h
  subst h
  simp

/-! ## The shuffle of the row sums (pc 2234) -/

private abbrev sumShuffle : WarpInstr :=
  ⟨.shfl .bfly, some (.int .b 32), [some 1530], [.reg 1529, .imm 16, .imm 31], some (.imm (-1))⟩

private theorem sumShuffle_code : kernel.code[2234]? = some ⟨none, .warp sumShuffle⟩ := by
  kernel_rfl

private theorem fires_sumShuffle {t u : TState} {ev : Event}
    (hf : Fires 2234 (eventTmpl Assumptions.all L g t (.warp sumShuffle)) ev (some u)) :
    ∃ a b c v ok, t.regs 1529 = some a ∧ ev = ⟨2234, .shfl .bfly a b c v ok⟩ ∧
      u = PTX.next (setReg t 1530 v) := by
  change Fires 2234 (shflTmpl L g t .bfly 1530 none (.reg 1529) (.imm 16)
    (.imm 31) (.imm (-1))) ev (some u) at hf
  unfold shflTmpl at hf
  simp only [readValue] at hf
  split at hf
  · rename_i m a b c _ hr _ _
    split_ifs at hf
    · obtain ⟨v, ok, rfl, hu⟩ := hf
      have ha : t.regs 1529 = some a := by
        cases h : t.regs 1529 with
        | none => simp [readReg, h, throw, throwThe, MonadExceptOf.throw] at hr
        | some a' =>
          have av : a' = a := by simpa [readReg, h, pure, Except.pure] using hr
          exact congrArg some av
      exact ⟨a, b.toNat, c.toNat, v, ok, ha, rfl, Option.some.inj hu⟩
    all_goals simp [Fires] at hf
  all_goals simp [Fires] at hf

private theorem shfl6_tail :
    ClosedX [(2236, 3), (949, 1)] [2239] [950] [1915, 507, 1531] = true := by
  decide +kernel

/-- **The running sum's step of the shuffle of pc 2234**: the row sum is added at pc 2235. -/
theorem sum_shfl6 {d : D} (hs : d.c.site = .shfl6) : SumStep e L g R0 d := by
  intro t ev u d' t' ins hat hS hc hf hn hr hat'
  have hpc0 : (machine e L g R0).pc d = 2234 := by
    change Ref.Softmax.Site.pc d.c.site = _; rw [hs]; rfl
  rw [hpc0] at hc hf
  obtain rfl := Option.some.inj (hc.symm.trans sumShuffle_code)
  obtain ⟨sent, b, c, recv, ok, hsend, rfl, rfl⟩ := fires_sumShuffle hf
  obtain ⟨hl, ha, -⟩ := round_regs hat hS (.inl hs)
  have htpc : t.pc = 2234 := by rw [(machine e L g R0).atD_pc hat, hpc0]
  obtain ⟨⟨-, hs0, ha0, hft, -⟩, -⟩ := hat
  obtain ⟨c', hnc, rfl⟩ := succ_inv hn
  have hpcT := (machine e L g R0).atD_pc hat'
  change t'.pc = Ref.Softmax.Site.pc c'.site at hpcT
  have hz : c'.site = .bar20 ∨ c'.site = .waitO := by
    simp only [Proof.Softmax.Control.next, hs, Option.some.injEq] at hnc
    subst hnc
    split <;> simp
  have hrec : (c'.site = .bar20 → (record L d ⟨2234, .shfl .bfly sent b c recv ok⟩ c'.site).l =
        Lib.lStep d.v.l (Lib.alphaVal (scaleW L) d.v.m d.v.mx 507) (Lib.psWord sent recv)) ∧
      (c'.site ≠ .bar20 → (record L d ⟨2234, .shfl .bfly sent b c recv ok⟩ c'.site).l = d.v.l ∧
        (record L d ⟨2234, .shfl .bfly sent b c recv ok⟩ c'.site).ps = Lib.psWord sent recv) := by
    constructor <;> intro hb <;> simp [record, hs, hb, psOf]
  have hupc : (PTX.next (setReg t 1530 recv)).pc = 2235 := by simp [PTX.next, setReg, htpc]
  rcases Relation.ReflTransGen.cases_head hr with rfl | ⟨x, hx, hrx⟩
  · exfalso
    rw [hupc] at hpcT
    rcases hz with h | h <;> rw [h] at hpcT <;> exact absurd hpcT (by decide)
  have hex := tau_local (s := PTX.next (setReg t 1530 recv)) (hupc ▸ add_code) rfl
    (by simp [PTX.next, setReg, hft]) hx
  rw [add_exec (b := recv) hupc (by simpa [PTX.next, setReg] using hsend)
    (by simp [PTX.next, setReg])] at hex
  obtain ⟨v, hv, rfl⟩ := ok_of_map hex
  have hps : Lib.psWord sent recv = v := by
    simp only [Lib.psWord, hv, Ref.Vals.okVal]
  have hT := crossTail (u := PTX.next (setReg (PTX.next (setReg t 1530 recv)) 1531 v))
    (l := d.v.l) (a := Lib.alphaVal (scaleW L) d.v.m d.v.mx 507) (p := Lib.psWord sent recv)
    shfl6_tail (by decide +kernel) (by simp [PTX.next, setReg, htpc, inIvs]) ⟨hs0, ha0, hft⟩
    (by simpa [PTX.next, setReg] using hl) (by simpa [PTX.next, setReg] using ha)
    (by simp [PTX.next, setReg, hps]) hrx
  exact cross_succ (zs := .waitO) (by decide) rfl hz hrec hpcT hT

/-! ## Steps -/

/-- **The running sum's step of every state.** -/
theorem sumStep (d : D) : SumStep e L g R0 d := by
  obtain ⟨⟨s, i, h⟩, v⟩ := d
  cases s with
  | setMaxReg => exact @sum_setMaxReg e L g R0 _ rfl
  | bar0 => exact @sum_bar0 e L g R0 _ rfl
  | pre j =>
    rcases Nat.lt_or_ge (j.val + 1) 64 with hj | hj
    · exact @sum_pre e L g R0 _ _ rfl hj
    · obtain rfl : j = 63 := Fin.ext (by omega)
      exact @sum_pre63 e L g R0 _ rfl
  | nxt j => exact @sum_nxt e L g R0 _ _ rfl
  | waitS => exact @sum_waitS e L g R0 _ rfl
  | shfl4 => exact @sum_shfl4 e L g R0 _ rfl
  | ldS => exact @sum_ldS e L g R0 _ rfl
  | waitLd => exact @sum_waitLd e L g R0 _ rfl
  | shfl5 => exact @sum_shfl5 e L g R0 _ rfl
  | shfl6 => exact @sum_shfl6 e L g R0 _ rfl
  | waitO => exact @sum_waitO e L g R0 _ rfl
  | bar22 => exact @sum_bar22 e L g R0 _ rfl
  | shfl7 => exact @sum_shfl7 e L g R0 _ rfl
  | shfl8 => exact @sum_shfl8 e L g R0 _ rfl
  | shfl9 => exact @sum_shfl9 e L g R0 _ rfl
  | shfl10 => exact @sum_shfl10 e L g R0 _ rfl
  | store10 => exact @sum_store10 e L g R0 _ rfl
  | bar23 => exact @sum_bar23 e L g R0 _ rfl
  | ldL => exact @sum_ldL e L g R0 _ rfl
  | shfl11 => exact @sum_shfl11 e L g R0 _ rfl
  | shfl12 => exact @sum_shfl12 e L g R0 _ rfl
  | ldO => exact @sum_ldO e L g R0 _ rfl
  | waitLdO => exact @sum_waitLdO e L g R0 _ rfl
  | bar24 => exact @sum_bar24 e L g R0 _ rfl
  | stO => exact @sum_stO e L g R0 _ rfl
  | waitStO => exact @sum_waitStO e L g R0 _ rfl
  | bar20 => exact @sum_bar20 e L g R0 _ rfl
  | tmemSt => exact @sum_tmemSt e L g R0 _ rfl
  | tmemWait => exact @sum_tmemWait e L g R0 _ rfl
  | bar21 => exact @sum_bar21 e L g R0 _ rfl
  | arrive => exact @sum_arrive e L g R0 _ rfl
  | epilogue => exact @sum_epilogue e L g R0 _ rfl

end
end PTX.Kernels.InklingRelDecode.Proof.Ref.SoftmaxVals

end
end

/-! ## Ref.SoftmaxValsV5AdrRun -/

section

public section

/-! # The address table's runs (`Ref/SoftmaxValsV5AdrRun.lean`)

Every local run of the softmax code keeps the address table (`ad_run`), from the writers of
`Ref/SoftmaxValsV5Adr.lean` and `Ref/SoftmaxValsV5AdrBias.lean`; `adrStep` proves that the facts
`AdrAt` hold after every step of the value machine. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Ref.SoftmaxVals
open PTX PTX.V5 PTX.V5.Core PTX.V5.Cert PTX.EventFrame
open PTX.Kernels.InklingRelDecode.Proof.Softmax PTX.Kernels.InklingRelDecode.Proof.Softmax.Data
open PTX.Kernels.InklingRelDecode.Proof.Ref.Softmax (EvPost writesOf insAt hooks u32 slook
  spath reduceSPath)

noncomputable section

variable {e : Entry} {L : Launch} {g : Nat} {R0 : Nat → Option Value}

theorem adW_slook : adW.all (fun p => (slook p).isSome) = true := by decide +kernel

theorem adWr_all {p : Nat} (h : adW.contains p = true) :
    AdWr e L g p ∧ (slook p).isSome = true := by
  refine ⟨?_, List.all_eq_true.mp adW_slook p (List.contains_iff_mem.mp h)⟩
  simp only [adW, List.contains_eq_mem, List.mem_append, decide_eq_true_eq, List.mem_map,
    List.mem_range] at h
  rcases h with ((h | h) | ⟨j, hj, rfl⟩) | ⟨j, hj, rfl⟩
  · simp only [adW0, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl
    exacts [ad577, ad587, ad808, ad809, ad810, ad811, ad946, ad1048, ad1053, ad1251, ad1252,
      ad1253, ad1254, ad1011]
  · simp only [biasW, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [ad576, ad578, ad579, ad580, ad581, ad582, ad583, ad588, ad593, ad594, ad595, ad596,
      ad597, ad598, ad602, ad603, ad604, ad605, ad606, ad607, ad608, ad610, ad943, ad1047,
      ad1057]
  · rcases Nat.eq_zero_or_pos j with rfl | hp
    · exact ad615
    · exact adPre hp hj
  · rcases Nat.eq_zero_or_pos j with rfl | hp
    · exact ad1058
    · exact adNxt hp hj

theorem first_fresh' : [610].all (fun r => !Ref.Softmax.softmaxWrites.contains r) = true := by
  decide +kernel

theorem first_fresh : 610 ∉ Ref.Softmax.softmaxWrites := by
  intro hm
  have := List.all_eq_true.mp first_fresh' 610 (by simp)
  simp only [Bool.not_eq_eq_eq_not, Bool.not_true] at this
  rw [List.contains_iff_mem.mpr hm] at this
  cases this

/-- **The table at the hand-off** (pc 574). -/
theorem adr_entry {t : TState} (hbase : AA.base.holds e L g t.regs)
    (h610 : t.regs 610 = some e.firstWord) (hfb : (Control.bitsOf e.firstWord).isSome)
    (h527 : t.regs 527 = some (b32 e.stride)) (h2019 : t.regs 2019 = some (b64 e.rel))
    (h485 : t.regs 485 = some (b32 e.biasOffset)) (h490 : t.regs 490 = some (b32 e.head))
    (h532 : t.regs 532 = some (b32 e.splits)) (h1912 : ∃ x, t.regs 1912 = some (u32 x)) :
    AdrAt e L g ({} : D) t.regs := by
  intro a ha
  simp only [show Ref.Softmax.Site.pc ({} : D).c.site = 574 from rfl,
    show adAt 574 = [.base, .inp, .u1912] by decide +kernel, List.mem_cons,
    List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl
  · exact hbase
  · exact ⟨h610, hfb, h527, h2019, h485, h490, h532⟩
  · exact h1912

/-- **One local step of the softmax code keeps the table.** -/
theorem ad_tau {s s' : TState} (hp : okPc bkIvs s.pc = true) (hP : PlainS s)
    (hT : AdT e L g s) (ht : Tau kernel Assumptions.all L g s s') :
    okPc bkIvs s'.pc = true ∧ PlainS s' ∧ AdT e L g s' := by
  obtain ⟨hs, ha, hf⟩ := hP
  have ht0 := ht
  unfold Tau out at ht
  cases hcode : kernel.code[s.pc]? with
  | none => simp [hf, hcode] at ht
  | some ins =>
  have hin : inIvs bkIvs s.pc = true := by
    simp only [okPc, Bool.or_eq_true] at hp
    rcases hp with hp | hp
    · exact hp
    · exfalso
      simp only [evAt, hcode, Bool.and_eq_true, Option.isNone_iff_eq_none,
        Bool.not_eq_eq_eq_not, Bool.not_true] at hp
      simp [hf, hcode, hp.1, guardHolds, pure, Except.pure, hp.2] at ht
  have hk := ad_at hin hcode
  by_cases hw : adW.contains s.pc = true
  · simp only [adIns, hw, ↓reduceIte, Bool.and_eq_true, Option.isNone_iff_eq_none,
      Bool.not_eq_eq_eq_not, Bool.not_true] at hk
    obtain ⟨⟨⟨⟨⟨hg, hl⟩, hhk⟩, hemu⟩, hop⟩, hnx⟩ := hk
    obtain ⟨hW, hsl⟩ := adWr_all hw
    have hins : insAt s.pc = ins :=
      Option.some.inj ((Ref.Softmax.code_at hsl).symm.trans hcode)
    obtain ⟨h1, h2, h3⟩ := adWr_tau hW rfl ⟨hs, ha, hf⟩ hT hsl (hins ▸ hg) (hins ▸ hl)
      (by rw [Option.isNone_iff_eq_none]; exact hhk) hemu (hins ▸ hop) ht0
    exact ⟨h1 ▸ hnx, h2, h3⟩
  simp only [adIns, hw, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Bool.or_eq_true,
    Option.isNone_iff_eq_none, Bool.not_eq_eq_eq_not, Bool.not_true] at hk
  obtain ⟨hgd, hloc⟩ := hk
  simp only [hf, hcode] at ht
  cases hg : guardHolds s ins.guard with
  | error f => simp [hg] at ht
  | ok b =>
  cases b with
  | false =>
    simp only [hg, Out.tau.injEq] at ht
    subst ht
    rcases hgd with h | h
    · simp [h, guardHolds, pure, Except.pure] at hg
    · obtain ⟨h1, h2⟩ := ad_keep (s := s) (s' := skip s) (by simpa [skip] using h) rfl
        hT (fun _ _ => rfl)
      exact ⟨h1, ⟨rfl, rfl, hf⟩, h2⟩
  | true =>
  simp only [hg] at ht
  by_cases hl : ins.op.isLocal = true
  · simp only [hl, ↓reduceIte] at ht
    rcases hloc with h | hloc
    · rw [hl] at h; cases h
    cases hex : execLocalA Assumptions.all L g s ins.op with
    | error f => simp [hex] at ht
    | ok u =>
    simp only [hex, Out.tau.injEq] at ht
    subst ht
    obtain ⟨hsucc, hhook⟩ := hloc
    unfold execLocalA at hex
    split at hex
    · rename_i v hv
      obtain ⟨asmp, ham, hr⟩ := List.exists_of_findSome?_eq_some hv
      obtain ⟨h, htab, hpc, hsub, hacc, hfu, hreg⟩ :=
        Ref.Softmax.hooks_ok (L := L) (g := g) s asmp _ hs ha ham (hex ▸ hr)
      simp only [htab] at hhook
      obtain ⟨h1, h2⟩ := ad_keep (s := s) (s' := u) (by rw [hpc]; exact hhook) rfl hT hreg
      exact ⟨h1, ⟨hsub, hacc, hfu.trans hf⟩, h2⟩
    · have fr := Ref.Softmax.localFrameOfRule hex
      have hst : adStepOk s.pc u.pc (Proof.writesRegs ins.op) = true := by
        rcases fr.pc with h | h
        · rw [h]
          revert hsucc
          cases ins.op <;> simp [Proof.nextPc]
        · revert hsucc h
          cases ins.op <;> simp [Proof.BrxTarget]
      obtain ⟨h1, h2⟩ := ad_keep hst rfl hT fr.regs
      exact ⟨h1, ⟨fr.sub.trans hs, fr.acc.trans ha, fr.fault.trans hf⟩, h2⟩
  · simp [hl] at ht

/-- **Every local run of the softmax code keeps the table.** -/
theorem ad_run {s s' : TState} (hp : okPc bkIvs s.pc = true) (hP : PlainS s)
    (hT : AdT e L g s) (ht : Relation.ReflTransGen (Tau kernel Assumptions.all L g) s s') :
    AdT e L g s' := by
  induction ht using Relation.ReflTransGen.head_induction_on with
  | refl => exact hT
  | head h1 _ ih =>
    obtain ⟨hp', hP', hT'⟩ := ad_tau hp hP hT h1
    exact ih hp' hP' hT'

/-! ## The steps of the value machine -/

/-- **The address words' step** of a state: from a state with its facts, every stop of the
successor holds the successor's facts, or the run after the event is dead. -/
@[expose] def AdrStep (e : Entry) (L : Launch) (g : Nat) (R0 : Nat → Option Value) (d : D) :
    Prop :=
  ∀ ⦃t ev u d'⦄ (ins : Instr), (machine e L g R0).AtD d t →
    Control.Inv e (g % L.block) d.c → Ref.Softmax.EntryRegs e L g R0 → AdrAt e L g d t.regs →
    kernel.code[(machine e L g R0).pc d]? = some ins →
    Fires ((machine e L g R0).pc d) (eventTmpl Assumptions.all L g t ins.op) ev (some u) →
    succ e L g d ev = some (some d') →
    (∀ t', Relation.ReflTransGen (Tau kernel Assumptions.all L g) u t' →
      Stops kernel Assumptions.all L g t' → AdrAt e L g d' t'.regs) ∨
    Machine.Dead (K := kernel) (A := Assumptions.all) (L := L) (g := g) u

/-- The checks of a site: its event keeps the atoms of its successor, which lands well. -/
@[expose] def adrOk (pc : Nat) : Bool :=
  (slook pc).isSome && evB (insAt pc).op &&
    adStepOk pc (pc + 1) (writesOf (insAt pc).op)

private theorem adr_oks : blkPcs.all adrOk = true := by decide +kernel

private theorem site_mem' {s : Site} (h : s ≠ .epilogue) : Ref.Softmax.Site.pc s ∈ blkPcs := by
  cases s with
  | pre j =>
    simp only [blkPcs, Ref.Softmax.Site.pc, List.mem_append, List.mem_map, List.mem_range]
    exact .inl (.inr ⟨j.val, j.isLt, rfl⟩)
  | nxt j =>
    simp only [blkPcs, Ref.Softmax.Site.pc, List.mem_append, List.mem_map, List.mem_range]
    exact .inr ⟨j.val, j.isLt, rfl⟩
  | epilogue => exact absurd rfl h
  | _ => simp [blkPcs, Ref.Softmax.Site.pc]

/-- **The address words' step of every state.** -/
theorem adrStep (d : D) : AdrStep e L g R0 d := by
  intro t ev u d' ins hat hi hE hB hc hf hn
  obtain ⟨c', hnc, rfl⟩ := succ_inv hn
  have hne : d.c.site ≠ .epilogue := by
    intro h
    simp [Control.next, h] at hnc
  have hok := List.all_eq_true.mp adr_oks _ (site_mem' hne)
  simp only [adrOk, Bool.and_eq_true] at hok
  obtain ⟨⟨h1, h2⟩, h3⟩ := hok
  have hcode := Ref.Softmax.code_at h1
  have hc0 := hc
  have hf0 := hf
  change kernel.code[Ref.Softmax.Site.pc d.c.site]? = some ins at hc
  rw [hcode] at hc
  obtain rfl := (Option.some.inj hc).symm
  obtain ⟨⟨hpc, hs0, ha0, hft, -⟩, -⟩ := id hat
  have hev' : EvPost t (writesOf (insAt (Ref.Softmax.Site.pc d.c.site)).op) u :=
    callbackFrame_fires (ev_of h2 ⟨hs0, ha0, hft⟩) hf
  rcases hev' with ⟨f, hfu⟩ | ⟨hupc, hus, hua, hfu, hreg⟩
  · exact .inr ⟨u, f, .refl, by simp [out, hfu]⟩
  by_cases hdead : Machine.Dead (K := kernel) (A := Assumptions.all) (L := L) (g := g) u
  · exact .inr hdead
  refine .inl fun t' hr hst => ?_
  have hgood : ∀ f, out kernel Assumptions.all L g t' ≠ .ev (.ub f) :=
    fun f h => hdead ⟨t', f, hr, h⟩
  have hstop := control_stop_pc hE hat.1 hi hc0 hf0 hnc hr hst hgood
  obtain ⟨h4, hu⟩ := ad_keep (s := t) (s' := u) (pc := Ref.Softmax.Site.pc d.c.site)
    (by rw [hupc, hpc]; exact h3) hpc (fun a ha => hB a (hpc ▸ ha)) hreg
  have hT := ad_run h4 ⟨hus, hua, hfu⟩ hu hr
  intro a ha
  have := hT a
  rw [hstop] at this
  exact this ha


/-- **The address table after a site's event**: from a state of a site with the address table at
its pc, every local run after a continuing firing that does not fault keeps the table (whatever
the run's end, a stop or not). -/
theorem adr_land {c : Ref.Softmax.D} {t u t' : TState} {ins : Instr} {ev : Event}
    (hne : c.site ≠ .epilogue) (hpc : t.pc = Ref.Softmax.Site.pc c.site) (hs0 : t.sub = 0)
    (ha0 : t.acc = []) (hft : t.fault = none) (hB : AdT e L g t)
    (hc : kernel.code[Ref.Softmax.Site.pc c.site]? = some ins)
    (hf : Fires (Ref.Softmax.Site.pc c.site) (eventTmpl Assumptions.all L g t ins.op) ev
      (some u))
    (hfu : u.fault = none) (hr : Relation.ReflTransGen (Tau kernel Assumptions.all L g) u t') :
    AdT e L g t' := by
  have hok := List.all_eq_true.mp adr_oks _ (site_mem' hne)
  simp only [adrOk, Bool.and_eq_true] at hok
  obtain ⟨⟨h1, h2⟩, h3⟩ := hok
  have hcode := Ref.Softmax.code_at h1
  rw [hcode] at hc
  obtain rfl := (Option.some.inj hc).symm
  have hev' : EvPost t (writesOf (insAt (Ref.Softmax.Site.pc c.site)).op) u :=
    callbackFrame_fires (ev_of h2 ⟨hs0, ha0, hft⟩) hf
  rcases hev' with ⟨f, hfu'⟩ | ⟨hupc, hus, hua, -, hreg⟩
  · rw [hfu] at hfu'
    cases hfu'
  obtain ⟨h4, hu⟩ := ad_keep (s := t) (s' := u) (pc := Ref.Softmax.Site.pc c.site)
    (by rw [hupc, hpc]; exact h3) hpc hB hreg
  exact ad_run h4 ⟨hus, hua, hfu⟩ hu hr

end
end PTX.Kernels.InklingRelDecode.Proof.Ref.SoftmaxVals

end
end

/-! ## Ref.SoftmaxStrictV5Land -/

section

public section

/-! # The strict landing of a softmax site (pure V5)

`land`: from a concrete state of a site of the native softmax control machine (`AtD` with the
hand-off registers `R0`) that holds the typed invariant `Inv` and the address table of its pc,
a continuing firing of the site's event with a well-formed event (`SWf`) whose local runs have
the lane facts (`TauLane`) either stops the control machine, or lands in the successor's state
predicate at a stop state `u'` that holds the invariant and whose event is not undefined
behaviour (`SafeAt`). The landing's undefined-behaviour alternative of the control post
(`postL`) is local, which the invariant refutes (`ub_event`); the address table of the landing
is the one the event's successor keeps (`SoftmaxVals.adr_land`), so the scratch and arrival
addresses do not wait for the value machine. Hence no local run after the event reaches
undefined behaviour (`not_dead`, `no_ub_from`). -/

namespace PTX.Kernels.InklingRelDecode.Proof.Ref.SoftmaxStrict
open PTX PTX.V5 PTX.V5.Core
open PTX.Kernels.InklingRelDecode.Proof.Softmax.Control (Entry)

noncomputable section

variable {e : Entry} {L : Launch} {g : Nat} {R0 : Nat → Option Value}

/-- The Tensor Memory sites whose safety reads the warp's broadcast word. -/
@[expose] def TcSite (s : Ref.Softmax.Site) : Prop :=
  s = .ldS ∨ s = .ldO ∨ s = .stO ∨ s = .tmemSt

theorem site_pc_ne {s : Ref.Softmax.Site} (h : s ≠ .epilogue) : Ref.Softmax.Site.pc s ≠ 2565 := by
  cases s with
  | pre j => have := j.isLt; simp only [Ref.Softmax.Site.pc]; omega
  | nxt j => have := j.isLt; simp only [Ref.Softmax.Site.pc]; omega
  | epilogue => exact absurd rfl h
  | _ => simp [Ref.Softmax.Site.pc]

/-- The control machine stops only at the hand-off to the epilogue. -/
theorem next_none {c : Ref.Softmax.D} {ev : Event}
    (h : Proof.Softmax.Control.next e L g c ev = some none) : c.site = .epilogue := by
  obtain ⟨s, i, v⟩ := c
  cases s <;> simp only [Proof.Softmax.Control.next, Proof.Softmax.Control.advance] at h
  all_goals repeat' split at h
  all_goals first | rfl | cases h

/-! ## The warp's broadcast word

The broadcast word of pc 1261 selects the warp's lane quarter (`Names`) at the sites after it in
a round; the lane offset `%r506` of the sites' control facts (`MidRegs`) carries it from a stop
state to the next: `MidQ` is the fact of the concrete states. -/

/-- The pcs of the sites after the broadcast in a round, but the `p_ready` arrival. -/
@[expose] def heldPc (pc : Nat) : Bool :=
  [1265, 1298, 1838, 2234, 2239, 2241, 2242, 2244, 2246, 2248, 2250, 2251, 2252, 2253, 2255, 2260,
    2261, 2326, 2328, 2329, 999, 1009, 1010, 1012].contains pc

/-- The warp's lane offset at a site after the broadcast. -/
@[expose] def MidQ (L : Launch) (g : Nat) (t : TState) : Prop :=
  heldPc t.pc = true → t.regs 506 = some (b32 (g % L.block / 32 % 4 * 2 ^ 21))

/-- The sites after the broadcast in a round, but the `p_ready` arrival. -/
@[expose] def heldS (s : Ref.Softmax.Site) : Bool := heldPc (Ref.Softmax.Site.pc s)

private theorem loop_heldS (e : Entry) (t i : Nat) :
    heldS (Proof.Softmax.Control.loopSite e t i) = false := by
  unfold Proof.Softmax.Control.loopSite
  split
  · rfl
  · split <;> rfl

set_option maxRecDepth 10000 in
/-- A step into a site after the broadcast receives it, or keeps it from such a site. -/
theorem held_next {c c' : Ref.Softmax.D} {ev : Event}
    (step : Proof.Softmax.Control.next e L g c ev = some (some c')) (hd : heldS c'.site = true) :
    (c.site = .shfl4 ∧ ∃ m a b cc ok, ev.kind = .shfl m a b cc c'.held.base ok) ∨
    (heldS c.site = true ∧ c'.held.base = c.held.base) := by
  obtain ⟨s, i, v⟩ := c
  cases s <;> simp only [Proof.Softmax.Control.next, Proof.Softmax.Control.advance] at step
  all_goals repeat' split at step
  all_goals cases step
  all_goals first
    | (simp only [loop_heldS] at hd; cases hd; done)
    | (exact .inr ⟨rfl, rfl⟩)
    | (exact .inl ⟨rfl, _, _, _, _, _, by assumption⟩)
    | (exfalso; simp [heldS, heldPc, Ref.Softmax.Site.pc] at hd; done)
    | (exfalso; simp [heldS, heldPc, Ref.Softmax.Site.pc] at hd; omega)

theorem tc_heldS {s : Ref.Softmax.Site} (h : TcSite s) : heldS s = true := by
  rcases h with rfl | rfl | rfl | rfl <;> rfl

/-- The lane offset of the control facts at a site after the broadcast. -/
theorem mid_of_ctl {c : Ref.Softmax.D} {t : TState} (hs : heldS c.site = true)
    (hc : Ref.Softmax.Ctl e L g c t) :
    t.regs 506 = some (b32 (Ref.Softmax.offOf c.held.base)) := by
  obtain ⟨s, i, v⟩ := c
  cases s <;> simp [heldS, heldPc, Ref.Softmax.Site.pc] at hs <;> try omega
  all_goals simp only [Ref.Softmax.Ctl, Ref.Softmax.Late, Ref.Softmax.MidRegs] at hc
  all_goals first | exact hc.2.2.2.1 | exact hc.2.2.2.1.1

theorem offOf_lt (v : Value) : Ref.Softmax.offOf v < 2 ^ 32 := by
  unfold Ref.Softmax.offOf
  omega

theorem b32_inj {a b : Nat} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) (h : b32 a = b32 b) : a = b := by
  simp only [b32, Value.bits.injEq, true_and] at h
  have := congrArg BitVec.toNat h
  simp only [BitVec.toNat_ofNat] at this
  omega

/-- **The broadcast word after a step**: the successor's word names the warp's quarter and its
stop states have the lane offset. -/
theorem mid_next {c c' : Ref.Softmax.D} {t u' : TState} {ins : Instr} {ev : Event} {u : TState}
    {R0' : Nat → Option Value}
    (hat : Ref.Softmax.AtD e L g R0 c t) (hM : MidQ L g t)
    (hf : Fires (Ref.Softmax.Site.pc c.site) (eventTmpl Assumptions.all L g t ins.op) ev
      (some u))
    (hw : ev.pc = 1261 → ∀ m a b cc recv ok, ev.kind = .shfl m a b cc recv ok →
      recv = b32 (g % L.block / 32))
    (hn : Proof.Softmax.Control.next e L g c ev = some (some c'))
    (hat' : Ref.Softmax.AtD e L g R0' c' u') :
    (TcSite c'.site → Names L g c'.held.base) ∧ MidQ L g u' := by
  have hq : g % L.block / 32 % 4 * 2 ^ 21 < 2 ^ 32 := by omega
  have key : heldS c'.site = true → Names L g c'.held.base := by
    intro hd
    rcases held_next hn hd with ⟨hs4, m, a, b, cc, ok, hk⟩ | ⟨hs, hb⟩
    · have hpc : ev.pc = 1261 := by
        rw [EventFrame.fires_source_pc hf, hs4]
        rfl
      rw [hw hpc m a b cc _ ok hk]
      exact names_b32 rfl
    · have h1 := mid_of_ctl hs hat.2.2.2.2.2.1
      have h2 := hM (by rw [hat.1]; exact hs)
      rw [h1] at h2
      show Ref.Softmax.offOf c'.held.base = _
      rw [hb]
      exact b32_inj (offOf_lt _) hq (Option.some.inj h2)
  refine ⟨fun h => key (tc_heldS h), fun hp => ?_⟩
  have hd : heldS c'.site = true := by
    show heldPc (Ref.Softmax.Site.pc c'.site) = true
    rw [← hat'.1]
    exact hp
  rw [mid_of_ctl hd hat'.2.2.2.2.2.1, key hd]

/-- **The strict landing of a site's event.** -/
theorem land {c : Ref.Softmax.D} {t u : TState} {ins : Instr} {ev : Event}
    (hR : RulesOk L g) (hl : SoftLaunch L) (hb : e.base = b32 0)
    (hE : Ref.Softmax.EntryRegs e L g R0)
    (hO : R0 623 = some (Ref.Softmax.u32 (L.sharedBase + 213312)))
    (hat : Ref.Softmax.AtD e L g R0 c t)
    (hci : Proof.Softmax.Control.Inv e (g % L.block) c) (hs : c.site ≠ .epilogue)
    (hB : SoftmaxVals.AdT e L g t) (hq : Inv L t)
    (hc : kernel.code[Ref.Softmax.Site.pc c.site]? = some ins)
    (hf : Fires (Ref.Softmax.Site.pc c.site) (eventTmpl Assumptions.all L g t ins.op) ev
      (some u))
    (hw : SWf ev) (hu : TauLane L g u)
    (hM : MidQ L g t) (hw1 : ev.pc = 1261 → ∀ m a b cc recv ok,
      ev.kind = .shfl m a b cc recv ok → recv = b32 (g % L.block / 32))
    (hEpi : ∀ c' u', Proof.Softmax.Control.next e L g c ev = some (some c') →
      c'.site = .epilogue → Ref.Softmax.AtD e L g R0 c' u' →
      Proof.Softmax.Control.Inv e (g % L.block) c' → Inv L u' → SafeAt L g u') :
    Inv L u ∧ ∃ c', Proof.Softmax.Control.next e L g c ev = some (some c') ∧
      Proof.Softmax.Control.Inv e (g % L.block) c' ∧
      ∃ u', Relation.ReflTransGen (Tau kernel Assumptions.all L g) u u' ∧
        Ref.Softmax.AtD e L g R0 c' u' ∧ Inv L u' ∧ MidQ L g u' ∧
        Stops kernel Assumptions.all L g u' ∧ SafeAt L g u' := by
  have hS := Ref.Softmax.stepAt' hE
  have hpc : t.pc = Ref.Softmax.Site.pc c.site := hat.1
  obtain ⟨ins', hc', hloc, -⟩ := (hS c).site hci
  have hins : ins = ins' := Option.some.inj (hc.symm.trans hc')
  subst hins
  have hiu : Inv L u :=
    ev_inv hq (by rw [hpc]; exact hc) hloc (by rw [hpc]; exact site_pc_ne hs)
      (by rw [hpc]; exact hf) hw
  refine ⟨hiu, ?_⟩
  rcases Ref.Softmax.postL hE c ins hat hci hc hf with hn | ⟨c', hn, hci', u', hr, hland⟩
  · exact absurd (next_none hn) hs
  have hiu' : Inv L u' := inv_path hR hiu hu hr
  have hlu' : LaneR L g u' := (hu.trans hr).here
  have hat' : Ref.Softmax.AtD e L g R0 c' u' := by
    rcases hland with h | ⟨f, hub, hloc'⟩
    · exact h
    exfalso
    obtain ⟨ins2, hc2, hl2, hg2, -⟩ := ub_event hR hiu' hlu' hub
    rcases hloc' with hfl | ⟨ins3, hc3, h3⟩
    · exact hfl hiu'.2.1
    obtain rfl : ins3 = ins2 := Option.some.inj (hc3.symm.trans hc2)
    rcases h3 with h3 | ⟨f', h3⟩
    · rw [hl2] at h3
      cases h3
    · rw [hg2] at h3
      cases h3
  have hst : Stops kernel Assumptions.all L g u' :=
    SiteMachine.stops_of_atD (C := Ref.Softmax.machine e L g R0) hS hat' hci'
  obtain ⟨hN, hM'⟩ := mid_next hat hM hf hw1 hn hat'
  refine ⟨c', hn, hci', u', hr, hat', hiu', hM', hst, ?_⟩
  by_cases hs' : c'.site = .epilogue
  · exact hEpi c' u' hn hs' hat' hci' hiu'
  intro ins2 hc2 f
  have hpc' : u'.pc = Ref.Softmax.Site.pc c'.site := hat'.1
  have hA : SoftmaxVals.AdT e L g u' :=
    SoftmaxVals.adr_land hs hpc hat.2.1 hat.2.2.1 hat.2.2.2.1 hB hc hf hiu.2.1 hr
  exact safe_site hl hb hO hA hat' hiu' hs' (hN) (by rw [← hpc']; exact hc2) f

/-- **No local run after a landing event reaches undefined behaviour.** -/
theorem land_not_dead {c : Ref.Softmax.D} {t u : TState} {ins : Instr} {ev : Event}
    (hR : RulesOk L g) (hl : SoftLaunch L) (hb : e.base = b32 0)
    (hE : Ref.Softmax.EntryRegs e L g R0)
    (hO : R0 623 = some (Ref.Softmax.u32 (L.sharedBase + 213312)))
    (hat : Ref.Softmax.AtD e L g R0 c t)
    (hci : Proof.Softmax.Control.Inv e (g % L.block) c) (hs : c.site ≠ .epilogue)
    (hB : SoftmaxVals.AdT e L g t) (hq : Inv L t)
    (hc : kernel.code[Ref.Softmax.Site.pc c.site]? = some ins)
    (hf : Fires (Ref.Softmax.Site.pc c.site) (eventTmpl Assumptions.all L g t ins.op) ev
      (some u))
    (hw : SWf ev) (hu : TauLane L g u)
    (hM : MidQ L g t) (hw1 : ev.pc = 1261 → ∀ m a b cc recv ok,
      ev.kind = .shfl m a b cc recv ok → recv = b32 (g % L.block / 32))
    (hEpi : ∀ c' u', Proof.Softmax.Control.next e L g c ev = some (some c') →
      c'.site = .epilogue → Ref.Softmax.AtD e L g R0 c' u' →
      Proof.Softmax.Control.Inv e (g % L.block) c' → Inv L u' → SafeAt L g u') :
    Inv L u ∧ (∀ x f, Relation.ReflTransGen (Tau kernel Assumptions.all L g) u x →
      out kernel Assumptions.all L g x ≠ .ev (.ub f)) := by
  obtain ⟨hiu, -, -, -, u', hr, -, -, -, hst, hsafe⟩ :=
    land hR hl hb hE hO hat hci hs hB hq hc hf hw hu hM hw1 hEpi
  exact ⟨hiu, fun x f hx hub => no_ub_from hR hiu hu hr hst hsafe hx hub⟩


/-- **The event of a concrete state of a site is safe**: from the typed invariant, the warp's
lane offset and the address table of its pc. -/
theorem site_safe {c : Ref.Softmax.D} {t : TState} (hl : SoftLaunch L) (hb : e.base = b32 0)
    (hO : R0 623 = some (Ref.Softmax.u32 (L.sharedBase + 213312)))
    (hat : Ref.Softmax.AtD e L g R0 c t) (hq : Inv L t) (hM : MidQ L g t)
    (hB : SoftmaxVals.AdT e L g t) (hs : c.site ≠ .epilogue) : SafeAt L g t := by
  intro ins hc f
  have hpc : t.pc = Ref.Softmax.Site.pc c.site := hat.1
  have hq' : g % L.block / 32 % 4 * 2 ^ 21 < 2 ^ 32 := by omega
  refine safe_site hl hb hO hB hat hq hs (fun h => ?_) (by rw [← hpc]; exact hc) f
  have hd := tc_heldS h
  have h1 := mid_of_ctl hd hat.2.2.2.2.2.1
  have h2 := hM (by rw [hpc]; exact hd)
  rw [h1] at h2
  exact b32_inj (offOf_lt _) hq' (Option.some.inj h2)

end
end PTX.Kernels.InklingRelDecode.Proof.Ref.SoftmaxStrict

end
end
