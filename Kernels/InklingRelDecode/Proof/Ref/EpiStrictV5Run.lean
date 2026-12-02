-- SPDX-License-Identifier: Apache-2.0
module

import Tactics.PccClose
import Tactics.KernelRfl
public import Lemmas.V5.SiteStep.Sync
public import Lemmas.V5.SiteStep.Tma
public import Lemmas.V5.SiteStep.Mem
public import Lemmas.V5.SiteStep.Tc
import Lemmas.V5.Step.OutRun
import Kernels.InklingRelDecode.Proof.Cert.Paths5
public import Kernels.InklingRelDecode.Proof.Ref.EpiFloatV5
public import Kernels.InklingRelDecode.Proof.Ref.Epilogue
public import Kernels.InklingRelDecode.Proof.Ref.EpilogueV5Exec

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
