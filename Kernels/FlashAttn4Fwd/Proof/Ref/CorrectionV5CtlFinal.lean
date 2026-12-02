-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.FlashAttn4Fwd.Proof.Ref.CorrectionV5Ops
public import Lemmas.V5.Step.Combinators
import Kernels.FlashAttn4Fwd.Proof.Cert.Shard7
import Kernels.FlashAttn4Fwd.Proof.Cert.Paths7
import Kernels.FlashAttn4Fwd.Proof.Cert.Shard8
import Kernels.FlashAttn4Fwd.Proof.Cert.Paths8
import Kernels.FlashAttn4Fwd.Proof.Cert.Shard9
import Kernels.FlashAttn4Fwd.Proof.Cert.Paths9
import Lemmas.V5.Arith
import Lemmas.V5.SiteStep.Sync
import Lemmas.V5.SiteStep.Tma
import Tactics.PccClose
import Mathlib.Tactic.FinCases
public import Kernels.FlashAttn4Fwd.Proof.Ref.ValueOpsRun

public import Kernels.FlashAttn4Fwd.Proof.Ref.CorrectionV5CtlCommon

import Kernels.FlashAttn4Fwd.Proof.Ref.CorrectionV5LoadWait

public section

/-! # Final correction chunks and staging stores -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof.Correction
open PTX PTX.Proof PTX.V5 PTX.V5.Core PTX.V5.Cert PTX.V5.Step

section

noncomputable section

variable {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat}

/-- The steps of the Core rule of a floating instruction. -/
macro "fin_core" : tactic => `(tactic|
  simp [execLocal, Op.rule, FloatInstr.rule, execFloat, boolCombine, Correction.coreFloat,
    FloatFmt.bytes, floatLane, readValue, readReg, bind, Except.bind, Except.map, pure,
    Except.pure, throw, throwThe, MonadExceptOf.throw, *])

/-! ### The run of a final chunk -/

/-- `mul.rn.f32x2 d, a, b`. -/
abbrev fin_mulOp (d a b : Nat) : Op :=
  .float { mul2I with dsts := [some d], srcs := [.reg a, .reg b] }

/-- The outcome of `mul.rn.f32x2` on the values of its two sources. -/
@[expose] def fin_mulF (vs : List Value) : Exec Value :=
  mulE (vs.getD 0 (b32 0)) (vs.getD 1 (b32 0))

/-- The straight-line run of a final chunk: eight packs, eight products with the pair in `fp`,
eight unpacks each followed by its conversion to halves. -/
@[expose] def fin_items (base P Vb fp : Nat) : List XItem :=
  (List.range 8).map (fun k => .base (.pack (P + k) (base + 14 - 2 * k) (base + 15 - 2 * k))) ++
  (List.range 8).map (fun k =>
    .fn (fin_mulOp (P + 8 + k) (P + 7 - k) fp) (P + 8 + k) [P + 7 - k, fp] fin_mulF) ++
  (List.range 8).flatMap (fun k =>
    [.base (.unpack (Vb + 3 * k) (Vb + 3 * k + 1) (P + 15 - k)),
     .base (.cvt (Vb + 3 * k + 2) (Vb + 3 * k + 1) (Vb + 3 * k))])

/-- The register values a final chunk starts from: the pair in `fp`, the loaded words above
`base`. -/
@[expose] def fin_V (base fp : Nat) (o : List Value) (c : Value) (r : Nat) : Value :=
  if r = fp then c else o.getD (r - base) (b32 0)

/-- The half-precision word of pair `q` of the normalized chunk `o` by the pair `c`. -/
@[expose] def fin_fw (o : List Value) (c : Value) (q : Nat) : Value :=
  PTX.V5.Domain.cvtPairV (splitValue 64 (prodV o c q)).2 (splitValue 64 (prodV o c q)).1

theorem fin_okVal_eq (e : Exec Value) :
    Correction.okVal (b32 0) e = Proof.okVal (.bits 32 0) e := by
  cases e <;> rfl

theorem fin_toBool (e : Exec Value) : e.toBool = true ↔ ∃ v, e = .ok v := by
  cases e <;> simp [Except.toBool]

theorem fin_mapM2 {F : Nat → Exec FOut} {G : List FOut → Exec Value} {v : Value}
    (h : ((List.range 2).mapM F >>= G) = .ok v) :
    ∃ a b, F 0 = .ok a ∧ F 1 = .ok b ∧ G [a, b] = .ok v := by
  simp only [show List.range 2 = [0, 1] from rfl, List.mapM_cons, List.mapM_nil, bind,
    Except.bind, pure, Except.pure] at h
  cases h0 : F 0 with
  | error e => rw [h0] at h; cases h
  | ok a =>
    cases h1 : F 1 with
    | error e => rw [h0, h1] at h; cases h
    | ok b => rw [h0, h1] at h; exact ⟨a, b, rfl, rfl, h⟩

/-- The Core packed product is a pair of four-byte words where it succeeds. -/
theorem fin_coreMul_pair {w c v : Value} (h : Correction.coreFloat mul2I [w, c] = .ok v) :
    ∃ x y, v = .pair x y ∧ x.bytes = 4 ∧ y.bytes = 4 := by
  obtain ⟨a, b, -, -, hG⟩ := fin_mapM2 h
  rcases a with a | a <;> rcases b with b | b <;>
    simp [throw, throwThe, MonadExceptOf.throw, pure, Except.pure] at hG
  subst hG
  exact ⟨_, _, rfl, toValue_f32_bytes _, toValue_f32_bytes _⟩

/-- The packed product is a pair of four-byte words where it succeeds. -/
theorem fin_mulE_pair {w c v : Value} (h : mulE w c = .ok v) :
    ∃ x y, v = .pair x y ∧ x.bytes = 4 ∧ y.bytes = 4 := by
  unfold mulE PTX.V5.Step.idealOr at h
  cases hi : PTX.V5.Step.idealPair Assumption.mulEReal w c with
  | some r =>
    rw [hi, Option.getD_some] at h
    subst h
    unfold PTX.V5.Step.idealPair Assumption.bindRead at hi
    split at hi
    · cases hi
    · cases hi
    · split at hi
      · cases hi
      · cases hi
      · rename_i _ pa _ _ pb _
        obtain ⟨x0, x1⟩ := pa
        obtain ⟨y0, y1⟩ := pb
        dsimp only at hi
        split at hi
        · simp only [Option.some.injEq, Except.ok.injEq] at hi
          subst hi
          exact ⟨_, _, rfl, erealValue_f32_bytes _, erealValue_f32_bytes _⟩
        · cases hi
  | none =>
    rw [hi, Option.getD_none] at h
    exact fin_coreMul_pair h

/-- The unpack of a packed product is accepted exactly when the product succeeds. -/
theorem fin_unpack_iff (w c : Value) :
    ((Proof.okVal (.bits 32 0) (mulE w c)).bytes = 8 ∧
      (splitValue 64 (Proof.okVal (.bits 32 0) (mulE w c))).1.bytes = 4 ∧
      (splitValue 64 (Proof.okVal (.bits 32 0) (mulE w c))).2.bytes = 4) ↔
      ∃ v, mulE w c = .ok v := by
  constructor
  · intro h
    cases he : mulE w c with
    | ok v => exact ⟨v, rfl⟩
    | error e => rw [he] at h; simp [Proof.okVal, Value.bytes] at h
  · rintro ⟨v, hv⟩
    obtain ⟨x, y, rfl, hx, hy⟩ := fin_mulE_pair hv
    simp [hv, Proof.okVal, Value.bytes, splitValue, hx, hy]

/-! ### Holding registers -/

theorem fin_holds_iff {R : Nat → Option Value} :
    ∀ {l : List (Nat × Value)}, Holds R l ↔ ∀ p ∈ l, R p.1 = some p.2
  | [] => by simp [Holds]
  | (r, v) :: l => by simp [Holds, fin_holds_iff]

theorem fin_holds_append {R : Nat → Option Value} {l₁ l₂ : List (Nat × Value)} :
    Holds R (l₁ ++ l₂) ↔ Holds R l₁ ∧ Holds R l₂ := by
  simp only [fin_holds_iff, List.mem_append]
  constructor
  · intro h; exact ⟨fun p hp => h p (.inl hp), fun p hp => h p (.inr hp)⟩
  · rintro ⟨h₁, h₂⟩ p (hp | hp)
    · exact h₁ p hp
    · exact h₂ p hp

/-- The registers of a list keep their values. -/
theorem fin_holds_frame {R R' : Nat → Option Value} {l : List (Nat × Value)} (h : Holds R l)
    (hk : ∀ r ∈ l.map Prod.fst, R' r = R r) : Holds R' l := by
  rw [fin_holds_iff] at h ⊢
  intro p hp
  rw [hk p.1 (List.mem_map.mpr ⟨p, hp, rfl⟩)]
  exact h p hp

/-! ### Writing a list of registers -/

theorem fin_setRegs_skel (t : TState) :
    ∀ (ds : List Nat) (vs : List Value), (setRegs t ds vs).pc = t.pc ∧
      (setRegs t ds vs).sub = t.sub ∧ (setRegs t ds vs).acc = t.acc ∧
      (setRegs t ds vs).fault = t.fault
  | [], _ => ⟨rfl, rfl, rfl, rfl⟩
  | _ :: _, [] => ⟨rfl, rfl, rfl, rfl⟩
  | d :: ds, v :: vs => fin_setRegs_skel (setReg t d v) ds vs

theorem fin_setRegs_other (t : TState) {r : Nat} :
    ∀ (ds : List Nat) (vs : List Value), r ∉ ds → (setRegs t ds vs).regs r = t.regs r
  | [], _, _ => rfl
  | _ :: _, [], _ => rfl
  | d :: ds, v :: vs, h => by
    simp only [List.mem_cons, not_or] at h
    rw [setRegs, fin_setRegs_other (setReg t d v) ds vs h.2]
    simp [setReg, Function.update_of_ne h.1]

theorem fin_setRegs_get (t : TState) :
    ∀ (ds : List Nat) (vs : List Value), ds.Nodup → vs.length = ds.length →
      ∀ i (h : i < ds.length), (setRegs t ds vs).regs ds[i] = some (vs.getD i (b32 0))
  | [], _, _, _, i, h => absurd h (by simp)
  | _ :: _, [], _, hl, _, _ => by simp at hl
  | d :: ds, v :: vs, hn, hl, i, h => by
    simp only [List.nodup_cons] at hn
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hl
    rw [setRegs]
    cases i with
    | zero =>
      simp only [List.getElem_cons_zero, List.getD_cons_zero]
      rw [fin_setRegs_other _ ds vs hn.1]
      simp [setReg]
    | succ i =>
      simp only [List.getElem_cons_succ, List.getD_cons_succ]
      exact fin_setRegs_get _ ds vs hn.2 hl i (by simp at h; omega)

/-! ### The assumptions at the correction code -/

theorem fin_floatNone_of_approx {op : Op} {f : Assumption.ApproxForm}
    (h : Assumption.ApproxForm.ofOp op = some f) : Assumption.FloatForm.ofOp op = none := by
  cases op with
  | float fi =>
    simp only [Assumption.ApproxForm.ofOp] at h
    split_ifs at h
    rcases hop : fi.op <;> simp [hop] at h <;> simp [Assumption.FloatForm.ofOp, hop]
  | _ => simp [Assumption.ApproxForm.ofOp] at h

theorem fin_approxNone {op : Op} {f : Assumption.FloatForm}
    (h : Assumption.FloatForm.ofOp op = some f) : Assumption.ApproxForm.ofOp op = none := by
  cases hA : Assumption.ApproxForm.ofOp op with
  | none => rfl
  | some f' => rw [fin_floatNone_of_approx hA] at h; cases h

theorem fin_segFree {pc : Nat} (hpc : 3700 ≤ pc) : SegFreePc asms pc :=
  fun a ha L g t ht => asms_plain.noSeg a ha L g t (by rw [ht]; exact notSeg hpc)

/-- A form the ideal-real assumption names reads ideally, and declines to the Core rule. -/
theorem fin_ideal {f : Assumption.FloatForm}
    (hs : f ∈ [.add .f32, .mul .f32, .subRn .f32, .addRnF32x2, .subRnF32x2, .fmaRnF32x2,
        .mulF32x2, .max .f32, .setp .f32, .setpInf .f32, .cvtRnF16x2F32])
    {s : TState} (hpc : 3700 ≤ s.pc) :
    Assumption.IdealAt asms f L g s ∧ DeclineAt asms f L g s :=
  ⟨fun _ hf _ he => by rw [local_ideal (notSeg hpc) hf hs (fin_approxNone hf), he]; rfl,
   fun _ hf he => by rw [local_ideal (notSeg hpc) hf hs (fin_approxNone hf), he]; rfl⟩

theorem fin_core_mul2 {t : TState} {d a b : Nat} {va vb : Value}
    (ha : t.regs a = some va) (hb : t.regs b = some vb) :
    execLocal L g t (fin_mulOp d a b) =
      (Correction.coreFloat mul2I [va, vb]).map fun v => PTX.next (setReg t d v) := by
  have hl : FloatInstr.lane { mul2I with dsts := [some d], srcs := [.reg a, .reg b] } =
      FloatInstr.lane mul2I := rfl
  have h2 : List.range 2 = [0, 1] := rfl
  cases hxa : classify .f32 (splitValue 64 va).1 with
  | error e => fin_core
  | ok xa =>
  cases hxb : classify .f32 (splitValue 64 vb).1 with
  | error e => fin_core
  | ok xb =>
  cases hl0 : FloatInstr.lane mul2I [xa, xb] with
  | none => fin_core
  | some o =>
  cases hya : classify .f32 (splitValue 64 va).2 with
  | error e => fin_core
  | ok ya =>
  cases hyb : classify .f32 (splitValue 64 vb).2 with
  | error e => fin_core
  | ok yb =>
  cases hl1 : FloatInstr.lane mul2I [ya, yb] with
  | none => fin_core
  | some o' => cases o <;> cases o' <;> fin_core

/-- **`mul.rn.f32x2`** in the correction code writes `mulE` or faults. -/
theorem fin_exec_mul2 {t : TState} (hpc : 3700 ≤ t.pc) {d a b : Nat} {va vb : Value}
    (ha : t.regs a = some va) (hb : t.regs b = some vb) :
    execLocalA asms L g t (fin_mulOp d a b) =
      (mulE va vb).map fun v => PTX.next (setReg t d v) := by
  have hf : Assumption.FloatForm.ofOp (fin_mulOp d a b) = some .mulF32x2 := by
    simp [Assumption.FloatForm.ofOp]
  obtain ⟨hI, hD⟩ := fin_ideal (L := L) (g := g) (f := .mulF32x2) (by simp) hpc
  exact execLocalA_idealOr hf hI hD (execIdeal_mul2 rfl rfl rfl rfl ha hb) (fin_core_mul2 ha hb)

/-- The rule of every item of a final chunk. -/
theorem fin_rule {base P Vb fp : Nat} {it : XItem} (hit : it ∈ fin_items base P Vb fp)
    {s : TState} (hpc : 3700 ≤ s.pc) : it.Rule asms L g s := by
  simp only [fin_items, List.mem_append, List.mem_map, List.mem_flatMap, List.mem_cons,
    List.not_mem_nil, or_false] at hit
  rcases hit with (⟨k, -, rfl⟩ | ⟨k, -, rfl⟩) | ⟨k, -, rfl | rfl⟩
  · exact asms_localRule_none (by simp [OItem.op, Assumption.FloatForm.ofOp])
      (by simp [OItem.op, Assumption.ApproxForm.ofOp])
  · exact fun W hW => fin_exec_mul2 hpc (hW _ (by simp)) (hW _ (by simp))
  · exact asms_localRule_none (by simp [OItem.op, Assumption.FloatForm.ofOp])
      (by simp [OItem.op, Assumption.ApproxForm.ofOp])
  · exact fin_ideal (by simp) hpc

theorem fin_xrules (L : Launch) (g : Nat) (base P Vb fp : Nat) :
    ∀ (pc : Nat) (items : List XItem), 3700 ≤ pc →
      (∀ it ∈ items, it ∈ fin_items base P Vb fp) → XRules asms L g pc items
  | _, [], _, _ => trivial
  | pc, it :: its, hpc, h =>
    ⟨⟨fin_segFree hpc, fun s hs => fin_rule (h it (by simp)) (by omega)⟩,
      fin_xrules L g base P Vb fp (pc + 1) its (by omega) fun it' hit' => h it' (by simp [hit'])⟩

theorem fin_xReq (V : Nat → Value) (base P Vb fp : Nat) :
    xReq V (fin_items base P Vb fp) = true := rfl

/-! ### The registers of the chunks -/

/-- The first register a final load of chunk `j` of stage `st` writes. -/
@[expose] def fin_base (st : Fin 2) (j : Fin 8) : Nat :=
  (if st.val = 0 then 3257 else 3580) + 40 * j.val

/-- The first pack destination of the chunk. -/
@[expose] def fin_P (st : Fin 2) (j : Fin 8) : Nat :=
  (if st.val = 0 then 5069 else 5200) + 16 * j.val

/-- The run of chunk `j` of stage `st`. -/
@[expose] def fin_its (st : Fin 2) (j : Fin 8) : List XItem :=
  fin_items (fin_base st j) (fin_P st j) (fin_base st j + 16) (rFp st)

/-- The destinations of the chunk's load. -/
@[expose] def fin_lds (st : Fin 2) (j : Fin 8) : List Nat :=
  (List.range 16).map (fin_base st j + ·)

/-- The sources of store `h` of the chunk: the half-precision words of pairs `4 h … 4 h + 3`. -/
@[expose] def fin_fsrcs (st : Fin 2) (j : Fin 8) (h : Fin 2) : List Opnd :=
  (List.range 4).map fun i => .reg (fin_base st j + 16 + 3 * (7 - (4 * h.val + i)) + 2)

/-- `st.shared.v4.b32 [b + off], srcs`. -/
@[expose] def fin_stm (b w : Nat) (off : Int) (srcs : List Opnd) : MemAccess :=
  { kind := .store, space := some (.shared .cta), sem := .weak, scope := none,
    elem := .int .b 32, vec := 4, ext := .same, nc := false, noftz := false,
    hints := { cop := none, l1 := none, l2 := none, prefetch := none, policy := none },
    addr := { base := .reg b w, off := off }, dsts := [], srcs := srcs, mmio := false }

/-- The instruction at `pc` is the load of `ds` from the address in `ta`. -/
@[expose] def fin_ldAt (pc : Nat) (ds : List Nat) (ta : Nat) : Bool :=
  match kernel.code[pc]? with
  | some ⟨none, .tcLd ds' ta' .s32x32b none⟩ => ds' == ds && ta' == ta
  | _ => false

theorem fin_ldAt_spec {pc ta : Nat} {ds : List Nat} (h : fin_ldAt pc ds ta = true) :
    kernel.code[pc]? = some ⟨none, .tcLd ds ta .s32x32b none⟩ := by
  unfold fin_ldAt at h
  split at h
  · rename_i ds' ta' hc
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    rw [hc, h.1, h.2]
  · cases h

/-- The instruction at `pc` is a `st.shared.v4.b32` of `srcs`. -/
@[expose] def fin_stAt (pc : Nat) (srcs : List Opnd) : Bool :=
  match kernel.code[pc]? with
  | some ⟨none, .mem m⟩ =>
    match m.addr.base with
    | .reg b w => decide (m = fin_stm b w m.addr.off srcs)
    | _ => false
  | _ => false

theorem fin_stAt_spec {pc : Nat} {srcs : List Opnd} (h : fin_stAt pc srcs = true) :
    ∃ b w off, kernel.code[pc]? = some ⟨none, .mem (fin_stm b w off srcs)⟩ := by
  unfold fin_stAt at h
  split at h
  · rename_i m hc
    split at h
    · rename_i b w _
      refine ⟨b, w, m.addr.off, ?_⟩
      rw [hc]
      exact congrArg (fun m => some (⟨none, .mem m⟩ : Instr)) (of_decide_eq_true h)
    · cases h
  · cases h

/-- The registers of a site of the final part beyond the chunk's own. -/
@[expose] def fin_P1 (L : Launch) (g i : Nat) (aw : Value) (st : Fin 2) : List (Nat × Value) :=
  setupRegs L g ++ itemRegs L g i ++
    [(rOneF, b32 1), (rRcp st, recipV aw), (rFp st, joinValue (recipV aw) (recipV aw))]

/-- Some launch, to name the registers of `fin_P1`. -/
@[expose] def fin_L0 : Launch := { grid := 0, block := 0, params := fun _ => none }

/-- The registers of `fin_P1`. -/
@[expose] def fin_keys (st : Fin 2) : List Nat :=
  (fin_P1 fin_L0 0 0 (b32 0) st).map Prod.fst

set_option maxRecDepth 8192 in
theorem fin_keys_eq (L : Launch) (g i : Nat) (aw : Value) (st : Fin 2) :
    (fin_P1 L g i aw st).map Prod.fst = fin_keys st := rfl

/-- The decidable facts of chunk `j` of stage `st`: its load, its run, its stores. -/
@[expose] def fin_check (st : Fin 2) (j : Fin 8) : Bool :=
  fin_ldAt (Site.fld st j).pc (fin_lds st j) (rTm st j) &&
  xCodeB kernel ((Site.fld st j).pc + 1) (fin_its st j) &&
  xLocalB (fin_its st j) &&
  xReadsB (rFp st :: fin_lds st j) (fin_its st j) &&
  fin_stAt ((Site.fld st j).pc + 33) (fin_fsrcs st j 0) &&
  fin_stAt ((Site.fld st j).pc + 34) (fin_fsrcs st j 1) &&
  decide ((Site.fst st j 0 0).pc = (Site.fld st j).pc + 33) &&
  decide ((Site.fst st j 1 0).pc = (Site.fld st j).pc + 34) &&
  Assumptions.tcLd.tcLdWait (Site.fld st j).pc &&
  (fin_keys st).all (fun r =>
    !(xWrites (fin_its st j)).contains r && !(fin_lds st j).contains r) &&
  (List.range 8).all (fun q =>
    (xWrites (fin_its st j)).contains (fin_base st j + 16 + 3 * (7 - q) + 2)) &&
  (fin_lds st j).all (· != rFp st)

/-- The facts of chunk `j` of stage `st`: the decidable ones, the run's condition is the
machine's (`finOk`), and the run leaves the half-precision words of the pairs. -/
@[expose] def fin_ChunkOk (st : Fin 2) (j : Fin 8) : Prop :=
  fin_check st j = true ∧ ∀ (o : List Value) (c : Value),
    (xCond (fin_V (fin_base st j) (rFp st) o c) (fin_its st j) ↔ finOk o c = true) ∧
    ∀ q : Fin 8, xFinal (fin_V (fin_base st j) (rFp st) o c) (fin_its st j)
      (fin_base st j + 16 + 3 * (7 - q.val) + 2) = fin_fw o c q.val

theorem fin_tcLdWait (st : Fin 2) (j : Fin 8) :
    Assumptions.tcLd.tcLdWait (Site.fld st j).pc = true := by
  apply corr_tcLdWait
  fin_cases st <;> fin_cases j <;> decide

/-- Prove `fin_ChunkOk` of a chunk by evaluation and the audited wait. -/
macro "fin_chunk_tac" : tactic => `(tactic| (
  refine ⟨?_, fun o c => ⟨?_, fun q => by fin_cases q <;> rfl⟩⟩
  · simp only [fin_check, fin_tcLdWait, Bool.and_true]
    decide +kernel
  · simp only [fin_its, fin_base, fin_P, rFp, fin_items, List.range, List.range.loop,
      List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_nil, List.cons_append,
      List.nil_append, List.append_nil, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two,
      Fin.reduceFinMk, Fin.coe_ofNat_eq_mod, Nat.reduceMod, ↓reduceIte, Nat.reduceAdd,
      Nat.reduceMul,
      Nat.reduceSub, Nat.reduceEqDiff]
    simp only [xCond, XItem.cond, OItem.cond, XItem.upd, XItem.vals, OItem.vals, List.foldl, fin_V,
      Function.update_apply, Nat.reduceAdd, Nat.reduceMul, Nat.reduceSub, Nat.reduceEqDiff,
      ite_false, ite_true, List.map_cons, List.map_nil, List.getD_cons_zero, List.getD_cons_succ,
      fin_mulF, fin_unpack_iff, finOk, chunkOk, prodV, fin_okVal_eq, List.range, List.range.loop,
      List.all_cons, List.all_nil, Bool.and_eq_true, beq_iff_eq, fin_toBool, Bool.and_true]
    constructor <;> intro h <;> simp only [h, and_self]))

theorem fin_chunk_0_0 : fin_ChunkOk 0 0 := by fin_chunk_tac
theorem fin_chunk_0_1 : fin_ChunkOk 0 1 := by fin_chunk_tac
theorem fin_chunk_0_2 : fin_ChunkOk 0 2 := by fin_chunk_tac
theorem fin_chunk_0_3 : fin_ChunkOk 0 3 := by fin_chunk_tac
theorem fin_chunk_0_4 : fin_ChunkOk 0 4 := by fin_chunk_tac
theorem fin_chunk_0_5 : fin_ChunkOk 0 5 := by fin_chunk_tac
theorem fin_chunk_0_6 : fin_ChunkOk 0 6 := by fin_chunk_tac
theorem fin_chunk_0_7 : fin_ChunkOk 0 7 := by fin_chunk_tac
theorem fin_chunk_1_0 : fin_ChunkOk 1 0 := by fin_chunk_tac
theorem fin_chunk_1_1 : fin_ChunkOk 1 1 := by fin_chunk_tac
theorem fin_chunk_1_2 : fin_ChunkOk 1 2 := by fin_chunk_tac
theorem fin_chunk_1_3 : fin_ChunkOk 1 3 := by fin_chunk_tac
theorem fin_chunk_1_4 : fin_ChunkOk 1 4 := by fin_chunk_tac
theorem fin_chunk_1_5 : fin_ChunkOk 1 5 := by fin_chunk_tac
theorem fin_chunk_1_6 : fin_ChunkOk 1 6 := by fin_chunk_tac
theorem fin_chunk_1_7 : fin_ChunkOk 1 7 := by fin_chunk_tac

theorem fin_chunk (st : Fin 2) (j : Fin 8) : fin_ChunkOk st j := by
  fin_cases st <;> fin_cases j
  exacts [fin_chunk_0_0, fin_chunk_0_1, fin_chunk_0_2, fin_chunk_0_3, fin_chunk_0_4,
    fin_chunk_0_5, fin_chunk_0_6, fin_chunk_0_7, fin_chunk_1_0, fin_chunk_1_1, fin_chunk_1_2,
    fin_chunk_1_3, fin_chunk_1_4, fin_chunk_1_5, fin_chunk_1_6, fin_chunk_1_7]

/-- The decidable facts of a chunk, one by one. -/
theorem fin_parts (st : Fin 2) (j : Fin 8) :
    fin_ldAt (Site.fld st j).pc (fin_lds st j) (rTm st j) = true ∧
    xCodeB kernel ((Site.fld st j).pc + 1) (fin_its st j) = true ∧
    xLocalB (fin_its st j) = true ∧
    xReadsB (rFp st :: fin_lds st j) (fin_its st j) = true ∧
    fin_stAt ((Site.fld st j).pc + 33) (fin_fsrcs st j 0) = true ∧
    fin_stAt ((Site.fld st j).pc + 34) (fin_fsrcs st j 1) = true ∧
    (Site.fst st j 0 0).pc = (Site.fld st j).pc + 33 ∧
    (Site.fst st j 1 0).pc = (Site.fld st j).pc + 34 ∧
    Assumptions.tcLd.tcLdWait (Site.fld st j).pc = true ∧
    (∀ r ∈ fin_keys st, r ∉ xWrites (fin_its st j) ∧ r ∉ fin_lds st j) ∧
    (∀ q < 8, fin_base st j + 16 + 3 * (7 - q) + 2 ∈ xWrites (fin_its st j)) ∧
    ∀ r ∈ fin_lds st j, r ≠ rFp st := by
  have h := (fin_chunk st j).1
  simp only [fin_check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not, List.mem_range,
    bne_iff_ne, ne_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩ :=
    h
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩

theorem fin_code_fld (st : Fin 2) (j : Fin 8) :
    kernel.code[(Site.fld st j).pc]? =
      some ⟨none, .tcLd (fin_lds st j) (rTm st j) .s32x32b none⟩ :=
  fin_ldAt_spec (fin_parts st j).1

theorem fin_code_fldW (st : Fin 2) (j : Fin 8) :
    kernel.code[(Site.fldW st j).pc]? =
      some ⟨none, .tcLd (fin_lds st j) (rTm st j) .s32x32b none⟩ :=
  fin_code_fld st j

theorem fin_wait (st : Fin 2) (j : Fin 8) : asms.any (·.tcLdWait (Site.fld st j).pc) = true :=
  List.any_eq_true.mpr ⟨_, by simp [asms, Assumptions.all], (fin_parts st j).2.2.2.2.2.2.2.2.1⟩

theorem fin_pc_fst (st : Fin 2) (j : Fin 8) (h : Fin 2) (el : Fin 4) :
    (Site.fst st j h el).pc = (Site.fld st j).pc + 33 + h.val := by
  have hp := fin_parts st j
  have e : (Site.fst st j h el).pc = (Site.fst st j h 0).pc := rfl
  rw [e]
  rcases (by omega : h.val = 0 ∨ h.val = 1) with hh | hh
  · obtain rfl : h = 0 := Fin.ext hh
    rw [hp.2.2.2.2.2.2.1]; rfl
  · obtain rfl : h = 1 := Fin.ext hh
    rw [hp.2.2.2.2.2.2.2.1]; rfl

theorem fin_code_fst (st : Fin 2) (j : Fin 8) (h : Fin 2) (el : Fin 4) :
    ∃ b w off, kernel.code[(Site.fst st j h el).pc]? =
      some ⟨none, .mem (fin_stm b w off (fin_fsrcs st j h))⟩ := by
  have hp := fin_parts st j
  rw [fin_pc_fst]
  rcases (by omega : h.val = 0 ∨ h.val = 1) with hh | hh
  · obtain rfl : h = 0 := Fin.ext hh
    exact fin_stAt_spec hp.2.2.2.2.1
  · obtain rfl : h = 1 := Fin.ext hh
    exact fin_stAt_spec hp.2.2.2.2.2.1

theorem fin_rFld (st : Fin 2) (j : Fin 8) (p : Fin 16) : rFld st j p = fin_base st j + p.val := by
  unfold rFld regAt
  rw [fin_code_fld]
  have hp := p.isLt
  simp [opRegs, fin_lds, List.getD_eq_getElem?_getD, List.getElem?_append_left, hp]

theorem fin_rFw (st : Fin 2) (j : Fin 8) (q : Fin 8) :
    rFw st j q = fin_base st j + 16 + 3 * (7 - q.val) + 2 := by
  unfold rFw regAt
  obtain ⟨b, w, off, hc⟩ := fin_code_fst st j ⟨q.val / 4, by omega⟩ 0
  rw [hc]
  fin_cases q <;> simp [opRegs, fin_stm, fin_fsrcs, opndRegs]

theorem fin_pc_ge (st : Fin 2) (j : Fin 8) : 3700 ≤ (Site.fld st j).pc := by
  fin_cases st <;> fin_cases j <;> decide

theorem fin_pc_next (st : Fin 2) (j : Fin 8) (hj : j.val + 1 < 8) :
    (Site.fld st ⟨j.val + 1, hj⟩).pc = (Site.fld st j).pc + 35 := by
  have h : ∀ st : Fin 2, ∀ j : Fin 8, j.val + 1 < 8 →
      Ref.Sites.tmemLoad.getD (24 + 8 * st.val + (j.val + 1)) 0 =
        Ref.Sites.tmemLoad.getD (24 + 8 * st.val + j.val) 0 + 35 := by decide
  exact h st j hj

theorem fin_pc_fence (st : Fin 2) : (Site.fence st).pc = (Site.fld st 7).pc + 35 := by
  fin_cases st <;> decide

theorem fin_lds_nodup (st : Fin 2) (j : Fin 8) : (fin_lds st j).Nodup :=
  List.Nodup.map (fun _ _ h => Nat.add_left_cancel h) List.nodup_range

theorem fin_its_length (st : Fin 2) (j : Fin 8) : (fin_its st j).length = 32 := rfl

theorem fin_rTm_mem (L : Launch) (g : Nat) (st : Fin 2) (j : Fin 8) :
    (rTm st j, b32 (tmem L g (256 + 128 * st.val + 16 * j.val))) ∈ setupRegs L g := by
  fin_cases st <;> fin_cases j <;> simp [setupRegs]

/-! ### The registers of the final sites -/

section Regs
variable (L : Launch) (g i tt : Nat) (aw : Value) (a : ℝ) (o : List Value) (st : Fin 2)
  (j : Fin 8)

set_option maxRecDepth 8192

theorem fin_regs_fld : regsOf L g ⟨.fld st j, i, tt, aw, a, o⟩ = fin_P1 L g i aw st := by
  simp only [regsOf, innerRegs, fin_P1, fcPair, List.append_assoc]

theorem fin_regs_fldW : regsOf L g ⟨.fldW st j, i, tt, aw, a, o⟩ =
    fin_P1 L g i aw st ++ (List.finRange 16).map fun p => (rFld st j p, o.getD p.val (b32 0)) := by
  simp only [regsOf, innerRegs, fin_P1, fcPair, List.append_assoc, List.cons_append,
    List.nil_append]

theorem fin_regs_fst (h : Fin 2) (el : Fin 4) : regsOf L g ⟨.fst st j h el, i, tt, aw, a, o⟩ =
    fin_P1 L g i aw st ++ (List.finRange 8).map fun q =>
      (rFw st j q, fin_fw o (joinValue (recipV aw) (recipV aw)) q.val) := by
  simp only [regsOf, innerRegs, fin_P1, fcPair, fw, fin_fw, List.append_assoc, List.cons_append,
    List.nil_append]

theorem fin_regs_fence : regsOf L g ⟨.fence st, i, tt, aw, a, o⟩ =
    setupRegs L g ++ itemRegs L g i ++ [(rOneF, b32 1)] := by
  simp only [regsOf, innerRegs, List.append_assoc]

end Regs

/-! ### The steps -/

/-- The wait of a hooked load whose successor a run of local steps reaches, or whose thread is
dead. -/
theorem fin_stepAt_wait {d : D} {ds : List Nat} {ta : Nat}
    (hcode : kernel.code[d.site.pc]? = some ⟨none, .tcLd ds ta .s32x32b none⟩)
    (hwait : ∀ {t}, AtD L g d t → Inv L g d →
      asms.any (·.tcLdWait t.pc) = true ∧ t.sub ≠ 0)
    (hstep : ∀ {t}, AtD L g d t → Inv L g d →
      (∃ d' n t', next L g d ⟨d.site.pc, .tc .waitLd⟩ = some (some d') ∧
        run kernel asms L g n { PTX.next t with sub := 0 } = some t' ∧ AtD L g d' t' ∧
        Inv L g d') ∨
      (next L g d ⟨d.site.pc, .tc .waitLd⟩ = none ∧
        Core.Machine.Dead (K := kernel) (A := asms) (L := L) (g := g)
          { PTX.next t with sub := 0 })) :
    (machine L g).StepAt d where
  site := fun _ => ⟨_, hcode, rfl, fun _ _ => rfl⟩
  step := by
    intro t e u ins ha hi hc hf
    obtain rfl := Option.some.inj (hc.symm.trans hcode)
    obtain ⟨hw, hsub⟩ := hwait ha hi
    obtain ⟨rfl, rfl⟩ := fires_tcLd_wait hw hsub hf
    rcases hstep ha hi with ⟨d', n, t', hn, hr, ha', hi'⟩ | ⟨hn, hd⟩
    · exact .inl (.inr ⟨d', t', hn, run_rtg hr,
        SiteMachine.good_of_atD (C := machine L g) ha' hi'⟩)
    · exact .inr ⟨hn, hd⟩

/-- **A final load**: it loads the stage's columns `256 + 128 st + 16 j …` and stays at the
instruction for its implicit wait, with the loaded words as the chunk. -/
theorem step_fld (st : Fin 2) (j : Fin 8) (d : D) (hs : d.site = .fld st j) :
    (machine L g).StepAt d := by
  obtain ⟨s, i, tt, aw, a, o⟩ := d
  simp only at hs; subst hs
  refine stepAt_tcLdLoad (fin_code_fld st j) (fun _ _ => rfl) (fun _ h => by cases h) ?_ ?_
  · intro t hat _
    have hreg := hat.2.2.2.2
    rw [fin_regs_fld, fin_holds_iff] at hreg
    refine ⟨by rw [atD_pc hat]; exact fin_wait st j, atD_sub hat,
      tmem L g (256 + 128 * st.val + 16 * j.val),
      hreg _ (List.mem_append_left _ (List.mem_append_left _ (fin_rTm_mem L g st j))), ?_⟩
    have hk : kOf L g < 4 := Nat.mod_lt _ (by decide)
    have := st.isLt
    have := j.isLt
    simp only [tmem]
    omega
  · intro t ad vals hat hi _ hlen
    have hreg := hat.2.2.2.2
    rw [fin_regs_fld] at hreg
    have hP := fin_parts st j
    obtain ⟨-, -, hacc, hfl⟩ := fin_setRegs_skel (PTX.next t) (fin_lds st j) vals
    have hpc0 : t.pc = (Site.fldW st j).pc := atD_pc hat
    refine Step.Post.here (d' := (⟨.fldW st j, i, tt, aw, a, vals⟩ : D)) rfl
      ⟨hpc0, rfl, hacc.trans (atD_acc (t := t) hat), hfl.trans (atD_fault (t := t) hat),
        ?_⟩ (by inv_tac hi)
    show Holds (setRegs (PTX.next t) (fin_lds st j) vals).regs _
    rw [fin_regs_fldW, fin_holds_append]
    refine ⟨fin_holds_frame hreg fun r hr => ?_, ?_⟩
    · rw [fin_keys_eq] at hr
      exact fin_setRegs_other _ _ _ (hP.2.2.2.2.2.2.2.2.2.1 r hr).2
    · rw [fin_holds_iff]
      intro p hp
      obtain ⟨q, -, rfl⟩ := List.mem_map.mp hp
      have hq := fin_setRegs_get (PTX.next t) (fin_lds st j) vals (fin_lds_nodup st j) hlen q
        (by simp [fin_lds])
      simp only [fin_lds, List.getElem_map, List.getElem_range] at hq
      rw [fin_rFld]
      exact hq

/-- **The wait of a final load**: the packs, products, unpacks and conversions of the chunk
reach its first store when they succeed (`finOk`); otherwise the thread is dead. -/
theorem step_fldW (st : Fin 2) (j : Fin 8) (d : D) (hs : d.site = .fldW st j) :
    (machine L g).StepAt d := by
  obtain ⟨s, i, tt, aw, a, o⟩ := d
  simp only at hs; subst hs
  refine fin_stepAt_wait (fin_code_fldW st j)
    (fun hat _ => ⟨by rw [atD_pc hat]; exact fin_wait st j,
      by rw [atD_sub hat]; simp [Site.sub]⟩) ?_
  intro t hat hi
  have hP := fin_parts st j
  have hC := (fin_chunk st j).2 o (joinValue (recipV aw) (recipV aw))
  have hreg := hat.2.2.2.2
  rw [fin_regs_fldW, fin_holds_append] at hreg
  have hpc : ({ PTX.next t with sub := 0 } : TState).pc = (Site.fld st j).pc + 1 := by
    simp only [PTX.next, atD_pc hat]; rfl
  have hd : ∀ r ∈ rFp st :: fin_lds st j, ({ PTX.next t with sub := 0 } : TState).regs r =
      some (fin_V (fin_base st j) (rFp st) o (joinValue (recipV aw) (recipV aw)) r) := by
    intro r hr
    simp only [PTX.next]
    simp only [fin_holds_iff] at hreg
    rcases List.mem_cons.mp hr with rfl | hr
    · rw [hreg.1 (rFp st, joinValue (recipV aw) (recipV aw))
        (List.mem_append_right _ (by simp))]
      simp [fin_V]
    · have hne := hP.2.2.2.2.2.2.2.2.2.2.2 r hr
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hr
      have hp16 := List.mem_range.mp hp
      have h2 := hreg.2 (rFld st j ⟨p, hp16⟩, o.getD p (b32 0))
        (List.mem_map.mpr ⟨⟨p, hp16⟩, List.mem_finRange _, rfl⟩)
      rw [fin_rFld] at h2
      rw [h2]
      simp [fin_V, hne]
  have hx := xRun (K := kernel) (A := asms) (L := L) (g := g) (fin_its st j)
    (fin_V (fin_base st j) (rFp st) o (joinValue (recipV aw) (recipV aw)))
    (rFp st :: fin_lds st j) { PTX.next t with sub := 0 } (by rw [hpc]; exact hP.2.1)
    (atD_fault (t := t) hat) hd hP.2.2.2.1 (fin_xReq _ _ _ _ _) hP.2.2.1
    (fin_xrules L g _ _ _ _ _ _ (by rw [hpc]; have := fin_pc_ge st j; omega)
      fun _ h => h)
  by_cases hok : finOk o (joinValue (recipV aw) (recipV aw)) = true
  · obtain ⟨t', hrun, hpc', hsub', hacc', hf', hfr, hw⟩ := hx.1 (hC.1.2 hok)
    refine .inl ⟨(⟨.fst st j 0 0, i, tt, aw, a, o⟩ : D), _, t', ?_, hrun,
      ⟨?_, ?_, ?_, ?_, ?_⟩,
      by inv_tac hi⟩
    · simp [next, fcPair, hok]
    · rw [hpc', hpc, fin_its_length, fin_pc_fst]; rfl
    · rw [hsub']; rfl
    · rw [hacc']; exact atD_acc (t := t) hat
    · rw [hf']; exact atD_fault (t := t) hat
    · rw [fin_regs_fst, fin_holds_append]
      refine ⟨fin_holds_frame hreg.1 fun r hr => ?_, ?_⟩
      · rw [fin_keys_eq] at hr
        rw [hfr r (hP.2.2.2.2.2.2.2.2.2.1 r hr).1]
        rfl
      · rw [fin_holds_iff]
        intro p hp
        obtain ⟨q, -, rfl⟩ := List.mem_map.mp hp
        rw [fin_rFw, hw _ (List.mem_append_left _ (hP.2.2.2.2.2.2.2.2.2.2.1 q.val q.isLt)),
          hC.2 q]
  · refine .inr ⟨by simp [next, fcPair, hok], hx.2 fun h => hok (hC.1.1 h)⟩

theorem fin_fsrcs_length (st : Fin 2) (j : Fin 8) (h : Fin 2) : (fin_fsrcs st j h).length = 4 :=
  rfl

/-- The registers of the next chunk's load or of the fence are among a store's. -/
theorem fin_holds_P1 {R : Nat → Option Value} {L : Launch} {g i : Nat} {aw : Value}
    {st : Fin 2} {l : List (Nat × Value)} (h : Holds R (fin_P1 L g i aw st ++ l)) :
    Holds R (fin_P1 L g i aw st) ∧
      Holds R (setupRegs L g ++ itemRegs L g i ++ [(rOneF, b32 1)]) := by
  rw [fin_holds_append] at h
  refine ⟨h.1, ?_⟩
  have h1 := h.1
  rw [fin_holds_iff] at h1 ⊢
  intro p hp
  apply h1
  simp only [fin_P1, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hp ⊢
  tauto

/-- **An element of a final store**: the next element, the chunk's second store, the next
chunk's load or the proxy fence follows. -/
theorem step_fst (st : Fin 2) (j : Fin 8) (h : Fin 2) (el : Fin 4) (d : D)
    (hs : d.site = .fst st j h el) : (machine L g).StepAt d := by
  obtain ⟨s, i, tt, aw, a, o⟩ := d
  simp only at hs; subst hs
  obtain ⟨b, w, off, hc⟩ := fin_code_fst st j h el
  by_cases hel : el.val + 1 < 4
  · refine stepAt_vecStore (dMid := (⟨.fst st j h ⟨el.val + 1, hel⟩, i, tt, aw, a, o⟩ : D))
      (d' := (⟨.fst st j h el, i, tt, aw, a, o⟩ : D)) (path := []) hc rfl rfl (fun _ _ => rfl)
      checkCodeTable_nil ?_ ?_
    · intro t e hat hi _ _
      have hsub : t.sub = el.val := atD_sub hat
      refine ⟨by simp [machine, next, hel], ⟨by rw [atD_pc hat]; rfl, by simp [hsub, Site.sub],
        atD_acc (t := t) hat, atD_fault (t := t) hat, ?_⟩, by inv_tac hi⟩
      have hreg := hat.2.2.2.2
      rw [fin_regs_fst] at hreg ⊢
      exact hreg
    · intro t e hat _ hn _
      have hsub : t.sub = el.val := atD_sub hat
      simp only [fin_stm, fin_fsrcs_length, hsub] at hn
      omega
  · obtain rfl : el = 3 := Fin.ext (by omega)
    have hpc := fin_pc_fst st j h 3
    have hrs := fin_regs_fst L g i tt aw a o st j h 3
    rcases (by omega : h.val = 0 ∨ h.val = 1) with hh | hh
    · obtain rfl : h = 0 := Fin.ext hh
      refine stepAt_vecStore (dMid := (⟨.fst st j 0 3, i, tt, aw, a, o⟩ : D))
        (d' := (⟨.fst st j 1 0, i, tt, aw, a, o⟩ : D)) (path := []) hc rfl rfl
        (fun _ _ => rfl) checkCodeTable_nil ?_ ?_
      · intro t e hat _ hn _
        have hsub : t.sub = 3 := atD_sub hat
        simp only [fin_stm, fin_fsrcs_length, hsub] at hn
        omega
      · intro t e hat hi _ _
        have hreg := hat.2.2.2.2
        rw [hrs] at hreg
        refine ⟨by simp [machine, next], _, rfl, ⟨?_, rfl, atD_acc (t := t) hat,
          atD_fault (t := t) hat, ?_⟩, by inv_tac hi⟩
        · show t.pc + 1 = _
          rw [atD_pc hat, hpc, fin_pc_fst]; rfl
        · show Holds t.regs _
          rw [fin_regs_fst]
          exact hreg
    · obtain rfl : h = 1 := Fin.ext hh
      by_cases hj : j.val + 1 < 8
      · refine stepAt_vecStore (dMid := (⟨.fst st j 1 3, i, tt, aw, a, o⟩ : D))
          (d' := (⟨.fld st ⟨j.val + 1, hj⟩, i, tt, aw, a, o⟩ : D)) (path := []) hc rfl rfl
          (fun _ _ => rfl) checkCodeTable_nil ?_ ?_
        · intro t e hat _ hn _
          have hsub : t.sub = 3 := atD_sub hat
          simp only [fin_stm, fin_fsrcs_length, hsub] at hn
          omega
        · intro t e hat hi _ _
          have hreg := hat.2.2.2.2
          rw [hrs] at hreg
          refine ⟨by simp [machine, next, hj], _, rfl, ⟨?_, rfl, atD_acc (t := t) hat,
            atD_fault (t := t) hat, ?_⟩, by inv_tac hi⟩
          · show t.pc + 1 = _
            rw [atD_pc hat, hpc, fin_pc_next st j hj]; rfl
          · show Holds t.regs _
            rw [fin_regs_fld]
            exact (fin_holds_P1 hreg).1
      · obtain rfl : j = 7 := Fin.ext (by omega)
        refine stepAt_vecStore (dMid := (⟨.fst st 7 1 3, i, tt, aw, a, o⟩ : D))
          (d' := (⟨.fence st, i, tt, aw, a, o⟩ : D)) (path := []) hc rfl rfl
          (fun _ _ => rfl) checkCodeTable_nil ?_ ?_
        · intro t e hat _ hn _
          have hsub : t.sub = 3 := atD_sub hat
          simp only [fin_stm, fin_fsrcs_length, hsub] at hn
          omega
        · intro t e hat hi _ _
          have hreg := hat.2.2.2.2
          rw [hrs] at hreg
          refine ⟨by simp [machine, next], _, rfl, ⟨?_, rfl, atD_acc (t := t) hat,
            atD_fault (t := t) hat, ?_⟩, by inv_tac hi⟩
          · show t.pc + 1 = _
            rw [atD_pc hat, hpc, fin_pc_fence]; rfl
          · show Holds t.regs _
            rw [fin_regs_fence]
            exact (fin_holds_P1 hreg).2

end

end

end PTX.Kernels.FlashAttn4Fwd.Proof.Correction
