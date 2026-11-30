-- SPDX-License-Identifier: Apache-2.0
module

public import Lemmas.V5.Machine
public import Lemmas.V5.SiteStep.Matrix
public import Lemmas.V5.Cert.UnrollCheck
public import Lemmas.V5.Cert.ShardLookup
public import Lemmas.V5.Core.Values

@[expose] public section

/-! # Warp-matrix sites, value rebuilding, and trailing local paths

Each step consumes one event. A supplier's `ldmatrix` read and its fragment exchange,
or its `stmatrix` exchange and write, can use distinct abstract states at the same PC.
An empty local path connects such states directly. -/

namespace PTX.V5.Step

open PTX PTX.V5.Core PTX.V5.Cert

noncomputable section

/-! ## Received bytes, destination values, and bf16 pairs -/

/-- The values that `k` destination registers of `w` bits receive from the bytes `recv` of a
matrix event (`afterMatrix`). -/
def matrixVals (w k : Nat) (recv : List (Option Byte)) : Exec (List Value) :=
  if recv.length = k * (w / 8) then
    ((List.range k).map fun r => (recv.drop (r * (w / 8))).take (w / 8)).mapM (rebuild 3)
  else throw .typeMismatch

/-- The state after a matrix event, split by the values its received bytes rebuild into. -/
theorem afterMatrix_eq (t : TState) (w : Nat) (ds : List Nat) (recv : List (Option Byte)) :
    afterMatrix t w ds recv = match matrixVals w ds.length recv with
      | .ok vs => next (setRegs { t with sub := 0, acc := [] } ds vs)
      | .error f => { t with fault := some f } := by
  unfold afterMatrix matrixVals
  dsimp only
  split
  · split <;> simp_all
  · rfl

/-- Received bytes that rebuild into `vs` advance to the next instruction writing `ds`. -/
theorem afterMatrix_ok {t : TState} {w : Nat} {ds : List Nat} {recv : List (Option Byte)}
    {vs : List Value} (h : matrixVals w ds.length recv = .ok vs) :
    afterMatrix t w ds recv = next (setRegs { t with sub := 0, acc := [] } ds vs) := by
  rw [afterMatrix_eq, h]

/-- Received bytes that do not rebuild leave the thread with a pending fault. -/
theorem afterMatrix_fault {t : TState} {w : Nat} {ds : List Nat} {recv : List (Option Byte)}
    {f : Fault} (h : matrixVals w ds.length recv = .error f) :
    afterMatrix t w ds recv = { t with fault := some f } := by
  rw [afterMatrix_eq, h]

/-- A list of fallible computations succeeds with `vs` iff each element succeeds pairwise. -/
theorem mapM_ok_iff {α β : Type} {f : α → Exec β} : ∀ {l : List α} {vs : List β},
    l.mapM f = .ok vs ↔ List.Forall₂ (fun a v => f a = .ok v) l vs
  | [], vs => by
    rw [List.mapM_nil]
    constructor
    · intro h; cases h; exact .nil
    · intro h; cases h; rfl
  | a :: l, vs => by
    rw [List.mapM_cons]
    cases ha : f a with
    | error f' =>
      constructor
      · intro h; cases h
      · intro h; cases h with | cons h1 _ => rw [ha] at h1; cases h1
    | ok b =>
      cases hl : l.mapM f with
      | error f' =>
        constructor
        · intro h; cases h
        · intro h
          cases h with
          | cons h1 h2 => rw [mapM_ok_iff.mpr h2] at hl; cases hl
      | ok bs =>
        constructor
        · intro h
          cases h
          exact .cons ha (mapM_ok_iff.mp hl)
        · intro h
          cases h with
          | cons h1 h2 =>
            rw [ha] at h1; cases h1
            rw [mapM_ok_iff.mpr h2] at hl; cases hl
            rfl

/-- Received bytes that rebuild give one value per destination, from `k * (w / 8)` bytes. -/
theorem matrixVals_length {w k : Nat} {recv : List (Option Byte)} {vs : List Value}
    (h : matrixVals w k recv = .ok vs) : vs.length = k ∧ recv.length = k * (w / 8) := by
  unfold matrixVals at h
  split at h
  · rename_i hl
    have := (mapM_ok_iff.mp h).length_eq
    simp at this
    exact ⟨this.symm, hl⟩
  · cases h

/-- Destination `r` is rebuilt from its own `w / 8` received bytes. -/
theorem matrixVals_get {w k : Nat} {recv : List (Option Byte)} {vs : List Value}
    (h : matrixVals w k recv = .ok vs) {r : Nat} {v : Value} (hv : vs[r]? = some v) :
    rebuild 3 ((recv.drop (r * (w / 8))).take (w / 8)) = .ok v := by
  unfold matrixVals at h
  split at h
  · have h2 := mapM_ok_iff.mp h
    have hr : r < vs.length := by
      by_contra hc
      rw [List.getElem?_eq_none (by omega)] at hv
      cases hv
    have hk : r < k := by
      have := h2.length_eq
      simp at this
      omega
    have h3 := (List.forall₂_iff_get.mp h2).2 r (by simpa using hk) hr
    simp only [List.get_eq_getElem, List.getElem_map, List.getElem_range] at h3
    rw [List.getElem?_eq_getElem hr] at hv
    cases hv
    exact h3
  · cases h

/-- Four 32-bit destinations (`ldmatrix.x4`, `mma.m16n8k16`): 16 received bytes. -/
theorem matrixVals_x4 {recv : List (Option Byte)} {vs : List Value} :
    matrixVals 32 4 recv = .ok vs ↔ recv.length = 16 ∧ ∃ v0 v1 v2 v3, vs = [v0, v1, v2, v3] ∧
      rebuild 3 (recv.take 4) = .ok v0 ∧ rebuild 3 ((recv.drop 4).take 4) = .ok v1 ∧
      rebuild 3 ((recv.drop 8).take 4) = .ok v2 ∧ rebuild 3 ((recv.drop 12).take 4) = .ok v3 := by
  unfold matrixVals
  split
  · rename_i hl
    rw [mapM_ok_iff]
    simp only [show List.range 4 = [0, 1, 2, 3] from rfl, List.map_cons, List.map_nil,
      Nat.reduceDiv, Nat.reduceMul, List.drop_zero]
    constructor
    · intro h
      rcases h with _ | ⟨h0, _ | ⟨h1, _ | ⟨h2, _ | ⟨h3, _ | _⟩⟩⟩⟩
      exact ⟨hl, _, _, _, _, rfl, h0, h1, h2, h3⟩
    · rintro ⟨-, v0, v1, v2, v3, rfl, h0, h1, h2, h3⟩
      exact .cons h0 (.cons h1 (.cons h2 (.cons h3 .nil)))
  · rename_i hl
    constructor
    · intro h; cases h
    · rintro ⟨h, -⟩; exact absurd h hl

/-- One 32-bit destination (`movmatrix`): 4 received bytes. -/
theorem matrixVals_x1 {recv : List (Option Byte)} {vs : List Value} :
    matrixVals 32 1 recv = .ok vs ↔
      recv.length = 4 ∧ ∃ v, vs = [v] ∧ rebuild 3 recv = .ok v := by
  unfold matrixVals
  split
  · rename_i hl
    rw [mapM_ok_iff]
    simp only [show List.range 1 = [0] from rfl, List.map_cons, List.map_nil,
      Nat.reduceDiv, Nat.reduceMul, List.drop_zero]
    have ht : recv.take 4 = recv := List.take_of_length_le (by omega)
    rw [ht]
    constructor
    · intro h
      rcases h with _ | ⟨h0, _ | _⟩
      exact ⟨by omega, _, rfl, h0⟩
    · rintro ⟨-, v, rfl, h0⟩
      exact .cons h0 .nil
  · rename_i hl
    constructor
    · intro h; cases h
    · rintro ⟨h, -⟩; exact absurd (by omega) hl

/-- The 32-bit packed register value holding bf16 payloads `lo` (low half) and `hi`. -/
def bf16Pair (lo hi : ℝ) : Value := .pair (.float .bf16 lo) (.float .bf16 hi)

/-- Four bytes of two bf16 payloads rebuild to their packed pair. -/
theorem rebuild_bf16Pair (lo hi : ℝ) :
    rebuild 3 [some (.float .bf16 lo, 0), some (.float .bf16 lo, 1),
      some (.float .bf16 hi, 0), some (.float .bf16 hi, 1)] = .ok (bf16Pair lo hi) := by
  simp [rebuild, rebuild.halves, bf16Pair, Value.bytes, FloatFmt.bytes, Value.toBytes,
    Value.byteAt, intByte, List.range_succ, bind, Except.bind, pure, Except.pure]

/-! ## The accumulator between the two events of `ldmatrix` and `stmatrix` -/

/-- The accumulator kept between the two sub-steps of `ldmatrix` or `stmatrix`. -/
def rowVals (bs : List (Option Byte)) : List Value := bs.filterMap fun b => b.map byteValue

/-- The byte of a byte's value is the byte. -/
theorem valueByte_byteValue (b : Byte) : valueByte (byteValue b) = some b := rfl

/-- The bytes read back from the accumulator are the known bytes of the row. -/
theorem rowVals_bytes (bs : List (Option Byte)) :
    (rowVals bs).filterMap valueByte = bs.reduceOption := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    cases b with
    | none => simpa [rowVals, List.reduceOption] using ih
    | some b =>
      simp only [rowVals, List.reduceOption, List.filterMap_cons, Option.map_some,
        valueByte_byteValue, id_eq] at ih ⊢
      rw [ih]

/-- A list of known bytes equals the `some`-mapped list of its reduced bytes. -/
theorem reduceOption_all {α : Type} {bs : List (Option α)} (h : bs.all Option.isSome = true) :
    bs.reduceOption.map some = bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    cases b with
    | none => simp at h
    | some b =>
      simp only [List.all_cons, Option.isSome_some, Bool.true_and] at h
      simp only [List.reduceOption, List.filterMap_cons, id_eq, List.map_cons] at ih ⊢
      rw [ih h]

/-- The bytes an `ldmatrix` lane contributes at its matrix event are the bytes it read. -/
theorem rowVals_own {bs : List (Option Byte)} (h : bs.all Option.isSome = true) :
    ((rowVals bs).filterMap valueByte).map some = bs := by
  rw [rowVals_bytes, reduceOption_all h]

/-- A lane of a 32-row matrix load or store (`.x4.m8n8`) always supplies a row address. -/
theorem laneOf_lt_rows {L : Launch} {g : Nat} {m : MatrixMove} (h : m.num * m.rows = 32) :
    laneOf L g < m.num * m.rows := by
  rw [h]
  exact Nat.mod_lt _ (by decide)

/-! ## Contributed bytes from register facts -/

/-- The bytes of the values `vs`, in order: what a lane contributes to a matrix event. -/
def ownBytes (vs : List Value) : List (Option Byte) := (vs.flatMap Value.toBytes).map some

/-- `ownBytes` distributes over list append. -/
theorem ownBytes_append (xs ys : List Value) :
    ownBytes (xs ++ ys) = ownBytes xs ++ ownBytes ys := by
  simp [ownBytes]

private def regStep (L : Launch) (g : Nat) (t : TState) (w : Nat) (acc : List (Option Byte))
    (o : Opnd) : Exec (List (Option Byte)) := do
  let v ← readValue L g t w o
  unless v.bytes = w / 8 do throw .typeMismatch
  pure (acc ++ v.toBytes.map some)

private theorem regStep_ok {L : Launch} {g : Nat} {t : TState} {w : Nat}
    {acc : List (Option Byte)} {o : Opnd} {v : Value}
    (h1 : readValue L g t w o = .ok v) (h2 : v.bytes = w / 8) :
    regStep L g t w acc o = .ok (acc ++ v.toBytes.map some) := by
  simp [regStep, h1, h2, bind, Except.bind, pure, Except.pure]

private theorem regBytes_fold {L : Launch} {g : Nat} {t : TState} {w : Nat} :
    ∀ {os : List Opnd} {vs : List Value} (acc0 : List (Option Byte)),
    List.Forall₂ (fun o v => readValue L g t w o = .ok v ∧ v.bytes = w / 8) os vs →
    os.foldlM (regStep L g t w) acc0 = Except.ok (acc0 ++ ownBytes vs)
  | [], _, acc0, h => by
    cases h
    simp [ownBytes, pure, Except.pure]
  | o :: os, _, acc0, h => by
    cases h with
    | cons h1 h2 =>
      rename_i v vs
      rw [List.foldlM_cons, regStep_ok h1.1 h1.2]
      refine (regBytes_fold (acc0 ++ v.toBytes.map some) h2).trans ?_
      simp [ownBytes, List.append_assoc]

/-- Source operands reading as `vs` (each of `w / 8` bytes) contribute `ownBytes vs`. -/
theorem regBytes_ok {L : Launch} {g : Nat} {t : TState} {w : Nat} {os : List Opnd}
    {vs : List Value}
    (h : List.Forall₂ (fun o v => readValue L g t w o = .ok v ∧ v.bytes = w / 8) os vs) :
    regBytes L g t w os = .ok (ownBytes vs) := by
  have := regBytes_fold (L := L) (g := g) (t := t) [] h
  rw [List.nil_append] at this
  exact this

/-- Registers `rs` holding `val r` read as `rs.map val`. -/
theorem forall₂_regs {L : Launch} {g : Nat} {t : TState} {w : Nat} {rs : List Nat}
    {val : Nat → Value}
    (hreg : ∀ r ∈ rs, t.regs r = some (val r)) (hb : ∀ r ∈ rs, (val r).bytes = w / 8) :
    List.Forall₂ (fun o v => readValue L g t w o = .ok v ∧ v.bytes = w / 8)
      (rs.map Opnd.reg) (rs.map val) := by
  induction rs with
  | nil => exact .nil
  | cons r rs ih =>
    refine .cons ⟨?_, hb r (by simp)⟩
      (ih (fun r hr => hreg r (by simp [hr])) (fun r hr => hb r (by simp [hr])))
    simp [readValue, readReg, hreg r (by simp), pure, Except.pure]

/-- Source registers `rs` holding `val r` (each of `w / 8` bytes) contribute `ownBytes`. -/
theorem regBytes_regs {L : Launch} {g : Nat} {t : TState} {w : Nat} {rs : List Nat}
    {val : Nat → Value}
    (hreg : ∀ r ∈ rs, t.regs r = some (val r)) (hb : ∀ r ∈ rs, (val r).bytes = w / 8) :
    regBytes L g t w (rs.map Opnd.reg) = .ok (ownBytes (rs.map val)) :=
  regBytes_ok (forall₂_regs hreg hb)

private theorem take_drop3 {α : Type} (n m : Nat) (l : List α) :
    l.take n ++ (l.drop n).take m ++ l.drop (n + m) = l := by
  rw [← List.drop_drop, List.append_assoc, List.take_append_drop, List.take_append_drop]

/-- An MMA with 32-bit A, B, C registers whose sources read as `vs` contributes `ownBytes vs`. -/
theorem mmaOwn_ok {L : Launch} {g : Nat} {t : TState} {s : MmaSpec} {srcs : List Opnd}
    {vs : List Value}
    (ha : MmaSpec.regBits s.types.a = 32) (hc : MmaSpec.regBits s.types.c = 32)
    (h : List.Forall₂ (fun o v => readValue L g t 32 o = .ok v ∧ v.bytes = 32 / 8) srcs vs) :
    mmaOwn L g t s srcs = .ok (ownBytes vs) := by
  unfold mmaOwn
  simp only [ha, hc]
  obtain ⟨ra, rb, rc, rd⟩ := s.regs
  simp only
  rw [regBytes_ok (List.forall₂_take (ra + rb) h),
    regBytes_ok (List.forall₂_take rc (List.forall₂_drop (ra + rb) h)),
    regBytes_ok (List.forall₂_drop (ra + rb + rc) h)]
  simp only [bind, Except.bind, pure, Except.pure]
  rw [← ownBytes_append, ← ownBytes_append, take_drop3]

/-- `mmaOwn_ok` specialized to source registers `rs` holding 4-byte values `val r`. -/
theorem mmaOwn_regs {L : Launch} {g : Nat} {t : TState} {s : MmaSpec} {rs : List Nat}
    {val : Nat → Value}
    (ha : MmaSpec.regBits s.types.a = 32) (hc : MmaSpec.regBits s.types.c = 32)
    (hreg : ∀ r ∈ rs, t.regs r = some (val r)) (hb : ∀ r ∈ rs, (val r).bytes = 4) :
    mmaOwn L g t s (rs.map Opnd.reg) = .ok (ownBytes (rs.map val)) :=
  mmaOwn_ok ha hc (forall₂_regs hreg hb)

/-! ## The row location of a matrix load or store -/

/-- Row location for a 32-bit shared address register plus offset `off`. -/
theorem matrixRowLoc_bits {L : Launch} {g : Nat} {t : TState} {i : MatrixInstr}
    {win : SharedWindow} {r : Nat} {off : Int} {a : Nat}
    (hsp : i.space = some (.shared win)) (had : i.addr = some ⟨.reg r 32, off⟩)
    (hr : t.regs r = some (b32 a)) (ha : a < 2 ^ 32) :
    matrixRowLoc L g t i =
      if wrapAddr 32 (BitVec.ofNat 64 a) off % 16 = 0 then
        .ok ⟨.shared, g / L.block, wrapAddr 32 (BitVec.ofNat 64 a) off⟩
      else .error .misaligned := by
  have h64 : a < 2 ^ 64 := by omega
  have hb : readBits L g t 32 (.reg r) = .ok (BitVec.ofNat 64 a) := readBits_b32 hr ha
  have hrr : readReg t r = .ok (.bits 32 (BitVec.ofNat 64 a)) := by
    simp [readReg, hr, b32, pure, Except.pure]
  simp only [matrixRowLoc, had, hsp, accessLoc, hrr, hb, toNat_ofNat_lt h64, ha, bind,
    Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw, and_self, ↓reduceIte]

/-- A 32-bit address with offset 0 wraps to itself. -/
theorem wrapAddr_zero {a : Nat} (ha : a < 2 ^ 32) : wrapAddr 32 (BitVec.ofNat 64 a) 0 = a := by
  have h64 : a < 18446744073709551616 := by omega
  have h32 : a < 4294967296 := ha
  simp [wrapAddr, truncBits, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h64, Nat.mod_eq_of_lt h32]

/-- Row location for `[r]` when `r` holds a 16-byte aligned 32-bit shared address `a`. -/
theorem matrixRowLoc_b32 {L : Launch} {g : Nat} {t : TState} {i : MatrixInstr}
    {win : SharedWindow} {r : Nat} {a : Nat}
    (hsp : i.space = some (.shared win)) (had : i.addr = some ⟨.reg r 32, 0⟩)
    (hr : t.regs r = some (b32 a)) (ha : a < 2 ^ 32) (hal : a % 16 = 0) :
    matrixRowLoc L g t i = .ok ⟨.shared, g / L.block, a⟩ := by
  rw [matrixRowLoc_bits (L := L) (g := g) hsp had hr ha, wrapAddr_zero ha]
  simp only [hal, ↓reduceIte]

/-! ## Site-machine combinators for warp-matrix sites -/

variable {mode : SafetyMode} {K : Kernel} {A : List Assumption} {L : Launch} {g : Nat}
  {C : SiteMachine mode K A L g}

/-- The continuation of a matrix site. The transition and invariant can use the received
bytes, and the local path can include guarded operations or assumption hooks. -/
inductive MatrixPost (C : SiteMachine mode K A L g) (d : C.D) (e : Event) (u : TState)
    (path : List (Nat × Instr)) : Prop where
  | follow {d' : C.D} {t' : TState} :
      C.next d e = some (some d') → execPath A L g path u = some t' →
      C.AtD d' t' → C.inv d' → MatrixPost C d e u path
  | unfollow : C.next d e = some none → MatrixPost C d e u path
  | dead : C.next d e = none → UbEnd K A L g u → MatrixPost C d e u path

/-- A receive that sets a fault can take the machine's dead transition. -/
theorem MatrixPost.of_fault {d : C.D} {e : Event} {u : TState} {path : List (Nat × Instr)}
    {f : Fault} (hn : C.next d e = none) (hf : u.fault = some f) :
    MatrixPost C d e u path :=
  .dead hn (Core.Machine.dead_of_fault hf)

private theorem stepAt_matrixOfFire {d : C.D} {gd : Option (Nat × Bool)} {instr : MatrixInstr}
    {path : List (Nat × Instr)}
    (hc : K.code[C.pc d]? = some ⟨gd, .matrix instr⟩)
    (hg : C.inv d → C.guardOk d gd)
    (hpath : checkCodeTable K path)
    (hpost : ∀ {t e u}, C.AtD d t → C.inv d →
      Fires (C.pc d) (eventTmpl A L g t (.matrix instr)) e (some u) →
      MatrixPost C d e u path) : C.StepAt d := by
  refine ⟨fun hi => ⟨_, hc, rfl, hg hi⟩, ?_⟩
  intro t e u ins ht hi hcode hf
  have h := Option.some.inj (hcode.symm.trans hc)
  subst ins
  cases hpost ht hi hf with
  | follow hn hex hat hinv =>
    exact .inl (.inr ⟨_, _, hn, PTX.V5.Core.run_rtg (runPath_generic hpath hex),
      SiteMachine.good_of_atD hat hinv⟩)
  | unfollow hn => exact .inl (.inl hn)
  | dead hn hd => exact .inr ⟨hn, hd⟩

/-- Lift any warp-matrix event template to a site with a certified trailing path. -/
theorem stepAt_matrix {d : C.D} {gd : Option (Nat × Bool)} {instr : MatrixInstr}
    {path : List (Nat × Instr)}
    (hc : K.code[C.pc d]? = some ⟨gd, .matrix instr⟩)
    (hg : C.inv d → C.guardOk d gd)
    (hpath : checkCodeTable K path)
    (hpost : ∀ {t e u}, C.AtD d t → C.inv d →
      Fires (C.pc d) (matrixTmpl L g t instr) e (some u) →
      MatrixPost C d e u path) : C.StepAt d :=
  stepAt_matrixOfFire hc hg hpath hpost

/-- For `mma.sync`, discharge the continuation directly on the supplied and received bytes. -/
theorem stepAt_mma {d : C.D} {gd : Option (Nat × Bool)} {instr : MatrixInstr} {s : MmaSpec}
    {path : List (Nat × Instr)}
    (hc : K.code[C.pc d]? = some ⟨gd, .matrix instr⟩)
    (hg : C.inv d → C.guardOk d gd)
    (hb : L.block % 32 = 0) (hr : instr.rule = some .threadMma) (hop : instr.op = .mma s)
    (hpath : checkCodeTable K path)
    (hown : ∀ {t}, C.AtD d t → C.inv d →
      ∃ own, mmaOwn L g t s instr.srcs = .ok own)
    (hpost : ∀ {t own}, C.AtD d t → C.inv d → mmaOwn L g t s instr.srcs = .ok own →
      ∀ recv, MatrixPost C d ⟨C.pc d, .matrix (.mma s) own recv⟩
        (afterMatrix t (MmaSpec.regBits s.types.d) instr.dsts recv) path) : C.StepAt d := by
  apply stepAt_matrixOfFire hc hg hpath
  intro t e u ht hi hf
  obtain ⟨own, ho⟩ := hown ht hi
  obtain ⟨recv, rfl, hu⟩ := site_matrix_mma hc hc hb hr hop ho hf
  cases hu
  exact hpost ht hi ho recv

/-- For `ldmatrix` and `stmatrix`, specialize to the move template, which selects the
memory or exchange event from the lane and the current sub-step. -/
theorem stepAt_matrixMove {d : C.D} {gd : Option (Nat × Bool)} {instr : MatrixInstr}
    {move : MatrixMove} {path : List (Nat × Instr)}
    (hc : K.code[C.pc d]? = some ⟨gd, .matrix instr⟩)
    (hg : C.inv d → C.guardOk d gd)
    (hb : L.block % 32 = 0) (hr : instr.rule = some .threadMatrix) (hop : instr.op = .move move)
    (hpath : checkCodeTable K path)
    (hpost : ∀ {t e u}, C.AtD d t → C.inv d →
      Fires (C.pc d) (matrixMoveTmpl L g t instr move) e (some u) →
      MatrixPost C d e u path) : C.StepAt d := by
  apply stepAt_matrixOfFire hc hg hpath
  intro t e u ht hi hf
  rw [tmpl_matrix_move hc hc hb hr hop] at hf
  exact hpost ht hi hf

/-- `ldmatrix` sub-step 0 (supplying lane): reads its 16-byte row, advancing to `sub = 1`
with `acc = rowVals bs` when all bytes are known, or setting `fault = some .uninitialized`. -/
theorem stepAt_ldmatrix_rd {d : C.D} {gd : Option (Nat × Bool)} {instr : MatrixInstr}
    {m : MatrixMove} {path : List (Nat × Instr)}
    (hc : K.code[C.pc d]? = some ⟨gd, .matrix instr⟩)
    (hg : C.inv d → C.guardOk d gd)
    (hb : L.block % 32 = 0) (hr : instr.rule = some .threadMatrix) (hop : instr.op = .move m)
    (hst : m.store = false) (hsup : laneOf L g < m.num * m.rows)
    (hsub : ∀ {t}, C.AtD d t → C.inv d → t.sub = 0)
    (hpath : checkCodeTable K path)
    (hpost : ∀ {t loc bs}, C.AtD d t → C.inv d → matrixRowLoc L g t instr = .ok loc →
      bs.length = 16 → bs.all Option.isSome = true →
      MatrixPost C d ⟨C.pc d, .rd { loc := loc, size := 16 } bs⟩
        { t with sub := 1, acc := rowVals bs } path)
    (hfault : ∀ {t loc bs}, C.AtD d t → C.inv d → matrixRowLoc L g t instr = .ok loc →
      bs.length = 16 → bs.all Option.isSome = false →
      MatrixPost C d ⟨C.pc d, .rd { loc := loc, size := 16 } bs⟩
        { t with fault := some .uninitialized } path) : C.StepAt d := by
  apply stepAt_matrixMove hc hg hb hr hop hpath
  intro t e u ht hi hf
  have hs := hsub ht hi
  simp only [matrixMoveTmpl, hst, hsup, hs, Bool.false_eq_true, ↓reduceIte, and_self] at hf
  cases hloc : matrixRowLoc L g t instr with
  | error f => rw [hloc] at hf; exact absurd hf.2 (by simp)
  | ok loc =>
    rw [hloc] at hf
    obtain ⟨bs, hlen, rfl, hu⟩ := hf
    have hu' := Option.some.inj hu
    cases hall : bs.all Option.isSome with
    | true =>
      have hstate : u = { t with sub := 1, acc := rowVals bs } := by
        simpa [hlen, hall, rowVals] using hu'
      rw [hstate]
      exact hpost ht hi hloc hlen hall
    | false =>
      have hstate : u = { t with fault := some .uninitialized } := by
        simp only [hlen, hall, Bool.false_eq_true, and_false, ↓reduceIte] at hu'
        cases t; simp_all
      rw [hstate]
      exact hfault ht hi hloc hlen hall

/-- `ldmatrix` matrix exchange (sub-step 1 of a supplying lane, or any non-supplying lane):
advances to `pc + 1` with `matrixVals 32 instr.dsts.length recv = .ok vs`, or faults. -/
theorem stepAt_ldmatrix_mx {d : C.D} {gd : Option (Nat × Bool)} {instr : MatrixInstr}
    {m : MatrixMove} {path : List (Nat × Instr)}
    (hc : K.code[C.pc d]? = some ⟨gd, .matrix instr⟩)
    (hg : C.inv d → C.guardOk d gd)
    (hb : L.block % 32 = 0) (hr : instr.rule = some .threadMatrix) (hop : instr.op = .move m)
    (hst : m.store = false)
    (hsub : ∀ {t}, C.AtD d t → C.inv d → ¬ (laneOf L g < m.num * m.rows ∧ t.sub = 0))
    (hpath : checkCodeTable K path)
    (hpost : ∀ {t recv vs}, C.AtD d t → C.inv d →
      matrixVals 32 instr.dsts.length recv = .ok vs →
      MatrixPost C d ⟨C.pc d, .matrix (.move m)
        (if laneOf L g < m.num * m.rows then (t.acc.filterMap valueByte).map some else []) recv⟩
        (next (setRegs { t with sub := 0, acc := [] } instr.dsts vs)) path)
    (hfault : ∀ {t recv f}, C.AtD d t → C.inv d →
      matrixVals 32 instr.dsts.length recv = .error f →
      MatrixPost C d ⟨C.pc d, .matrix (.move m)
        (if laneOf L g < m.num * m.rows then (t.acc.filterMap valueByte).map some else []) recv⟩
        { t with fault := some f } path) : C.StepAt d := by
  apply stepAt_matrixMove hc hg hb hr hop hpath
  intro t e u ht hi hf
  have hs := hsub ht hi
  simp only [matrixMoveTmpl, hst, hs, Bool.false_eq_true, ↓reduceIte] at hf
  obtain ⟨recv, rfl, hu⟩ := hf
  have hu' := Option.some.inj hu
  rw [hu']
  cases hmv : matrixVals 32 instr.dsts.length recv with
  | ok vs =>
    rw [afterMatrix_ok hmv]
    exact hpost ht hi hmv
  | error f =>
    rw [afterMatrix_fault hmv]
    exact hfault ht hi hmv

/-- `stmatrix` sub-step 0 (supplying lane): exchanges source registers via `regBytes`, then
advances to `sub = 1` with `acc = rowVals recv` when 16 known bytes are received. -/
theorem stepAt_stmatrix_mx {d : C.D} {gd : Option (Nat × Bool)} {instr : MatrixInstr}
    {m : MatrixMove} {path : List (Nat × Instr)}
    (hc : K.code[C.pc d]? = some ⟨gd, .matrix instr⟩)
    (hg : C.inv d → C.guardOk d gd)
    (hb : L.block % 32 = 0) (hr : instr.rule = some .threadMatrix) (hop : instr.op = .move m)
    (hst : m.store = true) (hsup : laneOf L g < m.num * m.rows)
    (hsub : ∀ {t}, C.AtD d t → C.inv d → t.sub = 0)
    (hpath : checkCodeTable K path)
    (hpost : ∀ {t own recv}, C.AtD d t → C.inv d → regBytes L g t 32 instr.srcs = .ok own →
      recv.length = 16 → recv.all Option.isSome = true →
      MatrixPost C d ⟨C.pc d, .matrix (.move m) own recv⟩
        { t with sub := 1, acc := rowVals recv } path)
    (hfault : ∀ {t own recv}, C.AtD d t → C.inv d → regBytes L g t 32 instr.srcs = .ok own →
      ¬ (recv.length = 16 ∧ recv.all Option.isSome = true) →
      MatrixPost C d ⟨C.pc d, .matrix (.move m) own recv⟩
        { t with fault := some .typeMismatch } path) : C.StepAt d := by
  apply stepAt_matrixMove hc hg hb hr hop hpath
  intro t e u ht hi hf
  have hs := hsub ht hi
  simp only [matrixMoveTmpl, hst, hs, ↓reduceIte] at hf
  cases hown : regBytes L g t 32 instr.srcs with
  | error f => rw [hown] at hf; exact absurd hf.2 (by simp)
  | ok own =>
    rw [hown] at hf
    obtain ⟨recv, rfl, hu⟩ := hf
    have hu' := Option.some.inj hu
    by_cases hok : recv.length = 16 ∧ recv.all Option.isSome = true
    · have hstate : u = { t with sub := 1, acc := rowVals recv } := by
        simpa [hsup, hok.1, hok.2, rowVals] using hu'
      rw [hstate]
      exact hpost ht hi hown hok.1 hok.2
    · have hstate : u = { t with fault := some .typeMismatch } := by
        simp only [hsup, ↓reduceIte] at hu'
        rw [ite_eq_right hok] at hu'
        cases t; simp_all
      rw [hstate]
      exact hfault ht hi hown hok

/-- `stmatrix` sub-step 1: writes the accumulated 16-byte row to shared memory and advances
to `pc + 1` with `sub = 0` and `acc = []`. -/
theorem stepAt_stmatrix_wr {d : C.D} {gd : Option (Nat × Bool)} {instr : MatrixInstr}
    {m : MatrixMove} {path : List (Nat × Instr)}
    (hc : K.code[C.pc d]? = some ⟨gd, .matrix instr⟩)
    (hg : C.inv d → C.guardOk d gd)
    (hb : L.block % 32 = 0) (hr : instr.rule = some .threadMatrix) (hop : instr.op = .move m)
    (hst : m.store = true)
    (hsub : ∀ {t}, C.AtD d t → C.inv d → t.sub ≠ 0)
    (hpath : checkCodeTable K path)
    (hpost : ∀ {t loc}, C.AtD d t → C.inv d → matrixRowLoc L g t instr = .ok loc →
      MatrixPost C d ⟨C.pc d, .wr { loc := loc, size := 16 } (t.acc.filterMap valueByte)⟩
        (next { t with sub := 0, acc := [] }) path) : C.StepAt d := by
  apply stepAt_matrixMove hc hg hb hr hop hpath
  intro t e u ht hi hf
  have hs := hsub ht hi
  simp only [matrixMoveTmpl, hst, hs, ↓reduceIte] at hf
  cases hloc : matrixRowLoc L g t instr with
  | error f => rw [hloc] at hf; exact absurd hf.2 (by simp)
  | ok loc =>
    rw [hloc] at hf
    obtain ⟨rfl, hu⟩ := hf
    rw [Option.some.inj hu]
    exact hpost ht hi hloc

/-- Value-extracting `mma.sync` combinator exposing `ownBytes` and `matrixVals`. -/
theorem stepAt_mma_vals {d : C.D} {gd : Option (Nat × Bool)} {instr : MatrixInstr} {s : MmaSpec}
    {rs : List Nat} {path : List (Nat × Instr)}
    (hc : K.code[C.pc d]? = some ⟨gd, .matrix instr⟩)
    (hg : C.inv d → C.guardOk d gd)
    (hb : L.block % 32 = 0) (hr : instr.rule = some .threadMma) (hop : instr.op = .mma s)
    (hsrcs : instr.srcs = rs.map Opnd.reg)
    (ha : MmaSpec.regBits s.types.a = 32) (hcc : MmaSpec.regBits s.types.c = 32)
    (hpath : checkCodeTable K path)
    (hreg : ∀ {t}, C.AtD d t → C.inv d →
      ∃ val : Nat → Value, (∀ r ∈ rs, t.regs r = some (val r)) ∧
        (∀ r ∈ rs, (val r).bytes = 4))
    (hpost : ∀ {t} {val : Nat → Value} {recv vs}, C.AtD d t → C.inv d →
      (∀ r ∈ rs, t.regs r = some (val r)) → (∀ r ∈ rs, (val r).bytes = 4) →
      matrixVals (MmaSpec.regBits s.types.d) instr.dsts.length recv = .ok vs →
      MatrixPost C d ⟨C.pc d, .matrix (.mma s) (ownBytes (rs.map val)) recv⟩
        (next (setRegs { t with sub := 0, acc := [] } instr.dsts vs)) path)
    (hfault : ∀ {t} {val : Nat → Value} {recv f}, C.AtD d t → C.inv d →
      (∀ r ∈ rs, t.regs r = some (val r)) → (∀ r ∈ rs, (val r).bytes = 4) →
      matrixVals (MmaSpec.regBits s.types.d) instr.dsts.length recv = .error f →
      MatrixPost C d ⟨C.pc d, .matrix (.mma s) (ownBytes (rs.map val)) recv⟩
        { t with fault := some f } path) : C.StepAt d := by
  apply stepAt_matrixOfFire hc hg hpath
  intro t e u ht hi hf
  obtain ⟨val, hvr, hvb⟩ := hreg ht hi
  have hown : mmaOwn L g t s instr.srcs = .ok (ownBytes (rs.map val)) := by
    rw [hsrcs]; exact mmaOwn_regs ha hcc hvr hvb
  obtain ⟨recv, rfl, hu⟩ := site_matrix_mma hc hc hb hr hop hown hf
  cases hu
  cases hmv : matrixVals (MmaSpec.regBits s.types.d) instr.dsts.length recv with
  | ok vs =>
    rw [afterMatrix_ok hmv]
    exact hpost ht hi hvr hvb hmv
  | error f =>
    rw [afterMatrix_fault hmv]
    exact hfault ht hi hvr hvb hmv

/-- Value-extracting `movmatrix` combinator exposing `ownBytes` and `matrixVals`. -/
theorem stepAt_movmatrix_vals {d : C.D} {gd : Option (Nat × Bool)} {instr : MatrixInstr}
    {dst src : Nat} {path : List (Nat × Instr)}
    (hc : K.code[C.pc d]? = some ⟨gd, .matrix instr⟩)
    (hg : C.inv d → C.guardOk d gd)
    (hb : L.block % 32 = 0) (hr : instr.rule = some .threadMatrix) (hop : instr.op = .transpose)
    (hd : instr.dsts = [dst]) (hs : instr.srcs = [.reg src])
    (hpath : checkCodeTable K path)
    (hreg : ∀ {t}, C.AtD d t → C.inv d → ∃ v : Value, t.regs src = some v ∧ v.bytes = 4)
    (hpost : ∀ {t v recv vs}, C.AtD d t → C.inv d →
      t.regs src = some v → v.bytes = 4 → matrixVals 32 1 recv = .ok vs →
      MatrixPost C d ⟨C.pc d, .matrix .transpose (ownBytes [v]) recv⟩
        (next (setRegs { t with sub := 0, acc := [] } [dst] vs)) path)
    (hfault : ∀ {t v recv f}, C.AtD d t → C.inv d →
      t.regs src = some v → v.bytes = 4 → matrixVals 32 1 recv = .error f →
      MatrixPost C d ⟨C.pc d, .matrix .transpose (ownBytes [v]) recv⟩
        { t with fault := some f } path) : C.StepAt d := by
  apply stepAt_matrixOfFire hc hg hpath
  intro t e u ht hi hf
  obtain ⟨v, hv, hvb⟩ := hreg ht hi
  have hown : regBytes L g t 32 [.reg src] = .ok (ownBytes [v]) := by
    have h := regBytes_regs (L := L) (g := g) (t := t) (w := 32) (rs := [src]) (val := fun _ => v)
      (fun _ hr' => by simp only [List.mem_singleton] at hr'; rw [hr', hv])
      (fun _ _ => hvb)
    simpa using h
  obtain ⟨recv, rfl, hu⟩ := site_matrix_transpose hc hc hb hr hop hd hs hown hf
  cases hu
  cases hmv : matrixVals 32 1 recv with
  | ok vs =>
    rw [afterMatrix_ok (ds := [dst]) hmv]
    exact hpost ht hi hv hvb hmv
  | error f =>
    rw [afterMatrix_fault (ds := [dst]) hmv]
    exact hfault ht hi hv hvb hmv

/-- Enumerate a two-dimensional unroll, with the event instruction at the head of each row. -/
def matrixGridSpec {M N : Nat} (pc : Fin M × Fin N → Nat)
    (guard : Fin M × Fin N → Option (Nat × Bool)) (instr : Fin M × Fin N → MatrixInstr)
    (tail : Fin M × Fin N → List (Nat × Instr)) : UnrollSpec (Fin M × Fin N) where
  rows := (List.finRange M).flatMap fun i => (List.finRange N).map fun j => (i, j)
  tmpl := fun ij => (pc ij, ⟨guard ij, .matrix (instr ij)⟩) :: tail ij

/-- Project the site instruction and trailing path for use with any matrix builder. -/
theorem matrixGrid_code {M N : Nat} {pc : Fin M × Fin N → Nat}
    {guard : Fin M × Fin N → Option (Nat × Bool)} {instr : Fin M × Fin N → MatrixInstr}
    {tail : Fin M × Fin N → List (Nat × Instr)}
    (hcode : checkUnrollCode K (matrixGridSpec pc guard instr tail)) (ij : Fin M × Fin N) :
    K.code[pc ij]? = some ⟨guard ij, .matrix (instr ij)⟩ ∧ checkCodeTable K (tail ij) := by
  have hm : ij ∈ (matrixGridSpec pc guard instr tail).rows :=
    List.mem_flatMap.mpr ⟨ij.1, List.mem_finRange _, List.mem_map.mpr
      ⟨ij.2, List.mem_finRange _, rfl⟩⟩
  have hrow := checkUnrollCode_row hcode hm
  simpa only [matrixGridSpec, checkCodeTable, List.map_cons, List.cons.injEq] using hrow

/-- Use one code certificate for the entire matrix grid. A shard-local certificate can
supply it through `shard_table` applied to the grid's `allEntries`. -/
theorem stepAt_matrixGrid {M N : Nat} (site : Fin M × Fin N → C.D)
    {guard : Fin M × Fin N → Option (Nat × Bool)} {instr : Fin M × Fin N → MatrixInstr}
    {tail : Fin M × Fin N → List (Nat × Instr)}
    (hcode : checkUnrollCode K (matrixGridSpec (C.pc ∘ site) guard instr tail))
    (hg : ∀ ij, C.inv (site ij) → C.guardOk (site ij) (guard ij))
    (hpost : ∀ ij {t e u}, C.AtD (site ij) t → C.inv (site ij) →
      Fires (C.pc (site ij)) (matrixTmpl L g t (instr ij)) e (some u) →
      MatrixPost C (site ij) e u (tail ij))
    (ij : Fin M × Fin N) : C.StepAt (site ij) := by
  obtain ⟨hc, htail⟩ := matrixGrid_code hcode ij
  exact stepAt_matrix hc (hg ij) htail (hpost ij)

end

end PTX.V5.Step
