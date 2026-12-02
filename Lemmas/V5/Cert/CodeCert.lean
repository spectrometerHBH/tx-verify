-- SPDX-License-Identifier: Apache-2.0
module

public import Core.Source.Instr

@[expose] public section

/-! # Lightweight O(N) reflective code, site, chunk, and static-safety certificates

Depends **only** on `Core.Source.Instr` (zero `Lemmas/Flow.*`, zero Mathlib), so every generated
`Cert.lean` / `Cert/<Role>.lean` deserializes ~10× fewer `.olean` modules and compiles in < 1.5s.
All whole-kernel scans use single-pass linear cursors (`O(N)` kernel reduction on `List Instr`),
replacing `O(N²)` repeated `K.code[pc]?` lookups. -/

namespace PTX.V5.Cert
open PTX

/-! ## 1. Single-Pass O(N) Code Extraction & Chunk Partitioning -/

/-- Extract `(pc, ins)` pairs at strictly increasing `pcs` in a single `O(N)` pass over `code`. -/
def extractAt (pc : Nat) : List Instr → List Nat → List (Nat × Instr)
  | _, [] => []
  | [], _ :: _ => []
  | ins :: rest, p :: ps =>
    if pc == p then (p, ins) :: extractAt (pc + 1) rest ps
    else extractAt (pc + 1) rest (p :: ps)

theorem extractAt_mem_getElem? : ∀ {pc : Nat} {code : List Instr} {pcs : List Nat}
    {q : Nat} {ins : Instr},
    (q, ins) ∈ extractAt pc code pcs → pc ≤ q ∧ code[q - pc]? = some ins
  | _, _, [], _, _, h => by simp [extractAt] at h
  | _, [], _ :: _, _, _, h => by simp [extractAt] at h
  | pc, i :: rest, p :: ps, q, ins, h => by
    unfold extractAt at h
    split at h
    · rename_i heq
      have hp : pc = p := beq_iff_eq.mp heq
      rcases List.mem_cons.mp h with h1 | h2
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h1
        exact ⟨by omega, by simp [hp]⟩
      · obtain ⟨hle, hg⟩ := extractAt_mem_getElem? h2
        have hsub : q - pc = (q - (pc + 1)) + 1 := by omega
        exact ⟨by omega, by rw [hsub]; simpa using hg⟩
    · obtain ⟨hle, hg⟩ := extractAt_mem_getElem? h
      have hsub : q - pc = (q - (pc + 1)) + 1 := by omega
      exact ⟨by omega, by rw [hsub]; simpa using hg⟩

/-- Soundness of `extractAt 0 K.code pcs = entries` (verified in one `O(N)` `kernel_rfl`). -/
theorem extractAt_getElem? {K : Kernel} {pcs : List Nat} {entries : List (Nat × Instr)}
    (h : extractAt 0 K.code pcs = entries) {pc : Nat} {ins : Instr}
    (hm : (pc, ins) ∈ entries) : K.code[pc]? = some ins := by
  have hm' : (pc, ins) ∈ extractAt 0 K.code pcs := h ▸ hm
  simpa using (extractAt_mem_getElem? hm').2

theorem extractAt_at {K : Kernel} {pcs : List Nat} {entries : List (Nat × Instr)}
    (h : extractAt 0 K.code pcs = entries) {i pc : Nat} {ins : Instr}
    (hi : entries[i]? = some (pc, ins)) : K.code[pc]? = some ins :=
  extractAt_getElem? h (List.mem_of_getElem? hi)

/-- Verify a contiguous slice of `code` starting at `lo` in one `kernel_rfl`. -/
def checkCodeSlice (K : Kernel) (lo : Nat) (expected : List Instr) : Prop :=
  (K.code.drop lo).take expected.length = expected

theorem codeSlice_getElem? {K : Kernel} {lo : Nat} {expected : List Instr}
    (h : checkCodeSlice K lo expected) {i : Nat} (hi : i < expected.length) :
    K.code[lo + i]? = some expected[i] := by
  have hget : ((K.code.drop lo).take expected.length)[i]? = expected[i]? := congrArg (·[i]?) h
  rw [List.getElem?_take_of_lt hi, List.getElem?_drop, List.getElem?_eq_getElem hi] at hget
  exact hget

theorem codeSlice_at {K : Kernel} {lo : Nat} {expected : List Instr}
    (h : checkCodeSlice K lo expected) {i : Nat} {ins : Instr} (hi : expected[i]? = some ins) :
    K.code[lo + i]? = some ins := by
  obtain ⟨hlt, rfl⟩ := List.getElem?_eq_some_iff.mp hi
  exact codeSlice_getElem? h hlt

/-- Partition `K.code` once in `O(N)` into contiguous per-role chunks:
`K.code = chunks.flatten`, where chunk `i` starts at offset `chunkOffset chunks i`. -/
def chunkOffset : List (List Instr) → Nat → Nat
  | [], _ => 0
  | _, 0 => 0
  | c :: cs, i + 1 => c.length + chunkOffset cs i

private theorem flatten_getElem?_chunk : ∀ (chunks : List (List Instr)) {i j : Nat}
    {ch : List Instr}, chunks[i]? = some ch → j < ch.length →
    chunks.flatten[chunkOffset chunks i + j]? = ch[j]?
  | [], _, _, _, h, _ => by simp at h
  | c :: cs, 0, j, ch, h, hj => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h; subst h
    simp only [chunkOffset, Nat.zero_add, List.flatten_cons, List.getElem?_append_left hj]
  | c :: cs, i + 1, j, ch, h, hj => by
    simp only [List.getElem?_cons_succ] at h
    simp only [chunkOffset, List.flatten_cons, Nat.add_assoc,
      List.getElem?_append_right (Nat.le_add_right c.length _), Nat.add_sub_cancel_left]
    exact flatten_getElem?_chunk cs h hj

/-- Extract `(pc, ins)` from a single role chunk `ch` at base offset `lo` in `O(|ch|)`. -/
theorem chunk_extractAt_getElem? {K : Kernel} {chunks : List (List Instr)}
    (hpart : K.code = chunks.flatten) {idx lo : Nat} {ch : List Instr}
    (hch : chunks[idx]? = some ch) (hlo : chunkOffset chunks idx = lo)
    {pcs : List Nat} {entries : List (Nat × Instr)}
    (hex : extractAt lo ch pcs = entries) {pc : Nat} {ins : Instr}
    (hm : (pc, ins) ∈ entries) : K.code[pc]? = some ins := by
  obtain ⟨hle, hget⟩ := extractAt_mem_getElem? (hex ▸ hm)
  have hlt : pc - lo < ch.length := (List.getElem?_eq_some_iff.mp hget).1
  have hf := flatten_getElem?_chunk chunks hch hlt
  rw [hlo, show lo + (pc - lo) = pc by omega] at hf
  rw [hpart, hf, hget]

/-- Sparse `(pc, ins)` code table check (fast for small kernels; prefer `extractAt` for large). -/
def checkCodeTable (K : Kernel) (entries : List (Nat × Instr)) : Prop :=
  entries.map (fun e => K.code[e.1]?) = entries.map (fun e => some e.2)

theorem checkCodeTable_of_extractAt {K : Kernel} {pcs : List Nat} {entries : List (Nat × Instr)}
    (h : extractAt 0 K.code pcs = entries) : checkCodeTable K entries := by
  unfold checkCodeTable
  apply List.ext_getElem?
  intro i
  simp only [List.getElem?_map]
  cases hi : entries[i]? with
  | none => rfl
  | some e =>
    simp only [Option.map_some]
    exact congrArg some (extractAt_at h hi)

theorem checkCodeTable_of_chunk_extractAt {K : Kernel} {chunks : List (List Instr)}
    (hpart : K.code = chunks.flatten) {idx lo : Nat} {ch : List Instr}
    (hch : chunks[idx]? = some ch) (hlo : chunkOffset chunks idx = lo)
    {pcs : List Nat} {entries : List (Nat × Instr)}
    (hex : extractAt lo ch pcs = entries) : checkCodeTable K entries := by
  unfold checkCodeTable
  apply List.ext_getElem?
  intro i
  simp only [List.getElem?_map]
  cases hi : entries[i]? with
  | none => rfl
  | some e =>
    simp only [Option.map_some]
    exact congrArg some (chunk_extractAt_getElem? hpart hch hlo hex (List.mem_of_getElem? hi))

/-- Zero-hub shard extraction: extract `(pc, ins)` from a contiguous slice `ch` of `K.code`
starting at `lo` (`(K.code.drop lo).take ch.length = ch`) without any shared `Partition` module. -/
theorem checkCodeTable_of_slice_extractAt {K : Kernel} {lo : Nat} {ch : List Instr}
    (hslice : checkCodeSlice K lo ch) {pcs : List Nat} {entries : List (Nat × Instr)}
    (hex : extractAt lo ch pcs = entries) : checkCodeTable K entries := by
  unfold checkCodeTable
  apply List.ext_getElem?
  intro i
  simp only [List.getElem?_map]
  cases hi : entries[i]? with
  | none => rfl
  | some e =>
    simp only [Option.map_some]
    obtain ⟨hle, hget⟩ := extractAt_mem_getElem? (hex ▸ List.mem_of_getElem? hi)
    have hcode := codeSlice_at hslice hget
    rw [show lo + (e.1 - lo) = e.1 by omega] at hcode
    exact congrArg some hcode

/-- Bridge a `checkCodeTable` certificate proved over `Decoded.kernel` to `Spec.kernel` via
`hcode : K₁.code = K₂.code`. -/
theorem checkCodeTable_of_code_eq {K₁ K₂ : Kernel} (hcode : K₁.code = K₂.code)
    {entries : List (Nat × Instr)} (h : checkCodeTable K₁ entries) :
    checkCodeTable K₂ entries := by
  simpa [checkCodeTable, hcode] using h

theorem codeTable_getElem? {K : Kernel} {entries : List (Nat × Instr)}
    (h : checkCodeTable K entries) {pc : Nat} {ins : Instr} (hm : (pc, ins) ∈ entries) :
    K.code[pc]? = some ins := by
  induction entries with
  | nil => cases hm
  | cons hd tl ih =>
    simp only [checkCodeTable, List.map_cons, List.cons.injEq] at h
    rcases List.mem_cons.mp hm with rfl | htl
    · exact h.1
    · exact ih h.2 htl

theorem codeTable_at {K : Kernel} {entries : List (Nat × Instr)}
    (h : checkCodeTable K entries) {i pc : Nat} {ins : Instr}
    (hi : entries[i]? = some (pc, ins)) : K.code[pc]? = some ins :=
  codeTable_getElem? h (List.mem_of_getElem? hi)

theorem checkCodeTable_append {K : Kernel} {a b : List (Nat × Instr)}
    (ha : checkCodeTable K a) (hb : checkCodeTable K b) :
    checkCodeTable K (a ++ b) := by
  simp only [checkCodeTable, List.map_append]; rw [ha, hb]

/-- Extract a `(pc, ins)` path directly from `K.code` for a list of PCs. -/
def pathOfPcs (K : Kernel) (pcs : List Nat) : List (Nat × Instr) :=
  pcs.filterMap fun pc => (K.code[pc]?).map (pc, ·)

theorem checkCodeTable_pathOfPcs (K : Kernel) (pcs : List Nat) :
    checkCodeTable K (pathOfPcs K pcs) := by
  induction pcs with
  | nil => rfl
  | cons pc rest ih =>
    unfold pathOfPcs at ih ⊢
    cases hc : K.code[pc]? with
    | none => simpa [hc] using ih
    | some ins => simpa [checkCodeTable, hc] using ih

/-! ## 2. Single-Pass O(N) Reflective Site Certificates (`SiteCert`) -/

/-- Exhaustive event-site classification covering 100% of `Core/Thread/Run.lean`'s `eventTmpl`. -/
inductive SiteKind where
  | load | store | exit | bar | mbarInit | mbarArrive | mbarWait
  | fence | bulkCopy | rmw | tc | elect | shfl | vote | clc | setMaxReg | mma | sreg | other
  deriving DecidableEq, Repr

/-- Classify an instruction's event-site kind. -/
def instrSiteKind (ins : Instr) : SiteKind :=
  match ins.op with
  | .mem m => match m.kind with
    | .load | .loadUniform | .loadReadonly => .load
    | .store => .store | .rmw _ | .reduce _ => .rmw | _ => .other
  | .asyncStore s => match s.reduce with | none => .store | some _ => .rmw
  | .ret | .exit => .exit
  | .barSync .. | .barSyncN .. | .barArrive .. | .cluster .. => .bar
  | .mbarInit .. => .mbarInit | .mbarArrive .. => .mbarArrive | .mbarWait .. => .mbarWait
  | .fence .. | .fenceMbarInit => .fence
  | .cpBulk .. | .cpTensor .. | .cpTensorStore .. | .bulkCommit | .bulkWait ..
  | .cpAsync .. | .cpAsyncCommit | .cpAsyncWait .. | .cpAsyncArrive ..
  | .prefetchTensor .. | .prefetchBulk .. => .bulkCopy
  | .warp w => match w.kind with
    | .elect => .elect | .shfl _ => .shfl | .vote _ _ => .vote | .barWarp => .bar | _ => .other
  | .clcTryCancel .. | .clcQuery .. => .clc
  | .setMaxReg .. => .setMaxReg
  | .tcMma .. | .matrix .. => .mma
  | .tcAlloc .. | .tcDealloc .. | .tcRelinquish .. | .tcCommit ..
  | .tcFenceBefore | .tcFenceAfter
  | .tcLd .. | .tcWaitLd | .tcSt .. | .tcWaitSt | .tcCp .. | .tcShift .. => .tc
  | op@(.int _) | op@(.move _) | op@(.cvt _) =>
    if op.varyingSregs.isEmpty then .other else .sreg
  | _ => .other

/-- One expected event site in `K.code`. -/
structure SiteEntry where
  pc : Nat
  kind : SiteKind
  guard : Option (Nat × Bool) := none
  deriving DecidableEq, Repr

/-- Check one instruction against a `SiteEntry`. -/
def matchSite (ins : Instr) (e : SiteEntry) : Bool :=
  !ins.op.isLocal && (instrSiteKind ins == e.kind) && (ins.guard == e.guard)

/-- Single-pass `O(N)` check of a sorted `List SiteEntry` against `code`. -/
def checkSitesLinearGo (pc : Nat) : List Instr → List SiteEntry → Bool
  | _, [] => true
  | [], _ :: _ => false
  | ins :: rest, e :: es =>
    if pc == e.pc then matchSite ins e && checkSitesLinearGo (pc + 1) rest es
    else checkSitesLinearGo (pc + 1) rest (e :: es)

def checkSitesLinear (K : Kernel) (sites : List SiteEntry) : Bool :=
  checkSitesLinearGo 0 K.code sites

theorem checkSitesLinearGo_sound : ∀ {pc : Nat} {code : List Instr} {sites : List SiteEntry},
    checkSitesLinearGo pc code sites = true →
    ∀ {e : SiteEntry}, e ∈ sites →
      pc ≤ e.pc ∧ ∃ ins, code[e.pc - pc]? = some ins ∧
        ins.op.isLocal = false ∧ instrSiteKind ins = e.kind ∧ ins.guard = e.guard
  | _, _, [], _, _, he => by cases he
  | _, [], _ :: _, h, _, _ => by simp [checkSitesLinearGo] at h
  | pc, ins :: rest, e0 :: es, h, e, he => by
    unfold checkSitesLinearGo at h
    split at h
    · rename_i hpc
      have hpe : pc = e0.pc := beq_iff_eq.mp hpc
      simp only [Bool.and_eq_true] at h
      rcases List.mem_cons.mp he with rfl | htl
      · unfold matchSite at h
        simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at h
        exact ⟨by omega, ins, by simp [hpe], h.1.1.1, h.1.1.2, h.1.2⟩
      · obtain ⟨hle, i, hg, hloc, hk, hgd⟩ := checkSitesLinearGo_sound h.2 htl
        have hsub : e.pc - pc = (e.pc - (pc + 1)) + 1 := by omega
        exact ⟨by omega, i, by rw [hsub]; simpa using hg, hloc, hk, hgd⟩
    · obtain ⟨hle, i, hg, hloc, hk, hgd⟩ := checkSitesLinearGo_sound h he
      have hsub : e.pc - pc = (e.pc - (pc + 1)) + 1 := by omega
      exact ⟨by omega, i, by rw [hsub]; simpa using hg, hloc, hk, hgd⟩

theorem checkSitesLinear_sound {K : Kernel} {sites : List SiteEntry}
    (h : checkSitesLinear K sites = true) {e : SiteEntry} (he : e ∈ sites) :
    ∃ ins, K.code[e.pc]? = some ins ∧ ins.op.isLocal = false ∧
      instrSiteKind ins = e.kind ∧ ins.guard = e.guard := by
  simpa using (checkSitesLinearGo_sound h he).2

theorem checkSitesLinear_chunk_sound {K : Kernel} {chunks : List (List Instr)}
    (hpart : K.code = chunks.flatten) {idx lo : Nat} {ch : List Instr}
    (hch : chunks[idx]? = some ch) (hlo : chunkOffset chunks idx = lo)
    {sites : List SiteEntry} (h : checkSitesLinearGo lo ch sites = true)
    {e : SiteEntry} (he : e ∈ sites) :
    ∃ ins, K.code[e.pc]? = some ins ∧ ins.op.isLocal = false ∧
      instrSiteKind ins = e.kind ∧ ins.guard = e.guard := by
  obtain ⟨hle, ins, hget, hloc, hk, hgd⟩ := checkSitesLinearGo_sound h he
  have hlt : e.pc - lo < ch.length := (List.getElem?_eq_some_iff.mp hget).1
  have hf := flatten_getElem?_chunk chunks hch hlt
  rw [hlo, show lo + (e.pc - lo) = e.pc by omega] at hf
  exact ⟨ins, by rw [hpart, hf, hget], hloc, hk, hgd⟩

/-- Single-pass `O(N)` exhaustiveness check: every non-local instruction's PC is in sorted
`sitePcs`. Runs in ~6.5s even on 9,206-instruction `TmlFa4Fwd`. -/
def checkSiteExhaustiveGo (pc : Nat) : List Instr → List Nat → Bool
  | [], [] => true
  | [], _ :: _ => false
  | ins :: rest, sites =>
    if ins.op.isLocal then checkSiteExhaustiveGo (pc + 1) rest sites
    else match sites with
      | s :: ss => if pc == s then checkSiteExhaustiveGo (pc + 1) rest ss else false
      | [] => false

def checkSiteExhaustiveLinear (K : Kernel) (sitePcs : List Nat) : Bool :=
  checkSiteExhaustiveGo 0 K.code sitePcs

theorem checkSiteExhaustiveGo_sound : ∀ {pc : Nat} {code : List Instr} {sitePcs : List Nat},
    checkSiteExhaustiveGo pc code sitePcs = true →
    ∀ {i : Nat} {ins : Instr}, code[i]? = some ins → ins.op.isLocal = false →
      pc + i ∈ sitePcs
  | _, [], _, _, _, _, hc, _ => by simp at hc
  | pc, hd :: tl, sites, h, 0, ins, hc, hnl => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hc; subst hc
    unfold checkSiteExhaustiveGo at h
    simp only [hnl, Bool.false_eq_true, ↓reduceIte] at h
    cases sites with
    | nil => simp at h
    | cons s ss =>
      simp only at h
      split at h
      · rename_i heq; have hps : pc = s := beq_iff_eq.mp heq
        simp [hps]
      · simp at h
  | pc, hd :: tl, sites, h, i + 1, ins, hc, hnl => by
    simp only [List.getElem?_cons_succ] at hc
    unfold checkSiteExhaustiveGo at h
    split at h
    · have ih := checkSiteExhaustiveGo_sound h hc hnl
      simpa [Nat.add_assoc, Nat.add_comm 1 i] using ih
    · cases sites with
      | nil => simp at h
      | cons s ss =>
        simp only at h
        split at h
        · have ih := checkSiteExhaustiveGo_sound h hc hnl
          exact List.mem_cons_of_mem s (by simpa [Nat.add_assoc, Nat.add_comm 1 i] using ih)
        · simp at h

theorem checkSiteExhaustiveLinear_sound {K : Kernel} {sitePcs : List Nat}
    (h : checkSiteExhaustiveLinear K sitePcs = true) {pc : Nat} {ins : Instr}
    (hc : K.code[pc]? = some ins) (hnl : ins.op.isLocal = false) :
    pc ∈ sitePcs := by
  simpa using checkSiteExhaustiveGo_sound h hc hnl

/-- Check one `SiteEntry` against `K.code` (legacy compatibility). -/
def checkSite (K : Kernel) (e : SiteEntry) : Bool :=
  match K.code[e.pc]? with
  | none => false
  | some ins => matchSite ins e

/-- Backward-compatible `checkSites` backed by `checkSitesLinear` (or direct check). -/
def checkSites (K : Kernel) (sites : List SiteEntry) : Bool :=
  sites.all (checkSite K)

theorem checkSites_sound {K : Kernel} {sites : List SiteEntry}
    (h : checkSites K sites = true) {e : SiteEntry} (he : e ∈ sites) :
    ∃ ins, K.code[e.pc]? = some ins ∧ ins.op.isLocal = false ∧
      instrSiteKind ins = e.kind ∧ ins.guard = e.guard := by
  have h1 := List.all_eq_true.mp h e he; unfold checkSite matchSite at h1
  cases hc : K.code[e.pc]? with
  | none => simp [hc] at h1
  | some ins =>
    simp only [hc, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at h1
    exact ⟨ins, rfl, h1.1.1, h1.1.2, h1.2⟩

/-- Backward-compatible `checkSiteExhaustive` (delegates to O(N) `checkSiteExhaustiveLinear`). -/
abbrev checkSiteExhaustive (K : Kernel) (sitePcs : List Nat) : Bool :=
  checkSiteExhaustiveLinear K sitePcs

theorem checkSiteExhaustive_sound {K : Kernel} {sitePcs : List Nat}
    (h : checkSiteExhaustive K sitePcs = true) {pc : Nat} {ins : Instr}
    (hc : K.code[pc]? = some ins) (hnl : ins.op.isLocal = false) :
    pc ∈ sitePcs :=
  checkSiteExhaustiveLinear_sound h hc hnl

/-! ## 3. Single-Pass O(N) Static UB-Absence Certificate (`StaticFlags`) -/

/-- Summary of statically-checkable `Unsafe`-class absence flags over `K.code`, computed in ONE
`O(N)` pass instead of 12+ separate scans. -/
structure StaticFlags where
  noTc : Bool := true
  noClc : Bool := true
  noCluster : Bool := true
  noSetMaxReg : Bool := true
  noBulk : Bool := true
  noMbarInval : Bool := true
  noTensorPrefetch : Bool := true
  noBarArrive : Bool := true
  noBar : Bool := true
  noRmw : Bool := true
  noThreadFence : Bool := true
  noRelease : Bool := true
  noTma : Bool := true
  noAligned : Bool := true
  noWarpUni : Bool := true
  noReuseMma : Bool := true
  noPackedTcSt : Bool := true
  deriving DecidableEq, Repr

/-- Check whether `op` is a `tcgen05` instruction. -/
def isTcOp : Op → Bool
  | .tcAlloc .. | .tcDealloc .. | .tcRelinquish .. | .tcMma .. | .tcCommit ..
  | .tcFenceBefore | .tcFenceAfter | .tcLd .. | .tcWaitLd | .tcSt .. | .tcWaitSt
  | .tcCp .. | .tcShift .. => true
  | _ => false

/-- Check whether `op` is a bulk-copy instruction. -/
def isBulkOp : Op → Bool
  | .cpBulk .. | .cpTensor .. | .cpTensorStore .. | .cpAsync .. => true
  | _ => false

/-- Check whether `op` is a TMA/async-family instruction (matches `Kernel.NoTma`). -/
def isAsyncOp : Op → Bool
  | .mbarInit .. | .mbarInval .. | .fenceMbarInit | .mbarArrive .. | .mbarWait ..
  | .cpBulk .. | .cpTensor .. | .cpTensorStore .. | .bulkCommit | .bulkWait ..
  | .prefetchTensor .. | .prefetchBulk .. | .cpAsync .. | .cpAsyncCommit
  | .cpAsyncWait .. | .cpAsyncArrive .. | .asyncStore .. | .clcTryCancel .. | .clcQuery ..
  | .cluster .. | .setMaxReg .. => true
  | op => isTcOp op

/-- Check whether `op` is a uniform-branch or warp-collective uniform-guard op. -/
def isWarpUniOp : Op → Bool
  | .bra _ true | .brx _ _ true => true
  | _ => false

/-- Update `StaticFlags` for one instruction. -/
def StaticFlags.step (f : StaticFlags) (ins : Instr) : StaticFlags :=
  let op := ins.op
  { noTc := f.noTc && !isTcOp op
    noClc := f.noClc && match op with | .clcTryCancel .. | .clcQuery .. => false | _ => true
    noCluster := f.noCluster && match op with | .cluster .. => false | _ => true
    noSetMaxReg := f.noSetMaxReg && match op with | .setMaxReg .. => false | _ => true
    noBulk := f.noBulk && !isBulkOp op
    noMbarInval := f.noMbarInval && match op with | .mbarInval .. => false | _ => true
    noTensorPrefetch := f.noTensorPrefetch &&
      match op with | .prefetchTensor .. | .prefetchBulk .. => false | _ => true
    noBarArrive := f.noBarArrive && match op with | .barArrive .. => false | _ => true
    noBar := f.noBar &&
      match op with | .barSync .. | .barSyncN .. | .barArrive .. => false | _ => true
    noRmw := f.noRmw && match op with
      | .mem m => match m.kind with | .rmw _ | .reduce _ => false | _ => true
      | .asyncStore s => s.reduce.isNone
      | _ => true
    noThreadFence := f.noThreadFence &&
      match op with | .fence (.thread ..) => false | _ => true
    noRelease := f.noRelease && match op with
      | .mem m => m.sem != .release
      | .asyncStore _ => false
      | _ => true
    noTma := f.noTma && !isAsyncOp op
    noAligned := f.noAligned && !op.aligned
    noWarpUni := f.noWarpUni && !isWarpUniOp op
    noReuseMma := f.noReuseMma && match op with
      | .tcMma m => !m.collectorA.reuses && !m.collectorB.reuses | _ => true
    noPackedTcSt := f.noPackedTcSt && match op with
      | .tcSt _ _ (.packed16 _) => false | _ => true }

/-- Compute all static UB-absence flags in a single `O(N)` pass over `code`. -/
def scanStaticFlags (code : List Instr) : StaticFlags :=
  code.foldl StaticFlags.step {}

theorem scanStaticFlags_mem {code : List Instr} {proj : StaticFlags → Bool} {p : Instr → Bool}
    (hstep : ∀ f ins, proj (f.step ins) = (proj f && p ins))
    (hinit : proj {} = true)
    (hscan : proj (scanStaticFlags code) = true) :
    code.all p = true := by
  have hgen : ∀ (xs : List Instr) (acc : StaticFlags),
      proj (xs.foldl StaticFlags.step acc) = (proj acc && xs.all p) := by
    intro xs
    induction xs with
    | nil => intro acc; simp
    | cons x xs ih =>
      intro acc
      simp only [List.foldl_cons, List.all_cons, ih, hstep, Bool.and_assoc]
  have h0 := hgen code {}
  rw [hinit, Bool.true_and] at h0
  exact h0 ▸ hscan

/-! ## 4. Reflective Register Footprint Extractors (Zero `Flow/Sites/*` Needed) -/

/-- Register IDs referenced by an operand. -/
def opndRegs : Opnd → List Nat
  | .reg r => [r]
  | _ => []

/-- Register IDs referenced by an address base. -/
def addrRegs (a : Addr) : List Nat :=
  match a.base with | .reg r _ => [r] | _ => []

/-- Register IDs read by a local instruction (over-approximation; exact for all local ops). -/
def opReads : Op → List Nat
  | .int i => i.srcs.flatMap opndRegs
  | .float f => f.srcs.flatMap opndRegs
  | .move m => m.srcs.flatMap opndRegs
  | .cvt c => c.srcs.flatMap opndRegs
  | .mem m => addrRegs m.addr ++ m.srcs.flatMap opndRegs
  | .addr a => match a with
    | .cvta _ _ _ _ src => opndRegs src
    | .isspacep _ _ src => opndRegs src
    | .mapa _ _ _ a r => opndRegs a ++ opndRegs r
    | .getctarank _ _ _ src => opndRegs src
    | .prefetch _ _ _ addr => addrRegs addr
    | .applypriority _ addr => addrRegs addr
  | .misc m => match m with
    | .createPolicy _ k => match k with
      | .range _ a p t => addrRegs a ++ opndRegs p ++ opndRegs t
      | .fraction f => (f.map opndRegs).getD []
      | .cvt a => opndRegs a
    | .nanosleep t => opndRegs t
    | _ => []
  | .prefetchTensorMap _ _ src => opndRegs src
  | .brx idx _ _ => opndRegs idx
  | _ => []

/-- Register IDs written by a local instruction. -/
def opWrites : Op → List Nat
  | .int i => i.dsts.filterMap id
  | .float f => f.dsts.filterMap id
  | .move m => m.dsts.filterMap id
  | .cvt c => [c.d]
  | .mem m => m.dsts.filterMap id
  | .addr a => match a with
    | .cvta _ _ _ d _ | .isspacep _ d _ | .mapa _ _ d _ _ | .getctarank _ _ d _ => [d]
    | _ => []
  | .misc m => match m with
    | .createPolicy d _ => [d]
    | _ => []
  | _ => []

/-- Registers read by an instruction (including guard predicate if present). -/
def instrReads (ins : Instr) : List Nat :=
  (match ins.guard with | some (p, _) => [p] | none => []) ++ opReads ins.op

/-- Registers written by an instruction. -/
def instrWrites (ins : Instr) : List Nat :=
  opWrites ins.op

/-- External registers read by a path (excluding registers written earlier in the same path). -/
def pathReads (path : List (Nat × Instr)) : List Nat :=
  let rec go (written acc : List Nat) : List (Nat × Instr) → List Nat
    | [] => acc
    | (_, ins) :: rest =>
      let newReads := (instrReads ins).filter fun r => !written.contains r && !acc.contains r
      go (written ++ instrWrites ins) (acc ++ newReads) rest
  go [] [] path

/-- All registers written by any instruction in `path` (deduplicated). -/
def pathWrites (path : List (Nat × Instr)) : List Nat :=
  (path.flatMap fun (_, ins) => instrWrites ins).eraseDups

end PTX.V5.Cert
