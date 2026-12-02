-- SPDX-License-Identifier: Apache-2.0
-- domain: consistent
module

public import Kernels.InklingRelDecode.Spec
import Lemmas.Cluster.Unit
public import Lemmas.V5.Cert.ShardLookup
public import Tactics.KernelRfl
public meta import Lean
public import Lemmas.V5.Domain.Ops
public import Lemmas.V5.Core.Values
public import Kernels.InklingRelDecode.Proof.Lib.Frame5
public import Lemmas.V5.Domain.WarpUniform
public import Lemmas.V5.Domain.Trace
public import Lemmas.V5.Core.Exec
public import Lemmas.Register.EventRegFrame
import Kernels.InklingRelDecode.Proof.Cert.Shard0
import Kernels.InklingRelDecode.Proof.Cert.Shard1
import Kernels.InklingRelDecode.Proof.Cert.Shard4
public import Lemmas.Execution.EventFrameSource
import Kernels.InklingRelDecode.Proof.Ref.Epilogue
public import Kernels.InklingRelDecode.Assumptions
public import Kernels.InklingRelDecode.Proof.Iface.Objects
public import Lemmas.Snoc.PlainAsyncExtend
public import Lemmas.Order.Order
import Lemmas.V5.Cert.StaticSafe
import Lemmas.Step.CommitOrderExtend
import Kernels.InklingRelDecode.Proof.Cert.Shard5

/-! ## Lib.Rounds -/

section

section
namespace PTX.Kernels.InklingRelDecode.Proof.Lib
open PTX

public theorem iter_admitted {Q : Params} {L : Launch} {m : Mem0} {g : Nat}
    (hp : Pre Q L m) (hg : g < L.threads) :
    Q.numIters ((L.ctaidOf (g/L.block)).get .z) ((L.ctaidOf (g/L.block)).get .x) ≤ 2147483646 := by
  let c := g / L.block
  have hs : ∀ k, (L.clusterPlaces k).shape = ⟨1,1,1⟩ := by
    intro k
    rw [hp.clusterPlaces, hp.clusterNctaid]
    rfl
  have hc : c < L.nclusters := by
    rw [hp.nclusters]
    exact Nat.div_lt_of_lt_mul (by simpa [Launch.threads, Nat.mul_comm] using hg)
  have hz : (L.ctaidOf c).get .z = c % Q.b := by
    simp [Launch.ctaidOf, Launch.placeOf, Launch.clusterCtaidOf, Launch.clusterOfCta_unit hs hc,
      Launch.rankOfCta_unit hs hc, hp.clusterPlaces, hp.clusterNctaid, hp.gridShape,
      ClusterPlace.uniform, Dim3.coord, Dim3.get]
  have hseq := hp.seqRange (c % Q.b) (Nat.mod_lt _ hp.bPos)
  let s := (L.ctaidOf c).get .x
  change Q.numIters ((L.ctaidOf c).get .z) s ≤ _
  rw [hz]
  have hi : Q.numIters (c % Q.b) s < Q.blocks (c % Q.b) + 1 := by
    unfold Params.numIters
    rw [Nat.div_lt_iff_lt_mul hp.splitsPos, Nat.add_one_mul]
    have := Nat.le_mul_of_pos_right (Q.blocks (c % Q.b)) hp.splitsPos
    have := hp.splitsPos
    omega
  unfold Params.blocks at hi
  omega

public theorem iter_range {Q : Params} {L : Launch} {m : Mem0} {g : Nat}
    (hp : Pre Q L m) (hg : g < L.threads) :
    Q.numIters ((L.ctaidOf (g / L.block)).get .z) ((L.ctaidOf (g / L.block)).get .x) < 2^31 :=
  lt_of_le_of_lt (iter_admitted hp hg) (by decide)

end PTX.Kernels.InklingRelDecode.Proof.Lib
end

public section
namespace PTX.Kernels.InklingRelDecode.Proof.Lib
open PTX

/-- The number of KV blocks assigned to this CTA, including its preload.
The request and the split are launch coordinates shared by all eight warps. -/
@[expose] def blocksOf (Q : Params) (L : Launch) (cta : Nat) :=
  Q.numIters ((L.ctaidOf cta).get .z) ((L.ctaidOf cta).get .x)

theorem blocksOf_lt {Q L m g} (hp : Pre Q L m) (hg : g < L.threads) :
    blocksOf Q L (g/L.block) < 2^31 := iter_range hp hg

end PTX.Kernels.InklingRelDecode.Proof.Lib
end

end

/-! ## Lib.CodeLookup -/

section

open Lean Lean.Meta Lean.Elab.Term in
/-- Prove a concrete instruction lookup using its 512-instruction code shard. -/
elab "code_at% " pc:num : term => do
  let shard := pc.getNat / 512
  let cert := mkIdent <| Name.str
    (Name.str `PTX.Kernels.InklingRelDecode.Proof.Cert s!"Shard{shard}") "shardCode_ok"
  let chunk := mkIdent <|
    Name.str `PTX.Kernels.InklingRelDecode.Decoded s!"code{pc.getNat / 32}"
  let offset := Syntax.mkNumLit (toString (pc.getNat % 32))
  let instr ← elabTerm (← `($chunk[$offset]'(by decide))) none
  synthesizeSyntheticMVarsNoPostponing
  let concrete ← exprToSyntax (← whnf (← instantiateMVars instr))
  elabTerm (← `(PTX.V5.Cert.shard_code $cert (pc := $pc)
    (ins := $concrete) (by kernel_rfl))) none

end

/-! ## Lib.FreeRead -/

section

public section

/-! # Reads and writes in their instruction's space (Flow-free)

`loadSpace op` is the space a load names and `readOp op` whether an instruction reads. A read is
fired by a load (`fires_read_op`, from the V5 event classes), in its load's space and of the
thread's CTA when shared, unless the load is a dynamic access (`fires_read_loc`); likewise a
write is in its store's space (`fires_write_loc`). -/

namespace PTX.Kernels.InklingRelDecode.Proof.Lib
open PTX PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section

/-- Whether an instruction reads shared memory: a load, or a `movmatrix` that loads (a move that
stores reads only registers). -/
@[expose] def readOp : Op → Bool
  | .mem a => match a.kind with
    | .load => true
    | _ => false
  | .matrix m => match m.op with
    | .move mv => !mv.store
    | _ => false
  | _ => false

/-- The space an instruction reads, if it reads: the space a load names, shared memory for a
`movmatrix` that loads. -/
@[expose] def loadSpace : Op → Option Space
  | .mem a => match a.kind with
    | .load => a.locSpace?
    | _ => none
  | .matrix m => match m.op with
    | .move mv => if mv.store then none else some .shared
    | _ => none
  | _ => none

/-- An effective address is in the space it is computed for; a shared one in the thread's CTA. -/
theorem effAddr_local {L : Launch} {g : Nat} {t : TState} {sp : Space} {base : Nat} {off : Int}
    {loc : Loc} (h : effAddr L g t sp base off = .ok loc) :
    loc.space = sp ∧ (sp = .shared → loc.cta = g / L.block) := by
  refine ⟨effAddr_space h, ?_⟩
  rintro rfl
  exact (sharedEffAddr_local (by simpa only [effAddr] using h)).2

/-- The access of a load is at its effective address. -/
theorem loadTmpl_loc {A : List Assumption} {L : Launch} {g : Nat} {t : TState} {sp : Space}
    {nc : Bool} {w : Nat} {ds : List Nat} {base : Nat} {off : Int} {a : Acc}
    {k : List (Option Byte) → TState}
    (h : loadTmpl A L g t sp nc w ds base off = .read a k) :
    a.loc.space = sp ∧ (sp = .shared → a.loc.cta = g / L.block) := by
  unfold loadTmpl at h
  split at h
  · cases h
  · rename_i a' heq
    simp only [bind, Except.bind] at heq
    split at heq
    · cases heq
    · rename_i loc hloc
      unfold elemAcc at heq
      split at heq
      · cases heq
      · simp only [pure, Except.pure, Except.ok.injEq] at heq
        subst heq
        repeat' (first | split at h | (cases h; done))
        all_goals (simp only [Tmpl.read.injEq] at h; obtain ⟨rfl, -⟩ := h)
        all_goals exact effAddr_local (loc := loc) hloc

/-- The footprint of a read of the 32-bit word at global address `n`. -/
@[expose] def globalWordAcc (n : Nat) : Acc := { loc := ⟨.global, 0, n⟩, size := 4 }

/-- A global 32-bit load from a 64-bit address register reads the word at the address plus the
offset, or faults. -/
theorem fires_global_word_load {A : List Assumption} {L : Launch} {g : Nat} {t : TState}
    {dst base : Nat} {off : Int} {pc : Nat} {e : Event}
    {o : Option TState} {x : BitVec 64} (hs : t.sub = 0) (hr : t.regs base = some (.bits 64 x))
    (hf : Fires pc (loadTmpl A L g t .global false 32 [dst] base off) e o) :
    (∃ bs, e.kind = .rd (globalWordAcc (truncBits 64 x + BitVec.ofInt 64 off).toNat) bs) ∨
      ∃ f, e.kind = .ub f := by
  simp only [loadTmpl, effAddr, readBits, readReg, hr, bind, Except.bind, pure, Except.pure,
    elemAcc, hs, Bool.false_eq_true, ↓reduceIte] at hf
  split_ifs at hf
  all_goals first
    | (right
       simp only [throw, throwThe, MonadExceptOf.throw, Fires] at hf
       exact ⟨_, congrArg Event.kind hf.1⟩)
    | (left
       simp only [Fires] at hf
       obtain ⟨bs, -, he, -⟩ := hf
       refine ⟨bs, ?_⟩
       rw [congrArg Event.kind he]
       simp [Loc.at, globalWordAcc])

/-- A global word load with a valid address register can fault only for misalignment. -/
theorem fires_global_word_load_al {t : TState} {dst base : Nat} {off : Int} {pc : Nat} {e : Event}
    {o : Option TState} {x : BitVec 64} (hs : t.sub = 0) (hr : t.regs base = some (.bits 64 x))
    (hf : Fires pc (loadTmpl A L g t .global false 32 [dst] base off) e o) {f : Fault}
    (hk : e.kind = .ub f) : (truncBits 64 x + BitVec.ofInt 64 off).toNat % 4 ≠ 0 := by
  simp only [loadTmpl, effAddr, readBits, readReg, hr, bind, Except.bind, pure, Except.pure,
    elemAcc, hs, Bool.false_eq_true, ↓reduceIte] at hf
  split_ifs at hf
  all_goals first
    | (simp only [List.length_cons, List.length_nil, Nat.reduceDiv, Nat.zero_add, Nat.mul_one,
        OfNat.ofNat_ne_zero, false_or, not_not] at *; omega)
    | (simp only [Fires] at hf
       obtain ⟨bs, -, he, -⟩ := hf
       rw [congrArg Event.kind he] at hk
       cases hk)

/-- An atomic read-modify-write fires no read event of its own: its event is `.rmw` (`atomTmpl`). -/
theorem atomTmpl_noRead {A : List Assumption} {L : Launch} {g : Nat} {t : TState}
    {a : MemAccess} {acc : Acc} {k : List (Option Byte) → TState} :
    atomTmpl A L g t a ≠ .read acc k := by
  unfold atomTmpl
  dsimp only
  repeat' first
    | split
    | (intro h; cases h)

/-- A `movmatrix` that loads reads the `16` bytes of a row of the thread's own shared memory
window (`matrixMoveTmpl`). -/
theorem matrixMoveTmpl_read_spec {L : Launch} {g : Nat} {t : TState} {i : MatrixInstr}
    {m : MatrixMove} {a : Acc} {k : List (Option Byte) → TState}
    (h : matrixMoveTmpl L g t i m = .read a k) :
    a.loc.space = .shared ∧ a.loc.cta = g / L.block := by
  unfold matrixMoveTmpl at h
  dsimp only at h
  split at h
  · repeat' (first | split at h | cases h)
  · split at h
    · split at h
      · cases h
      · rename_i loc hl
        simp only [Tmpl.read.injEq] at h
        obtain ⟨rfl, -⟩ := h
        obtain ⟨h1, h2, -⟩ := matrixRowLoc_spec hl
        exact ⟨h1, h2⟩
    · cases h

/-- A `movmatrix` load reads a row of the thread's own shared memory window (`matrixTmpl`). -/
theorem matrixTmpl_read_spec {L : Launch} {g : Nat} {t : TState} {i : MatrixInstr}
    {a : Acc} {k : List (Option Byte) → TState} (h : matrixTmpl L g t i = .read a k) :
    a.loc.space = .shared ∧ a.loc.cta = g / L.block := by
  unfold matrixTmpl at h
  split at h
  · split at h
    · exact matrixMoveTmpl_read_spec h
    all_goals (first | (repeat' (first | split at h | cases h)))
  · cases h

/-- A `movmatrix` template that reads is a move that loads. -/
theorem matrixTmpl_read_op {L : Launch} {g : Nat} {t : TState} {i : MatrixInstr}
    {a : Acc} {k : List (Option Byte) → TState} (h : matrixTmpl L g t i = .read a k) :
    ∃ mv, i.op = .move mv ∧ mv.store = false := by
  unfold matrixTmpl at h
  split at h
  · split at h
    · rename_i mv _ hop
      refine ⟨mv, hop, ?_⟩
      cases hs : mv.store
      · rfl
      · unfold matrixMoveTmpl at h
        simp only [hs, ↓reduceIte] at h
        repeat' (first | split at h | cases h)
    all_goals (first | (repeat' (first | split at h | cases h)))
  · cases h

/-- A read is fired by a load instruction. -/
theorem fires_read_op {A : List Assumption} {L : Launch} {g : Nat} {t : TState} {op : Op}
    {pc : Nat} {e : Event} {o : Option TState} (hf : Fires pc (eventTmpl A L g t op) e o)
    {a : Acc} {bs : List (Option Byte)} (hk : e.kind = .rd a bs) : readOp op = true := by
  have h := hk ▸ fires_eventClass hf
  obtain ⟨epc, ek⟩ := e
  simp only at hk
  subst hk
  obtain ⟨k, hm⟩ := fires_read_tmpl hf
  have hc : opEventClass op = .load ∨ opEventClass op = .matrix := by
    cases he : opEventClass op <;> simp_all [EventInClass]
  cases op
  case mem ma =>
    cases hk : ma.kind <;> simp_all [opEventClass, readOp]
  case matrix i =>
    obtain ⟨mv, h1, h2⟩ := matrixTmpl_read_op (show matrixTmpl L g t i = _ from hm)
    simp [readOp, h1, h2]
  all_goals (simp [opEventClass] at hc)
  all_goals repeat' (split at hc <;> simp_all)

/-- **A read is in its load's space**, of the thread's CTA when shared, unless the load is a
dynamic access. -/
theorem fires_read_loc {A : List Assumption} {L : Launch} {g : Nat} {t : TState} {op : Op}
    {pc : Nat} {e : Event} {o : Option TState} (hf : Fires pc (eventTmpl A L g t op) e o)
    {a : Acc} {bs : List (Option Byte)} (hk : e.kind = .rd a bs) :
    (loadSpace op = some a.loc.space ∧ (a.loc.space = .shared → a.loc.cta = g / L.block)) ∨
      dynamicAccess op = true := by
  by_cases hd : dynamicAccess op = true
  · exact .inr hd
  left
  obtain ⟨epc, ek⟩ := e
  simp only at hk
  subst hk
  obtain ⟨k, hm⟩ := fires_read_tmpl hf
  have hq := fires_read_op hf rfl
  cases op <;> simp only [readOp, Bool.false_eq_true] at hq
  case mem ma =>
    simp only [eventTmpl, memTmpl] at hm
    split at hm
    · rename_i sp base _ _ hs _
      split at hm
      · have hk : ma.kind = .load := by assumption
        simp only [acquireLoadTmpl] at hm
        split at hm
        · rename_i a0 k0 h0
          simp only [Tmpl.read.injEq] at hm
          obtain ⟨rfl, -⟩ := hm
          obtain ⟨h1, h2⟩ := loadTmpl_loc h0
          exact ⟨by simp only [loadSpace, hk, hs, ← h1], fun hs' => h2 (h1 ▸ hs')⟩
        · rename_i hne
          exact absurd hm (hne a k)
      · have hk : ma.kind = .load := by assumption
        obtain ⟨h1, h2⟩ := loadTmpl_loc hm
        exact ⟨by simp only [loadSpace, hk, hs, h1], fun hs' => h2 (h1 ▸ hs')⟩
      · have hk : ma.kind = .store := by assumption
        simp [hk] at hq
      · have hk : ma.kind = .store := by assumption
        simp [hk] at hq
      · -- a strong access: only a load reads
        cases hk : ma.kind
        case load =>
          unfold accessTmpl at hm
          simp only [hk] at hm
          split at hm
          · cases hm
          · rename_i acc hacc
            split at hm
            · split at hm <;> cases hm
            · simp only [Tmpl.read.injEq] at hm
              obtain ⟨rfl, -⟩ := hm
              obtain ⟨h1, h2⟩ := accessAcc_local hs hacc
              exact ⟨by simp only [loadSpace, hk, hs, ← h1], fun hs' => h2 (h1 ▸ hs')⟩
        case store => simp [hk] at hq
        all_goals (simp [MemAccess.locSpace?, hk] at hs)
    · exact absurd hm atomTmpl_noRead
    · split at hm
      · exact absurd (dynamicAccess_of' (by assumption) (by assumption)) hd
      · cases hm
  case matrix i =>
    obtain ⟨h1, h2⟩ := matrixTmpl_read_spec hm
    cases hop : i.op
    case move mv =>
      simp only [hop] at hq
      have hstore : mv.store = false := by simpa using hq
      exact ⟨by simp [loadSpace, hop, hstore, h1], fun _ => h2⟩
    all_goals (simp only [hop] at hq; cases hq)

/-- The access of a store is at its effective address. -/
theorem storeTmpl_loc {L : Launch} {g : Nat} {t : TState} {sp : Space} {w : Nat}
    {base : Nat} {off : Int} {srcs : List Opnd} {a : Acc} {bs : List Byte} {u : TState}
    (h : storeTmpl L g t sp w base off srcs = .write a bs u) :
    a.loc.space = sp ∧ (sp = .shared → a.loc.cta = g / L.block) := by
  unfold storeTmpl at h
  split at h
  · cases h
  · rename_i a' heq
    simp only [bind, Except.bind] at heq
    split at heq
    · cases heq
    · rename_i loc hloc
      unfold elemAcc at heq
      split at heq
      · cases heq
      · simp only [pure, Except.pure, Except.ok.injEq] at heq
        subst heq
        repeat' (first | split at h | (cases h; done))
        simp only [Tmpl.write.injEq] at h
        obtain ⟨rfl, -, -⟩ := h
        exact effAddr_local (loc := loc) hloc

/-- **A write is in its store's space**, of the thread's CTA when shared, unless the store is a
dynamic access. -/
theorem fires_write_loc {A : List Assumption} {L : Launch} {g : Nat} {t : TState} {op : Op}
    {pc : Nat} {e : Event} {o : Option TState} (hf : Fires pc (eventTmpl A L g t op) e o)
    {a : Acc} {bs : List Byte} (hk : e.kind = .wr a bs) :
    (storeSpace op = some a.loc.space ∧ (a.loc.space = .shared → a.loc.cta = g / L.block)) ∨
      dynamicAccess op = true := by
  rcases fires_write_space hf hk with hsp | hd
  swap
  · exact .inr hd
  by_cases hd : dynamicAccess op = true
  · exact .inr hd
  left
  refine ⟨hsp, fun hsh => ?_⟩
  have hop := fires_write_op hf hk
  obtain ⟨epc, ek⟩ := e
  simp only at hk
  subst hk
  rcases fires_write_tmpl hf with ⟨u, hm⟩ | ⟨u, hm, -⟩
  swap
  · cases op <;> simp only [writeOp, Bool.false_eq_true] at hop
    case mem ma =>
      have := memTmpl_isMem (A := A) (L := L) (g := g) (t := t) (a := ma)
      simp only [eventTmpl] at hm
      rw [hm] at this
      exact this.elim
    case matrix m =>
      simp only [eventTmpl, matrixTmpl, matrixMoveTmpl] at hm
      repeat' (first | split at hm | cases hm)
    case tcAlloc group base off nc =>
      simp only [eventTmpl, tcTmpl, bind, Except.bind, pure, Except.pure, throw, throwThe,
        MonadExceptOf.throw] at hm
      repeat' (first | split at hm | (simp [ofExec] at hm; done))
      simp only [ofExec, Tmpl.tcAllocStore.injEq] at hm
      obtain ⟨hloc, -⟩ := hm
      rw [← hloc]
      exact (effAddr_local (by assumption)).2 rfl
  cases op <;> simp only [writeOp, Bool.false_eq_true] at hop
  case mem ma =>
    simp only [eventTmpl, memTmpl] at hm
    split at hm
    · rename_i sp base _ _ hs _
      split at hm
      · have hk : ma.kind = .load := by assumption
        simp [hk] at hop
      · have hk : ma.kind = .load := by assumption
        simp [hk] at hop
      · simp only [releaseStoreTmpl] at hm
        split at hm
        · rename_i a0 bs0 t0 h0
          simp only [Tmpl.write.injEq] at hm
          obtain ⟨rfl, -, -⟩ := hm
          obtain ⟨h1, h2⟩ := storeTmpl_loc h0
          exact h2 (h1 ▸ hsh)
        · rename_i hne
          exact absurd hm (hne a bs u)
      · obtain ⟨h1, h2⟩ := storeTmpl_loc hm
        exact h2 (h1 ▸ hsh)
      · -- a strong access
        cases hk : ma.kind
        case store =>
          unfold accessTmpl at hm
          simp only [hk] at hm
          split at hm
          · cases hm
          · rename_i acc hacc
            repeat' (first | split at hm | (cases hm; done))
            simp only [Tmpl.write.injEq] at hm
            obtain ⟨rfl, -, -⟩ := hm
            obtain ⟨h1, h2⟩ := accessAcc_local hs hacc
            exact h2 (h1 ▸ hsh)
        case load => simp [hk] at hop
        all_goals (simp [MemAccess.locSpace?, hk] at hs)
    · exact absurd hm atomTmpl_noWrite
    · split at hm
      · exact absurd (dynamicAccess_of' (by assumption) (by assumption)) hd
      · cases hm
  case matrix i => exact (matrixTmpl_write_spec hm).2.1
  case tcAlloc group base off nc =>
    simp only [eventTmpl, tcTmpl, bind, Except.bind, pure, Except.pure, throw, throwThe,
      MonadExceptOf.throw] at hm
    repeat' (first | split at hm | simp [ofExec] at hm)

end
end PTX.Kernels.InklingRelDecode.Proof.Lib

namespace PTX.Kernels.InklingRelDecode.Proof

open PTX

/-- **Read bytes that are pointwise a value's bytes are its bytes.** -/
private theorem bytes_of_pointwise {bs : List (Option Byte)} {v : Value}
    (hlen : bs.length = v.bytes)
    (hb : ∀ k < v.bytes, bs[k]? = some (some (v.byteAt k))) : bs = v.toBytes.map some := by
  apply List.ext_getElem?
  intro k
  by_cases hk : k < v.bytes
  · rw [hb k hk]
    simp [Value.toBytes, hk]
  · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by simp [Value.toBytes]; omega)]

/-- **The form of a read-only input assumption**: a plain read at one of `sites` returns the
launch byte at every byte of the input region `R` where the launch has one. -/
@[expose] def LaunchReads (mem0 : Mem0) (X : Execution) (sites : List Nat)
    (R : Loc → Prop) : Prop :=
  ∀ e pc a bs, X.get e = some ⟨pc, .rd a bs⟩ → sites.contains pc = true →
    ∀ k < a.size, R (a.loc.at k) → ∀ c, mem0 (a.loc.at k) = some (some c) →
      bs[k]? = some (some c)

variable {K : Kernel} {A : List Assumption} {L : Launch} {mem0 : Mem0} {X : Execution}
  {sites : List Nat} {R : Loc → Prop}

/-- An assumption that names no region is the form with every location. -/
theorem LaunchReads.of_forall
    (h : ∀ e pc a bs, X.get e = some ⟨pc, .rd a bs⟩ → sites.contains pc = true →
      ∀ k < a.size, ∀ c, mem0 (a.loc.at k) = some (some c) → bs[k]? = some (some c)) :
    LaunchReads mem0 X sites fun _ => True :=
  fun e pc a bs he hs k hk _ c hc => h e pc a bs he hs k hk c hc

/-- **A read at an input site of a launch value's bytes returns the value's bytes.** -/
theorem LaunchReads.bytes (hX : Consistent L K A mem0 X) (h : LaunchReads mem0 X sites R)
    {i : EvId} {pc : Nat} {a : Acc} {bs : List (Option Byte)}
    (he : X.get i = some ⟨pc, .rd a bs⟩) (hs : sites.contains pc = true) {v : Value}
    (hsz : a.size = v.bytes) (hR : ∀ k < v.bytes, R (a.loc.at k))
    (hm : ∀ k < v.bytes, mem0 (a.loc.at k) = some (some (v.byteAt k))) :
    bs = v.toBytes.map some := by
  have hlen : bs.length = a.size := (hX.rf (.thread i) a bs (Or.inl ⟨pc, he⟩)).1
  exact bytes_of_pointwise (by omega) fun k hk =>
    h i pc a bs he hs k (by omega) (hR k hk) _ (hm k hk)

/-- **A read at an input site of a launch scalar's bytes rebuilds to the scalar.** -/
theorem LaunchReads.value (hX : Consistent L K A mem0 X) (h : LaunchReads mem0 X sites R)
    {i : EvId} {pc : Nat} {a : Acc} {bs : List (Option Byte)}
    (he : X.get i = some ⟨pc, .rd a bs⟩) (hs : sites.contains pc = true) {v : Value}
    (hsz : a.size = v.bytes) (hR : ∀ k < v.bytes, R (a.loc.at k))
    (hm : ∀ k < v.bytes, mem0 (a.loc.at k) = some (some (v.byteAt k)))
    (hv : 0 < v.bytes) (h0 : v.byteAt 0 = (v, 0)) : rebuild 3 bs = .ok v := by
  rw [LaunchReads.bytes hX h he hs hsz hR hm]
  exact PTX.V5.Core.rebuild_scalar hv h0

end PTX.Kernels.InklingRelDecode.Proof

end
end

/-! ## Lib.Fires5 -/

section

public section

/-! # The events of proxy fences

A proxy fence without an address records its kind with its order's scope and goes on
(`fires_fence_proxy`). -/

namespace PTX.Kernels.InklingRelDecode.Proof.Lib
open PTX

variable {A : List Assumption} {L : Launch} {g : Nat} {t : TState} {pc : Nat} {e : Event}

/-- **A proxy fence without an address** fires the proxy fence of its kind with its order's
scope, and the thread continues at the next instruction. -/
theorem fires_fence_proxy {k : ProxyFence} {order : Option (FenceSem × MbarScope)}
    {o : Option TState} (hf : Fires pc (eventTmpl A L g t (.fence (.proxy k order none))) e o) :
    e = ⟨pc, .fenceProxy k (order.map (·.2))⟩ ∧ o = some (next t) := by
  simp only [eventTmpl, fenceTmpl] at hf
  exact hf

end PTX.Kernels.InklingRelDecode.Proof.Lib

end
end

/-! ## Lib.WarpVisits -/

section

public section
namespace PTX.Kernels.InklingRelDecode.Proof.WarpVisits
open PTX PTX.EventFrame PTX.Proof PTX.V5.Domain

@[simp] private theorem visit_pc (K : Kernel) (L : Launch) (g : Nat) (t : TState)
    (ev : Option Event) : (visit K L g t ev).pc = t.pc := rfl

@[simp] private theorem visit_ev (K : Kernel) (L : Launch) (g : Nat) (t : TState)
    (ev : Option Event) : (visit K L g t ev).ev = ev := rfl

private theorem visit_guard {K : Kernel} {L : Launch} {g : Nat} {t : TState}
    {ev : Option Event} {b : Bool} (h : (visit K L g t ev).guard = some b) :
    ∃ ins, K.code[t.pc]? = some ins ∧ ins.op.uniform = true ∧ ins.guard.isSome = true := by
  unfold visit at h
  simp only at h
  split at h
  · rename_i ins hins
    split_ifs at h with hc
    · simp only [Bool.and_eq_true] at hc
      exact ⟨ins, hins, hc.1, hc.2⟩
  · cases h

private theorem visit_compared_guard {K : Kernel} {L : Launch} {g : Nat} {t : TState}
    {ev : Option Event} {b : Bool} (h : (visit K L g t ev).guard = some b) :
    ∃ ins, K.code[t.pc]? = some ins ∧ laneCompared ins = true := by
  obtain ⟨ins, hins, hu, hg⟩ := visit_guard h
  exact ⟨ins, hins, by simp [laneCompared, hu, hg]⟩

/-- The instruction of a record with an index compares a lane value between the threads of its
uniform scope. -/
private theorem visit_compared_index {K : Kernel} {L : Launch} {g : Nat} {t : TState}
    {ev : Option Event} {x : Nat} (h : (visit K L g t ev).index = some x) :
    ∃ ins, K.code[t.pc]? = some ins ∧ laneCompared ins = true := by
  dsimp only [visit] at h
  split at h
  · rename_i ins hins
    refine ⟨ins, hins, ?_⟩
    unfold uniIndex at h
    split at h
    · simp_all [laneCompared]
    · cases h
  · cases h

private theorem branchTarget_of {K : Kernel} {q tgt : Nat} {ins : Instr} {u : Bool}
    (hc : K.code[q]? = some ins) (hop : ins.op = .bra tgt u) : branchTarget K tgt = true := by
  unfold branchTarget
  refine List.any_eq_true.mpr ⟨ins, List.mem_of_getElem? hc, ?_⟩
  simp [hop]

private theorem pollBranch_spec {K : Kernel} {pc : Nat} (h : pollBranch K pc = true) :
    0 < pc ∧ branchTarget K pc = false ∧ ∃ dst neg tgt base off par acq sc,
      K.code[pc]? = some ⟨some (dst, neg), .bra tgt true⟩ ∧
      K.code[pc - 1]? = some ⟨none, .mbarWait dst base off par acq sc⟩ := by
  unfold pollBranch at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h
  obtain ⟨⟨h0, hb⟩, hm⟩ := h
  refine ⟨h0, hb, ?_⟩
  split at hm
  · rename_i p neg tgt dst base off par acq sc hc hp
    simp only [beq_iff_eq] at hm
    subst hm
    exact ⟨p, neg, tgt, base, off, par, acq, sc, hc, hp⟩
  · cases hm

section Walks
variable {K : Kernel} {A : List Assumption} {L : Launch} {g : Nat}

/-- One step of a walk: a local step (`ev = none`) or an event with a next state. -/
@[expose] def WStep (K : Kernel) (A : List Assumption) (L : Launch) (g : Nat) (s : TState)
    (ev : Option Event) (s' : TState) : Prop :=
  (ev = none ∧ Tau K A L g s s') ∨ ∃ e, ev = some e ∧ EStep K A L g s e (some s')

private theorem walk_events {t : TState} {es : List Event} {vs : List Visit}
    (h : Walk K A L g t es vs) : es = vs.filterMap Visit.ev := by
  induction h with
  | stop => rfl
  | tau _ _ ih => simp only [List.filterMap_cons, visit_ev, ih]
  | ev _ _ ih => simp only [List.filterMap_cons, visit_ev, ih]
  | last _ => simp only [List.filterMap_cons, visit_ev, List.filterMap_nil]

private theorem walk_drop {t : TState} {es : List Event} {vs : List Visit}
    (h : Walk K A L g t es vs) : ∀ r, ∃ s es', Walk K A L g s es' (vs.drop r) := by
  induction h with
  | stop t => intro r; exact ⟨t, [], by simpa using Walk.stop t⟩
  | @tau t t' es vs ht hw ih =>
    intro r
    cases r with
    | zero => exact ⟨t, es, .tau ht hw⟩
    | succ r => simpa using ih r
  | @ev t t' e es vs he hw ih =>
    intro r
    cases r with
    | zero => exact ⟨t, e :: es, .ev he hw⟩
    | succ r => simpa using ih r
  | @last t e he =>
    intro r
    cases r with
    | zero => exact ⟨t, [e], .last he⟩
    | succ r => exact ⟨t, [], by simpa using Walk.stop t⟩

private theorem walk_cons_inv {s : TState} {es : List Event} {v : Visit} {rest : List Visit}
    (h : Walk K A L g s es (v :: rest)) :
    ∃ ev, v = visit K L g s ev ∧
      ((∃ s' es', WStep K A L g s ev s' ∧ Walk K A L g s' es' rest) ∨
        (∃ e, ev = some e ∧ EStep K A L g s e none ∧ rest = [])) := by
  cases h with
  | tau ht hw => exact ⟨none, rfl, .inl ⟨_, _, .inl ⟨rfl, ht⟩, hw⟩⟩
  | ev he hw => exact ⟨_, rfl, .inl ⟨_, _, .inr ⟨_, rfl, he⟩, hw⟩⟩
  | last he => exact ⟨_, rfl, .inr ⟨_, rfl, he, rfl⟩⟩

private theorem walk_get_at {t : TState} {es : List Event} {vs : List Visit}
    (h : Walk K A L g t es vs) {r : Nat} {v : Visit} (hv : vs[r]? = some v) :
    ∃ s es' rest, Walk K A L g s es' (v :: rest) ∧ vs.drop r = v :: rest := by
  obtain ⟨s, es', hw⟩ := walk_drop h r
  obtain ⟨hlt, hv'⟩ := List.getElem?_eq_some_iff.mp hv
  rw [List.drop_eq_getElem_cons hlt, hv'] at hw
  exact ⟨s, es', _, hw, by rw [List.drop_eq_getElem_cons hlt, hv']⟩

/-- Every record is the record of a step from some state. -/
private theorem walk_state {t : TState} {es : List Event} {vs : List Visit}
    (h : Walk K A L g t es vs) {r : Nat} {v : Visit} (hv : vs[r]? = some v) :
    ∃ s ev, v = visit K L g s ev := by
  obtain ⟨s, es', rest, hw, hd⟩ := walk_get_at h hv
  obtain ⟨ev, rfl, -⟩ := walk_cons_inv hw
  exact ⟨s, ev, rfl⟩

private theorem walk_zero_pc {t : TState} {es : List Event} {vs : List Visit}
    (h : Walk K A L g t es vs) {v : Visit} (hv : vs[0]? = some v) : v.pc = t.pc := by
  cases vs with
  | nil => simp at hv
  | cons w rest =>
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hv
    subst hv
    obtain ⟨ev, rfl, -⟩ := walk_cons_inv h
    rfl

/-- Records `r` and `r + 1`: the step from the state of record `r` leads to the state of
record `r + 1`. -/
private theorem walk_step_at {t : TState} {es : List Event} {vs : List Visit}
    (h : Walk K A L g t es vs) {r : Nat} {v w : Visit} (hv : vs[r]? = some v)
    (hw : vs[r + 1]? = some w) :
    ∃ s ev s' ev', v = visit K L g s ev ∧ w = visit K L g s' ev' ∧ WStep K A L g s ev s' := by
  obtain ⟨s, es', rest, hws, hd⟩ := walk_get_at h hv
  have hr : rest[0]? = some w := by
    have h1 : (v :: rest)[1]? = vs[r + 1]? := by rw [← hd, List.getElem?_drop]
    simpa [hw] using h1
  cases rest with
  | nil => simp at hr
  | cons w' rest =>
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hr
    subst hr
    obtain ⟨ev, rfl, hst⟩ := walk_cons_inv hws
    rcases hst with ⟨s', es', hstep, hw'⟩ | ⟨-, -, -, hnil⟩
    · obtain ⟨ev', rfl, -⟩ := walk_cons_inv hw'
      exact ⟨s, ev, s', ev', rfl, rfl, hstep⟩
    · cases hnil

/-- The event of record `r` is the thread's event after the events of the records before. -/
private theorem walk_event_get {X : Execution} {t : TState} {es : List Event} {vs : List Visit}
    (h : Walk K A L g t es vs) (hp : es <+: X.tr g) {r : Nat} {v : Visit} {e : Event}
    (hv : vs[r]? = some v) (he : v.ev = some e) :
    X.get (g, ((vs.take r).filterMap Visit.ev).length) = some e ∧
      (X.tr g).take ((vs.take r).filterMap Visit.ev).length = (vs.take r).filterMap Visit.ev := by
  obtain ⟨tl, htl⟩ := hp
  have hsplit : vs = vs.take r ++ v :: vs.drop (r + 1) := by
    obtain ⟨hlt, hv'⟩ := List.getElem?_eq_some_iff.mp hv
    conv_lhs => rw [← List.take_append_drop r vs]
    rw [List.drop_eq_getElem_cons hlt, hv']
  have hes := walk_events h
  rw [hsplit, List.filterMap_append, List.filterMap_cons, he] at hes
  rw [hes, List.append_assoc, List.cons_append] at htl
  have hget : X.get (g, ((vs.take r).filterMap Visit.ev).length) =
      (X.tr g)[((vs.take r).filterMap Visit.ev).length]? := rfl
  rw [hget, ← htl]
  simp

/-! ## Steps -/

/-- A step from an unguarded poll records a wait event. -/
private theorem wstep_poll {s s' : TState} {ev : Option Event} (hs : WStep K A L g s ev s')
    {dst base : Nat} {off : Int} {par : Opnd} {acq : Bool} {sc : MbarScope}
    (hc : K.code[s.pc]? = some ⟨none, .mbarWait dst base off par acq sc⟩) :
    ∃ m p ok sc', ev = some ⟨s.pc, .wait m p ok acq sc'⟩ := by
  rcases hs with ⟨rfl, ht⟩ | ⟨e, rfl, he⟩
  · exfalso
    unfold Tau out at ht
    cases hf : s.fault <;> simp [hf, hc, guardHolds, Op.isLocal, pure, Except.pure] at ht
  · obtain ⟨ins, hc', -, hfire⟩ := estep_event_source he
    rw [hc] at hc'
    cases hc'
    obtain ⟨m, p, ok, sc', rfl, -, -⟩ := mbarWait_fires hfire
    exact ⟨m, p, ok, sc', rfl⟩

end Walks

private theorem sregTmpl_lands {K : Kernel} {A : List Assumption} {L : Launch} {g : Nat}
    {t : TState} {op : Op} {e : Event} {u : TState}
    (hop : (∃ i, op = .int i) ∨ (∃ m, op = .move m) ∨ ∃ c, op = .cvt c)
    (hsreg : ∀ (vs : List Nat) (u' : TState),
      execLocalA A L g t (op.withSregValues vs) = .ok u' →
      u'.pc = nextPc op t.pc ∨ pollBranch K u'.pc = false)
    (hfire : Fires t.pc (sregTmpl A L g t op) e (some u)) :
    (u.pc = t.pc ∨ u.pc = t.pc + 1) ∨ pollBranch K u.pc = false := by
  unfold sregTmpl at hfire
  simp only [Fires, Option.some.injEq] at hfire
  obtain ⟨vals, -, -, ho⟩ := hfire
  subst ho
  cases h : execLocalA A L g t (op.withSregValues vals) with
  | error f => exact .inl (.inl rfl)
  | ok u' =>
    rcases hsreg vals u' h with h' | h'
    · rcases hop with ⟨i, rfl⟩ | ⟨m, rfl⟩ | ⟨c, rfl⟩ <;>
        exact .inl (.inr (by simpa only [Op.withSregValues, nextPc] using h'))
    · exact .inr h'

private theorem localSreg_lands {K : Kernel} {A : List Assumption} {L : Launch} {g : Nat}
    {t : TState} {op : Op} {r : RuleId} {e : Event} {u : TState}
    (hop : (∃ i, op = .int i) ∨ (∃ m, op = .move m) ∨ ∃ c, op = .cvt c)
    (hsreg : ∀ (vs : List Nat) (u' : TState),
      execLocalA A L g t (op.withSregValues vs) = .ok u' →
      u'.pc = nextPc op t.pc ∨ pollBranch K u'.pc = false)
    (hfire : Fires t.pc (localSregTmpl A L g t r op) e (some u)) :
    (u.pc = t.pc ∨ u.pc = t.pc + 1) ∨ pollBranch K u.pc = false := by
  cases r <;> simp only [localSregTmpl] at hfire
  case threadInt | threadMove | threadCvt => exact sregTmpl_lands hop hsreg hfire
  all_goals
    simp only [Fires] at hfire
    obtain ⟨-, h⟩ := hfire
    cases h

/-- An event step leaves the thread at its position or the next one, unless it reads changing
special registers: the local rule of the values read then decides. -/
private theorem eventTmpl_lands {K : Kernel} {A : List Assumption} {L : Launch} {g : Nat}
    {t : TState} {op : Op} {e : Event} {u : TState}
    (hsreg : ∀ (vs : List Nat) (u' : TState),
      execLocalA A L g t (op.withSregValues vs) = .ok u' →
      u'.pc = nextPc op t.pc ∨ pollBranch K u'.pc = false)
    (hfire : Fires t.pc (eventTmpl A L g t op) e (some u)) :
    (u.pc = t.pc ∨ u.pc = t.pc + 1) ∨ pollBranch K u.pc = false := by
  cases op <;> simp only [eventTmpl] at hfire
  case mem => exact .inl (callbackFrame_fires mem_frame hfire)
  case warp => exact .inl (callbackFrame_fires warp_frame hfire)
  case matrix => exact .inl (callbackFrame_fires matrix_frame hfire)
  case barSync | barSyncN | barArrive => exact .inl (callbackFrame_fires bar_frame hfire)
  case cluster =>
    simp only [Fires, Option.some.injEq] at hfire
    obtain ⟨-, ho⟩ := hfire
    subst ho
    exact .inl (.inr rfl)
  case setMaxReg => exact .inl (callbackFrame_fires setMaxNReg_frame hfire)
  case cpTensor => exact .inl (callbackFrame_fires tensor_frame hfire)
  case prefetchTensor | prefetchBulk => exact .inl (callbackFrame_fires tensorPrefetch_frame hfire)
  case cpAsync | cpAsyncCommit | cpAsyncWait | cpAsyncArrive =>
    exact .inl (callbackFrame_fires cpAsync_frame hfire)
  case asyncStore => exact .inl (callbackFrame_fires asyncStore_frame hfire)
  case cpTensorStore | bulkCommit | bulkWait =>
    exact .inl (callbackFrame_fires tensorStore_frame hfire)
  case clcTryCancel | clcQuery => exact .inl (callbackFrame_fires clc_frame hfire)
  case fence => exact .inl (callbackFrame_fires fence_frame hfire)
  case mbarInit | mbarInval | fenceMbarInit | mbarArrive | mbarWait | cpBulk =>
    exact .inl (callbackFrame_fires (widen_frame tma_frame) hfire)
  case tcCommit => exact .inl (callbackFrame_fires tcCommit_frame hfire)
  case tcLd => exact .inl (callbackFrame_fires tcLd_frame hfire)
  case tcSt => exact .inl (callbackFrame_fires tcSt_frame hfire)
  case tcAlloc | tcDealloc | tcRelinquish | tcMma | tcFenceBefore | tcFenceAfter | tcWaitLd |
      tcWaitSt | tcCp | tcShift => exact .inl (callbackFrame_fires tc_frame hfire)
  case int i =>
    simp only [Op.rule] at hfire
    split at hfire
    · exact localSreg_lands (.inl ⟨i, rfl⟩) hsreg hfire
    · exact absurd hfire.2 (by simp)
  case move m =>
    simp only [Op.rule] at hfire
    split at hfire
    · exact localSreg_lands (.inr (.inl ⟨m, rfl⟩)) hsreg hfire
    · exact absurd hfire.2 (by simp)
  case cvt c =>
    simp only [Op.rule] at hfire
    split at hfire
    · exact localSreg_lands (.inr (.inr ⟨c, rfl⟩)) hsreg hfire
    · exact absurd hfire.2 (by simp)
  all_goals
    simp only [Fires] at hfire
    obtain ⟨-, h⟩ := hfire
    cases h

/-! ### Walks -/

section WalksLands
variable {K : Kernel} {A : List Assumption} {L : Launch} {g : Nat}

/-- A step into a poll branch comes from the position before it. -/
private theorem wstep_into_lands {s s' : TState} {ev : Option Event}
    (hs : WStep K A L g s ev s') (hloc : LocalLands K A L) (hpb : pollBranch K s'.pc = true)
    {ins : Instr} (hc : K.code[s'.pc]? = some ins) (hl : ins.op.isLocal = true) :
    s.pc + 1 = s'.pc := by
  have hnt := (pollBranch_spec hpb).2.1
  rcases hs with ⟨-, ht⟩ | ⟨e, -, he⟩
  · unfold Tau out at ht
    cases hf : s.fault with
    | some f => simp [hf] at ht
    | none =>
      simp only [hf] at ht
      cases hc' : K.code[s.pc]? with
      | none => simp [hc'] at ht
      | some ins' =>
        simp only [hc'] at ht
        cases hg : guardHolds s ins'.guard with
        | error f => simp [hg] at ht
        | ok b =>
          cases b with
          | false =>
            simp only [hg, Out.tau.injEq] at ht
            subst ht
            rfl
          | true =>
            simp only [hg] at ht
            split at ht
            · split at ht
              · rename_i t1 hex
                simp only [Out.tau.injEq] at ht
                subst ht
                rcases hloc.step g s ins' t1 hc' hex with hpc | hpc
                · unfold nextPc at hpc
                  split at hpc
                  · rename_i tgt u hop
                    rw [hpc] at hnt hc
                    rw [branchTarget_of hc' hop] at hnt
                    cases hnt
                  · exact hpc.symm
                · rw [hpc] at hpb
                  cases hpb
              · cases ht
            · cases ht
  · obtain ⟨ins', hc', hl', hfire⟩ := estep_event_source he
    rcases eventTmpl_lands (K := K) (A := A) (L := L) (g := g) (t := s) (op := ins'.op) (e := e)
      (u := s') (fun vs u' hex => hloc.sreg g s ins' vs u' hc' hex) hfire with
      (hpc | hpc) | hpb'
    · rw [hpc] at hc
      rw [hc] at hc'
      cases hc'
      rw [hl] at hl'
      cases hl'
    · exact hpc.symm
    · rw [hpb'] at hpb
      cases hpb

/-- At a poll branch, the record before is the poll's event, when local steps land. -/
private theorem walk_poll_before_lands {es : List Event} {vs : List Visit}
    (h : Walk K A L g {} es vs) (hloc : LocalLands K A L) {i : Nat} {v : Visit}
    (hv : vs[i]? = some v) (hb : pollBranch K v.pc = true) :
    0 < i ∧ ∃ u m p ok acq sc, vs[i - 1]? = some u ∧
      u.ev = some ⟨v.pc - 1, .wait m p ok acq sc⟩ := by
  obtain ⟨h0, -, dst, neg, tgt, base, off, par, acq, sc, hcb, hcw⟩ := pollBranch_spec hb
  have hi : 0 < i := by
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · have := walk_zero_pc h hv
      simp only at this
      omega
    · exact hi
  refine ⟨hi, ?_⟩
  obtain ⟨u, hu⟩ : ∃ u, vs[i - 1]? = some u := by
    have := (List.getElem?_eq_some_iff.mp hv).1
    exact ⟨_, List.getElem?_eq_getElem (by omega)⟩
  have hv' : vs[i - 1 + 1]? = some v := by rwa [Nat.sub_add_cancel hi]
  obtain ⟨s, ev, s', ev', rfl, rfl, hst⟩ := walk_step_at h hu hv'
  simp only [visit_pc] at hb hcb hcw h0 ⊢
  have hpc := wstep_into_lands hst hloc hb hcb rfl
  rw [← hpc, Nat.add_sub_cancel] at hcw
  obtain ⟨m, p, ok, sc', rfl⟩ := wstep_poll hst hcw
  refine ⟨_, m, p, ok, acq, sc', hu, ?_⟩
  simp only [visit_ev, ← hpc, Nat.add_sub_cancel]

end WalksLands

private theorem visit_events_succ {vs : List Visit} {i : Nat} {u : Visit} (hu : vs[i]? = some u)
    {e : Event} (he : u.ev = some e) : Visit.events vs (i + 1) = Visit.events vs i + 1 := by
  unfold Visit.events
  rw [List.take_add_one, hu]
  simp [List.filterMap_append, he]


/-- A property of states that every step of a thread keeps (a local step or an event with a next
state) holds at the state of every record of a walk from a state that has it. -/
theorem walk_inv {K : Kernel} {A : List Assumption} {L : Launch} {g : Nat}
    {I : TState → Prop} (hI : ∀ s ev s', I s → WStep K A L g s ev s' → I s') {t : TState}
    {es : List Event} {vs : List Visit} (h : Walk K A L g t es vs) (ht : I t) {r : Nat}
    {v : Visit} (hv : vs[r]? = some v) : ∃ s ev, I s ∧ v = visit K L g s ev := by
  induction h generalizing r with
  | stop => simp at hv
  | @tau t t' es vs hst hw ih =>
    cases r with
    | zero => exact ⟨t, none, ht, by simpa using hv.symm⟩
    | succ r => exact ih (hI _ _ _ ht (.inl ⟨rfl, hst⟩)) (by simpa using hv)
  | @ev t t' e es vs hst hw ih =>
    cases r with
    | zero => exact ⟨t, some e, ht, by simpa using hv.symm⟩
    | succ r => exact ih (hI _ _ _ ht (.inr ⟨e, rfl, hst⟩)) (by simpa using hv)
  | @last t e hst =>
    cases r with
    | zero => exact ⟨t, some e, ht, by simpa using hv.symm⟩
    | succ r => simp at hv

theorem not_warpDivergent_synced {U : Nat → Prop} {L : Launch} {K : Kernel} {A : List Assumption}
    {X : Execution}
    (hK : ∀ pc ins, K.code[pc]? = some ins → laneCompared ins = true →
      pollBranch K pc = true ∨ U pc)
    (hU : ¬ WarpDivergentAt U L K A X) (hloc : LocalLands K A L)
    (hsync : V5.PollSynced L K A X) : ¬ WarpDivergent L K A X := by
  rintro ⟨g, h, hg, hh, hgh, eg, eh, vg, vh, hpg, hph, hwg, hwh, i, j, pc, vi, vj, hvi, hvj,
    hpi, hpj, hgrp, hdis, hng, hnh, hnot⟩
  obtain ⟨s, ev, rfl⟩ := walk_state hwg hvi
  obtain ⟨ins, hins, hl⟩ : ∃ ins, K.code[s.pc]? = some ins ∧ laneCompared ins = true := by
    rcases hdis with ⟨b, -, hb, -, -⟩ | ⟨x, -, hx, -, -⟩
    · exact visit_compared_guard hb
    · exact visit_compared_index hx
  simp only [visit_pc] at hpi
  subst hpi
  rcases hK _ _ hins hl with hpb | hu
  swap
  · exact hU ⟨g, h, hg, hh, hgh, eg, eh, vg, vh, hpg, hph, hwg, hwh, i, j, s.pc, _, vj,
      hu, hvi, hvj, rfl, hpj, hgrp, hdis, hng, hnh, hnot⟩
  obtain ⟨h0, -, dst, neg, tgt, base, off, par, acq, sc, hcb, hcw⟩ := pollBranch_spec hpb
  have hw : SameWarp L g h := by
    simpa [Kernel.uniformScopeAt, hcb, Op.uniformScope, SameUniformGroup] using hgrp
  obtain ⟨hi, ug, mg, pg, okg, acqg, scg, hug, hugev⟩ := walk_poll_before_lands hwg hloc hvi hpb
  have hpb' : pollBranch K vj.pc = true := by rw [hpj]; exact hpb
  obtain ⟨hj, uh, mh, ph, okh, acqh, sch, huh, huhev⟩ := walk_poll_before_lands hwh hloc hvj hpb'
  rw [hpj] at huhev
  simp only [visit_pc] at hugev
  obtain ⟨hxg, -⟩ := walk_event_get hwg hpg hug hugev
  obtain ⟨hxh, -⟩ := walk_event_get hwh hph huh huhev
  have hig : Visit.events vg i = Visit.events vg (i - 1) + 1 := by
    have := visit_events_succ hug hugev
    rwa [Nat.sub_add_cancel hi] at this
  have hjh : Visit.events vh j = Visit.events vh (j - 1) + 1 := by
    have := visit_events_succ huh huhev
    rwa [Nat.sub_add_cancel hj] at this
  by_cases hs : mg = mh ∧ A.any (·.uniPoll s.pc) = true
  · obtain ⟨rfl, hs⟩ := hs
    exact hnot ⟨hs, ⟨dst, neg, tgt, _, base, off, par, acq, sc, hcb, hcw, rfl⟩, ug, uh, mg, pg,
      ph, okg, okh, acqg, acqh, scg, sch, hug, huh, hi, hj, hugev, huhev⟩
  · have hd : mg ≠ mh ∨ A.any (·.uniPoll (s.pc - 1 + 1)) = false := by
      rw [Nat.sub_add_cancel h0]
      by_cases hm : mg = mh
      · exact .inr (by simpa [hm] using hs)
      · exact .inl hm
    have hpb1 : PTX.V5.pollBranch K (s.pc - 1 + 1) = true := by
      rw [Nat.sub_add_cancel h0, ← pollBranch_eq_v5]; exact hpb
    rcases hsync _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hg hh hgh hw hxg hxh hpb1 hd with
      ⟨a, ha, hab⟩ | ⟨a, ha, hab⟩
    · exact hng ⟨a, _, by unfold Visit.events at hig ⊢; omega,
        by unfold Visit.events at hjh ⊢; omega, hab⟩
    · exact hnh ⟨a, _, by unfold Visit.events at hjh ⊢; omega,
        by unfold Visit.events at hig ⊢; omega, hab⟩

end PTX.Kernels.InklingRelDecode.Proof.WarpVisits

end
end

/-! ## Lib.StrictLane5 -/

section

public section

/-! # No undefined behaviour in a lane from a strict window under an invariant (V5)

The V5 form of the strict window of a lane (`Lemmas/Kernel/NoUbStrictQLane.lean` for the legacy
machines): a machine whose strict steps need an invariant `Q` of the concrete state and a
well-formedness `Wf` of the events (`SiteMachine.StepForQ`). The machine follows the lane to the
state `dk0` before event `k0`, where `Q` holds by the state alone; from there every step up to the
event at hand is strict (`SiteMachine.strictQ_windowPc`), so the state before the event is a
concrete state that satisfies `Q`, whose template is not undefined behaviour (`safe`). A machine
that lost the lane before the event lost it at an event that is the exit (`live`).

`okAt`: a predicate closed under the machine's steps on well-formed events at the pc of their
state holds of every state of the lane before an event without undefined behaviour before it. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Frame5
open PTX PTX.V5 PTX.V5.Core PTX.V5.Frame

noncomputable section

variable {mode : SafetyMode} {K : Kernel} {A : List Assumption} {L : Launch} {mem0 : Mem0}
  {C : ∀ g, SiteMachine mode K A L g} {J : ∀ g, (C g).D → Prop} {X : Execution}

/-- The machine's state after a window of events. -/
theorem stateAt_window {g k0 n : Nat} {dk0 dn : (C g).D}
    (h0 : stateAt C X g k0 = some (some dk0)) (h : stateAt C X g (k0 + n) = some (some dn)) :
    (C g).toMachine.after (some dk0) (((X.tr g).drop k0).take n) = some (some dn) := by
  unfold stateAt at h0 h
  rw [List.take_add] at h
  erw [Core.Machine.after_append, h0] at h
  exact h

/-- **A lane has no undefined-behaviour event at the end of a strict window.** -/
theorem noUb_strictQ_lane (hC : ∀ g < L.threads, (C g).Sound)
    (hX : Consistent L K A mem0 X) {g : Nat} (hF : ∀ k, FollowedAt C J X g k)
    {Q : TState → Prop} {Wf : Event → Prop} {Ok : (C g).D → Prop}
    (hS : ∀ d e, Ok d → (C g).StepForQ Q Wf d e)
    (hOk : ∀ d e d', Ok d → Wf e → e.pc = (C g).pc d → (C g).next d e = some (some d') →
      Ok d')
    {k0 m : Nat} {dk0 : (C g).D} (h0 : stateAt C X g k0 = some (some dk0)) (hOk0 : Ok dk0)
    (hQ0 : ∀ t, (C g).AtD dk0 t → (C g).inv dk0 → Q t) {e : Event}
    (he : X.get (g, k0 + (m + 1)) = some e)
    (hW : ∀ j, k0 ≤ j → j < k0 + (m + 1) → ∀ ej, X.get (g, j) = some ej → Wf ej)
    (safe : ∀ σ t ins, stateAt C X g (k0 + (m + 1)) = some (some σ) → Ok σ → J g σ →
      e.pc = (C g).pc σ → (C g).AtD σ t → (C g).inv σ → Q t → K.code[(C g).pc σ]? = some ins →
      ∀ f, eventTmpl A L g t ins.op ≠ .ub f)
    (live : ∀ i d v, k0 ≤ i → i < k0 + (m + 1) → Ok d → X.get (g, i) = some v →
      stateAt C X g i = some (some d) → J g d → NoUbBefore X g (i + 1) →
      (C g).next d v = none → v.kind = .exit) (f : Fault) : e.kind ≠ .ub f := by
  intro hk
  have nu := noUbBefore_of_get hX he
  have hg := lt_of_get hX he
  obtain ⟨o, hr⟩ := hX.thr g hg
  have hlen : ∀ n, X.get (g, n) = some e → n < (X.tr g).length := fun n h =>
    (List.getElem?_eq_some_iff.mp h).1
  have window : ∀ n dn e', k0 < n → n ≤ k0 + (m + 1) → stateAt C X g n = some (some dn) →
      (X.tr g)[n]? = some e' → Ok dn ∧ ∃ t1 o', (C g).AtD dn t1 ∧ (C g).inv dn ∧ Q t1 ∧
        EStep K A L g t1 e' o' := by
    intro n dn e' hn1 hn2 hdn hen
    obtain ⟨n', rfl⟩ : ∃ n', n = k0 + (n' + 1) := ⟨n - k0 - 1, by omega⟩
    have hd := stateAt_window h0 hdn
    refine SiteMachine.strictQ_windowPc (hC g hg) hS hOk hr (SiteMachine.reach_init (hC g hg))
      (by unfold stateAt at h0; exact h0) hOk0 hQ0 (fun ej hej => ?_) hd ?_
    · obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hej
      rw [List.getElem?_take] at hj
      split_ifs at hj with hjn
      rw [List.getElem?_drop] at hj
      exact hW (k0 + j) (by omega) (by omega) _ hj
    · simpa using hen
  cases hs : stateAt C X g (k0 + (m + 1)) with
  | some o =>
    cases o with
    | some σ =>
      obtain ⟨hOkσ, t1, o', hat, hi, hq, hes⟩ := window (k0 + (m + 1)) σ e (by omega) le_rfl hs he
      obtain ⟨ins, hc, hfire⟩ := SiteMachine.fired_of_atD (hC g hg).steps hat hi hes
      have hu := fires_ub hfire hk
      exact safe σ t1 ins hs hOkσ ((hF _).2 σ hs) (EventFrame.fires_source_pc hfire) hat hi hq
        hc f hu
    | none => exact (hF _).1 hs
  | none =>
    obtain ⟨i, hik, d, v, hi, hd, hn, -⟩ := first_stop_event (C := C) (g := g)
      (k := k0 + (m + 1)) (.inl hs)
    have hn' : (C g).next d v = none :=
      next_none_of_stop hi hd hn (fun h => (hF (i + 1)).1 h)
    have alive_le : ∀ j ≤ k0, ∃ d', stateAt C X g j = some (some d') := by
      intro j hj
      cases hs' : stateAt C X g j with
      | none => rw [stateAt_none_mono hs' hj] at h0; cases h0
      | some o' =>
        cases o' with
        | none => exact absurd hs' (hF j).1
        | some d' => exact ⟨d', rfl⟩
    have hik0 : k0 ≤ i := by
      by_contra hlt
      obtain ⟨a, ha⟩ := alive_le (i + 1) (by omega)
      rw [stateAt_succ hi, hd] at ha
      change (C g).next d v = _ at ha
      rw [hn'] at ha
      cases ha
    have hOkd : Ok d := by
      rcases Nat.eq_or_lt_of_le hik0 with heq | hlt
      · subst heq
        rw [h0] at hd
        obtain rfl := Option.some.inj (Option.some.inj hd)
        exact hOk0
      · exact (window i d v hlt (by omega) hd hi).1
    have hx := live i d v hik0 hik hOkd hi hd ((hF i).2 d hd) (fun u hu => nu u (by omega)) hn'
    have hl := run_end_last hr hi (.inr hx)
    have hk' : k0 + (m + 1) < (X.tr g).length := hlen _ he
    omega

/-- **A predicate closed under the machine's steps** on well-formed events at the pc of their
state holds of the lane's state before every event without undefined behaviour before it. -/
theorem okAt (hC : ∀ g < L.threads, (C g).Sound) (hX : Consistent L K A mem0 X) {g : Nat}
    {Wf : Event → Prop} {Ok : (C g).D → Prop}
    (hOk : ∀ d e d', Ok d → Wf e → e.pc = (C g).pc d → (C g).next d e = some (some d') →
      Ok d') (hinit : Ok (C g).init) :
    ∀ {k : Nat} {d : (C g).D}, stateAt C X g k = some (some d) →
      (∀ j < k, ∀ ej, X.get (g, j) = some ej → (∀ f, ej.kind ≠ .ub f) ∧ Wf ej) → Ok d
  | 0, d, h, _ => by
    rw [stateAt_zero] at h
    obtain rfl := Option.some.inj (Option.some.inj h)
    exact hinit
  | k + 1, d, h, hW => by
    by_cases hlt : k < (X.tr g).length
    swap
    · have h' : stateAt C X g k = some (some d) := by
        rw [stateAt_of_le (by omega)] at h ⊢
        exact h
      exact okAt hC hX hOk hinit h' fun j hj => hW j (by omega)
    have hek : (X.tr g)[k]? = some (X.tr g)[k] := List.getElem?_eq_getElem hlt
    rw [stateAt_succ hek] at h
    rcases hs : stateAt C X g k with _ | _ | dk
    · rw [hs] at h; cases h
    · rw [hs] at h; cases h
    · rw [hs] at h
      have hn : (C g).next dk (X.tr g)[k] = some (some d) := h
      obtain ⟨hu, hw⟩ := hW k (by omega) _ hek
      have hpc := event_pcU hC hX (k := k) hek hs hu
      exact hOk dk _ d (okAt hC hX hOk hinit hs fun j hj => hW j (by omega)) hw hpc hn

end

end PTX.Kernels.InklingRelDecode.Proof.Frame5

end
end

/-! ## Lib.WriteCta -/

section

public section

/-! A shared-symbol store writes in the issuing CTA. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Lib
open PTX PTX.V5.Domain

/-- A store to the CTA's shared memory at a symbol address. -/
@[expose] def sharedSymStore : Op → Bool
  | .mem a => match a.kind, a.space, a.addr.base with
    | .store, some (.shared .cta), .sharedSym _ => true
    | _, _, _ => false
  | _ => false

/-- **Every dynamic store of the code is a store to the CTA's shared memory at a symbol
address.** -/
theorem kernel_dynWrite_sharedSym :
    OpPcsFast kernel.code (fun op => dynamicAccess op && writeOp op && !sharedSymStore op) [] =
      true := by
  decide +kernel

theorem sharedSymStore_form {op : Op} (h : sharedSymStore op = true) :
    ∃ a o, op = .mem a ∧ a.kind = .store ∧ a.space = some (.shared .cta) ∧
      a.addr.base = .sharedSym o := by
  cases op with
  | mem a =>
    refine ⟨a, ?_⟩
    simp only [sharedSymStore] at h
    cases hk : a.kind <;> cases hs : a.space <;> cases hb : a.addr.base <;>
      simp_all
    all_goals (revert h; split <;> simp_all)
  | _ => simp [sharedSymStore] at h

/-- A store's template that writes has its footprint as the write's. -/
theorem accessTmpl_store_write {A : List Assumption} {L : Launch} {g : Nat} {t : TState}
    {a : MemAccess} {acc : Acc} {bs : List Byte} {u : TState} (hk : a.kind = .store)
    (h : accessTmpl A L g t a = .write acc bs u) : accessAcc L g t a = .ok acc := by
  simp only [accessTmpl, hk] at h
  cases hacc : accessAcc L g t a with
  | error f => simp [hacc] at h
  | ok acc' =>
    simp only [hacc] at h
    cases hs : a.srcs[t.sub]? with
    | none => simp [hs] at h
    | some o =>
      simp only [hs] at h
      cases hv : (readValue L g t a.elem.width o >>= storeValue a.elem.width) with
      | error f => simp [hv] at h
      | ok v =>
        simp only [hv, Tmpl.write.injEq] at h
        rw [h.1]

/-- The footprint of an access to the CTA's shared memory at a symbol address is in the thread's
own CTA. -/
theorem accessAcc_sharedSym {L : Launch} {g : Nat} {t : TState} {a : MemAccess} {o : Nat}
    {acc : Acc} (hsp : a.space = some (.shared .cta)) (hb : a.addr.base = .sharedSym o)
    (h : accessAcc L g t a = .ok acc) : acc.loc.cta = g / L.block := by
  have hmap : ∀ {α : Type} {f : α → Acc} {x : Exec α} {r : Acc}, f <$> x = .ok r →
      ∃ y, x = .ok y ∧ f y = r := by
    intro α f x r hx
    cases x with
    | error e => simp at hx
    | ok y => exact ⟨y, rfl, by simpa using hx⟩
  have hl : accessLoc L g t a = .ok ⟨.shared, g / L.block,
      wrapAddr 32 (BitVec.ofNat 64 (L.sharedBase + o)) a.addr.off⟩ := by
    simp [accessLoc, hsp, hb, pure, Except.pure]
  unfold accessAcc at h
  simp only [bind, Except.bind, hl] at h
  repeat' (first | split at h | contradiction)
  obtain ⟨acc0, h0, he⟩ := hmap h
  obtain ⟨-, h2⟩ := elemAcc_local h0
  subst he
  simp only [semAcc_loc]
  exact h2

/-- **A write of a store to the CTA's shared memory at a symbol address is in the thread's own
CTA.** -/
theorem sharedSym_write_cta {A : List Assumption} {L : Launch} {g : Nat} {t : TState}
    {a : MemAccess} {o pc epc : Nat} {acc : Acc} {bs : List Byte} {u : Option TState}
    (hk : a.kind = .store) (hsp : a.space = some (.shared .cta)) (hb : a.addr.base = .sharedSym o)
    (hf : Fires pc (eventTmpl A L g t (.mem a)) ⟨epc, .wr acc bs⟩ u) :
    acc.loc.cta = g / L.block := by
  rcases fires_write_tmpl hf with ⟨u', hm⟩ | ⟨u', hm, -⟩
  swap
  · have := memTmpl_isMem (A := A) (L := L) (g := g) (t := t) (a := a)
    simp only [eventTmpl] at hm
    rw [hm] at this
    exact this.elim
  simp only [eventTmpl, memTmpl] at hm
  split at hm
  · rename_i hb'
    rw [hb] at hb'
    cases hb'
  · exact absurd hm atomTmpl_noWrite
  · split at hm
    · exact accessAcc_sharedSym hsp hb (accessTmpl_store_write hk hm)
    · cases hm

/-- **A shared write of an instruction of the code is in the thread's own CTA.** -/
theorem code_write_cta {A : List Assumption} {L : Launch} {g : Nat} {t : TState} {ins : Instr}
    {pc epc : Nat} {acc : Acc} {bs : List Byte} {u : Option TState}
    (hc : kernel.code[pc]? = some ins)
    (hf : Fires pc (eventTmpl A L g t ins.op) ⟨epc, .wr acc bs⟩ u)
    (hsp : acc.loc.space = .shared) : acc.loc.cta = g / L.block := by
  rcases fires_write_loc hf rfl with ⟨-, h2⟩ | hd
  · exact h2 hsp
  · have hwo := fires_write_op hf (rfl : (⟨epc, .wr acc bs⟩ : Event).kind = .wr acc bs)
    by_cases hs : sharedSymStore ins.op = true
    · obtain ⟨a, o, hop, hk, hsp', hb⟩ := sharedSymStore_form hs
      rw [hop] at hf
      exact sharedSym_write_cta hk hsp' hb hf
    · have := OpPcsFast.mem kernel_dynWrite_sharedSym hc (by simp [hd, hwo, hs])
      simp at this

end PTX.Kernels.InklingRelDecode.Proof.Lib

end
end

/-! ## Lib.WarpGuard -/

section

public section

/-! # The guards of the guarded `.sync.aligned` `tcgen05` instructions agree in a warp

Besides the six poll branches, six instructions of the program compare a guard between the lanes
of a warp (`Instr.laneCompared`): `@%p3 tcgen05.alloc` (pc 11), `@%p3
tcgen05.relinquish_alloc_permit` (pc 15), `@%p3 tcgen05.dealloc` (pc 2851, 2854), and the two
`tcgen05.st` guarded by `%p172` (pc 1009) and `%p171` (pc 2328) (`guardPcs`, `lane_ok`).

The guard registers are written only by `mov.u32 %r1, %tid.x` (pc 8, register 462), `setp.lt.u32
%p3, %r1, 32` (pc 9, register 3), `mov.pred %p172, -1` (pc 1008) and `mov.pred %p171, -1`
(pc 2327); no other instruction writes them (`keeps_ok`). So at every state of a thread, from the
launch state on, register 462 is unset or `%tid.x`, register 3 is unset or `tid < 32`, and
registers 171 and 172 are unset or true (`GOk`, kept by every step: `step_ok`). The record of a
walk at one of the six positions then has no guard value or the warp's value, so two lanes of a
warp never disagree there (`not_divergentAt`). -/

namespace PTX.Kernels.InklingRelDecode.Proof.Lib
open PTX.V5.Core (b32)
open PTX PTX.Proof PTX.EventFrame
open PTX.V5.Domain (laneCompared pollBranch WarpDivergentAt)

noncomputable section
set_option maxRecDepth 100000

theorem trunc32Mod (x : Nat) :
    truncBits 32 (BitVec.ofNat 64 x) = BitVec.ofNat 64 (x % 2 ^ 32) := by
  apply BitVec.eq_of_toNat_eq
  simp only [truncBits, BitVec.toNat_ofNat]
  have h : (2 : Nat) ^ 32 ∣ 2 ^ 64 := Nat.pow_dvd_pow 2 (by decide)
  rw [Nat.mod_mod_of_dvd _ h]

/-- In a launch whose CTA is `(block, 1, 1)`, `%tid.x` is the thread's index in the CTA. -/
theorem tidOfX {L : Launch} (hn : L.ntid = ⟨L.block, 1, 1⟩) (g : Nat) :
    ((L.tidOf g).get .x) = g % L.block := by
  simp only [Launch.tidOf, Dim3.coord, hn, Nat.mod_mod, Nat.mod_one, Nat.mul_one]
  rcases Nat.eq_zero_or_pos L.block with h0 | hpos
  · simp [h0, Dim3.get]
  · simp [Dim3.get]

/-- An operation that is neither a floating instruction nor a conversion takes the Core rule: no
assumption of the kernel has a local rule for it. -/
theorem asmsNone {L : Launch} {g : Nat} {t : TState} {op : Op}
    (hf : ∀ f, op ≠ .float f) (hc : ∀ c, op ≠ .cvt c) :
    ∀ a ∈ Assumptions.all, a.localRule L g t op = none := by
  have h1 : Assumption.FloatForm.ofOp op = none := by
    cases op <;> first | rfl | exact absurd rfl (hf _) | exact absurd rfl (hc _)
  have h2 : Assumption.ApproxForm.ofOp op = none := by
    cases op <;> first | rfl | exact absurd rfl (hf _)
  intro a ha
  simp only [Assumptions.all, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  rotate_right
  · rfl
  · exact Assumption.idealReal_localRule_none fun f h => by rw [h1] at h; cases h
  · exact Assumption.approxExact_localRule_none fun f h => by rw [h2] at h; cases h
  · rfl
  all_goals first | rfl | simp only [Assumptions.lg2Exact, Assumptions.divFullExact,
    Assumptions.negExact, Assumptions.bf16Exact]
  all_goals cases op <;> first | exact absurd rfl (hf _) | exact absurd rfl (hc _) | simp

/-! ## The positions and the static checks -/

/-- The guarded `.sync.aligned` `tcgen05` instructions. -/
@[expose] def guardPcs : List Nat := [11, 15, 1009, 2328, 2851, 2854]

/-- The positions of `guardPcs`. -/
@[expose] def U (pc : Nat) : Prop := pc ∈ guardPcs

/-- The guard register of each of `guardPcs`. -/
@[expose] def guardReg (pc : Nat) : Nat := if pc = 1009 then 172 else if pc = 2328 then 171 else 3

/-- The registers that hold `%tid.x` and the three guards, and their writers. -/
@[expose] def gRegs : List Nat := [462, 3, 171, 172]
@[expose] def gWriters : List Nat := [8, 9, 1008, 2327]

/-- Every lane-comparing instruction is a poll branch or one of `guardPcs`. -/
theorem laneOk_true : kernel.code.zipIdx.all (fun p => !laneCompared p.1 ||
    pollBranch kernel p.2 || guardPcs.contains p.2) = true := by
  decide +kernel

theorem lane_ok : ∀ pc ins, kernel.code[pc]? = some ins → laneCompared ins = true →
    pollBranch kernel pc = true ∨ U pc := by
  intro pc ins hc hl
  have h := List.all_eq_true.mp laneOk_true (ins, pc) (List.mem_zipIdx_iff_getElem?.mpr hc)
  simp only [hl, Bool.not_true, Bool.false_or, Bool.or_eq_true] at h
  rcases h with h | h
  · exact .inl h
  · exact .inr (by simpa [U] using h)

/-- No instruction but the writers writes a register of `gRegs`. -/
theorem keepsOk_true : kernel.code.zipIdx.all (fun p => gWriters.contains p.2 ||
    gRegs.all fun r => !(writesRegs p.1.op).contains r && !(eventWrites p.1.op).contains r) =
      true := by
  decide +kernel

theorem keeps_ok {pc : Nat} {ins : Instr} (hc : kernel.code[pc]? = some ins)
    (hw : pc ∉ gWriters) {r : Nat} (hr : r ∈ gRegs) :
    r ∉ writesRegs ins.op ∧ r ∉ eventWrites ins.op := by
  have h := List.all_eq_true.mp keepsOk_true (ins, pc) (List.mem_zipIdx_iff_getElem?.mpr hc)
  have hw' : gWriters.contains pc = false := by simpa using hw
  rw [hw', Bool.false_or] at h
  have := List.all_eq_true.mp h r hr
  simpa using this

/-- No software `exp2` instance writes a register of `gRegs`, and the instruction at each site
is a floating instruction. -/
theorem emuOk_true : Assumptions.emuSites.all (fun pc => (gRegs.all fun r =>
    !(emuW pc).contains r) && (match kernel.code[pc]? with
      | some ⟨_, .float _⟩ => true | _ => false)) = true := by
  decide +kernel

theorem emu_keeps {pc : Nat} (hs : Assumptions.emuSites.contains pc = true) {r : Nat}
    (hr : r ∈ gRegs) : r ∉ emuW pc := by
  have h := (Bool.and_eq_true _ _).mp
    (List.all_eq_true.mp emuOk_true pc (by simpa using hs))
  have := List.all_eq_true.mp h.1 r hr
  simpa using this

theorem emu_float {pc : Nat} (hs : Assumptions.emuSites.contains pc = true) {ins : Instr}
    (hc : kernel.code[pc]? = some ins) : ∃ f, ins.op = .float f := by
  have h := (Bool.and_eq_true _ _).mp
    (List.all_eq_true.mp emuOk_true pc (by simpa using hs))
  have h2 := h.2
  rw [hc] at h2
  obtain ⟨gd, op⟩ := ins
  cases op <;> simp at h2
  exact ⟨_, rfl⟩

/-- Each of `guardPcs` is a uniform instruction guarded by its `guardReg`, and no `brx.idx`. -/
theorem guardOk_true : guardPcs.all (fun pc => match kernel.code[pc]? with
    | some ins => ins.guard == some (guardReg pc, false) && ins.op.uniform &&
        (match ins.op with | .brx .. => false | _ => true) && ins.op.uniformScope == .warp
    | none => false) = true := by
  decide +kernel

theorem guard_at {pc : Nat} (hp : U pc) : ∃ ins, kernel.code[pc]? = some ins ∧
    ins.guard = some (guardReg pc, false) ∧ ins.op.uniform = true ∧
    (∀ i ts u, ins.op ≠ .brx i ts u) ∧ ins.op.uniformScope = .warp := by
  have h := List.all_eq_true.mp guardOk_true pc hp
  cases hc : kernel.code[pc]? with
  | none => simp [hc] at h
  | some ins =>
    rw [hc] at h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
    refine ⟨ins, rfl, h1, h2, fun i ts u he => ?_, h4⟩
    rw [he] at h3
    cases h3

/-- The writers are local instructions. -/
theorem writers_local : gWriters.all (fun pc => match kernel.code[pc]? with
    | some ins => ins.op.isLocal | none => false) = true := by
  decide +kernel

/-! ## The invariant -/

variable {L : Launch} {g : Nat}

/-- Register `r` is unset or holds `v`. -/
@[expose] def Tr (r : Nat) (v : Value) (t : TState) : Prop := t.regs r = none ∨ t.regs r = some v

/-- The value of `%p3`: the thread is in warp 0 of its CTA. -/
@[expose] def p3v (L : Launch) (g : Nat) : Bool := decide (g % L.block < 32)

/-- The registers of `gRegs` hold `%tid.x`, `tid < 32`, true, true, or are unset. -/
@[expose] def GOk (L : Launch) (g : Nat) (t : TState) : Prop :=
  Tr 462 (b32 (g % L.block)) t ∧ Tr 3 (.pred (p3v L g)) t ∧ Tr 171 (.pred true) t ∧
    Tr 172 (.pred true) t

theorem gOk_init : GOk L g {} := ⟨.inl rfl, .inl rfl, .inl rfl, .inl rfl⟩

theorem GOk.of_regs {s u : TState} (h : GOk L g s) (hk : ∀ r ∈ gRegs, u.regs r = s.regs r) :
    GOk L g u := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold Tr; rw [hk 462 (by simp [gRegs])]; exact h1
  · unfold Tr; rw [hk 3 (by simp [gRegs])]; exact h2
  · unfold Tr; rw [hk 171 (by simp [gRegs])]; exact h3
  · unfold Tr; rw [hk 172 (by simp [gRegs])]; exact h4

/-! ## The writers' steps -/

theorem exec_8 (hn : L.ntid = ⟨L.block, 1, 1⟩) (hb : L.block = 256) {t : TState} (ht : t.pc = 8)
    {ins : Instr} (hc : kernel.code[t.pc]? = some ins) :
    execLocalA Assumptions.all L g t ins.op = .ok (next (setReg t 462 (b32 (g % L.block)))) := by
  rw [ht, (show kernel.code[8]? = _ from (code_at% 8))] at hc
  cases hc
  rw [(segFree (pc := 8) (by decide)).exec ht,
    execLocalRule_of_none (asmsNone (by simp) (by simp))]
  have hpos : g % L.block % 4294967296 = g % L.block := Nat.mod_eq_of_lt (by rw [hb]; omega)
  rw [execLocal]
  · simp [execMove, readValue, readBits, sregValue, SReg.width, tidOfX hn, trunc32Mod,
      hpos, b32, Value.bytes, bind, Except.bind, pure, Except.pure, DType.width]
  · rfl

theorem exec_9 (hb : L.block = 256) {t : TState} (ht : t.pc = 9) {ins : Instr}
    (hc : kernel.code[t.pc]? = some ins) (h : t.regs 462 = some (b32 (g % L.block))) :
    execLocalA Assumptions.all L g t ins.op = .ok (next (setReg t 3 (.pred (p3v L g)))) := by
  rw [ht, (show kernel.code[9]? = _ from (code_at% 9))] at hc
  cases hc
  rw [(segFree (pc := 9) (by decide)).exec ht,
    execLocalRule_of_none (asmsNone (by simp) (by simp))]
  rw [execLocal]
  · have hpos : g % L.block % 4294967296 = g % L.block := Nat.mod_eq_of_lt (by rw [hb]; omega)
    simp [execInt, readBits, readReg, h, b32, trunc32Mod, hpos, PTX.compare,
      bind, Except.bind, pure, Except.pure, DType.width, DType.kind?, p3v]
    rw [hb]
    congr 4
    apply propext
    omega
  · rfl

theorem exec_9_none {t : TState} (ht : t.pc = 9) {ins : Instr}
    (hc : kernel.code[t.pc]? = some ins) (h : t.regs 462 = none) {u : TState} :
    execLocalA Assumptions.all L g t ins.op ≠ .ok u := by
  rw [ht, (show kernel.code[9]? = _ from (code_at% 9))] at hc
  cases hc
  rw [(segFree (pc := 9) (by decide)).exec ht,
    execLocalRule_of_none (asmsNone (by simp) (by simp))]
  rw [execLocal]
  · simp [execInt, readBits, readReg, h, bind, Except.bind, throw, throwThe,
      MonadExceptOf.throw]
  · rfl

theorem exec_pred {t : TState} (ht : t.pc = 1008 ∨ t.pc = 2327) {ins : Instr}
    (hc : kernel.code[t.pc]? = some ins) :
    execLocalA Assumptions.all L g t ins.op =
      .ok (next (setReg t (if t.pc = 1008 then 172 else 171) (.pred true))) := by
  rcases ht with ht | ht
  · rw [ht, (show kernel.code[1008]? = _ from (code_at% 1008))] at hc
    cases hc
    rw [(segFree (pc := 1008) (by decide)).exec ht,
      execLocalRule_of_none (asmsNone (by simp) (by simp)), ht]
    rw [execLocal]
    · simp [execMove, readPred, bind, Except.bind, pure, Except.pure]
    · rfl
  · rw [ht, (show kernel.code[2327]? = _ from (code_at% 2327))] at hc
    cases hc
    rw [(segFree (pc := 2327) (by decide)).exec ht,
      execLocalRule_of_none (asmsNone (by simp) (by simp)), ht]
    rw [execLocal]
    · simp [execMove, readPred, bind, Except.bind, pure, Except.pure]
    · rfl

/-! ## Every step keeps the invariant -/

/-- A local step: the guard is false and the instruction is skipped, or the guard holds and the
instruction's local step runs. -/
theorem tau_cases {A : List Assumption} {s u : TState} (ht : Tau kernel A L g s u) :
    ∃ ins, kernel.code[s.pc]? = some ins ∧
      ((guardHolds s ins.guard = .ok false ∧ u = skip s) ∨
        (guardHolds s ins.guard = .ok true ∧ execLocalA A L g s ins.op = .ok u)) := by
  unfold Tau out at ht
  cases hf : s.fault with
  | some f => simp [hf] at ht
  | none =>
    simp only [hf] at ht
    cases hc : kernel.code[s.pc]? with
    | none => simp [hc] at ht
    | some ins =>
      simp only [hc] at ht
      refine ⟨ins, rfl, ?_⟩
      cases hg : guardHolds s ins.guard with
      | error f => simp [hg] at ht
      | ok b =>
        cases b with
        | false =>
          simp only [hg, Out.tau.injEq] at ht
          exact .inl ⟨rfl, ht.symm⟩
        | true =>
          simp only [hg] at ht
          split at ht
          · split at ht
            · rename_i t1 hex
              simp only [Out.tau.injEq] at ht
              subst ht
              exact .inr ⟨rfl, hex⟩
            · cases ht
          · cases ht

/-- The registers of an integer, move or conversion instruction are those of its form with the
values of changing special registers substituted. -/
theorem writesRegs_withSregValues {op : Op} (vs : List Nat)
    (hop : (∃ i, op = .int i) ∨ (∃ m, op = .move m) ∨ ∃ c, op = .cvt c) :
    writesRegs (op.withSregValues vs) = writesRegs op ∧ eventWrites op = writesRegs op := by
  rcases hop with ⟨i, rfl⟩ | ⟨m, rfl⟩ | ⟨c, rfl⟩ <;> exact ⟨rfl, rfl⟩

/-- **Every step of a thread keeps `GOk`.** -/
private theorem step_ok (hn : L.ntid = ⟨L.block, 1, 1⟩) (hb : L.block = 256) {s s' : TState}
    {ev : Option Event} (hs : GOk L g s)
    (hst : WarpVisits.WStep kernel Assumptions.all L g s ev s') :
    GOk L g s' := by
  rcases hst with ⟨-, ht⟩ | ⟨e, -, he⟩
  · obtain ⟨ins, hc, ⟨-, rfl⟩ | ⟨hg, hex⟩⟩ := tau_cases ht
    · exact hs.of_regs fun _ _ => rfl
    · by_cases hw : s.pc ∈ gWriters
      · simp only [gWriters, List.mem_cons, List.not_mem_nil, or_false] at hw
        obtain ⟨h1, h2, h3, h4⟩ := hs
        rcases hw with hw | hw | hw | hw
        · rw [exec_8 hn hb hw hc, Except.ok.injEq] at hex
          subst hex
          refine ⟨.inr ?_, ?_, ?_, ?_⟩ <;> simp_all [Tr, next, setReg]
        · rcases h1 with h1 | h1
          · exact absurd hex (exec_9_none hw hc h1)
          · rw [exec_9 hb hw hc h1, Except.ok.injEq] at hex
            subst hex
            refine ⟨?_, .inr ?_, ?_, ?_⟩ <;> simp_all [Tr, next, setReg]
        · rw [exec_pred (.inl hw) hc, Except.ok.injEq] at hex
          subst hex
          refine ⟨?_, ?_, ?_, .inr ?_⟩ <;> simp_all [Tr, next, setReg]
        · rw [exec_pred (.inr hw) hc, Except.ok.injEq] at hex
          subst hex
          refine ⟨?_, ?_, .inr ?_, ?_⟩ <;> simp_all [Tr, next, setReg]
      · exact hs.of_regs fun r hr => localA_regs hex r (keeps_ok hc hw hr).1
          (fun he => emu_keeps he hr)
  · obtain ⟨ins, hc, hl, -⟩ := estep_event_source he
    by_cases hw : s.pc ∈ gWriters
    · have h := List.all_eq_true.mp writers_local s.pc hw
      simp only [hc, hl] at h
      cases h
    · have hk := estep_regsKept he hc fun hop vs u hu r hr => by
        obtain ⟨h1, h2⟩ := writesRegs_withSregValues vs hop
        rw [h2] at hr
        refine localA_regs hu r (by rw [h1]; exact hr) fun hes => ?_
        obtain ⟨f, hf⟩ := emu_float hes hc
        rcases hop with ⟨i, hi⟩ | ⟨m, hm⟩ | ⟨c, hc'⟩
        · rw [hf] at hi; cases hi
        · rw [hf] at hm; cases hm
        · rw [hf] at hc'; cases hc'
      exact hs.of_regs fun r hr => hk r (keeps_ok hc hw hr).2

/-! ## The records at the six positions -/

/-- At one of `guardPcs`, the record of a step from a state of `GOk` has no index, and its guard
is unset or the warp's value: `tid < 32` for `%p3`, true for `%p171` and `%p172`. -/
theorem visit_guard {s : TState} {ev : Option Event} (hs : GOk L g s) (hp : U s.pc) :
    (visit kernel L g s ev).index = none ∧ ((visit kernel L g s ev).guard = none ∨
      (visit kernel L g s ev).guard = some (if guardReg s.pc = 3 then p3v L g else true)) := by
  obtain ⟨ins, hc, hgd, hu, hnb, -⟩ := guard_at hp
  have hidx : uniIndex L g s ins.op = none := by
    unfold uniIndex
    split
    · rename_i i ts he
      exact absurd he (hnb _ _ _)
    · rfl
  refine ⟨by simp [visit, hc, hidx], ?_⟩
  simp only [visit, hc, hgd, hu, Option.isSome_some, Bool.and_self, ↓reduceIte]
  obtain ⟨h1, h2, h3, h4⟩ := hs
  have hR : guardReg s.pc = 3 ∨ guardReg s.pc = 171 ∨ guardReg s.pc = 172 := by
    unfold guardReg; split_ifs <;> simp
  rcases hR with hR | hR | hR <;> rw [hR]
  · rcases h2 with h | h <;> simp [guardHolds, readReg, h, Except.toOption, bind,
      Except.bind, throw, throwThe, MonadExceptOf.throw, pure, Except.pure]
  · rcases h3 with h | h <;> simp [guardHolds, readReg, h, Except.toOption, bind,
      Except.bind, throw, throwThe, MonadExceptOf.throw, pure, Except.pure]
  · rcases h4 with h | h <;> simp [guardHolds, readReg, h, Except.toOption, bind,
      Except.bind, throw, throwThe, MonadExceptOf.throw, pure, Except.pure]

/-- Two lanes of a warp have one value of `%p3`. -/
theorem p3v_warp {g h : Nat} (hw : SameWarp L g h) : p3v L g = p3v L h := by
  have := hw.2
  unfold p3v
  apply decide_eq_decide.mpr
  omega

/-- **No two lanes of a warp disagree at the guarded `.sync.aligned` `tcgen05` instructions.** -/
theorem not_divergentAt (hn : L.ntid = ⟨L.block, 1, 1⟩) (hb : L.block = 256) {X : Execution} :
    ¬ WarpDivergentAt U L kernel Assumptions.all X := by
  rintro ⟨g, h, -, -, -, eg, eh, vg, vh, -, -, hwg, hwh, i, j, pc, vi, vj, hU, hvi, hvj, hpi,
    hpj, hgrp, hdis, -⟩
  obtain ⟨s, ev, hsI, rfl⟩ := WarpVisits.walk_inv (fun _ _ _ => step_ok hn hb) hwg gOk_init hvi
  obtain ⟨t, ev', htI, rfl⟩ := WarpVisits.walk_inv (fun _ _ _ => step_ok hn hb) hwh gOk_init hvj
  change s.pc = pc at hpi
  change t.pc = pc at hpj
  subst hpi
  obtain ⟨hi1, hi2⟩ := visit_guard (ev := ev) hsI hU
  obtain ⟨hj1, hj2⟩ := visit_guard (ev := ev') htI (hpj ▸ hU)
  obtain ⟨ins, hc, -, -, -, hsc⟩ := guard_at hU
  have hw : SameWarp L g h := by
    simpa [Kernel.uniformScopeAt, hc, hsc, SameUniformGroup] using hgrp
  rcases hdis with ⟨b, b', hb1, hb2, hne⟩ | ⟨x, y, hx, -, -⟩
  · rw [hpj] at hj2
    rcases hi2 with hi2 | hi2 <;> rcases hj2 with hj2 | hj2
    · rw [hi2] at hb1; cases hb1
    · rw [hi2] at hb1; cases hb1
    · rw [hj2] at hb2; cases hb2
    · rw [hi2] at hb1
      rw [hj2] at hb2
      simp only [Option.some.injEq] at hb1 hb2
      subst hb1 hb2
      rw [p3v_warp hw] at hne
      exact hne rfl
  · rw [hi1] at hx; cases hx

end
end PTX.Kernels.InklingRelDecode.Proof.Lib

end
end

/-! ## Lib.RegionTop -/

section

public section

/-! # The softmax and the epilogue are never left

Every instruction from position 574 on falls through to a position from 574 on, its jumps (the
`brx.idx` included) land from 574 on, and the barrier before it (position 573) continues at 574.
So a lane that has an event at position 573 or later has only events from 574 on afterwards
(`LoClosed`). -/

namespace PTX.Kernels.InklingRelDecode.Proof.Lib
open PTX PTX.Proof

set_option maxRecDepth 100000

variable {L : Launch} {g : Nat}

section
variable {K : Kernel} {A : List Assumption} {L : Launch} {lo : Nat}

/-- No local step and no event continuation goes from `lo` or above to below `lo`. -/
structure LoClosed (K : Kernel) (A : List Assumption) (L : Launch) (lo : Nat) : Prop where
  tau : ∀ g (t t' : TState), lo ≤ t.pc → Tau K A L g t t' → lo ≤ t'.pc
  ret : ∀ g (t : TState) e u, lo ≤ t.pc → EStep K A L g t e (some u) → lo ≤ u.pc
  /-- An event at the position just below `lo` continues at or above `lo`. -/
  enter : ∀ g (t : TState) e u, t.pc + 1 = lo → EStep K A L g t e (some u) → lo ≤ u.pc

theorem LoClosed.rtg (h : LoClosed K A L lo) {g : Nat} {t t1 : TState} (hl : lo ≤ t.pc)
    (hr : Relation.ReflTransGen (Tau K A L g) t t1) : lo ≤ t1.pc := by
  induction hr with
  | refl => exact hl
  | tail _ ht ih => exact h.tau g _ _ ih ht

/-- A run from a state at or above `lo` has all its events at or above `lo`. -/
private theorem region_pc_ge_all (h : LoClosed K A L lo) {g : Nat} {t : TState} {es : List Event}
    {o : Option TState} (hr : Run K A L g t es o) (ht : lo ≤ t.pc) {i : Nat} {e' : Event}
    (hi : es[i]? = some e') : lo ≤ e'.pc := by
  induction hr generalizing i with
  | nil => simp at hi
  | @step t t1 t2 e0 rest o hr1 hs hrest ih =>
    have h1 : lo ≤ t1.pc := h.rtg ht hr1
    have h2 := h.ret g t1 _ _ h1 hs
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
      subst hi
      rw [EventFrame.estep_source_pc hs]; exact h1
    | succ i => exact ih h2 hi
  | @last t t1 e0 hr1 hs =>
    have h1 : lo ≤ t1.pc := h.rtg ht hr1
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
      subst hi
      rw [EventFrame.estep_source_pc hs]; exact h1
    | succ i => simp at hi

/-- **Every event after an event at `lo - 1` or above is at or above `lo`.** -/
theorem region_pc_ge_later (h : LoClosed K A L lo) {g : Nat} {t : TState} {es : List Event}
    {o : Option TState} (hr : Run K A L g t es o) {j i : Nat} (hji : j < i) {e e' : Event}
    (hj : es[j]? = some e) (hlo : lo ≤ e.pc + 1) (hi : es[i]? = some e') : lo ≤ e'.pc := by
  induction hr generalizing j i with
  | nil => simp at hj
  | @step t t1 t2 e0 rest o hr1 hs hrest ih =>
    cases j with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hj
      subst hj
      have h0 : e0.pc = t1.pc := EventFrame.estep_source_pc hs
      have h2 : lo ≤ t2.pc := by
        by_cases h1 : lo ≤ t1.pc
        · exact h.ret g t1 _ _ h1 hs
        · exact h.enter g t1 _ _ (by omega) hs
      cases i with
      | zero => omega
      | succ i => exact region_pc_ge_all h hrest h2 (by simpa using hi)
    | succ j =>
      cases i with
      | zero => omega
      | succ i => exact ih (by omega) hj hi
  | last hr1 hs =>
    cases j with
    | zero =>
      cases i with
      | zero => omega
      | succ i => simp at hi
    | succ j => simp at hj

end

section
variable {A : List Assumption}
open PTX.EventFrame

private theorem fires_barSync_next {t u : TState} {a : Opnd} {al : Bool} {pc : Nat} {e : Event}
    (hf : Fires pc (eventTmpl A L g t (.barSync a al)) e (some u)) : u = PTX.next t := by
  simp only [eventTmpl, barTmpl] at hf
  repeat' split at hf
  all_goals simp_all [Fires]

end

/-- The jumps of an instruction land from `lo` on. -/
@[expose] def jumpsUp (lo : Nat) (ins : Instr) : Bool :=
  match ins.op with
  | .bra tgt _ => decide (lo ≤ tgt)
  | .brx _ ts _ => ts.all fun q => decide (lo ≤ q)
  | _ => true

/-- Every instruction from `lo` on jumps to `lo` or above. -/
@[expose] def JumpsUp (lo : Nat) : Prop := (kernel.code.drop lo).all (jumpsUp lo) = true

theorem jumps_574 : JumpsUp 574 := by unfold JumpsUp; decide +kernel

theorem emu_local : Assumptions.emuSites.all (fun pc => match kernel.code[pc]? with
    | some ins => ins.op.isLocal
    | none => true) = true := by decide +kernel

theorem jumps_at {lo pc : Nat} {ins : Instr} (hj : JumpsUp lo) (h : lo ≤ pc)
    (hc : kernel.code[pc]? = some ins) : jumpsUp lo ins = true := by
  refine List.all_eq_true.mp hj ins (List.mem_of_getElem? (i := pc - lo) ?_)
  rw [List.getElem?_drop, show lo + (pc - lo) = pc by omega]
  exact hc

theorem jump_ok {lo : Nat} {ins : Instr} {pc q : Nat} (hj : jumpsUp lo ins = true)
    (hp : q = nextPc ins.op pc ∨ BrxTarget ins.op q) (h : lo ≤ pc) : lo ≤ q := by
  obtain ⟨gd, op⟩ := ins
  dsimp only at hp
  cases op with
  | brx a ts b =>
    rcases hp with hp | hp
    · simp only [nextPc] at hp; omega
    · have hall : ts.all (fun q => decide (lo ≤ q)) = true := by simpa [jumpsUp] using hj
      simpa using List.all_eq_true.mp hall q hp
  | bra tgt c => simp only [jumpsUp, nextPc, BrxTarget, decide_eq_true_eq, or_false] at hj hp; omega
  | _ => simp only [nextPc, BrxTarget, or_false] at hp; omega

theorem land_up {lo : Nat} (hj : JumpsUp lo) {t u : TState} {ins : Instr} (h : lo ≤ t.pc)
    (hc : kernel.code[t.pc]? = some ins)
    (hu : execLocalA Assumptions.all L g t ins.op = .ok u) : lo ≤ u.pc := by
  have hj := jumps_at hj h hc
  rcases localA_pc hu with hp | hp
  · exact jump_ok hj hp h
  · omega

theorem tau_up {lo : Nat} (hj : JumpsUp lo) {t u : TState} (h : lo ≤ t.pc)
    (ht : Tau kernel Assumptions.all L g t u) : lo ≤ u.pc := by
  unfold Tau out at ht
  cases hf : t.fault with
  | some f => simp [hf] at ht
  | none =>
    simp only [hf] at ht
    cases hc : kernel.code[t.pc]? with
    | none => simp [hc] at ht
    | some ins =>
      simp only [hc] at ht
      cases hg : guardHolds t ins.guard with
      | error e => simp [hg] at ht
      | ok b =>
        simp only [hg] at ht
        cases b with
        | false =>
          simp only [Out.tau.injEq] at ht
          subst ht
          simp only [skip]
          omega
        | true =>
          by_cases hl : ins.op.isLocal = true
          · simp only [hl, ↓reduceIte] at ht
            cases he : execLocalA Assumptions.all L g t ins.op with
            | error e => simp [he] at ht
            | ok t' =>
              simp only [he, Out.tau.injEq] at ht
              subst ht
              exact land_up hj h hc he
          · simp [hl] at ht

theorem ret_up {lo : Nat} {t u : TState} {e : Event} (h : lo ≤ t.pc)
    (hs : EStep kernel Assumptions.all L g t e (some u)) : lo ≤ u.pc := by
  obtain ⟨ins, hc, hnl, hf⟩ := EventFrame.estep_event_source hs
  by_cases he : Assumptions.emuSites.contains t.pc = true
  · have := List.all_eq_true.mp emu_local t.pc (by simpa using he)
    simp only [hc] at this
    rw [this] at hnl
    cases hnl
  · have hseg := segFree (by simpa using he)
    have hloc : ∀ op u, execLocalA Assumptions.all L g t op = .ok u → LocalFrame op t u :=
      fun op u hx => execLocalA_frame rulesFrame hx hseg
    have hframe := Ref.PrologueVals.eventTmpl_return_frame_at (op := ins.op) hloc
    rcases EventFrame.callbackFrame_fires hframe hf with
      hp | hp <;> omega

theorem enter_up {t u : TState} {e : Event} (h : t.pc + 1 = 574)
    (hs : EStep kernel Assumptions.all L g t e (some u)) : 574 ≤ u.pc := by
  obtain ⟨ins, hc, hnl, hf⟩ := EventFrame.estep_event_source hs
  have h573 : t.pc = 573 := by omega
  rw [h573, (show kernel.code[573]? = _ from (code_at% 573))] at hc
  cases hc
  have := fires_barSync_next hf
  subst this
  simp [PTX.next, h573]

/-- **The positions from `lo` on are never left**, given the jumps and the event below `lo`. -/
theorem loClosed_of {lo : Nat} (hj : JumpsUp lo)
    (hen : ∀ g (t : TState) e u, t.pc + 1 = lo →
      EStep kernel Assumptions.all L g t e (some u) → lo ≤ u.pc) :
    LoClosed kernel Assumptions.all L lo where
  tau _ _ _ h ht := tau_up hj h ht
  ret _ _ _ _ h hs := ret_up h hs
  enter _ _ _ _ h hs := hen _ _ _ _ h hs
/-- **No local step and no event continuation of the kernel leaves the positions from 574 on.** -/
theorem loClosed : LoClosed kernel Assumptions.all L 574 :=
  loClosed_of jumps_574 fun _ _ _ _ h hs => enter_up h hs

end PTX.Kernels.InklingRelDecode.Proof.Lib
end
end

/-! ## Lib.ReadKinds -/

section

public section
namespace PTX.Kernels.InklingRelDecode.Proof.Lib
open PTX PTX.V5.Domain
open PTX.V5.Core (get_source)

private theorem noAtomic_1 : kernel.code.all (fun ins => !V5.Cert.Scan.rmwOp ins.op) = true := by
  decide +kernel

/-- **Every read intent, pending or performed, is a thread load, an MMA operand read or a
byte of a tensor load's source.** The kernel has no read-modify-write, copy, tensor store,
tensor prefetch or bulk prefetch. -/
theorem read_intents {L m X ref a} (hX : Consistent L kernel Assumptions.all m X)
    (hr : X.Intent ref a false) :
    (∃ i pc bs, ref=.thread i ∧ X.get i=some ⟨pc,.rd a bs⟩) ∨
    (∃ i isB j, ref=.async i (.mmaRead isB j) ∧ X.MmaFootprint i isB j a.loc) ∨
    ∃ i x y z addr sp, ref=.async i (.read (.load x y z)) ∧ X.TensorIssue i addr sp ∧
      TensorCopy.readLoc sp x y z=some a.loc ∧ a.size=1 := by
  rcases ref with i|⟨i,part⟩
  · rcases hr with ⟨bs,⟨pc,get⟩,_⟩|⟨_,_,bad⟩|⟨old,new,pc,get⟩
    · exact .inl ⟨_,_,_,rfl,get⟩
    · cases bad
    · exact (V5.Cert.noRmw_of_scan hX noAtomic_1 get).elim
  · obtain ⟨direction,foot⟩ := hr
    rcases part with slot | slot | slot | _ | _ | _ | _ | _ | ⟨isB,j⟩ | _ | _
    · cases slot with
      | load x y z =>
        obtain ⟨sp,addr,he,loc,sz⟩ := foot
        exact .inr (.inr ⟨i,x,y,z,addr,sp,rfl,he,loc,sz⟩)
      | copy =>
        rcases foot with ⟨_,⟨_,get⟩,_⟩|⟨_,get⟩
        · exact (no_copy hX get).elim
        · exact (no_bulkPrefetch hX get).elim
      | elem => exact foot.elim
      | store =>
        obtain ⟨_,_,⟨_,get⟩,_⟩ := foot
        exact (no_tensorStore hX get).elim
      | cta => exact foot.elim
      | prefetch =>
        obtain ⟨_,_,⟨_,get⟩,_⟩ := foot
        exact (no_tensorPrefetch hX get).elim
    · exact Bool.noConfusion direction
    · cases slot with
      | store =>
        obtain ⟨_,_,⟨_,get⟩,_⟩ := foot
        exact (no_tensorStore hX get).elim
      | elem =>
        obtain ⟨_,_,⟨_,get⟩,_⟩ := foot
        exact (no_copy hX get).elim
      | _ => exact foot.elim
    all_goals try exact foot.elim
    exact .inr (.inl ⟨i,isB,j,rfl,foot.2⟩)

end PTX.Kernels.InklingRelDecode.Proof.Lib
end

public section
namespace PTX.Kernels.InklingRelDecode.Proof.Lib
open PTX PTX.V5.Domain
open PTX.V5.Core (get_source)

private theorem noAtomic_2 : kernel.code.all (fun ins => !V5.Cert.Scan.rmwOp ins.op) = true := by
  decide +kernel

/-- Every memory writer in a consistent execution is a thread store or a byte of
a tensor load. This includes all asynchronous slots and read-modify-write events. -/
theorem write_kinds {L m X ref a bs} (hX : Consistent L kernel Assumptions.all m X)
    (hw : X.MemWrites ref a bs) :
    (∃ i pc, ref=.thread i ∧ X.get i=some ⟨pc,.wr a bs⟩) ∨
    ∃ i x y z addr sp, ref=.async i (.write (.load x y z)) ∧ X.TensorIssue i addr sp ∧
      TensorCopy.writeLoc sp x y z=some a.loc ∧ a.size=1 := by
  rcases ref with i|⟨i,part⟩
  · rcases hw with ⟨pc,get⟩|⟨old,pc,get⟩
    · exact .inl ⟨_,_,rfl,get⟩
    · exact (V5.Cert.noRmw_of_scan hX noAtomic_2 get).elim
  · rcases part with sl | sl | sl | _ | _ | _ | _ | _ | _ | _ | _
    all_goals try exact hw.elim

    cases sl with
    | load x y z =>
      obtain ⟨o,addr,_,_,issue,loc,_,size,_⟩ := hw
      exact .inr ⟨_,_,_,_,addr,o.spec,rfl,issue,loc,size⟩
    | copy | elem =>
      obtain ⟨_,⟨_,get⟩,_⟩ := hw
      exact (no_copy hX get).elim
    | store =>
      obtain ⟨_,_,_,_,⟨_,get⟩,_⟩ := hw
      exact (no_tensorStore hX get).elim
    | cta =>
      obtain ⟨_,_,⟨_,get⟩,_⟩ := hw
      exact (no_clc hX get).elim
    | prefetch => exact hw.elim

/-- Pending writes have the same possible sites as performed writes. A tensor
destination is fixed by the issue even before the asynchronous byte is present. -/
theorem write_intents {L m X ref a} (hX : Consistent L kernel Assumptions.all m X)
    (hw : X.Intent ref a true) :
    (∃ i pc bs, ref=.thread i ∧ X.get i=some ⟨pc,.wr a bs⟩) ∨
    ∃ i x y z addr sp, ref=.async i (.write (.load x y z)) ∧ X.TensorIssue i addr sp ∧
      TensorCopy.writeLoc sp x y z=some a.loc ∧ a.size=1 := by
  rcases ref with i|⟨i,part⟩
  · rcases hw with ⟨_,_,bad⟩|⟨bs,⟨pc,get⟩,_⟩|⟨old,new,pc,get⟩
    · cases bad
    · exact .inl ⟨_,_,_,rfl,get⟩
    · exact (V5.Cert.noRmw_of_scan hX noAtomic_2 get).elim
  · obtain ⟨direction,foot⟩ := hw
    rcases part with slot | slot | slot | _ | _ | _ | _ | _ | _ | _ | _
    all_goals try exact Bool.noConfusion direction

    cases slot with
    | copy | elem =>
      obtain ⟨_,⟨_,get⟩,_⟩ := foot
      exact (no_copy hX get).elim
    | store =>
      obtain ⟨_,_,⟨_,get⟩,_⟩ := foot
      exact (no_tensorStore hX get).elim
    | cta =>
      obtain ⟨_,_,⟨_,get⟩,_⟩ := foot
      exact (no_clc hX get).elim
    | prefetch => exact foot.elim
    | load x y z =>
      obtain ⟨sp,addr,he,loc,sz⟩ := foot
      exact .inr ⟨i,x,y,z,addr,sp,rfl,he,loc,sz⟩

end PTX.Kernels.InklingRelDecode.Proof.Lib
end

public section
namespace PTX.Kernels.InklingRelDecode.Proof.Lib
open PTX PTX.V5.Domain
open PTX.V5.Core (get_source)

/-- Thread writes in shared space can only allocate TMEM, fill the query tile,
publish the worker inputs, or reuse the published words. -/
@[expose] def sharedStores : List Nat :=
  [11,526,532,538,544,550,556,562,568,570,571,2250,2848]

private def sharedWrite (op : Op) : Bool :=
  storeSpace op == some .shared || (dynamicAccess op && writeOp op)

private theorem checked : OpPcsFast kernel.code sharedWrite sharedStores = true := by
  decide +kernel

theorem shared_write_site {L m X i pc a bs} (hX : Consistent L kernel Assumptions.all m X)
    (he : X.get i = some ⟨pc,.wr a bs⟩) (hsp : a.loc.space=.shared) : pc ∈ sharedStores := by
  obtain ⟨_,bad⟩ | ⟨_,_,_,_,code,fire⟩ := get_source hX he
  · cases bad
  apply OpPcsFast.mem checked code
  rcases fires_write_space fire rfl with h | h
  · simp [sharedWrite,h,hsp]
  · simp [sharedWrite,h,fires_write_op fire rfl]

end PTX.Kernels.InklingRelDecode.Proof.Lib
end

public section
namespace PTX.Kernels.InklingRelDecode.Proof.Lib
open PTX PTX.V5.Domain
open PTX.V5.Core (get_source)

private def localLoad (op : Op) : Bool :=
  loadSpace op == some .local || loadSpace op == some .const || (dynamicAccess op && readOp op)

private theorem load_sites : OpPcsFast kernel.code localLoad [13,2340,2345,2423] = true := by
  decide +kernel

/-- A thread load of the local or constant space is one of the four generic loads. -/
theorem load_off_space {L m X g k pc a bs} (hX : Consistent L kernel Assumptions.all m X)
    (get : X.get (g,k) = some ⟨pc,.rd a bs⟩)
    (sp : a.loc.space = .local ∨ a.loc.space = .const) : pc ∈ [13,2340,2345,2423] := by
  obtain ⟨_,bad⟩ | ⟨_,_,_,_,code,fire⟩ := get_source hX get
  · cases bad
  apply OpPcsFast.mem load_sites code
  rcases fires_read_loc fire rfl with ⟨h,_⟩ | dyn
  · rcases sp with sp | sp <;> simp [localLoad,h,sp]
  · simp [localLoad,dyn,fires_read_op fire rfl]

end PTX.Kernels.InklingRelDecode.Proof.Lib
end

public section
namespace PTX.Kernels.InklingRelDecode.Proof.Lib
open PTX

variable {L : Launch} {mem0 : Mem0}

/-- **The output arrays are fixed by the launch**: two parameter sets of one launch have the same
output bases and sizes (`param_10`, `param_11`, `param_24`, `param_25`). -/
theorem out_pinned {P P' : Params} (h : Pre P L mem0) (h' : Pre P' L mem0) :
    P'.oBase = P.oBase ∧ P'.lseBase = P.lseBase ∧ oBytes P' = oBytes P ∧
      lseBytes P' = lseBytes P := by
  have key : ∀ {x y : Nat}, x < 2 ^ 64 → y < 2 ^ 64 →
      (some (BitVec.ofNat 64 x) : Option (BitVec 64)) = some (BitVec.ofNat 64 y) → x = y := by
    intro x y hx hy he
    have := congrArg BitVec.toNat (Option.some.inj he)
    simp only [BitVec.toNat_ofNat] at this
    rwa [Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at this
  have hs : P'.splits = P.splits := key (by have := h'.splitsRange; omega)
    (by have := h.splitsRange; omega) (h'.paramSplits.symm.trans h.paramSplits)
  have hn : P'.nTok = P.nTok := key (by have := h'.nTokRange; omega)
    (by have := h.nTokRange; omega) (h'.paramNTok.symm.trans h.paramNTok)
  have hob : oBytes P' = oBytes P := by simp only [oBytes, hs, hn]
  have hlb : lseBytes P' = lseBytes P := by simp only [lseBytes, hs, hn]
  have hpo : ∀ {R : Params}, Pre R L mem0 → 0 < oBytes R ∧ 0 < lseBytes R := by
    intro R hR
    have := hR.splitsPos
    have := hR.nTokPos
    unfold oBytes lseBytes heads headDim
    constructor <;> positivity
  have hoB : ∀ {R : Params}, Pre R L mem0 → R.oBase < 2 ^ 64 := fun hR => by
    have := hR.oRange; have := (hpo hR).1; omega
  have hlB : ∀ {R : Params}, Pre R L mem0 → R.lseBase < 2 ^ 64 := fun hR => by
    have := hR.lseRange; have := (hpo hR).2; omega
  exact ⟨key (hoB h') (hoB h) (h'.paramO.symm.trans h.paramO),
    key (hlB h') (hlB h) (h'.paramLse.symm.trans h.paramLse), hob, hlb⟩

end PTX.Kernels.InklingRelDecode.Proof.Lib
end

public section

/-! # A read of input bytes keeps the assumptions' constraints

A plain read that is appended to an execution reads each byte from a covering write of the
execution, or from the launch content. At one of the read-only input sites the constraint
`Assumptions.inputReadOnly` asks the launch content; it holds when no write of the execution
covers a byte of the read, which is so when the read is of input bytes and no operation writes
an input byte (the assumption's own `ub`). -/

namespace PTX.Kernels.InklingRelDecode.Proof.Lib
open PTX

/-- No write of the execution covers a byte of an input access. -/
theorem input_fresh {Q L m X a} (hp : Pre Q L m) (nub : ¬ Assumptions.inputReadOnly.ub L m X)
    (inp : Iface.InputAcc Q a) {k : Nat} (hk : k < a.size) {w a' bs'}
    (hw : X.MemWrites w a' bs') : ¬ a'.Covers (a.loc.at k) := by
  intro cov
  obtain ⟨sp, c0, rd⟩ := inp
  exact nub ⟨Q, w, a', a.loc.at k, hp, hw.intent, cov, by simp [Loc.at, sp], by simp [Loc.at, c0],
    by simpa [Loc.at] using rd k hk⟩

/-- **A read whose bytes have sources keeps the assumptions' constraints**, at an address that is
an input when the pc is one of the sites. -/
theorem wf_snoc_read {Q L m X g pc a bs r} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (nub : ¬ Assumptions.inputReadOnly.ub L m X)
    (inp : Assumptions.inputReadSites.contains pc = true → Iface.InputAcc Q a)
    (hr : NewRead L m X g ⟨pc, .rd a bs⟩ r a bs) :
    ∀ q ∈ Assumptions.all, q.wf L m (X.snoc g ⟨pc, .rd a bs⟩ r) := by
  intro q hq
  have hold := hX.asm q hq
  simp only [Assumptions.all, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try first
    | exact hold
    | exact Assumption.commitPerformedAt_extend (fun _ _ => rfl) hold hX.tcCommit le_snoc
        (Execution.notifiedInOrder_of_eq (sel := fun _ => true) rfl)
  intro f pc' acc bs' he hs
  rw [snoc_get] at he
  split_ifs at he
  · simp only [Option.some.injEq, Event.mk.injEq, Kind.rd.injEq] at he
    obtain ⟨rfl, rfl, rfl⟩ := he
    intro k hk c hc
    have hsrc := hr.src k hk
    cases hrk : r k with
    | none =>
      rw [hrk] at hsrc
      simpa [Execution.initialByte] using hsrc _ hc
    | some w =>
      rw [hrk] at hsrc
      obtain ⟨a'', bs'', hw, hcov, -⟩ := hsrc
      exact absurd hcov (input_fresh hp nub (inp hs) hk hw)
  · exact hold f pc' acc bs' he hs

end PTX.Kernels.InklingRelDecode.Proof.Lib
end

public section

/-! # The epilogue is never left

The instruction before position 2565 is a move, so no event is at 2564; from 2565 on every jump
lands from 2565 on (`LoClosed` with the bound of the epilogue). -/

namespace PTX.Kernels.InklingRelDecode.Proof.Lib
open PTX PTX.Proof

set_option maxRecDepth 100000

variable {L : Launch}

theorem jumps_2565 : JumpsUp 2565 := by unfold JumpsUp; decide +kernel

/-- **No local step and no event continuation of the kernel leaves the positions from 2565 on.** -/
theorem loClosed_epi : Lib.LoClosed kernel Assumptions.all L 2565 :=
  loClosed_of jumps_2565 fun _ t _ _ h hs => by
    obtain ⟨ins, hc, hnl, -⟩ := EventFrame.estep_event_source hs
    have h64 : t.pc = 2564 := by omega
    rw [h64, (show kernel.code[2564]? = _ from (code_at% 2564))] at hc
    cases hc
    exact absurd hnl (by decide +kernel)

end PTX.Kernels.InklingRelDecode.Proof.Lib
end

end
