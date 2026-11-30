-- SPDX-License-Identifier: Apache-2.0
module

public import Lemmas.V5.Core.Exec
public import Lemmas.V5.Core.Values
public import Lemmas.Execution.EventFrame

@[expose] public section

/-! # Self-contained V5 `eventTmpl` and `Fires` Characterizations

Covers all active `Core.Op` event families with zero `Lemmas.Flow` imports:
- Memory (`ld`, `st`, `.nc`, `.local`, `atom`, `red`)
- Sync (`barSync`, `barSyncN`, `barArrive`, `mbarInit`, `mbarArrive`, `mbarWait`, `fence`,
  `cluster`)
- TMA / Async (`cpTensor`, `cpTensorStore`, `bulkCommit`, `bulkWait`, `cpBulk`, `cpAsync*`)
- `tcgen05` (`tcAlloc`, `tcDealloc`, `tcRelinquish`, `tcMma`, `tcCommit`, `tcFence*`, `tcLd`,
  `tcWaitLd`, `tcSt`, `tcWaitSt`, `tcCp`)
- CLC (`clcTryCancel`, `clcQuery`)
- Warp collectives (`shfl`, `vote`, `voteMode`, `elect`, `warpBar`)
- Warp matrix (`matrix`), `setMaxReg`, and termination (`ret`, `exit`, `trap`). -/

namespace PTX.V5.Core
open PTX PTX.EventFrame

noncomputable section

/-- If `ofExec x` fires a continuing event `(some u)`, then `x = .ok m` for some template `m`
that fires `(e, some u)`. -/
theorem fires_ofExec_some {x : Exec Tmpl} {pc : Nat} {e : Event} {u : TState}
    (hf : Fires pc (ofExec x) e (some u)) :
    ∃ m, x = .ok m ∧ Fires pc m e (some u) := by
  cases x with
  | error f => simp [ofExec, Fires] at hf
  | ok m => exact ⟨m, rfl, hf⟩

/-- Any `AllOk` property on an `Exec Tmpl` transfers through `ofExec` to any continuing `Fires`. -/
theorem allOk_fires_some {P : Tmpl → Prop} {x : Exec Tmpl} {pc : Nat} {e : Event} {u : TState}
    (h : AllOk P x) (hf : Fires pc (ofExec x) e (some u)) :
    ∃ m, P m ∧ Fires pc m e (some u) := by
  obtain ⟨m, rfl, hm⟩ := fires_ofExec_some hf
  exact ⟨m, h, hm⟩

/-! ## 1. Memory (`ld`, `st`, `.nc`, `.local`, `atom`, `red`) -/

section Memory
variable {A : List Assumption} {L : Launch} {g : Nat} {t : TState}

theorem loadTmpl_global {d base w a : Nat} (hs : t.sub = 0)
    (h : t.regs base = some (b64 a)) (ha : a < 2 ^ 64) (hw : 0 < w / 8) (hal : a % (w / 8) = 0) :
    loadTmpl A L g t .global false w [d] base 0 =
      .read { loc := ⟨.global, 0, a⟩, size := w / 8 } (afterLoad t [d]) := by
  unfold loadTmpl
  rw [effAddr_global h ha]
  simp only [bind, Except.bind, List.length_singleton, hs]
  rw [elemAcc_ok hw (by simpa using hal)]
  simp [Loc.at, Bool.false_eq_true, ↓reduceIte]

theorem loadTmpl_global_nc {d base w a : Nat} (hs : t.sub = 0)
    (h : t.regs base = some (b64 a)) (ha : a < 2 ^ 64) (hw : 0 < w / 8) (hal : a % (w / 8) = 0)
    (hnc : A.any (·.ncLoads t.pc) = true) :
    loadTmpl A L g t .global true w [d] base 0 =
      .readNC { loc := ⟨.global, 0, a⟩, size := w / 8 } (afterLoad t [d]) := by
  unfold loadTmpl
  rw [effAddr_global h ha]
  simp only [bind, Except.bind, List.length_singleton, hs]
  rw [elemAcc_ok hw (by simpa using hal)]
  simp [Loc.at, hnc]

theorem loadTmpl_shared {d base w a : Nat} (hs : t.sub = 0)
    (h : t.regs base = some (b32 a)) (ha : a < 2 ^ 32) (hw : 0 < w / 8) (hal : a % (w / 8) = 0) :
    loadTmpl A L g t .shared false w [d] base 0 =
      .read { loc := ⟨.shared, g / L.block, a⟩, size := w / 8 } (afterLoad t [d]) := by
  unfold loadTmpl
  rw [effAddr_b32 h ha]
  simp only [bind, Except.bind, List.length_singleton, hs]
  rw [elemAcc_ok hw (by simpa using hal)]
  simp [Loc.at, Bool.false_eq_true, ↓reduceIte]

theorem storeTmpl_global {base src w a : Nat} {v : Value} (hs : t.sub = 0)
    (h : t.regs base = some (b64 a)) (ha : a < 2 ^ 64) (hw : 0 < w / 8) (hal : a % (w / 8) = 0)
    (hv : t.regs src = some v) :
    storeTmpl L g t .global w base 0 [.reg src] =
      match storeValue w v with
      | .error f => .ub f
      | .ok v' => .write { loc := ⟨.global, 0, a⟩, size := w / 8 } v'.toBytes
        (afterStore t [.reg src]) := by
  unfold storeTmpl
  rw [effAddr_global h ha]
  simp only [bind, Except.bind, List.length_singleton, hs]
  rw [elemAcc_ok hw (by simpa using hal)]
  simp only [Loc.at, List.getElem?_cons_zero, readValue, readReg, hv, pure, Except.pure]
  cases storeValue w v <;> rfl

theorem storeTmpl_shared {base src w a : Nat} {v : Value} (hs : t.sub = 0)
    (h : t.regs base = some (b32 a)) (ha : a < 2 ^ 32) (hw : 0 < w / 8) (hal : a % (w / 8) = 0)
    (hv : t.regs src = some v) :
    storeTmpl L g t .shared w base 0 [.reg src] =
      match storeValue w v with
      | .error f => .ub f
      | .ok v' => .write { loc := ⟨.shared, g / L.block, a⟩, size := w / 8 } v'.toBytes
        (afterStore t [.reg src]) := by
  unfold storeTmpl
  rw [effAddr_b32 h ha]
  simp only [bind, Except.bind, List.length_singleton, hs]
  rw [elemAcc_ok hw (by simpa using hal)]
  simp only [Loc.at, List.getElem?_cons_zero, readValue, readReg, hv, pure, Except.pure]
  cases storeValue w v <;> rfl

theorem afterLoad_ok {d : Nat} {bs : List (Option Byte)} {v : Value} (hs : t.sub = 0)
    (hacc : t.acc = []) (hv : rebuild 3 bs = .ok v) :
    afterLoad t [d] bs = { setReg t d v with pc := t.pc + 1, sub := 0, acc := [] } := by
  simp [afterLoad, hv, hs, hacc, setRegs]

theorem storeTmpl_cases {sp : Space} {w base : Nat} {off : Int} {srcs : List Opnd} :
    (∃ f, storeTmpl L g t sp w base off srcs = .ub f) ∨
      ∃ a bs, storeTmpl L g t sp w base off srcs = .write a bs (afterStore t srcs) := by
  unfold storeTmpl
  repeat' split
  all_goals first | exact .inl ⟨_, rfl⟩ | exact .inr ⟨_, _, rfl⟩

/-- Any `accessTmpl` store is either `.ub` or `.write a bs (afterStore t m.srcs)`. -/
theorem accessTmpl_store_cases {m : MemAccess} (hk : m.kind = .store) :
    (∃ f, accessTmpl A L g t m = .ub f) ∨
      ∃ a bs, accessTmpl A L g t m = .write a bs (afterStore t m.srcs) := by
  unfold accessTmpl
  simp only [hk]
  repeat' split
  all_goals first | exact .inl ⟨_, rfl⟩ | exact .inr ⟨_, _, rfl⟩

/-- After a store that continues, the event is `.wr` and the thread is in `afterStore t m.srcs`. -/
theorem fires_st {m : MemAccess} {pc : Nat} {e : Event} {u : TState} (hk : m.kind = .store)
    (hf : Fires pc (eventTmpl A L g t (.mem m)) e (some u)) :
    ∃ r bs, e = ⟨pc, .wr r bs⟩ ∧ u = afterStore t m.srcs := by
  simp only [eventTmpl, memTmpl] at hf
  split at hf
  · rename_i sp base _ _ _ _
    split at hf
    · exact absurd hk (by simp_all)
    · exact absurd hk (by simp_all)
    · rename_i v _ _ hv
      rw [hv]
      rcases storeTmpl_cases (L := L) (g := g) (t := t) (sp := sp) (w := m.elem.width)
        (base := base) (off := m.addr.off) (srcs := [v]) with ⟨f, hl⟩ | ⟨r, bs, hl⟩
      · simp only [releaseStoreTmpl, hl] at hf
        exact absurd hf.2 (by simp)
      · simp only [releaseStoreTmpl, hl] at hf
        exact ⟨_, bs, hf.1, Option.some.inj hf.2⟩
    · rcases storeTmpl_cases (L := L) (g := g) (t := t) (sp := sp) (w := m.elem.width)
        (base := base) (off := m.addr.off) (srcs := m.srcs) with ⟨f, hl⟩ | ⟨r, bs, hl⟩
      · rw [hl] at hf
        exact absurd hf.2 (by simp)
      · rw [hl] at hf
        exact ⟨r, bs, hf.1, Option.some.inj hf.2⟩
    · rcases accessTmpl_store_cases (A := A) (L := L) (g := g) (t := t) hk with ⟨f, h⟩ | ⟨r, bs, h⟩
      · rw [h] at hf; simp only [Fires] at hf; exact absurd hf.2 (by simp)
      · rw [h] at hf; simp only [Fires] at hf; exact ⟨r, bs, hf.1, Option.some.inj hf.2⟩
  · have hab : atomTmpl A L g t m = .ub .noRule := by simp only [atomTmpl, hk, MemKind.atomOp?]; rfl
    rw [hab] at hf; simp only [Fires] at hf; exact absurd hf.2 (by simp)
  · split at hf
    · rcases accessTmpl_store_cases (A := A) (L := L) (g := g) (t := t) hk with ⟨f, h⟩ | ⟨r, bs, h⟩
      · rw [h] at hf; simp only [Fires] at hf; exact absurd hf.2 (by simp)
      · rw [h] at hf; simp only [Fires] at hf; exact ⟨r, bs, hf.1, Option.some.inj hf.2⟩
    · simp only [Fires] at hf; exact absurd hf.2 (by simp)

/-- Any `atom` or `red` (`m.kind.atomOp?.isSome`) that continues fires an `.rmw` event. -/
theorem fires_rmw {m : MemAccess} {pc : Nat} {e : Event} {u : TState}
    (hk : m.kind.atomOp?.isSome = true)
    (hf : Fires pc (eventTmpl A L g t (.mem m)) e (some u)) :
    ∃ a old new', e = ⟨pc, .rmw a old new'⟩ := by
  have hrule : m.rule ≠ some .threadAccess := by
    intro h
    unfold MemAccess.rule at h
    cases hk' : m.kind <;> simp [hk', MemKind.atomOp?] at hk h
  simp only [eventTmpl, memTmpl] at hf
  split at hf
  · exact absurd ‹_› hrule
  · unfold atomTmpl at hf
    dsimp only at hf
    split at hf
    · simp [Fires] at hf
    · obtain ⟨old, -, rfl, -⟩ := hf
      exact ⟨_, old, _, rfl⟩
  · split at hf
    · exact absurd ‹_› hrule
    · simp only [Fires] at hf; exact absurd hf.2 (by simp)

end Memory

/-! ## 2. Synchronization (`bar*`, `mbar*`, `fence`, `cluster`) -/

section Sync
variable {A : List Assumption} {L : Launch} {g : Nat} {t : TState}

theorem widenMbarScope_eq_self {pc : Nat} {m : Tmpl}
    (h : A.any (·.clusterScopeMbar pc) = false) :
    widenMbarScope A pc m = m := by
  simp [widenMbarScope, h]

theorem tma_mbarInit {r a n : Nat} (h : t.regs r = some (b32 a)) (ha : a < 2 ^ 32)
    (hal : a % 8 = 0) (hn : 0 < n) (hn' : n < 2 ^ 20) :
    tmaTmpl L g t (.mbarInit r 0 (.imm n)) = .mbInit ⟨.shared, g / L.block, a⟩ n (next t) := by
  simp only [tmaTmpl, mbarLoc_b32 h ha hal, readBits_imm (show n < 2 ^ 32 by omega), bind,
    Except.bind, toNat_ofNat_lt (show n < 2 ^ 64 by omega)]
  have h20 : n < 1048576 := by simpa using hn'
  simp [ofExec, hn, h20, pure, Except.pure]

theorem tma_arrive {r a n : Nat} (h : t.regs r = some (b32 a)) (ha : a < 2 ^ 32)
    (hal : a % 8 = 0) (hn' : n < 2 ^ 32) :
    tmaTmpl L g t (.mbarArrive r 0 (.imm n)) = .arrive ⟨.shared, g / L.block, a⟩ n (next t) := by
  simp only [tmaTmpl, mbarLoc_b32 h ha hal, readBits_imm (show n < 2 ^ 32 by omega), bind,
    Except.bind, toNat_ofNat_lt (show n < 2 ^ 64 by omega)]
  rfl

theorem tma_tryWait {p r a : Nat} (h : t.regs r = some (b32 a)) (ha : a < 2 ^ 32)
    (hal : a % 8 = 0) :
    tmaTmpl L g t (.mbarWait p r 0 (.imm 0)) =
      .wait ⟨.shared, g / L.block, a⟩ 0 (fun ok => next (setReg t p (.pred ok))) := by
  simp only [tmaTmpl, mbarLoc_b32 h ha hal, bind, Except.bind]
  rfl

theorem barSync_imm_tmpl {id : Nat} {al : Bool} (hid : id < 16) :
    eventTmpl A L g t (.barSync (.imm id) al) = .bar id (next t) none .sync := by
  have h16 : ¬ 16 ≤ id := by omega
  simp only [eventTmpl, barTmpl, readBits_imm (show id < 2 ^ 32 by omega),
    toNat_ofNat_lt (show id < 2 ^ 64 by omega), h16, ↓reduceIte]

theorem barSyncN_imm_tmpl {id cnt : Nat} {al : Bool} (hid : id < 16)
    (hcnt : cnt % 32 = 0 ∧ cnt < 2 ^ 32) :
    eventTmpl A L g t (.barSyncN (.imm id) (.imm cnt) al) =
      .bar id (next t) (if cnt = 0 ∨ cnt = L.block then none else some cnt) .sync := by
  have h16 : ¬ 16 ≤ id := by omega
  simp only [eventTmpl, barTmpl, readBits_imm (show id < 2 ^ 32 by omega),
    readBits_imm hcnt.2, toNat_ofNat_lt (show id < 2 ^ 64 by omega),
    toNat_ofNat_lt (show cnt < 2 ^ 64 by omega), h16, hcnt.1, ↓reduceIte, reduceCtorEq,
    IsEmpty.forall_iff, and_self]

theorem barArrive_imm_tmpl {id cnt : Nat} {al : Bool} (hid : id < 16)
    (hcnt : 0 < cnt ∧ cnt % 32 = 0 ∧ cnt < 2 ^ 32) :
    eventTmpl A L g t (.barArrive (.imm id) (.imm cnt) al) =
      .bar id (next t) (if cnt = 0 ∨ cnt = L.block then none else some cnt) .arrive := by
  have h16 : ¬ 16 ≤ id := by omega
  have hne : cnt ≠ 0 := by omega
  simp [eventTmpl, barTmpl, readBits_imm (show id < 2 ^ 32 by omega),
    readBits_imm hcnt.2.2, toNat_ofNat_lt (show id < 2 ^ 64 by omega),
    toNat_ofNat_lt (show cnt < 2 ^ 64 by omega), h16, hcnt.2.1, hne]

theorem fenceProxy_tmpl {k : ProxyFence} {scope : Option (FenceSem × MbarScope)} :
    eventTmpl A L g t (.fence (.proxy k scope none)) =
      .fenceProxy k (scope.map Prod.snd) (next t) := by
  simp [eventTmpl, fenceTmpl]

theorem fenceMbarInit_tmpl :
    eventTmpl A L g t .fenceMbarInit = .fenceMbarInit (next t) := by
  simp [eventTmpl, widenMbarScope, tmaTmpl]

theorem cluster_tmpl {op : ClusterOp} :
    eventTmpl A L g t (.cluster op) = .cluster op (next t) := rfl

end Sync

/-! ## 3. TMA, Bulk, and `cp.async` -/

section TmaAsync
variable {A : List Assumption} {L : Launch} {g : Nat} {t : TState}

theorem cpTensor_tmpl {dst mb : Nat} {map : Opnd} {cs : List Opnd} {a outer : Nat}
    {desc : TensorDescriptor.Descriptor outer} {dl ml : Loc} {vs : List (BitVec 64)}
    (hm : tensorMap L g t map cs .tile = .ok (a, ⟨outer, desc⟩))
    (hd : sharedEffAddr L g t true dst 0 = .ok dl) (h128 : dl.addr % 128 = 0)
    (hmb : mbarClusterLoc L g t mb 0 = .ok ml) (hvs : cs.mapM (readBits L g t 32) = .ok vs)
    (hbox : TensorDescriptor.BoxAligned desc
      (fun axis => (BitVec.ofNat 32 (vs.getD axis.val 0).toNat).toInt))
    (hr : TensorRoute L (g / L.block) true .two dl ml) :
    eventTmpl A L g t (.cpTensor true true dst 0 map cs mb 0 none .tile) =
      .tensorIssue a ⟨⟨outer, desc, fun axis => (BitVec.ofNat 32 (vs.getD axis.val 0).toNat).toInt,
        dl, none⟩, ml, true, .two⟩ (next t) := by
  have hbox' : requireBoxAligned desc
      (fun axis => (BitVec.ofNat 32 (vs.getD axis.val 0).toNat).toInt) = .ok () :=
    (requireBoxAligned_eq_ok desc _).2 hbox
  have hcopy : tensorLoadCopy L g t true true dst 0 map cs mb 0 .tile =
      .ok (a, ⟨⟨outer, desc, fun axis => (BitVec.ofNat 32 (vs.getD axis.val 0).toNat).toInt,
        dl, none⟩, ml, true, .two⟩) := by
    simp only [tensorLoadCopy, bind, Except.bind, pure, Except.pure, hm, hd, hmb, hvs, hbox', h128,
      TensorMode.transfer, TensorMode.rowCoordinates, ↓reduceIte]
  simp only [eventTmpl, tensorTmpl, cachePolicyRead, ofExec, bind, Except.bind, pure, Except.pure,
    hcopy, hr, ↓reduceIte]

theorem tma_cpBulk {rd rs rm d s m n : Nat} (hd : t.regs rd = some (b32 d))
    (hda : d < 2 ^ 32) (hs : t.regs rs = some (b64 s)) (hsa : s < 2 ^ 64)
    (hm : t.regs rm = some (b32 m)) (hma : m < 2 ^ 32) (hmal : m % 8 = 0) (hn : 0 < n)
    (hn' : n < 2 ^ 32) (hn16 : n % 16 = 0) (hd16 : d % 16 = 0) (hs16 : s % 16 = 0)
    (hr : bulkRangeOk n ⟨.shared, g / L.block, d⟩ ⟨.global, 0, s⟩) :
    tmaTmpl L g t (.cpBulk (BulkCopy.mk .globalToCta rd 0 rs 0 (.imm n) (some (rm, 0)) none none
        none none none none)) =
      .copy (bulkSpec { loc := ⟨.global, 0, s⟩, size := n }
        { loc := ⟨.shared, g / L.block, d⟩, size := n }
        (.mbarrier ⟨.shared, g / L.block, m⟩) .whole none) (next t) := by
  rw [tmaTmpl_cpBulk_cta]
  simp only [effAddr_b32 hd hda, effAddr_global hs hsa, mbarLoc_b32 hm hma hmal,
    readBits_imm hn', bind, Except.bind, toNat_ofNat_lt (show n < 2 ^ 64 by omega)]
  rw [ite_eq_left ⟨hn, hn16, hd16, hs16⟩, ite_eq_left hr]
  rfl

theorem bulkCommit_tmpl : eventTmpl A L g t .bulkCommit = .bulkCommit (next t) := rfl

theorem bulkWait_tmpl {mode : BulkGroup.WaitMode} {n : Nat} :
    eventTmpl A L g t (.bulkWait mode n) = .bulkWait mode n (next t) := rfl

theorem cpAsyncCommit_tmpl : eventTmpl A L g t .cpAsyncCommit = .asyncCommit (next t) := rfl

theorem cpAsyncWait_group_tmpl {n : Nat} :
    eventTmpl A L g t (.cpAsyncWait false n) = .asyncWait n (next t) := rfl

/-- Instructions whose only continuing state is `next t`. -/
def AsyncAdvancesOp : Op → Prop
  | .barSync .. | .barSyncN .. | .barArrive .. | .tcWaitLd | .tcWaitSt | .tcRelinquish ..
  | .tcDealloc .. | .tcFenceBefore | .tcFenceAfter | .cpTensorStore .. | .bulkCommit
  | .bulkWait .. | .cpAsyncCommit | .cpAsyncWait false _ | .cpAsyncArrive .. | .cpAsync .. => True
  | _ => False

theorem fires_async_next {op : Op} {pc : Nat} {e : Event} {u : TState} (h : AsyncAdvancesOp op)
    (hf : Fires pc (eventTmpl A L g t op) e (some u)) : u = next t := by
  have hm : CallbackFrame (· = next t) (eventTmpl A L g t op) := by
    cases op <;> simp only [AsyncAdvancesOp] at h
    case cpAsyncWait all n =>
      cases all
      · rfl
      · cases h
    all_goals
      simp only [eventTmpl, barTmpl, tcTmpl, tensorStoreTmpl, cpAsyncTmpl]
      first
        | rfl
        | (apply ofExec_frame
           repeat' first
             | rfl
             | exact True.intro
             | (apply allOk_bind; intro v)
             | split)
        | (repeat' first
             | rfl
             | exact True.intro
             | split)
  exact callbackFrame_fires (P := (· = next t)) hm hf

end TmaAsync

/-! ## 4. `tcgen05` (`alloc`, `dealloc`, `relinquish`, `mma`, `commit`, `fence`, `ld`/`st`/`cp`) -/

section Tcgen05
variable {A : List Assumption} {L : Launch} {g : Nat} {t : TState}

theorem tc_alloc {r a : Nat} (hb : L.block % 32 = 0) (h : t.regs r = some (b32 a))
    (ha : a < 2 ^ 32) (hal : a % 4 = 0) (hs : t.sub = 0) :
    tcTmpl L g t (.tcAlloc .one r 0 (.imm 32)) =
      .tc (.resource .one (some ⟨.shared, g / L.block, a⟩) (.alloc 32))
        (if laneOf L g = 0 then { t with sub := 1 } else next t) := by
  simp only [tcTmpl, effAddr_b32 h ha, readBits_imm32, bind, Except.bind,
    toNat_ofNat_lt (show 32 < 2 ^ 64 by decide)]
  simp [ofExec, hb, hal, hs, Tmem.validColumns, pure, Except.pure]

theorem tc_allocWrite {r a : Nat} (hb : L.block % 32 = 0) (h : t.regs r = some (b32 a))
    (ha : a < 2 ^ 32) (hal : a % 4 = 0) (hs : t.sub = 1) :
    tcTmpl L g t (.tcAlloc .one r 0 (.imm 32)) =
      .tcAllocStore ⟨.shared, g / L.block, a⟩ { t with pc := t.pc + 1, sub := 0 } := by
  simp only [tcTmpl, effAddr_b32 h ha, readBits_imm32, bind, Except.bind,
    toNat_ofNat_lt (show 32 < 2 ^ 64 by decide)]
  simp [ofExec, hb, hal, hs, Tmem.validColumns, pure, Except.pure]

theorem tcAlloc_tmpl0 {grp : CtaGroup} {base nc a n : Nat} (hb : L.block % 32 = 0)
    (hr : t.regs base = some (b32 a)) (ha : a < 2 ^ 32) (h4 : a % 4 = 0)
    (hn : t.regs nc = some (b32 n)) (hn32 : n < 2 ^ 32) (hval : Tmem.validColumns n = true)
    (hs : t.sub = 0) :
    eventTmpl A L g t (.tcAlloc grp base 0 (.reg nc)) =
      .tc (.resource grp (some ⟨.shared, g / L.block, a⟩) (.alloc n))
        (if laneOf L g = 0 then { t with sub := 1 } else next t) := by
  simp only [eventTmpl, tcTmpl, effAddr_b32 hr ha, readBits_b32 hn hn32,
    toNat_ofNat_lt (show n < 2 ^ 64 by omega), hb, hval, h4, hs, ofExec, bind, Except.bind,
    pure, Except.pure, ↓reduceIte]

theorem tcAlloc_tmpl1 {grp : CtaGroup} {base nc a n : Nat} (hb : L.block % 32 = 0)
    (hr : t.regs base = some (b32 a)) (ha : a < 2 ^ 32) (h4 : a % 4 = 0)
    (hn : t.regs nc = some (b32 n)) (hn32 : n < 2 ^ 32) (hval : Tmem.validColumns n = true)
    (hs : t.sub = 1) :
    eventTmpl A L g t (.tcAlloc grp base 0 (.reg nc)) =
      .tcAllocStore ⟨.shared, g / L.block, a⟩ { t with pc := t.pc + 1, sub := 0 } := by
  simp only [eventTmpl, tcTmpl, effAddr_b32 hr ha, readBits_b32 hn hn32,
    toNat_ofNat_lt (show n < 2 ^ 64 by omega), hb, hval, h4, hs, ofExec, bind, Except.bind,
    pure, Except.pure, ↓reduceIte]
  simp

theorem tc_dealloc {grp : CtaGroup} {r c n : Nat} (hb : L.block % 32 = 0)
    (h : t.regs r = some (b32 c)) (hc : c < 2 ^ 32) (hn32 : n < 2 ^ 32)
    (hval : Tmem.validColumns n = true) :
    tcTmpl L g t (.tcDealloc grp (.reg r) (.imm n)) =
      .tc (.resource grp none (.dealloc c n)) (next t) := by
  simp only [tcTmpl, readBits_b32 h hc, readBits_imm hn32, bind, Except.bind,
    toNat_ofNat_lt (show n < 2 ^ 64 by omega), toNat_ofNat_lt (show c < 2 ^ 64 by omega)]
  simp [ofExec, hb, hval, pure, Except.pure]

theorem tc_relinquish {grp : CtaGroup} (hb : L.block % 32 = 0) :
    tcTmpl L g t (.tcRelinquish grp) = .tc (.resource grp none .relinquish) (next t) := by
  simp [tcTmpl, ofExec, hb, pure, Except.pure]

theorem tc_commit {group : CtaGroup} {r a : Nat} {s : TcCommit.Spec}
    (h : t.regs r = some (b32 a)) (ha : a < 2 ^ 32) (hal : a % 8 = 0) (hg : g < L.threads)
    (hs : TcCommit.resolve L group (g / L.block) ⟨.shared, g / L.block, a⟩
      (BitVec.ofNat 16 (2 ^ L.rankOfCta (g / L.block))) = some s) :
    tcCommitTmpl L g t (.tcCommit group r 0 none) = .tc (.commit s) (next t) := by
  simp only [tcCommitTmpl, mbarClusterLoc_b32 h ha hal, bind, Except.bind, ofExec, hg, hs,
    ↓reduceIte, pure, Except.pure]

theorem tc_waitLd (hb : L.block % 32 = 0) : tcTmpl L g t .tcWaitLd = .tc .waitLd (next t) := by
  simp [tcTmpl, ofExec, hb, pure, Except.pure]

theorem tc_waitSt (hb : L.block % 32 = 0) : tcTmpl L g t .tcWaitSt = .tc .waitSt (next t) := by
  simp [tcTmpl, ofExec, hb, pure, Except.pure]

theorem tc_fenceBefore : tcTmpl L g t .tcFenceBefore = .tc .fenceBefore (next t) := rfl

theorem tc_fenceAfter : tcTmpl L g t .tcFenceAfter = .tc .fenceAfter (next t) := rfl

theorem tc_ld_supported {r : Nat} {ds : List Nat} {a : Nat} {sh : TcShape}
    (hsh : ∀ s, sh ≠ .packed16 s)
    (hb : L.block % 32 = 0) (h : t.regs r = some (b32 a)) (ha : a < 2 ^ 32)
    (hn : sh.countOk ds.length = true) (hc : tcDataAddressOk L g sh a = true) :
    tcTmpl L g t (.tcLd ds r sh) = .tcLd a ds.length sh fun vals => setRegs (next t) ds vals := by
  rw [tcTmpl_tcLd_none hsh]
  simp only [ofExec, readBits_b32 h ha, bind, Except.bind,
    toNat_ofNat_lt (show a < 2 ^ 64 by omega)]
  simp [hb, hn, hc, pure, Except.pure]

theorem fires_tcLd {ds : List Nat} {ta : Nat} {sh : TcShape} {pc : Nat} {e : Event} {u : TState}
    (hsh : ∀ s, sh ≠ .packed16 s)
    (hf : Fires pc (eventTmpl A L g t (.tcLd ds ta sh)) e (some u))
    (hw : A.any (·.tcLdWait t.pc) = false) :
    ∃ a vals, vals.length = ds.length ∧ e = ⟨pc, .tc (.ld a vals sh)⟩ ∧
      u = setRegs (next t) ds vals := by
  rw [eventTmpl_tcLd_noWait hw, tcTmpl_tcLd_none hsh] at hf
  cases ha : readBits L g t 32 (.reg ta) with
  | error f =>
    simp [ofExec, ha, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at hf
    split_ifs at hf <;> simp [Fires] at hf
  | ok a =>
    simp [ofExec, ha, bind, Except.bind, pure, Except.pure, throw, throwThe,
      MonadExceptOf.throw] at hf
    split_ifs at hf <;> simp only [Fires] at hf
    all_goals first
      | (simp at hf; done)
      | (obtain ⟨vals, hl, rfl, hu⟩ := hf
         exact ⟨_, vals, hl, rfl, Option.some.inj hu⟩)

theorem fires_tcSt {ta : Nat} {ss : List Opnd} {sh : TcShape} {pc : Nat} {e : Event} {u : TState}
    (hf : Fires pc (eventTmpl A L g t (.tcSt ta ss sh)) e (some u))
    (hw : A.any (·.tcStWaitLd t.pc) = false) :
    ∃ a vals, e = ⟨pc, .tc (.st a vals sh)⟩ ∧ u = next t := by
  rw [eventTmpl_tcSt_noWait hw] at hf
  have hres : ∃ m, (∃ a vals, m = .tc (.st a vals sh) (next t)) ∧ Fires pc m e (some u) := by
    cases sh <;> (
      simp only [tcTmpl] at hf
      exact allOk_fires_some
        (by repeat' first | (apply allOk_bind; intro _) | split | exact ⟨_, _, rfl⟩) hf)
  obtain ⟨m, ⟨a, vals, rfl⟩, hm⟩ := hres
  exact ⟨a, vals, hm.1, Option.some.inj hm.2⟩

theorem fires_tcCp {grp : CtaGroup} {sh : TcCpShape} {ta : Nat} {sdesc : Opnd}
    {fmt : Option TcCpFmt} {pc : Nat} {e : Event} {u : TState}
    (hf : Fires pc (eventTmpl A L g t (.tcCp grp sh ta sdesc fmt)) e (some u)) :
    ∃ spec, e = ⟨pc, .tc (.cp spec)⟩ ∧ u = next t := by
  simp only [eventTmpl, tcTmpl] at hf
  obtain ⟨m, ⟨spec, rfl⟩, hm⟩ := allOk_fires_some
    (P := fun tm : Tmpl => ∃ spec, tm = .tc (.cp spec) (next t))
    (by repeat' first | (apply allOk_bind; intro _) | split | exact True.intro | exact ⟨_, rfl⟩)
    hf
  exact ⟨spec, hm.1, Option.some.inj hm.2⟩

/-- A shared memory descriptor: start `16 * s`, leading byte offset 128, stride byte offset 256,
version 1, no swizzle. -/
theorem sharedDecode_canon {s x : Nat} (hs : s < 16384) (hx : s + 524288 + 70437463654400 = x) :
    TcShared.decode x = some ⟨s * 16, 128, 256, 0, false, false, .none⟩ := by
  have h0 : x / 2305843009213693952 % 8 = 0 := by omega
  have h1 : x < 18446744073709551616 := by omega
  have h2 : x / 32768 % 2 = 0 := by omega
  have h3 : x / 2147483648 % 2 = 0 := by omega
  have h4 : x / 70368744177664 % 8 = 1 := by omega
  have h5 : x / 18014398509481984 % 128 = 0 := by omega
  have h6 : x % 32768 = s := by omega
  have h7 : x / 65536 % 32768 = 8 := by omega
  have h8 : x / 4294967296 % 16384 = 16 := by omega
  have h9 : x / 562949953421312 % 8 = 0 := by omega
  have h10 : x / 4503599627370496 % 2 = 0 := by omega
  have h11 : x / 9007199254740992 % 2 = 0 := by omega
  simp only [TcShared.decode, Nat.reducePow, h0, TcShared.decodeSwizzle, h1, h2, h3, h4, h5, h6,
    h7, h8, h9, h10, h11, and_self, ↓reduceIte, Nat.reduceMul]
  simp

theorem tc_mma {group : CtaGroup} {kind : MmaKind} {d rA rB rI p : Nat} {mask : List Opnd}
    {c a b i : Nat} {ms : List (BitVec 64)} {accumulate : Bool}
    (hg : g < L.threads) (hd : t.regs d = some (b32 c)) (hc : c < 2 ^ 32)
    (hA : t.regs rA = some (b64 a)) (ha : a < 2 ^ 64)
    (hB : t.regs rB = some (b64 b)) (hb' : b < 2 ^ 64) (hI : t.regs rI = some (b32 i))
    (hi : i < 2 ^ 32) (hm : mask.mapM (readBits L g t 32) = .ok ms)
    (hn : mask.length = 4 * group.size)
    (hp : t.regs p = some (.pred accumulate))
    {da db : TcShared.Descriptor} {desc : TcMma.Descriptor} {spec : TcMma.OperandSpec}
    (hda : TcShared.decode a = some da) (hdb : TcShared.decode b = some db)
    (hdi : TcMma.decode group false kind i = some desc)
    (hs : TcMma.makeOperands L (g / L.block) desc da db = some spec) :
    tcTmpl L g t (.tcMma (.dense group false kind d (.smem (.reg rA)) (.reg rB) (.reg rI) mask
        (.reg p))) =
      .tc (.mma c { spec with collector := {} } accumulate (ms.map BitVec.toNat)) (next t) := by
  have hr : (TcMmaInstr.dense group false kind d (.smem (.reg rA)) (.reg rB) (.reg rI) mask
      (.reg p)).rule = some .threadTc := by
    simp only [TcMmaInstr.dense, TcMmaInstr.rule]
    cases kind with
    | i8 | f16 | tf32 | f8f6f4 => rfl
    | mxf4 | mxf4nvf4 | mxf8f6f4 | ti16 => simp [TcMma.decode, TcMma.decodeKind] at hdi
  have hmt : mmaTmpl L g t (.dense group false kind d (.smem (.reg rA)) (.reg rB) (.reg rI) mask
      (.reg p)) =
      mmaSmemTmpl L g t group false kind d (.reg rA) (.reg rB) (.reg rI) mask (.reg p) none {} := by
    simp only [mmaTmpl, hr]
    rfl
  rw [tcTmpl, hmt]
  simp only [mmaSmemTmpl, readBits_b32 hd hc, readBits_b64 hA ha,
    readBits_b64 hB hb', readBits_b32 hI hi, bind, Except.bind, mmaEnable, readReg, hp,
    toNat_ofNat_lt (show c < 2 ^ 64 by omega), toNat_ofNat_lt ha, toNat_ofNat_lt hb',
    toNat_ofNat_lt (show i < 2 ^ 64 by omega)]
  simp [ofExec, hg, hn, hda, hdb, hdi, hs, zeroColumnMaskOk, hm, pure, Except.pure]

end Tcgen05

/-! ## 5. CLC, Warp Collectives, Matrix, `setMaxReg`, and Termination -/

section ClcWarpMisc
variable {A : List Assumption} {L : Launch} {g : Nat} {t : TState}

theorem clcQuery_ok {q : ClcQuery} {dst src : Nat} {r : ClcResponse}
    (hr : t.regs src = some (.clc r)) (hq : q = .isCanceled ∨ r.firstCta.isSome) (f : Fault) :
    eventTmpl A L g t (.clcQuery q dst (.reg src)) ≠ .ub f := by
  simp only [eventTmpl, clcTmpl, readValue, readReg, hr, bind, Except.bind, pure, Except.pure]
  rcases hq with rfl | hs
  · simp [clcQueryValue, ofExec]
  · obtain ⟨⟨x, y, z⟩, h⟩ := Option.isSome_iff_exists.mp hs
    cases q <;> simp [clcQueryValue, ofExec, h, pure, Except.pure]

theorem fires_clcTryCancel {mc : Bool} {dst mb : Nat} {doff moff : Int}
    {pc : Nat} {e : Event} {u : TState}
    (hf : Fires pc (eventTmpl A L g t (.clcTryCancel mc dst doff mb moff)) e (some u)) :
    ∃ s targets, e = ⟨pc, .clcIssue s targets⟩ ∧ u = next t := by
  simp only [eventTmpl, clcTmpl] at hf
  have hres := allOk_fires_some
    (P := fun tm : Tmpl => ∃ s targets, tm = .clcIssue s targets (next t)) ?_ hf
  · obtain ⟨m, ⟨s, targets, rfl⟩, hm⟩ := hres
    exact ⟨s, targets, hm.1, Option.some.inj hm.2⟩
  · repeat' first | (apply allOk_bind; intro _) | split | exact ⟨_, _, rfl⟩

theorem electMember_full {lane : Nat} (h : lane < 32) : electMember 4294967295 lane := by
  revert lane
  decide

theorem elect_ok {dst : Option Nat} {p r : Nat} {ty : Option DType}
    (hr : t.regs r = some (b32 4294967295)) (f : Fault) :
    eventTmpl A L g t (.warp ⟨.elect, ty, [dst, some p], [], some (.reg r)⟩) ≠ .ub f := by
  have hm := electMember_full (Nat.mod_lt (g % L.block) (show 0 < 32 by decide))
  simp only [eventTmpl, warpTmpl, WarpInstr.rule, electTmpl, readBits_b32 hr (by decide),
    toNat_ofNat_lt (show 4294967295 < 2 ^ 64 by decide), laneOf, hm, ↓reduceIte,
    ne_eq, reduceCtorEq, not_false_eq_true]

theorem setMaxReg_tmpl {inc : Bool} {n : Nat} (hv : SetMaxNReg.validCount n = true) :
    eventTmpl A L g t (.setMaxReg inc n) = .setMaxReg inc n (next t) := by
  simp [eventTmpl, SetMaxNReg.tmpl, hv]

theorem ret_tmpl : eventTmpl A L g t .ret = .exit := rfl
theorem exit_tmpl : eventTmpl A L g t .exit = .exit := rfl
theorem trap_tmpl : eventTmpl A L g t .trap = .ub .trap := rfl

end ClcWarpMisc

end

end PTX.V5.Core
