-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.InklingRelDecode.Spec
public import Lemmas.V5.Domain.Ops
public import Lemmas.V5.Domain.Trace
public import Kernels.InklingRelDecode.Assumptions
public import Kernels.InklingRelDecode.Proof.Lib.RescaleSkip
public import Lemmas.V5.Core.Values
public import Lemmas.V5.Machine
public import Lemmas.Hw.CtaBarrier.CtaBarrierIdSourceCount
public import Lemmas.V5.Cert.TypedRun
public import Kernels.InklingRelDecode.Proof.Ref.Prologue

/-! ## Iface.BarRows.Base -/

section

public section
namespace PTX.Kernels.InklingRelDecode.Proof.BarRow
open PTX

/-- The optional thread count recorded by the CTA barrier template. -/
@[expose] def recCnt (block n : Nat) : Option Nat := if n=0 ∨ n=block then none else some n

theorem barTmpl_cnt {L : Launch} {g : Nat} {t : TState} {a b : Opnd} {id n : BitVec 64}
    (ha : readBits L g t 32 a = .ok id) (hb : readBits L g t 32 b = .ok n)
    (hid : id.toNat < 16) (hn : n.toNat % 32 = 0) :
    barTmpl L g t a (some b) .sync = .bar id.toNat (next t) (recCnt L.block n.toNat) .sync := by
  simp only [barTmpl,ha,hb,recCnt,show ¬ 16 ≤ id.toNat by omega,↓reduceIte,hn,
    reduceCtorEq,false_imp_iff,and_self]

@[expose] def fullZeroSites : List Nat := [12,14,2850,2853]

@[expose] def halfZeroSites : List Nat :=
  [180,192,201,212,222,227,236,243,254,264,269,278,285,296,306,311,999,1012,2241,2251,2326]

end PTX.Kernels.InklingRelDecode.Proof.BarRow

end
end

/-! ## Iface.Objects -/

section

public section

namespace PTX.Kernels.InklingRelDecode.Proof
open PTX

/-- Every election in this trace returned the thread's lane. -/
@[expose] def ElectLead (L : Launch) (g : Nat) (es : List Event) : Prop :=
  ∀ e ∈ es, ∀ mask inst lead, e.kind = .elect mask inst lead → lead = laneOf L g

/-- The trace contains an election that returned this lane. -/
@[expose] def Elected (es : List Event) (lane : Nat) : Prop :=
  ∃ e ∈ es, ∃ mask inst, e.kind = .elect mask inst lane

theorem elect_of_mem {X : Execution} {g : Nat} {e : Event} {mask inst ld : Nat}
    (hm : e ∈ X.tr g) (hk : e.kind = .elect mask inst ld) :
    ∃ j, X.Elect (g, j) e.pc mask inst ld := by
  obtain ⟨j, hj, he⟩ := List.getElem_of_mem hm
  refine ⟨j, ?_⟩
  show (X.tr g)[j]? = some ⟨e.pc, .elect mask inst ld⟩
  rw [List.getElem?_eq_getElem hj, he, ← hk]

end PTX.Kernels.InklingRelDecode.Proof

namespace PTX.Kernels.InklingRelDecode.Proof.Iface
open PTX

@[expose] def kvReady (slot : Fin 3) : Nat := 213216 + 8 * slot.val
@[expose] def kvEmpty (slot : Fin 3) : Nat := 213248 + 8 * slot.val
@[expose] def sReady (slot : Fin 2) : Nat := 213280 + 8 * slot.val
@[expose] def pReady (slot : Fin 2) : Nat := 213296 + 8 * slot.val
@[expose] def oDone : Nat := 213312
@[expose] def oFinal : Nat := 213328

@[expose] def ctaBarrier : Nat := 0
@[expose] def namedBarrier : Nat := 1

end PTX.Kernels.InklingRelDecode.Proof.Iface
end

public section

namespace PTX.Kernels.InklingRelDecode.Proof.Iface
open PTX

@[expose] def kvReadyLoc (L : Launch) (cta : Nat) (slot : Fin 3) : Loc :=
  ⟨.shared, cta, L.sharedBase + kvReady slot⟩

/-- The first stages containing only old keys, limited by the work of this split. -/
@[expose] def preloadCount (Q : Params) (L : Launch) (c : Nat) : Nat :=
  let request := (L.ctaidOf c).get .z
  let split := (L.ctaidOf c).get .x
  let old := (Q.past request / 128 - split + (Q.splits - 1)) / Q.splits
  min 3 (min old (Q.numIters request split))

/-- The prologue's contributions to each full barrier. At a prefix, the arrival and the
copies are classified individually, even if some of the eight issues are still pending. -/
structure KvPreload (Q : Params) (L : Launch) (X : Execution) : Prop where
  arrive : ∀ {g k pc c slot tx count rel scope}, 27 ≤ pc → pc < 574 →
    X.get (g, k) = some ⟨pc, .arrive (kvReadyLoc L c slot) tx count rel scope⟩ →
    g / L.block = c ∧ g % L.block = 0 ∧ slot.val < preloadCount Q L c ∧
    pc = ([193, 237, 279] : List Nat)[slot.val]! ∧ tx = 65536 ∧ count = 1 ∧
    V5.arrivals (kvReadyLoc L c slot) ((X.tr g).take k) = 0
  copy : ∀ {g k pc c slot a sp}, 27 ≤ pc → pc < 574 →
    X.get (g, k) = some ⟨pc, .tensorIssue a sp⟩ → sp.mbar = kvReadyLoc L c slot →
    g / L.block = c ∧ slot.val < preloadCount Q L c ∧ g % L.block / 32 < 2 ∧
    Elected ((X.tr g).take k) (laneOf L g) ∧ TensorTransfer.bytes sp.descriptor = 8192 ∧
    ((X.tr g).take k).countP (PTX.V5.Domain.issuesTo (kvReadyLoc L c slot)) < 4

end PTX.Kernels.InklingRelDecode.Proof.Iface
end

end

/-! ## Iface.MbarRows.RowCert -/

section

public section
namespace PTX.Kernels.InklingRelDecode.Proof.RowCert
open PTX

/-- **The mbarrier objects an event names** (`UsesMbar` read off the event): an arrive's, a
linear copy's completion object, a `cp.async.mbarrier.arrive`'s, a target of a `tcgen05.commit`,
a poll's, an invalidation's, a tensor load's, the object of a target CTA of a cluster launch
control request, an initialization's. -/
@[expose] def MbarOf : Event → Loc → Prop
  | ⟨_, .arrive m' _ _ _ _⟩, m | ⟨_, .asyncArrive m' _⟩, m | ⟨_, .wait m' _ _ _ _⟩, m
  | ⟨_, .mbInval m'⟩, m | ⟨_, .mbInit m' _⟩, m => m = m'
  | ⟨_, .copy s⟩, m => s.completion = .mbarrier m
  | ⟨_, .tc (.commit s)⟩, m => ∃ rank, TcCommit.target s rank = some m
  | ⟨_, .tensorIssue _ s⟩, m => s.mbar = m
  | ⟨_, .clcIssue s targets⟩, m => ∃ c ∈ targets, m = { s.mbar with cta := c }
  | _, _ => False

/-- **Every use of an mbarrier names it at its event** (`MbarOf`). -/
theorem usesMbar_mbarOf {X : Execution} {i : EvId} {m : Loc} (h : X.UsesMbar i m) :
    ∃ e, X.get i = some e ∧ MbarOf e m := by
  rcases h with ⟨tx, c, r, sc, pc, he⟩ | ⟨s, ⟨pc, he⟩, hc⟩ | ⟨n, pc, he⟩ |
    ⟨s, rank, ⟨pc, he⟩, ht⟩ | ⟨pc, q, ok, acq, sc, he⟩ | ⟨pc, he⟩ |
    ⟨addr, s, ⟨pc, he⟩, hm⟩ |
    ⟨s, targets, c, ⟨pc, he⟩, hc, hm⟩ | ⟨c, pc, he⟩
  · exact ⟨_, he, by simp only [MbarOf]⟩
  · exact ⟨_, he, by simp only [MbarOf]; exact hc⟩
  · exact ⟨_, he, by simp only [MbarOf]⟩
  · exact ⟨_, he, by simp only [MbarOf]; exact ⟨rank, ht⟩⟩
  · exact ⟨_, he, by simp only [MbarOf]⟩
  · exact ⟨_, he, by simp only [MbarOf]⟩
  · exact ⟨_, he, by simp only [MbarOf]; exact hm⟩
  · exact ⟨_, he, by simp only [MbarOf]; exact ⟨c, hc, hm⟩⟩
  · exact ⟨_, he, by simp only [MbarOf]⟩


/-- Event kinds that can make a record of an mbarrier object. -/
@[expose] def ObjectKind : Kind → Prop
  | .mbInit .. | .mbInval .. | .arrive .. | .wait .. | .tensorIssue .. | .copy _
  | .asyncArrive .. | .clcIssue .. => True
  | .tc (.commit _) => True
  | _ => False

export PTX.V5.Domain (objectOp)

@[expose] def Wait (e : Event) (l : Loc) (q : Nat) : Prop := ∃ ok, e.kind = .wait l q ok true .cta

@[expose] def Arrive (e : Event) (l : Loc) (tx : Nat) : Prop := e.kind = .arrive l tx 1 true .cta

@[expose] def Issue (e : Event) (l : Loc) (n : Nat) : Prop :=
  ∃ (a : Nat) (s : TensorCopy.Spec), e.kind = .tensorIssue a s ∧ s.mbar = l ∧
    TensorTransfer.bytes s.descriptor = n

@[expose] def Commit (e : Event) (l : Loc) : Prop :=
  ∃ s : TcCommit.Spec, e.kind = .tc (.commit s) ∧ s.mbar = l ∧ s.group = .one

inductive Shape where
  | init (count : Opnd)
  | arrive (tx : Opnd)
  | wait (parity : Opnd)
  | commit
  | issue (mode : TensorMode)
  deriving @[expose] DecidableEq, Repr

@[expose] def Shape.ok : Shape → Op → Bool
  | .init c, .mbarInit _ _ c' => c == c'
  | .arrive tx, .mbarArrive _ _ t c cl rel sc st =>
    t == tx && c == .imm 1 && !cl && rel && sc == .cta && st.isNone
  | .wait p, .mbarWait _ _ _ p' acq sc => p == p' && acq && sc == .cta
  | .commit, .tcCommit g _ _ mk => g == .one && mk.isNone
  | .issue md, .cpTensor _ grp _ _ _ _ _ _ mc md' _ => !grp && mc.isNone && md' == md
  | _, _ => false

/-- Exact instruction guard and operand shape of a potential object use. -/
structure Site where
  pc : Nat
  guard : Option (Nat × Bool)
  shape : Shape
  deriving @[expose] DecidableEq, Repr

/-- Every object instruction in the region is listed, including predicated instructions.
Each listed site decodes to its stated guard and shape. -/
@[expose] def regionOk (code : List Instr) (lo hi : Nat) (sites : List Site) : Bool :=
  code.zipIdx.all (fun (i,pc) => !(lo ≤ pc && pc < hi && objectOp i.op) ||
    sites.any (fun s => s.pc == pc && s.guard == i.guard && s.shape.ok i.op)) &&
  sites.all (fun s => lo ≤ s.pc && s.pc < hi && (code[s.pc]?).any
    (fun i => objectOp i.op && s.guard == i.guard && s.shape.ok i.op))

theorem objectKind {e : Event} {l : Loc} (hm : MbarOf e l) : ObjectKind e.kind := by
  obtain ⟨pc,k⟩ := e
  cases k <;> try trivial
  case tc k => cases k <;> trivial


/-- The class of event emitted at a checked site if the lane continues. -/
@[expose] def Emits : Shape → Event → Prop
  | .wait _, e => ∃ l q ok acq sc, e.kind = .wait l q ok acq sc
  | .arrive _, e => ∃ l tx c rel sc, e.kind = .arrive l tx c rel sc
  | .commit, e => ∃ s, e.kind = .tc (.commit s)
  | .issue _, e => ∃ a s, e.kind = .tensorIssue a s
  | .init _, e => ∃ l c, e.kind = .mbInit l c

variable {L : Launch} {A : List Assumption} {g : Nat} {t u : TState} {e : Event} {op : Op}

private theorem fires_some_not_ub {pc : Nat} {m : Tmpl} {e : Event} {u : TState}
    (hf : Fires pc m e (some u)) {f : Fault} : e.kind ≠ .ub f := by
  intro hk
  obtain ⟨epc, k⟩ := e
  simp only at hk
  subst hk
  cases m <;> simp [Fires] at hf

theorem emits_wait {p : Opnd} (hs : (Shape.wait p).ok op)
    (hf : Fires t.pc (eventTmpl A L g t op) e (some u)) : Emits (.wait p) e := by
  cases op <;> try contradiction
  have hc := PTX.V5.fires_eventClass hf
  obtain ⟨epc, k⟩ := e
  cases k with
  | wait l q ok acq sc => exact ⟨l, q, ok, acq, sc, rfl⟩
  | ub f => exact (fires_some_not_ub hf rfl).elim
  | _ => exact hc.elim

theorem emits_arrive {p : Opnd} (hs : (Shape.arrive p).ok op)
    (hf : Fires t.pc (eventTmpl A L g t op) e (some u)) : Emits (.arrive p) e := by
  cases op <;> try contradiction
  have hc := PTX.V5.fires_eventClass hf
  obtain ⟨epc, k⟩ := e
  cases k with
  | arrive l tx c rel sc => exact ⟨l, tx, c, rel, sc, rfl⟩
  | ub f => exact (fires_some_not_ub hf rfl).elim
  | _ => exact hc.elim

theorem emits_issue {mode : TensorMode} (hs : (Shape.issue mode).ok op)
    (hf : Fires t.pc (eventTmpl A L g t op) e (some u)) : Emits (.issue mode) e := by
  cases op <;> try contradiction
  have hc := PTX.V5.fires_eventClass hf
  obtain ⟨epc, k⟩ := e
  cases k with
  | tensorIssue a s => exact ⟨a, s, rfl⟩
  | ub f => exact (fires_some_not_ub hf rfl).elim
  | _ => exact hc.elim

theorem emits_commit (hs : Shape.commit.ok op)
    (hf : Fires t.pc (eventTmpl A L g t op) e (some u)) : Emits .commit e := by
  cases op <;> try contradiction
  case tcCommit group base off mask =>
    cases mask with
    | some _ => simp [Shape.ok] at hs
    | none =>
      by_cases hg : g < L.threads
      · cases hm : mbarClusterLoc L g t base off with
        | error => simp [eventTmpl, tcCommitTmpl, hg, hm, ofExec, Fires, bind, Except.bind] at hf
        | ok m =>
          cases hr : TcCommit.resolve L group (g / L.block) m
            (BitVec.ofNat 16 (2 ^ L.rankOfCta m.cta))
          <;> simp [eventTmpl, tcCommitTmpl, hg, hm, hr, ofExec, Fires, bind, Except.bind,
            pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at hf
          obtain ⟨rfl,_⟩ := hf
          exact ⟨_,rfl⟩
      · simp [eventTmpl, tcCommitTmpl, hg, ofExec, Fires, bind, Except.bind, throw, throwThe,
          MonadExceptOf.throw] at hf


private def isObjectClass : PTX.V5.EventClass → Bool
  | .mbInit | .mbInval | .arrive | .wait | .tensorIssue | .copy
  | .asyncArrive | .tcCommit | .clcIssue => true
  | _ => false

private theorem objectOp_eq_class (op : Op) :
    objectOp op = isObjectClass (PTX.V5.opEventClass op) := by
  cases op with
  | mem a => cases ha : a.kind <;> simp [objectOp, PTX.V5.opEventClass, isObjectClass, ha]
  | warp w =>
    cases hw : w.kind with
    | vote md _ => cases md <;> simp [objectOp, PTX.V5.opEventClass, isObjectClass, hw]
    | _ => simp [objectOp, PTX.V5.opEventClass, isObjectClass, hw]
  | fence f => cases f <;> rfl
  | _ => rfl

private theorem not_object_of_class {c : PTX.V5.EventClass} {k : Kind}
    (hc : isObjectClass c = false) (hm : PTX.V5.EventInClass c k) : ¬ ObjectKind k := by
  intro hk
  cases k with
  | tc tk =>
    cases tk <;> simp only [ObjectKind] at hk
    cases c <;> simp only [isObjectClass, Bool.true_eq_false] at hc <;> exact hm
  | _ =>
    simp only [ObjectKind] at hk
    try (cases c <;> simp only [isObjectClass, Bool.true_eq_false] at hc <;> exact hm)

theorem notObject_of_op {A : List Assumption} {L : Launch} {g pc : Nat}
    {t : TState} {op : Op} {e : Event} {o : Option TState}
    (hop : objectOp op = false) (hf : Fires pc (eventTmpl A L g t op) e o) :
    ¬ ObjectKind e.kind := by
  rw [objectOp_eq_class] at hop
  exact not_object_of_class hop (PTX.V5.fires_eventClass hf)

private theorem fires_none_notObject {pc : Nat} {m : Tmpl} {e : Event}
    (hf : Fires pc m e none) : ¬ ObjectKind e.kind := by
  intro hk
  cases m <;> simp [Fires] at hf
  all_goals subst hf; simp [ObjectKind] at hk

/-- A classified event fired from one of the checked instructions in its region. -/
theorem region_source {K : Kernel} {A : List Assumption} {L : Launch} {m : Mem0}
    {X : Execution} {g k lo hi : Nat} {sites : List Site} {e : Event} {l : Loc}
    (check : regionOk K.code lo hi sites = true) (hX : Consistent L K A m X)
    (he : X.get (g,k) = some e) (hm : MbarOf e l) (hlo : lo ≤ e.pc) (hhi : e.pc < hi) :
    ∃ s ∈ sites, s.pc = e.pc ∧ ∃ t ins u, t.pc = e.pc ∧ K.code[e.pc]? = some ins ∧
      s.shape.ok ins.op = true ∧ Fires e.pc (eventTmpl A L g t ins.op) e (some u) := by
  have hk : ObjectKind e.kind := objectKind hm
  obtain ⟨f,hf⟩ | ⟨t,ins,o,ht,hc,hf⟩ := PTX.V5.Core.get_source hX he
  · rw [hf] at hk
    exact hk.elim
  have hop : objectOp ins.op = true := by
    cases h : objectOp ins.op
    · exact False.elim (notObject_of_op h hf hk)
    · rfl
  have hin : (ins,e.pc) ∈ K.code.zipIdx := List.mem_zipIdx_iff_getElem?.mpr (by simpa using hc)
  obtain ⟨hall,_⟩ := Bool.and_eq_true_iff.mp check
  have hs := List.all_eq_true.mp hall (ins,e.pc) hin
  change (!(lo ≤ e.pc && e.pc < hi && objectOp ins.op) ||
    sites.any (fun s => s.pc == e.pc && s.guard == ins.guard && s.shape.ok ins.op)) = true at hs
  simp only [decide_eq_true hlo, decide_eq_true hhi, hop, Bool.and_self, Bool.not_true,
    Bool.false_or, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at hs
  obtain ⟨s,hs,⟨hpc,_⟩,hsh⟩ := hs
  cases o with
  | none => exact False.elim (fires_none_notObject hf hk)
  | some u => exact ⟨s,hs,hpc,t,ins,u,ht,hc,hsh,hf⟩

end PTX.Kernels.InklingRelDecode.Proof.RowCert

end
end

/-! ## Iface.Regions -/

section

public section

/-!
# The memory regions of a CTA and the placement statements

The layout of the shared window: the base word `[0, 4)`, the K and V rings
`[4, 196608)`, the Q tile `[196608, 212992)`, the pair `(num_pre, num_iters)` `[212992, 213000)`,
the scratch words `[213000, 213008)`, the mbarriers `[213216, 213336)` and the role word
`[213336, 213340)`, all from `L.sharedBase`; and the input and output bytes of global memory.
`SharedPlaced` and `GlobalPlaced` are the placement statements the safety layer
uses to classify execution accesses.
-/

namespace PTX.Kernels.InklingRelDecode.Proof.Iface
open PTX

noncomputable section

/-! ### Regions -/

/-- A byte of a CTA's Tensor Memory base word. -/
@[expose] def InBase (L : Launch) (l : Loc) : Prop :=
  l.space = .shared ∧ L.sharedBase ≤ l.addr ∧ l.addr < L.sharedBase + 4

/-- A byte of a CTA's K and V rings (the K slot 0 bytes of the base word are `InBase`). -/
@[expose] def InKv (L : Launch) (l : Loc) : Prop :=
  l.space = .shared ∧ L.sharedBase + 4 ≤ l.addr ∧ l.addr < L.sharedBase + 196608

/-- A byte of a CTA's Q tile. -/
@[expose] def InQ (L : Launch) (l : Loc) : Prop :=
  l.space = .shared ∧ L.sharedBase + 196608 ≤ l.addr ∧ l.addr < L.sharedBase + 212992

/-- A byte of ring slot `s`: its K tile `[32768 s, 32768 (s+1))` or its V tile
`[98304 + 32768 s, 98304 + 32768 (s+1))`, from `L.sharedBase`. -/
@[expose] def InSlot (L : Launch) (s a : Nat) : Prop :=
  (L.sharedBase + 32768 * s ≤ a ∧ a < L.sharedBase + 32768 * (s + 1)) ∨
    (L.sharedBase + 98304 + 32768 * s ≤ a ∧ a < L.sharedBase + 98304 + 32768 * (s + 1))

theorem inSlot_unique {L : Launch} {s s' a : Nat} (hs : s < 3) (hs' : s' < 3)
    (h : InSlot L s a) (h' : InSlot L s' a) : s = s' := by
  unfold InSlot at h h'
  omega

theorem inSlot_kv {L : Launch} {s a : Nat} (hs : s < 3) (h : InSlot L s a) :
    L.sharedBase ≤ a ∧ a < L.sharedBase + 196608 := by
  unfold InSlot at h
  omega

/-- A byte of the pair `(num_pre, num_iters)` the default partition passes to the workers. -/
@[expose] def InCount (L : Launch) (l : Loc) : Prop :=
  l.space = .shared ∧ L.sharedBase + 212992 ≤ l.addr ∧ l.addr < L.sharedBase + 213000

/-- A byte of the scratch words above the pair `(num_pre, num_iters)`: warps 2 and 3's words of
the softmax region's min-exchange (words 0 and 1 are the pair, `InCount`). -/
@[expose] def InScratch (L : Launch) (l : Loc) : Prop :=
  l.space = .shared ∧ L.sharedBase + 213000 ≤ l.addr ∧ l.addr < L.sharedBase + 213008

/-- A byte of the role table. -/
@[expose] def InRole (L : Launch) (l : Loc) : Prop :=
  l.space = .shared ∧ L.sharedBase + 213336 ≤ l.addr ∧ l.addr < L.sharedBase + 213340

/-- A byte of one of the regions generic accesses touch. -/
@[expose] def InRegions (L : Launch) (l : Loc) : Prop :=
  InBase L l ∨ InKv L l ∨ InQ L l ∨ InCount L l ∨ InScratch L l ∨ InRole L l

/-- The mbarrier arena, separate from the regions of ordinary accesses. -/
@[expose] def InMbar (L : Launch) (l : Loc) : Prop :=
  l.space = .shared ∧ L.sharedBase + 213216 ≤ l.addr ∧ l.addr < L.sharedBase + 213336

theorem regions_cover {L : Launch} {l : Loc} (hs : l.space = .shared)
    (lo : L.sharedBase ≤ l.addr) (hi : l.addr < L.sharedBase + 213340)
    (gap : l.addr < L.sharedBase + 213008 ∨ L.sharedBase + 213216 ≤ l.addr) :
    InRegions L l ∨ InMbar L l := by
  simp only [InRegions, InBase, InKv, InQ, InCount, InScratch, InRole, InMbar, hs, true_and]
  omega

/-- A global byte one of the output arrays holds. -/
@[expose] def InOut (Q : Params) (l : Loc) : Prop :=
  l.space = .global ∧ l.cta = 0 ∧
    ((Q.oBase ≤ l.addr ∧ l.addr < Q.oBase + oBytes Q) ∨
      (Q.lseBase ≤ l.addr ∧ l.addr < Q.lseBase + lseBytes Q))

/-- A global byte the kernel reads as an input. -/
@[expose] def InInput (Q : Params) (l : Loc) : Prop :=
  l.space = .global ∧ l.cta = 0 ∧ Q.reads l.addr

/-! ### Placement: facts of the thread layer -/

/-- **Shared placement**: every shared byte an access touches is in a region of a launched
CTA. -/
@[expose] def SharedPlaced (L : Launch) (X : Execution) : Prop :=
  ∀ e a l, X.MemTouches e a → a.Covers l → l.space = .shared → l.cta < L.grid ∧ InRegions L l

/-- **Global placement**: every byte outside shared memory that an access touches is an input
byte or an output byte. -/
@[expose] def GlobalPlaced (Q : Params) (X : Execution) : Prop :=
  ∀ e a l, X.MemTouches e a → a.Covers l → l.space ≠ .shared → InInput Q l ∨ InOut Q l

end
end PTX.Kernels.InklingRelDecode.Proof.Iface
end

public section

namespace PTX.Kernels.InklingRelDecode.Proof.Iface
open PTX

/-- A footprint of global input bytes. -/
@[expose] def InputAcc (Q : Params) (a : Acc) : Prop :=
  a.loc.space = .global ∧ a.loc.cta = 0 ∧ ∀ j < a.size, Q.reads (a.loc.addr + j)

/-- **Global reads**: every global byte that an access reads is an input byte. The reading
sites are the 203 of `Assumptions.inputReadSites` and the tensor loads. -/
@[expose] def GlobalReads (Q : Params) (X : Execution) : Prop :=
  ∀ e a l, X.Intent e a false → a.Covers l → l.space = .global → InInput Q l

end PTX.Kernels.InklingRelDecode.Proof.Iface
end

public section

namespace PTX.Kernels.InklingRelDecode.Proof.Iface
open PTX

/-- A query-store word: two bf16 numbers, or the 32-bit zero of two masked loads. -/
@[expose] def QueryWord (bs : List Byte) : Prop :=
  (∃ x y : ℝ, ∀ z < 2, bs[z]? = some ((Value.float .bf16 x).byteAt z) ∧
    bs[2 + z]? = some ((Value.float .bf16 y).byteAt z)) ∨
  ∀ q < 4, bs[q]? = some (Value.bits 32 (BitVec.ofNat 64 0), q)

/-- **The query tile as the Prologue stores it**: every query store (pcs `526 + 6 i`) writes a
`QueryWord`, no location is stored twice, and every byte of the query tile of an MMA's CTA is
covered by a query store. -/
structure QueryTile (L : Launch) (X : Execution) : Prop where
  word : ∀ {g k a bs} {i : Fin 8}, X.get (g, k) = some ⟨526 + 6 * i.val, .wr a bs⟩ → QueryWord bs
  once : ∀ {g k g' k' a a' bs bs'} {i i' : Fin 8},
    X.get (g, k) = some ⟨526 + 6 * i.val, .wr a bs⟩ →
    X.get (g', k') = some ⟨526 + 6 * i'.val, .wr a' bs'⟩ → a.loc = a'.loc → g = g' ∧ k = k'
  covered : ∀ {h f pc dst s acc mask l}, X.get (h, f) = some ⟨pc, .tc (.mma dst s acc mask)⟩ →
    InQ L l → l.cta = h / L.block →
    ∃ g k a bs, ∃ i : Fin 8, X.get (g, k) = some ⟨526 + 6 * i.val, .wr a bs⟩ ∧ a.Covers l

end PTX.Kernels.InklingRelDecode.Proof.Iface
end

end

/-! ## Iface.LateValues -/

section

public section

/-! # The values the strict windows of the softmax and epilogue need

A data lane's instruction at a pc of the softmax and the epilogue (574 and above) does not fault
on its own: the integer, move, conversion, comparison and exact floating instructions are total
on the typed registers, `ex2.approx` and `lg2.approx` have a row for
every operand class, and `div.full` at 600 divides by the scale register, a launch constant
(`Pre.scalePos`, `scaleVal_float`; not a field here). What is left
are the value-dependent faults (the value chain proves them) and the classes of the words the
events bring in:

* the software `exp2` (the 16 blocks at pcs `1913 + 11 i`) faults on a `+inf` input and falls
  back to the single instructions on a NaN input, so the input is a real or `-inf`;
* `rcp.approx` at 2602 faults on a zero operand (`approxExact`);
* the three `tcgen05.ld` (pcs 1265, 2260, 2607), the `bfly` shuffles of the row reductions and
  the `ld.shared` of the scratch word (pc 2252) bring in `.f32` data of four bytes that are no
  slice of a wider value (`Ref.Epilogue.D32`: a number, a zero, an infinity or a NaN), so that the
  floating instructions that read the registers find a datum. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Iface
open PTX PTX.Assumption PTX.Kernels.InklingRelDecode.Assumptions

/-- A half: a 16-bit word or a bf16 number. -/
@[expose] def Half16 (v : Value) : Prop := (∃ x, v = .bits 16 x) ∨ ∃ x, v = .float .bf16 x

/-- A word of two halves: 32 bits, or a pair of halves. -/
@[expose] def Word32 (v : Value) : Prop :=
  (∃ x, v = .bits 32 x) ∨ ∃ lo hi, v = .pair lo hi ∧ Half16 lo ∧ Half16 hi

/-- What a source of the bias path holds: a word for an unpack, a half otherwise. -/
@[expose] def halfSrcOk : Op → Value → Prop
  | .move ⟨.unpack, _, _, _⟩ => Word32
  | _ => Half16

/-- `t` is a state of the thread `g` between two of its events: the state after the run of a prefix
of its trace and local steps. -/
@[expose] def LaneState (L : Launch) (X : Execution) (g : Nat) (t : TState) : Prop :=
  ∃ k t0, Run kernel Assumptions.all L g {} ((X.tr g).take k) (some t0) ∧
    Relation.ReflTransGen (Tau kernel Assumptions.all L g) t0 t

/-- The pcs of the `shfl.sync.bfly` of the row maxima and sums. -/
@[expose] def bflyPcs : List Nat := [1838, 2234, 2242, 2244, 2246, 2248, 2253, 2255]

/-- The pcs of the `tcgen05.ld` of the softmax and the epilogue. -/
@[expose] def tcLdPcs : List Nat := [1265, 2260, 2607]

/-- The operations that have no Core rule when the ideal-real rule declines them: `add`, `sub` and
`mul` (one lane or two) without a written rounding modifier (`FloatInstr.arith` needs one). -/
@[expose] def declineOp : Op → Bool
  | .float f => f.rnd.isNone && (f.op == .add || f.op == .sub || f.op == .mul)
  | _ => false

/-- The pcs of the softmax and epilogue data lanes, outside the software `exp2` blocks, whose
instruction is a `declineOp` (the scan of the code, not a list). -/
@[expose] def declinePc (pc : Nat) : Bool :=
  ((574 ≤ pc && pc < 2331) || (2560 ≤ pc && pc < 2853)) && !emuSites.contains pc &&
    match kernel.code[pc]? with
    | some i => declineOp i.op
    | none => false

/-- The operation is the pack `cvt.rn.bf16x2.f32`, which `bf16Exact` reads as exact and declines
on a NaN operand. -/
@[expose] def packOp : Op → Bool
  | .cvt c => c.dst == .packed (.float .bf16) 2 && c.src == .float .f32 && c.rnd == some .rn
  | _ => false

/-- The pcs of the softmax and epilogue data lanes, outside the software `exp2` blocks, whose
instruction is a `packOp` (the scan of the code, not a list). -/
@[expose] def packPc (pc : Nat) : Bool :=
  ((574 ≤ pc && pc < 2331) || (2560 ≤ pc && pc < 2853)) && !emuSites.contains pc &&
    match kernel.code[pc]? with
    | some i => packOp i.op
    | none => false

/-- The operations of the bias path: the pack and unpack of 16-bit halves into 32 bits and the
widening `cvt.f32.bf16`, with their source operands. A source holds a half (`Half16`: a
16-bit pattern or a bf16 number, as `Softmax.Export.bias_half`), the unpacked word two halves
(`Word32`); `halfSrcOk`. -/
@[expose] def halfSrcs : Op → Option (List Opnd)
  | .move m => if (m.kind == .pack || m.kind == .unpack) && m.ty.width == 32 then some m.srcs
    else none
  | .cvt c => if c.dst == .float .f32 && c.src == .float .bf16 then some c.srcs else none
  | _ => none

/-- The pcs of the softmax and epilogue data lanes, outside the software `exp2` blocks, whose
instruction is one of the bias path (the scan of the code, not a list). -/
@[expose] def halfPc (pc : Nat) : Bool :=
  ((574 ≤ pc && pc < 2331) || (2560 ≤ pc && pc < 2853)) && !emuSites.contains pc &&
    match kernel.code[pc]? with
    | some i => (halfSrcs i.op).isSome
    | none => false

/-- **The value facts of the softmax and epilogue data lanes** (index below 128 in their block). -/
structure LateValues (L : Launch) (X : Execution) : Prop where
  /-- The input of each software `exp2` block is a real or `-inf`. -/
  exp2 : ∀ g t, g % L.block < 128 → LaneState L X g t → emuSites.contains t.pc = true →
    t.sub = 0 → t.acc = [] → ∀ asg, matchEmu emuBody (kernel.code.drop t.pc) [] = some asg →
      ∃ x : EReal, readERealOpnd t .f32 (.reg (emuReg asg .x)) = some (.ok x) ∧ x ≠ ⊤
  /-- The operand of `rcp.approx` (pc 2602, register 1762) is not a zero. -/
  rcp : ∀ g t, g % L.block < 128 → LaneState L X g t → t.pc = 2602 →
    ∀ x : EReal, readERealOpnd t .f32 (.reg 1762) = some (.ok x) → x ≠ 0
  /-- The words of the `tcgen05.ld` are `.f32` data of four bytes (`Ref.Epilogue.D32`). -/
  tcLd : ∀ {g k pc a vals sh}, X.get (g, k) = some ⟨pc, .tc (.ld a vals sh)⟩ →
    g % L.block < 128 → pc ∈ tcLdPcs → ∀ v ∈ vals, Ref.Epilogue.D32 v
  /-- The ideal-real rule does not decline the `add`, `sub` and `mul` without a rounding modifier
(no NaN operand, no `inf - inf`, no `0 * inf`): they have no Core rule to fall back to. -/
  noDecline : ∀ g t, g % L.block < 128 → LaneState L X g t → declinePc t.pc = true →
    ∀ i, kernel.code[t.pc]? = some i → execIdealFloat L g t i.op ≠ none
  /-- Both operands of a pack `cvt.rn.bf16x2.f32` read as extended reals (no NaN): the pack is
then exact and its result is a datum of four bytes. -/
  pack : ∀ g t, g % L.block < 128 → LaneState L X g t → packPc t.pc = true →
    ∀ c, kernel.code[t.pc]? = some ⟨none, .cvt c⟩ → ∀ r ∈ c.srcs, ∀ a, r = .reg a →
      ∃ x : EReal, readERealOpnd t .f32 r = some (.ok x)
  /-- The registers a pack, unpack or widening of the bias path reads hold halves, or for an unpack
a word (a bias load returns a bf16 number, `bias_half`, so the registers are not typed by bit
patterns). Producer: the value lane (`Vals.ld`/`Vals.cur`, `bias_half`). -/
  half : ∀ g t, g % L.block < 128 → LaneState L X g t → halfPc t.pc = true →
    ∀ i, kernel.code[t.pc]? = some i → ∀ srcs, halfSrcs i.op = some srcs → ∀ r, .reg r ∈ srcs →
      ∃ v, t.regs r = some v ∧ halfSrcOk i.op v
  /-- The words the `bfly` shuffles bring in are `.f32` data of four bytes (`Ref.Epilogue.D32`). -/
  bfly : ∀ {g k pc m a b c recv ok}, X.get (g, k) = some ⟨pc, .shfl m a b c recv ok⟩ →
    g % L.block < 128 → pc ∈ bflyPcs → Ref.Epilogue.D32 recv
  /-- The bytes the `ld.shared` of the scratch store (pc 2252) returns rebuild to a word that is
`.f32` data of four bytes. -/
  ld : ∀ {g k a bs}, X.get (g, k) = some ⟨2252, .rd a bs⟩ → g % L.block < 128 →
    ∃ v, rebuild 3 bs = .ok v ∧ Ref.Epilogue.D32 v

end PTX.Kernels.InklingRelDecode.Proof.Iface
end

public section

namespace PTX.Kernels.InklingRelDecode.Proof.Iface
open PTX

@[expose] def BaseRead (L : Launch) (X : Execution) : Prop :=
  ∀ {g k a bs}, X.get (g, k) = some ⟨13, .rd a bs⟩ →
    a.loc = ⟨.shared, g / L.block, L.sharedBase⟩ → a.size = 4 →
    bs = (PTX.V5.Core.b32 0).toBytes.map some

end PTX.Kernels.InklingRelDecode.Proof.Iface
end

public section

/-! # The words of the softmax's probability store

Values the value chain proves (exact values of the probabilities): an infinite or NaN
operand does not fault a floating instruction, so the store's words are numbers only through
the finiteness of the whole chain from the loaded scores. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Iface
open PTX

/-- **The probability store (pc 1009) writes pairs of bf16 numbers.** -/
@[expose] def PWords (X : Execution) : Prop :=
  ∀ {t sk a vals sh}, X.get (t, sk) = some ⟨1009, .tc (.st a vals sh)⟩ →
    ∀ v ∈ vals, ∃ x y : ℝ, v = .pair (.float .bf16 x) (.float .bf16 y)

end PTX.Kernels.InklingRelDecode.Proof.Iface
end

public section

/-! # The words of the softmax's rescale store

Values the value chain proves (exact values of the rescaled accumulator): an infinite or NaN
operand does not fault a floating instruction, so the store's words are numbers only through
the finiteness of the whole chain from the loaded scores. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Iface
open PTX

/-- **The rescale store (pc 2328) writes f32 numbers**: every word reads as a real number. -/
@[expose] def RescaleWords (X : Execution) : Prop :=
  ∀ {t sk a vals sh}, X.get (t, sk) = some ⟨2328, .tc (.st a vals sh)⟩ →
    ∀ v ∈ vals, ∃ r : ℝ, valFloat .f32 v = .ok r

end PTX.Kernels.InklingRelDecode.Proof.Iface
end

end

/-! ## Iface.MbarRows.Base -/

section

public section
namespace PTX.Kernels.InklingRelDecode.Proof.MbarRow
open PTX

@[expose] def loc (L : Launch) (g off : Nat) : Loc := ⟨.shared,g / L.block,L.sharedBase + off⟩
@[expose] def slot2 (n : Nat) : Fin 2 := ⟨n % 2, by omega⟩
@[expose] def slot3 (n : Nat) : Fin 3 := ⟨n % 3, by omega⟩
@[expose] def roundAt (X : Execution) (g k pc : Nat) := V5.pollRound pc ((X.tr g).take k)

@[expose] def Row (L : Launch) (X : Execution) (atPc : Nat → Nat → Prop)
    (use : Nat → Nat → Event → Loc → Prop) : Prop :=
  ∀ {g k e l}, g < L.threads → X.get (g,k) = some e → atPc g e.pc → RowCert.MbarOf e l →
    use g k e l

end PTX.Kernels.InklingRelDecode.Proof.MbarRow
end

public section
namespace PTX.Kernels.InklingRelDecode.Proof
namespace MbarRow
open PTX RowCert

@[expose] def PrologueAt (L : Launch) (g pc : Nat) : Prop :=
  g % L.block / 32 < 4 ∧ (27 ≤ pc ∧ pc < 574)

@[expose] def prologueSites : List RowCert.Site :=
  [⟨134, some (26, false), .init (.imm 1)⟩,
   ⟨138, some (27, false), .init (.imm 1)⟩,
   ⟨142, some (28, false), .init (.imm 1)⟩,
   ⟨146, some (29, false), .init (.imm 1)⟩,
   ⟨150, some (30, false), .init (.imm 1)⟩,
   ⟨154, some (31, false), .init (.imm 1)⟩,
   ⟨158, some (32, false), .init (.imm 1)⟩,
   ⟨162, some (33, false), .init (.imm 1)⟩,
   ⟨166, some (34, false), .init (.imm 1)⟩,
   ⟨170, some (35, false), .init (.imm 1)⟩,
   ⟨174, some (36, false), .init (.imm 1)⟩,
   ⟨178, some (37, false), .init (.imm 1)⟩,
   ⟨193, some (177, false), .arrive (.imm 65536)⟩,
   ⟨211, some (54, false), .issue .tile⟩,
   ⟨217, some (55, false), .issue .tile⟩,
   ⟨226, some (56, false), .issue .tile⟩,
   ⟨231, some (57, false), .issue .tile⟩,
   ⟨237, some (177, false), .arrive (.imm 65536)⟩,
   ⟨253, some (64, false), .issue .tile⟩,
   ⟨259, some (65, false), .issue .tile⟩,
   ⟨268, some (66, false), .issue .tile⟩,
   ⟨273, some (67, false), .issue .tile⟩,
   ⟨279, some (177, false), .arrive (.imm 65536)⟩,
   ⟨295, some (73, false), .issue .tile⟩,
   ⟨301, some (74, false), .issue .tile⟩,
   ⟨310, some (75, false), .issue .tile⟩,
   ⟨315, some (76, false), .issue .tile⟩]

theorem prologue_sites : regionOk kernel.code 27 574 prologueSites = true := by
  decide +kernel

@[expose] def initOffset (j : Fin 12) : Nat :=
  [213216,213248,213224,213256,213232,213264,213280,213296,213288,213304,213312,213328][j.val]!

@[expose] def preloadCopies (s : Fin 3) : List Nat :=
  [[211,217,226,231],[253,259,268,273],[295,301,310,315]][s.val]!

/-- The producer proves the register values selecting each object and parity
and the number of bytes of any tensor copy. The site check certifies the decoded operands. -/
inductive PrologueUse (L : Launch) (X : Execution) (g k : Nat) (e : Event) (l : Loc) : Prop where
  | init (j : Fin 12) (pc : e.pc = 134 + 4*j.val)
      (addr : l = loc L g (initOffset j)) (kind : e.kind = .mbInit l 1)
      (warp : g % L.block < 32)
      (elect : ∃ i inst, i < k ∧
        X.get (g,i) = some ⟨(if j.val = 0 then 130 else e.pc-3),
          .elect 4294967295 inst (laneOf L g)⟩)
      (first : ((X.tr g).take k).countP (fun a => a.pc == e.pc) = 0)
      (bar0 : ((X.tr g).take k).countP (Execution.isBarId 0) = 2)
      (bar1 : ((X.tr g).take k).countP (Execution.isBarId 1) = 0)
  | preloadArrive (s : Fin 3) (pc : e.pc = ([193,237,279] : List Nat)[s.val]!)
      (addr : l = loc L g (Iface.kvReady s)) (arr : Arrive e l 65536)
  | preloadCopy (s : Fin 3) (pc : e.pc ∈ preloadCopies s)
      (addr : l = loc L g (Iface.kvReady s)) (issue : Issue e l 8192)

end MbarRow

@[expose] def MbarRow.Prologue (Q : Params) (L : Launch) (X : Execution) : Prop :=
  Iface.KvPreload Q L X ∧ Row L X (PrologueAt L) (PrologueUse L X)

end PTX.Kernels.InklingRelDecode.Proof
end

end

/-! ## Iface.MbarRows -/

section

public section
namespace PTX.Kernels.InklingRelDecode.Proof
namespace MbarRow
open PTX RowCert

@[expose] def DispatchAt (L : Launch) (g pc : Nat) : Prop :=
  4 ≤ g % L.block / 32 ∧ ((2333 ≤ pc ∧ pc < 2344) ∨
    (2557 ≤ pc ∧ pc < 2560) ∨ (2853 ≤ pc ∧ pc < 2856))

@[expose] def dispatchSites : List RowCert.Site :=
  []

theorem dispatch_sites : regionOk kernel.code 2333 2344 dispatchSites = true := by
  decide +kernel

theorem dispatch_sites_1 : regionOk kernel.code 2557 2560 [] = true := by
  decide +kernel

theorem dispatch_sites_2 : regionOk kernel.code 2853 2856 [] = true := by
  decide +kernel

/-- No instruction in these regions can name an mbarrier. -/
inductive DispatchUse (L : Launch) (X : Execution) (g k : Nat) (e : Event) (l : Loc) : Prop where


end MbarRow

@[expose] def MbarRow.Dispatch (_Q : Params) (L : Launch) (X : Execution) : Prop :=
  Row L X (DispatchAt L) (DispatchUse L X)

end PTX.Kernels.InklingRelDecode.Proof
end

public section
namespace PTX.Kernels.InklingRelDecode.Proof
namespace MbarRow
open PTX RowCert

@[expose] def EpilogueAt (L : Launch) (g pc : Nat) : Prop :=
  g % L.block / 32 < 4 ∧ ((2565 ≤ pc ∧ pc < 2853) ∨ (2855 ≤ pc ∧ pc < 2856))

@[expose] def epilogueSites : List RowCert.Site :=
  [⟨2565, none, .wait (.reg 1760)⟩]

theorem epilogue_sites : regionOk kernel.code 2565 2853 epilogueSites = true := by
  decide +kernel

theorem epilogue_sites_1 : regionOk kernel.code 2855 2856 [] = true := by
  decide +kernel

/-- The producer proves the register values selecting each object and parity
and the number of bytes of any tensor copy. The site check certifies the decoded operands. -/
inductive EpilogueUse (L : Launch) (X : Execution) (g k : Nat) (e : Event) (l : Loc) : Prop where
  | finalWait (pc : e.pc = 2565) (addr : l = loc L g Iface.oFinal) (wait : Wait e l 0)

end MbarRow

@[expose] def MbarRow.Epilogue (_Q : Params) (L : Launch) (X : Execution) : Prop :=
  Row L X (EpilogueAt L) (EpilogueUse L X)

end PTX.Kernels.InklingRelDecode.Proof
end

public section
namespace PTX.Kernels.InklingRelDecode.Proof
namespace MbarRow
open PTX RowCert

@[expose] def LoaderAt (L : Launch) (g pc : Nat) : Prop :=
  g % L.block / 32 = 6 ∧ (2344 ≤ pc ∧ pc < 2422)

@[expose] def loaderSites : List RowCert.Site :=
  [⟨2374, none, .wait (.reg 579)⟩,
   ⟨2378, some (20, false), .arrive (.imm 65536)⟩,
   ⟨2389, some (21, false), .issue .tile⟩,
   ⟨2391, some (21, false), .issue .tile⟩,
   ⟨2394, some (22, false), .issue .tile⟩,
   ⟨2396, some (22, false), .issue .tile⟩,
   ⟨2404, some (23, false), .issue .tile⟩,
   ⟨2406, some (23, false), .issue .tile⟩,
   ⟨2410, some (24, false), .issue .tile⟩,
   ⟨2412, some (24, false), .issue .tile⟩]

theorem loader_sites : regionOk kernel.code 2344 2422 loaderSites = true := by
  decide +kernel

@[expose] def loaderRound (Q : Params) (L : Launch) (X : Execution) (g k : Nat) :=
  Iface.preloadCount Q L (g / L.block) + roundAt X g k 2374

/-- The producer proves the register values selecting each object and parity
and the number of bytes of any tensor copy. The site check certifies the decoded operands. -/
inductive LoaderUse (Q : Params) (L : Launch) (X : Execution)
    (g k : Nat) (e : Event) (l : Loc) : Prop where
  | emptyWait (pc : e.pc = 2374)
      (addr : l = loc L g (Iface.kvEmpty (slot3 (loaderRound Q L X g k))))
      (wait : Wait e l (1 - loaderRound Q L X g k / 3 % 2))
  | readyArrive (pc : e.pc = 2378) (positive : 0 < roundAt X g k 2374)
      (addr : l = loc L g (Iface.kvReady (slot3 (loaderRound Q L X g k - 1))))
      (arr : Arrive e l 65536)
  | readyCopy (pc : e.pc ∈ [2389,2391,2394,2396,2404,2406,2410,2412])
      (positive : 0 < roundAt X g k 2374)
      (addr : l = loc L g (Iface.kvReady (slot3 (loaderRound Q L X g k - 1))))
      (issue : Issue e l 8192)

end MbarRow

@[expose] def MbarRow.Loader (Q : Params) (L : Launch) (X : Execution) : Prop :=
  Row L X (LoaderAt L) (LoaderUse Q L X)

end PTX.Kernels.InklingRelDecode.Proof
end

public section
namespace PTX.Kernels.InklingRelDecode.Proof
namespace MbarRow
open PTX RowCert

@[expose] def MmaAt (L : Launch) (g pc : Nat) : Prop :=
  g % L.block / 32 = 7 ∧ (2422 ≤ pc ∧ pc < 2557)

@[expose] def mmaSites : List RowCert.Site :=
  [⟨2462, none, .wait (.reg 545)⟩,
   ⟨2499, some (10, false), .commit⟩,
   ⟨2510, none, .wait (.reg 558)⟩,
   ⟨2546, some (15, false), .commit⟩,
   ⟨2548, some (15, false), .commit⟩,
   ⟨2553, some (18, false), .commit⟩]

theorem mma_sites : regionOk kernel.code 2422 2557 mmaSites = true := by
  decide +kernel

/-- The producer proves the register values selecting each object and parity
and the number of bytes of any tensor copy. The site check certifies the decoded operands. -/
inductive MmaUse (L : Launch) (X : Execution) (g k : Nat) (e : Event) (l : Loc) : Prop where
  | readyWait (pc : e.pc = 2462) (addr : l = loc L g (Iface.kvReady (slot3 (roundAt X g k 2462))))
      (wait : Wait e l (roundAt X g k 2462 / 3 % 2))
  | pWait (pc : e.pc = 2510) (addr : l = loc L g (Iface.pReady (slot2 (roundAt X g k 2510))))
      (wait : Wait e l (roundAt X g k 2510 / 2 % 2))
  | sCommit (pc : e.pc = 2499) (addr : l = loc L g (Iface.sReady (slot2 (roundAt X g k 2462 - 1))))
      (commit : Commit e l)
  | emptyCommit (pc : e.pc = 2546)
      (addr : l = loc L g (Iface.kvEmpty (slot3 (roundAt X g k 2510 - 1))))
      (commit : Commit e l)
  | doneCommit (pc : e.pc = 2548) (addr : l = loc L g Iface.oDone) (commit : Commit e l)
  | finalCommit (pc : e.pc = 2553) (addr : l = loc L g Iface.oFinal) (commit : Commit e l)

end MbarRow

@[expose] def MbarRow.Mma (_Q : Params) (L : Launch) (X : Execution) : Prop :=
  Row L X (MmaAt L) (MmaUse L X)

end PTX.Kernels.InklingRelDecode.Proof
end

public section
namespace PTX.Kernels.InklingRelDecode.Proof
namespace MbarRow
open PTX RowCert

@[expose] def SoftmaxAt (L : Launch) (g pc : Nat) : Prop :=
  g % L.block / 32 < 4 ∧ ((574 ≤ pc ∧ pc < 2331) ∨ (2560 ≤ pc ∧ pc < 2565))

@[expose] def softmaxSites : List RowCert.Site :=
  [⟨1013, some (177, false), .arrive (.imm 0)⟩,
   ⟨1257, none, .wait (.reg 875)⟩,
   ⟨2239, none, .wait (.reg 1532)⟩]

theorem softmax_sites : regionOk kernel.code 574 2331 softmaxSites = true := by
  decide +kernel

theorem softmax_sites_1 : regionOk kernel.code 2560 2565 [] = true := by
  decide +kernel

/-- The producer proves the register values selecting each object and parity
and the number of bytes of any tensor copy. The site check certifies the decoded operands. -/
inductive SoftmaxUse (L : Launch) (X : Execution) (g k : Nat) (e : Event) (l : Loc) : Prop where
  | pArrive (pc : e.pc = 1013) (lead : g % L.block = 0)
      (addr : l = loc L g (Iface.pReady (slot2 (((X.tr g).take k).countP (fun a => a.pc == 1013)))))
      (arr : Arrive e l 0)
  | sWait (pc : e.pc = 1257) (addr : l = loc L g (Iface.sReady (slot2 (roundAt X g k 1257))))
      (wait : Wait e l (roundAt X g k 1257 / 2 % 2))
  | oWait (pc : e.pc = 2239) (addr : l = loc L g Iface.oDone)
      (wait : Wait e l (roundAt X g k 2239 % 2))

end MbarRow

@[expose] def MbarRow.Softmax (_Q : Params) (L : Launch) (X : Execution) : Prop :=
  Row L X (SoftmaxAt L) (SoftmaxUse L X)

end PTX.Kernels.InklingRelDecode.Proof
end

public section
namespace PTX.Kernels.InklingRelDecode.Proof
namespace MbarRow
open PTX RowCert

@[expose] def StartupAt (_L : Launch) (_g pc : Nat) : Prop :=
  (pc < 27 ∨ (2331 ≤ pc ∧ pc < 2333))

@[expose] def startupSites : List RowCert.Site :=
  []

theorem startup_sites : regionOk kernel.code 0 27 startupSites = true := by
  decide +kernel

theorem startup_sites_1 : regionOk kernel.code 2331 2333 [] = true := by
  decide +kernel

/-- No instruction in these regions can name an mbarrier. -/
inductive StartupUse (L : Launch) (X : Execution) (g k : Nat) (e : Event) (l : Loc) : Prop where


end MbarRow

@[expose] def MbarRow.Startup (_Q : Params) (L : Launch) (X : Execution) : Prop :=
  Row L X (StartupAt L) (StartupUse L X)

end PTX.Kernels.InklingRelDecode.Proof
end

public section
namespace PTX.Kernels.InklingRelDecode.Proof
open PTX MbarRow

/-- Every launched lane naming a barrier meets the warp and PC conditions of its role. -/
@[expose] def MbarRow.Place (_Q : Params) (L : Launch) (X : Execution) : Prop :=
  ∀ {g k e l}, g < L.threads → X.get (g,k) = some e → RowCert.MbarOf e l →
    StartupAt L g e.pc ∨
    PrologueAt L g e.pc ∨
    SoftmaxAt L g e.pc ∨
    EpilogueAt L g e.pc ∨
    DispatchAt L g e.pc ∨
    LoaderAt L g e.pc ∨
    MmaAt L g e.pc

end PTX.Kernels.InklingRelDecode.Proof
end

end

/-! ## Iface.Contracts -/

section

public section

/-! # Interface site tables and entry tags

Re-exports the state-free contracts from `Proof/Contracts.lean` alongside the register-tag
entry environment and site-offset tables shared with the protocol and top layers. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Iface
open PTX PTX.V5.Cert

/-- The tags at the entry of the softmax (program counter 574). -/
@[expose] def entryEnv : List (Nat × VTag) :=
  [(Ref.Startup.regP3, .pred), (Ref.Prologue.regArrG, .pred),
    (Ref.Prologue.regZero16, .bits 16), (Ref.Startup.regTid, .bits 32),
    (Ref.Startup.regTmem, .bits 32), (Ref.Startup.regWarp, .bits 32),
    (Ref.Prologue.regX, .bits 32), (Ref.Prologue.regLen, .bits 32),
    (Ref.Prologue.regPrior, .bits 32), (Ref.Prologue.regNbias, .bits 32),
    (Ref.Prologue.regPast7, .bits 32), (Ref.Prologue.regBiasOff, .bits 32),
    (Ref.Prologue.regNum, .bits 32), (Ref.Prologue.regLimit, .bits 32),
    (Ref.Prologue.regHead6, .bits 32), (Ref.Startup.regScale, .bits 32),
    (Ref.Startup.regStrideRel, .bits 32), (Ref.Startup.regSplits, .bits 32),
    (Ref.Prologue.regTokens, .bits 32), (Ref.Prologue.regFirst, .bits 32),
    (Ref.Prologue.regSplit128, .bits 32), (Ref.Startup.regRel, .bits 64),
    (Ref.Prologue.regOut, .bits 64), (Ref.Prologue.regLse, .bits 64)]

/-- The twelve preload copy sites: four per ring slot, in issue order. -/
abbrev preloadSites : List Nat := [211,217,226,231,253,259,268,273,295,301,310,315]

/-- The byte offset of each preload copy's 8192-byte box from `sharedBase + 16384 * half`: slot
`32768 * b`, the V tile (`98304`) for odd sites, and `8192` for the second pair. -/
@[expose] def preloadOff (pc : Nat) : Nat :=
  [0,98304,8192,106496,32768,131072,40960,139264,65536,163840,73728,172032][preloadSites.idxOf pc]!

/-- Two preload boxes, each of a site and a half tile, that overlap are those of one site and
one half. -/
theorem preloadOff_apart {pc pc' : Nat} {h h' : Nat} (hp : pc ∈ preloadSites)
    (hp' : pc' ∈ preloadSites) (hh : h < 2) (hh' : h' < 2)
    (lo : 16384*h + preloadOff pc < 16384*h' + preloadOff pc' + 8192)
    (hi : 16384*h' + preloadOff pc' < 16384*h + preloadOff pc + 8192) : pc = pc' ∧ h = h' := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp hp'
  have hh2 : h = 0 ∨ h = 1 := by omega
  have hh2' : h' = 0 ∨ h' = 1 := by omega
  rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
  rcases hp' with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
  rcases hh2 with rfl|rfl <;> rcases hh2' with rfl|rfl <;>
  first | exact ⟨rfl,rfl⟩ | (exfalso; revert lo hi; decide)

/-- The eight tensor-load sites of the loader's iteration, in issue order. -/
abbrev copyPcs : List Nat := [2389,2391,2394,2396,2404,2406,2410,2412]

/-- The place of a loader copy site among the eight copies of an iteration. -/
@[expose] def copyIndex (pc : Nat) : Nat := copyPcs.idxOf pc

theorem copyIndex_lt {pc : Nat} (h : pc ∈ copyPcs) : copyIndex pc < 8 := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

theorem copyIndex_inj {pc pc' : Nat} (h : pc ∈ copyPcs) (h' : pc' ∈ copyPcs)
    (eq : copyIndex pc = copyIndex pc') : pc = pc' := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h h'
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
  rcases h' with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | rfl | exact absurd eq (by decide)

/-- The byte offset of each copy's 8192-byte box from `sharedBase + 32768 * slot`. -/
@[expose]
def copyOff (pc : Nat) : Nat := [0,16384,98304,114688,8192,24576,106496,122880][copyIndex pc]!

theorem copyOff_apart {pc pc' : Nat} (h : pc ∈ copyPcs) (h' : pc' ∈ copyPcs) (ne : pc ≠ pc') :
    copyOff pc + 8192 ≤ copyOff pc' ∨ copyOff pc' + 8192 ≤ copyOff pc := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h h'
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
  rcases h' with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact absurd rfl ne | decide

/-- The elected PV issuer reaches its final notification in a complete execution. -/
@[expose] def CommitAfterPV (L : Launch) (X : Execution) : Prop :=
  Complete L X → ∀ {g k pc sp}, X.get (g,k) = some ⟨pc,.tc (.commit sp)⟩ →
    pc = 2546 ∨ pc = 2548 → ∃ j > k, ∃ sp', X.get (g,j) = some ⟨2553,.tc (.commit sp')⟩

end PTX.Kernels.InklingRelDecode.Proof.Iface

end
end
