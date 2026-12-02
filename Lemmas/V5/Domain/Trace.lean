-- SPDX-License-Identifier: Apache-2.0
module

public import Core.Assembly.PollShape
public import Core.Async.BulkExecution
public import Lemmas.Hw.Clc.ClcCompleteConsistentReadFrame
public import Lemmas.Exec.Execution.EventFrame
public import Lemmas.Exec.Execution.EventFrameBase
public import Lemmas.Exec.Execution.EventFrameSource
public import Lemmas.Hw.Isa.Tmpl
public import Lemmas.V5.Core.Exec
public import Lemmas.V5.Core.Tmpl
public import Lemmas.V5.Core.Values
public import Lemmas.V5.Domain.Ops
public import Lemmas.V5.Frame
public import Lemmas.V5.Machine
public import Lemmas.V5.NotEvent

@[expose] public section

/-! # V5 PTX Domain Trace & Protocol Helpers (`PTX.V5.Domain`)

Clean, deduplicated, zero-`Lemmas/Flow` trace/protocol helpers over `PTX.V5.SiteMachine` /
`PTX.V5.Frame` / `Core`:
- `Events`: mbarrier/commit/issue/CLC event predicates & `fires_wait_at` / `fires_arrive_at` /
  `fires_tcCommit_at`.
- `Fire`: per-instruction template class (`OpEv`, `OpTmpl`, `eventTmpl_opTmpl`,
  `eventTmpl_alloc_sub`).
- `OpPcs` & `OpPcsFast`: one-pass static instruction-position checkers.
- `RunInv`: `SiteMachine.run_inv` prefix induction and `quiet` non-object event invariance.
- `Retry`: `mbarWait_tmpl` and `run_last_not_wait`.
- `RoundTrip`: 128-bit `unpack`/`pack` CLC response round-trip (`roundTrip128`, `response_step`,
  `responseOf`).
- `BulkCount`: bulk-group commit counting (`members`, `observes_of_commits`).
- `GateCount`: gate-poll / act counting relations (`GateView`, `GateRel`, `LowRel`, `MarkRel`).
- `WaitLoopPcs` & `PollFacts`: canonical spin-loop checkers, no-release-write proofs over
  `V5.Frame`, and warp-uniform / ordered poll combinators (`PollObjUniform`, `Leads`,
  `PollOrdered`). -/

namespace PTX.V5.Domain

open PTX PTX.V5 PTX.V5.Core

noncomputable section

/-! ## 1. Events -/

/-- A symbolic shared pointer register read as a shared address. -/
theorem readSharedAddress_ptr {L : Launch} {g w : Nat} {gen cl : Bool} {t : TState} {r : Nat}
    {cta : Nat} {off : BitVec 64}
    (hr : t.regs r = some (.ptr w gen (.shared (g / L.block) cta) off))
    (hw : w = 32 ∨ w = 64) (hg : g < L.threads) (hcta : cta < L.grid)
    (hcl : L.clusterOfCta cta = L.clusterOfCta (g / L.block))
    (hc : cl = true ∨ cta = g / L.block) (hgc : gen = true ∨ cl = true)
    (hoff : off.toNat < 2 ^ 32) :
    readSharedAddress L g t w gen cl (.reg r) = .ok ⟨.shared, cta, off.toNat⟩ := by
  have h32 : off.toNat < 4294967296 := hoff
  simp [readSharedAddress, readValue, readReg, hr, hw, hg, hcta, hcl, hc, hgc, h32, bind,
    Except.bind, pure, Except.pure]

/-- An mbarrier of the cluster, addressed by a 32-bit shared pointer register. -/
theorem mbarClusterLoc_ptr {L : Launch} {g : Nat} {t : TState} {base : Nat} {cta a : Nat}
    (hr : t.regs base = some (.ptr 32 false (.shared (g / L.block) cta) (BitVec.ofNat 64 a)))
    (hg : g < L.threads) (hcta : cta < L.grid)
    (hcl : L.clusterOfCta cta = L.clusterOfCta (g / L.block)) (ha : a < 2 ^ 32)
    (h8 : a % 8 = 0) :
    mbarClusterLoc L g t base 0 = .ok ⟨.shared, cta, a⟩ := by
  have h64 : a < 18446744073709551616 := by omega
  have h32 : a < 4294967296 := ha
  have hoff : (BitVec.ofNat 64 a).toNat < 2 ^ 32 := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h64]; exact ha
  have hl := readSharedAddress_ptr (gen := false) (cl := true) hr (.inl rfl) hg hcta hcl
    (.inl rfl) (.inr rfl) hoff
  simp [mbarClusterLoc, sharedEffAddr, readReg, hr, hl, truncBits, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt h64, Nat.mod_eq_of_lt h32, h8, bind, Except.bind, pure, Except.pure]

/-- A poll names the object and parity its operands evaluate to. -/
theorem fires_wait_at {A : List Assumption} {L : Launch} {g : Nat} {t : TState}
    {p base : Nat} {off : Int} {par : Opnd} {acq : Bool} {sc : MbarScope} {pc : Nat}
    {e : Event} {o : Option TState} {m : Loc} {q : BitVec 64}
    (hm : mbarLoc L g t base off = .ok m) (hq : readBits L g t 32 par = .ok q)
    (hf : Fires pc (eventTmpl A L g t (.mbarWait p base off par acq sc)) e o) :
    ∃ ok acq' sc', e = ⟨pc, .wait m (q.toNat % 2) ok acq' sc'⟩ ∧
      ∀ u, o = some u → u = next (setReg t p (.pred ok)) := by
  simp only [eventTmpl, tmaTmpl, hm, hq, bind, Except.bind, pure, Except.pure, ofExec] at hf
  cases acq <;> cases sc <;> simp only [widenMbarScope] at hf <;> split_ifs at hf <;>
  · obtain ⟨ok, rfl, hu⟩ := hf
    exact ⟨ok, _, _, rfl, fun u h => by subst h; simpa using Option.some.inj hu⟩

/-- The template of a poll whose object and parity evaluate. -/
theorem eventTmpl_mbarWait_next {A : List Assumption} {L : Launch} {g : Nat} {t : TState}
    {p base : Nat} {off : Int} {par : Opnd} {acq : Bool} {sc : MbarScope} {m : Loc}
    {q : BitVec 64} (hm : mbarLoc L g t base off = .ok m) (hq : readBits L g t 32 par = .ok q) :
    ∃ sc', eventTmpl A L g t (.mbarWait p base off par acq sc) =
      .wait m (q.toNat % 2) (fun ok => next (setReg t p (.pred ok))) acq sc' := by
  simp only [eventTmpl, tmaTmpl, hm, hq, bind, Except.bind, pure, Except.pure, ofExec]
  cases acq <;> cases sc <;> simp only [widenMbarScope] <;> split_ifs <;> exact ⟨_, rfl⟩

/-- A fired poll names its object and parity and sets its predicate to the outcome. -/
theorem fires_wait_at_succ {A : List Assumption} {L : Launch} {g : Nat} {t u : TState}
    {p base : Nat} {off : Int} {par : Opnd} {acq : Bool} {sc : MbarScope} {m : Loc}
    {q : BitVec 64} {pc : Nat} {e : Event}
    (hm : mbarLoc L g t base off = .ok m) (hq : readBits L g t 32 par = .ok q)
    (hf : Fires pc (eventTmpl A L g t (.mbarWait p base off par acq sc)) e (some u)) :
    ∃ ok acq' sc', e = ⟨pc, .wait m (q.toNat % 2) ok acq' sc'⟩ ∧
      u = next (setReg t p (.pred ok)) := by
  obtain ⟨sc', h⟩ := eventTmpl_mbarWait_next (A := A) hm hq
  rw [h] at hf
  obtain ⟨ok, rfl, hu⟩ := hf
  exact ⟨ok, acq, sc', rfl, Option.some.inj hu⟩

/-- A fired poll template sets the poll's predicate to the outcome. -/
theorem fires_wait_next {t u : TState} {m : Loc} {q p : Nat} {acq : Bool}
    {sc : MbarScope} {pc : Nat} {e : Event}
    (hf : Fires pc (.wait m q (fun ok => next (setReg t p (.pred ok))) acq sc) e (some u)) :
    ∃ ok, e = ⟨pc, .wait m q ok acq sc⟩ ∧ u = next (setReg t p (.pred ok)) := by
  obtain ⟨ok, rfl, hu⟩ := hf
  exact ⟨ok, rfl, Option.some.inj hu⟩

/-- An arrival names the object, byte count and arrival count its operands evaluate to. -/
theorem fires_arrive_at {A : List Assumption} {L : Launch} {g : Nat} {t : TState}
    {base : Nat} {off : Int} {tx count : Opnd} {cluster rel : Bool} {sc : MbarScope}
    {pc : Nat} {e : Event} {o : Option TState} {m : Loc} {bytes n : BitVec 64}
    (hm : (if cluster then mbarClusterLoc L g t base off else mbarLoc L g t base off) = .ok m)
    (hb : readBits L g t 32 tx = .ok bytes) (hn : readBits L g t 32 count = .ok n)
    (hf : Fires pc (eventTmpl A L g t (.mbarArrive base off tx count cluster rel sc)) e o) :
    ∃ rel' sc', e = ⟨pc, .arrive m bytes.toNat n.toNat rel' sc'⟩ ∧
      ∀ u, o = some u → u = next t := by
  cases cluster <;> simp only [Bool.false_eq_true, ↓reduceIte] at hm <;>
    simp only [eventTmpl, tmaTmpl, Bool.false_eq_true, ↓reduceIte, hm, hb, hn, bind,
      Except.bind, pure, Except.pure, ofExec] at hf <;>
  cases rel <;> cases sc <;> simp only [widenMbarScope] at hf <;> split_ifs at hf <;>
  · obtain ⟨rfl, hu⟩ := hf
    exact ⟨_, _, rfl, fun u h => by subst h; exact Option.some.inj hu⟩

/-- A fired arrival without a state destination continues at the next instruction. -/
theorem fires_arrive_next {A : List Assumption} {L : Launch} {g : Nat} {t : TState}
    {base : Nat} {off : Int} {tx count : Opnd} {cluster rel : Bool} {sc : MbarScope}
    {pc : Nat} {e : Event} {o : Option TState} {m : Loc} {bytes n : BitVec 64}
    (hm : (if cluster then mbarClusterLoc L g t base off else mbarLoc L g t base off) = .ok m)
    (hb : readBits L g t 32 tx = .ok bytes) (hn : readBits L g t 32 count = .ok n)
    (hf : Fires pc (eventTmpl A L g t (.mbarArrive base off tx count cluster rel sc none)) e o) :
    ∃ rel' sc', e = ⟨pc, .arrive m bytes.toNat n.toNat rel' sc'⟩ ∧ o = some (PTX.next t) := by
  cases cluster <;> simp only [Bool.false_eq_true, ↓reduceIte] at hm <;>
    simp only [eventTmpl, tmaTmpl, Bool.false_eq_true, ↓reduceIte, hm, hb, hn, bind,
      Except.bind, pure, Except.pure, ofExec] at hf <;>
  cases rel <;> cases sc <;> simp only [widenMbarScope] at hf <;> split_ifs at hf <;>
  exact ⟨_, _, hf.1, hf.2⟩

/-- A Tensor Core commit names the commit specification its operands resolve to. -/
theorem fires_tcCommit_at {A : List Assumption} {L : Launch} {g : Nat} {t : TState}
    {group : CtaGroup} {base : Nat} {off : Int} {mk : Opnd} {pc : Nat} {e : Event}
    {o : Option TState} {m : Loc} {k : BitVec 64} {s : TcCommit.Spec} (hg : g < L.threads)
    (hm : mbarClusterLoc L g t base off = .ok m) (hk : readBits L g t 16 mk = .ok k)
    (hs : TcCommit.resolve L group (g / L.block) m (BitVec.ofNat 16 k.toNat) = some s)
    (hf : Fires pc (eventTmpl A L g t (.tcCommit group base off (some mk))) e o) :
    e = ⟨pc, .tc (.commit s)⟩ ∧ ∀ u, o = some u → u = next t := by
  simp only [eventTmpl, tcCommitTmpl, hg, ↓reduceIte, hm, hk, hs, bind,
    Except.bind, pure, Except.pure, ofExec] at hf
  obtain ⟨rfl, hu⟩ := hf
  exact ⟨rfl, fun u h => by subst h; exact Option.some.inj hu⟩

/-- Whether event `e` is a Tensor Core commit on barrier `m`. -/
def commitsTo (m : Loc) (e : Event) : Bool := match e.kind with
  | .tc (.commit sp) => decide (sp.mbar = m)
  | _ => false

theorem commitsTo_of_kind {m : Loc} {e : Event} {sp : TcCommit.Spec}
    (hk : e.kind = .tc (.commit sp)) : commitsTo m e = decide (sp.mbar = m) := by
  simp [commitsTo, hk]

/-- Whether event `e` is a tensor copy issue on barrier `m`. -/
def issuesTo (m : Loc) (e : Event) : Bool := match e.kind with
  | .tensorIssue _ s => decide (s.mbar = m)
  | _ => false

theorem issuesTo_tensorIssue {m : Loc} {pc a : Nat} {s : TensorCopy.Spec} :
    issuesTo m ⟨pc, .tensorIssue a s⟩ = decide (s.mbar = m) := rfl

/-- Whether event `e` is a cancellation request completing on barrier `m`. -/
def clcIssuesTo (m : Loc) (e : Event) : Bool := match e.kind with
  | .clcIssue sp _ => decide (sp.mbar = m)
  | _ => false

theorem clcIssues_snoc (m : Loc) (es : List Event) (e : Event) :
    (es ++ [e]).countP (clcIssuesTo m) =
      es.countP (clcIssuesTo m) + if clcIssuesTo m e then 1 else 0 := by
  simp only [List.countP_append, List.countP_singleton]

/-- A successful poll is a successful wait on its object. -/
theorem okPoll_wait_form {m : Loc} {e : Event} (h : okPoll m e = true) :
    ∃ p acq sc, e.kind = .wait m p true acq sc := by
  obtain ⟨pc, kind⟩ := e
  cases kind
  case wait target p ok acq sc =>
    cases ok
    · simp [okPoll, sourceWaitSuccess] at h
    · simp only [okPoll, sourceWaitSuccess, decide_eq_true_eq] at h
      subst h; exact ⟨p, acq, sc, rfl⟩
  all_goals simp [okPoll, sourceWaitSuccess] at h

/-- An arrival on an object is an arrival event on it. -/
theorem arrivesOn_form {m : Loc} {e : Event} (h : arrivesOn m e = true) :
    ∃ tx c rel sc, e.kind = .arrive m tx c rel sc := by
  obtain ⟨pc, kind⟩ := e
  cases kind
  case arrive target tx c rel sc =>
    simp only [arrivesOn, sourceArrive, decide_eq_true_eq] at h
    subst h; exact ⟨tx, c, rel, sc, rfl⟩
  all_goals simp [arrivesOn, sourceArrive] at h

/-! ## 2. Fire (`OpEv`, `OpTmpl`) -/

/-- A cancellation request of thread `g`: its response and mbarrier are in its own CTA's shared
memory, and its targets are its cluster's CTAs (multicast) or its own CTA. -/
def CancelSpec (L : Launch) (g : Nat) (s : Clc.Spec) (ts : List Nat) : Prop :=
  s.response.space = .shared ∧ s.response.cta = g / L.block ∧ s.mbar.space = .shared ∧
    s.mbar.cta = g / L.block ∧
    ts = if s.multicast then
      (List.range L.grid).filter (fun c => L.clusterOfCta c == L.clusterOfCta (g / L.block))
    else [g / L.block]

/-- The events an event instruction of thread `g` fires, apart from undefined behaviour. -/
def OpEv (L : Launch) (g : Nat) : Op → Tmpl → Prop
  | .ret, m | .exit, m => m = .exit
  | .mem a, m => match a.kind, a.sem, a.nc with
    | .load, .weak, false => ∃ r k, m = .read r k ∧ r.acquire = false
    | .load, .acquire, false => ∃ r k, m = .read r k
    | .store, .weak, _ => ∃ r bs t, m = .write r bs t ∧ r.release = false
    | _, _, _ => True
  | .fence (.proxy k o _), m => ∃ t, m = .fenceProxy k (o.map (·.2)) t
  | .fenceMbarInit, m => ∃ t, m = .fenceMbarInit t
  | .mbarInit .., m => ∃ l c t, m = .mbInit l c t
  | .mbarInval .., m => ∃ l t, m = .mbInval l t
  | .mbarArrive .., m => ∃ l tx t c r s, m = .arrive l tx t c r s
  | .mbarWait .., m => ∃ l p k a s, m = .wait l p k a s
  | .clcQuery .., m => ∃ q r t, m = .clcQuery q r t
  | .clcTryCancel .., m => ∃ s ts t, m = .clcIssue s ts t ∧ CancelSpec L g s ts
  | .bulkCommit, m => ∃ t, m = .bulkCommit t
  | .bulkWait .., m => ∃ md n t, m = .bulkWait md n t
  | .cpTensor .., m => ∃ a s t, m = .tensorIssue a s t
  | .cpTensorStore .., m => ∃ a s t, m = .tensorStore a s t
  | .tcCommit .., m => ∃ s t, m = .tc (.commit s) t
  | .tcMma .., m => ∃ d s acc ms t, m = .tc (.mma d s acc ms) t
  | .tcLd .., m => (∃ a n sh k, m = .tcLd a n sh k) ∨ ∃ t, m = .tc .waitLd t
  | .tcWaitLd, m => ∃ t, m = .tc .waitLd t
  | .tcAlloc .., m =>
    (∃ grp dst n t, m = .tc (.resource grp (some dst) (.alloc n)) t) ∨
      ∃ dst t, m = .tcAllocStore dst t
  | .tcDealloc .., m | .tcRelinquish .., m =>
    ∃ grp act t, m = .tc (.resource grp none act) t ∧ ∀ n, act ≠ .alloc n
  | .cluster op, m => ∃ t, m = .cluster op t
  | .barSync .., m | .barSyncN .., m => ∃ id t c, m = .bar id t c .sync
  | .barArrive .., m => ∃ id t c, m = .bar id t c .arrive
  | .setMaxReg .., m => ∃ inc n t, m = .setMaxReg inc n t
  | .warp w, m => match w.kind with
    | .barWarp => ∃ mask t, m = .warpBar mask t
    | .elect => ∃ mask k, m = .elect mask k
    | .shfl _ => ∃ md a b c k, m = .shfl md a b c k
    | .vote .ballot _ => ∃ mask a k, m = .vote mask a k
    | _ => True
  | _, _ => True

/-- The template of an event instruction: its undefined behaviour or an event of its class. -/
def OpTmpl (L : Launch) (g : Nat) (op : Op) (m : Tmpl) : Prop := (∃ f, m = .ub f) ∨ OpEv L g op m

theorem bind_elemAcc {r : Exec Loc} {n c j : Nat} {a : Acc}
    (h : (r >>= fun loc => elemAcc loc n c j) = .ok a) : a.release = false ∧ a.acquire = false := by
  cases r with
  | error f => cases h
  | ok loc =>
    change elemAcc loc n c j = .ok a at h
    unfold elemAcc at h; split_ifs at h; cases h; exact ⟨rfl, rfl⟩

theorem ofExec_opTmpl {L : Launch} {g : Nat} {op : Op} {r : Exec Tmpl}
    (h : PTX.EventFrame.AllOk (OpTmpl L g op) r) : OpTmpl L g op (ofExec r) := by
  cases r with
  | error f => exact .inl ⟨f, rfl⟩
  | ok m => exact h

theorem opEv_scope {L : Launch} {g : Nat} {op : Op} {m m' : Tmpl}
    (hm : (∃ l tx t c sc sc', m = .arrive l tx t c true sc ∧ m' = .arrive l tx t c true sc') ∨
      ∃ l p k sc sc', m = .wait l p k true sc ∧ m' = .wait l p k true sc')
    (h : OpEv L g op m) : OpEv L g op m' := by
  rcases hm with ⟨l, tx, t, c, sc, sc', rfl, rfl⟩ | ⟨l, p, k, sc, sc', rfl, rfl⟩ <;>
    cases op <;> (try cases ‹Bool›) <;> simp only [OpEv] at h ⊢ <;> (try split at h) <;>
    first | trivial | exact ⟨_, _, _, _, _, _, rfl⟩ | exact ⟨_, _, _, _, _, rfl⟩ | simp at h

theorem widen_opTmpl {A : List Assumption} {L : Launch} {g : Nat} {op : Op} {site : Nat} {m : Tmpl}
    (h : OpTmpl L g op m) : OpTmpl L g op (widenMbarScope A site m) := by
  unfold widenMbarScope
  split
  · split
    · rcases h with ⟨f, hf⟩ | h
      · cases hf
      · exact .inr (opEv_scope (.inl ⟨_, _, _, _, _, _, rfl, rfl⟩) h)
    · rcases h with ⟨f, hf⟩ | h
      · cases hf
      · exact .inr (opEv_scope (.inr ⟨_, _, _, _, _, rfl, rfl⟩) h)
    · exact h
  · exact h

theorem effAddr_shared {L : Launch} {g : Nat} {t : TState} {base : Nat} {off : Int} {loc : Loc}
    (h : effAddr L g t .shared base off = .ok loc) :
    loc.space = .shared ∧ loc.cta = g / L.block :=
  sharedEffAddr_local h

theorem loadTmpl_opEv {A : List Assumption} {L : Launch} {g : Nat} {t : TState} {sp : Space}
    {w : Nat} {ds : List Nat} {base : Nat} {off : Int} :
    (∃ f, loadTmpl A L g t sp false w ds base off = .ub f) ∨
      ∃ r k, loadTmpl A L g t sp false w ds base off = .read r k ∧ r.acquire = false := by
  unfold loadTmpl
  split
  · exact .inl ⟨_, rfl⟩
  · exact .inr ⟨_, _, rfl, (bind_elemAcc ‹_›).2⟩

theorem acquireLoadTmpl_opEv {A : List Assumption} {L : Launch} {g : Nat} {t : TState}
    {sc : MbarScope} {sp : Space} {w d base : Nat} {off : Int} :
    (∃ f, acquireLoadTmpl A L g t sc sp w d base off = .ub f) ∨
      ∃ r k, acquireLoadTmpl A L g t sc sp w d base off = .read r k := by
  unfold acquireLoadTmpl
  rcases loadTmpl_opEv (A := A) (L := L) (g := g) (t := t) (sp := sp) (w := w) (ds := [d])
    (base := base) (off := off) with ⟨f, h⟩ | ⟨r, k, h, -⟩ <;> rw [h]
  · exact .inl ⟨f, rfl⟩
  · exact .inr ⟨_, _, rfl⟩

theorem storeTmpl_opEv {L : Launch} {g : Nat} {t : TState} {sp : Space} {w base : Nat}
    {off : Int} {srcs : List Opnd} :
    (∃ f, storeTmpl L g t sp w base off srcs = .ub f) ∨
      ∃ r bs u, storeTmpl L g t sp w base off srcs = .write r bs u ∧ r.release = false := by
  unfold storeTmpl
  split
  · exact .inl ⟨_, rfl⟩
  · rename_i r hr
    repeat' split
    all_goals first | exact .inl ⟨_, rfl⟩ | exact .inr ⟨_, _, _, rfl, (bind_elemAcc hr).1⟩

local macro "tmpl_steps" closer:tactic : tactic => `(tactic|
  repeat' first
    | (left; exact ⟨_, rfl⟩)
    | (right; $closer; done)
    | (change OpTmpl _ _ _ _; right; $closer; done)
    | exact trivial
    | contradiction
    | (apply ofExec_opTmpl)
    | (apply PTX.EventFrame.allOk_bind; intro _)
    | split)

theorem rule_atomic_kind {a : MemAccess} (hr : a.rule = some .threadAtomic) :
    (∃ op, a.kind = .rmw op) ∨ ∃ op, a.kind = .reduce op := by
  cases hk : a.kind
  case load =>
    cases hs : a.space
    · simp only [MemAccess.rule, hk, hs] at hr; split_ifs at hr; all_goals cases hr
    · cases hv : ‹StateSpace› <;> simp only [MemAccess.rule, hk, hs, hv] at hr
      all_goals (split_ifs at hr; all_goals cases hr)
  case store => simp only [MemAccess.rule, hk] at hr; split_ifs at hr; all_goals cases hr
  case bulkInit => simp only [MemAccess.rule, hk] at hr; split_ifs at hr; all_goals cases hr
  case rmw op => exact .inl ⟨op, rfl⟩
  case reduce op => exact .inr ⟨op, rfl⟩
  all_goals (simp only [MemAccess.rule, hk] at hr; cases hr)

/-- Every event instruction's template is of its class. -/
theorem eventTmpl_opTmpl {A : List Assumption} {L : Launch} {g : Nat} {t : TState} (op : Op) :
    OpTmpl L g op (eventTmpl A L g t op) := by
  cases op
  case ret => exact .inr rfl
  case exit => exact .inr rfl
  case mem a =>
    simp only [eventTmpl, memTmpl]
    split
    · rename_i sp base w _ _ _
      split
      · rename_i d hk hs _
        rcases acquireLoadTmpl_opEv (A := A) (L := L) (g := g) (t := t) (sc := a.scope.getD .cta)
          (sp := sp) (w := a.elem.width) (d := d) (base := base) (off := a.addr.off) with
          ⟨f, h⟩ | ⟨r, k, h⟩ <;> rw [h]
        · exact .inl ⟨f, rfl⟩
        · right; simp only [OpEv, hk, hs]; split <;> first | trivial | exact ⟨_, _, rfl⟩
      · rename_i hk _
        cases hn : a.nc
        · rcases loadTmpl_opEv (A := A) (L := L) (g := g) (t := t) (sp := sp)
            (w := a.elem.width) (ds := a.regs) (base := base) (off := a.addr.off) with
            ⟨f, h⟩ | ⟨r, k, h, hr⟩ <;> rw [h]
          · exact .inl ⟨f, rfl⟩
          · right; simp only [OpEv, hk, hn]
            split <;> first | trivial | exact ⟨_, _, rfl, hr⟩ | exact ⟨_, _, rfl⟩
        · exact .inr (by simp only [OpEv, hk, hn]; try (split <;> simp_all))
      · rename_i v hk hs _
        exact .inr (by simp only [OpEv, hk, hs])
      · rename_i hk _
        rcases storeTmpl_opEv (L := L) (g := g) (t := t) (sp := sp) (w := a.elem.width)
          (base := base) (off := a.addr.off) (srcs := a.srcs) with
          ⟨f, h⟩ | ⟨r, bs, u, h, hr⟩ <;> rw [h]
        · exact .inl ⟨f, rfl⟩
        · right; simp only [OpEv, hk]
          split <;> first | trivial | exact ⟨_, _, _, rfl, hr⟩
      · cases hk : a.kind
        case load =>
          rcases accessTmpl_load (A := A) (L := L) (g := g) (t := t) hk with ⟨f, h⟩ |
            ⟨r, hn, hrel, h⟩ | ⟨r, k, hn, h⟩ <;> rw [h]
          · exact .inl ⟨f, rfl⟩
          · right
            cases hs : a.sem <;> simp only [OpEv, hk, hn, hs]
            all_goals first
              | exact ⟨_, _, rfl⟩
              | (refine ⟨_, _, rfl, ?_⟩; simpa [hs] using hrel)
          · right
            cases hs : a.sem <;> simp only [OpEv, hk, hn, hs]
        case store =>
          rcases accessTmpl_store (A := A) (L := L) (g := g) (t := t) hk with ⟨f, h⟩ |
            ⟨r, bs, hrel, h⟩ <;> rw [h]
          · exact .inl ⟨f, rfl⟩
          · right
            cases hs : a.sem <;> simp only [OpEv, hk, hs]
            all_goals first | (refine ⟨_, _, _, rfl, ?_⟩; simpa [hs] using hrel)
        all_goals exact .inr (by simp only [OpEv, hk])
    · have hr : a.rule = some .threadAtomic := by assumption
      simp only [atomTmpl]
      split
      · exact .inl ⟨_, rfl⟩
      rcases rule_atomic_kind hr with ⟨op, hk⟩ | ⟨op, hk⟩
      · right; simp only [OpEv, hk]
      · right; simp only [OpEv, hk]
    · split
      · cases hk : a.kind
        case load =>
          rcases accessTmpl_load (A := A) (L := L) (g := g) (t := t) hk with ⟨f, h⟩ |
            ⟨r, hn, hrel, h⟩ | ⟨r, k, hn, h⟩ <;> rw [h]
          · exact .inl ⟨f, rfl⟩
          · right
            cases hs : a.sem <;> simp only [OpEv, hk, hn, hs]
            all_goals first
              | exact ⟨_, _, rfl⟩
              | (refine ⟨_, _, rfl, ?_⟩; simpa [hs] using hrel)
          · right
            cases hs : a.sem <;> simp only [OpEv, hk, hn, hs]
        case store =>
          rcases accessTmpl_store (A := A) (L := L) (g := g) (t := t) hk with ⟨f, h⟩ |
            ⟨r, bs, hrel, h⟩ <;> rw [h]
          · exact .inl ⟨f, rfl⟩
          · right
            cases hs : a.sem <;> simp only [OpEv, hk, hs]
            all_goals first | (refine ⟨_, _, _, rfl, ?_⟩; simpa [hs] using hrel)
        all_goals exact .inr (by simp only [OpEv, hk])
      · exact .inl ⟨_, rfl⟩
  case warp w =>
    rcases w with ⟨kind, ty, dsts, srcs, mask⟩
    simp only [eventTmpl, warpTmpl]
    split
    · simp only [OpTmpl, OpEv, shflTmpl]; tmpl_steps exact ⟨_, _, _, _, _, rfl⟩
    · simp only [OpTmpl, OpEv, voteTmpl]; tmpl_steps exact ⟨_, _, _, rfl⟩
    all_goals first
      | exact .inl ⟨_, rfl⟩
      | (simp only [OpTmpl, OpEv, electTmpl]; tmpl_steps exact ⟨_, _, rfl⟩; done)
      | (simp only [OpTmpl, OpEv, warpBarTmpl]; tmpl_steps exact ⟨_, _, rfl⟩; done)
      | (right; simp only [OpEv]; try (split <;> first | trivial | simp_all))
  case fence f =>
    cases f with
    | thread _ _ => exact .inr trivial
    | proxy k _ a =>
      cases a with
      | none => exact .inr ⟨_, rfl⟩
      | some _ =>
        simp only [eventTmpl, fenceTmpl]
        split
        · exact .inl ⟨_, rfl⟩
        · split <;> first | exact .inr ⟨_, rfl⟩ | exact .inl ⟨_, rfl⟩
  case fenceMbarInit => exact widen_opTmpl (.inr ⟨_, rfl⟩)
  case mbarInit => apply widen_opTmpl; simp only [tmaTmpl]; tmpl_steps exact ⟨_, _, _, rfl⟩
  case mbarInval => apply widen_opTmpl; simp only [tmaTmpl]; tmpl_steps exact ⟨_, _, rfl⟩
  case mbarArrive =>
    apply widen_opTmpl; simp only [tmaTmpl]; tmpl_steps exact ⟨_, _, _, _, _, _, rfl⟩
  case mbarWait => apply widen_opTmpl; simp only [tmaTmpl]; tmpl_steps exact ⟨_, _, _, _, _, rfl⟩
  case clcQuery => simp only [eventTmpl, clcTmpl]; tmpl_steps exact ⟨_, _, _, rfl⟩
  case clcTryCancel multicast dst off mb moff =>
    simp only [eventTmpl, clcTmpl]
    apply ofExec_opTmpl
    cases hd : effAddr L g t .shared dst off with
    | error f => exact trivial
    | ok d =>
      cases hm : mbarLoc L g t mb moff with
      | error f => simp [bind, Except.bind, PTX.EventFrame.AllOk]
      | ok l =>
        obtain ⟨hds, hdc⟩ := effAddr_shared hd
        obtain ⟨hls, hlc⟩ := mbarLoc_local hm
        simp only [bind, Except.bind]
        split
        · exact .inr ⟨_, _, _, rfl, hds, hdc, hls, hlc, rfl⟩
        · exact trivial
  case bulkCommit => exact .inr ⟨_, rfl⟩
  case bulkWait => exact .inr ⟨_, _, _, rfl⟩
  case cpTensor =>
    simp only [eventTmpl, tensorTmpl, tensorMulticast]; tmpl_steps exact ⟨_, _, _, rfl⟩
  case cpTensorStore => simp only [eventTmpl, tensorStoreTmpl]; tmpl_steps exact ⟨_, _, _, rfl⟩
  case tcCommit => simp only [eventTmpl, tcCommitTmpl]; tmpl_steps exact ⟨_, _, rfl⟩
  case tcMma => simp only [eventTmpl, tcTmpl, mmaTmpl]; tmpl_steps exact ⟨_, _, _, _, _, rfl⟩
  case tcLd ds ta sh red =>
    have hbase : OpTmpl L g (.tcLd ds ta sh red) (tcTmpl L g t (.tcLd ds ta sh red)) := by
      simp only [tcTmpl]; tmpl_steps exact .inl ⟨_, _, _, _, rfl⟩
    simp only [eventTmpl, tcLdTmpl]
    split
    · split
      · unfold Tmpl.thenWaitLd
        cases h : tcTmpl L g t (.tcLd ds ta sh red) with
        | tcLd a n sh' k => exact .inr (.inl ⟨a, n, sh', _, rfl⟩)
        | _ => rw [h] at hbase; exact hbase
      · exact .inr (.inr ⟨_, rfl⟩)
    · exact hbase
  case tcWaitLd => simp only [eventTmpl, tcTmpl]; tmpl_steps exact ⟨_, rfl⟩
  case tcAlloc =>
    simp only [eventTmpl, tcTmpl]
    tmpl_steps first | exact .inl ⟨_, _, _, _, rfl⟩ | exact .inr ⟨_, _, rfl⟩
  case tcDealloc =>
    simp only [eventTmpl, tcTmpl]; tmpl_steps exact ⟨_, _, _, rfl, fun _ h => by cases h⟩
  case tcRelinquish =>
    simp only [eventTmpl, tcTmpl]; tmpl_steps exact ⟨_, _, _, rfl, fun _ h => by cases h⟩
  case cluster => exact .inr ⟨_, rfl⟩
  case barSync => simp only [eventTmpl, barTmpl]; tmpl_steps exact ⟨_, _, _, rfl⟩
  case barSyncN => simp only [eventTmpl, barTmpl]; tmpl_steps exact ⟨_, _, _, rfl⟩
  case barArrive => simp only [eventTmpl, barTmpl]; tmpl_steps exact ⟨_, _, _, rfl⟩
  case setMaxReg => simp only [eventTmpl, SetMaxNReg.tmpl]; tmpl_steps exact ⟨_, _, _, rfl⟩
  all_goals exact .inr trivial

/-- The allocation's template after its first sub-step does not fire a resource event. -/
theorem eventTmpl_alloc_sub {A : List Assumption} {L : Launch} {g : Nat} {t : TState}
    {group : CtaGroup} {base : Nat} {off : Int} {nc : Opnd} (hs : t.sub ≠ 0)
    {pc : Nat} {e : Event} {o : Option TState}
    (hf : Fires pc (eventTmpl A L g t (.tcAlloc group base off nc)) e o) :
    ∀ grp dst act, e.kind ≠ .tc (.resource grp dst act) := by
  intro grp dst act hk
  rcases eventTmpl_alloc_store (A := A) (L := L) (g := g) (t := t) (group := group)
    (base := base) (off := off) (nc := nc) hs with ⟨f, h⟩ | ⟨d, u, h⟩ <;> rw [h] at hf
  · obtain ⟨rfl, -⟩ := hf; cases hk
  · obtain ⟨col, -, rfl, -⟩ := hf; cases hk

/-! ## 3. OpPcs & OpPcsFast -/

/-- Every instruction `p` selects is at a position in `l`. -/
def OpPcs (code : List Instr) (p : Op → Bool) (l : List Nat) : Bool :=
  (List.range code.length).all fun pc => match code[pc]? with
    | some ins => !p ins.op || l.contains pc
    | none => true

theorem OpPcs.mem {code : List Instr} {p : Op → Bool} {l : List Nat} (h : OpPcs code p l = true)
    {pc : Nat} {ins : Instr} (hc : code[pc]? = some ins) (hp : p ins.op = true) : pc ∈ l := by
  have hlt : pc < code.length := (List.getElem?_eq_some_iff.mp hc).1
  have h' := List.all_eq_true.mp h pc (List.mem_range.mpr hlt)
  rw [hc] at h'
  simp only [hp, Bool.not_true, Bool.false_or, List.contains_iff_mem] at h'
  exact h'

/-- Every instruction `p` selects is at a position in `l`, decided in one pass. -/
def OpPcsFast (code : List Instr) (p : Op → Bool) (l : List Nat) : Bool :=
  code.zipIdx.all fun x => !p x.1.op || l.contains x.2

theorem OpPcsFast.mem {code : List Instr} {p : Op → Bool} {l : List Nat}
    (h : OpPcsFast code p l = true) {pc : Nat} {ins : Instr} (hc : code[pc]? = some ins)
    (hp : p ins.op = true) : pc ∈ l := by
  have hmem : (ins, pc) ∈ code.zipIdx := by rw [List.mem_zipIdx_iff_getElem?]; simpa using hc
  have h' := List.all_eq_true.mp h (ins, pc) hmem
  simp only [hp, Bool.not_true, Bool.false_or, List.contains_iff_mem] at h'
  exact h'

theorem OpPcsFast.opPcs {code : List Instr} {p : Op → Bool} {l : List Nat}
    (h : OpPcsFast code p l = true) : OpPcs code p l = true := by
  unfold OpPcs
  refine List.all_eq_true.mpr fun pc _ => ?_
  rcases hc : code[pc]? with _ | ins
  · rfl
  · cases hp : p ins.op
    · simp [hp]
    · simpa [hp] using OpPcsFast.mem h hc hp

/-! ## 4. RunInv (`SiteMachine.run_inv` & `quiet`) -/

/-- An invariant of a `SiteMachine`'s abstract states and event prefix holds after every prefix of
a run when every followed step fired at a state's site keeps it (works for both `.inline` and
`.deferred` modes). -/
theorem SiteMachine.run_inv {mode : SafetyMode} {K : Kernel} {A : List Assumption} {L : Launch}
    {g : Nat} {C : SiteMachine mode K A L g} (hC : C.Sound) {es : List Event}
    (htr : C.toMachine.Trace (some C.init) es) (J : C.D → List Event → Prop)
    (h0 : J C.init [])
    (hs : ∀ {d d' : C.D} {pre : List Event} {e : Event} {t : TState} {ins : Instr}
      {o : Option TState}, J d pre → C.AtD d t → C.inv d → K.code[C.pc d]? = some ins →
      Fires (C.pc d) (eventTmpl A L g t ins.op) e o → C.next d e = some (some d') →
      J d' (pre ++ [e]))
    (hUb : mode = .inline ∨ ∀ d pc f d', C.next d ⟨pc, .ub f⟩ ≠ some (some d')) :
    ∀ j d, C.toMachine.after (some C.init) (es.take j) = some (some d) → J d (es.take j) := by
  have h := Core.Machine.Trace.prefix_induction htr (fun σ es => ∀ d, σ = some d → J d es)
    (fun d hd => by cases hd; exact h0) ?_
  · exact fun j d hd => h j _ hd d rfl
  intro σ pre e σ' o hq hf hn d' hd'
  subst hd'
  cases σ with
  | none => cases hn
  | some d =>
    have hsafe : mode = .inline ∨ ∀ pc f, e ≠ ⟨pc, .ub f⟩ :=
      hUb.imp id fun h pc f he => h d pc f d' (he ▸ hn)
    obtain ⟨t, ins, hat, hinv, hc, hfire⟩ := C.fired_site hC hf hsafe
    exact hs (hq d rfl) hat hinv hc hfire hn

/-- An event whose class is not an mbarrier-object class changes none of the object counts. -/
theorem quiet_of_class {c : EventClass} {e : Event} (hc : isMbarObjectClass c = false)
    (h : EventInClass c e.kind) (m : Loc) :
    okPoll m e = false ∧ arrivesOn m e = false ∧ commitsTo m e = false ∧
      issuesTo m e = false ∧ clcIssuesTo m e = false := by
  obtain ⟨pc, k⟩ := e
  cases k
  case tc tk =>
    cases tk <;> simp only [okPoll, sourceWaitSuccess, arrivesOn, sourceArrive, commitsTo, issuesTo,
      clcIssuesTo, and_self]
    all_goals (cases c <;> simp [isMbarObjectClass, EventInClass] at hc h)
  all_goals simp only [okPoll, sourceWaitSuccess, arrivesOn, sourceArrive, commitsTo, issuesTo,
    clcIssuesTo, and_self]
  all_goals (cases c <;> simp [isMbarObjectClass, EventInClass] at hc h)

/-- An event of an instruction outside `isMbarObjectClass` changes none of the object counts. -/
theorem quiet {A : List Assumption} {L : Launch} {g : Nat} {t : TState} {op : Op} {pc : Nat}
    {e : Event} {o : Option TState} (hop : isMbarObjectClass (opEventClass op) = false)
    (hf : Fires pc (eventTmpl A L g t op) e o) (m : Loc) :
    okPoll m e = false ∧ arrivesOn m e = false ∧ commitsTo m e = false ∧
      issuesTo m e = false ∧ clcIssuesTo m e = false :=
  quiet_of_class hop (fires_eventClass hf) m

/-! ## 5. Retry -/

/-- An `mbarrier.try_wait` template is undefined behaviour or a poll. -/
theorem mbarWait_tmpl {A : List Assumption} {L : Launch} {g : Nat} {t : TState} {p' b : Nat}
    {off : Int} {par : Opnd} {acq : Bool} {sc : MbarScope} :
    (∃ f, eventTmpl A L g t (.mbarWait p' b off par acq sc) = .ub f) ∨
      ∃ m q k acq' sc',
        eventTmpl A L g t (.mbarWait p' b off par acq sc) = .wait m q k acq' sc' := by
  simp only [eventTmpl, tmaTmpl, bind, Except.bind, pure, Except.pure]
  cases hm : mbarLoc L g t b off with
  | error f => exact .inl ⟨f, by simp [ofExec, widenMbarScope]⟩
  | ok m =>
    cases hq : readBits L g t 32 par with
    | error f => exact .inl ⟨f, by simp [ofExec, widenMbarScope]⟩
    | ok q =>
      right
      simp only [ofExec, widenMbarScope]
      split_ifs <;> (try split) <;> first | exact ⟨_, _, _, _, _, rfl⟩ | simp_all

/-- A run that ends does not end at a poll. -/
theorem run_last_not_wait {K : Kernel} {A : List Assumption} {L : Launch} {g : Nat}
    {t : TState} {es : List Event} (hr : Run K A L g t es none) :
    ∀ pc m p ok acq sc, es.getLast? ≠ some ⟨pc, .wait m p ok acq sc⟩ := by
  intro pc m p ok acq sc h
  obtain ⟨e, he, hend⟩ := run_ended_last hr
  rw [he] at h
  cases h
  rcases hend with ⟨f, hf⟩ | hf <;> simp at hf

/-! ## 6. RoundTrip -/

/-- The value a 128-bit `unpack` followed by the `pack` of its halves leaves, or `none` when the
`unpack` faults. -/
def roundTrip128 (v : Value) : Option Value :=
  if v.bytes = 16 ∧ (splitValue 128 v).1.bytes = 8 ∧ (splitValue 128 v).2.bytes = 8 then
    some (joinValue (splitValue 128 v).1 (splitValue 128 v).2)
  else none

/-- No assumption of `A` names the 128-bit unpack of a register into two halves. -/
def NoUnpack128 (A : List Assumption) : Prop :=
  ∀ (lo hi src : Nat) (L : Launch) (g : Nat) (t : TState), ∀ a ∈ A,
    a.localRule L g t (.move ⟨.unpack, .int .b 128, [some lo, some hi], [.reg src]⟩) = none

/-- No assumption of `A` names the 128-bit pack of two halves into one register. -/
def NoPack128 (A : List Assumption) : Prop :=
  ∀ (d lo hi : Nat) (L : Launch) (g : Nat) (t : TState), ∀ a ∈ A,
    a.localRule L g t (.move ⟨.pack, .int .b 128, [some d], [.reg lo, .reg hi]⟩) = none

section RoundTrip
variable {K : Kernel} {A : List Assumption} {L : Launch} {g : Nat}

theorem out_unpack128 {t : TState} {pc lo hi r : Nat} {v w : Value}
    (hc : K.code[pc]? = some ⟨none,
      .move ⟨.unpack, .int .b 128, [some lo, some hi], [.reg r]⟩⟩)
    (hpc : t.pc = pc) (hf : t.fault = none) (hr : t.regs r = some v)
    (hq : roundTrip128 v = some w) (hN : NoUnpack128 A) (hS : Core.SegFreePc A pc) :
    out K A L g t =
      .tau (PTX.next (setReg (setReg t lo (splitValue 128 v).1) hi (splitValue 128 v).2)) := by
  unfold roundTrip128 at hq
  split_ifs at hq with hb
  obtain ⟨h16, h1, h2⟩ := hb
  have hloc : execLocalA A L g t (.move ⟨.unpack, .int .b 128, [some lo, some hi], [.reg r]⟩) =
      execLocal L g t (.move ⟨.unpack, .int .b 128, [some lo, some hi], [.reg r]⟩) :=
    execLocalA_of_noSeg_noRule (hS.at hpc) (hN lo hi r L g t)
  simp [out, hf, hpc, hc, guardHolds, Op.isLocal, Op.varyingSregs, Opnd.varying?, List.filterMap,
    List.isEmpty_nil, ↓reduceIte, hloc, execLocal, Op.rule, MoveInstr.rule, DType.width, execMove,
    readValue, readReg, hr, h16, h1, h2, pure, Except.pure, bind, Except.bind]

theorem out_unpack128_ub {t : TState} {pc lo hi r : Nat} {v : Value}
    (hc : K.code[pc]? = some ⟨none,
      .move ⟨.unpack, .int .b 128, [some lo, some hi], [.reg r]⟩⟩)
    (hpc : t.pc = pc) (hf : t.fault = none) (hr : t.regs r = some v)
    (hq : roundTrip128 v = none) (hN : NoUnpack128 A) (hS : Core.SegFreePc A pc) :
    ∃ f, out K A L g t = .ev (.ub f) := by
  unfold roundTrip128 at hq
  split_ifs at hq with hb
  have hloc : execLocalA A L g t (.move ⟨.unpack, .int .b 128, [some lo, some hi], [.reg r]⟩) =
      execLocal L g t (.move ⟨.unpack, .int .b 128, [some lo, some hi], [.reg r]⟩) :=
    execLocalA_of_noSeg_noRule (hS.at hpc) (hN lo hi r L g t)
  refine ⟨.typeMismatch, ?_⟩
  by_cases h16 : v.bytes = 16
  · have h12 : ¬ ((splitValue 128 v).1.bytes = 8 ∧ (splitValue 128 v).2.bytes = 8) :=
      fun h => hb ⟨h16, h⟩
    simp [out, hf, hpc, hc, guardHolds, Op.isLocal, Op.varyingSregs, Opnd.varying?,
      List.filterMap, List.isEmpty_nil, ↓reduceIte, hloc, execLocal, Op.rule, MoveInstr.rule,
      DType.width, execMove, readValue, readReg, hr, h16, h12, pure, Except.pure, bind,
      Except.bind, throw, throwThe, MonadExceptOf.throw]
  · simp [out, hf, hpc, hc, guardHolds, Op.isLocal, Op.varyingSregs, Opnd.varying?,
      List.filterMap, List.isEmpty_nil, ↓reduceIte, hloc, execLocal, Op.rule, MoveInstr.rule,
      DType.width, execMove, readValue, readReg, hr, h16, pure, Except.pure, bind, Except.bind,
      throw, throwThe, MonadExceptOf.throw]

theorem out_pack128 {t : TState} {pc d lo hi : Nat} {x y : Value}
    (hc : K.code[pc]? = some ⟨none, .move ⟨.pack, .int .b 128, [some d], [.reg lo, .reg hi]⟩⟩)
    (hpc : t.pc = pc) (hf : t.fault = none) (hlo : t.regs lo = some x) (hhi : t.regs hi = some y)
    (hx : x.bytes = 8) (hy : y.bytes = 8) (hP : NoPack128 A) (hS : Core.SegFreePc A pc) :
    out K A L g t = .tau (PTX.next (setReg t d (joinValue x y))) := by
  have hloc : execLocalA A L g t (.move ⟨.pack, .int .b 128, [some d], [.reg lo, .reg hi]⟩) =
      execLocal L g t (.move ⟨.pack, .int .b 128, [some d], [.reg lo, .reg hi]⟩) :=
    execLocalA_of_noSeg_noRule (hS.at hpc) (hP d lo hi L g t)
  simp [out, hf, hpc, hc, guardHolds, Op.isLocal, Op.varyingSregs, Opnd.varying?, List.filterMap,
    List.isEmpty_nil, ↓reduceIte, hloc, execLocal, Op.rule, MoveInstr.rule, DType.width, execMove,
    readValue, readReg, hlo, hhi, hx, hy, pure, Except.pure, bind, Except.bind]

theorem out_clcQuery_ub {t : TState} {pc : Nat} {q : ClcQuery} {dst src : Nat} {v : Value}
    (hc : K.code[pc]? = some ⟨none, .clcQuery q dst (.reg src)⟩) (hpc : t.pc = pc)
    (hf : t.fault = none) (hr : t.regs src = some v) (hv : ∀ r, v ≠ .clc r) :
    out K A L g t = .ev (.ub .typeMismatch) := by
  cases v <;> first
    | exact absurd rfl (hv _)
    | simp [out, hf, hpc, hc, guardHolds, Op.isLocal, eventTmpl, clcTmpl, ofExec, readValue,
        readReg, hr, bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw]

theorem roundTrip_query {u : TState} {pc r lo hi d dst : Nat} {q : ClcQuery} {v : Value}
    (hlh : lo ≠ hi)
    (h1 : K.code[pc]? = some ⟨none, .move ⟨.unpack, .int .b 128, [some lo, some hi], [.reg r]⟩⟩)
    (h2 : K.code[pc + 1]? = some ⟨none, .move ⟨.pack, .int .b 128, [some d], [.reg lo, .reg hi]⟩⟩)
    (h3 : K.code[pc + 2]? = some ⟨none, .clcQuery q dst (.reg d)⟩)
    (hpc : u.pc = pc) (hf : u.fault = none) (hr : u.regs r = some v)
    (hN : NoUnpack128 A) (hP : NoPack128 A)
    (hS : Core.SegFreePc A pc) (hS1 : Core.SegFreePc A (pc + 1)) :
    (∀ rr, roundTrip128 v = some (.clc rr) →
      Relation.ReflTransGen (Tau K A L g) u (PTX.next (setReg (PTX.next (setReg (setReg u lo
        (splitValue 128 v).1) hi (splitValue 128 v).2)) d (.clc rr)))) ∧
    ((∀ rr, roundTrip128 v ≠ some (.clc rr)) →
      Core.Machine.Dead (K := K) (A := A) (L := L) (g := g) u) := by
  cases hq : roundTrip128 v with
  | none =>
    refine ⟨fun _ h => (nomatch h), fun _ => ?_⟩
    obtain ⟨f, hout⟩ := out_unpack128_ub (A := A) (L := L) (g := g) h1 hpc hf hr hq hN hS
    exact Core.Machine.dead_of_ub hout
  | some w =>
    have hq' := hq
    unfold roundTrip128 at hq'
    split_ifs at hq' with hb
    obtain ⟨-, hx, hy⟩ := hb
    have hw : joinValue (splitValue 128 v).1 (splitValue 128 v).2 = w := Option.some.inj hq'
    have o1 := out_unpack128 (A := A) (L := L) (g := g) h1 hpc hf hr hq hN hS
    have o2 := out_pack128 (A := A) (L := L) (g := g)
      (t := PTX.next (setReg (setReg u lo (splitValue 128 v).1) hi (splitValue 128 v).2)) h2
      (by simp [PTX.next, setReg, hpc]) (by simpa [PTX.next, setReg] using hf)
      (by simp [PTX.next, setReg, Function.update_of_ne hlh]) (by simp [PTX.next, setReg])
      hx hy hP hS1
    rw [hw] at o2
    refine ⟨fun rr h => ?_, fun hn => ?_⟩
    · obtain rfl := Option.some.inj h
      exact .tail (.single o1) o2
    · refine Core.Machine.dead_of_tau o1 (Core.Machine.dead_of_tau o2
        (Core.Machine.dead_of_ub (f := .typeMismatch) ?_))
      exact out_clcQuery_ub (v := w) h3 (by simp [PTX.next, setReg, hpc])
        (by simpa [PTX.next, setReg] using hf)
        (by simp [PTX.next, setReg]) (fun rr h => hn rr (by rw [h]))

/-- Bytes of a read that rebuild to a CLC response after round-tripping through two halves. -/
def ResponseBytes (bs : List (Option Byte)) (rr : ClcResponse) : Prop :=
  ∃ v, rebuild 3 bs = .ok v ∧ roundTrip128 v = some (.clc rr)

theorem response_step {t : TState} {pc r lo hi d dst : Nat} {q : ClcQuery}
    {bs : List (Option Byte)} (hlh : lo ≠ hi)
    (h1 : K.code[pc + 1]? = some ⟨none, .move ⟨.unpack, .int .b 128, [some lo, some hi], [.reg r]⟩⟩)
    (h2 : K.code[pc + 2]? = some ⟨none, .move ⟨.pack, .int .b 128, [some d], [.reg lo, .reg hi]⟩⟩)
    (h3 : K.code[pc + 3]? = some ⟨none, .clcQuery q dst (.reg d)⟩)
    (hpc : t.pc = pc) (hsub : t.sub = 0) (hacc : t.acc = []) (hf : t.fault = none)
    (hN : NoUnpack128 A) (hP : NoPack128 A)
    (hS : Core.SegFreePc A (pc + 1)) (hS2 : Core.SegFreePc A (pc + 2)) :
    (∀ rr, ResponseBytes bs rr →
      ∃ t', Relation.ReflTransGen (Tau K A L g) (afterLoad t [r] bs) t' ∧ t'.pc = pc + 3 ∧
        t'.sub = 0 ∧ t'.acc = [] ∧ t'.fault = none ∧ t'.regs d = some (.clc rr) ∧
        ∀ x, x ∉ [r, lo, hi, d] → t'.regs x = t.regs x) ∧
    ((∀ rr, ¬ ResponseBytes bs rr) →
      Core.Machine.Dead (K := K) (A := A) (L := L) (g := g) (afterLoad t [r] bs)) := by
  cases hv : rebuild 3 bs with
  | error f =>
    refine ⟨fun rr hr => ?_, fun _ => ?_⟩
    · obtain ⟨v, h, -⟩ := hr; rw [hv] at h; cases h
    · exact Core.Machine.dead_of_fault (f := f) (by simp [afterLoad, hv])
  | ok v =>
    rw [Core.afterLoad_ok hsub hacc hv]
    have hrq := roundTrip_query (K := K) (A := A) (L := L) (g := g)
      (u := { setReg t r v with pc := t.pc + 1, sub := 0, acc := [] }) (v := v) hlh h1 h2 h3
      (by simp [hpc]) (by simpa [setReg] using hf) (by simp [setReg]) hN hP hS hS2
    refine ⟨fun rr ⟨v', hv', hrr⟩ => ?_, fun hn => hrq.2 fun rr h => hn rr ⟨v, hv, h⟩⟩
    rw [hv] at hv'; cases hv'
    refine ⟨_, hrq.1 rr hrr, by simp [PTX.next, setReg, hpc], by simp [PTX.next, setReg],
      by simp [PTX.next, setReg], by simpa [PTX.next, setReg] using hf,
      by simp [PTX.next, setReg], fun x hx => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hx
    simp [PTX.next, setReg, Function.update_of_ne hx.1, Function.update_of_ne hx.2.1,
      Function.update_of_ne hx.2.2.1, Function.update_of_ne hx.2.2.2]

end RoundTrip

/-- The response a read's bytes carry, if any. -/
def responseOf (bs : List (Option Byte)) : Option ClcResponse :=
  match rebuild 3 bs with
  | .ok v => match roundTrip128 v with
    | some (.clc rr) => some rr
    | _ => none
  | .error _ => none

theorem responseOf_some {bs : List (Option Byte)} {rr : ClcResponse} :
    responseOf bs = some rr ↔ ResponseBytes bs rr := by
  unfold responseOf ResponseBytes
  constructor
  · intro h
    split at h
    · rename_i v hv
      split at h
      · rename_i rr' hq; cases h; exact ⟨v, hv, hq⟩
      · cases h
    · cases h
  · rintro ⟨v, hv, hq⟩; simp [hv, hq]

theorem responseOf_none {bs : List (Option Byte)} :
    responseOf bs = none ↔ ∀ rr, ¬ ResponseBytes bs rr := by
  constructor
  · intro h rr hr; rw [responseOf_some.mpr hr] at h; cases h
  · intro h
    cases hr : responseOf bs with
    | none => rfl
    | some rr => exact absurd (responseOf_some.mp hr) (h rr)

theorem responseOf_clc (r : ClcResponse) :
    responseOf ((Value.clc r).toBytes.map some) = some r := by
  simp [responseOf, rebuild_clc, roundTrip128, splitValue, joinValue, Value.bytes]

/-! ## 7. BulkCount -/

/-- A bulk commit event. -/
def isCommit (e : Event) : Bool := match e.kind with | .bulkCommit => true | _ => false

/-- The commits of a trace. -/
def commits (es : List Event) : Nat := es.countP isCommit

/-- A tensor store event. -/
def isTensorStore (e : Event) : Bool := match e.kind with | .tensorStore _ _ => true | _ => false

/-- The tensor stores of a trace. -/
def storeIssues (es : List Event) : Nat := es.countP isTensorStore

theorem storeIssues_snoc (es : List Event) (e : Event) :
    storeIssues (es ++ [e]) = storeIssues es + if isTensorStore e then 1 else 0 := by
  simp [storeIssues, List.countP_append]

theorem bulkActions_snoc (g : Nat) (es : List Event) (e : Event) :
    bulkActions g (es ++ [e]) =
      bulkActions g es ++ (bulkAction g es.length e.kind).toList := by
  simp only [bulkActions, List.zipIdx_append, List.filterMap_append]
  congr 1
  simp only [List.zipIdx_singleton, Nat.zero_add, List.filterMap_cons, List.filterMap_nil]
  cases bulkAction g es.length e.kind <;> rfl

/-- The groups of a thread's trace: one per commit, and each tensor store in the group numbered
by the commits before it, or pending. -/
theorem members (g : Nat) (es : List Event) :
    (BulkGroup.run (bulkActions g es)).groups.length = commits es ∧
    ∀ i pc a sp, es[i]? = some ⟨pc, .tensorStore a sp⟩ →
      (commits (es.take i) < commits es →
        (g, i) ∈ (BulkGroup.run (bulkActions g es)).groups.getD
          (commits (es.take i)) []) ∧
      (commits (es.take i) = commits es →
        (g, i) ∈ (BulkGroup.run (bulkActions g es)).pending) := by
  induction es using List.reverseRecOn with
  | nil => simp [BulkGroup.run, bulkActions, commits]
  | append_singleton es e ih =>
    obtain ⟨hlen, hmem⟩ := ih
    have hrun : BulkGroup.run (bulkActions g (es ++ [e])) =
        (bulkAction g es.length e.kind).toList.foldl BulkGroup.step
          (BulkGroup.run (bulkActions g es)) := by
      rw [bulkActions_snoc]; simp only [BulkGroup.run, List.foldl_append]
    have hc : commits (es ++ [e]) = commits es + (if isCommit e then 1 else 0) := by
      simp [commits, List.countP_append]
    have htake : ∀ i, i < es.length → (es ++ [e]).take i = es.take i := fun i hi => by
      rw [List.take_append_of_le_length hi.le]
    have hold : ∀ i pc a sp, i < es.length → (es ++ [e])[i]? = some ⟨pc, .tensorStore a sp⟩ →
        es[i]? = some ⟨pc, .tensorStore a sp⟩ := fun i pc a sp hi h => by
      rwa [List.getElem?_append_left hi] at h
    have hlast : ∀ i, (es ++ [e])[i]?.isSome → i < es.length ∨ i = es.length := fun i h => by
      obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp h
      have := (List.getElem?_eq_some_iff.mp hx).1; simp at this; omega
    have hkeep : ∀ (hs : BulkGroup.run (bulkActions g (es ++ [e])) =
          BulkGroup.run (bulkActions g es))
        (hce : isCommit e = false) (hne : ∀ pc a sp, e ≠ ⟨pc, .tensorStore a sp⟩),
        (BulkGroup.run (bulkActions g (es ++ [e]))).groups.length =
          commits (es ++ [e]) ∧
        ∀ i pc a sp, (es ++ [e])[i]? = some ⟨pc, .tensorStore a sp⟩ →
          (commits ((es ++ [e]).take i) < commits (es ++ [e]) →
            (g, i) ∈ (BulkGroup.run (bulkActions g (es ++ [e]))).groups.getD
              (commits ((es ++ [e]).take i)) []) ∧
          (commits ((es ++ [e]).take i) = commits (es ++ [e]) →
            (g, i) ∈ (BulkGroup.run (bulkActions g (es ++ [e]))).pending) := by
      intro hs hce hne
      have hc' : commits (es ++ [e]) = commits es := by rw [hc, hce]; rfl
      rw [hs, hc']
      refine ⟨hlen, fun i pc a sp hi => ?_⟩
      rcases hlast i (by rw [hi]; rfl) with hlt | rfl
      · rw [htake i hlt]; exact hmem i pc a sp (hold i pc a sp hlt hi)
      · simp at hi; exact absurd hi (hne pc a sp)
    obtain ⟨epc, ek⟩ := e
    cases ek
    case tensorStore a sp =>
      have hs : BulkGroup.run (bulkActions g (es ++ [⟨epc, .tensorStore a sp⟩])) =
          { BulkGroup.run (bulkActions g es) with
            pending := (BulkGroup.run (bulkActions g es)).pending ++
              [(g, es.length)] } := by rw [hrun]; rfl
      have hc' : commits (es ++ [⟨epc, .tensorStore a sp⟩]) = commits es := by rw [hc]; rfl
      rw [hs, hc']
      refine ⟨hlen, fun i pc a' sp' hi => ?_⟩
      rcases hlast i (by rw [hi]; rfl) with hlt | rfl
      · rw [htake i hlt]
        obtain ⟨h1, h2⟩ := hmem i pc a' sp' (hold i pc a' sp' hlt hi)
        exact ⟨h1, fun h => List.mem_append_left _ (h2 h)⟩
      · rw [List.take_left' rfl]
        exact ⟨fun h => absurd h (Nat.lt_irrefl _), fun _ => by simp⟩
    case bulkCommit =>
      have hs : BulkGroup.run (bulkActions g (es ++ [⟨epc, .bulkCommit⟩])) =
          ⟨[], (BulkGroup.run (bulkActions g es)).groups ++
            [(BulkGroup.run (bulkActions g es)).pending]⟩ := by rw [hrun]; rfl
      have hc' : commits (es ++ [⟨epc, .bulkCommit⟩]) = commits es + 1 := by rw [hc]; rfl
      rw [hs, hc']
      refine ⟨by simp [hlen], fun i pc a' sp' hi => ?_⟩
      rcases hlast i (by rw [hi]; rfl) with hlt | rfl
      · rw [htake i hlt]
        obtain ⟨h1, h2⟩ := hmem i pc a' sp' (hold i pc a' sp' hlt hi)
        have hle : commits (es.take i) ≤ commits es := (List.take_sublist i es).countP_le
        refine ⟨fun _ => ?_, fun h => by omega⟩
        rcases Nat.lt_or_ge (commits (es.take i)) (commits es) with h3 | h3
        · have := h1 h3
          rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega)]
          rwa [List.getD_eq_getElem?_getD] at this
        · have heq : commits (es.take i) = commits es := by omega
          rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), heq, hlen]
          simpa using h2 heq
      · simp at hi
    case bulkWait mode n =>
      exact hkeep (by rw [hrun]; rfl) rfl (fun _ _ _ h => by cases h)
    case copy s =>
      by_cases hBulk : s.completion = .bulkGroup
      · have hs : BulkGroup.run (bulkActions g (es ++ [⟨epc, .copy s⟩])) =
            { BulkGroup.run (bulkActions g es) with
              pending := (BulkGroup.run (bulkActions g es)).pending ++
                [(g, es.length)] } := by
          rw [hrun]; simp [bulkAction, hBulk, BulkGroup.step]
        have hcc : commits (es ++ [⟨epc, .copy s⟩]) = commits es := by rw [hc]; rfl
        rw [hs, hcc]
        refine ⟨hlen, fun i pc a' sp' hi => ?_⟩
        rcases hlast i (by rw [hi]; rfl) with hlt | rfl
        · rw [htake i hlt]
          obtain ⟨h1, h2⟩ := hmem i pc a' sp' (hold i pc a' sp' hlt hi)
          exact ⟨h1, fun h => List.mem_append_left _ (h2 h)⟩
        · rw [List.take_left' rfl]
          exact ⟨fun h => absurd h (Nat.lt_irrefl _), fun _ => by simp⟩
      · exact hkeep (by rw [hrun]; simp [bulkAction, hBulk]) rfl (fun _ _ _ h => by
          cases h)
    all_goals exact hkeep (by rw [hrun]; rfl) rfl (fun _ _ _ h => by cases h)

/-- A wait that retains `r` groups observes a tensor store of its thread issued after `m` commits
when more than `m + r` commits precede the wait. -/
theorem observes_of_commits {X : Execution} {g i w pc a : Nat} {sp : TensorStore.Spec}
    (hi : X.get (g, i) = some ⟨pc, .tensorStore a sp⟩) (hiw : i < w) {r : Nat}
    (hm : commits ((X.tr g).take i) + r < commits ((X.tr g).take w)) :
    BulkGroup.Observes (bulkStateBefore X (g, w)) r (g, i) := by
  obtain ⟨hlen, hmem⟩ := members g ((X.tr g).take w)
  have hi' : ((X.tr g).take w)[i]? = some ⟨pc, .tensorStore a sp⟩ := by
    rw [List.getElem?_take_of_lt hiw]; exact hi
  have hti : ((X.tr g).take w).take i = (X.tr g).take i := by
    rw [List.take_take, Nat.min_eq_left hiw.le]
  obtain ⟨h1, -⟩ := hmem i pc a sp hi'
  rw [hti] at h1
  have hin := h1 (by omega)
  rw [List.getD_eq_getElem?_getD] at hin
  rcases hg :
      (BulkGroup.run (bulkActions g ((X.tr g).take w))).groups[commits ((X.tr g).take i)]?
    with _ | grp
  · rw [hg] at hin; simp at hin
  · rw [hg] at hin
    simp only [Option.getD_some] at hin
    refine ⟨grp, ?_, hin⟩
    unfold BulkGroup.required
    simp only [bulkStateBefore]
    apply List.mem_iff_getElem?.mpr
    refine ⟨commits ((X.tr g).take i), ?_⟩
    rw [List.getElem?_take_of_lt (by omega), hg]

/-! ## 8. GateCount -/

/-- A thread state's view of one gate: held polls, acts ahead, poll parity, still polling. -/
structure GateView where
  pend : Nat
  ahead : Nat
  par : Nat
  live : Bool

/-- The acts and held polls of a prefix are at most its successful gate polls plus acts ahead. -/
def GateRel (gate : Loc) (act : Event → Bool) (v : GateView) (es : List Event) : Prop :=
  es.countP act + v.pend ≤ okPolls gate es + v.ahead ∧
    (v.live = true → okPolls gate es % 2 = v.par % 2)

/-- A step's change of the view follows its own act and successful gate poll. -/
def GateStep (gate : Loc) (act : Event → Bool) (v : GateView) (e : Event) (v' : GateView) :
    Prop :=
  v'.pend + (if act e then 1 else 0) + v.ahead ≤
      v.pend + (if okPoll gate e then 1 else 0) + v'.ahead ∧
    (v'.live = true → v.live = true ∧
      v'.par % 2 = (v.par + if okPoll gate e then 1 else 0) % 2)

theorem GateRel.step {gate : Loc} {act : Event → Bool} {v v' : GateView} {es : List Event}
    {e : Event} (h : GateRel gate act v es) (hs : GateStep gate act v e v') :
    GateRel gate act v' (es ++ [e]) := by
  obtain ⟨h1, h2⟩ := h
  obtain ⟨s1, s2⟩ := hs
  unfold GateRel
  rw [List.countP_append, List.countP_singleton, okPolls_snoc]
  refine ⟨by omega, fun hl => ?_⟩
  obtain ⟨hl', hp⟩ := s2 hl
  have := h2 hl'
  omega

theorem GateRel.start {gate : Loc} {act : Event → Bool} {v : GateView} {es : List Event}
    (ha : es.countP act = 0) (hp : okPolls gate es = 0) (h0 : v.pend = 0)
    (hpar : v.live = true → v.par % 2 = 0) : GateRel gate act v es := by
  refine ⟨by omega, fun hl => ?_⟩; rw [hp, hpar hl]

theorem GateRel.parity {gate : Loc} {act : Event → Bool} {v : GateView} {es : List Event}
    (h : GateRel gate act v es) {p : Nat} (hl : v.live = true) (hp : p % 2 = v.par % 2) :
    p % 2 = okPolls gate es % 2 := by
  rw [hp, h.2 hl]

theorem GateRel.budget {gate : Loc} {act : Event → Bool} {v : GateView} {es : List Event}
    (h : GateRel gate act v es) (hp : v.pend = 1) (ha : v.ahead = 0) :
    es.countP act + 1 ≤ okPolls gate es := by
  have := h.1; omega

/-- The converse bound: successful gate polls are at most acts plus held polls. -/
def LowRel (gate : Loc) (act : Event → Bool) (v : GateView) (es : List Event) : Prop :=
  okPolls gate es ≤ es.countP act + v.pend

def LowStep (gate : Loc) (act : Event → Bool) (v : GateView) (e : Event) (v' : GateView) : Prop :=
  (if okPoll gate e then 1 else 0) + v.pend ≤ v'.pend + (if act e then 1 else 0)

theorem LowRel.step {gate : Loc} {act : Event → Bool} {v v' : GateView} {es : List Event}
    {e : Event} (h : LowRel gate act v es) (hs : LowStep gate act v e v') :
    LowRel gate act v' (es ++ [e]) := by
  unfold LowRel LowStep at *
  rw [List.countP_append, List.countP_singleton, okPolls_snoc]
  omega

theorem LowRel.start {gate : Loc} {act : Event → Bool} {v : GateView} {es : List Event}
    (hp : okPolls gate es = 0) : LowRel gate act v es := by
  unfold LowRel; omega

/-- While `flag` holds, a marked event follows the last successful gate poll of the prefix. -/
def MarkRel (gate : Loc) (mark : Event → Bool) (flag : Bool) (es : List Event) : Prop :=
  flag = true → ∃ j e, j < es.length ∧ es[j]? = some e ∧ mark e = true ∧
    okPolls gate (es.take j) = okPolls gate es

theorem MarkRel.step {gate : Loc} {mark : Event → Bool} {flag flag' : Bool} {es : List Event}
    {e : Event} (h : MarkRel gate mark flag es)
    (hok : okPoll gate e = false) (hs : flag' = true → mark e = true ∨ flag = true) :
    MarkRel gate mark flag' (es ++ [e]) := by
  intro hf
  rcases hs hf with hm | hfl
  · refine ⟨es.length, e, by simp, by simp, hm, ?_⟩
    rw [List.take_left' rfl, okPolls_snoc, hok]; simp
  · obtain ⟨j, e', hj, he', hm, hc⟩ := h hfl
    refine ⟨j, e', by simp; omega, by rw [List.getElem?_append_left hj]; exact he', hm, ?_⟩
    rw [List.take_append_of_le_length hj.le, okPolls_snoc, hok, hc]; simp

/-! ## 9. WaitLoopPcs & PollFacts -/

/-- Whether an instruction is an `mbarrier.try_wait`. -/
def pollOp : Op → Bool
  | .mbarWait .. => true
  | _ => false

/-- The instruction at `pc`, if a poll, heads a spinning wait loop `L: mbarrier.try_wait p, [b],
par; @!p bra DONE; bra L;` that leaves the loop. -/
def waitLoop (code : List Instr) (pc : Nat) : Bool :=
  match code[pc]? with
  | some ⟨none, .mbarWait p b _ par _ _⟩ =>
    (match code[pc + 1]? with
      | some ⟨some (p', false), .bra ex _⟩ => p' == p && (ex < pc || pc + 2 < ex)
      | _ => false) &&
    (match code[pc + 2]? with
      | some ⟨none, .bra l _⟩ => l == pc
      | _ => false) &&
    b != p && par != .reg p
  | some ⟨some _, .mbarWait ..⟩ => false
  | _ => true

/-- Every poll of the kernel heads a wait loop, and no branch enters after its poll. -/
def waitLoopsOk (K : Kernel) : Bool :=
  (List.range K.code.length).all fun pc =>
    waitLoop K.code pc && !K.targeted (pc + 1) && !K.targeted (pc + 2)

/-- Each listed position heads a wait loop that no branch enters, and its predicate is read
nowhere but in the loop's branch. -/
def waitLoopPcs (K : Kernel) (l : List Nat) : Bool :=
  l.all fun pc => waitLoop K.code pc && !K.targeted (pc + 1) && !K.targeted (pc + 2) &&
    (match K.pollReg pc with
      | some p => K.spinPred p
      | none => true)

theorem waitLoop_facts {K : Kernel} {pc p base : Nat} {off : Int} {par : Opnd} {acq : Bool}
    {sc : MbarScope} (hw : waitLoop K.code pc = true)
    (hc : K.code[pc]? = some { op := .mbarWait p base off par acq sc }) :
    ∃ ex uni l' uni2, K.code[pc + 1]? = some { guard := some (p, false), op := .bra ex uni } ∧
      K.code[pc + 2]? = some { guard := none, op := .bra l' uni2 } ∧ l' = pc ∧
      (ex < pc ∨ pc + 2 < ex) ∧ base ≠ p ∧ par ≠ .reg p := by
  unfold waitLoop at hw
  rw [hc] at hw; dsimp only at hw
  split at hw
  · rename_i p' ex uni heq1
    split at hw
    · rename_i l' uni2 heq2
      simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, Bool.or_eq_true, decide_eq_true_eq] at hw
      obtain ⟨⟨⟨⟨hpe, hex⟩, hle⟩, hb⟩, hpar⟩ := hw
      have hpe : p' = p := beq_iff_eq.mp hpe
      have hle : l' = pc := beq_iff_eq.mp hle
      subst hpe
      exact ⟨ex, uni, l', uni2, heq1, heq2, hle, hex, hb, hpar⟩
    · simp at hw
  · simp at hw

theorem pollDst_of_code {K : Kernel} {pc p base : Nat} {off : Int} {par : Opnd} {acq : Bool}
    {sc : MbarScope} (hc : K.code[pc]? = some { op := .mbarWait p base off par acq sc })
    (hb : base ≠ p) (hpar : par ≠ .reg p) : K.pollDst pc = some p := by
  have hb' : p ≠ base := Ne.symm hb
  cases par <;> simp_all [Kernel.pollDst, Instr.readsReg, Op.readRegs, Opnd.regs]
  rename_i r
  exact fun h => hpar (by rw [h])

theorem spinExit?_of_waitLoop {K : Kernel} {pc p base : Nat} {off : Int} {par : Opnd}
    {acq : Bool} {sc : MbarScope} (hw : waitLoop K.code pc = true)
    (hc : K.code[pc]? = some { op := .mbarWait p base off par acq sc })
    (htg1 : K.targeted (pc + 1) = false) (htg2 : K.targeted (pc + 2) = false) :
    ∃ exit, K.spinExit? pc = some exit := by
  obtain ⟨ex, uni, l', uni2, h1, h2, hl, hex, hb, hpar⟩ := waitLoop_facts hw hc
  refine ⟨ex, ?_⟩
  unfold Kernel.spinExit?
  rw [pollDst_of_code hc hb hpar, h1, h2]
  simp [hl, hex, htg1, htg2]

theorem canonicalSpin_of_waitLoop {K : Kernel} {pc p base : Nat} {off : Int} {par : Opnd}
    {acq : Bool} {sc : MbarScope} (hw : waitLoop K.code pc = true)
    (hc : K.code[pc]? = some { op := .mbarWait p base off par acq sc })
    (htg1 : K.targeted (pc + 1) = false) (htg2 : K.targeted (pc + 2) = false)
    (hpred : K.SpinPred p) : ∃ exit, K.CanonicalSpin pc exit := by
  obtain ⟨ex, hex⟩ := spinExit?_of_waitLoop hw hc htg1 htg2
  obtain ⟨-, -, -, -, -, -, -, -, hb, hpar⟩ := waitLoop_facts hw hc
  exact ⟨ex, hex, p, pollDst_of_code hc hb hpar, hpred⟩

theorem canonicalSpin_of_selfLoop {K : Kernel} {pc p base : Nat} {off : Int}
    {par : Opnd} {acq : Bool} {sc : MbarScope} {uni : Bool}
    (h0 : K.code[pc]? = some { op := .mbarWait p base off par acq sc })
    (h1 : K.code[pc + 1]? = some { guard := some (p, true), op := .bra pc uni })
    (hbase : base ≠ p) (hpar : par ≠ .reg p) (htg : K.targeted (pc + 1) = false)
    (hpred : K.SpinPred p) : K.CanonicalSpin pc (pc + 2) := by
  have hd := pollDst_of_code h0 hbase hpar
  refine ⟨?_, p, hd, hpred⟩
  show K.spinExit? pc = some (pc + 2)
  unfold Kernel.spinExit?
  rw [hd, h1]
  show (if (p == p && pc == pc) && !K.targeted (pc + 1) then some (pc + 2) else none) =
    some (pc + 2)
  rw [htg]
  simp

theorem canonicalSpin_of_waitLoops {K : Kernel} (hK : waitLoopsOk K = true)
    (hpred : ∀ pc p, K.pollReg pc = some p → K.SpinPred p)
    {pc p base : Nat} {off : Int} {par : Opnd} {acq : Bool} {sc : MbarScope}
    (hc : K.code[pc]? = some { op := .mbarWait p base off par acq sc }) :
    ∃ exit, K.CanonicalSpin pc exit := by
  have hlt := (List.getElem?_eq_some_iff.mp hc).1
  have hw := List.all_eq_true.mp hK pc (List.mem_range.mpr hlt)
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hw
  obtain ⟨⟨hw, ht1⟩, ht2⟩ := hw
  refine canonicalSpin_of_waitLoop hw hc ht1 ht2 ?_
  have hp : K.pollReg pc = some p := by simp only [Kernel.pollReg, hc]
  exact hpred pc p hp

/-- Every poll at a listed position is a canonical spin. -/
theorem canonicalSpin_of_waitLoopPcs {K : Kernel} {l : List Nat}
    (hpcs : OpPcsFast K.code pollOp l = true) (hl : waitLoopPcs K l = true)
    {pc : Nat} {ins : Instr} (hc : K.code[pc]? = some ins) {p base : Nat} {off : Int}
    {par : Opnd} {acq : Bool} {sc : MbarScope} (ho : ins.op = .mbarWait p base off par acq sc) :
    ∃ exit, K.CanonicalSpin pc exit := by
  have hp : pollOp ins.op = true := by rw [ho]; rfl
  have hmem := OpPcsFast.mem hpcs hc hp
  unfold waitLoopPcs at hl
  simp only [List.all_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at hl
  obtain ⟨⟨⟨hw, ht1⟩, ht2⟩, hs⟩ := hl pc hmem
  obtain ⟨gd, op⟩ := ins
  simp only at ho; subst ho
  cases hgd : gd with
  | some g => simp only [waitLoop, hc, hgd, Bool.false_eq_true] at hw
  | none =>
    have hpoll : K.pollReg pc = some p := by simp only [Kernel.pollReg, hc, hgd]
    rw [hpoll] at hs
    exact canonicalSpin_of_waitLoop hw (by simpa only [hgd] using hc) ht1 ht2 hs

/-- Instructions whose events may write with release semantics: release stores. -/
def releaseOp : Op → Bool
  | .mem a => match a.kind, a.sem with
    | .store, .release | .store, .acqRel => true
    | _, _ => false
  | _ => false

theorem bulkInitTmpl_noRelease {L : Launch} {g : Nat} {t : TState} {a : MemAccess} {acc : Acc}
    {bs : List Byte} {u : TState} (h : bulkInitTmpl L g t a = .write acc bs u) :
    acc.release = false := by
  unfold bulkInitTmpl at h; dsimp only at h
  split at h
  · cases h
  · simp only [Tmpl.write.injEq] at h; obtain ⟨rfl, -, -⟩ := h; rfl

theorem loadTmpl_notWrite {A : List Assumption} {L : Launch} {g : Nat} {t : TState} {sp : Space}
    {nc : Bool} {w : Nat} {ds : List Nat} {base : Nat} {off : Int} {acc : Acc}
    {bs : List Byte} {u : TState} :
    loadTmpl A L g t sp nc w ds base off = .write acc bs u → False := by
  simp only [loadTmpl]; intro h; repeat' first | split at h | cases h

theorem acquireLoadTmpl_notWrite {A : List Assumption} {L : Launch} {g : Nat} {t : TState}
    {sc : MbarScope} {sp : Space} {w d base : Nat} {off : Int} {acc : Acc} {bs : List Byte}
    {u : TState} :
    acquireLoadTmpl A L g t sc sp w d base off = .write acc bs u → False := by
  intro h
  generalize h' : loadTmpl A L g t sp false w [d] base off = m at h
  cases m <;> simp_all only [acquireLoadTmpl] <;> first | exact loadTmpl_notWrite h' | cases h

theorem storeTmpl_noRelease {L : Launch} {g : Nat} {t : TState} {sp : Space} {w base : Nat}
    {off : Int} {srcs : List Opnd} {acc : Acc} {bs : List Byte} {u : TState}
    (h : storeTmpl L g t sp w base off srcs = .write acc bs u) : acc.release = false := by
  rcases storeTmpl_opEv (L := L) (g := g) (t := t) (sp := sp) (w := w) (base := base)
    (off := off) (srcs := srcs) with ⟨f, h'⟩ | ⟨r, bs', u', h', hr⟩ <;> rw [h'] at h <;> cases h
  exact hr

theorem accessTmpl_write_release {A : List Assumption} {L : Launch} {g : Nat} {t : TState}
    {a : MemAccess} {acc : Acc} {bs : List Byte} {u : TState}
    (h : accessTmpl A L g t a = .write acc bs u) (hr : acc.release = true) :
    a.kind = .store ∧ (a.sem = .release ∨ a.sem = .acqRel) := by
  unfold accessTmpl at h
  split at h
  · have h1 := bulkInitTmpl_noRelease h; rw [h1] at hr; cases hr
  · repeat' first | split at h | cases h
  · rename_i hk
    refine ⟨hk, ?_⟩
    split at h
    · cases h
    · rename_i acc0 hacc
      split at h
      · cases h
      · dsimp only at h
        split at h
        · cases h
        · simp only [Tmpl.write.injEq] at h
          obtain ⟨rfl, -, -⟩ := h
          obtain ⟨acc1, he, -, hrel, -⟩ := accessAcc_semAcc hacc
          rw [← he] at hr
          exact (MemAccess.semAcc_release a acc1 hrel).mp hr
  · cases h

theorem accessTmpl_noRelease {A : List Assumption} {L : Launch} {g : Nat} {t : TState}
    {a : MemAccess} {acc : Acc} {bs : List Byte} {u : TState}
    (h : accessTmpl A L g t a = .write acc bs u) (hop : releaseOp (.mem a) = false) :
    acc.release = false := by
  cases hr : acc.release
  · rfl
  · obtain ⟨hk, hs⟩ := accessTmpl_write_release h hr
    rcases hs with hs | hs <;> simp [releaseOp, hk, hs] at hop

theorem matrixTmpl_noRelease {L : Launch} {g : Nat} {t : TState} {i : MatrixInstr} {acc : Acc}
    {bs : List Byte} {u : TState} (h : matrixTmpl L g t i = .write acc bs u) :
    acc.release = false :=
  (matrixTmpl_write_spec h).2.2.2

/-- A write fired by an instruction outside `releaseOp` has no release semantics. -/
theorem fires_write_release {A : List Assumption} {L : Launch} {g : Nat} {t : TState} {op : Op}
    {pc : Nat} {e : Event} {o : Option TState} (hf : Fires pc (eventTmpl A L g t op) e o)
    (hop : releaseOp op = false) {a : Acc} {bs : List Byte} (hk : e.kind = .wr a bs) :
    a.release = false := by
  have hwop := fires_write_op hf hk
  rcases fires_write_tmpl (show Fires pc (eventTmpl A L g t op) ⟨e.pc, .wr a bs⟩ o by
      obtain ⟨epc, ek⟩ := e; simp only at hk; subst hk; exact hf) with ⟨t', hw⟩ | ⟨u, -, ha⟩
  swap; · rw [ha]
  cases op <;> simp only [releaseOp, writeOp, Bool.false_eq_true] at hop hwop
  case mem ma =>
    simp only [eventTmpl, memTmpl] at hw
    split at hw
    · split at hw
      · exact (acquireLoadTmpl_notWrite hw).elim
      · exact (loadTmpl_notWrite hw).elim
      · exfalso
        have h1 : ma.kind = MemKind.store := by assumption
        have h2 : ma.sem = Sem.release := by assumption
        simp [h1, h2] at hop
      · exact storeTmpl_noRelease hw
      · exact accessTmpl_noRelease hw hop
    · exact (atomTmpl_noWrite hw).elim
    · split at hw
      · exact accessTmpl_noRelease hw hop
      · cases hw
  case matrix i => exact matrixTmpl_noRelease hw
  case tcAlloc group base off nc =>
    simp only [eventTmpl, tcTmpl, bind, Except.bind, pure, Except.pure, throw, throwThe,
      MonadExceptOf.throw] at hw
    repeat' (first | split at hw | (simp [ofExec] at hw))

/-- No write event of a kernel without `releaseOp` instructions releases, when sound V5 site
machines follow its threads (works for both `.inline` and `.deferred` modes). -/
theorem write_no_release {mode : SafetyMode} {K : Kernel} {A : List Assumption} {L : Launch}
    {mem0 : Mem0} {X : Execution} {C : (g : Nat) → SiteMachine mode K A L g}
    (hC : ∀ g < L.threads, (C g).Sound) (hX : Consistent L K A mem0 X)
    (ht : Frame.Tracked C X) (hK : K.code.all (fun ins => !releaseOp ins.op) = true)
    {e : EvId} {pc : Nat} {a : Acc} {bs : List Byte} (he : X.get e = some ⟨pc, .wr a bs⟩) :
    a.release = false := by
  obtain ⟨g, k⟩ := e
  rcases Frame.fired hC hX he with ⟨σ, o, hσ, hf⟩ | ⟨-, hub⟩
  · cases σ with
    | none => exact absurd hσ (ht g k (Frame.lt_of_get hX he))
    | some d =>
      obtain ⟨t, ins, -, -, hc, hfire⟩ :=
        Frame.fired_site_of hC (Frame.lt_of_get hX he) hf (.inr fun _ _ h => by cases h)
      have hop := List.all_eq_true.mp hK ins (List.mem_of_getElem? hc)
      simp only [Bool.not_eq_true'] at hop
      exact fires_write_release hfire hop rfl
  · obtain ⟨pc', f, hf⟩ := hub; cases hf

/-- Each poll position polls one object in all lanes of a warp. -/
def PollObjUniform (L : Launch) (X : Execution) : Prop :=
  ∀ g h k k' pc m m' p p' ok ok' acq acq' sc sc', g < L.threads → h < L.threads →
    SameWarp L g h → X.get (g, k) = some ⟨pc, .wait m p ok acq sc⟩ →
    X.get (h, k') = some ⟨pc, .wait m' p' ok' acq' sc'⟩ → m = m'

/-- Polls at per-site objects that depend on the thread only through its warp are warp-uniform. -/
theorem PollObjUniform.of_at {L : Launch} {X : Execution} (At : Nat → Nat → Loc → Prop)
    (hat : ∀ {g k pc m p ok acq sc}, g < L.threads →
      X.get (g, k) = some ⟨pc, .wait m p ok acq sc⟩ → At g pc m)
    (huniq : ∀ {g h pc m m'}, SameWarp L g h → At g pc m → At h pc m' → m = m') :
    PollObjUniform L X :=
  fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hg hh hw he he' => huniq hw (hat hg he) (hat hh he')

/-- Thread `g` went on as the leader of an election with mask `mask`. -/
def Leads (L : Launch) (X : Execution) (mask g : Nat) : Prop :=
  ∃ j pc inst, X.Elect (g, j) pc mask inst (laneOf L g)

/-- Two threads of a warp that lead elections with one mask are one thread. -/
theorem Leads.eq {L : Launch} {X : Execution} (hok : ElectOk L X) {mask g h : Nat}
    (hw : SameWarp L g h) (hg : Leads L X mask g) (hh : Leads L X mask h) : g = h := by
  obtain ⟨j, pc, inst, he⟩ := hg
  obtain ⟨j', pc', inst', he'⟩ := hh
  exact selected_elect_thread_unique hok he he' hw rfl rfl

/-- Two distinct lanes of a warp polling one object at one position whose next position no
assumption selects with `uniPoll` are ordered in the execution-dependency order. -/
def PollOrdered (L : Launch) (K : Kernel) (A : List Assumption) (X : Execution) : Prop :=
  ∀ g h k k' pc m p p' ok ok' acq acq' sc sc', g < L.threads → h < L.threads → g ≠ h →
    SameWarp L g h → X.get (g, k) = some ⟨pc, .wait m p ok acq sc⟩ →
    X.get (h, k') = some ⟨pc, .wait m p' ok' acq' sc'⟩ → A.any (·.uniPoll (pc + 1)) = false →
    (∃ a, k < a ∧ DepBefore L K X (g, a) (h, k')) ∨
      (∃ a, k' < a ∧ DepBefore L K X (h, a) (g, k))

/-- Polls are ordered when every two distinct lanes either both lead an election of one mask
(impossible) or are ordered. -/
theorem PollOrdered.of_cases {L : Launch} {K : Kernel} {A : List Assumption} {X : Execution}
    (hok : ElectOk L X)
    (h : ∀ g h k k' pc m p p' ok ok' acq acq' sc sc', g < L.threads → h < L.threads → g ≠ h →
      SameWarp L g h → X.get (g, k) = some ⟨pc, .wait m p ok acq sc⟩ →
      X.get (h, k') = some ⟨pc, .wait m p' ok' acq' sc'⟩ → A.any (·.uniPoll (pc + 1)) = false →
      (∃ mask, Leads L X mask g ∧ Leads L X mask h) ∨
        (∃ a, k < a ∧ DepBefore L K X (g, a) (h, k')) ∨
        (∃ a, k' < a ∧ DepBefore L K X (h, a) (g, k))) :
    PollOrdered L K A X := by
  intro g h' k k' pc m p p' ok ok' acq acq' sc sc' hg hh hgh hw he he' hp
  rcases h g h' k k' pc m p p' ok ok' acq acq' sc sc' hg hh hgh hw he he' hp with
    ⟨mask, hl, hl'⟩ | hord
  · exact (hgh (Leads.eq hok hw hl hl')).elim
  · exact hord

/-- Instructions whose events can use an mbarrier object. -/
def objectOp : Op → Bool
  | .mbarInit .. | .mbarInval .. | .mbarArrive .. | .mbarWait .. | .cpTensor .. | .cpBulk ..
  | .asyncStore .. | .cpAsync .. | .cpAsyncArrive .. | .tcCommit .. | .clcTryCancel .. => true
  | _ => false

end

end PTX.V5.Domain

namespace PTX
export PTX.V5.Domain (issuesTo)
end PTX
