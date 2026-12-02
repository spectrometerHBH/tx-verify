-- SPDX-License-Identifier: Apache-2.0
module

import Mathlib.Tactic.IntervalCases
public import Kernels.Fp16Gemm8192.Proof.Contracts
public import Kernels.Fp16Gemm8192.Proof.Ref.CodeInst
public import Kernels.Fp16Gemm8192.Proof.Ref.Machine
public import Kernels.Fp16Gemm8192.Proof.Rings
public import Lemmas.V5.Frame
import Kernels.Fp16Gemm8192.Proof.Cert.Shard0
import Kernels.Fp16Gemm8192.Proof.Cert.Shard3
import Kernels.Fp16Gemm8192.Proof.Cert.Shard4
import Kernels.Fp16Gemm8192.Proof.Ref.MmaV5
import Kernels.Fp16Gemm8192.Proof.Ref.PrologueTrace
import Kernels.Fp16Gemm8192.Proof.Ref.PrologueV5

public section

/-! ## MmaCounts -/
namespace PTX.Kernels.Fp16Gemm8192.Proof
theorem fires_clcQuery_value {A : List Assumption} {L : Launch} {g pc : Nat} {t : TState}
    {q : ClcQuery} {dst src : Nat} {e : Event} {o : Option TState}
    {r0 : ClcResponse} (hr : t.regs src = some (.clc r0))
    (hf : Fires pc (eventTmpl A L g t (.clcQuery q dst (.reg src))) e o) :
    ∀ q' r, e.kind = .clcQuery q' r → r = r0 := by
  intro q' r hk
  simp only [eventTmpl, clcTmpl, readValue, readReg, hr, bind, Except.bind, pure,
    Except.pure] at hf
  split at hf <;> simp only [ofExec, Fires] at hf <;> rw [hf.1] at hk <;> cases hk
  rfl
open PTX PTX.Proof PTX.V5 PTX.V5.Core PTX.V5.Domain
noncomputable section
/-- The MMA thread's commits to the input empty barriers among `es`, summed by slot. -/
@[expose]
def mcount (L : Launch) (g : Nat) (es : List Event) : Nat :=
  ∑ s : Fin 4, es.countP (commitsTo (emptyAt L g s))

/-- The MMA thread's site against its commits `M` (so far): its K block is `M` modulo the task's
128 blocks. -/
@[expose]
def MmaCond (m : Mma.D) (M : Nat) : Prop :=
  match m.site with
  | .elect => M = 0
  | .clcWait | .clcLoad | .clcStatus | .clcFirst | .clcFence | .ack | .accWait => M % 128 = 0
  | .full s | .mma s _ | .commit s => M % 128 = m.q + s.val
  | .accCommit => 128 ≤ M ∧ M % 128 = 0
  | _ => True

theorem inputEmpty_emptyAt (L : Launch) (g : Nat) (s : Fin 4) :
    inputEmpty L (g / L.block) s.val = emptyAt L g s := by
  simp only [inputEmpty, Bar.loc, Bar.off, emptyAt, Nat.add_assoc]

theorem mmaCount_eq (L : Launch) (g : Nat) (es : List Event) : mmaCount L g es = mcount L g es := by
  unfold mmaCount mcount
  exact Finset.sum_congr rfl fun s _ => congrArg (fun m => es.countP (commitsTo m))
    (inputEmpty_emptyAt L g s)

/-- A commit on barrier `emptyAt s0` is a commit to slot `s0`'s empty barrier. -/
theorem countP_snoc_commit {L : Launch} {g : Nat} {pre : List Event} {e : Event} {s0 : Fin 4}
    (hk : e.kind = .tc (.commit (Mma.commitSpec L g s0))) (s : Fin 4) :
    (pre ++ [e]).countP (commitsTo (emptyAt L g s)) =
      pre.countP (commitsTo (emptyAt L g s)) + if s0 = s then 1 else 0 := by
  rw [commits_snoc, commitsTo_of_commitSpec hk]
  by_cases h : s0 = s <;> simp [h]

theorem mcount_snoc {L : Launch} {g : Nat} {pre : List Event} {e : Event} {r : Fin 4}
    (h : ∀ s : Fin 4, (pre ++ [e]).countP (commitsTo (emptyAt L g s)) =
      pre.countP (commitsTo (emptyAt L g s)) + if r = s then 1 else 0) :
    mcount L g (pre ++ [e]) = mcount L g pre + 1 := by
  unfold mcount
  simp only [h, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

/-- An event that is no commit to barrier `m` leaves its commit count unchanged. -/
theorem countP_snoc_none {m : Loc} {pre : List Event} {e : Event} (h : commitsTo m e = false) :
    (pre ++ [e]).countP (commitsTo m) = pre.countP (commitsTo m) := by
  rw [commits_snoc, h]
  simp

theorem mcount_snoc_none {L : Launch} {g : Nat} {pre : List Event} {e : Event}
    (h : ∀ s : Fin 4, commitsTo (emptyAt L g s) e = false) :
    mcount L g (pre ++ [e]) = mcount L g pre :=
  Finset.sum_congr rfl fun s _ => countP_snoc_none (h s)

/-- A wait on `l` is a successful poll of `m` exactly when it succeeds on `m`. -/
theorem okPoll_of_wait {m l : Loc} {e : Event} {p : Nat} {ok acq : Bool} {sc : MbarScope}
    (h : e.kind = .wait l p ok acq sc) : okPoll m e = (ok && decide (l = m)) := by
  obtain ⟨pc, k⟩ := e
  simp only at h
  subst h
  cases ok <;> simp [okPoll, sourceWaitSuccess]

/-- A wait is no commit. -/
theorem commitsTo_of_wait {m l : Loc} {e : Event} {p : Nat} {ok acq : Bool} {sc : MbarScope}
    (h : e.kind = .wait l p ok acq sc) : commitsTo m e = false :=
  commitsTo_of_notCommit fun sp hk => by rw [h] at hk; cases hk

/-- Barriers with different shared offsets are different locations. -/
theorem loc_ne {a b : Loc} (h : a.addr ≠ b.addr) : a ≠ b := fun e => h (congrArg Loc.addr e)

/-- The MMA thread's election event is a non-object event. -/
theorem elect_kind {L : Launch} {g : Nat} {d m' : Mma.D} {e : Event} (hs : d.site = .elect)
    (hn : Mma.next L g d e = some (some m')) : ∃ a b c, e.kind = .elect a b c := by
  obtain ⟨epc, ek⟩ := e
  obtain ⟨site, w, q, fp, ap, cp, r, x⟩ := d
  simp only at hs
  subst hs
  cases ek <;> simp [Mma.next] at hn ⊢

namespace Mma
variable {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat}
/-- Accumulator barrier `j` in thread `g`'s CTA (`full` or empty). -/
abbrev accBar (L : Launch) (g j : Nat) (full : Bool) : Loc :=
  Bar.loc L (g / L.block) ⟨.acc, j, full⟩

theorem accBar_eq (L : Launch) (g j : Nat) :
    accBar L g j false = ⟨.shared, g / L.block, L.sharedBase + 8 * j + 88⟩ := by
  simp only [accBar, Bar.loc, Bar.off]
  congr 1
  omega

theorem accBar_inj {a b : Nat} : accBar L g a false = accBar L g b false ↔ a = b := by
  rw [accBar_eq, accBar_eq]
  constructor
  · intro h
    have := congrArg Loc.addr h
    simp only at this
    omega
  · rintro rfl
    rfl

/-- Whether the MMA thread holds its accumulator: from the first full poll of a task to the
accumulator commit. -/
@[expose]
def holdsAcc (d : D) : Nat := match d.site with
  | .full _ | .mma _ _ | .commit _ | .accCommit => 1
  | _ => 0

/-- The event an MMA state fires, by its site: a poll (full, accumulator-empty or CLC response
barrier) or a commit (slot or accumulator); every other site fires neither. -/
@[expose]
def FiresAt (L : Launch) (g : Nat) (d : D) (e : Event) : Prop := match d.site with
  | .full s => ∃ ok acq sc, e.kind = .wait (fullOf L g s) d.fp ok acq sc
  | .accWait => ∃ ok acq sc, e.kind = .wait (accBar L g (d.w % 2) false) d.ap ok acq sc
  | .clcWait => ∃ p ok acq sc, e.kind = .wait ⟨.shared, g / L.block, L.sharedBase + 104⟩ p ok acq sc
  | .commit s => e.kind = .tc (.commit (commitSpec L g s))
  | .accCommit => e.kind = .tc (.commit (accSpec L g d.w))
  | _ => (∀ l p ok acq sc, e.kind ≠ .wait l p ok acq sc) ∧ ∀ sp, e.kind ≠ .tc (.commit sp)

/-- A site that polls nothing and commits nothing fires neither. -/
theorem others_event {t : TState} {ins : Instr} {e : Event} {o : Option TState} (s : Site)
    (hp : s.polls = false) (hcm : s.commits = false) (hc : kernel.code[s.pc]? = some ins)
    (hf : Fires s.pc (eventTmpl Prod L g t ins.op) e o) :
    (∀ l p ok acq sc, e.kind ≠ .wait l p ok acq sc) ∧ ∀ sp, e.kind ≠ .tc (.commit sp) :=
  ⟨notWait_of_op (code_notPoll s hp hc) hf,
    notCommit_fires s hcm hc hf⟩

/-- The event an MMA state fires is the event of its site (`FiresAt`). -/
theorem site_event {t : TState} {ins : Instr} {d : D} {e : Event} {o : Option TState}
    (hpre : Pre P L mem0) (hg : g < L.threads) (hi : Inv d) (hat : AtD L g d t)
    (hc : kernel.code[d.site.pc]? =
      some ins) (hf : Fires d.site.pc (eventTmpl Prod L g t ins.op) e o) :
    FiresAt L g d e := by
  obtain ⟨site, w, q, fp, ap, cp, r, x⟩ := d
  simp only at hi hat hc hf
  cases site with
  | full s =>
    obtain ⟨ok, acq, sc, he⟩ := full_event hpre s rfl hi hat hc hf
    exact ⟨ok, acq, sc, by rw [he]⟩
  | accWait =>
    obtain ⟨ok, acq, sc, he⟩ := accWait_event hpre rfl hi hat hc hf
    exact ⟨ok, acq, sc, by rw [he, accBar_eq]⟩
  | clcWait =>
    obtain ⟨p, ok, acq, sc, -, he⟩ :=
      clcWait_event (d := ⟨.clcWait, w, q, fp, ap, cp, r, x⟩) hpre rfl hat hc hf
    exact ⟨p, ok, acq, sc, by rw [he]⟩
  | commit s =>
    simp only [FiresAt]
    rw [commit_event (d := ⟨.commit s, w, q, fp, ap, cp, r, x⟩) hpre hg s rfl hat hc hf]
  | accCommit =>
    simp only [FiresAt]
    rw [accCommit_spec (d := ⟨.accCommit, w, q, fp, ap, cp, r, x⟩) hpre hg rfl hat hc hf]
  | _ => exact others_event _ rfl rfl hc hf

/-- The CLC response barrier of thread `g`'s CTA, which the CLC poll waits on. -/
abbrev respBar (L : Launch) (g : Nat) : Loc := Bar.loc L (g / L.block) ⟨.clc, 0, true⟩

/-- The response buffer of thread `g`'s CTA: the 16 bytes a CLC response is read from. -/
abbrev respLoc (L : Launch) (g : Nat) : Loc := ⟨.shared, g / L.block, L.sharedBase + 144⟩

theorem respBar_eq {L : Launch} {g : Nat} :
    respBar L g = ⟨.shared, g / L.block, L.sharedBase + 104⟩ := by
  simp [respBar, Bar.loc, Bar.off]

/-- The response barrier is no accumulator barrier. -/
theorem accBar_ne_respBar {L : Launch} {g j : Nat} (hj : j < 2) :
    accBar L g j false ≠ respBar L g := by
  intro h
  rw [accBar_eq, respBar_eq] at h
  have h' := congrArg Loc.addr h
  simp only at h'
  omega

/-- The response barrier is no slot's full barrier. -/
theorem fullOf_ne_respBar {L : Launch} {g : Nat} (s : Fin 4) : fullOf L g s ≠ respBar L g := by
  intro h
  rw [respBar_eq] at h
  have h' := congrArg Loc.addr h
  simp only at h'
  have := s.isLt
  omega

/-- The first CTA a response names, as the query's `x` register holds it (`none32` when none). -/
@[expose]
def firstOf (rr : ClcResponse) : Nat := (rr.firstCta.map fun c => c.1.toNat).getD Loader.none32

/-- Whether the thread's task has started: from its response poll to its accumulator commit. -/
@[expose]
def taskStarted (d : D) : Nat := match d.site with
  | .elect | .clcWait | .accCommit | .exitArrive | .exitWait | .exit => 0
  | _ => 1

/-- The trip's position inside its task: slot `s`'s block `q + s` at the trip's sites. -/
@[expose]
def taskPos (d : D) : Nat := match d.site with
  | .full s | .mma s _ | .commit s => d.q + s.val
  | _ => 0

/-- A site that is no election, response read or query, and not past the task loop. -/
@[expose]
def Site.Plain (s : Site) : Prop :=
  s ≠ .elect ∧ s ≠ .clcLoad ∧ s ≠ .clcStatus ∧ s ≠ .clcFirst ∧ s.done = false

/-- Event `j` of `es` is the latest successful response poll, and event `j + 1` reads `rr`. -/
@[expose]
def HeldRead (L : Launch) (g : Nat) (es : List Event) (rr : ClcResponse) : Prop :=
  ∃ j pc p acq sc pcr a bs, es[j]? = some ⟨pc, .wait (respBar L g) p true acq sc⟩ ∧
    es[j + 1]? = some ⟨pcr, .rd a bs⟩ ∧ a.loc = respLoc L g ∧ a.size = 16 ∧
    responseOf bs = some rr ∧
    okPolls (respBar L g) (es.take j) + 1 = okPolls (respBar L g) es

/-- A further event that is no response poll keeps the held response. -/
theorem HeldRead.snoc {L : Launch} {g : Nat} {es : List Event} {rr : ClcResponse} {e : Event}
    (h : HeldRead L g es rr) (he : okPoll (respBar L g) e = false) :
    HeldRead L g (es ++ [e]) rr := by
  obtain ⟨j, pc, p, acq, sc, pcr, a, bs, h1, h2, ha, hs, hr, hc⟩ := h
  have hlt : j + 1 < es.length := (List.getElem?_eq_some_iff.mp h2).1
  refine ⟨j, pc, p, acq, sc, pcr, a, bs, ?_, ?_, ha, hs, hr, ?_⟩
  · rw [List.getElem?_append_left (by omega)]
    exact h1
  · rw [List.getElem?_append_left hlt]
    exact h2
  · rw [List.take_append_of_le_length (by omega), okPolls_snoc, he, Nat.add_zero]
    exact hc

/-- A read of the response, right after the latest response poll `pe`, holds the response. -/
theorem HeldRead.of_read {L : Launch} {g : Nat} {es : List Event} {rr : ClcResponse} {pe e : Event}
    {p : Nat} {acq : Bool} {sc : MbarScope} {a : Acc} {bs : List (Option Byte)}
    (hl : es.getLast? = some pe) (hpe : pe.kind = .wait (respBar L g) p true acq sc)
    (hk : e.kind = .rd a bs) (ha : a.loc = respLoc L g) (hs : a.size = 16)
    (hr : responseOf bs = some rr) : HeldRead L g (es ++ [e]) rr := by
  obtain ⟨ys, rfl⟩ := List.getLast?_eq_some_iff.mp hl
  obtain ⟨pc, k⟩ := pe
  obtain ⟨epc, ek⟩ := e
  simp only at hpe hk
  subst hpe hk
  refine ⟨ys.length, pc, p, acq, sc, epc, a, bs, ?_, ?_, ha, hs, hr, ?_⟩
  · simp
  · simp
  · rw [List.take_append_of_le_length (by simp), List.take_append_of_le_length le_rfl,
      List.take_length, okPolls_snoc, okPolls_snoc, okPoll_of_rd (e := ⟨epc, .rd a bs⟩) rfl,
      okPoll_of_wait (e := ⟨pc, _⟩) rfl]
    simp

/-- A response that names no first CTA is answered by `none32`. -/
theorem firstOf_of_not {rr : ClcResponse} (h : ¬ rr.firstCta.isSome = true) :
    firstOf rr = Loader.none32 := by
  unfold firstOf
  cases hc : rr.firstCta with
  | none => rfl
  | some c => simp [hc] at h

/-- The event at index `i` of a trace reads, from the response buffer, a response that claims a
CTA. -/
@[expose]
def CbReadClaims (L : Launch) (g : Nat) (es : List Event) (i : Nat) : Prop :=
  ∃ pcr a bs rr, es[i]? = some ⟨pcr, .rd a bs⟩ ∧ a.loc = respLoc L g ∧ a.size = 16 ∧
    responseOf bs = some rr ∧ Loader.claims rr

theorem cbOkPolls_take_le (m : Loc) (es : List Event) {k k' : Nat} (h : k ≤ k') :
    okPolls m (es.take k) ≤ okPolls m (es.take k') := by
  unfold okPolls
  exact (List.take_sublist_take_left (l := es) h).countP_le

theorem cbPoll_succ {m : Loc} {es : List Event} {j : Nat} {e : Event}
    (hj : es[j]? = some e) (hp : okPoll m e = true) :
    okPolls m (es.take (j + 1)) = okPolls m (es.take j) + 1 := by
  unfold okPolls
  rw [List.take_add_one, List.countP_append]
  simp [hj, hp]

/-- Two successful polls with the same number of earlier polls are the same index. -/
theorem cbPoll_index_eq {m : Loc} {es : List Event} {j j' : Nat} {e e' : Event}
    (hj : es[j]? = some e) (hp : okPoll m e = true)
    (hj' : es[j']? = some e') (hp' : okPoll m e' = true)
    (h : okPolls m (es.take j) = okPolls m (es.take j')) : j = j' := by
  rcases lt_trichotomy j j' with hlt | heq | hgt
  · have h1 := cbPoll_succ (m := m) hj hp
    have h2 := cbOkPolls_take_le m es (show j + 1 ≤ j' from hlt)
    omega
  · exact heq
  · have h1 := cbPoll_succ (m := m) hj' hp'
    have h2 := cbOkPolls_take_le m es (show j' + 1 ≤ j from hgt)
    omega

/-- Appending an event that is no successful response poll keeps the claimed reads of the polls
that are not the latest. -/
theorem claimsBefore_snoc_no {L : Launch} {g : Nat} {es : List Event} {e : Event}
    (hC : ∀ j pc p acq sc, es[j]? = some ⟨pc, .wait (respBar L g) p true acq sc⟩ →
      okPolls (respBar L g) (es.take j) + 1 < okPolls (respBar L g) es →
        CbReadClaims L g es (j + 1))
    (hn : okPoll (respBar L g) e = false) :
    ∀ j pc p acq sc, (es ++ [e])[j]? = some ⟨pc, .wait (respBar L g) p true acq sc⟩ →
      okPolls (respBar L g) ((es ++ [e]).take j) + 1 < okPolls (respBar L g) (es ++ [e]) →
      CbReadClaims L g (es ++ [e]) (j + 1) := by
  intro j pc p acq sc hj hcount
  have hlen : j < (es ++ [e]).length := (List.getElem?_eq_some_iff.mp hj).1
  have hjlt : j < es.length := by
    by_contra hge
    have hjeq : j = es.length := by simp at hlen; omega
    subst hjeq
    have hsome : (es ++ [e])[es.length]? = some e := by simp
    rw [hsome] at hj
    have he2 : e = ⟨pc, .wait (respBar L g) p true acq sc⟩ := Option.some.inj hj
    rw [he2] at hn
    simp [okPoll, sourceWaitSuccess] at hn
  have hj' : es[j]? = some ⟨pc, .wait (respBar L g) p true acq sc⟩ := by
    rw [← List.getElem?_append_left hjlt]; exact hj
  have htake : (es ++ [e]).take j = es.take j := List.take_append_of_le_length hjlt.le
  have hok : okPolls (respBar L g) (es ++ [e]) = okPolls (respBar L g) es := by
    rw [okPolls_snoc, hn]; simp
  rw [htake, hok] at hcount
  obtain ⟨pcr, a, bs, rr, hrd, ha, hs, hr, hcl⟩ := hC j pc p acq sc hj' hcount
  refine ⟨pcr, a, bs, rr, ?_, ha, hs, hr, hcl⟩
  have hlt1 : j + 1 < es.length := (List.getElem?_eq_some_iff.mp hrd).1
  rw [List.getElem?_append_left hlt1]
  exact hrd

/-- The counting invariant of an MMA state `d` after the events `es`. Besides the input-ring counts
and the accumulator counts, it keeps the response: the task's blocks against the response polls,
the response the state holds with its read, and the exit's claim. -/
structure Counts (L : Launch) (g : Nat) (d : D) (es : List Event) : Prop where
  /-- The commits to each slot's empty barrier, with the pending commit, are its full polls. -/
  commit : ∀ s : Fin 4, es.countP (commitsTo (emptyAt L g s)) +
    (if pendingCommit d s then 1 else 0) = okPolls (fullOf L g s) es
  /-- The full polls have the parity of the trip (`polledFull`). -/
  full : d.site.done = false → ∀ s : Fin 4, okPolls (fullOf L g s) es % 2 = polledFull d s % 2
  /-- The accumulator commits, with the held accumulator, are the accumulator polls. -/
  acc : ∀ j, j < 2 → es.countP (commitsTo (accBar L g j true)) +
    (if j = d.w % 2 then holdsAcc d else 0) = okPolls (accBar L g j false) es
  /-- The accumulator commits of the thread's own buffer, with the accumulator commit it is making,
  are its commits to the input empty barriers over 128: one accumulator per completed task. -/
  accRound : es.countP (commitsTo (accBar L g (d.w % 2) true)) +
    (if d.site = .accCommit then 1 else 0) = mcount L g es / 128
  /-- The accumulator polls have the parity after the held accumulator. -/
  accPar : d.site ≠ .elect → d.site.done = false →
    okPolls (accBar L g (d.w % 2) false) es % 2 = (d.ap + 1 + holdsAcc d) % 2
  /-- Before the election the thread has no event but the prologue's. -/
  elect : d.site = .elect → Quiet es
  /-- The commits go round the four slots. -/
  rank : ∀ s : Fin 4, es.countP (commitsTo (emptyAt L g s)) = (mcount L g es + 3 - s.val) / 4
  /-- The site fixes the commits modulo the task. -/
  cond : MmaCond d (mcount L g es)
  /-- The K block is a multiple of four. -/
  q4 : d.q % 4 = 0
  /-- A started task is 128 blocks, less the trip's position. -/
  task : 128 * okPolls (respBar L g) es + taskPos d = mcount L g es + 128 * taskStarted d
  /-- A state that reads the response has polled it last. -/
  polled : d.site = .clcLoad → ∃ e' p acq sc, es.getLast? = some e' ∧
    e'.kind = .wait (respBar L g) p true acq sc
  /-- After a response poll, the state holds the response of the latest poll and its read. -/
  held : d.site ≠ .clcLoad → 0 < okPolls (respBar L g) es → ∃ rr, d.resp = .clc rr ∧
    HeldRead L g es rr ∧ (d.site ≠ .clcStatus → d.site ≠ .clcFirst → d.x = firstOf rr) ∧
    (d.site.done = true → d.x = Loader.none32)
  /-- A state past the task loop has polled the response or lost the election. -/
  exitPoll : d.site.done = true → 0 < okPolls (respBar L g) es ∨ Loader.leader L g = false ∨
    ∃ e ∈ es, ∃ mask inst l, e.kind = .elect mask inst l ∧ l ≠ laneOf L g
  /-- At the CLC poll after a response poll, the state's first CTA is the previous task's, which
  claims. -/
  entryX : d.site = .clcWait → 0 < okPolls (respBar L g) es → d.x ≠ Loader.none32
  /-- A successful response poll that is not the latest one is followed by a read that claims a
  CTA. -/
  claimsBefore : ∀ j pc p acq sc, es[j]? = some ⟨pc, .wait (respBar L g) p true acq sc⟩ →
    okPolls (respBar L g) (es.take j) + 1 < okPolls (respBar L g) es → CbReadClaims L g es (j + 1)

/-- A successful response poll at the CLC poll site: the earlier latest poll's read claims a CTA,
since
the state holds the first CTA of its response and that CTA is not none. -/
theorem claimsBefore_snoc_poll {L : Launch} {g : Nat} {m : D} {pre : List Event}
    (hC : Counts L g m pre) (hm : m.site = .clcWait)
    (e : Event) (hok : okPoll (respBar L g) e = true) :
    ∀ j pc' p' acq' sc', (pre ++ [e])[j]? = some ⟨pc', .wait (respBar L g) p' true acq' sc'⟩ →
      okPolls (respBar L g) ((pre ++ [e]).take j) + 1 < okPolls (respBar L g) (pre ++ [e]) →
      CbReadClaims L g (pre ++ [e]) (j + 1) := by
  intro j pc' p' acq' sc' hj hcount
  have hokS : okPolls (respBar L g) (pre ++ [e]) = okPolls (respBar L g) pre + 1 := by
    rw [okPolls_snoc, hok]; simp
  have hlen : j < (pre ++ [e]).length := (List.getElem?_eq_some_iff.mp hj).1
  have hjlt : j < pre.length := by
    by_contra hge
    have hjeq : j = pre.length := by simp at hlen; omega
    subst hjeq
    rw [List.take_append_of_le_length le_rfl, List.take_length, hokS] at hcount
    omega
  have hj' : pre[j]? = some ⟨pc', .wait (respBar L g) p' true acq' sc'⟩ := by
    rw [← List.getElem?_append_left hjlt]; exact hj
  have htake : (pre ++ [e]).take j = pre.take j := List.take_append_of_le_length hjlt.le
  rw [htake, hokS] at hcount
  have hpos : 0 < okPolls (respBar L g) pre := by omega
  obtain ⟨rr, hres, hHR, hxr, -⟩ := hC.held (by rw [hm]; simp) hpos
  obtain ⟨j0, pc0, p0, acq0, sc0, pcr0, a0, bs0, hj0, hrd0, ha0, hs0, hr0, hcnt0⟩ := hHR
  rcases Nat.lt_or_ge (okPolls (respBar L g) (pre.take j) +
    1) (okPolls (respBar L g) pre) with hlt | hge
  · obtain ⟨pcr, a, bs, rr', hrd, ha, hs, hr, hcl⟩ :=
      hC.claimsBefore j pc' p' acq' sc' hj' hlt
    refine ⟨pcr, a, bs, rr', ?_, ha, hs, hr, hcl⟩
    have hlt1 : j + 1 < pre.length := (List.getElem?_eq_some_iff.mp hrd).1
    rw [List.getElem?_append_left hlt1]
    exact hrd
  · have heq : okPolls (respBar L g) (pre.take j) = okPolls (respBar L g) (pre.take j0) := by
      omega
    have hjj0 : j = j0 :=
      cbPoll_index_eq hj' (by simp [okPoll, sourceWaitSuccess]) hj0
        (by simp [okPoll, sourceWaitSuccess]) heq
    subst hjj0
    have hxne := hC.entryX hm hpos
    have hxf := hxr (by rw [hm]; simp) (by rw [hm]; simp)
    have hf : firstOf rr ≠ Loader.none32 := by
      rw [← hxf]; exact hxne
    refine ⟨pcr0, a0, bs0, rr, ?_, ha0, hs0, hr0, hf⟩
    have hlt1 : j + 1 < pre.length := (List.getElem?_eq_some_iff.mp hrd0).1
    rw [List.getElem?_append_left hlt1]
    exact hrd0

/-- An event that polls no barrier and commits to none: no count of the MMA thread moves on it. -/
@[expose]
def NoCount (e : Event) : Prop := ∀ m : Loc, okPoll m e = false ∧ commitsTo m e = false

theorem noCount_of_other {e : Event}
    (h : (∀ l p ok acq sc, e.kind ≠ .wait l p ok acq sc) ∧ ∀ sp, e.kind ≠ .tc (.commit sp)) :
    NoCount e :=
  fun _ => ⟨okPoll_notWait h.1, commitsTo_of_notCommit h.2⟩

theorem noCount_of_wait_false {l : Loc} {e : Event} {p : Nat} {acq : Bool} {sc : MbarScope}
    (he : e.kind = .wait l p false acq sc) : NoCount e :=
  fun m => ⟨by rw [okPoll_of_wait he]; simp, commitsTo_of_wait he⟩

/-- A step from a plain site that polls no response barrier keeps the held response. -/
theorem held_keep {m m' : D} {pre : List Event} {e : Event} (hC : Counts L g m pre)
    (hR : okPoll (respBar L g) e = false) (hpm : m.site.Plain := by simp [Site.Plain, Site.done])
    (hd' : m'.site.done = false := by simp [Site.done]) (hr : m'.resp = m.resp := by rfl)
    (hx : m'.x = m.x := by rfl) :
    m'.site ≠ .clcLoad → 0 < okPolls (respBar L g) (pre ++ [e]) → ∃ rr,
      m'.resp = .clc rr ∧ HeldRead L g (pre ++ [e]) rr ∧
      (m'.site ≠ .clcStatus → m'.site ≠ .clcFirst → m'.x = firstOf rr) ∧
      (m'.site.done = true → m'.x = Loader.none32) := by
  intro _ hpos
  have hpos' : 0 < okPolls (respBar L g) pre := by simpa [okPolls_snoc, hR] using hpos
  obtain ⟨rr, hr0, hH0, hx0, -⟩ := hC.held hpm.2.1 hpos'
  exact ⟨rr, hr.trans hr0, HeldRead.snoc hH0 hR,
    fun _ _ => hx.trans (hx0 hpm.2.2.1 hpm.2.2.2.1), fun h => by rw [hd'] at h; cases h⟩

/-- An event that commits to no accumulator and changes no input commit count keeps the accumulator
round, when neither state is an accumulator commit. -/
theorem accRound_frame {m m' : D} {pre : List Event} {e : Event} (hC : Counts L g m pre)
    (hm : m.site ≠ .accCommit) (hm' : m'.site ≠ .accCommit) (hw : m'.w = m.w)
    (hA : ∀ j, j < 2 → commitsTo (accBar L g j true) e = false)
    (hM : mcount L g (pre ++ [e]) = mcount L g pre) :
    (pre ++ [e]).countP (commitsTo (accBar L g (m'.w % 2) true)) +
      (if m'.site = .accCommit then 1 else 0) = mcount L g (pre ++ [e]) / 128 := by
  have h := hC.accRound
  rw [hw, countP_snoc_none (hA _ (Nat.mod_lt _ (by decide))), hM]
  simp only [hm, hm', ↓reduceIte, Nat.add_zero] at h ⊢
  exact h

/-- One more event `e` of an MMA run: each count moves by the event's own delta, and the new state's
counted facts follow from the old ones; the trivial side conditions default to their tactics. -/
theorem Counts.step {m m' : D} {pre : List Event} {e : Event} (hC : Counts L g m pre)
    (hp : ∀ s : Fin 4, (if pendingCommit m' s then 1 else 0) +
      (if commitsTo (emptyAt L g s) e then 1 else 0) =
      (if pendingCommit m s then 1 else 0) + if okPoll (fullOf L g s) e then 1 else 0)
    (hf : m'.site.done = false → ∀ s : Fin 4,
      (polledFull m s + if okPoll (fullOf L g s) e then 1 else 0) % 2 = polledFull m' s % 2)
    (hh : ∀ j, j < 2 → (if commitsTo (accBar L g j true) e then 1 else 0) +
      (if j = m.w % 2 then holdsAcc m' else 0) =
      (if okPoll (accBar L g j false) e then 1 else 0) + if j = m.w % 2 then holdsAcc m else 0)
    (ha : m'.site.done = false → (m.ap + 1 + holdsAcc m +
      if okPoll (accBar L g (m.w % 2) false) e then 1 else 0) % 2 = (m'.ap + 1 + holdsAcc m') % 2)
    (hr : ∀ s : Fin 4, (pre ++ [e]).countP (commitsTo (emptyAt L g s)) =
      (mcount L g (pre ++ [e]) + 3 - s.val) / 4)
    (hcond : MmaCond m' (mcount L g (pre ++ [e])))
    (hq4 : m'.q % 4 = 0)
    (ht : 128 * okPolls (respBar L g) (pre ++ [e]) + taskPos m' =
      mcount L g (pre ++ [e]) + 128 * taskStarted m')
    (hH : m'.site ≠ .clcLoad → 0 < okPolls (respBar L g) (pre ++ [e]) → ∃ rr,
      m'.resp = .clc rr ∧ HeldRead L g (pre ++ [e]) rr ∧
      (m'.site ≠ .clcStatus → m'.site ≠ .clcFirst → m'.x = firstOf rr) ∧
      (m'.site.done = true → m'.x = Loader.none32))
    (hm : m.site ≠ .elect := by simp) (hm' : m'.site ≠ .elect := by simp)
    (hd : m'.site.done = false → m.site.done = false := by simp [Site.done])
    (hw : m'.w = m.w := by rfl)
    (hP : m'.site = .clcLoad → ∃ e' p acq sc, (pre ++ [e]).getLast? = some e' ∧
      e'.kind = .wait (respBar L g) p true acq sc := by intro h; simp at h)
    (hE : m'.site.done = true → 0 < okPolls (respBar L g) (pre ++ [e]) ∨
      Loader.leader L g = false ∨ ∃ e' ∈ pre ++ [e], ∃ mask inst l,
        e'.kind = .elect mask inst l ∧ l ≠ laneOf L g := by intro h; simp [Site.done] at h)
    (hAR : (pre ++ [e]).countP (commitsTo (accBar L g (m'.w % 2) true)) +
      (if m'.site = .accCommit then 1 else 0) = mcount L g (pre ++ [e]) / 128)
    (hEX : m'.site = .clcWait → 0 < okPolls (respBar L g) (pre ++ [e]) → m'.x ≠ Loader.none32 := by
      intro h; simp at h)
    (hCB : ∀ j pc p acq sc, (pre ++ [e])[j]? = some ⟨pc, .wait (respBar L g) p true acq sc⟩ →
      okPolls (respBar L g) ((pre ++ [e]).take j) + 1 < okPolls (respBar L g) (pre ++ [e]) →
      CbReadClaims L g (pre ++ [e]) (j + 1)) :
    Counts L g m' (pre ++ [e]) :=
  { commit := fun s => by
      rw [commits_snoc, okPolls_snoc]
      have h1 := hC.commit s
      have h2 := hp s
      omega
    full := fun hd' s => by
      rw [okPolls_snoc]
      have h1 := hC.full (hd hd') s
      have h2 := hf hd' s
      omega
    acc := fun j hj => by
      rw [commits_snoc, okPolls_snoc, hw]
      have h1 := hC.acc j hj
      have h2 := hh j hj
      omega
    accPar := fun _ hd' => by
      rw [okPolls_snoc, hw]
      have h1 := hC.accPar hm (hd hd')
      have h2 := ha hd'
      omega
    elect := fun h => absurd h hm'
    rank := hr
    cond := hcond
    q4 := hq4
    task := ht
    polled := hP
    held := hH
    exitPoll := hE
    accRound := hAR
    entryX := hEX
    claimsBefore := hCB }

/-- A `NoCount` event between plain sites keeps the response, the first CTA and the counted
facts. -/
theorem Counts.frame {m m' : D} {pre : List Event} {e : Event} (hC : Counts L g m pre)
    (hS : NoCount e) (hq4 : m'.q % 4 = 0)
    (hpm : m.site.Plain := by simp [Site.Plain, Site.done])
    (hpm' : m'.site.Plain := by simp [Site.Plain, Site.done])
    (hp : ∀ s : Fin 4, pendingCommit m' s = pendingCommit m s := by
      intro s; simp [pendingCommit])
    (hf : ∀ s : Fin 4, polledFull m' s = polledFull m s := by intro s; simp [polledFull, past])
    (hh : holdsAcc m' = holdsAcc m := by rfl) (hw : m'.w = m.w := by rfl)
    (ha : m'.ap = m.ap := by rfl)
    (ht : taskPos m' = taskPos m ∧ taskStarted m' = taskStarted m := by constructor <;> rfl)
    (hr : m'.resp = m.resp := by rfl) (hx : m'.x = m.x := by rfl)
    (hcond : MmaCond m' (mcount L g pre) := by simpa [MmaCond] using hC.cond)
    (hm : m.site ≠ .accCommit := by simp) (hm' : m'.site ≠ .accCommit := by simp)
    (hEXf : m'.site = .clcWait → 0 < okPolls (respBar L g) (pre ++ [e]) → m'.x ≠ Loader.none32 := by
      intro h; simp at h) :
    Counts L g m' (pre ++ [e]) := by
  have h0 : ∀ l : Loc, okPoll l e = false := fun l => (hS l).1
  have h0' : ∀ l : Loc, commitsTo l e = false := fun l => (hS l).2
  have hM : mcount L g (pre ++ [e]) = mcount L g pre := mcount_snoc_none fun _ => h0' _
  refine Counts.step hC (fun s => by simp [h0, h0', hp s]) (fun _ s => by simp [h0, hf s])
    (fun j _ => by simp [h0, h0', hh]) (fun _ => by simp [h0, ha, hh])
    (fun s => by rw [countP_snoc_none (h0' _), hM]; exact hC.rank s)
    (by rw [hM]; exact hcond) hq4
    (by rw [okPolls_snoc, h0, hM, ht.1, ht.2]; simp only [Bool.false_eq_true, ↓reduceIte,
      Nat.add_zero]; exact hC.task)
    (held_keep hC (h0 _) hpm hpm'.2.2.2.2 hr hx)
    (hm := hpm.1) (hm' := hpm'.1) (hd := fun _ => hpm.2.2.2.2) (hw := hw)
    (hP := fun h => absurd h hpm'.2.1)
    (hE := fun h => by rw [hpm'.2.2.2.2] at h; cases h)
    (hAR := accRound_frame hC hm hm' hw (fun j _ => (hS _).2) hM)
    (hCB := claimsBefore_snoc_no hC.claimsBefore (h0 (respBar L g)))
    (hEX := hEXf)

/-- The counts of a state after a quiet history, when its counted data is zero. -/
theorem counts_quiet {m : D} {es : List Event} (hQ : Quiet es)
    (hs : m.site = .clcWait ∧ m.fp = 0 ∧ m.ap = 1 ∨ m.site = .exitArrive ∨ m.site = .elect)
    (hq : m.q % 4 = 0)
    (hx : m.site.done = true → Loader.leader L g = false ∨ ∃ e ∈ es, ∃ mask inst l,
      e.kind = .elect mask inst l ∧ l ≠ laneOf L g) : Counts L g m es := by
  have h0 : ∀ s : Fin 4, es.countP (commitsTo (emptyAt L g s)) = 0 := fun s => (hQ _).2.2.1
  have hF : ∀ s : Fin 4, okPolls (fullOf L g s) es = 0 := fun s => (hQ _).1
  have hA : ∀ j, okPolls (accBar L g j false) es = 0 := fun j => (hQ _).1
  have hAc : ∀ j, es.countP (commitsTo (accBar L g j true)) = 0 := fun j => (hQ _).2.2.1
  have hO : okPolls (respBar L g) es = 0 := (hQ _).1
  have hM : mcount L g es = 0 := Finset.sum_eq_zero fun s _ => h0 s
  have hpend : ∀ s, pendingCommit m s = false := fun s => by
    rcases hs with ⟨h, -⟩ | h | h <;> simp [pendingCommit, h]
  have hhold : holdsAcc m = 0 := by rcases hs with ⟨h, -⟩ | h | h <;> simp [holdsAcc, h]
  have hpf : ∀ s : Fin 4, m.site.done = false → polledFull m s % 2 = 0 := by
    intro s hd
    rcases hs with ⟨h, hfp, -⟩ | h | h
    · simp [polledFull, past, h, hfp]
    · simp [Site.done, h] at hd
    · simp [polledFull, h]
  exact
    { commit := fun s => by rw [h0 s, hpend s, hF s]; simp
      full := fun hd s => by rw [hF s, hpf s hd]
      acc := fun j _ => by rw [hAc j, hhold, hA j]; simp
      accPar := fun hne hd => by
        rw [hA _, hhold]
        rcases hs with ⟨h, -, hap⟩ | h | h
        · simp [hap]
        · simp [Site.done, h] at hd
        · exact absurd h hne
      elect := fun _ => hQ
      rank := fun s => by rw [h0 s, hM]; have := s.isLt; omega
      cond := by rw [hM]; rcases hs with ⟨h, -, -⟩ | h | h <;> simp [MmaCond, h]
      q4 := hq
      task := by
        rw [hO, hM]
        rcases hs with ⟨h, -, -⟩ | h | h <;> simp [taskPos, taskStarted, h]
      polled := fun h => by
        rcases hs with ⟨h', -, -⟩ | h' | h' <;> simp [h'] at h
      held := fun _ hpos => by rw [hO] at hpos; omega
      exitPoll := fun hd => Or.inr (hx hd)
      accRound := by rw [hAc, hM]; rcases hs with ⟨h, -, -⟩ | h | h <;> simp [h]
      entryX := fun _ hpos => by rw [hO] at hpos; omega
      claimsBefore := fun _ _ _ _ _ _ hcount => by rw [hO] at hcount; omega }

/-- One step of an MMA run keeps the counting invariant, by cases on the site (`site_event`). -/
theorem counts_step {t : TState} {ins : Instr} {m m' : D} {pre : List Event} {e : Event}
    {o : Option TState} (hpre : Pre P L mem0) (hg : g < L.threads) (hi : Inv m) (hq : QReset m)
    (hC : Counts L g m pre) (hat : AtD L g m t)
    (hc : kernel.code[m.site.pc]? = some ins)
    (hfire : Fires m.site.pc (eventTmpl Prod L g t ins.op) e o)
    (hn : next L g m e = some (some m')) : Counts L g m' (pre ++ [e]) := by
  have hF := site_event hpre hg hi hat hc hfire
  have hq4 : m.q % 4 = 0 := hi.q4
  have hfp : m.fp < 2 := hi.fp
  have hap : m.ap < 2 := hi.ap
  have hq128 : m.q < 128 := hi.q
  obtain ⟨site, w, q, fp, ap, cp, r, x⟩ := m
  simp only at hq4 hfp hap hq128 hC hq hF hn hat
  have hbase := hpre.sharedRange
  unfold sharedBytes at hbase
  cases site with
  | elect =>
    obtain ⟨a, b, c, hk⟩ := elect_kind rfl hn
    have hnot : ¬ ObjectKind e.kind := by rw [hk]; exact fun h => h
    have hQ' : Quiet (pre ++ [e]) := Quiet.snoc (hC.elect rfl) fun l => quiet_of_kind hnot l
    simp only [next, hk] at hn
    split_ifs at hn with hl
    · obtain rfl := Option.some.inj (Option.some.inj hn)
      exact counts_quiet hQ' (Or.inl ⟨rfl, rfl, rfl⟩) rfl (fun h => absurd h (by simp [Site.done]))
    · obtain rfl := Option.some.inj (Option.some.inj hn)
      exact counts_quiet hQ' (Or.inr (Or.inl rfl)) hq4 fun _ =>
        Or.inr ⟨e, List.mem_append_right _ (List.mem_singleton.mpr rfl), a, b, c, hk,
          fun h => hl h.symm⟩
  | clcWait =>
    simp only [FiresAt] at hF
    obtain ⟨p, ok, acq, sc, he⟩ := hF
    simp only [next, he] at hn
    cases ok
    · obtain rfl := Option.some.inj (Option.some.inj hn)
      exact Counts.frame hC (noCount_of_wait_false he) hq4 (hEXf := fun _ hp =>
        hC.entryX rfl (by rw [okPolls_snoc, okPoll_of_wait he] at hp; simpa using hp))
    · obtain rfl := Option.some.inj (Option.some.inj hn)
      have hne : ∀ s : Fin 4, (⟨.shared, g / L.block, L.sharedBase + 104⟩ : Loc) ≠ fullOf L g s :=
        fun s => loc_ne (by simp only; have := s.isLt; omega)
      have hne' : ∀ j, j < 2 → (⟨.shared, g / L.block, L.sharedBase + 104⟩ : Loc) ≠
          accBar L g j false := fun j hj => loc_ne (by rw [accBar_eq]; simp only; omega)
      have hF0 : ∀ s : Fin 4, okPoll (fullOf L g s) e = false := fun s => by
        rw [okPoll_of_wait he]; simp [hne s]
      have hA0 : ∀ j, j < 2 → okPoll (accBar L g j false) e = false := fun j hj => by
        rw [okPoll_of_wait he]; simp [hne' j hj]
      have hok : okPoll (respBar L g) e = true := by rw [okPoll_of_wait he, respBar_eq]; simp
      have hM : mcount L g (pre ++ [e]) = mcount L g pre :=
        mcount_snoc_none fun _ => commitsTo_of_wait he
      refine Counts.step (hEX := fun h => absurd h (by simp)) (hCB :=
        claimsBefore_snoc_poll hC rfl e (by rw [okPoll_of_wait he, respBar_eq]; simp)) (hAR :=
          accRound_frame hC (by simp) (by simp) rfl (fun j _ =>
            commitsTo_of_wait he) hM) hC (fun s => by simp [pendingCommit, commitsTo_of_wait he,
              hF0 s])
        (fun _ s => by simp [polledFull, past, hF0 s])
        (fun j hj => by simp [holdsAcc, commitsTo_of_wait he, hA0 j hj])
        (fun _ => by simp [holdsAcc, hA0 (w % 2) (Nat.mod_lt _ (by decide))])
        (fun s => by rw [countP_snoc_none (commitsTo_of_wait he), hM]; exact hC.rank s)
        (by rw [hM]; simpa [MmaCond] using hC.cond) hq4
        (by rw [okPolls_snoc, hok, hM]; have := hC.task; simp [taskPos, taskStarted] at this ⊢
            omega)
        (fun h => (h (by simp)).elim)
        (hP := fun _ => ⟨e, p, acq, sc, by simp, by rw [he, respBar_eq]⟩)
  | clcLoad =>
    simp only [FiresAt] at hF
    obtain ⟨a, bs, hk, ha, hs⟩ := clcLoad_event hpre rfl hat hc hfire
    simp only [next] at hn
    rw [hk] at hn
    simp only [Option.map_eq_some_iff, Option.some.injEq] at hn
    obtain ⟨rr, hrr, rfl⟩ := hn
    obtain ⟨pe, p, acq, sc, hl, hpe⟩ := hC.polled rfl
    have hS := noCount_of_other hF
    have h0 : ∀ l : Loc, okPoll l e = false := fun l => (hS l).1
    have h0' : ∀ l : Loc, commitsTo l e = false := fun l => (hS l).2
    have hM : mcount L g (pre ++ [e]) = mcount L g pre := mcount_snoc_none fun _ => h0' _
    refine Counts.step (hCB := claimsBefore_snoc_no hC.claimsBefore (h0 _)) (hAR :=
      accRound_frame hC (by simp) (by simp) rfl (fun j _ => h0' _) hM) hC (fun s => by
        simp [pendingCommit, h0, h0'])
      (fun _ s => by simp [polledFull, past, h0])
      (fun j _ => by simp [holdsAcc, h0, h0']) (fun _ => by simp [holdsAcc, h0])
      (fun s => by rw [countP_snoc_none (h0' _), hM]; exact hC.rank s)
      (by rw [hM]; simpa [MmaCond] using hC.cond) hq4
      (by rw [okPolls_snoc, h0, hM]; simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
          have := hC.task; simp [taskPos, taskStarted] at this ⊢; omega)
      (fun _ _ => ⟨rr, rfl, HeldRead.of_read hl hpe hk ha hs hrr, fun h _ => absurd rfl h,
        fun h => absurd h (by simp [Site.done])⟩)
  | clcStatus =>
    simp only [FiresAt] at hF
    obtain rfl := Option.some.inj (hc.symm.trans Cert.Shard3.code_clc_5)
    obtain ⟨q', r', hk⟩ : ∃ q' r', e.kind = .clcQuery q' r' := by
      cases hk : e.kind with
      | clcQuery q' r' => exact ⟨q', r', rfl⟩
      | _ => simp [next, hk] at hn
    simp only [next, hk, Option.some.injEq] at hn
    subst hn
    have hS := noCount_of_other hF
    have h0 : ∀ l : Loc, okPoll l e = false := fun l => (hS l).1
    have h0' : ∀ l : Loc, commitsTo l e = false := fun l => (hS l).2
    have hM : mcount L g (pre ++ [e]) = mcount L g pre := mcount_snoc_none fun _ => h0' _
    have hpos : 0 < okPolls (respBar L g) pre := by
      have := hC.task
      simp only [taskPos, taskStarted] at this
      omega
    obtain ⟨rr, hr0, hH0, hx0, -⟩ := hC.held (by simp) hpos
    have hr8 : t.regs rClcResp = some (.clc rr) := hat.2.2.2.2.2.2.trans (congrArg some hr0)
    have hpay : r' = rr := fires_clcQuery_value hr8 hfire q' r' hk
    by_cases hfi : r'.firstCta.isSome = true
    · simp only [hfi, ↓reduceIte]
      refine Counts.step (hCB := claimsBefore_snoc_no hC.claimsBefore
        (okPoll_notWait (fun l p ok acq sc => by rw [hk]; simp))) (hAR :=
          accRound_frame hC (by simp) (by simp) rfl (fun j _ => h0' _) hM) hC (fun s => by
            simp [pendingCommit, h0, h0'])
        (fun _ s => by simp [polledFull, past, h0])
        (fun j _ => by simp [holdsAcc, h0, h0']) (fun _ => by simp [holdsAcc, h0])
        (fun s => by rw [countP_snoc_none (h0' _), hM]; exact hC.rank s)
        (by rw [hM]; simpa [MmaCond] using hC.cond) hq4
        (by rw [okPolls_snoc, h0, hM]; simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
            have := hC.task; simp [taskPos, taskStarted] at this ⊢; omega)
        (fun _ _ => ⟨rr, hr0, HeldRead.snoc hH0 (h0 _), fun _ h => absurd rfl h,
          fun h => absurd h (by simp [Site.done])⟩)
    · simp only [hfi]
      refine Counts.step (hCB := claimsBefore_snoc_no hC.claimsBefore
        (okPoll_notWait (fun l p ok acq sc => by rw [hk]; simp))) (hAR :=
          accRound_frame hC (by simp) (by simp) rfl (fun j _ => h0' _) hM) hC (fun s => by
            simp [pendingCommit, h0, h0'])
        (fun _ s => by simp [polledFull, past, h0])
        (fun j _ => by simp [holdsAcc, h0, h0']) (fun _ => by simp [holdsAcc, h0])
        (fun s => by rw [countP_snoc_none (h0' _), hM]; exact hC.rank s)
        (by rw [hM]; simpa [MmaCond] using hC.cond) hq4
        (by rw [okPolls_snoc, h0, hM]; simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
            have := hC.task; simp [taskPos, taskStarted] at this ⊢; omega)
        (fun _ _ => ⟨rr, hr0, HeldRead.snoc hH0 (h0 _), fun _ _ =>
          (firstOf_of_not (hpay ▸ hfi)).symm,
          fun h => absurd h (by simp [Site.done])⟩)
  | clcFirst =>
    simp only [FiresAt] at hF
    obtain rfl := Option.some.inj (hc.symm.trans Cert.Shard3.code_clc_6)
    obtain ⟨q', r', hk⟩ : ∃ q' r', e.kind = .clcQuery q' r' := by
      cases hk : e.kind with
      | clcQuery q' r' => exact ⟨q', r', rfl⟩
      | _ => simp [next, hk] at hn
    simp only [next, hk, Option.some.injEq] at hn
    subst hn
    have hS := noCount_of_other hF
    have h0 : ∀ l : Loc, okPoll l e = false := fun l => (hS l).1
    have h0' : ∀ l : Loc, commitsTo l e = false := fun l => (hS l).2
    have hM : mcount L g (pre ++ [e]) = mcount L g pre := mcount_snoc_none fun _ => h0' _
    have hpos : 0 < okPolls (respBar L g) pre := by
      have := hC.task
      simp only [taskPos, taskStarted] at this
      omega
    obtain ⟨rr, hr0, hH0, -, -⟩ := hC.held (by simp) hpos
    have hr8 : t.regs rClcResp = some (.clc rr) := hat.2.2.2.2.2.2.1.trans (congrArg some hr0)
    have hpay : r' = rr := fires_clcQuery_value hr8 hfire q' r' hk
    refine Counts.step (hCB := claimsBefore_snoc_no hC.claimsBefore
      (okPoll_notWait (fun l p ok acq sc => by rw [hk]; simp))) (hAR :=
        accRound_frame hC (by simp) (by simp) rfl (fun j _ => h0' _) hM) hC (fun s => by
          simp [pendingCommit, h0, h0'])
      (fun _ s => by simp [polledFull, past, h0])
      (fun j _ => by simp [holdsAcc, h0, h0']) (fun _ => by simp [holdsAcc, h0])
      (fun s => by rw [countP_snoc_none (h0' _), hM]; exact hC.rank s)
      (by rw [hM]; simpa [MmaCond] using hC.cond) hq4
      (by rw [okPolls_snoc, h0, hM]; simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
          have := hC.task; simp [taskPos, taskStarted] at this ⊢; omega)
      (fun _ _ => ⟨rr, hr0, HeldRead.snoc hH0 (h0 _), fun _ _ => by rw [hpay]; rfl,
        fun h => absurd h (by simp [Site.done])⟩)
  | clcFence | ack =>
    simp only [FiresAt] at hF
    simp only [next, Option.some.injEq] at hn
    subst hn
    exact Counts.frame hC (noCount_of_other hF) (by simp [hq4])
  | accWait =>
    simp only [FiresAt] at hF
    obtain ⟨ok, acq, sc, he⟩ := hF
    have hR : okPoll (respBar L g) e = false := by
      rw [okPoll_of_wait he, decide_eq_false (accBar_ne_respBar (Nat.mod_lt w (by decide))),
        Bool.and_false]
    simp only [next, he] at hn
    cases ok
    · obtain rfl := Option.some.inj (Option.some.inj hn)
      exact Counts.frame hC (noCount_of_wait_false he) hq4
    · -- the accumulator is taken: the trip starts at its first slot
      obtain rfl := Option.some.inj (Option.some.inj hn)
      have hq0 : q = 0 := hq (Or.inr rfl)
      have hA : ∀ j, okPoll (accBar L g j false) e = decide (j = w % 2) := fun j => by
        rw [okPoll_of_wait he, Bool.true_and]
        exact decide_eq_decide.mpr (accBar_inj.trans eq_comm)
      have hF0 : ∀ s : Fin 4, okPoll (fullOf L g s) e = false := fun s => by
        rw [okPoll_of_wait he, Bool.true_and]
        exact decide_eq_false (loc_ne (by rw [accBar_eq]; simp only; have := s.isLt; omega))
      have hM : mcount L g (pre ++ [e]) = mcount L g pre :=
        mcount_snoc_none fun _ => commitsTo_of_wait he
      refine Counts.step (hCB := claimsBefore_snoc_no hC.claimsBefore
          (by rw [okPoll_of_wait he, Bool.true_and];
              exact decide_eq_false (loc_ne
                (by rw [respBar_eq, accBar_eq]; simp only; omega))))
            (hAR := accRound_frame hC (by simp) (by simp) rfl (fun j _ =>
              commitsTo_of_wait he) hM) hC (fun s => by simp [pendingCommit, commitsTo_of_wait he,
                hF0 s])
        (fun _ s => by simp [polledFull, past, hF0 s])
        (fun j _ => by simp [holdsAcc, commitsTo_of_wait he, hA j])
        (fun _ => by simp [holdsAcc, hA (w % 2)])
        (fun s => by rw [countP_snoc_none (commitsTo_of_wait he), hM]; exact hC.rank s)
        (by rw [hM]; have hc := hC.cond; simp [MmaCond] at hc ⊢; omega)
        (by show q % 4 = 0; exact hq4)
        (by rw [okPolls_snoc, hR, hM]; simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
            have := hC.task; simp only [taskPos, taskStarted, hq0] at this ⊢; omega)
        (held_keep hC hR)
  | full s0 =>
    simp only [FiresAt] at hF
    obtain ⟨ok, acq, sc, he⟩ := hF
    have hR : okPoll (respBar L g) e = false := by
      rw [okPoll_of_wait he, decide_eq_false (fullOf_ne_respBar s0), Bool.and_false]
    simp only [next, he] at hn
    cases ok
    · obtain rfl := Option.some.inj (Option.some.inj hn)
      exact Counts.frame hC (noCount_of_wait_false he) hq4
    · -- the slot's full poll succeeds: its four MMAs follow
      obtain rfl := Option.some.inj (Option.some.inj hn)
      have hF1 : ∀ s : Fin 4, okPoll (fullOf L g s) e = decide (s0 = s) := fun s => by
        rw [okPoll_of_wait he, Bool.true_and]
        exact decide_eq_decide.mpr fullOf_eq
      have hA0 : ∀ j, j < 2 → okPoll (accBar L g j false) e = false := fun j _ => by
        rw [okPoll_of_wait he, Bool.and_eq_false_iff]
        right
        exact decide_eq_false (loc_ne (by rw [accBar_eq]; simp only; omega))
      have hM : mcount L g (pre ++ [e]) = mcount L g pre :=
        mcount_snoc_none fun _ => commitsTo_of_wait he
      refine Counts.step (hCB := claimsBefore_snoc_no hC.claimsBefore
          (by rw [okPoll_of_wait he, Bool.true_and];
              exact decide_eq_false (fun h => fullOf_ne_respBar s0 h)))
          (hAR := accRound_frame hC (by simp) (by simp) rfl (fun j _ =>
            commitsTo_of_wait he) hM) hC (fun s => by simp [pendingCommit, commitsTo_of_wait he,
              hF1 s])
        (fun _ s => by
          have := s.isLt
          simp [polledFull, past, hF1 s]
          split_ifs <;> omega)
        (fun j hj => by simp [holdsAcc, commitsTo_of_wait he, hA0 j hj])
        (fun _ => by simp [holdsAcc, hA0 (w % 2) (Nat.mod_lt _ (by decide))])
        (fun s => by rw [countP_snoc_none (commitsTo_of_wait he), hM]; exact hC.rank s)
        (by rw [hM]; simpa [MmaCond] using hC.cond) hq4
        (by rw [okPolls_snoc, hR, hM]; simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
            have := hC.task; simp [taskPos, taskStarted] at this ⊢; omega)
        (held_keep hC hR)
  | mma s0 j0 =>
    simp only [FiresAt] at hF
    simp only [next] at hn
    split at hn <;> obtain rfl := Option.some.inj (Option.some.inj hn) <;>
      exact Counts.frame hC (noCount_of_other hF) hq4
  | commit s0 =>
    simp only [FiresAt] at hF
    have h1 : ∀ j, j < 2 → commitsTo (accBar L g j true) e = false := fun j _ => by
      rw [commitsTo_of_kind hF]
      exact decide_eq_false (loc_ne (by
        simp only [commitSpec, accBar, Bar.loc, Bar.off]
        have := s0.isLt
        omega))
    have h2 : ∀ s : Fin 4, okPoll (fullOf L g s) e = false := fun s => okPoll_of_kind hF
    have h3 : ∀ j, j < 2 → okPoll (accBar L g j false) e = false := fun j _ => okPoll_of_kind hF
    have hOk : okPoll (respBar L g) e = false := okPoll_of_kind hF
    have hM : mcount L g (pre ++ [e]) = mcount L g pre + 1 :=
      mcount_snoc (fun s => countP_snoc_commit hF s)
    have hsl := s0.isLt
    have hO : 0 < okPolls (respBar L g) pre := by
      have := hC.task
      simp only [taskPos, taskStarted] at this
      omega
    have hMod : mcount L g pre % 4 = s0.val := by
      have hc := hC.cond
      simp only [MmaCond] at hc
      omega
    have hrank : ∀ s : Fin 4, (pre ++ [e]).countP (commitsTo (emptyAt L g s)) =
        (mcount L g (pre ++ [e]) + 3 - s.val) / 4 := fun s => by
      rw [countP_snoc_commit hF s, hM, hC.rank s]
      exact (rr_succ hMod s).symm
    have hcs : ∀ s : Fin 4, commitsTo (emptyAt L g s) e = decide (s0 = s) := fun s =>
      commitsTo_of_commitSpec hF
    have hA : okPoll (accBar L g (w % 2) false) e = false := h3 _ (Nat.mod_lt _ (by decide))
    simp only [next] at hn
    by_cases hl : s0.val + 1 < 4
    · simp only [hl, ↓reduceDIte] at hn
      obtain rfl := Option.some.inj (Option.some.inj hn)
      refine Counts.step (hCB := claimsBefore_snoc_no hC.claimsBefore
        (okPoll_notWait (fun l p ok acq sc => by simp_all))) (hAR := by
          have hc := hC.cond; have hr := hC.accRound;
          rw [countP_snoc_none (h1 _ (Nat.mod_lt _ (by decide))), hM];
          simp [MmaCond] at hc hr ⊢; omega) hC (fun s => by
              simp [pendingCommit, hcs s, h2 s])
        (fun _ s => by simp [polledFull, past, h2 s])
        (fun j hj => by simp [holdsAcc, h1 j hj, h3 j hj]) (fun _ => by simp [holdsAcc, hA])
        hrank (by rw [hM]; have hc := hC.cond; simp only [MmaCond] at hc ⊢; omega) hq4
        (by rw [okPolls_snoc, hOk, hM]; have := hC.task; simp [taskPos, taskStarted] at this ⊢
            omega)
        (held_keep hC hOk)
    · simp only [hl, ↓reduceDIte] at hn
      have hs3 : s0.val = 3 := by omega
      simp only [endOfTrip] at hn
      split_ifs at hn with hq' <;> obtain rfl := Option.some.inj (Option.some.inj hn) <;>
        refine Counts.step (hCB := claimsBefore_snoc_no hC.claimsBefore
          (okPoll_notWait (fun l p ok acq sc => by simp_all))) (hAR := by
            have hc := hC.cond; have hr := hC.accRound;
            rw [countP_snoc_none (h1 _ (Nat.mod_lt _ (by decide))), hM];
            simp [MmaCond, hs3] at hc hr ⊢; omega) hC (fun s => by
                simp [pendingCommit, hcs s, h2 s]) (fun _ s => by
            have hsle : s.val ≤ 3 := by have := s.isLt; omega
            simp [polledFull, past, h2 s, hs3, hsle]; omega)
          (fun j hj => by simp [holdsAcc, h1 j hj, h3 j hj]) (fun _ => by simp [holdsAcc, hA])
          hrank (by rw [hM]; have hc := hC.cond; simp only [MmaCond] at hc ⊢; omega)
          (by dsimp only; omega)
          (by rw [okPolls_snoc, hOk, hM]; have := hC.task; simp [taskPos, taskStarted] at this ⊢
              omega)
          (held_keep hC hOk)
  | accCommit =>
    simp only [FiresAt] at hF
    have h0 : ∀ s : Fin 4, commitsTo (emptyAt L g s) e = false := fun s => by
      rw [commitsTo_of_kind hF]
      exact decide_eq_false (loc_ne (by
        simp only [accSpec]
        have := s.isLt
        omega))
    have h1 : ∀ j, j < 2 → commitsTo (accBar L g j true) e = decide (j = w % 2) := fun j _ => by
      rw [commitsTo_of_kind hF]
      refine decide_eq_decide.mpr ?_
      simp only [accSpec, accBar, Bar.loc, Bar.off, Loc.mk.injEq, true_and]
      constructor <;> intro h <;> omega
    have h2 : ∀ s : Fin 4, okPoll (fullOf L g s) e = false := fun s => okPoll_of_kind hF
    have h3 : ∀ j, j < 2 → okPoll (accBar L g j false) e = false := fun j _ => okPoll_of_kind hF
    have hOk : okPoll (respBar L g) e = false := okPoll_of_kind hF
    have hM : mcount L g (pre ++ [e]) = mcount L g pre := mcount_snoc_none h0
    have hO : 0 < okPolls (respBar L g) pre := by
      have h4 := hC.task
      have h5 := hC.cond
      simp only [taskPos, taskStarted, MmaCond] at h4 h5
      omega
    have hA : okPoll (accBar L g (w % 2) false) e = false := h3 _ (Nat.mod_lt _ (by decide))
    simp only [next] at hn
    split_ifs at hn with hx
    · -- the first claim is none: the thread exits
      obtain rfl := Option.some.inj (Option.some.inj hn)
      obtain ⟨rr, hr0, hH0, hx0, -⟩ := hC.held (by simp) hO
      refine Counts.step (hCB := claimsBefore_snoc_no hC.claimsBefore hOk) (hAR := by
        have hr := hC.accRound;
        rw [List.countP_append, List.countP_singleton, h1 _ (Nat.mod_lt _ (by decide)), hM];
        simp at hr ⊢; omega) hC (fun s => by simp [pendingCommit, h0 s, h2 s])
        (fun h => by simp [Site.done] at h)
        (fun j hj => by simp [holdsAcc, h1 j hj, h3 j hj]) (fun h => by simp [Site.done] at h)
        (fun s => by rw [countP_snoc_none (h0 s), hM]; exact hC.rank s) trivial hq4
        (by rw [okPolls_snoc, hOk, hM]; have := hC.task; simp [taskPos, taskStarted] at this ⊢
            omega)
        (fun _ _ => ⟨rr, hr0, HeldRead.snoc hH0 hOk, fun _ _ => hx0 (by simp) (by simp),
          fun _ => hx⟩)
        (hE := fun _ => Or.inl (by simpa [okPolls_snoc, hOk] using hO))
    · -- the claim names a CTA: the thread takes the next task
      obtain rfl := Option.some.inj (Option.some.inj hn)
      refine Counts.step (hEX := fun _ _ => hx) (hCB :=
        claimsBefore_snoc_no hC.claimsBefore hOk) (hAR := by
          have hr := hC.accRound;
          rw [List.countP_append, List.countP_singleton, h1 _ (Nat.mod_lt _ (by decide)), hM];
          simp at hr ⊢; omega) hC (fun s => by
              simp [pendingCommit, h0 s, h2 s])
        (fun _ s => by simp [polledFull, past, h2 s])
        (fun j hj => by simp [holdsAcc, h1 j hj, h3 j hj])
        (fun _ => by simp [holdsAcc, hA]; omega)
        (fun s => by rw [countP_snoc_none (h0 s), hM]; exact hC.rank s)
        (by rw [hM]; have hc := hC.cond; simp only [MmaCond] at hc ⊢; omega) hq4
        (by rw [okPolls_snoc, hOk, hM]; have := hC.task; simp [taskPos, taskStarted] at this ⊢
            omega)
        (held_keep hC hOk)
  | exitArrive | exitWait =>
    simp only [FiresAt] at hF
    simp only [next, Option.some.injEq] at hn
    subst hn
    have hS := noCount_of_other hF
    have h0 : ∀ l : Loc, okPoll l e = false := fun l => (hS l).1
    have h0' : ∀ l : Loc, commitsTo l e = false := fun l => (hS l).2
    have hM : mcount L g (pre ++ [e]) = mcount L g pre := mcount_snoc_none fun _ => h0' _
    refine Counts.step (hCB := claimsBefore_snoc_no hC.claimsBefore (h0 _)) (hAR :=
      accRound_frame hC (by simp) (by simp) rfl (fun j _ => h0' _) hM) hC (fun s => by
        simp [pendingCommit, h0, h0'])
      (fun h => by simp [Site.done] at h)
      (fun j _ => by simp [holdsAcc, h0, h0']) (fun h => by simp [Site.done] at h)
      (fun s => by rw [countP_snoc_none (h0' _), hM]; exact hC.rank s) trivial hq4
      (by rw [okPolls_snoc, h0, hM]; have := hC.task; simp [taskPos, taskStarted] at this ⊢
          omega)
      (fun _ hpos => by
        have hpos' : 0 < okPolls (respBar L g) pre := by simpa [okPolls_snoc, h0] using hpos
        obtain ⟨rr, hr0, hH0, hx0, hd0⟩ := hC.held (by simp) hpos'
        exact ⟨rr, hr0, HeldRead.snoc hH0 (h0 _), fun _ _ => hx0 (by simp) (by simp),
          fun _ => hd0 (by simp [Site.done])⟩)
      (hE := fun _ => by
        rcases hC.exitPoll (by simp [Site.done]) with h1 | h1 | ⟨e', he', mask, inst, l, hk, hne⟩
        · exact Or.inl (by simpa [okPolls_snoc, h0] using h1)
        · exact Or.inr (Or.inl h1)
        · exact Or.inr (Or.inr ⟨e', List.mem_append_left _ he', mask, inst, l, hk, hne⟩))
  | exit => simp [next] at hn
end Mma

/-- The MMA warps' first state after the prologue has its K block at 0, and if it has left the task
loop, its CTA is not the leader. -/
theorem prologue_next_mma {L : Launch} {g : Nat} {p : Prologue.D} {e : Event} {m : Mma.D}
    (hn : Prologue.next L g p e = some (some (.inr (.mma m)))) :
    m.q = 0 ∧ (m.site = .exitArrive → Loader.leader L g = false) := by
  unfold Prologue.next at hn
  repeat' (first | split_ifs at hn | split at hn)
  all_goals (try simp only [Option.some.injEq, reduceCtorEq, Sum.inr.injEq,
    Prologue.Role.mma.injEq] at hn)
  all_goals (try subst hn)
  all_goals simp_all [Prologue.mmaStart]

/-- Along an MMA thread's event, a commit on `emptyAt s` is its commit to slot `s`. -/
theorem commitsTo_iff_site {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat}
    (hpre : Pre P L mem0) (hg : g < L.threads) {m : Mma.D} {t : TState} {ins : Instr}
    {e : Event} {o : Option TState} (hat : Mma.AtD L g m t)
    (hc : kernel.code[m.site.pc]? = some ins)
    (hfire : Fires m.site.pc (eventTmpl Prod L g t ins.op) e o) (s : Fin 4) :
    commitsTo (emptyAt L g s) e = decide (m.site = .commit s) := by
  obtain ⟨site, w, q, fp, ap, cp, r, x⟩ := m
  by_cases hs : site.commits = false
  · rw [commitsTo_of_notCommit (Mma.notCommit_fires site hs hc hfire)]
    cases site <;> first | rfl | simp [Mma.Site.commits] at hs
  · have hs' : site.commits = true := by simpa using hs
    cases site with
    | commit s0 =>
      have hk : e.kind = .tc (.commit (Mma.commitSpec L g s0)) := by
        rw [Mma.commit_event hpre hg s0 rfl hat hc hfire]
      rw [commitsTo_of_commitSpec hk]
      simp
    | accCommit =>
      obtain ⟨sp, hk, hmb⟩ := Mma.accCommit_event hpre hg rfl hat hc hfire
      have hk' : e.kind = .tc (.commit sp) := by rw [hk]
      rw [commitsTo_of_kind hk', hmb, decide_eq_false (accLoc_ne_emptyAt L g w s)]
      simp
    | _ => simp [Mma.Site.commits] at hs'

/-- The counting invariant of a thread's state: a quiet prologue, and `Mma.Counts` for MMA. -/
@[expose]
def ThreadCounts (L : Launch) (g : Nat) : ThreadD → List Event → Prop
  | .inl _, es => Quiet es
  | .inr (.mma m), es => Mma.Counts L g m es
  | _, _ => True

/-- Along a thread's run, every state keeps `ThreadCounts` (`Code.run_inv`). -/
theorem threadCounts_run {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat} (hpre : Pre P L mem0)
    (hg : g < L.threads) {es : List Event}
    (htr : (code L g).toMachine.Trace (some (code L g).init) es) :
    ∀ j d, (code L g).toMachine.after (some (code L g).init) (es.take j) = some (some d) →
      ThreadCounts L g d (es.take j) := by
  refine SiteMachine.run_inv (sound hpre hg) htr (ThreadCounts L g) quiet_nil ?_ (.inl rfl)
  intro d d' pre e t ins o hq hat hinv hc hf hn
  rcases d with p | (l | m | sd | cs)
  · have hq' : Quiet (pre ++ [e]) := Quiet.snoc hq (Prologue.fires_quiet hc hf)
    change Prologue.next L g p e = some (some d') at hn
    rcases d' with p' | (l' | m' | sd' | cs')
    · exact hq'
    · trivial
    · exact Mma.counts_quiet hq' (by rcases Prologue.next_mma hn with h | h <;> simp [h])
        (by rw [(prologue_next_mma hn).1]) fun hd => by
          rcases Prologue.next_mma hn with h | h
          · simp [h, Mma.Site.done] at hd
          · exact Or.inl ((prologue_next_mma hn).2 h)
    · trivial
    · trivial
  · obtain ⟨l', -, rfl⟩ := next_of_loader hn
    trivial
  · obtain ⟨m', hm, rfl⟩ := next_of_mma hn
    exact Mma.counts_step hpre hg hinv.1 hinv.2.1 hq hat hc hf hm
  · obtain ⟨s', -, rfl⟩ := next_of_sched hn
    trivial
  · obtain ⟨c', -, rfl⟩ := next_of_cons hn
    trivial

/-- The MMA thread at its CLC poll after its run has made 128 commits per successful response poll:
the commits of its completed tasks. -/
theorem mma_clc_count_fact {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat} {X : Execution}
    (hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X) (hg : g < L.threads)
    {m : Mma.D}
    (hσ : (code L g).toMachine.after (some (code L g).init) (X.tr g) =
      some (some (.inr (.mma m))))
    (hs : m.site = .clcWait) :
    mmaCount L g (X.tr g) = 128 * okPolls (Bar.loc L (g / L.block) ⟨.clc, 0, true⟩) (X.tr g) := by
  have htr := V5.Frame.trace (fun _ => sound hpre) hX hg
  have hC : Mma.Counts L g m (X.tr g) := by
    have h := threadCounts_run hpre hg htr (X.tr g).length _
      (by rw [List.take_length]; exact hσ)
    rw [List.take_length] at h
    exact h
  have h := hC.task
  simp only [Mma.taskPos, Mma.taskStarted, hs, Mma.respBar] at h
  rw [mmaCount_eq]
  omega

/-- An MMA thread's successful response polls are its completed tasks, plus one when its task has
started: the states from the response poll on count one more task than their commits show, the
states before the response poll, after the accumulator commit and in the exit stage count exactly
their completed tasks. -/
theorem mma_task_count_fact {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat} {X : Execution}
    (hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X) (hg : g < L.threads)
    {m : Mma.D}
    (hσ : (code L g).toMachine.after (some (code L g).init) (X.tr g) =
      some (some (.inr (.mma m)))) :
    okPolls (Bar.loc L (g / L.block) ⟨.clc, 0, true⟩) (X.tr g) =
      mmaCount L g (X.tr g) / 128 + (if m.site = .elect ∨ m.site = .clcWait ∨
        m.site = .accCommit ∨ m.site = .exitArrive ∨ m.site = .exitWait ∨ m.site = .exit then 0
        else 1) := by
  have htr := V5.Frame.trace (fun _ => sound hpre) hX hg
  have hC : Mma.Counts L g m (X.tr g) := by
    have h := threadCounts_run hpre hg htr (X.tr g).length _
      (by rw [List.take_length]; exact hσ)
    rw [List.take_length] at h
    exact h
  have h := hC.task
  have hcond := hC.cond
  rw [mmaCount_eq]
  obtain ⟨site, w, q, fp, ap, cp, resp, x⟩ := m
  cases site <;> simp only [Mma.taskPos, Mma.taskStarted, MmaCond, Mma.respBar, reduceCtorEq,
    or_false, or_true, ↓reduceIte] at h hcond ⊢ <;> omega

/-- An MMA thread's successful response poll that is not its latest is followed by a read of a
response
that claims a CTA: the state's counting invariant gives it along the run. -/
theorem mma_claims_before_fact {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat} {X : Execution}
    (hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X) (hg : g < L.threads)
    {m : Mma.D}
    (hσ : (code L g).toMachine.after (some (code L g).init) (X.tr g) =
      some (some (.inr (.mma m))))
    (j pc p : Nat) (acq : Bool) (sc : MbarScope)
    (hj : (X.tr g)[j]? = some ⟨pc, .wait (Bar.loc L (g / L.block) ⟨.clc, 0, true⟩) p true acq sc⟩)
    (hcount : okPolls (Bar.loc L (g / L.block) ⟨.clc, 0, true⟩) ((X.tr g).take j) + 1 <
      okPolls (Bar.loc L (g / L.block) ⟨.clc, 0, true⟩) (X.tr g)) :
    ∃ pcr a bs rr, (X.tr g)[j + 1]? = some ⟨pcr, .rd a bs⟩ ∧
      a.loc = ⟨.shared, g / L.block, L.sharedBase + 144⟩ ∧ a.size = 16 ∧
      responseOf bs = some rr ∧ Loader.claims rr := by
  have htr := V5.Frame.trace (fun _ => sound hpre) hX hg
  have hC : Mma.Counts L g m (X.tr g) := by
    have h := threadCounts_run hpre hg htr (X.tr g).length _
      (by rw [List.take_length]; exact hσ)
    rw [List.take_length] at h
    exact h
  obtain ⟨pcr, a, bs, rr, h1, h2, h3, h4, h5⟩ := hC.claimsBefore j pc p acq sc hj hcount
  exact ⟨pcr, a, bs, rr, h1, h2, h3, h4, h5⟩

/-- **An MMA thread at its response wait has read no non-claiming response after a successful
response poll.** A poll that is not its latest is followed by a claiming read (`claimsBefore`); the
latest one is the held read, whose first CTA is the state's `x`, not none at the wait (`held`,
`entryX`). -/
theorem Mma.fail_wait {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat} {X : Execution}
    (hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X) (hg : g < L.threads) {m : Mma.D}
    (hσ : (code L g).toMachine.after (some (code L g).init) (X.tr g) =
      some (some (.inr (.mma m))))
    (hs : m.site = .clcWait) :
    ∀ j pc p acq sc pcr src bs rr, (X.tr g)[j]? = some ⟨pc, .wait (clcResp L g) p true acq sc⟩ →
      (X.tr g)[j + 1]? = some ⟨pcr, .rd src bs⟩ → src.loc = respLoc L g → src.size = 16 →
      responseOf bs = some rr → Loader.claims rr := by
  intro j pc p acq sc pcr src bs rr hj hr _ _ hrr
  have htr := V5.Frame.trace (fun _ => sound hpre) hX hg
  have hC : Mma.Counts L g m (X.tr g) := by
    have h := threadCounts_run hpre hg htr (X.tr g).length _
      (by rw [List.take_length]; exact hσ)
    rwa [List.take_length] at h
  have same : ∀ pcr' a bs' rr', (X.tr g)[j + 1]? = some ⟨pcr', .rd a bs'⟩ →
      responseOf bs' = some rr' → rr' = rr := by
    intro pcr' a bs' rr' h1 h2
    rw [hr] at h1
    simp only [Option.some.injEq, Event.mk.injEq, Kind.rd.injEq] at h1
    obtain ⟨-, -, rfl⟩ := h1
    exact Option.some.inj (h2.symm.trans hrr)
  have hjl : j + 1 ≤ (X.tr g).length := (List.getElem?_eq_some_iff.mp hr).1.le
  have h1 := Mma.cbPoll_succ (m := Mma.respBar L g) hj (by simp [okPoll, sourceWaitSuccess])
  have h2 := Mma.cbOkPolls_take_le (Mma.respBar L g) (X.tr g) hjl
  rw [List.take_of_length_le (le_refl _)] at h2
  rcases Nat.lt_or_ge (okPolls (Mma.respBar L g) ((X.tr g).take j) + 1)
      (okPolls (Mma.respBar L g) (X.tr g)) with hlt | hge
  · obtain ⟨pcr', a, bs', rr', h1, -, -, h4, h5⟩ := hC.claimsBefore j pc p acq sc hj hlt
    rwa [same pcr' a bs' rr' h1 h4] at h5
  · have hpos : 0 < okPolls (Mma.respBar L g) (X.tr g) := by omega
    obtain ⟨rr0, -, hH, hx, -⟩ := hC.held (by rw [hs]; simp) hpos
    obtain ⟨j0, pc0, p0, acq0, sc0, pcr0, a0, bs0, hj0, hrd0, -, -, hr0, hc0⟩ := hH
    have hjj := Mma.cbPoll_index_eq (m := Mma.respBar L g) hj (by simp [okPoll,
      sourceWaitSuccess]) hj0
      (by simp [okPoll, sourceWaitSuccess]) (by omega)
    subst hjj
    have := same pcr0 a0 bs0 rr0 hrd0 hr0
    subst this
    have hxne := hC.entryX hs hpos
    rw [hx (by rw [hs]; simp) (by rw [hs]; simp)] at hxne
    exact hxne

namespace InputRing
/-- At a commit to slot `s`, the earlier commits there are fewer than its full polls. -/
theorem commit_budget {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}
    (hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X) {g : Nat} (hg : g < L.threads)
    {k : Nat} {e : Event} (he : X.get (g, k) = some e) {m : Mma.D}
    (hσ : (code L g).toMachine.after (some (code L g).init) ((X.tr g).take k) =
      some (some (.inr (.mma m))))
    {s : Fin 4} {sp : TcCommit.Spec} (hk : e.kind = .tc (.commit sp))
    (hm : sp.mbar = emptyAt L g s) :
    ((X.tr g).take k).countP (commitsTo (emptyAt L g s)) + 1 ≤
      okPolls (Mma.fullOf L g s) ((X.tr g).take k) := by
  have htr := V5.Frame.trace (fun _ => sound hpre) hX hg
  obtain ⟨t, ins, o, hat, -, hc, hfire⟩ :=
    V5.Frame.fired_site (fun _ => sound hpre) hX he hσ (.inl rfl)
  have hC : Mma.Counts L g m ((X.tr g).take k) := threadCounts_run hpre hg htr k _ hσ
  have hcs := commitsTo_iff_site hpre hg hat hc hfire s
  have hcm : commitsTo (emptyAt L g s) e = true := by
    rw [commitsTo_of_kind hk, hm]
    simp
  rw [hcm] at hcs
  have hp : Mma.pendingCommit m s = true := by simp [Mma.pendingCommit, of_decide_eq_true hcs.symm]
  have hC' := hC.commit s
  simp only [hp, ↓reduceIte] at hC'
  omega
end InputRing
end
end PTX.Kernels.Fp16Gemm8192.Proof

/-! ## MmaExact -/
namespace PTX.Kernels.Fp16Gemm8192.Proof
open PTX PTX.Proof PTX.V5 PTX.V5.Core PTX.V5.Domain
noncomputable section
set_option maxRecDepth 100000
variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}
/-- An MMA thread in state `m` after its whole trace has the counts of `Mma.Counts`. -/
theorem mma_counts_end (hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X) {g : Nat}
    (hg : g < L.threads) {m : Mma.D}
    (hσ : V5.Frame.stateAt (code L) X g (X.tr g).length = some (some (.inr (.mma m)))) :
    Mma.Counts L g m (X.tr g) := by
  have h := threadCounts_run hpre hg (V5.Frame.trace (fun _ => sound hpre) hX hg)
    (X.tr g).length (.inr (.mma m)) hσ
  rw [List.take_length] at h
  exact h

/-- At an MMA thread's full wait on slot `s`, its successful polls of the slot's full barrier are
its
round-robin share of its commits to the input empty barriers. -/
theorem mma_full_count_fact (hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X) :
    ∀ {g : Nat} {m : Mma.D} {s : Fin 4}, g < L.threads →
    (∀ k pc f, X.get (g, k) ≠ some ⟨pc, .ub f⟩) →
    V5.Frame.stateAt (code L) X g (X.tr g).length = some (some (.inr (.mma m))) → m.site = .full s →
    okPolls ⟨.shared, g / L.block, L.sharedBase + 8 + 8 * s.val⟩ (X.tr g) =
      (mmaCount L g (X.tr g) + 3 - s.val) / 4 := by
  intro g m s hg _ hσ hs
  have h := mma_counts_end hpre hX hg hσ
  have hp : Mma.pendingCommit m s = false := by simp [Mma.pendingCommit, hs]
  have hc := h.commit s
  rw [hp] at hc
  simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hc
  rw [mmaCount_eq]
  exact hc.symm.trans (h.rank s)

/-- At an MMA thread's state, its accumulator commits (with the accumulator commit it is making) are
its commits over 128, and its accumulator-empty polls (with that commit) are that count plus its
holding of an accumulator. -/
theorem mma_acc_count_fact (hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X) :
    ∀ {g : Nat} {m : Mma.D}, g < L.threads →
    (∀ k pc f, X.get (g, k) ≠ some ⟨pc, .ub f⟩) →
    V5.Frame.stateAt (code L) X g (X.tr g).length = some (some (.inr (.mma m))) →
    (X.tr g).countP (commitsTo (Bar.loc L (g / L.block) ⟨.acc, m.w % 2, true⟩)) +
      (if m.site = .accCommit then 1 else 0) = mmaCount L g (X.tr g) / 128 ∧
    okPolls (Bar.loc L (g / L.block) ⟨.acc, m.w % 2, false⟩) (X.tr g) +
      (if m.site = .accCommit then 1 else 0) = mmaCount L g (X.tr g) / 128 +
        (match m.site with | .full _ | .mma _ _ | .commit _ | .accCommit => 1 | _ => 0) := by
  intro g m hg _ hσ
  have h := mma_counts_end hpre hX hg hσ
  have h1 : (X.tr g).countP (commitsTo (Bar.loc L (g / L.block) ⟨.acc, m.w % 2, true⟩)) +
      (if m.site = .accCommit then 1 else 0) = mcount L g (X.tr g) / 128 := h.accRound
  have h2 : (X.tr g).countP (commitsTo (Bar.loc L (g / L.block) ⟨.acc, m.w % 2, true⟩)) +
      (match m.site with | .full _ | .mma _ _ | .commit _ | .accCommit => 1 | _ => 0) =
      okPolls (Bar.loc L (g / L.block) ⟨.acc, m.w % 2, false⟩) (X.tr g) := by
    have h0 := h.acc (m.w % 2) (Nat.mod_lt _ (by decide))
    simp only [↓reduceIte, Mma.holdsAcc] at h0
    exact h0
  rw [mmaCount_eq]
  refine ⟨h1, ?_⟩
  obtain ⟨site, w, q, fp, ap, cp, r, x⟩ := m
  cases site <;> simp only [reduceCtorEq, ↓reduceIte] at h1 h2 ⊢ <;> omega

/-- The working MMA leaders' response reads, from the thread facts: at an accumulator-empty wait,
each
successful response poll followed by another is followed by a claiming read, and the successful
polls
are the task count plus one. -/
theorem mma_working_claims (ht : ThreadFacts L X) : MmaWorkingClaims L X := by
  intro g m hg hσ hs
  refine ⟨fun j pc p acq sc hj hcount => ?_, ?_⟩
  · obtain ⟨pcr, a, bs, rr, h1, h2, h3, h4, h5⟩ :=
      ht.mma_claims_before hg hσ j pc p acq sc hj hcount
    exact ⟨pcr, a, bs, rr, h1, ⟨h2, h3⟩, h4, h5⟩
  · have h := ht.mma_task_count hg hσ
    simp [hs] at h
    exact h
end
end PTX.Kernels.Fp16Gemm8192.Proof

/-! ## RankCounts -/
namespace PTX.Kernels.Fp16Gemm8192.Proof
open PTX PTX.Proof PTX.V5 PTX.V5.Core PTX.V5.Domain
noncomputable section
set_option maxRecDepth 100000
/-- The loader's successful polls on the four input empty barriers, summed by slot. -/
@[expose]
def lcount (L : Launch) (g : Nat) (es : List Event) : Nat :=
  ∑ s : Fin 4, okPolls (Loader.emptyOf L g s) es

theorem inputEmpty_eq (L : Launch) (g : Nat) (s : Fin 4) :
    inputEmpty L (g / L.block) s.val = Loader.emptyOf L g s :=
  (InputRing.emptyLoc_bar L _ s).symm

theorem loaderCount_eq (L : Launch) (g : Nat) (es : List Event) :
    loaderCount L g es = lcount L g es := by
  unfold loaderCount lcount
  exact Finset.sum_congr rfl fun s _ => congrArg (fun m => okPolls m es) (inputEmpty_eq L g s)

theorem lcount_snoc {L : Launch} {g : Nat} {pre : List Event} {e : Event} {r : Fin 4}
    (h : ∀ s : Fin 4, okPolls (Loader.emptyOf L g s) (pre ++ [e]) =
      okPolls (Loader.emptyOf L g s) pre + if r = s then 1 else 0) :
    lcount L g (pre ++ [e]) = lcount L g pre + 1 := by
  unfold lcount
  simp only [h, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

/-- A successful poll of slot `r`'s empty barrier adds one to the count of slot `r`. -/
theorem okPolls_snoc_ok {L : Launch} {g : Nat} {pre : List Event} {e : Event} {pc p : Nat}
    {acq : Bool} {sc : MbarScope} {r : Fin 4}
    (he : e = ⟨pc, .wait (Loader.emptyOf L g r) p true acq sc⟩) (s : Fin 4) :
    okPolls (Loader.emptyOf L g s) (pre ++ [e]) =
      okPolls (Loader.emptyOf L g s) pre + if r = s then 1 else 0 := by
  rw [okPolls_snoc, Loader.okPoll_wait_empty he]
  by_cases h : r = s <;> simp [h]

/-- The loader's site against its successful empty polls `N` (so far): the block it is at, and
at the end of a task, the count's position in the task. -/
@[expose]
def LoaderCond (l : Loader.D) (N : Nat) : Prop :=
  match l.site with
  | .wait b => N % 128 = l.q + b.val
  | .load b _ | .arrive b => 0 < N ∧ (N - 1) % 128 = l.q + b.val
  | .clcWait | .clcLoad | .clcStatus | .clcFirst | .clcFence | .ack => 128 ≤ N ∧ N % 128 = 0
  | .drain i => 128 ≤ N ∧ N % 128 = i.val
  | _ => True

/-- Round robin: after `K` commits of the MMA thread in all, slot `s` has had those with index
≡ `s` mod 4, and the thread's site fixes `K` modulo the task's 128 blocks (`Mma.Counts`). -/
theorem mma_counts {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat} (hpre : Pre P L mem0)
    (hg : g < L.threads) {es : List Event}
    (htr : (code L g).toMachine.Trace (some (code L g).init) es)
    {k : Nat} {m : Mma.D}
    (hσ : (code L g).toMachine.after (some (code L g).init) (es.take k) =
      some (some (.inr (.mma m)))) :
    (∀ s : Fin 4, (es.take k).countP (commitsTo (inputEmpty L (g / L.block) s)) =
      (mmaCount L g (es.take k) + 3 - s) / 4) ∧
    (match m.site with
     | .full s | .mma s _ | .commit s => mmaCount L g (es.take k) % 128 = m.q + s.val ∧ m.q % 4 = 0
     | .clcWait | .clcLoad | .clcStatus | .clcFirst | .clcFence | .ack | .accWait =>
         mmaCount L g (es.take k) % 128 = 0
     | .accCommit => 128 ≤ mmaCount L g (es.take k) ∧ mmaCount L g (es.take k) % 128 = 0
     | _ => True) := by
  have hC : Mma.Counts L g m (es.take k) := threadCounts_run hpre hg htr k _ hσ
  simp only [mmaCount_eq]
  refine ⟨fun s => ?_, ?_⟩
  · rw [inputEmpty_emptyAt]
    exact hC.rank s
  · obtain ⟨site, w, q, fp, ap, cp, r, x⟩ := m
    cases site <;> first | exact ⟨hC.cond, hC.q4⟩ | exact hC.cond | trivial
end
end PTX.Kernels.Fp16Gemm8192.Proof

/-! ## MmaLeader -/
namespace PTX.Kernels.Fp16Gemm8192.Proof
open PTX PTX.Proof PTX.V5 PTX.V5.Core PTX.V5.Domain
noncomputable section
/-! ## Elect events of instructions that are not elections -/
/-- An instruction's own elect event is the only one of its template. -/
theorem fires_notElect_op {A : List Assumption} {L : Launch} {g : Nat} {t : TState} {op : Op}
    {pc : Nat} {e : Event} {o : Option TState}
    (hop : ∀ w : WarpInstr, op = .warp w → w.kind ≠ .elect)
    (hf : Fires pc (eventTmpl A L g t op) e o) : ∀ mask inst leader, e.kind ≠
      .elect mask inst leader := by
  intro mask inst leader hk
  obtain ⟨ty, d, p, mk, hop', -⟩ := elect_op hf hk
  exact hop _ hop' rfl

namespace Mma
open Cert.Shard3 Cert.Shard4
/-- Every MMA site other than the exit is an instruction that is not the exit. -/
theorem notExit_site {s : Site} (hs : s ≠ .exit) {ins : Instr}
    (hc : kernel.code[s.pc]? = some ins) : ins.op ≠ .ret := by
  intro h
  cases s with
  | exit => exact hs rfl
  | elect => obtain rfl := Option.some.inj (hc.symm.trans code_elect_3); cases h
  | clcWait => obtain rfl := Option.some.inj (hc.symm.trans code_mbarWait_15); cases h
  | clcLoad => obtain rfl := Option.some.inj (hc.symm.trans code_load_2); cases h
  | clcStatus => obtain rfl := Option.some.inj (hc.symm.trans code_clc_5); cases h
  | clcFirst => obtain rfl := Option.some.inj (hc.symm.trans code_clc_6); cases h
  | clcFence => obtain rfl := Option.some.inj (hc.symm.trans code_fence_4); cases h
  | ack => obtain rfl := Option.some.inj (hc.symm.trans code_mbarArrive_11); cases h
  | accWait => obtain rfl := Option.some.inj (hc.symm.trans code_mbarWait_16); cases h
  | full s' =>
    obtain ⟨_, hcs⟩ := code_full_site s'
    obtain rfl := Option.some.inj (hcs.symm.trans hc)
    cases h
  | mma s' j' =>
    obtain rfl := Option.some.inj ((code_mma_site s' j').symm.trans hc)
    cases h
  | commit s' =>
    obtain rfl := Option.some.inj ((code_commit_site s').symm.trans hc)
    cases h
  | accCommit => obtain rfl := Option.some.inj (hc.symm.trans code_tc_5); cases h
  | exitArrive => obtain rfl := Option.some.inj (hc.symm.trans code_bar_20); cases h
  | exitWait => obtain rfl := Option.some.inj (hc.symm.trans code_bar_21); cases h

/-- Every MMA site other than the election is an instruction that is not an election. -/
theorem notElect_site {s : Site} (hs : s ≠ .elect) {ins : Instr}
    (hc : kernel.code[s.pc]? = some ins) :
    ∀ w : WarpInstr, ins.op = .warp w → w.kind ≠ .elect := by
  intro w h
  cases s with
  | elect => exact (hs rfl).elim
  | clcWait => obtain rfl := Option.some.inj (hc.symm.trans code_mbarWait_15); cases h
  | clcLoad => obtain rfl := Option.some.inj (hc.symm.trans code_load_2); cases h
  | clcStatus => obtain rfl := Option.some.inj (hc.symm.trans code_clc_5); cases h
  | clcFirst => obtain rfl := Option.some.inj (hc.symm.trans code_clc_6); cases h
  | clcFence => obtain rfl := Option.some.inj (hc.symm.trans code_fence_4); cases h
  | ack => obtain rfl := Option.some.inj (hc.symm.trans code_mbarArrive_11); cases h
  | accWait => obtain rfl := Option.some.inj (hc.symm.trans code_mbarWait_16); cases h
  | full s' =>
    obtain ⟨_, hcs⟩ := code_full_site s'
    obtain rfl := Option.some.inj (hcs.symm.trans hc)
    cases h
  | mma s' j' =>
    obtain rfl := Option.some.inj ((code_mma_site s' j').symm.trans hc)
    cases h
  | commit s' =>
    obtain rfl := Option.some.inj ((code_commit_site s').symm.trans hc)
    cases h
  | accCommit => obtain rfl := Option.some.inj (hc.symm.trans code_tc_5); cases h
  | exitArrive => obtain rfl := Option.some.inj (hc.symm.trans code_bar_20); cases h
  | exitWait => obtain rfl := Option.some.inj (hc.symm.trans code_bar_21); cases h
  | exit => obtain rfl := Option.some.inj (hc.symm.trans code_exit_0); cases h
end Mma

namespace Prologue
open Cert.Shard0
/-- The prologue sites other than the elections are not elections. -/
theorem notElect_site {s : Site} (hs : s ≠ .elect) (hs' : s ≠ .roleElect) {ins : Instr}
    (hc : kernel.code[s.pc]? = some ins) :
    ∀ w : WarpInstr, ins.op = .warp w → w.kind ≠ .elect := by
  intro w h
  cases s with
  | shfl => obtain rfl := Option.some.inj (hc.symm.trans code_shfl_0); cases h; nofun
  | elect => exact (hs rfl).elim
  | init i => obtain rfl := Option.some.inj (hc.symm.trans (code_init i)); cases h
  | alloc => obtain rfl := Option.some.inj (hc.symm.trans code_tc_0); cases h
  | allocWrite => obtain rfl := Option.some.inj (hc.symm.trans code_tc_0); cases h
  | warpBar => obtain rfl := Option.some.inj (hc.symm.trans code_bar_0); cases h; nofun
  | fence => obtain rfl := Option.some.inj (hc.symm.trans code_fence_0); cases h
  | fenceInit => obtain rfl := Option.some.inj (hc.symm.trans code_fence_1); cases h
  | arrive => obtain rfl := Option.some.inj (hc.symm.trans code_bar_1); cases h
  | wait => obtain rfl := Option.some.inj (hc.symm.trans code_bar_2); cases h
  | setMaxReg => obtain rfl := Option.some.inj (hc.symm.trans code_setMaxReg_0); cases h
  | roleElect => exact (hs' rfl).elim
end Prologue

/-! ## The path of a thread: the prologue up to the MMA election -/
/-- A state's event fired from a prologue state that is not an election is no election. -/
theorem prologue_not_elect {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}
    (hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X) {g k : Nat} {e : Event}
    {p : Prologue.D} (hg : g < L.threads) (he : X.get (g, k) = some e)
    (hσ : V5.Frame.stateAt (code L) X g k = some (some (.inl p))) (hs : p.site ≠ .elect)
    (hs' : p.site ≠ .roleElect) : ∀ mask inst leader, e.kind ≠ .elect mask inst leader := by
  obtain ⟨_, hfo⟩ := (V5.Frame.trace (fun _ => sound hpre) hX hg).fired_at he hσ
  obtain ⟨t, ins, -, -, hc, hf⟩ := SiteMachine.fired_site (sound hpre hg) hfo (.inl rfl)
  exact fires_notElect_op (Prologue.notElect_site hs hs' hc) hf

/-- A state's event fired from an MMA state that is not the election is no election. -/
theorem mma_not_elect {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}
    (hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X) {g k : Nat} {e : Event}
    {m : Mma.D} (he : X.get (g, k) = some e)
    (hσ : V5.Frame.stateAt (code L) X g k = some (some (.inr (.mma m)))) (hs : m.site ≠ .elect) :
    ∀ mask inst leader, e.kind ≠ .elect mask inst leader := by
  obtain ⟨t, ins, o, -, -, hc, hf⟩ := V5.Frame.fired_site (fun _ => sound hpre) hX he hσ (.inl rfl)
  exact fires_notElect_op (Mma.notElect_site hs hc) hf

/-- A state's event fired from an MMA state that is not the exit is no exit event. -/
theorem mma_not_exit {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}
    (hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X) {g k : Nat} {e : Event}
    {m : Mma.D} (he : X.get (g, k) = some e)
    (hσ : V5.Frame.stateAt (code L) X g k = some (some (.inr (.mma m)))) (hs : m.site ≠ .exit) :
    e.kind ≠ .exit := by
  obtain ⟨t, ins, o, -, -, hc, hf⟩ := V5.Frame.fired_site (fun _ => sound hpre) hX he hσ (.inl rfl)
  exact fun hk => (fires_exit_op hf hk).elim (Mma.notExit_site hs hc) (not_exit hc)

/-- The MMA state's successor. -/
theorem stateAt_mma {L : Launch} {X : Execution} {g k : Nat} {e : Event} {m : Mma.D}
    (he : (X.tr g)[k]? = some e)
    (hσ : V5.Frame.stateAt (code L) X g k = some (some (.inr (.mma m)))) :
    V5.Frame.stateAt (code L) X g (k + 1) = (Mma.next L g m e).map
      (Option.map fun m' => (Sum.inr (Prologue.Role.mma m') : ThreadD)) := by
  rw [V5.Frame.stateAt_succ he, hσ]
  rfl

theorem next_ne_some_none {L : Launch} {g : Nat} (m : Mma.D) (e : Event) :
    Mma.next L g m e ≠ some none := by
  obtain ⟨site, w, q, fp, ap, cp, resp, x⟩ := m
  cases site <;> simp only [Mma.next] <;> (repeat' split) <;> simp

/-- The quiet tail: from index `K` on, no event counts as a successful response poll or as a commit
to any input empty barrier, so the counts of the whole run are those of its prefix. -/
theorem countP_full_eq_take {X : Execution} {g K : Nat} {p : Event → Bool}
    (htail : ∀ i e, K ≤ i → (X.tr g)[i]? = some e → p e = false) :
    (X.tr g).countP p = ((X.tr g).take K).countP p := by
  conv_lhs => rw [← List.take_append_drop K (X.tr g)]
  rw [List.countP_append]
  have hdrop : (List.drop K (X.tr g)).countP p = 0 := by
    rw [List.countP_eq_zero]
    intro x hx
    obtain ⟨n, hn⟩ := List.mem_iff_getElem?.mp hx
    rw [List.getElem?_drop] at hn
    rw [htail (K + n) x (by omega) hn]
    simp
  rw [hdrop, Nat.add_zero]

/-- An MMA state whose exit stage is not reached has no exit offset. -/
theorem exitOff_of_not_done {m : Mma.D} (h : m.site.done = false) : Mma.exitOff m = none := by
  obtain ⟨s, w, q, fp, ap, cp, r, x⟩ := m
  cases s <;> simp_all [Mma.exitOff, Mma.Site.done]

/-- The successor of an MMA state is no election state. -/
theorem next_site_ne_elect {L : Launch} {g : Nat} {m m' : Mma.D} {e : Event}
    (hn : Mma.next L g m e = some (some m')) : m'.site ≠ .elect := by
  obtain ⟨site, w, q, fp, ap, cp, r, x⟩ := m
  obtain ⟨s', w', q', fp', ap', cp', r', x'⟩ := m'
  cases site <;> simp only [Mma.next, Mma.endOfTrip] at hn <;> (repeat' split at hn) <;>
    (intro h; subst h; simp_all)

/-- The state after the election: the MMA state after the election event at index 6 is the
successor of the election state, which is no election state (or it is dead). -/
theorem stateAt_seven {L : Launch} {X : Execution} {g : Nat} {e6 : Event} {m6 : Mma.D}
    (hs6 : V5.Frame.stateAt (code L) X g 6 = some (some (.inr (.mma m6)))) (he6 : (X.tr g)[6]? =
      some e6) :
    V5.Frame.stateAt (code L) X g 7 = none ∨
      ∃ m7, V5.Frame.stateAt (code L) X g 7 = some (some (.inr (.mma m7))) ∧ m7.site ≠ .elect := by
  rw [stateAt_mma he6 hs6]
  cases hn : Mma.next L g m6 e6 with
  | none => exact Or.inl rfl
  | some o =>
    cases o with
    | none => exact absurd hn (next_ne_some_none m6 e6)
    | some m7 => exact Or.inr ⟨m7, by simp, next_site_ne_elect hn⟩

/-- Along the run from the seventh state on, every state is dead or an MMA state that is no
election: an MMA state moves to an MMA state or to none. -/
theorem mma_run {L : Launch} {X : Execution} {g : Nat}
    (base : V5.Frame.stateAt (code L) X g 7 = none ∨
      ∃ m7, V5.Frame.stateAt (code L) X g 7 = some (some (.inr (.mma m7))) ∧ m7.site ≠ .elect) :
    ∀ n, 7 + n ≤ (X.tr g).length → V5.Frame.stateAt (code L) X g (7 + n) = none ∨
      ∃ m, V5.Frame.stateAt (code L) X g (7 + n) = some (some (.inr (.mma m))) ∧ m.site ≠
        .elect := by
  intro n
  induction n with
  | zero => intro _; exact base
  | succ n ih =>
    intro hn
    obtain ⟨e, he⟩ : ∃ e, (X.tr g)[7 + n]? = some e :=
      ⟨_, List.getElem?_eq_getElem (by omega)⟩
    rw [show 7 + (n + 1) = 7 + n + 1 by omega]
    rcases ih (by omega) with hnone | ⟨m, hσ, hsite⟩
    · exact Or.inl (by rw [V5.Frame.stateAt_succ he, hnone]; rfl)
    · have hsucc := stateAt_mma he hσ
      cases hn' : Mma.next L g m e with
      | none => exact Or.inl (by rw [hsucc, hn']; rfl)
      | some o =>
        cases o with
        | none => exact absurd hn' (next_ne_some_none m e)
        | some m' => exact Or.inr ⟨m', by rw [hsucc, hn']; rfl, next_site_ne_elect hn'⟩

/-- The election of an MMA warp of a leader CTA: its elect event is at index 6, the only index
whose state is an election; before it the prologue, after it no election. -/
theorem elect_index {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}
    (hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X) {g j pc mask inst leader : Nat}
    (hg : g < L.threads) (hw : g % L.block / 32 = 8 ∨ g % L.block / 32 = 9)
    (hl : g / L.block % 2 = 0) (hj : X.get (g, j) = some ⟨pc, .elect mask inst leader⟩) :
    j = 6 := by
  have hW' : Prologue.warpOf L g = 8 ∨ Prologue.warpOf L g = 9 := hw
  have hleader : Loader.leader L g = true := by simp [Loader.leader, hl]
  have hjlt : j < (X.tr g).length := (List.getElem?_eq_some_iff.mp hj).1
  rcases Nat.lt_or_ge j 6 with hj6 | hj6
  · exfalso
    interval_cases j
    · exact prologue_not_elect hpre hX hg hj (stateAt_zero L X g) (by simp) (by simp)
        mask inst leader rfl
    · exact prologue_not_elect hpre hX hg hj (mmaPath1 hpre hX hg (by omega) (by omega))
        (by simp) (by simp) mask inst leader rfl
    · exact prologue_not_elect hpre hX hg hj (mmaPath2 hpre hX hg (by omega) (by omega))
        (by simp) (by simp) mask inst leader rfl
    · exact prologue_not_elect hpre hX hg hj (mmaPath3 hpre hX hg (by omega) (by omega))
        (by simp) (by simp) mask inst leader rfl
    · exact prologue_not_elect hpre hX hg hj (mmaPath4 hpre hX hg (by omega) (by omega))
        (by simp) (by simp) mask inst leader rfl
    · exact prologue_not_elect hpre hX hg hj (mmaPath5 hpre hX hg (by omega) (by omega) (by omega))
        (by simp) (by simp) mask inst leader rfl
  rcases Nat.eq_or_lt_of_le hj6 with h6 | h7
  · exact h6.symm
  · exfalso
    have hs6 := mmaPath6 hpre hX hg hW' (by omega)
    obtain ⟨e6, he6⟩ : ∃ e, (X.tr g)[6]? = some e :=
      ⟨_, List.getElem?_eq_getElem (by omega)⟩
    have hrun := mma_run (stateAt_seven hs6 he6)
    have hj7 := hrun (j - 7) (by omega)
    rw [show 7 + (j - 7) = j by omega] at hj7
    rcases hj7 with hdead | ⟨m, hσ, hsite⟩
    · rcases V5.Frame.fired (fun _ => sound hpre) hX hj with ⟨τ, -, hτ, -⟩ | ⟨-, pc', f, h⟩
      · rw [hdead] at hτ
        cases hτ
      · cases h
    · exact mma_not_elect hpre hX hj hσ hsite mask inst leader rfl

/-- An exit stage has started no task: its position and its started flag are zero. -/
theorem taskPos_of_done {d : Mma.D} (h : d.site.done = true) : Mma.taskPos d = 0 := by
  obtain ⟨s, w, q, fp, ap, cp, r, x⟩ := d
  cases s <;> simp_all [Mma.taskPos, Mma.Site.done]

theorem taskStarted_of_done {d : Mma.D} (h : d.site.done = true) : Mma.taskStarted d = 0 := by
  obtain ⟨s, w, q, fp, ap, cp, r, x⟩ := d
  cases s <;> simp_all [Mma.taskStarted, Mma.Site.done]

/-- The finished data of the leader, from the counts of its exit stage after the events `take k`:
each slot commits 32 times per response poll, and the last poll's read claims no CTA. -/
theorem finished_of {X : Execution} {L : Launch} {g k : Nat} {m : Mma.D}
    (hk : k ≤ (X.tr g).length) (hC : Mma.Counts L g m ((X.tr g).take k)) (hd : m.site.done = true)
    (hleader : Loader.leader L g = true)
    (hE : ∀ e ∈ X.tr g, ∀ mask inst l, e.kind = .elect mask inst l → l = laneOf L g)
    (htail : ∀ i e, k ≤ i → (X.tr g)[i]? = some e →
      okPoll (Bar.loc L (g / L.block) ⟨.clc, 0, true⟩) e = false ∧
        ∀ s : Fin 4, commitsTo (emptyAt L g s) e = false) :
    (∀ s : Fin 4, (X.tr g).countP (commitsTo (inputEmpty L (g / L.block) s)) =
      32 * okPolls (Bar.loc L (g / L.block) ⟨.clc, 0, true⟩) (X.tr g)) ∧
    ∃ j pc p acq sc pcr, ∃ src : Acc, ∃ bs rr,
      okPolls (Bar.loc L (g / L.block) ⟨.clc, 0, true⟩) ((X.tr g).take j) + 1 =
        okPolls (Bar.loc L (g / L.block) ⟨.clc, 0, true⟩) (X.tr g) ∧
      X.get (g, j) = some ⟨pc, .wait (Bar.loc L (g / L.block) ⟨.clc, 0, true⟩) p true acq sc⟩ ∧
      X.get (g, j + 1) = some ⟨pcr, .rd src bs⟩ ∧
      src.SameFootprint ⟨⟨.shared, g / L.block, L.sharedBase + 144⟩, 16, false, false, .cta, 0,
          false⟩ ∧
      responseOf bs = some rr ∧ ¬ Loader.claims rr := by
  -- the tail moves neither the commits nor the response polls
  have hcnt : ∀ s : Fin 4, (X.tr g).countP (commitsTo (emptyAt L g s)) =
      ((X.tr g).take k).countP (commitsTo (emptyAt L g s)) := fun s =>
    countP_full_eq_take (fun i e hi he => (htail i e hi he).2 s)
  have hpol : okPolls (Bar.loc L (g / L.block) ⟨.clc, 0, true⟩) (X.tr g) =
      okPolls (Bar.loc L (g / L.block) ⟨.clc, 0, true⟩) ((X.tr g).take k) :=
    countP_full_eq_take (p := okPoll (Bar.loc L (g / L.block) ⟨.clc, 0, true⟩))
      (fun i e hi he => (htail i e hi he).1)
  -- the exit stage has no task running, and its counts are 128 per response poll
  have hT : 128 * okPolls (Bar.loc L (g / L.block) ⟨.clc, 0, true⟩) ((X.tr g).take k) =
      mcount L g ((X.tr g).take k) := by
    have h := hC.task
    rw [taskStarted_of_done hd, taskPos_of_done hd] at h
    exact h
  have hpos : 0 < okPolls (Bar.loc L (g / L.block) ⟨.clc, 0, true⟩) ((X.tr g).take k) := by
    rcases hC.exitPoll hd with h | h | ⟨e, he, mask, inst, l, hk', hne⟩
    · exact h
    · rw [hleader] at h
      exact absurd h (by simp)
    · exact absurd (hE e (List.mem_of_mem_take he) mask inst l hk') hne
  have hnl : m.site ≠ .clcLoad := fun h => by
    rw [h] at hd
    simp [Mma.Site.done] at hd
  obtain ⟨rr, hr, hH, hx, hdx⟩ := hC.held hnl hpos
  have hfo : Mma.firstOf rr = Loader.none32 := by
    have h1 := hx (fun h => by rw [h] at hd; simp [Mma.Site.done] at hd)
      (fun h => by rw [h] at hd; simp [Mma.Site.done] at hd)
    exact h1.symm.trans (hdx hd)
  obtain ⟨j, pc, p, acq, sc, pcr, a, bs, h1, h2, ha, hs, hrr, hcc⟩ := hH
  have hjk : j + 1 < k := by
    have := (List.getElem?_eq_some_iff.mp h2).1
    simp only [List.length_take] at this
    omega
  have htj : (X.tr g).take j = ((X.tr g).take k).take j := by
    rw [List.take_take, min_eq_left (by omega)]
  refine ⟨fun s => ?_, j, pc, p, acq, sc, pcr, a, bs, rr, ?_, ?_, ?_, ⟨ha, hs⟩, hrr,
    fun hc => hc hfo⟩
  · have hM : mcount L g ((X.tr g).take k) = 128 * okPolls (Bar.loc L (g / L.block) ⟨.clc, 0, true⟩)
        ((X.tr g).take k) := by
      omega
    have hs4 := s.isLt
    rw [inputEmpty_emptyAt, hcnt s, hpol, hC.rank s, hM]
    omega
  · rw [htj, hpol]
    exact hcc
  · show (X.tr g)[j]? = _
    rw [List.getElem?_take_of_lt (by omega)] at h1
    exact h1
  · show (X.tr g)[j + 1]? = _
    rw [List.getElem?_take_of_lt hjk] at h2
    exact h2

/-- The MMA leader thread: working, finished, or stopped at the end of its trace without an exit. -/
theorem mma_leader_thm {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}
    (hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X) :
    ∀ {g j pc mask inst : Nat}, g < L.threads → g / L.block % 2 = 0 →
    (g % L.block / 32 = 8 ∨ g % L.block / 32 = 9) →
    X.Elect (g, j) pc mask inst (laneOf L g) →
    (∃ m, V5.Frame.stateAt (code L) X g (X.tr g).length = some (some (.inr (.mma m))) ∧
      Mma.exitOff m =
      none ∧
      m.site ≠ .elect) ∨
    ((∀ s : Fin 4, (X.tr g).countP (commitsTo (inputEmpty L (g / L.block) s)) =
        32 * okPolls (Bar.loc L (g / L.block) ⟨.clc, 0, true⟩) (X.tr g)) ∧
      ∃ j pc p acq sc pcr, ∃ src : Acc, ∃ bs rr,
        okPolls (Bar.loc L (g / L.block) ⟨.clc, 0, true⟩) ((X.tr g).take j) + 1 =
          okPolls (Bar.loc L (g / L.block) ⟨.clc, 0, true⟩) (X.tr g) ∧
        X.get (g, j) = some ⟨pc, .wait (Bar.loc L (g / L.block) ⟨.clc, 0, true⟩) p true acq sc⟩ ∧
        X.get (g, j + 1) = some ⟨pcr, .rd src bs⟩ ∧
        src.SameFootprint ⟨⟨.shared, g / L.block, L.sharedBase + 144⟩, 16, false, false, .cta, 0,
            false⟩ ∧
        responseOf bs = some rr ∧ ¬ Loader.claims rr) ∨
    (V5.Frame.stateAt (code L) X g (X.tr g).length = none ∧ ∀ pc, (X.tr g).getLast? ≠
      some ⟨pc, .exit⟩) := by
  intro g j pc mask inst hg hl hw hj
  have hj' : X.get (g, j) = some ⟨pc, .elect mask inst (laneOf L g)⟩ := hj
  have hleader : Loader.leader L g = true := by simp [Loader.leader, hl]
  have hW' : Prologue.warpOf L g = 8 ∨ Prologue.warpOf L g = 9 := hw
  -- the election is the sixth event, and every election of the thread is that one
  have hj6 : j = 6 := elect_index hpre hX hg hw hl hj'
  subst hj6
  have htr := V5.Frame.trace (fun _ => sound hpre) hX hg
  have he6 : (X.tr g)[6]? = some ⟨pc, .elect mask inst (laneOf L g)⟩ := hj'
  have hlen6 : 6 < (X.tr g).length := (List.getElem?_eq_some_iff.mp he6).1
  have hs6 := mmaPath6 hpre hX hg hW' (by omega)
  have hrun := mma_run (stateAt_seven hs6 he6)
  have hE : ∀ e ∈ X.tr g, ∀ mask' inst' l, e.kind = .elect mask' inst' l → l = laneOf L g := by
    intro e he mask' inst' l hk
    obtain ⟨i, hi, hie⟩ := List.mem_iff_getElem.mp he
    have hgi : X.get (g, i) = some e := by
      show (X.tr g)[i]? = some e
      rw [List.getElem?_eq_getElem hi, hie]
    have hei : e = ⟨e.pc, .elect mask' inst' l⟩ := by
      obtain ⟨p, k⟩ := e
      simp only at hk ⊢
      rw [hk]
    rw [hei] at hgi
    have hi6 : i = 6 := elect_index hpre hX hg hw hl hgi
    subst hi6
    have h := Option.some.inj (he6.symm.trans hgi)
    simp only [Event.mk.injEq, Kind.elect.injEq] at h
    exact h.2.2.2.symm
  have hN : 7 + ((X.tr g).length - 7) = (X.tr g).length := by omega
  have hend := hrun ((X.tr g).length - 7) (by omega)
  rw [hN] at hend
  rcases hend with hdead | ⟨m, hσ, hsite⟩
  · by_cases hexit : ∃ pc', (X.tr g).getLast? = some ⟨pc', .exit⟩
    · -- the thread exited: its last event leaves the exit stage, which counts the trace
      obtain ⟨pcx, hlast⟩ := hexit
      have hget : (X.tr g)[(X.tr g).length - 1]? = some ⟨pcx, .exit⟩ := by
        rw [← List.getLast?_eq_getElem?]
        exact hlast
      have hk1 : 7 ≤ (X.tr g).length - 1 := by
        by_contra hlt
        have h6eq : (X.tr g).length - 1 = 6 := by omega
        rw [h6eq, he6] at hget
        simp at hget
      have hk := hrun ((X.tr g).length - 1 - 7) (by omega)
      rw [show 7 + ((X.tr g).length - 1 - 7) = (X.tr g).length - 1 by omega] at hk
      rcases hk with hnone | ⟨m', hσ', hsite'⟩
      · exfalso
        rcases V5.Frame.fired (fun _ => sound hpre) hX hget with ⟨τ, -, hτ, -⟩ | ⟨-, pc', f, h⟩
        · rw [hnone] at hτ
          cases hτ
        · cases h
      · have hdone : m'.site.done = true := by
          by_contra hnd
          have hnd' : m'.site.done = false := by simpa using hnd
          have hne : m'.site ≠ .exit := by
            intro h
            rw [h] at hnd'
            simp [Mma.Site.done] at hnd'
          exact mma_not_exit hpre hX hget hσ' hne rfl
        have hC' : Mma.Counts L g m' ((X.tr g).take ((X.tr g).length - 1)) :=
          threadCounts_run hpre hg htr _ _ hσ'
        have htail : ∀ i e, (X.tr g).length - 1 ≤ i → (X.tr g)[i]? = some e →
            okPoll (Bar.loc L (g / L.block) ⟨.clc, 0, true⟩) e = false ∧
              ∀ s : Fin 4, commitsTo (emptyAt L g s) e = false := by
          intro i e hi he
          rcases Nat.eq_or_lt_of_le hi with h | h
          · subst h
            have hee : e = ⟨pcx, .exit⟩ := Option.some.inj (he.symm.trans hget)
            subst hee
            exact ⟨okPoll_notWait (fun l p ok acq sc h => by simp at h),
              fun s => commitsTo_of_notCommit (fun sp h => by simp at h)⟩
          · exfalso
            rw [List.getElem?_eq_none (by omega)] at he
            cases he
        exact Or.inr (Or.inl (finished_of (by omega) hC' hdone hleader hE htail))
    · exact Or.inr (Or.inr ⟨hdead, fun pc' h => hexit ⟨pc', h⟩⟩)
  · by_cases hd : m.site.done = true
    · have hC : Mma.Counts L g m ((X.tr g).take (X.tr g).length) :=
        threadCounts_run hpre hg htr _ _ hσ
      refine Or.inr (Or.inl (finished_of (le_refl _) hC hd hleader hE ?_))
      intro i e hi he
      exfalso
      rw [List.getElem?_eq_none hi] at he
      cases he
    · exact Or.inl ⟨m, hσ, exitOff_of_not_done (by simpa using hd), hsite⟩
end
end PTX.Kernels.Fp16Gemm8192.Proof

/-! ## ArrivePhase -/
namespace PTX.Kernels.Fp16Gemm8192.Proof
open PTX PTX.Proof PTX.V5 PTX.V5.Core PTX.V5.Domain
noncomputable section
variable {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat}
/-- The sites of the arrival kind are before the exit stage. -/
theorem arrive_kind_phase {d : ThreadD} (h : nextKind d = .arrive) : d.clPhase ≤ 1 := by
  rcases d with p | (l | m | s | c)
  · cases hs : p.site <;> simp [nextKind, prologueKind, hs] at h
  · cases hs : l.site <;> simp [nextKind, loaderKind, hs, ThreadD.clPhase] at h ⊢
  · cases hs : m.site <;> simp [nextKind, mmaKind, hs, ThreadD.clPhase] at h ⊢
  · cases hs : s.site <;> simp [nextKind, schedKind, hs, ThreadD.clPhase] at h ⊢
  · cases hs : c.site <;> simp [nextKind, consKind, hs, ThreadD.clPhase] at h ⊢

/-- **An mbarrier arrival is before the thread's exit arrival.** -/
theorem arrive_phase_fact {X : Execution} (hpre : Pre P L mem0)
    (hX : Consistent L kernel Prod mem0 X) {k : Nat} {e : Event} {d : ThreadD}
    (he : X.get (g, k) = some e) (hσ : V5.Frame.stateAt (code L) X g k = some (some d)) {m : Loc}
    {tx c : Nat} {rel : Bool} {sc : MbarScope} (hk : e.kind = .arrive m tx c rel sc) :
    d.clPhase ≤ 1 := by
  obtain ⟨t, ins, o, -, -, hc, hf⟩ :=
    PTX.V5.Frame.fired_site (fun _ => sound hpre) hX he hσ (.inl rfl)
  have hop : arriveOp ins.op = true := by
    cases h : arriveOp ins.op
    · exact absurd hk (notArrive_of_arriveOp h hf _ _ _ _ _)
    · rfl
  have hk' := site_kindOp d hc
  apply arrive_kind_phase
  have hc' : opEventClass ins.op = .arrive := by simpa [arriveOp] using hop
  cases hop' : ins.op <;> simp [hop', opEventClass] at hc'
  case mem a => cases hkind : a.kind <;> simp [hkind] at hc'
  case warp w =>
    cases hkind : w.kind <;> simp [hkind] at hc'
    cases ‹VoteMode› <;> simp_all
  case fence f => cases f <;> simp at hc'
  case mbarArrive =>
    rw [hop'] at hk'
    cases hkind : nextKind d <;> simp [hkind, kindOp] at hk' ⊢
end
end PTX.Kernels.Fp16Gemm8192.Proof

/-! ## MmaAcc -/
namespace PTX.Kernels.Fp16Gemm8192.Proof
open PTX PTX.Proof PTX.V5 PTX.V5.Core PTX.V5.Domain
noncomputable section
set_option maxRecDepth 100000
namespace Mma
variable {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat}
/-- The MMA thread polls at its full polls (slot `s`'s full barrier, the trip parity), its
accumulator poll (its accumulator's empty barrier, `ap`) and its CLC poll. -/
theorem wait_site (hpre : Pre P L mem0) {d : D} {t : TState} {ins : Instr} {e : Event}
    {o : Option TState} (hi : Inv d) (hat : AtD L g d t)
    (hc : kernel.code[d.site.pc]? =
      some ins) (hf : Fires d.site.pc (eventTmpl Prod L g t ins.op) e o)
    {m : Loc} {p : Nat} {ok acq : Bool} {sc : MbarScope} (hk : e.kind = .wait m p ok acq sc) :
    (∃ s : Fin 4, d.site = .full s ∧ m = Bar.loc L (g / L.block) ⟨.input, s.val, true⟩ ∧
      p = d.fp) ∨
    (d.site = .accWait ∧ m = accBar L g (d.w % 2) false ∧ p = d.ap) ∨
    (d.site = .clcWait ∧ m.addr = L.sharedBase + 104) := by
  obtain ⟨site, w, q, fp, ap, cp, r, x⟩ := d
  cases hp : site.polls with
  | false => exact (notWait_of_op (code_notPoll site hp hc) hf _ _ _ _ _
    hk).elim
  | true =>
    cases site with
    | full s =>
      obtain ⟨ok', acq', sc', rfl⟩ := full_event hpre s rfl hi hat hc hf
      simp only [Kind.wait.injEq] at hk
      obtain ⟨rfl, rfl, -⟩ := hk
      exact .inl ⟨s, rfl, by simp only [Bar.loc, Bar.off, Nat.add_assoc], rfl⟩
    | accWait =>
      obtain ⟨ok', acq', sc', rfl⟩ := accWait_event hpre rfl hi hat hc hf
      simp only [Kind.wait.injEq] at hk
      obtain ⟨rfl, rfl, -⟩ := hk
      exact .inr (.inl ⟨rfl, by simp only [Bar.loc, Bar.off, Loc.mk.injEq, true_and]; omega, rfl⟩)
    | clcWait =>
      obtain ⟨p', ok', acq', sc', -, rfl⟩ := clcWait_event hpre rfl hat hc hf
      simp only [Kind.wait.injEq] at hk
      obtain ⟨rfl, -⟩ := hk
      exact .inr (.inr ⟨rfl, rfl⟩)
    | _ => simp [Site.polls] at hp

/-- The MMA thread commits at its slot commits and at its accumulator commit. -/
theorem commit_site (hpre : Pre P L mem0) (hg : g < L.threads) {d : D} {t : TState} {ins : Instr}
    {e : Event} {o : Option TState} (hat : AtD L g d t)
    (hc : kernel.code[d.site.pc]? =
      some ins) (hf : Fires d.site.pc (eventTmpl Prod L g t ins.op) e o)
    {sp : TcCommit.Spec} (hk : e.kind = .tc (.commit sp)) :
    (∃ s : Fin 4, d.site = .commit s ∧ sp = commitSpec L g s) ∨
    (d.site = .accCommit ∧ sp = accSpec L g d.w) := by
  obtain ⟨site, w, q, fp, ap, cp, r, x⟩ := d
  by_cases hs : site.commits = false
  · exact (notCommit_fires site hs hc hf sp hk).elim
  · cases site with
    | commit s =>
      obtain rfl := commit_event hpre hg s rfl hat hc hf
      cases hk
      exact .inl ⟨s, rfl, rfl⟩
    | accCommit =>
      obtain rfl := accCommit_spec hpre hg rfl hat hc hf
      cases hk
      exact .inr ⟨rfl, rfl⟩
    | _ => simp [Site.commits] at hs
end Mma

/-- An MMA thread's poll of accumulator empty barrier `j` uses the parity after its own successful
polls on it. -/
theorem Mma.acc_poll_parity {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}
    (hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X) {g : Nat} (hg : g < L.threads)
    {k : Nat} {e : Event} (he : X.get (g, k) = some e) {m : Mma.D}
    (hσ : (code L g).toMachine.after (some (code L g).init) ((X.tr g).take k) =
      some (some (.inr (.mma m))))
    {j p : Nat} {ok acq : Bool} {sc : MbarScope} (hj : j < 2)
    (hk : e.kind = .wait (Mma.accBar L g j false) p ok acq sc) :
    p % 2 = (okPolls (Mma.accBar L g j false) ((X.tr g).take k) + 1) % 2 := by
  have htr := V5.Frame.trace (fun _ => sound hpre) hX hg
  obtain ⟨t, ins, o, hat, hi, hc, hfire⟩ :=
    V5.Frame.fired_site (fun _ => sound hpre) hX he hσ (.inl rfl)
  have hC : Mma.Counts L g m ((X.tr g).take k) := threadCounts_run hpre hg htr k _ hσ
  rcases Mma.wait_site hpre hi.1 hat hc hfire hk with ⟨s, -, h, -⟩ | ⟨hs, h, rfl⟩ | ⟨-, h⟩
  · have := congrArg Loc.addr h
    simp only [Bar.loc, Bar.off] at this
    omega
  · have hjw : j = m.w % 2 := by
      have := congrArg Loc.addr h
      simp only [Bar.loc, Bar.off] at this
      omega
    subst hjw
    have hA := hC.accPar (by rw [hs]; decide) (by simp [Mma.Site.done, hs])
    simp only [Mma.holdsAcc, hs] at hA
    omega
  · simp only [Bar.loc, Bar.off] at h
    omega

/-- An MMA thread's commit to accumulator full barrier `j` follows a successful poll of accumulator
empty barrier `j` that no earlier commit to it has used. -/
theorem Mma.acc_commit_budget {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}
    (hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X) {g : Nat} (hg : g < L.threads)
    {k : Nat} {e : Event} (he : X.get (g, k) = some e) {m : Mma.D}
    (hσ : (code L g).toMachine.after (some (code L g).init) ((X.tr g).take k) =
      some (some (.inr (.mma m))))
    {sp : TcCommit.Spec} {j : Nat} (hj : j < 2) (hk : e.kind = .tc (.commit sp))
    (hm : sp.mbar = Mma.accBar L g j true) :
    ((X.tr g).take k).countP (commitsTo sp.mbar) + 1 ≤
      okPolls (Mma.accBar L g j false) ((X.tr g).take k) := by
  have htr := V5.Frame.trace (fun _ => sound hpre) hX hg
  obtain ⟨t, ins, o, hat, -, hc, hfire⟩ :=
    V5.Frame.fired_site (fun _ => sound hpre) hX he hσ (.inl rfl)
  have hC : Mma.Counts L g m ((X.tr g).take k) := threadCounts_run hpre hg htr k _ hσ
  rcases Mma.commit_site hpre hg hat hc hfire hk with ⟨s, -, rfl⟩ | ⟨hs, rfl⟩
  · have := congrArg Loc.addr hm
    simp only [commitSpec, Bar.loc, Bar.off] at this
    omega
  · have hjw : j = m.w % 2 := by
      have := congrArg Loc.addr hm
      simp only [accSpec, Bar.loc, Bar.off] at this
      omega
    have hA := hC.acc j hj
    rw [hm]
    simp [hjw, Mma.holdsAcc, hs] at hA ⊢
    omega
end
end PTX.Kernels.Fp16Gemm8192.Proof
