-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.TmlFa4Fwd.Proof.Ref.Trace
public import Lemmas.Exec.Order.ElectSiteOrdinal
import Kernels.TmlFa4Fwd.Proof.Ref.LoaderV5
import Kernels.TmlFa4Fwd.Proof.Ref.TraceStart

public section

/-! # The loader warps' ledger (`Ref/LoaderLedger.lean`)

The counts of a loader lane's mbarrier events (successful polls, arrivals, tensor copies and
`cp.async` arrive-ons of every object `Iface.Mb`) before each event of its trace, as closed forms of
the loader machine's site and four ghosts (`snap`): the K packet `j` of the current block, the
packets `A` of the tile, the warm rounds `R` done and whether Bias group 6 ran (`t6`); with the
register words they rest on (`Words`: the ring slot and parity, the Bias and Q parities), the
elections before an elected site (`ElectBefore`) and the closure of every `cp.async` by a later
arrive-on outside a packet (`CopyClosed`). `W` (`Won`) is whether the lane wins its full-mask
elections (all of a lane's elections return one leader, `ElectOk`).

* `step`: the ledger is preserved by every step of the loader machine (all 539 sites);
* `led_entry`: it holds at the role's entry (the startup counts nothing);
* `led_at`: **it holds at every followed loader state before an event of the trace**. -/

namespace PTX.Kernels.TmlFa4Fwd.Proof.TraceLoader
open PTX PTX.V5 PTX.V5.Core PTX.Kernels.TmlFa4Fwd.Proof.Iface PTX.Kernels.TmlFa4Fwd.Proof.Thread
open PTX.Kernels.TmlFa4Fwd.Proof.Arith32 PTX.Kernels.TmlFa4Fwd.Proof.Loader PTX.MbarRing

noncomputable section

variable {p : Params} {L : Launch} {m : Mem0} {X : Execution}

theorem sb_lt (hp : Pre p L m) : L.sharedBase + 232448 ≤ 2 ^ 18 := hp.shared.2.1

/-- `smLoc` of the shared base plus a small offset is the object at that offset. -/
theorem smLoc_sb (hp : Pre p L m) {g : Nat} (o : Nat) (ho : o < 2 ^ 20) :
    smLoc L g (sbW L) o = Tm.bar L (cta L g) o := by
  have := sb_lt hp
  simp only [smLoc, Tm.bar, cta, sbW, wrapAddr, truncBits, BitVec.toNat_ofNat, BitVec.toNat_add,
    BitVec.toNat_ofInt, Loc.mk.injEq, true_and]
  omega

theorem smLoc_addi (hp : Pre p L m) {g : Nat} (o : Nat) (ho : o < 2 ^ 20) :
    smLoc L g (addi (sbW L) o) 0 = Tm.bar L (cta L g) o := by
  have := sb_lt hp
  simp only [smLoc, Tm.bar, cta, addi, r32, i32, sbW, wrapAddr, truncBits, BitVec.toNat_ofNat,
    BitVec.toNat_add, BitVec.toNat_ofInt, Loc.mk.injEq, true_and]
  omega

theorem slotBase_toNat (hp : Pre p L m) (j : Nat) :
    (add32 (sbW L) (shl (BitVec.ofNat 64 (j % 3)) 3)).toNat = L.sharedBase + 8 * (j % 3) := by
  have := sb_lt hp
  have h3 : j % 3 = 0 ∨ j % 3 = 1 ∨ j % 3 = 2 := by omega
  rcases h3 with h | h | h <;> rw [h] <;>
    simp [add32, shl, r32, i32, sbW, truncBits] <;> omega

theorem smLoc_empty (hp : Pre p L m) {g : Nat} (j : Nat) :
    smLoc L g (addi (add32 (sbW L) (shl (BitVec.ofNat 64 (j % 3)) 3)) 56) 0 =
      Tm.bar L (cta L g) (56 + 8 * (j % 3)) := by
  have := sb_lt hp
  have h := slotBase_toNat (L := L) hp j
  generalize add32 (sbW L) (shl (BitVec.ofNat 64 (j % 3)) 3) = x at h ⊢
  simp only [smLoc, Tm.bar, cta, addi, r32, i32, wrapAddr, truncBits, BitVec.toNat_ofNat,
    BitVec.toNat_add, BitVec.toNat_ofInt, Loc.mk.injEq, true_and, h]
  omega

theorem smLoc_full (hp : Pre p L m) {g : Nat} (j : Nat) :
    smLoc L g (add32 (sbW L) (shl (BitVec.ofNat 64 (j % 3)) 3)) 32 =
      Tm.bar L (cta L g) (32 + 8 * (j % 3)) := by
  have := sb_lt hp
  have h := slotBase_toNat (L := L) hp j
  generalize add32 (sbW L) (shl (BitVec.ofNat 64 (j % 3)) 3) = x at h ⊢
  simp only [smLoc, Tm.bar, cta, wrapAddr, truncBits, BitVec.toNat_ofNat, BitVec.toNat_add,
    BitVec.toNat_ofInt, Loc.mk.injEq, true_and, h]
  omega

theorem emptyAt_loc (hp : Pre p L m) {g : Nat} (j : Nat) :
    smLoc L g (emptyAt L (BitVec.ofNat 64 (j % 3))) 0 = Tm.bar L (cta L g) (56 + 8 * (j % 3)) :=
  smLoc_empty hp j


/-! ## Ledger closed forms -/

/-- The first packet of a period's block (`j`: the K packet of the current later block). -/
@[expose] def pbase : Per → Nat → Nat
  | .prime, _ => 0
  | _, j => j

/-- The packet of half `v` of a period's block. -/
@[expose] def pkt (per : Per) (v : Bool) (j : Nat) : Nat := pbase per j + if v then 1 else 0

/-- The packets a state has acquired (successful empty polls) and published (arrive-ons). -/
@[expose] def kvPos (s : Site) (j A : Nat) : Nat × Nat :=
  match s with
  | .pgLd per _ | .pgSt per _ | .rwSt per _ => (pbase per j, pbase per j)
  | .slot per v => (pkt per v j, pkt per v j)
  | .ptP per v _ | .ptR per v _ | .ptS per v _ | .lw per v _ | .xl per v _ | .xh per v _
  | .cp per v _ _ | .commit per v | .arrive per v => (pkt per v j + 1, pkt per v j)
  | .tw t | .te t _ | .ta t | .tc t _ =>
    if t.val < 4 then (1, 1) else if t.val < 6 then (j + 1, j + 1) else (j, j)
  | .dw i => (A + i.val, A)
  | .dq | .de | .da | .exit => (A + 3, A)
  | .word sk | .down sk | .up sk _ | .total sk => if scanLate sk then (A, A) else (0, 0)
  | .vote l | .pre l | .tiles l => if l then (A, A) else (0, 0)
  | _ => (0, 0)

/-- The phases of the loader for its TMA groups. -/
inductive Ph where
  | sched | primeK | primeV | warmK | warmV | steady | late
  | grp (t : Fin 7) (σ : Nat)
  | drain (i : Nat)

/-- The phase of a block's half. -/
@[expose] def blkPh : Per → Bool → Ph
  | .prime, false => .primeK
  | .prime, true => .primeV
  | .warm, false => .warmK
  | .warm, true => .warmV
  | .steady, _ => .steady

/-- The phase of a site (`σ`: the step within a TMA group). -/
@[expose] def ph : Site → Ph
  | .pgLd per _ | .pgSt per _ | .rwSt per _ => blkPh per false
  | .slot per v | .ptP per v _ | .ptR per v _ | .ptS per v _ | .lw per v _ | .xl per v _
  | .xh per v _ | .cp per v _ _ | .commit per v | .arrive per v => blkPh per v
  | .tw t => .grp t 0
  | .te t i => .grp t (2 * i.val + 1)
  | .ta t => .grp t 2
  | .tc t c => .grp t (2 * c.val + 4)
  | .dw i => .drain i.val
  | .dq => .drain 3
  | .de => .drain 4
  | .da => .drain 5
  | .exit => .drain 6
  | .word sk | .down sk | .up sk _ | .total sk => if scanLate sk then .late else .sched
  | .vote l | .pre l | .tiles l => if l then .late else .sched
  | _ => .sched

/-- The progress of the TMA groups after the first block: groups 0-3 done, then `n4`, `n5`,
`n6` for groups 4, 5, 6. -/
@[expose] def late4 (n4 n5 n6 : Nat) (t : Fin 7) : Nat :=
  if t.val < 4 then 7 else if t.val = 4 then n4 else if t.val = 5 then n5 else n6

/-- The progress `7 n + σ` of TMA group `t` (`n` instances done, `σ` steps into the current). -/
@[expose] def prog (b : Bool) (φ : Ph) (R : Nat) (t6 : Bool) (A : Nat) (t : Fin 7) : Nat :=
  if b then 0 else
  match φ with
  | .sched | .primeK => 0
  | .primeV => if t.val < 4 then 7 else 0
  | .warmK => late4 (7 * R) (7 * R) 0 t
  | .warmV => late4 (7 * R + 7) (7 * R + 7) 0 t
  | .steady | .late => late4 (7 * R) (7 * R) (if t6 then 7 else 0) t
  | .drain _ => if A = 0 then 0 else late4 (7 * R) (7 * R) (if t6 then 7 else 0) t
  | .grp t' σ =>
    if t'.val < 4 then (if t.val < t'.val then 7 else if t = t' then σ else 0)
    else if t'.val = 4 then late4 (7 * R + σ) (7 * R) 0 t
    else if t'.val = 5 then late4 (7 * R + 7) (7 * R + σ) 0 t
    else late4 (7 * R) (7 * R) σ t

/-- Warp 14 has polled the second Q stage's empty object in its drain. -/
@[expose] def dqDone (b : Bool) : Site → Bool
  | .de | .da | .exit => !b
  | _ => false

/-- Warp 14's elected lane has made its drain arrival. -/
@[expose] def daDone (b W : Bool) : Site → Bool
  | .exit => !b && W
  | _ => false

/-- Warp 14 has made its drain's election. -/
@[expose] def deDone (b : Bool) : Site → Bool
  | .da | .exit => !b
  | _ => false

/-- The `cp.async` copies of the current packet before a site. -/
@[expose] def cpPos : Site → Nat
  | .lw _ _ h => 16 * h.val
  | .xl _ _ i | .xh _ _ i => 2 * i.val
  | .cp _ _ i c => 2 * i.val + c.val
  | .commit .. | .arrive .. => 32
  | _ => 0

/-- The packet's arrive-on site (its `cp.async` group is committed). -/
@[expose] def isArr : Site → Bool
  | .arrive .. => true
  | _ => false

/-- The program counters of the first election of each TMA group of a produced object: Q stage 0
(group 0), Q stage 1 (group 2 and the drain's election), Bias stage 0 (groups 1, 4, 6) and Bias
stage 1 (groups 3, 5). -/
@[expose] def famPcs : Fin 4 → List Nat
  | 0 => [682]
  | 1 => [733, 1896]
  | 2 => [707, 1149, 1364]
  | 3 => [759, 1178]

/-- The sites of family `f`'s elections. -/
@[expose] def famS (f : Fin 4) (pc : Nat) : Bool := decide (pc ∈ famPcs f)

/-- The first elections done of `7 n + σ` of a TMA group (`σ ≥ 2`: past its first election). -/
abbrev elOf (P : Nat) : Nat := (P + 5) / 7

/-- The elections of each family before a state. -/
@[expose] def esOf (P : Fin 7 → Nat) (dd : Bool) : Fin 4 → Nat
  | 0 => elOf (P 0)
  | 1 => elOf (P 2) + if dd then 1 else 0
  | 2 => elOf (P 1) + elOf (P 4) + elOf (P 6)
  | 3 => elOf (P 3) + elOf (P 5)

/-- The closed-form values of the counters at a state. -/
structure Snap where
  na : Nat
  np : Nat
  P : Fin 7 → Nat
  dq : Bool
  da : Bool
  cp : Nat
  co : Nat
  es : Fin 4 → Nat

/-- The snapshot of a site with the ghosts. -/
@[expose] def snap (b W : Bool) (s : Site) (j A R : Nat) (t6 : Bool) : Snap :=
  ⟨(kvPos s j A).1, (kvPos s j A).2, prog b (ph s) R t6 A, dqDone b s, daDone b W s,
    32 * (kvPos s j A).2 + cpPos s, (kvPos s j A).2 + (if isArr s then 1 else 0),
    esOf (prog b (ph s) R t6 A) (deDone b s)⟩

/-- Whether an event is a `cp.async.commit_group`. -/
@[expose] def isACom (e : Event) : Bool := match e.kind with | .asyncCommit => true | _ => false

/-- The `cp.async.commit_group`s of `g` before event `k`. -/
@[expose] def acoms (X : Execution) (g k : Nat) : Nat := (pre X g k).countP isACom

/-- `#{m < n | m % 3 = i}`. -/
@[expose] def cnt (n i : Nat) : Nat := (n + 2 - i) / 3

abbrev bit (c : Bool) : Nat := if c then 1 else 0
abbrev pollsOf (P : Nat) : Nat := (P + 6) / 7
abbrev arrsOf (P : Nat) : Nat := (P + 4) / 7
abbrev issOf (P : Nat) : Nat := (P + 2) / 7 + P / 7
abbrev wb (W : Bool) (n : Nat) : Nat := if W then n else 0

/-- Successful polls. -/
@[expose] def FP (σ : Snap) : Mb → Nat
  | .kvEmpty i => cnt σ.na i.val
  | .qEmpty st => if st.val = 0 then pollsOf (σ.P 0) else pollsOf (σ.P 2) + bit σ.dq
  | .biasEmpty st => if st.val = 0 then pollsOf (σ.P 1) + pollsOf (σ.P 4) + pollsOf (σ.P 6)
    else pollsOf (σ.P 3) + pollsOf (σ.P 5)
  | _ => 0

/-- Arrivals. -/
@[expose] def FA (W : Bool) (σ : Snap) : Mb → Nat
  | .qFull st => if st.val = 0 then wb W (arrsOf (σ.P 0)) else wb W (arrsOf (σ.P 2)) + bit σ.da
  | .biasFull st => if st.val = 0 then wb W (arrsOf (σ.P 1) + arrsOf (σ.P 4) + arrsOf (σ.P 6))
    else wb W (arrsOf (σ.P 3) + arrsOf (σ.P 5))
  | _ => 0

/-- Tensor copies. -/
@[expose] def FI (W : Bool) (σ : Snap) : Mb → Nat
  | .qFull st => if st.val = 0 then wb W (issOf (σ.P 0)) else wb W (issOf (σ.P 2))
  | .biasFull st => if st.val = 0 then wb W (issOf (σ.P 1) + issOf (σ.P 4) + issOf (σ.P 6))
    else wb W (issOf (σ.P 3) + issOf (σ.P 5))
  | _ => 0

/-- Arrive-ons. -/
@[expose] def FO (σ : Snap) : Mb → Nat
  | .kvFull i => cnt σ.np i.val
  | _ => 0

/-- **The counters of thread `g` before its event `k` are the closed forms of `σ`.** -/
@[expose] def Counts (L : Launch) (X : Execution) (g k : Nat) (W : Bool) (σ : Snap) : Prop :=
  (∀ c : Mb, polls L X g k c = FP σ c ∧ arrs L X g k c = FA W σ c ∧ issues L X g k c = FI W σ c ∧
    arriveOns L X g k c = FO σ c) ∧ copies X g k = σ.cp ∧ acoms X g k = σ.co ∧
    ∀ f, ElectOrd.siteOrdinal (famS f) X g k = σ.es f

/-- The effect of event `e` on the closed forms of the copies, commits and family elections. -/
@[expose] def AuxEff (e : Event) (σ σ' : Snap) : Prop :=
  σ'.cp = σ.cp + bit (isCopy e) ∧ σ'.co = σ.co + bit (isACom e) ∧
    ∀ f, σ'.es f = σ.es f + bit (ElectOrd.atSites (famS f) e)

/-- The effect of event `e` on the closed forms. -/
@[expose] def Eff (L : Launch) (g : Nat) (W : Bool) (e : Event) (σ σ' : Snap) : Prop :=
  (∀ c : Mb, FP σ' c = FP σ c + bit (okPoll (c.loc L (cta L g)) e) ∧
    FA W σ' c = FA W σ c + bit (arrivesOn (c.loc L (cta L g)) e) ∧
    FI W σ' c = FI W σ c + bit (issuesTo (c.loc L (cta L g)) e) ∧
    FO σ' c = FO σ c + bit (arriveOnTo (c.loc L (cta L g)) e)) ∧ AuxEff e σ σ'

theorem counts_step {g k : Nat} {W : Bool} {e : Event} {σ σ' : Snap}
    (hC : Counts L X g k W σ) (he : X.get (g, k) = some e) (hE : Eff L g W e σ σ') :
    Counts L X g (k + 1) W σ' := by
  obtain ⟨hC, hcp, hco, hes⟩ := hC
  obtain ⟨hE, ecp, eco, ees⟩ := hE
  refine ⟨fun c => ?_, ?_, ?_, fun f => ?_⟩
  rotate_left
  · simp only [copies, pre] at hcp ⊢
    rw [countP_succ he, hcp, ecp]
  · simp only [acoms, pre] at hco ⊢
    rw [countP_succ he, hco, eco]
  · simp only [ElectOrd.siteOrdinal] at hes ⊢
    rw [countP_succ he, hes, ees]
  obtain ⟨h1, h2, h3, h4⟩ := hC c
  obtain ⟨e1, e2, e3, e4⟩ := hE c
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [polls, okPolls, pre] at h1 ⊢
    rw [countP_succ he, h1, e1]
  · simp only [arrs, arrivals, pre] at h2 ⊢
    rw [countP_succ he, h2, e2]
  · simp only [issues, pre] at h3 ⊢
    rw [countP_succ he, h3, e3]
  · simp only [arriveOns, pre] at h4 ⊢
    rw [countP_succ he, h4, e4]

/-- An event that no counter counts. -/
@[expose] def Quiet (e : Event) : Prop :=
  ∀ m, okPoll m e = false ∧ arrivesOn m e = false ∧ issuesTo m e = false ∧ arriveOnTo m e = false

theorem quiet_of {e : Event} (h1 : ∀ l p acq sc, e.kind ≠ .wait l p true acq sc)
    (h2 : ∀ l tx c rel sc, e.kind ≠ .arrive l tx c rel sc) (h3 : ∀ a s, e.kind ≠ .tensorIssue a s)
    (h4 : ∀ l, e.kind ≠ .asyncArrive l true) : Quiet e := by
  intro m
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold okPoll sourceWaitSuccess; split
    · next h => exact absurd h (h1 _ _ _ _)
    · rfl
  · unfold arrivesOn sourceArrive; split
    · next h => exact absurd h (h2 _ _ _ _ _)
    · rfl
  · unfold issuesTo; split
    · next h => exact absurd h (h3 _ _)
    · rfl
  · unfold arriveOnTo; split
    · next h => exact absurd h (h4 _)
    · rfl

/-- Quiet by kind: the kind is none of the counted ones. -/
macro "quiet" : tactic => `(tactic| (apply quiet_of <;> intros <;> simp_all))

theorem cnt_succ (n i : Nat) (hi : i < 3) : cnt (n + 1) i = cnt n i + bit (decide (n % 3 = i)) := by
  unfold cnt bit
  by_cases h : n % 3 = i <;> simp [h] <;> omega



/-! ## Ring words -/

theorem mod3_cases (j : Nat) : j % 3 = 0 ∨ j % 3 = 1 ∨ j % 3 = 2 := by omega

theorem nslot_mod (j : Nat) :
    nslot (BitVec.ofNat 64 (j % 3)) = BitVec.ofNat 64 ((j + 1) % 3) := by
  rcases mod3_cases j with h | h | h <;>
    rw [h, show (j + 1) % 3 = (j % 3 + 1) % 3 by omega, h] <;> decide

theorem npar_mod (j : Nat) :
    npar (BitVec.ofNat 64 (j % 3)) (BitVec.ofNat 64 ((j / 3 + 1) % 2)) =
      BitVec.ofNat 64 (((j + 1) / 3 + 1) % 2) := by
  have h2 : (j / 3 + 1) % 2 = 0 ∨ (j / 3 + 1) % 2 = 1 := by omega
  rcases mod3_cases j with h | h | h
  · rw [h, show ((j + 1) / 3 + 1) % 2 = (j / 3 + 1) % 2 by omega]
    rcases h2 with h2 | h2 <;> rw [h2] <;> decide
  · rw [h, show ((j + 1) / 3 + 1) % 2 = (j / 3 + 1) % 2 by omega]
    rcases h2 with h2 | h2 <;> rw [h2] <;> decide
  · rw [h, show ((j + 1) / 3 + 1) % 2 = ((j / 3 + 1) % 2 + 1) % 2 by omega]
    rcases h2 with h2 | h2 <;> rw [h2] <;> decide

/-- The ring slot and parity registers hold those of packet `j`. -/
@[expose] def SlotIs (v : V) (j : Nat) : Prop :=
  v.slot = BitVec.ofNat 64 (j % 3) ∧ v.par = BitVec.ofNat 64 ((j / 3 + 1) % 2)

theorem SlotIs.next {v : V} {j : Nat} (h : SlotIs v j) :
    nslot v.slot = BitVec.ofNat 64 ((j + 1) % 3) ∧
      npar v.slot v.par = BitVec.ofNat 64 (((j + 1) / 3 + 1) % 2) := by
  obtain ⟨hs, hp⟩ := h
  rw [hs, hp]
  exact ⟨nslot_mod j, npar_mod j⟩

theorem SlotIs.round {v : V} {j : Nat} (h : SlotIs v j) : SlotIs (roundV v) (j + 2) := by
  obtain ⟨h1, h2⟩ := h.next
  show nslot (nslot v.slot) = _ ∧ npar (nslot v.slot) (npar v.slot v.par) = _
  rw [h1, h2, nslot_mod (j + 1), npar_mod (j + 1)]
  exact ⟨rfl, rfl⟩

theorem bq_flip (R : Nat) :
    (r32 (BitVec.ofNat 64 (R % 2)) ^^^ i32 1) = BitVec.ofNat 64 ((R + 1) % 2) := by
  have : R % 2 = 0 ∨ R % 2 = 1 := by omega
  rcases this with h | h
  · rw [h, show (R + 1) % 2 = 1 by omega]; decide
  · rw [h, show (R + 1) % 2 = 0 by omega]; decide

/-- Warp 14's TMA and drain sites. -/
@[expose] def isTma : Site → Bool
  | .tw _ | .te _ _ | .ta _ | .tc _ _ | .dq | .de | .da => true
  | _ => false

/-- The sites only an elected lane reaches. -/
@[expose] def isWon : Site → Bool
  | .ta _ | .tc _ _ | .da => true
  | _ => false

/-- The sites of a packet after its slot's acquisition and before its arrive-on. -/
@[expose] def InPkt : Site → Bool
  | .lw .. | .xl .. | .xh .. | .cp .. | .commit .. | .arrive .. => true
  | _ => false

/-- The register words of a state (`b`: warp 15; `W`: the lane wins its elections). -/
@[expose] def Words (b W : Bool) (s : Site) (v : V) (j A R : Nat) : Prop :=
  (isTma s = true → b = false) ∧ (isWon s = true → W = true) ∧
  (match ph s with
   | .warmK | .warmV | .steady => SlotIs v j ∧ 2 ≤ j
   | .grp t _ => 4 ≤ t.val → SlotIs v j ∧ 2 ≤ j
   | .late => SlotIs v A ∧ A ≠ 0
   | .drain _ => SlotIs v A
   | _ => True) ∧
  (b = false → match ph s with
   | .primeV => v.bq0 = 0
   | .warmK => v.bq0 = BitVec.ofNat 64 (R % 2) ∧ v.bq1 = v.bq0
   | .warmV => v.bq0 = BitVec.ofNat 64 ((R + 1) % 2) ∧ v.bq1 = v.bq0
   | .grp t σ => (t.val = 3 → σ = 6 → v.bq0 = 0) ∧
       (t.val = 4 ∨ t.val = 5 → v.bq0 = BitVec.ofNat 64 (R % 2) ∧ v.bq1 = v.bq0) ∧
       (t.val = 6 → v.bq0 = BitVec.ofNat 64 (R % 2))
   | _ => True) ∧
  (match s with
   | .vote true | .pre true | .tiles true => v.qp = 0
   | .dw _ | .dq => v.qp = BitVec.ofNat 64 (if A = 0 then 1 else 0)
   | _ => True)

/-- An elected site follows a won election. -/
@[expose] def ElectBefore (L : Launch) (X : Execution) (g k : Nat) (s : Site) : Prop :=
  isWon s = true → ∃ i < k, ∃ pc inst, X.get (g, i) = some ⟨pc, .elect 4294967295 inst (lane L g)⟩

/-- Every copy before `k` is closed by a later arrive-on before `k`, unless in a packet. -/
@[expose] def CopyClosed (X : Execution) (g k : Nat) (s : Site) : Prop :=
  InPkt s = true ∨ ∀ i < k, ∀ pc c, X.get (g, i) = some ⟨pc, .copy c⟩ →
    ∃ i', i < i' ∧ i' < k ∧ ∃ pc' l ni, X.get (g, i') = some ⟨pc', .asyncArrive l ni⟩

/-- **The loader's ledger invariant** at a state before event `k`. -/
@[expose] def Led (L : Launch) (X : Execution) (g k : Nat) (b W : Bool) (d : D) : Prop :=
  ∃ j A R t6, Words b W d.site d.v j A R ∧ Counts L X g k W (snap b W d.site j A R t6) ∧
    ElectBefore L X g k d.site ∧ CopyClosed X g k d.site

/-! ## Steps -/

theorem eff_of_eq {g : Nat} {W : Bool} {e : Event} {σ σ' : Snap} (hq : Quiet e)
    (h : ∀ c, FP σ' c = FP σ c ∧ FA W σ' c = FA W σ c ∧ FI W σ' c = FI W σ c ∧ FO σ' c = FO σ c)
    (ha : AuxEff e σ σ') : Eff L g W e σ σ' := by
  refine ⟨fun c => ?_, ha⟩
  obtain ⟨h1, h2, h3, h4⟩ := hq (c.loc L (cta L g))
  obtain ⟨e1, e2, e3, e4⟩ := h c
  simp [h1, h2, h3, h4, e1, e2, e3, e4]

theorem eb_no {g k : Nat} {s : Site} (h : isWon s = false) : ElectBefore L X g k s := by
  intro h'; rw [h] at h'; cases h'

theorem eb_now {g k : Nat} {e : Event} {s : Site} (he : X.get (g, k) = some e)
    (h : ∃ inst, e.kind = .elect 4294967295 inst (lane L g)) : ElectBefore L X g (k + 1) s := by
  intro _
  obtain ⟨inst, hk⟩ := h
  obtain ⟨pc, kd⟩ := e
  simp only at hk
  subst hk
  exact ⟨k, by omega, pc, inst, he⟩

theorem cc_pkt {g k : Nat} {s : Site} (h : InPkt s = true) : CopyClosed X g k s := .inl h

theorem cc_keep {g k : Nat} {e : Event} {s s' : Site} (hc : CopyClosed X g k s)
    (hs : InPkt s = false) (he : X.get (g, k) = some e) (hnc : ∀ c, e.kind ≠ .copy c) :
    CopyClosed X g (k + 1) s' := by
  rcases hc with h | h
  · rw [hs] at h; cases h
  · refine .inr fun i hi pc c hic => ?_
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
    · obtain ⟨i', h1, h2, h3⟩ := h i hi pc c hic
      exact ⟨i', h1, by omega, h3⟩
    · rw [he] at hic; cases hic; exact absurd rfl (hnc c)

theorem cc_arrive {g k : Nat} {e : Event} {s' : Site} (he : X.get (g, k) = some e)
    {l : Loc} (hk : e.kind = .asyncArrive l true) : CopyClosed X g (k + 1) s' := by
  refine .inr fun i hi pc c hic => ?_
  rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
  · obtain ⟨pc', kd⟩ := e
    simp only at hk
    subst hk
    exact ⟨k, hi, by omega, pc', l, true, he⟩
  · rw [he] at hic; cases hic; cases hk

theorem led_of {g k : Nat} {b W : Bool} {e : Event} {j A R : Nat} {t6 : Bool} {s s' : Site}
    {v' : V} {kk' : Fin 2} {j' A' R' : Nat} {t6' : Bool}
    (hC : Counts L X g k W (snap b W s j A R t6)) (he : X.get (g, k) = some e)
    (hw : Words b W s' v' j' A' R')
    (hE : Eff L g W e (snap b W s j A R t6) (snap b W s' j' A' R' t6'))
    (hb : ElectBefore L X g (k + 1) s') (hc : CopyClosed X g (k + 1) s') :
    Led L X g (k + 1) b W ⟨s', v', kk'⟩ :=
  ⟨j', A', R', t6', hw, counts_step hC he hE, hb, hc⟩

/-- The step obligation at site `s`. -/
@[expose] def StepOK (p : Params) (L : Launch) (X : Execution) (g k : Nat) (b W : Bool)
    (s : Site) : Prop :=
  ∀ (v : V) (kk : Fin 2) (e : Event) (d' : D), Led L X g k b W ⟨s, v, kk⟩ →
    X.get (g, k) = some e → Ev p L g (wOf b) ⟨s, v, kk⟩ e → (∀ f, e.kind ≠ .ub f) →
    (∀ inst ld, e.kind = .elect 4294967295 inst ld → (laneOf L g = ld ↔ W = true)) →
    succ p L g (wOf b) ⟨s, v, kk⟩ e = some (some d') → Led L X g (k + 1) b W d'

set_option hygiene false in
/-- Prove the closed forms of the copies, commits and family elections across a step whose event
is not a family election (with extra simp facts). -/
macro "auxtx" "[" hs:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic| (
  refine ⟨?_, ?_, fun f => ?_⟩
  · simp [snap, kvPos, pkt, pbase, cpPos, bit, elOf, isCopy, scanLate, hk, $hs,*] <;>
      (try split_ifs) <;> omega
  · simp [snap, kvPos, pkt, pbase, isArr, bit, elOf, isACom, scanLate, hk, $hs,*] <;>
      (try split_ifs) <;> omega
  · fin_cases f <;> simp [snap, esOf, ph, prog, late4, blkPh, deDone, scanLate, bit, elOf,
      ElectOrd.atSites, isElectEv, hk, $hs,*] <;> (try split_ifs) <;> omega))

set_option hygiene false in
/-- `auxtx` without extra facts. -/
macro "auxt" : tactic => `(tactic| auxtx [])

set_option hygiene false in
/-- `auxtx` for an election at a site of pc `hpc`. -/
macro "auxe" : tactic => `(tactic| auxtx [famS, famPcs, Site.pc, tePc, hpc])

set_option hygiene false in
/-- Close a quiet step with the given ghosts: words by the old ones, the closed forms by cases on
the counter. -/
macro "qcl" j:term:max A:term:max R:term:max t:term:max : tactic => `(tactic| (
  refine led_of (j' := $j) (A' := $A) (R' := $R) (t6' := $t) hC he ?_
    (eff_of_eq (by quiet) ?_ (by auxt)) ?_ ?_
  · first
      | exact hw
      | (simp only [Words, isTma, isWon, ph, blkPh] at hw ⊢; simp_all)
  · intro c
    first
      | exact ⟨rfl, rfl, rfl, rfl⟩
      | (cases c <;> simp [FP, FA, FI, FO, snap, kvPos, ph, prog, late4, blkPh, pkt, pbase,
          dqDone, daDone, scanLate, pollsOf, arrsOf, issOf, wb] <;> (try split_ifs) <;> omega)
  all_goals first
    | exact eb_no rfl
    | exact heb _
    | exact cc_pkt rfl
    | exact cc_keep hc rfl he (by intro c h; simp_all)
    | exact cc_arrive he hk
    | skip))

set_option hygiene false in
macro "qclose" : tactic => `(tactic| qcl j A R t6)

set_option hygiene false in
/-- `qcl` with extra simp facts and an explicit proof of the words. -/
macro "qclx" j:term:max A:term:max R:term:max t:term:max hw:term:max
    "[" hs:Lean.Parser.Tactic.simpLemma,* "]" :
    tactic => `(tactic| (
  refine led_of (j' := $j) (A' := $A) (R' := $R) (t6' := $t) hC he $hw
    (eff_of_eq (by quiet) ?_ (by auxtx [$hs,*])) ?_ ?_
  · intro c
    cases c <;> simp [FP, FA, FI, FO, snap, kvPos, ph, prog, late4, blkPh, pkt, pbase,
      dqDone, daDone, scanLate, pollsOf, arrsOf, issOf, wb, $hs,*] <;> (try split_ifs) <;> omega
  all_goals first
    | exact eb_no rfl
    | exact heb _
    | exact cc_pkt rfl
    | exact cc_keep hc rfl he (by intro c h; simp_all)
    | exact cc_arrive he hk
    | skip))

theorem D.iteS_eq (c : Bool) (a b : D) :
    D.iteS c a b = if c = true then ⟨a.site, a.v, 0⟩ else ⟨b.site, b.v, 0⟩ := by
  cases c <;> rfl

theorem ite_of {P : D → Prop} {c : Bool} {a b : D} (ha : c = true → P a) (hb : c = false → P b) :
    P (D.ite c a b) := by
  cases c
  · exact hb rfl
  · exact ha rfl

theorem iteS_of {P : D → Prop} {c : Bool} {a b : D} (ha : c = true → P ⟨a.site, a.v, 0⟩)
    (hb : c = false → P ⟨b.site, b.v, 0⟩) : P (D.iteS c a b) := by
  cases c
  · exact hb rfl
  · exact ha rfl

set_option hygiene false in
/-- Obtain the kind of a non-UB event from a `kind ∨ ub` shape. -/
macro "noub" h:ident : tactic => `(tactic| (
  obtain $h:ident | ⟨_, hu⟩ := $h:ident
  rotate_left
  exact absurd hu (hub _)))

section Quiet
variable {g k : Nat} {b W : Bool}

theorem step_setmax : StepOK p L X g k b W .setmax := by
  intro v kk e d' ⟨j, A, R, t6, hw, hC, hb, hc⟩ he hEv hub hWe hn
  obtain ⟨inc, n, inst, hk⟩ := hEv
  simp only [succ, Option.some.injEq] at hn
  subst hn
  refine ite_of (fun _ => ?_) (fun _ => ?_) <;> qclose

theorem step_word {sk : Epilogue.Scan} : StepOK p L X g k b W (.word sk) := by
  intro v kk e d' ⟨j, A, R, t6, hw, hC, hb, hc⟩ he hEv hub hWe hn
  have hEv' : ∃ a bs, e.kind = .rd a bs := by
    cases sk <;> simp only [Ev] at hEv <;> rcases hEv with ⟨bs, h⟩ | ⟨f, h⟩ <;>
      first | exact ⟨_, _, h⟩ | exact absurd h (hub f)
  obtain ⟨a, bs, hk⟩ := hEv'
  simp only [succ, hk] at hn
  split at hn
  · simp only [word32] at hn
    split at hn
    · simp only [scAt, D.mk', Option.some.injEq] at hn; subst hn; qclose
    · cases hn
  · cases hn

theorem step_down {sk : Epilogue.Scan} : StepOK p L X g k b W (.down sk) := by
  intro v kk e d' ⟨j, A, R, t6, hw, hC, hb, hc⟩ he hEv hub hWe hn
  obtain ⟨recv, ok, hk⟩ := hEv
  simp only [succ, hk, word32] at hn
  split at hn
  · simp only [scAt, D.mk', Option.some.injEq] at hn; subst hn; qclose
  · cases hn

theorem step_up {sk : Epilogue.Scan} {i : Fin 5} : StepOK p L X g k b W (.up sk i) := by
  intro v kk e d' ⟨j, A, R, t6, hw, hC, hb, hc⟩ he hEv hub hWe hn
  obtain ⟨recv, ok, hk⟩ := hEv
  simp only [succ, hk, word32] at hn
  split at hn
  · fin_cases i <;> simp only [scAt, D.mk', Option.some.injEq] at hn <;> subst hn <;> qclose
  · cases hn

theorem step_q0 : StepOK p L X g k b W .q0 := by
  intro v kk e d' ⟨j, A, R, t6, hw, hC, hb, hc⟩ he hEv hub hWe hn
  noub hEv
  obtain ⟨bs, hk⟩ := hEv
  simp only [succ, hk] at hn
  split at hn
  · simp only [word32] at hn
    split at hn
    · simp only [scAt, D.mk', Option.some.injEq] at hn; subst hn; qclose
    · cases hn
  · cases hn

theorem step_q1 : StepOK p L X g k b W .q1 := by
  intro v kk e d' ⟨j, A, R, t6, hw, hC, hb, hc⟩ he hEv hub hWe hn
  noub hEv
  obtain ⟨bs, hk⟩ := hEv
  simp only [succ, hk] at hn
  split at hn
  · simp only [word32] at hn
    split at hn
    · simp only [scAt, D.mk', Option.some.injEq] at hn; subst hn; qclose
    · cases hn
  · cases hn

theorem step_uk : StepOK p L X g k b W .uk := by
  intro v kk e d' ⟨j, A, R, t6, hw, hC, hb, hc⟩ he hEv hub hWe hn
  noub hEv
  obtain ⟨bs, hk⟩ := hEv
  simp only [succ, hk] at hn
  split at hn
  · simp only [word32] at hn
    split at hn
    · simp only [Option.some.injEq] at hn
      subst hn
      refine iteS_of (fun _ => ?_) (fun _ => ?_) <;> qclose
    · cases hn
  · cases hn

theorem step_pgLd {per : Per} {it : Fin 2} : StepOK p L X g k b W (.pgLd per it) := by
  intro v kk e d' ⟨j, A, R, t6, hw, hC, hb, hc⟩ he hEv hub hWe hn
  noub hEv
  obtain ⟨bs, hk⟩ := hEv
  simp only [succ, hk] at hn
  split at hn
  · simp only [word32] at hn
    split at hn
    · simp only [D.mk', Option.some.injEq] at hn; subst hn; qclose
    · cases hn
  · cases hn

theorem step_pgSt {per : Per} {it : Fin 2} : StepOK p L X g k b W (.pgSt per it) := by
  intro v kk e d' ⟨j, A, R, t6, hw, hC, hb, hc⟩ he hEv hub hWe hn
  noub hEv
  obtain ⟨v', -, hk⟩ := hEv
  simp only [succ, D.mk', Option.some.injEq] at hn; subst hn; qclose

theorem step_rwSt {per : Per} {it : Fin 2} : StepOK p L X g k b W (.rwSt per it) := by
  intro v kk e d' ⟨j, A, R, t6, hw, hC, hb, hc⟩ he hEv hub hWe hn
  noub hEv
  obtain ⟨v', -, hk⟩ := hEv
  simp only [succ] at hn
  split at hn
  · simp only [Option.some.injEq] at hn
    subst hn
    refine iteS_of (fun _ => ?_) (fun _ => ?_) <;> qclose
  · simp only [D.mk', Option.some.injEq] at hn; subst hn; qclose

theorem step_xl {per : Per} {hv : Bool} {i : Fin 16} : StepOK p L X g k b W (.xl per hv i) := by
  intro v kk e d' ⟨j, A, R, t6, hw, hC, hb, hc⟩ he hEv hub hWe hn
  obtain ⟨recv, ok, hk⟩ := hEv
  simp only [succ, hk, word32] at hn
  split at hn
  · simp only [D.mk', Option.some.injEq] at hn; subst hn; qclose
  · cases hn

theorem step_xh {per : Per} {hv : Bool} {i : Fin 16} : StepOK p L X g k b W (.xh per hv i) := by
  intro v kk e d' ⟨j, A, R, t6, hw, hC, hb, hc⟩ he hEv hub hWe hn
  obtain ⟨recv, ok, hk⟩ := hEv
  simp only [succ, hk, word32] at hn
  split at hn
  · simp only [D.mk', Option.some.injEq] at hn; subst hn; qclose
  · cases hn

theorem step_cp {per : Per} {hv : Bool} {i : Fin 16} {c : Fin 2} :
    StepOK p L X g k b W (.cp per hv i c) := by
  intro v kk e d' ⟨j, A, R, t6, hw, hC, hb, hc⟩ he hEv hub hWe hn
  noub hEv
  obtain ⟨n, hk⟩ := hEv
  simp only [succ] at hn
  split at hn <;> (try split at hn) <;> (try split at hn) <;>
    (simp only [D.mk', Option.some.injEq] at hn; subst hn; qclose)

theorem step_commit {per : Per} {hv : Bool} : StepOK p L X g k b W (.commit per hv) := by
  intro v kk e d' ⟨j, A, R, t6, hw, hC, hb, hc⟩ he hEv hub hWe hn
  have hk : e.kind = .asyncCommit := hEv
  simp only [succ, D.mk', Option.some.injEq] at hn; subst hn; qclose

theorem step_lw {per : Per} {hv : Bool} {h : Fin 2} : StepOK p L X g k b W (.lw per hv h) := by
  intro v kk e d' ⟨j, A, R, t6, hw, hC, hb, hc⟩ he hEv hub hWe hn
  obtain ⟨bs, hk⟩ := hEv
  simp only [succ, hk] at hn
  split at hn
  · simp only [word32] at hn
    split at hn
    · split at hn <;> (simp only [D.mk', Option.some.injEq] at hn; subst hn; qclose)
    · cases hn
  · cases hn

theorem step_ptP {per : Per} {hv : Bool} {it : Fin 2} : StepOK p L X g k b W (.ptP per hv it) := by
  intro v kk e d' ⟨j, A, R, t6, hw, hC, hb, hc⟩ he hEv hub hWe hn
  obtain ⟨bs, hk⟩ := hEv
  simp only [succ, hk] at hn
  split at hn
  · simp only [word32] at hn
    split at hn
    · simp only [D.mk', Option.some.injEq] at hn; subst hn; qclose
    · cases hn
  · cases hn

theorem step_ptR {per : Per} {hv : Bool} {it : Fin 2} : StepOK p L X g k b W (.ptR per hv it) := by
  intro v kk e d' ⟨j, A, R, t6, hw, hC, hb, hc⟩ he hEv hub hWe hn
  obtain ⟨bs, hk⟩ := hEv
  simp only [succ, hk] at hn
  split at hn
  · simp only [word32] at hn
    split at hn
    · simp only [D.mk', Option.some.injEq] at hn; subst hn; qclose
    · cases hn
  · cases hn

theorem step_ptS {per : Per} {hv : Bool} {it : Fin 2} : StepOK p L X g k b W (.ptS per hv it) := by
  intro v kk e d' ⟨j, A, R, t6, hw, hC, hb, hc⟩ he hEv hub hWe hn
  noub hEv
  obtain ⟨v', -, hk⟩ := hEv
  simp only [succ] at hn
  split at hn
  · simp only [D.mk', Option.some.injEq] at hn; subst hn; qclose
  · simp only [pkStart, Option.some.injEq] at hn
    subst hn
    split
    · qclose
    · split <;> qclose

theorem step_vote {l : Bool} : StepOK p L X g k b W (.vote l) := by
  intro v kk e d' ⟨j, A, R, t6, hw, hC, hb, hc⟩ he hEv hub hWe hn
  obtain ⟨bb, hk⟩ := hEv
  simp only [succ, hk, Option.some.injEq] at hn
  subst hn
  refine ite_of (fun _ => ?_) (fun _ => ?_) <;> cases l <;> qclose

theorem step_pre {l : Bool} : StepOK p L X g k b W (.pre l) := by
  intro v kk e d' ⟨j, A, R, t6, hw, hC, hb, hc⟩ he hEv hub hWe hn
  obtain ⟨recv, ok, hk⟩ := hEv
  simp only [succ, hk, word32] at hn
  split at hn
  · simp only [Option.some.injEq] at hn
    subst hn
    cases l <;> qclose
  · cases hn

theorem words_drain0 {b W : Bool} {j R : Nat} (v : V) :
    Words b W (.dw 0) (drain0 v) j 0 R := by
  refine ⟨by simp [isTma], by simp [isWon], ⟨rfl, rfl⟩, fun _ => trivial, rfl⟩

theorem words_dw0 {b W : Bool} {j A R : Nat} {v : V} (hS : SlotIs v A) (hA : A ≠ 0)
    (hq : v.qp = 0) : Words b W (.dw 0) v j A R := by
  refine ⟨by simp [isTma], by simp [isWon], hS, fun _ => trivial, ?_⟩
  show v.qp = _
  rw [hq, ite_eq_right_iff.mpr (fun h => absurd h hA)]; rfl

theorem words_vote {b W : Bool} {j A R : Nat} {v : V} (hS : SlotIs v A) (hA : A ≠ 0)
    (hq : v.qp = 0) : Words b W (.vote true) v j A R :=
  ⟨by simp [isTma], by simp [isWon], ⟨hS, hA⟩, fun _ => trivial, hq⟩

theorem step_total {sk : Epilogue.Scan} : StepOK p L X g k b W (.total sk) := by
  intro v kk e d' ⟨j, A, R, t6, hw, hC, hb, hc⟩ he hEv hub hWe hn
  obtain ⟨recv, ok, hk⟩ := hEv
  simp only [succ, hk, word32] at hn
  split at hn
  · simp only [Option.some.injEq] at hn
    subst hn
    cases sk
    · simp only [afterTotal, scanExit, loopHead, scanLate, loopOf]
      repeat' refine ite_of (fun _ => ?_) (fun _ => ?_)
      all_goals first
        | qclose
        | (simp only [Bool.false_eq_true, ite_false]; qclx j 0 R t6 (words_drain0 _) [])
    · simp only [afterTotal, scanExit, loopHead, scanLate, loopOf]
      repeat' refine ite_of (fun _ => ?_) (fun _ => ?_)
      all_goals first
        | qclose
        | (simp only [Bool.false_eq_true, ite_false]; qclx j 0 R t6 (words_drain0 _) [])
    · obtain ⟨-, -, ⟨hS, hA⟩, -, -⟩ := id hw
      simp only [afterTotal, scanExit, loopHead, scanLate, loopOf]
      repeat' refine ite_of (fun _ => ?_) (fun _ => ?_)
      all_goals first
        | qcl j A R t6
        | qclx j A R t6 (words_vote hS hA rfl) []
        | (simp only [ite_true]; qclx j A R t6 (words_dw0 hS hA rfl) [hA])
    · obtain ⟨-, -, ⟨hS, hA⟩, -, -⟩ := id hw
      simp only [afterTotal, scanExit, loopHead, scanLate, loopOf]
      repeat' refine ite_of (fun _ => ?_) (fun _ => ?_)
      all_goals first
        | qcl j A R t6
        | qclx j A R t6 (words_vote hS hA rfl) []
        | (simp only [ite_true]; qclx j A R t6 (words_dw0 hS hA rfl) [hA])
  · cases hn

theorem step_tiles {l : Bool} : StepOK p L X g k b W (.tiles l) := by
  intro v kk e d' ⟨j, A, R, t6, hw, hC, hb, hc⟩ he hEv hub hWe hn
  obtain ⟨recv, ok, hk⟩ := hEv
  simp only [succ, hk] at hn
  split at hn
  · cases l
    · simp only [afterTiles, Bool.false_eq_true, ite_false] at hn
      split at hn
      · split at hn
        · simp only [Option.map_some, Option.some.injEq] at hn
          subst hn
          refine ite_of (fun _ => ?_) (fun _ => ?_)
          · qclose
          · qclx j 0 R t6 (words_drain0 _) []
        · cases hn
      · cases hn
    · obtain ⟨-, -, ⟨hS, hA⟩, -, hq⟩ := id hw
      simp only [ite_true, scAt, D.mk', Option.some.injEq] at hn
      subst hn
      qclx j A R t6 (words_dw0 hS hA hq) [hA]
  · cases hn

end Quiet

/-! ## Counted steps -/

/-- The offsets name the objects: decoding an object's offset. -/
@[expose] def Mb.dec : Nat → Mb
  | 0 => .qFull 0 | 8 => .qFull 1 | 16 => .qEmpty 0 | 24 => .qEmpty 1
  | 32 => .kvFull 0 | 40 => .kvFull 1 | 48 => .kvFull 2
  | 56 => .kvEmpty 0 | 64 => .kvEmpty 1 | 72 => .kvEmpty 2
  | 80 => .sFull 0 | 88 => .sFull 1 | 96 => .pFull 0 | 104 => .pFull 1
  | 112 => .p2Full 0 | 120 => .p2Full 1 | 136 => .unused 1
  | 144 => .oFull 0 | 152 => .oFull 1 | 160 => .unused 2 | 168 => .unused 3
  | 176 => .unused 4 | 184 => .unused 5 | 192 => .credit 0 | 200 => .credit 1
  | 208 => .ready 0 | 216 => .ready 1 | 224 => .free 0 | 232 => .free 1
  | 320 => .biasFull 0 | 328 => .biasFull 1 | 336 => .biasEmpty 0 | 344 => .biasEmpty 1
  | _ => .unused 0

theorem Mb.dec_off (b : Mb) : Mb.dec b.off = b := by
  cases b <;> (rename_i i; fin_cases i) <;> rfl

theorem Mb.loc_inj {c : Nat} {b b' : Mb} : b.loc L c = b'.loc L c ↔ b = b' := by
  refine ⟨fun h => ?_, fun h => h ▸ rfl⟩
  simp only [Mb.loc, Tm.bar, Loc.mk.injEq, true_and, Nat.add_left_cancel_iff] at h
  rw [← Mb.dec_off b, ← Mb.dec_off b', h]

theorem eff_of {g : Nat} {W : Bool} {e : Event} {σ σ' : Snap} {fp fa fi fo : Mb → Bool}
    (hP : ∀ c, okPoll (c.loc L (cta L g)) e = fp c)
    (hA : ∀ c, arrivesOn (c.loc L (cta L g)) e = fa c)
    (hI : ∀ c, issuesTo (c.loc L (cta L g)) e = fi c)
    (hO : ∀ c, arriveOnTo (c.loc L (cta L g)) e = fo c)
    (h : ∀ c, FP σ' c = FP σ c + bit (fp c) ∧ FA W σ' c = FA W σ c + bit (fa c) ∧
      FI W σ' c = FI W σ c + bit (fi c) ∧ FO σ' c = FO σ c + bit (fo c))
    (ha : AuxEff e σ σ') : Eff L g W e σ σ' := by
  refine ⟨fun c => ?_, ha⟩; rw [hP, hA, hI, hO]; exact h c

theorem ind_poll {g : Nat} {e : Event} {b0 : Mb} {par : Nat} {ok acq : Bool} {sc : MbarScope}
    (hk : e.kind = .wait (b0.loc L (cta L g)) par ok acq sc) :
    (∀ c : Mb, okPoll (c.loc L (cta L g)) e = (ok && decide (c = b0))) ∧
    (∀ c : Mb, arrivesOn (c.loc L (cta L g)) e = false) ∧
    (∀ c : Mb, issuesTo (c.loc L (cta L g)) e = false) ∧
    (∀ c : Mb, arriveOnTo (c.loc L (cta L g)) e = false) := by
  refine ⟨fun c => ?_, fun c => ?_, fun c => ?_, fun c => ?_⟩ <;>
    simp [okPoll, sourceWaitSuccess, arrivesOn, sourceArrive, issuesTo, arriveOnTo, hk]
  cases ok <;> simp [Mb.loc_inj, eq_comm]

theorem ind_arr {g : Nat} {e : Event} {b0 : Mb} {tx cc : Nat} {rel : Bool} {sc : MbarScope}
    (hk : e.kind = .arrive (b0.loc L (cta L g)) tx cc rel sc) :
    (∀ c : Mb, okPoll (c.loc L (cta L g)) e = false) ∧
    (∀ c : Mb, arrivesOn (c.loc L (cta L g)) e = decide (c = b0)) ∧
    (∀ c : Mb, issuesTo (c.loc L (cta L g)) e = false) ∧
    (∀ c : Mb, arriveOnTo (c.loc L (cta L g)) e = false) := by
  refine ⟨fun c => ?_, fun c => ?_, fun c => ?_, fun c => ?_⟩ <;>
    simp [okPoll, sourceWaitSuccess, arrivesOn, sourceArrive, issuesTo, arriveOnTo, hk,
      Mb.loc_inj, eq_comm]

theorem ind_iss {g : Nat} {e : Event} {b0 : Mb} {a : Nat} {sp : TensorCopy.Spec}
    (hk : e.kind = .tensorIssue a sp) (hm : sp.mbar = b0.loc L (cta L g)) :
    (∀ c : Mb, okPoll (c.loc L (cta L g)) e = false) ∧
    (∀ c : Mb, arrivesOn (c.loc L (cta L g)) e = false) ∧
    (∀ c : Mb, issuesTo (c.loc L (cta L g)) e = decide (c = b0)) ∧
    (∀ c : Mb, arriveOnTo (c.loc L (cta L g)) e = false) := by
  refine ⟨fun c => ?_, fun c => ?_, fun c => ?_, fun c => ?_⟩ <;>
    simp [okPoll, sourceWaitSuccess, arrivesOn, sourceArrive, issuesTo, arriveOnTo, hk, hm,
      Mb.loc_inj, eq_comm]

theorem ind_aon {g : Nat} {e : Event} {b0 : Mb}
    (hk : e.kind = .asyncArrive (b0.loc L (cta L g)) true) :
    (∀ c : Mb, okPoll (c.loc L (cta L g)) e = false) ∧
    (∀ c : Mb, arrivesOn (c.loc L (cta L g)) e = false) ∧
    (∀ c : Mb, issuesTo (c.loc L (cta L g)) e = false) ∧
    (∀ c : Mb, arriveOnTo (c.loc L (cta L g)) e = decide (c = b0)) := by
  refine ⟨fun c => ?_, fun c => ?_, fun c => ?_, fun c => ?_⟩ <;>
    simp [okPoll, sourceWaitSuccess, arrivesOn, sourceArrive, issuesTo, arriveOnTo, hk,
      Mb.loc_inj, eq_comm]

set_option hygiene false in
/-- Close a counted step with the given ghosts, words and indicator facts. -/
macro "ccl" j:term:max A:term:max R:term:max t:term:max hw:term:max ind:term:max
    "[" hs:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic| (
  refine led_of (j' := $j) (A' := $A) (R' := $R) (t6' := $t) hC he $hw
    (eff_of ($ind).1 ($ind).2.1 ($ind).2.2.1 ($ind).2.2.2 ?_ (by auxtx [$hs,*])) ?_ ?_
  · intro c
    cases c <;> (try (rename_i i; obtain ⟨i, hi⟩ := i)) <;>
      simp [FP, FA, FI, FO, snap, kvPos, ph, prog, late4, blkPh, pkt, pbase,
        dqDone, daDone, scanLate, cnt, bit, pollsOf, arrsOf, issOf, wb, $hs,*] <;>
      (try split_ifs) <;> omega
  all_goals first
    | exact eb_no rfl
    | exact heb _
    | exact cc_pkt rfl
    | exact cc_keep hc rfl he (by intro c h; simp_all)
    | exact cc_arrive he hk
    | skip))

theorem loc_kvE (hp : Pre p L m) {g : Nat} (j : Nat) :
    smLoc L g (addi (add32 (sbW L) (shl (BitVec.ofNat 64 (j % 3)) 3)) 56) 0 =
      (Mb.kvEmpty ⟨j % 3, Nat.mod_lt _ (by decide)⟩).loc L (cta L g) := by
  rw [smLoc_empty hp]; rfl

theorem loc_kvF (hp : Pre p L m) {g : Nat} (j : Nat) :
    smLoc L g (add32 (sbW L) (shl (BitVec.ofNat 64 (j % 3)) 3)) 32 =
      (Mb.kvFull ⟨j % 3, Nat.mod_lt _ (by decide)⟩).loc L (cta L g) := by
  rw [smLoc_full hp]; rfl

theorem loc_addi (hp : Pre p L m) {g : Nat} (b0 : Mb) :
    smLoc L g (addi (sbW L) b0.off) 0 = b0.loc L (cta L g) := by
  rw [smLoc_addi hp _ (by cases b0 <;> (rename_i i; fin_cases i) <;> decide)]; rfl

theorem loc_sb (hp : Pre p L m) {g : Nat} (b0 : Mb) :
    smLoc L g (sbW L) b0.off = b0.loc L (cta L g) := by
  rw [smLoc_sb hp _ (by cases b0 <;> (rename_i i; fin_cases i) <;> decide)]; rfl

theorem loc_sb' (hp : Pre p L m) {g : Nat} (b0 : Mb) {o : Int} (h : o = (b0.off : Int)) :
    smLoc L g (sbW L) o = b0.loc L (cta L g) := by
  subst h; exact loc_sb hp b0

theorem loc_addi' (hp : Pre p L m) {g : Nat} (b0 : Mb) {o : Int} (h : o = (b0.off : Int)) :
    smLoc L g (addi (sbW L) o) 0 = b0.loc L (cta L g) := by
  subst h; exact loc_addi hp b0

theorem led_eta {g k : Nat} {b W : Bool} {d : D} {kk : Fin 2} (h : Led L X g k b W d) :
    Led L X g k b W ⟨d.site, d.v, kk⟩ := h

theorem not14_wOf (b : Bool) : not14 (wOf b) = b := by cases b <;> decide

theorem slotIs_two (v : V) : SlotIs { v with slot := i32 2, par := i32 1 } 2 := ⟨rfl, rfl⟩

set_option hygiene false in
/-- Prove the words of a successor from the facts in context. -/
macro "wds" : tactic => `(tactic| (
  (try clear hC); (try clear hb); (try clear hc); (try clear hWe)
  simp only [Words, isTma, isWon, ph, blkPh, scanLate, SlotIs, not14_wOf, groupEnd.xori] at *
  simp_all (config := { decide := true }) [bq_flip] <;> omega))

set_option hygiene false in
/-- `qcl` without the definitional fast paths (for steps whose words and forms change). -/
macro "qcs" j:term:max A:term:max R:term:max t:term:max : tactic => `(tactic| (
  refine led_of (j' := $j) (A' := $A) (R' := $R) (t6' := $t) hC he (by wds)
    (eff_of_eq (by quiet) ?_ (by auxe)) ?_ ?_
  · intro c
    cases c <;> (try (rename_i i; obtain ⟨i, hi⟩ := i)) <;>
      simp [FP, FA, FI, FO, snap, kvPos, ph, prog, late4, blkPh, pkt, pbase,
        dqDone, daDone, scanLate, pollsOf, arrsOf, issOf, wb] <;> (try split_ifs) <;> omega
  all_goals first
    | exact eb_no rfl
    | exact heb _
    | exact cc_pkt rfl
    | exact cc_keep hc rfl he (by intro c h; simp_all)
    | skip))

section Counted
variable {g k : Nat} {b W : Bool}

theorem step_slot (hp : Pre p L m) {per : Per} {hv : Bool} :
    StepOK p L X g k b W (.slot per hv) := by
  intro v kk e d' ⟨j, A, R, t6, hw, hC, hb, hc⟩ he hEv hub hWe hn
  obtain ⟨ok, hk⟩ := hEv
  simp only [succ, hk, Option.some.injEq] at hn
  subst hn
  cases ok
  · simp only [Bool.false_eq_true, ite_false]; qclose
  · simp only [ite_true, D.mk']
    have hw' := hw
    obtain ⟨-, -, hS, -, -⟩ := hw'
    cases per <;> cases hv
    · rw [show waitWords L v (.slot .prime false) = (addi (sbW L) (Mb.kvEmpty 0).off, i32 1)
        from rfl,
        loc_addi hp] at hk
      ccl j A R t6 hw (ind_poll hk) []
    · rw [show waitWords L v (.slot .prime true) = (addi (sbW L) (Mb.kvEmpty 1).off, i32 1)
        from rfl,
        loc_addi hp] at hk
      ccl j A R t6 hw (ind_poll hk) []
    · obtain ⟨⟨h1, -⟩, -⟩ := hS
      rw [show waitWords L v (.slot .warm false) = (addi (add32 (sbW L) (shl v.slot 3)) 56, v.par)
        from rfl, h1, loc_kvE hp] at hk
      ccl j A R t6 hw (ind_poll hk) []
    · obtain ⟨hS, -⟩ := hS
      rw [show waitWords L v (.slot .warm true) = (addi (add32 (sbW L) (shl (nslot v.slot) 3)) 56,
        npar v.slot v.par) from rfl, hS.next.1, loc_kvE hp] at hk
      ccl j A R t6 hw (ind_poll hk) []
    · obtain ⟨⟨h1, -⟩, -⟩ := hS
      rw [show waitWords L v (.slot .steady false) = (addi (add32 (sbW L) (shl v.slot 3)) 56, v.par)
        from rfl, h1, loc_kvE hp] at hk
      ccl j A R t6 hw (ind_poll hk) []
    · obtain ⟨hS, -⟩ := hS
      rw [show waitWords L v (.slot .steady true) = (addi (add32 (sbW L) (shl (nslot v.slot) 3))
        56, npar v.slot v.par) from rfl, hS.next.1, loc_kvE hp] at hk
      ccl j A R t6 hw (ind_poll hk) []

theorem step_arrive_pf (hp : Pre p L m) : StepOK p L X g k b W (.arrive .prime false) := by
  intro v kk e d' ⟨j, A, R, t6, hw, hC, hb, hc⟩ he hEv hub hWe hn
  simp only [succ, Option.some.injEq] at hn
  subst hn
  have hw' := hw
  obtain ⟨-, -, hS, hB, -⟩ := hw'
  have hk : e.kind = .asyncArrive (smLoc L g (sbW L) 32) true := hEv
  rw [loc_sb' hp (.kvFull 0) (o := 32) rfl] at hk
  simp only [afterArrive, not14_wOf]
  cases b
  · ccl j A R t6 (by wds) (ind_aon hk) []
  · ccl j A R t6 (by wds) (ind_aon hk) []

theorem step_arrive_pt (hp : Pre p L m) : StepOK p L X g k b W (.arrive .prime true) := by
  intro v kk e d' ⟨j, A, R, t6, hw, hC, hb, hc⟩ he hEv hub hWe hn
  simp only [succ, Option.some.injEq] at hn
  subst hn
  have hw' := hw
  obtain ⟨-, -, hS, hB, -⟩ := hw'
  have hk : e.kind = .asyncArrive (smLoc L g (sbW L) 40) true := hEv
  rw [loc_sb' hp (.kvFull 1) (o := 40) rfl] at hk
  simp only [afterArrive, afterPrime]
  refine iteS_of (fun _ => ?_) (fun _ => ?_)
  · apply led_eta
    simp only [afterWarm]
    refine iteS_of (fun h1 => ?_) (fun h1 => ?_)
    · apply led_eta
      simp only [afterTail]
      refine iteS_of (fun _ => ?_) (fun _ => ?_)
      · apply led_eta
        simp only [passStart, ↓reduceIte]
        refine ite_of (fun _ => ?_) (fun _ => ?_)
        · ccl j 2 0 false (by wds) (ind_aon hk) []
        · ccl j 2 0 false (by wds) (ind_aon hk) []
      · apply led_eta
        simp only [pgEnter]
        refine iteS_of (fun _ => ?_) (fun _ => ?_)
        · ccl 2 A 0 false (by wds) (ind_aon hk) []
        · ccl 2 A 0 false (by wds) (ind_aon hk) []
    · have hb0 : b = false := by
        revert h1; cases b <;> simp [not14_wOf]
      subst hb0
      ccl 2 A 0 false (by wds) (ind_aon hk) []
  · apply led_eta
    simp only [pgEnter]
    refine iteS_of (fun _ => ?_) (fun _ => ?_)
    · ccl 2 A 0 false (by wds) (ind_aon hk) []
    · ccl 2 A 0 false (by wds) (ind_aon hk) []

theorem step_arrive_wf (hp : Pre p L m) : StepOK p L X g k b W (.arrive .warm false) := by
  intro v kk e d' ⟨j, A, R, t6, hw, hC, hb, hc⟩ he hEv hub hWe hn
  simp only [succ, Option.some.injEq] at hn
  subst hn
  have hw' := hw
  obtain ⟨-, -, hS, hB, -⟩ := hw'
  obtain ⟨hS, hj⟩ := hS
  have hk : e.kind = .asyncArrive (smLoc L g (add32 (sbW L) (shl v.slot 3)) 32) true := hEv
  rw [hS.1, loc_kvF hp j] at hk
  simp only [afterArrive, not14_wOf]
  cases b
  · ccl j A R t6 (by wds) (ind_aon hk) []
  · ccl j A R t6 (by wds) (ind_aon hk) []

theorem step_arrive_wt (hp : Pre p L m) : StepOK p L X g k b W (.arrive .warm true) := by
  intro v kk e d' ⟨j, A, R, t6, hw, hC, hb, hc⟩ he hEv hub hWe hn
  simp only [succ, Option.some.injEq] at hn
  subst hn
  have hw' := hw
  obtain ⟨-, -, hS, hB, -⟩ := hw'
  obtain ⟨hS, hj⟩ := hS
  have hk : e.kind = .asyncArrive (smLoc L g (add32 (sbW L) (shl (nslot v.slot) 3)) 32) true :=
    hEv
  rw [hS.next.1, loc_kvF hp (j + 1)] at hk
  have hR := hS.round
  simp only [afterArrive, warmEnd]
  refine iteS_of (fun _ => ?_) (fun _ => ?_)
  · apply led_eta
    simp only [pgEnter]
    refine iteS_of (fun _ => ?_) (fun _ => ?_)
    · ccl (j + 2) A (R + 1) false (by wds) (ind_aon hk) []
    · ccl (j + 2) A (R + 1) false (by wds) (ind_aon hk) []
  · apply led_eta
    simp only [afterWarm]
    refine iteS_of (fun h1 => ?_) (fun h1 => ?_)
    · apply led_eta
      simp only [afterTail]
      refine iteS_of (fun _ => ?_) (fun _ => ?_)
      · apply led_eta
        simp only [passStart, ↓reduceIte]
        refine ite_of (fun _ => ?_) (fun _ => ?_)
        · ccl j (j + 2) (R + 1) false (by wds) (ind_aon hk) []
        · ccl j (j + 2) (R + 1) false (by wds) (ind_aon hk) []
      · apply led_eta
        simp only [pgEnter]
        refine iteS_of (fun _ => ?_) (fun _ => ?_)
        · ccl (j + 2) A (R + 1) false (by wds) (ind_aon hk) []
        · ccl (j + 2) A (R + 1) false (by wds) (ind_aon hk) []
    · have hb0 : b = false := by
        revert h1; cases b <;> simp [not14_wOf]
      subst hb0
      ccl (j + 2) A (R + 1) false (by wds) (ind_aon hk) []

theorem step_arrive_sf (hp : Pre p L m) : StepOK p L X g k b W (.arrive .steady false) := by
  intro v kk e d' ⟨j, A, R, t6, hw, hC, hb, hc⟩ he hEv hub hWe hn
  simp only [succ, Option.some.injEq] at hn
  subst hn
  have hw' := hw
  obtain ⟨-, -, hS, hB, -⟩ := hw'
  obtain ⟨hS, hj⟩ := hS
  have hk : e.kind = .asyncArrive (smLoc L g (add32 (sbW L) (shl v.slot 3)) 32) true := hEv
  rw [hS.1, loc_kvF hp j] at hk
  simp only [afterArrive]
  ccl j A R t6 (by wds) (ind_aon hk) []

theorem step_arrive_st (hp : Pre p L m) : StepOK p L X g k b W (.arrive .steady true) := by
  intro v kk e d' ⟨j, A, R, t6, hw, hC, hb, hc⟩ he hEv hub hWe hn
  simp only [succ, Option.some.injEq] at hn
  subst hn
  have hw' := hw
  obtain ⟨-, -, hS, hB, -⟩ := hw'
  obtain ⟨hS, hj⟩ := hS
  have hk : e.kind = .asyncArrive (smLoc L g (add32 (sbW L) (shl (nslot v.slot) 3)) 32) true :=
    hEv
  rw [hS.next.1, loc_kvF hp (j + 1)] at hk
  have hR := hS.round
  simp only [afterArrive, steadyEnd]
  refine iteS_of (fun _ => ?_) (fun _ => ?_)
  · apply led_eta
    simp only [pgEnter]
    refine iteS_of (fun _ => ?_) (fun _ => ?_)
    · ccl (j + 2) A R t6 (by wds) (ind_aon hk) []
    · ccl (j + 2) A R t6 (by wds) (ind_aon hk) []
  · apply led_eta
    simp only [passStart, ↓reduceIte]
    refine ite_of (fun _ => ?_) (fun _ => ?_)
    · ccl j (j + 2) R t6 (by wds) (ind_aon hk) []
    · ccl j (j + 2) R t6 (by wds) (ind_aon hk) []

theorem step_arrive (hp : Pre p L m) {per : Per} {hv : Bool} :
    StepOK p L X g k b W (.arrive per hv) := by
  cases per <;> cases hv
  · exact step_arrive_pf hp
  · exact step_arrive_pt hp
  · exact step_arrive_wf hp
  · exact step_arrive_wt hp
  · exact step_arrive_sf hp
  · exact step_arrive_st hp

theorem step_tw (hp : Pre p L m) {t : Fin 7} : StepOK p L X g k b W (.tw t) := by
  intro v kk e d' ⟨j, A, R, t6, hw, hC, hb, hc⟩ he hEv hub hWe hn
  obtain rfl : b = false := hw.1 rfl
  obtain ⟨ok, hk⟩ := hEv
  simp only [succ, hk, Option.some.injEq] at hn
  subst hn
  cases ok
  · simp only [Bool.false_eq_true, ite_false]; qclose
  · simp only [ite_true, D.mk']
    rcases t with ⟨_ | _ | _ | _ | _ | _ | _ | n, ht⟩
    · have hk2 : e.kind = .wait (smLoc L g (addi (sbW L) 16) 0) _ true true .cta := hk
      rw [loc_addi' hp (.qEmpty 0) (o := 16) rfl] at hk2
      ccl j A R t6 (by wds) (ind_poll hk2) []
    · have hk2 : e.kind = .wait (smLoc L g (addi (sbW L) 336) 0) _ true true .cta := hk
      rw [loc_addi' hp (.biasEmpty 0) (o := 336) rfl] at hk2
      ccl j A R t6 (by wds) (ind_poll hk2) []
    · have hk2 : e.kind = .wait (smLoc L g (addi (sbW L) 24) 0) _ true true .cta := hk
      rw [loc_addi' hp (.qEmpty 1) (o := 24) rfl] at hk2
      ccl j A R t6 (by wds) (ind_poll hk2) []
    · have hk2 : e.kind = .wait (smLoc L g (addi (sbW L) 344) 0) _ true true .cta := hk
      rw [loc_addi' hp (.biasEmpty 1) (o := 344) rfl] at hk2
      ccl j A R t6 (by wds) (ind_poll hk2) []
    · have hk2 : e.kind = .wait (smLoc L g (addi (sbW L) 336) 0) _ true true .cta := hk
      rw [loc_addi' hp (.biasEmpty 0) (o := 336) rfl] at hk2
      ccl j A R t6 (by wds) (ind_poll hk2) []
    · have hk2 : e.kind = .wait (smLoc L g (addi (sbW L) 344) 0) _ true true .cta := hk
      rw [loc_addi' hp (.biasEmpty 1) (o := 344) rfl] at hk2
      ccl j A R t6 (by wds) (ind_poll hk2) []
    · have hk2 : e.kind = .wait (smLoc L g (addi (sbW L) 336) 0) _ true true .cta := hk
      rw [loc_addi' hp (.biasEmpty 0) (o := 336) rfl] at hk2
      ccl j A R t6 (by wds) (ind_poll hk2) []
    · omega

theorem teElected_0 (d : D) (t : Fin 7) (h : 0 < 3) :
    teElected d t ⟨0, h⟩ = D.mk' (.ta t) d.v := rfl
theorem teElected_1 (d : D) (t : Fin 7) (h : 1 < 3) :
    teElected d t ⟨1, h⟩ = D.mk' (.tc t 0) d.v := rfl
theorem teElected_2 (d : D) (t : Fin 7) (h : 2 < 3) :
    teElected d t ⟨2, h⟩ =
      D.mk' (.tc t 1) (if t.val = 3 then { d.v with bq0 := i32 0 } else d.v) := rfl
theorem teNext_0 (d : D) (t : Fin 7) (h : 0 < 3) :
    teNext p L g d t ⟨0, h⟩ = D.mk' (.te t 1) d.v := rfl
theorem teNext_1 (d : D) (t : Fin 7) (h : 1 < 3) :
    teNext p L g d t ⟨1, h⟩ = D.mk' (.te t 2) d.v := rfl
theorem teNext_2 (d : D) (t : Fin 7) (h : 2 < 3) :
    teNext p L g d t ⟨2, h⟩ =
      groupEnd p L g (if t.val = 3 then { d with v := { d.v with bq0 := i32 0 } } else d) t := rfl

theorem teNext_2' (d : D) (t : Fin 7) (h : 2 < 3) (h3 : t.val ≠ 3) :
    teNext p L g d t ⟨2, h⟩ = groupEnd p L g d t := by
  rw [teNext_2, ite_eq_right_of_eq_false _ _ (eq_false h3)]

theorem teNext_23 (d : D) (h : 2 < 3) (h3 : 3 < 7) :
    teNext p L g d ⟨3, h3⟩ ⟨2, h⟩ =
      groupEnd p L g { d with v := { d.v with bq0 := i32 0 } } ⟨3, h3⟩ := rfl

theorem groupEnd_lt6 (d : D) (t : Fin 7) (h : t.val < 6) :
    groupEnd p L g d t = D.mk' (match t.val with
      | 0 => .tw 1 | 1 => .tw 2 | 2 => .tw 3 | 3 => .slot .prime true | 4 => .tw 5
      | _ => .slot .warm true)
      (if t.val = 5 then
        { d.v with bq0 := groupEnd.xori d.v.bq0 1, bq1 := groupEnd.xori d.v.bq1 1 }
      else d.v) := by
  rcases t with ⟨_ | _ | _ | _ | _ | _ | n, ht⟩ <;> first | rfl | (exfalso; simp only at h; omega)

theorem groupEnd_6 (d : D) (h : 6 < 7) : groupEnd p L g d ⟨6, h⟩ = afterTail p L g d := rfl

set_option hygiene false in
/-- Close the end of TMA group 6: the tail into the second pass or the steady blocks. -/
macro "gend6" cl1:tactic "|" cl2:tactic : tactic => `(tactic| (
  rw [groupEnd_6]
  simp only [afterTail]; refine iteS_of (fun _ => ?_) (fun _ => ?_)
  · apply led_eta; simp only [passStart, ↓reduceIte]
    refine ite_of (fun _ => ?_) (fun _ => ?_) <;> $cl1
  · apply led_eta; simp only [pgEnter]
    refine iteS_of (fun _ => ?_) (fun _ => ?_) <;> $cl2))

theorem te_won0 {t : Fin 7} {v : V} {kk : Fin 2} {e : Event} {j A R : Nat} {t6 : Bool}
    {inst ld : Nat}
    (hw : Words false W (.te t ⟨0, by omega⟩) v j A R)
    (hC : Counts L X g k W (snap false W (.te t ⟨0, by omega⟩) j A R t6))
    (hc : CopyClosed X g k (.te t ⟨0, by omega⟩)) (he : X.get (g, k) = some e)
    (hk : e.kind = .elect 4294967295 inst ld)
    (hpc : e.pc = Site.pc (.te t ⟨0, by omega⟩))
    (heb : ∀ s', ElectBefore L X g (k + 1) s') (hW : W = true) :
    Led L X g (k + 1) false W (teElected ⟨.te t ⟨0, by omega⟩, v, kk⟩ t ⟨0, by omega⟩) := by
  subst hW
  rw [teElected_0]
  rcases t with ⟨_ | _ | _ | _ | _ | _ | _ | n, ht⟩ <;> first | omega | qcs j A R t6

theorem te_won1 {t : Fin 7} {v : V} {kk : Fin 2} {e : Event} {j A R : Nat} {t6 : Bool}
    {inst ld : Nat}
    (hw : Words false W (.te t ⟨1, by omega⟩) v j A R)
    (hC : Counts L X g k W (snap false W (.te t ⟨1, by omega⟩) j A R t6))
    (hc : CopyClosed X g k (.te t ⟨1, by omega⟩)) (he : X.get (g, k) = some e)
    (hk : e.kind = .elect 4294967295 inst ld)
    (hpc : e.pc = Site.pc (.te t ⟨1, by omega⟩))
    (heb : ∀ s', ElectBefore L X g (k + 1) s') (hW : W = true) :
    Led L X g (k + 1) false W (teElected ⟨.te t ⟨1, by omega⟩, v, kk⟩ t ⟨1, by omega⟩) := by
  subst hW
  rw [teElected_1]
  rcases t with ⟨_ | _ | _ | _ | _ | _ | _ | n, ht⟩ <;> first | omega | qcs j A R t6

theorem te_won2 {t : Fin 7} {v : V} {kk : Fin 2} {e : Event} {j A R : Nat} {t6 : Bool}
    {inst ld : Nat}
    (hw : Words false W (.te t ⟨2, by omega⟩) v j A R)
    (hC : Counts L X g k W (snap false W (.te t ⟨2, by omega⟩) j A R t6))
    (hc : CopyClosed X g k (.te t ⟨2, by omega⟩)) (he : X.get (g, k) = some e)
    (hk : e.kind = .elect 4294967295 inst ld)
    (hpc : e.pc = Site.pc (.te t ⟨2, by omega⟩))
    (heb : ∀ s', ElectBefore L X g (k + 1) s') (hW : W = true) :
    Led L X g (k + 1) false W (teElected ⟨.te t ⟨2, by omega⟩, v, kk⟩ t ⟨2, by omega⟩) := by
  subst hW
  rw [teElected_2]
  rcases t with ⟨_ | _ | _ | _ | _ | _ | _ | n, ht⟩
  · rw [ite_eq_right_of_eq_false _ _ (by decide : ((0 : Nat) = 3) = False)]; qcs j A R t6
  · rw [ite_eq_right_of_eq_false _ _ (by decide : ((1 : Nat) = 3) = False)]; qcs j A R t6
  · rw [ite_eq_right_of_eq_false _ _ (by decide : ((2 : Nat) = 3) = False)]; qcs j A R t6
  · rw [ite_eq_left_of_eq_true _ _ (by decide : ((3 : Nat) = 3) = True)]; qcs j A R t6
  · rw [ite_eq_right_of_eq_false _ _ (by decide : ((4 : Nat) = 3) = False)]; qcs j A R t6
  · rw [ite_eq_right_of_eq_false _ _ (by decide : ((5 : Nat) = 3) = False)]; qcs j A R t6
  · rw [ite_eq_right_of_eq_false _ _ (by decide : ((6 : Nat) = 3) = False)]; qcs j A R t6
  · omega

theorem te_lost0 {t : Fin 7} {v : V} {kk : Fin 2} {e : Event} {j A R : Nat} {t6 : Bool}
    {inst ld : Nat}
    (hw : Words false W (.te t ⟨0, by omega⟩) v j A R)
    (hC : Counts L X g k W (snap false W (.te t ⟨0, by omega⟩) j A R t6))
    (hc : CopyClosed X g k (.te t ⟨0, by omega⟩)) (he : X.get (g, k) = some e)
    (hk : e.kind = .elect 4294967295 inst ld)
    (hpc : e.pc = Site.pc (.te t ⟨0, by omega⟩)) (hW : W = false) :
    Led L X g (k + 1) false W (teNext p L g ⟨.te t ⟨0, by omega⟩, v, kk⟩ t ⟨0, by omega⟩) := by
  subst hW
  rw [teNext_0]
  rcases t with ⟨_ | _ | _ | _ | _ | _ | _ | n, ht⟩ <;> first | omega | qcs j A R t6

theorem te_lost1 {t : Fin 7} {v : V} {kk : Fin 2} {e : Event} {j A R : Nat} {t6 : Bool}
    {inst ld : Nat}
    (hw : Words false W (.te t ⟨1, by omega⟩) v j A R)
    (hC : Counts L X g k W (snap false W (.te t ⟨1, by omega⟩) j A R t6))
    (hc : CopyClosed X g k (.te t ⟨1, by omega⟩)) (he : X.get (g, k) = some e)
    (hk : e.kind = .elect 4294967295 inst ld)
    (hpc : e.pc = Site.pc (.te t ⟨1, by omega⟩)) (hW : W = false) :
    Led L X g (k + 1) false W (teNext p L g ⟨.te t ⟨1, by omega⟩, v, kk⟩ t ⟨1, by omega⟩) := by
  subst hW
  rw [teNext_1]
  rcases t with ⟨_ | _ | _ | _ | _ | _ | _ | n, ht⟩ <;> first | omega | qcs j A R t6

theorem te_lost2_0 {v : V} {kk : Fin 2} {e : Event} {j A R : Nat} {t6 : Bool} {inst ld : Nat}
    (hw : Words false W (.te ⟨0, by omega⟩ ⟨2, by omega⟩) v j A R)
    (hC : Counts L X g k W (snap false W (.te ⟨0, by omega⟩ ⟨2, by omega⟩) j A R t6))
    (hc : CopyClosed X g k (.te ⟨0, by omega⟩ ⟨2, by omega⟩)) (he : X.get (g, k) = some e)
    (hk : e.kind = .elect 4294967295 inst ld)
    (hpc : e.pc = Site.pc (.te ⟨0, by omega⟩ ⟨2, by omega⟩)) (hW : W = false) :
    Led L X g (k + 1) false W
      (teNext p L g ⟨.te ⟨0, by omega⟩ ⟨2, by omega⟩, v, kk⟩ ⟨0, by omega⟩ ⟨2, by omega⟩) := by
  subst hW
  rw [teNext_2' _ _ _ (by simp), groupEnd_lt6 _ ⟨0, by omega⟩ (by simp)]
  qcs j A R t6

theorem te_lost2_1 {v : V} {kk : Fin 2} {e : Event} {j A R : Nat} {t6 : Bool} {inst ld : Nat}
    (hw : Words false W (.te ⟨1, by omega⟩ ⟨2, by omega⟩) v j A R)
    (hC : Counts L X g k W (snap false W (.te ⟨1, by omega⟩ ⟨2, by omega⟩) j A R t6))
    (hc : CopyClosed X g k (.te ⟨1, by omega⟩ ⟨2, by omega⟩)) (he : X.get (g, k) = some e)
    (hk : e.kind = .elect 4294967295 inst ld)
    (hpc : e.pc = Site.pc (.te ⟨1, by omega⟩ ⟨2, by omega⟩)) (hW : W = false) :
    Led L X g (k + 1) false W
      (teNext p L g ⟨.te ⟨1, by omega⟩ ⟨2, by omega⟩, v, kk⟩ ⟨1, by omega⟩ ⟨2, by omega⟩) := by
  subst hW
  rw [teNext_2' _ _ _ (by simp), groupEnd_lt6 _ ⟨1, by omega⟩ (by simp)]
  qcs j A R t6

theorem te_lost2_2 {v : V} {kk : Fin 2} {e : Event} {j A R : Nat} {t6 : Bool} {inst ld : Nat}
    (hw : Words false W (.te ⟨2, by omega⟩ ⟨2, by omega⟩) v j A R)
    (hC : Counts L X g k W (snap false W (.te ⟨2, by omega⟩ ⟨2, by omega⟩) j A R t6))
    (hc : CopyClosed X g k (.te ⟨2, by omega⟩ ⟨2, by omega⟩)) (he : X.get (g, k) = some e)
    (hk : e.kind = .elect 4294967295 inst ld)
    (hpc : e.pc = Site.pc (.te ⟨2, by omega⟩ ⟨2, by omega⟩)) (hW : W = false) :
    Led L X g (k + 1) false W
      (teNext p L g ⟨.te ⟨2, by omega⟩ ⟨2, by omega⟩, v, kk⟩ ⟨2, by omega⟩ ⟨2, by omega⟩) := by
  subst hW
  rw [teNext_2' _ _ _ (by simp), groupEnd_lt6 _ ⟨2, by omega⟩ (by simp)]
  qcs j A R t6

theorem te_lost2_3 {v : V} {kk : Fin 2} {e : Event} {j A R : Nat} {t6 : Bool} {inst ld : Nat}
    (hw : Words false W (.te ⟨3, by omega⟩ ⟨2, by omega⟩) v j A R)
    (hC : Counts L X g k W (snap false W (.te ⟨3, by omega⟩ ⟨2, by omega⟩) j A R t6))
    (hc : CopyClosed X g k (.te ⟨3, by omega⟩ ⟨2, by omega⟩)) (he : X.get (g, k) = some e)
    (hk : e.kind = .elect 4294967295 inst ld)
    (hpc : e.pc = Site.pc (.te ⟨3, by omega⟩ ⟨2, by omega⟩)) (hW : W = false) :
    Led L X g (k + 1) false W
      (teNext p L g ⟨.te ⟨3, by omega⟩ ⟨2, by omega⟩, v, kk⟩ ⟨3, by omega⟩ ⟨2, by omega⟩) := by
  subst hW
  rw [teNext_23, groupEnd_lt6 _ ⟨3, by omega⟩ (by simp)]
  qcs j A R t6

theorem te_lost2_4 {v : V} {kk : Fin 2} {e : Event} {j A R : Nat} {t6 : Bool} {inst ld : Nat}
    (hw : Words false W (.te ⟨4, by omega⟩ ⟨2, by omega⟩) v j A R)
    (hC : Counts L X g k W (snap false W (.te ⟨4, by omega⟩ ⟨2, by omega⟩) j A R t6))
    (hc : CopyClosed X g k (.te ⟨4, by omega⟩ ⟨2, by omega⟩)) (he : X.get (g, k) = some e)
    (hk : e.kind = .elect 4294967295 inst ld)
    (hpc : e.pc = Site.pc (.te ⟨4, by omega⟩ ⟨2, by omega⟩)) (hW : W = false) :
    Led L X g (k + 1) false W
      (teNext p L g ⟨.te ⟨4, by omega⟩ ⟨2, by omega⟩, v, kk⟩ ⟨4, by omega⟩ ⟨2, by omega⟩) := by
  subst hW
  rw [teNext_2' _ _ _ (by simp), groupEnd_lt6 _ ⟨4, by omega⟩ (by simp)]
  qcs j A R t6

theorem te_lost2_5 {v : V} {kk : Fin 2} {e : Event} {j A R : Nat} {t6 : Bool} {inst ld : Nat}
    (hw : Words false W (.te ⟨5, by omega⟩ ⟨2, by omega⟩) v j A R)
    (hC : Counts L X g k W (snap false W (.te ⟨5, by omega⟩ ⟨2, by omega⟩) j A R t6))
    (hc : CopyClosed X g k (.te ⟨5, by omega⟩ ⟨2, by omega⟩)) (he : X.get (g, k) = some e)
    (hk : e.kind = .elect 4294967295 inst ld)
    (hpc : e.pc = Site.pc (.te ⟨5, by omega⟩ ⟨2, by omega⟩)) (hW : W = false) :
    Led L X g (k + 1) false W
      (teNext p L g ⟨.te ⟨5, by omega⟩ ⟨2, by omega⟩, v, kk⟩ ⟨5, by omega⟩ ⟨2, by omega⟩) := by
  subst hW
  rw [teNext_2' _ _ _ (by simp), groupEnd_lt6 _ ⟨5, by omega⟩ (by simp)]
  qcs j A R t6

theorem te_lost2_6 {v : V} {kk : Fin 2} {e : Event} {j A R : Nat} {t6 : Bool} {inst ld : Nat}
    (hw : Words false W (.te ⟨6, by omega⟩ ⟨2, by omega⟩) v j A R)
    (hC : Counts L X g k W (snap false W (.te ⟨6, by omega⟩ ⟨2, by omega⟩) j A R t6))
    (hc : CopyClosed X g k (.te ⟨6, by omega⟩ ⟨2, by omega⟩)) (he : X.get (g, k) = some e)
    (hk : e.kind = .elect 4294967295 inst ld)
    (hpc : e.pc = Site.pc (.te ⟨6, by omega⟩ ⟨2, by omega⟩)) (hW : W = false) :
    Led L X g (k + 1) false W
      (teNext p L g ⟨.te ⟨6, by omega⟩ ⟨2, by omega⟩, v, kk⟩ ⟨6, by omega⟩ ⟨2, by omega⟩) := by
  subst hW
  rw [teNext_2' _ _ _ (by simp)]
  gend6 (qcs j j R true) | (qcs j A R true)

theorem step_te {t : Fin 7} {i : Fin 3} : StepOK p L X g k b W (.te t i) := by
  intro v kk e d' ⟨j, A, R, t6, hw, hC, hb, hc⟩ he hEv hub hWe hn
  obtain rfl : b = false := hw.1 rfl
  noub hEv
  obtain ⟨inst, ld, hpc, hk⟩ := hEv
  have hk' : e.kind = .elect 4294967295 inst ld := hk
  have hW := hWe inst ld hk'
  simp only [succ, hk, Option.some.injEq] at hn
  subst hn
  by_cases hl : laneOf L g = ld
  · have hWt : W = true := hW.mp hl
    have heb : ∀ s', ElectBefore L X g (k + 1) s' :=
      fun _ => eb_now he ⟨inst, by rw [hk', ← hl]; rfl⟩
    simp only [hl, ite_true]
    rcases i with ⟨_ | _ | _ | n, hi⟩
    · exact te_won0 hw hC hc he hk' hpc heb hWt
    · exact te_won1 hw hC hc he hk' hpc heb hWt
    · exact te_won2 hw hC hc he hk' hpc heb hWt
    · omega
  · have hWf : W = false := by cases W <;> simp_all
    simp only [hl, ite_false]
    rcases i with ⟨_ | _ | _ | n, hi⟩
    · exact te_lost0 hw hC hc he hk' hpc hWf
    · exact te_lost1 hw hC hc he hk' hpc hWf
    · rcases t with ⟨_ | _ | _ | _ | _ | _ | _ | n, ht⟩
      · exact te_lost2_0 hw hC hc he hk' hpc hWf
      · exact te_lost2_1 hw hC hc he hk' hpc hWf
      · exact te_lost2_2 hw hC hc he hk' hpc hWf
      · exact te_lost2_3 hw hC hc he hk' hpc hWf
      · exact te_lost2_4 hw hC hc he hk' hpc hWf
      · exact te_lost2_5 hw hC hc he hk' hpc hWf
      · exact te_lost2_6 hw hC hc he hk' hpc hWf
      · omega
    · omega

theorem step_ta_0 (hp : Pre p L m) : StepOK p L X g k b W (.ta ⟨0, by omega⟩) := by
  intro v kk e d' ⟨j, A, R, t6, hw, hC, hb, hc⟩ he hEv hub hWe hn
  obtain rfl : b = false := hw.1 rfl
  obtain rfl : W = true := hw.2.1 rfl
  have hk : e.kind = .arrive (smLoc L g (sbW L) 0) 32768 1 true .cta := hEv
  rw [loc_sb' hp (.qFull 0) (o := 0) rfl] at hk
  simp only [succ, D.mk', Option.some.injEq] at hn
  subst hn
  ccl j A R t6 (by wds) (ind_arr hk) []

theorem step_tc_0_0 (hp : Pre p L m) :
    StepOK p L X g k b W (.tc ⟨0, by omega⟩ ⟨0, by omega⟩) := by
  intro v kk e d' ⟨j, A, R, t6, hw, hC, hb, hc⟩ he hEv hub hWe hn
  obtain rfl : b = false := hw.1 rfl
  obtain rfl : W = true := hw.2.1 rfl
  noub hEv
  obtain ⟨a, sp, hk, hm⟩ := hEv
  have hm : sp.mbar = smLoc L g (sbW L) 0 := hm
  rw [loc_sb' hp (.qFull 0) (o := 0) rfl] at hm
  simp only [succ, D.mk', Option.some.injEq, Fin.isValue, ↓reduceIte] at hn
  subst hn
  ccl j A R t6 (by wds) (ind_iss hk hm) []

theorem step_tc_0_1 (hp : Pre p L m) :
    StepOK p L X g k b W (.tc ⟨0, by omega⟩ ⟨1, by omega⟩) := by
  intro v kk e d' ⟨j, A, R, t6, hw, hC, hb, hc⟩ he hEv hub hWe hn
  obtain rfl : b = false := hw.1 rfl
  obtain rfl : W = true := hw.2.1 rfl
  noub hEv
  obtain ⟨a, sp, hk, hm⟩ := hEv
  have hm : sp.mbar = smLoc L g (sbW L) 0 := hm
  rw [loc_sb' hp (.qFull 0) (o := 0) rfl] at hm
  simp only [succ, one_ne_zero, ↓reduceIte, Option.some.injEq] at hn
  subst hn
  rw [groupEnd_lt6 _ ⟨0, by omega⟩ (by simp)]
  ccl j A R t6 (by wds) (ind_iss hk hm) []

theorem step_ta_1 (hp : Pre p L m) : StepOK p L X g k b W (.ta ⟨1, by omega⟩) := by
  intro v kk e d' ⟨j, A, R, t6, hw, hC, hb, hc⟩ he hEv hub hWe hn
  obtain rfl : b = false := hw.1 rfl
  obtain rfl : W = true := hw.2.1 rfl
  have hk : e.kind = .arrive (smLoc L g (addi (sbW L) 320) 0) 32768 1 true .cta := hEv
  rw [loc_addi' hp (.biasFull 0) (o := 320) rfl] at hk
  simp only [succ, D.mk', Option.some.injEq] at hn
  subst hn
  ccl j A R t6 (by wds) (ind_arr hk) []

theorem step_tc_1_0 (hp : Pre p L m) :
    StepOK p L X g k b W (.tc ⟨1, by omega⟩ ⟨0, by omega⟩) := by
  intro v kk e d' ⟨j, A, R, t6, hw, hC, hb, hc⟩ he hEv hub hWe hn
  obtain rfl : b = false := hw.1 rfl
  obtain rfl : W = true := hw.2.1 rfl
  noub hEv
  obtain ⟨a, sp, hk, hm⟩ := hEv
  have hm : sp.mbar = smLoc L g (addi (sbW L) 320) 0 := hm
  rw [loc_addi' hp (.biasFull 0) (o := 320) rfl] at hm
  simp only [succ, D.mk', Option.some.injEq, Fin.isValue, ↓reduceIte] at hn
  subst hn
  ccl j A R t6 (by wds) (ind_iss hk hm) []

theorem step_tc_1_1 (hp : Pre p L m) :
    StepOK p L X g k b W (.tc ⟨1, by omega⟩ ⟨1, by omega⟩) := by
  intro v kk e d' ⟨j, A, R, t6, hw, hC, hb, hc⟩ he hEv hub hWe hn
  obtain rfl : b = false := hw.1 rfl
  obtain rfl : W = true := hw.2.1 rfl
  noub hEv
  obtain ⟨a, sp, hk, hm⟩ := hEv
  have hm : sp.mbar = smLoc L g (addi (sbW L) 320) 0 := hm
  rw [loc_addi' hp (.biasFull 0) (o := 320) rfl] at hm
  simp only [succ, one_ne_zero, ↓reduceIte, Option.some.injEq] at hn
  subst hn
  rw [groupEnd_lt6 _ ⟨1, by omega⟩ (by simp)]
  ccl j A R t6 (by wds) (ind_iss hk hm) []

theorem step_ta_2 (hp : Pre p L m) : StepOK p L X g k b W (.ta ⟨2, by omega⟩) := by
  intro v kk e d' ⟨j, A, R, t6, hw, hC, hb, hc⟩ he hEv hub hWe hn
  obtain rfl : b = false := hw.1 rfl
  obtain rfl : W = true := hw.2.1 rfl
  have hk : e.kind = .arrive (smLoc L g (sbW L) 8) 32768 1 true .cta := hEv
  rw [loc_sb' hp (.qFull 1) (o := 8) rfl] at hk
  simp only [succ, D.mk', Option.some.injEq] at hn
  subst hn
  ccl j A R t6 (by wds) (ind_arr hk) []

theorem step_tc_2_0 (hp : Pre p L m) :
    StepOK p L X g k b W (.tc ⟨2, by omega⟩ ⟨0, by omega⟩) := by
  intro v kk e d' ⟨j, A, R, t6, hw, hC, hb, hc⟩ he hEv hub hWe hn
  obtain rfl : b = false := hw.1 rfl
  obtain rfl : W = true := hw.2.1 rfl
  noub hEv
  obtain ⟨a, sp, hk, hm⟩ := hEv
  have hm : sp.mbar = smLoc L g (sbW L) 8 := hm
  rw [loc_sb' hp (.qFull 1) (o := 8) rfl] at hm
  simp only [succ, D.mk', Option.some.injEq, Fin.isValue, ↓reduceIte] at hn
  subst hn
  ccl j A R t6 (by wds) (ind_iss hk hm) []

theorem step_tc_2_1 (hp : Pre p L m) :
    StepOK p L X g k b W (.tc ⟨2, by omega⟩ ⟨1, by omega⟩) := by
  intro v kk e d' ⟨j, A, R, t6, hw, hC, hb, hc⟩ he hEv hub hWe hn
  obtain rfl : b = false := hw.1 rfl
  obtain rfl : W = true := hw.2.1 rfl
  noub hEv
  obtain ⟨a, sp, hk, hm⟩ := hEv
  have hm : sp.mbar = smLoc L g (sbW L) 8 := hm
  rw [loc_sb' hp (.qFull 1) (o := 8) rfl] at hm
  simp only [succ, one_ne_zero, ↓reduceIte, Option.some.injEq] at hn
  subst hn
  rw [groupEnd_lt6 _ ⟨2, by omega⟩ (by simp)]
  ccl j A R t6 (by wds) (ind_iss hk hm) []

theorem step_ta_3 (hp : Pre p L m) : StepOK p L X g k b W (.ta ⟨3, by omega⟩) := by
  intro v kk e d' ⟨j, A, R, t6, hw, hC, hb, hc⟩ he hEv hub hWe hn
  obtain rfl : b = false := hw.1 rfl
  obtain rfl : W = true := hw.2.1 rfl
  have hk : e.kind = .arrive (smLoc L g (sbW L) 328) 32768 1 true .cta := hEv
  rw [loc_sb' hp (.biasFull 1) (o := 328) rfl] at hk
  simp only [succ, D.mk', Option.some.injEq] at hn
  subst hn
  ccl j A R t6 (by wds) (ind_arr hk) []

theorem step_tc_3_0 (hp : Pre p L m) :
    StepOK p L X g k b W (.tc ⟨3, by omega⟩ ⟨0, by omega⟩) := by
  intro v kk e d' ⟨j, A, R, t6, hw, hC, hb, hc⟩ he hEv hub hWe hn
  obtain rfl : b = false := hw.1 rfl
  obtain rfl : W = true := hw.2.1 rfl
  noub hEv
  obtain ⟨a, sp, hk, hm⟩ := hEv
  have hm : sp.mbar = smLoc L g (sbW L) 328 := hm
  rw [loc_sb' hp (.biasFull 1) (o := 328) rfl] at hm
  simp only [succ, D.mk', Option.some.injEq, Fin.isValue, ↓reduceIte] at hn
  subst hn
  ccl j A R t6 (by wds) (ind_iss hk hm) []

theorem step_tc_3_1 (hp : Pre p L m) :
    StepOK p L X g k b W (.tc ⟨3, by omega⟩ ⟨1, by omega⟩) := by
  intro v kk e d' ⟨j, A, R, t6, hw, hC, hb, hc⟩ he hEv hub hWe hn
  obtain rfl : b = false := hw.1 rfl
  obtain rfl : W = true := hw.2.1 rfl
  noub hEv
  obtain ⟨a, sp, hk, hm⟩ := hEv
  have hm : sp.mbar = smLoc L g (sbW L) 328 := hm
  rw [loc_sb' hp (.biasFull 1) (o := 328) rfl] at hm
  simp only [succ, one_ne_zero, ↓reduceIte, Option.some.injEq] at hn
  subst hn
  rw [groupEnd_lt6 _ ⟨3, by omega⟩ (by simp)]
  ccl j A R t6 (by wds) (ind_iss hk hm) []

theorem step_ta_4 (hp : Pre p L m) : StepOK p L X g k b W (.ta ⟨4, by omega⟩) := by
  intro v kk e d' ⟨j, A, R, t6, hw, hC, hb, hc⟩ he hEv hub hWe hn
  obtain rfl : b = false := hw.1 rfl
  obtain rfl : W = true := hw.2.1 rfl
  have hk : e.kind = .arrive (smLoc L g (addi (sbW L) 320) 0) 32768 1 true .cta := hEv
  rw [loc_addi' hp (.biasFull 0) (o := 320) rfl] at hk
  simp only [succ, D.mk', Option.some.injEq] at hn
  subst hn
  ccl j A R t6 (by wds) (ind_arr hk) []

theorem step_tc_4_0 (hp : Pre p L m) :
    StepOK p L X g k b W (.tc ⟨4, by omega⟩ ⟨0, by omega⟩) := by
  intro v kk e d' ⟨j, A, R, t6, hw, hC, hb, hc⟩ he hEv hub hWe hn
  obtain rfl : b = false := hw.1 rfl
  obtain rfl : W = true := hw.2.1 rfl
  noub hEv
  obtain ⟨a, sp, hk, hm⟩ := hEv
  have hm : sp.mbar = smLoc L g (addi (sbW L) 320) 0 := hm
  rw [loc_addi' hp (.biasFull 0) (o := 320) rfl] at hm
  simp only [succ, D.mk', Option.some.injEq, Fin.isValue, ↓reduceIte] at hn
  subst hn
  ccl j A R t6 (by wds) (ind_iss hk hm) []

theorem step_tc_4_1 (hp : Pre p L m) :
    StepOK p L X g k b W (.tc ⟨4, by omega⟩ ⟨1, by omega⟩) := by
  intro v kk e d' ⟨j, A, R, t6, hw, hC, hb, hc⟩ he hEv hub hWe hn
  obtain rfl : b = false := hw.1 rfl
  obtain rfl : W = true := hw.2.1 rfl
  noub hEv
  obtain ⟨a, sp, hk, hm⟩ := hEv
  have hm : sp.mbar = smLoc L g (addi (sbW L) 320) 0 := hm
  rw [loc_addi' hp (.biasFull 0) (o := 320) rfl] at hm
  simp only [succ, one_ne_zero, ↓reduceIte, Option.some.injEq] at hn
  subst hn
  rw [groupEnd_lt6 _ ⟨4, by omega⟩ (by simp)]
  ccl j A R t6 (by wds) (ind_iss hk hm) []

theorem step_ta_5 (hp : Pre p L m) : StepOK p L X g k b W (.ta ⟨5, by omega⟩) := by
  intro v kk e d' ⟨j, A, R, t6, hw, hC, hb, hc⟩ he hEv hub hWe hn
  obtain rfl : b = false := hw.1 rfl
  obtain rfl : W = true := hw.2.1 rfl
  have hk : e.kind = .arrive (smLoc L g (sbW L) 328) 32768 1 true .cta := hEv
  rw [loc_sb' hp (.biasFull 1) (o := 328) rfl] at hk
  simp only [succ, D.mk', Option.some.injEq] at hn
  subst hn
  ccl j A R t6 (by wds) (ind_arr hk) []

theorem step_tc_5_0 (hp : Pre p L m) :
    StepOK p L X g k b W (.tc ⟨5, by omega⟩ ⟨0, by omega⟩) := by
  intro v kk e d' ⟨j, A, R, t6, hw, hC, hb, hc⟩ he hEv hub hWe hn
  obtain rfl : b = false := hw.1 rfl
  obtain rfl : W = true := hw.2.1 rfl
  noub hEv
  obtain ⟨a, sp, hk, hm⟩ := hEv
  have hm : sp.mbar = smLoc L g (sbW L) 328 := hm
  rw [loc_sb' hp (.biasFull 1) (o := 328) rfl] at hm
  simp only [succ, D.mk', Option.some.injEq, Fin.isValue, ↓reduceIte] at hn
  subst hn
  ccl j A R t6 (by wds) (ind_iss hk hm) []

theorem step_tc_5_1 (hp : Pre p L m) :
    StepOK p L X g k b W (.tc ⟨5, by omega⟩ ⟨1, by omega⟩) := by
  intro v kk e d' ⟨j, A, R, t6, hw, hC, hb, hc⟩ he hEv hub hWe hn
  obtain rfl : b = false := hw.1 rfl
  obtain rfl : W = true := hw.2.1 rfl
  noub hEv
  obtain ⟨a, sp, hk, hm⟩ := hEv
  have hm : sp.mbar = smLoc L g (sbW L) 328 := hm
  rw [loc_sb' hp (.biasFull 1) (o := 328) rfl] at hm
  simp only [succ, one_ne_zero, ↓reduceIte, Option.some.injEq] at hn
  subst hn
  rw [groupEnd_lt6 _ ⟨5, by omega⟩ (by simp)]
  ccl j A R t6 (by wds) (ind_iss hk hm) []

theorem step_ta_6 (hp : Pre p L m) : StepOK p L X g k b W (.ta ⟨6, by omega⟩) := by
  intro v kk e d' ⟨j, A, R, t6, hw, hC, hb, hc⟩ he hEv hub hWe hn
  obtain rfl : b = false := hw.1 rfl
  obtain rfl : W = true := hw.2.1 rfl
  have hk : e.kind = .arrive (smLoc L g (addi (sbW L) 320) 0) 32768 1 true .cta := hEv
  rw [loc_addi' hp (.biasFull 0) (o := 320) rfl] at hk
  simp only [succ, D.mk', Option.some.injEq] at hn
  subst hn
  ccl j A R t6 (by wds) (ind_arr hk) []

theorem step_tc_6_0 (hp : Pre p L m) :
    StepOK p L X g k b W (.tc ⟨6, by omega⟩ ⟨0, by omega⟩) := by
  intro v kk e d' ⟨j, A, R, t6, hw, hC, hb, hc⟩ he hEv hub hWe hn
  obtain rfl : b = false := hw.1 rfl
  obtain rfl : W = true := hw.2.1 rfl
  noub hEv
  obtain ⟨a, sp, hk, hm⟩ := hEv
  have hm : sp.mbar = smLoc L g (addi (sbW L) 320) 0 := hm
  rw [loc_addi' hp (.biasFull 0) (o := 320) rfl] at hm
  simp only [succ, D.mk', Option.some.injEq, Fin.isValue, ↓reduceIte] at hn
  subst hn
  ccl j A R t6 (by wds) (ind_iss hk hm) []

theorem step_tc_6_1 (hp : Pre p L m) :
    StepOK p L X g k b W (.tc ⟨6, by omega⟩ ⟨1, by omega⟩) := by
  intro v kk e d' ⟨j, A, R, t6, hw, hC, hb, hc⟩ he hEv hub hWe hn
  obtain rfl : b = false := hw.1 rfl
  obtain rfl : W = true := hw.2.1 rfl
  noub hEv
  obtain ⟨a, sp, hk, hm⟩ := hEv
  have hm : sp.mbar = smLoc L g (addi (sbW L) 320) 0 := hm
  rw [loc_addi' hp (.biasFull 0) (o := 320) rfl] at hm
  simp only [succ, one_ne_zero, ↓reduceIte, Option.some.injEq] at hn
  subst hn
  gend6 (ccl j j R true (by wds) (ind_iss hk hm) []) | (ccl j A R true (by wds) (ind_iss hk hm) [])

theorem toExit_wOf (b : Bool) (d : D) : toExit (wOf b) d = some (some (D.mk' .exit d.v)) := by
  cases b <;> simp [toExit, wOf]

theorem nslot2 {v : V} {A : Nat} (h : SlotIs v A) :
    nslot (nslot v.slot) = BitVec.ofNat 64 ((A + 2) % 3) := by
  rw [h.next.1, nslot_mod]

theorem step_dw_0 (hp : Pre p L m) : StepOK p L X g k b W (.dw ⟨0, by omega⟩) := by
  intro v kk e d' ⟨j, A, R, t6, hw, hC, hb, hc⟩ he hEv hub hWe hn
  obtain ⟨ok, hk⟩ := hEv
  have hS : SlotIs v A := hw.2.2.1
  have hk2 : e.kind = .wait (smLoc L g (emptyAt L v.slot) 0) _ ok true .cta := hk
  rw [hS.1, emptyAt_loc hp] at hk2
  simp only [succ, hk] at hn
  cases ok
  · simp only [Bool.false_eq_true, false_and, ↓reduceIte, Option.some.injEq] at hn
    subst hn; qclose
  · simp only [true_and, show (0 : Nat) ≠ 2 by omega, false_and, ↓reduceIte,
      Option.some.injEq, dwNext] at hn
    subst hn
    ccl j A R t6 (by wds) (ind_poll (b0 := .kvEmpty ⟨A % 3, Nat.mod_lt _ (by decide)⟩) hk2) []

theorem step_dw_1 (hp : Pre p L m) : StepOK p L X g k b W (.dw ⟨1, by omega⟩) := by
  intro v kk e d' ⟨j, A, R, t6, hw, hC, hb, hc⟩ he hEv hub hWe hn
  obtain ⟨ok, hk⟩ := hEv
  have hS : SlotIs v A := hw.2.2.1
  have hk2 : e.kind = .wait (smLoc L g (emptyAt L (nslot v.slot)) 0) _ ok true .cta := hk
  rw [hS.next.1, emptyAt_loc hp] at hk2
  simp only [succ, hk] at hn
  cases ok
  · simp only [Bool.false_eq_true, false_and, ↓reduceIte, Option.some.injEq] at hn
    subst hn; qclose
  · simp only [true_and, false_and, ↓reduceIte, Option.some.injEq, dwNext,
      show (1 : Nat) ≠ 2 by omega] at hn
    subst hn
    ccl j A R t6 (by wds) (ind_poll (b0 := .kvEmpty ⟨(A + 1) % 3, Nat.mod_lt _ (by decide)⟩)
      hk2) []

theorem step_dw_2 (hp : Pre p L m) : StepOK p L X g k b W (.dw ⟨2, by omega⟩) := by
  intro v kk e d' ⟨j, A, R, t6, hw, hC, hb, hc⟩ he hEv hub hWe hn
  obtain ⟨ok, hk⟩ := hEv
  have hS : SlotIs v A := hw.2.2.1
  have hk2 : e.kind = .wait (smLoc L g (emptyAt L (nslot (nslot v.slot))) 0) _ ok true .cta := hk
  rw [nslot2 hS, emptyAt_loc hp] at hk2
  simp only [succ, hk] at hn
  cases ok
  · simp only [Bool.false_eq_true, false_and, ↓reduceIte, Option.some.injEq] at hn
    subst hn; qclose
  · cases b
    · simp only [not14_wOf, Bool.false_eq_true, and_false, ↓reduceIte,
        Option.some.injEq, dwNext, D.ite] at hn
      subst hn
      ccl j A R t6 (by wds) (ind_poll (b0 := .kvEmpty ⟨(A + 2) % 3, Nat.mod_lt _ (by decide)⟩)
        hk2) []
    · simp only [not14_wOf, and_self, ↓reduceIte, toExit_wOf, Option.some.injEq] at hn
      subst hn
      ccl j A R t6 (by wds) (ind_poll (b0 := .kvEmpty ⟨(A + 2) % 3, Nat.mod_lt _ (by decide)⟩)
        hk2) []

theorem step_dq (hp : Pre p L m) : StepOK p L X g k b W .dq := by
  intro v kk e d' ⟨j, A, R, t6, hw, hC, hb, hc⟩ he hEv hub hWe hn
  obtain rfl : b = false := hw.1 rfl
  obtain ⟨ok, hk⟩ := hEv
  have hk2 : e.kind = .wait (smLoc L g (addi (sbW L) 24) 0) _ ok true .cta := hk
  rw [loc_addi' hp (.qEmpty 1) (o := 24) rfl] at hk2
  simp only [succ, hk, Option.some.injEq] at hn
  subst hn
  cases ok
  · simp only [Bool.false_eq_true, ↓reduceIte]; qclose
  · simp only [↓reduceIte, D.mk']
    ccl j A R t6 (by wds) (ind_poll hk2) []

theorem step_de : StepOK p L X g k b W .de := by
  intro v kk e d' ⟨j, A, R, t6, hw, hC, hb, hc⟩ he hEv hub hWe hn
  obtain rfl : b = false := hw.1 rfl
  noub hEv
  obtain ⟨inst, ld, hpc, hk⟩ := hEv
  have hk' : e.kind = .elect 4294967295 inst ld := hk
  have hW := hWe inst ld hk'
  simp only [succ, hk] at hn
  by_cases hl : laneOf L g = ld
  · obtain rfl : W = true := hW.mp hl
    have heb : ∀ s', ElectBefore L X g (k + 1) s' :=
      fun _ => eb_now he ⟨inst, by rw [hk', ← hl]; rfl⟩
    simp only [hl, ↓reduceIte, Option.some.injEq] at hn
    subst hn
    qcs j A R t6
  · have hWf : W = false := by cases W <;> simp_all
    subst hWf
    simp only [hl, ↓reduceIte, toExit_wOf, Option.some.injEq] at hn
    subst hn
    qcs j A R t6

theorem step_da (hp : Pre p L m) : StepOK p L X g k b W .da := by
  intro v kk e d' ⟨j, A, R, t6, hw, hC, hb, hc⟩ he hEv hub hWe hn
  obtain rfl : b = false := hw.1 rfl
  obtain rfl : W = true := hw.2.1 rfl
  have hk : e.kind = .arrive (smLoc L g (sbW L) 8) 32768 1 true .cta := hEv
  rw [loc_sb' hp (.qFull 1) (o := 8) rfl] at hk
  simp only [succ, toExit_wOf, Option.some.injEq] at hn
  subst hn
  ccl j A R t6 (by wds) (ind_arr hk) []

theorem step_exit : StepOK p L X g k b W .exit := by
  intro v kk e d' _ he hEv hub hWe hn
  simp [succ] at hn

theorem step_ta (hp : Pre p L m) {t : Fin 7} : StepOK p L X g k b W (.ta t) := by
  rcases t with ⟨_ | _ | _ | _ | _ | _ | _ | n, ht⟩
  · exact step_ta_0 hp
  · exact step_ta_1 hp
  · exact step_ta_2 hp
  · exact step_ta_3 hp
  · exact step_ta_4 hp
  · exact step_ta_5 hp
  · exact step_ta_6 hp
  · omega

theorem step_tc (hp : Pre p L m) {t : Fin 7} {c : Fin 2} : StepOK p L X g k b W (.tc t c) := by
  rcases c with ⟨_ | _ | n, hc⟩ <;> rcases t with ⟨_ | _ | _ | _ | _ | _ | _ | n', ht⟩
  · exact step_tc_0_0 hp
  · exact step_tc_1_0 hp
  · exact step_tc_2_0 hp
  · exact step_tc_3_0 hp
  · exact step_tc_4_0 hp
  · exact step_tc_5_0 hp
  · exact step_tc_6_0 hp
  · omega
  · exact step_tc_0_1 hp
  · exact step_tc_1_1 hp
  · exact step_tc_2_1 hp
  · exact step_tc_3_1 hp
  · exact step_tc_4_1 hp
  · exact step_tc_5_1 hp
  · exact step_tc_6_1 hp
  · omega
  all_goals omega

theorem step_dw (hp : Pre p L m) {i : Fin 3} : StepOK p L X g k b W (.dw i) := by
  rcases i with ⟨_ | _ | _ | n, hi⟩
  · exact step_dw_0 hp
  · exact step_dw_1 hp
  · exact step_dw_2 hp
  · omega

/-- **The ledger's step at every site.** -/
theorem step (hp : Pre p L m) (s : Site) : StepOK p L X g k b W s := by
  cases s with
  | setmax => exact step_setmax
  | word sk => exact step_word
  | down sk => exact step_down
  | up sk i => exact step_up
  | total sk => exact step_total
  | vote l => exact step_vote
  | pre l => exact step_pre
  | tiles l => exact step_tiles
  | q0 => exact step_q0
  | q1 => exact step_q1
  | uk => exact step_uk
  | pgLd per it => exact step_pgLd
  | pgSt per it => exact step_pgSt
  | rwSt per it => exact step_rwSt
  | slot per v => exact step_slot hp
  | ptP per v it => exact step_ptP
  | ptR per v it => exact step_ptR
  | ptS per v it => exact step_ptS
  | lw per v h => exact step_lw
  | xl per v i => exact step_xl
  | xh per v i => exact step_xh
  | cp per v i c => exact step_cp
  | commit per v => exact step_commit
  | arrive per v => exact step_arrive hp
  | tw t => exact step_tw hp
  | te t i => exact step_te
  | ta t => exact step_ta hp
  | tc t c => exact step_tc hp
  | dw i => exact step_dw hp
  | dq => exact step_dq hp
  | de => exact step_de
  | da => exact step_da hp
  | exit => exact step_exit

end Counted

/-! ## Lifting the ledger to the trace -/

open Classical in
/-- Whether lane `g` wins its full-mask elections (they all return the same leader). -/
@[expose] def Won (L : Launch) (X : Execution) (g : Nat) : Bool :=
  decide (∃ i pc inst, X.get (g, i) = some ⟨pc, .elect 4294967295 inst (laneOf L g)⟩)

theorem won_iff (hX : Consistent L kernel Assumptions.all m X) {g k inst ld : Nat} {e : Event}
    (he : X.get (g, k) = some e) (hk : e.kind = .elect 4294967295 inst ld) :
    laneOf L g = ld ↔ Won L X g = true := by
  obtain ⟨pc, kd⟩ := e
  simp only at hk
  subst hk
  simp only [Won, decide_eq_true_eq]
  constructor
  · rintro rfl; exact ⟨k, pc, inst, he⟩
  · rintro ⟨i, pc', inst', hi⟩
    have hs : SameWarp L g g := by
      have := Frame.lt_of_get hX he; simp [SameWarp, SameCta, this]
    exact (hX.elect.2.2 (g, i) (g, k) pc' pc 4294967295 inst' inst _ ld hi he hs)

theorem famS_small {pc : Nat} (h : pc < 600) (f : Fin 4) : famS f pc = false := by
  fin_cases f <;> simp [famS, famPcs] <;> omega

/-- The startup's elections are at none of the families' sites. -/
theorem start_fam (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X) {g i : Nat}
    {e : Event} (he : X.get (g, i) = some e) {s : Startup.D}
    (hs : Frame.stateAt (ctl p L) X g i = some (some (.inl s))) (f : Fin 4) :
    ElectOrd.atSites (famS f) e = false := by
  by_cases hu : ∃ x, e.kind = .ub x
  · obtain ⟨x, hx⟩ := hu; simp [ElectOrd.atSites, isElectEv, hx]
  have hE := start_ev hp hX he (fun x h => hu ⟨x, h⟩) hs
  obtain ⟨pc, kd⟩ := e
  simp only [ElectOrd.atSites, Bool.and_eq_false_iff]
  rcases s with ⟨site, x1, x2, x3⟩
  cases site with
  | elect j =>
    rcases hE with ⟨_, _, hp', -⟩ | ⟨_, h⟩
    · right
      simp only at hp'
      subst hp'
      apply famS_small
      fin_cases j <;> simp [Startup.Site.pc, Startup.electPc]
    · left; simp_all
  | sh j =>
    left; unfold Startup.Ev at hE
    rcases j with ⟨_ | _ | _ | j, hj⟩ <;>
      first | omega | (simp only [isElectEv]; split <;> simp_all)
  | init n =>
    left; unfold Startup.Ev at hE
    rcases hE with ⟨_, _, h⟩ | ⟨_, h⟩ <;> simp_all [isElectEv]
  | fence => left; unfold Startup.Ev at hE; simp_all [isElectEv]
  | bar => left; unfold Startup.Ev at hE; simp_all [isElectEv]
  | enter r =>
    exfalso
    have hx := Thread.inl_exit (R := roleCtl p L) hs
    unfold Thread.exit at hx
    simp at hx

/-- The ledger holds at the role's entry. -/
theorem led_entry (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X) {g k : Nat}
    {b W : Bool} (hg : g < L.threads) {s : Startup.D}
    (hσ : Frame.stateAt (ctl p L) X g k = some (some (.inl s))) :
    Led L X g (k + 1) b W ⟨.setmax, {}, 0⟩ := by
  have hz : ∀ f : Event → Bool, (∀ e, (∀ md a b c r o, e.kind = .shfl md a b c r o → f e = false) ∧
      (∀ inst ld, e.kind = .elect 4294967295 inst ld → f e = false) ∧
      (∀ ml c, e.kind = .mbInit ml c → f e = false) ∧ (e.kind = .fenceMbarInit → f e = false) ∧
      (e.kind = .bar barStart none .sync → f e = false) ∧ (∀ x, e.kind = .ub x → f e = false)) →
      ((X.tr g).take (k + 1)).countP f = 0 := by
    intro f hf
    refine TraceStart.start_countP hp hX hg hσ f (fun j e _ hs => ?_)
      (fun e x h => (hf e).2.2.2.2.2 x h)
    obtain ⟨h1, h2, h3, h4, h5, -⟩ := hf e
    rcases hs with ⟨_, _, _, _, _, _, h⟩ | ⟨_, _, h⟩ | ⟨_, h, -⟩ | h | h
    · exact h1 _ _ _ _ _ _ h
    · exact h2 _ _ h
    · exact h3 _ _ h
    · exact h4 h
    · exact h5 h
  have hcp : copies X g (k + 1) = 0 := hz _ fun e => by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intros <;> rename_i h <;> simp [isCopy, h]
  have hco : acoms X g (k + 1) = 0 := hz _ fun e => by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intros <;> rename_i h <;> simp [isACom, h]
  have hes : ∀ f, ElectOrd.siteOrdinal (famS f) X g (k + 1) = 0 := by
    intro f
    apply countP_zero
    intro i hi e he
    obtain ⟨s', hs'⟩ := Thread.inl_le (R := roleCtl p L) hσ (Nat.le_of_lt_succ hi)
    exact start_fam hp hX he hs' f
  refine ⟨0, 0, 0, false, by simp [Words, isTma, isWon, ph], ⟨fun c => ?_, ?_, ?_, fun f => ?_⟩,
    eb_no rfl, .inr ?_⟩
  rotate_left
  · rw [hcp]; simp [snap, kvPos, cpPos]
  · rw [hco]; simp [snap, kvPos, isArr]
  · rw [hes]; fin_cases f <;> simp [snap, esOf, ph, prog, deDone]
  rotate_left
  · have hc0 : ∀ f : Event → Bool, (f = okPoll (c.loc L (cta L g)) ∨
        f = arrivesOn (c.loc L (cta L g)) ∨ f = issuesTo (c.loc L (cta L g)) ∨
        f = arriveOnTo (c.loc L (cta L g))) → ((X.tr g).take (k + 1)).countP f = 0 := by
      intro f hf
      refine hz f fun e => ?_
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intros <;> rename_i h <;>
        rcases hf with rfl | rfl | rfl | rfl <;>
        simp [okPoll, sourceWaitSuccess, arrivesOn, sourceArrive, issuesTo, arriveOnTo, h]
    simp only [polls, okPolls, arrs, arrivals, issues, arriveOns, pre]
    rw [hc0 _ (.inl rfl), hc0 _ (.inr (.inl rfl)), hc0 _ (.inr (.inr (.inl rfl))),
      hc0 _ (.inr (.inr (.inr rfl)))]
    cases c <;> (try (rename_i i; obtain ⟨i, hi⟩ := i)) <;>
      simp [FP, FA, FI, FO, snap, kvPos, ph, prog, cnt, dqDone, daDone, pollsOf, arrsOf, wb] <;>
      omega
  · intro i hi pc c hic
    obtain ⟨s', hs'⟩ := Thread.inl_le (R := roleCtl p L) hσ (Nat.le_of_lt_succ hi)
    rcases TraceStart.start_kind hp hX hg hic (fun f h => by cases h) ⟨s', hs'⟩ with
      ⟨_, _, _, _, _, _, h⟩ | ⟨_, _, h⟩ | ⟨_, h, -⟩ | h | h <;> cases h

/-- **The loader's ledger at every followed loader state** before an event of the trace. -/
theorem led_at (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X) {g k : Nat}
    (hg : g < L.threads) {b : Bool} {d : D}
    (hσ : Frame.stateAt (ctl p L) X g k = some (some (.inr ⟨.loader b, d⟩)))
    (hk : k < (X.tr g).length) : Led L X g k b (Won L X g) d := by
  refine Thread.lift (R := roleCtl p L) (i := .loader b)
    (fun d k => (∀ j < k, ∀ e, X.get (g, j) = some e → ∀ f, e.kind ≠ .ub f) →
      Led L X g k b (Won L X g) d) ?_ ?_ k d hk.le hσ ?_
  · intro k s e hs _ _ _
    exact led_entry hp hX hg hs
  · intro k d e d' hσ hP he hn hnub
    have hub := hnub k (by omega) e he
    have hled := hP fun j hj => hnub j (by omega)
    obtain ⟨t, ins, o, hat, hinv, hc, hf⟩ := fires hp hX he hub hσ
    have hEv := Loader.shape hp hinv hat hc hf
    rcases d with ⟨s, v, kk⟩
    exact step hp s v kk e d' hled he hEv hub
      (fun inst ld hk => won_iff hX he hk) hn
  · intro j hj e he
    exact not_last hX he (by omega)

end
end PTX.Kernels.TmlFa4Fwd.Proof.TraceLoader
