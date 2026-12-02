-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.TmlFa4Fwd.Proof.Ref.Trace
public import Kernels.TmlFa4Fwd.Proof.Lib.Static
public import Lemmas.V5.Kernel.Bound

public section

/-! # The termination bound of the thread machine (`Ref/Bound.lean`)

The two premises of `terminates_of_count` in the kernel's contract (`Iface.Contract.bound`,
`Iface.Contract.copies`):

* `copies`: every ordinary `cp.async` copy writes 16 bytes (`Lib/Static.actualCopyShape`);
* `bound`: every thread's counted events are at most a number fixed by the parameters
  (`V5.Frame.count_le` on the control machine `Thread.ctl`).

The rank of a control state (`rank`) is, for a startup state, `B + 1` plus the distance of its pc
to the end of the startup (the startup runs forward from pc 25 to pc 173, `succ_pc`); for a state
of the role of the thread's warp, the role's rank (`RoleRank`), which is at most `B` at the role's
first state and drops by the count of every event taken from a followed state. A stub state has
rank `0`; no followed thread is in one (`Thread.no_stub`). -/

namespace PTX.Kernels.TmlFa4Fwd.Proof.Thread
open PTX PTX.V5 PTX.Kernels.TmlFa4Fwd.Proof.Arith32

noncomputable section

variable {p : Params} {L : Launch} {m : Mem0} {X : Execution}

/-! ### Copies -/

/-- **`Contract.copies`**: every ordinary copy writes 16 bytes. -/
theorem copies (X : Execution) (hX : Consistent L kernel Assumptions.all m X) :
    ∀ i s, X.Copy i s → s.dst.size ≤ 2 ^ 32 := by
  intro i s h
  have := (actualCopyShape hX h).widthEq
  omega

/-! ### The startup's rank -/

/-- The startup sites a site may lead to (other than the hand-offs after the barrier). -/
@[expose] def nexts : Startup.Site → List Startup.Site
  | .sh 0 => [.sh 1]
  | .sh 1 => [.sh 2]
  | .sh _ => [.fence, .elect 0]
  | .elect j => [Startup.firstInit j, Startup.afterSite j, Startup.nonzeroSite j]
  | .init n => match Startup.initSucc n with
    | .elect j => [Startup.afterSite j, Startup.nonzeroSite j]
    | s => [s]
  | .fence => [.bar]
  | _ => []

/-- The site after an election block. -/
theorem afterBlock_site (d : Startup.D) (j : Fin 16) :
    (Startup.afterBlock d j).site = Startup.afterSite j ∨
      (Startup.afterBlock d j).site = Startup.nonzeroSite j := by
  unfold Startup.afterBlock; split <;> simp

/-- A startup successor is one of `nexts`, or the hand-off after the barrier. -/
theorem succ_nexts {g : Nat} {s s' : Startup.D} {e : Event}
    (h : Startup.succ L g s e = some (some s')) :
    s'.site ∈ nexts s.site ∨ (s.site = .bar) := by
  obtain ⟨site, x1, x2, x3⟩ := s
  cases site with
  | sh j =>
    simp only [Startup.succ] at h
    split at h <;> try cases h
    simp only [Startup.word32] at h
    split at h
    · left
      fin_cases j <;> simp only at h ⊢
      · cases h; simp [nexts]
      · cases h; simp [nexts]
      · split at h <;> cases h <;> simp [nexts]
    · cases h
  | elect j =>
    simp only [Startup.succ] at h
    split at h
    · left
      split at h <;> cases h
      · simp [nexts]
      · rcases afterBlock_site ⟨.elect j, x1, x2, x3⟩ j with h1 | h1 <;> simp [nexts, h1]
    · cases h
  | init n =>
    simp only [Startup.succ] at h
    left
    simp only [nexts]
    split at h
    · rename_i j hj
      cases h
      rw [hj]
      rcases afterBlock_site ⟨.init n, x1, x2, x3⟩ j with h1 | h1 <;> simp [h1]
    · rename_i s hs
      cases h
      split <;> simp_all
  | fence => simp only [Startup.succ] at h; cases h; simp [nexts]
  | bar => exact .inr rfl
  | enter r => simp [Startup.succ] at h

/-- The barrier's successor is a hand-off. -/
theorem enterOf_enter (d : Startup.D) : ∃ r, (Startup.enterOf d).site = .enter r := by
  unfold Startup.enterOf; split_ifs <;> exact ⟨_, rfl⟩

/-- Every site in `nexts` is later in the code. -/
theorem nexts_pc : ∀ (s s' : Startup.Site), s' ∈ nexts s → s.pc < s'.pc
  | .sh j, s', h => by fin_cases j <;> revert s' <;> decide
  | .elect j, s', h => by revert s' h; revert j; decide
  | .init n, s', h => by revert s' h; revert n; decide
  | .fence, s', h => by revert s' h; decide
  | .bar, _, h => by simp [nexts] at h
  | .enter _, _, h => by simp [nexts] at h

/-- The startup's sites move forward in the code. -/
theorem succ_pc {g : Nat} {s s' : Startup.D} {e : Event}
    (h : Startup.succ L g s e = some (some s')) (hs : ∀ r, s'.site ≠ .enter r) :
    s.site.pc < s'.site.pc := by
  rcases succ_nexts h with h1 | h1
  · exact nexts_pc _ _ h1
  · obtain ⟨site, x1, x2, x3⟩ := s
    simp only at h1
    subst h1
    simp only [Startup.succ] at h
    cases h
    obtain ⟨r, hr⟩ := enterOf_enter ⟨.bar, x1, x2, x3⟩
    exact (hs r hr).elim

/-- The startup's sites (other than the hand-offs) are at most pc 173. -/
theorem site_pc_le : ∀ s : Startup.Site, (∀ r, s ≠ .enter r) → s.pc ≤ 173
  | .sh j, h => by clear h; revert j; decide
  | .elect j, h => by clear h; revert j; decide
  | .init n, h => by clear h; revert n; decide
  | .fence, _ => by decide
  | .bar, _ => by decide
  | .enter r, h => (h r rfl).elim

/-! ### Role ranks and the thread rank -/

/-- **A rank of the role `i` of thread `g`** in execution `X`, bounded by `B` at the role's first
state: every event taken from a followed state of the role lowers it by the event's count. -/
@[expose] def RoleRank (p : Params) (L : Launch) (X : Execution) (g : Nat) (i : Role)
    (B : Nat) : Prop :=
  ∃ r : (roleCtl p L g i).D → Nat, r (roleCtl p L g i).init ≤ B ∧
    ∀ k d e d', Frame.stateAt (ctl p L) X g k = some (some (.inr ⟨i, d⟩)) →
      (roleCtl p L g i).inv d → X.get (g, k) = some e →
      (roleCtl p L g i).next d e = some (some d') →
      r d' + (if e.counts then 1 else 0) ≤ r d

/-- **The rank of a control state**: a startup state ranks above every role state (`B + 1` plus
the distance of its pc to pc 173), a role state at its role's rank `r`. -/
@[expose] def rank (p : Params) (L : Launch) (g B : Nat)
    (r : (i : Role) → (roleCtl p L g i).D → Nat) : (ctl p L g).D → Nat
  | .inl s => B + 1 + (173 - s.site.pc)
  | .inr ⟨i, d⟩ => r i d

/-- The role rank of the thread's warp, extended by `0` to the other roles. -/
@[expose] def extend {g : Nat} {i : Role} (r : (roleCtl p L g i).D → Nat) :
    (j : Role) → (roleCtl p L g j).D → Nat :=
  fun j d => if h : j = i then r (h ▸ d) else 0

theorem extend_self {g : Nat} {i : Role} (r : (roleCtl p L g i).D → Nat) (d : (roleCtl p L g i).D) :
    extend r i d = r d := by
  simp [extend]

/-! ### 32-bit words -/

/-- The low 32 bits of a word, as a number. -/
abbrev v32 (x : BitVec 64) : Nat := x.toNat % 2 ^ 32

theorem r32_toNat (x : BitVec 64) : (r32 x).toNat = v32 x := by
  simp only [v32, r32, truncBits, BitVec.toNat_ofNat]
  omega

theorem v32_r32 (x : BitVec 64) : v32 (r32 x) = v32 x := by
  simp only [v32, r32_toNat]; omega

theorem toSigned_small {x : BitVec 64} (h : v32 x < 2 ^ 31) : toSigned 32 x = v32 x := by
  simp only [toSigned]; split <;> simp_all

theorem v32_addi31 {x : BitVec 64} (h : v32 x + 31 < 2 ^ 32) : v32 (addi x 31) = v32 x + 31 := by
  simp only [v32, addi, r32, i32, truncBits, BitVec.toNat_ofNat, BitVec.toNat_add,
    BitVec.toNat_ofInt]
  norm_num
  simp only [v32] at h
  omega

theorem v32_ofNat {n : Nat} (h : n < 2 ^ 32) : v32 (BitVec.ofNat 64 n) = n := by
  simp only [v32, BitVec.toNat_ofNat]; omega

/-! ### The epilogue's rank -/

namespace EpiRank
open _root_.PTX.Kernels.TmlFa4Fwd.Proof.Epilogue

/-- The span of a loop scan's ranks: eight sites a round, at most `2 ^ 32` rounds. -/
abbrev Wd : Nat := 8 * 2 ^ 32 + 16

/-- The rank of a scan site within its round. -/
@[expose] def loc : Site → Nat
  | .word _ => 7 | .down _ => 6 | .up _ j => 5 - j.val | _ => 0

/-- The rounds a loop scan still has room for. -/
abbrev room (grp : BitVec 64) : Nat := 2 ^ 32 - v32 grp

/-- The rank of a scan site of scan `k`. -/
@[expose] def scanRank (k : Scan) (d : D) : Nat :=
  match k with
  | .loop2 => 4 + 8 * room d.grp + loc d.site
  | .second => 4 + Wd + loc d.site
  | .loop => 33 + Wd + 8 * room d.grp + loc d.site
  | .first => 33 + 2 * Wd + loc d.site

/-- **The epilogue's rank.** -/
@[expose] def rank (d : D) : Nat :=
  match d.site with
  | .exit _ => 0
  | .tiles true => 1 | .pre true => 2 | .vote true => 3
  | .word k | .down k | .up k _ | .total k => scanRank k d
  | .free 1 => 12 + Wd | .drain 1 => 13 + Wd | .free 0 => 14 + Wd | .drain 0 => 15 + Wd
  | .commit 1 => 16 + Wd | .store 1 b => 17 + Wd + (3 - b.val) | .ready 1 => 21 + Wd
  | .commit 0 => 22 + Wd | .store 0 b => 23 + Wd + (3 - b.val) | .ready 0 => 27 + Wd
  | .q1 => 28 + Wd | .q0 => 29 + Wd | .tiles false => 30 + Wd | .pre false => 31 + Wd
  | .vote false => 32 + Wd
  | .start => 41 + 2 * Wd

/-- Whether a site is a loop scan's. -/
@[expose] def isLoop : Site → Bool
  | .word k | .down k | .up k _ | .total k => k == .loop || k == .loop2
  | _ => false

/-- The invariant of the loop scans: the group's first request plus 31 is below the batch. -/
@[expose] def Inv (p : Params) (d : D) : Prop := isLoop d.site = true → v32 d.grp + 31 < p.batch

theorem batchOf_v32 {p : Params} (hb : p.batch < 2 ^ 22) (late : Bool) :
    v32 (batchOf p late) = p.batch := by
  cases late <;> simp only [batchOf, Bool.false_eq_true, ↓reduceIte, paramW] <;>
    [exact v32_ofNat (by omega); (rw [v32_r32]; exact v32_ofNat (by omega))]

/-- A loop head enters the loop only when the group plus 31 is below the batch. -/
theorem loopHead_spec {p : Params} {L : Launch} {g : Nat} (hb : p.batch < 2 ^ 22) {late : Bool}
    {d : D} {grp acc : BitVec 64} (hg : v32 grp < 2 ^ 22) :
    let d' := loopHead p L g late d grp acc
    ((d'.site = .word (loopOf late) ∨ d'.site = .down (loopOf late)) ∧
      v32 grp + 31 < p.batch ∧ d'.grp = grp) ∨ d'.site = .exit late ∨ d'.site = .vote late := by
  intro d'
  have hB := batchOf_v32 hb late
  have h31 : v32 (addi grp 31) = v32 grp + 31 := v32_addi31 (by omega)
  have hs1 : toSigned 32 (r32 (addi grp 31)) = v32 grp + 31 := by
    rw [toSigned_small (by rw [v32_r32]; omega), v32_r32, h31]; push_cast; rfl
  have hs2 : toSigned 32 (r32 (batchOf p late)) = p.batch := by
    rw [toSigned_small (by rw [v32_r32]; omega), v32_r32, hB]
  have hc : scmp .ge .s (addi grp 31) (batchOf p late) = decide (p.batch ≤ v32 grp + 31) := by
    simp only [scmp, PTX.compare]
    rw [hs1, hs2]
    simp only [ge_iff_le, decide_eq_decide]
    omega
  simp only [d', loopHead, hc]
  by_cases h1 : p.batch ≤ v32 grp + 31
  · simp only [h1, decide_true, ↓reduceIte, scanExit]
    split_ifs <;> simp
  · simp only [h1, decide_false, Bool.false_eq_true, ↓reduceIte]
    split_ifs <;> simp <;> omega

theorem v32_min {p : Params} (hb : p.batch < 2 ^ 22) {late : Bool} {grp : BitVec 64}
    (hg : v32 grp + 31 < p.batch) : v32 (min32 (addi grp 31) (batchOf p late)) = v32 grp + 31 := by
  have hB := batchOf_v32 hb late
  have h31 : v32 (addi grp 31) = v32 grp + 31 := v32_addi31 (by omega)
  have hs1 : toSigned 32 (r32 (addi grp 31)) = v32 grp + 31 := by
    rw [toSigned_small (by rw [v32_r32]; omega), v32_r32, h31]; push_cast; rfl
  have hs2 : toSigned 32 (r32 (batchOf p late)) = p.batch := by
    rw [toSigned_small (by rw [v32_r32]; omega), v32_r32, hB]
  have hc : PTX.compare .lt .s 32 (r32 (addi grp 31)) (r32 (batchOf p late)) = true := by
    simp only [PTX.compare]; rw [hs1, hs2]; simp only [decide_eq_true_eq]; omega
  simp only [min32] at hc ⊢
  rw [ite_eq_left_iff.mpr (fun h => absurd hc h), v32_r32, h31]

/-- After a round's total: the next round of the loop scan, with the group advanced by 31 (from
0 after the first round), or the scan's end. -/
theorem afterTotal_spec {p : Params} {L : Launch} {g : Nat} (hb : p.batch < 2 ^ 22) {k : Scan}
    {d : D} {x : BitVec 64} (hI : k = .loop ∨ k = .loop2 → v32 d.grp + 31 < p.batch) :
    let d' := afterTotal p L g k d x
    ((d'.site = .word (loopOf k.late) ∨ d'.site = .down (loopOf k.late)) ∧
      v32 d'.grp + 31 < p.batch ∧
      v32 d'.grp = (if k = .loop ∨ k = .loop2 then v32 d.grp + 31 else 0)) ∨
      d'.site = .exit k.late ∨ d'.site = .vote k.late := by
  intro d'
  have h0 : v32 (i32 0) = 0 := by decide
  cases k with
  | first | second =>
    simp only [d', afterTotal]
    by_cases hc : scmp .gt .s (mul32 x (headsW p)) (ctaW L g) = true
    · simp only [hc, ↓reduceIte]; simp only [scanExit]; split_ifs <;> simp [Scan.late]
    · simp only [hc, Bool.false_eq_true, ↓reduceIte]
      rcases loopHead_spec (L := L) (g := g) hb (late := Scan.late _)
        (d := { d with tot := x }) (acc := mul32 x (headsW p)) (grp := i32 0) (by omega) with
        ⟨hs, hl, hg⟩ | h
      · left; refine ⟨hs, by rw [hg]; exact hl, by rw [hg]; simpa using h0⟩
      · right; exact h
  | loop =>
    have hI' := hI (by simp)
    have hm := v32_min hb (late := Scan.late .loop) hI'
    simp only [d', afterTotal]
    by_cases hc : scmp .le .s (mad32 x (headsW p) d.acc) (ctaW L g) = true
    · simp only [hc, ↓reduceIte]
      rcases loopHead_spec (L := L) (g := g) hb (late := Scan.late .loop)
        (d := { d with tot := x }) (acc := mad32 x (headsW p) d.acc)
        (grp := min32 (addi d.grp 31) (batchOf p (Scan.late .loop))) (by omega) with
        ⟨hs, hl, hg⟩ | h
      · left; refine ⟨hs, by rw [hg]; exact hl, by rw [hg, hm]; simp⟩
      · right; exact h
    · simp only [hc, Bool.false_eq_true, ↓reduceIte]
      simp only [scanExit]; split_ifs <;> simp [Scan.late]
  | loop2 =>
    have hI' := hI (by simp)
    have hm := v32_min hb (late := Scan.late .loop2) hI'
    simp only [d', afterTotal]
    by_cases hc : scmp .le .s (mad32 x (headsW p) d.acc) (ctaW L g) = true
    · simp only [hc, ↓reduceIte]
      rcases loopHead_spec (L := L) (g := g) hb (late := Scan.late .loop2)
        (d := { d with tot := x }) (acc := mad32 x (headsW p) d.acc)
        (grp := min32 (addi d.grp 31) (batchOf p (Scan.late .loop2))) (by omega) with
        ⟨hs, hl, hg⟩ | h
      · left; refine ⟨hs, by rw [hg]; exact hl, by rw [hg, hm]; simp⟩
      · right; exact h
    · simp only [hc, Bool.false_eq_true, ↓reduceIte]
      simp only [scanExit]; split_ifs <;> simp [Scan.late]


theorem counts_wait {e : Event} {m : Loc} {par : Nat} {ok acq : Bool} {sc : MbarScope}
    (h : e.kind = .wait m par ok acq sc) : e.counts = ok := by
  obtain ⟨pc, k⟩ := e
  simp only at h
  subst h
  cases ok <;> rfl

theorem counts_le (e : Event) : (if e.counts then 1 else 0) ≤ 1 := by split <;> omega

set_option hygiene false in
/-- Close a step of the epilogue whose successors are straight-line sites. -/
local macro "epi_close" : tactic => `(tactic| (
  simp only [hs] at hn;
  repeat' (first | (simp only [word32] at hn) | split at hn | (cases hn; done));
  all_goals first
    | (cases hn; done)
    | (cases hn; simp only [Inv, isLoop, rank, hs, scanRank, loc, storeNext] at hI ⊢;
        refine ⟨by simp, ?_⟩; (try rw [counts_wait ‹_›]); (try simp only [Wd]);
        split <;> first | omega | simp_all)))

/-- **Every step of the epilogue keeps the invariant and lowers the rank by its count.** -/
theorem step {p : Params} {L : Launch} {g : Nat} (hb : p.batch < 2 ^ 22) {d d' : D} {e : Event}
    (hI : Inv p d) (hn : succ p L g d e = some (some d')) :
    Inv p d' ∧ rank d' + (if e.counts then 1 else 0) ≤ rank d := by
  have hc := counts_le e
  unfold succ at hn
  cases hs : d.site with
  | start =>
    simp only [hs] at hn
    split_ifs at hn <;> cases hn <;> simp [rank, Inv, isLoop, scanRank, loc, hs] <;> omega
  | word k | down k | up k j =>
    simp only [hs] at hn
    repeat' (first | (simp only [word32] at hn) | split at hn | (cases hn; done))
    all_goals first
      | (cases hn; done)
      | (cases hn; simp only [Inv, isLoop, hs] at hI ⊢; cases k <;>
          simp_all [rank, scanRank, loc] <;> omega)
  | total k =>
    simp only [hs] at hn
    repeat' (first | (simp only [word32] at hn) | split at hn | (cases hn; done))
    cases hn
    have hI' : k = .loop ∨ k = .loop2 → v32 d.grp + 31 < p.batch := by
      intro hk; apply hI; rcases hk with rfl | rfl <;> simp [isLoop, hs]
    rcases afterTotal_spec (L := L) (g := g) (x := _) hb hI' with ⟨hs', hl, hg⟩ | hs' | hs'
    · refine ⟨fun _ => hl, ?_⟩
      have hr : room d.grp ≥ 1 := by simp only [room, v32]; omega
      rcases hs' with hs' | hs' <;> cases k <;>
        simp_all [rank, scanRank, loc, loopOf, Scan.late, room, Wd] <;> omega
    · refine ⟨by simp [Inv, isLoop, hs'], ?_⟩
      cases k <;> simp_all [rank, scanRank, loc, Scan.late, Wd] <;> omega
    · refine ⟨by simp [Inv, isLoop, hs'], ?_⟩
      cases k <;> simp_all [rank, scanRank, loc, Scan.late, Wd] <;> omega
  | tiles late =>
    simp only [hs] at hn
    repeat' (first | split at hn | (cases hn; done))
    · cases hn
      refine ⟨by simp [Inv, isLoop], ?_⟩
      simp_all [rank]
    · rename_i hl
      cases late
      · rcases h0 : afterTiles p L g d _ with _ | d0
        · rw [h0] at hn; cases hn
        rw [h0] at hn
        simp only [Option.map_some, Option.some.injEq] at hn
        subst hn
        have hsite : d0.site = .q0 ∨ d0.site = .exit false := by
          revert h0; simp only [afterTiles]; split_ifs <;> simp <;> rintro rfl <;> simp
        rcases hsite with h1 | h1 <;>
          (refine ⟨by simp [Inv, isLoop, h1], ?_⟩; simp only [rank, h1, hs, Wd]; omega)
      · simp at hl
  | vote late | pre late => cases late <;> epi_close
  | ready st | commit st | drain st | free st => fin_cases st <;> epi_close
  | store st b => fin_cases st <;> fin_cases b <;> epi_close
  | q0 | q1 | exit _ => epi_close

/-- **The epilogue's role rank.** -/
theorem roleRank (hp : Pre p L m) (g : Nat) :
    RoleRank p L X g .epilogue (41 + 2 * Wd) := by
  have hb : p.batch < 2 ^ 22 := by have := hp.shape; omega
  have hinv := lift (p := p) (X := X) (R := roleCtl p L) (g := g) (i := .epilogue)
    (fun d _ => Inv p d) (fun _ _ _ _ _ _ => by simp [Inv, isLoop])
    (fun _ d _ d' _ hI _ hn => (step hb hI hn).1)
  refine ⟨rank, le_refl _, fun k d e d' hσ _ he hn => ?_⟩
  have hk : k ≤ (X.tr g).length := (List.getElem?_eq_some_iff.mp he).1.le
  exact (step hb (hinv k d hk hσ) hn).2

end EpiRank

/-- **The counted events of a thread** are at most `B + 151` when its role has a rank bounded
by `B`. -/
theorem count_le_of_rank (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (ht : Frame.Tracked (ctl p L) X) {g B : Nat} (hg : g < L.threads)
    (hR : RoleRank p L X g (Role.ofWarp (warp L g)) B) :
    (X.tr g).countP Event.counts ≤ B + 151 := by
  obtain ⟨r, hr0, hrs⟩ := hR
  have h := Frame.count_le (ctlSound hp) hX hg ht (rank p L g B (extend r)) (fun _ => false) 0
    (fun k d d' e he hσ hinv hn => by
      have he' : X.get (g, k) = some e := he
      simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      rcases d with s | ⟨i, d⟩
      · rcases d' with s' | ⟨j, d'⟩
        · obtain ⟨hn', hx⟩ := br_next_inl_inl (R := roleCtl p L) hn
          have hs' : ∀ r, s'.site ≠ .enter r := by
            intro r hr
            simp [exit, hr] at hx
          have hlt := succ_pc hn' hs'
          have hle := site_pc_le _ hs'
          simp only [rank]
          split <;> omega
        · obtain ⟨s', hn', hx, hd⟩ := br_next_inl_inr (R := roleCtl p L) hn
          have hσ' : Frame.stateAt (ctl p L) X g (k + 1) = some (some (.inr ⟨j, d'⟩)) := by
            rw [Frame.stateAt_succ he', hσ]; exact hn
          have hj := no_stub hp hX hg hσ'
          subst hj
          cases eq_of_heq hd
          simp only [rank, extend_self]
          split <;> omega
      · rcases d' with s' | ⟨j, d'⟩
        · exact (br_next_inr_inl (R := roleCtl p L) hn).elim
        obtain ⟨hij, hn'⟩ := br_next_inr_some (R := roleCtl p L) hn
        subst hij
        have hi := no_stub hp hX hg hσ
        subst hi
        simp only [rank, extend_self]
        exact hrs k d e d' hσ hinv he' hn')
  have h0 : rank p L g B (extend r) (ctl p L g).init = B + 1 + 148 := rfl
  omega

/-- **`Contract.bound` from the roles' ranks**: when the control machine follows every consistent
execution (`ht`, WP1's tracking) and the role of every thread's warp has a rank bounded by one
`B` in every consistent execution (`hR`), every thread's counted events are at most `B + 151`. -/
theorem bound_of_ranks (hp : Pre p L m) (B : Nat)
    (ht : ∀ X, Consistent L kernel Assumptions.all m X → Frame.Tracked (ctl p L) X)
    (hR : ∀ X, Consistent L kernel Assumptions.all m X → ∀ g < L.threads,
      RoleRank p L X g (Role.ofWarp (warp L g)) B) :
    ∃ n, ∀ X, Consistent L kernel Assumptions.all m X → ∀ g < L.threads,
      (X.tr g).countP Event.counts ≤ n :=
  ⟨B + 151, fun X hX g hg => count_le_of_rank hp hX (ht X hX) hg (hR X hX g hg)⟩

/-- A role rank bounded by `B` is bounded by any `B' ≥ B`. -/
theorem RoleRank.mono {g B B' : Nat} {i : Role} {X : Execution} (h : RoleRank p L X g i B)
    (hB : B ≤ B') : RoleRank p L X g i B' := by
  obtain ⟨r, h0, hs⟩ := h
  exact ⟨r, h0.trans hB, hs⟩

/-- **`Contract.bound` from the ranks of the four roles other than the output warp**, whose rank
is `EpiRank.roleRank`. Each premise is a role rank, bounded by one `B` for every consistent
execution, of the threads of the role's warps (`Role.ofWarp`). -/
theorem bound (hp : Pre p L m) (B : Nat)
    (ht : ∀ X, Consistent L kernel Assumptions.all m X → Frame.Tracked (ctl p L) X)
    (hsoft : ∀ X, Consistent L kernel Assumptions.all m X → ∀ g < L.threads, warp L g < 8 →
      RoleRank p L X g .softmax B)
    (hcorr : ∀ X, Consistent L kernel Assumptions.all m X → ∀ g < L.threads, 8 ≤ warp L g →
      warp L g < 12 → RoleRank p L X g .correction B)
    (hmma : ∀ X, Consistent L kernel Assumptions.all m X → ∀ g < L.threads, warp L g = 12 →
      RoleRank p L X g .mma B)
    (hld : ∀ X, Consistent L kernel Assumptions.all m X → ∀ g < L.threads, ∀ b : Bool,
      warp L g = (if b then 15 else 14) → RoleRank p L X g (.loader b) B) :
    ∃ n, ∀ X, Consistent L kernel Assumptions.all m X → ∀ g < L.threads,
      (X.tr g).countP Event.counts ≤ n := by
  refine bound_of_ranks hp (max B (41 + 2 * EpiRank.Wd)) ht fun X hX g hg => ?_
  have hw : warp L g < 16 := by
    simp only [warp, hp.block]; omega
  have hB : B ≤ max B (41 + 2 * EpiRank.Wd) := le_max_left _ _
  unfold Role.ofWarp
  split_ifs with h1 h2 h3 h4 h5 h6
  · exact (hsoft X hX g hg h1).mono hB
  · exact (hcorr X hX g hg (by omega) h2).mono hB
  · exact (hmma X hX g hg h3).mono hB
  · exact (EpiRank.roleRank hp g).mono (le_max_right _ _)
  · exact (hld X hX g hg false h5).mono hB
  · exact (hld X hX g hg true h6).mono hB
  · omega

end
end PTX.Kernels.TmlFa4Fwd.Proof.Thread
