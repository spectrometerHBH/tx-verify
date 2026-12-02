-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.Fp16Gemm8192.Proof.Contracts
public import Kernels.Fp16Gemm8192.Proof.Protocol.ClcRing.Ring
public import Kernels.Fp16Gemm8192.Proof.Ref.CodeInst
public import Kernels.Fp16Gemm8192.Proof.Ref.Machine
public import Kernels.Fp16Gemm8192.Proof.Ref.Scheduler
public import Kernels.Fp16Gemm8192.Proof.Rings
public import Lemmas.V5.Frame
import Kernels.Fp16Gemm8192.Proof.Cert.Shard1
import Kernels.Fp16Gemm8192.Proof.Cert.Shard2
import Kernels.Fp16Gemm8192.Proof.Cert.Shard3
import Kernels.Fp16Gemm8192.Proof.Cert.Shard4
import Kernels.Fp16Gemm8192.Proof.Ref.MmaCounts
import Kernels.Fp16Gemm8192.Proof.Ref.PrologueTrace
import Kernels.Fp16Gemm8192.Proof.Ref.SchedulerV5
import Kernels.Fp16Gemm8192.Proof.Support
import Lemmas.Hw.Isa.Tmpl

public section

/-! ## ConsumerAcc -/
namespace PTX.Kernels.Fp16Gemm8192.Proof
open PTX PTX.Proof PTX.V5 PTX.V5.Core PTX.V5.Domain
noncomputable section
namespace Consumer
variable {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat}
/-- Accumulator `j`'s full barrier in thread `g`'s CTA. -/
abbrev accFull (L : Launch) (g j : Nat) : Loc := Bar.loc L (g / L.block) ⟨.acc, j, true⟩

/-- Accumulator `j`'s empty barrier in the leader CTA of thread `g`'s cluster. -/
abbrev accEmpty (L : Launch) (g j : Nat) : Loc := Bar.loc L (2 * (g / L.block / 2)) ⟨.acc, j, false⟩

/-- Thread `g`'s accumulator: its warp group. -/
abbrev accIdx (L : Launch) (g : Nat) : Nat := tidOf L g / 32 / 4

/-- Thread `g`'s warp group is below three. -/
theorem group_lt (hpre : Pre P L mem0) : tidOf L g / 32 / 4 < 3 := by
  have := hpre.block
  have := Nat.mod_lt g (show 0 < L.block by omega)
  unfold tidOf
  omega

/-- The sites whose instruction uses an mbarrier object. -/
@[expose]
def Site.object : Site → Bool
  | .clcWait | .accWait | .ack | .accArrive => true
  | _ => false

private theorem cons_notObj_all : ∀ s : Site,
    s.object = false →
      (kernel.code[Ref.refPcs.consPc s]?).all (fun ins => !objectOp ins.op) = true := by
  decide +kernel

/-- Every other site's instruction uses no mbarrier object. -/
theorem code_object (s : Site) (hs : s.object = false) {ins : Instr}
    (hc : kernel.code[s.pc]? = some ins) : objectOp ins.op = false := by
  have hall := cons_notObj_all s hs
  change kernel.code[Ref.refPcs.consPc s]? = some ins at hc
  simpa [hc] using hall

/-- Whether the thread is inside a tile: from the first load to the last commit. -/
@[expose]
def inTile (d : D) : Nat := match d.site with
  | .load _ | .loadWait _ | .accArrive | .drain _ | .barA _ | .store _ _ _ | .barB _
  | .fence _ | .tma _ | .commit _ => 1
  | _ => 0

/-- Whether the thread is still in the task loop. -/
@[expose]
def Site.looping : Site → Bool
  | .finalDrain | .exitArrive | .exitWait | .relinquish | .ldBase | .dealloc | .exit => false
  | _ => true

/-- The accumulator poll names the thread's full barrier and polls with the phase `ap`. -/
theorem accWait_event (hpre : Pre P L mem0) {d : D} {t : TState} {ins : Instr} {e : Event}
    {o : Option TState} (hs : d.site = .accWait) (hi : Inv d) (h : AtD L g d t)
    (hc : kernel.code[d.site.pc]? = some ins)
    (hf : Fires d.site.pc (eventTmpl Prod L g t ins.op) e o) :
    ∃ ok acq sc, e = ⟨d.site.pc, .wait (accFull L g (accIdx L g)) d.ap ok acq sc⟩ := by
  have hbase := hpre.sharedRange
  unfold sharedBytes at hbase
  have hal := hpre.sharedAlignment
  have hblk := hpre.block
  have hw := group_lt (g := g) hpre
  obtain ⟨site, mm, n, m', n', cp, ap, resp, x, acc, base⟩ := d
  simp only at hs hi h hc hf ⊢
  subst hs
  obtain rfl := Option.some.inj (hc.symm.trans Cert.Shard4.code_mbarWait_22)
  have hap : ap < 2 := hi.ap
  have hba : t.regs 157 =
      some (PTX.V5.Core.b32 (L.sharedBase + 8 * (tidOf L g / 32 / 4) + 72)) := by
    have hreg : rAccWaitAddr = 157 := by decide +kernel
    rw [← hreg]; exact h.2.2.2.2.2.1.2.2.2.1
  have hm := mbarLoc_b32 (L := L) (g := g) (r := 157)
    (a := L.sharedBase + 8 * (tidOf L g / 32 / 4) + 72) hba (by omega) (by omega)
  have hp : t.regs 890 = some (PTX.V5.Core.b32 ap) := by
    have hreg : rAp = 890 := by decide +kernel
    rw [← hreg]; exact h.2.2.2.2.2.2.1.2.2.2.1
  obtain ⟨ok, acq, sc, he, -⟩ := fires_wait_at hm
    (show readBits L g t 32 (.reg 890) = .ok (truncBits 32 (BitVec.ofNat 64 ap)) by
      simp [readBits, readReg, hp, PTX.V5.Core.b32, bind, Except.bind, pure, Except.pure]) hf
  have hpar : (truncBits 32 (BitVec.ofNat 64 ap)).toNat % 2 = ap := by
    rcases (by omega : ap = 0 ∨ ap = 1) with rfl | rfl <;> decide
  have hl : (⟨.shared, g / L.block, L.sharedBase + 8 * (tidOf L g / 32 / 4) + 72⟩ : Loc) =
      accFull L g (accIdx L g) := by
    simp only [Bar.loc, Bar.off, Loc.mk.injEq, true_and, accIdx]; omega
  exact ⟨ok, acq, sc, by rw [he, hpar, hl]⟩

/-- The accumulator arrival names the leader CTA's empty barrier of the thread's accumulator. -/
theorem accArrive_event (hpre : Pre P L mem0) (hg : g < L.threads) {d : D} {t : TState}
    {ins : Instr} {e : Event} {o : Option TState} (hs : d.site = .accArrive)
    (h : AtD L g d t) (hc : kernel.code[d.site.pc]? = some ins)
    (hf : Fires d.site.pc (eventTmpl Prod L g t ins.op) e o) :
    ∃ rel sc, e = ⟨d.site.pc, .arrive (accEmpty L g (accIdx L g)) 0 1 rel sc⟩ := by
  have hbase := hpre.sharedRange
  unfold sharedBytes at hbase
  have hal := hpre.sharedAlignment
  have hblk := hpre.block
  have hcta := cta_lt hpre hg
  have hw := group_lt (g := g) hpre
  obtain ⟨site, mm, n, m', n', cp, ap, resp, x, acc, base⟩ := d
  simp only at hs h hc hf ⊢
  subst hs
  obtain rfl := Option.some.inj (hc.symm.trans Cert.Shard4.code_mbarArrive_13)
  have hba : t.regs 433 = some (.ptr 32 false (.shared (g / L.block) (2 * ((g / L.block) / 2)))
      (BitVec.ofNat 64 (L.sharedBase + 8 * (tidOf L g / 32 / 4) + 88))) := by
    have hreg : rAccArrAddr = 433 := by decide +kernel
    rw [← hreg]; exact h.2.2.2.2.2.2.2.2.2.1
  have hm := mbarClusterLoc_ptr (base := 433) (cta := 2 * (g / L.block / 2))
    (a := L.sharedBase + 8 * (tidOf L g / 32 / 4) + 88) hba hg
    (by rw [hpre.grid] at hcta ⊢; omega)
    (by simp only [clusterOfCta_eq hpre]; omega) (by omega) (by omega)
  obtain ⟨rel, sc, he, -⟩ := fires_arrive_at (cluster := true) (by simpa using hm)
    (show readBits L g t 32 (.imm 0) = .ok 0 by rfl)
    (show readBits L g t 32 (.imm 1) = .ok 1 by rfl) hf
  have hl : (⟨.shared, 2 * (g / L.block / 2), L.sharedBase + 8 * (tidOf L g / 32 / 4) + 88⟩ :
      Loc) = accEmpty L g (accIdx L g) := by
    simp only [Bar.loc, Bar.off, Loc.mk.injEq, true_and, accIdx]; omega
  exact ⟨rel, sc, by rw [he, hl]; rfl⟩

/-- The CLC poll names the thread's CTA's CLC response barrier, with the parity of `cp`. -/
theorem clcWait_event (hpre : Pre P L mem0) {d : D} {t : TState} {ins : Instr} {e : Event}
    {o : Option TState} (hs : d.site = .clcWait) (h : AtD L g d t)
    (hc : kernel.code[d.site.pc]? = some ins)
    (hf : Fires d.site.pc (eventTmpl Prod L g t ins.op) e o) :
    ∃ p ok acq sc, p % 2 = d.cp % 2 ∧
      e = ⟨d.site.pc, .wait ⟨.shared, g / L.block, L.sharedBase + 104⟩ p ok acq sc⟩ := by
  obtain ⟨site, mm, n, m', n', cp, ap, resp, x, acc, base⟩ := d
  simp only at hs h hc hf ⊢
  subst hs
  obtain rfl := Option.some.inj (hc.symm.trans Cert.Shard4.code_mbarWait_21)
  have hb : t.regs 140 = some (PTX.V5.Core.b32 (L.sharedBase + 104)) := by
    have hreg : rClcWaitAddr = 140 := by decide +kernel
    rw [← hreg]; exact h.2.2.2.2.2.2.2.1
  have hp : t.regs 889 = some (PTX.V5.Core.b32 cp) := by
    have hreg : rCp = 889 := by decide +kernel
    rw [← hreg]; exact h.2.2.2.2.2.2.1.2.2.1
  obtain ⟨ok, acq, sc, he⟩ := clcWait_fire hpre hb hp hf
  rw [clcResp_loc] at he
  refine ⟨_, ok, acq, sc, ?_, he⟩
  rw [Nat.mod_mod, truncBits_parity]

/-- The consumer thread polls at its CLC poll and at its accumulator poll (its full barrier, with
the phase `ap`). -/
theorem wait_site (hpre : Pre P L mem0) {d : D} {t : TState} {ins : Instr} {e : Event}
    {o : Option TState} (hi : Inv d) (h : AtD L g d t)
    (hc : kernel.code[d.site.pc]? = some ins)
    (hf : Fires d.site.pc (eventTmpl Prod L g t ins.op) e o)
    {m : Loc} {p : Nat} {ok acq : Bool} {sc : MbarScope} (hk : e.kind = .wait m p ok acq sc) :
    (d.site = .accWait ∧ m = accFull L g (accIdx L g) ∧ p = d.ap) ∨
    (d.site = .clcWait ∧ m.addr = L.sharedBase + 104 ∧ p % 2 = d.cp % 2) := by
  obtain ⟨site, mm, n, m', n', cp, ap, resp, x, acc, base⟩ := d
  cases hs : site.object
  · exact (notObject_of_op (code_object site hs hc) hf (by rw [hk]; trivial)).elim
  cases site <;> simp only [Site.object, Bool.false_eq_true] at hs
  · -- the CLC poll
    obtain ⟨p', ok', acq', sc', hp', he⟩ := clcWait_event hpre rfl h hc hf
    rw [he] at hk; simp only [Kind.wait.injEq] at hk
    obtain ⟨rfl, rfl, -⟩ := hk
    exact .inr ⟨rfl, rfl, hp'⟩
  · -- the acknowledgement arrives
    obtain rfl := Option.some.inj (hc.symm.trans Cert.Shard4.code_mbarArrive_12)
    have hclass := fires_eventClass hf
    rw [hk] at hclass
    cases hclass
  · -- the accumulator poll
    obtain ⟨ok', acq', sc', he⟩ := accWait_event hpre rfl hi h hc hf
    rw [he] at hk; simp only [Kind.wait.injEq] at hk
    obtain ⟨rfl, rfl, -⟩ := hk
    exact .inl ⟨rfl, rfl, rfl⟩
  · -- the accumulator arrival
    obtain rfl := Option.some.inj (hc.symm.trans Cert.Shard4.code_mbarArrive_13)
    have hclass := fires_eventClass hf
    rw [hk] at hclass
    cases hclass

/-- The consumer thread arrives at its acknowledgement and at its accumulator arrival (the
leader CTA's empty barrier of its accumulator). -/
theorem arrive_site (hpre : Pre P L mem0) (hg : g < L.threads) {d : D} {t : TState} {ins : Instr}
    {e : Event} {o : Option TState} (h : AtD L g d t)
    (hc : kernel.code[d.site.pc]? = some ins)
    (hf : Fires d.site.pc (eventTmpl Prod L g t ins.op) e o)
    {m : Loc} {tx c : Nat} {rel : Bool} {sc : MbarScope} (hk : e.kind = .arrive m tx c rel sc) :
    (d.site = .accArrive ∧ m = accEmpty L g (accIdx L g)) ∨
    (d.site = .ack ∧ m.addr = L.sharedBase + 128) := by
  have hbase := hpre.sharedRange
  unfold sharedBytes at hbase
  have hal := hpre.sharedAlignment
  have hblk := hpre.block
  have hcta := cta_lt hpre hg
  obtain ⟨site, mm, n, m', n', cp, ap, resp, x, acc, base⟩ := d
  cases hs : site.object
  · exact (notObject_of_op (code_object site hs hc) hf (by rw [hk]; trivial)).elim
  cases site <;> simp only [Site.object, Bool.false_eq_true] at hs
  · obtain rfl := Option.some.inj (hc.symm.trans Cert.Shard4.code_mbarWait_21)
    have hclass := fires_eventClass hf
    rw [hk] at hclass
    cases hclass
  · -- the acknowledgement
    obtain rfl := Option.some.inj (hc.symm.trans Cert.Shard4.code_mbarArrive_12)
    have hba : t.regs 149 = some (.ptr 32 false (.shared (g / L.block) (2 * ((g / L.block) / 2)))
        (BitVec.ofNat 64 (L.sharedBase + 128))) := by
      have hreg : rAckAddr = 149 := by decide +kernel
      rw [← hreg]; exact h.2.2.2.2.2.2.2.2.1
    have hm := mbarClusterLoc_ptr (base := 149) (cta := 2 * (g / L.block / 2))
      (a := L.sharedBase + 128) hba hg
      (by rw [hpre.grid] at hcta ⊢; omega)
      (by simp only [clusterOfCta_eq hpre]; omega) (by omega) (by omega)
    obtain ⟨_, _, he, -⟩ := fires_arrive_next (cluster := true) (by simpa using hm)
      (show readBits L g t 32 (.imm 0) = .ok 0 by rfl)
      (show readBits L g t 32 (.imm 1) = .ok 1 by rfl) hf
    rw [he] at hk
    exact .inr ⟨rfl, by cases hk; rfl⟩
  · obtain rfl := Option.some.inj (hc.symm.trans Cert.Shard4.code_mbarWait_22)
    have hclass := fires_eventClass hf
    rw [hk] at hclass
    cases hclass
  · -- the accumulator arrival
    obtain ⟨rel', sc', he⟩ := accArrive_event hpre hg rfl h hc hf
    rw [he] at hk; simp only [Kind.arrive.injEq] at hk
    exact .inl ⟨rfl, hk.1.symm⟩

/-- Off the start, the accumulator poll and arrival and the commits, a step keeps the phase,
the held accumulator and being inside a tile, and does not re-enter the task loop. -/
theorem next_frame {c c' : D} {e : Event} (hs : c.site ≠ .setMaxReg) (hs' : c.site ≠ .accWait)
    (hs'' : c.site ≠ .accArrive) (hs''' : ∀ k, c.site ≠ .commit k)
    (hn : next L g c e = some (some c')) :
    c'.ap = c.ap ∧ holds c' = holds c ∧ inTile c' = inTile c ∧ c'.site ≠ .setMaxReg ∧
      (c'.site.looping = true → c.site.looping = true) := by
  obtain ⟨site, m, n, m', n', cp, ap, resp, x, acc, base⟩ := c
  simp only at hs hs' hs'' hs'''
  cases site
  all_goals (try exact absurd rfl hs)
  all_goals (try exact absurd rfl hs')
  all_goals (try exact absurd rfl hs'')
  all_goals (try exact absurd rfl (hs''' _))
  all_goals simp only [next] at hn
  all_goals repeat' (first | split_ifs at hn | split at hn)
  all_goals (try simp only [Option.some.injEq, reduceCtorEq] at hn)
  all_goals (try (simp only [Option.map_eq_some_iff, Option.some.injEq] at hn; obtain ⟨_, -, rfl⟩ :=
    hn))
  all_goals (try subst hn)
  all_goals simp [holds, inTile, Site.looping]

/-- The accumulator counts of a consumer's run: the successful polls of each full barrier are
the arrivals on the matching empty barrier plus the held accumulator; while it loops, the
successful polls of its own full barrier have the parity of its phase and of being inside a
tile; and it starts with phase 0. -/
@[expose]
def ConsRel (L : Launch) (g : Nat) (c : D) (es : List Event) : Prop :=
  (∀ j, j < 2 → okPolls (accFull L g j) es =
      arrivals (accEmpty L g j) es + (if j = accIdx L g then holds c else 0)) ∧
  (accIdx L g < 2 → c.site.looping = true →
    okPolls (accFull L g (accIdx L g)) es % 2 = (c.ap + inTile c) % 2) ∧
  (c.site = .setMaxReg → c.ap = 0)

/-- One step of a consumer's run keeps the accumulator counts. -/
theorem consRel_step (hpre : Pre P L mem0) (hg : g < L.threads) {c c' : D} {pre : List Event}
    {e : Event} {t : TState} {ins : Instr} {o : Option TState} (hq : ConsRel L g c pre)
    (hi : Inv c) (h : AtD L g c t) (hc : kernel.code[c.site.pc]? = some ins)
    (hf : Fires c.site.pc (eventTmpl Prod L g t ins.op) e o)
    (hn : next L g c e = some (some c')) : ConsRel L g c' (pre ++ [e]) := by
  obtain ⟨hA, hB, hS⟩ := hq
  have hap : c.ap < 2 := hi.ap
  have hP : ∀ j, j < 2 → okPoll (accFull L g j) e = true → c.site = .accWait ∧ j = accIdx L g := by
    intro j hj hok
    obtain ⟨p, acq, sc, hk⟩ := okPoll_wait_form hok
    rcases wait_site hpre hi h hc hf hk with ⟨h1, hl, -⟩ | ⟨-, hl, -⟩
    · exact ⟨h1, by have := congrArg Loc.addr hl; simp only [Bar.loc, Bar.off] at this; omega⟩
    · simp only [Bar.loc, Bar.off] at hl; omega
  have hR : ∀ j, j < 2 → arrivesOn (accEmpty L g j) e = true →
      c.site = .accArrive ∧ j = accIdx L g := by
    intro j hj har
    obtain ⟨tx, n, rel, sc, hk⟩ := arrivesOn_form har
    rcases arrive_site hpre hg h hc hf hk with ⟨h1, hl⟩ | ⟨-, hl⟩
    · exact ⟨h1, by have := congrArg Loc.addr hl; simp only [Bar.loc, Bar.off] at this; omega⟩
    · simp only [Bar.loc, Bar.off] at hl; omega
  have hP0 : c.site ≠ .accWait → ∀ j, j < 2 → okPoll (accFull L g j) e = false :=
    fun hs j hj => Bool.eq_false_iff.mpr fun h' => hs (hP j hj h').1
  have hR0 : c.site ≠ .accArrive → ∀ j, j < 2 → arrivesOn (accEmpty L g j) e = false :=
    fun hs j hj => Bool.eq_false_iff.mpr fun h' => hs (hR j hj h').1
  obtain ⟨site, m, n, m', n', cp, ap, resp, x, acc, base⟩ := c
  simp only at hA hB hS hP0 hR0 hap hn ⊢
  have hcnt : ∀ j, j < 2 → site ≠ .accWait → site ≠ .accArrive →
      okPolls (accFull L g j) (pre ++ [e]) = okPolls (accFull L g j) pre ∧
      arrivals (accEmpty L g j) (pre ++ [e]) = arrivals (accEmpty L g j) pre := by
    intro j hj h1 h2
    rw [okPolls_snoc, arrivals_snoc, hP0 h1 j hj, hR0 h2 j hj]; simp
  by_cases h0 : site = .setMaxReg
  · subst h0
    simp only [next, Option.some.injEq] at hn; subst hn
    refine ⟨fun j hj => ?_, fun hj _ => ?_, (fun h' => by cases h')⟩
    · rw [(hcnt j hj (by simp) (by simp)).1, (hcnt j hj (by simp) (by simp)).2]
      simpa [holds] using hA j hj
    · rw [(hcnt _ hj (by simp) (by simp)).1]
      simpa [inTile, hS rfl] using hB hj rfl
  by_cases h1 : site = .accWait
  · subst h1
    obtain ⟨ok, acq, sc, rfl⟩ := accWait_event hpre rfl hi h hc hf
    simp only [next, Option.some.injEq] at hn; subst hn
    clear h hc hf hP hR hcnt
    have hpo : ∀ j, j < 2 → okPoll (accFull L g j)
        ⟨Site.accWait.pc, .wait (accFull L g (accIdx L g)) ap ok acq sc⟩ =
          (decide (j = accIdx L g) && ok) := by
      intro j hj
      rw [okPoll_wait rfl]
      by_cases hjw : j = accIdx L g
      · subst hjw; simp
      · have : accFull L g (accIdx L g) ≠ accFull L g j := by
          simp only [Bar.loc, Bar.off, ne_eq, Loc.mk.injEq, true_and]; omega
        simp [this, hjw]
    refine ⟨fun j hj => ?_, fun hj _ => ?_, (fun h' => by cases ok <;> cases h')⟩
    · rw [okPolls_snoc, arrivals_snoc, hpo j hj, hR0 (by simp) j hj]
      have := hA j hj
      by_cases hjw : j = accIdx L g <;> cases ok <;> simp_all [holds]
    · rw [okPolls_snoc, hpo _ hj]
      have := hB hj rfl
      cases ok <;> simp_all [inTile]
      omega
  by_cases h2 : site = .accArrive
  · subst h2
    obtain ⟨rel, sc, rfl⟩ := accArrive_event hpre hg rfl h hc hf
    simp only [next, Option.some.injEq] at hn; subst hn
    clear h hc hf hP hR hcnt
    refine ⟨fun j hj => ?_, fun hj _ => ?_, (fun h' => by cases h')⟩
    · rw [okPolls_snoc, arrivals_snoc, hP0 (by simp) j hj]
      have := hA j hj
      by_cases hjw : j = accIdx L g
      · subst hjw
        simp_all [holds, arrivesOn, sourceArrive]
      · have : accEmpty L g (accIdx L g) ≠ accEmpty L g j := by
          simp only [Bar.loc, Bar.off, ne_eq, Loc.mk.injEq, true_and]; omega
        simp_all [holds, arrivesOn, sourceArrive]
    · rw [okPolls_snoc, hP0 (by simp) _ hj]
      simpa [inTile] using hB hj rfl
  have hc' := fun j hj => hcnt j hj h1 h2
  by_cases h3 : ∃ k, site = .commit k
  · obtain ⟨k, rfl⟩ := h3
    simp only [next] at hn
    split_ifs at hn
    all_goals (simp only [Option.some.injEq] at hn; subst hn)
    all_goals refine ⟨fun j hj => ?_, fun hj hl => ?_, (fun h' => by cases h')⟩
    all_goals (try simp [Site.looping] at hl)
    all_goals (try (rw [(hc' j hj).1, (hc' j hj).2]; simpa [holds] using hA j hj))
    · rw [(hc' _ hj).1]
      simpa [inTile] using hB hj rfl
    · rw [(hc' _ hj).1]
      have := hB hj rfl
      simp only [inTile] at this ⊢
      omega
  · push Not at h3
    obtain ⟨k1, k2, k3, k4, k5⟩ := next_frame (c := ⟨site, m, n, m', n', cp, ap, resp, x, acc,
      base⟩)
      h0 h1 h2 h3 hn
    simp only at k1 k2 k3 k4 k5
    refine ⟨fun j hj => ?_, fun hj hl => ?_, fun h' => absurd h' k4⟩
    · rw [(hc' j hj).1, (hc' j hj).2, k2]
      exact hA j hj
    · rw [(hc' _ hj).1, k1, k3]
      exact hB hj (k5 hl)

/-- The accumulator counts along a thread's run: none in the prologue, `ConsRel` in the
consumer threads. -/
@[expose]
def AccInv (L : Launch) (g : Nat) : ThreadD → List Event → Prop
  | .inl _, es => Quiet es
  | .inr (.cons c), es => ConsRel L g c es
  | _, _ => True

theorem accInv (hpre : Pre P L mem0) (hg : g < L.threads) {es : List Event}
    (htr : (code L g).toMachine.Trace (some (code L g).init) es) :
    ∀ j d, (code L g).toMachine.after (some (code L g).init) (es.take j) = some (some d) →
      AccInv L g d (es.take j) := by
  refine SiteMachine.run_inv (sound hpre hg) htr (AccInv L g) quiet_nil ?_ (.inl rfl)
  intro d d' pre e t ins o hq hat hinv hc hf hn
  rcases d with p | (l | m | sd | cs)
  · have hq' := hq.snoc (Prologue.fires_quiet hc hf)
    change Prologue.next L g p e = some (some d') at hn
    rcases d' with p' | (l' | m' | sd' | cs')
    · exact hq'
    all_goals try trivial
    obtain rfl := Prologue.next_cons hn
    refine ⟨fun j _ => ?_, fun _ _ => ?_, fun _ => rfl⟩
    · simp [(hq' _).1, (hq' _).2.1, holds, Prologue.consStart]
    · simp [(hq' _).1, inTile, Prologue.consStart]
  · obtain ⟨l', -, rfl⟩ := next_of_loader hn; trivial
  · obtain ⟨m', -, rfl⟩ := next_of_mma hn; trivial
  · obtain ⟨s', -, rfl⟩ := next_of_sched hn; trivial
  · obtain ⟨c', hc', rfl⟩ := next_of_cons hn
    exact consRel_step hpre hg hq hinv.1 hat hc hf hc'
end Consumer

/-- A consumer thread's poll of its CTA's full barrier of accumulator `j` uses the parity of its
own successful polls on it. -/
theorem Consumer.acc_poll_parity {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}
    (hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X) {g : Nat} (hg : g < L.threads)
    {k : Nat} {e : Event} (he : X.get (g, k) = some e) {c : Consumer.D}
    (hσ : (code L g).toMachine.after (some (code L g).init) ((X.tr g).take k) =
      some (some (.inr (.cons c))))
    {j p : Nat} {ok acq : Bool} {sc : MbarScope} (hj : j < 2)
    (hk : e.kind = .wait (Consumer.accFull L g j) p ok acq sc) :
    p % 2 = okPolls (Consumer.accFull L g j) ((X.tr g).take k) % 2 := by
  have htr := V5.Frame.trace (fun _ => sound hpre) hX hg
  obtain ⟨t, ins, o, hat, ⟨hi, -⟩, hc, hfire⟩ :=
    V5.Frame.fired_site (fun _ => sound hpre) hX he hσ (.inl rfl)
  have hap : c.ap < 2 := hi.ap
  rcases Consumer.wait_site hpre hi hat hc hfire hk with ⟨hs, h, rfl⟩ | ⟨-, h, -⟩
  · have hjw : j = Consumer.accIdx L g := by
      have := congrArg Loc.addr h; simp only [Bar.loc, Bar.off] at this; omega
    subst hjw
    have hB := (Consumer.accInv hpre hg htr k _ hσ).2.1 hj (by simp [Consumer.Site.looping, hs])
    simp only [Consumer.inTile, hs, Nat.add_zero] at hB
    omega
  · simp only [Bar.loc, Bar.off] at h
    omega

/-- A consumer thread's arrival on the leader CTA's empty barrier of accumulator `j` follows a
successful poll of its full barrier that no earlier arrival has used. -/
theorem Consumer.acc_arrival_budget {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}
    (hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X) {g : Nat} (hg : g < L.threads)
    {k : Nat} {e : Event} (he : X.get (g, k) = some e) {c : Consumer.D}
    (hσ : (code L g).toMachine.after (some (code L g).init) ((X.tr g).take k) =
      some (some (.inr (.cons c))))
    {j tx n : Nat} {rel : Bool} {sc : MbarScope} (hj : j < 2)
    (hk : e.kind = .arrive (Consumer.accEmpty L g j) tx n rel sc) :
    arrivals (Consumer.accEmpty L g j) ((X.tr g).take k) + 1 ≤
      okPolls (Consumer.accFull L g j) ((X.tr g).take k) := by
  have htr := V5.Frame.trace (fun _ => sound hpre) hX hg
  obtain ⟨t, ins, o, hat, -, hc, hfire⟩ :=
    V5.Frame.fired_site (fun _ => sound hpre) hX he hσ (.inl rfl)
  rcases Consumer.arrive_site hpre hg hat hc hfire hk with ⟨hs, h⟩ | ⟨-, h⟩
  · have hjw : j = Consumer.accIdx L g := by
      have := congrArg Loc.addr h; simp only [Bar.loc, Bar.off] at this; omega
    subst hjw
    have hA := (Consumer.accInv hpre hg htr k _ hσ).1 _ hj
    simp only [Consumer.holds, hs, ↓reduceIte] at hA
    omega
  · simp only [Bar.loc, Bar.off] at h
    omega
end
end PTX.Kernels.Fp16Gemm8192.Proof

/-! ## SchedulerSites -/
namespace PTX.Kernels.Fp16Gemm8192.Proof
open PTX PTX.Proof PTX.V5 PTX.V5.Core PTX.V5.Domain
noncomputable section
namespace Scheduler
open Cert.Shard2 Cert.Shard4
/-- The sites whose instruction uses an mbarrier object or issues a cluster launch control
request. -/
@[expose]
def Site.object : Site → Bool
  | .ackWait | .tryCancel | .arriveTx | .clcWait | .ack => true
  | _ => false

/-- The instruction of a site that uses no mbarrier object. -/
theorem code_object (s : Site) (hs : s.object = false) {ins : Instr}
    (hc : kernel.code[Ref.refPcs.schedPc s]? = some ins) :
    isMbarObjectClass (opEventClass ins.op) = false := by
  cases s with
  | ackWait | tryCancel | arriveTx | clcWait | ack =>
    simp only [Site.object, Bool.true_eq_false] at hs
  | elect => obtain rfl := Option.some.inj (hc.symm.trans code_elect_2); rfl
  | clcLoad => obtain rfl := Option.some.inj (hc.symm.trans code_load_1); rfl
  | clcStatus => obtain rfl := Option.some.inj (hc.symm.trans code_clc_3); rfl
  | clcFirst => obtain rfl := Option.some.inj (hc.symm.trans code_clc_4); rfl
  | clcFence => obtain rfl := Option.some.inj (hc.symm.trans code_fence_3); rfl
  | exitArrive => obtain rfl := Option.some.inj (hc.symm.trans code_bar_20); rfl
  | exitWait => obtain rfl := Option.some.inj (hc.symm.trans code_bar_21); rfl
  | exit => obtain rfl := Option.some.inj (hc.symm.trans code_exit_0); rfl

/-- An instruction outside the mbarrier-object classes fires no poll. -/
private theorem wait_absurd {A : List Assumption} {L : Launch} {g pc : Nat} {t : TState}
    {op : Op} {e : Event} {o : Option TState} (hop : isMbarObjectClass (opEventClass op) = false)
    (hf : Fires pc (eventTmpl A L g t op) e o) {m : Loc} {p : Nat} {ok acq : Bool}
    {sc : MbarScope} (hk : e.kind = .wait m p ok acq sc) : False := by
  have h := fires_eventClass hf
  rw [hk] at h
  cases hc : opEventClass op <;> rw [hc] at h hop <;>
    simp [EventInClass, isMbarObjectClass] at h hop

/-- An instruction outside the mbarrier-object classes fires no arrival. -/
private theorem arrive_absurd {A : List Assumption} {L : Launch} {g pc : Nat} {t : TState}
    {op : Op} {e : Event} {o : Option TState} (hop : isMbarObjectClass (opEventClass op) = false)
    (hf : Fires pc (eventTmpl A L g t op) e o) {m : Loc} {tx c : Nat} {rel : Bool}
    {sc : MbarScope} (hk : e.kind = .arrive m tx c rel sc) : False := by
  have h := fires_eventClass hf
  rw [hk] at h
  cases hc : opEventClass op <;> rw [hc] at h hop <;>
    simp [EventInClass, isMbarObjectClass] at h hop

/-- The acknowledgement poll names the own CTA's acknowledgement barrier and polls with `ap`. -/
theorem ackWait_event {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat} {d : D} {t : TState}
    {o : Option TState} {e : Event} {ins : Instr} (hpre : Pre P L mem0) (hi : Inv d)
    (hs : d.site = .ackWait) (h : AtD L g d t)
    (hc : kernel.code[Ref.refPcs.schedPc d.site]? = some ins)
    (hf : Fires (Ref.refPcs.schedPc d.site) (eventTmpl Prod L g t ins.op) e o) :
    ∃ ok acq sc, e = ⟨Ref.refPcs.schedPc d.site, .wait (ackBar L g) d.ap ok acq sc⟩ := by
  obtain ⟨ok, sc, he, -⟩ := ackWait_event_v5 hpre hi hs h hc hf
  exact ⟨ok, true, sc, by rw [hs]; exact he⟩

/-- The CLC poll names the own CTA's CLC response barrier and polls with `cp`. -/
theorem clcWait_event {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat} {d : D} {t : TState}
    {o : Option TState} {e : Event} {ins : Instr} (hpre : Pre P L mem0) (hi : Inv d)
    (hs : d.site = .clcWait) (h : AtD L g d t)
    (hc : kernel.code[Ref.refPcs.schedPc d.site]? = some ins)
    (hf : Fires (Ref.refPcs.schedPc d.site) (eventTmpl Prod L g t ins.op) e o) :
    ∃ ok acq sc, e = ⟨Ref.refPcs.schedPc d.site, .wait (respBar L g) d.cp ok acq sc⟩ := by
  obtain ⟨ok, sc, he, -⟩ := clcWait_event_v5 hpre hi hs h hc hf
  exact ⟨ok, true, sc, by rw [hs]; exact he⟩

/-- The response arrival is on the own CTA's CLC response barrier. -/
theorem arriveTx_event {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat} {d : D} {t : TState}
    {o : Option TState} {e : Event} {ins : Instr} (hpre : Pre P L mem0) (hs : d.site = .arriveTx)
    (h : AtD L g d t) (hc : kernel.code[Ref.refPcs.schedPc d.site]? = some ins)
    (hf : Fires (Ref.refPcs.schedPc d.site) (eventTmpl Prod L g t ins.op) e o) :
    ∃ tx c rel sc, e = ⟨Ref.refPcs.schedPc d.site, .arrive (respBar L g) tx c rel sc⟩ := by
  obtain ⟨sc, he, -⟩ := arriveTx_event_v5 hpre hs h hc hf
  exact ⟨16, 1, true, sc, by rw [hs]; exact he⟩

/-- The acknowledgement is an arrival on the leader CTA's acknowledgement barrier. -/
theorem ack_event {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat} {d : D} {t : TState}
    {o : Option TState} {e : Event} {ins : Instr} (hpre : Pre P L mem0) (hg : g < L.threads)
    (hs : d.site = .ack) (h : AtD L g d t)
    (hc : kernel.code[Ref.refPcs.schedPc d.site]? = some ins)
    (hf : Fires (Ref.refPcs.schedPc d.site) (eventTmpl Prod L g t ins.op) e o) :
    ∃ tx c rel sc, e = ⟨Ref.refPcs.schedPc d.site, .arrive (leadAck L g) tx c rel sc⟩ := by
  obtain ⟨sc, he, -⟩ := ack_event_v5 hpre hg hs h hc hf
  exact ⟨0, 1, true, sc, by rw [hs]; exact he⟩

/-! ## The steps, site by site -/
theorem wait_site {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat} (hpre : Pre P L mem0)
    {d : D} {t : TState} {ins : Instr} {e : Event} {o : Option TState} (hi : Inv d)
    (hat : AtD L g d t) (hc : kernel.code[Ref.refPcs.schedPc d.site]? = some ins)
    (hf : Fires (Ref.refPcs.schedPc d.site) (eventTmpl Prod L g t ins.op) e o)
    {m : Loc} {p : Nat} {ok acq : Bool} {sc : MbarScope} (hk : e.kind = .wait m p ok acq sc) :
    (d.site = .ackWait ∧ m = ackBar L g ∧ p = d.ap) ∨
      (d.site = .clcWait ∧ m = respBar L g ∧ p = d.cp) := by
  obtain ⟨site, ap, cp, resp, x⟩ := d
  simp only at hi hat hc hf hk ⊢
  cases hs : site.object
  · exact (wait_absurd (code_object site hs hc) hf hk).elim
  cases site <;> simp only [Site.object, Bool.false_eq_true] at hs
  · obtain ⟨ok', acq', sc', he⟩ := ackWait_event hpre hi rfl hat hc hf
    rw [he] at hk; simp only [Kind.wait.injEq] at hk
    exact .inl ⟨rfl, hk.1.symm, hk.2.1.symm⟩
  · obtain rfl := Option.some.inj (hc.symm.trans code_clc_2)
    have h := fires_eventClass hf
    rw [hk] at h
    simp [instr_clc_2, opEventClass, EventInClass] at h
  · obtain rfl := Option.some.inj (hc.symm.trans code_mbarArrive_9)
    have h := fires_eventClass hf
    rw [hk] at h
    simp [instr_mbarArrive_9, opEventClass, EventInClass] at h
  · obtain ⟨ok', acq', sc', he⟩ := clcWait_event hpre hi rfl hat hc hf
    rw [he] at hk; simp only [Kind.wait.injEq] at hk
    exact .inr ⟨rfl, hk.1.symm, hk.2.1.symm⟩
  · obtain rfl := Option.some.inj (hc.symm.trans code_mbarArrive_10)
    have h := fires_eventClass hf
    rw [hk] at h
    simp [instr_mbarArrive_10, opEventClass, EventInClass] at h

/-- A response arrival is on the own CTA's response barrier, and an acknowledgement is on the
leader CTA's acknowledgement barrier. -/
theorem arrive_site {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat} (hpre : Pre P L mem0)
    (hg : g < L.threads) {d : D} {t : TState} {ins : Instr} {e : Event} {o : Option TState}
    (hat : AtD L g d t) (hc : kernel.code[Ref.refPcs.schedPc d.site]? = some ins)
    (hf : Fires (Ref.refPcs.schedPc d.site) (eventTmpl Prod L g t ins.op) e o)
    {m : Loc} {tx c : Nat} {rel : Bool} {sc : MbarScope} (hk : e.kind = .arrive m tx c rel sc) :
    (d.site = .arriveTx ∧ m = respBar L g) ∨ (d.site = .ack ∧ m = leadAck L g) := by
  obtain ⟨site, ap, cp, resp, x⟩ := d
  simp only at hat hc hf ⊢
  cases hs : site.object
  · exact (arrive_absurd (code_object site hs hc) hf hk).elim
  cases site <;> simp only [Site.object, Bool.false_eq_true] at hs
  · obtain rfl := Option.some.inj (hc.symm.trans code_mbarWait_13)
    have h := fires_eventClass hf
    rw [hk] at h
    simp [instr_mbarWait_13, opEventClass, EventInClass] at h
  · obtain rfl := Option.some.inj (hc.symm.trans code_clc_2)
    have h := fires_eventClass hf
    rw [hk] at h
    simp [instr_clc_2, opEventClass, EventInClass] at h
  · obtain ⟨tx', c', rel', sc', he⟩ :=
      arriveTx_event (d := ⟨.arriveTx, ap, cp, resp, x⟩) hpre rfl hat hc hf
    rw [he] at hk; simp only [Kind.arrive.injEq] at hk
    exact .inl ⟨rfl, hk.1.symm⟩
  · obtain rfl := Option.some.inj (hc.symm.trans code_mbarWait_14)
    have h := fires_eventClass hf
    rw [hk] at h
    simp [instr_mbarWait_14, opEventClass, EventInClass] at h
  · obtain ⟨tx', c', rel', sc', he⟩ :=
      ack_event (d := ⟨.ack, ap, cp, resp, x⟩) hpre hg rfl hat hc hf
    rw [he] at hk; simp only [Kind.arrive.injEq] at hk
    exact .inr ⟨rfl, hk.1.symm⟩

/-- A cancellation request is issued at the scheduler's cancellation site. -/
theorem clcIssue_site {L : Launch} {g : Nat} {d : D} {t : TState} {ins : Instr} {e : Event}
    {o : Option TState} (_hat : AtD L g d t)
    (hc : kernel.code[Ref.refPcs.schedPc d.site]? = some ins)
    (hf : Fires (Ref.refPcs.schedPc d.site) (eventTmpl Prod L g t ins.op) e o)
    {sp : Clc.Spec} {tg : List Nat} (hk : e.kind = .clcIssue sp tg) : d.site = .tryCancel := by
  obtain ⟨site, ap, cp, resp, x⟩ := d
  simp only at hc hf ⊢
  cases hs : site.object
  · exfalso
    have hq := (quiet (code_object site hs hc) hf sp.mbar).2.2.2.2
    have hk' : clcIssuesTo sp.mbar e = true := by simp [clcIssuesTo, hk]
    rw [hk'] at hq
    exact absurd hq (by decide)
  cases site <;> simp only [Site.object, Bool.false_eq_true] at hs
  · obtain rfl := Option.some.inj (hc.symm.trans code_mbarWait_13)
    have h := fires_eventClass hf
    rw [hk] at h
    simp [instr_mbarWait_13, opEventClass, EventInClass] at h
  · rfl
  · obtain rfl := Option.some.inj (hc.symm.trans code_mbarArrive_9)
    have h := fires_eventClass hf
    rw [hk] at h
    simp [instr_mbarArrive_9, opEventClass, EventInClass] at h
  · obtain rfl := Option.some.inj (hc.symm.trans code_mbarWait_14)
    have h := fires_eventClass hf
    rw [hk] at h
    simp [instr_mbarWait_14, opEventClass, EventInClass] at h
  · obtain rfl := Option.some.inj (hc.symm.trans code_mbarArrive_10)
    have h := fires_eventClass hf
    rw [hk] at h
    simp [instr_mbarArrive_10, opEventClass, EventInClass] at h
end Scheduler
end
end PTX.Kernels.Fp16Gemm8192.Proof

/-! ## ClcCount -/
namespace PTX.Kernels.Fp16Gemm8192.Proof
open PTX PTX.Proof PTX.V5 PTX.V5.Core PTX.V5.Domain
noncomputable section
/-- A held response: from the successful poll to the acknowledgement. -/
@[expose]
def Loader.D.clcView (d : Loader.D) : GateView :=
  let h := match d.site with | .clcLoad | .clcStatus | .clcFirst | .clcFence | .ack => 1 | _ => 0
  ⟨h, 0, d.cp + h,
    match d.site with | .drain _ | .exitArrive | .exitWait | .exit => false | _ => true⟩

@[expose]
def Mma.D.clcView (d : Mma.D) : GateView :=
  let h := match d.site with | .clcLoad | .clcStatus | .clcFirst | .clcFence | .ack => 1 | _ => 0
  let task := match d.site with
    | .clcWait | .elect | .exitArrive | .exitWait | .exit => 0 | _ => 1
  ⟨h, 0, if d.site = .elect then 0 else d.cp + task, !d.site.done⟩

@[expose]
def Scheduler.D.clcView (d : Scheduler.D) : GateView :=
  let h := match d.site with | .clcLoad | .clcStatus | .clcFirst | .clcFence | .ack => 1 | _ => 0
  ⟨h, 0, if d.site = .elect then 0 else d.cp,
    match d.site with | .exitArrive | .exitWait | .exit => false | _ => true⟩

@[expose]
def Consumer.D.clcView (d : Consumer.D) : GateView :=
  let h := match d.site with
    | .clcLoad | .clcStatus | .clcFirst | .clcFence | .clcBar | .ack => 1 | _ => 0
  let task := match d.site with
    | .setMaxReg | .clcWait | .finalDrain | .exitArrive | .exitWait | .relinquish | .ldBase
    | .dealloc | .exit => 0
    | _ => 1
  ⟨h, 0, if d.site = .setMaxReg then 0 else d.cp + task, d.site.looping⟩

/-- Each role's view of its CTA's response barrier as the gate of its acknowledgements. -/
@[expose]
def Prologue.Role.clcView : Prologue.Role → GateView
  | .loader l => l.clcView
  | .mma m => m.clcView
  | .sched s => s.clcView
  | .cons c => c.clcView

/-- Whether a role has passed its proxy fence since its latest response poll: from the fence to
its acknowledgement. -/
@[expose]
def Loader.D.clcFenced (d : Loader.D) : Bool := decide (d.site = .ack)
@[expose]
def Mma.D.clcFenced (d : Mma.D) : Bool := decide (d.site = .ack)
@[expose]
def Scheduler.D.clcFenced (d : Scheduler.D) : Bool := decide (d.site = .ack)
@[expose]
def Consumer.D.clcFenced (d : Consumer.D) : Bool := decide (d.site = .clcBar ∨ d.site = .ack)

@[expose]
def Prologue.Role.clcFenced : Prologue.Role → Bool
  | .loader l => l.clcFenced
  | .mma m => m.clcFenced
  | .sched s => s.clcFenced
  | .cons c => c.clcFenced

/-- A proxy fence event. -/
@[expose]
def isFence (e : Event) : Bool := match e.kind with
  | .fenceProxy (.async (some (.shared .cta))) none => true
  | _ => false

/-- Whether a role acknowledges every response it polls: all but the consumers that are not their
group's first thread. -/
@[expose]
def Prologue.Role.acks (L : Launch) (g : Nat) : Prologue.Role → Bool
  | .cons _ => Consumer.first L g
  | _ => true

/-- The CLC counts along a thread's run: none in the prologue; in a role, the gate relation, a
proxy fence since the latest response poll while the role is fenced, and, for a role that
acknowledges every response, the converse bound of the gate relation. -/
@[expose]
def ClcInv (L : Launch) (g : Nat) : ThreadD → List Event → Prop
  | .inl _, es => Quiet es
  | .inr r, es => GateRel (clcResp L g) (arrivesOn (clcAck L g)) r.clcView es ∧
      MarkRel (clcResp L g) isFence r.clcFenced es ∧
      (r.acks L g = true → LowRel (clcResp L g) (arrivesOn (clcAck L g)) r.clcView es)

/-- A proxy fence instruction fires a proxy fence event. -/
theorem fence_fires {A : List Assumption} {t : TState} {pc : Nat} {e : Event} {o : Option TState}
    (hf : Fires pc (eventTmpl A L g t (.fence (.proxy (.async (some (.shared .cta)))))) e o) :
    isFence e = true := by
  simp only [eventTmpl, fenceTmpl_asyncCta, Fires] at hf
  rw [hf.1]
  rfl

variable {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat}
/-- Off the CLC poll a step polls the response barrier unsuccessfully, and off the
acknowledgement it does not arrive on the acknowledgement barrier. -/
theorem clc_off {e : Event} {S : Type} {site : S} {poll ack : S} {cp : Nat}
    (hW : ∀ p ok acq sc, e.kind = .wait (clcResp L g) p ok acq sc → site = poll ∧ p % 2 = cp % 2)
    (hA : ∀ tx c rel sc, e.kind = .arrive (clcAck L g) tx c rel sc → site = ack) :
    (site ≠ poll → okPoll (clcResp L g) e = false) ∧
      (site ≠ ack → arrivesOn (clcAck L g) e = false) := by
  refine ⟨fun hs => Bool.eq_false_iff.mpr fun h => hs ?_,
    fun hs => Bool.eq_false_iff.mpr fun h => hs ?_⟩
  · obtain ⟨p, acq, sc, hk⟩ := okPoll_wait_form h
    exact (hW _ _ _ _ hk).1
  · obtain ⟨tx, c, rel, sc, hk⟩ := arrivesOn_form h
    exact hA _ _ _ _ hk

/-- A poll of the response barrier at the CLC poll counts as successful when it succeeds. -/
theorem okPoll_clc {pc p : Nat} {ok acq : Bool} {sc : MbarScope} :
    okPoll (clcResp L g) ⟨pc, .wait ⟨.shared, g / L.block, L.sharedBase + 104⟩ p ok acq sc⟩ = ok ∧
      arrivesOn (clcAck L g) ⟨pc, .wait ⟨.shared, g / L.block, L.sharedBase + 104⟩ p ok acq sc⟩ =
        false := by
  rw [okPoll_wait rfl]
  simp [clcResp, Bar.loc, Bar.off, arrivesOn, sourceArrive]

/-- The sweep over a role's successor states after a step, by cases on the site. -/
macro "clc_sweep " hn:ident : tactic => `(tactic| (
  all_goals repeat' (first | split_ifs at $hn:ident | split at $hn:ident)
  all_goals (try simp only [Option.some.injEq, reduceCtorEq] at $hn:ident)
  all_goals (try (simp only [Option.map_eq_some_iff, Option.some.injEq] at $hn:ident
                  obtain ⟨_, -, rfl⟩ := $hn:ident))
  all_goals (try subst $hn:ident)
  all_goals subst_vars))

namespace Loader
/-- The loader polls the response barrier only at its CLC poll, with its phase, and arrives on the
acknowledgement barrier only at its acknowledgement. -/
theorem clc_sites (hpre : Pre P L mem0) (hg : g < L.threads) {d : D} {t : TState} {ins : Instr}
    {e : Event} {o : Option TState} (hat : AtD L g d t)
    (hc : kernel.code[d.site.pc]? = some ins)
    (hf : Fires d.site.pc (eventTmpl Prod L g t ins.op) e o) :
    (∀ p ok acq sc, e.kind = .wait (clcResp L g) p ok acq sc →
      d.site = .clcWait ∧ p % 2 = d.cp % 2) ∧
    (∀ tx c rel sc, e.kind = .arrive (clcAck L g) tx c rel sc → d.site = .ack) := by
  obtain ⟨site, m, n, q, cp, r, x⟩ := d
  refine ⟨fun p ok acq sc hk => ?_, fun tx c rel sc hk => ?_⟩
  · cases hp : site.polls
    · exact (notWait_of_op (code_notPoll site hp hc) hf _ _ _ _ _ hk).elim
    cases site <;> simp only [Site.polls, Bool.false_eq_true] at hp
    · obtain ⟨_, _, _, rfl⟩ := wait_event hpre _ rfl hat hc hf
      have := (InputRing.slotOf ‹Fin 8›).isLt
      simp only [Kind.wait.injEq, InputRing.emptyLoc, clcResp, Bar.loc, Bar.off, Loc.mk.injEq] at hk
      omega
    · obtain ⟨p', _, _, _, hp', rfl⟩ := clcWait_event hpre rfl hat hc hf
      simp only [Kind.wait.injEq] at hk
      exact ⟨rfl, hk.2.1 ▸ hp'⟩
    · obtain ⟨_, _, _, rfl⟩ := drain_event hpre _ rfl hat hc hf
      have := (‹Fin 4›).isLt
      simp only [Kind.wait.injEq, InputRing.emptyLoc, clcResp, Bar.loc, Bar.off, Loc.mk.injEq] at hk
      omega
  · cases ha : site.arrives
    · exact (notArrive_fires site ha hc hf _ _ _ _ _ hk).elim
    cases site <;> simp only [Site.arrives, Bool.false_eq_true] at ha
    · obtain ⟨_, _, rfl⟩ := arrive_event hpre hg _ rfl hat hc hf
      have := (InputRing.slotOf ‹Fin 8›).isLt
      simp only [Kind.arrive.injEq, InputRing.fullLoc, clcAck, Bar.loc, Bar.off, Loc.mk.injEq] at hk
      omega
    · rfl

theorem clc_step (hpre : Pre P L mem0) (hg : g < L.threads) {d d' : D} {t : TState}
    {ins : Instr} {e : Event} {o : Option TState} (hi : Inv d) (hat : AtD L g d t)
    (hc : kernel.code[d.site.pc]? = some ins)
    (hf : Fires d.site.pc (eventTmpl Prod L g t ins.op) e o) (hn : next L g d e = some (some d')) :
    GateStep (clcResp L g) (arrivesOn (clcAck L g)) d.clcView e d'.clcView ∧
      LowStep (clcResp L g) (arrivesOn (clcAck L g)) d.clcView e d'.clcView := by
  obtain ⟨hW, hA⟩ := clc_sites hpre hg hat hc hf
  obtain ⟨hok, har⟩ := clc_off hW hA
  have hack : d.site = .ack → arrivesOn (clcAck L g) e = true := by
    intro hs
    obtain ⟨tx, c, rel, sc, rfl⟩ := ack_event hpre hg hs hat hc hf
    simp [clcAck, Bar.loc, Bar.off, arrivesOn, sourceArrive]
  obtain ⟨site, m, n, q, cp, r, x⟩ := d
  have hcp : cp < 2 := hi.cp
  cases site
  case clcWait =>
    obtain ⟨p, ok, acq, sc, -, rfl⟩ := clcWait_event hpre rfl hat hc hf
    obtain ⟨h1, h2⟩ := okPoll_clc (L := L) (g := g) (pc := Site.clcWait.pc) (p := p) (ok := ok)
      (acq := acq) (sc := sc)
    simp only [next, Option.some.injEq] at hn
    subst hn
    cases ok <;> simp [GateStep, LowStep, D.clcView, h1, h2]
  all_goals clear hat hc hf hW hA
  all_goals dsimp only at hok har hack
  all_goals simp only [ne_eq, reduceCtorEq, not_false_eq_true, forall_const] at hok har hack
  all_goals simp only [next, endOfTrip] at hn
  clc_sweep hn
  all_goals (simp only [GateStep, LowStep, D.clcView, hok]; try simp only [har])
  all_goals (split_ifs <;> first | (simp_all; done) | (simp_all; omega))

/-- A step into a fenced state is the proxy fence or keeps a fenced state, without a successful
response poll. -/
theorem fence_step (hpre : Pre P L mem0) (hg : g < L.threads) {d d' : D} {t : TState}
    {ins : Instr} {e : Event} {o : Option TState} (hat : AtD L g d t)
    (hc : kernel.code[d.site.pc]? = some ins)
    (hf : Fires d.site.pc (eventTmpl Prod L g t ins.op) e o)
    (hn : next L g d e = some (some d')) :
    d'.clcFenced = true → okPoll (clcResp L g) e = false ∧
      (isFence e = true ∨ d.clcFenced = true) := by
  intro hfen
  obtain ⟨hW, hA⟩ := clc_sites hpre hg hat hc hf
  obtain ⟨hok, -⟩ := clc_off hW hA
  obtain ⟨site, m, n, q, cp, r, x⟩ := d
  cases site
  case clcFence =>
    obtain rfl := Option.some.inj (hc.symm.trans Cert.Shard1.code_fence_2)
    exact ⟨hok (by simp), .inl (fence_fires hf)⟩
  all_goals clear hat hc hf hW hA
  all_goals dsimp only at hok
  all_goals simp only [ne_eq, reduceCtorEq, not_false_eq_true, forall_const] at hok
  all_goals simp only [next, endOfTrip] at hn
  clc_sweep hn
  all_goals simp_all [D.clcFenced]
end Loader

namespace Mma
private theorem mma_notArrive_all : ∀ s : Site,
    s ≠ .ack →
      (kernel.code[Ref.refPcs.mmaPc s]?).all (fun ins => !arriveOp ins.op) = true := by
  decide +kernel

/-- The MMA thread polls the response barrier only at its CLC poll, with its phase, and arrives
only at its acknowledgement. -/
theorem clc_sites (hpre : Pre P L mem0) {d : D} {t : TState} {ins : Instr} {e : Event}
    {o : Option TState} (hi : Inv d) (hat : AtD L g d t)
    (hc : kernel.code[d.site.pc]? = some ins)
    (hf : Fires d.site.pc (eventTmpl Prod L g t ins.op) e o) :
    (∀ p ok acq sc, e.kind = .wait (clcResp L g) p ok acq sc →
      d.site = .clcWait ∧ p % 2 = d.cp % 2) ∧
    (∀ tx c rel sc, e.kind = .arrive (clcAck L g) tx c rel sc → d.site = .ack) := by
  refine ⟨fun p ok acq sc hk => ?_, fun tx c rel sc hk => ?_⟩
  · rcases wait_site hpre hi hat hc hf hk with ⟨s, -, h, -⟩ | ⟨-, h, -⟩ | ⟨hs, -⟩
    · have := s.isLt
      have := congrArg Loc.addr h
      simp only [clcResp, Bar.loc, Bar.off] at this
      omega
    · have := congrArg Loc.addr h
      simp only [clcResp, accBar, Bar.loc, Bar.off] at this
      omega
    · obtain ⟨p', _, _, _, hp', he⟩ := clcWait_event hpre hs hat hc hf
      rw [he] at hk
      simp only [Kind.wait.injEq] at hk
      exact ⟨hs, hk.2.1 ▸ hp'⟩
  · by_contra hs
    refine notArrive_of_arriveOp ?_ hf _ _ _ _ _ hk
    have hall := mma_notArrive_all d.site hs
    change kernel.code[Ref.refPcs.mmaPc d.site]? = some ins at hc
    simpa [hc] using hall

/-- The acknowledgement of an MMA thread arrives on the acknowledgement barrier of its cluster's
leader CTA. -/
theorem ack_arrive {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat} {d : D} {t : TState}
    {o : Option TState} {e : Event} {ins : Instr} (hpre : Pre P L mem0) (hg : g < L.threads)
    (hs : d.site = .ack) (h : AtD L g d t)
    (hc : kernel.code[d.site.pc]? = some ins)
    (hf : Fires d.site.pc (eventTmpl Prod L g t ins.op) e o) :
    ∃ tx c rel sc, e = ⟨d.site.pc, .arrive (clcAck L g) tx c rel sc⟩ := by
  have hbase := hpre.sharedRange
  unfold sharedBytes at hbase
  have hal := hpre.sharedAlignment
  have hcta := cta_lt hpre hg
  obtain ⟨site, w, q, fp, ap, cp, r, x⟩ := d
  simp only at hs h hc hf ⊢
  subst hs
  obtain rfl := Option.some.inj (hc.symm.trans Cert.Shard3.code_mbarArrive_11)
  have hv : t.regs 855 = some (.ptr 32 false (.shared (g / L.block) (2 * ((g / L.block) / 2)))
      (BitVec.ofNat 64 (L.sharedBase + 128))) := h.2.2.2.2.2.2.2.1
  have hm := mbarClusterLoc_ptr hv hg (by rw [hpre.grid] at hcta ⊢; omega)
    (by simp only [clusterOfCta_eq hpre]; omega) (by omega) (by omega)
  obtain ⟨rel, sc, he, -⟩ := fires_arrive_at (cluster := true) (by simpa using hm)
    (show readBits L g t 32 (.imm 0) = .ok (truncBits 32 (BitVec.ofInt 64 0)) by
      simp [readBits, pure, Except.pure])
    (show readBits L g t 32 (.imm 1) = .ok (truncBits 32 (BitVec.ofInt 64 1)) by
      simp [readBits, pure, Except.pure]) hf
  have hl : (⟨.shared, 2 * (g / L.block / 2), L.sharedBase + 128⟩ : Loc) = clcAck L g := by
    simp [clcAck, Bar.loc, Bar.off]
  exact ⟨(truncBits 32 (BitVec.ofInt 64 0)).toNat, (truncBits 32 (BitVec.ofInt 64 1)).toNat,
    rel, sc, by rw [he, hl]⟩

theorem clc_step (hpre : Pre P L mem0) (hg : g < L.threads) {d d' : D} {t : TState} {ins : Instr}
    {e : Event} {o : Option TState} (hi : Inv d) (hat : AtD L g d t)
    (hc : kernel.code[d.site.pc]? = some ins)
    (hf : Fires d.site.pc (eventTmpl Prod L g t ins.op) e o) (hn : next L g d e = some (some d')) :
    GateStep (clcResp L g) (arrivesOn (clcAck L g)) d.clcView e d'.clcView ∧
      LowStep (clcResp L g) (arrivesOn (clcAck L g)) d.clcView e d'.clcView := by
  obtain ⟨hW, hA⟩ := clc_sites hpre hi hat hc hf
  obtain ⟨hok, har⟩ := clc_off hW hA
  have hack : d.site = .ack → arrivesOn (clcAck L g) e = true := by
    intro hs
    obtain ⟨tx, c, rel, sc, rfl⟩ := ack_arrive hpre hg hs hat hc hf
    simp [clcAck, Bar.loc, Bar.off, arrivesOn, sourceArrive]
  obtain ⟨site, w, q, fp, ap, cp, r, x⟩ := d
  have hcp : cp < 2 := hi.cp
  cases site
  case clcWait =>
    obtain ⟨p, ok, acq, sc, -, rfl⟩ := clcWait_event hpre rfl hat hc hf
    obtain ⟨h1, h2⟩ := okPoll_clc (L := L) (g := g) (pc := Site.clcWait.pc) (p := p) (ok := ok)
      (acq := acq) (sc := sc)
    simp only [next, Option.some.injEq] at hn
    subst hn
    cases ok <;> simp [GateStep, LowStep, D.clcView, h1, h2, Site.done]
  all_goals clear hat hc hf hW hA
  all_goals dsimp only at hok har hack
  all_goals simp only [ne_eq, reduceCtorEq, not_false_eq_true, forall_const] at hok har hack
  all_goals simp only [next, endOfTrip] at hn
  clc_sweep hn
  all_goals (simp only [GateStep, LowStep, D.clcView, hok]; try simp only [har])
  all_goals (split_ifs <;> first | (simp_all [Site.done]; done) | (simp_all [Site.done]; omega))

/-- A step into a fenced state is the proxy fence or keeps a fenced state, without a successful
response poll. -/
theorem fence_step (hpre : Pre P L mem0) {d d' : D} {t : TState} {ins : Instr} {e : Event}
    {o : Option TState} (hi : Inv d) (hat : AtD L g d t)
    (hc : kernel.code[d.site.pc]? = some ins)
    (hf : Fires d.site.pc (eventTmpl Prod L g t ins.op) e o)
    (hn : next L g d e = some (some d')) :
    d'.clcFenced = true → okPoll (clcResp L g) e = false ∧
      (isFence e = true ∨ d.clcFenced = true) := by
  intro hfen
  obtain ⟨hW, hA⟩ := clc_sites hpre hi hat hc hf
  obtain ⟨hok, -⟩ := clc_off hW hA
  obtain ⟨site, w, q, fp, ap, cp, r, x⟩ := d
  cases site
  case clcFence =>
    obtain rfl := Option.some.inj (hc.symm.trans Cert.Shard3.code_fence_4)
    exact ⟨hok (by simp), .inl (fence_fires hf)⟩
  all_goals clear hat hc hf hW hA
  all_goals dsimp only at hok
  all_goals simp only [ne_eq, reduceCtorEq, not_false_eq_true, forall_const] at hok
  all_goals simp only [next, endOfTrip] at hn
  clc_sweep hn
  all_goals simp_all [D.clcFenced]
end Mma

namespace Scheduler
/-- The scheduler polls the response barrier only at its CLC poll, with its phase, and arrives on
the acknowledgement barrier only at its acknowledgement. -/
theorem clc_sites (hpre : Pre P L mem0) (hg : g < L.threads) {d : D} {t : TState} {ins : Instr}
    {e : Event} {o : Option TState} (hi : Inv d) (hat : AtD L g d t)
    (hc : kernel.code[d.site.pc]? = some ins)
    (hf : Fires d.site.pc (eventTmpl Prod L g t ins.op) e o) :
    (∀ p ok acq sc, e.kind = .wait (clcResp L g) p ok acq sc →
      d.site = .clcWait ∧ p % 2 = d.cp % 2) ∧
    (∀ tx c rel sc, e.kind = .arrive (clcAck L g) tx c rel sc → d.site = .ack) := by
  refine ⟨fun p ok acq sc hk => ?_, fun tx c rel sc hk => ?_⟩
  · rcases wait_site hpre hi hat hc hf hk with ⟨-, h, -⟩ | ⟨hs, -, rfl⟩
    · have := congrArg Loc.addr h
      simp only [clcResp, ackBar, Bar.loc, Bar.off] at this
      omega
    · exact ⟨hs, rfl⟩
  · rcases arrive_site hpre hg hat hc hf hk with ⟨-, h⟩ | ⟨hs, -⟩
    · have := congrArg Loc.addr h
      simp only [clcAck, respBar, Bar.loc, Bar.off] at this
      omega
    · exact hs

theorem clc_step (hpre : Pre P L mem0) (hg : g < L.threads) {d d' : D} {t : TState}
    {ins : Instr} {e : Event} {o : Option TState} (hi : Inv d) (hat : AtD L g d t)
    (hc : kernel.code[d.site.pc]? = some ins)
    (hf : Fires d.site.pc (eventTmpl Prod L g t ins.op) e o) (hn : next L g d e = some (some d')) :
    GateStep (clcResp L g) (arrivesOn (clcAck L g)) d.clcView e d'.clcView ∧
      LowStep (clcResp L g) (arrivesOn (clcAck L g)) d.clcView e d'.clcView := by
  obtain ⟨hW, hA⟩ := clc_sites hpre hg hi hat hc hf
  obtain ⟨hok, har⟩ := clc_off hW hA
  have hack : d.site = .ack → arrivesOn (clcAck L g) e = true := by
    intro hs
    obtain ⟨tx, c, rel, sc, rfl⟩ := ack_event hpre hg hs hat hc hf
    simp [clcAck, leadAck, Bar.loc, Bar.off, arrivesOn, sourceArrive]
  obtain ⟨site, ap, cp, r, x⟩ := d
  have hcp : cp < 2 := hi.cp
  cases site
  case clcWait =>
    obtain ⟨ok, acq, sc, he⟩ := clcWait_event hpre hi rfl hat hc hf
    subst he
    have h1 : okPoll (clcResp L g)
        ⟨Ref.refPcs.schedPc .clcWait, .wait (respBar L g) cp ok acq sc⟩ = ok := by
      rw [okPoll_wait rfl]
      simp
    simp only [next] at hn
    cases ok <;> simp only [Option.some.injEq, ↓reduceIte, Bool.false_eq_true] at hn <;>
      subst hn <;> simp [GateStep, LowStep, D.clcView, h1, arrivesOn, sourceArrive]
    omega
  all_goals clear hat hc hf hW hA
  all_goals dsimp only at hok har hack
  all_goals simp only [ne_eq, reduceCtorEq, not_false_eq_true, forall_const] at hok har hack
  all_goals simp only [next, loopHead] at hn
  clc_sweep hn
  all_goals (simp only [GateStep, LowStep, D.clcView, hok]; try simp only [har])
  all_goals (split_ifs <;> simp_all)

/-- A step into a fenced state is the proxy fence or keeps a fenced state, without a successful
response poll. -/
theorem fence_step (hpre : Pre P L mem0) (hg : g < L.threads) {d d' : D} {t : TState}
    {ins : Instr} {e : Event} {o : Option TState} (hi : Inv d) (hat : AtD L g d t)
    (hc : kernel.code[d.site.pc]? = some ins)
    (hf : Fires d.site.pc (eventTmpl Prod L g t ins.op) e o)
    (hn : next L g d e = some (some d')) :
    d'.clcFenced = true → okPoll (clcResp L g) e = false ∧
      (isFence e = true ∨ d.clcFenced = true) := by
  intro hfen
  obtain ⟨hW, hA⟩ := clc_sites hpre hg hi hat hc hf
  obtain ⟨hok, -⟩ := clc_off hW hA
  obtain ⟨site, ap, cp, r, x⟩ := d
  cases site
  case clcFence =>
    obtain rfl := Option.some.inj (hc.symm.trans Cert.Shard2.code_fence_3)
    exact ⟨hok (by simp), .inl (fence_fires hf)⟩
  all_goals clear hat hc hf hW hA
  all_goals dsimp only at hok
  all_goals simp only [ne_eq, reduceCtorEq, not_false_eq_true, forall_const] at hok
  all_goals simp only [next, loopHead] at hn
  clc_sweep hn
  all_goals simp_all [D.clcFenced]
end Scheduler

namespace Consumer
/-- The consumer thread polls the response barrier only at its CLC poll, with its phase, and
arrives on the acknowledgement barrier only at its acknowledgement. -/
theorem clc_sites (hpre : Pre P L mem0) (hg : g < L.threads) {d : D} {t : TState} {ins : Instr}
    {e : Event} {o : Option TState} (hi : Inv d) (h : AtD L g d t)
    (hc : kernel.code[d.site.pc]? = some ins)
    (hf : Fires d.site.pc (eventTmpl Prod L g t ins.op) e o) :
    (∀ p ok acq sc, e.kind = .wait (clcResp L g) p ok acq sc →
      d.site = .clcWait ∧ p % 2 = d.cp % 2) ∧
    (∀ tx c rel sc, e.kind = .arrive (clcAck L g) tx c rel sc → d.site = .ack) := by
  have : tidOf L g / 32 / 4 < 3 := by
    have := hpre.block
    have := Nat.mod_lt g (show 0 < L.block by omega)
    unfold tidOf
    omega
  refine ⟨fun p ok acq sc hk => ?_, fun tx c rel sc hk => ?_⟩
  · rcases wait_site hpre hi h hc hf hk with ⟨-, hm, -⟩ | ⟨hs, -, hp⟩
    · have := congrArg Loc.addr hm
      simp only [clcResp, accFull, accIdx, Bar.loc, Bar.off] at this
      omega
    · exact ⟨hs, hp⟩
  · rcases arrive_site hpre hg h hc hf hk with ⟨-, hm⟩ | ⟨hs, -⟩
    · have := congrArg Loc.addr hm
      simp only [clcAck, accEmpty, accIdx, Bar.loc, Bar.off] at this
      omega
    · exact hs

/-- The acknowledgement of a consumer thread arrives on the acknowledgement barrier of its
cluster's leader CTA: its arrival register holds that barrier. -/
theorem ack_arrive {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat} {d : D} {t : TState}
    {o : Option TState} {e : Event} {ins : Instr} (hpre : Pre P L mem0) (hg : g < L.threads)
    (hs : d.site = .ack) (h : AtD L g d t)
    (hc : kernel.code[d.site.pc]? = some ins)
    (hf : Fires d.site.pc (eventTmpl Prod L g t ins.op) e o) :
    ∃ tx c rel sc, e = ⟨d.site.pc, .arrive (clcAck L g) tx c rel sc⟩ := by
  have hbase := hpre.sharedRange
  unfold sharedBytes at hbase
  have hal := hpre.sharedAlignment
  have hcta := cta_lt hpre hg
  obtain ⟨site, mm, n, m', n', cp, ap, resp, x, acc, base⟩ := d
  simp only at hs h hc hf ⊢
  subst hs
  obtain rfl := Option.some.inj (hc.symm.trans Cert.Shard4.code_mbarArrive_12)
  have hv : t.regs 149 = some (.ptr 32 false (.shared (g / L.block) (2 * ((g / L.block) / 2)))
      (BitVec.ofNat 64 (L.sharedBase + 128))) := by
    have hreg : rAckAddr = 149 := by decide +kernel
    rw [← hreg]; exact h.2.2.2.2.2.2.2.2.1
  have hm := mbarClusterLoc_ptr hv hg (by rw [hpre.grid] at hcta ⊢; omega)
    (by simp only [clusterOfCta_eq hpre]; omega) (by omega) (by omega)
  obtain ⟨rel, sc, he, -⟩ := fires_arrive_at (cluster := true) (by simpa using hm)
    (show readBits L g t 32 (.imm 0) = .ok (truncBits 32 (BitVec.ofInt 64 0)) by
      simp [readBits, pure, Except.pure])
    (show readBits L g t 32 (.imm 1) = .ok (truncBits 32 (BitVec.ofInt 64 1)) by
      simp [readBits, pure, Except.pure]) hf
  have hl : (⟨.shared, 2 * (g / L.block / 2), L.sharedBase + 128⟩ : Loc) = clcAck L g := by
    simp [clcAck, Bar.loc, Bar.off]
  exact ⟨(truncBits 32 (BitVec.ofInt 64 0)).toNat, (truncBits 32 (BitVec.ofInt 64 1)).toNat,
    rel, sc, by rw [he, hl]⟩

theorem clc_step (hpre : Pre P L mem0) (hg : g < L.threads) {d d' : D} {t : TState}
    {ins : Instr} {e : Event} {o : Option TState} (hi : Inv d) (h : AtD L g d t)
    (hc : kernel.code[d.site.pc]? = some ins)
    (hf : Fires d.site.pc (eventTmpl Prod L g t ins.op) e o) (hn : next L g d e = some (some d')) :
    GateStep (clcResp L g) (arrivesOn (clcAck L g)) d.clcView e d'.clcView ∧
      (first L g = true → LowStep (clcResp L g) (arrivesOn (clcAck L g)) d.clcView e d'.clcView) :=
        by
  obtain ⟨hW, hA⟩ := clc_sites hpre hg hi h hc hf
  obtain ⟨hok, har⟩ := clc_off hW hA
  have hack : d.site = .ack → arrivesOn (clcAck L g) e = true := by
    intro hs
    obtain ⟨tx, c, rel, sc, rfl⟩ := ack_arrive hpre hg hs h hc hf
    simp [clcAck, Bar.loc, Bar.off, arrivesOn, sourceArrive]
  obtain ⟨site, mm, n, m', n', cp, ap, resp, x, acc, base⟩ := d
  have hcp : cp < 2 := hi.cp
  cases site
  case clcWait =>
    obtain ⟨p, ok, acq, sc, -, rfl⟩ := clcWait_event hpre rfl h hc hf
    obtain ⟨h1, h2⟩ := okPoll_clc (L := L) (g := g) (pc := Site.clcWait.pc) (p := p) (ok := ok)
      (acq := acq) (sc := sc)
    simp only [next, Option.some.injEq] at hn
    subst hn
    cases ok <;> simp [GateStep, LowStep, D.clcView, h1, h2, Site.looping]
  all_goals clear h hc hf hW hA
  all_goals dsimp only at hok har hack
  all_goals simp only [ne_eq, reduceCtorEq, not_false_eq_true, forall_const] at hok har hack
  all_goals simp only [next] at hn
  clc_sweep hn
  all_goals (simp only [GateStep, LowStep, D.clcView, hok]; try simp only [har])
  all_goals (split_ifs <;>
    first | (simp_all [Site.looping]; done) | (simp_all [Site.looping]; omega))

/-- A step into a fenced state is the proxy fence or keeps a fenced state, without a successful
response poll. -/
theorem fence_step (hpre : Pre P L mem0) (hg : g < L.threads) {d d' : D} {t : TState}
    {ins : Instr} {e : Event} {o : Option TState} (hi : Inv d) (h : AtD L g d t)
    (hc : kernel.code[d.site.pc]? = some ins)
    (hf : Fires d.site.pc (eventTmpl Prod L g t ins.op) e o)
    (hn : next L g d e = some (some d')) :
    d'.clcFenced = true → okPoll (clcResp L g) e = false ∧
      (isFence e = true ∨ d.clcFenced = true) := by
  intro hfen
  obtain ⟨hW, hA⟩ := clc_sites hpre hg hi h hc hf
  obtain ⟨hok, -⟩ := clc_off hW hA
  obtain ⟨site, mm, n, m', n', cp, ap, resp, x, acc, base⟩ := d
  cases site
  case clcFence =>
    obtain rfl := Option.some.inj (hc.symm.trans Cert.Shard4.code_fence_5)
    exact ⟨hok (by simp), .inl (fence_fires hf)⟩
  all_goals clear h hc hf hW hA
  all_goals dsimp only at hok
  all_goals simp only [ne_eq, reduceCtorEq, not_false_eq_true, forall_const] at hok
  all_goals simp only [next] at hn
  clc_sweep hn
  all_goals simp_all [D.clcFenced]
end Consumer

/-- A role's first state holds nothing and expects the parity of no polls. -/
theorem Prologue.clc_start {p : Prologue.D} {e : Event} {r : Prologue.Role}
    (hn : Prologue.next L g p e = some (some (.inr r))) :
    r.clcView.pend = 0 ∧ r.clcView.ahead = 0 ∧ (r.clcView.live = true → r.clcView.par % 2 = 0) ∧
      r.clcFenced = false := by
  cases r with
  | loader l => rcases Prologue.next_loader hn with rfl | rfl <;>
      simp [Prologue.Role.clcView, Loader.D.clcView, Prologue.Role.clcFenced, Loader.D.clcFenced,
        Prologue.loaderStart, Prologue.loaderIdle]
  | mma m => rcases Prologue.next_mma hn with h | h <;>
      simp [Prologue.Role.clcView, Mma.D.clcView, Prologue.Role.clcFenced, Mma.D.clcFenced, h,
        Mma.Site.done]
  | sched s => rw [Prologue.next_sched hn]; simp [Prologue.Role.clcView, Scheduler.D.clcView,
      Prologue.Role.clcFenced, Scheduler.D.clcFenced, Prologue.schedStart]
  | cons c => rw [Prologue.next_cons hn]; simp [Prologue.Role.clcView, Consumer.D.clcView,
      Prologue.Role.clcFenced, Consumer.D.clcFenced, Prologue.consStart]

theorem mark_step {pre : List Event} {e : Event} {f f' : Bool}
    (h : MarkRel (clcResp L g) isFence f pre)
    (hs : f' = true → okPoll (clcResp L g) e = false ∧ (isFence e = true ∨ f = true)) :
    MarkRel (clcResp L g) isFence f' (pre ++ [e]) := by
  intro hf
  obtain ⟨hok, h'⟩ := hs hf
  exact MarkRel.step h hok (fun _ => h') hf

/-- Along a thread's run its CLC counts satisfy `ClcInv`. -/
theorem clcInv (hpre : Pre P L mem0) (hg : g < L.threads) {es : List Event}
    (htr : (code L g).toMachine.Trace (some (code L g).init) es) :
    ∀ j d, (code L g).toMachine.after (some (code L g).init) (es.take j) = some (some d) →
      ClcInv L g d (es.take j) := by
  refine SiteMachine.run_inv (sound hpre hg) htr (ClcInv L g) quiet_nil ?_ (.inl rfl)
  intro d d' pre e t ins o hq hat hinv hc hf hn
  rcases d with p | (l | m | sd | cs)
  · have hq' := hq.snoc (Prologue.fires_quiet hc hf)
    change Prologue.next L g p e = some (some d') at hn
    rcases d' with p' | r'
    · exact hq'
    · obtain ⟨h0, -, hpar, hfen⟩ := Prologue.clc_start hn
      exact ⟨GateRel.start ((hq' (clcAck L g)).2.1) ((hq' (clcResp L g)).1) h0 hpar,
        (fun h => by rw [hfen] at h; cases h), fun _ => LowRel.start (hq' (clcResp L g)).1⟩
  · obtain ⟨l', hl, rfl⟩ := next_of_loader hn
    obtain ⟨h1, h2⟩ := Loader.clc_step hpre hg hinv.1 hat hc hf hl
    exact ⟨hq.1.step h1, mark_step hq.2.1 (Loader.fence_step hpre hg hat hc hf hl),
      fun _ => (hq.2.2 rfl).step h2⟩
  · obtain ⟨m', hm, rfl⟩ := next_of_mma hn
    obtain ⟨h1, h2⟩ := Mma.clc_step hpre hg hinv.1 hat hc hf hm
    exact ⟨hq.1.step h1, mark_step hq.2.1 (Mma.fence_step hpre hinv.1 hat hc hf hm),
      fun _ => (hq.2.2 rfl).step h2⟩
  · obtain ⟨s', hs, rfl⟩ := next_of_sched hn
    obtain ⟨h1, h2⟩ := Scheduler.clc_step hpre hg hinv.1 hat hc hf hs
    exact ⟨hq.1.step h1, mark_step hq.2.1 (Scheduler.fence_step hpre hg hinv.1 hat hc hf hs),
      fun _ => (hq.2.2 rfl).step h2⟩
  · obtain ⟨c', hc', rfl⟩ := next_of_cons hn
    obtain ⟨h1, h2⟩ := Consumer.clc_step hpre hg hinv.1 hat hc hf hc'
    exact ⟨hq.1.step h1,
      mark_step hq.2.1 (Consumer.fence_step hpre hg hinv.1 hat hc hf hc'),
      fun hfst => (hq.2.2 hfst).step (h2 hfst)⟩

/-- A role's poll of its CTA's response barrier, and its acknowledgement, are at its CLC poll and
its acknowledgement: its view then expects the poll's parity, or holds one response. -/
theorem clc_role_sites (hpre : Pre P L mem0) (hg : g < L.threads) {r : Prologue.Role}
    {t : TState} {ins : Instr} {e : Event} {o : Option TState}
    (hat : (code L g).AtD (.inr r) t) (hinv : (code L g).inv (.inr r))
    (hc : kernel.code[(code L g).pc (.inr r)]? = some ins)
    (hf : Fires ((code L g).pc (.inr r)) (eventTmpl Prod L g t ins.op) e o) :
    (∀ p ok acq sc, e.kind = .wait (clcResp L g) p ok acq sc →
      r.clcView.live = true ∧ p % 2 = r.clcView.par % 2) ∧
    (∀ tx c rel sc, e.kind = .arrive (clcAck L g) tx c rel sc →
      r.clcView.pend = 1 ∧ r.clcView.ahead = 0 ∧ r.clcFenced = true) := by
  have key : ∀ {S : Type} {site poll ack : S} {cp : Nat} {v : GateView} {fen : Bool},
      (∀ p ok acq sc, e.kind = .wait (clcResp L g) p ok acq sc → site = poll ∧ p % 2 = cp % 2) →
      (∀ tx c rel sc, e.kind = .arrive (clcAck L g) tx c rel sc → site = ack) →
      (site = poll → v.live = true ∧ v.par % 2 = cp % 2) →
      (site = ack → v.pend = 1 ∧ v.ahead = 0 ∧ fen = true) →
      (∀ p ok acq sc, e.kind = .wait (clcResp L g) p ok acq sc → v.live = true ∧ p % 2 = v.par %
        2) ∧
      (∀ tx c rel sc, e.kind = .arrive (clcAck L g) tx c rel sc →
        v.pend = 1 ∧ v.ahead = 0 ∧ fen = true) :=
    fun hW hA hP hK => ⟨fun p ok acq sc hk => by
      obtain ⟨hs, hp⟩ := hW p ok acq sc hk
      obtain ⟨hl, hv⟩ := hP hs
      exact ⟨hl, by omega⟩, fun tx c rel sc hk => hK (hA tx c rel sc hk)⟩
  rcases r with ⟨site, m, n, q, cp, r, x⟩ | ⟨site, w, q, fp, ap, cp, r, x⟩ | ⟨site, ap, cp, r, x⟩ |
    ⟨site, mm, n, m', n', cp, ap, resp, x, acc, base⟩
  · obtain ⟨hW, hA⟩ := Loader.clc_sites hpre hg hat hc hf
    exact key hW hA (fun h => by subst h; simp [Prologue.Role.clcView, Loader.D.clcView])
      (fun h => by subst h; simp [Prologue.Role.clcView, Loader.D.clcView, Prologue.Role.clcFenced,
        Loader.D.clcFenced])
  · obtain ⟨hW, hA⟩ := Mma.clc_sites hpre hinv.1 hat hc hf
    exact key hW hA (fun h => by subst h; simp [Prologue.Role.clcView, Mma.D.clcView,
      Mma.Site.done])
      (fun h => by subst h; simp [Prologue.Role.clcView, Mma.D.clcView, Prologue.Role.clcFenced,
        Mma.D.clcFenced])
  · obtain ⟨hW, hA⟩ := Scheduler.clc_sites hpre hg hinv.1 hat hc hf
    exact key hW hA (fun h => by subst h; simp [Prologue.Role.clcView, Scheduler.D.clcView])
      (fun h => by subst h; simp [Prologue.Role.clcView, Scheduler.D.clcView,
        Prologue.Role.clcFenced,
        Scheduler.D.clcFenced])
  · obtain ⟨hW, hA⟩ := Consumer.clc_sites hpre hg hinv.1 hat hc hf
    exact key hW hA
      (fun h => by subst h; simp [Prologue.Role.clcView, Consumer.D.clcView, Consumer.Site.looping])
      (fun h => by subst h; simp [Prologue.Role.clcView, Consumer.D.clcView,
        Prologue.Role.clcFenced,
        Consumer.D.clcFenced])

/-- A role thread polls its CTA's response barrier with the parity of its successful polls,
and acknowledges after more successful polls than its earlier acknowledgements. -/
theorem clc_counts {X : Execution} (hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X)
    (hg : g < L.threads) {k : Nat} {e : Event} (he : X.get (g, k) = some e) {r : Prologue.Role}
    (hσ : (code L g).toMachine.after (some (code L g).init) ((X.tr g).take k) =
    some (some (.inr r))) :
    (∀ p ok acq sc, e.kind = .wait (clcResp L g) p ok acq sc →
      p % 2 = okPolls (clcResp L g) ((X.tr g).take k) % 2) ∧
    (∀ tx n rel sc, e.kind = .arrive (clcAck L g) tx n rel sc →
      arrivals (clcAck L g) ((X.tr g).take k) + 1 ≤ okPolls (clcResp L g) ((X.tr g).take k) ∧
      ∃ j f, j < k ∧ X.get (g, j) = some f ∧ isFence f = true ∧
        okPolls (clcResp L g) ((X.tr g).take j) = okPolls (clcResp L g) ((X.tr g).take k)) := by
  have htr := V5.Frame.trace (fun _ => sound hpre) hX hg
  obtain ⟨t, ins, o, hat, hinv, hc, hfire⟩ :=
    V5.Frame.fired_site (fun _ => sound hpre) hX he hσ (.inl rfl)
  obtain ⟨hW, hA⟩ := clc_role_sites hpre hg hat hinv hc hfire
  obtain ⟨h, hm, -⟩ := clcInv hpre hg htr k _ hσ
  refine ⟨fun p ok acq sc hk => GateRel.parity h (hW _ _ _ _ hk).1 (hW _ _ _ _ hk).2,
    fun tx n rel sc hk => ⟨GateRel.budget h (hA _ _ _ _ hk).1 (hA _ _ _ _ hk).2.1, ?_⟩⟩
  obtain ⟨j, f, hj, hfj, hfe, hcount⟩ := hm (hA _ _ _ _ hk).2.2
  have hk' : k ≤ (X.tr g).length := (List.getElem?_eq_some_iff.mp he).1.le
  simp only [List.length_take, Nat.min_eq_left hk'] at hj
  refine ⟨j, f, hj, ?_, hfe, ?_⟩
  · rw [List.getElem?_take_of_lt hj] at hfj
    exact hfj
  · rw [List.take_take, Nat.min_eq_left hj.le] at hcount
    exact hcount

/-- A consumer thread selected by a consumer selector of its cluster is its group's first thread. -/
theorem first_of_selected (hpre : Pre P L mem0) {c g : Nat} {b : Fin 10}
    (hw : g % L.block / 32 < 8) (hb : ClcRing.consumerSel L c b g = true) :
    Consumer.first L g = true := by
  have hblock := hpre.block
  simp only [ClcRing.consumerSel, decide_eq_true_eq] at hb
  obtain ⟨-, hwarp, hlane⟩ := hb
  have hxy : g % L.block / 32 % 4 = 0 ∧ g % L.block % 32 = 0 := by
    rw [hblock] at hwarp hw ⊢
    fin_cases b <;> simp [ClcRing.warpOf, ClcRing.laneZero] at hwarp hlane hw <;>
      omega
  simp only [Consumer.first, Consumer.tidOf, decide_eq_true_eq]
  rw [hxy.1, hxy.2]
  rfl

/-- **The acknowledgements of a selected thread.** Its successful response polls are its
acknowledgement arrivals plus the response it holds: the gate relation and its converse. -/
theorem ack_exact_fact {X : Execution} (hpre : Pre P L mem0)
    (hX : Consistent L kernel Prod mem0 X) {k : Nat} {d : ThreadD} (hg : g < L.threads)
    (hsel : ∃ b : Fin 10, ClcRing.consumerSel L (g / L.block / 2) b g = true)
    (hk : k ≤ (X.tr g).length) (hσ : V5.Frame.stateAt (code L) X g k = some (some d)) :
    okPolls (clcResp L g) ((X.tr g).take k) =
      arrivals (clcAck L g) ((X.tr g).take k) + d.clcHeld := by
  have h := clcInv hpre hg (V5.Frame.trace (fun _ => sound hpre) hX hg) k d hσ
  rcases d with p | r
  · have hq : Quiet ((X.tr g).take k) := h
    rw [show ThreadD.clcHeld (.inl p) = 0 from rfl, (hq (clcResp L g)).1, (hq (clcAck L g)).2.1]
  · have hacks : r.acks L g = true := by
      rcases r with l | m | sd | cs
      iterate 3 rfl
      obtain ⟨b, hb⟩ := hsel
      exact first_of_selected hpre (role_warp hpre hX hg k hk (.cons cs) hσ) hb
    have hh : ThreadD.clcHeld (.inr r) = r.clcView.pend ∧ r.clcView.ahead = 0 := by
      rcases r with ⟨site⟩ | ⟨site⟩ | ⟨site⟩ | ⟨site⟩ <;> cases site <;> exact ⟨rfl, rfl⟩
    have hu := h.1.1
    have hl := h.2.2 hacks
    unfold LowRel at hl
    unfold arrivals
    omega
end
end PTX.Kernels.Fp16Gemm8192.Proof

/-! ## ClcPoll -/
namespace PTX.Kernels.Fp16Gemm8192.Proof
open PTX PTX.Proof PTX.V5 PTX.V5.Core PTX.V5.Domain
noncomputable section
namespace Loader
/-- The loader's CLC poll names the CTA's response barrier, with the exact phase of its state. -/
theorem clcWait_exact {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat} {l : D} {t : TState}
    {o : Option TState} {e : Event} {ins : Instr} (hpre : Pre P L mem0) (hs : l.site = .clcWait)
    (hi : Inv l) (h : AtD L g l t) (hc : kernel.code[l.site.pc]? = some ins)
    (hf : Fires l.site.pc (eventTmpl Prod L g t ins.op) e o) :
    ∃ ok acq sc, e = ⟨l.site.pc, .wait (clcResp L g) l.cp ok acq sc⟩ := by
  obtain ⟨s, m, n, q, cp, r, x⟩ := l
  simp only at hs h hc hf hi ⊢
  subst hs
  obtain rfl := Option.some.inj (hc.symm.trans Cert.Shard1.code_mbarWait_8)
  have hb : t.regs 812 = some (PTX.V5.Core.b32 (L.sharedBase + 104)) := h.2.2.2.2.2.2
  have hp : t.regs 876 = some (PTX.V5.Core.b32 cp) := h.2.2.2.2.1.2.2.2.2
  obtain ⟨ok, acq, sc, he⟩ := clcWait_fire hpre hb hp hf
  exact ⟨ok, acq, sc, by rw [he, truncBits_phase hi.cp]⟩

/-- The loader's CLC poll site: its instruction is the response wait with the acquire flag. -/
theorem clcWait_op {l : D} {ins : Instr} (hs : l.site = .clcWait)
    (hc : kernel.code[l.site.pc]? = some ins) :
    ∃ p b off par, ins.op = .mbarWait p b off par true .cta := by
  have h8 : kernel.code[l.site.pc]? = some ⟨none, .mbarWait 986 812 0
      (.reg 876) true .cta⟩ := by
    rw [hs]; exact Cert.Shard1.code_mbarWait_8
  obtain rfl := Option.some.inj (hc.symm.trans h8)
  exact ⟨_, _, _, _, rfl⟩

/-- A loader's CLC poll step with a failed poll leaves the loader at its CLC poll. -/
theorem clcWait_next {L : Launch} {g : Nat} {l : D} (hs : l.site = .clcWait) {m : Loc} {p : Nat}
    {acq : Bool} {sc : MbarScope} :
    (code L g).next (.inr (.loader l)) ⟨l.site.pc, .wait m p false acq sc⟩ =
      some (some (.inr (.loader l))) := by
  obtain ⟨s, m', n, q, cp, r, x⟩ := l
  simp only at hs
  subst hs
  simp [code, Loader.next]
end Loader

namespace Mma
/-- The MMA thread's CLC poll names the CTA's response barrier, with the exact phase of its state.
-/
theorem clcWait_exact {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat} {d : D} {t : TState}
    {o : Option TState} {e : Event} {ins : Instr} (hpre : Pre P L mem0) (hs : d.site = .clcWait)
    (hi : Inv d) (h : AtD L g d t) (hc : kernel.code[d.site.pc]? = some ins)
    (hf : Fires d.site.pc (eventTmpl Prod L g t ins.op) e o) :
    ∃ ok acq sc, e = ⟨d.site.pc, .wait (clcResp L g) d.cp ok acq sc⟩ := by
  obtain ⟨site, w, q, fp, ap, cp, r, x⟩ := d
  simp only at hs h hc hf hi ⊢
  subst hs
  obtain rfl := Option.some.inj (hc.symm.trans Cert.Shard3.code_mbarWait_15)
  have hb : t.regs 849 = some (PTX.V5.Core.b32 (L.sharedBase + 104)) := h.2.2.2.2.2.2
  have hp : t.regs 883 = some (PTX.V5.Core.b32 cp) := h.2.2.2.2.1.2.2.2.2.2.1
  obtain ⟨ok, acq, sc, he⟩ := clcWait_fire hpre hb hp hf
  exact ⟨ok, acq, sc, by rw [he, truncBits_phase hi.cp]⟩

theorem clcWait_op {d : D} {ins : Instr} (hs : d.site = .clcWait)
    (hc : kernel.code[d.site.pc]? = some ins) :
    ∃ p b off par, ins.op = .mbarWait p b off par true .cta := by
  have h15 : kernel.code[d.site.pc]? = some ⟨none, .mbarWait 1001 849 0
      (.reg 883) true .cta⟩ := by
    rw [hs]; exact Cert.Shard3.code_mbarWait_15
  obtain rfl := Option.some.inj (hc.symm.trans h15)
  exact ⟨_, _, _, _, rfl⟩

theorem clcWait_next {L : Launch} {g : Nat} {d : D} (hs : d.site = .clcWait) {m : Loc} {p : Nat}
    {acq : Bool} {sc : MbarScope} :
    (code L g).next (.inr (.mma d)) ⟨d.site.pc, .wait m p false acq sc⟩ =
      some (some (.inr (.mma d))) := by
  obtain ⟨site, w, q, fp, ap, cp, r, x⟩ := d
  simp only at hs
  subst hs
  simp [code, Mma.next]
end Mma

namespace Consumer
/-- A consumer's CLC poll names the CTA's response barrier, with the exact phase of its state. -/
theorem clcWait_exact (hpre : Pre P L mem0) {d : D} {t : TState} {ins : Instr} {e : Event}
    {o : Option TState} (hs : d.site = .clcWait) (hi : Inv d) (h : AtD L g d t)
    (hc : kernel.code[d.site.pc]? = some ins)
    (hf : Fires d.site.pc (eventTmpl Prod L g t ins.op) e o) :
    ∃ ok acq sc, e = ⟨d.site.pc, .wait (clcResp L g) d.cp ok acq sc⟩ := by
  obtain ⟨site, mm, n, m', n', cp, ap, resp, x, acc, base⟩ := d
  simp only at hs h hc hf hi ⊢
  subst hs
  obtain rfl := Option.some.inj (hc.symm.trans Cert.Shard4.code_mbarWait_21)
  have hb : t.regs 140 = some (PTX.V5.Core.b32 (L.sharedBase + 104)) := by
    have hreg : rClcWaitAddr = 140 := by decide +kernel
    rw [← hreg]; exact h.2.2.2.2.2.2.2.1
  have hp : t.regs 889 = some (PTX.V5.Core.b32 cp) := by
    have hreg : rCp = 889 := by decide +kernel
    rw [← hreg]; exact h.2.2.2.2.2.2.1.2.2.1
  obtain ⟨ok, acq, sc, he⟩ := clcWait_fire hpre hb hp hf
  exact ⟨ok, acq, sc, by rw [he, truncBits_phase hi.cp]⟩

/-- The consumer's CLC poll site: its instruction is the response wait with the acquire flag. -/
theorem clcWait_op {d : D} {ins : Instr} (hs : d.site = .clcWait)
    (hc : kernel.code[d.site.pc]? = some ins) :
    ∃ p b off par, ins.op = .mbarWait p b off par true .cta := by
  have h21 : kernel.code[d.site.pc]? = some ⟨none, .mbarWait 1026 140 0
      (.reg 889) true .cta⟩ := by
    rw [hs]; exact Cert.Shard4.code_mbarWait_21
  obtain rfl := Option.some.inj (hc.symm.trans h21)
  exact ⟨_, _, _, _, rfl⟩

/-- A consumer's CLC poll step with a failed poll leaves it at its CLC poll. -/
theorem clcWait_next {L : Launch} {g : Nat} {d : D} (hs : d.site = .clcWait) {m : Loc} {p : Nat}
    {acq : Bool} {sc : MbarScope} :
    (code L g).next (.inr (.cons d)) ⟨d.site.pc, .wait m p false acq sc⟩ =
      some (some (.inr (.cons d))) := by
  obtain ⟨site, mm, n, m', n', cp, ap, resp, x, acc, base⟩ := d
  simp only at hs
  subst hs
  simp [code, Consumer.next]
end Consumer

namespace Scheduler
/-- The scheduler's CLC poll site: its instruction is the response wait with the acquire flag. -/
theorem clcWait_op {d : D} {ins : Instr} (hs : d.site = .clcWait)
    (hc : kernel.code[d.site.pc]? = some ins) :
    ∃ p b off par, ins.op = .mbarWait p b off par true .cta := by
  have h14 : kernel.code[d.site.pc]? = some ⟨none, .mbarWait 996 637 0
      (.reg 880) true .cta⟩ := by
    rw [hs]; exact Cert.Shard2.code_mbarWait_14
  obtain rfl := Option.some.inj (hc.symm.trans h14)
  exact ⟨_, _, _, _, rfl⟩

/-- The scheduler's acknowledgement poll site: its instruction is the acknowledgement wait with the
acquire flag. -/
theorem ackWait_op {d : D} {ins : Instr} (hs : d.site = .ackWait)
    (hc : kernel.code[d.site.pc]? = some ins) :
    ∃ p b off par, ins.op = .mbarWait p b off par true .cta := by
  have h13 : kernel.code[d.site.pc]? = some ⟨none, .mbarWait 995 632 0
      (.reg 881) true .cta⟩ := by
    rw [hs]; exact Cert.Shard2.code_mbarWait_13
  obtain rfl := Option.some.inj (hc.symm.trans h13)
  exact ⟨_, _, _, _, rfl⟩

/-- A scheduler's CLC poll step with a failed poll leaves it at its CLC poll. -/
theorem clcWait_next {L : Launch} {g : Nat} {d : D} (hs : d.site = .clcWait) {m : Loc} {p : Nat}
    {acq : Bool} {sc : MbarScope} :
    (code L g).next (.inr (.sched d)) ⟨d.site.pc, .wait m p false acq sc⟩ =
      some (some (.inr (.sched d))) := by
  obtain ⟨site, ap, cp, resp, x⟩ := d
  simp only at hs
  subst hs
  simp [code, Scheduler.next]

/-- A scheduler's acknowledgement poll step with a failed poll leaves it at that poll. -/
theorem ackWait_next {L : Launch} {g : Nat} {d : D} (hs : d.site = .ackWait) {m : Loc} {p : Nat}
    {acq : Bool} {sc : MbarScope} :
    (code L g).next (.inr (.sched d)) ⟨d.site.pc, .wait m p false acq sc⟩ =
      some (some (.inr (.sched d))) := by
  obtain ⟨site, ap, cp, resp, x⟩ := d
  simp only at hs
  subst hs
  simp [code, Scheduler.next]
end Scheduler

/-- The CLC poll of a thread state, by its role: its instruction is a wait with the acquire flag. -/
theorem clc_op {g : Nat} {L : Launch} {d : ThreadD} {ins : Instr} (hd : d.AtClcWait)
    (hc : kernel.code[(code L g).pc d]? = some ins) :
    ∃ p b off par, ins.op = .mbarWait p b off par true .cta := by
  rcases d with p | (l | m | s | c)
  · exact hd.elim
  · exact Loader.clcWait_op (l := l) hd hc
  · exact Mma.clcWait_op (d := m) hd hc
  · exact Scheduler.clcWait_op (d := s) hd hc
  · exact Consumer.clcWait_op (d := c) hd hc

/-- A thread state at its CLC poll site fires its poll at its own site on its CTA's response
barrier, with the phase of its state. -/
theorem clc_event {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat} {d : ThreadD} {t : TState}
    {ins : Instr} {e : Event} {o : Option TState} (hpre : Pre P L mem0)
    (hinv : (code L g).inv d) (hd : d.AtClcWait) (hat : (code L g).AtD d t)
    (hc : kernel.code[(code L g).pc d]? = some ins)
    (hf : Fires ((code L g).pc d) (eventTmpl Prod L g t ins.op) e o) :
    ∃ ok acq sc, e = ⟨(code L g).pc d, .wait (clcResp L g) d.cpOf ok acq sc⟩ := by
  rcases d with p | (l | m | s | c)
  · exact hd.elim
  · exact Loader.clcWait_exact hpre hd hinv.1 hat hc hf
  · exact Mma.clcWait_exact hpre hd hinv.1 hat hc hf
  · exact Scheduler.clcWait_event hpre hinv.1 hd hat hc hf
  · exact Consumer.clcWait_exact hpre hd hinv.1 hat hc hf

/-- A thread state at its CLC poll site stays there after a failed poll. -/
theorem clc_next {L : Launch} {g : Nat} {d : ThreadD} (hd : d.AtClcWait) {m : Loc} {p : Nat}
    {acq : Bool} {sc : MbarScope} :
    (code L g).next d ⟨(code L g).pc d, .wait m p false acq sc⟩ = some (some d) := by
  rcases d with p' | (l | m' | s | c)
  · exact hd.elim
  · exact Loader.clcWait_next hd
  · exact Mma.clcWait_next hd
  · exact Scheduler.clcWait_next hd
  · exact Consumer.clcWait_next hd

/-- A thread at a poll site of the barrier `loc` with the phase `ph` of its state, after its whole
trace, can poll it with that phase, succeeding or failing; after a failed poll it is still at that
site. The site's instruction is a wait with the acquire flag (`hop`), its poll is the wait with the
phase (`hev`), and a failed poll keeps the state (`hnext`). -/
theorem poll_gen {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat} {X : Execution}
    (hpre : Pre P L mem0) (hg : g < L.threads) {d : ThreadD} {loc : Loc} {ph : Nat}
    (hσ : (code L g).toMachine.after (some (code L g).init) (X.tr g) = some (some d))
    (hop : ∀ {ins : Instr}, kernel.code[(code L g).pc d]? = some ins →
      ∃ p b off par, ins.op = .mbarWait p b off par true .cta)
    (hev : ∀ {t : TState} {ins : Instr} {e : Event} {o : Option TState}, (code L g).inv d →
      (code L g).AtD d t → kernel.code[(code L g).pc d]? = some ins →
      Fires ((code L g).pc d) (eventTmpl Prod L g t ins.op) e o →
      ∃ ok acq sc, e = ⟨(code L g).pc d, .wait loc ph ok acq sc⟩)
    (hnext : ∀ {m : Loc} {p : Nat} {acq : Bool} {sc : MbarScope},
      (code L g).next d ⟨(code L g).pc d, .wait m p false acq sc⟩ = some (some d))
    {t : TState} (hr : Run kernel Prod L g {} (X.tr g) (some t)) (ok : Bool) :
    ∃ t1 u sc, Relation.ReflTransGen (Tau kernel Prod L g) t t1 ∧
      EStep kernel Prod L g t1 ⟨(code L g).pc d, .wait loc ph ok true sc⟩ (some u) ∧
      (ok = false → (code L g).toMachine.after (some (code L g).init) (X.tr g ++
        [⟨(code L g).pc d, .wait loc ph false true sc⟩]) = some (some d)) := by
  obtain ⟨t1, hl, hgood⟩ := SiteMachine.end_good (sound hpre hg) hr hσ
  obtain ⟨ins, hc, -⟩ := ((sound hpre hg).steps d).site hgood.2
  obtain ⟨p, b, off, par, hop'⟩ := hop hc
  have hout := SiteMachine.out_eq_of (sound hpre hg) hgood
  simp only [SiteMachine.tmpl, hc] at hout
  rcases mbarWait_tmpl (A := Prod) (L := L) (g := g) (t := t1) (p' := p) (b := b) (off := off)
      (par := par) (acq := true) (sc := .cta) with ⟨f, hw⟩ | ⟨m0, q, k, acq', sc', hw⟩
  · exfalso
    have hf : Fires ((code L g).pc d) (eventTmpl Prod L g t1 ins.op)
        ⟨(code L g).pc d, .ub f⟩ none := by
      rw [hop', hw]; exact ⟨rfl, rfl⟩
    obtain ⟨ok', acq0, sc0, he⟩ := hev hgood.2 hgood.1 hc hf
    cases he
  · have hf : Fires ((code L g).pc d) (eventTmpl Prod L g t1 ins.op)
        ⟨(code L g).pc d, .wait m0 q ok acq' sc'⟩ (some (k ok)) := by
      rw [hop', hw]; exact ⟨ok, rfl, rfl⟩
    obtain ⟨ok', acq0, sc0, he⟩ := hev hgood.2 hgood.1 hc hf
    simp only [Event.mk.injEq, Kind.wait.injEq] at he
    obtain ⟨-, hm, hq, -, -, -⟩ := he
    subst m0
    subst q
    obtain ⟨p1, b1, o1, q1, s1, hop1, -⟩ := fires_wait_flags hf rfl
    rw [hop'] at hop1
    simp only [Op.mbarWait.injEq] at hop1
    obtain ⟨-, -, -, -, rfl, -⟩ := hop1
    have htpc : t1.pc = (code L g).pc d := (code L g).atD_pc hgood.1
    have hf' : Fires t1.pc (eventTmpl Prod L g t1 ins.op)
        ⟨(code L g).pc d, .wait loc ph ok true sc'⟩ (some (k ok)) := by
      rw [htpc]; exact hf
    refine ⟨t1, k ok, sc', hl, ⟨eventTmpl Prod L g t1 ins.op, hout, hf'⟩, ?_⟩
    intro hok
    subst hok
    rw [Machine.after_snoc (code L g).toMachine (some (code L g).init) (X.tr g), hσ]
    exact hnext

/-- A thread at its CLC poll site, after its whole trace, can poll its CTA's response barrier with
the phase of its state, succeeding or failing; after a failed poll it is still at that site. -/
theorem clc_poll {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat} {X : Execution}
    (hpre : Pre P L mem0) (hg : g < L.threads) {d : ThreadD}
    (hσ : (code L g).toMachine.after (some (code L g).init) (X.tr g) = some (some d))
    (hd : d.AtClcWait) {t : TState} (hr : Run kernel Prod L g {} (X.tr g) (some t)) (ok : Bool) :
    ∃ t1 u sc, Relation.ReflTransGen (Tau kernel Prod L g) t t1 ∧
      EStep kernel Prod L g t1 ⟨(code L g).pc d, .wait (clcResp L g) d.cpOf ok true sc⟩ (some u) ∧
      (ok = false → (code L g).toMachine.after (some (code L g).init) (X.tr g ++
        [⟨(code L g).pc d, .wait (clcResp L g) d.cpOf false true sc⟩]) = some (some d)) :=
  poll_gen hpre hg hσ (fun hc => clc_op hd hc) (fun hinv hat hc hf =>
    clc_event hpre hinv hd hat hc hf)
    (fun {_ _ _ _} => clc_next hd) hr ok

/-- A leader scheduler at its acknowledgement poll, after its whole trace, can poll the
acknowledgement barrier of its CTA with the phase of its state, succeeding or failing; after a
failed poll it is still at that poll. -/
theorem sched_ack_poll {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat} {X : Execution}
    (hpre : Pre P L mem0) (hg : g < L.threads) {sd : Scheduler.D} {t : TState}
    (hσ : (code L g).toMachine.after (some (code L g).init) (X.tr g) =
      some (some (.inr (.sched sd))))
    (hs : sd.site = .ackWait) (hr : Run kernel Prod L g {} (X.tr g) (some t)) (ok : Bool) :
    ∃ t1 u sc, Relation.ReflTransGen (Tau kernel Prod L g) t t1 ∧
      EStep kernel Prod L g t1 ⟨sd.site.pc, .wait (Bar.loc L (g / L.block) ⟨.clc, 0, false⟩)
        sd.ap ok true sc⟩ (some u) ∧
      (ok = false → (code L g).toMachine.after (some (code L g).init) (X.tr g ++
        [⟨sd.site.pc, .wait (Bar.loc L (g / L.block) ⟨.clc, 0, false⟩) sd.ap false true sc⟩]) =
          some (some (.inr (.sched sd)))) :=
  poll_gen hpre hg hσ (fun hc => Scheduler.ackWait_op hs hc)
    (fun hinv hat hc hf => Scheduler.ackWait_event hpre hinv.1 hs hat hc hf)
    (fun {_ _ _ _} => Scheduler.ackWait_next hs) hr ok
end
end PTX.Kernels.Fp16Gemm8192.Proof

/-! ## ClcQuery -/
namespace PTX.Kernels.Fp16Gemm8192.Proof
open PTX PTX.Proof PTX.V5 PTX.V5.Core PTX.V5.Domain
noncomputable section
private def queryOp (op : Op) : Bool :=
  decide (opEventClass op = .clcQuery)

private theorem fires_query_op {A : List Assumption} {L : Launch} {g pc : Nat}
    {t : TState} {op : Op} {e : Event} {o : Option TState}
    (hf : Fires pc (eventTmpl A L g t op) e o)
    {q : ClcQuery} {r : ClcResponse} (hk : e.kind = .clcQuery q r) : queryOp op = true := by
  have hc := fires_eventClass hf
  rw [hk] at hc
  cases hcls : opEventClass op <;> simp [hcls, EventInClass, queryOp] at hc ⊢

private theorem fires_ldAcquire_kind {A : List Assumption} {L : Launch} {g pc : Nat}
    {t : TState} {a : MemAccess} {e : Event} {o : Option TState}
    (hf : Fires pc (eventTmpl A L g t (.mem a)) e o)
    (hk : a.kind = .load := by rfl) (hs : a.sem = .acquire := by rfl)
    (hnc : a.nc = false := by rfl) :
    (∃ a bs, e.kind = .rd a bs) ∨ ∃ f, e.kind = .ub f := by
  rcases eventTmpl_opTmpl (A := A) (L := L) (g := g) (t := t) (.mem a) with ⟨f, ht⟩ | hv
  · rw [ht] at hf
    exact .inr ⟨f, congrArg Event.kind hf.1⟩
  · simp only [OpEv, hk, hs, hnc] at hv
    obtain ⟨r, k, ht⟩ := hv
    rw [ht] at hf
    obtain ⟨bs, _, he, _⟩ := hf
    exact .inl ⟨r, bs, congrArg Event.kind he⟩

private theorem loader_notQuery_all : ∀ s : Loader.Site,
    s ≠ .clcStatus → s ≠ .clcFirst →
      (kernel.code[Ref.refPcs.loaderPc s]?).all (fun ins => !queryOp ins.op) = true := by
  decide +kernel

private theorem mma_notQuery_all : ∀ s : Mma.Site,
    s ≠ .clcStatus → s ≠ .clcFirst →
      (kernel.code[Ref.refPcs.mmaPc s]?).all (fun ins => !queryOp ins.op) = true := by
  decide +kernel

private theorem sched_notQuery_all (s : Scheduler.Site) (h1 : s ≠ .clcStatus)
    (h2 : s ≠ .clcFirst) :
    (kernel.code[Ref.refPcs.schedPc s]?).all (fun ins => !queryOp ins.op) = true := by
  cases s <;> first | exact absurd rfl h1 | exact absurd rfl h2 | decide +kernel

private theorem cons_notQuery_all : ∀ s : Consumer.Site,
    s ≠ .clcStatus → s ≠ .clcFirst →
      (kernel.code[Ref.refPcs.consPc s]?).all (fun ins => !queryOp ins.op) = true := by
  decide +kernel

private theorem pro_notQuery_all : ∀ s : Prologue.Site,
    (kernel.code[Ref.refPcs.proPc s]?).all (fun ins => !queryOp ins.op) = true := by
  decide +kernel

/-- The response buffer of thread `g`'s CTA. -/
abbrev respLoc (L : Launch) (g : Nat) : Loc := ⟨.shared, g / L.block, L.sharedBase + 144⟩

/-- At stage 1 the thread has just polled its response barrier successfully; at stage `n ≥ 2`
it read the response `n - 1` events ago, right after that poll, and holds it. -/
@[expose]
def QueryRel (L : Launch) (g : Nat) (n : Nat) (v : Value) (es : List Event) : Prop :=
  (n = 1 → ∃ pc p acq sc, es.getLast? = some ⟨pc, .wait (clcResp L g) p true acq sc⟩) ∧
  (2 ≤ n → ∃ j pc p acq sc pcr, ∃ a : Acc, ∃ bs rr, j + n = es.length ∧
    es[j]? = some ⟨pc, .wait (clcResp L g) p true acq sc⟩ ∧ es[j + 1]? = some ⟨pcr, .rd a bs⟩ ∧
    a.loc = respLoc L g ∧ a.size = 16 ∧ responseOf bs = some rr ∧ v = .clc rr)

variable {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat}
theorem QueryRel.zero {v : Value} {es : List Event} : QueryRel L g 0 v es :=
  ⟨(fun h => nomatch h), fun h => by omega⟩

theorem QueryRel.poll {v' : Value} {es : List Event} {pc p : Nat} {acq : Bool} {sc : MbarScope} :
    QueryRel L g 1 v' (es ++ [⟨pc, .wait (clcResp L g) p true acq sc⟩]) :=
  ⟨fun _ => ⟨pc, p, acq, sc, by simp⟩, fun h => by omega⟩

theorem QueryRel.read {v : Value} {es : List Event} (h : QueryRel L g 1 v es) {pcr : Nat}
    {a : Acc} {bs : List (Option Byte)} {rr : ClcResponse} (ha : a.loc = respLoc L g)
    (hs : a.size = 16) (hr : responseOf bs = some rr) :
    QueryRel L g 2 (.clc rr) (es ++ [⟨pcr, .rd a bs⟩]) := by
  obtain ⟨pc, p, acq, sc, hl⟩ := h.1 rfl
  refine ⟨(fun h => nomatch h), fun _ => ?_⟩
  obtain ⟨es', rfl⟩ : ∃ es', es = es' ++ [⟨pc, .wait (clcResp L g) p true acq sc⟩] := by
    rw [List.getLast?_eq_some_iff] at hl
    exact hl
  refine ⟨es'.length, pc, p, acq, sc, pcr, a, bs, rr, by simp, by simp, by simp, ha, hs, hr, rfl⟩

/-- An acquire load of the response buffer's sixteen bytes, decoded as a response, is the read
that the thread's stage 2 holds. -/
theorem QueryRel.readOf {v : Value} {pre : List Event} {e : Event} {pc : Nat} {t : TState}
    {o : Option TState} {dst base : Nat} (hq : QueryRel L g 1 v pre)
    (hf : Fires pc (eventTmpl Prod L g t (.mem
      { kind := .load, space := some (.shared .cta), sem := .acquire, scope := some .cta,
        elem := .int .b 128, addr := ⟨.reg base 32, 0⟩, dsts := [some dst] })) e o)
    (hsub : t.sub = 0) (hb : L.sharedBase + 144 < 2 ^ 32)
    (hr : t.regs base = some (PTX.V5.Core.b32 (L.sharedBase + 144)))
    {a : Acc} {bs : List (Option Byte)}
    {rr : ClcResponse} (hk : e.kind = .rd a bs) (hrr : responseOf bs = some rr) :
    QueryRel L g 2 (.clc rr) (pre ++ [e]) := by
  have hd := effAddr_b32 (L := L) (g := g) hr hb
  change effAddr L g t .shared base 0 = .ok (respLoc L g) at hd
  have hm := memTmpl_acquire (A := Prod) (L := L) (g := g) (t := t) (sp := .shared)
    (base := base) (w := 32) (d := dst)
    (a := { kind := .load, space := some (.shared .cta), sem := .acquire, scope := some .cta,
            elem := .int .b 128, addr := ⟨.reg base 32, 0⟩, dsts := [some dst] })
    rfl rfl rfl rfl rfl rfl
  simp only [eventTmpl, hm, DType.width, acquireLoadTmpl, loadTmpl, hd, hsub, bind,
    Except.bind] at hf
  have hacc : a.loc = respLoc L g ∧ a.size = 16 := by
    cases helem : elemAcc (respLoc L g) (128 / 8) [dst].length 0 with
    | error f =>
      simp only [helem, Fires] at hf
      rw [hf.1] at hk
      cases hk
    | ok a' =>
      simp only [helem, Bool.false_eq_true, ↓reduceIte, Fires] at hf
      obtain ⟨_, _, he, -⟩ := hf
      rw [he] at hk
      cases hk
      unfold elemAcc at helem
      split_ifs at helem
      all_goals cases helem
      all_goals exact ⟨rfl, rfl⟩
  obtain ⟨epc, ek⟩ := e
  simp only at hk
  subst hk
  exact QueryRel.read hq hacc.1 hacc.2 hrr

theorem QueryRel.next {v : Value} {es : List Event} (h : QueryRel L g 2 v es) (e : Event) :
    QueryRel L g 3 v (es ++ [e]) := by
  refine ⟨(fun h => nomatch h), fun _ => ?_⟩
  obtain ⟨j, pc, p, acq, sc, pcr, a, bs, rr, hj, hw, hr, ha, hs, hres, hv⟩ := h.2 (le_refl _)
  have hl : j + 1 < es.length := by omega
  refine ⟨j, pc, p, acq, sc, pcr, a, bs, rr, by simp; omega, ?_, ?_, ha, hs, hres, hv⟩
  · rw [List.getElem?_append_left (by omega)]; exact hw
  · rw [List.getElem?_append_left hl]; exact hr

namespace Loader
/-- The role's stage of a CLC response. -/
@[expose]
def D.clcStage (d : D) : Nat :=
  match d.site with | .clcLoad => 1 | .clcStatus => 2 | .clcFirst => 3 | _ => 0

theorem query_step (hpre : Pre P L mem0) {d d' : D} {t : TState} {ins : Instr} {e : Event}
    {o : Option TState} {pre : List Event} (hat : AtD L g d t)
    (hc : kernel.code[d.site.pc]? = some ins)
    (hf : Fires d.site.pc (eventTmpl Prod L g t ins.op) e o) (hn : next L g d e = some (some d'))
    (hq : QueryRel L g d.clcStage d.resp pre) :
    QueryRel L g d'.clcStage d'.resp (pre ++ [e]) := by
  have hbase := hpre.sharedRange
  unfold sharedBytes at hbase
  obtain ⟨site, m, n, q, cp, resp, x⟩ := d
  cases site
  case clcWait =>
    obtain ⟨p, ok, acq, sc, -, rfl⟩ := clcWait_event hpre rfl hat hc hf
    simp only [next] at hn
    cases ok <;> simp only [Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hn <;>
      subst hn <;> simp only [D.clcStage]
    · exact QueryRel.zero
    · exact QueryRel.poll
  case clcLoad =>
    obtain rfl := Option.some.inj (hc.symm.trans Cert.Shard1.code_load_0)
    have hr : t.regs 814 = some (PTX.V5.Core.b32 (L.sharedBase + 144)) := hat.2.2.2.2.2.2
    rcases fires_ldAcquire_kind hf with ⟨a, bs, hk⟩ | ⟨f, hk⟩
    · simp only [next, hk, Option.map_eq_some_iff, Option.some.injEq] at hn
      obtain ⟨rr, hrr, rfl⟩ := hn
      exact QueryRel.readOf hq hf hat.2.1 (by omega) hr hk hrr
    · simp [next, hk] at hn
  case clcStatus =>
    simp only [next] at hn
    split at hn
    · simp only [Option.some.injEq] at hn
      subst hn
      split_ifs <;> simp only [D.clcStage]
      · exact QueryRel.next hq _
      · exact QueryRel.zero
    · cases hn
  all_goals clear hat hc hf
  all_goals simp only [next, endOfTrip] at hn
  clc_sweep hn
  all_goals simp only [D.clcStage]
  all_goals exact QueryRel.zero

/-- A query is at the clcStatus or clcFirst site, and reports the response in the role's
response register. -/
theorem query_site {d : D} {t : TState} {ins : Instr} {e : Event} {o : Option TState}
    (hat : AtD L g d t) (hc : kernel.code[d.site.pc]? = some ins)
    (hf : Fires d.site.pc (eventTmpl Prod L g t ins.op) e o) {q : ClcQuery} {rr : ClcResponse}
    (hk : e.kind = .clcQuery q rr) :
    (d.clcStage = 2 ∨ d.clcStage = 3) ∧ ∀ r0, d.resp = .clc r0 → rr = r0 := by
  have hqop := fires_query_op hf hk
  obtain ⟨site, m, n, q, cp, resp, x⟩ := d
  have hall := loader_notQuery_all site
  cases site
  case clcStatus =>
    obtain rfl := Option.some.inj (hc.symm.trans Cert.Shard1.code_clc_0)
    have hR : t.regs 973 = some resp := hat.2.2.2.2.2.2
    exact ⟨.inl rfl, fun r0 hres => by
      simp only at hres; subst hres; exact fires_clcQuery_value hR hf _ _ hk⟩
  case clcFirst =>
    obtain rfl := Option.some.inj (hc.symm.trans Cert.Shard1.code_clc_1)
    have hR : t.regs 973 = some resp := hat.2.2.2.2.2.2.1
    exact ⟨.inr rfl, fun r0 hres => by
      simp only at hres; subst hres; exact fires_clcQuery_value hR hf _ _ hk⟩
  all_goals
    specialize hall (by simp) (by simp)
    change kernel.code[Ref.refPcs.loaderPc _]? = some ins at hc
    simp [hc, hqop] at hall
end Loader

namespace Mma
/-- The role's stage of a CLC response. -/
@[expose]
def D.clcStage (d : D) : Nat :=
  match d.site with | .clcLoad => 1 | .clcStatus => 2 | .clcFirst => 3 | _ => 0

theorem query_step (hpre : Pre P L mem0) {d d' : D} {t : TState} {ins : Instr} {e : Event}
    {o : Option TState} {pre : List Event} (hat : AtD L g d t)
    (hc : kernel.code[d.site.pc]? = some ins)
    (hf : Fires d.site.pc (eventTmpl Prod L g t ins.op) e o) (hn : next L g d e = some (some d'))
    (hq : QueryRel L g d.clcStage d.resp pre) :
    QueryRel L g d'.clcStage d'.resp (pre ++ [e]) := by
  have hbase := hpre.sharedRange
  unfold sharedBytes at hbase
  obtain ⟨site, w, q, fp, ap, cp, resp, x⟩ := d
  cases site
  case clcWait =>
    obtain ⟨p, ok, acq, sc, -, rfl⟩ := clcWait_event hpre rfl hat hc hf
    simp only [next] at hn
    cases ok <;> simp only [Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hn <;>
      subst hn <;> simp only [D.clcStage]
    · exact QueryRel.zero
    · exact QueryRel.poll
  case clcLoad =>
    obtain rfl := Option.some.inj (hc.symm.trans Cert.Shard3.code_load_2)
    have hr : t.regs 851 = some (PTX.V5.Core.b32 (L.sharedBase + 144)) := hat.2.2.2.2.2.2
    rcases fires_ldAcquire_kind hf with ⟨a, bs, hk⟩ | ⟨f, hk⟩
    · simp only [next, hk, Option.map_eq_some_iff, Option.some.injEq] at hn
      obtain ⟨rr, hrr, rfl⟩ := hn
      exact QueryRel.readOf hq hf hat.2.1 (by omega) hr hk hrr
    · simp [next, hk] at hn
  case clcStatus =>
    simp only [next] at hn
    split at hn
    · simp only [Option.some.injEq] at hn
      subst hn
      split_ifs <;> simp only [D.clcStage]
      · exact QueryRel.next hq _
      · exact QueryRel.zero
    · cases hn
  all_goals clear hat hc hf
  all_goals simp only [next, endOfTrip] at hn
  clc_sweep hn
  all_goals simp only [D.clcStage]
  all_goals exact QueryRel.zero

/-- A query is at the clcStatus or clcFirst site, and reports the response in the role's
response register. -/
theorem query_site {d : D} {t : TState} {ins : Instr} {e : Event} {o : Option TState}
    (hat : AtD L g d t) (hc : kernel.code[d.site.pc]? = some ins)
    (hf : Fires d.site.pc (eventTmpl Prod L g t ins.op) e o) {q : ClcQuery} {rr : ClcResponse}
    (hk : e.kind = .clcQuery q rr) :
    (d.clcStage = 2 ∨ d.clcStage = 3) ∧ ∀ r0, d.resp = .clc r0 → rr = r0 := by
  have hqop := fires_query_op hf hk
  obtain ⟨site, w, q, fp, ap, cp, resp, x⟩ := d
  have hall := mma_notQuery_all site
  cases site
  case clcStatus =>
    obtain rfl := Option.some.inj (hc.symm.trans Cert.Shard3.code_clc_5)
    have hR : t.regs 975 = some resp := hat.2.2.2.2.2.2
    exact ⟨.inl rfl, fun r0 hres => by
      simp only at hres; subst hres; exact fires_clcQuery_value hR hf _ _ hk⟩
  case clcFirst =>
    obtain rfl := Option.some.inj (hc.symm.trans Cert.Shard3.code_clc_6)
    have hR : t.regs 975 = some resp := hat.2.2.2.2.2.2.1
    exact ⟨.inr rfl, fun r0 hres => by
      simp only at hres; subst hres; exact fires_clcQuery_value hR hf _ _ hk⟩
  all_goals
    specialize hall (by simp) (by simp)
    change kernel.code[Ref.refPcs.mmaPc _]? = some ins at hc
    simp [hc, hqop] at hall
end Mma

namespace Scheduler
/-- The role's stage of a CLC response. -/
@[expose]
def D.clcStage (d : D) : Nat :=
  match d.site with | .clcLoad => 1 | .clcStatus => 2 | .clcFirst => 3 | _ => 0

theorem query_step (hpre : Pre P L mem0) {d d' : D} {t : TState} {ins : Instr} {e : Event}
    {o : Option TState} {pre : List Event} (hi : Inv d) (hat : AtD L g d t)
    (hc : kernel.code[d.site.pc]? = some ins)
    (hf : Fires d.site.pc (eventTmpl Prod L g t ins.op) e o) (hn : next L g d e = some (some d'))
    (hq : QueryRel L g d.clcStage d.resp pre) :
    QueryRel L g d'.clcStage d'.resp (pre ++ [e]) := by
  have hbase := hpre.sharedRange
  unfold sharedBytes at hbase
  obtain ⟨site, ap, cp, resp, x⟩ := d
  cases site
  case clcWait =>
    obtain ⟨ok, acq, sc, rfl⟩ := clcWait_event hpre hi rfl hat hc hf
    simp only [next] at hn
    cases ok <;> simp only [Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hn <;>
      subst hn <;> simp only [D.clcStage]
    · exact QueryRel.zero
    · exact QueryRel.poll
  case clcLoad =>
    obtain rfl := Option.some.inj (hc.symm.trans Cert.Shard2.code_load_1)
    have hr : t.regs 640 = some (PTX.V5.Core.b32 (L.sharedBase + 144)) := hat.2.2.2.2.2.2.1
    rcases fires_ldAcquire_kind hf with ⟨a, bs, hk⟩ | ⟨f, hk⟩
    · simp only [next, hk, Option.map_eq_some_iff, Option.some.injEq] at hn
      obtain ⟨rr, hrr, rfl⟩ := hn
      exact QueryRel.readOf hq hf hat.2.1 (by omega) hr hk hrr
    · simp [next, hk] at hn
  case clcStatus =>
    simp only [next] at hn
    split at hn
    · simp only [Option.some.injEq] at hn
      subst hn
      split_ifs <;> simp only [D.clcStage]
      · exact QueryRel.next hq _
      · exact QueryRel.zero
    · cases hn
  all_goals clear hat hc hf
  all_goals simp only [next, loopHead] at hn
  clc_sweep hn
  all_goals simp only [D.clcStage]
  all_goals exact QueryRel.zero

/-- A query is at the clcStatus or clcFirst site, and reports the response in the role's
response register. -/
theorem query_site {d : D} {t : TState} {ins : Instr} {e : Event} {o : Option TState}
    (hat : AtD L g d t) (hc : kernel.code[d.site.pc]? = some ins)
    (hf : Fires d.site.pc (eventTmpl Prod L g t ins.op) e o) {q : ClcQuery} {rr : ClcResponse}
    (hk : e.kind = .clcQuery q rr) :
    (d.clcStage = 2 ∨ d.clcStage = 3) ∧ ∀ r0, d.resp = .clc r0 → rr = r0 := by
  have hqop := fires_query_op hf hk
  obtain ⟨site, ap, cp, resp, x⟩ := d
  have hall := sched_notQuery_all site
  cases site
  case clcStatus =>
    obtain rfl := Option.some.inj (hc.symm.trans Cert.Shard2.code_clc_3)
    have hR : t.regs 971 = some resp := hat.2.2.2.2.2.2.1
    exact ⟨.inl rfl, fun r0 hres => by
      simp only at hres; subst hres; exact fires_clcQuery_value hR hf _ _ hk⟩
  case clcFirst =>
    obtain rfl := Option.some.inj (hc.symm.trans Cert.Shard2.code_clc_4)
    have hR : t.regs 971 = some resp := hat.2.2.2.2.2.2.1
    exact ⟨.inr rfl, fun r0 hres => by
      simp only at hres; subst hres; exact fires_clcQuery_value hR hf _ _ hk⟩
  all_goals
    specialize hall (by simp) (by simp)
    change kernel.code[Ref.refPcs.schedPc _]? = some ins at hc
    simp [hc, hqop] at hall
end Scheduler

namespace Consumer
/-- The role's stage of a CLC response. -/
@[expose]
def D.clcStage (d : D) : Nat :=
  match d.site with | .clcLoad => 1 | .clcStatus => 2 | .clcFirst => 3 | _ => 0

theorem query_step (hpre : Pre P L mem0) {d d' : D} {t : TState} {ins : Instr} {e : Event}
    {o : Option TState} {pre : List Event} (hat : (code L g).AtD (.inr (.cons d)) t)
    (hc : kernel.code[d.site.pc]? = some ins)
    (hf : Fires d.site.pc (eventTmpl Prod L g t ins.op) e o) (hn : next L g d e = some (some d'))
    (hq : QueryRel L g d.clcStage d.resp pre) :
    QueryRel L g d'.clcStage d'.resp (pre ++ [e]) := by
  have hbase := hpre.sharedRange
  unfold sharedBytes at hbase
  obtain ⟨site, mm, n, m', n', cp, ap, resp, x, acc, base⟩ := d
  cases site
  case clcWait =>
    obtain ⟨p, ok, acq, sc, -, rfl⟩ := clcWait_event hpre rfl hat hc hf
    simp only [next] at hn
    cases ok <;> simp only [Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hn <;>
      subst hn <;> simp only [D.clcStage]
    · exact QueryRel.zero
    · exact QueryRel.poll
  case clcLoad =>
    obtain rfl := Option.some.inj (hc.symm.trans Cert.Shard4.code_load_3)
    have hr : t.regs 142 = some (PTX.V5.Core.b32 (L.sharedBase + 144)) := by
      have hreg : rClcLoadAddr = 142 := by decide +kernel
      rw [← hreg]; exact hat.2.2.2.2.2.2.2.1
    rcases fires_ldAcquire_kind hf with ⟨a, bs, hk⟩ | ⟨f, hk⟩
    · simp only [next, hk, Option.map_eq_some_iff, Option.some.injEq] at hn
      obtain ⟨rr, hrr, rfl⟩ := hn
      exact QueryRel.readOf hq hf hat.2.1 (by omega) hr hk hrr
    · simp [next, hk] at hn
  case clcStatus =>
    simp only [next] at hn
    split at hn
    · simp only [Option.some.injEq] at hn
      subst hn
      split_ifs <;> simp only [D.clcStage]
      · exact QueryRel.next hq _
      · exact QueryRel.zero
    · cases hn
  all_goals clear hat hc hf
  all_goals simp only [next] at hn
  clc_sweep hn
  all_goals simp only [D.clcStage]
  all_goals exact QueryRel.zero

/-- A query is at the clcStatus or clcFirst site, and reports the response in the role's
response register. -/
theorem query_site {d : D} {t : TState} {ins : Instr} {e : Event} {o : Option TState}
    (hat : (code L g).AtD (.inr (.cons d)) t) (hc : kernel.code[d.site.pc]? = some ins)
    (hf : Fires d.site.pc (eventTmpl Prod L g t ins.op) e o) {q : ClcQuery} {rr : ClcResponse}
    (hk : e.kind = .clcQuery q rr) :
    (d.clcStage = 2 ∨ d.clcStage = 3) ∧ ∀ r0, d.resp = .clc r0 → rr = r0 := by
  have hqop := fires_query_op hf hk
  obtain ⟨site, mm, n, m', n', cp, ap, resp, x, acc, base⟩ := d
  have hall := cons_notQuery_all site
  cases site
  case clcStatus =>
    obtain rfl := Option.some.inj (hc.symm.trans Cert.Shard4.code_clc_7)
    have hR : t.regs 969 = some resp := by
      have hreg : rClcResp = 969 := by decide +kernel
      rw [← hreg]; exact hat.2.2.2.2.2.2.2.1
    exact ⟨.inl rfl, fun r0 hres => by
      simp only at hres; subst hres; exact fires_clcQuery_value hR hf _ _ hk⟩
  case clcFirst =>
    obtain rfl := Option.some.inj (hc.symm.trans Cert.Shard4.code_clc_8)
    have hR : t.regs 969 = some resp := by
      have hreg : rClcResp = 969 := by decide +kernel
      rw [← hreg]; exact hat.2.2.2.2.2.2.2.1
    exact ⟨.inr rfl, fun r0 hres => by
      simp only at hres; subst hres; exact fires_clcQuery_value hR hf _ _ hk⟩
  all_goals
    specialize hall (by simp) (by simp)
    change kernel.code[Ref.refPcs.consPc _]? = some ins at hc
    simp [hc, hqop] at hall
end Consumer

/-- Each role's stage of a CLC response. -/
@[expose]
def Prologue.Role.clcStage : Prologue.Role → Nat
  | .loader l => l.clcStage
  | .mma m => m.clcStage
  | .sched s => s.clcStage
  | .cons c => c.clcStage

/-- The response a role holds. -/
@[expose]
def Prologue.Role.resp : Prologue.Role → Value
  | .loader l => l.resp
  | .mma m => m.resp
  | .sched s => s.resp
  | .cons c => c.resp

/-- The response relation along a thread's run: nothing in the prologue. -/
@[expose]
def QueryInv (L : Launch) (g : Nat) : ThreadD → List Event → Prop
  | .inl _, _ => True
  | .inr r, es => QueryRel L g r.clcStage r.resp es

/-- A role's first state holds no response. -/
theorem Prologue.clc_stage_start {p : Prologue.D} {e : Event} {r : Prologue.Role}
    (hn : Prologue.next L g p e = some (some (.inr r))) : r.clcStage = 0 := by
  cases r with
  | loader l => rcases Prologue.next_loader hn with rfl | rfl <;>
      simp [Prologue.Role.clcStage, Loader.D.clcStage, Prologue.loaderStart, Prologue.loaderIdle]
  | mma m => rcases Prologue.next_mma hn with h | h <;>
      simp [Prologue.Role.clcStage, Mma.D.clcStage, h]
  | sched s => rw [Prologue.next_sched hn]; simp [Prologue.Role.clcStage, Scheduler.D.clcStage,
      Prologue.schedStart]
  | cons c => rw [Prologue.next_cons hn]; simp [Prologue.Role.clcStage, Consumer.D.clcStage,
      Prologue.consStart]

/-- Along a thread's run each role relates its stage and response to its trace (`QueryInv`). -/
theorem queryInv (hpre : Pre P L mem0) (hg : g < L.threads) {es : List Event}
    (htr : (code L g).toMachine.Trace (some (code L g).init) es) :
    ∀ j d, (code L g).toMachine.after (some (code L g).init) (es.take j) = some (some d) →
      QueryInv L g d (es.take j) := by
  refine SiteMachine.run_inv (sound hpre hg) htr (QueryInv L g) trivial ?_ (.inl rfl)
  intro d d' pre e t ins o hq hat hinv hc hf hn
  rcases d with p | (l | m | sd | cs)
  · change Prologue.next L g p e = some (some d') at hn
    rcases d' with p' | r'
    · trivial
    · change QueryRel L g r'.clcStage r'.resp (pre ++ [e])
      rw [Prologue.clc_stage_start hn]
      exact QueryRel.zero
  · obtain ⟨l', hl, rfl⟩ := next_of_loader hn
    exact Loader.query_step hpre hat hc hf hl hq
  · obtain ⟨m', hm, rfl⟩ := next_of_mma hn
    exact Mma.query_step hpre hat hc hf hm hq
  · obtain ⟨s', hs, rfl⟩ := next_of_sched hn
    exact Scheduler.query_step hpre hinv.1 hat hc hf hs hq
  · obtain ⟨c', hc', rfl⟩ := next_of_cons hn
    exact Consumer.query_step hpre hat hc hf hc' hq

/-- A role's query reports the response its thread read from its CTA's response buffer right
after its latest successful poll of the response barrier, two or three events before. -/
theorem clc_query {X : Execution} (hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X)
    (hg : g < L.threads) {k : Nat} {e : Event} (he : X.get (g, k) = some e) {r : Prologue.Role}
    (hσ : (code L g).toMachine.after (some (code L g).init) ((X.tr g).take k) =
    some (some (.inr r)))
    {q : ClcQuery} {rr : ClcResponse} (hk : e.kind = .clcQuery q rr) :
    ∃ j pc p acq sc pcr, ∃ a : Acc, ∃ bs, k ≤ j + 3 ∧ j + 2 ≤ k ∧
      X.get (g, j) = some ⟨pc, .wait (clcResp L g) p true acq sc⟩ ∧
      X.get (g, j + 1) = some ⟨pcr, .rd a bs⟩ ∧
      a.loc = respLoc L g ∧ a.size = 16 ∧ responseOf bs = some rr := by
  have htr := V5.Frame.trace (fun _ => sound hpre) hX hg
  obtain ⟨t, ins, o, hat, hinv, hc, hfire⟩ :=
    V5.Frame.fired_site (fun _ => sound hpre) hX he hσ (.inl rfl)
  have hrel : QueryRel L g r.clcStage r.resp ((X.tr g).take k) := queryInv hpre hg htr k _ hσ
  have hsite : (r.clcStage = 2 ∨ r.clcStage = 3) ∧ ∀ r0, r.resp = .clc r0 → rr = r0 := by
    rcases r with l | m | sd | cs
    · exact Loader.query_site hat hc hfire hk
    · exact Mma.query_site hat hc hfire hk
    · exact Scheduler.query_site hat hc hfire hk
    · exact Consumer.query_site hat hc hfire hk
  obtain ⟨j, pc, p, acq, sc, pcr, a, bs, rr0, hj, hw, hr, ha, hs, hres, hv⟩ :=
    hrel.2 (by rcases hsite.1 with h | h <;> omega)
  have hk' : k ≤ (X.tr g).length := (List.getElem?_eq_some_iff.mp he).1.le
  simp only [List.length_take, Nat.min_eq_left hk'] at hj
  have hrr := hsite.2 rr0 hv
  subst hrr
  refine ⟨j, pc, p, acq, sc, pcr, a, bs, by rcases hsite.1 with h | h <;> omega,
    by rcases hsite.1 with h | h <;> omega, ?_, ?_, ha, hs, hres⟩
  · rw [List.getElem?_take_of_lt (by omega)] at hw
    exact hw
  · rw [List.getElem?_take_of_lt (by omega)] at hr
    exact hr

/-- Only a role queries a response: the prologue has no query site. -/
theorem query_role {X : Execution} (hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X)
    (hg : g < L.threads) {k : Nat} {e : Event} (he : X.get (g, k) = some e) {d : ThreadD}
    (hσ : (code L g).toMachine.after (some (code L g).init) ((X.tr g).take k) = some (some d))
    {q : ClcQuery} {rr : ClcResponse} (hk : e.kind = .clcQuery q rr) : ∃ r, d = .inr r := by
  obtain ⟨o, hf⟩ := (V5.Frame.trace (fun _ => sound hpre) hX hg).fired_at he hσ
  obtain ⟨t, ins, -, -, hc, hfire⟩ := SiteMachine.fired_site (sound hpre hg) hf (.inl rfl)
  rcases d with ⟨site, w⟩ | r
  · exfalso
    have hqop := fires_query_op hfire hk
    have hall := pro_notQuery_all site
    change kernel.code[Ref.refPcs.proPc site]? = some ins at hc
    simp [hc, hqop] at hall
  · exact ⟨r, rfl⟩
end
end PTX.Kernels.Fp16Gemm8192.Proof

/-! ## ConsumerExit -/
namespace PTX.Kernels.Fp16Gemm8192.Proof
open PTX PTX.Proof PTX.V5 PTX.V5.Core PTX.V5.Domain
noncomputable section
/-- Whether an instruction returns or exits. -/
@[expose]
def retOp : Op → Bool
  | .ret | .exit => true
  | _ => false

/-- The kernel returns or exits only at its exit site (decided on the code). -/
theorem kernel_ret_pcs : OpPcs kernel.code retOp [Loader.Site.exit.pc] = true :=
  OpPcsFast.opPcs (by decide +kernel)

theorem ret_pc {pc : Nat} {ins : Instr} (hc : kernel.code[pc]? = some ins)
    (hq : ins.op = .ret ∨ ins.op = .exit) : pc ∈ [Loader.Site.exit.pc] :=
  OpPcs.mem kernel_ret_pcs hc (by rcases hq with hq | hq <;> rw [hq] <;> rfl)

/-- A successful poll of the CTA's response barrier followed by the read of a response that
claims no CTA. -/
@[expose]
def FailRead (L : Launch) (g : Nat) (es : List Event) : Prop :=
  ∃ j pc p acq sc pcr, ∃ src : Acc, ∃ bs rr,
    es[j]? = some ⟨pc, .wait (clcResp L g) p true acq sc⟩ ∧ es[j + 1]? = some ⟨pcr, .rd src bs⟩ ∧
    src.loc = respLoc L g ∧ src.size = 16 ∧ responseOf bs = some rr ∧ ¬ Loader.claims rr

variable {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat}
theorem FailRead.snoc {es : List Event} (h : FailRead L g es) (e : Event) :
    FailRead L g (es ++ [e]) := by
  obtain ⟨j, pc, p, acq, sc, pcr, src, bs, rr, hw, hr, h1, h2, h3, h4⟩ := h
  have hl : j + 1 < es.length := (List.getElem?_eq_some_iff.mp hr).1
  refine ⟨j, pc, p, acq, sc, pcr, src, bs, rr, ?_, ?_, h1, h2, h3, h4⟩
  · rw [List.getElem?_append_left (by omega)]; exact hw
  · rw [List.getElem?_append_left hl]; exact hr

/-- The read the query relation holds at stage 2 or 3, of a response that claims no CTA. -/
theorem QueryRel.failRead {n : Nat} {v : Value} {es : List Event} (h : QueryRel L g n v es)
    (hn : 2 ≤ n) {r : ClcResponse} (hv : ∀ r0, v = .clc r0 → r = r0) (hr : ¬ Loader.claims r)
    (e : Event) : FailRead L g (es ++ [e]) := by
  obtain ⟨j, pc, p, acq, sc, pcr, a, bs, rr, hj, hw, hrd, ha, hs, hres, hvv⟩ := h.2 hn
  obtain rfl := hv rr hvv
  exact FailRead.snoc ⟨j, pc, p, acq, sc, pcr, a, bs, r, hw, hrd, ha, hs, hres, hr⟩ e

namespace Consumer
/-- From the query that finds no CTA to the exit. -/
@[expose]
def D.doomed (d : D) : Prop := match d.site with
  | .setMaxReg | .clcWait | .clcLoad | .clcStatus | .clcFirst => False
  | .finalDrain | .exitArrive | .exitWait | .relinquish | .ldBase | .dealloc | .exit => True
  | _ => d.x = Loader.none32

/-- Find a site from its position being in a list: `simp` names the site at a position of the
list, and `decide` rules out every other site whose position is in it. -/
macro "site_of_pc " d:ident hpc:ident : tactic => `(tactic| (
  obtain ⟨site, mm, n, m', n', cp, ap, resp, x, acc, base⟩ := $d:ident
  simp only at $hpc:ident ⊢
  cases site
  all_goals first
    | (exfalso; revert $hpc:ident; simp only [Site.pc]; decide +revert)
    | (simp; done)))

theorem exit_step {d d' : D} {t : TState} {ins : Instr} {e : Event} {o : Option TState}
    {pre : List Event} (hat : (code L g).AtD (.inr (.cons d)) t)
    (hc : kernel.code[d.site.pc]? = some ins)
    (hf : Fires d.site.pc (eventTmpl Prod L g t ins.op) e o) (hn : next L g d e = some (some d'))
    (hq : QueryRel L g d.clcStage d.resp pre) (hx : d.doomed → FailRead L g pre) :
    d'.doomed → FailRead L g (pre ++ [e]) := by
  intro hd
  obtain ⟨site, mm, n, m', n', cp, ap, resp, x, acc, base⟩ := d
  cases site
  case clcStatus =>
    simp only [next] at hn
    split at hn
    · rename_i q r hk
      simp only [Option.some.injEq] at hn
      subst hn
      have hv := (query_site hat hc hf hk).2
      cases hs : r.firstCta.isSome
      · simp only [hs, Bool.false_eq_true, ↓reduceIte] at hd
        have hnone : r.firstCta = none := by simpa using hs
        exact QueryRel.failRead hq (by simp [D.clcStage]) hv (by simp [Loader.claims, hnone]) e
      · simp [hs, D.doomed] at hd
    · cases hn
  case clcFirst =>
    simp only [next] at hn
    split at hn
    · rename_i q r hk
      simp only [Option.some.injEq] at hn
      subst hn
      have hv := (query_site hat hc hf hk).2
      simp only [D.doomed] at hd
      exact QueryRel.failRead hq (by simp [D.clcStage]) hv (by simp [Loader.claims, hd]) e
    · cases hn
  all_goals refine FailRead.snoc (hx ?_) e
  all_goals clear hx hq hat hc hf
  all_goals simp only [next] at hn
  clc_sweep hn
  all_goals simp_all [D.doomed]

/-- A consumer exits only at its exit site. -/
theorem exit_site {d : D} {t : TState} {ins : Instr} {e : Event} {o : Option TState}
    (hc : kernel.code[d.site.pc]? = some ins)
    (hf : Fires d.site.pc (eventTmpl Prod L g t ins.op) e o) (hk : e.kind = .exit) :
    d.site = .exit := by
  have hpc := ret_pc hc (fires_exit_op hf hk)
  clear hc hf hk
  site_of_pc d hpc
end Consumer

/-- Only a role exits: the prologue has no exit site. -/
theorem exit_role {X : Execution} (hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X)
    (hg : g < L.threads) {k : Nat} {e : Event} (he : X.get (g, k) = some e) {d : ThreadD}
    (hσ : (code L g).toMachine.after (some (code L g).init) ((X.tr g).take k) = some (some d))
    (hk : e.kind = .exit) : ∃ r, d = .inr r := by
  obtain ⟨o, hf⟩ := (V5.Frame.trace (fun _ => sound hpre) hX hg).fired_at he hσ
  obtain ⟨t, ins, -, -, hc, hfire⟩ := SiteMachine.fired_site (sound hpre hg) hf (.inl rfl)
  rcases d with ⟨site, w⟩ | r
  · exfalso; have hpc := ret_pc hc (fires_exit_op hfire hk)
    clear hc hfire hf hσ
    change Ref.refPcs.proPc site ∈ [Ref.refPcs.loaderPc .exit] at hpc
    revert hpc
    cases site with
    | init i => revert i; decide
    | _ => decide
  · exact ⟨r, rfl⟩
end
end PTX.Kernels.Fp16Gemm8192.Proof

/-! ## ExitSite -/
namespace PTX.Kernels.Fp16Gemm8192.Proof
open PTX PTX.Proof PTX.V5 PTX.V5.Core PTX.V5.Domain
noncomputable section
variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}
/-- An exit event is fired from an exit stage of its thread. -/
theorem exit_stage_of_exit (hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X)
    {g k pc : Nat} {d : ThreadD} (he : X.get (g, k) = some ⟨pc, .exit⟩)
    (hσ : V5.Frame.stateAt (code L) X g k = some (some d)) : d.exitOff ≠ none := by
  obtain ⟨t, ins, o, -, -, hc, hfire⟩ :=
    V5.Frame.fired_site (fun _ => sound hpre) hX he hσ (.inl rfl)
  have hp := ret_pc hc (fires_exit_op hfire rfl)
  rcases d with p | (l | m | sd | cs)
  · exfalso
    obtain ⟨site, w⟩ := p
    change site.pc ∈ _ at hp
    cases site <;> simp only [Prologue.Site.pc] at hp <;> clear * - hp <;> revert hp <;>
      decide +revert
  · obtain ⟨site, mm, n, q, cp, r, x⟩ := l
    have hsite : site = .exit := by
      change site.pc ∈ _ at hp
      cases site <;> first | rfl | (exfalso; clear * - hp; revert hp; simp only [Loader.Site.pc];
                                    decide +revert)
    subst hsite
    simp [ThreadD.exitOff, Loader.exitOff]
  · obtain ⟨site, w, q, fp, ap, cp, r, x⟩ := m
    have hsite : site = .exit := by
      change site.pc ∈ _ at hp
      cases site <;> first | rfl | (exfalso; clear * - hp; revert hp; simp only [Mma.Site.pc];
                                    decide +revert)
    subst hsite
    simp [ThreadD.exitOff, Mma.exitOff]
  · obtain ⟨site, ap, cp, r, x⟩ := sd
    have hsite : site = .exit := by
      change site.pc ∈ _ at hp
      cases site <;> first | rfl | (exfalso; clear * - hp; revert hp; simp only [Scheduler.Site.pc];
                                    decide +revert)
    subst hsite
    simp [ThreadD.exitOff, Scheduler.exitOff]
  · obtain ⟨site, mm, n, m', n', cp, ap, resp, x, acc, base⟩ := cs
    have hsite : site = .exit := by
      change site.pc ∈ _ at hp
      cases site <;> first | rfl | (exfalso; clear * - hp; revert hp; simp only [Consumer.Site.pc];
                                    decide +revert)
    subst hsite
    simp [ThreadD.exitOff, Consumer.exitOff]

/-- An exit event is fired from a thread state, which is one of the thread's exit stages. -/
theorem exit_event_state' (hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X)
    {g k pc : Nat} (hg : g < L.threads) (he : X.get (g, k) = some ⟨pc, .exit⟩) :
    ∃ d : ThreadD, V5.Frame.stateAt (code L) X g k = some (some d) ∧ d.exitOff ≠ none := by
  rcases (V5.Frame.trace (fun _ => sound hpre) hX hg).fired he with ⟨τ, -, ha, -⟩ | ⟨-, hub⟩
  · cases τ with
    | none => exact absurd ha (tracked hpre hX g k hg)
    | some d => exact ⟨d, ha, exit_stage_of_exit hpre hX he ha⟩
  · obtain ⟨pc', f, hf⟩ := hub
    cases hf
end
end PTX.Kernels.Fp16Gemm8192.Proof

/-! ## MmaOdd -/
namespace PTX.Kernels.Fp16Gemm8192.Proof
open PTX PTX.Proof PTX.V5 PTX.V5.Core PTX.V5.Domain
noncomputable section
/-- An MMA thread of a non-leader CTA (odd CTA index) polls no CLC response: the state its event
fires from is at the common exit, and only the CLC poll site polls the response barrier. -/
theorem mma_odd_quiet {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}
    (hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X) {g k : Nat} {e : Event}
    {d : ThreadD} (hg : g < L.threads) (he : X.get (g, k) = some e)
    (hσ : V5.Frame.stateAt (code L) X g k = some (some d)) (hm : ∃ m, d = .inr (.mma m))
    (hodd : g / L.block % 2 = 1) :
    ∀ p ok acq sc, e.kind ≠ .wait (Bar.loc L (g / L.block) ⟨.clc, 0, true⟩) p ok acq sc := by
  obtain ⟨m, rfl⟩ := hm
  obtain ⟨_, hfo⟩ := (V5.Frame.trace (fun _ => sound hpre) hX hg).fired_at he hσ
  obtain ⟨t, ins, hat, hinv, hc, hfire⟩ := SiteMachine.fired_site (sound hpre hg) hfo (.inl rfl)
  obtain ⟨hi, -, hlead⟩ : Mma.Inv m ∧ Mma.QReset m ∧ Mma.Lead L g m := hinv
  have hsite : m.site = .exitArrive ∨ m.site = .exitWait ∨ m.site = .exit := by
    rcases hlead with h | h | h | h
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr h)
    · omega
  intro p ok acq sc hk
  have hc' := ((Mma.clc_sites (g := g) hpre hi hat hc hfire).1 p ok acq sc hk).1
  rcases hsite with h | h | h <;> rw [h] at hc' <;> cases hc'
end
end PTX.Kernels.Fp16Gemm8192.Proof
