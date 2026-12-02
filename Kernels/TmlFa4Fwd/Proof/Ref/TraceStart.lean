-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.TmlFa4Fwd.Proof.Ref.Trace
import Kernels.TmlFa4Fwd.Proof.Ref.StartupV5
import Lemmas.V5.Core.Values
import Lemmas.Kernel.ElectSource

public section

/-! # The startup's events (`Ref/TraceStart.lean`)

What the events of a thread's startup (the `.inl` states of `Thread.ctl`) contribute to
`Iface.RingFacts` and `Iface.SchedFacts`:

* `init_kind`: the startup's initialization `n` (sites `init n`) initializes the object
  `initMb n` (the `n`-th of `Iface.Mb.all`) with the arrival count `initCnt n`;
* `rows`: the startup's rows: the only events naming an mbarrier are the initializations, of the
  thread's own CTA, after a won election; no wait, arrival, commit, copy, arrive-on, invalidation,
  `tcgen05` copy, shift or resource operation, CLC request or `setmaxnreg`; the only CTA barrier is
  `bar.sync 0` with no count;
* `init_warp0`, `init_won`: only the lanes of warp 0 that won its elections initialize;
* `init_once`: a thread initializes each object at most once (the startup's sites are visited in
  increasing program order, `pc_lt`);
* `init_all`: a lane of warp 0 at its `bar.sync 0` has made a full-mask election; if it won it,
  it has initialized all 34 objects and then fenced them. -/

namespace PTX.Kernels.TmlFa4Fwd.Proof.TraceStart
open PTX PTX.V5 PTX.V5.Core PTX.Kernels.TmlFa4Fwd.Proof.Arith32
open PTX.Kernels.TmlFa4Fwd.Proof.Thread PTX.Kernels.TmlFa4Fwd.Proof.Iface

noncomputable section

/-! ## 1. The initializations -/

/-- The object of the startup's initialization `n`: the `n`-th object of `Mb.all`. -/
@[expose] def initMb (n : Fin 34) : Mb := Mb.all.getD n.val (.unused 0)

/-- The arrival count of the startup's initialization `n`. -/
@[expose] def initCnt (n : Fin 34) : Nat := (Startup.initCount n).toNat

private def immOff (n : Fin 34) : Nat :=
  match Startup.initBaseOff n with | some _ => 0 | none => (initMb n).off

private def baseOff (n : Fin 34) : Nat :=
  match Startup.initBaseOff n with | some _ => (initMb n).off | none => 0

private def chk (n : Fin 34) : Bool :=
  match kernel.code[Startup.initPc n]? with
  | some ⟨none, .mbarInit r off (.reg c)⟩ =>
    r == Startup.mbarInitAddrAt (Startup.initPc n) && off == (immOff n : Int) &&
      c == Startup.mbarInitCntAt (Startup.initPc n)
  | _ => false

private theorem chk_all : ∀ n : Fin 34, chk n = true := by decide +kernel

private theorem tables : ∀ n : Fin 34,
    (Startup.initBaseOff n = none → Startup.mbarInitAddrAt (Startup.initPc n) =
      Startup.dstRegAt 25) ∧
    (∀ bo, Startup.initBaseOff n = some bo → bo = ((initMb n).off : Int)) ∧
    (initMb n).off < 400 ∧ (initMb n).off % 8 = 0 ∧ baseOff n + immOff n = (initMb n).off ∧
    Startup.initCount n = (initCnt n : Int) ∧ 0 < initCnt n ∧ initCnt n < 2 ^ 20 := by
  decide +kernel

/-- The startup initializes objects of `Mb.all`. -/
theorem initMb_mem (n : Fin 34) : initMb n ∈ Mb.all := by
  unfold initMb
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [Mb.all])]
  exact List.getElem_mem _

/-- Distinct initializations initialize distinct objects. -/
theorem initMb_off_inj : ∀ n n' : Fin 34, (initMb n).off = (initMb n').off → n = n' := by
  decide

/-- The startup's arrival counts are the objects'. -/
theorem initCnt_count : ∀ n : Fin 34, initCnt n = (initMb n).count := by
  decide +kernel

/-- Every object of `Mb.all` is initialized by the startup. -/
theorem mem_initMb : ∀ b ∈ Mb.all, ∃ n : Fin 34, initMb n = b := by
  intro b hb
  simp only [Mb.all, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl
  exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩, ⟨3, rfl⟩, ⟨4, rfl⟩, ⟨5, rfl⟩, ⟨6, rfl⟩, ⟨7, rfl⟩,
    ⟨8, rfl⟩, ⟨9, rfl⟩, ⟨10, rfl⟩, ⟨11, rfl⟩, ⟨12, rfl⟩, ⟨13, rfl⟩, ⟨14, rfl⟩, ⟨15, rfl⟩,
    ⟨16, rfl⟩, ⟨17, rfl⟩, ⟨18, rfl⟩, ⟨19, rfl⟩, ⟨20, rfl⟩, ⟨21, rfl⟩, ⟨22, rfl⟩, ⟨23, rfl⟩,
    ⟨24, rfl⟩, ⟨25, rfl⟩, ⟨26, rfl⟩, ⟨27, rfl⟩, ⟨28, rfl⟩, ⟨29, rfl⟩, ⟨30, rfl⟩, ⟨31, rfl⟩,
    ⟨32, rfl⟩, ⟨33, rfl⟩]

private theorem w32_addi {sb : Nat} {n : Int} {k : Nat} (hn : n = k) (hk : k < 2 ^ 31)
    (h : sb + k < 2 ^ 32) : Startup.w32 (addi (BitVec.ofNat 64 sb) n) = b32 (sb + k) := by
  subst hn; exact congrArg _ (addi_W hk h)

/-- **The startup's initialization `n` initializes `initMb n` with `initCnt n`.** -/
theorem init_kind {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) {g : Nat}
    {s : Startup.D} {n : Fin 34} (hs : s.site = .init n)
    (hx1 : s.x1 = BitVec.ofNat 64 L.sharedBase) {t : TState} (hat : Startup.AtD p L g s t)
    {ins : Instr} (hc : kernel.code[s.site.pc]? = some ins) {e : Event} {o : Option TState}
    (hf : Fires s.site.pc (eventTmpl Assumptions.all L g t ins.op) e o) :
    e.kind = .mbInit ((initMb n).loc L (cta L g)) (initCnt n) := by
  obtain ⟨hT1, hT2, hT3, hT4, hT5, hT6, hT7, hT8⟩ := tables n
  have hsh := hp.shared
  obtain ⟨-, -, -, -, -, hsr⟩ := hat
  simp only [Startup.SiteRegs, hs] at hsr
  obtain ⟨h25, -, -, hcnt, hbase, -⟩ := hsr
  rw [hs] at hc hf
  simp only [Startup.Site.pc] at hc hf
  have hck := chk_all n
  unfold chk at hck
  rw [hc] at hck
  obtain ⟨gd, op⟩ := ins
  -- the instruction's operands
  obtain ⟨r, off, c, rfl, rfl, hr, hoff, hcr⟩ : ∃ r off c, gd = none ∧
      op = .mbarInit r off (.reg c) ∧ r = Startup.mbarInitAddrAt (Startup.initPc n) ∧
      off = (immOff n : Int) ∧ c = Startup.mbarInitCntAt (Startup.initPc n) := by
    split at hck
    · next r off c heq =>
      simp only [Option.some.injEq, Instr.mk.injEq] at heq
      obtain ⟨rfl, rfl⟩ := heq
      simp only [Bool.and_eq_true, beq_iff_eq] at hck
      exact ⟨r, off, c, rfl, rfl, hck.1.1, hck.1.2, hck.2⟩
    · cases hck
  subst hr hoff hcr
  -- the address register holds `sharedBase + baseOff n`
  have hreg : t.regs (Startup.mbarInitAddrAt (Startup.initPc n)) =
      some (b32 (L.sharedBase + baseOff n)) := by
    cases hb : Startup.initBaseOff n with
    | none =>
      rw [hT1 hb, h25, hx1]
      simp only [baseOff, hb, Nat.add_zero]
      rfl
    | some bo =>
      rw [hb] at hbase
      simp only at hbase
      rw [hbase, hx1]
      simp only [baseOff, hb]
      exact congrArg some (w32_addi (hT2 bo hb) (by omega) (by omega))
  have hcnt' : t.regs (Startup.mbarInitCntAt (Startup.initPc n)) = some (b32 (initCnt n)) := by
    rw [hcnt, hT6]
    exact congrArg some (congrArg _ (i32_W (by omega)))
  have hloc : mbarLoc L g t (Startup.mbarInitAddrAt (Startup.initPc n)) (immOff n : Int) =
      .ok ((initMb n).loc L (cta L g)) := by
    have hea := effAddr_shared_off (L := L) (g := g) (k := immOff n) hreg (by omega)
    have hal : (L.sharedBase + baseOff n + immOff n) % 8 = 0 := by omega
    simp only [mbarLoc, hea, bind, Except.bind, hal, ↓reduceIte, pure, Except.pure, Mb.loc,
      Tm.bar, cta]
    congr 2
    omega
  have hrb := readBits_b32 (L := L) (g := g) hcnt' (by omega)
  have hok : 0 < (BitVec.ofNat 64 (initCnt n)).toNat ∧
      (BitVec.ofNat 64 (initCnt n)).toNat < 2 ^ 20 := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact ⟨hT7, hT8⟩
  have htn : (BitVec.ofNat 64 (initCnt n)).toNat = initCnt n := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  simp only [eventTmpl, tmaTmpl, widenMbarScope, ofExec, bind, Except.bind, pure, Except.pure,
    hloc, hrb, hok, and_self, ↓reduceIte] at hf
  by_cases hcl : (Assumptions.all.any fun x => x.clusterScopeMbar t.pc) = true
  · simp only [hcl, ↓reduceIte, Fires] at hf
    rw [hf.1, htn]
  · simp only [hcl, Fires] at hf
    rw [hf.1, htn]

/-! ## 2. The startup's path -/

private def isEI : Startup.Site → Bool
  | .elect _ => true
  | .init _ => true
  | _ => false

private theorem electTab : ∀ j : Fin 16,
    Startup.electPc j < (Startup.firstInit j).pc ∧ Startup.electPc j < (Startup.afterSite j).pc ∧
    Startup.electPc j < (Startup.nonzeroSite j).pc ∧ (Startup.firstInit j).pc ≤ 172 ∧
    (Startup.afterSite j).pc ≤ 172 ∧ (Startup.nonzeroSite j).pc ≤ 172 ∧
    (∀ n, Startup.afterSite j ≠ .init n) ∧ (∀ n, Startup.nonzeroSite j ≠ .init n) ∧
    isEI (Startup.firstInit j) = true ∧ 46 ≤ Startup.electPc j ∧
    (∀ n : Fin 34, Startup.initPc n < (Startup.firstInit j).pc →
      Startup.initPc n < Startup.electPc j) := by
  decide

private theorem initTab : ∀ n : Fin 34,
    46 < Startup.initPc n ∧ Startup.initPc n < 172 ∧
    (∀ n', Startup.initSucc n = .init n' → Startup.initPc n < Startup.initPc n' ∧
      ∀ n'' : Fin 34, Startup.initPc n'' < Startup.initPc n' →
        Startup.initPc n'' ≤ Startup.initPc n) ∧
    (∀ j, Startup.initSucc n = .elect j → Startup.initPc n < (Startup.afterSite j).pc ∧
      Startup.initPc n < (Startup.nonzeroSite j).pc ∧
      ∀ n'' : Fin 34, Startup.initPc n'' < (Startup.afterSite j).pc →
        Startup.initPc n'' ≤ Startup.initPc n) ∧
    ((∃ n', Startup.initSucc n = .init n') ∨ ∃ j, Startup.initSucc n = .elect j) := by
  decide

private theorem scmpi_warp : ∀ w : Fin 16,
    scmpi .ne .b (BitVec.ofNat 64 w.val) 0 = decide (w.val ≠ 0) := by
  decide

private theorem enterOf_pc (s : Startup.D) : 179 ≤ (Startup.enterOf s).site.pc := by
  unfold Startup.enterOf; split_ifs <;> simp [Startup.Site.pc, Startup.Entry.pc]

private theorem warp_lt {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) (g : Nat) :
    Thread.warp L g < 16 := by
  have hb := hp.block
  have := Nat.mod_lt g (show 0 < L.block by omega)
  unfold Thread.warp; omega

/-- **Every startup step moves forward in the code.** -/
theorem succ_pc {L : Launch} {g : Nat} {s s' : Startup.D} {e : Event}
    (hn : Startup.succ L g s e = some (some s')) : s.site.pc < s'.site.pc := by
  unfold Startup.succ at hn
  rcases s with ⟨site, x1, x2, x3⟩
  cases site with
  | sh j =>
    simp only at hn
    split at hn
    · unfold Startup.word32 at hn
      split at hn
      · simp only [Option.some.injEq] at hn
        subst hn
        rcases j with ⟨_ | _ | _ | j, hj⟩
        · simp [Startup.Site.pc]
        · simp [Startup.Site.pc]
        · simp only; split_ifs <;> simp [Startup.Site.pc, Startup.electPc]
        · omega
      · cases hn
    · cases hn
  | elect j =>
    obtain ⟨h1, h2, h3, -⟩ := electTab j
    simp only at hn
    split at hn
    · simp only [Option.some.injEq] at hn
      subst hn
      split_ifs
      · exact h1
      · unfold Startup.afterBlock; split_ifs
        · exact h3
        · exact h2
    · cases hn
  | init n =>
    obtain ⟨-, -, h1, h2, -⟩ := initTab n
    simp only at hn
    split at hn
    · next j hj =>
      simp only [Option.some.injEq] at hn
      subst hn
      unfold Startup.afterBlock; split_ifs
      · exact (h2 j hj).2.1
      · exact (h2 j hj).1
    · next s0 hs0 =>
      simp only [Option.some.injEq] at hn
      subst hn
      obtain ⟨-, -, -, -, h5⟩ := initTab n
      rcases h5 with ⟨n', hn'⟩ | ⟨j, hj⟩
      · simp only [hn']; exact (h1 n' hn').1
      · exact absurd hj (hs0 j)
  | fence =>
    simp only [Option.some.injEq] at hn
    subst hn; simp [Startup.Site.pc]
  | bar =>
    simp only [Option.some.injEq] at hn
    subst hn
    have := enterOf_pc ⟨.bar, x1, x2, x3⟩
    simp only [Startup.Site.pc] at this ⊢
    omega
  | enter r => cases hn

section Path

variable {p : Params} {L : Launch} {m : Mem0} {X : Execution}

/-- **The startup visits its sites in increasing program order.** -/
theorem pc_lt {g j k : Nat} {s1 s2 : Startup.D} (hk : k ≤ (X.tr g).length)
    (h1 : Frame.stateAt (ctl p L) X g j = some (some (.inl s1)))
    (h2 : Frame.stateAt (ctl p L) X g k = some (some (.inl s2))) (hjk : j < k) :
    s1.site.pc < s2.site.pc := by
  induction k generalizing s2 with
  | zero => omega
  | succ k ih =>
    rcases step_of h2 with ⟨hl, -⟩ | ⟨σ, e, hσ, -, hn⟩
    · omega
    cases σ with
    | inr a => exact (br_next_inr_inl (d := a.2) hn).elim
    | inl s0 =>
      have hst := succ_pc (br_next_inl_inl hn).1
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hjk) with rfl | hlt
      · rw [h1] at hσ
        simp only [Option.some.injEq, Sum.inl.injEq] at hσ
        subst hσ; exact hst
      · exact (ih (by omega) hσ hlt).trans hst

/-- Thread `g` won a full-mask election before its event `k`. -/
@[expose] def WonBefore (L : Launch) (X : Execution) (g k : Nat) : Prop :=
  ∃ j < k, ∃ pc inst, X.get (g, j) = some ⟨pc, .elect 4294967295 inst (lane L g)⟩

/-- Thread `g` won a full-mask election. -/
@[expose] def Won (L : Launch) (X : Execution) (g : Nat) : Prop :=
  ∃ j pc inst, X.get (g, j) = some ⟨pc, .elect 4294967295 inst (lane L g)⟩

/-- Thread `g` was at the startup site `σ` before its event `k`. -/
@[expose] def Visited (p : Params) (L : Launch) (X : Execution) (g k : Nat)
    (σ : Startup.Site) : Prop :=
  ∃ i < k, ∃ si : Startup.D, Frame.stateAt (ctl p L) X g i = some (some (.inl si)) ∧ si.site = σ

/-- The startup invariant of thread `g` at a startup state before its event `k`. -/
private def Inv (p : Params) (L : Launch) (X : Execution) (g k : Nat) (s : Startup.D) : Prop :=
  (isEI s.site = true → Thread.warp L g = 0) ∧
  (∀ n, s.site = .init n → WonBefore L X g k) ∧
  (Thread.warp L g = 0 → 46 < s.site.pc →
    ∃ i < k, ∃ pc inst ld, X.get (g, i) = some ⟨pc, .elect 4294967295 inst ld⟩) ∧
  (Won L X g → Thread.warp L g = 0 → ∀ n, Startup.initPc n < s.site.pc →
    Visited p L X g k (.init n)) ∧
  (172 < s.site.pc → Visited p L X g k .fence)

private theorem mkInv {g k : Nat} {s : Startup.D}
    (h1 : isEI s.site = true → Thread.warp L g = 0)
    (h2 : ∀ n, s.site = .init n → WonBefore L X g k)
    (h3 : Thread.warp L g = 0 → 46 < s.site.pc →
      ∃ i < k, ∃ pc inst ld, X.get (g, i) = some ⟨pc, .elect 4294967295 inst ld⟩)
    (h4 : Won L X g → Thread.warp L g = 0 → ∀ n, Startup.initPc n < s.site.pc →
      Visited p L X g k (.init n))
    (h5 : 172 < s.site.pc → Visited p L X g k .fence) : Inv p L X g k s :=
  ⟨h1, h2, h3, h4, h5⟩

private theorem visited_mono {g k : Nat} {σ : Startup.Site} (h : Visited p L X g k σ) :
    Visited p L X g (k + 1) σ := by
  obtain ⟨i, hi, si, h1, h2⟩ := h
  exact ⟨i, by omega, si, h1, h2⟩

private theorem visited_here {g k : Nat} {s : Startup.D}
    (h : Frame.stateAt (ctl p L) X g k = some (some (.inl s))) :
    Visited p L X g (k + 1) s.site :=
  ⟨k, by omega, s, h, rfl⟩

/-- The kind of an election at a startup state. -/
private theorem elect_kind (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    {g k : Nat} {s : Startup.D} {j : Fin 16} (hs : s.site = .elect j)
    (hσ : Frame.stateAt (ctl p L) X g k = some (some (.inl s))) {e : Event}
    (he : X.get (g, k) = some e) {mask inst ld : Nat} (hk : e.kind = .elect mask inst ld) :
    mask = 4294967295 := by
  have hE := start_ev hp hX he (fun f h => by rw [hk] at h; cases h) hσ
  unfold Startup.Ev at hE
  rw [hs] at hE
  rcases hE with ⟨inst', ld', -, hk'⟩ | ⟨f, hf⟩
  · rw [hk] at hk'
    simp only [Kind.elect.injEq] at hk'
    exact hk'.1
  · rw [hk] at hf; cases hf

/-- **The startup invariant along the trace.** -/
private theorem inv (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X) {g : Nat}
    (hg : g < L.threads) : ∀ k s, k ≤ (X.tr g).length →
    Frame.stateAt (ctl p L) X g k = some (some (.inl s)) → Inv p L X g k s := by
  have hR : ∀ j < 3, RecvOk X L g j := fun j hj => recvOk hp hX j hj g hg
  have hw16 := warp_lt hp g
  intro k
  induction k with
  | zero =>
    intro s _ h
    rw [stateAt_zero_br] at h
    simp only [Option.some.injEq, Sum.inl.injEq] at h
    subst h
    refine mkInv (fun h => by simp [isEI] at h) (fun n h => by cases h)
      (fun _ h => by simp [Startup.Site.pc] at h) ?_ ?_
    · intro _ _ n h
      have := (initTab n).1
      change Startup.initPc n < 25 at h
      omega
    · intro h; simp [Startup.Site.pc] at h
  | succ k ih =>
    intro s hk h
    rcases step_of h with ⟨hl, -⟩ | ⟨σ, e, hσ, he, hn⟩
    · omega
    cases σ with
    | inr a => exact (br_next_inr_inl (d := a.2) hn).elim
    | inl s0 =>
    obtain ⟨hn', hx⟩ := br_next_inl_inl hn
    change Startup.succ L g s0 e = _ at hn'
    obtain ⟨I1, I2, I3, I4, I5⟩ := ih s0 (by omega) hσ
    have hW := words hp hX hg hσ
    obtain ⟨w1, w2, w3, w4⟩ := hW
    rcases s0 with ⟨site, x1, x2, x3⟩
    cases site with
    | sh j =>
      have hn0 := hn'
      unfold Startup.succ at hn0
      simp only at hn0
      split at hn0
      · next md a b c v ok hkd =>
        obtain ⟨pc, kd⟩ := e
        simp only at hkd
        subst hkd
        have hK : X.ShflK (g, k) j := ⟨⟨_, _, _, _, _, _, _, he⟩, w4 j rfl⟩
        have hv := hR j j.isLt k pc md a b c v ok hK he
        subst hv
        rcases j with ⟨_ | _ | _ | j, hj⟩
        · simp only [Startup.word32, vOf, b32, Option.some.injEq] at hn0
          subst hn0
          refine mkInv (fun h => by simp [isEI] at h) (fun n h => by cases h)
            (fun _ h => by simp [Startup.Site.pc] at h) ?_
            (fun h => by simp [Startup.Site.pc] at h)
          intro _ _ n h
          have := (initTab n).1
          change Startup.initPc n < 34 at h
          omega
        · simp only [Startup.word32, vOf, Option.some.injEq] at hn0
          subst hn0
          refine mkInv (fun h => by simp [isEI] at h) (fun n h => by cases h)
            (fun _ h => by simp [Startup.Site.pc] at h) ?_
            (fun h => by simp [Startup.Site.pc] at h)
          intro _ _ n h
          have := (initTab n).1
          change Startup.initPc n < 35 at h
          omega
        · simp only [Startup.word32, vOf, Option.some.injEq] at hn0
          have hsc := scmpi_warp ⟨Thread.warp L g, hw16⟩
          simp only at hsc
          rw [hsc] at hn0
          by_cases hw0 : Thread.warp L g = 0
          · simp only [hw0, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true,
              ↓reduceIte] at hn0
            subst hn0
            refine mkInv (fun _ => hw0) (fun n h => by cases h)
              (fun _ h => by simp [Startup.Site.pc, Startup.electPc] at h) ?_
              (fun h => by simp [Startup.Site.pc, Startup.electPc] at h)
            intro _ _ n h
            have := (initTab n).1
            change Startup.initPc n < 46 at h
            omega
          · simp only [hw0, ne_eq, not_false_eq_true, decide_true, ↓reduceIte] at hn0
            subst hn0
            exact mkInv (fun h => by simp [isEI] at h) (fun n h => by cases h)
              (fun h => absurd h hw0)
              (fun _ h => absurd h hw0) (fun h => by simp [Startup.Site.pc] at h)
        · omega
      · cases hn0
    | elect j =>
      obtain ⟨t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11⟩ := electTab j
      have hw0 : Thread.warp L g = 0 := I1 rfl
      have hn0 := hn'
      unfold Startup.succ at hn0
      simp only at hn0
      split at hn0
      · next mask inst ld hkd =>
        have hmask := elect_kind hp hX (s := ⟨.elect j, x1, x2, x3⟩) rfl hσ he hkd
        subst hmask
        obtain ⟨pc, kd⟩ := e
        simp only at hkd
        subst hkd
        have hel : ∃ i < k + 1, ∃ pc inst ld,
            X.get (g, i) = some ⟨pc, .elect 4294967295 inst ld⟩ := ⟨k, by omega, pc, inst, ld, he⟩
        simp only [Option.some.injEq] at hn0
        subst hn0
        split_ifs with hld
        · -- the lane won: the block's initializations
          have hwon : WonBefore L X g (k + 1) :=
            ⟨k, by omega, pc, inst, by rw [he]; congr 3; exact hld.symm⟩
          refine mkInv (fun _ => hw0) (fun n _ => hwon) (fun _ _ => hel) ?_ ?_
          · intro _ _ n hlt
            exact visited_mono (I4 ‹_› hw0 n (t11 n hlt))
          · intro h; simp only at h; omega
        · -- the lane lost: no election of the warp is won by it
          have hlost : ¬ Won L X g := by
            rintro ⟨j0, pc0, inst0, h0⟩
            exact hld (elect_leader hX h0 he ⟨⟨hg, hg, rfl⟩, rfl⟩)
          unfold Startup.afterBlock
          split_ifs
          · exact mkInv (fun _ => hw0) (fun n h => absurd h (t8 n)) (fun _ _ => hel)
              (fun hwon => absurd hwon hlost) (fun h => by simp only at h; omega)
          · exact mkInv (fun _ => hw0) (fun n h => absurd h (t7 n)) (fun _ _ => hel)
              (fun hwon => absurd hwon hlost) (fun h => by simp only at h; omega)
      · cases hn0
    | init n =>
      obtain ⟨u1, u2, u3, u4, -⟩ := initTab n
      have hw0 : Thread.warp L g = 0 := I1 rfl
      have hx3 : x3 = 0 := by
        have := w3 (fun j h => by cases h)
        simp only at this; rw [this, hw0]; rfl
      have hwon := I2 n rfl
      have hel := I3 hw0 u1
      have hn0 := hn'
      unfold Startup.succ at hn0
      simp only at hn0
      split at hn0
      · next j hj =>
        simp only [Option.some.injEq] at hn0
        subst hn0
        unfold Startup.afterBlock
        rw [hx3]
        simp only [show scmpi .ne .b (0 : BitVec 64) 0 = false by decide, Bool.false_eq_true,
          ↓reduceIte]
        obtain ⟨v1, -, v3⟩ := u4 j hj
        refine mkInv (fun _ => hw0) (fun n' h => absurd h ((electTab j).2.2.2.2.2.2.1 n')) ?_ ?_ ?_
        · intro _ _
          obtain ⟨i, hi, h⟩ := hel
          exact ⟨i, by omega, h⟩
        · intro hW _ n'' hlt
          rcases Nat.lt_or_eq_of_le (v3 n'' hlt) with hl | he'
          · exact visited_mono (I4 hW hw0 n'' hl)
          · have := initMb_off_inj
            have hnn : n'' = n := by
              have hinj : ∀ a b : Fin 34, Startup.initPc a = Startup.initPc b → a = b := by
                decide
              exact hinj _ _ he'
            subst hnn
            exact visited_here hσ
        · intro h
          have := (electTab j).2.2.2.2.1
          simp only at h; omega
      · next s1 hs1 =>
        simp only [Option.some.injEq] at hn0
        subst hn0
        rcases (initTab n).2.2.2.2 with ⟨n', hn'⟩ | ⟨j, hj⟩
        · obtain ⟨v1, v3⟩ := u3 n' hn'
          simp only [hn']
          refine mkInv (fun _ => hw0) (fun n'' h => ?_) ?_ ?_ ?_
          · obtain ⟨i, hi, h⟩ := hwon
            exact ⟨i, by omega, h⟩
          · intro _ _
            obtain ⟨i, hi, h⟩ := hel
            exact ⟨i, by omega, h⟩
          · intro hW _ n'' hlt
            rcases Nat.lt_or_eq_of_le (v3 n'' hlt) with hl | he'
            · exact visited_mono (I4 hW hw0 n'' hl)
            · have hinj : ∀ a b : Fin 34, Startup.initPc a = Startup.initPc b → a = b := by
                decide
              obtain rfl := hinj _ _ he'
              exact visited_here hσ
          · intro h
            have := (initTab n').2.1
            simp only [Startup.Site.pc] at h; omega
        · exact absurd hj (hs1 j)
    | fence =>
      simp only [Startup.succ, Option.some.injEq] at hn'
      subst hn'
      refine mkInv (fun h => by cases h) (fun n h => by cases h) ?_ ?_
        (fun _ => visited_here hσ)
      · intro hw0 _
        obtain ⟨i, hi, h⟩ := I3 hw0 (by simp [Startup.Site.pc])
        exact ⟨i, by omega, h⟩
      · intro hW hw0 n hlt
        exact visited_mono (I4 hW hw0 n (by
          have := (initTab n).2.1; simp only [Startup.Site.pc] at hlt ⊢; omega))
    | bar =>
      simp only [Startup.succ, Option.some.injEq] at hn'
      subst hn'
      exfalso
      have := exit_enterOf hp (w1 (fun h => by cases h)) (w3 (fun j h => by cases h))
      rw [hx] at this; cases this
    | enter r => cases hn'

end Path

section Facts

variable {p : Params} {L : Launch} {m : Mem0} {X : Execution}

/-! ## 3. The startup's facts -/

/-- An initialization at a startup state is the startup's initialization of its site. -/
private theorem init_site (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    {g k : Nat} (hg : g < L.threads) {e : Event} (he : X.get (g, k) = some e) {s : Startup.D}
    (hσ : Frame.stateAt (ctl p L) X g k = some (some (.inl s))) {ml : Loc} {c : Nat}
    (hk : e.kind = .mbInit ml c) :
    ∃ n : Fin 34, s.site = .init n ∧ ml = (initMb n).loc L (cta L g) ∧ c = initCnt n := by
  have hub : ∀ f, e.kind ≠ .ub f := fun f h => by rw [hk] at h; cases h
  have hE := start_ev hp hX he hub hσ
  have hx := inl_exit (R := roleCtl p L) hσ
  unfold Startup.Ev at hE
  cases hs : s.site with
  | init n =>
    have hw := words hp hX hg hσ
    obtain ⟨t, ins, o, hat, -, hc, hf⟩ :=
      Frame.fired_site (ctlSound hp) hX he hσ (.inr fun pc f h => hub f (by rw [h]))
    have hk' := init_kind hp hs (hw.1 (by rw [hs]; exact fun h => by cases h)) hat hc hf
    rw [hk] at hk'
    simp only [Kind.mbInit.injEq] at hk'
    exact ⟨n, rfl, hk'.1, hk'.2⟩
  | sh j =>
    rw [hs] at hE
    rcases j with ⟨_ | _ | _ | j, hj⟩ <;>
      first | omega | (obtain ⟨r, ok, h⟩ := hE; rw [hk] at h; cases h)
  | elect j =>
    rw [hs] at hE
    rcases hE with ⟨inst, ld, -, h⟩ | ⟨f, h⟩ <;> rw [hk] at h <;> cases h
  | fence => rw [hs] at hE; rw [hk] at hE; cases hE
  | bar => rw [hs] at hE; rw [hk] at hE; cases hE
  | enter r => unfold exit at hx; rw [hs] at hx; cases hx

/-- **The kind of an event at a startup state**: a shuffle, a full-mask election, an
initialization of the startup by a won lane of warp 0, the initialization fence, or
`bar.sync 0`. -/
theorem start_kind (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X) {g k : Nat}
    (hg : g < L.threads) {e : Event} (he : X.get (g, k) = some e) (hub : ∀ f, e.kind ≠ .ub f)
    (hs : InStart p L X g k) :
    (∃ md a b c r o, e.kind = .shfl md a b c r o) ∨
    (∃ inst ld, e.kind = .elect 4294967295 inst ld) ∨
    (∃ n : Fin 34, e.kind = .mbInit ((initMb n).loc L (cta L g)) (initCnt n) ∧
      Thread.warp L g = 0 ∧ WonBefore L X g k) ∨
    e.kind = .fenceMbarInit ∨ e.kind = .bar barStart none .sync := by
  obtain ⟨s, hσ⟩ := hs
  have hlen : k < (X.tr g).length := (List.getElem?_eq_some_iff.mp he).1
  have hE := start_ev hp hX he hub hσ
  have hx := inl_exit (R := roleCtl p L) hσ
  obtain ⟨I1, I2, -, -, -⟩ := inv hp hX hg k s (by omega) hσ
  unfold Startup.Ev at hE
  cases hs : s.site with
  | sh j =>
    rw [hs] at hE
    left
    rcases j with ⟨_ | _ | _ | j, hj⟩
    · obtain ⟨r, ok, h⟩ := hE; exact ⟨_, _, _, _, _, _, h⟩
    · obtain ⟨r, ok, h⟩ := hE; exact ⟨_, _, _, _, _, _, h⟩
    · obtain ⟨r, ok, h⟩ := hE; exact ⟨_, _, _, _, _, _, h⟩
    · omega
  | elect j =>
    rw [hs] at hE
    rcases hE with ⟨inst, ld, -, h⟩ | ⟨f, h⟩
    · exact .inr (.inl ⟨inst, ld, h⟩)
    · exact absurd h (hub f)
  | init n =>
    rw [hs] at hE
    rcases hE with ⟨ml, c, h⟩ | ⟨f, h⟩
    · obtain ⟨n', hn', hml, hc⟩ := init_site hp hX hg he hσ h
      rw [hs] at hn'
      cases hn'
      subst hml hc
      exact .inr (.inr (.inl ⟨n, h, I1 (by rw [hs]; rfl), I2 n hs⟩))
    · exact absurd h (hub f)
  | fence => rw [hs] at hE; exact .inr (.inr (.inr (.inl hE)))
  | bar => rw [hs] at hE; exact .inr (.inr (.inr (.inr hE)))
  | enter r => unfold exit at hx; rw [hs] at hx; cases hx

/-- **A thread initializes each object at most once in its startup.** -/
theorem init_once (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X) {g : Nat}
    (hg : g < L.threads) {j k : Nat} {e f : Event} {ml : Loc} {c c' : Nat}
    (hj : X.get (g, j) = some e) (hk : X.get (g, k) = some f) (he : e.kind = .mbInit ml c)
    (hf : f.kind = .mbInit ml c') (hsj : InStart p L X g j) (hsk : InStart p L X g k) :
    j = k := by
  obtain ⟨sj, hσj⟩ := hsj
  obtain ⟨sk, hσk⟩ := hsk
  obtain ⟨nj, hnj, hmj, -⟩ := init_site hp hX hg hj hσj he
  obtain ⟨nk, hnk, hmk, -⟩ := init_site hp hX hg hk hσk hf
  have hoff : (initMb nj).off = (initMb nk).off := by
    have := hmj.symm.trans hmk
    simp only [Mb.loc, Tm.bar, Loc.mk.injEq] at this
    omega
  obtain rfl := initMb_off_inj _ _ hoff
  have hlj : j < (X.tr g).length := (List.getElem?_eq_some_iff.mp hj).1
  have hlk : k < (X.tr g).length := (List.getElem?_eq_some_iff.mp hk).1
  rcases Nat.lt_trichotomy j k with hlt | heq | hgt
  · have := pc_lt (by omega) hσj hσk hlt
    rw [hnj, hnk] at this; omega
  · exact heq
  · have := pc_lt (by omega) hσk hσj hgt
    rw [hnj, hnk] at this; omega

/-- **A lane of warp 0 at its `bar.sync 0` has made a full-mask election; if it won it, it has
initialized every object and then fenced the initializations.** -/
theorem init_all (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X) {g : Nat}
    (hg : g < L.threads) (hw0 : Thread.warp L g = 0) {k pc : Nat} {cnt : Option Nat}
    (he : X.get (g, k) = some ⟨pc, .bar barStart cnt .sync⟩) (hs : InStart p L X g k) :
    ∃ j < k, ∃ pc' inst ld, X.get (g, j) = some ⟨pc', .elect 4294967295 inst ld⟩ ∧
      (ld = lane L g → ∀ n : Fin 34, ∃ i f, i < f ∧ f < k ∧
        (∃ pc', X.get (g, i) = some ⟨pc', .mbInit ((initMb n).loc L (cta L g)) (initCnt n)⟩) ∧
        ∃ pc', X.get (g, f) = some ⟨pc', .fenceMbarInit⟩) := by
  obtain ⟨s, hσ⟩ := hs
  have hlen : k < (X.tr g).length := (List.getElem?_eq_some_iff.mp he).1
  have hub : ∀ f, (Event.mk pc (.bar barStart cnt .sync)).kind ≠ .ub f := fun f h => by cases h
  have hE := start_ev hp hX he hub hσ
  have hx := inl_exit (R := roleCtl p L) hσ
  have hbar : s.site = .bar := by
    unfold Startup.Ev at hE
    cases hs : s.site with
    | bar => rfl
    | enter r => unfold exit at hx; rw [hs] at hx; cases hx
    | sh j =>
      rw [hs] at hE
      rcases j with ⟨_ | _ | _ | j, hj⟩ <;> first | omega | (obtain ⟨r, ok, h⟩ := hE; cases h)
    | elect j =>
      rw [hs] at hE
      rcases hE with ⟨inst, ld, -, h⟩ | ⟨f, h⟩ <;> cases h
    | init n =>
      rw [hs] at hE
      rcases hE with ⟨ml, c, h⟩ | ⟨f, h⟩ <;> cases h
    | fence => rw [hs] at hE; cases hE
  obtain ⟨-, -, I3, I4, I5⟩ := inv hp hX hg k s (by omega) hσ
  have hpc : s.site.pc = 173 := by rw [hbar]; rfl
  obtain ⟨j, hj, pc', inst, ld, hel⟩ := I3 hw0 (by omega)
  refine ⟨j, hj, pc', inst, ld, hel, fun hld n => ?_⟩
  subst hld
  have hwon : Won L X g := ⟨j, pc', inst, hel⟩
  obtain ⟨f, hf, sf, hσf, hsf⟩ := I5 (by omega)
  obtain ⟨i, hi, si, hσi, hsi⟩ := I4 hwon hw0 n (by have := (initTab n).2.1; omega)
  obtain ⟨ei, hei⟩ := get_of_lt (X := X) (g := g) (k := i) (by omega)
  obtain ⟨ef, hef⟩ := get_of_lt (X := X) (g := g) (k := f) (by omega)
  have hubi := not_last hX hei (by omega)
  have hubf := not_last hX hef (by omega)
  have hif : i < f := by
    rcases Nat.lt_trichotomy i f with h | h | h
    · exact h
    · subst h; rw [hσi] at hσf
      simp only [Option.some.injEq, Sum.inl.injEq] at hσf
      subst hσf; rw [hsi] at hsf; cases hsf
    · have := pc_lt (by omega) hσf hσi h
      rw [hsf, hsi] at this
      have := (initTab n).2.1
      simp only [Startup.Site.pc] at *; omega
  have hEi := start_ev hp hX hei hubi hσi
  unfold Startup.Ev at hEi
  rw [hsi] at hEi
  rcases hEi with ⟨ml, c, hk⟩ | ⟨f', h⟩
  · obtain ⟨n', hn', hml, hc⟩ := init_site hp hX hg hei hσi hk
    rw [hsi] at hn'
    cases hn'
    have hEf := start_ev hp hX hef hubf hσf
    unfold Startup.Ev at hEf
    rw [hsf] at hEf
    obtain ⟨pci, ki⟩ := ei
    obtain ⟨pcf, kf⟩ := ef
    simp only at hk hEf
    subst hk hEf hml hc
    exact ⟨i, f, hif, hf, ⟨pci, hei⟩, ⟨pcf, hef⟩⟩
  · exact absurd h (hubi f')

/-- **The startup's barrier is its thread's first CTA-barrier event.** -/
theorem start_bar_first (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    {g k : Nat} {e : Event} (he : X.get (g, k) = some e)
    (hb : isBarEv e = true) (hs : InStart p L X g k) :
    e.kind = .bar barStart none .sync ∧ (pre X g k).countP isBarEv = 0 := by
  have hub : ∀ f, e.kind ≠ .ub f := fun f h => by
    obtain ⟨pc, kd⟩ := e; simp only at h; subst h; simp [isBarEv] at hb
  have hbar : ∀ {j : Nat} {f : Event}, X.get (g, j) = some f → isBarEv f = true →
      InStart p L X g j → ∃ s, Frame.stateAt (ctl p L) X g j = some (some (.inl s)) ∧
        s.site = .bar ∧ f.kind = .bar barStart none .sync := by
    intro j f hf hbf ⟨s, hσ⟩
    have hubf : ∀ x, f.kind ≠ .ub x := fun x h => by
      obtain ⟨pc, kd⟩ := f; simp only at h; subst h; simp [isBarEv] at hbf
    have hE := start_ev hp hX hf hubf hσ
    have hx := inl_exit (R := roleCtl p L) hσ
    unfold Startup.Ev at hE
    obtain ⟨pc, kd⟩ := f
    cases hs : s.site with
    | bar => rw [hs] at hE; exact ⟨s, hσ, hs, hE⟩
    | enter r => unfold exit at hx; rw [hs] at hx; cases hx
    | sh j =>
      rw [hs] at hE
      rcases j with ⟨_ | _ | _ | j, hj⟩ <;>
        first | omega | (obtain ⟨r, ok, h⟩ := hE; simp only at h; subst h; simp [isBarEv] at hbf)
    | elect j =>
      rw [hs] at hE
      rcases hE with ⟨inst, ld, -, h⟩ | ⟨x, h⟩ <;> simp only at h <;> subst h <;>
        simp [isBarEv] at hbf
    | init n =>
      rw [hs] at hE
      rcases hE with ⟨ml, c, h⟩ | ⟨x, h⟩ <;> simp only at h <;> subst h <;> simp [isBarEv] at hbf
    | fence => rw [hs] at hE; simp only at hE; subst hE; simp [isBarEv] at hbf
  obtain ⟨s, hσ, hsb, hk⟩ := hbar he hb hs
  refine ⟨hk, ?_⟩
  have hlen : k < (X.tr g).length := (List.getElem?_eq_some_iff.mp he).1
  apply countP_zero
  intro j hj f hf
  by_contra hbf
  simp only [Bool.not_eq_false] at hbf
  obtain ⟨s', hσ'⟩ := inl_le (R := roleCtl p L) hσ (Nat.le_of_lt hj)
  obtain ⟨s'', hσ'', hsb', -⟩ := hbar hf hbf ⟨s', hσ'⟩
  have := pc_lt (by omega) hσ'' hσ hj
  rw [hsb', hsb] at this
  omega

/-- The kinds of the startup's events. -/
@[expose] def StartKind (L : Launch) (X : Execution) (g k : Nat) (e : Event) : Prop :=
  (∃ md a b c r o, e.kind = .shfl md a b c r o) ∨
    (∃ inst ld, e.kind = .elect 4294967295 inst ld) ∨
    (∃ n : Fin 34, e.kind = .mbInit ((initMb n).loc L (cta L g)) (initCnt n) ∧
      Thread.warp L g = 0 ∧ WonBefore L X g k) ∨
    e.kind = .fenceMbarInit ∨ e.kind = .bar barStart none .sync

/-- **Counts over the startup**: a class of events that contains no startup event and no
undefined behaviour has no event before (and at) a startup state's event, e.g. at a role's entry
`k0 + 1` (`Thread.inr_entry`). -/
theorem start_countP (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X) {g k : Nat}
    (hg : g < L.threads) {s : Startup.D}
    (hσ : Frame.stateAt (ctl p L) X g k = some (some (.inl s))) (f : Event → Bool)
    (hf : ∀ j e, X.get (g, j) = some e → StartKind L X g j e → f e = false)
    (hub : ∀ e x, e.kind = .ub x → f e = false) :
    ((X.tr g).take (k + 1)).countP f = 0 := by
  apply countP_zero
  intro j hj e he
  obtain ⟨s', hσ'⟩ := inl_le (R := roleCtl p L) hσ (Nat.le_of_lt_succ hj)
  by_cases hu : ∃ x, e.kind = .ub x
  · obtain ⟨x, hx⟩ := hu; exact hub e x hx
  · exact hf j e he (start_kind hp hX hg he (fun x h => hu ⟨x, h⟩) ⟨s', hσ'⟩)

end Facts

end
end PTX.Kernels.TmlFa4Fwd.Proof.TraceStart
