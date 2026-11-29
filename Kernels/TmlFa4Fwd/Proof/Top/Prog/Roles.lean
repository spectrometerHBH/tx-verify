-- SPDX-License-Identifier: Apache-2.0
module

public import Lemmas.Protocol.PairTmaRing.Hyp
public import Kernels.TmlFa4Fwd.Proof.Top.Register
public import Kernels.TmlFa4Fwd.Proof.Protocol.Mbar.Start
public import Kernels.TmlFa4Fwd.Proof.Protocol.Block.Channels
public import Kernels.TmlFa4Fwd.Proof.Lib.Export
public import Kernels.TmlFa4Fwd.Proof.Top.Prog.Issue
public import Lemmas.Kernel.Progress.WaitSite
public import Kernels.TmlFa4Fwd.Proof.Top.Table
public import Kernels.TmlFa4Fwd.Proof.LdWarp.Export.TmaWait
public import Kernels.TmlFa4Fwd.Proof.Lib.LdKvWait
public import Kernels.TmlFa4Fwd.Proof.Mma.Poll
public import Kernels.TmlFa4Fwd.Proof.Progress.MmaPoll
public import Kernels.TmlFa4Fwd.Proof.Correction.Places
public import Kernels.TmlFa4Fwd.Proof.Softmax.Places
import Kernels.TmlFa4Fwd.Proof.Protocol.Block.Final
import Kernels.TmlFa4Fwd.Proof.Top.Base
import Kernels.TmlFa4Fwd.Proof.Common.Sound
import Lemmas.Kernel.Progress.WaitSiteU
import Std.Tactic.BVDecide.Normalize.Bool
import Std.Tactic.BVDecide.Normalize.Prop
import Kernels.TmlFa4Fwd.Proof.Common.SharedSites
import Kernels.TmlFa4Fwd.Proof.Common.DataSound
import Kernels.TmlFa4Fwd.Proof.Epilogue.Export.Kind
import Kernels.TmlFa4Fwd.Proof.Loader.Export.Kind
import Kernels.TmlFa4Fwd.Proof.LdWarp.Export.Tma
import Kernels.TmlFa4Fwd.Proof.Protocol.Ld.Blk
import Kernels.TmlFa4Fwd.Proof.Protocol.Ld.TmaBlk
import Kernels.TmlFa4Fwd.Proof.Protocol.Mbar.InitOne
import Kernels.TmlFa4Fwd.Proof.Protocol.Q.Bytes
import Kernels.TmlFa4Fwd.Proof.Mma.Export.Kind
import Kernels.TmlFa4Fwd.Proof.Mma.Export.Lag
import Kernels.TmlFa4Fwd.Proof.Protocol.P.Blk
import Kernels.TmlFa4Fwd.Proof.Top.Released
import Kernels.TmlFa4Fwd.Proof.Correction.Export.Kind
import Kernels.TmlFa4Fwd.Proof.Correction.Export.Mbar
import Kernels.TmlFa4Fwd.Proof.Correction.Export.PollLag
import Kernels.TmlFa4Fwd.Proof.Protocol.Corr.Blk
import Kernels.TmlFa4Fwd.Proof.Softmax.Export.Kind
import Kernels.TmlFa4Fwd.Proof.Protocol.Soft.BiasBlk
import Kernels.TmlFa4Fwd.Proof.Protocol.Soft.Blk
import Kernels.TmlFa4Fwd.Proof.Softmax.Export.Mbar
import Kernels.TmlFa4Fwd.Proof.Softmax.Export.PollLag

public section
namespace PTX.Kernels.TmlFa4Fwd.Proof.Top

section Wait
open PTX PTX.Proof PTX.Flow

variable {p : Params} {L : Launch} {m : Mem0} {X : Execution} {g : Nat}

/-- The failed poll appended to lane `g`'s trace, in a consistent execution. -/
@[expose] def PollExt (L : Launch) (m : Mem0) (X : Execution) (g pc : Nat) (l : Loc) (q : Nat)
    (sc : MbarScope) : Prop :=
  ∃ Y, Consistent L kernel Assumptions.all m Y ∧
    (Y.tr g).take (X.tr g).length = X.tr g ∧
    Y.get (g, (X.tr g).length) = some ⟨pc, .wait l q false true sc⟩

theorem fault_free' (hs : SafeGoal kernel Assumptions.all L m)
    (hX : Consistent L kernel Assumptions.all m X) : ∀ l, ∀ r ∈ X.objects l, r.fault = none := by
  intro l r hr
  cases hf : r.fault with
  | none => rfl
  | some f => exact (noTma_of_safe hs hX (.inl ⟨l, r, hr, by simp [hf]⟩)).elim

/-- **A released lane at a wait steps.** -/
theorem wait_rel (hp : Pre p L m) (hs : SafeGoal kernel Assumptions.all L m)
    (hmax : Maximal L kernel Assumptions.all m X) {i : Role} {d : (frag p L g i).D} {n : Cls → Nat}
    (hpd : Frame.Pending L X g) (hrel : Step.Released L X g)
    (hσ : Frame.stateAt (thread p L) X g (X.tr g).length = some (some (.inr ⟨i, d⟩, n)))
    (hE : ¬ IsEntry i d)
    (hk : ∀ ins, kernel.code[(thread p L g).pc (.inr ⟨i, d⟩, n)]? = some ins →
      Sched.waitOp ins.op = true)
    (hloc : ∀ pc l q ok sc, TEv p L g (.inr ⟨i, d⟩, n) ⟨pc, .wait l q ok true sc⟩ →
      ∃ o c, l = obj L g o ∧ ObjOff o ∧ PairTmaRing.InitFirst X l c)
    (hblk : ∀ pc l q sc f, TEv p L g (.inr ⟨i, d⟩, n) ⟨pc, .wait l q false true sc⟩ →
      Final X l f → PollExt L m X g pc l q sc → f.phase % 2 = q % 2 →
      Sched.Blk (Progress.timed p L) X g) :
    StepsAt p L m X (.thread g) := by
  have hX := hmax.1
  have hJ := (goodR' hp hX hpd.1 _).2 _ hσ
  have hT := table_shape_of hp (launchFollow hp hX)
  refine Sched.wait_site_stepsU wfStepAll hmax (Sched.safe_noUb (hs.2 X hX))
    (fun g hg => thread_sound hp hg) hpd hσ (role_ne hσ) hrel hk
    (P := TEv p L g (.inr ⟨i, d⟩, n))
    (fun hat hi hc hf => hT.shape g hpd.1 _ _ _ _ _ hJ hat hi hc hf)
    (fun l q ok sc hP => ?_)
    (fun l q sc before hP hst hY hpar => hblk _ l q sc before hP hst hY hpar)
    ?_
  · obtain ⟨o, c, rfl, ho, hin⟩ := hloc _ l q ok sc hP
    exact final_exists hp hX (launchFollow hp hX) hpd.1 hσ hE ho hin
  · have := Progress.roleTime_ge (p := p) (L := L) (g := g) i d n
    show 2 ≤ Progress.roleTime p L g i d n
    simp only [Progress.scanBase] at this
    omega
end Wait

section Start
open PTX PTX.Proof PTX.Flow

variable {p : Params} {L : Launch} {m : Mem0}

/-- A startup state at an instruction in `Rest`. -/
@[expose] def Prog.Start.At (p : Params) (L : Launch) (g : Nat) (σ : (thread p L g).D) : Prop :=
  (∃ s n, σ = (.inl s, n)) ∧ RestAt p L g σ

/-- The pcs of the startup's sites before its role entry. -/
@[expose] def startPcs : List Nat :=
  [25, 34, 35] ++ (List.finRange 16).map Startup.electPc ++
    (List.finRange 34).map Startup.initPc ++ [172, 173]

/-- **Every startup instruction in `Rest` is a warp collective.** -/
theorem start_code : startPcs.all (fun pc => match kernel.code[pc]? with
    | some ins => !(Descent.opKind ins.op).Rest || decide (Descent.opKind ins.op = .warp)
    | none => true) = true := by
  decide +kernel

theorem start_pc_mem (s : Startup.Site) (hs : ∀ r, s ≠ .enter r) : s.pc ∈ startPcs := by
  cases s with
  | sh j => fin_cases j <;> decide
  | elect j => simp [startPcs, Startup.Site.pc, List.mem_map]
  | init n => simp [startPcs, Startup.Site.pc, List.mem_map]
  | fence => decide
  | bar => decide
  | enter r => exact absurd rfl (hs r)

/-- **A released lane at a startup state with its instruction in `Rest` is at a warp
collective.** -/
theorem Prog.start (hp : Pre p L m) (hs : SafeGoal kernel Assumptions.all L m) :
    ∀ X, Maximal L kernel Assumptions.all m X → ∀ g σ, Frame.Pending L X g →
      Frame.stateAt (thread p L) X g (X.tr g).length = some (some σ) →
      Prog.Start.At p L g σ → CollAt p L g σ := by
  intro X hmax g σ hpd hσ ⟨⟨s, n, hsn⟩, hrest⟩
  subst hsn
  have hX := hmax.1
  obtain ⟨t, hr⟩ := Frame.run_some hX (Sched.safe_noUb (hs.2 X hX)) hpd
  obtain ⟨t1, ins, -, -, hinv, -, -⟩ :=
    strict_end_at hp hpd.1 hr hσ rfl
  have hx : exit L g s = none := hinv.2
  have hne : ∀ r, s.site ≠ .enter r := fun r he => by simp [exit, he] at hx
  refine ⟨hrest, fun ins hc => ?_⟩
  have hc' : kernel.code[s.site.pc]? = some ins := hc
  have hmem := List.all_eq_true.mp start_code _ (start_pc_mem s.site hne)
  rw [hc'] at hmem
  have hR := hrest ins hc
  simp only [hR, Bool.not_true, Bool.false_or, decide_eq_true_eq] at hmem
  exact hmem
end Start

section Epilogue
open PTX PTX.Proof PTX.Flow

variable {p : Params} {L : Launch} {m : Mem0}

/-- An output state other than a ready poll, at an instruction in `Rest`. -/
@[expose] def Prog.Epilogue.At (p : Params) (L : Launch) (g : Nat) (σ : (thread p L g).D) : Prop :=
  (∃ d n, σ = (.inr ⟨.epilogue, d⟩, n) ∧ ∀ st, d.site ≠ .ready st) ∧ RestAt p L g σ ∧
    ¬ CollAt p L g σ

/-- **A released lane of warp 13 at a state other than a ready poll steps.** -/
theorem Prog.epilogue (hp : Pre p L m) (hs : SafeGoal kernel Assumptions.all L m) :
    RelSteps p L m (Prog.Epilogue.At p L) := by
  rintro X hmax g _ hpd hrel hσ ⟨⟨d, n, rfl, hw⟩, hr, hc⟩
  exact site_rel hp hs hmax hpd hrel hσ hr hc (out_kind hw) fun he => by
    simpa [IsEntry] using he
end Epilogue

section LoaderOther
open PTX PTX.Proof PTX.Flow

variable {p : Params} {L : Launch} {m : Mem0}

/-- A loader state other than a wait, at an instruction in `Rest`. -/
@[expose]
def Prog.LoaderOther.At (p : Params) (L : Launch) (g : Nat) (σ : (thread p L g).D) : Prop :=
  (∃ b d n, σ = (.inr ⟨.loader b, d⟩, n) ∧ ¬ Loader.isWait d.site) ∧ RestAt p L g σ ∧
    ¬ CollAt p L g σ

/-- **A released loader lane at any state other than a wait steps.** -/
theorem Prog.loaderOther (hp : Pre p L m) (hs : SafeGoal kernel Assumptions.all L m) :
    RelSteps p L m (Prog.LoaderOther.At p L) := by
  rintro X hmax g _ hpd hrel hσ ⟨⟨b, d, n, rfl, hw⟩, hr, hc⟩
  exact site_rel hp hs hmax hpd hrel hσ hr hc (ld_kind hw) fun he => by
    simpa [IsEntry] using he
end LoaderOther

section LoaderWait
open PTX PTX.Proof PTX.Flow

variable {p : Params} {L : Launch} {m : Mem0}

/-- A loader state at one of its waits, at an instruction in `Rest`. -/
@[expose]
def Prog.LoaderWait.At (p : Params) (L : Launch) (g : Nat) (σ : (thread p L g).D) : Prop :=
  (∃ b d n, σ = (.inr ⟨.loader b, d⟩, n) ∧ Loader.isWait d.site) ∧ RestAt p L g σ

/-- **A released loader lane at a wait for an empty K/V slot steps.** -/
theorem kv_wait_rel (hp : Pre p L m) (hs : SafeGoal kernel Assumptions.all L m) {X : Execution}
    (hmax : Maximal L kernel Assumptions.all m X) {g : Nat} {b : Bool}
    {d : (frag p L g (.loader b)).D} {n : Cls → Nat} (hpd : Frame.Pending L X g)
    (hrel : Step.Released L X g)
    (hσ : Frame.stateAt (thread p L) X g (X.tr g).length = some (some (.inr ⟨.loader b, d⟩, n)))
    (hw : kvSite d.site = true) : StepsAt p L m X (.thread g) := by
  have hX := hmax.1
  have hFw := launchFollow hp hX
  have hub := Sched.safe_noUb (hs.2 X hX)
  have hff := fault_free' hs hX
  obtain ⟨hw14, i, hi, hloc⟩ := ld_kv_wait hp hX hFw hub hpd.1 hσ hw
  refine wait_rel hp hs hmax hpd hrel hσ (fun h => ?_) (fun ins hc => ld_kv_wait_op hw hc)
    (fun pc l q ok sc he => ?_) fun pc l q sc f he hst _ hpar => ?_
  · simp only [IsEntry] at h
    rw [h] at hw
    cases hw
  · obtain ⟨rfl, -⟩ := hloc he
    have ho' : ObjOff (56 + 8 * (i % 3)) := by unfold ObjOff; omega
    obtain ⟨q', hq⟩ := objOff_init ho'
    exact ⟨_, _, rfl, ho', by have := obj_initFirst hp hX hFw g q'; rwa [hq] at this⟩
  · obtain ⟨rfl, hq⟩ := hloc he
    exact kvE_lag hp hX hFw hff hub hpd.1 hσ hw14 hi hst (hpar.trans hq)

/-- A wait at one of the loader's other sites is a TMA group's or the drain's Q wait. -/
theorem tma_of_wait {s : Loader.Site} (h : Loader.isWait s) (hk : kvSite s = false) :
    tmaWaitSite s = true := by
  revert h hk
  cases s <;> simp [Loader.isWait, kvSite, tmaWaitSite]

/-- **A released loader lane at a wait of a TMA group or of the drain's Q slot steps.** -/
theorem tma_wait_rel (hp : Pre p L m) (hs : SafeGoal kernel Assumptions.all L m) {X : Execution}
    (hmax : Maximal L kernel Assumptions.all m X) {g : Nat} {b : Bool}
    {d : (frag p L g (.loader b)).D} {n : Cls → Nat} (hpd : Frame.Pending L X g)
    (hrel : Step.Released L X g)
    (hσ : Frame.stateAt (thread p L) X g (X.tr g).length = some (some (.inr ⟨.loader b, d⟩, n)))
    (hw : tmaWaitSite d.site = true) : StepsAt p L m X (.thread g) := by
  have hX := hmax.1
  have hFw := launchFollow hp hX
  have hub := Sched.safe_noUb (hs.2 X hX)
  have hff := fault_free' hs hX
  obtain ⟨hw14, o, K, hW, hloc⟩ := ld_tma_wait hp hX hFw hub hpd.1 hσ hw
  refine wait_rel hp hs hmax hpd hrel hσ (fun h => ?_) (fun ins hc => ld_tma_wait_op hw hc)
    (fun pc l q ok sc he => ?_) fun pc l q sc f he hst hY hpar => ?_
  · simp only [IsEntry] at h
    rw [h] at hw
    cases hw
  · obtain rfl := hloc he
    have ho' : ObjOff (o + 16) := by
      have := hW.off
      unfold LdTmaOff at this
      unfold ObjOff; omega
    obtain ⟨q', hq⟩ := objOff_init ho'
    exact ⟨_, _, rfl, ho', by have := obj_initFirst hp hX hFw g q'; rwa [hq] at this⟩
  · obtain rfl := hloc he
    obtain ⟨Y, hcY, htake, hget⟩ := hY
    obtain ⟨-, hq⟩ := ld_tma_empty_par hp hcY (launchFollow hp hcY) (.inl hw14) hW.off hget
    rw [htake, hW.ok] at hq
    exact tma_lag hp hX hFw hff hub (tmaBytes hp hX hFw) hpd.1 hσ hw14 hW hst (hpar.trans hq)

/-- **A released loader lane at one of its waits (the empty-slot, TMA-group and drain polls)
steps**, for every consistent execution. -/
theorem Prog.loaderWait (hp : Pre p L m) (hs : SafeGoal kernel Assumptions.all L m) :
    RelSteps p L m (Prog.LoaderWait.At p L) := by
  rintro X hmax g σ hpd hrel hσ ⟨⟨b, d, n, rfl, hw⟩, -⟩
  cases hk : kvSite d.site with
  | true => exact kv_wait_rel hp hs hmax hpd hrel hσ hk
  | false => exact tma_wait_rel hp hs hmax hpd hrel hσ (tma_of_wait hw hk)
end LoaderWait

section Mma
open PTX PTX.Proof PTX.Flow

variable {p : Params} {L : Launch} {m : Mem0}

/-- An MMA state other than a pipeline poll, at an instruction in `Rest`. -/
@[expose] def Prog.Mma.At (p : Params) (L : Launch) (g : Nat) (σ : (thread p L g).D) : Prop :=
  (∃ d n, σ = (.inr ⟨.mma, d⟩, n) ∧
    ∀ d', d = .inr ⟨(), d'⟩ → Progress.isPoll d'.site = false) ∧ RestAt p L g σ ∧
    ¬ CollAt p L g σ

/-- **A released lane of warp 12 at a state other than a pipeline poll steps.** -/
theorem Prog.mma (hp : Pre p L m) (hs : SafeGoal kernel Assumptions.all L m) :
    RelSteps p L m (Prog.Mma.At p L) := by
  rintro X hmax g _ hpd hrel hσ ⟨⟨d, n, rfl, hw⟩, hr, hc⟩
  rcases d with s | ⟨⟨⟩, d⟩
  · obtain ⟨t, hrun⟩ := Frame.run_some hmax.1 (Sched.safe_noUb (hs.2 X hmax.1)) hpd
    obtain ⟨t1, ins, -, -, hinv, -, -⟩ :=
      strict_end_at hp hpd.1 hrun hσ rfl
    have hne : s ≠ .enter := by
      rintro rfl
      have hx : Mma.Start.exit .enter = none := hinv.2
      cases hx
    exact site_rel hp hs hmax hpd hrel hσ hr hc (mma_start_kind hne) fun he => by
      simpa [IsEntry] using he
  · exact site_rel hp hs hmax hpd hrel hσ hr hc (mma_kind (hw d rfl)) fun he => by cases he
end Mma

section MmaSoft
open PTX PTX.Proof PTX.Flow

variable {p : Params} {L : Launch} {m : Mem0}

/-- **The polls of warp 12 whose producer is a softmax warp (`Progress.MmaLagFrom false`).** -/
theorem Prog.mmaSoft (hp : Pre p L m) (hs : SafeGoal kernel Assumptions.all L m) :
    Progress.MmaLagFrom false p L m := by
  intro X hX hub g d n r hg hw hσ hpoll _ ⟨w, hQ⟩ ho
  have hff : ∀ l, ∀ r ∈ X.objects l, r.fault = none := by
    intro l r hr
    cases hf : r.fault with
    | none => rfl
    | some f => exact (noTma_of_safe hs hX (.inl ⟨l, r, hr, by simp [hf]⟩)).elim
  obtain ⟨hR, ht, hn, hok, hst⟩ := mma_p_poll hp hX hub hg hw hσ hpoll hQ
    (by simpa [Progress.fromLoader] using ho)
  exact p_lag hp hX (launchFollow hp hX) hff hub hg hw hσ hR ht hn hok hst
end MmaSoft

section Correction
open PTX PTX.Proof PTX.Flow

variable {p : Params} {L : Launch} {m : Mem0}

/-- A correction state at an instruction in `Rest`. -/
@[expose]
def Prog.Correction.At (p : Params) (L : Launch) (g : Nat) (σ : (thread p L g).D) : Prop :=
  (∃ d n, σ = (.inr ⟨.correction, d⟩, n)) ∧ RestAt p L g σ ∧
    ¬ CollAt p L g σ

/-- A released correction lane at a poll steps. -/
theorem corr_poll_rel (hp : Pre p L m) (hs : SafeGoal kernel Assumptions.all L m) {X : Execution}
    (hmax : Maximal L kernel Assumptions.all m X) {g : Nat} {d : (frag p L g .correction).D}
    {n : Cls → Nat} (hpd : Frame.Pending L X g) (hrel : Step.Released L X g)
    (hσ : Frame.stateAt (thread p L) X g (X.tr g).length =
      some (some (.inr ⟨.correction, d⟩, n)))
    (hw : d.site.isPoll = true) : StepsAt p L m X (.thread g) := by
  have hX := hmax.1
  have hFw := launchFollow hp hX
  have hub := Sched.safe_noUb (hs.2 X hX)
  have hff := fault_free' hs hX
  obtain ⟨hw8, -⟩ := corr_end hp hX hFw hub hpd.1 hσ
  have hE : d.site ≠ .setmax := by
    intro h
    rw [h] at hw
    cases hw
  refine wait_rel hp hs hmax hpd hrel hσ (fun h => hE h) (fun ins hi => corr_wait hw hi)
    (fun pc l q ok sc he => ?_) fun pc l q sc f he hst hY hpar => ?_
  · obtain ⟨rfl, ho⟩ := corr_wait_loc he
    have ho' : ObjOff (Correction.pollOff d.scheduler.site) := by
      unfold ObjOff
      rcases ho with ⟨st, k, -, ho⟩ | ⟨-, ho⟩ <;> omega
    obtain ⟨q', hq⟩ := objOff_init ho'
    exact ⟨_, _, rfl, ho', by have := obj_initFirst hp hX hFw g q'; rwa [hq] at this⟩
  · obtain ⟨rfl, ho⟩ := corr_wait_loc he
    obtain ⟨Y, hcY, htake, hget⟩ := hY
    rcases corr_mbar_use hp hcY (launchFollow hp hcY) hw8.1 hw8.2 hget rfl
        (fun c h => by cases h) with ⟨a, ha, hl, hk⟩ | ⟨a, ok, ha, hl, hk⟩
    · cases hk
    simp only [Kind.wait.injEq] at hk
    obtain ⟨-, hq, -⟩ := hk
    obtain rfl : Correction.pollOff d.scheduler.site = a := obj_inj hl
    rw [htake] at hq
    rcases ho with ⟨st, k, hsite, ho⟩ | ⟨⟨b, hsite⟩, ho⟩
    · obtain ⟨R, -, -, hok, h0⟩ := corr_fw_at hp hX hFw hub hpd.1 hσ hsite
      rw [hok] at hq
      fin_cases k
      · have ho' : Correction.pollOff d.scheduler.site = 144 + 8 * st.val := ho
        rw [ho'] at hst hq
        refine o_lag hp hX hFw hub hpd.1 hσ hsite hst ?_
        rw [hpar, hq]
        fin_cases st <;> simp [corrΔ]
      · have ho' : Correction.pollOff d.scheduler.site = 224 + 8 * st.val := by rw [ho]; simp; omega
        rw [ho'] at hst hq
        have hph := free_first hp hX hFw hpd.1 hσ hE st hw8 h0 hst
        exfalso
        rw [hph, hq] at hpar
        revert hpar
        fin_cases st <;> simp [corrΔ]
    · obtain ⟨hok, h0, -⟩ := corr_wend_at hp hX hFw hub hpd.1 hσ hsite
      rw [ho] at hst hq
      rw [hok] at hq
      cases b with
      | true =>
        exact free_last hp hX hFw hff hub hpd.1 hσ hsite hst (by rw [hpar, hq]; simp [corrΔ])
      | false =>
        have hph := free_first hp hX hFw hpd.1 hσ hE 1 hw8 (h0 rfl) hst
        exfalso
        rw [hph, hq] at hpar
        revert hpar
        simp [corrΔ]

/-- **A released correction lane steps**: every site that is no poll has an instruction a released
lane performs (`corr_kind`), and a blocked poll has an earlier blocker. -/
theorem Prog.correction (hp : Pre p L m) (hs : SafeGoal kernel Assumptions.all L m) :
    RelSteps p L m (Prog.Correction.At p L) := by
  rintro X hmax g σ hpd hrel hσ ⟨⟨d, n, rfl⟩, hr, hc⟩
  cases hw : d.site.isPoll with
  | true => exact corr_poll_rel hp hs hmax hpd hrel hσ hw
  | false =>
    exact site_rel hp hs hmax hpd hrel hσ hr hc (corr_kind hw) fun he => by
      simpa [IsEntry] using he
end Correction

section Softmax
open PTX PTX.Proof PTX.Flow

variable {p : Params} {L : Launch} {m : Mem0}

/-- A softmax state at an instruction in `Rest`. -/
@[expose] def Prog.Softmax.At (p : Params) (L : Launch) (g : Nat) (σ : (thread p L g).D) : Prop :=
  (∃ d n, σ = (.inr ⟨.softmax, d⟩, n)) ∧ RestAt p L g σ ∧
    ¬ CollAt p L g σ

/-- A released softmax lane at a poll steps. -/
theorem soft_poll_rel (hp : Pre p L m) (hs : SafeGoal kernel Assumptions.all L m) {X : Execution}
    (hmax : Maximal L kernel Assumptions.all m X) {g : Nat} {d : (frag p L g .softmax).D}
    {n : Cls → Nat} (hpd : Frame.Pending L X g) (hrel : Step.Released L X g)
    (hσ : Frame.stateAt (thread p L) X g (X.tr g).length = some (some (.inr ⟨.softmax, d⟩, n)))
    (hw : d.site.isPoll = true) : StepsAt p L m X (.thread g) := by
  have hX := hmax.1
  have hFw := launchFollow hp hX
  have hub := Sched.safe_noUb (hs.2 X hX)
  have hff := fault_free' hs hX
  have hw8 := (soft_end hp hX hFw hub hpd.1 hσ).1
  refine wait_rel hp hs hmax hpd hrel hσ (fun h => ?_) (fun ins hi => soft_wait hw hi)
    (fun pc l q ok sc he => ?_) fun pc l q sc f he hst hY hpar => ?_
  · simp only [IsEntry] at h
    rw [h] at hw
    cases hw
  · obtain ⟨rfl, ho⟩ := soft_wait_loc hw8 he
    have ho' : ObjOff (8 * (Prologue.warpIndex L g / 4) + Softmax.pollOff d.scheduler.site) := by
      unfold ObjOff; omega
    obtain ⟨q', hq⟩ := objOff_init ho'
    exact ⟨_, _, rfl, ho', by have := obj_initFirst hp hX hFw g q'; rwa [hq] at this⟩
  · obtain ⟨rfl, ho⟩ := soft_wait_loc hw8 he
    obtain ⟨Y, hcY, htake, hget⟩ := hY
    rcases soft_mbar_use hp hcY (launchFollow hp hcY) hw8 hget rfl (fun c h => by cases h) with
      ⟨a, ha, hl, hk⟩ | ⟨a, ok, ha, hl, hk⟩
    · cases hk
    · simp only [Kind.wait.injEq] at hk
      obtain ⟨-, hq, -⟩ := hk
      have ha' : a = Softmax.pollOff d.scheduler.site := by
        have := obj_inj hl
        omega
      subst ha'
      rw [htake] at hq
      rcases ho with ho | ho
      · rw [ho] at hst hq
        exact credit_lag hp hX hFw hff hub hpd.1 hσ ho hst (by
          rw [hpar, hq]; simp [softΔ])
      · rcases soft_site_of_off ho with ⟨r, hsite⟩ | ⟨b, hsite⟩
        · rw [hsite] at hst hq
          exact s_lag hp hX hFw hff hub hpd.1 hσ hsite hst (by
            rw [hpar, hq]; simp [softΔ, soft_ws_off])
        · rw [hsite] at hst hq
          exact bias_lag hp hX hFw hff hub (tmaBytes hp hX hFw) hpd.1 hσ hsite hst (by
            rw [hpar, hq]; simp [softΔ, soft_wb_off])

/-- **A released softmax lane steps**, from its open part: every site that is no poll has an
instruction a released lane performs (`soft_kind`). -/
theorem Prog.softmax (hp : Pre p L m) (hs : SafeGoal kernel Assumptions.all L m) :
    RelSteps p L m (Prog.Softmax.At p L) := by
  rintro X hmax g σ hpd hrel hσ ⟨⟨d, n, rfl⟩, hr, hc⟩
  cases hw : d.site.isPoll with
  | true =>
    exact soft_poll_rel hp hs hmax hpd hrel hσ hw
  | false =>
    exact site_rel hp hs hmax hpd hrel hσ hr hc (soft_kind hw) fun he => by
      simpa [IsEntry] using he
end Softmax

end PTX.Kernels.TmlFa4Fwd.Proof.Top
