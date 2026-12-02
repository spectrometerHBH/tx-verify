-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.TmlFa4Fwd.Proof.Ref.TraceMma
public import Kernels.TmlFa4Fwd.Proof.Ref.TraceMmaIssue
public import Kernels.TmlFa4Fwd.Proof.Ref.TraceStart
public import Kernels.TmlFa4Fwd.Proof.Ref.TraceLoader
public import Kernels.TmlFa4Fwd.Proof.Ref.NextLag
public import Kernels.TmlFa4Fwd.Proof.Protocol.Tmem
import Kernels.TmlFa4Fwd.Proof.Ref.MmaV5
public import Kernels.TmlFa4Fwd.Proof.Ref.TraceScanEpi
public import Kernels.TmlFa4Fwd.Proof.Ref.TraceScanCorr
import Kernels.TmlFa4Fwd.Proof.Ref.EpilogueV5
import Kernels.TmlFa4Fwd.Proof.Ref.CorrectionControlV5
public import Kernels.TmlFa4Fwd.Proof.Ref.TraceCorrSite
public import Kernels.TmlFa4Fwd.Proof.Ref.TraceCorr
public import Kernels.TmlFa4Fwd.Proof.Ref.FactsSched
import Kernels.TmlFa4Fwd.Proof.Ref.SoftmaxControlV5
import Kernels.TmlFa4Fwd.Assumptions.Transparency
import Kernels.TmlFa4Fwd.Proof.Cert.Shard3
import Kernels.TmlFa4Fwd.Proof.Cert.Shard4
import Kernels.TmlFa4Fwd.Proof.Cert.Shard5
import Lemmas.V5.Cert.ShardLookup
import Lemmas.V5.SiteStep.Mem
import Lemmas.V5.SiteStep.Sync
import Lemmas.V5.SiteStep.Tc
import Tactics.PccClose
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
public import Kernels.TmlFa4Fwd.Proof.Ref.Agree
import Kernels.TmlFa4Fwd.Proof.Ref.StartupV5
import Tactics.KernelRfl
import Lemmas.Kernel.Progress.WarpReady

public section

/-! # The per-warp collectives in closed form (`LocalUb.Aligned.TcSched`)

A lane's `n`-th warp-collective `tcgen05` event (`isTcColl`) has a pc and static part that are
a function of its CTA, its warp and `n` (`TcRole`, per role): the MMA warp's are its three
resource operations (`tcRole_mma`), the startup, output and loader warps have none
(`noTc_epi`, `noTc_ld`), and the softmax and correction warps' are their Tensor Memory loads,
stores and waits (premises). `tcSched` assembles the body of `LocalUb.Aligned.TcSched`. -/

namespace PTX.Kernels.TmlFa4Fwd.Proof.CollPins
open PTX PTX.V5 PTX.V5.Core PTX.Kernels.TmlFa4Fwd.Proof.Thread

noncomputable section

variable {p : Params} {L : Launch} {m : Mem0} {X : Execution}

/-- Role `r`'s lanes' warp-collective `tcgen05` events in closed form. -/
@[expose] def TcRole (_p : Params) (L : Launch) (X : Execution) (r : Role)
    (P : Nat → Nat → Nat → Nat × TcKind) (N : Nat → Nat → Nat) : Prop :=
  (∀ {g k pc kd}, g < L.threads → Role.ofWarp (Thread.warp L g) = r →
      X.get (g, k) = some ⟨pc, .tc kd⟩ → isTcColl ⟨pc, .tc kd⟩ = true →
      (pc, tcStatic kd) =
        P (Iface.cta L g) (Thread.warp L g) (((X.tr g).take k).countP isTcColl) ∧
      ((X.tr g).take k).countP isTcColl < N (Iface.cta L g) (Thread.warp L g)) ∧
  ∀ {g k pc}, g < L.threads → Role.ofWarp (Thread.warp L g) = r →
      X.get (g, k) = some ⟨pc, .exit⟩ →
      N (Iface.cta L g) (Thread.warp L g) ≤ (X.tr g).countP isTcColl

private theorem noUb_ev (hub : ¬ HasUb X) {g k : Nat} {e : Event}
    (he : X.get (g, k) = some e) : ∀ f, e.kind ≠ .ub f := by
  intro f hf
  obtain ⟨pc, kd⟩ := e
  simp only at hf
  subst hf
  exact hub ⟨(g, k), pc, f, he⟩

private theorem fires_pc {pc : Nat} {t : Tmpl} {e : Event} {o : Option TState}
    (hf : Fires pc t e o) : e.pc = pc := by
  cases t <;> simp only [Fires] at hf <;> aesop

/-- An event of a followed role state is at the state's pc. -/
private theorem role_pc (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    {g k : Nat} {e : Event} (he : X.get (g, k) = some e) (hub : ∀ f, e.kind ≠ .ub f)
    {i : Role} {d : (Thread.roleCtl p L g i).D}
    (hσ : Frame.stateAt (Thread.ctl p L) X g k = some (some (.inr ⟨i, d⟩))) :
    e.pc = (Thread.roleCtl p L g i).pc d := by
  obtain ⟨_t, _ins, _o, -, -, -, hf⟩ := Thread.fires hp hX he hub hσ
  exact fires_pc hf

/-- The startup makes no warp-collective `tcgen05` event. -/
theorem noTc_start (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X) {g k : Nat}
    (hg : g < L.threads) {e : Event} (he : X.get (g, k) = some e) (hub : ∀ f, e.kind ≠ .ub f)
    (hs : InStart p L X g k) : isTcColl e = false := by
  obtain ⟨pc, kd⟩ := e
  rcases TraceStart.start_kind hp hX hg he hub hs with ⟨_, _, _, _, _, _, h⟩ | ⟨_, _, h⟩ |
    ⟨_, h, -⟩ | h | h <;> simp only at h <;> subst h <;> rfl

/-- **An output lane makes no warp-collective `tcgen05` event.** -/
theorem noTc_epi (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (htr : Frame.Tracked (ctl p L) X) (hub : ¬ HasUb X) {g k : Nat} (hg : g < L.threads)
    (hw : Role.ofWarp (Thread.warp L g) = .epilogue) {e : Event}
    (he : X.get (g, k) = some e) : isTcColl e = false := by
  have h := NextLag.epi_epiK hp hX htr hub hg hw he
  obtain ⟨pc, kd⟩ := e
  cases kd <;> simp_all [NextLag.epiK, isTcColl]

/-- **A loader lane makes no warp-collective `tcgen05` event.** -/
theorem noTc_ld (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (htr : Frame.Tracked (ctl p L) X) (hub : ¬ HasUb X) {g k : Nat} (hg : g < L.threads)
    {b : Bool} (hw : Role.ofWarp (Thread.warp L g) = .loader b) {e : Event}
    (he : X.get (g, k) = some e) : isTcColl e = false := by
  have hue := noUb_ev hub he
  rcases Thread.role_at hp hX htr he hue hw with ⟨s, hσ⟩ | ⟨d, hσ⟩
  · exact noTc_start hp hX hg he hue ⟨s, hσ⟩
  · cases hc : isTcColl e
    · rfl
    exfalso
    obtain ⟨pc, kd⟩ := e
    cases kd <;> simp only [isTcColl, reduceCtorEq] at hc
    rename_i tk
    exact TraceLoader.not_kind hp hX ⟨hw, d, hσ⟩ he rfl
      (by cases tk <;> simp [TraceLoader.QuietK]) (by intros; simp) (by intros; simp)
      (by intros; simp) (by intros; simp) (by intros; simp) (by intros; simp)

/-! ## The MMA warp -/

/-- The MMA warp's collectives: the allocation, the relinquishment, the deallocation. -/
@[expose] def mmaP (L : Launch) (c n : Nat) : Nat × TcKind :=
  match n with
  | 0 => (1909, .resource .one (some ⟨.shared, c, L.sharedBase + 312⟩) (.alloc 512))
  | 1 => (2763, .resource .one none .relinquish)
  | _ => (2766, .resource .one none (.dealloc 0 512))

/-- An MMA lane's warp-collective `tcgen05` events are its resource operations. -/
private theorem mma_tcColl (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (htr : Frame.Tracked (ctl p L) X) {g k : Nat} (hg : g < L.threads)
    (hm : Iface.IsMma L g) {e : Event} (he : X.get (g, k) = some e) :
    isTcColl e = Tmem.Pair.isTmemOp e := by
  by_cases hub : ∃ f, e.kind = .ub f
  · obtain ⟨f, hf⟩ := hub
    obtain ⟨pc, kd⟩ := e
    simp only at hf; subst hf; rfl
  have hue : ∀ f, e.kind ≠ .ub f := fun f h => hub ⟨f, h⟩
  rcases Thread.start_or_role hp hX htr he hue with hs | hq
  · rw [noTc_start hp hX hg he hue hs]
    obtain ⟨pc, kd⟩ := e
    rcases TraceStart.start_kind hp hX hg he hue hs with ⟨_, _, _, _, _, _, h⟩ | ⟨_, _, h⟩ |
      ⟨_, h, -⟩ | h | h <;> simp only at h <;> subst h <;> rfl
  · have hw : Thread.warp L g = 12 := hm
    have h12 : Role.ofWarp (warp L g) = .mma := by rw [hw]; rfl
    have hq' : InRole p L X g k .mma := h12 ▸ hq
    have hk := TraceMma.role_kind hp hX hq' he
    obtain ⟨pc, kd⟩ := e
    simp only [TraceMma.MmaKind, TraceMma.CodeKind] at hk
    rcases hk with ⟨_, _, _, h⟩ | ⟨_, _, _, h⟩ | ⟨_, _, h⟩ | h | ⟨_, _, h⟩ |
      ⟨_, _, _, _, _, _, h⟩ | ⟨_, _, _, h⟩ | ⟨_, _, _, _, h⟩ | ⟨_, _, h⟩ |
      ⟨_, _, _, _, h⟩ | ⟨_, h⟩ | ⟨_, _, h⟩ | h | ⟨_, h⟩ <;>
      (subst h; rfl)

/-- The count of an MMA lane's collectives is its count of resource operations. -/
private theorem mma_count (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (htr : Frame.Tracked (ctl p L) X) {g : Nat} (hg : g < L.threads) (hm : Iface.IsMma L g)
    (k : Nat) :
    ((X.tr g).take k).countP isTcColl = Tmem.Pair.tmemOps ((X.tr g).take k) := by
  unfold Tmem.Pair.tmemOps
  apply List.countP_congr
  intro e hmem
  obtain ⟨j, hj, hje⟩ := List.getElem_of_mem hmem
  rw [List.length_take] at hj
  have hget : X.get (g, j) = some e := by
    change (X.tr g)[j]? = some e
    rw [← hje, List.getElem_take]; exact List.getElem?_eq_getElem _
  rw [mma_tcColl hp hX htr hg hm hget]

/-- **The pc of an MMA lane's relinquishment and deallocation.** -/
private theorem mma_res_pc (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (htr : Frame.Tracked (ctl p L) X) {g k pc : Nat} (hg : g < L.threads)
    (hm : Iface.IsMma L g) {grp : CtaGroup} {dst : Option Loc} {act : Tmem.Request}
    (he : X.get (g, k) = some ⟨pc, .tc (.resource grp dst act)⟩) :
    (act = .relinquish → pc = 2763 ∧ dst = none) ∧
      (∀ a n, act = .dealloc a n → pc = 2766 ∧ dst = none) := by
  have hue : ∀ f, Kind.tc (.resource grp dst act) ≠ .ub f := fun f h => by cases h
  obtain ⟨-, d, hσ⟩ := TraceMma.in_mma hp hX htr hg hm he hue rfl
  have hpc := role_pc hp hX he hue hσ
  obtain ⟨t, ins, o, hat, -, hc, hf⟩ := Thread.fires hp hX he hue hσ
  rcases d with s | ⟨u, c⟩
  · have hx : s.exit = none := by
      cases s
      · rfl
      · rfl
      · rfl
      · exact absurd hσ (fun h => TraceMma.not_enter
          (List.getElem?_eq_some_iff.mp he).1.le h)
    rcases TraceMma.start_event hp hat hc hf hx with ⟨-, inst, h⟩ | ⟨-, h⟩ | ⟨-, bs, h⟩ <;>
      cases h
    exact ⟨fun h => (nomatch h), fun _ _ h => (nomatch h)⟩
  · have hev : Mma.Ev p L g c _ := Mma.shape hp hat hc hf
    have hop := TraceMma.ev_op hev hue
    simp only [Tmem.Pair.isTmemOp] at hop
    obtain ⟨site, v⟩ := c
    cases site <;> simp only [TraceMma.opSite, Bool.true_eq_false] at hop
    case relinq l =>
      have h := TraceMma.relinq_event (d := ⟨.relinq l, v⟩) (t := t) hp hc hf rfl
      simp only [Kind.tc.injEq, TcKind.resource.injEq] at h
      obtain ⟨-, rfl, rfl⟩ := h
      exact ⟨fun _ => ⟨hpc, rfl⟩, fun _ _ h => (nomatch h)⟩
    case dealloc l =>
      obtain ⟨a, h, -⟩ := TraceMma.dealloc_event hp hat hc hf hue rfl
      simp only [Kind.tc.injEq, TcKind.resource.injEq] at h
      obtain ⟨-, rfl, rfl⟩ := h
      exact ⟨fun h => (nomatch h), fun _ _ _ => ⟨hpc, rfl⟩⟩

/-- **The MMA warp's collectives in closed form.** -/
theorem tcRole_mma (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (ht : Iface.ThreadFacts L X) (htr : Frame.Tracked (ctl p L) X)
    (hq : Protocol.TmemProto L X) :
    TcRole p L X .mma (fun c _ n => mmaP L c n) (fun _ _ => 3) := by
  have hmm : ∀ {g}, Role.ofWarp (Thread.warp L g) = .mma → Iface.IsMma L g := by
    intro g h
    by_contra hn
    have hn' : Thread.warp L g ≠ 12 := hn
    unfold Role.ofWarp at h
    split_ifs at h
  refine ⟨fun {g k pc kd} hg hr he hc => ?_, fun {g k pc} hg hr he => ?_⟩
  · have hm := hmm hr
    obtain ⟨grp, dst, act, rfl⟩ : ∃ grp dst act, kd = .resource grp dst act := by
      have h := mma_tcColl hp hX htr hg hm he
      rw [hc] at h
      cases kd <;> simp [Tmem.Pair.isTmemOp] at h
      exact ⟨_, _, _, rfl⟩
    have hn := mma_count hp hX htr hg hm k
    obtain ⟨rfl, hsh, hcase⟩ := TraceMma.res_at hp hX htr hg hm he
    have hpcs := mma_res_pc hp hX htr hg hm he
    change Tmem.Pair.TmemShape (Tmem.Pair.tmemOps ((X.tr g).take k)) act at hsh
    rw [hn]
    refine ⟨?_, Tmem.Pair.lt_of_tmemShape hsh⟩
    generalize Tmem.Pair.tmemOps ((X.tr g).take k) = n at hsh
    rcases n with _ | _ | _ | n <;> simp only [Tmem.Pair.TmemShape] at hsh
    · subst hsh
      rcases hcase with ⟨-, hd, -, hpc, -⟩ | h | ⟨a, ta, h, -⟩
      · subst hd hpc; rfl
      · cases h
      · cases h
    · subst hsh
      obtain ⟨h1, h2⟩ := hpcs.1 rfl
      subst h1 h2; rfl
    · obtain ⟨a, rfl⟩ := hsh
      have h0 := Protocol.dealloc_zero hp hX ht (Protocol.tmemFacts ht) hq hg he
      subst h0
      obtain ⟨h1, h2⟩ := hpcs.2 _ _ rfl
      subst h1 h2; rfl
  · have hm := hmm hr
    have h3 := TraceMma.mma_tmem_exit hp hX htr hg hm he
    have hn := mma_count hp hX htr hg hm (X.tr g).length
    rw [List.take_length] at hn
    change Tmem.Pair.tmemOps ((X.tr g).take k) = 3 at h3
    have hle : Tmem.Pair.tmemOps ((X.tr g).take k) ≤ Tmem.Pair.tmemOps (X.tr g) :=
      (List.take_sublist _ _).countP_le
    change 3 ≤ _
    omega

/-! ## Assembly -/

/-- The collectives of `tcSched`. -/
@[expose] def tcP (Ps Pc : Nat → Nat → Nat → Nat × TcKind) (L : Launch) (c w n : Nat) :
    Nat × TcKind :=
  match Role.ofWarp w with
  | .softmax => Ps c w n
  | .correction => Pc c w n
  | .mma => mmaP L c n
  | _ => (0, .waitLd)

/-- The totals of `tcSched`. -/
@[expose] def tcN (Ns Nc : Nat → Nat → Nat) (c w : Nat) : Nat :=
  match Role.ofWarp w with
  | .softmax => Ns c w
  | .correction => Nc c w
  | .mma => 3
  | _ => 0

/-- **The warp-collective `tcgen05` events in closed form** (`LocalUb.Aligned.TcSched`, stated
unfolded), given the softmax and correction lanes'. -/
theorem tcSched (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (ht : Iface.ThreadFacts L X) (htr : Frame.Tracked (ctl p L) X) (hub : ¬ HasUb X)
    (hq : Protocol.TmemProto L X)
    (hsoft : ∃ P N, TcRole p L X .softmax P N) (hcorr : ∃ P N, TcRole p L X .correction P N) :
    ∃ (P : Nat → Nat → Nat → Nat × TcKind) (N : Nat → Nat → Nat),
      (∀ {g k pc kd}, g < L.threads → X.get (g, k) = some ⟨pc, .tc kd⟩ →
        isTcColl ⟨pc, .tc kd⟩ = true →
        (pc, tcStatic kd) = P (Iface.cta L g) (warp L g) (((X.tr g).take k).countP isTcColl) ∧
        ((X.tr g).take k).countP isTcColl < N (Iface.cta L g) (warp L g)) ∧
      ∀ {g k pc}, g < L.threads → X.get (g, k) = some ⟨pc, .exit⟩ →
        N (Iface.cta L g) (warp L g) ≤ (X.tr g).countP isTcColl := by
  obtain ⟨Ps, Ns, hs1, hs2⟩ := hsoft
  obtain ⟨Pc, Nc, hc1, hc2⟩ := hcorr
  obtain ⟨hm1, hm2⟩ := tcRole_mma hp hX ht htr hq
  refine ⟨tcP Ps Pc L, tcN Ns Nc, fun {g k pc kd} hg he hc => ?_, fun {g k pc} hg he => ?_⟩
  · unfold tcP tcN
    obtain ⟨i, hi⟩ : ∃ i, Role.ofWarp (warp L g) = i := ⟨_, rfl⟩
    rw [hi]
    cases i with
    | softmax => exact hs1 hg hi he hc
    | correction => exact hc1 hg hi he hc
    | mma => exact hm1 hg hi he hc
    | epilogue => rw [noTc_epi hp hX htr hub hg hi he] at hc; cases hc
    | loader b => rw [noTc_ld hp hX htr hub hg hi he] at hc; cases hc
    | stub r =>
      exfalso
      have hw : warp L g < 16 := by
        have hb := hp.block
        have := Nat.mod_lt g (show 0 < L.block by omega)
        unfold warp; omega
      unfold Role.ofWarp at hi
      split_ifs at hi; omega
  · unfold tcN
    obtain ⟨i, hi⟩ : ∃ i, Role.ofWarp (warp L g) = i := ⟨_, rfl⟩
    rw [hi]
    cases i with
    | softmax => exact hs2 hg hi he
    | correction => exact hc2 hg hi he
    | mma => exact hm2 hg hi he
    | _ => exact Nat.zero_le _

end
end PTX.Kernels.TmlFa4Fwd.Proof.CollPins

namespace PTX.Kernels.TmlFa4Fwd.Proof.CollPins
open PTX PTX.V5 PTX.V5.Progress PTX.Kernels.TmlFa4Fwd.Proof.Thread
open PTX.Kernels.TmlFa4Fwd.Proof.Arith32

noncomputable section

variable {p : Params} {L : Launch} {m : Mem0} {X : Execution}

/-! ## Reduction to the roles -/

/-- Every static part of `F` has the full mask. -/
@[expose] def FullF (F : Nat × Nat → Nat → CollShape) : Prop := ∀ c n, (F c n).Full

/-- **Role `r`'s share of `WarpRec`**: a lane of a warp of role `r`, at a followed state, makes
its `n`-th warp collective with static part `F (cta, warp) n`. -/
@[expose] def WarpRole (p : Params) (L : Launch) (X : Execution) (r : Role)
    (F : Nat × Nat → Nat → CollShape) : Prop :=
  ∀ {g k : Nat} {e : Event} {d : (ctl p L g).D}, g < L.threads →
    Role.ofWarp (warp L g) = r → Frame.stateAt (ctl p L) X g k = some (some d) →
    X.get (g, k) = some e → isWarpColl e = true →
    kindShape e.kind = some (F (NextLag.wkey L g) (((X.tr g).take k).countP isWarpColl))

/-- The static parts of all warps, by the role of the warp. -/
@[expose] def roleF (Fs Fc Fm Fe : Nat × Nat → Nat → CollShape)
    (Fl : Bool → Nat × Nat → Nat → CollShape) (key : Nat × Nat) (n : Nat) : CollShape :=
  match Role.ofWarp key.2 with
  | .softmax => Fs key n
  | .correction => Fc key n
  | .mma => Fm key n
  | .epilogue => Fe key n
  | .loader b => Fl b key n
  | .stub _ => .shfl .idx 0 0

/-- **`WarpRec` from the roles' shares.** -/
theorem warpRec_of (hp : Pre p L m)
    (hs : ∃ F, FullF F ∧ WarpRole p L X .softmax F)
    (hc : ∃ F, FullF F ∧ WarpRole p L X .correction F)
    (hm : ∃ F, FullF F ∧ WarpRole p L X .mma F)
    (he : ∃ F, FullF F ∧ WarpRole p L X .epilogue F)
    (hl : ∀ b, ∃ F, FullF F ∧ WarpRole p L X (.loader b) F) :
    WarpRec (ctl p L) X (NextLag.wkey L) := by
  obtain ⟨Fs, fs, rs⟩ := hs
  obtain ⟨Fc, fc, rc⟩ := hc
  obtain ⟨Fm, fm, rm⟩ := hm
  obtain ⟨Fe, fe, re⟩ := he
  choose Fl fl rl using hl
  refine ⟨roleF Fs Fc Fm Fe Fl, fun c n => ?_, fun {g k e d} hg hd he hcl => ?_⟩
  · unfold roleF
    split
    · exact fs c n
    · exact fc c n
    · exact fm c n
    · exact fe c n
    · exact fl _ c n
    · trivial
  · have hw : (NextLag.wkey L g).2 = warp L g := rfl
    obtain ⟨r, hr⟩ : ∃ r, Role.ofWarp (warp L g) = r := ⟨_, rfl⟩
    unfold roleF
    rw [hw, hr]
    cases r with
    | softmax => exact rs hg hr hd he hcl
    | correction => exact rc hg hr hd he hcl
    | mma => exact rm hg hr hd he hcl
    | epilogue => exact re hg hr hd he hcl
    | loader b => exact rl b hg hr hd he hcl
    | stub x =>
      exfalso
      have hw16 : warp L g < 16 := by
        have hb := hp.block
        have := Nat.mod_lt g (show 0 < L.block by omega)
        unfold warp; omega
      unfold Role.ofWarp at hr
      split_ifs at hr; omega

/-! ## The scheduler scan's static parts -/

/-- **Collective `o` of pass `late` of CTA `c`'s scheduler scan**: per round the `down`, the five
`up` and the `total` shuffle, then the ballot and one or two shuffles from the chosen lane. -/
@[expose] def scanShape (p : Params) (c : Nat) (late : Bool) (o : Nat) : CollShape :=
  if o < 7 * (TraceScan.endR p c late + 1) then
    if o % 7 = 0 then .shfl .down 1 31
    else if o % 7 < 6 then .shfl .up (2 ^ (o % 7 - 1)) 0
    else .shfl .idx 31 31
  else if o = 7 * (TraceScan.endR p c late + 1) then .vote 4294967295
  else if o = 7 * (TraceScan.endR p c late + 1) + 1 ∧
      scmpi .eq .b (TraceScan.balv p c late (TraceScan.endR p c late)) 0 = false then
    .shfl .idx (truncBits 32 (addi (popc
      (TraceScan.balv p c late (TraceScan.endR p c late))) (-1))).toNat 31
  else .shfl .idx (truncBits 32 (popc
    (TraceScan.balv p c late (TraceScan.endR p c late)))).toNat 31

theorem scanShape_full (p : Params) (c : Nat) (late : Bool) (o : Nat) :
    (scanShape p c late o).Full := by
  unfold scanShape; split_ifs <;> trivial

/-- The startup's three shuffles, the scheduler's first pass, `x` ballots, then the second
pass. -/
@[expose] def passVF (p : Params) (c x n : Nat) : CollShape :=
  if n < 3 then .shfl .idx 0 31
  else if n - 3 < TraceScan.passLen p c false then scanShape p c false (n - 3)
  else if n - 3 - TraceScan.passLen p c false < x then .vote 4294967295
  else scanShape p c true (n - 3 - TraceScan.passLen p c false - x)

theorem passVF_full (p : Params) (c x n : Nat) : (passVF p c x n).Full := by
  unfold passVF; split_ifs
  · trivial
  · exact scanShape_full ..
  · rfl
  · exact scanShape_full ..

/-- The output warp's static parts: the scheduler's two passes. -/
@[expose] def passF (p : Params) (key : Nat × Nat) (n : Nat) : CollShape := passVF p key.1 0 n

theorem passF_full (p : Params) : FullF (passF p) := fun c n => passVF_full p c.1 0 n

/-- A collective at offset `o` of a pass that starts after `n0` shuffles and `v0` ballots (and
the `x` ballots before the second pass). -/
theorem passVF_at (hp : Pre p L m) {c x : Nat} {late : Bool} {n0 v0 o : Nat}
    (hP : TraceScan.PassStart p c late n0 v0)
    (ho : late = false → o < TraceScan.passLen p c false) :
    passVF p c x (n0 + v0 + cond late x 0 + o) = scanShape p c late o := by
  cases late
  · obtain ⟨rfl, rfl⟩ := NextLag.pl_start1 hP
    have := ho rfl
    rw [Bool.cond_false, show 3 + 0 + 0 + o = o + 3 by omega]
    unfold passVF
    simp only [show ¬ o + 3 < 3 by omega, Nat.add_sub_cancel, this, ↓reduceIte]
  · have h2 := NextLag.pl_start2 hp hP
    rw [Bool.cond_true]
    unfold passVF
    simp only [show ¬ n0 + v0 + x + o < 3 by omega,
      show ¬ n0 + v0 + x + o - 3 < TraceScan.passLen p c false by omega,
      show ¬ n0 + v0 + x + o - 3 - TraceScan.passLen p c false < x by omega,
      show n0 + v0 + x + o - 3 - TraceScan.passLen p c false - x = o by omega, ↓reduceIte]

/-- A round's collective `j < 7`. -/
theorem scanShape_round (hp : Pre p L m) {c : Nat} {late : Bool} {r j : Nat}
    (hR : TraceScan.Reached p c late r) (hj : j < 7) :
    scanShape p c late (7 * r + j) =
      if j = 0 then .shfl .down 1 31 else if j < 6 then .shfl .up (2 ^ (j - 1)) 0
      else .shfl .idx 31 31 := by
  have hle := hR.le_end (TraceScan.end_endR hp (c := c) (late := late))
  unfold scanShape
  simp only [show 7 * r + j < 7 * (TraceScan.endR p c late + 1) by omega,
    show (7 * r + j) % 7 = j by omega, ↓reduceIte]

/-- A round's collective at its offset from the pass's start. -/
theorem passVF_round (hp : Pre p L m) {c x : Nat} {late : Bool} {n0 v0 r j : Nat}
    (hP : TraceScan.PassStart p c late n0 v0) (hR : TraceScan.Reached p c late r) (hj : j < 7) :
    passVF p c x (n0 + v0 + cond late x 0 + (7 * r + j)) =
      if j = 0 then .shfl .down 1 31 else if j < 6 then .shfl .up (2 ^ (j - 1)) 0
      else .shfl .idx 31 31 := by
  rw [passVF_at hp hP (fun h => by subst h; have := NextLag.pl_reached hp hR; omega),
    scanShape_round hp hR hj]

/-- A collective after a pass's rounds, when the pass votes. -/
theorem passVF_end (hp : Pre p L m) {c x : Nat} {late : Bool} {n0 v0 R i : Nat}
    (hP : TraceScan.PassStart p c late n0 v0) (hE : TraceScan.End p c late R)
    (hv : scmp .ge .s (TraceScan.gxv p c late R) (Epilogue.batchOf p late) = false)
    (hi : i ≤ TraceScan.selN (TraceScan.balv p c late R)) :
    passVF p c x (n0 + v0 + cond late x 0 + (7 * (R + 1) + i)) =
      scanShape p c late (7 * (R + 1) + i) := by
  refine passVF_at hp hP fun h => ?_
  subst h
  rw [NextLag.pl_vote hp hE hv]
  omega

theorem scanShape_vote (hp : Pre p L m) {c : Nat} {late : Bool} {R : Nat}
    (hE : TraceScan.End p c late R) : scanShape p c late (7 * (R + 1) + 0) = .vote 4294967295 := by
  obtain rfl := (TraceScan.endR_eq hp hE).symm
  unfold scanShape
  simp

theorem scanShape_pre (hp : Pre p L m) {c : Nat} {late : Bool} {R : Nat}
    (hE : TraceScan.End p c late R)
    (hb : scmpi .eq .b (TraceScan.balv p c late R) 0 = false) :
    scanShape p c late (7 * (R + 1) + 1) = .shfl .idx (truncBits 32 (addi (popc
      (TraceScan.balv p c late R)) (-1))).toNat 31 := by
  obtain rfl := (TraceScan.endR_eq hp hE).symm
  unfold scanShape
  simp [hb]

theorem scanShape_tiles (hp : Pre p L m) {c : Nat} {late : Bool} {R : Nat}
    (hE : TraceScan.End p c late R) :
    scanShape p c late (7 * (R + 1) + TraceScan.selN (TraceScan.balv p c late R)) =
      .shfl .idx (truncBits 32 (popc (TraceScan.balv p c late R))).toNat 31 := by
  obtain rfl := (TraceScan.endR_eq hp hE).symm
  unfold scanShape
  generalize TraceScan.balv p c late (TraceScan.endR p c late) = b
  generalize TraceScan.endR p c late = R
  have h1 := (TraceScan.selN_pos b).1
  unfold TraceScan.selN
  by_cases hb : scmpi .eq .b b 0 = true
  · simp [hb]
  · simp [hb]

/-! ## The output warp -/

/-- **A warp collective of a scan site** of a state holding the reference values (`Fits`, the
scheduler scan of every role) has the static part `passVF` of its counts, `x` ballots between
the passes. -/
theorem scan_site (hp : Pre p L m) {g : Nat} {d : Epilogue.D} {ns nv x : Nat} {e : Event}
    (hF : TraceScan.Fits p L g d ns nv) (hev : Epilogue.Ev p L g d e)
    (hc : isWarpColl e = true) :
    kindShape e.kind = some (passVF p (g / L.block) x
      (ns + nv + cond (TraceScan.Corr.eLate d.site) x 0)) := by
  obtain ⟨pc, kd⟩ := e
  cases hs : d.site <;> simp only [Epilogue.Ev, hs] at hev <;>
    simp only [TraceScan.Fits, hs] at hF <;> simp only [TraceScan.Corr.eLate]
  case down k' =>
    obtain ⟨r, n0, v0, hP, hR, h1, h2, -⟩ := hF
    obtain ⟨recv, ok, rfl⟩ := hev
    rw [h1, h2, show n0 + 7 * r + v0 + cond k'.late x 0 =
      n0 + v0 + cond k'.late x 0 + (7 * r + 0) by omega,
      passVF_round hp hP hR.1 (by omega)]
    rfl
  case up k' j =>
    obtain ⟨r, n0, v0, hP, hR, h1, h2, -⟩ := hF
    obtain ⟨recv, ok, rfl⟩ := hev
    rw [h1, h2, show n0 + 7 * r + 1 + j.val + v0 + cond k'.late x 0 =
      n0 + v0 + cond k'.late x 0 + (7 * r + (1 + j.val)) by omega,
      passVF_round hp hP hR.1 (by omega)]
    simp only [show 1 + j.val ≠ 0 by omega, show 1 + j.val < 6 by omega, ↓reduceIte,
      show 1 + j.val - 1 = j.val by omega]
    rfl
  case total k' =>
    obtain ⟨r, n0, v0, hP, hR, h1, h2, -⟩ := hF
    obtain ⟨recv, ok, rfl⟩ := hev
    rw [h1, h2, show n0 + 7 * r + 6 + v0 + cond k'.late x 0 =
      n0 + v0 + cond k'.late x 0 + (7 * r + 6) by omega,
      passVF_round hp hP hR.1 (by omega)]
    rfl
  case vote late =>
    obtain ⟨R, n0, v0, hP, hE, h1, h2, -⟩ := hF
    obtain ⟨b, rfl⟩ := hev
    rw [h1, h2, show n0 + 7 * (R + 1) + v0 + cond late x 0 =
      n0 + v0 + cond late x 0 + (7 * (R + 1) + 0) by omega,
      passVF_end hp hP hE.1 hE.2.2.2.2 (by omega), scanShape_vote hp hE.1]
    rfl
  case pre late =>
    obtain ⟨R, n0, v0, hP, hE, h1, h2, -, hB, hb⟩ := hF
    obtain ⟨recv, ok, rfl⟩ := hev
    have hbal := hB.unique (TraceScan.balOf_balv _)
    rw [hbal] at hb ⊢
    have hs1 := (TraceScan.selN_pos (TraceScan.balv p (g / L.block) late R)).1
    rw [h1, h2, show n0 + 7 * (R + 1) + (v0 + 1) + cond late x 0 =
      n0 + v0 + cond late x 0 + (7 * (R + 1) + 1) by omega,
      passVF_end hp hP hE.1 hE.2.2.2.2 hs1, scanShape_pre hp hE.1 hb]
    rfl
  case tiles late =>
    obtain ⟨R, n0, v0, hP, hE, h1, h2, -, hB, -⟩ := hF
    obtain ⟨recv, ok, rfl⟩ := hev
    have hbal := hB.unique (TraceScan.balOf_balv _)
    rw [hbal] at h1 ⊢
    have hs1 := (TraceScan.selN_pos (TraceScan.balv p (g / L.block) late R)).1
    rw [h1, h2, show n0 + 7 * (R + 1) + (TraceScan.selN (TraceScan.balv p (g / L.block) late R)
      - 1) + (v0 + 1) + cond late x 0 = n0 + v0 + cond late x 0 +
        (7 * (R + 1) + TraceScan.selN (TraceScan.balv p (g / L.block) late R)) by omega,
      passVF_end hp hP hE.1 hE.2.2.2.2 le_rfl, scanShape_tiles hp hE.1]
    rfl
  all_goals (exfalso; cases kd <;> simp_all [isWarpColl, Epilogue.isStore])

open TraceSched in
/-- **An output lane's warp collective at a role state** has the static part `passF` of its
count of shuffles and ballots. -/
theorem epi_role (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (hub : ¬ HasUb X) {S : CollSched L} (hI : TraceScan.InputWords p X)
    (hS : TraceScan.EpiSched p L S) {g : Nat} (hg : g < L.threads)
    (hw : Role.ofWarp (warp L g) = .epilogue) (hrb : ∀ k, RecvBefore L X S g k) {k : Nat}
    {d : Epilogue.D} {e : Event}
    (hσ : Frame.stateAt (ctl p L) X g k = some (some (.inr ⟨.epilogue, d⟩)))
    (he : X.get (g, k) = some e) (hc : isWarpColl e = true) :
    kindShape e.kind = some (passF p (NextLag.wkey L g) (TraceScan.shc X g k +
      TraceScan.vtc X g k)) := by
  have hk : k < (X.tr g).length := (List.getElem?_eq_some_iff.mp he).1
  have hF := NextLag.fits_at hp hX hub hI hS hg hw hrb hk.le hσ
  have hnu := Time.noUb_get hub he
  obtain ⟨t, ins, o, hat, -, hcd, hf⟩ := fires hp hX he hnu hσ
  have hev : Epilogue.Ev p L g d e := Epilogue.shape hp hat hcd hf
  have h := scan_site (x := 0) hp hF hev hc
  simp only [Bool.cond_self, Nat.add_zero] at h
  exact h

/-- **A warp collective at a startup state of a warp other than warp 0** is one of the
startup's three shuffles. -/
theorem start_site (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (hub : ¬ HasUb X) {g : Nat} (hg : g < L.threads) (hw0 : warp L g ≠ 0) {k x : Nat}
    {s : Startup.D} {e : Event}
    (hσ : Frame.stateAt (ctl p L) X g k = some (some (.inl s)))
    (he : X.get (g, k) = some e) (hc : isWarpColl e = true) :
    kindShape e.kind = some (passVF p (g / L.block) x (TraceScan.shc X g k +
      TraceScan.vtc X g k)) := by
  have hnu := Time.noUb_get hub he
  have hE := start_ev hp hX he hnu hσ
  have hx := inl_exit (R := roleCtl p L) hσ
  have hei := NextLag.no_ei hp hX hg hw0 hσ
  have hv0 : TraceScan.vtc X g k = 0 := by
    have h1 := TraceStart.start_countP hp hX hg hσ TraceScan.isVoteE
      (fun j e _ hk => by
        rcases hk with ⟨_, _, _, _, _, _, h⟩ | ⟨_, _, h⟩ | ⟨_, h, -⟩ | h | h <;>
          obtain ⟨pc, kd⟩ := e <;> simp only at h <;> subst h <;> rfl)
      (fun e x h => by obtain ⟨pc, kd⟩ := e; simp only at h; subst h; rfl)
    have h2 := countP_mono (X := X) (g := g) TraceScan.isVoteE (show k ≤ k + 1 by omega)
    simp only [TraceScan.vtc]
    omega
  obtain ⟨pc, kd⟩ := e
  obtain ⟨site, x1, x2, x3⟩ := s
  cases site with
  | sh j =>
    have hj := (words hp hX hg hσ).2.2.2 j rfl
    have hsh : TraceScan.shc X g k = j.val := hj
    rw [hsh, hv0]
    have hpf : passVF p (g / L.block) x (j.val + 0) = .shfl .idx 0 31 := by
      unfold passVF; simp [show j.val < 3 from j.isLt]
    rw [hpf]
    rcases j with ⟨_ | _ | _ | j, hj'⟩
    · obtain ⟨r, ok, h⟩ := hE; simp only at h; subst h; rfl
    · obtain ⟨r, ok, h⟩ := hE; simp only at h; subst h; rfl
    · obtain ⟨r, ok, h⟩ := hE; simp only at h; subst h; rfl
    · omega
  | elect j => cases hei
  | init n => cases hei
  | fence => have h : kd = .fenceMbarInit := hE; subst h; cases hc
  | bar => have h : kd = .bar 0 none .sync := hE; subst h; cases hc
  | enter r => simp [exit] at hx

open TraceSched in
/-- **The output warp's share of `WarpRec`.** -/
theorem epi_warpRole (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (htr : Frame.Tracked (ctl p L) X) (hub : ¬ HasUb X) (hI : TraceScan.InputWords p X)
    {S : CollSched L} (hS : TraceScan.EpiSched p L S)
    (hrb : ∀ g < L.threads, ∀ k, RecvBefore L X S g k) :
    WarpRole p L X .epilogue (passF p) := by
  intro g k e d hg hw hd he hc
  have hcnt := (NextLag.epi_counts hp hX htr hub hg hw k).1
  simp only [NextLag.ncoll] at hcnt
  rw [hcnt]
  rcases d with s | ⟨i, d⟩
  · exact start_site hp hX hub hg (by rw [NextLag.ofWarp_epi hp hw]; omega) hd he hc
  · have hi := no_stub hp hX hg hd
    rw [hw] at hi
    subst hi
    exact epi_role hp hX hub hI hS hg hw (hrb g hg) hd he hc

/-! ## The correction warps -/

theorem ofWarp_corr (hp : Pre p L m) {g : Nat} (hw : Role.ofWarp (warp L g) = .correction) :
    8 ≤ warp L g := by
  have hw16 : warp L g < 16 := by
    have := Nat.mod_lt g (show 0 < L.block by rw [hp.block]; omega)
    unfold warp; rw [hp.block] at this ⊢; omega
  revert hw
  generalize warp L g = w at hw16 ⊢
  intro hw
  interval_cases w <;> first | omega | (simp [Role.ofWarp] at hw)

/-- **Every event of a correction lane is `okEv`**: no election, no warp barrier, full-mask
ballots. -/
theorem corr_okEv (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (ht : Frame.Tracked (ctl p L) X) (hub : ¬ HasUb X) {g j : Nat} (hg : g < L.threads)
    (hw : Role.ofWarp (warp L g) = .correction) {e : Event} (he : X.get (g, j) = some e) :
    NextLag.okEv e = true := by
  have hnu := Time.noUb_get hub he
  obtain ⟨σ, hσ⟩ := followed hp hX ht he hnu
  rcases σ with s | ⟨i, d⟩
  · obtain ⟨pc, kd⟩ := e
    have hE := start_ev hp hX he hnu hσ
    have hx := inl_exit (R := roleCtl p L) hσ
    have hei := NextLag.no_ei hp hX hg (by have := ofWarp_corr hp hw; omega) hσ
    obtain ⟨site, x1, x2, x3⟩ := s
    cases site with
    | sh j =>
      rcases j with ⟨_ | _ | _ | j, hj⟩ <;>
        first | (obtain ⟨r, ok, h⟩ := hE; simp only at h; subst h; rfl) | omega
    | elect j => cases hei
    | init n => cases hei
    | fence => have h : kd = .fenceMbarInit := hE; subst h; rfl
    | bar => have h : kd = .bar 0 none .sync := hE; subst h; rfl
    | enter r => simp [exit] at hx
  · have hi := no_stub hp hX hg hσ
    rw [hw] at hi
    subst hi
    obtain ⟨t, ins, o, hat, hin, hc, hf⟩ := fires hp hX he hnu hσ
    have hev := Correction.Control.shape hp hat hin hc hf hnu
    obtain ⟨pc, kd⟩ := e
    cases kd
    all_goals try rfl
    all_goals (rcases d with ⟨site, v, k⟩; cases site <;> simp [Correction.Control.Ev,
      Correction.Control.D.scheduler, Correction.Ev, Correction.rdOrUb, NextLag.okEv] at hev ⊢)
    all_goals first | exact hev.1 | exact hev

/-- The correction lanes' warp collectives are their shuffles and ballots. -/
theorem corr_counts (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (ht : Frame.Tracked (ctl p L) X) (hub : ¬ HasUb X) {g : Nat} (hg : g < L.threads)
    (hw : Role.ofWarp (warp L g) = .correction) (k : Nat) :
    NextLag.ncoll X g k = TraceScan.shc X g k + TraceScan.vtc X g k := by
  refine (NextLag.counts_ok fun e he => ?_).1
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem he
  have hjl : j < (X.tr g).length := by
    have := List.length_take_le k (X.tr g); rw [List.length_take] at hj; omega
  refine corr_okEv hp hX ht hub hg hw (j := j) ?_
  rw [List.getElem_take]; exact List.getElem?_eq_getElem hjl

section CorrRole
open TraceSched TraceScan TraceScan.Corr

/-- A correction scan site (`siteE` an output-warp scan site, before or after the rounds). -/
private theorem corr_scanlike (hp : Pre p L m) {g : Nat} {d : Correction.Control.D}
    {ns nv : Nat} {nb : Nat} {e : Event} (hF : CFits p L g d ns nv nb)
    (hs : IsRound d.site = false ∧ IsPost d.site = false ∧ IsPre d.site = false ∧
      eLate (siteE d.site) = lateOf d.site ∧ phV d.site = 0)
    (hev : Epilogue.Ev p L g (toE d) e) (hc : isWarpColl e = true) :
    kindShape e.kind = some (passVF p (g / L.block) (2 * nR p L g) (ns + nv)) := by
  obtain ⟨r, nv', hFit, hSide, hnv, -⟩ := hF
  obtain ⟨h1, h2, h3, h4, h5⟩ := hs
  simp only [Side, h1, h2, h3, Bool.false_eq_true, ↓reduceIte] at hSide
  have h := scan_site (x := 2 * nR p L g) hp hFit hev hc
  have hl : eLate (toE d).site = lateOf d.site := h4
  rw [hl] at h
  rw [hnv, h5]
  cases hlo : lateOf d.site
  · rw [hlo] at h hSide
    simp only [Bool.false_eq_true, ↓reduceIte] at hSide
    rw [Bool.cond_false] at h
    rw [hSide, show ns + (nv' + 2 * 0 + 0) = ns + nv' + 0 by omega]
    exact h
  · rw [hlo] at h hSide
    simp only [↓reduceIte] at hSide
    rw [Bool.cond_true] at h
    rw [hSide, show ns + (nv' + 2 * nR p L g + 0) = ns + nv' + 2 * nR p L g by omega]
    exact h

/-- **A correction lane's warp collective at a role state** has the static part `passVF` of its
counts, with the rescale rounds' ballots between the passes. -/
theorem corr_role (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (ht : Frame.Tracked (ctl p L) X) (hub : ¬ HasUb X) {S : CollSched L}
    {pr : Nat → Nat → Bool} (hI : InputWords p X) (hK : InputWordsK p X)
    (hS : Follows L S .correction (corrColl p L pr) (corrTotal p L)) {g : Nat}
    (hg : g < L.threads) (hw : Role.ofWarp (warp L g) = .correction)
    (hrb : ∀ k, RecvBefore L X S g k) {k : Nat} {d : Correction.Control.D} {e : Event}
    (hσ : Frame.stateAt (ctl p L) X g k = some (some (.inr ⟨.correction, d⟩)))
    (he : X.get (g, k) = some e) (hc : isWarpColl e = true) :
    kindShape e.kind = some (passVF p (g / L.block) (2 * nR p L g) (shc X g k + vtc X g k)) := by
  have hnu := Time.noUb_get hub he
  obtain ⟨hF, hev, hE, hsh, hvt, -⟩ := cfits_at hp hX hI hK hS hg hw hσ (hrb k) he hnu
  have hok := corr_okEv hp hX ht hub hg hw he
  have hwc := NextLag.wc_ok hok
  by_cases hcs : cshfl d.site = true
  · obtain ⟨h1, h2, h3, h4⟩ := cshfl_scan hcs
    refine corr_scanlike hp hF ⟨h1, h2, h3, h4, ?_⟩ (evE_shfl hcs hE) hc
    rcases d with ⟨site, v, kk⟩
    cases site <;> first | rfl | (simp [cshfl] at hcs)
  by_cases hcv : cvt d.site = true
  · rcases d with ⟨site, v, kk⟩
    cases site <;> simp only [cvt, Bool.false_eq_true] at hcv
    case vote l =>
      exact corr_scanlike hp hF ⟨rfl, rfl, rfl, rfl, rfl⟩ hE hc
    case rvote st =>
      obtain ⟨pred, b, hk⟩ := hev
      obtain ⟨r, nv', hFit, hSide, hnv, -⟩ := hF
      dsimp only at hnv
      have hR : IsRound (Correction.Site.rvote st) = true := rfl
      simp only [Side, hR, ↓reduceIte] at hSide
      obtain ⟨-, hR0, hR1, -⟩ := hSide
      simp only [Fits] at hFit
      obtain ⟨R, bal, ⟨hC, hns, hnv'⟩, -, -⟩ := hFit
      obtain ⟨rfl, rfl, hpk⟩ := picked_eq hp hC.1
      have hv : votes p (g / L.block) false = true := by
        simp only [picks, Bool.and_eq_true] at hpk; exact hpk.1
      have hn := nR_of_ge (p := p) (L := L) (g := g) hR0
      have hph : phV (Correction.Site.rvote st) = st.val := rfl
      have hst := st.isLt
      have hpos : shc X g k + vtc X g k =
          3 + passLen p (g / L.block) false + (2 * r + st.val) := by
        simp only [passLen, hv, ↓reduceIte]
        omega
      obtain ⟨pc, kd⟩ := e
      simp only at hk
      subst hk
      rw [hpos]
      unfold passVF
      simp only [show ¬ 3 + passLen p (g / L.block) false + (2 * r + st.val) < 3 by omega,
        show ¬ 3 + passLen p (g / L.block) false + (2 * r + st.val) - 3 <
          passLen p (g / L.block) false by omega,
        show 3 + passLen p (g / L.block) false + (2 * r + st.val) - 3 -
          passLen p (g / L.block) false < 2 * nR p L g by omega, ↓reduceIte]
      rfl
  · exfalso
    simp only [hcs, hcv, Bool.false_eq_true, ↓reduceIte] at hsh hvt
    rw [hwc] at hc
    revert hc hsh hvt
    obtain ⟨pc, kd⟩ := e
    cases kd <;> simp [Execution.isShfl, isVoteE]

end CorrRole

/-- The correction warps' static parts: the two passes with the rescale rounds' ballots between. -/
@[expose] def corrF (p : Params) (L : Launch) (key : Nat × Nat) (n : Nat) : CollShape :=
  passVF p key.1 (2 * TraceScan.Corr.nR p L (key.1 * L.block)) n

theorem corrF_full (p : Params) (L : Launch) : FullF (corrF p L) := fun _ _ => passVF_full ..

open TraceSched TraceScan.Corr in
/-- **The correction warps' share of `WarpRec`.** -/
theorem corr_warpRole (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (htr : Frame.Tracked (ctl p L) X) (hub : ¬ HasUb X) (hI : TraceScan.InputWords p X)
    (hK : InputWordsK p X) {S : CollSched L} {pr : Nat → Nat → Bool}
    (hS : TraceScan.Follows L S .correction (corrColl p L pr) (corrTotal p L))
    (hrb : ∀ g < L.threads, ∀ k, RecvBefore L X S g k) :
    WarpRole p L X .correction (corrF p L) := by
  intro g k e d hg hw hd he hc
  have hcnt := corr_counts hp hX htr hub hg hw k
  simp only [NextLag.ncoll] at hcnt
  rw [hcnt]
  rcases d with s | ⟨i, d⟩
  · exact start_site hp hX hub hg (by have := ofWarp_corr hp hw; omega) hd he hc
  · have hi := no_stub hp hX hg hd
    rw [hw] at hi
    subst hi
    have h := corr_role hp hX htr hub hI hK hS hg hw (hrb g hg) hd he hc
    rw [nR_block hp g] at h
    exact h

open TraceSched TraceScan.Corr in
/-- **`WarpRec`**, the output and correction warps' shares proved, given the softmax, MMA and
loader warps'. -/
theorem warpRec (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (htr : Frame.Tracked (ctl p L) X) (hub : ¬ HasUb X) (hI : TraceScan.InputWords p X)
    (hK : InputWordsK p X) {S : CollSched L} {pr : Nat → Nat → Bool}
    (hSe : TraceScan.EpiSched p L S)
    (hSc : TraceScan.Follows L S .correction (corrColl p L pr) (corrTotal p L))
    (hrb : ∀ g < L.threads, ∀ k, RecvBefore L X S g k)
    (hs : ∃ F, FullF F ∧ WarpRole p L X .softmax F)
    (hm : ∃ F, FullF F ∧ WarpRole p L X .mma F)
    (hl : ∀ b, ∃ F, FullF F ∧ WarpRole p L X (.loader b) F) :
    WarpRec (ctl p L) X (NextLag.wkey L) :=
  warpRec_of hp hs ⟨_, corrF_full p L, corr_warpRole hp hX htr hub hI hK hSc hrb⟩ hm
    ⟨_, passF_full p, epi_warpRole hp hX htr hub hI hSe hrb⟩ hl

end
end PTX.Kernels.TmlFa4Fwd.Proof.CollPins

namespace PTX.Kernels.TmlFa4Fwd.Proof.CollPins
open PTX PTX.V5 PTX.V5.Core PTX.Kernels.TmlFa4Fwd.Proof.Arith32
open PTX.Kernels.TmlFa4Fwd.Proof.TraceScan PTX.Kernels.TmlFa4Fwd.Proof.TraceSched
open PTX.Kernels.TmlFa4Fwd.Proof.TraceScan.Corr

noncomputable section

variable {p : Params} {L : Launch} {m : Mem0} {X : Execution}

section CorrTc

/-- The Tensor Memory address of rescale chunk `c` of stage `st` of warp `w`. -/
@[expose] def rA (w : Nat) (st : Fin 2) (c : Nat) : Nat :=
  2 ^ 21 * (w % 4) + 256 + 128 * st.val + 16 * c

/-- The Tensor Memory address of final chunk `j` of stage `st` of warp `w`. -/
@[expose] def fA (w : Nat) (st : Fin 2) (j : Nat) : Nat :=
  2 ^ 21 * (w % 4) + 256 + 128 * st.val + 8 * j

/-- The `o`-th collective of a rescale of stage `s % 2` of warp `w` (25 of them). -/
@[expose] def rescAt (w s o : Nat) : Nat × TcKind :=
  let st : Fin 2 := ⟨s % 2, Nat.mod_lt _ (by decide)⟩
  if h : o < 24 then
    let c : Fin 8 := ⟨o / 3, by omega⟩
    if o % 3 = 0 then (Correction.rldPc st c, .ld (rA w st c.val) [] .s32x32b)
    else if o % 3 = 1 then (Correction.rldPc st c, .waitLd)
    else (Correction.rstPc st c, .st (rA w st c.val) [] .s32x32b)
  else (8221 + 219 * st.val, .waitSt)

/-- The `o`-th collective of the final loads of warp `w` (64 of them). -/
@[expose] def finAt (w : Nat) (o : Nat) : Nat × TcKind :=
  let st : Fin 2 := ⟨o / 32 % 2, Nat.mod_lt _ (by decide)⟩
  let j : Fin 16 := ⟨o % 32 / 2, by omega⟩
  if o % 2 = 0 then (Correction.fldPc st j, .ld (fA w st j.val) [] .s32x32b)
  else (Correction.fldPc st j + 5, .waitLd)

variable (p L) in
/-- The collectives of a correction lane of CTA `c` before its rescale ballots. -/
abbrev n1 (c : Nat) : Nat := 3 + passLen p c false

/-- Whether warp `w` of CTA `c` rescales at its `i`-th rescale ballot (as `afterVote`). -/
@[expose] def dec (p : Params) (S : CollSched L) (c w i : Nat) : Bool :=
  !(scmpi .eq .b (BitVec.ofNat 64 (S.ballot (c * L.block + 32 * w) (n1 p c + i)).toNat) 0)

/-- The collectives of rescale ballot `i`'s rescale. -/
@[expose] def blk (p : Params) (S : CollSched L) (c w i : Nat) : List (Nat × TcKind) :=
  if dec p S c w i then (List.range 25).map (rescAt w i) else []

/-- The collectives of the first `i` rescale ballots' rescales. -/
@[expose] def resc (p : Params) (S : CollSched L) (c w i : Nat) : List (Nat × TcKind) :=
  ((List.range i).map (blk p S c w)).flatten

/-- Their number. -/
abbrev Rb (p : Params) (S : CollSched L) (c w i : Nat) : Nat := (resc p S c w i).length

/-- The rescale ballots of CTA `c`. -/
abbrev nRc (p : Params) (L : Launch) (c : Nat) : Nat := nR p L (c * L.block)

/-- **The warp-collective `tcgen05` events of warp `w` of CTA `c`** (with a tile). -/
@[expose] def tcList (p : Params) (S : CollSched L) (c w : Nat) : List (Nat × TcKind) :=
  resc p S c w (2 * nRc p L c) ++ (List.range 64).map (finAt w)

theorem resc_succ (S : CollSched L) (c w i : Nat) :
    resc p S c w (i + 1) = resc p S c w i ++ blk p S c w i := by
  simp [resc, List.range_succ]

theorem rb_succ (S : CollSched L) (c w i : Nat) :
    Rb p S c w (i + 1) = Rb p S c w i + if dec p S c w i then 25 else 0 := by
  simp only [Rb, resc_succ, List.length_append, blk]
  split <;> simp

theorem resc_prefix (S : CollSched L) (c w : Nat) :
    ∀ {i n}, i ≤ n → ∃ t, resc p S c w n = resc p S c w i ++ t := by
  intro i n h
  induction n with
  | zero => exact ⟨[], by obtain rfl : i = 0 := by omega
                          simp⟩
  | succ n ih =>
    rcases Nat.eq_or_lt_of_le h with rfl | h
    · exact ⟨[], by simp⟩
    · obtain ⟨t, ht⟩ := ih (by omega)
      exact ⟨t ++ blk p S c w n, by rw [resc_succ, ht, List.append_assoc]⟩

theorem tcList_resc (S : CollSched L) {c w i o : Nat} (hi : i < 2 * nRc p L c)
    (hd : dec p S c w i = true) (ho : o < 25) :
    (tcList p S c w)[Rb p S c w i + o]? = some (rescAt w i o) := by
  obtain ⟨t, ht⟩ := resc_prefix (p := p) S c w (show i + 1 ≤ 2 * nRc p L c by omega)
  rw [tcList, ht, resc_succ, List.append_assoc, List.append_assoc,
    List.getElem?_append_right (by simp [Rb])]
  simp only [Rb, Nat.add_sub_cancel_left, blk, hd, ↓reduceIte]
  rw [List.getElem?_append_left (by simpa using ho)]
  simp [ho]

theorem tcList_fin (S : CollSched L) {c w o : Nat} (ho : o < 64) :
    (tcList p S c w)[Rb p S c w (2 * nRc p L c) + o]? = some (finAt w o) := by
  rw [tcList, List.getElem?_append_right (by simp [Rb])]
  simp [ho]

theorem tcList_length (S : CollSched L) (c w : Nat) :
    (tcList p S c w).length = Rb p S c w (2 * nRc p L c) + 64 := by
  simp [tcList, Rb]

/-- **The collectives a correction lane has made at a site**, given the rescales' counts `B` (by
ballots), the full count `F` and the lane's ballots `j` past the first pass. -/
@[expose] def pos (B : Nat → Nat) (F : Nat) (s : Correction.Site) (j : Nat) : Nat :=
  match s with
  | .rbar _ | .rscale _ | .rvote _ | .rarr _ _ | .farr0 => B j
  | .rld _ c => B (j - 1) + 3 * c.val
  | .rldw _ c => B (j - 1) + 3 * c.val + 1
  | .rst _ c => B (j - 1) + 3 * c.val + 2
  | .rwait _ => B (j - 1) + 24
  | .fbar st | .fsum st | .fmax st | .farr st | .fw st _ => B j + 32 * st.val
  | .fld st i => B j + 32 * st.val + 2 * i.val
  | .fwl st i => B j + 32 * st.val + 2 * i.val + 1
  | .fst st i _ => B j + 32 * st.val + 2 * i.val + 2
  | .fence st | .fdone st _ => B j + 32 * st.val + 32
  | .lse _ => B j + 64
  | s => (lateOf s).toNat * F

/-- The rescale sites (after a rescaling ballot). -/
@[expose] def rescSite : Correction.Site → Bool
  | .rld _ _ | .rldw _ _ | .rst _ _ | .rwait _ => true
  | _ => false

/-- The collective sites of `tcgen05`. -/
@[expose] def tcSite : Correction.Site → Bool
  | .rld _ _ | .rldw _ _ | .rst _ _ | .rwait _ | .fld _ _ | .fwl _ _ => true
  | _ => false

theorem pos_scan {B : Nat → Nat} {F : Nat} {l : Bool} {b : Nat} {s : Correction.Site}
    (h : ScanCls l b s) (j : Nat) : pos B F s j = l.toNat * F := by
  obtain ⟨h1, -, h3, h4, -, -⟩ := h
  subst h1
  cases s <;> simp_all [IsRound, IsPost, pos]

variable {g : Nat}

/-- A correction event is a warp-collective `tcgen05` event exactly at the collective sites. -/
theorem tc_site {d : Correction.Control.D} {e : Event} (hev : Correction.Control.Ev p L g d e)
    (hub : ∀ f, e.kind ≠ .ub f) : isTcColl e = tcSite d.site := by
  obtain ⟨pc, kind⟩ := e
  rcases d with ⟨site, v, k⟩
  cases site <;> simp only [Correction.Control.Ev, Correction.Control.D.scheduler,
    Correction.Ev, Correction.rdOrUb] at hev <;> simp only [tcSite]
  all_goals (try casesm* _ ∨ _, Exists _); all_goals (try subst_vars)
  all_goals first
    | exact absurd rfl (hub _)
    | rfl

theorem resc_round {s : Correction.Site} (h : rescSite s = true) : IsRound s = true := by
  cases s <;> simp_all [rescSite, IsRound]

set_option hygiene false in
/-- Closes a step to a fixed successor site. -/
macro "go_step" : tactic => `(tactic| (
  simp only [Correction.Control.succ, Correction.succ, Correction.Control.D.scheduler,
    Option.map_some, Option.some.injEq, ↓reduceIte, Fin.isValue] at hn
  subst hn
  simp only [cvt, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hj
  subst hj
  refine ⟨?_, fun h => ?_⟩
  · simp only [pos, tcSite, Correction.Control.erase, Correction.D.mk', lateOf,
      Bool.false_eq_true, ↓reduceIte, Nat.add_zero, Fin.isValue] <;> omega
  · first
      | (simp [rescSite, Correction.Control.erase, Correction.D.mk'] at h; done)
      | exact hR rfl))

theorem pos_step {B : Nat → Nat} {F : Nat} {D : Nat → Bool}
    (hB : ∀ i, B (i + 1) = B i + if D i then 25 else 0)
    {d d' : Correction.Control.D} {e : Event} {j j' : Nat}
    (hn : Correction.Control.succ p L g d e = some (some d')) (hok : RldwOk d)
    (hj : ¬ ScanSite d.site → d.site ≠ .tiles false → j' = j + if cvt d.site then 1 else 0)
    (hR : rescSite d.site = true → D (j - 1) = true ∧ 1 ≤ j)
    (hpre : d.site = .nb 1 → B j = 0)
    (hpost : IsPost d.site = true → B j + 64 = F)
    (hvote : ∀ st pc mask a bal, d.site = .rvote st → e = ⟨pc, .vote mask a bal⟩ →
      D j = !(scmpi .eq .b (BitVec.ofNat 64 bal.toNat) 0)) :
    pos B F d'.site j' = pos B F d.site j + (if tcSite d.site then 1 else 0) ∧
      (rescSite d'.site = true → D (j' - 1) = true ∧ 1 ≤ j') := by
  by_cases hs : ScanSite d.site
  · obtain ⟨x, hx, rfl⟩ := ctl_scan hs hn
    have h1 := scan_next hs hx
    have ht : tcSite d.site = false := by
      rcases d with ⟨site, v, k⟩; cases site <;> simp_all [ScanSite, tcSite]
    rw [erase_site, pos_scan h1, pos_scan (scanCls_self hs), ht]
    refine ⟨rfl, fun h => ?_⟩
    have := resc_round h
    rw [h1.2.2.1] at this
    cases this
  by_cases ht : d.site = .tiles false
  · rcases d with ⟨site, v, k⟩
    simp only at ht
    subst ht
    have h0 : pos B F (Correction.Site.tiles false) j = 0 := by simp [pos, lateOf]
    rw [h0]
    obtain ⟨pc, kind⟩ := e
    cases kind <;> simp only [Correction.Control.succ, Correction.succ,
      Correction.Control.D.scheduler, Option.map_none, reduceCtorEq] at hn
    rename_i md a b c v' ok
    split at hn
    · simp only [ite_false, Correction.afterTiles, Correction.D.ite] at hn
      split_ifs at hn <;>
        simp only [Option.map_some, Option.map_none, Option.some.injEq, reduceCtorEq] at hn <;>
        subst hn <;>
        exact ⟨by simp [pos, lateOf, tcSite, Correction.Control.erase],
          fun h => by simp [rescSite, Correction.Control.erase] at h⟩
    · simp at hn
  specialize hj hs ht
  rcases d with ⟨site, v, k⟩
  cases site <;> simp only [ScanSite, not_true_eq_false] at hs <;>
    simp only at ht hj hR hpre hpost hvote
  all_goals try go_step
  case arr j =>
    fin_cases j
    · go_step
    · exact absurd trivial hs
  case tiles l => cases l <;> simp_all
  case exit l => simp [Correction.Control.succ, Correction.succ] at hn
  case rarr st j =>
    fin_cases st <;> fin_cases j
    · go_step
    · go_step
    · go_step
    · simp only [Correction.Control.succ, Correction.succ, Correction.Control.D.scheduler,
        Option.map_some, Option.some.injEq] at hn
      unfold Correction.roundEnd Correction.D.ite at hn
      simp only [cvt, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hj
      subst hj
      split at hn <;> subst hn <;> exact ⟨by simp [pos, tcSite, Correction.Control.erase],
        fun h => by simp [rescSite, Correction.Control.erase] at h⟩
  case rwait st =>
    simp only [Correction.Control.succ, Correction.succ, Correction.Control.D.scheduler,
      Option.map_some, Option.some.injEq] at hn
    subst hn
    simp only [cvt, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hj
    rw [hj]
    obtain ⟨h1, h2⟩ := hR rfl
    have := hB (j - 1)
    rw [show j - 1 + 1 = j by omega, h1] at this
    refine ⟨?_, fun h => by simp [rescSite, Correction.Control.erase] at h⟩
    simp only [pos, tcSite, Correction.Control.erase, ↓reduceIte, this]
  case rst st c =>
    simp only [Correction.Control.succ, Correction.succ, Correction.Control.D.scheduler] at hn
    simp only [cvt, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hj
    subst hj
    split at hn <;> simp only [Option.map_some, Option.some.injEq] at hn <;> subst hn
    · refine ⟨?_, fun _ => hR rfl⟩
      simp only [pos, tcSite, Correction.Control.erase, ↓reduceIte]
      omega
    · refine ⟨?_, fun _ => hR rfl⟩
      simp only [pos, tcSite, Correction.Control.erase, ↓reduceIte, Fin.val_add_one]
      split_ifs with h8
      · subst h8; simp at *
      · omega
  case nb j =>
    fin_cases j
    · go_step
    · simp only [Correction.Control.succ, Correction.succ, Correction.Control.D.scheduler,
        Option.map_some, Option.some.injEq] at hn
      unfold Correction.enterRounds Correction.D.ite at hn
      simp only [cvt, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hj
      have h0 := hpre rfl
      rw [hj]
      split at hn <;> subst hn <;>
        exact ⟨by simp [pos, tcSite, Correction.Control.erase, h0, lateOf],
        fun h => by simp [rescSite, Correction.Control.erase] at h⟩
  case rldw st c =>
    have hk : k = 1 := by simpa using hok st c rfl
    subst hk
    go_step
  case rld st c =>
    obtain ⟨pc, kind⟩ := e
    cases kind <;> simp only [Correction.Control.succ, reduceCtorEq] at hn
    rename_i tk
    cases tk <;> simp only [reduceCtorEq, Option.some.injEq] at hn
    subst hn
    simp only [cvt, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hj
    rw [hj]
    exact ⟨by simp [pos, tcSite], fun _ => hR rfl⟩
  case fld st i =>
    obtain ⟨pc, kind⟩ := e
    cases kind <;> simp only [Correction.Control.succ, reduceCtorEq] at hn
    rename_i tk
    cases tk <;> simp only [reduceCtorEq, Option.some.injEq] at hn
    subst hn
    simp only [cvt, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hj
    rw [hj]
    exact ⟨by simp [pos, tcSite], fun h => by simp [rescSite] at h⟩
  case rscale st =>
    obtain ⟨pc, kind⟩ := e
    cases kind <;> simp only [Correction.Control.succ, reduceCtorEq, Option.some.injEq] at hn
    subst hn
    simp only [cvt, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hj
    rw [hj]
    exact ⟨by simp [pos, tcSite], fun h => by simp [rescSite] at h⟩
  case fsum st =>
    obtain ⟨pc, kind⟩ := e
    cases kind <;> simp only [Correction.Control.succ, reduceCtorEq, Option.some.injEq] at hn
    subst hn
    simp only [cvt, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hj
    rw [hj]
    exact ⟨by simp [pos, tcSite], fun h => by simp [rescSite] at h⟩
  case fmax st =>
    obtain ⟨pc, kind⟩ := e
    cases kind <;> simp only [Correction.Control.succ, reduceCtorEq, Option.some.injEq] at hn
    subst hn
    simp only [cvt, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hj
    rw [hj]
    exact ⟨by simp [pos, tcSite], fun h => by simp [rescSite] at h⟩
  case uk =>
    obtain ⟨pc, kind⟩ := e
    cases kind <;> simp only [Correction.Control.succ, Correction.succ,
      Correction.Control.D.scheduler, Option.map_none, reduceCtorEq] at hn
    simp only [cvt, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hj
    rw [hj]
    split at hn
    · unfold Correction.word32 at hn
      split at hn <;> simp only [Option.map_some, Option.map_none, Option.some.injEq,
        reduceCtorEq] at hn
      subst hn
      exact ⟨by simp [pos, tcSite, lateOf, Correction.Control.erase],
        fun h => by simp [rescSite, Correction.Control.erase] at h⟩
    · simp at hn
  case wend l =>
    obtain ⟨pc, kind⟩ := e
    cases kind <;> simp only [Correction.Control.succ, Correction.succ,
      Correction.Control.D.scheduler, Option.map_none, Option.map_some, reduceCtorEq,
      Option.some.injEq] at hn
    simp only [cvt, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hj
    rw [hj]
    split at hn <;> subst hn <;>
      exact ⟨by simp [pos, tcSite, lateOf, Correction.Control.erase],
        fun h => by simp [rescSite, Correction.Control.erase] at h⟩
  case fw st kk =>
    obtain ⟨pc, kind⟩ := e
    cases kind <;> simp only [Correction.Control.succ, Correction.succ,
      Correction.Control.D.scheduler, Option.map_none, Option.map_some, reduceCtorEq,
      Option.some.injEq] at hn
    simp only [cvt, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hj
    rw [hj]
    split at hn <;> [split at hn; skip] <;> subst hn <;>
      exact ⟨by simp [pos, tcSite, Correction.Control.erase],
        fun h => by simp [rescSite, Correction.Control.erase] at h⟩
  case rvote st =>
    obtain ⟨pc, kind⟩ := e
    cases kind <;> simp only [Correction.Control.succ, Correction.succ,
      Correction.Control.D.scheduler, Option.map_none, Option.map_some, reduceCtorEq,
      Option.some.injEq] at hn
    rename_i mask a bal
    have hD := hvote st pc mask a bal rfl rfl
    simp only [cvt, ↓reduceIte] at hj
    rw [hj]
    unfold Correction.afterVote Correction.D.ite at hn
    have h1 := hB j
    split at hn <;> subst hn
    · rename_i hz
      simp only [hz] at hD
      simp only [hD, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h1
      exact ⟨by simp [pos, tcSite, Correction.Control.erase, h1],
        fun h => by simp [rescSite, Correction.Control.erase] at h⟩
    · rename_i hz
      simp only [hz] at hD
      refine ⟨by simp [pos, tcSite, Correction.Control.erase], fun _ => ?_⟩
      simp only [Nat.add_sub_cancel]
      exact ⟨by simpa using hD, by omega⟩
  case fst st i h =>
    simp only [Correction.Control.succ, Correction.succ, Correction.Control.D.scheduler] at hn
    simp only [cvt, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hj
    rw [hj]
    by_cases hk3 : (k : Nat) < 3
    · simp only [hk3, ↓reduceIte, Option.map_some, Option.some.injEq] at hn
      subst hn
      exact ⟨by simp [pos, tcSite, Correction.Control.erase],
        fun h => by simp [rescSite, Correction.Control.erase] at h⟩
    by_cases hh : (h : Nat) = 0
    · simp only [hk3, hh, ↓reduceIte, Option.map_some, Option.some.injEq] at hn
      subst hn
      exact ⟨by simp [pos, tcSite, Correction.Control.erase],
        fun h => by simp [rescSite, Correction.Control.erase] at h⟩
    by_cases hi : (i : Nat) = 15
    · simp only [hk3, hh, hi, ↓reduceIte, Option.map_some, Option.some.injEq] at hn
      subst hn
      refine ⟨?_, fun h => by simp [rescSite, Correction.Control.erase] at h⟩
      simp [pos, tcSite, Correction.Control.erase, hi]
    · simp only [hk3, hh, hi, ↓reduceIte, Option.map_some, Option.some.injEq] at hn
      subst hn
      refine ⟨?_, fun h => by simp [rescSite, Correction.Control.erase] at h⟩
      simp only [pos, tcSite, Correction.Control.erase, Fin.val_add_one,
        Bool.false_eq_true, ↓reduceIte]
      split_ifs with h8
      · subst h8; simp at hi
      · omega
  case fdone st jj =>
    fin_cases st <;> fin_cases jj
    · go_step
    · go_step
    · go_step
    · simp only [Fin.isValue, Fin.mk_one, Correction.Control.succ, Option.some.injEq] at hn
      simp only [cvt, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hj
      rw [hj]
      have hF := hpost rfl
      unfold Correction.afterFinal Correction.D.ite at hn
      dsimp only at hn
      have hps : ∀ x : Correction.D,
          pos B F (Correction.Control.erase (Correction.passStart p L g true x)).site j = F := by
        intro x
        rw [erase_site, pos_scan (scanCls_passStart (late := true))]
        simp
      split at hn
      · split at hn <;> subst hn
        · refine ⟨by rw [hps]; simp [pos, tcSite]; omega, fun h => ?_⟩
          have := resc_round h
          rw [erase_site, (scanCls_passStart (late := true)).2.2.1] at this
          cases this
        · exact ⟨by simp [pos, tcSite, Correction.Control.erase],
            fun h => by simp [rescSite, Correction.Control.erase] at h⟩
      · subst hn
        exact ⟨by simp [pos, tcSite, Correction.Control.erase],
          fun h => by simp [rescSite, Correction.Control.erase] at h⟩
  case lse jj =>
    simp only [cvt, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hj
    rw [hj]
    have hF := hpost rfl
    have hps : ∀ x : Correction.D,
        pos B F (Correction.Control.erase (Correction.passStart p L g true x)).site j = F := by
      intro x
      rw [erase_site, pos_scan (scanCls_passStart (late := true))]
      simp
    have hpr : ∀ x : Correction.D, rescSite
        (Correction.Control.erase (Correction.passStart p L g true x)).site = false := by
      intro x
      cases h : rescSite (Correction.Control.erase (Correction.passStart p L g true x)).site
      · rfl
      · have := resc_round h
        rw [erase_site, (scanCls_passStart (late := true)).2.2.1] at this
        cases this
    fin_cases jj
    · simp only [Fin.zero_eta, Fin.isValue, Correction.Control.succ, Option.some.injEq] at hn
      unfold Correction.afterLse Correction.D.ite at hn
      dsimp only at hn
      split at hn <;> subst hn
      · exact ⟨by rw [hps]; simp [pos, tcSite]; omega, fun h => by rw [hpr] at h; cases h⟩
      · exact ⟨by simp [pos, tcSite, Correction.Control.erase],
          fun h => by simp [rescSite, Correction.Control.erase] at h⟩
    · simp only [Fin.isValue, Fin.mk_one, Correction.Control.succ, Correction.succ,
        Correction.Control.D.scheduler, Option.map_some, Option.some.injEq] at hn
      unfold Correction.afterLse at hn
      subst hn
      exact ⟨by rw [hps]; simp [pos, tcSite]; omega, fun h => by rw [hpr] at h; cases h⟩

/-- **The collectives at a state past the first pass**: the first pass's, the round's ballots and
the stage's. -/
theorem cpos (hp : Pre p L m) {d : Correction.Control.D} {ns nv nb : Nat}
    (hs : (toE d).site = .ready 0) (hF : CFits p L g d ns nv nb) :
    ∃ r, Side p L g d r ∧ ns + nv = n1 p (g / L.block) + 2 * r + phV d.site ∧
      picks p (g / L.block) = true := by
  obtain ⟨r, nv', hFit, hSide, hnv, -⟩ := hF
  have hk := mid_picks hp hs hFit
  simp only [Fits, hs] at hFit
  obtain ⟨R, bal, ⟨hC, hns, hnv'⟩, -, -⟩ := hFit
  have hv : votes p (g / L.block) false = true := by
    simp only [picks, Bool.and_eq_true] at hk; exact hk.1
  refine ⟨r, hSide, ?_, hk⟩
  obtain ⟨rfl, rfl, -⟩ := picked_eq hp hC.1
  simp only [n1, passLen, hv, ↓reduceIte]
  omega

/-- **The lane's invariant**: its `tcgen05` collectives are `pos` of its site and its ballots
past the first pass, and at a rescale site the last ballot rescaled. -/
@[expose] def TInv (p : Params) (L : Launch) (X : Execution) (S : CollSched L) (g : Nat)
    (d : Correction.Control.D) (k : Nat) : Prop :=
  ((X.tr g).take k).countP isTcColl =
      pos (Rb p S (g / L.block) (Thread.warp L g))
        (Rb p S (g / L.block) (Thread.warp L g) (2 * nRc p L (g / L.block)) + 64) d.site
        (colls X g k - n1 p (g / L.block)) ∧
    (rescSite d.site = true →
      dec p S (g / L.block) (Thread.warp L g) (colls X g k - n1 p (g / L.block) - 1) = true ∧
        1 ≤ colls X g k - n1 p (g / L.block))

theorem cshfl_of {s : Correction.Site} (hs : ¬ ScanSite s) (ht : s ≠ .tiles false) :
    cshfl s = false := by
  cases s <;> simp only [cshfl]
  all_goals (try simp only [ScanSite, not_true_eq_false] at hs)
  case tiles l => cases l <;> simp_all

theorem cvt_rvote {s : Correction.Site} (hs : ¬ ScanSite s) (hv : cvt s = true) :
    ∃ st, s = .rvote st := by
  cases s <;> simp only [cvt, reduceCtorEq] at hv
  · simp [ScanSite] at hs
  · exact ⟨_, rfl⟩

/-- The ballot of a lane's warp, from the warp's first lane. -/
theorem ballot_warp (hp : Pre p L m) (S : CollSched L) (g n : Nat) :
    S.ballot g n = S.ballot (g / L.block * L.block + 32 * Thread.warp L g) n := by
  have hb := hp.block
  have h1 : g - laneOf L g = g / L.block * L.block + 32 * Thread.warp L g := by
    simp only [laneOf, Thread.warp, hb]
    omega
  have h2 : g / L.block * L.block + 32 * Thread.warp L g -
      laneOf L (g / L.block * L.block + 32 * Thread.warp L g) =
      g / L.block * L.block + 32 * Thread.warp L g := by
    simp only [laneOf, Thread.warp, hb]
    omega
  unfold CollSched.ballot
  rw [h1, h2]

theorem nR_c (hp : Pre p L m) (g : Nat) : nR p L g = nRc p L (g / L.block) := by
  have hb := hp.block
  apply nR_cta
  rw [Nat.mul_div_cancel _ (by omega)]

theorem tinv (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X) (hub : ¬ HasUb X)
    {S : CollSched L} {pr : Nat → Nat → Bool} (hI : InputWords p X) (hK : InputWordsK p X)
    (hS : Follows L S .correction (corrColl p L pr) (corrTotal p L))
    (hrb : ∀ g < L.threads, ∀ k, RecvBefore L X S g k) (hg : g < L.threads)
    (hr : Role.ofWarp (Thread.warp L g) = .correction) :
    ∀ k (d : Correction.Control.D), k ≤ (X.tr g).length →
      Frame.stateAt (Thread.ctl p L) X g k = some (some (.inr ⟨.correction, d⟩)) →
      TInv p L X S g d k := by
  refine Thread.lift (R := Thread.roleCtl p L) (i := .correction)
    (fun d k => TInv p L X S g d k) ?_ ?_
  · intro k s e hσ he h1
    have h0 := TraceStart.start_countP hp hX hg hσ isTcColl
      (fun j e _ hk => by
        rcases hk with ⟨_, _, _, _, _, _, h⟩ | ⟨_, _, h⟩ | ⟨_, h, -⟩ | h | h <;>
          obtain ⟨pc, kd⟩ := e <;> simp only at h <;> subst h <;> rfl)
      (fun e x h => by obtain ⟨pc, kd⟩ := e; simp only at h; subst h; rfl)
    refine ⟨?_, fun h => by cases h⟩
    rw [h0]
    show 0 = pos _ _ Correction.Site.setmax _
    simp [pos, lateOf]
  · intro k d e d' hσ hP he hn
    have hk : k < (X.tr g).length := (List.getElem?_eq_some_iff.mp he).1
    have hue := noUb_ev hub he
    obtain ⟨hF, hev, -, hsh, hvt, -⟩ :=
      cfits_at (pr := pr) hp hX hI hK hS hg hr hσ (hrb g hg k) he hue
    have hok := (cinv (pr := pr) hp hX hI hK hS hg hr k d hk.le hσ).1
    have hcs := Thread.countP_succ (X := X) he isColl
    have hce : colls X g k = shc X g k + vtc X g k := colls_eq X g k
    have hsv : (if isColl e then 1 else 0) = sh e + vt e := by
      obtain ⟨pc, kd⟩ := e
      cases kd <;> simp [isColl, sh, vt, Execution.isShfl, isVoteE]
    have hc1 : colls X g (k + 1) = colls X g k + sh e + vt e := by
      simp only [colls] at hcs ⊢; rw [hcs, hsv]; omega
    have hready : ∀ (h : (toE d).site = .ready 0), ∃ r, Side p L g d r ∧
        colls X g k = n1 p (g / L.block) + 2 * r + phV d.site := by
      intro h
      obtain ⟨r, h1, h2, -⟩ := cpos hp h hF
      exact ⟨r, h1, by rw [hce]; exact h2⟩
    have hstep := pos_step (p := p) (L := L) (g := g)
      (B := Rb p S (g / L.block) (Thread.warp L g))
      (F := Rb p S (g / L.block) (Thread.warp L g) (2 * nRc p L (g / L.block)) + 64)
      (D := dec p S (g / L.block) (Thread.warp L g))
      (j := colls X g k - n1 p (g / L.block)) (j' := colls X g (k + 1) - n1 p (g / L.block))
      (rb_succ S _ _) hn hok ?_ hP.2 ?_ ?_ ?_
    · refine ⟨?_, hstep.2⟩
      rw [Thread.countP_succ he, hP.1, hstep.1, tc_site hev hue]
    · intro hs ht
      have hcs0 : cshfl d.site = false := cshfl_of hs ht
      rw [hsh, hcs0] at hc1
      rw [hvt] at hc1
      simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hc1
      rw [hc1]
      split
      · rename_i hv
        obtain ⟨st, hst⟩ := cvt_rvote hs hv
        obtain ⟨r, -, h2⟩ :=
          hready (by rcases d with ⟨site, v, kk⟩; simp only at hst; subst hst; rfl)
        omega
      · omega
    · intro hs
      obtain ⟨r, h1, h2⟩ := hready (by rcases d with ⟨site, v, kk⟩; simp only at hs; subst hs; rfl)
      simp only [Side, hs, IsRound, IsPost, IsPre, ↓reduceIte, Bool.false_eq_true] at h1
      rw [hs] at h2
      simp only [phV] at h2
      rw [show colls X g k - n1 p (g / L.block) = 0 by omega]
      rfl
    · intro hpo
      have hs0 : (toE d).site = .ready 0 := siteE_post hpo
      obtain ⟨r, h1, h2⟩ := hready hs0
      have hR : IsRound d.site = false := by
        rcases d with ⟨site, v, kk⟩; cases site <;> simp_all [IsRound, IsPost]
      have hph : phV d.site = 0 := by
        rcases d with ⟨site, v, kk⟩; cases site <;> simp_all [phV, IsPost]
      simp only [Side, hR, hpo, ↓reduceIte, Bool.false_eq_true] at h1
      rw [hph, h1.2, nR_c hp] at h2
      rw [show colls X g k - n1 p (g / L.block) = 2 * nRc p L (g / L.block) by omega]
    · intro st pc mask a bal hs he'
      subst he'
      have hb := ((hrb g hg (k + 1)) k (by omega)).2 pc mask a bal he
      obtain ⟨r, -, h2⟩ := hready (by rcases d with ⟨site, v, kk⟩; simp only at hs; subst hs; rfl)
      rw [hb, ballot_warp hp S g]
      simp only [dec]
      rw [show n1 p (g / L.block) + (colls X g k - n1 p (g / L.block)) = colls X g k by omega]

section Lookup
variable {w s : Nat} {st : Fin 2}

private theorem fin2 (h : s % 2 = st.val) :
    (⟨s % 2, Nat.mod_lt _ (by decide)⟩ : Fin 2) = st := Fin.ext h

theorem rescAt_ld (h : s % 2 = st.val) (c : Fin 8) :
    rescAt w s (3 * c.val) = (Correction.rldPc st c, .ld (rA w st c.val) [] .s32x32b) := by
  have h1 : 3 * c.val < 24 := by omega
  have h4 : 3 * c.val / 3 = c.val := by omega
  simp only [rescAt, h1, ↓reduceDIte, fin2 h, h4, Nat.mul_mod_right, ↓reduceIte]

theorem rescAt_wl (h : s % 2 = st.val) (c : Fin 8) :
    rescAt w s (3 * c.val + 1) = (Correction.rldPc st c, .waitLd) := by
  have h1 : 3 * c.val + 1 < 24 := by omega
  have h2 : (⟨(3 * c.val + 1) / 3, by omega⟩ : Fin 8) = c := Fin.ext (by simp; omega)
  have h3 : (3 * c.val + 1) % 3 = 1 := by omega
  simp only [rescAt, h1, ↓reduceDIte, fin2 h, h2, h3, ↓reduceIte, one_ne_zero]

theorem rescAt_st (h : s % 2 = st.val) (c : Fin 8) :
    rescAt w s (3 * c.val + 2) = (Correction.rstPc st c, .st (rA w st c.val) [] .s32x32b) := by
  have h1 : 3 * c.val + 2 < 24 := by omega
  have h3 : (3 * c.val + 2) % 3 = 2 := by omega
  have h4 : (3 * c.val + 2) / 3 = c.val := by omega
  simp only [rescAt, h1, ↓reduceDIte, fin2 h, h3, h4]
  simp

theorem rescAt_ws (h : s % 2 = st.val) :
    rescAt w s 24 = (8221 + 219 * st.val, .waitSt) := by
  unfold rescAt
  simp only [lt_irrefl, ↓reduceDIte]
  rw [h]

theorem finAt_ld (i : Fin 16) :
    finAt w (32 * st.val + 2 * i.val) =
      (Correction.fldPc st i, .ld (fA w st i.val) [] .s32x32b) := by
  have h1 : (⟨(32 * st.val + 2 * i.val) / 32 % 2, Nat.mod_lt _ (by decide)⟩ : Fin 2) = st :=
    Fin.ext (by simp; omega)
  have h3 : (32 * st.val + 2 * i.val) % 2 = 0 := by omega
  have h4 : (32 * st.val + 2 * i.val) % 32 / 2 = i.val := by omega
  simp only [finAt, h1, h3, h4, ↓reduceIte]

theorem finAt_wl (i : Fin 16) :
    finAt w (32 * st.val + 2 * i.val + 1) = (Correction.fldPc st i + 5, .waitLd) := by
  have h1 : (⟨(32 * st.val + 2 * i.val + 1) / 32 % 2, Nat.mod_lt _ (by decide)⟩ : Fin 2) = st :=
    Fin.ext (by simp; omega)
  have h2 : (⟨(32 * st.val + 2 * i.val + 1) % 32 / 2, by omega⟩ : Fin 16) = i :=
    Fin.ext (by simp; omega)
  have h3 : (32 * st.val + 2 * i.val + 1) % 2 = 1 := by omega
  simp only [finAt, h1, h2, h3, ↓reduceIte, one_ne_zero]

end Lookup

theorem rb_mono (S : CollSched L) (c w : Nat) {i n : Nat} (h : i ≤ n) :
    Rb p S c w i ≤ Rb p S c w n := by
  obtain ⟨t, ht⟩ := resc_prefix (p := p) S c w h
  simp only [Rb, ht, List.length_append]
  omega

private theorem fires_pc' {pc : Nat} {t : Tmpl} {e : Event} {o : Option TState}
    (hf : Fires pc t e o) : e.pc = pc := by
  cases t <;> simp only [Fires] at hf <;> aesop

theorem get_resc (S : CollSched L) {c w i o : Nat} (hi : i < 2 * nRc p L c)
    (hd : dec p S c w i = true) (ho : o < 25) :
    (tcList p S c w).getD (Rb p S c w i + o) (0, .waitLd) = rescAt w i o ∧
      Rb p S c w i + o < Rb p S c w (2 * nRc p L c) + 64 := by
  refine ⟨by rw [List.getD_eq_getElem?_getD, tcList_resc S hi hd ho]; rfl, ?_⟩
  have h1 := rb_succ (p := p) S c w i
  have h2 := rb_mono (p := p) S c w (show i + 1 ≤ 2 * nRc p L c by omega)
  simp only [hd, ↓reduceIte] at h1
  omega

theorem get_fin (S : CollSched L) {c w o : Nat} (ho : o < 64) :
    (tcList p S c w).getD (Rb p S c w (2 * nRc p L c) + o) (0, .waitLd) = finAt w o ∧
      Rb p S c w (2 * nRc p L c) + o < Rb p S c w (2 * nRc p L c) + 64 := by
  refine ⟨by rw [List.getD_eq_getElem?_getD, tcList_fin S ho]; rfl, by omega⟩

theorem post_round {s : Correction.Site} (h : IsPost s = true) : IsRound s = false := by
  cases s <;> simp only [IsPost, Bool.false_eq_true] at h <;> rfl

theorem tcSite_ready {s : Correction.Site} (h : tcSite s = true) : siteE s = .ready 0 := by
  cases s <;> simp only [tcSite, Bool.false_eq_true] at h <;> rfl

/-- The collective `tcgen05` events of warp `w` of CTA `c` (`tcList`, none without a tile). -/
@[expose] def corrP (p : Params) (S : CollSched L) (c w n : Nat) : Nat × TcKind :=
  (tcList p S c w).getD n (0, .waitLd)

/-- Their number. -/
@[expose] def corrN (p : Params) (S : CollSched L) (c w : Nat) : Nat :=
  if picks p c then (tcList p S c w).length else 0

theorem rA_eq (hp : Pre p L m) (g : Nat) (st : Fin 2) (c : Fin 8) :
    TraceCorrSite.rldAddr g st c = rA (Thread.warp L g) st c.val := by
  have hb := hp.block
  simp only [TraceCorrSite.rldAddr, rA, Thread.warp, hb]
  omega

theorem fA_eq (hp : Pre p L m) (g : Nat) (st : Fin 2) (j : Fin 16) :
    TraceCorrSite.fldAddr g st j = fA (Thread.warp L g) st j.val := by
  have hb := hp.block
  simp only [TraceCorrSite.fldAddr, fA, Thread.warp, hb]
  omega

/-- **The correction warps' collective `tcgen05` events in closed form.** -/
theorem tcRole_corr (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (htr : V5.Frame.Tracked (Thread.ctl p L) X) (hub : ¬ HasUb X) {S : CollSched L}
    {pr : Nat → Nat → Bool} (hI : InputWords p X) (hK : InputWordsK p X)
    (hSc : Follows L S .correction (corrColl p L pr) (corrTotal p L))
    (hrb : ∀ g < L.threads, ∀ k, RecvBefore L X S g k) :
    TcRole p L X .correction (corrP p S) (corrN p S) := by
  refine ⟨fun {g k pc kd} hg hr he hc => ?_, fun {g k pc} hg hr he => ?_⟩
  · have hue := noUb_ev hub he
    rcases Thread.role_at hp hX htr he hue hr with ⟨s, hσ⟩ | ⟨d, hσ⟩
    · exfalso
      rcases TraceStart.start_kind hp hX hg he hue ⟨s, hσ⟩ with
        ⟨_, _, _, _, _, _, h⟩ | ⟨_, _, h⟩ | ⟨_, h, -⟩ | h | h <;> cases h
    have hk : k < (X.tr g).length := (List.getElem?_eq_some_iff.mp he).1
    obtain ⟨hTc, hTr⟩ := tinv hp hX hub hI hK hSc hrb hg hr k d hk.le hσ
    obtain ⟨hF, hev, -, -, -, -⟩ :=
      cfits_at (pr := pr) hp hX hI hK hSc hg hr hσ (hrb g hg k) he hue
    have hts := tc_site hev hue
    rw [hc] at hts
    obtain ⟨t, ins, o, hat, hin, hcode, hf⟩ := Thread.fires hp hX he hue hσ
    have hpc : pc = d.site.pc := fires_pc' hf
    have hs0 : (toE d).site = .ready 0 := tcSite_ready hts.symm
    obtain ⟨r, hSide, hcol, hpk⟩ := cpos hp hs0 hF
    have hce : colls X g k = shc X g k + vtc X g k := colls_eq X g k
    rw [← hce] at hcol
    have hok := (cinv (pr := pr) hp hX hI hK hSc hg hr k d hk.le hσ).1
    change (pc, tcStatic kd) = corrP p S (g / L.block) (Thread.warp L g) _ ∧
      _ < corrN p S (g / L.block) (Thread.warp L g)
    rw [hTc]
    simp only [corrN, hpk, ↓reduceIte, tcList_length, corrP]
    have hR : ∀ {st : Fin 2}, IsRound d.site = true → phV d.site = st.val + 1 →
        2 * r + st.val < 2 * nRc p L (g / L.block) ∧
          colls X g k - n1 p (g / L.block) - 1 = 2 * r + st.val := by
      intro st h1 h2
      simp only [Side, h1, ↓reduceIte] at hSide
      obtain ⟨-, hR0, hR1, -⟩ := hSide
      have := nR_of_ge (p := p) (L := L) (g := g) hR0
      rw [nR_c hp g] at this
      have := st.isLt
      omega
    have hP : IsPost d.site = true → phV d.site = 0 →
        colls X g k - n1 p (g / L.block) = 2 * nRc p L (g / L.block) := by
      intro h1 h2
      have hR' : IsRound d.site = false := post_round h1
      simp only [Side, h1, hR', ↓reduceIte, Bool.false_eq_true] at hSide
      rw [hSide.2, nR_c hp g] at hcol
      omega
    rcases d with ⟨site, v, kk⟩
    cases site <;> simp only [tcSite, Bool.true_eq_false] at hts
    case rld st c =>
      obtain ⟨h1, h2⟩ := hR (st := st) rfl rfl
      obtain ⟨hd, -⟩ := hTr rfl
      rw [h2] at hd
      obtain ⟨vals, -, hkd⟩ := TraceCorrSite.ev_rld hp hat hin hcode hf hue
        (st := st) (c := c) rfl
      simp only [Kind.tc.injEq] at hkd
      subst hkd hpc
      simp only [pos, h2]
      obtain ⟨h3, h4⟩ := get_resc S h1 hd (o := 3 * c.val) (by omega)
      rw [h3, rescAt_ld (st := st) (by omega)]
      exact ⟨by rw [rA_eq hp]; rfl, h4⟩
    case rldw st c =>
      obtain ⟨h1, h2⟩ := hR (st := st) rfl rfl
      obtain ⟨hd, -⟩ := hTr rfl
      rw [h2] at hd
      have hk1 : kk = 1 := hok st c rfl
      have hkd := TraceCorr.ev_rldw hat hcode hf (st := st) (c := c) rfl hk1
      simp only [Kind.tc.injEq] at hkd
      subst hkd hpc
      simp only [pos, h2]
      obtain ⟨h3, h4⟩ := get_resc S h1 hd (o := 3 * c.val + 1) (by omega)
      rw [Nat.add_assoc, h3, rescAt_wl (st := st) (by omega)]
      exact ⟨rfl, by omega⟩
    case rst st c =>
      obtain ⟨h1, h2⟩ := hR (st := st) rfl rfl
      obtain ⟨hd, -⟩ := hTr rfl
      rw [h2] at hd
      obtain ⟨vals, -, -, hkd⟩ := TraceCorrSite.ev_rst hp hat hcode hf hue
        (st := st) (c := c) rfl
      simp only [Kind.tc.injEq] at hkd
      subst hkd hpc
      simp only [pos, h2]
      obtain ⟨h3, h4⟩ := get_resc S h1 hd (o := 3 * c.val + 2) (by omega)
      rw [Nat.add_assoc, h3, rescAt_st (st := st) (by omega)]
      exact ⟨by rw [rA_eq hp]; rfl, by omega⟩
    case rwait st =>
      obtain ⟨h1, h2⟩ := hR (st := st) rfl rfl
      obtain ⟨hd, -⟩ := hTr rfl
      rw [h2] at hd
      have hkd : kd = .waitSt := by
        simp only [Correction.Control.Ev, Correction.Control.D.scheduler, Correction.Ev] at hev
        rcases hev with h | ⟨f, h⟩
        · simpa using h
        · cases h
      subst hkd hpc
      simp only [pos, h2]
      obtain ⟨h3, h4⟩ := get_resc S h1 hd (o := 24) (by omega)
      rw [h3, rescAt_ws (st := st) (by omega)]
      exact ⟨rfl, h4⟩
    case fld st i =>
      have h2 := hP rfl rfl
      obtain ⟨vals, -, hkd⟩ := TraceCorrSite.ev_fld hp hat hcode hf hue (st := st) (j := i) rfl
      simp only [Kind.tc.injEq] at hkd
      subst hkd hpc
      simp only [pos, h2]
      obtain ⟨h3, h4⟩ := get_fin (p := p) (L := L) S (c := g / L.block) (w := Thread.warp L g)
        (o := 32 * st.val + 2 * i.val) (by omega)
      rw [Nat.add_assoc, h3, finAt_ld]
      exact ⟨by rw [fA_eq hp]; rfl, by omega⟩
    case fwl st i =>
      have h2 := hP rfl rfl
      have hkd : kd = .waitLd := by
        simp only [Correction.Control.Ev, Correction.Control.D.scheduler, Correction.Ev] at hev
        simpa using hev
      subst hkd hpc
      simp only [pos, h2]
      obtain ⟨h3, h4⟩ := get_fin (p := p) (L := L) S (c := g / L.block) (w := Thread.warp L g)
        (o := 32 * st.val + 2 * i.val + 1) (by omega)
      simp only [Nat.add_assoc] at h3 h4 ⊢
      rw [h3, ← Nat.add_assoc, finAt_wl]
      exact ⟨rfl, by omega⟩
  · have hue : ∀ f, (Event.mk pc .exit).kind ≠ .ub f := fun f h => by cases h
    rcases Thread.role_at hp hX htr he hue hr with ⟨s, hσ⟩ | ⟨d, hσ⟩
    · exfalso
      rcases TraceStart.start_kind hp hX hg he hue ⟨s, hσ⟩ with
        ⟨_, _, _, _, _, _, h⟩ | ⟨_, _, h⟩ | ⟨_, h, -⟩ | h | h <;> cases h
    have hk : k < (X.tr g).length := (List.getElem?_eq_some_iff.mp he).1
    obtain ⟨hTc, -⟩ := tinv hp hX hub hI hK hSc hrb hg hr k d hk.le hσ
    obtain ⟨hF, hev, -, -, -, -⟩ :=
      cfits_at (pr := pr) hp hX hI hK hSc hg hr hσ (hrb g hg k) he hue
    have hle : ((X.tr g).take k).countP isTcColl ≤ (X.tr g).countP isTcColl :=
      (List.take_sublist _ _).countP_le
    change corrN p S (g / L.block) (Thread.warp L g) ≤ _
    rcases d with ⟨site, v, kk⟩
    cases site <;> simp [Correction.Control.Ev, Correction.Control.D.scheduler, Correction.Ev,
      Correction.rdOrUb] at hev
    case exit l =>
      obtain ⟨nv', hFit, -⟩ := pass_pos hF rfl rfl rfl
      obtain ⟨-, hpk⟩ := cfits_exit hp hFit rfl
      simp only [pos, lateOf] at hTc
      simp only [corrN, hpk, tcList_length]
      cases l <;> simp_all

end CorrTc

end
end PTX.Kernels.TmlFa4Fwd.Proof.CollPins

namespace PTX.Kernels.TmlFa4Fwd.Proof.CollPins
open PTX PTX.V5 PTX.V5.Core PTX.V5.Cert
open PTX.Kernels.TmlFa4Fwd.Proof.Thread PTX.Kernels.TmlFa4Fwd.Proof.Iface
open PTX.Kernels.TmlFa4Fwd.Proof.Arith32 PTX.Kernels.TmlFa4Fwd.Proof.Softmax
open PTX.Kernels.TmlFa4Fwd.Proof.Cert

noncomputable section

private theorem tr_toNat (y : BitVec 64) : (truncBits 32 y).toNat = y.toNat % 2 ^ 32 := by
  simp only [truncBits, BitVec.toNat_ofNat]; omega

private theorem readBits_w32 {L : Launch} {g : Nat} {t : TState} {r : Nat} {x : BitVec 64}
    (hr : t.regs r = some (w32 x)) : readBits L g t 32 (.reg r) = .ok (truncBits 32 x) := by
  simp [readBits, readReg, hr, w32, bind, Except.bind, pure, Except.pure]

private theorem except_mapM_length {α β ε : Type} {f : α → Except ε β} :
    ∀ {l : List α} {r : List β}, l.mapM f = .ok r → r.length = l.length
  | [], r, h => by simp only [List.mapM_nil] at h; cases h; rfl
  | a :: l, r, h => by
    simp only [List.mapM_cons] at h
    cases hfa : f a with
    | error x => rw [hfa] at h; cases h
    | ok b =>
      rw [hfa] at h
      cases hl : l.mapM f with
      | error x => rw [hl] at h; cases h
      | ok rs => rw [hl] at h; cases h; simp [except_mapM_length hl]

private theorem tcTmpl_ld_addr {L : Launch} {g ta : Nat} {ds : List Nat} {t : TState}
    {x : BitVec 64} (hr : t.regs ta = some (w32 x)) :
    (∃ k, tcTmpl L g t (.tcLd ds ta .s32x32b none) =
      .tcLd (truncBits 32 x).toNat ds.length .s32x32b k) ∨
    ∃ f, tcTmpl L g t (.tcLd ds ta .s32x32b none) = .ub f := by
  simp only [tcTmpl, ofExec, readBits_w32 hr, bind, Except.bind, pure, Except.pure]
  split_ifs <;> first | exact .inl ⟨_, rfl⟩ | exact .inr ⟨_, rfl⟩

private theorem tcTmpl_st_addr {L : Launch} {g ta : Nat} {ss : List Opnd} {t : TState}
    {x : BitVec 64} (hr : t.regs ta = some (w32 x)) :
    (∃ vals k, vals.length = ss.length ∧ tcTmpl L g t (.tcSt ta ss .s32x32b) =
      .tc (.st (truncBits 32 x).toNat vals .s32x32b) k) ∨
    ∃ f, tcTmpl L g t (.tcSt ta ss .s32x32b) = .ub f := by
  simp only [tcTmpl, ofExec, readBits_w32 hr, bind, Except.bind, pure, Except.pure]
  split_ifs <;> try (exact .inr ⟨_, rfl⟩)
  cases hm : ss.mapM (readValue L g t 32) with
  | error _ => exact .inr ⟨_, rfl⟩
  | ok vals =>
    dsimp only
    split_ifs
    · exact .inl ⟨vals, _, except_mapM_length hm, rfl⟩
    · exact .inr ⟨_, rfl⟩

private theorem fires_tcLd_addr {L : Launch} {g pc ta : Nat} {ds : List Nat} {t : TState}
    {e : Event} {o : Option TState} {x : BitVec 64} (hr : t.regs ta = some (w32 x))
    (hw : Assumptions.all.any (·.tcLdWait t.pc) = false ∨ t.sub = 0)
    (hf : Fires pc (eventTmpl Assumptions.all L g t (.tcLd ds ta .s32x32b none)) e o)
    (hub : ∀ f, e.kind ≠ .ub f) :
    ∃ vals, e.kind = .tc (.ld (truncBits 32 x).toNat vals .s32x32b) ∧ vals.length = ds.length := by
  have hbody := tcTmpl_ld_addr (L := L) (g := g) (ds := ds) hr
  simp only [eventTmpl, tcLdTmpl] at hf
  split at hf
  · rename_i hwt
    rcases hw with hfalse | hsub0
    · rw [hfalse] at hwt; cases hwt
    · simp only [hsub0, ↓reduceIte] at hf
      rcases hbody with ⟨k, h⟩ | ⟨f, h⟩
      · rw [h] at hf; simp only [Tmpl.thenWaitLd, Fires] at hf
        obtain ⟨vals, hl, he, -⟩ := hf; exact ⟨vals, by rw [he], hl⟩
      · rw [h] at hf; simp only [Tmpl.thenWaitLd, Fires] at hf
        exact absurd (by rw [hf.1]) (hub f)
  · rcases hbody with ⟨k, h⟩ | ⟨f, h⟩
    · rw [h] at hf; obtain ⟨vals, hl, he, -⟩ := hf; exact ⟨vals, by rw [he], hl⟩
    · rw [h] at hf; exact absurd (by rw [hf.1]) (hub f)

private theorem fires_tcSt_addr {L : Launch} {g pc ta : Nat} {ss : List Opnd} {t : TState}
    {e : Event} {o : Option TState} {x : BitVec 64} (hr : t.regs ta = some (w32 x))
    (hf : Fires pc (eventTmpl Assumptions.all L g t (.tcSt ta ss .s32x32b)) e o)
    (hub : ∀ f, e.kind ≠ .ub f) :
    (Assumptions.all.any (·.tcStWaitLd t.pc) = true ∧ t.sub = 0 ∧ e.kind = .tc .waitLd) ∨
    ((Assumptions.all.any (·.tcStWaitLd t.pc) = false ∨ t.sub ≠ 0) ∧ ∃ vals,
      e.kind = .tc (.st (truncBits 32 x).toNat vals .s32x32b) ∧ vals.length = ss.length) := by
  simp only [eventTmpl, tcStTmpl] at hf
  split at hf
  · rename_i hwt
    split at hf
    · rename_i hsub0
      split at hf
      · simp only [Fires] at hf; exact .inl ⟨hwt, hsub0, by rw [hf.1]⟩
      · simp only [Fires] at hf; exact absurd (by rw [hf.1]) (hub _)
    · rename_i hsubne
      refine .inr ⟨.inr hsubne, ?_⟩
      have hr' : ({ t with sub := 0 } : TState).regs ta = some (w32 x) := hr
      rcases tcTmpl_st_addr (L := L) (g := g) (ss := ss) hr' with ⟨vals, k, hl, h⟩ | ⟨f, h⟩
      · rw [h] at hf; exact ⟨vals, by rw [hf.1], hl⟩
      · rw [h] at hf; exact absurd (by rw [hf.1]) (hub f)
  · rename_i hwn
    refine .inr ⟨.inl (Bool.eq_false_iff.mpr hwn), ?_⟩
    rcases tcTmpl_st_addr (L := L) (g := g) (ss := ss) hr with ⟨vals, k, hl, h⟩ | ⟨f, h⟩
    · rw [h] at hf; exact ⟨vals, by rw [hf.1], hl⟩
    · rw [h] at hf; exact absurd (by rw [hf.1]) (hub f)

/-! ## Register anchors and instruction tables -/

private def dstOfInstr (ins : Instr) : Nat :=
  match ins.op with
  | .move m => match m.dsts with | some d :: _ => d | _ => 0
  | .int i => match i.dsts with | some d :: _ => d | _ => 0
  | .warp w => match w.dsts with | some d :: _ => d | _ => 0
  | .mem m => match m.dsts with | some d :: _ => d | _ => 0
  | .float f => match f.dsts with | some d :: _ => d | _ => 0
  | .cvt c => c.d
  | .addr (.cvta _ _ _ d _) => d
  | .addr (.mapa _ _ d _ _) => d
  | .addr (.isspacep _ d _) => d
  | .addr (.getctarank _ _ d _) => d
  | .mbarWait d .. => d
  | _ => 0

private theorem dstAt_shard {basePc : Nat} {shard : List Instr}
    (hslice : checkCodeSlice kernel basePc shard) {pc r : Nat}
    (hle : basePc ≤ pc)
    (h : (match shard[pc - basePc]? with
        | some ins => dstOfInstr ins == r
        | none => false) = true) :
    dstAt pc = r := by
  cases hs : shard[pc - basePc]? with
  | none => simp [hs] at h
  | some ins =>
    simp only [hs, beq_iff_eq] at h
    have hc : Decoded.kernel.code[pc]? = some ins :=
      shard_code hslice (by simp [shardInstr, hle, hs])
    cases ins with
    | mk gd op =>
      cases op <;> simp only [dstAt, dstOfInstr, hc] at h ⊢ <;> exact h

private theorem sRA_eq :
    dstAt 3306 = 2788 ∧ dstAt 3445 = 2913 ∧ dstAt 3307 = 2789 ∧ dstAt 3480 = 2978 ∧
    dstAt 3859 = 3223 ∧ dstAt 3862 = 3226 ∧ dstAt 3861 = 3225 ∧ dstAt 3860 = 3224 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    exact dstAt_shard Shard4.shardCode_ok (by decide) (by kernel_rfl)

private theorem rB_eq :
    dstAt 5037 = 3970 ∧ dstAt 5039 = 3972 ∧ dstAt 5040 = 3973 ∧ dstAt 5038 = 3971 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    exact dstAt_shard Shard4.shardCode_ok (by decide) (by kernel_rfl)

private theorem rC_eq :
    dstAt 6304 = 4821 ∧ dstAt 6307 = 4824 ∧ dstAt 6306 = 4823 ∧ dstAt 6305 = 4822 ∧
    dstAt 6666 = 5180 ∧ dstAt 6668 = 5182 ∧ dstAt 6669 = 5183 ∧ dstAt 6667 = 5181 ∧
    dstAt 6671 = 5185 ∧ dstAt 6670 = 5184 ∧ dstAt 5681 = 4571 ∧ dstAt 6889 = 5518 ∧
    dstAt 7613 = 5814 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    exact dstAt_shard Shard5.shardCode_ok (by decide) (by kernel_rfl)

/-! ## Score loads -/

/-! ## Full Tensor Memory addresses -/

/-- The Tensor Memory address of column offset `off` of softmax warp `w`'s stage: lane field
`32 (w % 4)` (bits 16 up), stage columns `128 (w / 4)`. -/
@[expose] def tcA (w off : Nat) : Nat := 2 ^ 21 * (w % 4) + 128 * (w / 4) + off

private theorem tmS_tab : ∀ T : Fin 256,
    (or32 (sel (scmpi .gt .s (BitVec.ofNat 64 (T.val / 32)) 3) (i32 128) (i32 0))
      (andi (shl (truncBits 32 (BitVec.ofNat 64 T.val)) 16) 6291456)) =
      BitVec.ofNat 64 (2 ^ 21 * (T.val % 128 / 32) + 128 * (T.val / 128)) := by
  decide +kernel

private theorem ori_tab : ∀ (T : Fin 256) (o : Fin 5),
    (truncBits 32 (ori (BitVec.ofNat 64 (2 ^ 21 * (T.val % 128 / 32) + 128 * (T.val / 128)))
      (([32, 64, 96, 80, 112].getD o.val 0 : Nat) : Int))).toNat =
      2 ^ 21 * (T.val % 128 / 32) + 128 * (T.val / 128) + [32, 64, 96, 80, 112].getD o.val 0 := by
  decide +kernel

private theorem tmS_eq {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    (hw : Iface.warp L g < 8) :
    tmS L g = BitVec.ofNat 64 (2 ^ 21 * (g % 512 % 128 / 32) + 128 * (g % 512 / 128)) := by
  have hb := hp.block
  have hT : g % 512 < 256 := by simp only [Iface.warp, hb] at hw; omega
  have h := tmS_tab ⟨g % 512, hT⟩
  simp only at h
  rw [← h]
  simp only [tmS, stg, warpW, tidW, Launch.oneDim_tidOf hp.cluster.2.2, Dim3.get, hb]

private theorem tmF {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    (hw : Iface.warp L g < 8) :
    (truncBits 32 (tmS L g)).toNat = tcA (Iface.warp L g) 0 := by
  have hb := hp.block
  have hT : g % 512 < 256 := by simp only [Iface.warp, hb] at hw; omega
  rw [tmS_eq hp hw]
  have h1 : g % 512 % 128 / 32 = g % 512 / 32 % 4 := by omega
  have h2 : g % 512 / 128 = g % 512 / 32 / 4 := by omega
  have h3 : 2 ^ 21 * (g % 512 / 32 % 4) + 128 * (g % 512 / 32 / 4) < 2 ^ 32 := by omega
  simp only [truncBits, BitVec.toNat_ofNat, tcA, Iface.warp, hb, h1, h2]
  generalize 2 ^ 21 * (g % 512 / 32 % 4) + 128 * (g % 512 / 32 / 4) = v at h3 ⊢
  omega

private theorem tmFo {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    (hw : Iface.warp L g < 8) (o : Fin 5) :
    (truncBits 32 (ori (tmS L g) (([32, 64, 96, 80, 112].getD o.val 0 : Nat) : Int))).toNat =
      tcA (Iface.warp L g) ([32, 64, 96, 80, 112].getD o.val 0) := by
  have hb := hp.block
  have hT : g % 512 < 256 := by simp only [Iface.warp, hb] at hw; omega
  rw [tmS_eq hp hw]
  have h := ori_tab ⟨g % 512, hT⟩ o
  simp only at h
  rw [h]
  have h1 : g % 512 % 128 / 32 = g % 512 / 32 % 4 := by omega
  have h2 : g % 512 / 128 = g % 512 / 32 / 4 := by omega
  simp only [tcA, Iface.warp, hb, h1, h2]

private theorem tm0' {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    (hw : Iface.warp L g < 8) :
    (truncBits 32 (tmS L g)).toNat = tcA (Iface.warp L g) (32 * 0) := tmF hp hw

private theorem tmo' {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    (hw : Iface.warp L g < 8) (off : Nat) (o : Fin 5)
    (ho : [32, 64, 96, 80, 112].getD o.val 0 = off) :
    (truncBits 32 (ori (tmS L g) (off : Int))).toNat = tcA (Iface.warp L g) off := by
  subst ho; exact tmFo hp hw o

/-- Column offset (within the stage's 128 score columns) of score-load chunk `c`. -/
@[expose] def sColC (c : Fin 4) : Nat := 32 * c.val

/-- Column offset (within the stage's 128 columns) of P store `q`. -/
@[expose] def pColC (q : Fin 4) : Nat := 64 + 16 * q.val

private theorem sld_data {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    (hw : Iface.warp L g < 8)
    {d : Softmax.Control.D} {t : TState} {r : Rd} {c : Fin 4}
    (hat : Softmax.Control.AtD p L g d t) (hs : d.site = .sld r c) :
    ∃ ds ta x, kernel.code[(Site.sld r c).pc]? = some ⟨none, .tcLd ds ta .s32x32b none⟩ ∧
      ds.length = 32 ∧ t.regs ta = some (w32 x) ∧
      (truncBits 32 x).toNat = tcA (Iface.warp L g) (sColC c) := by
  have hsr := hat.2.2.2.2.2
  have hpc : t.pc = (Site.sld r c).pc := by rw [hat.1, hs]
  simp only [Softmax.Control.SiteRegs, hs] at hsr
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ := sRA_eq
  obtain ⟨b1, b2, b3, b4⟩ := rB_eq
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, -⟩ := rC_eq
  cases r <;> fin_cases c <;> simp only [sColC]
  · obtain ⟨-, -, ⟨-, -, -, -, -, -, -, h, -⟩, -⟩ := hsr
    rw [a1] at h; exact ⟨_, _, _, Shard4.code_tc_15, rfl, h, tm0' hp hw⟩
  · obtain ⟨-, -, -, ⟨-, -, -, -, -, -, -, -, -, h, -⟩⟩ := hsr
    have h := h (by decide); rw [a2] at h
    exact ⟨_, _, _, Shard4.code_tc_16, rfl, h, tmo' hp hw 32 0 rfl⟩
  · obtain ⟨-, -, ⟨-, -, -, -, -, -, -, -, h, -⟩, -⟩ := hsr
    rw [a3] at h; exact ⟨_, _, _, Shard4.code_tc_17, rfl, h, tmo' hp hw 64 1 rfl⟩
  · obtain ⟨-, -, -, ⟨-, -, -, -, -, -, -, -, -, -, h, -⟩⟩ := hsr
    have h := h (by decide); rw [a4] at h
    exact ⟨_, _, _, Shard4.code_tc_18, rfl, h, tmo' hp hw 96 2 rfl⟩
  · obtain ⟨-, -, -, -, -, ⟨-, -, -, -, -, h, -⟩⟩ := hsr
    rw [b1] at h; exact ⟨_, _, _, Shard4.code_tc_25, rfl, h, tm0' hp hw⟩
  · obtain ⟨-, -, -, -, -, ⟨-, -, -, -, -, -, -, h, -⟩⟩ := hsr
    rw [b2] at h; exact ⟨_, _, _, Shard4.code_tc_26, rfl, h, tmo' hp hw 32 0 rfl⟩
  · obtain ⟨-, -, -, -, -, ⟨-, -, -, -, -, -, -, -, h, -⟩⟩ := hsr
    rw [b3] at h; exact ⟨_, _, _, Shard4.code_tc_27, rfl, h, tmo' hp hw 64 1 rfl⟩
  · obtain ⟨-, -, -, -, -, ⟨-, -, -, -, -, -, h, -⟩⟩ := hsr
    rw [b4] at h; exact ⟨_, _, _, Shard4.code_tc_28, rfl, h, tmo' hp hw 96 2 rfl⟩
  · obtain ⟨-, -, -, ⟨-, -, -, h, -⟩⟩ := hsr
    rw [c5] at h; exact ⟨_, _, _, Shard5.code_tc_35, rfl, h, tm0' hp hw⟩
  · obtain ⟨-, -, -, ⟨-, -, -, -, -, h, -⟩⟩ := hsr
    rw [c6] at h; exact ⟨_, _, _, Shard5.code_tc_36, rfl, h, tmo' hp hw 32 0 rfl⟩
  · obtain ⟨-, -, -, ⟨-, -, -, -, -, -, h, -⟩⟩ := hsr
    rw [c7] at h; exact ⟨_, _, _, Shard5.code_tc_37, rfl, h, tmo' hp hw 64 1 rfl⟩
  · obtain ⟨-, -, -, ⟨-, -, -, -, h, -⟩⟩ := hsr
    rw [c8] at h; exact ⟨_, _, _, Shard5.code_tc_38, rfl, h, tmo' hp hw 96 2 rfl⟩

/-! ## Probability stores -/

private theorem pst_data {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    (hw : Iface.warp L g < 8)
    {d : Softmax.Control.D} {t : TState} {r : Rd} {q : Fin 4}
    (hat : Softmax.Control.AtD p L g d t) (hs : d.site = .pst r q) :
    ∃ ss ta x, kernel.code[(Site.pst r q).pc]? = some ⟨none, .tcSt ta ss .s32x32b⟩ ∧
      ss.length = 16 ∧ t.regs ta = some (w32 x) ∧
      (truncBits 32 x).toNat = tcA (Iface.warp L g) (pColC q) := by
  have hsr := hat.2.2.2.2.2
  simp only [Softmax.Control.SiteRegs, hs] at hsr
  obtain ⟨-, -, -, -, a5, a6, a7, a8⟩ := sRA_eq
  obtain ⟨c1, c2, c3, c4, -, -, c7, c8, c9, c10, -⟩ := rC_eq
  cases r <;> fin_cases q <;> simp only [pColC]
  · obtain ⟨-, -, -, -, ⟨-, -, h, -⟩⟩ := hsr
    rw [a5] at h; exact ⟨_, _, _, Shard4.code_tc_19, rfl, h, tmo' hp hw 64 1 rfl⟩
  · obtain ⟨-, -, -, -, ⟨-, -, -, -, -, h, -⟩⟩ := hsr
    rw [a6] at h; exact ⟨_, _, _, Shard4.code_tc_20, rfl, h, tmo' hp hw 80 3 rfl⟩
  · obtain ⟨-, -, -, -, ⟨-, -, -, -, h, -⟩⟩ := hsr
    rw [a7] at h; exact ⟨_, _, _, Shard4.code_tc_21, rfl, h, tmo' hp hw 96 2 rfl⟩
  · obtain ⟨-, -, -, -, ⟨-, -, -, h, -⟩⟩ := hsr
    rw [a8] at h; exact ⟨_, _, _, Shard4.code_tc_23, rfl, h, tmo' hp hw 112 4 rfl⟩
  · obtain ⟨-, -, -, -, -, ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
      -, -, -, -, hg, -⟩⟩ := hsr
    obtain ⟨h, -, -, -⟩ := hg (by decide)
    rw [c1] at h; exact ⟨_, _, _, Shard5.code_tc_29, rfl, h, tmo' hp hw 64 1 rfl⟩
  · obtain ⟨-, -, -, -, -, ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
      -, -, -, -, hg, -⟩⟩ := hsr
    obtain ⟨-, -, -, h⟩ := hg (by decide)
    rw [c2] at h; exact ⟨_, _, _, Shard5.code_tc_30, rfl, h, tmo' hp hw 80 3 rfl⟩
  · obtain ⟨-, -, -, -, -, ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
      -, -, -, -, hg, -⟩⟩ := hsr
    obtain ⟨-, -, h, -⟩ := hg (by decide)
    rw [c3] at h; exact ⟨_, _, _, Shard5.code_tc_31, rfl, h, tmo' hp hw 96 2 rfl⟩
  · obtain ⟨-, -, -, -, -, ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
      -, -, -, -, hg, -⟩⟩ := hsr
    obtain ⟨-, h, -, -⟩ := hg (by decide)
    rw [c4] at h; exact ⟨_, _, _, Shard5.code_tc_33, rfl, h, tmo' hp hw 112 4 rfl⟩
  · obtain ⟨-, -, -, ⟨-, -, -, -, -, -, h, -⟩⟩ := hsr
    rw [c7] at h; exact ⟨_, _, _, Shard5.code_tc_39, rfl, h, tmo' hp hw 64 1 rfl⟩
  · obtain ⟨-, -, -, ⟨-, -, -, -, -, -, -, -, h, -⟩⟩ := hsr
    rw [c9] at h; exact ⟨_, _, _, Shard5.code_tc_40, rfl, h, tmo' hp hw 80 3 rfl⟩
  · obtain ⟨-, -, -, ⟨-, -, -, -, h, -⟩⟩ := hsr
    rw [c8] at h; exact ⟨_, _, _, Shard5.code_tc_41, rfl, h, tmo' hp hw 96 2 rfl⟩
  · obtain ⟨-, -, -, ⟨-, -, -, -, -, -, -, h, -⟩⟩ := hsr
    rw [c10] at h; exact ⟨_, _, _, Shard5.code_tc_43, rfl, h, tmo' hp hw 112 4 rfl⟩

private theorem tcStWaitLd_pst (r : Rd) (q : Fin 4) :
    Assumptions.all.any (·.tcStWaitLd (Site.pst r q).pc) = (Site.pst r q).delayed := by
  rw [Assumptions.all_tcStWaitLd]
  cases r <;> fin_cases q <;> decide

private theorem sub0 {p : Params} {L : Launch} {g : Nat} {d : Softmax.Control.D} {t : TState}
    (hat : Softmax.Control.AtD p L g d t) (hi : Softmax.Control.Inv d)
    (hb : ∀ b c, d.site ≠ .bld b c)
    (hm : ∀ k acc, ¬ Softmax.Control.midOk d.site k acc) : t.sub = 0 := by
  have h1 := hat.2.2.1
  simp only [Softmax.Control.Inv] at hi
  rcases hi with ⟨hk, -, -⟩ | hm'
  · rw [h1, hk]; rfl
  · exact absurd hm' (hm _ _)

/-- **A score load's full address**: `tcgen05.ld.32x32b` at `tcA w (32 c)`. -/
theorem ev_sld {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    (hw : Iface.warp L g < 8)
    {d : Softmax.Control.D} {t : TState} {ins : Instr} {e : Event} {o : Option TState}
    {r : Rd} {c : Fin 4} (hat : Softmax.Control.AtD p L g d t) (hi : Softmax.Control.Inv d)
    (hs : d.site = .sld r c) (hc : kernel.code[d.site.pc]? = some ins)
    (hf : Fires d.site.pc (eventTmpl Assumptions.all L g t ins.op) e o)
    (hub : ∀ f, e.kind ≠ .ub f) :
    ∃ vals, e.kind = .tc (.ld (tcA (Iface.warp L g) (sColC c)) vals .s32x32b) := by
  obtain ⟨ds, ta, x, hcode, -, hr, hx⟩ := sld_data hp hw hat hs
  have hsub : t.sub = 0 := sub0 hat hi (by intro b c; rw [hs]; simp)
    (by intro k acc; rw [hs]; simp [Softmax.Control.midOk])
  rw [hs] at hc hf
  obtain rfl := Option.some.inj (hc.symm.trans hcode)
  obtain ⟨vals, he, -⟩ := fires_tcLd_addr hr (.inr hsub) hf hub
  exact ⟨vals, by rw [he, hx]⟩

/-- **A probability store's full address** (or the delayed store's leading `wait::ld`). -/
theorem ev_pst {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    (hw : Iface.warp L g < 8)
    {d : Softmax.Control.D} {t : TState} {ins : Instr} {e : Event} {o : Option TState}
    {r : Rd} {q : Fin 4} (hat : Softmax.Control.AtD p L g d t)
    (hs : d.site = .pst r q) (hc : kernel.code[d.site.pc]? = some ins)
    (hf : Fires d.site.pc (eventTmpl Assumptions.all L g t ins.op) e o)
    (hub : ∀ f, e.kind ≠ .ub f) :
    (d.site.delayed = true ∧ d.k = 0 ∧ e.kind = .tc .waitLd) ∨
      ((d.site.delayed = false ∨ d.k ≠ 0) ∧ ∃ vals,
        e.kind = .tc (.st (tcA (Iface.warp L g) (pColC q)) vals .s32x32b)) := by
  obtain ⟨ss, ta, x, hcode, -, hr, hx⟩ := pst_data hp hw hat hs
  have hwt : Assumptions.all.any (·.tcStWaitLd t.pc) = (Site.pst r q).delayed := by
    rw [hat.1, hs]; exact tcStWaitLd_pst r q
  have hsub : t.sub = d.k.val := hat.2.2.1
  rw [hs] at hc hf
  obtain rfl := Option.some.inj (hc.symm.trans hcode)
  rw [hs]
  rcases fires_tcSt_addr hr hf hub with ⟨h1, h2, h3⟩ | ⟨h1, vals, he, -⟩
  · rw [hwt] at h1
    exact .inl ⟨h1, Fin.ext (by rw [← hsub, h2]; rfl), h3⟩
  · rw [hwt] at h1
    refine .inr ⟨?_, vals, by rw [he, hx]⟩
    rcases h1 with h1 | h1
    · exact .inl h1
    · exact .inr fun hk => h1 (by rw [hsub, hk]; rfl)

/-! ## The count of a softmax lane's `tcgen05` collectives by state -/

open TraceSoft in
/-- The collectives before round `u` (`nB` Bias rounds; eleven in the first and each Bias round,
fourteen in each plain round). -/
@[expose] def tbase (nB u : Nat) : Nat :=
  if u ≤ nB + 1 then 11 * u else 11 * (nB + 1) + 14 * (u - nB - 1)

/-- The collectives of the current round before a round site (sub-step `k`). -/
@[expose] def toff : Softmax.Site → Fin 4 → Nat
  | .sld r c, _ => if r = .plain then 2 * c.val else c.val
  | .sldw c, _ => 2 * c.val + 1
  | .wb _, _ | .bld _ _, _ | .fence _, _ | .bsync _, _ | .barr _, _ => 4
  | .stat pl, _ => if pl then 8 else 4
  | .narr r, _ => if r = .plain then 8 else 4
  | .pst r q, k =>
    if r = .plain then 8 + [0, 1, 2, 4].getD q.val 0
    else if q.val = 0 then (if k.val = 0 then 4 else 5) else [4, 6, 7, 9].getD q.val 0
  | .pwst r j, _ => if r = .plain then 11 + 2 * j.val else 8 + 2 * j.val
  | .parr r, _ => if r = .plain then 12 else 9
  | .pws r, _ | .pel r, _ | .parr2 r, _ | .pwend r, _ => if r = .plain then 14 else 11
  | _, _ => 0

/-- The final statistics sites. -/
@[expose] def finB : Softmax.Site → Bool
  | .fin _ | .finarr => true
  | _ => false

/-- **The `tcgen05` collectives before a softmax state** (`C`: its credit polls). -/
@[expose] def tcAt (nB n : Nat) (s : Softmax.Site) (k : Fin 4) (C : Nat) : Nat :=
  match TraceSoft.rk s with
  | some _ => tbase nB (C - 1) + toff s k
  | none => if TraceSoft.lateS s || finB s then tbase nB n else 0

section Step
open TraceSoft
variable {p : Params} {L : Launch} {g nB n : Nat}

/-- One step of the collective count from a state `d`. -/
@[expose] def TStep (p : Params) (L : Launch) (g nB n : Nat) (d : Softmax.Control.D) : Prop :=
  ∀ (d' : Softmax.Control.D) (pc : Nat) (kd : Kind) (C : Nat),
    Softmax.Control.Ev p L g d ⟨pc, kd⟩ → pc = d.site.pc → (∀ f, kd ≠ .ub f) →
    Softmax.Control.succ p L g d ⟨pc, kd⟩ = some (some d') → nB ≤ n - 1 →
    RF nB n d.site C → RF nB n d'.site (C + b2n (okPoll (Softmax.bl L g 192) ⟨pc, kd⟩)) →
    tcAt nB n d'.site d'.k (C + b2n (okPoll (Softmax.bl L g 192) ⟨pc, kd⟩)) =
      tcAt nB n d.site d.k C + b2n (isTcColl ⟨pc, kd⟩)

set_option hygiene false in
local macro "tstep_core" : tactic => `(tactic| (
  simp only [Softmax.Control.succ, Softmax.Control.afterTotal, Softmax.Control.scanExit,
      Softmax.Control.loopHead, Softmax.Control.D.ite, Softmax.Control.passStart,
      Softmax.Control.scAt, Softmax.Control.word32, Softmax.Control.afterTiles,
      Softmax.afterLoads, Softmax.pstNext, Softmax.Control.afterRound,
      Softmax.Control.afterFirst, Softmax.Control.afterBias, Softmax.Control.afterPlain,
      Softmax.Control.plainEntry] at hn <;>
  (repeat' split at hn) <;>
  (try simp only [Option.some.injEq, reduceCtorEq, Option.map_some, Option.map_none] at hn) <;>
  (try subst hn) <;> (try simp only [Bool.not_eq_true] at *) <;> (try subst_vars) <;>
  (try clear h0 hub) <;>
  simp only [tcAt, tbase, toff, finB, rk, lateS, RF, FinS, isTcColl,
    Softmax.rdOf, okPoll, sourceWaitSuccess, b2n, Fin.isValue,
    Epilogue.Scan.late, Softmax.pollOff, bl_eq, Softmax.Site.pc, Softmax.Rd.pc, beq_iff_eq,
    decide_true, decide_false, ite_true, ite_false, Bool.false_eq_true, Bool.true_eq_false,
    Option.some.injEq, reduceCtorEq, forall_eq', false_implies, true_implies,
    imp_false, not_true_eq_false, implies_true, and_true, true_and, Bool.not_false,
    Bool.not_true, Bool.or_false, Bool.false_or, Bool.or_true, Softmax.loopOf, false_iff,
    true_iff, iff_false, iff_true, List.getD_cons_zero, List.getD_cons_succ, Fin.val_zero,
    Fin.val_one, Fin.val_two, Softmax.Site.delayed, Bool.true_and, Bool.false_and, Nat.add_zero,
    Fin.coe_ofNat_eq_mod, Nat.reduceMod] at * <;>
  first
  | (simp only [Bool.false_eq_true, not_true_eq_false] at *; done)
  | omega
  | (split_ifs <;> omega)
  | (split_ifs at hd hd' ⊢ <;> omega)
  | (simp only [Fin.ext_iff, Fin.val_zero] at *; split_ifs at * <;> omega)
  | fail "LEFT"))

set_option hygiene false in
local macro "tstep_core2" : tactic => `(tactic| (
  simp only [Softmax.Control.succ, Softmax.Control.afterTotal, Softmax.Control.scanExit,
      Softmax.Control.loopHead, Softmax.Control.D.ite, Softmax.Control.passStart,
      Softmax.Control.scAt, Softmax.Control.word32, Softmax.Control.afterTiles,
      Softmax.afterLoads, Softmax.pstNext, Softmax.Control.afterRound,
      Softmax.Control.afterFirst, Softmax.Control.afterBias, Softmax.Control.afterPlain,
      Softmax.Control.plainEntry] at hn <;>
  (repeat' split at hn) <;>
  (try simp only [Option.some.injEq, reduceCtorEq, Option.map_some, Option.map_none] at hn) <;>
  (try subst hn) <;>
  (try clear h0 hub) <;>
  simp only [tcAt, tbase, toff, finB, rk, lateS, RF, FinS, isTcColl,
    Softmax.rdOf, okPoll, sourceWaitSuccess, b2n, Fin.isValue,
    Epilogue.Scan.late, Softmax.pollOff, bl_eq, Softmax.Site.pc, Softmax.Rd.pc, beq_iff_eq,
    decide_true, decide_false, ite_true, ite_false, Bool.false_eq_true, Bool.true_eq_false,
    Option.some.injEq, reduceCtorEq, forall_eq', false_implies, true_implies,
    imp_false, not_true_eq_false, implies_true, and_true, true_and, Bool.not_false,
    Bool.not_true, Bool.or_false, Bool.false_or, Bool.or_true, Softmax.loopOf, false_iff,
    true_iff, iff_false, iff_true, List.getD_cons_zero, List.getD_cons_succ, Fin.val_zero,
    Fin.val_one, Fin.val_two, Softmax.Site.delayed, Bool.true_and, Bool.false_and, Nat.add_zero,
    Fin.coe_ofNat_eq_mod, Nat.reduceMod] at hd hd' ⊢ <;>
  first
  | (simp only [Bool.false_eq_true, not_true_eq_false] at *; done)
  | omega
  | (split_ifs <;> omega)
  | (split_ifs at hd hd' ⊢ <;> omega)
  | (simp only [Fin.ext_iff, Fin.val_zero] at *; split_ifs at * <;> omega)
  | fail "LEFT"))

set_option hygiene false in
local macro "tstep_tac" : tactic => `(tactic| (
  intro d' pc kd C hev hpc hub hn hnB hd hd'
  have h0 : (∃ f, kd = .ub f) ↔ False := ⟨fun ⟨f, h⟩ => hub f h, False.elim⟩
  simp only at hpc hd hd' ⊢
  subst hpc
  simp only [Softmax.Control.Ev, Softmax.rdOrUb, Softmax.tcLdOrUb, h0, or_false] at hev
  (try split at hev) <;> (try simp only [h0, or_false] at hev) <;>
    (repeat' (first | subst hev | obtain ⟨_, hev⟩ := hev)) <;> tstep_core))

theorem tc_setmax (v : Softmax.Control.V) (kk : Fin 4) (acc : List Value) :
    TStep p L g nB n ⟨.setmax, v, kk, acc⟩ := by
  tstep_tac

theorem tc_bar1 (v : Softmax.Control.V) (kk : Fin 4) (acc : List Value) :
    TStep p L g nB n ⟨.bar1, v, kk, acc⟩ := by
  tstep_tac

theorem tc_q0 (v : Softmax.Control.V) (kk : Fin 4) (acc : List Value) :
    TStep p L g nB n ⟨.q0, v, kk, acc⟩ := by
  tstep_tac

theorem tc_q1 (v : Softmax.Control.V) (kk : Fin 4) (acc : List Value) :
    TStep p L g nB n ⟨.q1, v, kk, acc⟩ := by
  tstep_tac

theorem tc_uk (v : Softmax.Control.V) (kk : Fin 4) (acc : List Value) :
    TStep p L g nB n ⟨.uk, v, kk, acc⟩ := by
  tstep_tac

theorem tc_wq (v : Softmax.Control.V) (kk : Fin 4) (acc : List Value) :
    TStep p L g nB n ⟨.wq, v, kk, acc⟩ := by
  tstep_tac

theorem tc_finarr (v : Softmax.Control.V) (kk : Fin 4) (acc : List Value) :
    TStep p L g nB n ⟨.finarr, v, kk, acc⟩ := by
  tstep_tac

theorem tc_word (sk : Epilogue.Scan) (v : Softmax.Control.V) (kk : Fin 4) (acc : List Value) :
    TStep p L g nB n ⟨.word sk, v, kk, acc⟩ := by
  cases sk <;> tstep_tac

theorem tc_down (sk : Epilogue.Scan) (v : Softmax.Control.V) (kk : Fin 4) (acc : List Value) :
    TStep p L g nB n ⟨.down sk, v, kk, acc⟩ := by
  cases sk <;> tstep_tac

theorem tc_total (sk : Epilogue.Scan) (v : Softmax.Control.V) (kk : Fin 4) (acc : List Value) :
    TStep p L g nB n ⟨.total sk, v, kk, acc⟩ := by
  cases sk <;> tstep_tac

theorem tc_up (sk : Epilogue.Scan) (j : Fin 5) (v : Softmax.Control.V) (kk : Fin 4)
    (acc : List Value) :
    TStep p L g nB n ⟨.up sk j, v, kk, acc⟩ := by
  cases sk <;> tstep_tac

theorem tc_vote (l : Bool) (v : Softmax.Control.V) (kk : Fin 4) (acc : List Value) :
    TStep p L g nB n ⟨.vote l, v, kk, acc⟩ := by
  cases l <;> tstep_tac

theorem tc_pre (l : Bool) (v : Softmax.Control.V) (kk : Fin 4) (acc : List Value) :
    TStep p L g nB n ⟨.pre l, v, kk, acc⟩ := by
  cases l <;> tstep_tac

theorem tc_tiles (l : Bool) (v : Softmax.Control.V) (kk : Fin 4) (acc : List Value) :
    TStep p L g nB n ⟨.tiles l, v, kk, acc⟩ := by
  cases l <;> tstep_tac

theorem tc_wend (l : Bool) (v : Softmax.Control.V) (kk : Fin 4) (acc : List Value) :
    TStep p L g nB n ⟨.wend l, v, kk, acc⟩ := by
  cases l <;> tstep_tac

theorem tc_barEnd (l : Bool) (v : Softmax.Control.V) (kk : Fin 4) (acc : List Value) :
    TStep p L g nB n ⟨.barEnd l, v, kk, acc⟩ := by
  cases l <;> tstep_tac

theorem tc_exit (l : Bool) (v : Softmax.Control.V) (kk : Fin 4) (acc : List Value) :
    TStep p L g nB n ⟨.exit l, v, kk, acc⟩ := by
  cases l <;> tstep_tac

theorem tc_wb (b : Bool) (v : Softmax.Control.V) (kk : Fin 4) (acc : List Value) :
    TStep p L g nB n ⟨.wb b, v, kk, acc⟩ := by
  cases b <;> tstep_tac

theorem tc_fence (b : Bool) (v : Softmax.Control.V) (kk : Fin 4) (acc : List Value) :
    TStep p L g nB n ⟨.fence b, v, kk, acc⟩ := by
  cases b <;> tstep_tac

theorem tc_bsync (b : Bool) (v : Softmax.Control.V) (kk : Fin 4) (acc : List Value) :
    TStep p L g nB n ⟨.bsync b, v, kk, acc⟩ := by
  cases b <;> tstep_tac

theorem tc_barr (b : Bool) (v : Softmax.Control.V) (kk : Fin 4) (acc : List Value) :
    TStep p L g nB n ⟨.barr b, v, kk, acc⟩ := by
  cases b <;> tstep_tac

theorem tc_stat (b : Bool) (v : Softmax.Control.V) (kk : Fin 4) (acc : List Value) :
    TStep p L g nB n ⟨.stat b, v, kk, acc⟩ := by
  cases b <;> tstep_tac

theorem tc_bld (b : Bool) (c : Fin 16) (v : Softmax.Control.V) (kk : Fin 4) (acc : List Value) :
    TStep p L g nB n ⟨.bld b c, v, kk, acc⟩ := by
  cases b <;> tstep_tac

theorem tc_ws (r : Softmax.Rd) (v : Softmax.Control.V) (kk : Fin 4) (acc : List Value) :
    TStep p L g nB n ⟨.ws r, v, kk, acc⟩ := by
  cases r <;> tstep_tac

theorem tc_narr (r : Softmax.Rd) (v : Softmax.Control.V) (kk : Fin 4) (acc : List Value) :
    TStep p L g nB n ⟨.narr r, v, kk, acc⟩ := by
  cases r <;> tstep_tac

theorem tc_parr (r : Softmax.Rd) (v : Softmax.Control.V) (kk : Fin 4) (acc : List Value) :
    TStep p L g nB n ⟨.parr r, v, kk, acc⟩ := by
  cases r <;> tstep_tac

theorem tc_pws (r : Softmax.Rd) (v : Softmax.Control.V) (kk : Fin 4) (acc : List Value) :
    TStep p L g nB n ⟨.pws r, v, kk, acc⟩ := by
  cases r <;> tstep_tac

theorem tc_pel (r : Softmax.Rd) (v : Softmax.Control.V) (kk : Fin 4) (acc : List Value) :
    TStep p L g nB n ⟨.pel r, v, kk, acc⟩ := by
  cases r <;> tstep_tac

theorem tc_parr2 (r : Softmax.Rd) (v : Softmax.Control.V) (kk : Fin 4) (acc : List Value) :
    TStep p L g nB n ⟨.parr2 r, v, kk, acc⟩ := by
  cases r <;> tstep_tac

theorem tc_sld (r : Softmax.Rd) (c : Fin 4) (v : Softmax.Control.V) (kk : Fin 4)
    (acc : List Value) :
    TStep p L g nB n ⟨.sld r c, v, kk, acc⟩ := by
  cases r <;> tstep_tac

theorem tc_sldw (c : Fin 4) (v : Softmax.Control.V) (kk : Fin 4)
    (acc : List Value) :
    TStep p L g nB n ⟨.sldw c, v, kk, acc⟩ := by
  tstep_tac

theorem tc_pwst (r : Softmax.Rd) (q : Fin 2) (v : Softmax.Control.V) (kk : Fin 4)
    (acc : List Value) :
    TStep p L g nB n ⟨.pwst r q, v, kk, acc⟩ := by
  cases r <;> tstep_tac

theorem tc_pst_first0 (v : Softmax.Control.V) (kk : Fin 4) (acc : List Value) :
    TStep p L g nB n ⟨.pst .first 0, v, kk, acc⟩ := by
  tstep_tac

theorem tc_pst_first1 (v : Softmax.Control.V) (kk : Fin 4) (acc : List Value) :
    TStep p L g nB n ⟨.pst .first 1, v, kk, acc⟩ := by
  tstep_tac

theorem tc_pst_first2 (v : Softmax.Control.V) (kk : Fin 4) (acc : List Value) :
    TStep p L g nB n ⟨.pst .first 2, v, kk, acc⟩ := by
  tstep_tac

theorem tc_pst_first3 (v : Softmax.Control.V) (kk : Fin 4) (acc : List Value) :
    TStep p L g nB n ⟨.pst .first 3, v, kk, acc⟩ := by
  tstep_tac

theorem tc_pst_bias0 (v : Softmax.Control.V) (kk : Fin 4) (acc : List Value) :
    TStep p L g nB n ⟨.pst .bias 0, v, kk, acc⟩ := by
  tstep_tac

theorem tc_pst_bias1 (v : Softmax.Control.V) (kk : Fin 4) (acc : List Value) :
    TStep p L g nB n ⟨.pst .bias 1, v, kk, acc⟩ := by
  tstep_tac

theorem tc_pst_bias2 (v : Softmax.Control.V) (kk : Fin 4) (acc : List Value) :
    TStep p L g nB n ⟨.pst .bias 2, v, kk, acc⟩ := by
  tstep_tac

theorem tc_pst_bias3 (v : Softmax.Control.V) (kk : Fin 4) (acc : List Value) :
    TStep p L g nB n ⟨.pst .bias 3, v, kk, acc⟩ := by
  tstep_tac

theorem tc_pst_plain0 (v : Softmax.Control.V) (kk : Fin 4) (acc : List Value) :
    TStep p L g nB n ⟨.pst .plain 0, v, kk, acc⟩ := by
  tstep_tac

theorem tc_pst_plain1 (v : Softmax.Control.V) (kk : Fin 4) (acc : List Value) :
    TStep p L g nB n ⟨.pst .plain 1, v, kk, acc⟩ := by
  tstep_tac

theorem tc_pst_plain2 (v : Softmax.Control.V) (kk : Fin 4) (acc : List Value) :
    TStep p L g nB n ⟨.pst .plain 2, v, kk, acc⟩ := by
  tstep_tac

theorem tc_pst_plain3 (v : Softmax.Control.V) (kk : Fin 4) (acc : List Value) :
    TStep p L g nB n ⟨.pst .plain 3, v, kk, acc⟩ := by
  tstep_tac

theorem tc_pwend_first (v : Softmax.Control.V) (kk : Fin 4) (acc : List Value) :
    TStep p L g nB n ⟨.pwend .first, v, kk, acc⟩ := by
  intro d' pc kd C hev hpc hub hn hnB hd hd'
  have h0 : (∃ f, kd = .ub f) ↔ False := ⟨fun ⟨f, h⟩ => hub f h, False.elim⟩
  simp only at hpc hd hd' ⊢
  subst hpc
  simp only [Softmax.Control.Ev] at hev
  obtain ⟨ok, rfl⟩ := hev
  cases ok <;> tstep_core2

theorem tc_pwend_bias (v : Softmax.Control.V) (kk : Fin 4) (acc : List Value) :
    TStep p L g nB n ⟨.pwend .bias, v, kk, acc⟩ := by
  intro d' pc kd C hev hpc hub hn hnB hd hd'
  have h0 : (∃ f, kd = .ub f) ↔ False := ⟨fun ⟨f, h⟩ => hub f h, False.elim⟩
  simp only at hpc hd hd' ⊢
  subst hpc
  simp only [Softmax.Control.Ev] at hev
  obtain ⟨ok, rfl⟩ := hev
  cases ok <;> tstep_core2

theorem tc_pwend_plain (v : Softmax.Control.V) (kk : Fin 4) (acc : List Value) :
    TStep p L g nB n ⟨.pwend .plain, v, kk, acc⟩ := by
  intro d' pc kd C hev hpc hub hn hnB hd hd'
  have h0 : (∃ f, kd = .ub f) ↔ False := ⟨fun ⟨f, h⟩ => hub f h, False.elim⟩
  simp only at hpc hd hd' ⊢
  subst hpc
  simp only [Softmax.Control.Ev] at hev
  obtain ⟨ok, rfl⟩ := hev
  cases ok <;> tstep_core2

theorem tc_fin0 (v : Softmax.Control.V) (kk : Fin 4) (acc : List Value) :
    TStep p L g nB n ⟨.fin 0, v, kk, acc⟩ := by
  tstep_tac

theorem tc_fin1 (v : Softmax.Control.V) (kk : Fin 4) (acc : List Value) :
    TStep p L g nB n ⟨.fin 1, v, kk, acc⟩ := by
  tstep_tac

/-- **One step of the collective count**, from every softmax state. -/
theorem tstep (d : Softmax.Control.D) : TStep p L g nB n d := by
  rcases d with ⟨site, v, kk, acc⟩
  cases site with
  | setmax => exact tc_setmax v kk acc
  | bar1 => exact tc_bar1 v kk acc
  | word sk => exact tc_word sk v kk acc
  | down sk => exact tc_down sk v kk acc
  | up sk j => exact tc_up sk j v kk acc
  | total sk => exact tc_total sk v kk acc
  | vote l => exact tc_vote l v kk acc
  | pre l => exact tc_pre l v kk acc
  | tiles l => exact tc_tiles l v kk acc
  | q0 => exact tc_q0 v kk acc
  | q1 => exact tc_q1 v kk acc
  | uk => exact tc_uk v kk acc
  | wq => exact tc_wq v kk acc
  | ws r => exact tc_ws r v kk acc
  | sld r c => exact tc_sld r c v kk acc
  | sldw c => exact tc_sldw c v kk acc
  | wb b => exact tc_wb b v kk acc
  | bld b c => exact tc_bld b c v kk acc
  | fence b => exact tc_fence b v kk acc
  | bsync b => exact tc_bsync b v kk acc
  | barr b => exact tc_barr b v kk acc
  | stat b => exact tc_stat b v kk acc
  | narr r => exact tc_narr r v kk acc
  | pst r q =>
    cases r <;> fin_cases q
    · exact tc_pst_first0 v kk acc
    · exact tc_pst_first1 v kk acc
    · exact tc_pst_first2 v kk acc
    · exact tc_pst_first3 v kk acc
    · exact tc_pst_bias0 v kk acc
    · exact tc_pst_bias1 v kk acc
    · exact tc_pst_bias2 v kk acc
    · exact tc_pst_bias3 v kk acc
    · exact tc_pst_plain0 v kk acc
    · exact tc_pst_plain1 v kk acc
    · exact tc_pst_plain2 v kk acc
    · exact tc_pst_plain3 v kk acc
  | pwst r q => exact tc_pwst r q v kk acc
  | parr r => exact tc_parr r v kk acc
  | pws r => exact tc_pws r v kk acc
  | pel r => exact tc_pel r v kk acc
  | parr2 r => exact tc_parr2 r v kk acc
  | pwend r =>
    cases r
    · exact tc_pwend_first v kk acc
    · exact tc_pwend_bias v kk acc
    · exact tc_pwend_plain v kk acc
  | fin q =>
    fin_cases q
    · exact tc_fin0 v kk acc
    · exact tc_fin1 v kk acc
  | finarr => exact tc_finarr v kk acc
  | wend l => exact tc_wend l v kk acc
  | barEnd l => exact tc_barEnd l v kk acc
  | exit l => exact tc_exit l v kk acc

end Step

/-! ## The count along the trace -/

section Inv
open TraceSoft TraceScan TraceSched
variable {p : Params} {L : Launch} {m : Mem0} {X : Execution} {S : CollSched L} {g : Nat}

/-- **The collective-count invariant** at a softmax state before an event. -/
@[expose] def STInv (p : Params) (L : Launch) (X : Execution) (g : Nat) (d : Softmax.Control.D)
    (k : Nat) : Prop :=
  k < (X.tr g).length →
    ((X.tr g).take k).countP isTcColl =
      tcAt (nBOf p L g) (nOf p L g) d.site d.k (ctOf L X g k).C

theorem stinv (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (hI : InputWords p X) (hU : UsedKWords p X) (hS : SoftSched p L S)
    (hrb : ∀ k, RecvBefore L X S g k) (hg : g < L.threads)
    (hr : Role.ofWarp (Thread.warp L g) = .softmax) :
    ∀ k (d : Softmax.Control.D), k ≤ (X.tr g).length →
      Frame.stateAt (Thread.ctl p L) X g k = some (some (.inr ⟨.softmax, d⟩)) →
      STInv p L X g d k := by
  have hw := soft_warp hr
  refine Thread.lift (R := Thread.roleCtl p L) (i := .softmax) (fun d k => STInv p L X g d k)
    ?_ ?_
  · intro k s e hσ he h1 hk1
    have hz := zero_entry hp hX hw hσ he
    have hC : (ctOf L X g (k + 1)).C = 0 := hz.2.1
    rw [hC]
    change _ = tcAt _ _ Softmax.Site.setmax 0 0
    simp only [tcAt, rk, lateS, finB, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
    apply Thread.countP_zero
    intro j hj f hf
    obtain ⟨sj, hsj⟩ := Thread.inl_le (R := Thread.roleCtl p L) hσ (show j ≤ k by omega)
    have hub := Thread.not_last hX hf (by omega)
    rcases start_kinds hp hX hf hub hsj with ⟨_, _, _, _, _, _, h⟩ | ⟨_, _, _, h⟩ |
      ⟨_, _, h⟩ | h | h <;> obtain ⟨pc, kd⟩ := f <;> simp only at h <;> subst h <;> rfl
  · intro k d e d' hσ hP he hn hk1
    change Softmax.Control.succ p L g d e = some (some d') at hn
    have hk : k < (X.tr g).length := (List.getElem?_eq_some_iff.mp he).1
    have hub := Thread.not_last hX he hk1
    have hb := hP hk
    have hσ' : Frame.stateAt (Thread.ctl p L) X g (k + 1) =
        some (some (.inr ⟨.softmax, d'⟩)) := by
      rw [Thread.step_role (R := Thread.roleCtl p L) hσ he]
      change (Softmax.Control.succ p L g d e).map _ = _
      rw [hn]; rfl
    have hC : (ctOf L X g (k + 1)).C =
        (ctOf L X g k).C + b2n (okPoll (Softmax.bl L g 192) e) := by
      rw [ctOf_succ he]; rfl
    obtain ⟨t0, ins, o, hat, hinv, hc, hf⟩ := Thread.fires hp hX he hub hσ
    have hev := Softmax.Control.shape hp hg hat hinv.1 hc hf
    have hpc := PTX.Proof.fires_event_pc hf
    have hrf := rf_at hp hX hI hU hS hrb hg hr hk hσ
    have hrf' := rf_at hp hX hI hU hS hrb hg hr hk1 hσ'
    obtain ⟨pc, kd⟩ := e
    rw [hC] at hrf' ⊢
    have h1 := tstep d d' pc kd (ctOf L X g k).C hev hpc hub hn nB_le hrf hrf'
    rw [Thread.countP_succ he, h1, hb]
    rfl

end Inv

/-! ## The closed form -/

section Closed
open TraceSoft TraceScan TraceSched
variable {p : Params} {L : Launch} {m : Mem0} {X : Execution}

/-- The collectives of a first or Bias round of kind `r`, warp `w`, by their index `o`. -/
@[expose] def entR (r : Softmax.Rd) (w : Nat) : Nat → Nat × TcKind
  | 0 => ((Softmax.Site.sld r 0).pc, .ld (tcA w (sColC 0)) [] .s32x32b)
  | 1 => ((Softmax.Site.sld r 1).pc, .ld (tcA w (sColC 1)) [] .s32x32b)
  | 2 => ((Softmax.Site.sld r 2).pc, .ld (tcA w (sColC 2)) [] .s32x32b)
  | 3 => ((Softmax.Site.sld r 3).pc, .ld (tcA w (sColC 3)) [] .s32x32b)
  | 4 => ((Softmax.Site.pst r 0).pc, .waitLd)
  | 5 => ((Softmax.Site.pst r 0).pc, .st (tcA w (pColC 0)) [] .s32x32b)
  | 6 => ((Softmax.Site.pst r 1).pc, .st (tcA w (pColC 1)) [] .s32x32b)
  | 7 => ((Softmax.Site.pst r 2).pc, .st (tcA w (pColC 2)) [] .s32x32b)
  | 8 => ((Softmax.Site.pwst r 0).pc, .waitSt)
  | 9 => ((Softmax.Site.pst r 3).pc, .st (tcA w (pColC 3)) [] .s32x32b)
  | _ => ((Softmax.Site.pwst r 1).pc, .waitSt)

/-- The collectives of a plain round, warp `w`, by their index `o`. -/
@[expose] def entP (w : Nat) : Nat → Nat × TcKind
  | 0 => ((Softmax.Site.sld .plain 0).pc, .ld (tcA w (sColC 0)) [] .s32x32b)
  | 1 => ((Softmax.Site.sldw 0).pc, .waitLd)
  | 2 => ((Softmax.Site.sld .plain 1).pc, .ld (tcA w (sColC 1)) [] .s32x32b)
  | 3 => ((Softmax.Site.sldw 1).pc, .waitLd)
  | 4 => ((Softmax.Site.sld .plain 2).pc, .ld (tcA w (sColC 2)) [] .s32x32b)
  | 5 => ((Softmax.Site.sldw 2).pc, .waitLd)
  | 6 => ((Softmax.Site.sld .plain 3).pc, .ld (tcA w (sColC 3)) [] .s32x32b)
  | 7 => ((Softmax.Site.sldw 3).pc, .waitLd)
  | 8 => ((Softmax.Site.pst .plain 0).pc, .st (tcA w (pColC 0)) [] .s32x32b)
  | 9 => ((Softmax.Site.pst .plain 1).pc, .st (tcA w (pColC 1)) [] .s32x32b)
  | 10 => ((Softmax.Site.pst .plain 2).pc, .st (tcA w (pColC 2)) [] .s32x32b)
  | 11 => ((Softmax.Site.pwst .plain 0).pc, .waitSt)
  | 12 => ((Softmax.Site.pst .plain 3).pc, .st (tcA w (pColC 3)) [] .s32x32b)
  | _ => ((Softmax.Site.pwst .plain 1).pc, .waitSt)

/-- The Bias rounds of softmax warp `w` of CTA `c`. -/
@[expose] def nBW (p : Params) (L : Launch) (c w : Nat) : Nat :=
  match Thread.tileMap p L c with
  | some t => biasRounds p L (c * L.block + 32 * w) t
  | none => 0

/-- **The softmax collectives in closed form**: the `x`-th of warp `w` of CTA `c`. -/
@[expose] def softTcP (p : Params) (L : Launch) (c w x : Nat) : Nat × TcKind :=
  if x < 11 * (nBW p L c w + 1) then
    entR (if x / 11 = 0 then .first else .bias) w (x % 11)
  else entP w ((x - 11 * (nBW p L c w + 1)) % 14)

/-- The number of softmax collectives of warp `w` of CTA `c`. -/
@[expose] def softTcN (p : Params) (L : Launch) (c w : Nat) : Nat :=
  match Thread.tileMap p L c with
  | some t => tbase (nBW p L c w) t.n
  | none => 0

theorem softTcP_round {c w nB u o : Nat} {r : Softmax.Rd} (hnB : nBW p L c w = nB)
    (hu : u ≤ nB) (hr : r = .first ↔ u = 0) (hr' : r ≠ .plain) (ho : o < 11) :
    softTcP p L c w (tbase nB u + o) = entR r w o := by
  have h1 : tbase nB u = 11 * u := by simp only [tbase]; split_ifs <;> omega
  have h2 : (11 * u + o) / 11 = u := by omega
  have h3 : (11 * u + o) % 11 = o := by omega
  have h4 : (if u = 0 then Softmax.Rd.first else .bias) = r := by
    cases r <;> simp_all
  simp only [softTcP, hnB, h1, h2, h3, h4, show 11 * u + o < 11 * (nB + 1) by omega,
    ↓reduceIte]

theorem softTcP_plain {c w nB u o : Nat} (hnB : nBW p L c w = nB) (hu : nB < u) (ho : o < 14) :
    softTcP p L c w (tbase nB u + o) = entP w o := by
  have h1 : tbase nB u = 11 * (nB + 1) + 14 * (u - nB - 1) := by
    simp only [tbase]; split_ifs <;> omega
  have h3 : (11 * (nB + 1) + 14 * (u - nB - 1) + o - 11 * (nB + 1)) % 14 = o := by omega
  simp only [softTcP, hnB, h1, h3, show ¬ (11 * (nB + 1) + 14 * (u - nB - 1) + o <
    11 * (nB + 1)) by omega, ↓reduceIte]

theorem tbase_lt {nB u n o : Nat} (hu : u < n)
    (ho : (u ≤ nB ∧ o < 11) ∨ (nB < u ∧ o < 14)) : tbase nB u + o < tbase nB n := by
  simp only [tbase]; split_ifs <;> omega

theorem nBW_eq (hp : Pre p L m) (g : Nat) :
    nBW p L (Iface.cta L g) (Thread.warp L g) = nBOf p L g := by
  simp only [nBW, nBOf, Iface.cta]
  cases ht : Thread.tileMap p L (g / L.block) with
  | some t => exact rep_bias hp g t
  | none => rfl

theorem softTcN_eq (hp : Pre p L m) (g : Nat) :
    softTcN p L (Iface.cta L g) (Thread.warp L g) = tbase (nBOf p L g) (nOf p L g) := by
  have h := nBW_eq hp g
  simp only [softTcN, nOf, Iface.cta] at h ⊢
  cases ht : Thread.tileMap p L (g / L.block) with
  | some t => rw [h]
  | none => simp [tbase]

end Closed

/-! ## The softmax lanes' collectives -/

section Role
open TraceSoft TraceScan TraceSched
variable {p : Params} {L : Launch} {m : Mem0} {X : Execution} {S : CollSched L}

private theorem fin_round {c w nB n C o pc : Nat} {r : Softmax.Rd} {st : TcKind}
    (hnB : nBW p L c w = nB) (h2 : C - 1 < n) (hf : r = .first ↔ C - 1 = 0)
    (hb : r = .bias ↔ 1 ≤ C - 1 ∧ C - 1 ≤ nB) (hr : r ≠ .plain) (ho : o < 11)
    (he : (pc, st) = entR r w o) :
    (pc, st) = softTcP p L c w (tbase nB (C - 1) + o) ∧ tbase nB (C - 1) + o < tbase nB n := by
  have hu : C - 1 ≤ nB := by cases r <;> simp_all
  rw [softTcP_round hnB hu hf hr ho]
  exact ⟨he, tbase_lt h2 (.inl ⟨hu, ho⟩)⟩

private theorem fin_plain {c w nB n C o pc : Nat} {st : TcKind}
    (hnB : nBW p L c w = nB) (h2 : C - 1 < n) (hu : nB < C - 1) (ho : o < 14)
    (he : (pc, st) = entP w o) :
    (pc, st) = softTcP p L c w (tbase nB (C - 1) + o) ∧ tbase nB (C - 1) + o < tbase nB n := by
  rw [softTcP_plain hnB hu ho]
  exact ⟨he, tbase_lt h2 (.inr ⟨hu, ho⟩)⟩

/-- **A softmax lane's collective at a softmax state** is the closed form's at its count. -/
theorem tc_at (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (hI : InputWords p X) (hU : UsedKWords p X) (hS : SoftSched p L S)
    (hrb : ∀ k, RecvBefore L X S g k) (hg : g < L.threads)
    (hr : Role.ofWarp (Thread.warp L g) = .softmax) {k pc : Nat} {kd : TcKind}
    {d : Softmax.Control.D} (he : X.get (g, k) = some ⟨pc, .tc kd⟩)
    (htc : isTcColl ⟨pc, .tc kd⟩ = true)
    (hσ : Frame.stateAt (Thread.ctl p L) X g k = some (some (.inr ⟨.softmax, d⟩))) :
    (pc, tcStatic kd) = softTcP p L (Iface.cta L g) (Thread.warp L g)
        (tcAt (nBOf p L g) (nOf p L g) d.site d.k (ctOf L X g k).C) ∧
      tcAt (nBOf p L g) (nOf p L g) d.site d.k (ctOf L X g k).C <
        tbase (nBOf p L g) (nOf p L g) := by
  have hw := soft_warp hr
  have hk : k < (X.tr g).length := (List.getElem?_eq_some_iff.mp he).1
  have hue : ∀ f, Kind.tc kd ≠ .ub f := fun f h => by cases h
  obtain ⟨t0, ins, o, hat, hinv, hc, hf⟩ := Thread.fires hp hX he hue hσ
  have hev := Softmax.Control.shape hp hg hat hinv.1 hc hf
  have hpc := PTX.Proof.fires_event_pc hf
  have hrf := rf_at hp hX hI hU hS hrb hg hr hk hσ
  have hnB := nBW_eq hp g
  generalize nBOf p L g = nB at hrf hnB ⊢
  generalize nOf p L g = n at hrf ⊢
  generalize (ctOf L X g k).C = C at hrf ⊢
  simp only at hpc
  subst hpc
  have hi := hinv.1
  rcases d with ⟨site, v, kk, acc⟩
  cases site
  all_goals try (simp [Softmax.Control.Ev, Softmax.rdOrUb] at hev; done)
  case sld r c =>
    obtain ⟨vals, hkd⟩ := ev_sld hp hw hat hi rfl hc hf hue
    simp only [Kind.tc.injEq] at hkd
    subst hkd
    obtain ⟨h1, h2, h3, h4, h5⟩ := hrf.1 r rfl
    cases r
    · exact fin_round hnB h2 h3 h4 (by simp) (by simp [toff]; omega)
        (by fin_cases c <;> rfl)
    · exact fin_round hnB h2 h3 h4 (by simp) (by simp [toff]; omega)
        (by fin_cases c <;> rfl)
    · exact fin_plain hnB h2 (h5.mp rfl) (by simp [toff]; omega) (by fin_cases c <;> rfl)
  case sldw c =>
    simp only [Softmax.Control.Inv, Softmax.Site.first, Softmax.Control.midOk,
      Bool.false_eq_true, and_false, false_or] at hi
    simp only [Softmax.Control.Ev, hi.1] at hev
    obtain ⟨h1, h2, h3, h4, h5⟩ := hrf.1 .plain rfl
    rcases hev with h | ⟨f, h⟩
    · simp only [Kind.tc.injEq] at h
      subst h
      exact fin_plain hnB h2 (h5.mp rfl) (by simp [toff]; omega) (by fin_cases c <;> rfl)
    · cases h
  case pwst r j =>
    simp only [Softmax.Control.Ev] at hev
    obtain ⟨h1, h2, h3, h4, h5⟩ := hrf.1 r rfl
    rcases hev with h | ⟨f, h⟩
    · simp only [Kind.tc.injEq] at h
      subst h
      cases r
      · exact fin_round hnB h2 h3 h4 (by simp) (by simp [toff]; omega)
          (by fin_cases j <;> rfl)
      · exact fin_round hnB h2 h3 h4 (by simp) (by simp [toff]; omega)
          (by fin_cases j <;> rfl)
      · exact fin_plain hnB h2 (h5.mp rfl) (by simp [toff]; omega) (by fin_cases j <;> rfl)
    · cases h
  case pst r q =>
    obtain ⟨h1, h2, h3, h4, h5⟩ := hrf.1 r rfl
    rcases ev_pst hp hw hat rfl hc hf hue with ⟨hd, hk0, hkd⟩ | ⟨hd, vals, hkd⟩
    · simp only [Kind.tc.injEq] at hkd
      subst hkd
      simp only at hk0
      subst hk0
      cases r <;> fin_cases q <;> simp [Softmax.Site.delayed] at hd
      · exact fin_round hnB h2 h3 h4 (by simp) (by simp [toff]) rfl
      · exact fin_round hnB h2 h3 h4 (by simp) (by simp [toff]) rfl
    · simp only [Kind.tc.injEq] at hkd
      subst hkd
      simp only at hd
      cases r
      · fin_cases q
        · have hk1 : kk.val ≠ 0 := by
            simp [Softmax.Site.delayed] at hd; exact fun h => hd (Fin.ext h)
          exact fin_round hnB h2 h3 h4 (by simp) (by simp [toff, hk1]) (by simp [toff, hk1]; rfl)
        all_goals exact fin_round hnB h2 h3 h4 (by simp) (by simp [toff]) (by simp [toff]; rfl)
      · fin_cases q
        · have hk1 : kk.val ≠ 0 := by
            simp [Softmax.Site.delayed] at hd; exact fun h => hd (Fin.ext h)
          exact fin_round hnB h2 h3 h4 (by simp) (by simp [toff, hk1]) (by simp [toff, hk1]; rfl)
        all_goals exact fin_round hnB h2 h3 h4 (by simp) (by simp [toff]) (by simp [toff]; rfl)
      · fin_cases q <;>
          exact fin_plain hnB h2 (h5.mp rfl) (by simp [toff]) (by simp [toff]; rfl)

/-- **The softmax lanes' warp-collective `tcgen05` events in closed form.** -/
theorem tcRole_soft (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (htr : V5.Frame.Tracked (Thread.ctl p L) X) (hS : SoftSched p L S)
    (hrb : ∀ g < L.threads, ∀ k, RecvBefore L X S g k) :
    TcRole p L X .softmax (softTcP p L) (softTcN p L) := by
  have hI := Local.inputWords hp hX
  have hU := Local.usedKWords' hp hX
  refine ⟨fun {g k pc kd} hg hr he htc => ?_, fun {g k pc} hg hr he => ?_⟩
  · have hue : ∀ f, Kind.tc kd ≠ .ub f := fun f h => by cases h
    have hk : k < (X.tr g).length := (List.getElem?_eq_some_iff.mp he).1
    rcases Thread.role_at hp hX htr he hue hr with ⟨s, hσ⟩ | ⟨d, hσ⟩
    · exfalso
      rcases start_kinds hp hX he hue hσ with ⟨_, _, _, _, _, _, h⟩ | ⟨_, _, _, h⟩ |
        ⟨_, _, h⟩ | h | h <;> cases h
    · rw [stinv hp hX hI hU hS (hrb g hg) hg hr k d hk.le hσ hk, softTcN_eq hp g]
      exact tc_at hp hX hI hU hS (hrb g hg) hg hr he htc hσ
  · have hue : ∀ f, Kind.exit ≠ .ub f := fun f h => by cases h
    have hk : k < (X.tr g).length := (List.getElem?_eq_some_iff.mp he).1
    rcases Thread.role_at hp hX htr he hue hr with ⟨s, hσ⟩ | ⟨d, hσ⟩
    · exfalso
      rcases start_kinds hp hX he hue hσ with ⟨_, _, _, _, _, _, h⟩ | ⟨_, _, _, h⟩ |
        ⟨_, _, h⟩ | h | h <;> cases h
    · have hc := stinv hp hX hI hU hS (hrb g hg) hg hr k d hk.le hσ hk
      have hle : ((X.tr g).take k).countP isTcColl ≤ (X.tr g).countP isTcColl :=
        (List.take_sublist _ _).countP_le
      rw [softTcN_eq hp g]
      refine le_trans (le_of_eq ?_) (hc ▸ hle)
      obtain ⟨t0, ins, o, hat, hinv, hcd, hf⟩ := Thread.fires hp hX he hue hσ
      have hev := Softmax.Control.shape hp hg hat hinv.1 hcd hf
      rcases d with ⟨site, v, kk, acc⟩
      cases site
      all_goals try (simp [Softmax.Control.Ev, Softmax.rdOrUb, Softmax.tcLdOrUb] at hev; done)
      case exit l =>
        cases l
        · have hT := notile_at hp hX hI hS hg hr hk hσ (hrb g hg k) rfl
          simp [tcAt, nOf, nBOf, hT, rk, lateS, finB, tbase]
        · simp [tcAt, rk, lateS, finB]

end Role
end
end PTX.Kernels.TmlFa4Fwd.Proof.CollPins

namespace PTX.Kernels.TmlFa4Fwd.Proof.CollPins
open PTX PTX.V5 PTX.V5.Core PTX.Kernels.TmlFa4Fwd.Proof.Thread
open PTX.Kernels.TmlFa4Fwd.Proof.TraceScan PTX.Kernels.TmlFa4Fwd.Proof.TraceSched

variable {p : Params} {L : Launch} {m : Mem0} {X : Execution}

/-- **The warp-collective `tcgen05` events in closed form** (`LocalUb.Aligned.TcSched`, stated
unfolded), from the collective schedule `S` of the softmax and correction lanes. -/
theorem tcSched_all (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (ht : Iface.ThreadFacts L X) (htr : Frame.Tracked (ctl p L) X) (hub : ¬ HasUb X)
    (hq : Protocol.TmemProto L X) {S : CollSched L} {pr : Nat → Nat → Bool}
    (hSs : TraceSoft.SoftSched p L S)
    (hSc : Follows L S .correction (Corr.corrColl p L pr) (Corr.corrTotal p L))
    (hrb : ∀ g < L.threads, ∀ k, RecvBefore L X S g k) :
    ∃ (P : Nat → Nat → Nat → Nat × TcKind) (N : Nat → Nat → Nat),
      (∀ {g k pc kd}, g < L.threads → X.get (g, k) = some ⟨pc, .tc kd⟩ →
        isTcColl ⟨pc, .tc kd⟩ = true →
        (pc, tcStatic kd) = P (Iface.cta L g) (warp L g) (((X.tr g).take k).countP isTcColl) ∧
        ((X.tr g).take k).countP isTcColl < N (Iface.cta L g) (warp L g)) ∧
      ∀ {g k pc}, g < L.threads → X.get (g, k) = some ⟨pc, .exit⟩ →
        N (Iface.cta L g) (warp L g) ≤ (X.tr g).countP isTcColl :=
  tcSched hp hX ht htr hub hq ⟨_, _, tcRole_soft hp hX htr hSs hrb⟩
    ⟨_, _, tcRole_corr hp hX htr hub (Local.inputWords hp hX) (Local.usedKWords hp hX) hSc hrb⟩

end PTX.Kernels.TmlFa4Fwd.Proof.CollPins

namespace PTX.Kernels.TmlFa4Fwd.Proof.CollPins
open PTX PTX.V5 PTX.V5.Progress PTX.Kernels.TmlFa4Fwd.Proof.Thread
open PTX.Kernels.TmlFa4Fwd.Proof.Arith32

noncomputable section

variable {p : Params} {L : Launch} {m : Mem0} {X : Execution}

/-! ## The MMA pipeline's collectives -/

/-- Whether pipeline collective `o` of the pre-loop part is a shuffle. -/
@[expose] def preL : List Bool := [true, true, false, false, true, false, false, false]
@[expose] def loopL : List Bool :=
  [true, true, true, false, true, false, false, true, true, false, false, false, false, false]
@[expose] def tailL : List Bool :=
  [false, false, true, true, true, false, true, true, false, false, false, false]

/-- Whether the MMA pipeline's collective `o` (with `nL` loop rounds) is a shuffle. -/
@[expose] def pipeB (nL o : Nat) : Bool :=
  if o < 8 then preL.getD o false
  else if o - 8 < 14 * nL then loopL.getD ((o - 8) % 14) false
  else tailL.getD (o - 8 - 14 * nL) false

/-- The MMA pipeline's warp-collective sites: shuffles (`true`) and elections (`false`). -/
@[expose] def collSite : Mma.Site → Option Bool
  | .sh _ => some true
  | .eq _ | .ep _ | .ce _ => some false
  | _ => none

theorem pipeB_pre {nL j : Nat} (hj : j < 8) : pipeB nL j = preL.getD j false := by
  simp [pipeB, hj]

theorem pipeB_loop {nL r j : Nat} (hr : r < nL) (hj : j < 14) :
    pipeB nL (8 + 14 * r + j) = loopL.getD j false := by
  unfold pipeB
  simp only [show ¬ 8 + 14 * r + j < 8 by omega, show 8 + 14 * r + j - 8 < 14 * nL by omega,
    show (8 + 14 * r + j - 8) % 14 = j by omega, ↓reduceIte]

theorem pipeB_tail {nL j : Nat} (hj : j < 12) :
    pipeB nL (8 + 14 * nL + j) = tailL.getD j false := by
  unfold pipeB
  simp only [show ¬ 8 + 14 * nL + j < 8 by omega, show ¬ 8 + 14 * nL + j - 8 < 14 * nL by omega,
    show 8 + 14 * nL + j - 8 - 14 * nL = j by omega, ↓reduceIte]

theorem pipe_idx {s : Mma.Site} {b : Bool} (hs : collSite s = some b) {r nL : Nat}
    (hpre : s.ord < 20 → r = 0) (hloop : 20 ≤ s.ord → s.ord < 60 → r < nL)
    (htail : 60 ≤ s.ord → r = nL) :
    Mma.shAt s.ord r + Mma.electAll s.ord r < 20 + 14 * nL ∧
      pipeB nL (Mma.shAt s.ord r + Mma.electAll s.ord r) = b := by
  cases s <;> simp only [collSite, reduceCtorEq, Option.some.injEq] at hs <;> subst hs
  case sh k =>
    fin_cases k
    · have h0 := hpre (by simp [Mma.Site.ord]); subst h0
      have hi : Mma.shAt 3 0 + Mma.electAll 3 0 = 0 := by decide
      change Mma.shAt 3 0 + Mma.electAll 3 0 < _ ∧
        pipeB _ (Mma.shAt 3 0 + Mma.electAll 3 0) = _
      rw [hi, pipeB_pre (by decide)]; exact ⟨by omega, rfl⟩
    · have h0 := hpre (by simp [Mma.Site.ord]); subst h0
      have hi : Mma.shAt 4 0 + Mma.electAll 4 0 = 1 := by decide
      change Mma.shAt 4 0 + Mma.electAll 4 0 < _ ∧
        pipeB _ (Mma.shAt 4 0 + Mma.electAll 4 0) = _
      rw [hi, pipeB_pre (by decide)]; exact ⟨by omega, rfl⟩
    · have h0 := hpre (by simp [Mma.Site.ord]); subst h0
      have hi : Mma.shAt 10 0 + Mma.electAll 10 0 = 4 := by decide
      change Mma.shAt 10 0 + Mma.electAll 10 0 < _ ∧
        pipeB _ (Mma.shAt 10 0 + Mma.electAll 10 0) = _
      rw [hi, pipeB_pre (by decide)]; exact ⟨by omega, rfl⟩
    · have hl := hloop (by simp [Mma.Site.ord]) (by simp [Mma.Site.ord])
      have hi : Mma.shAt 22 r + Mma.electAll 22 r = 8 + 14 * r + 0 := by
        simp [Mma.shAt, Mma.electAll, Mma.pq]; omega
      change Mma.shAt 22 r + Mma.electAll 22 r < _ ∧
        pipeB _ (Mma.shAt 22 r + Mma.electAll 22 r) = _
      rw [hi, pipeB_loop hl (by decide)]; exact ⟨by omega, rfl⟩
    · have hl := hloop (by simp [Mma.Site.ord]) (by simp [Mma.Site.ord])
      have hi : Mma.shAt 23 r + Mma.electAll 23 r = 8 + 14 * r + 1 := by
        simp [Mma.shAt, Mma.electAll, Mma.pq]; omega
      change Mma.shAt 23 r + Mma.electAll 23 r < _ ∧
        pipeB _ (Mma.shAt 23 r + Mma.electAll 23 r) = _
      rw [hi, pipeB_loop hl (by decide)]; exact ⟨by omega, rfl⟩
    · have hl := hloop (by simp [Mma.Site.ord]) (by simp [Mma.Site.ord])
      have hi : Mma.shAt 24 r + Mma.electAll 24 r = 8 + 14 * r + 2 := by
        simp [Mma.shAt, Mma.electAll, Mma.pq]; omega
      change Mma.shAt 24 r + Mma.electAll 24 r < _ ∧
        pipeB _ (Mma.shAt 24 r + Mma.electAll 24 r) = _
      rw [hi, pipeB_loop hl (by decide)]; exact ⟨by omega, rfl⟩
    · have hl := hloop (by simp [Mma.Site.ord]) (by simp [Mma.Site.ord])
      have hi : Mma.shAt 30 r + Mma.electAll 30 r = 8 + 14 * r + 4 := by
        simp [Mma.shAt, Mma.electAll, Mma.pq]; omega
      change Mma.shAt 30 r + Mma.electAll 30 r < _ ∧
        pipeB _ (Mma.shAt 30 r + Mma.electAll 30 r) = _
      rw [hi, pipeB_loop hl (by decide)]; exact ⟨by omega, rfl⟩
    · have hl := hloop (by simp [Mma.Site.ord]) (by simp [Mma.Site.ord])
      have hi : Mma.shAt 36 r + Mma.electAll 36 r = 8 + 14 * r + 7 := by
        simp [Mma.shAt, Mma.electAll, Mma.pq]; omega
      change Mma.shAt 36 r + Mma.electAll 36 r < _ ∧
        pipeB _ (Mma.shAt 36 r + Mma.electAll 36 r) = _
      rw [hi, pipeB_loop hl (by decide)]; exact ⟨by omega, rfl⟩
    · have hl := hloop (by simp [Mma.Site.ord]) (by simp [Mma.Site.ord])
      have hi : Mma.shAt 37 r + Mma.electAll 37 r = 8 + 14 * r + 8 := by
        simp [Mma.shAt, Mma.electAll, Mma.pq]; omega
      change Mma.shAt 37 r + Mma.electAll 37 r < _ ∧
        pipeB _ (Mma.shAt 37 r + Mma.electAll 37 r) = _
      rw [hi, pipeB_loop hl (by decide)]; exact ⟨by omega, rfl⟩
    · have h1 := htail (by simp [Mma.Site.ord]); subst h1
      have hi : Mma.shAt 66 r + Mma.electAll 66 r = 8 + 14 * r + 2 := by
        simp [Mma.shAt, Mma.electAll, Mma.pq]; omega
      change Mma.shAt 66 r + Mma.electAll 66 r < _ ∧
        pipeB _ (Mma.shAt 66 r + Mma.electAll 66 r) = _
      rw [hi, pipeB_tail (by decide)]; exact ⟨by omega, rfl⟩
    · have h1 := htail (by simp [Mma.Site.ord]); subst h1
      have hi : Mma.shAt 67 r + Mma.electAll 67 r = 8 + 14 * r + 3 := by
        simp [Mma.shAt, Mma.electAll, Mma.pq]; omega
      change Mma.shAt 67 r + Mma.electAll 67 r < _ ∧
        pipeB _ (Mma.shAt 67 r + Mma.electAll 67 r) = _
      rw [hi, pipeB_tail (by decide)]; exact ⟨by omega, rfl⟩
    · have h1 := htail (by simp [Mma.Site.ord]); subst h1
      have hi : Mma.shAt 68 r + Mma.electAll 68 r = 8 + 14 * r + 4 := by
        simp [Mma.shAt, Mma.electAll, Mma.pq]; omega
      change Mma.shAt 68 r + Mma.electAll 68 r < _ ∧
        pipeB _ (Mma.shAt 68 r + Mma.electAll 68 r) = _
      rw [hi, pipeB_tail (by decide)]; exact ⟨by omega, rfl⟩
    · have h1 := htail (by simp [Mma.Site.ord]); subst h1
      have hi : Mma.shAt 74 r + Mma.electAll 74 r = 8 + 14 * r + 6 := by
        simp [Mma.shAt, Mma.electAll, Mma.pq]; omega
      change Mma.shAt 74 r + Mma.electAll 74 r < _ ∧
        pipeB _ (Mma.shAt 74 r + Mma.electAll 74 r) = _
      rw [hi, pipeB_tail (by decide)]; exact ⟨by omega, rfl⟩
    · have h1 := htail (by simp [Mma.Site.ord]); subst h1
      have hi : Mma.shAt 75 r + Mma.electAll 75 r = 8 + 14 * r + 7 := by
        simp [Mma.shAt, Mma.electAll, Mma.pq]; omega
      change Mma.shAt 75 r + Mma.electAll 75 r < _ ∧
        pipeB _ (Mma.shAt 75 r + Mma.electAll 75 r) = _
      rw [hi, pipeB_tail (by decide)]; exact ⟨by omega, rfl⟩
  case eq k =>
    fin_cases k
    · have h0 := hpre (by simp [Mma.Site.ord]); subst h0
      have hi : Mma.shAt 5 0 + Mma.electAll 5 0 = 2 := by decide
      change Mma.shAt 5 0 + Mma.electAll 5 0 < _ ∧
        pipeB _ (Mma.shAt 5 0 + Mma.electAll 5 0) = _
      rw [hi, pipeB_pre (by decide)]; exact ⟨by omega, rfl⟩
    · have h0 := hpre (by simp [Mma.Site.ord]); subst h0
      have hi : Mma.shAt 11 0 + Mma.electAll 11 0 = 5 := by decide
      change Mma.shAt 11 0 + Mma.electAll 11 0 < _ ∧
        pipeB _ (Mma.shAt 11 0 + Mma.electAll 11 0) = _
      rw [hi, pipeB_pre (by decide)]; exact ⟨by omega, rfl⟩
    · have hl := hloop (by simp [Mma.Site.ord]) (by simp [Mma.Site.ord])
      have hi : Mma.shAt 31 r + Mma.electAll 31 r = 8 + 14 * r + 5 := by
        simp [Mma.shAt, Mma.electAll, Mma.pq]; omega
      change Mma.shAt 31 r + Mma.electAll 31 r < _ ∧
        pipeB _ (Mma.shAt 31 r + Mma.electAll 31 r) = _
      rw [hi, pipeB_loop hl (by decide)]; exact ⟨by omega, rfl⟩
    · have hl := hloop (by simp [Mma.Site.ord]) (by simp [Mma.Site.ord])
      have hi : Mma.shAt 44 r + Mma.electAll 44 r = 8 + 14 * r + 11 := by
        simp [Mma.shAt, Mma.electAll, Mma.pq]; omega
      change Mma.shAt 44 r + Mma.electAll 44 r < _ ∧
        pipeB _ (Mma.shAt 44 r + Mma.electAll 44 r) = _
      rw [hi, pipeB_loop hl (by decide)]; exact ⟨by omega, rfl⟩
  case ep k =>
    fin_cases k
    · have hl := hloop (by simp [Mma.Site.ord]) (by simp [Mma.Site.ord])
      have hi : Mma.shAt 25 r + Mma.electAll 25 r = 8 + 14 * r + 3 := by
        simp [Mma.shAt, Mma.electAll, Mma.pq]; omega
      change Mma.shAt 25 r + Mma.electAll 25 r < _ ∧
        pipeB _ (Mma.shAt 25 r + Mma.electAll 25 r) = _
      rw [hi, pipeB_loop hl (by decide)]; exact ⟨by omega, rfl⟩
    · have hl := hloop (by simp [Mma.Site.ord]) (by simp [Mma.Site.ord])
      have hi : Mma.shAt 38 r + Mma.electAll 38 r = 8 + 14 * r + 9 := by
        simp [Mma.shAt, Mma.electAll, Mma.pq]; omega
      change Mma.shAt 38 r + Mma.electAll 38 r < _ ∧
        pipeB _ (Mma.shAt 38 r + Mma.electAll 38 r) = _
      rw [hi, pipeB_loop hl (by decide)]; exact ⟨by omega, rfl⟩
    · have h1 := htail (by simp [Mma.Site.ord]); subst h1
      have hi : Mma.shAt 69 r + Mma.electAll 69 r = 8 + 14 * r + 5 := by
        simp [Mma.shAt, Mma.electAll, Mma.pq]; omega
      change Mma.shAt 69 r + Mma.electAll 69 r < _ ∧
        pipeB _ (Mma.shAt 69 r + Mma.electAll 69 r) = _
      rw [hi, pipeB_tail (by decide)]; exact ⟨by omega, rfl⟩
    · have h1 := htail (by simp [Mma.Site.ord]); subst h1
      have hi : Mma.shAt 76 r + Mma.electAll 76 r = 8 + 14 * r + 8 := by
        simp [Mma.shAt, Mma.electAll, Mma.pq]; omega
      change Mma.shAt 76 r + Mma.electAll 76 r < _ ∧
        pipeB _ (Mma.shAt 76 r + Mma.electAll 76 r) = _
      rw [hi, pipeB_tail (by decide)]; exact ⟨by omega, rfl⟩
  case ce k =>
    fin_cases k
    · have h0 := hpre (by simp [Mma.Site.ord]); subst h0
      have hi : Mma.shAt 7 0 + Mma.electAll 7 0 = 3 := by decide
      change Mma.shAt 7 0 + Mma.electAll 7 0 < _ ∧
        pipeB _ (Mma.shAt 7 0 + Mma.electAll 7 0) = _
      rw [hi, pipeB_pre (by decide)]; exact ⟨by omega, rfl⟩
    · have h0 := hpre (by simp [Mma.Site.ord]); subst h0
      have hi : Mma.shAt 13 0 + Mma.electAll 13 0 = 6 := by decide
      change Mma.shAt 13 0 + Mma.electAll 13 0 < _ ∧
        pipeB _ (Mma.shAt 13 0 + Mma.electAll 13 0) = _
      rw [hi, pipeB_pre (by decide)]; exact ⟨by omega, rfl⟩
    · have h0 := hpre (by simp [Mma.Site.ord]); subst h0
      have hi : Mma.shAt 15 0 + Mma.electAll 15 0 = 7 := by decide
      change Mma.shAt 15 0 + Mma.electAll 15 0 < _ ∧
        pipeB _ (Mma.shAt 15 0 + Mma.electAll 15 0) = _
      rw [hi, pipeB_pre (by decide)]; exact ⟨by omega, rfl⟩
    · have hl := hloop (by simp [Mma.Site.ord]) (by simp [Mma.Site.ord])
      have hi : Mma.shAt 33 r + Mma.electAll 33 r = 8 + 14 * r + 6 := by
        simp [Mma.shAt, Mma.electAll, Mma.pq]; omega
      change Mma.shAt 33 r + Mma.electAll 33 r < _ ∧
        pipeB _ (Mma.shAt 33 r + Mma.electAll 33 r) = _
      rw [hi, pipeB_loop hl (by decide)]; exact ⟨by omega, rfl⟩
    · have hl := hloop (by simp [Mma.Site.ord]) (by simp [Mma.Site.ord])
      have hi : Mma.shAt 42 r + Mma.electAll 42 r = 8 + 14 * r + 10 := by
        simp [Mma.shAt, Mma.electAll, Mma.pq]; omega
      change Mma.shAt 42 r + Mma.electAll 42 r < _ ∧
        pipeB _ (Mma.shAt 42 r + Mma.electAll 42 r) = _
      rw [hi, pipeB_loop hl (by decide)]; exact ⟨by omega, rfl⟩
    · have hl := hloop (by simp [Mma.Site.ord]) (by simp [Mma.Site.ord])
      have hi : Mma.shAt 46 r + Mma.electAll 46 r = 8 + 14 * r + 12 := by
        simp [Mma.shAt, Mma.electAll, Mma.pq]; omega
      change Mma.shAt 46 r + Mma.electAll 46 r < _ ∧
        pipeB _ (Mma.shAt 46 r + Mma.electAll 46 r) = _
      rw [hi, pipeB_loop hl (by decide)]; exact ⟨by omega, rfl⟩
    · have hl := hloop (by simp [Mma.Site.ord]) (by simp [Mma.Site.ord])
      have hi : Mma.shAt 48 r + Mma.electAll 48 r = 8 + 14 * r + 13 := by
        simp [Mma.shAt, Mma.electAll, Mma.pq]; omega
      change Mma.shAt 48 r + Mma.electAll 48 r < _ ∧
        pipeB _ (Mma.shAt 48 r + Mma.electAll 48 r) = _
      rw [hi, pipeB_loop hl (by decide)]; exact ⟨by omega, rfl⟩
    · have h1 := htail (by simp [Mma.Site.ord]); subst h1
      have hi : Mma.shAt 60 r + Mma.electAll 60 r = 8 + 14 * r + 0 := by
        simp [Mma.shAt, Mma.electAll, Mma.pq]; omega
      change Mma.shAt 60 r + Mma.electAll 60 r < _ ∧
        pipeB _ (Mma.shAt 60 r + Mma.electAll 60 r) = _
      rw [hi, pipeB_tail (by decide)]; exact ⟨by omega, rfl⟩
    · have h1 := htail (by simp [Mma.Site.ord]); subst h1
      have hi : Mma.shAt 62 r + Mma.electAll 62 r = 8 + 14 * r + 1 := by
        simp [Mma.shAt, Mma.electAll, Mma.pq]; omega
      change Mma.shAt 62 r + Mma.electAll 62 r < _ ∧
        pipeB _ (Mma.shAt 62 r + Mma.electAll 62 r) = _
      rw [hi, pipeB_tail (by decide)]; exact ⟨by omega, rfl⟩
    · have h1 := htail (by simp [Mma.Site.ord]); subst h1
      have hi : Mma.shAt 80 r + Mma.electAll 80 r = 8 + 14 * r + 9 := by
        simp [Mma.shAt, Mma.electAll, Mma.pq]; omega
      change Mma.shAt 80 r + Mma.electAll 80 r < _ ∧
        pipeB _ (Mma.shAt 80 r + Mma.electAll 80 r) = _
      rw [hi, pipeB_tail (by decide)]; exact ⟨by omega, rfl⟩
    · have h1 := htail (by simp [Mma.Site.ord]); subst h1
      have hi : Mma.shAt 82 r + Mma.electAll 82 r = 8 + 14 * r + 10 := by
        simp [Mma.shAt, Mma.electAll, Mma.pq]; omega
      change Mma.shAt 82 r + Mma.electAll 82 r < _ ∧
        pipeB _ (Mma.shAt 82 r + Mma.electAll 82 r) = _
      rw [hi, pipeB_tail (by decide)]; exact ⟨by omega, rfl⟩
    · have h1 := htail (by simp [Mma.Site.ord]); subst h1
      have hi : Mma.shAt 84 r + Mma.electAll 84 r = 8 + 14 * r + 11 := by
        simp [Mma.shAt, Mma.electAll, Mma.pq]; omega
      change Mma.shAt 84 r + Mma.electAll 84 r < _ ∧
        pipeB _ (Mma.shAt 84 r + Mma.electAll 84 r) = _
      rw [hi, pipeB_tail (by decide)]; exact ⟨by omega, rfl⟩


/-- The MMA pipeline's collective `o` with `nL` loop rounds. -/
@[expose] def pipeS (nL o : Nat) : CollShape :=
  if pipeB nL o then .shfl .idx 0 31 else .elect 4294967295

/-- **The MMA warp's static parts**: the startup's three shuffles and the Q broadcast, the
scheduler's first pass, the pipeline's broadcasts and elections, the second pass. -/
@[expose] def mmaF (p : Params) (L : Launch) (key : Nat × Nat) (n : Nat) : CollShape :=
  let c := key.1
  let PL := 20 + 14 * TraceScanMma.nLoopC p L c
  if n < 4 then .shfl .idx 0 31
  else if n - 4 < TraceScan.passLen p c false then scanShape p c false (n - 4)
  else if n - 4 - TraceScan.passLen p c false < PL then
    pipeS (TraceScanMma.nLoopC p L c) (n - 4 - TraceScan.passLen p c false)
  else scanShape p c true (n - 4 - TraceScan.passLen p c false - PL)

theorem mmaF_full (p : Params) (L : Launch) : FullF (mmaF p L) := by
  intro c n
  unfold mmaF
  dsimp only
  split_ifs
  · trivial
  · exact scanShape_full ..
  · unfold pipeS
    split_ifs
    · trivial
    · rfl
  · exact scanShape_full ..

theorem mmaF_lt4 (key : Nat × Nat) {n : Nat} (h : n < 4) : mmaF p L key n = .shfl .idx 0 31 := by
  simp [mmaF, h]

theorem mmaF_bcast (key : Nat × Nat) : mmaF p L key 3 = .shfl .idx 0 31 := mmaF_lt4 key (by omega)

theorem mmaF_first {key : Nat × Nat} {o : Nat} (ho : o < TraceScan.passLen p key.1 false) :
    mmaF p L key (4 + o) = scanShape p key.1 false o := by
  unfold mmaF
  simp only [show ¬ 4 + o < 4 by omega, show 4 + o - 4 = o by omega, ho, ↓reduceIte]

theorem mmaF_pipe {key : Nat × Nat} {o : Nat}
    (ho : o < 20 + 14 * TraceScanMma.nLoopC p L key.1) :
    mmaF p L key (4 + TraceScan.passLen p key.1 false + o) =
      pipeS (TraceScanMma.nLoopC p L key.1) o := by
  unfold mmaF
  simp only [show ¬ 4 + TraceScan.passLen p key.1 false + o < 4 by omega,
    show ¬ 4 + TraceScan.passLen p key.1 false + o - 4 < TraceScan.passLen p key.1 false by omega,
    show 4 + TraceScan.passLen p key.1 false + o - 4 - TraceScan.passLen p key.1 false = o by
      omega, ho, ↓reduceIte]

theorem mmaF_late {key : Nat × Nat} (o : Nat) :
    mmaF p L key (4 + TraceScan.passLen p key.1 false +
      (20 + 14 * TraceScanMma.nLoopC p L key.1) + o) = scanShape p key.1 true o := by
  unfold mmaF
  dsimp only
  generalize TraceScan.passLen p key.1 false = P
  generalize TraceScanMma.nLoopC p L key.1 = N
  simp only [show ¬ 4 + P + (20 + 14 * N) + o < 4 by omega,
    show ¬ 4 + P + (20 + 14 * N) + o - 4 < P by omega,
    show ¬ 4 + P + (20 + 14 * N) + o - 4 - P < 20 + 14 * N by omega,
    show 4 + P + (20 + 14 * N) + o - 4 - P - (20 + 14 * N) = o by omega, ↓reduceIte]

/-! ## Counting the warp collectives -/

/-- A full-mask election. -/
@[expose] def isElF (e : Event) : Bool :=
  match e.kind with
  | .elect m _ _ => m == 2 ^ 32 - 1
  | _ => false

/-- An event that is no warp barrier and, if an election, a full-mask one. -/
@[expose] def okM (e : Event) : Bool :=
  match e.kind with
  | .elect m _ _ => m == 2 ^ 32 - 1
  | .warpBar .. => false
  | _ => true

theorem counts_okM {l : List Event} (h : ∀ e ∈ l, okM e = true) :
    l.countP isWarpColl =
      l.countP Execution.isShfl + l.countP TraceScan.isVoteE + l.countP isElF := by
  induction l with
  | nil => simp
  | cons e l ih =>
    have h1 := ih fun x hx => h x (List.mem_cons_of_mem _ hx)
    have he := h e (List.mem_cons_self ..)
    simp only [List.countP_cons, h1]
    obtain ⟨pc, k⟩ := e
    cases k <;> simp_all [okM, isWarpColl, Execution.isShfl, TraceScan.isVoteE, isElF] <;>
      omega

theorem countP_elF (g : Nat) (l : List Event) :
    l.countP isElF = l.countP (Mma.cls L g .won) + l.countP (Mma.cls L g .lost) := by
  induction l with
  | nil => simp
  | cons e l ih =>
    simp only [List.countP_cons, ih]
    obtain ⟨pc, k⟩ := e
    cases k <;> simp [isElF, Mma.cls]
    rename_i m _ ld
    by_cases hm : m = 2 ^ 32 - 1 <;> by_cases hl : ld = laneOf L g <;> simp [hm, hl] <;> omega

/-! ## The startup of a warp other than warp 0 -/

/-- An event at a startup state of a warp other than warp 0 is a shuffle, the barrier fence or
the barrier. -/
theorem start_kind0 (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (hub : ¬ HasUb X) {g k : Nat} (hg : g < L.threads) (hw0 : warp L g ≠ 0) {s : Startup.D}
    {e : Event} (hσ : Frame.stateAt (ctl p L) X g k = some (some (.inl s)))
    (he : X.get (g, k) = some e) :
    okM e = true ∧ isElF e = false ∧ isWarpColl e = Execution.isShfl e := by
  have hnu := Time.noUb_get hub he
  have hE := start_ev hp hX he hnu hσ
  have hx := inl_exit (R := roleCtl p L) hσ
  have hei := NextLag.no_ei hp hX hg hw0 hσ
  obtain ⟨pc, kd⟩ := e
  obtain ⟨site, x1, x2, x3⟩ := s
  cases site with
  | sh j =>
    rcases j with ⟨_ | _ | _ | j, hj⟩ <;>
      first | (obtain ⟨r, ok, h⟩ := hE; simp only at h; subst h; exact ⟨rfl, rfl, rfl⟩) | omega
  | elect j => cases hei
  | init n => cases hei
  | fence => have h : kd = .fenceMbarInit := hE; subst h; exact ⟨rfl, rfl, rfl⟩
  | bar => have h : kd = .bar 0 none .sync := hE; subst h; exact ⟨rfl, rfl, rfl⟩
  | enter r => simp [exit] at hx

theorem ofWarp_mma (hp : Pre p L m) {g : Nat} (hw : Role.ofWarp (warp L g) = .mma) :
    warp L g = 12 := by
  have hw16 : warp L g < 16 := by
    have := Nat.mod_lt g (show 0 < L.block by rw [hp.block]; omega)
    unfold warp; rw [hp.block] at this ⊢; omega
  revert hw
  generalize warp L g = w at hw16 ⊢
  intro hw
  interval_cases w <;> first | rfl | (simp [Role.ofWarp] at hw)

/-- **Every event of an MMA lane is `okM`.** -/
theorem mma_okM (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (ht : Frame.Tracked (ctl p L) X) (hub : ¬ HasUb X) {g j : Nat} (hg : g < L.threads)
    (hw : Role.ofWarp (warp L g) = .mma) {e : Event} (he : X.get (g, j) = some e) :
    okM e = true := by
  have hnu := Time.noUb_get hub he
  obtain ⟨σ, hσ⟩ := followed hp hX ht he hnu
  rcases σ with s | ⟨i, d⟩
  · exact (start_kind0 hp hX hub hg (by rw [ofWarp_mma hp hw]; omega) hσ he).1
  · have hi := no_stub hp hX hg hσ
    rw [hw] at hi
    subst hi
    have hk := TraceMma.role_kind hp hX ⟨hw, d, hσ⟩ he
    obtain ⟨pc, kd⟩ := e
    simp only [TraceMma.MmaKind, TraceMma.CodeKind] at hk
    rcases hk with ⟨_, _, _, h⟩ | ⟨_, _, _, h⟩ | ⟨_, _, h⟩ | h | ⟨_, _, h⟩ |
      ⟨_, _, _, _, _, _, h⟩ | ⟨_, _, _, h⟩ | ⟨_, _, _, _, h⟩ | ⟨_, _, h⟩ |
      ⟨_, _, _, _, h⟩ | ⟨_, h⟩ | ⟨_, _, h⟩ | h | ⟨_, h⟩ <;>
      (subst h; rfl)

/-- The MMA lanes' warp collectives: shuffles, ballots, elections won and lost. -/
theorem mma_counts (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (ht : Frame.Tracked (ctl p L) X) (hub : ¬ HasUb X) {g : Nat} (hg : g < L.threads)
    (hw : Role.ofWarp (warp L g) = .mma) (k : Nat) :
    ((X.tr g).take k).countP isWarpColl = TraceScan.shc X g k + TraceScan.vtc X g k +
      (((X.tr g).take k).countP (Mma.cls L g .won) +
        ((X.tr g).take k).countP (Mma.cls L g .lost)) := by
  rw [counts_okM, countP_elF g]
  intro e he
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem he
  have hjl : j < (X.tr g).length := by
    have := List.length_take_le k (X.tr g); rw [List.length_take] at hj; omega
  refine mma_okM hp hX ht hub hg hw (j := j) ?_
  rw [List.getElem_take]; exact List.getElem?_eq_getElem hjl

/-! ## The scheduler scan's positions -/

theorem base_of (hp : Pre p L m) {c n0 v0 : Nat} {late : Bool}
    (hP : TraceScan.PassStart p c late n0 v0) :
    n0 + v0 = if late then 3 + TraceScan.passLen p c false else 3 := by
  cases late
  · obtain ⟨rfl, rfl⟩ := NextLag.pl_start1 hP; rfl
  · simp only [↓reduceIte]; exact NextLag.pl_start2 hp hP

/-- **A warp collective of a scan site at its position**: offset `o` of its pass, below the
first pass's length in the first pass, with the static part `scanShape` of `o`. -/
theorem scan_pos (hp : Pre p L m) {g : Nat} {d : Epilogue.D} {ns nv : Nat} {e : Event}
    (hF : TraceScan.Fits p L g d ns nv) (hev : Epilogue.Ev p L g d e)
    (hc : isWarpColl e = true) :
    ∃ o, (TraceScan.Corr.eLate d.site = false →
        ns + nv = 3 + o ∧ o < TraceScan.passLen p (g / L.block) false) ∧
      (TraceScan.Corr.eLate d.site = true →
        ns + nv = 3 + TraceScan.passLen p (g / L.block) false + o) ∧
      kindShape e.kind = some (scanShape p (g / L.block) (TraceScan.Corr.eLate d.site) o) := by
  obtain ⟨pc, kd⟩ := e
  cases hs : d.site <;> simp only [Epilogue.Ev, hs] at hev <;>
    simp only [TraceScan.Fits, hs] at hF <;> simp only [TraceScan.Corr.eLate]
  case down k' =>
    obtain ⟨r, n0, v0, hP, hR, h1, h2, -⟩ := hF
    obtain ⟨recv, ok, rfl⟩ := hev
    have hl := NextLag.pl_reached hp hR.1
    refine ⟨7 * r + 0, fun h => ?_, fun h => ?_, ?_⟩
    · simp only [h] at hP hl; obtain ⟨rfl, rfl⟩ := NextLag.pl_start1 hP; omega
    · simp only [h] at hP; have := NextLag.pl_start2 hp hP; omega
    rw [scanShape_round hp hR.1 (by omega)]
    rfl
  case up k' j =>
    obtain ⟨r, n0, v0, hP, hR, h1, h2, -⟩ := hF
    obtain ⟨recv, ok, rfl⟩ := hev
    have hl := NextLag.pl_reached hp hR.1
    refine ⟨7 * r + (1 + j.val), fun h => ?_, fun h => ?_, ?_⟩
    · simp only [h] at hP hl; obtain ⟨rfl, rfl⟩ := NextLag.pl_start1 hP; omega
    · simp only [h] at hP; have := NextLag.pl_start2 hp hP; omega
    rw [scanShape_round hp hR.1 (by omega)]
    simp only [show 1 + j.val ≠ 0 by omega, show 1 + j.val < 6 by omega, ↓reduceIte,
      show 1 + j.val - 1 = j.val by omega]
    rfl
  case total k' =>
    obtain ⟨r, n0, v0, hP, hR, h1, h2, -⟩ := hF
    obtain ⟨recv, ok, rfl⟩ := hev
    have hl := NextLag.pl_reached hp hR.1
    refine ⟨7 * r + 6, fun h => ?_, fun h => ?_, ?_⟩
    · simp only [h] at hP hl; obtain ⟨rfl, rfl⟩ := NextLag.pl_start1 hP; omega
    · simp only [h] at hP; have := NextLag.pl_start2 hp hP; omega
    rw [scanShape_round hp hR.1 (by omega)]
    rfl
  case vote late =>
    obtain ⟨R, n0, v0, hP, hE, h1, h2, -⟩ := hF
    obtain ⟨b, rfl⟩ := hev
    have hl := NextLag.pl_vote hp hE.1 hE.2.2.2.2
    refine ⟨7 * (R + 1) + 0, fun h => ?_, fun h => ?_, ?_⟩
    · subst h; obtain ⟨rfl, rfl⟩ := NextLag.pl_start1 hP; omega
    · subst h; have := NextLag.pl_start2 hp hP; omega
    rw [scanShape_vote hp hE.1]
    rfl
  case pre late =>
    obtain ⟨R, n0, v0, hP, hE, h1, h2, -, hB, hb⟩ := hF
    obtain ⟨recv, ok, rfl⟩ := hev
    have hbal := hB.unique (TraceScan.balOf_balv _)
    rw [hbal] at hb ⊢
    have hl := NextLag.pl_vote hp hE.1 hE.2.2.2.2
    have hs1 := (TraceScan.selN_pos (TraceScan.balv p (g / L.block) late R)).1
    refine ⟨7 * (R + 1) + 1, fun h => ?_, fun h => ?_, ?_⟩
    · subst h; obtain ⟨rfl, rfl⟩ := NextLag.pl_start1 hP; omega
    · subst h; have := NextLag.pl_start2 hp hP; omega
    rw [scanShape_pre hp hE.1 hb]
    rfl
  case tiles late =>
    obtain ⟨R, n0, v0, hP, hE, h1, h2, -, hB, -⟩ := hF
    obtain ⟨recv, ok, rfl⟩ := hev
    have hbal := hB.unique (TraceScan.balOf_balv _)
    rw [hbal] at h1 ⊢
    have hl := NextLag.pl_vote hp hE.1 hE.2.2.2.2
    have hs1 := (TraceScan.selN_pos (TraceScan.balv p (g / L.block) late R)).1
    refine ⟨7 * (R + 1) + TraceScan.selN (TraceScan.balv p (g / L.block) late R),
      fun h => ?_, fun h => ?_, ?_⟩
    · subst h; obtain ⟨rfl, rfl⟩ := NextLag.pl_start1 hP; omega
    · subst h; have := NextLag.pl_start2 hp hP; omega
    rw [scanShape_tiles hp hE.1]
    rfl
  all_goals (exfalso; cases kd <;> simp_all [isWarpColl, Epilogue.isStore])

/-- At a state past the first pass's choice, its shuffles and ballots are the first pass's. -/
theorem ready_len (hp : Pre p L m) {g : Nat} {d : Epilogue.D} {ns nv : Nat}
    (hF : TraceScan.Fits p L g d ns nv) (hs : d.site = .ready 0) :
    ns + nv = 3 + TraceScan.passLen p (g / L.block) false := by
  simp only [TraceScan.Fits, hs] at hF
  obtain ⟨R, bal, ⟨⟨hPk, -⟩, rfl, rfl⟩, -, -⟩ := hF
  obtain ⟨rfl, rfl, -⟩ := TraceScan.picked_eq hp hPk
  rw [NextLag.pl_vote hp hPk.1 hPk.2.2.1]
  omega

/-! ## The MMA warp's role states -/

theorem coll_ord_lt {s : Mma.Site} {b : Bool} (h : collSite s = some b) : s.ord < 100 := by
  cases s <;> simp only [collSite, reduceCtorEq] at h
  all_goals (rename_i k; fin_cases k <;> decide)

/-- A warp collective at a pipeline site: a broadcast or an election. -/
theorem pipe_coll {g : Nat} {c : Mma.D} {e : Event} (hpi : c.site.pipe = true)
    (hev : Mma.Ev p L g c e) (hnu : ∀ f, e.kind ≠ .ub f) (hc : isWarpColl e = true) :
    ∃ b, collSite c.site = some b ∧
      kindShape e.kind = some (if b then .shfl .idx 0 31 else .elect 4294967295) := by
  obtain ⟨pc, kd⟩ := e
  obtain ⟨s, v⟩ := c
  cases s <;> simp only [Mma.Site.pipe, Bool.false_eq_true] at hpi <;>
    simp only [Mma.Ev] at hev
  case sh k =>
    obtain ⟨recv, ok, h⟩ := hev; subst h; exact ⟨true, rfl, rfl⟩
  case eq b =>
    rcases hev with ⟨inst, ld, -, h⟩ | ⟨f, h⟩
    · subst h; exact ⟨false, rfl, rfl⟩
    · exact absurd h (hnu f)
  case ep b =>
    rcases hev with ⟨inst, ld, -, h⟩ | ⟨f, h⟩
    · subst h; exact ⟨false, rfl, rfl⟩
    · exact absurd h (hnu f)
  case ce b =>
    rcases hev with ⟨inst, ld, -, h⟩ | ⟨f, h⟩
    · subst h; exact ⟨false, rfl, rfl⟩
    · exact absurd h (hnu f)
  all_goals exfalso
  all_goals first
    | (rcases hev with ⟨_, h⟩ | ⟨f, h⟩ <;>
        (subst h; cases hc))
    | (rcases hev with ⟨_, _, _, _, h⟩ | ⟨f, h⟩ <;>
        (subst h; cases hc))
    | (rcases hev with ⟨_, h, -⟩ | ⟨f, h⟩ <;>
        (subst h; cases hc))

/-- A warp collective at a scan site of an MMA state is the output warp's scan event, its pass
the site's, its place the pass's. -/
theorem scan_ev {g : Nat} {c : Mma.D} {e : Event} (hpi : c.site.pipe = false)
    (hea : c.site.early = false) (hev : Mma.Ev p L g c e) (hnu : ∀ f, e.kind ≠ .ub f)
    (hc : isWarpColl e = true) :
    Epilogue.Ev p L g (TraceScanMma.pi c) e ∧
      TraceScan.Corr.eLate (TraceScanMma.piS c.site) = c.site.late ∧
      c.site.ord = if c.site.late then 100 else 0 := by
  obtain ⟨pc, kd⟩ := e
  obtain ⟨s, v⟩ := c
  cases s <;> simp only [Mma.Site.pipe, Mma.Site.early, reduceCtorEq] at hpi hea <;>
    simp only [Mma.Ev] at hev
  case down k => exact ⟨hev, rfl, by cases k <;> rfl⟩
  case up k j => exact ⟨hev, rfl, by cases k <;> rfl⟩
  case total k => exact ⟨hev, rfl, by cases k <;> rfl⟩
  case vote l => exact ⟨hev, rfl, by cases l <;> rfl⟩
  case pre l => exact ⟨hev, rfl, by cases l <;> rfl⟩
  case tiles l => exact ⟨hev, rfl, by cases l <;> rfl⟩
  all_goals exfalso
  all_goals first
    | (subst hev; cases hc)
    | (cases hev; cases hc)
    | (rcases hev with ⟨_, h⟩ | ⟨f, h⟩ <;>
        (subst h; cases hc))
    | (rcases hev with ⟨_, _, h⟩ | ⟨f, h⟩ <;>
        (subst h; cases hc))

open TraceSched TraceScanMma in
/-- **An MMA lane's warp collective at a state of its pipeline machine** has the static part
`mmaF` of its count. -/
theorem mma_role (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (hub : ¬ HasUb X) {S : CollSched L} (hS : MmaSched p L S) {g : Nat} (hg : g < L.threads)
    (hw : Role.ofWarp (warp L g) = .mma) (hrb : ∀ k, RecvBefore L X S g k) {k : Nat}
    {c : Mma.D} {e : Event}
    (hσ : Frame.stateAt (ctl p L) X g k = some (some (.inr ⟨.mma, .inr ⟨(), c⟩⟩)))
    (he : X.get (g, k) = some e) (hc : isWarpColl e = true) :
    kindShape e.kind = some (mmaF p L (NextLag.wkey L g) (TraceScan.shc X g k +
      TraceScan.vtc X g k + (((X.tr g).take k).countP (Mma.cls L g .won) +
        ((X.tr g).take k).countP (Mma.cls L g .lost)))) := by
  have hk : k < (X.tr g).length := (List.getElem?_eq_some_iff.mp he).1
  have hnu := Time.noUb_get hub he
  obtain ⟨hMF, hps, -⟩ := Agree.mmaFits hp hX hub hS hg hw hk.le hσ (hrb k)
  obtain ⟨r, w, hQ, -, -, -⟩ := TraceMma.ledger hp hX hg hk.le hσ
    (TraceMma.noUb_of_get hX he)
  have hE : ((X.tr g).take k).countP (Mma.cls L g .won) +
      ((X.tr g).take k).countP (Mma.cls L g .lost) = Mma.electAll c.site.ord r := by
    rw [hQ.won, hQ.lost]; split <;> omega
  obtain ⟨t, ins, o, hat, -, hcd, hf⟩ := fires hp hX he hnu hσ
  have hev : Mma.Ev p L g c e := Mma.shape hp hat hcd hf
  have hN : nLoop p L g = nLoopC p L (g / L.block) := nLoop_cta hp
  rw [hE]
  change kindShape e.kind = some (mmaF p L (g / L.block, warp L g) _)
  by_cases hea : c.site.early = true
  · simp only [MFits, hea, ↓reduceIte] at hMF
    obtain ⟨h3, h0⟩ := hMF
    rcases early_of hea with hs | hs | hs
    · exfalso; obtain ⟨pc, kd⟩ := e; simp only [Mma.Ev, hs] at hev
      subst hev; cases hc
    · exfalso; obtain ⟨pc, kd⟩ := e; simp only [Mma.Ev, hs] at hev
      rcases hev with ⟨_, _, h⟩ | ⟨f, h⟩ <;> (subst h; cases hc)
    · have hr0 : r = 0 := hQ.pre (by rw [hs]; decide)
      subst hr0
      obtain ⟨pc, kd⟩ := e
      simp only [Mma.Ev, hs] at hev
      obtain ⟨recv, ok, h⟩ := hev
      subst h
      rw [hs]
      rw [h3, h0]
      rfl
  have hea' : c.site.early = false := by simpa using hea
  simp only [MFits, hea', Bool.false_eq_true, ↓reduceIte] at hMF
  obtain ⟨ns', hns, hF, hu⟩ := hMF
  by_cases hpi : c.site.pipe = true
  · have hsr : piS c.site = .ready 0 := piS_pipe hpi
    have hlen := ready_len hp hF hsr
    have hoff : off p L g c = 1 + c.v.ps := by
      simp [off, (pipe_early hpi).2, hpi]
    obtain ⟨hB, -⟩ := blocks_eq hp hF hsr (hu hpi)
    have hB' : Mma.Bs p L g c.v = mmaBlocks p L g := by simp only [Mma.Bs, mmaBlocks, hB]
    obtain ⟨b, hb, hshape⟩ := pipe_coll hpi hev hnu hc
    have hq := coll_ord_lt hb
    have hloop : 20 ≤ c.site.ord → c.site.ord < 60 → r < nLoopC p L (g / L.block) := by
      intro h1 h2
      have := (hQ.loop ⟨h1, h2⟩).1
      rw [hB'] at this
      rw [← hN]; exact nLoop_loop this
    have htail : 60 ≤ c.site.ord → r = nLoopC p L (g / L.block) := by
      intro h1
      have := hQ.tail ⟨h1, hq⟩
      rw [hB'] at this
      rw [← hN]; exact (nLoop_tail this).symm
    obtain ⟨hlt, hpb⟩ := pipe_idx hb hQ.pre hloop htail
    rw [hshape, hns, hoff, hQ.ps,
      show ns' + (1 + Mma.shAt c.site.ord r) + TraceScan.vtc X g k + Mma.electAll c.site.ord r =
        4 + TraceScan.passLen p (g / L.block) false +
          (Mma.shAt c.site.ord r + Mma.electAll c.site.ord r) by omega,
      mmaF_pipe (key := (g / L.block, warp L g)) hlt]
    unfold pipeS
    rw [hpb]
  · have hpi' : c.site.pipe = false := by simpa using hpi
    obtain ⟨hevE, hlate, hord⟩ := scan_ev hpi' hea' hev hnu hc
    obtain ⟨o, h1, h2, hshape⟩ := scan_pos hp hF hevE hc
    simp only [pi_site, hlate] at h1 h2 hshape
    rw [hshape, hns]
    cases hl : c.site.late
    · simp only [hl, Bool.false_eq_true, ↓reduceIte] at hord
      have hr0 : r = 0 := hQ.pre (by rw [hord]; decide)
      subst hr0
      obtain ⟨h1a, h1b⟩ := h1 hl
      have hoff : off p L g c = 1 := by simp [off, hl, hpi']
      rw [hoff, hord]
      have he0 : Mma.electAll 0 0 = 0 := by decide
      rw [he0, show ns' + 1 + TraceScan.vtc X g k + 0 = 4 + o by omega]
      exact congrArg some (mmaF_first (key := (g / L.block, warp L g)) h1b).symm
    · simp only [hl, ↓reduceIte] at hord
      have h1a := h2 hl
      have hoff : off p L g c = 1 + pipeLen p L g := by simp [off, hl]
      have hps' := hps hl
      have hsh := hQ.ps
      rw [hord] at hsh
      have hsh' : Mma.shAt 100 r = 8 + 6 * r := by
        simp [Mma.shAt, Mma.pq]; omega
      have hel : Mma.electAll 100 r = 12 + 8 * r := by
        simp [Mma.electAll, Mma.pq]; omega
      have hrn : r = nLoopC p L (g / L.block) := by
        unfold pipeLen at hps'; omega
      rw [hoff, hord, hel]
      unfold pipeLen at hps' ⊢
      rw [show ns' + (1 + (3 + 6 * nLoop p L g + 5)) + TraceScan.vtc X g k + (12 + 8 * r) =
        4 + TraceScan.passLen p (g / L.block) false +
          (20 + 14 * nLoopC p L (g / L.block)) + o by rw [← hN]; omega,
        mmaF_late (key := (g / L.block, warp L g))]

/-- **A warp collective of a lane of a warp other than warp 0 at a startup state** is one of
the startup's three shuffles, before which the lane made no ballot and no election. -/
theorem start_site0 (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (hub : ¬ HasUb X) {g : Nat} (hg : g < L.threads) (hw0 : warp L g ≠ 0) {k : Nat}
    {s : Startup.D} {e : Event}
    (hσ : Frame.stateAt (ctl p L) X g k = some (some (.inl s)))
    (he : X.get (g, k) = some e) (hc : isWarpColl e = true) :
    TraceScan.shc X g k + TraceScan.vtc X g k + ((X.tr g).take k).countP isElF < 3 ∧
      kindShape e.kind = some (.shfl .idx 0 31) := by
  have hnu := Time.noUb_get hub he
  have hE := start_ev hp hX he hnu hσ
  have hx := inl_exit (R := roleCtl p L) hσ
  have hei := NextLag.no_ei hp hX hg hw0 hσ
  have hv0 : TraceScan.vtc X g k = 0 := by
    have h1 := TraceStart.start_countP hp hX hg hσ TraceScan.isVoteE
      (fun j e _ hk => by
        rcases hk with ⟨_, _, _, _, _, _, h⟩ | ⟨_, _, h⟩ | ⟨_, h, -⟩ | h | h <;>
          obtain ⟨pc, kd⟩ := e <;> simp only at h <;> subst h <;> rfl)
      (fun e x h => by obtain ⟨pc, kd⟩ := e; simp only at h; subst h; rfl)
    have h2 := countP_mono (X := X) (g := g) TraceScan.isVoteE (show k ≤ k + 1 by omega)
    simp only [TraceScan.vtc]
    omega
  have hel0 : ((X.tr g).take k).countP isElF = 0 := by
    apply countP_zero
    intro j hj e' he'
    obtain ⟨s', hσ'⟩ := inl_le (R := roleCtl p L) hσ hj.le
    exact (start_kind0 hp hX hub hg hw0 hσ' he').2.1
  rw [hv0, hel0]
  obtain ⟨pc, kd⟩ := e
  obtain ⟨site, x1, x2, x3⟩ := s
  cases site with
  | sh j =>
    have hj := (words hp hX hg hσ).2.2.2 j rfl
    have hsh : TraceScan.shc X g k = j.val := hj
    rw [hsh]
    refine ⟨by omega, ?_⟩
    rcases j with ⟨_ | _ | _ | j, hj'⟩
    · obtain ⟨r, ok, h⟩ := hE; simp only at h; subst h; rfl
    · obtain ⟨r, ok, h⟩ := hE; simp only at h; subst h; rfl
    · obtain ⟨r, ok, h⟩ := hE; simp only at h; subst h; rfl
    · omega
  | elect j => cases hei
  | init n => cases hei
  | fence => have h : kd = .fenceMbarInit := hE; subst h; cases hc
  | bar => have h : kd = .bar 0 none .sync := hE; subst h; cases hc
  | enter r => simp [exit] at hx

open TraceSched TraceScanMma in
/-- **The MMA warp's share of `WarpRec`.** -/
theorem mma_warpRole (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (htr : Frame.Tracked (ctl p L) X) (hub : ¬ HasUb X) {S : CollSched L}
    (hS : MmaSched p L S) (hrb : ∀ g < L.threads, ∀ k, RecvBefore L X S g k) :
    WarpRole p L X .mma (mmaF p L) := by
  intro g k e d hg hw hd he hc
  rw [mma_counts hp hX htr hub hg hw k]
  rcases d with s | ⟨i, d⟩
  · obtain ⟨h3, hsh⟩ := start_site0 hp hX hub hg (by rw [ofWarp_mma hp hw]; omega) hd he hc
    rw [countP_elF (L := L) g] at h3
    rw [hsh, mmaF_lt4 _ (by omega)]
  · have hi := no_stub hp hX hg hd
    rw [hw] at hi
    subst hi
    rcases d with s | ⟨u, c⟩
    · exfalso
      have hnu := Time.noUb_get hub he
      rcases TraceMma.role_event hp hX hd he hnu with ⟨s', -, h⟩ | ⟨c, hc', -⟩
      · obtain ⟨pc, kd⟩ := e
        rcases h with ⟨-, _, _, _, h⟩ | ⟨-, ⟨_, _, _, h⟩ | ⟨_, _, h⟩⟩ <;>
          (subst h; cases hc)
      · cases hc'
    · cases u
      exact mma_role hp hX hub hS hg hw (hrb g hg) hd he hc

open TraceSched TraceScan.Corr in
/-- **`WarpRec`**, the output, correction and MMA warps' shares proved, given the softmax and
loader warps'. -/
theorem warpRec_sl (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (htr : Frame.Tracked (ctl p L) X) (hub : ¬ HasUb X) (hI : TraceScan.InputWords p X)
    (hK : InputWordsK p X) {S : CollSched L} {pr : Nat → Nat → Bool}
    (hSe : TraceScan.EpiSched p L S)
    (hSc : TraceScan.Follows L S .correction (corrColl p L pr) (corrTotal p L))
    (hSm : TraceScanMma.MmaSched p L S)
    (hrb : ∀ g < L.threads, ∀ k, RecvBefore L X S g k)
    (hs : ∃ F, FullF F ∧ WarpRole p L X .softmax F)
    (hl : ∀ b, ∃ F, FullF F ∧ WarpRole p L X (.loader b) F) :
    WarpRec (ctl p L) X (NextLag.wkey L) :=
  warpRec hp hX htr hub hI hK hSe hSc hrb hs
    ⟨_, mmaF_full p L, mma_warpRole hp hX htr hub hSm hrb⟩ hl

end
end PTX.Kernels.TmlFa4Fwd.Proof.CollPins

namespace PTX.Kernels.TmlFa4Fwd.Proof.CollPins
open PTX PTX.V5 PTX.V5.Core PTX.V5.Progress PTX.Kernels.TmlFa4Fwd.Proof.Thread
open PTX.Kernels.TmlFa4Fwd.Proof.Time PTX.Kernels.TmlFa4Fwd.Proof.Next
open PTX.Kernels.TmlFa4Fwd.Proof.NextColl PTX.Kernels.TmlFa4Fwd.Proof.NextLag

noncomputable section

variable {p : Params} {L : Launch} {m : Mem0} {X : Execution}

section GroupCorr

/-- The event at a correction lane's first state is its register request. -/
private theorem gc_init_req (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (hub : ¬ HasUb X) {h j : Nat} {e : Event}
    (hσ : Frame.stateAt (ctl p L) X h j =
      some (some (.inr ⟨.correction, (roleCtl p L h .correction).init⟩)))
    (he : X.get (h, j) = some e) : SetMaxNReg.isRequest e = true := by
  have hnu := Time.noUb_get hub he
  obtain ⟨t, ins, o, hat, hin, hc, hf⟩ := fires hp hX he hnu hσ
  have hE := Correction.Control.shape hp hat hin hc hf hnu
  obtain ⟨inc, n, inst, hk⟩ := hE
  obtain ⟨pc, kd⟩ := e
  simp only at hk
  subst hk
  rfl

/-- A correction lane at a role state before its trace's end has made its register request. -/
private theorem gc_role_req (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (hub : ¬ HasUb X) {h j : Nat} (hh : h < L.threads) (hG : RoleGrp L .correction h)
    {i : Role} {d : (roleCtl p L h i).D}
    (hσ : Frame.stateAt (ctl p L) X h j = some (some (.inr ⟨i, d⟩)))
    (hj : j < (X.tr h).length) : 0 < (X.tr h).countP SetMaxNReg.isRequest := by
  have hi := no_stub hp hX hh hσ
  rw [hG] at hi
  subst hi
  obtain ⟨k0, hk0, s, e, -, -, h3, -⟩ := inr_entry (R := roleCtl p L) hσ
  obtain ⟨e', he'⟩ := get_of_lt (X := X) (g := h) (show k0 + 1 < (X.tr h).length by omega)
  have hq := gc_init_req hp hX hub h3 he'
  exact List.countP_pos_iff.mpr ⟨e', List.mem_of_getElem? he', hq⟩

/-- **A correction lane without a register request** has not exited and is no later than the
first scan's base. -/
private theorem gc_quiet (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (ht : Frame.Tracked (ctl p L) X) (hub : ¬ HasUb X) {h : Nat} (hh : h < L.threads)
    (hG : RoleGrp L .correction h) (h0 : (X.tr h).countP SetMaxNReg.isRequest = 0) :
    (∀ k pc, X.get (h, k) ≠ some ⟨pc, .exit⟩) ∧ threadTime (timed p L) X h ≤ scanBase := by
  have hnr : ∀ {j i} {d : (roleCtl p L h i).D},
      Frame.stateAt (ctl p L) X h j = some (some (.inr ⟨i, d⟩)) → j < (X.tr h).length →
      False := fun hσ hj => by
    have := gc_role_req hp hX hub hh hG hσ hj; omega
  refine ⟨fun k pc hk => ?_, ?_⟩
  · have hnu := Time.noUb_get hub hk
    have hkl : k < (X.tr h).length := (List.getElem?_eq_some_iff.mp hk).1
    obtain ⟨σ, hσ⟩ := followed hp hX ht hk hnu
    rcases σ with s | ⟨i, d⟩
    · exact start_not_exit (start_ev hp hX hk hnu hσ) (inl_exit (R := roleCtl p L) hσ) rfl
    · exact hnr hσ hkl
  · rcases threadTime_cases (p := p) (L := L) (X := X) (g := h) with
      ⟨σ, hσ, htt⟩ | ⟨σ, hσ, hnone, htt⟩ | htt
    · rw [htt]
      rcases σ with s | ⟨i, d⟩
      · have := startTime_le hσ; simp only [Time.time, scanBase]; omega
      · have hi := no_stub hp hX hh hσ
        rw [hG] at hi
        subst hi
        obtain ⟨k0, hk0, s, e, -, -, h3, -⟩ := inr_entry (R := roleCtl p L) hσ
        rcases Nat.lt_or_ge (k0 + 1) (X.tr h).length with hlt | hge
        · exact (hnr h3 hlt).elim
        · have hk' : k0 + 1 = (X.tr h).length := by omega
          rw [hk'] at h3
          rw [h3] at hσ
          simp only [Option.some.injEq, Sum.inr.injEq, Sigma.mk.inj_iff, heq_eq_eq, true_and]
            at hσ
          subst hσ
          simp [Time.time, roleTime, Cr.time, Cr.part, Cr.endOff]
    · rw [htt]
      rcases σ with s | ⟨i, d⟩
      · have := startTime_le hσ; simp only [Time.time, scanBase]; omega
      · have hl : 0 < (X.tr h).length := by
          rcases Nat.eq_zero_or_pos (X.tr h).length with h0 | h0
          · rw [h0, Frame.stateAt_zero] at hnone; cases hnone
          · exact h0
        exact (hnr hσ (by omega)).elim
    · rw [htt]; exact Nat.zero_le _

/-- **The correction warps' blocked register requests**: a lane of the warp without a request is
in its startup or at the role's first state (time at most `scanBase`), the blocked lane is at
`bar.sync 2` (time `scanBase + 3`). -/
theorem corr_reg (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (ht : Frame.Tracked (ctl p L) X) (hub : ¬ HasUb X) (hf : Iface.ThreadFacts L X) :
    BlockedLag p L X (RoleGrp L .correction) SetMaxNReg.isRequest (RegWait L X) := by
  intro g h hg hG _ _ hR hw hc
  obtain ⟨pc, inc, n, inst, hreq, -⟩ := hR
  obtain ⟨k0, s, hk, h1, h3⟩ := req_entry hp hX ht (wl_roleFacts hp hX ht hf) hg hreq
  rw [hG] at h3
  have hreq' : X.get (g, (X.tr g).length - 1) = some ⟨pc, .setMaxReg inc n inst⟩ := hreq
  have hlt : (X.tr g).length - 1 < (X.tr g).length := (List.getElem?_eq_some_iff.mp hreq').1
  have hzero : ((X.tr g).take ((X.tr g).length - 1)).countP SetMaxNReg.isRequest = 0 := by
    rw [hk]
    refine TraceStart.start_countP hp hX hg h1 _ (fun j e _ hK => ?_) fun e x hx => ?_
    · rcases hK with ⟨_, _, _, _, _, _, h⟩ | ⟨_, _, h⟩ | ⟨_, h, -⟩ | h | h <;>
        simp [SetMaxNReg.isRequest, h]
    · simp [SetMaxNReg.isRequest, hx]
  rw [hzero] at hc
  have hh : h < L.threads := hw.1.2.1
  obtain ⟨hnx, hth⟩ := gc_quiet hp hX ht hub hh (roleGrp_closed hw hG) (by omega)
  refine ⟨⟨hh, noCanceled hX, fun pc' hx => hnx _ _ (exit_get hx)⟩, ?_⟩
  have hnext : ∃ d' : Correction.Control.D, Frame.stateAt (ctl p L) X g (X.tr g).length =
      some (some (.inr ⟨.correction, d'⟩)) ∧ d'.site = .bar1 := by
    refine ⟨?d, ?a, ?b⟩
    case a =>
      rw [show (X.tr g).length = (X.tr g).length - 1 + 1 by omega, Frame.stateAt_succ hreq', h3]
      rfl
    case b => rfl
  obtain ⟨d', hd', hs⟩ := hnext
  rw [threadTime_of hd']
  simp [Time.time, roleTime, Cr.time, Cr.part, Cr.endOff, hs]
  omega

/-- A correction lane's `bar.arrive` is its `bar.arrive 2` with 416 threads. -/
theorem corr_arrive (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (ht : Frame.Tracked (ctl p L) X) (hub : ¬ HasUb X) {g k pc id : Nat} {cnt : Option Nat}
    (hG : RoleGrp L .correction g) (he : X.get (g, k) = some ⟨pc, .bar id cnt .arrive⟩) :
    id = 2 ∧ cnt = some 416 := by
  have hnu := Time.noUb_get hub he
  rcases Thread.role_at hp hX ht he hnu hG with ⟨s, hσ⟩ | ⟨d, hσ⟩
  · have hg := Frame.lt_of_get hX he
    rcases TraceStart.start_kind hp hX hg he hnu ⟨s, hσ⟩ with
      ⟨_, _, _, _, _, _, h⟩ | ⟨_, _, h⟩ | ⟨_, h, -⟩ | h | h <;> cases h
  · obtain ⟨t, ins, o, hat, hin, hc, hf⟩ := fires hp hX he hnu hσ
    have hE := Correction.Control.shape hp hat hin hc hf hnu
    rcases d with ⟨site, v, kk⟩
    cases site <;> simp only [Correction.Control.Ev, Correction.Control.D.scheduler,
      Correction.Ev, Correction.rdOrUb] at hE
    all_goals (try casesm* _ ∨ _, Exists _)
    all_goals first
      | (simp only [Kind.bar.injEq] at hE; obtain ⟨rfl, rfl, -⟩ := hE; exact ⟨rfl, rfl⟩)
      | (cases hE)
      | (exfalso; simp_all)

/-- **The correction warps' `bar.arrive` lags** from barrier 2's. -/
theorem corr_bar (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (ht : Frame.Tracked (ctl p L) X) (hub : ¬ HasUb X)
    (hb2 : BlockedLag p L X (RoleGrp L .correction) (Execution.isBarId 2) (ArrW X 2)) :
    ∀ id, BlockedLag p L X (RoleGrp L .correction) (Execution.isBarId id) (ArrW X id) := by
  intro id g h hg hG hpd hnr hW hw hc
  obtain ⟨pc, cnt, he⟩ := hW
  obtain ⟨rfl, -⟩ := corr_arrive hp hX ht hub hG he
  exact hb2 hg hG hpd hnr ⟨pc, cnt, he⟩ hw hc

/-- **The correction warps' group lag** from their warp schedule, the blocked lags of their
`tcgen05` collectives and of their `bar.arrive 2` (register requests: `corr_reg`; barrier
group and sources: barrier 2's, `Protocol.shape2` / `Protocol.srcs2`). -/
theorem corrGroupLag (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (ht : Frame.Tracked (ctl p L) X) (hub : ¬ HasUb X) (hf : Iface.ThreadFacts L X)
    (hcoll : ∃ (isC : ∀ g, (ctl p L g).D → Bool) (S : Nat × Nat → Nat → Nat),
      WarpSched p L X (RoleGrp L .correction) isC S ∧ ∀ c n, 0 < S c n)
    (htc : BlockedLag p L X (RoleGrp L .correction) isTcColl (TcW X))
    (hb2 : BlockedLag p L X (RoleGrp L .correction) (Execution.isBarId 2) (ArrW X 2)) :
    GroupLag p L X (RoleGrp L .correction) where
  closed := roleGrp_closed
  coll := hcoll
  reg := corr_reg hp hX ht hub hf
  tc := htc
  bar := corr_bar hp hX ht hub hb2
  shape := fun _ hG he => by
    obtain ⟨rfl, rfl⟩ := corr_arrive hp hX ht hub hG he
    exact ⟨_, Protocol.shape2 hp, Protocol.srcs2 hf (Protocol.tmemFacts hf)⟩

end GroupCorr

end
end PTX.Kernels.TmlFa4Fwd.Proof.CollPins

namespace PTX.Kernels.TmlFa4Fwd.Proof.CollPins
open PTX PTX.V5 PTX.V5.Core PTX.V5.Progress
open PTX.Kernels.TmlFa4Fwd.Proof.Thread
open PTX.Kernels.TmlFa4Fwd.Proof.Arith32

noncomputable section

/-! ## The elections and warp barriers of a softmax state -/

/-- An election or a warp barrier. -/
@[expose] def isEB (e : Event) : Bool :=
  match e.kind with
  | .elect .. | .warpBar .. => true
  | _ => false

/-- The elections and warp barriers of the current round before a round site. -/
@[expose] def ebOff : Softmax.Site → Nat
  | .pel _ => 1
  | .parr2 _ | .pwend _ => 2
  | _ => 0

/-- **The elections and warp barriers of a softmax state** past the startup's (`C`: its credit
polls, round `C - 1`; `n` rounds): one warp barrier and one election per round. -/
@[expose] def ebAt (_nB n : Nat) (s : Softmax.Site) (_k : Fin 4) (C : Nat) : Nat :=
  match TraceSoft.rk s with
  | some _ => 2 * (C - 1) + ebOff s
  | none => if TraceSoft.lateS s || finB s then 2 * n else 0

section Step
open TraceSoft
variable {p : Params} {L : Launch} {g nB n : Nat}

/-- One step of the election and warp-barrier count from a state `d`. -/
@[expose] def EStep (p : Params) (L : Launch) (g nB n : Nat) (d : Softmax.Control.D) : Prop :=
  ∀ (d' : Softmax.Control.D) (pc : Nat) (kd : Kind) (C : Nat),
    Softmax.Control.Ev p L g d ⟨pc, kd⟩ → pc = d.site.pc → (∀ f, kd ≠ .ub f) →
    Softmax.Control.succ p L g d ⟨pc, kd⟩ = some (some d') → nB ≤ n - 1 →
    RF nB n d.site C → RF nB n d'.site (C + b2n (okPoll (Softmax.bl L g 192) ⟨pc, kd⟩)) →
    ebAt nB n d'.site d'.k (C + b2n (okPoll (Softmax.bl L g 192) ⟨pc, kd⟩)) =
      ebAt nB n d.site d.k C + b2n (isEB ⟨pc, kd⟩)

set_option hygiene false in
local macro "estep_core" : tactic => `(tactic| (
  simp only [Softmax.Control.succ, Softmax.Control.afterTotal, Softmax.Control.scanExit,
      Softmax.Control.loopHead, Softmax.Control.D.ite, Softmax.Control.passStart,
      Softmax.Control.scAt, Softmax.Control.word32, Softmax.Control.afterTiles,
      Softmax.afterLoads, Softmax.pstNext, Softmax.Control.afterRound,
      Softmax.Control.afterFirst, Softmax.Control.afterBias, Softmax.Control.afterPlain,
      Softmax.Control.plainEntry] at hn <;>
  (repeat' split at hn) <;>
  (try simp only [Option.some.injEq, reduceCtorEq, Option.map_some, Option.map_none] at hn) <;>
  (try subst hn) <;> (try simp only [Bool.not_eq_true] at *) <;> (try subst_vars) <;>
  (try clear h0 hub) <;>
  simp only [ebAt, ebOff, finB, rk, lateS, RF, FinS, isEB,
    Softmax.rdOf, okPoll, sourceWaitSuccess, b2n, Fin.isValue,
    Epilogue.Scan.late, Softmax.pollOff, bl_eq, Softmax.Site.pc, Softmax.Rd.pc, beq_iff_eq,
    decide_true, decide_false, ite_true, ite_false, Bool.false_eq_true, Bool.true_eq_false,
    Option.some.injEq, reduceCtorEq, forall_eq', false_implies, true_implies,
    imp_false, not_true_eq_false, implies_true, and_true, true_and, Bool.not_false,
    Bool.not_true, Bool.or_false, Bool.false_or, Bool.or_true, Softmax.loopOf, false_iff,
    true_iff, iff_false, iff_true, List.getD_cons_zero, List.getD_cons_succ, Fin.val_zero,
    Fin.val_one, Fin.val_two, Softmax.Site.delayed, Bool.true_and, Bool.false_and, Nat.add_zero,
    Fin.coe_ofNat_eq_mod, Nat.reduceMod] at * <;>
  first
  | (simp only [Bool.false_eq_true, not_true_eq_false] at *; done)
  | omega
  | (split_ifs <;> omega)
  | (split_ifs at hd hd' ⊢ <;> omega)
  | (simp only [Fin.ext_iff, Fin.val_zero] at *; split_ifs at * <;> omega)
  | fail "LEFT"))

set_option hygiene false in
local macro "estep_core2" : tactic => `(tactic| (
  simp only [Softmax.Control.succ, Softmax.Control.afterTotal, Softmax.Control.scanExit,
      Softmax.Control.loopHead, Softmax.Control.D.ite, Softmax.Control.passStart,
      Softmax.Control.scAt, Softmax.Control.word32, Softmax.Control.afterTiles,
      Softmax.afterLoads, Softmax.pstNext, Softmax.Control.afterRound,
      Softmax.Control.afterFirst, Softmax.Control.afterBias, Softmax.Control.afterPlain,
      Softmax.Control.plainEntry] at hn <;>
  (repeat' split at hn) <;>
  (try simp only [Option.some.injEq, reduceCtorEq, Option.map_some, Option.map_none] at hn) <;>
  (try subst hn) <;>
  (try clear h0 hub) <;>
  simp only [ebAt, ebOff, finB, rk, lateS, RF, FinS, isEB,
    Softmax.rdOf, okPoll, sourceWaitSuccess, b2n, Fin.isValue,
    Epilogue.Scan.late, Softmax.pollOff, bl_eq, Softmax.Site.pc, Softmax.Rd.pc, beq_iff_eq,
    decide_true, decide_false, ite_true, ite_false, Bool.false_eq_true, Bool.true_eq_false,
    Option.some.injEq, reduceCtorEq, forall_eq', false_implies, true_implies,
    imp_false, not_true_eq_false, implies_true, and_true, true_and, Bool.not_false,
    Bool.not_true, Bool.or_false, Bool.false_or, Bool.or_true, Softmax.loopOf, false_iff,
    true_iff, iff_false, iff_true, List.getD_cons_zero, List.getD_cons_succ, Fin.val_zero,
    Fin.val_one, Fin.val_two, Softmax.Site.delayed, Bool.true_and, Bool.false_and, Nat.add_zero,
    Fin.coe_ofNat_eq_mod, Nat.reduceMod] at hd hd' ⊢ <;>
  first
  | (simp only [Bool.false_eq_true, not_true_eq_false] at *; done)
  | omega
  | (split_ifs <;> omega)
  | (split_ifs at hd hd' ⊢ <;> omega)
  | (simp only [Fin.ext_iff, Fin.val_zero] at *; split_ifs at * <;> omega)
  | fail "LEFT"))

set_option hygiene false in
local macro "estep_tac" : tactic => `(tactic| (
  intro d' pc kd C hev hpc hub hn hnB hd hd'
  have h0 : (∃ f, kd = .ub f) ↔ False := ⟨fun ⟨f, h⟩ => hub f h, False.elim⟩
  simp only at hpc hd hd' ⊢
  subst hpc
  simp only [Softmax.Control.Ev, Softmax.rdOrUb, Softmax.tcLdOrUb, h0, or_false] at hev
  (try split at hev) <;> (try simp only [h0, or_false] at hev) <;>
    (repeat' (first | subst hev | obtain ⟨_, hev⟩ := hev)) <;> estep_core))

theorem eb_setmax (v : Softmax.Control.V) (kk : Fin 4) (acc : List Value) :
    EStep p L g nB n ⟨.setmax, v, kk, acc⟩ := by
  estep_tac

theorem eb_bar1 (v : Softmax.Control.V) (kk : Fin 4) (acc : List Value) :
    EStep p L g nB n ⟨.bar1, v, kk, acc⟩ := by
  estep_tac

theorem eb_q0 (v : Softmax.Control.V) (kk : Fin 4) (acc : List Value) :
    EStep p L g nB n ⟨.q0, v, kk, acc⟩ := by
  estep_tac

theorem eb_q1 (v : Softmax.Control.V) (kk : Fin 4) (acc : List Value) :
    EStep p L g nB n ⟨.q1, v, kk, acc⟩ := by
  estep_tac

theorem eb_uk (v : Softmax.Control.V) (kk : Fin 4) (acc : List Value) :
    EStep p L g nB n ⟨.uk, v, kk, acc⟩ := by
  estep_tac

theorem eb_wq (v : Softmax.Control.V) (kk : Fin 4) (acc : List Value) :
    EStep p L g nB n ⟨.wq, v, kk, acc⟩ := by
  estep_tac

theorem eb_finarr (v : Softmax.Control.V) (kk : Fin 4) (acc : List Value) :
    EStep p L g nB n ⟨.finarr, v, kk, acc⟩ := by
  estep_tac

theorem eb_word (sk : Epilogue.Scan) (v : Softmax.Control.V) (kk : Fin 4) (acc : List Value) :
    EStep p L g nB n ⟨.word sk, v, kk, acc⟩ := by
  cases sk <;> estep_tac

theorem eb_down (sk : Epilogue.Scan) (v : Softmax.Control.V) (kk : Fin 4) (acc : List Value) :
    EStep p L g nB n ⟨.down sk, v, kk, acc⟩ := by
  cases sk <;> estep_tac

theorem eb_total (sk : Epilogue.Scan) (v : Softmax.Control.V) (kk : Fin 4) (acc : List Value) :
    EStep p L g nB n ⟨.total sk, v, kk, acc⟩ := by
  cases sk <;> estep_tac

theorem eb_up (sk : Epilogue.Scan) (j : Fin 5) (v : Softmax.Control.V) (kk : Fin 4)
    (acc : List Value) :
    EStep p L g nB n ⟨.up sk j, v, kk, acc⟩ := by
  cases sk <;> estep_tac

theorem eb_vote (l : Bool) (v : Softmax.Control.V) (kk : Fin 4) (acc : List Value) :
    EStep p L g nB n ⟨.vote l, v, kk, acc⟩ := by
  cases l <;> estep_tac

theorem eb_pre (l : Bool) (v : Softmax.Control.V) (kk : Fin 4) (acc : List Value) :
    EStep p L g nB n ⟨.pre l, v, kk, acc⟩ := by
  cases l <;> estep_tac

theorem eb_tiles (l : Bool) (v : Softmax.Control.V) (kk : Fin 4) (acc : List Value) :
    EStep p L g nB n ⟨.tiles l, v, kk, acc⟩ := by
  cases l <;> estep_tac

theorem eb_wend (l : Bool) (v : Softmax.Control.V) (kk : Fin 4) (acc : List Value) :
    EStep p L g nB n ⟨.wend l, v, kk, acc⟩ := by
  cases l <;> estep_tac

theorem eb_barEnd (l : Bool) (v : Softmax.Control.V) (kk : Fin 4) (acc : List Value) :
    EStep p L g nB n ⟨.barEnd l, v, kk, acc⟩ := by
  cases l <;> estep_tac

theorem eb_exit (l : Bool) (v : Softmax.Control.V) (kk : Fin 4) (acc : List Value) :
    EStep p L g nB n ⟨.exit l, v, kk, acc⟩ := by
  cases l <;> estep_tac

theorem eb_wb (b : Bool) (v : Softmax.Control.V) (kk : Fin 4) (acc : List Value) :
    EStep p L g nB n ⟨.wb b, v, kk, acc⟩ := by
  cases b <;> estep_tac

theorem eb_fence (b : Bool) (v : Softmax.Control.V) (kk : Fin 4) (acc : List Value) :
    EStep p L g nB n ⟨.fence b, v, kk, acc⟩ := by
  cases b <;> estep_tac

theorem eb_bsync (b : Bool) (v : Softmax.Control.V) (kk : Fin 4) (acc : List Value) :
    EStep p L g nB n ⟨.bsync b, v, kk, acc⟩ := by
  cases b <;> estep_tac

theorem eb_barr (b : Bool) (v : Softmax.Control.V) (kk : Fin 4) (acc : List Value) :
    EStep p L g nB n ⟨.barr b, v, kk, acc⟩ := by
  cases b <;> estep_tac

theorem eb_stat (b : Bool) (v : Softmax.Control.V) (kk : Fin 4) (acc : List Value) :
    EStep p L g nB n ⟨.stat b, v, kk, acc⟩ := by
  cases b <;> estep_tac

theorem eb_bld (b : Bool) (c : Fin 16) (v : Softmax.Control.V) (kk : Fin 4) (acc : List Value) :
    EStep p L g nB n ⟨.bld b c, v, kk, acc⟩ := by
  cases b <;> estep_tac

theorem eb_ws (r : Softmax.Rd) (v : Softmax.Control.V) (kk : Fin 4) (acc : List Value) :
    EStep p L g nB n ⟨.ws r, v, kk, acc⟩ := by
  cases r <;> estep_tac

theorem eb_narr (r : Softmax.Rd) (v : Softmax.Control.V) (kk : Fin 4) (acc : List Value) :
    EStep p L g nB n ⟨.narr r, v, kk, acc⟩ := by
  cases r <;> estep_tac

theorem eb_parr (r : Softmax.Rd) (v : Softmax.Control.V) (kk : Fin 4) (acc : List Value) :
    EStep p L g nB n ⟨.parr r, v, kk, acc⟩ := by
  cases r <;> estep_tac

theorem eb_pws (r : Softmax.Rd) (v : Softmax.Control.V) (kk : Fin 4) (acc : List Value) :
    EStep p L g nB n ⟨.pws r, v, kk, acc⟩ := by
  cases r <;> estep_tac

theorem eb_pel (r : Softmax.Rd) (v : Softmax.Control.V) (kk : Fin 4) (acc : List Value) :
    EStep p L g nB n ⟨.pel r, v, kk, acc⟩ := by
  cases r <;> estep_tac

theorem eb_parr2 (r : Softmax.Rd) (v : Softmax.Control.V) (kk : Fin 4) (acc : List Value) :
    EStep p L g nB n ⟨.parr2 r, v, kk, acc⟩ := by
  cases r <;> estep_tac

theorem eb_sld (r : Softmax.Rd) (c : Fin 4) (v : Softmax.Control.V) (kk : Fin 4)
    (acc : List Value) :
    EStep p L g nB n ⟨.sld r c, v, kk, acc⟩ := by
  cases r <;> estep_tac

theorem eb_sldw (c : Fin 4) (v : Softmax.Control.V) (kk : Fin 4)
    (acc : List Value) :
    EStep p L g nB n ⟨.sldw c, v, kk, acc⟩ := by
  estep_tac

theorem eb_pwst (r : Softmax.Rd) (q : Fin 2) (v : Softmax.Control.V) (kk : Fin 4)
    (acc : List Value) :
    EStep p L g nB n ⟨.pwst r q, v, kk, acc⟩ := by
  cases r <;> estep_tac

theorem eb_pst_first0 (v : Softmax.Control.V) (kk : Fin 4) (acc : List Value) :
    EStep p L g nB n ⟨.pst .first 0, v, kk, acc⟩ := by
  estep_tac

theorem eb_pst_first1 (v : Softmax.Control.V) (kk : Fin 4) (acc : List Value) :
    EStep p L g nB n ⟨.pst .first 1, v, kk, acc⟩ := by
  estep_tac

theorem eb_pst_first2 (v : Softmax.Control.V) (kk : Fin 4) (acc : List Value) :
    EStep p L g nB n ⟨.pst .first 2, v, kk, acc⟩ := by
  estep_tac

theorem eb_pst_first3 (v : Softmax.Control.V) (kk : Fin 4) (acc : List Value) :
    EStep p L g nB n ⟨.pst .first 3, v, kk, acc⟩ := by
  estep_tac

theorem eb_pst_bias0 (v : Softmax.Control.V) (kk : Fin 4) (acc : List Value) :
    EStep p L g nB n ⟨.pst .bias 0, v, kk, acc⟩ := by
  estep_tac

theorem eb_pst_bias1 (v : Softmax.Control.V) (kk : Fin 4) (acc : List Value) :
    EStep p L g nB n ⟨.pst .bias 1, v, kk, acc⟩ := by
  estep_tac

theorem eb_pst_bias2 (v : Softmax.Control.V) (kk : Fin 4) (acc : List Value) :
    EStep p L g nB n ⟨.pst .bias 2, v, kk, acc⟩ := by
  estep_tac

theorem eb_pst_bias3 (v : Softmax.Control.V) (kk : Fin 4) (acc : List Value) :
    EStep p L g nB n ⟨.pst .bias 3, v, kk, acc⟩ := by
  estep_tac

theorem eb_pst_plain0 (v : Softmax.Control.V) (kk : Fin 4) (acc : List Value) :
    EStep p L g nB n ⟨.pst .plain 0, v, kk, acc⟩ := by
  estep_tac

theorem eb_pst_plain1 (v : Softmax.Control.V) (kk : Fin 4) (acc : List Value) :
    EStep p L g nB n ⟨.pst .plain 1, v, kk, acc⟩ := by
  estep_tac

theorem eb_pst_plain2 (v : Softmax.Control.V) (kk : Fin 4) (acc : List Value) :
    EStep p L g nB n ⟨.pst .plain 2, v, kk, acc⟩ := by
  estep_tac

theorem eb_pst_plain3 (v : Softmax.Control.V) (kk : Fin 4) (acc : List Value) :
    EStep p L g nB n ⟨.pst .plain 3, v, kk, acc⟩ := by
  estep_tac

theorem eb_pwend_first (v : Softmax.Control.V) (kk : Fin 4) (acc : List Value) :
    EStep p L g nB n ⟨.pwend .first, v, kk, acc⟩ := by
  intro d' pc kd C hev hpc hub hn hnB hd hd'
  have h0 : (∃ f, kd = .ub f) ↔ False := ⟨fun ⟨f, h⟩ => hub f h, False.elim⟩
  simp only at hpc hd hd' ⊢
  subst hpc
  simp only [Softmax.Control.Ev] at hev
  obtain ⟨ok, rfl⟩ := hev
  cases ok <;> estep_core2

theorem eb_pwend_bias (v : Softmax.Control.V) (kk : Fin 4) (acc : List Value) :
    EStep p L g nB n ⟨.pwend .bias, v, kk, acc⟩ := by
  intro d' pc kd C hev hpc hub hn hnB hd hd'
  have h0 : (∃ f, kd = .ub f) ↔ False := ⟨fun ⟨f, h⟩ => hub f h, False.elim⟩
  simp only at hpc hd hd' ⊢
  subst hpc
  simp only [Softmax.Control.Ev] at hev
  obtain ⟨ok, rfl⟩ := hev
  cases ok <;> estep_core2

theorem eb_pwend_plain (v : Softmax.Control.V) (kk : Fin 4) (acc : List Value) :
    EStep p L g nB n ⟨.pwend .plain, v, kk, acc⟩ := by
  intro d' pc kd C hev hpc hub hn hnB hd hd'
  have h0 : (∃ f, kd = .ub f) ↔ False := ⟨fun ⟨f, h⟩ => hub f h, False.elim⟩
  simp only at hpc hd hd' ⊢
  subst hpc
  simp only [Softmax.Control.Ev] at hev
  obtain ⟨ok, rfl⟩ := hev
  cases ok <;> estep_core2

theorem eb_fin0 (v : Softmax.Control.V) (kk : Fin 4) (acc : List Value) :
    EStep p L g nB n ⟨.fin 0, v, kk, acc⟩ := by
  estep_tac

theorem eb_fin1 (v : Softmax.Control.V) (kk : Fin 4) (acc : List Value) :
    EStep p L g nB n ⟨.fin 1, v, kk, acc⟩ := by
  estep_tac

/-- **One step of the election and warp-barrier count**, from every softmax state. -/
theorem estep (d : Softmax.Control.D) : EStep p L g nB n d := by
  rcases d with ⟨site, v, kk, acc⟩
  cases site with
  | setmax => exact eb_setmax v kk acc
  | bar1 => exact eb_bar1 v kk acc
  | word sk => exact eb_word sk v kk acc
  | down sk => exact eb_down sk v kk acc
  | up sk j => exact eb_up sk j v kk acc
  | total sk => exact eb_total sk v kk acc
  | vote l => exact eb_vote l v kk acc
  | pre l => exact eb_pre l v kk acc
  | tiles l => exact eb_tiles l v kk acc
  | q0 => exact eb_q0 v kk acc
  | q1 => exact eb_q1 v kk acc
  | uk => exact eb_uk v kk acc
  | wq => exact eb_wq v kk acc
  | ws r => exact eb_ws r v kk acc
  | sld r c => exact eb_sld r c v kk acc
  | sldw c => exact eb_sldw c v kk acc
  | wb b => exact eb_wb b v kk acc
  | bld b c => exact eb_bld b c v kk acc
  | fence b => exact eb_fence b v kk acc
  | bsync b => exact eb_bsync b v kk acc
  | barr b => exact eb_barr b v kk acc
  | stat b => exact eb_stat b v kk acc
  | narr r => exact eb_narr r v kk acc
  | pst r q =>
    cases r <;> fin_cases q
    · exact eb_pst_first0 v kk acc
    · exact eb_pst_first1 v kk acc
    · exact eb_pst_first2 v kk acc
    · exact eb_pst_first3 v kk acc
    · exact eb_pst_bias0 v kk acc
    · exact eb_pst_bias1 v kk acc
    · exact eb_pst_bias2 v kk acc
    · exact eb_pst_bias3 v kk acc
    · exact eb_pst_plain0 v kk acc
    · exact eb_pst_plain1 v kk acc
    · exact eb_pst_plain2 v kk acc
    · exact eb_pst_plain3 v kk acc
  | pwst r q => exact eb_pwst r q v kk acc
  | parr r => exact eb_parr r v kk acc
  | pws r => exact eb_pws r v kk acc
  | pel r => exact eb_pel r v kk acc
  | parr2 r => exact eb_parr2 r v kk acc
  | pwend r =>
    cases r
    · exact eb_pwend_first v kk acc
    · exact eb_pwend_bias v kk acc
    · exact eb_pwend_plain v kk acc
  | fin q =>
    fin_cases q
    · exact eb_fin0 v kk acc
    · exact eb_fin1 v kk acc
  | finarr => exact eb_finarr v kk acc
  | wend l => exact eb_wend l v kk acc
  | barEnd l => exact eb_barEnd l v kk acc
  | exit l => exact eb_exit l v kk acc

end Step

/-! ## Counting the warp collectives -/

/-- The elections and warp barriers of thread `g` before its event `k`. -/
abbrev ebc (X : Execution) (g k : Nat) : Nat := ((X.tr g).take k).countP isEB

theorem countP_wc (l : List Event) :
    l.countP isWarpColl =
      l.countP Execution.isShfl + l.countP TraceScan.isVoteE + l.countP isEB := by
  induction l with
  | nil => simp
  | cons e l ih =>
    simp only [List.countP_cons, ih]
    obtain ⟨pc, k⟩ := e
    cases k <;> simp [isWarpColl, Execution.isShfl, TraceScan.isVoteE, isEB] <;> omega

/-! ## The startup of warp 0 -/

/-- The election block of each of warp 0's 34 mbarrier initializations. -/
@[expose] def blkL : List Nat :=
  [0, 0, 1, 1, 2, 2, 2, 3, 3, 3, 4, 4, 5, 5, 6, 6, 7, 7, 8, 8, 9, 9, 10, 10, 11, 11, 12, 12,
    13, 13, 14, 14, 15, 15]

/-- The elections of warp 0 before a startup site. -/
@[expose] def elS : Startup.Site → Nat
  | .sh _ => 0
  | .elect j => j.val
  | .init n => blkL.getD n.val 0 + 1
  | _ => 16

/-- The shuffles before a startup site. -/
@[expose] def shS : Startup.Site → Nat
  | .sh j => j.val
  | _ => 3

/-- The site after an initialization of warp 0. -/
@[expose] def initNext (n : Fin 34) : Startup.Site :=
  match Startup.initSucc n with
  | .elect j => Startup.afterSite j
  | s => s

private theorem st_tab1 :
    ∀ j : Fin 16, elS (Startup.firstInit j) = j.val + 1 ∧ shS (Startup.firstInit j) = 3 := by
  decide

private theorem st_tab2 :
    ∀ j : Fin 16, elS (Startup.afterSite j) = j.val + 1 ∧ shS (Startup.afterSite j) = 3 := by
  decide

private theorem st_tab3 :
    ∀ n : Fin 34, elS (initNext n) = elS (.init n) ∧ shS (initNext n) = 3 := by
  decide

private theorem afterBlock0 (x1 x2 : BitVec 64) (s : Startup.Site) (j : Fin 16) :
    (Startup.afterBlock ⟨s, x1, x2, 0⟩ j).site = Startup.afterSite j := by
  unfold Startup.afterBlock
  split_ifs with h
  · simp only at h; exact absurd h (by decide)
  · rfl

private theorem enterOf_site (s : Startup.D) : ∃ r, (Startup.enterOf s).site = .enter r := by
  unfold Startup.enterOf; split_ifs <;> exact ⟨_, rfl⟩

/-- **One startup step of warp 0**: the elections and shuffles before the next site. -/
private theorem st_step {L : Launch} {g : Nat} {s s' : Startup.D} {e : Event}
    (hn : Startup.succ L g s e = some (some s')) (hE : Startup.Ev L g s e)
    (hub : ∀ f, e.kind ≠ .ub f) (hx : (∀ j, s.site ≠ .sh j) → s.x3 = 0)
    (hx' : (∀ j, s'.site ≠ .sh j) → (∀ r, s'.site ≠ .enter r) → s'.x3 = 0) :
    elS s'.site = elS s.site + (if isEB e then 1 else 0) ∧
      shS s'.site = shS s.site + (if Execution.isShfl e then 1 else 0) := by
  obtain ⟨pc, kd⟩ := e
  rcases s with ⟨site, x1, x2, x3⟩
  cases site with
  | sh j =>
    simp only [Startup.Ev] at hE
    have hk : ∃ md a b c v ok, kd = .shfl md a b c v ok := by
      rcases j with ⟨_ | _ | _ | j, hj⟩
      · obtain ⟨r, ok, h⟩ := hE; exact ⟨_, _, _, _, _, _, h⟩
      · obtain ⟨r, ok, h⟩ := hE; exact ⟨_, _, _, _, _, _, h⟩
      · obtain ⟨r, ok, h⟩ := hE; exact ⟨_, _, _, _, _, _, h⟩
      · omega
    obtain ⟨md, a, b, c, v, ok, rfl⟩ := hk
    simp only [Startup.succ, Startup.word32] at hn
    split at hn
    · rename_i x
      simp only [Option.some.injEq] at hn
      fin_cases j
      · subst hn; simp [elS, shS, isEB, Execution.isShfl]
      · subst hn; simp [elS, shS, isEB, Execution.isShfl]
      · simp only at hn
        split_ifs at hn with hx0
        · subst hn
          exfalso
          have := hx' (fun j h => by cases h) (fun r h => by cases h)
          simp only at this
          subst this
          exact absurd hx0 (by decide)
        · subst hn; simp [elS, shS, isEB, Execution.isShfl]
    · cases hn
  | elect j =>
    simp only [Startup.Ev] at hE
    rcases hE with ⟨inst, ld, -, h⟩ | ⟨f, h⟩
    · subst h
      have h3 : x3 = 0 := hx (fun j h => by cases h)
      subst h3
      simp only [Startup.succ, Option.some.injEq] at hn
      split_ifs at hn
      · subst hn
        obtain ⟨h1, h2⟩ := st_tab1 j
        exact ⟨by rw [h1]; rfl, by rw [h2]; rfl⟩
      · subst hn
        obtain ⟨h1, h2⟩ := st_tab2 j
        rw [afterBlock0]
        exact ⟨by rw [h1]; rfl, by rw [h2]; rfl⟩
    · exact absurd h (hub f)
  | init n =>
    simp only [Startup.Ev] at hE
    have hk : isEB ⟨pc, kd⟩ = false ∧ Execution.isShfl ⟨pc, kd⟩ = false := by
      rcases hE with ⟨l, c, h⟩ | ⟨f, h⟩
      · subst h; exact ⟨rfl, rfl⟩
      · exact absurd h (hub f)
    rw [hk.1, hk.2]
    have h3 : x3 = 0 := hx (fun j h => by cases h)
    subst h3
    have ht := st_tab3 n
    simp only [Startup.succ] at hn
    split at hn
    · rename_i j hj
      simp only [Option.some.injEq] at hn
      subst hn
      rw [afterBlock0]
      simp only [initNext, hj] at ht
      simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      exact ⟨ht.1, ht.2.trans rfl⟩
    · rename_i s0 hs0
      simp only [Option.some.injEq] at hn
      subst hn
      have ht' : initNext n = Startup.initSucc n := by
        unfold initNext
        split
        · rename_i j hj; exact absurd hj (hs0 j)
        · rfl
      rw [ht'] at ht
      simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      exact ⟨ht.1, ht.2.trans rfl⟩
  | fence =>
    simp only [Startup.Ev] at hE
    subst hE
    simp only [Startup.succ, Option.some.injEq] at hn
    subst hn
    simp [elS, shS, isEB, Execution.isShfl]
  | bar =>
    simp only [Startup.Ev] at hE
    subst hE
    simp only [Startup.succ, Option.some.injEq] at hn
    subst hn
    obtain ⟨r, hr⟩ := enterOf_site ⟨.bar, x1, x2, x3⟩
    rw [hr]
    simp [elS, shS, isEB, Execution.isShfl]
  | enter r => simp [Startup.succ] at hn


variable {p : Params} {L : Launch} {m : Mem0} {X : Execution}

/-- **The startup counts of warp 0**: the elections and shuffles before a startup state. -/
theorem st_inv0 (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (hub : ¬ HasUb X) {g : Nat} (hg : g < L.threads) (hw : warp L g = 0) :
    ∀ k s, Frame.stateAt (ctl p L) X g k = some (some (.inl s)) →
      ebc X g k = elS s.site ∧ TraceScan.shc X g k = shS s.site := by
  have hx : ∀ {k s}, Frame.stateAt (ctl p L) X g k = some (some (.inl s)) →
      (∀ j, s.site ≠ .sh j) → s.x3 = 0 := by
    intro k s h hs
    have := (words hp hX hg h).2.2.1 hs
    rw [this, hw]; rfl
  intro k
  induction k with
  | zero =>
    intro s h
    rw [stateAt_zero_br] at h
    simp only [Option.some.injEq, Sum.inl.injEq] at h
    subst h
    simp [ebc, elS, shS]
  | succ k ih =>
    intro s h
    rcases step_of h with ⟨hl, h'⟩ | ⟨σ, e, hσ, he, hn⟩
    · have := ih s h'
      simp only [ebc, TraceScan.shc] at this ⊢
      rw [List.take_of_length_le (show (X.tr g).length ≤ k + 1 by omega),
        ← List.take_of_length_le hl]
      exact this
    cases σ with
    | inr a =>
      obtain ⟨i, d⟩ := a
      exact (br_next_inr_inl hn).elim
    | inl s0 =>
      have hn' := (br_next_inl_inl hn).1
      have hue := Time.noUb_get hub he
      have hE := start_ev hp hX he hue hσ
      obtain ⟨h1, h2⟩ := st_step hn' hE hue (hx hσ) (fun hs _ => hx h hs)
      obtain ⟨i1, i2⟩ := ih s0 hσ
      simp only [ebc, TraceScan.shc] at i1 i2 ⊢
      rw [countP_succ he, countP_succ he, i1, i2, h1, h2]
      exact ⟨rfl, rfl⟩

/-- The startup's elections of warp `w`. -/
@[expose] def E0 (w : Nat) : Nat := if w = 0 then 16 else 0

private theorem okM_eb {e : Event} (h1 : okM e = true) (h2 : isElF e = false) :
    isEB e = false := by
  obtain ⟨pc, k⟩ := e
  cases k <;> simp_all [okM, isElF, isEB]

/-- **The elections of a lane at its role's entry**: warp 0's sixteen. -/
theorem entry_eb (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (hub : ¬ HasUb X) {g : Nat} (hg : g < L.threads) {i : Role} {k : Nat} {s : Startup.D}
    {e : Event} (hσ : Frame.stateAt (ctl p L) X g k = some (some (.inl s)))
    (he : X.get (g, k) = some e)
    (h1 : Frame.stateAt (ctl p L) X g (k + 1) =
      some (some (.inr ⟨i, (roleCtl p L g i).init⟩))) :
    ebc X g (k + 1) = E0 (warp L g) := by
  by_cases hw : warp L g = 0
  · simp only [E0, hw, ↓reduceIte]
    rcases step_of h1 with ⟨hl, -⟩ | ⟨σ, e', hσ', he', hn⟩
    · have := (List.getElem?_eq_some_iff.mp he).1
      change k < (X.tr g).length at this
      omega
    rw [hσ] at hσ'
    obtain rfl := Option.some.inj (Option.some.inj hσ').symm
    rw [he] at he'
    obtain rfl := Option.some.inj he'
    obtain ⟨s', hn', hx, -⟩ := br_next_inl_inr hn
    have hent : ∃ r, s'.site = .enter r := by
      unfold exit at hx; split at hx
      · exact ⟨_, by assumption⟩
      · cases hx
    obtain ⟨r, hr⟩ := hent
    have hue := Time.noUb_get hub he
    have hE := start_ev hp hX he hue hσ
    have hx3 : (∀ j, s.site ≠ .sh j) → s.x3 = 0 := by
      intro hs
      have := (words hp hX hg hσ).2.2.1 hs
      rw [this, hw]; rfl
    obtain ⟨h1, -⟩ := st_step hn' hE hue hx3 (fun _ h => absurd hr (h r))
    obtain ⟨i1, -⟩ := st_inv0 hp hX hub hg hw k s hσ
    simp only [ebc] at i1 ⊢
    rw [countP_succ he, i1, ← h1, hr]
    rfl
  · simp only [E0, hw, ↓reduceIte]
    apply countP_zero
    intro j hj f hf
    obtain ⟨sj, hsj⟩ := inl_le (R := roleCtl p L) hσ (show j ≤ k by omega)
    obtain ⟨a1, a2, -⟩ := start_kind0 hp hX hub hg hw hsj hf
    exact okM_eb a1 a2


section Inv
open TraceSoft TraceScan TraceSched
variable {S : CollSched L}

/-- **The election and warp-barrier invariant** at a softmax state before an event. -/
@[expose] def EInv (p : Params) (L : Launch) (X : Execution) (g : Nat) (d : Softmax.Control.D)
    (k : Nat) : Prop :=
  k < (X.tr g).length →
    ebc X g k = E0 (warp L g) + ebAt (nBOf p L g) (nOf p L g) d.site d.k (ctOf L X g k).C

theorem einv (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (hub : ¬ HasUb X) (hI : InputWords p X) (hU : UsedKWords p X) (hS : SoftSched p L S)
    {g : Nat} (hrb : ∀ k, RecvBefore L X S g k) (hg : g < L.threads)
    (hr : Role.ofWarp (Thread.warp L g) = .softmax) :
    ∀ k (d : Softmax.Control.D), k ≤ (X.tr g).length →
      Frame.stateAt (Thread.ctl p L) X g k = some (some (.inr ⟨.softmax, d⟩)) →
      EInv p L X g d k := by
  refine Thread.lift (R := Thread.roleCtl p L) (i := .softmax) (fun d k => EInv p L X g d k)
    ?_ ?_
  · intro k s e hσ he h1 _
    rw [entry_eb hp hX hub hg hσ he h1]
    change _ = _ + ebAt _ _ Softmax.Site.setmax 0 _
    simp [ebAt, rk, lateS, finB]
  · intro k d e d' hσ hP he hn hk1
    change Softmax.Control.succ p L g d e = some (some d') at hn
    have hk : k < (X.tr g).length := (List.getElem?_eq_some_iff.mp he).1
    have hue := Thread.not_last hX he hk1
    have hb := hP hk
    have hσ' : Frame.stateAt (Thread.ctl p L) X g (k + 1) =
        some (some (.inr ⟨.softmax, d'⟩)) := by
      rw [Thread.step_role (R := Thread.roleCtl p L) hσ he]
      change (Softmax.Control.succ p L g d e).map _ = _
      rw [hn]; rfl
    have hC : (ctOf L X g (k + 1)).C =
        (ctOf L X g k).C + b2n (okPoll (Softmax.bl L g 192) e) := by
      rw [ctOf_succ he]; rfl
    obtain ⟨t0, ins, o, hat, hinv, hc, hf⟩ := Thread.fires hp hX he hue hσ
    have hev := Softmax.Control.shape hp hg hat hinv.1 hc hf
    have hpc := PTX.Proof.fires_event_pc hf
    have hrf := rf_at hp hX hI hU hS hrb hg hr hk hσ
    have hrf' := rf_at hp hX hI hU hS hrb hg hr hk1 hσ'
    obtain ⟨pc, kd⟩ := e
    rw [hC] at hrf' ⊢
    have h1 := estep d d' pc kd (ctOf L X g k).C hev hpc hue hn nB_le hrf hrf'
    simp only [ebc] at hb ⊢
    rw [Thread.countP_succ he, h1, hb]
    simp only [b2n]
    omega

end Inv


/-! ## The static parts -/

/-- The rounds of CTA `c`'s tile (`0` without a tile). -/
@[expose] def nC (p : Params) (L : Launch) (c : Nat) : Nat :=
  match Thread.tileMap p L c with
  | some t => t.n
  | none => 0

/-- **The softmax warps' static parts**: the startup's three shuffles (and warp 0's sixteen
elections), the scheduler's first pass, a warp barrier and an election per round, the second
pass. -/
@[expose] def softF (p : Params) (L : Launch) (key : Nat × Nat) (n : Nat) : CollShape :=
  if n < 3 then .shfl .idx 0 31
  else if n < 3 + E0 key.2 then .elect 4294967295
  else if n - E0 key.2 - 3 < TraceScan.passLen p key.1 false then
    scanShape p key.1 false (n - E0 key.2 - 3)
  else if n - E0 key.2 - 3 - TraceScan.passLen p key.1 false < 2 * nC p L key.1 then
    (if (n - E0 key.2 - 3 - TraceScan.passLen p key.1 false) % 2 = 0 then .warpBar 4294967295
      else .elect 4294967295)
  else scanShape p key.1 true (n - E0 key.2 - 3 - TraceScan.passLen p key.1 false -
    2 * nC p L key.1)

theorem softF_full (p : Params) (L : Launch) : FullF (softF p L) := by
  intro c n
  unfold softF
  split_ifs
  all_goals first | trivial | exact scanShape_full ..

private theorem softF_start {key : Nat × Nat} {n : Nat} (h : n < 3) :
    softF p L key n = .shfl .idx 0 31 := by
  simp [softF, h]

private theorem softF_el0 {key : Nat × Nat} {j : Nat} (hw : key.2 = 0) (hj : j < 16) :
    softF p L key (3 + j) = .elect 4294967295 := by
  simp [softF, E0, hw, show 3 + j < 3 + 16 by omega]

private theorem softF_first {key : Nat × Nat} {o : Nat}
    (ho : o < TraceScan.passLen p key.1 false) :
    softF p L key (3 + o + E0 key.2) = scanShape p key.1 false o := by
  unfold softF
  simp only [show ¬ 3 + o + E0 key.2 < 3 by omega, show ¬ 3 + o + E0 key.2 < 3 + E0 key.2 by
    omega, show 3 + o + E0 key.2 - E0 key.2 - 3 = o by omega, ho, ↓reduceIte]

private theorem softF_mid {key : Nat × Nat} {i : Nat} (hi : i < 2 * nC p L key.1) :
    softF p L key (3 + TraceScan.passLen p key.1 false + E0 key.2 + i) =
      if i % 2 = 0 then .warpBar 4294967295 else .elect 4294967295 := by
  unfold softF
  generalize TraceScan.passLen p key.1 false = P at *
  simp only [show ¬ 3 + P + E0 key.2 + i < 3 by omega,
    show ¬ 3 + P + E0 key.2 + i < 3 + E0 key.2 by omega,
    show ¬ 3 + P + E0 key.2 + i - E0 key.2 - 3 < P by omega,
    show 3 + P + E0 key.2 + i - E0 key.2 - 3 - P = i by omega, hi, ↓reduceIte]

private theorem softF_late {key : Nat × Nat} (o : Nat) :
    softF p L key (3 + TraceScan.passLen p key.1 false + E0 key.2 + 2 * nC p L key.1 + o) =
      scanShape p key.1 true o := by
  unfold softF
  generalize TraceScan.passLen p key.1 false = P
  generalize nC p L key.1 = N
  simp only [show ¬ 3 + P + E0 key.2 + 2 * N + o < 3 by omega,
    show ¬ 3 + P + E0 key.2 + 2 * N + o < 3 + E0 key.2 by omega,
    show ¬ 3 + P + E0 key.2 + 2 * N + o - E0 key.2 - 3 < P by omega,
    show ¬ 3 + P + E0 key.2 + 2 * N + o - E0 key.2 - 3 - P < 2 * N by omega,
    show 3 + P + E0 key.2 + 2 * N + o - E0 key.2 - 3 - P - 2 * N = o by omega, ↓reduceIte]

/-! ## The softmax role's warp collectives -/

/-- A softmax election or warp barrier is a round's warp barrier (`pws`) or election (`pel`). -/
private theorem eb_site {g : Nat} {d : Softmax.Control.D} {e : Event}
    (hev : Softmax.Control.Ev p L g d e) (hub : ∀ f, e.kind ≠ .ub f) (hc : isEB e = true) :
    (∃ r, d.site = .pws r ∧ kindShape e.kind = some (.warpBar 4294967295)) ∨
      (∃ r, d.site = .pel r ∧ kindShape e.kind = some (.elect 4294967295)) := by
  obtain ⟨pc, kd⟩ := e
  cases kd <;> simp only [isEB, Bool.false_eq_true] at hc
  all_goals
    rcases d with ⟨site, v, k, acc⟩
    cases site <;> simp [Softmax.Control.Ev, Softmax.rdOrUb, Softmax.tcLdOrUb] at hev
  · exact Or.inl ⟨_, rfl, by simp [kindShape, hev]⟩
  · exact Or.inr ⟨_, rfl, by simp [kindShape, hev.2]⟩


/-- A softmax shuffle or ballot is at a scan site of the pass `lateS`. -/
private theorem scan_soft {g : Nat} {d : Softmax.Control.D} {e : Event}
    (hev : Softmax.Control.Ev p L g d e)
    (hc : Execution.isShfl e = true ∨ TraceScan.isVoteE e = true) :
    TraceSoft.rk d.site = none ∧ finB d.site = false ∧
      TraceSoft.lateS d.site = TraceScan.Corr.eLate (TraceSoft.siteE d.site) := by
  obtain ⟨pc, kd⟩ := e
  rcases hc with hc | hc <;> cases kd <;>
    simp only [Execution.isShfl, TraceScan.isVoteE, Bool.false_eq_true] at hc
  all_goals
    rcases d with ⟨site, v, k, acc⟩
    cases site <;> simp [Softmax.Control.Ev, Softmax.rdOrUb, Softmax.tcLdOrUb] at hev
  all_goals simp [TraceSoft.rk, finB, TraceSoft.lateS, TraceSoft.siteE, TraceScan.Corr.eLate]

section Role
open TraceSoft TraceScan TraceSched
variable {S : CollSched L}

/-- **A softmax lane's warp collective at a role state** has the static part `softF` of its
counts. -/
theorem soft_role (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (hub : ¬ HasUb X) (hI : InputWords p X) (hU : UsedKWords p X) (hS : SoftSched p L S)
    {g : Nat} (hg : g < L.threads) (hr : Role.ofWarp (warp L g) = .softmax)
    (hrb : ∀ k, RecvBefore L X S g k) {k : Nat} {d : Softmax.Control.D} {e : Event}
    (hσ : Frame.stateAt (ctl p L) X g k = some (some (.inr ⟨.softmax, d⟩)))
    (he : X.get (g, k) = some e) (hc : isWarpColl e = true) :
    kindShape e.kind = some (softF p L (NextLag.wkey L g) (shc X g k + vtc X g k + ebc X g k)) := by
  have hk : k < (X.tr g).length := (List.getElem?_eq_some_iff.mp he).1
  have hue := Time.noUb_get hub he
  obtain ⟨hF, hevS, hEvE⟩ := fits_at hp hX hI hS hg hr hσ (hrb k) he hue
  have hEI := einv hp hX hub hI hU hS hrb hg hr k d hk.le hσ hk
  rw [hEI]
  change kindShape e.kind = some (softF p L (g / L.block, warp L g) _)
  have hN : nOf p L g = nC p L (g / L.block) := rfl
  cases hb : isEB e
  · have hc' : Execution.isShfl e = true ∨ isVoteE e = true := by
      obtain ⟨pc, kd⟩ := e
      cases kd <;> simp_all [isWarpColl, Execution.isShfl, isVoteE, isEB]
    obtain ⟨hrk, hfin, hlate⟩ := scan_soft hevS hc'
    have hev := evE_ev hevS hc' hEvE
    obtain ⟨o, h1, h2, hshape⟩ := scan_pos hp hF hev hc
    have hsE : (toE d).site = siteE d.site := rfl
    rw [hsE] at h1 h2 hshape
    rw [hshape]
    simp only [ebAt, hrk, hfin, Bool.or_false, hlate]
    cases hl : Corr.eLate (siteE d.site)
    · obtain ⟨h1a, h1b⟩ := h1 hl
      simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      rw [h1a, show 3 + o + E0 (warp L g) = 3 + o + E0 (g / L.block, warp L g).2 from rfl,
        softF_first (key := (g / L.block, warp L g)) h1b]
    · have h2a := h2 hl
      simp only [↓reduceIte]
      rw [h2a, hN, show 3 + passLen p (g / L.block) false + o + (E0 (warp L g) +
        2 * nC p L (g / L.block)) = 3 + passLen p (g / L.block, warp L g).1 false +
          E0 (g / L.block, warp L g).2 + 2 * nC p L (g / L.block, warp L g).1 + o by
          simp only; omega, softF_late (key := (g / L.block, warp L g))]
  · have hrf := rf_at hp hX hI (hU) hS hrb hg hr hk hσ
    have hlen : ∀ r, (d.site = .pws r ∨ d.site = .pel r) →
        shc X g k + vtc X g k = 3 + passLen p (g / L.block) false := by
      intro r hs
      refine ready_len hp hF ?_
      change siteE d.site = _
      rcases hs with hs | hs <;> rw [hs] <;> rfl
    rcases eb_site hevS hue hb with ⟨r, hs, hsh⟩ | ⟨r, hs, hsh⟩
    · rw [hsh]
      have hR := hrf.1 r (by rw [hs]; rfl)
      have hl := hlen r (.inl hs)
      simp only [ebAt, hs, rk, ebOff, Nat.add_zero]
      rw [show shc X g k + vtc X g k + (E0 (warp L g) + 2 * ((ctOf L X g k).C - 1)) =
        3 + passLen p (g / L.block, warp L g).1 false + E0 (g / L.block, warp L g).2 +
          2 * ((ctOf L X g k).C - 1) by simp only; omega,
        softF_mid (key := (g / L.block, warp L g)) (by rw [← hN]; omega)]
      simp
    · rw [hsh]
      have hR := hrf.1 r (by rw [hs]; rfl)
      have hl := hlen r (.inr hs)
      simp only [ebAt, hs, rk, ebOff]
      rw [show shc X g k + vtc X g k + (E0 (warp L g) + (2 * ((ctOf L X g k).C - 1) + 1)) =
        3 + passLen p (g / L.block, warp L g).1 false + E0 (g / L.block, warp L g).2 +
          (2 * ((ctOf L X g k).C - 1) + 1) by simp only; omega,
        softF_mid (key := (g / L.block, warp L g)) (by rw [← hN]; omega)]
      simp

/-- **A warp collective of warp 0 at a startup state**: its shuffles, then its sixteen
elections. -/
theorem start_soft0 (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (hub : ¬ HasUb X) {g : Nat} (hg : g < L.threads) (hw0 : warp L g = 0) {k : Nat}
    {s : Startup.D} {e : Event}
    (hσ : Frame.stateAt (ctl p L) X g k = some (some (.inl s)))
    (he : X.get (g, k) = some e) (hc : isWarpColl e = true) :
    kindShape e.kind = some (softF p L (NextLag.wkey L g) (shc X g k + vtc X g k + ebc X g k)) := by
  have hnu := Time.noUb_get hub he
  have hE := start_ev hp hX he hnu hσ
  have hx := inl_exit (R := roleCtl p L) hσ
  have hv0 : vtc X g k = 0 := by
    have h1 := TraceStart.start_countP hp hX hg hσ isVoteE
      (fun j e _ hk => by
        rcases hk with ⟨_, _, _, _, _, _, h⟩ | ⟨_, _, h⟩ | ⟨_, h, -⟩ | h | h <;>
          obtain ⟨pc, kd⟩ := e <;> simp only at h <;> subst h <;> rfl)
      (fun e x h => by obtain ⟨pc, kd⟩ := e; simp only at h; subst h; rfl)
    have h2 := countP_mono (X := X) (g := g) isVoteE (show k ≤ k + 1 by omega)
    simp only [vtc]
    omega
  obtain ⟨i1, i2⟩ := st_inv0 hp hX hub hg hw0 k s hσ
  rw [hv0, i1, i2]
  have hkey : (NextLag.wkey L g).2 = 0 := hw0
  obtain ⟨pc, kd⟩ := e
  obtain ⟨site, x1, x2, x3⟩ := s
  cases site with
  | sh j =>
    simp only [shS, elS, Nat.add_zero]
    rw [softF_start (by omega)]
    rcases j with ⟨_ | _ | _ | j, hj⟩
    · obtain ⟨r, ok, h⟩ := hE; simp only at h; subst h; rfl
    · obtain ⟨r, ok, h⟩ := hE; simp only at h; subst h; rfl
    · obtain ⟨r, ok, h⟩ := hE; simp only at h; subst h; rfl
    · omega
  | elect j =>
    simp only [shS, elS, Nat.add_zero]
    rw [softF_el0 hkey j.isLt]
    rcases hE with ⟨inst, ld, -, h⟩ | ⟨f, h⟩
    · simp only at h; subst h; rfl
    · exact absurd h (hnu f)
  | init n =>
    exfalso
    rcases hE with ⟨l, c, h⟩ | ⟨f, h⟩
    · simp only at h; subst h; cases hc
    · exact hnu f h
  | fence => have h : kd = .fenceMbarInit := hE; subst h; cases hc
  | bar => have h : kd = .bar 0 none .sync := hE; subst h; cases hc
  | enter r => simp [exit] at hx

end Role

open TraceSoft TraceScan TraceSched in
/-- **The softmax warps' share of `WarpRec`.** -/
theorem soft_warpRole (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (hub : ¬ HasUb X) {S : CollSched L}
    (hS : SoftSched p L S) (hrb : ∀ g < L.threads, ∀ k, RecvBefore L X S g k) :
    WarpRole p L X .softmax (softF p L) := by
  intro g k e d hg hw hd he hc
  rw [countP_wc]
  rcases d with s | ⟨i, d⟩
  · by_cases hw0 : warp L g = 0
    · exact start_soft0 hp hX hub hg hw0 hd he hc
    · obtain ⟨h3, hsh⟩ := start_site0 hp hX hub hg hw0 hd he hc
      have he0 : ebc X g k = 0 := by
        apply countP_zero
        intro j hj f hf
        obtain ⟨sj, hsj⟩ := inl_le (R := roleCtl p L) hd hj.le
        obtain ⟨a1, a2, -⟩ := start_kind0 hp hX hub hg hw0 hsj hf
        exact okM_eb a1 a2
      change _ = some (softF p L _ (shc X g k + vtc X g k + ebc X g k))
      rw [hsh, he0, softF_start (by omega)]
  · have hi := no_stub hp hX hg hd
    rw [hw] at hi
    subst hi
    exact soft_role hp hX hub (Local.inputWords hp hX) (Local.usedKWords' hp hX) hS hg hw
      (hrb g hg) hd he hc

/-- **`WarpRec`**, the softmax, output, correction and MMA warps' shares proved, given the
loader warps'. -/
theorem warpRec_l (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (htr : Frame.Tracked (ctl p L) X) (hub : ¬ HasUb X) {S : TraceSched.CollSched L}
    {pr : Nat → Nat → Bool} (hSe : TraceScan.EpiSched p L S)
    (hSc : TraceScan.Follows L S .correction (TraceScan.Corr.corrColl p L pr)
      (TraceScan.Corr.corrTotal p L))
    (hSm : TraceScanMma.MmaSched p L S) (hSs : TraceSoft.SoftSched p L S)
    (hrb : ∀ g < L.threads, ∀ k, TraceSched.RecvBefore L X S g k)
    (hl : ∀ b, ∃ F, FullF F ∧ WarpRole p L X (.loader b) F) :
    WarpRec (ctl p L) X (NextLag.wkey L) :=
  warpRec_sl hp hX htr hub (Local.inputWords hp hX) (Local.usedKWords hp hX) hSe hSc hSm hrb
    ⟨_, softF_full p L, soft_warpRole hp hX hub hSs hrb⟩ hl

end
end PTX.Kernels.TmlFa4Fwd.Proof.CollPins

namespace PTX.Kernels.TmlFa4Fwd.Proof.CollPins
open PTX PTX.V5 PTX.V5.Progress PTX.Kernels.TmlFa4Fwd.Proof.Thread
open PTX.Kernels.TmlFa4Fwd.Proof.NextLag

noncomputable section

variable {p : Params} {L : Launch} {m : Mem0} {X : Execution}

/-- **The open next-step premises of an execution** (`Time.NextRest`) from the collective schedule
`S`: the recorded static parts (`warpRec_l`, given the loader warps'), the correction group's lag
(`corrGroupLag`, given its warp schedule, `tcgen05` and barrier-2 lags), the publication lag
(`NextColl.publishLag`), and the other roles' group lags. -/
theorem nextRest (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (htr : Frame.Tracked (ctl p L) X) (hub : ¬ HasUb X) (hf : Iface.ThreadFacts L X)
    {S : TraceSched.CollSched L} {pr : Nat → Nat → Bool} (hSe : TraceScan.EpiSched p L S)
    (hSc : TraceScan.Follows L S .correction (TraceScan.Corr.corrColl p L pr)
      (TraceScan.Corr.corrTotal p L))
    (hSm : TraceScanMma.MmaSched p L S) (hSs : TraceSoft.SoftSched p L S)
    (hrb : ∀ g < L.threads, ∀ k, TraceSched.RecvBefore L X S g k)
    (hl : ∀ b, ∃ F, FullF F ∧ WarpRole p L X (.loader b) F)
    (hccoll : ∃ (isC : ∀ g, (ctl p L g).D → Bool) (S : Nat × Nat → Nat → Nat),
      WarpSched p L X (RoleGrp L .correction) isC S ∧ ∀ c n, 0 < S c n)
    (hctc : BlockedLag p L X (RoleGrp L .correction) isTcColl (TcW X))
    (hcb2 : BlockedLag p L X (RoleGrp L .correction) (Execution.isBarId 2) (ArrW X 2))
    (hsoft : GroupLag p L X (RoleGrp L .softmax)) (hmma : GroupLag p L X (RoleGrp L .mma))
    (hepi : GroupLag p L X (RoleGrp L .epilogue))
    (hld : ∀ b, GroupLag p L X (RoleGrp L (.loader b))) : Time.NextRest p L X where
  wrec := warpRec_l hp hX htr hub hSe hSc hSm hSs hrb hl
  soft := hsoft
  corr := corrGroupLag hp hX htr hub hf hccoll hctc hcb2
  mma := hmma
  epi := hepi
  ld := hld
  pub := NextColl.publishLag hp hX hf htr

end
end PTX.Kernels.TmlFa4Fwd.Proof.CollPins

namespace PTX.Kernels.TmlFa4Fwd.Proof.CollPins
open PTX PTX.V5 PTX.V5.Core PTX.V5.Progress PTX.Kernels.TmlFa4Fwd.Proof.Thread
open PTX.Kernels.TmlFa4Fwd.Proof.Time PTX.Kernels.TmlFa4Fwd.Proof.Next
open PTX.Kernels.TmlFa4Fwd.Proof.NextColl PTX.Kernels.TmlFa4Fwd.Proof.NextLag

noncomputable section

variable {p : Params} {L : Launch} {m : Mem0} {X : Execution}

section GroupSoft

private theorem gs_warp8 {g : Nat} (hG : RoleGrp L .softmax g) : warp L g < 8 := by
  unfold RoleGrp Role.ofWarp at hG
  split_ifs at hG with h1
  exact h1

/-- The event at a softmax lane's first state is its register request. -/
private theorem gs_init_req (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (hub : ¬ HasUb X) {h j : Nat} {e : Event} (hh : h < L.threads)
    (hσ : Frame.stateAt (ctl p L) X h j =
      some (some (.inr ⟨.softmax, (roleCtl p L h .softmax).init⟩)))
    (he : X.get (h, j) = some e) : SetMaxNReg.isRequest e = true := by
  have hnu := Time.noUb_get hub he
  have hE := (TraceSoft.ev_at hp hX hh he hnu hσ).1
  obtain ⟨inc, n, inst, hk⟩ := hE
  obtain ⟨pc, kd⟩ := e
  simp only at hk
  subst hk
  rfl

/-- A softmax lane at a role state before its trace's end has made its register request. -/
private theorem gs_role_req (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (hub : ¬ HasUb X) {h j : Nat} (hh : h < L.threads) (hG : RoleGrp L .softmax h)
    {i : Role} {d : (roleCtl p L h i).D}
    (hσ : Frame.stateAt (ctl p L) X h j = some (some (.inr ⟨i, d⟩)))
    (hj : j < (X.tr h).length) : 0 < (X.tr h).countP SetMaxNReg.isRequest := by
  have hi := no_stub hp hX hh hσ
  rw [hG] at hi
  subst hi
  obtain ⟨k0, hk0, s, e, -, -, h3, -⟩ := inr_entry (R := roleCtl p L) hσ
  obtain ⟨e', he'⟩ := get_of_lt (X := X) (g := h) (show k0 + 1 < (X.tr h).length by omega)
  have hq := gs_init_req hp hX hub hh h3 he'
  exact List.countP_pos_iff.mpr ⟨e', List.mem_of_getElem? he', hq⟩

/-- **A softmax lane without a register request** has not exited and is no later than the
first scan's base. -/
private theorem gs_quiet (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (ht : Frame.Tracked (ctl p L) X) (hub : ¬ HasUb X) {h : Nat} (hh : h < L.threads)
    (hG : RoleGrp L .softmax h) (h0 : (X.tr h).countP SetMaxNReg.isRequest = 0) :
    (∀ k pc, X.get (h, k) ≠ some ⟨pc, .exit⟩) ∧ threadTime (timed p L) X h ≤ scanBase := by
  have hnr : ∀ {j i} {d : (roleCtl p L h i).D},
      Frame.stateAt (ctl p L) X h j = some (some (.inr ⟨i, d⟩)) → j < (X.tr h).length →
      False := fun hσ hj => by
    have := gs_role_req hp hX hub hh hG hσ hj; omega
  refine ⟨fun k pc hk => ?_, ?_⟩
  · have hnu := Time.noUb_get hub hk
    have hkl : k < (X.tr h).length := (List.getElem?_eq_some_iff.mp hk).1
    obtain ⟨σ, hσ⟩ := followed hp hX ht hk hnu
    rcases σ with s | ⟨i, d⟩
    · exact start_not_exit (start_ev hp hX hk hnu hσ) (inl_exit (R := roleCtl p L) hσ) rfl
    · exact hnr hσ hkl
  · rcases threadTime_cases (p := p) (L := L) (X := X) (g := h) with
      ⟨σ, hσ, htt⟩ | ⟨σ, hσ, hnone, htt⟩ | htt
    · rw [htt]
      rcases σ with s | ⟨i, d⟩
      · have := startTime_le hσ; simp only [Time.time, scanBase]; omega
      · have hi := no_stub hp hX hh hσ
        rw [hG] at hi
        subst hi
        obtain ⟨k0, hk0, s, e, -, -, h3, -⟩ := inr_entry (R := roleCtl p L) hσ
        rcases Nat.lt_or_ge (k0 + 1) (X.tr h).length with hlt | hge
        · exact (hnr h3 hlt).elim
        · have hk' : k0 + 1 = (X.tr h).length := by omega
          rw [hk'] at h3
          rw [h3] at hσ
          simp only [Option.some.injEq, Sum.inr.injEq, Sigma.mk.inj_iff, heq_eq_eq, true_and]
            at hσ
          subst hσ
          simp [Time.time, roleTime, Sm.time, Sm.place, Sm.pre, Sm.endOff]
    · rw [htt]
      rcases σ with s | ⟨i, d⟩
      · have := startTime_le hσ; simp only [Time.time, scanBase]; omega
      · have hl : 0 < (X.tr h).length := by
          rcases Nat.eq_zero_or_pos (X.tr h).length with h0 | h0
          · rw [h0, Frame.stateAt_zero] at hnone; cases hnone
          · exact h0
        exact (hnr hσ (by omega)).elim
    · rw [htt]; exact Nat.zero_le _

/-- **The softmax warps' blocked register requests** (`corr_reg`'s argument): a lane of the
warp without a request is no later than `scanBase`, the blocked lane is at `bar.sync 2`
(time `scanBase + 3`). -/
theorem soft_reg (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (ht : Frame.Tracked (ctl p L) X) (hub : ¬ HasUb X) (hf : Iface.ThreadFacts L X) :
    BlockedLag p L X (RoleGrp L .softmax) SetMaxNReg.isRequest (RegWait L X) := by
  intro g h hg hG _ _ hR hw hc
  obtain ⟨pc, inc, n, inst, hreq, -⟩ := hR
  obtain ⟨k0, s, hk, h1, h3⟩ := req_entry hp hX ht (wl_roleFacts hp hX ht hf) hg hreq
  rw [hG] at h3
  have hreq' : X.get (g, (X.tr g).length - 1) = some ⟨pc, .setMaxReg inc n inst⟩ := hreq
  have hlt : (X.tr g).length - 1 < (X.tr g).length := (List.getElem?_eq_some_iff.mp hreq').1
  have hzero : ((X.tr g).take ((X.tr g).length - 1)).countP SetMaxNReg.isRequest = 0 := by
    rw [hk]
    refine TraceStart.start_countP hp hX hg h1 _ (fun j e _ hK => ?_) fun e x hx => ?_
    · rcases hK with ⟨_, _, _, _, _, _, h⟩ | ⟨_, _, h⟩ | ⟨_, h, -⟩ | h | h <;>
        simp [SetMaxNReg.isRequest, h]
    · simp [SetMaxNReg.isRequest, hx]
  rw [hzero] at hc
  have hh : h < L.threads := hw.1.2.1
  obtain ⟨hnx, hth⟩ := gs_quiet hp hX ht hub hh (roleGrp_closed hw hG) (by omega)
  refine ⟨⟨hh, noCanceled hX, fun pc' hx => hnx _ _ (exit_get hx)⟩, ?_⟩
  have hnext : ∃ d' : Softmax.Control.D, Frame.stateAt (ctl p L) X g (X.tr g).length =
      some (some (.inr ⟨.softmax, d'⟩)) ∧ d'.site = .bar1 := by
    refine ⟨?d, ?a, ?b⟩
    case a =>
      rw [show (X.tr g).length = (X.tr g).length - 1 + 1 by omega, Frame.stateAt_succ hreq', h3]
      rfl
    case b => rfl
  obtain ⟨d', hd', hs⟩ := hnext
  rw [threadTime_of hd']
  simp [Time.time, roleTime, Sm.time, Sm.place, Sm.pre, Sm.endOff, hs]
  omega

/-- A softmax lane's `bar.arrive` is its `bar.arrive 2` with 416 threads, or an arrival with 64
threads on its warp's statistics barrier. -/
theorem soft_arrive (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (ht : Frame.Tracked (ctl p L) X) (hub : ¬ HasUb X) {g k pc id : Nat} {cnt : Option Nat}
    (hG : RoleGrp L .softmax g) (he : X.get (g, k) = some ⟨pc, .bar id cnt .arrive⟩) :
    (id = 2 ∧ cnt = some 416) ∨
      (id = Iface.statId (warp L g / 4) (warp L g % 4) ∧ cnt = some 64) := by
  have hnu := Time.noUb_get hub he
  have hg := Frame.lt_of_get hX he
  rcases Thread.role_at hp hX ht he hnu hG with ⟨s, hσ⟩ | ⟨d, hσ⟩
  · rcases TraceStart.start_kind hp hX hg he hnu ⟨s, hσ⟩ with
      ⟨_, _, _, _, _, _, h⟩ | ⟨_, _, h⟩ | ⟨_, h, -⟩ | h | h <;> cases h
  · have hE := (TraceSoft.ev_at hp hX hg he hnu hσ).1
    have hn := TraceSoft.nbW_eq (L := L) (g := g) (gs_warp8 hG)
    rcases d with ⟨site, v, kk, acc⟩
    cases site <;> simp only [Softmax.Control.Ev, Softmax.rdOrUb, Softmax.tcLdOrUb] at hE
    all_goals (try casesm* _ ∨ _, Exists _)
    all_goals first
      | (simp only [Kind.bar.injEq] at hE; obtain ⟨rfl, rfl, -⟩ := hE; exact .inl ⟨rfl, rfl⟩)
      | (simp only [Kind.bar.injEq] at hE; obtain ⟨rfl, rfl, -⟩ := hE
         exact .inr ⟨hn, rfl⟩)
      | (simp only [Kind.bar.injEq] at hE; obtain ⟨-, -, h⟩ := hE; cases h)
      | (cases hE)
      | (exfalso; simp_all)

/-- **The softmax warps' `bar.arrive` lags** from barrier 2's and the statistics barriers'. -/
theorem soft_bar (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (ht : Frame.Tracked (ctl p L) X) (hub : ¬ HasUb X)
    (hb2 : BlockedLag p L X (RoleGrp L .softmax) (Execution.isBarId 2) (ArrW X 2))
    (hbs : ∀ st q, st < 2 → q < 4 → BlockedLag p L X (RoleGrp L .softmax)
      (Execution.isBarId (Iface.statId st q)) (ArrW X (Iface.statId st q))) :
    ∀ id, BlockedLag p L X (RoleGrp L .softmax) (Execution.isBarId id) (ArrW X id) := by
  intro id g h hg hG hpd hnr hW hw hc
  obtain ⟨pc, cnt, he⟩ := hW
  have h8 := gs_warp8 hG
  rcases soft_arrive hp hX ht hub hG he with ⟨rfl, -⟩ | ⟨rfl, -⟩
  · exact hb2 hg hG hpd hnr ⟨pc, cnt, he⟩ hw hc
  · exact hbs _ _ (by omega) (by omega) hg hG hpd hnr ⟨pc, cnt, he⟩ hw hc

/-- **The softmax warps' group lag** from their warp schedule and the blocked lags of their
`tcgen05` collectives and `bar.arrive`s (register requests: `soft_reg`; barrier groups and
sources: barrier 2's, `Protocol.shape2` / `Protocol.srcs2`, and the statistics barriers',
`Protocol.RingsTmem.stat_shape` / `stat_sources`). -/
theorem softGroupLag (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (ht : Frame.Tracked (ctl p L) X) (hub : ¬ HasUb X) (hf : Iface.ThreadFacts L X)
    (hcoll : ∃ (isC : ∀ g, (ctl p L g).D → Bool) (S : Nat × Nat → Nat → Nat),
      WarpSched p L X (RoleGrp L .softmax) isC S ∧ ∀ c n, 0 < S c n)
    (htc : BlockedLag p L X (RoleGrp L .softmax) isTcColl (TcW X))
    (hb2 : BlockedLag p L X (RoleGrp L .softmax) (Execution.isBarId 2) (ArrW X 2))
    (hbs : ∀ st q, st < 2 → q < 4 → BlockedLag p L X (RoleGrp L .softmax)
      (Execution.isBarId (Iface.statId st q)) (ArrW X (Iface.statId st q))) :
    GroupLag p L X (RoleGrp L .softmax) where
  closed := roleGrp_closed
  coll := hcoll
  reg := soft_reg hp hX ht hub hf
  tc := htc
  bar := soft_bar hp hX ht hub hb2 hbs
  shape := fun _ hG he => by
    have h8 := gs_warp8 hG
    rcases soft_arrive hp hX ht hub hG he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨_, Protocol.shape2 hp, Protocol.srcs2 hf (Protocol.tmemFacts hf)⟩
    · exact ⟨_, Protocol.RingsTmem.stat_shape hp (by omega) (by omega),
        Protocol.RingsTmem.stat_sources hf (by omega) (by omega)⟩

end GroupSoft

end
end PTX.Kernels.TmlFa4Fwd.Proof.CollPins

namespace PTX.Kernels.TmlFa4Fwd.Proof.CollPins
open PTX PTX.V5 PTX.V5.Core PTX.V5.Progress PTX.Kernels.TmlFa4Fwd.Proof.Thread
open PTX.Kernels.TmlFa4Fwd.Proof.Time PTX.Kernels.TmlFa4Fwd.Proof.Next
open PTX.Kernels.TmlFa4Fwd.Proof.NextColl PTX.Kernels.TmlFa4Fwd.Proof.NextLag
open PTX.Kernels.TmlFa4Fwd.Proof.Agree PTX.Kernels.TmlFa4Fwd.Proof.TraceSched
open PTX.Kernels.TmlFa4Fwd.Proof.TraceScan

noncomputable section

variable {p : Params} {L : Launch} {m : Mem0} {X : Execution}

section GroupSoft2

private theorem gs2_warp8 {g : Nat} (hG : RoleGrp L .softmax g) : warp L g < 8 := by
  unfold RoleGrp Role.ofWarp at hG
  split_ifs at hG with h1
  exact h1

/-- A softmax `bar.arrive` other than barrier 2's is at a statistics arrival site. -/
private theorem gs2_site {g : Nat} {d : Softmax.Control.D} {pc id : Nat} {cnt : Option Nat}
    (hE : Softmax.Control.Ev p L g d ⟨pc, .bar id cnt .arrive⟩) (h2 : id ≠ 2) :
    (∃ r, d.site = .narr r) ∨ d.site = .finarr := by
  rcases d with ⟨site, v, kk, acc⟩
  cases site <;> simp only [Softmax.Control.Ev, reduceCtorEq, Kind.bar.injEq, Softmax.rdOrUb,
    Softmax.tcLdOrUb, exists_false, or_false, and_false] at hE
  all_goals first
    | exact .inl ⟨_, rfl⟩
    | exact .inr rfl
    | (obtain ⟨h, -, -⟩ := hE; exact absurd h h2)
    | simp_all

private theorem gs2_stage {g : Nat} (hw : warp L g < 8) :
    Sm.stage L g = Iface.softStage L g := by
  have hw' : g % L.block / 32 < 8 := hw
  simp only [Sm.stage, Iface.softStage, Iface.warp, Thread.warp]
  by_cases h4 : g % L.block / 32 < 4
  · simp only [h4, ↓reduceIte]; omega
  · simp only [h4, ↓reduceIte]; omega

private theorem gs2_statId_inj {a b c d : Nat} (hb : b < 4) (hd : d < 4)
    (h : Iface.statId a b = Iface.statId c d) : a = c ∧ b = d := by
  unfold Iface.statId at h; omega

/-- **The blocked statistics `bar.arrive` of a softmax lane**: a lane of its warp with at most as
many arrivals on the barrier is behind it. -/
theorem softStatArrLag (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (ht : Frame.Tracked (ctl p L) X) (hub : ¬ HasUb X) {S : CollSched L}
    (hSs : TraceSoft.SoftSched p L S) (hrb : ∀ g < L.threads, ∀ k, RecvBefore L X S g k) :
    ∀ st q, st < 2 → q < 4 → BlockedLag p L X (RoleGrp L .softmax)
      (Execution.isBarId (Iface.statId st q)) (ArrW X (Iface.statId st q)) := by
  intro st q hst hq g Y hg hG hpd _ hW hw hc
  obtain ⟨pc, cnt0, hK⟩ := hW
  have hw8 := gs2_warp8 hG
  have hY : Y < L.threads := hw.1.2.1
  have hwY : warp L Y = warp L g := hw.2.symm
  have hwY8 : Iface.warp L Y < 8 := by
    show warp L Y < 8; rw [hwY]; exact hw8
  have hcta : Iface.cta L Y = Iface.cta L g := hw.1.2.2.symm
  have hlen : 0 < (X.tr g).length := by
    have := (List.getElem?_eq_some_iff.mp
      (show (X.tr g)[(X.tr g).length - 1]? = _ from hK)).1
    omega
  have hnu : ∀ f, (Event.mk pc (.bar (Iface.statId st q) cnt0 .arrive)).kind ≠ .ub f :=
    fun f h => by cases h
  -- the barrier is the lane's own statistics barrier
  have hown : Iface.statId st q = Iface.statId (warp L g / 4) (warp L g % 4) := by
    rcases soft_arrive hp hX ht hub hG hK with ⟨h, -⟩ | ⟨h, -⟩
    · unfold Iface.statId at h; omega
    · exact h
  have hid : Iface.statId st q =
      Iface.statId (Iface.softStage L g) (Iface.warp L g % 4) := by
    rw [hown]
    rfl
  have hidY : Iface.statId st q =
      Iface.statId (Iface.softStage L Y) (Iface.warp L Y % 4) := by
    rw [hid]
    have : Iface.warp L Y = Iface.warp L g := hwY
    simp only [Iface.softStage, this]
  -- the state of the arrival
  rcases Thread.role_at hp hX ht hK hnu hG with ⟨s, hσ⟩ | ⟨d, hσ⟩
  · rcases TraceStart.start_kind hp hX hg hK hnu ⟨s, hσ⟩ with
      ⟨_, _, _, _, _, _, h⟩ | ⟨_, _, h⟩ | ⟨_, h, -⟩ | h | h <;> simp at h
  have hE := (TraceSoft.ev_at hp hX hg hK hnu hσ).1
  have hk0 : (X.tr g).length - 1 < (X.tr g).length := by omega
  have hno : TraceSoft.NoUb X g ((X.tr g).length - 1) := fun _ _ _ he => noUb_get hub he
  have hr : Role.ofWarp (Thread.warp L g) = .softmax := hG
  have hcK := hc
  rw [hidY] at hcK
  -- the counts before the arrival
  have hN : (TraceSoft.ctOf L X g ((X.tr g).length - 1)).N =
      ((X.tr g).take ((X.tr g).length - 1)).countP (Execution.isBarId (Iface.statId st q)) := by
    rw [TraceSoft.ct_N hw8, hid]; rfl
  have hcY : (X.tr Y).countP (Execution.isBarId
      (Iface.statId (Iface.softStage L Y) (Iface.warp L Y % 4))) ≤
      (TraceSoft.ctOf L X g ((X.tr g).length - 1)).N := by
    rw [hN, ← hidY]; exact hc
  -- the successor state
  have hstep := Thread.step_role (R := Thread.roleCtl p L) hσ hK
  rw [Nat.sub_add_cancel hlen] at hstep
  have hL := TraceSoft.ledger hp hX hg hw8 hk0.le hσ hno
  have hs := gs2_site hE (by unfold Iface.statId; omega)
  obtain ⟨t, htm⟩ := TraceCross.soft_tile hp hX hSs (hrb g hg) hg hw8 hk0 hσ (by
    rcases hs with ⟨r, h⟩ | h <;> rw [h] <;> trivial)
  have htmY : Thread.tileMap p L (Iface.cta L Y) = some t := by rw [hcta]; exact htm
  have hn1 := tile_n_pos hp htm
  have hnb := tile_n_le_bmax htm
  -- the time of `g` after its arrival
  have hcls : cnt X g (X.tr g).length (Softmax.cls L g (.acquire 80)) =
      (TraceSoft.ctOf L X g ((X.tr g).length - 1)).S := by
    have h1 : Softmax.cls L g (.acquire 80) = okPoll (Softmax.bl L g 80) := by
      funext ⟨pc', k'⟩; cases k' <;> try rfl
    have h2 := Thread.countP_succ (X := X) hK (okPoll (Softmax.bl L g 80))
    rw [Nat.sub_add_cancel hlen] at h2
    simp only [cnt, h1]
    rw [h2]
    have h3 : okPoll (Softmax.bl L g 80) ⟨pc, .bar (Iface.statId st q) cnt0 .arrive⟩ = false :=
      rfl
    rw [h3]
    rfl
  have hst' : Sm.stage L g = Iface.softStage L Y := by
    rw [gs2_stage hw8]; simp only [Iface.softStage]; rw [show Iface.warp L Y = warp L g from hwY]
    rfl
  have hfin : ∀ n, n ≤ t.n → (TraceSoft.ctOf L X g ((X.tr g).length - 1)).N = n →
      stT p (Iface.softStage L Y) t.n n < threadTime (timed p L) X g → Behind p L X g Y := by
    intro n hn hcn hlt
    obtain ⟨hnx, hle⟩ := Agree.st_partSoft hp hX ht hub hSs hrb hY hwY8 htmY hn (hcn ▸ hcY)
    exact ⟨⟨hY, noCanceled hX, fun pc' hx => hnx _ _ (exit_get hx)⟩, by omega⟩
  obtain ⟨site, v, kk, acc⟩ := d
  rcases hs with ⟨r, hsr⟩ | hsr <;> simp only at hsr <;> subst hsr
  · -- a round's statistics arrival
    obtain ⟨u, hR, -⟩ := hL
    obtain ⟨u', hC, hu', -⟩ := TraceSoft.round_of hp hX (Local.inputWords hp hX)
      (Local.usedKWords' hp hX) hSs (hrb g hg) hg hw8 htm hk0.le hσ hno (r := r) rfl
    have eS : (TraceSoft.ctOf L X g ((X.tr g).length - 1)).S = u + 1 := hR.1
    have eC : (TraceSoft.ctOf L X g ((X.tr g).length - 1)).C = u + 1 := hR.2.1
    have eN : (TraceSoft.ctOf L X g ((X.tr g).length - 1)).N = u := by
      have := hR.2.2.1; omega
    refine hfin u (by omega) eN ?_
    have h2 : Frame.stateAt (ctl p L) X g (X.tr g).length =
        some (some (.inr ⟨.softmax, ⟨.pst r 0, v, 0, []⟩⟩)) := by
      rw [hstep]; rfl
    rw [threadTime_of h2]
    show _ < Sm.time p L g ⟨.pst r 0, v, 0, []⟩ _
    have hsub : Sm.subOff ⟨.pst r 0, v, 0, []⟩ = 0 := by
      unfold Sm.subOff; split <;> rfl
    have hut : u < t.n := by omega
    unfold Sm.time stT
    rw [hcls, eS, hsub, ← hst']
    simp only [Sm.place, hut, ↓reduceIte, slotOf, clk, span, bandP, bandC]
    have : Sm.stage L g < 2 := by unfold Sm.stage; split <;> omega
    rw [Nat.min_eq_left (by omega)]
    omega
  · -- the final statistics arrival
    have hF := TraceSoft.fin_of hp hX (Local.inputWords hp hX) (Local.usedKWords' hp hX) hSs
      (hrb g hg) hg hw8 htm hk0.le hσ hno trivial
    have eN : (TraceSoft.ctOf L X g ((X.tr g).length - 1)).N = t.n := by
      have := hF.2.2.2.1; omega
    refine hfin t.n le_rfl eN ?_
    obtain ⟨d', h2, hd'⟩ : ∃ d' : Softmax.Control.D,
        Frame.stateAt (ctl p L) X g (X.tr g).length =
          some (some (.inr ⟨.softmax, d'⟩)) ∧
        (d'.site = .down .second ∨ d'.site = .word .second) := by
      rw [hstep]
      refine ⟨Softmax.Control.passStart p L g true ⟨.finarr, v, kk, acc⟩, rfl, ?_⟩
      simp only [Softmax.Control.passStart, Softmax.Control.D.ite, ↓reduceIte]
      split <;> simp
    rw [threadTime_of h2]
    show _ < Sm.time p L g d' _
    obtain ⟨c0, b0, hT⟩ : ∃ c0 b0, Sm.time p L g d' (cnt X g (X.tr g).length) =
        passTime (endBase p) c0 b0 := by
      rcases hd' with h | h <;>
        simp only [Sm.time, Sm.place, Sm.pre, Sm.endOff, Sm.late, h, Epilogue.Scan.late,
          reduceCtorEq, ↓reduceIte] <;> exact ⟨_, _, rfl⟩
    rw [hT]
    have := passTime_ge (endBase p) c0 b0
    have hst2 : Iface.softStage L Y < 2 := by
      unfold Iface.softStage; have : Iface.warp L Y < 8 := hwY8; omega
    have hlt : clk p t.n (bandC (Iface.softStage L Y) + 102) + 1 < endBase p := by
      unfold endBase tailBase clk span bandC; omega
    unfold stT
    simp only [lt_irrefl, ↓reduceIte]
    omega

end GroupSoft2

end
end PTX.Kernels.TmlFa4Fwd.Proof.CollPins

namespace PTX.Kernels.TmlFa4Fwd.Proof.CollPins
open PTX PTX.V5 PTX.V5.Core PTX.V5.Progress PTX.Kernels.TmlFa4Fwd.Proof.Thread
open PTX.Kernels.TmlFa4Fwd.Proof.NextLag PTX.Kernels.TmlFa4Fwd.Proof.Time

noncomputable section

variable {p : Params} {L : Launch} {m : Mem0} {X : Execution}

/-! ## The output warp's schedule-free fields (`NextLag.WarpSchedRest`) -/

section GroupEpi

/-- An output lane's machine stops only at an event that does not block. -/
private theorem ge_stop_kind (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    {g k : Nat} (hg : g < L.threads) (hG : RoleGrp L .epilogue g) {σ : (ctl p L g).D}
    {e : Event} (hσ : Frame.stateAt (ctl p L) X g k = some (some σ))
    (he : X.get (g, k) = some e) (hue : ∀ f, e.kind ≠ .ub f)
    (hn : (ctl p L g).next σ e = none) : e.kind.resume ≠ .blocking false := by
  rcases σ with s | ⟨i, d⟩
  · have hE := start_ev hp hX he hue hσ
    have hx := inl_exit (R := roleCtl p L) hσ
    have hn' : Startup.succ L g s e = none :=
      Option.map_eq_none_iff.mp ((br_next_inl (R := roleCtl p L)).mp hn)
    obtain ⟨site, x1, x2, x3⟩ := s
    obtain ⟨pc, kd⟩ := e
    cases site with
    | sh j =>
      rcases j with ⟨_ | _ | _ | j, hj⟩ <;>
        first | (obtain ⟨r, ok, h⟩ := hE; simp only at h; subst h; simp [Kind.resume]) | omega
    | elect j =>
      rcases hE with ⟨inst, ld, -, h⟩ | ⟨x, h⟩
      · simp only at h; subst h; simp [Kind.resume]
      · exact absurd h (hue x)
    | init n => simp [Startup.succ] at hn'; split at hn' <;> simp at hn'
    | fence => simp [Startup.succ] at hn'
    | bar => simp [Startup.succ] at hn'
    | enter r => simp [exit] at hx
  · have hi := no_stub hp hX hg hσ
    rw [hG] at hi
    subst hi
    obtain ⟨t, ins, o, hat, -, hc, hf⟩ := fires hp hX he hue hσ
    have hE : Epilogue.Ev p L g d e := Epilogue.shape hp hat hc hf
    have hn' : Epilogue.succ p L g d e = none :=
      Option.map_eq_none_iff.mp ((br_next_inr (R := roleCtl p L)).mp hn)
    obtain ⟨pc, kd⟩ := e
    unfold Epilogue.Ev at hE
    unfold Epilogue.succ at hn'
    split at hE <;> rename_i hs <;> simp only [hs] at hn' <;>
      cases kd <;> simp_all [Kind.resume]


/-- **`WarpSchedRest.stop` of the output warp**: a pending output lane's machine has not
stopped at its trace's end; else its last event, which does not block, released it towards
undefined behaviour, which a maximal execution excludes. -/
theorem ge_stop (hp : Pre p L m) (hmax : Maximal L kernel Assumptions.all m X)
    (htr : Frame.Tracked (ctl p L) X) (hub : ¬ HasUb X) {g : Nat} (hg : g < L.threads)
    (hG : RoleGrp L .epilogue g) (hpd : Frame.Pending L X g) :
    Frame.stateAt (ctl p L) X g (X.tr g).length ≠ none := by
  have hX := hmax.1
  intro hσ
  obtain ⟨t, hrun⟩ := Frame.run_some hX hub hpd
  obtain ⟨t1, f, hl, hout⟩ := Frame.end_dead (ctlSound hp) hg hrun hσ
  have hlen : 0 < (X.tr g).length := by
    rcases Nat.eq_zero_or_pos (X.tr g).length with h0 | h0
    · rw [h0, Frame.stateAt_zero] at hσ; cases hσ
    · exact h0
  obtain ⟨e, he⟩ := get_of_lt (X := X) (g := g) (show (X.tr g).length - 1 < (X.tr g).length by
    omega)
  have hue := Time.noUb_get hub he
  obtain ⟨σ, hσ0⟩ := followed hp hX htr he hue
  have hn : (ctl p L g).next σ e = none := by
    have h := Frame.stateAt_succ (C := ctl p L) (X := X) (g := g) he
    rw [show (X.tr g).length - 1 + 1 = (X.tr g).length by omega, hσ, hσ0] at h
    exact h.symm
  have hk := ge_stop_kind hp hX hg hG hσ0 he hue hn
  refine no_ub_reach hmax hg (Step.Released.of_get fun q hq => ?_) hrun hl hout
  rw [he] at hq
  cases hq
  exact hk


/-- The site of collective `o` of pass `late` of CTA `c`'s scheduler scan. -/
@[expose] def ge_scanSite (p : Params) (c : Nat) (late : Bool) (o : Nat) : Epilogue.Site :=
  if o < 7 * (TraceScan.endR p c late + 1) then
    if o % 7 = 0 then .down (ge_scan late (o / 7))
    else if h : o % 7 < 6 then .up (ge_scan late (o / 7)) ⟨o % 7 - 1, by omega⟩
    else .total (ge_scan late (o / 7))
  else if o = 7 * (TraceScan.endR p c late + 1) then .vote late
  else if o = 7 * (TraceScan.endR p c late + 1) + 1 ∧
      Arith32.scmpi .eq .b (TraceScan.balv p c late (TraceScan.endR p c late)) 0 = false then
    .pre late
  else .tiles late
where
  /-- The scan of round `r` of pass `late`. -/
  ge_scan (late : Bool) (r : Nat) : Epilogue.Scan :=
    if r = 0 then (if late then .second else .first) else (if late then .loop2 else .loop)

private theorem ge_scan_eq {c : Nat} {k : Epilogue.Scan} {r : Nat}
    (h : TraceScan.ScanRound p c k r) : ge_scanSite.ge_scan k.late r = k := by
  obtain ⟨-, hr⟩ := h
  cases k <;> by_cases h0 : r = 0 <;> simp_all [ge_scanSite.ge_scan, Epilogue.Scan.late]

/-- **The position of a collective site** of a state holding the reference values: in pass
`late`, at offset `o` of the pass, at the site `ge_scanSite`. -/
private theorem ge_coll_pos (hp : Pre p L m) {g : Nat} {d : Epilogue.D} {ns nv : Nat}
    (hF : TraceScan.Fits p L g d ns nv) (hc : Out.coll d.site = true) :
    ∃ late n0 v0 o, TraceScan.PassStart p (g / L.block) late n0 v0 ∧ ns + nv = n0 + v0 + o ∧
      o < TraceScan.passLen p (g / L.block) late ∧
      d.site = ge_scanSite p (g / L.block) late o := by
  have round : ∀ {k : Epilogue.Scan} {r j : Nat}, TraceScan.ScanRound p (g / L.block) k r →
      j < 7 → 7 * r + j < 7 * (TraceScan.endR p (g / L.block) k.late + 1) ∧
        7 * r + j < TraceScan.passLen p (g / L.block) k.late := by
    intro k r j hR hj
    have h1 := hR.1.le_end (TraceScan.end_endR hp (c := g / L.block) (late := k.late))
    have h2 := NextLag.pl_reached hp hR.1
    omega
  cases hs : d.site <;> simp only [Out.coll, hs, Epilogue.Site.shfl, Epilogue.Site.ballot,
    Bool.false_eq_true, Bool.or_false, Bool.false_or] at hc <;>
    simp only [TraceScan.Fits, hs] at hF
  case down k =>
    obtain ⟨r, n0, v0, hP, hR, h1, h2, -⟩ := hF
    obtain ⟨hlt, hpl⟩ := round (j := 0) hR (by omega)
    refine ⟨k.late, n0, v0, 7 * r + 0, hP, by omega, hpl, ?_⟩
    unfold ge_scanSite
    simp only [hlt, ↓reduceIte, show (7 * r + 0) % 7 = 0 by omega,
      show (7 * r + 0) / 7 = r by omega, ge_scan_eq hR]
  case up k j =>
    obtain ⟨r, n0, v0, hP, hR, h1, h2, -⟩ := hF
    obtain ⟨hlt, hpl⟩ := round (j := 1 + j.val) hR (by omega)
    refine ⟨k.late, n0, v0, 7 * r + (1 + j.val), hP, by omega, hpl, ?_⟩
    unfold ge_scanSite
    have hm : (7 * r + (1 + j.val)) % 7 = 1 + j.val := by omega
    simp only [hlt, ↓reduceIte, hm, show 1 + j.val ≠ 0 by omega, show 1 + j.val < 6 by omega,
      dite_true, show (7 * r + (1 + j.val)) / 7 = r by omega, ge_scan_eq hR,
      Epilogue.Site.up.injEq, true_and]
    ext; simp
  case total k =>
    obtain ⟨r, n0, v0, hP, hR, h1, h2, -⟩ := hF
    obtain ⟨hlt, hpl⟩ := round (j := 6) hR (by omega)
    refine ⟨k.late, n0, v0, 7 * r + 6, hP, by omega, hpl, ?_⟩
    unfold ge_scanSite
    simp only [hlt, ↓reduceIte, show (7 * r + 6) % 7 = 6 by omega, show (6 : Nat) ≠ 0 by omega,
      show ¬ (6 : Nat) < 6 by omega, dite_false, show (7 * r + 6) / 7 = r by omega,
      ge_scan_eq hR]
  case vote late =>
    obtain ⟨R, n0, v0, hP, hE, h1, h2, -⟩ := hF
    obtain rfl := (TraceScan.endR_eq hp hE.1).symm
    have hl := NextLag.pl_vote hp hE.1 hE.2.2.2.2
    refine ⟨late, n0, v0, 7 * (TraceScan.endR p (g / L.block) late + 1), hP, by omega,
      by omega, ?_⟩
    unfold ge_scanSite
    simp
  case pre late =>
    obtain ⟨R, n0, v0, hP, hE, h1, h2, -, hB, hb⟩ := hF
    obtain rfl := (TraceScan.endR_eq hp hE.1).symm
    have hl := NextLag.pl_vote hp hE.1 hE.2.2.2.2
    have hbal := hB.unique (TraceScan.balOf_balv _)
    rw [hbal] at hb
    have hs1 := TraceScan.selN_pos (TraceScan.balv p (g / L.block) late
      (TraceScan.endR p (g / L.block) late))
    refine ⟨late, n0, v0, 7 * (TraceScan.endR p (g / L.block) late + 1) + 1, hP, by omega,
      by omega, ?_⟩
    unfold ge_scanSite
    simp [hb]
  case tiles late =>
    obtain ⟨R, n0, v0, hP, hE, h1, h2, -, hB, -⟩ := hF
    obtain rfl := (TraceScan.endR_eq hp hE.1).symm
    have hl := NextLag.pl_vote hp hE.1 hE.2.2.2.2
    have hbal := hB.unique (TraceScan.balOf_balv _)
    rw [hbal] at h1
    have hs1 := TraceScan.selN_pos (TraceScan.balv p (g / L.block) late
      (TraceScan.endR p (g / L.block) late))
    refine ⟨late, n0, v0, 7 * (TraceScan.endR p (g / L.block) late + 1) +
      TraceScan.selN (TraceScan.balv p (g / L.block) late (TraceScan.endR p (g / L.block) late)),
      hP, by omega, by omega, ?_⟩
    unfold ge_scanSite
    unfold TraceScan.selN at hs1 ⊢
    split_ifs at hs1 ⊢ <;> simp_all


/-! ### The templates at the output warp's collective sites -/

/-- A shuffle or ballot instruction whose template is a warp collective or undefined
behaviour. -/
@[expose] def ge_collIns (ins : Instr) : Bool :=
  match ins.op with
  | .warp w => match w.rule, w.kind, w.dsts, w.srcs, w.mask with
    | some .threadShfl, .shfl _, some _ :: _, [_, _, _], some _ => true
    | some .threadVote, .vote .ballot _, [some _], [.reg _], some _ => true
    | _, _, _, _, _ => false
  | _ => false

private theorem ge_collIns_tmpl {A : List Assumption} {g : Nat} {t : TState} {ins : Instr}
    (h : ge_collIns ins = true) :
    (∃ s, tmplShape (eventTmpl A L g t ins.op) = some s) ∨
      ∃ f, eventTmpl A L g t ins.op = .ub f := by
  obtain ⟨gd, op⟩ := ins
  cases op <;> simp only [ge_collIns, Bool.false_eq_true] at h
  rename_i w
  simp only [eventTmpl, warpTmpl]
  split
  case h_1 =>
    unfold shflTmpl
    split
    · split_ifs <;> simp [tmplShape]
    all_goals simp
  case h_2 =>
    unfold voteTmpl
    split
    · split_ifs <;> simp [tmplShape]
    all_goals simp
  all_goals first | exact .inr ⟨_, rfl⟩ | (exfalso; simp_all)

/-- The pcs of the output warp's collective sites (the startup's three shuffles included). -/
@[expose] def ge_pcs : List Nat :=
  [25, 34, 35, 2777, 2837, 2990, 3045, 2796, 2800, 2804, 2808, 2812, 2858, 2861, 2864, 2867,
    2870, 3009, 3012, 3015, 3018, 3021, 3066, 3069, 3072, 3075, 3078, 2816, 2873, 3024, 3081,
    3092, 2887, 3097, 2894, 3098, 2898]

private theorem ge_pcsCode : ge_pcs.all (fun pc => match kernel.code[pc]? with
    | some ins => ge_collIns ins
    | none => false) = true := by kernel_rfl

private theorem ge_code {pc : Nat} (hm : pc ∈ ge_pcs) {ins : Instr}
    (hc : kernel.code[pc]? = some ins) : ge_collIns ins = true := by
  have h := List.all_eq_true.mp ge_pcsCode pc hm
  rw [hc] at h
  exact h

private theorem ge_site_pc {s : Epilogue.Site} (h : Out.coll s = true) : s.pc ∈ ge_pcs := by
  cases s <;> simp only [Out.coll, Epilogue.Site.shfl, Epilogue.Site.ballot,
    Bool.false_eq_true, Bool.or_false, Bool.false_or] at h
  all_goals first
    | (rename_i k; cases k <;> decide)
    | (rename_i k j; cases k <;> fin_cases j <;> decide)


/-- A warp-collective template fires a warp collective of its static part. -/
private theorem ge_fire {pc : Nat} {m : Tmpl} {s : CollShape} (h : tmplShape m = some s) :
    ∃ e o, Fires pc m e o ∧ kindShape e.kind = some s ∧ isWarpColl e = true := by
  cases m <;> simp only [tmplShape, reduceCtorEq, Option.some.injEq] at h <;> subst h
  case shfl md a b c k => exact ⟨⟨pc, .shfl md a b c (.pred false) false⟩, _, ⟨_, _, rfl, rfl⟩,
    rfl, rfl⟩
  case elect mask k => exact ⟨⟨pc, .elect mask 0 0⟩, _, ⟨_, _, rfl, rfl⟩, rfl, rfl⟩
  case warpBar mask t => exact ⟨⟨pc, .warpBar mask 0⟩, _, ⟨_, rfl, rfl⟩, rfl, rfl⟩
  case vote mask a k => exact ⟨⟨pc, .vote mask a 0⟩, _, ⟨_, rfl, rfl⟩, rfl, rfl⟩

/-- An output-lane event that is a warp collective is at a collective site, with a full mask. -/
private theorem ge_ev_coll {g : Nat} {d : Epilogue.D} {e : Event}
    (hev : Epilogue.Ev p L g d e) (hw : isWarpColl e = true) :
    Out.coll d.site = true ∧ ∀ s, kindShape e.kind = some s → s.Full := by
  obtain ⟨pc, kd⟩ := e
  unfold Epilogue.Ev at hev
  split at hev <;> rename_i hs <;>
    cases kd <;> simp_all [Out.coll, Epilogue.Site.shfl, Epilogue.Site.ballot, isWarpColl,
      kindShape, CollShape.Full, Epilogue.isStore]


/-- **`WarpSchedRest.tmpl` of the output warp**: a followed end state whose template is a warp
collective is a collective site, with a full mask. -/
theorem ge_tmpl (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X) {g : Nat}
    (hg : g < L.threads) (hG : RoleGrp L .epilogue g) {σ : (ctl p L g).D} {t : TState}
    {ins : Instr} (hσ : Frame.stateAt (ctl p L) X g (X.tr g).length = some (some σ))
    (hat : (ctl p L g).AtD σ t) (hc : kernel.code[(ctl p L g).pc σ]? = some ins)
    (hs : (tmplShape (eventTmpl Assumptions.all L g t ins.op)).isSome = true) :
    epiC p L g σ = true ∧
      ∀ s, tmplShape (eventTmpl Assumptions.all L g t ins.op) = some s → s.Full := by
  obtain ⟨s, hs'⟩ := Option.isSome_iff_exists.mp hs
  obtain ⟨e, o, hfi, hk, hw⟩ := ge_fire (pc := (ctl p L g).pc σ) hs'
  rw [hs']
  rcases σ with s0 | ⟨i, d⟩
  · have hE : Startup.Ev L g s0 e := Startup.shape hp hat hc hfi
    have hx := inl_exit (R := roleCtl p L) hσ
    have hei := no_ei hp hX hg (by rw [ofWarp_epi hp hG]; omega) hσ
    obtain ⟨site, x1, x2, x3⟩ := s0
    obtain ⟨pc, kd⟩ := e
    cases site with
    | sh j =>
      refine ⟨rfl, fun s' h' => ?_⟩
      cases h'
      rcases j with ⟨_ | _ | _ | j, hj⟩
      all_goals first
        | omega
        | (obtain ⟨r, ok, h⟩ := hE; simp only at h; subst h
           simp only [kindShape, Option.some.injEq] at hk; subst hk; trivial)
    | elect j => cases hei
    | init n => cases hei
    | fence => have h : kd = .fenceMbarInit := hE; subst h; cases hw
    | bar => have h : kd = .bar 0 none .sync := hE; subst h; cases hw
    | enter r => simp [exit] at hx
  · have hi := no_stub hp hX hg hσ
    rw [hG] at hi
    subst hi
    have hev : Epilogue.Ev p L g d e := Epilogue.shape hp hat hc hfi
    obtain ⟨hcoll, hfull⟩ := ge_ev_coll hev hw
    exact ⟨hcoll, fun s' h' => by cases h'; exact hfull _ hk⟩


/-- The pc of an output lane's collective site with `n` collectives before it. -/
@[expose] def ge_pcOf (p : Params) (c n : Nat) : Nat :=
  if h : n < 3 then (Startup.Site.sh ⟨n, h⟩).pc
  else if n - 3 < TraceScan.passLen p c false then (ge_scanSite p c false (n - 3)).pc
  else (ge_scanSite p c true (n - 3 - TraceScan.passLen p c false)).pc

/-- No undefined behaviour at an output lane's collective site. -/
private theorem ge_ev_noub {g : Nat} {d : Epilogue.D} {e : Event}
    (hcoll : Out.coll d.site = true) (hev : Epilogue.Ev p L g d e) : ∀ f, e.kind ≠ .ub f := by
  intro f hf
  obtain ⟨pc, kd⟩ := e
  simp only at hf
  subst hf
  unfold Epilogue.Ev at hev
  split at hev <;> rename_i hs <;>
    simp_all [Out.coll, Epilogue.Site.shfl, Epilogue.Site.ballot]

/-- **An output lane at a collective end site**: its pc is `ge_pcOf` of its count of
collectives, and its template's static part is `passVF` of it. -/
private theorem ge_end (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (htr : Frame.Tracked (ctl p L) X) (hub : ¬ HasUb X) {S0 : TraceSched.CollSched L}
    (hI : TraceScan.InputWords p X) (hS : TraceScan.EpiSched p L S0) {x : Nat}
    (hx : x < L.threads) (hG : RoleGrp L .epilogue x)
    (hrb : ∀ k, TraceSched.RecvBefore L X S0 x k) {σ : (ctl p L x).D} {t : TState}
    (hσ : Frame.stateAt (ctl p L) X x (X.tr x).length = some (some σ))
    (hC : epiC p L x σ = true) (hat : (ctl p L x).AtD σ t) :
    (ctl p L x).pc σ = ge_pcOf p (x / L.block) (ncoll X x (X.tr x).length) ∧
      ∀ ins, kernel.code[(ctl p L x).pc σ]? = some ins →
      tmplShape (eventTmpl Assumptions.all L x t ins.op) =
        some (passVF p (x / L.block) 0 (ncoll X x (X.tr x).length)) := by
  obtain ⟨hnc, -⟩ := epi_counts hp hX htr hub hx hG (X.tr x).length
  rw [hnc]
  rcases σ with s0 | ⟨i, d⟩
  · have hx3 := inl_exit (R := roleCtl p L) hσ
    have hei := no_ei hp hX hx (by rw [ofWarp_epi hp hG]; omega) hσ
    have hv0 := start_vtc hp hX hx hσ
    obtain ⟨site, x1, x2, x3⟩ := s0
    cases site with
    | sh j =>
      have hsh : TraceScan.shc X x (X.tr x).length = j.val := (words hp hX hx hσ).2.2.2 j rfl
      rw [hsh, hv0, Nat.add_zero]
      have hpf : passVF p (x / L.block) 0 j.val = .shfl .idx 0 31 := by
        unfold passVF; simp [show j.val < 3 from j.isLt]
      have hpc : ge_pcOf p (x / L.block) j.val = (Startup.Site.sh j).pc := by
        unfold ge_pcOf; simp [j.isLt]
      refine ⟨hpc.symm, fun ins hc => ?_⟩
      rw [hpf]
      have hm : (Startup.Site.sh j).pc ∈ ge_pcs := by fin_cases j <;> decide
      rcases ge_collIns_tmpl (A := Assumptions.all) (L := L) (g := x) (t := t)
        (ge_code hm hc) with ⟨s, hs⟩ | ⟨f, hf⟩
      · obtain ⟨e, o, hfi, hk, -⟩ := ge_fire (pc := (Startup.Site.sh j).pc) hs
        have hE : Startup.Ev L x ⟨.sh j, x1, x2, x3⟩ e := Startup.shape hp hat hc hfi
        obtain ⟨pc, kd⟩ := e
        rw [hs]
        rcases j with ⟨_ | _ | _ | j, hj⟩
        all_goals first
          | omega
          | (obtain ⟨r, ok, h⟩ := hE; simp only at h; subst h
             simp only [kindShape] at hk; exact hk.symm)
      · have hfi : Fires (Startup.Site.sh j).pc (eventTmpl Assumptions.all L x t ins.op)
            ⟨(Startup.Site.sh j).pc, .ub f⟩ none := by rw [hf]; exact ⟨rfl, rfl⟩
        have hE : Startup.Ev L x ⟨.sh j, x1, x2, x3⟩ _ := Startup.shape hp hat hc hfi
        exfalso
        rcases j with ⟨_ | _ | _ | j, hj⟩
        all_goals first
          | omega
          | (obtain ⟨r, ok, h⟩ := hE; cases h)
    | elect j => cases hei
    | init n => cases hei
    | fence => simp [epiC] at hC
    | bar => simp [epiC] at hC
    | enter r => simp [exit] at hx3
  · have hi := no_stub hp hX hx hσ
    rw [hG] at hi
    subst hi
    have hcoll : Out.coll d.site = true := hC
    have hF := fits_at hp hX hub hI hS hx hG hrb le_rfl hσ
    obtain ⟨late, n0, v0, o, hP, hn, ho, hsite⟩ := ge_coll_pos hp hF hcoll
    have hpcd : (ctl p L x).pc (.inr ⟨.epilogue, d⟩) = d.site.pc := rfl
    refine ⟨?_, ?_⟩
    · rw [hpcd, hn, hsite]
      unfold ge_pcOf
      cases late
      · obtain ⟨rfl, rfl⟩ := NextLag.pl_start1 hP
        simp only [show ¬ 3 + 0 + o < 3 by omega, dite_false,
          show 3 + 0 + o - 3 = o by omega, ho, ↓reduceIte]
      · have h2 := NextLag.pl_start2 hp hP
        simp only [show ¬ n0 + v0 + o < 3 by omega, dite_false,
          show ¬ n0 + v0 + o - 3 < TraceScan.passLen p (x / L.block) false by omega,
          show n0 + v0 + o - 3 - TraceScan.passLen p (x / L.block) false = o by omega,
          ↓reduceIte]
    · intro ins hc
      rw [hpcd] at hc
      rcases ge_collIns_tmpl (A := Assumptions.all) (L := L) (g := x) (t := t)
        (ge_code (ge_site_pc hcoll) hc) with ⟨s, hs⟩ | ⟨f, hf⟩
      · obtain ⟨e, o', hfi, hk, hw⟩ := ge_fire (pc := d.site.pc) hs
        have hev : Epilogue.Ev p L x d e := Epilogue.shape hp hat hc hfi
        have h := scan_site (x := 0) hp hF hev hw
        simp only [Bool.cond_self, Nat.add_zero] at h
        rw [hs, ← hk, h]
      · have hfi : Fires d.site.pc (eventTmpl Assumptions.all L x t ins.op)
            ⟨d.site.pc, .ub f⟩ none := by rw [hf]; exact ⟨rfl, rfl⟩
        have hev : Epilogue.Ev p L x d _ := Epilogue.shape hp hat hc hfi
        exact absurd rfl (ge_ev_noub hcoll hev f)


/-- **`WarpSchedRest.same` of the output warp.** -/
theorem ge_same (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (htr : Frame.Tracked (ctl p L) X) (hub : ¬ HasUb X) {S0 : TraceSched.CollSched L}
    (hI : TraceScan.InputWords p X) (hS : TraceScan.EpiSched p L S0)
    (hrb : ∀ g < L.threads, ∀ k, TraceSched.RecvBefore L X S0 g k) {g h : Nat}
    {σ : (ctl p L g).D} {τ : (ctl p L h).D} {t t' : TState} {ins : Instr}
    (hw : SameWarp L g h) (hG : RoleGrp L .epilogue g)
    (hσ : Frame.stateAt (ctl p L) X g (X.tr g).length = some (some σ))
    (hτ : Frame.stateAt (ctl p L) X h (X.tr h).length = some (some τ))
    (hCg : epiC p L g σ = true) (hCh : epiC p L h τ = true)
    (hn : ncoll X g (X.tr g).length = ncoll X h (X.tr h).length)
    (hat : (ctl p L g).AtD σ t) (hat' : (ctl p L h).AtD τ t')
    (hc : kernel.code[(ctl p L g).pc σ]? = some ins) :
    (ctl p L g).pc σ = (ctl p L h).pc τ ∧
      tmplShape (eventTmpl Assumptions.all L h t' ins.op) =
        tmplShape (eventTmpl Assumptions.all L g t ins.op) := by
  have hg : g < L.threads := hw.1.1
  have hh : h < L.threads := hw.1.2.1
  have hGh := roleGrp_closed hw hG
  have hcta : g / L.block = h / L.block := hw.1.2.2
  obtain ⟨p1, s1⟩ := ge_end hp hX htr hub hI hS hg hG (hrb g hg) hσ hCg hat
  obtain ⟨p2, s2⟩ := ge_end hp hX htr hub hI hS hh hGh (hrb h hh) hτ hCh hat'
  have hpc : (ctl p L g).pc σ = (ctl p L h).pc τ := by rw [p1, p2, hcta, hn]
  refine ⟨hpc, ?_⟩
  rw [s1 ins hc, s2 ins (hpc ▸ hc), hcta, hn]


/-- The startup's last state enters a role. -/
private theorem ge_enterOf_site (s : Startup.D) : ∃ r, (Startup.enterOf s).site = .enter r := by
  unfold Startup.enterOf
  split_ifs <;> exact ⟨_, rfl⟩

/-- A role's first state is no collective site of the output warp. -/
private theorem ge_init_epiC {g : Nat} (i : Role) :
    epiC p L g (.inr ⟨i, (roleCtl p L g i).init⟩) = false := by
  cases i <;> rfl

/-- **A collective end state after a blocking event**: the event is the output lane's register
request. -/
private theorem ge_last_req (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    {h k : Nat} (hh : h < L.threads) (hG : RoleGrp L .epilogue h) {τ0 τ : (ctl p L h).D}
    {e : Event} (hτ0 : Frame.stateAt (ctl p L) X h k = some (some τ0))
    (he : X.get (h, k) = some e) (hue : ∀ f, e.kind ≠ .ub f)
    (hn : (ctl p L h).next τ0 e = some (some τ)) (hC : epiC p L h τ = true)
    (hb : e.kind.resume = .blocking false) : ∃ inc n inst, e.kind = .setMaxReg inc n inst := by
  rcases τ0 with s | ⟨i, d0⟩
  · have hE := start_ev hp hX he hue hτ0
    have hei := no_ei hp hX hh (by rw [ofWarp_epi hp hG]; omega) hτ0
    obtain ⟨site, x1, x2, x3⟩ := s
    obtain ⟨pc, kd⟩ := e
    cases site with
    | sh j =>
      exfalso
      rcases j with ⟨_ | _ | _ | j, hj⟩
      all_goals first
        | omega
        | (obtain ⟨r, ok, h⟩ := hE; simp only at h; subst h; simp [Kind.resume] at hb)
    | elect j => cases hei
    | init n => cases hei
    | fence =>
      exfalso
      have h : kd = .fenceMbarInit := hE
      subst h; simp [Kind.resume] at hb
    | bar =>
      exfalso
      rcases τ with s' | ⟨i, d⟩
      · have h1 := (br_next_inl (R := roleCtl p L)).mp hn
        change ((some (some (Startup.enterOf ⟨.bar, x1, x2, x3⟩))).map _) = _ at h1
        simp only [Option.map_some, Option.some.injEq] at h1
        unfold SiteMachine.enter at h1
        obtain ⟨r, hr⟩ := ge_enterOf_site ⟨.bar, x1, x2, x3⟩
        split at h1
        · cases h1
        · rename_i hx
          simp [exit, hr] at hx
      · obtain ⟨-, -, -, hd⟩ := br_next_inl_inr (R := roleCtl p L) hn
        cases eq_of_heq hd
        rw [ge_init_epiC] at hC
        cases hC
    | enter r => exact absurd (inl_exit (R := roleCtl p L) hτ0) (by simp [exit])
  · have hi := no_stub hp hX hh hτ0
    rw [hG] at hi
    subst hi
    obtain ⟨t, ins, o, hat, -, hc, hf⟩ := fires hp hX he hue hτ0
    have hE : Epilogue.Ev p L h d0 e := Epilogue.shape hp hat hc hf
    rcases τ with s' | ⟨j, d⟩
    · exact (br_next_inr_inl (R := roleCtl p L) hn).elim
    obtain ⟨rfl, hsucc⟩ := br_next_inr_some (R := roleCtl p L) hn
    change Epilogue.succ p L h d0 e = some (some d) at hsucc
    have hcoll : Out.coll d.site = true := hC
    obtain ⟨pc, kd⟩ := e
    cases kd <;> simp only [Kind.resume, reduceCtorEq] at hb
    case setMaxReg inc n inst => exact ⟨_, _, _, rfl⟩
    all_goals
      exfalso
      unfold Epilogue.Ev at hE
      unfold Epilogue.succ at hsucc
      split at hE <;> rename_i hs <;> simp only [hs, Option.some.injEq] at hsucc <;>
        (try subst hsucc) <;>
        simp_all [Epilogue.isStore, Out.coll, Epilogue.Site.shfl, Epilogue.Site.ballot]


/-- A request is its thread's first. -/
private theorem ge_ord0 (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (htr : Frame.Tracked (ctl p L) X) (hf : Iface.ThreadFacts L X) {x i pc n inst : Nat}
    {inc : Bool} (hx : x < L.threads) (he : SetMaxNReg.Request X (x, i) pc inc n inst) :
    SetMaxNReg.ordinal X (x, i) = 0 := by
  obtain ⟨k0, s, hk, h1, -⟩ := req_entry hp hX htr (wl_roleFacts hp hX htr hf) hx he
  change ((X.tr x).take i).countP SetMaxNReg.isRequest = 0
  rw [hk]
  refine TraceStart.start_countP hp hX hx h1 _ (fun j e _ hK => ?_) fun e y hy => ?_
  · rcases hK with ⟨_, _, _, _, _, _, h⟩ | ⟨_, _, h⟩ | ⟨_, h, -⟩ | h | h <;>
      simp [SetMaxNReg.isRequest, h]
  · simp [SetMaxNReg.isRequest, hy]

/-- An output lane at a collective startup state has made fewer than three collectives. -/
private theorem ge_n_inl (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (htr : Frame.Tracked (ctl p L) X) (hub : ¬ HasUb X) {x : Nat} (hx : x < L.threads)
    (hG : RoleGrp L .epilogue x) {s : Startup.D}
    (hσ : Frame.stateAt (ctl p L) X x (X.tr x).length = some (some (.inl s)))
    (hC : epiC p L x (.inl s) = true) : ncoll X x (X.tr x).length < 3 := by
  obtain ⟨hnc, -⟩ := epi_counts hp hX htr hub hx hG (X.tr x).length
  rw [hnc, start_vtc hp hX hx hσ]
  obtain ⟨site, x1, x2, x3⟩ := s
  cases site with
  | sh j =>
    have hsh : TraceScan.shc X x (X.tr x).length = j.val := (words hp hX hx hσ).2.2.2 j rfl
    rw [hsh]; exact j.isLt
  | _ => simp [epiC] at hC

/-- An output lane at a collective role state has made at least three collectives. -/
private theorem ge_n_inr (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (htr : Frame.Tracked (ctl p L) X) (hub : ¬ HasUb X) {S0 : TraceSched.CollSched L}
    (hI : TraceScan.InputWords p X) (hS : TraceScan.EpiSched p L S0) {x : Nat}
    (hx : x < L.threads) (hG : RoleGrp L .epilogue x)
    (hrb : ∀ k, TraceSched.RecvBefore L X S0 x k) {d : Epilogue.D}
    (hσ : Frame.stateAt (ctl p L) X x (X.tr x).length = some (some (.inr ⟨.epilogue, d⟩)))
    (hC : Out.coll d.site = true) : 3 ≤ ncoll X x (X.tr x).length := by
  obtain ⟨hnc, -⟩ := epi_counts hp hX htr hub hx hG (X.tr x).length
  rw [hnc]
  have hF := fits_at hp hX hub hI hS hx hG hrb le_rfl hσ
  obtain ⟨late, n0, v0, o, hP, hn, -, -⟩ := ge_coll_pos hp hF hC
  cases late
  · obtain ⟨rfl, rfl⟩ := NextLag.pl_start1 hP; omega
  · have := NextLag.pl_start2 hp hP; omega

/-- **`WarpSchedRest.rel` of the output warp**: a lane at a collective end site after a
blocking event made its register request, which the request of a released lane of its warp
at the same collective makes ready. -/
theorem ge_rel (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (htr : Frame.Tracked (ctl p L) X) (hub : ¬ HasUb X) (hf : Iface.ThreadFacts L X)
    {S0 : TraceSched.CollSched L} (hI : TraceScan.InputWords p X)
    (hS : TraceScan.EpiSched p L S0)
    (hrb : ∀ g < L.threads, ∀ k, TraceSched.RecvBefore L X S0 g k) {g h : Nat}
    {σ : (ctl p L g).D} {τ : (ctl p L h).D} (hw : SameWarp L g h) (hG : RoleGrp L .epilogue g)
    (hσ : Frame.stateAt (ctl p L) X g (X.tr g).length = some (some σ))
    (hτ : Frame.stateAt (ctl p L) X h (X.tr h).length = some (some τ))
    (hCg : epiC p L g σ = true) (hCh : epiC p L h τ = true)
    (hn : ncoll X g (X.tr g).length = ncoll X h (X.tr h).length)
    (hrel : Step.Released L X g) : Step.Released L X h := by
  have hg : g < L.threads := hw.1.1
  have hh : h < L.threads := hw.1.2.1
  have hGh := roleGrp_closed hw hG
  rcases Nat.eq_zero_or_pos (X.tr h).length with h0 | hpos
  · exact released_nil (List.eq_nil_of_length_eq_zero h0)
  obtain ⟨e, he⟩ := get_of_lt (X := X) (g := h) (show (X.tr h).length - 1 < (X.tr h).length by
    omega)
  have hue := Time.noUb_get hub he
  by_cases hb : e.kind.resume = .blocking false
  swap
  · exact Step.Released.of_get fun q hq => by rw [he] at hq; cases hq; exact hb
  obtain ⟨τ0, hτ0⟩ := followed hp hX htr he hue
  have hnx : (ctl p L h).next τ0 e = some (some τ) := by
    have h1 := Frame.stateAt_succ (C := ctl p L) (X := X) (g := h) he
    rw [show (X.tr h).length - 1 + 1 = (X.tr h).length by omega, hτ, hτ0] at h1
    exact h1.symm
  obtain ⟨inc, n, inst, hk⟩ := ge_last_req hp hX hh hGh hτ0 he hue hnx hCh hb
  obtain ⟨pch, kh⟩ := e
  simp only at hk
  subst hk
  have hreqh : SetMaxNReg.Request X (h, (X.tr h).length - 1) pch inc n inst := he
  -- `h` is at a role state, so it made at least three collectives; so did `g`
  have hnh : 3 ≤ ncoll X h (X.tr h).length := by
    rcases τ with s' | ⟨i, d⟩
    · exfalso
      obtain ⟨_, _, -, -, h3⟩ := req_entry hp hX htr (wl_roleFacts hp hX htr hf) hh hreqh
      rw [hτ0] at h3
      simp only [Option.some.injEq] at h3
      subst h3
      exact br_next_inr_inl (R := roleCtl p L) hnx
    · have hi := no_stub hp hX hh hτ
      rw [hGh] at hi
      subst hi
      exact ge_n_inr hp hX htr hub hI hS hh hGh (hrb h hh) hτ hCh
  rcases σ with s | ⟨i, d⟩
  · have := ge_n_inl hp hX htr hub hg hG hσ hCg; omega
  have hi := no_stub hp hX hg hσ
  rw [hG] at hi
  subst hi
  -- `g`'s request, at its role's first state
  obtain ⟨k0, -, s0, e0, -, -, h3, -⟩ := inr_entry (R := roleCtl p L) hσ
  have hlt : k0 + 1 < (X.tr g).length := by
    by_contra hge
    have hk : k0 + 1 = (X.tr g).length := by
      have := (Frame.stateAt_of_le (C := ctl p L) (X := X) (g := g) (k := k0 + 1)
        (by omega)) ▸ h3
      rcases Nat.lt_or_ge (X.tr g).length (k0 + 1) with hl | hl
      · exfalso
        have h4 := Frame.stateAt_of_le (C := ctl p L) (X := X) (g := g) (k := k0 + 1)
          (by omega)
        rw [h4, hσ] at h3
        simp only [Option.some.injEq, Sum.inr.injEq, Sigma.mk.inj_iff, heq_eq_eq, true_and]
          at h3
        subst h3
        rw [ge_init_epiC] at hCg
        cases hCg
      · omega
    rw [hk, hσ] at h3
    simp only [Option.some.injEq, Sum.inr.injEq, Sigma.mk.inj_iff, heq_eq_eq, true_and] at h3
    subst h3
    rw [ge_init_epiC] at hCg
    cases hCg
  obtain ⟨eg, heg⟩ := get_of_lt (X := X) (g := g) hlt
  have hug := Time.noUb_get hub heg
  obtain ⟨t, ins, o, hat, -, hc, hfi⟩ := fires hp hX heg hug h3
  have hEg : Epilogue.Ev p L g (roleCtl p L g .epilogue).init eg := Epilogue.shape hp hat hc hfi
  obtain ⟨incg, ng, instg, hkg⟩ := hEg
  obtain ⟨pcg, kg⟩ := eg
  simp only at hkg
  subst hkg
  have hreqg : SetMaxNReg.Request X (g, k0 + 1) pcg incg ng instg := heg
  have ho : SetMaxNReg.ordinal X (g, k0 + 1) = SetMaxNReg.ordinal X (h, (X.tr h).length - 1) := by
    rw [ge_ord0 hp hX htr hf hg hreqg, ge_ord0 hp hX htr hf hh hreqh]
  obtain ⟨rfl, rfl, rfl⟩ := req_uniform hp hX htr hub hf hw hreqg hreqh ho
  have hsame : SetMaxNReg.SameRequest L X (g, k0 + 1) (h, (X.tr h).length - 1) :=
    ⟨hw, ho, pcg, incg, ng, instg, inst, hreqg, hreqh⟩
  have hready : Ready L X (g, k0 + 1) := by
    rcases Nat.lt_or_ge (k0 + 2) (X.tr g).length with hl | hl
    · refine hX.dependency.ready _ ?_
      unfold Returned
      rw [heg]
      simp only [Kind.resume]
      exact hl
    · have hk : k0 + 1 = (X.tr g).length - 1 := by omega
      rw [hk] at heg ⊢
      exact hrel.ready _ _ heg rfl
  have hrh := SetMaxNReg.ready_of_sameRequest hreqg hsame hready
  refine ⟨fun pc' k hq _ => ?_⟩
  exact hrh

/-- **`WarpSchedRest.exit` of the output warp**: an exited lane made all its collectives, more
than a lane of its warp at a collective site. -/
theorem ge_exit (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (htr : Frame.Tracked (ctl p L) X) (hub : ¬ HasUb X) {S0 : TraceSched.CollSched L}
    (hI : TraceScan.InputWords p X) (hS : TraceScan.EpiSched p L S0)
    (hrb : ∀ g < L.threads, ∀ k, TraceSched.RecvBefore L X S0 g k) {g h j pc : Nat}
    {σ : (ctl p L g).D} (hw : SameWarp L g h) (hG : RoleGrp L .epilogue g)
    (hσ : Frame.stateAt (ctl p L) X g (X.tr g).length = some (some σ))
    (hC : epiC p L g σ = true) (hx : X.get (h, j) = some ⟨pc, .exit⟩) :
    ncoll X g (X.tr g).length < ncoll X h (X.tr h).length := by
  have hg : g < L.threads := hw.1.1
  have hh : h < L.threads := hw.1.2.1
  have hGh := roleGrp_closed hw hG
  have hcta : g / L.block = h / L.block := hw.1.2.2
  -- the exited lane's count
  have hj : j + 1 = (X.tr h).length := by
    obtain ⟨r, hr⟩ := hX.thr h hh
    exact run_end_last hr (j := j) hx (.inr rfl)
  have hue : ∀ f, (Event.mk pc .exit).kind ≠ .ub f := fun f h => by cases h
  obtain ⟨τ, hτ⟩ := followed hp hX htr hx hue
  rcases τ with s | ⟨i, d⟩
  · exact absurd rfl (start_not_exit (start_ev hp hX hx hue hτ)
      (inl_exit (R := roleCtl p L) hτ))
  have hi := no_stub hp hX hh hτ
  rw [hGh] at hi
  subst hi
  obtain ⟨t, ins, o, hat, -, hc, hfi⟩ := fires hp hX hx hue hτ
  have hE : Epilogue.Ev p L h d ⟨pc, .exit⟩ := Epilogue.shape hp hat hc hfi
  have hF := fits_at hp hX hub hI hS hh hGh (hrb h hh) (by omega) hτ
  obtain ⟨hnc, -⟩ := epi_counts hp hX htr hub hh hGh (X.tr h).length
  have hs1 := countP_succ (X := X) hx Execution.isShfl
  have hv1 := countP_succ (X := X) hx TraceScan.isVoteE
  have hnh : ncoll X h (X.tr h).length = TraceScan.shc X h j + TraceScan.vtc X h j := by
    rw [hnc]
    simp only [TraceScan.shc, TraceScan.vtc]
    rw [← hj, hs1, hv1]
    simp [Execution.isShfl, TraceScan.isVoteE]
  rw [hnh]
  generalize TraceScan.shc X h j = ns at hF ⊢
  generalize TraceScan.vtc X h j = nv at hF ⊢
  -- the exit site's reference values
  obtain ⟨late, hsx⟩ : ∃ late, d.site = .exit late := by
    unfold Epilogue.Ev at hE
    split at hE <;> rename_i hs <;> simp_all [Epilogue.isStore]
  simp only [TraceScan.Fits, hsx] at hF
  obtain ⟨n0', v0', hP', R, hE', hcase⟩ := hF
  rw [← hcta] at hP' hE' hcase
  have hNh : ns + nv = n0' + v0' + TraceScan.passLen p (g / L.block) late := by
    rcases hcase with ⟨hv, h1, h2⟩ | ⟨b, hB, hv, h1, h2, -⟩
    · rw [NextLag.pl_novote hp hE' hv]; omega
    · rw [NextLag.pl_vote hp hE' hv, ← hB.unique (TraceScan.balOf_balv R)]; omega
  have hn0 : 3 ≤ n0' + v0' := by
    cases late
    · obtain ⟨rfl, rfl⟩ := NextLag.pl_start1 hP'; omega
    · have := NextLag.pl_start2 hp hP'; omega
  rcases σ with s | ⟨i, dg⟩
  · have := ge_n_inl hp hX htr hub hg hG hσ hC; omega
  have hig := no_stub hp hX hg hσ
  rw [hG] at hig
  subst hig
  have hFg := fits_at hp hX hub hI hS hg hG (hrb g hg) le_rfl hσ
  obtain ⟨hncg, -⟩ := epi_counts hp hX htr hub hg hG (X.tr g).length
  rw [hncg]
  obtain ⟨lg, n0, v0, o, hP, hn, ho, -⟩ := ge_coll_pos hp hFg hC
  rw [hn]
  cases lg <;> cases late
  · obtain ⟨h1, h2⟩ := hP.unique hP'; omega
  · have := NextLag.pl_start2 hp hP'
    obtain ⟨rfl, rfl⟩ := NextLag.pl_start1 hP
    omega
  · exfalso
    simp only [TraceScan.PassStart, ↓reduceIte] at hP
    obtain ⟨R', bal', hpk, -, -⟩ := hP
    obtain ⟨hR', hb', -⟩ := TraceScan.picked_eq hp hpk
    have hR := (TraceScan.endR_eq hp hE').symm
    rcases hcase with ⟨hv, -, -⟩ | ⟨b, hB, -, -, -, hnp⟩
    · rw [hR, ← hR'] at hv
      rw [hpk.2.2.1] at hv
      cases hv
    · apply hnp rfl
      rw [hR, ← hR', hB.unique (TraceScan.balOf_balv R), hR, ← hR', ← hb']
      exact hpk
  · obtain ⟨h1, h2⟩ := hP.unique hP'; omega

/-- **The schedule-free fields of the output warp's warp schedule** (`NextLag.WarpSchedRest`). -/
theorem epiSchedRest (hp : Pre p L m) (hmax : Maximal L kernel Assumptions.all m X)
    (htr : Frame.Tracked (ctl p L) X) (hub : ¬ HasUb X) (hf : Iface.ThreadFacts L X)
    {S0 : TraceSched.CollSched L} (hI : TraceScan.InputWords p X)
    (hS : TraceScan.EpiSched p L S0)
    (hrb : ∀ g < L.threads, ∀ k, TraceSched.RecvBefore L X S0 g k) :
    WarpSchedRest p L X (RoleGrp L .epilogue) (epiC p L) where
  stop hg hG hpd := ge_stop hp hmax htr hub hg hG hpd
  tmpl hg hG hσ hat _ hc hs := ge_tmpl hp hmax.1 hg hG hσ hat hc hs
  same hw hG hσ hτ hCg hCh hn hat hat' hc _ _ _ _ :=
    ge_same hp hmax.1 htr hub hI hS hrb hw hG hσ hτ hCg hCh hn hat hat' hc
  rel hw hG hσ hτ hCg hCh hn hrel :=
    ge_rel hp hmax.1 htr hub hf hI hS hrb hw hG hσ hτ hCg hCh hn hrel
  exit hw hG hσ hC hx := ge_exit hp hmax.1 htr hub hI hS hrb hw hG hσ hC hx

/-- **The output warp's group lag** (`NextRest.epi`), with `S := Facts.schedS p L X`:
`hS := Facts.follows_epi`, `hrb` from `Facts.sched_core`, `hI := Local.inputWords hp hX`. -/
theorem epiGroupLag_all (hp : Pre p L m) (hmax : Maximal L kernel Assumptions.all m X)
    (htr : Frame.Tracked (ctl p L) X) (hub : ¬ HasUb X) (hf : Iface.ThreadFacts L X)
    {S0 : TraceSched.CollSched L} (hI : TraceScan.InputWords p X)
    (hS : TraceScan.EpiSched p L S0)
    (hrb : ∀ g < L.threads, ∀ k, TraceSched.RecvBefore L X S0 g k) :
    GroupLag p L X (RoleGrp L .epilogue) :=
  epiGroupLag' hp hmax.1 htr hub hf hI hS hrb (epiSchedRest hp hmax htr hub hf hI hS hrb)

end GroupEpi

end
end PTX.Kernels.TmlFa4Fwd.Proof.CollPins

namespace PTX.Kernels.TmlFa4Fwd.Proof.CollPins
open PTX PTX.V5 PTX.V5.Core PTX.V5.Progress PTX.Kernels.TmlFa4Fwd.Proof.Thread
open PTX.Kernels.TmlFa4Fwd.Proof.Time PTX.Kernels.TmlFa4Fwd.Proof.Next
open PTX.Kernels.TmlFa4Fwd.Proof.NextColl PTX.Kernels.TmlFa4Fwd.Proof.NextLag
open PTX.Kernels.TmlFa4Fwd.Proof.Agree PTX.Kernels.TmlFa4Fwd.Proof.TraceSched
open PTX.Kernels.TmlFa4Fwd.Proof.TraceScan PTX.Kernels.TmlFa4Fwd.Proof.TraceScan.Corr

noncomputable section

variable {p : Params} {L : Launch} {m : Mem0} {X : Execution}

section GroupCorr2

/-! ### The correction warps' `tcgen05` schedule -/

/-- A rescale collective's offset in its band (load `6 + 6 c`, wait `8 + 6 c`, store
`10 + 6 c`, the store wait 56). -/
@[expose] def rOff (o : Nat) : Nat := if o < 24 then 6 + 6 * (o / 3) + 2 * (o % 3) else 56

/-- The time of collective `o` of rescale ballot `i`'s rescale. -/
@[expose] def tAt (p : Params) (i o : Nat) : Nat := clk p (1 + i / 2) (bandC (i % 2) + rOff o)

/-- A final collective's offset (load `114 + 8 j`, wait `116 + 8 j`, in its stage's band). -/
@[expose] def fOff (o : Nat) : Nat := bandC (o / 32 % 2) + 114 + 8 * (o % 32 / 2) + 2 * (o % 2)

/-- The time of final collective `o` after `R` rounds. -/
@[expose] def fT (p : Params) (R o : Nat) : Nat := clk p (1 + R) (fOff o)

/-- The times of rescale ballot `i`'s collectives. -/
@[expose] def tblk (p : Params) (S : CollSched L) (c w i : Nat) : List Nat :=
  if dec p S c w i then (List.range 25).map (tAt p i) else []

/-- The times of the first `i` rescale ballots' collectives. -/
@[expose] def tres (p : Params) (S : CollSched L) (c w i : Nat) : List Nat :=
  ((List.range i).map (tblk p S c w)).flatten

/-- The times of warp `w` of CTA `c`'s collectives. -/
@[expose] def tList (p : Params) (S : CollSched L) (c w : Nat) : List Nat :=
  tres p S c w (2 * nRc p L c) ++ (List.range 64).map (fT p (nRc p L c))

/-- **The time of the `n`-th warp-collective `tcgen05` event of warp `w` of CTA `c`**, past
them a time after every correction state. -/
@[expose] def Stc (p : Params) (S : CollSched L) (c w n : Nat) : Nat :=
  if picks p c then (tList p S c w).getD n (doneBase p + 7 + n) else doneBase p + 7 + n

theorem tres_succ (S : CollSched L) (c w i : Nat) :
    tres p S c w (i + 1) = tres p S c w i ++ tblk p S c w i := by
  simp [tres, List.range_succ]

theorem tres_length (S : CollSched L) (c w : Nat) :
    ∀ i, (tres p S c w i).length = Rb p S c w i := by
  intro i
  induction i with
  | zero => simp [tres, Rb, resc]
  | succ i ih =>
    rw [tres_succ, List.length_append, ih, rb_succ]
    simp only [tblk]
    split <;> simp

theorem tres_prefix (S : CollSched L) (c w : Nat) :
    ∀ {i n}, i ≤ n → ∃ t, tres p S c w n = tres p S c w i ++ t := by
  intro i n h
  induction n with
  | zero => exact ⟨[], by obtain rfl : i = 0 := by omega
                          simp⟩
  | succ n ih =>
    rcases Nat.eq_or_lt_of_le h with rfl | h
    · exact ⟨[], by simp⟩
    · obtain ⟨t, ht⟩ := ih (by omega)
      exact ⟨t ++ tblk p S c w n, by rw [tres_succ, ht, List.append_assoc]⟩

theorem tList_resc (S : CollSched L) {c w i o : Nat} (hi : i < 2 * nRc p L c)
    (hd : dec p S c w i = true) (ho : o < 25) :
    (tList p S c w)[Rb p S c w i + o]? = some (tAt p i o) := by
  obtain ⟨t, ht⟩ := tres_prefix (p := p) S c w (show i + 1 ≤ 2 * nRc p L c by omega)
  rw [tList, ht, tres_succ, List.append_assoc, List.append_assoc,
    List.getElem?_append_right (by rw [tres_length]; omega)]
  simp only [tres_length, Nat.add_sub_cancel_left, tblk, hd, ↓reduceIte]
  rw [List.getElem?_append_left (by simpa using ho)]
  simp [ho]

theorem tList_fin (S : CollSched L) {c w o : Nat} (ho : o < 64) :
    (tList p S c w)[Rb p S c w (2 * nRc p L c) + o]? = some (fT p (nRc p L c) o) := by
  rw [tList, List.getElem?_append_right (by rw [tres_length]; omega)]
  simp [tres_length, ho]

theorem tList_length (S : CollSched L) (c w : Nat) :
    (tList p S c w).length = Rb p S c w (2 * nRc p L c) + 64 := by
  simp [tList, tres_length]

theorem stc_resc (S : CollSched L) {c w i o : Nat} (hk : picks p c = true)
    (hi : i < 2 * nRc p L c) (hd : dec p S c w i = true) (ho : o < 25) :
    Stc p S c w (Rb p S c w i + o) = tAt p i o := by
  simp only [Stc, hk, ↓reduceIte, List.getD_eq_getElem?_getD, tList_resc S hi hd ho,
    Option.getD_some]

theorem stc_fin (S : CollSched L) {c w o : Nat} (hk : picks p c = true) (ho : o < 64) :
    Stc p S c w (Rb p S c w (2 * nRc p L c) + o) = fT p (nRc p L c) o := by
  simp only [Stc, hk, ↓reduceIte, List.getD_eq_getElem?_getD, tList_fin S ho, Option.getD_some]

theorem stc_past (S : CollSched L) {c w n : Nat}
    (hn : Rb p S c w (2 * nRc p L c) + 64 ≤ n) : Stc p S c w n = doneBase p + 7 + n := by
  unfold Stc
  split
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by rw [tList_length]; omega)]
    rfl
  · rfl

/-- The first collective's time of rescale ballot `i` (the final loads' at `2 R`). -/
@[expose] def tLow (p : Params) (R i : Nat) : Nat := if i < 2 * R then tAt p i 0 else fT p R 0

theorem tLow_lt (p : Params) {R i : Nat} (hi : i < 2 * R) : tLow p R i < tLow p R (i + 1) := by
  unfold tLow tAt fT fOff rOff clk span bandC
  simp only [hi, ↓reduceIte, show (0 : Nat) < 24 by omega]
  split_ifs <;> omega

theorem stc_low (S : CollSched L) {c w : Nat} (hk : picks p c = true) :
    ∀ i, i ≤ 2 * nRc p L c → tLow p (nRc p L c) i ≤ Stc p S c w (Rb p S c w i) := by
  intro i hi
  obtain ⟨m, hm⟩ : ∃ m, 2 * nRc p L c - i = m := ⟨_, rfl⟩
  induction m generalizing i with
  | zero =>
    have hi2 : i = 2 * nRc p L c := by omega
    have h := stc_fin (p := p) S (c := c) (w := w) hk (o := 0) (by omega)
    simp only [Nat.add_zero] at h
    rw [hi2, h]
    unfold tLow
    simp
  | succ m ih =>
    have hlt : i < 2 * nRc p L c := by omega
    by_cases hd : dec p S c w i = true
    · have h := stc_resc (p := p) S hk hlt hd (o := 0) (by omega)
      simp only [Nat.add_zero] at h
      rw [h]
      simp only [tLow, hlt, ↓reduceIte, le_refl]
    · have h1 := ih (i + 1) (by omega) (by omega)
      have h2 : Rb p S c w (i + 1) = Rb p S c w i := by
        rw [rb_succ]; simp [hd]
      rw [h2] at h1
      exact (tLow_lt p hlt).le.trans h1

/-- **The blocked `bar.arrive 2` of a lane of warps 0 to 12**: a lane of its warp with at most
as many barrier-2 events is behind it (the arrive analogue of `Agree.bar2Late`). -/
theorem bar2ArrLag (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (ht : Frame.Tracked (ctl p L) X) (hub : ¬ HasUb X) (hf : Iface.ThreadFacts L X)
    {S : CollSched L} {pr : Nat → Nat → Bool} (hSs : TraceSoft.SoftSched p L S)
    (hSc : Follows L S .correction (Corr.corrColl p L pr) (Corr.corrTotal p L))
    (hSm : TraceScanMma.MmaSched p L S) (hrb : ∀ g < L.threads, ∀ k, RecvBefore L X S g k)
    {Grp : Nat → Prop} : BlockedLag p L X Grp (Execution.isBarId 2) (ArrW X 2) := by
  intro g Y hg _ hpd _ hW hw hc
  obtain ⟨pc, cnt, hK⟩ := hW
  have hY : Y < L.threads := hw.1.2.1
  have hlen : 0 < (X.tr g).length := by
    have := (List.getElem?_eq_some_iff.mp
      (show (X.tr g)[(X.tr g).length - 1]? = _ from hK)).1
    omega
  have hcls := fun {h k : Nat} {σ : (Thread.ctl p L h).D} (hh : h < L.threads)
    (hwh : Thread.warp L h < 13) (hk : k ≤ (X.tr h).length)
    (hσ : Frame.stateAt (Thread.ctl p L) X h k = some (some σ)) =>
    cls_at hp hX hub hSs hSc hSm hrb hh hwh hk hσ
  have hwg : Thread.warp L g < 13 := hf.sched.bar_warp hg hK
  have hwY : Thread.warp L Y < 13 := by
    rw [← show Thread.warp L g = Thread.warp L Y from hw.2]; exact hwg
  have htf : tf p L Y = tf p L g := by
    show (Thread.tileMap p L (Y / L.block)).isSome = (Thread.tileMap p L (g / L.block)).isSome
    rw [hw.1.2.2]
  obtain ⟨σK, hσK⟩ := Thread.followed hp hX ht hK (fun f h => by cases h)
  have hbK : Execution.isBarId 2 ⟨pc, .bar 2 cnt .arrive⟩ = true := rfl
  have hs := Thread.countP_succ (X := X) hK (Execution.isBarId 2)
  rw [Nat.sub_add_cancel hlen] at hs
  have hcK := hcls hg hwg (Nat.sub_le _ _) hσK
  have hp1 : 1 ≤ b2c X g ((X.tr g).length - 1) := by
    by_contra h0
    have h0' : Iface.bars X g ((X.tr g).length - 1) Iface.barTmem = 0 := by
      have : b2c X g ((X.tr g).length - 1) = 0 := by omega
      exact this
    have := hf.sched.bar_sync hg hK (.inr h0')
    cases this
  have hone : b2c X g ((X.tr g).length - 1) = 1 := by
    rcases hcK with ⟨h0, -⟩ | ⟨-, -, hn⟩ | ⟨h1, -⟩ | ⟨-, -, hn⟩
    · omega
    · rw [hn _ hK] at hbK; cases hbK
    · exact h1
    · rw [hn _ hK] at hbK; cases hbK
  have hW : endT p (tf p L g) 4 + 1 ≤ threadTime (timed p L) X g := by
    rcases hσ' : Frame.stateAt (Thread.ctl p L) X g (X.tr g).length with _ | _ | σ'
    · rw [threadTime_stop hσK hσ']
      rcases hcK with ⟨h0, -⟩ | ⟨-, -, hn⟩ | ⟨-, h, -⟩ | ⟨-, h, -⟩
      · omega
      · rw [hn _ hK] at hbK; cases hbK
      · omega
      · have : endT p (tf p L g) 4 ≤ endT p (tf p L g) 6 := by unfold endT; split <;> omega
        omega
    · exact (ht g _ hpd.1 hσ').elim
    · rw [threadTime_of hσ']
      have h2 : b2c X g (X.tr g).length = 2 := by
        simp only [b2c] at hone ⊢; rw [hs, hone]; rfl
      rcases hcls hg hwg le_rfl hσ' with ⟨h0, -⟩ | ⟨h1, -⟩ | ⟨h1, -⟩ | ⟨-, h, -⟩
      · omega
      · omega
      · omega
      · have : endT p (tf p L g) 4 + 1 ≤ endT p (tf p L g) 6 := by
          unfold endT; split <;> omega
        omega
  have hcY : b2c X Y (X.tr Y).length ≤ 1 := by
    have : (X.tr Y).countP (Execution.isBarId 2) ≤ 1 := by
      have h := hc; simp only [b2c] at hone; exact h.trans hone.le
    simpa [b2c] using this
  refine ⟨⟨hY, noCanceled hX, fun pc' hx => ?_⟩, ?_⟩
  · obtain ⟨k, hk⟩ : ∃ k, X.get (Y, k) = some ⟨pc', .exit⟩ := ⟨_, exit_get hx⟩
    have h2 := hf.sched.bar_exit hY hwY hk
    have hle : Iface.bars X Y k Iface.barTmem ≤ b2c X Y (X.tr Y).length := by
      simp only [b2c, List.take_length]; exact (List.take_sublist _ _).countP_le
    omega
  have hlt : scanBase + 4 < endT p (tf p L g) 4 := by
    unfold endT doneBase endBase tailBase clk pipeBase primeBase scanBase; split <;> omega
  rcases threadTime_cases (p := p) (L := L) (X := X) (g := Y) with
    ⟨σ, hσ, htt⟩ | ⟨σ, hσ, hnone, htt⟩ | htt
  · rw [htt]
    rcases hcls hY hwY le_rfl hσ with ⟨-, h⟩ | ⟨-, h, -⟩ | ⟨-, h, -⟩ | ⟨h2, -⟩
    · omega
    · rw [htf] at h; omega
    · rw [htf] at h; omega
    · omega
  · rw [htt]
    have hl0 : 0 < (X.tr Y).length := by
      rcases Nat.eq_zero_or_pos (X.tr Y).length with h | h
      · rw [h] at hσ hnone; rw [hσ] at hnone; cases hnone
      · exact h
    obtain ⟨e, he⟩ := Thread.get_of_lt (X := X) (g := Y) (show (X.tr Y).length - 1 < _ by omega)
    have hsY := Thread.countP_succ (X := X) he (Execution.isBarId 2)
    rw [Nat.sub_add_cancel hl0] at hsY
    have hle : b2c X Y ((X.tr Y).length - 1) ≤ b2c X Y (X.tr Y).length := by
      simp only [b2c]; rw [hsY]; omega
    rcases hcls hY hwY (Nat.sub_le _ _) hσ with ⟨-, h⟩ | ⟨-, h, -⟩ | ⟨h1, -, hn⟩ | ⟨h2, -⟩
    · omega
    · rw [htf] at h; omega
    · have := hn e he
      simp only [b2c] at h1 hcY
      rw [hsY, h1, this] at hcY
      simp at hcY
    · omega
  · omega

theorem mem_tres (S : CollSched L) {c w i x : Nat} (h : x ∈ tres p S c w i) :
    ∃ j < i, ∃ o < 25, x = tAt p j o := by
  simp only [tres, List.mem_flatten, List.mem_map, List.mem_range] at h
  obtain ⟨l, ⟨j, hj, rfl⟩, hx⟩ := h
  simp only [tblk] at hx
  split at hx
  · simp only [List.mem_map, List.mem_range] at hx
    obtain ⟨o, ho, rfl⟩ := hx
    exact ⟨j, hj, o, ho, rfl⟩
  · simp at hx

theorem tAt_lt (p : Params) {i j o o' : Nat} (ho : o < 25) (ho' : o' < 25)
    (h : i < j ∨ (i = j ∧ o < o')) : tAt p i o < tAt p j o' := by
  unfold tAt rOff clk span bandC
  split_ifs <;> omega

theorem tAt_fT (p : Params) {R i o o' : Nat} (hi : i < 2 * R) (ho : o < 25) :
    tAt p i o < fT p R o' := by
  unfold tAt fT fOff rOff clk span bandC
  split_ifs <;> omega

theorem fT_lt (p : Params) (R : Nat) {o o' : Nat} (ho' : o' < 64) (h : o < o') :
    fT p R o < fT p R o' := by
  unfold fT fOff clk span bandC
  omega

theorem tList_pw (S : CollSched L) (c w : Nat) : (tList p S c w).Pairwise (· < ·) := by
  unfold tList
  rw [List.pairwise_append]
  refine ⟨?_, ?_, ?_⟩
  · unfold tres
    rw [List.pairwise_flatten]
    refine ⟨fun l hl => ?_, ?_⟩
    · simp only [List.mem_map, List.mem_range] at hl
      obtain ⟨i, -, rfl⟩ := hl
      simp only [tblk]
      split
      · rw [List.pairwise_map]
        exact List.pairwise_lt_range.imp_of_mem fun ha hb hab =>
          tAt_lt p (List.mem_range.mp ha) (List.mem_range.mp hb) (.inr ⟨rfl, hab⟩)
      · exact List.Pairwise.nil
    · rw [List.pairwise_map]
      refine List.pairwise_lt_range.imp_of_mem fun {i j} _ _ hij x hx y hy => ?_
      simp only [tblk] at hx hy
      split at hx
      · split at hy
        · simp only [List.mem_map, List.mem_range] at hx hy
          obtain ⟨o, ho, rfl⟩ := hx
          obtain ⟨o', ho', rfl⟩ := hy
          exact tAt_lt p ho ho' (.inl hij)
        · simp at hy
      · simp at hx
  · rw [List.pairwise_map]
    exact List.pairwise_lt_range.imp_of_mem fun _ hb hab =>
      fT_lt p _ (List.mem_range.mp hb) hab
  · intro x hx y hy
    obtain ⟨j, hj, o, ho, rfl⟩ := mem_tres S hx
    simp only [List.mem_map, List.mem_range] at hy
    obtain ⟨o', -, rfl⟩ := hy
    exact tAt_fT p hj ho

theorem tList_lt (S : CollSched L) {c w : Nat} (hR : nRc p L c + 1 ≤ bmax p) :
    ∀ x ∈ tList p S c w, x < doneBase p + 7 := by
  intro x hx
  have hb : clk p (1 + nRc p L c) 3000 < doneBase p := by
    unfold doneBase endBase tailBase clk span
    have := Nat.mul_le_mul_left 4096 hR
    omega
  simp only [tList, List.mem_append, List.mem_map, List.mem_range] at hx
  rcases hx with hx | ⟨o, ho, rfl⟩
  · obtain ⟨j, hj, o, ho, rfl⟩ := mem_tres S hx
    have : tAt p j o ≤ clk p (1 + nRc p L c) 3000 := by
      have := Nat.mul_le_mul_left 4096 (show 1 + j / 2 ≤ 1 + nRc p L c by omega)
      unfold tAt rOff clk span bandC
      split_ifs <;> omega
    omega
  · have : fT p (nRc p L c) o ≤ clk p (1 + nRc p L c) 3000 := by
      unfold fT fOff clk span bandC
      omega
    omega

/-- **The `tcgen05` schedule increases.** -/
theorem stc_mono (S : CollSched L) {c w : Nat} (hR : nRc p L c + 1 ≤ bmax p) (n : Nat) :
    Stc p S c w n < Stc p S c w (n + 1) := by
  unfold Stc
  split
  · simp only [List.getD_eq_getElem?_getD]
    rcases Nat.lt_or_ge (n + 1) (tList p S c w).length with h | h
    · rw [List.getElem?_eq_getElem h, List.getElem?_eq_getElem (by omega)]
      exact List.pairwise_iff_getElem.mp (tList_pw S c w) n (n + 1) (by omega) h (by omega)
    · rw [List.getElem?_eq_none (show (tList p S c w).length ≤ n + 1 by omega)]
      rcases Nat.lt_or_ge n (tList p S c w).length with h' | h'
      · rw [List.getElem?_eq_getElem h']
        have := tList_lt S hR _ (List.getElem_mem h')
        simp only [Option.getD_some, Option.getD_none]
        omega
      · rw [List.getElem?_eq_none h']
        simp
  · omega

theorem stc_le (S : CollSched L) {c w : Nat} (hR : nRc p L c + 1 ≤ bmax p) {a b : Nat}
    (h : a ≤ b) : Stc p S c w a ≤ Stc p S c w b := by
  induction b with
  | zero => rw [Nat.le_zero.mp h]
  | succ b ih =>
    rcases Nat.eq_or_lt_of_le h with rfl | h
    · exact le_rfl
    · exact (ih (by omega)).trans (stc_mono S hR b).le

theorem stc_ge (S : CollSched L) (c w n : Nat) : pipeBase p ≤ Stc p S c w n := by
  unfold Stc
  split
  · simp only [List.getD_eq_getElem?_getD]
    rcases Nat.lt_or_ge n (tList p S c w).length with h | h
    · rw [List.getElem?_eq_getElem h]
      simp only [Option.getD_some]
      have hm := List.getElem_mem h
      generalize (tList p S c w)[n] = x at hm ⊢
      simp only [tList, List.mem_append, List.mem_map, List.mem_range] at hm
      rcases hm with hm | ⟨o, -, rfl⟩
      · obtain ⟨j, -, o, -, rfl⟩ := mem_tres S hm
        unfold tAt clk; omega
      · unfold fT clk; omega
    · rw [List.getElem?_eq_none h]
      simp only [Option.getD_none]
      unfold doneBase endBase tailBase clk; omega
  · unfold doneBase endBase tailBase clk; omega

private theorem gc2_nb_cls {g : Nat} (hw : Iface.IsCorr L g) (st : Fin 2) :
    Correction.cls L g (.nb st) =
      Execution.isBarId (Iface.statId st.val (Iface.warp L g - 8)) := by
  funext e
  obtain ⟨pc, kd⟩ := e
  cases kd
  case bar id c md =>
    simp only [Correction.cls, Execution.isBarId, TraceCorr.nbW_toNat hw.1 hw.2]
    by_cases h : id = Iface.statId st.val (Iface.warp L g - 8) <;> simp [h]
  all_goals rfl

private theorem gc2_r_eq (s : Correction.Site) {r1 r2 : Nat}
    (h : Corr.baseB s + 2 * r2 = 1 + TraceCorr.cnt s r1 .b2 + TraceCorr.cnt s r1 (.sb 0) +
      TraceCorr.cnt s r1 (.sb 1)) (st : Fin 2) :
    TraceCorr.cnt s r1 (.sb st) = TraceCorr.cnt s r2 (.sb st) := by
  rcases TraceCorr.fin2 st with rfl | rfl
  all_goals cases s
  all_goals (try (rename_i a; rcases TraceCorr.fin2 a with rfl | rfl))
  all_goals (try (rename_i a b; rcases TraceCorr.fin2 a with rfl | rfl))
  all_goals (try (rename_i a; rcases TraceCorr.fin2 a with rfl | rfl))
  all_goals (try (rename_i a b; cases (a : Epilogue.Scan)))
  all_goals (try (rename_i l; cases l))
  all_goals (simp only [TraceCorr.cnt, TraceCorr.vec, TraceCorr.final1, TraceCorr.first1,
    Corr.baseB, Correction.scanLate, ↓reduceIte, Bool.false_eq_true] at h ⊢)
  all_goals omega

private theorem gc2_late (s : Correction.Site) : Cr.late s = lateOf s := by
  cases s <;> rfl

private theorem gc2_outLate (s : Correction.Site) : Out.late (siteE s) = Cr.late s := by
  cases s <;> rfl

private theorem gc2_passTime_le (b c : Nat) (co : Bool) : passTime b c co ≤ b + 2 * c := by
  unfold passTime; split <;> omega

/-- The ballots of a correction lane at a site of the tile's part (as `cpos`, with the round
of the reference values). -/
private theorem gc2_cpos (hp : Pre p L m) {g : Nat} {d : Correction.Control.D}
    {ns nv' : Nat} (hs : (toE d).site = .ready 0) (hFit : Fits p L g (toE d) ns nv') :
    ns + nv' = n1 p (g / L.block) ∧ picks p (g / L.block) = true := by
  have hk := mid_picks hp hs hFit
  simp only [Fits, hs] at hFit
  obtain ⟨R, bal, ⟨hC, hns, hnv'⟩, -, -⟩ := hFit
  have hv : votes p (g / L.block) false = true := by
    simp only [picks, Bool.and_eq_true] at hk; exact hk.1
  refine ⟨?_, hk⟩
  obtain ⟨rfl, rfl, -⟩ := picked_eq hp hC.1
  simp only [n1, passLen, hv, ↓reduceIte]
  omega

private theorem gc2_none_tc {s : Correction.Site} (h : Cr.part s = none) : tcSite s = false := by
  cases s <;> simp_all [Cr.part, tcSite]

private theorem gc2_none_pos {s : Correction.Site} (h : Cr.part s = none) (B : Nat → Nat)
    (F j : Nat) : pos B F s j = (lateOf s).toNat * F := by
  cases s <;> simp_all [Cr.part, pos]


private theorem gc2_rOff {o : Nat} (h : o < 24) : rOff o = 6 + 6 * (o / 3) + 2 * (o % 3) := by
  simp [rOff, h]

private theorem gc2_sub (a : Nat) : a + 2 - 1 = a + 1 := by omega

private theorem gc2_as1 (a b : Nat) : a + b + 1 = a + (b + 1) := by omega

private theorem gc2_as2 (a b : Nat) : a + b + 2 = a + (b + 2) := by omega

set_option hygiene false in
/-- Normalizes a part site's table and `key`: the site's counts, slot and offset. -/
macro "gc2_simp" : tactic => `(tactic| (
  simp only [tcSite, pos, phV, TraceCorr.cnt, TraceCorr.vec, TraceCorr.final1,
    TraceCorr.first1, Cr.tailOff, Cr.roundOff, Fin.val_zero, Fin.val_one, Fin.isValue,
    Nat.add_zero, Nat.zero_add,
    Nat.add_sub_cancel, ↓reduceIte, Option.getD_none, Option.getD_some, Bool.true_eq_false,
    Bool.false_eq_true, true_implies, false_implies, and_true, true_and, Nat.sub_zero, slotOf,
    clk, bandC, fOff, span, Nat.mul_zero, Nat.mul_one, ite_true, ite_false, lateOf,
    Bool.toNat_false, Nat.zero_mul, gc2_as1, gc2_as2, Nat.reduceAdd, gc2_sub] at key ⊢))

set_option hygiene false in
/-- Closes a part site's table against `key`. -/
macro "gc2_fin" : tactic => `(tactic| (
  gc2_simp
  first | omega | (constructor <;> omega) | (constructor <;> intro <;> omega)))

private theorem gc2_pre_round {s : Correction.Site} (h : IsPre s = true) :
    IsRound s = false := by
  cases s <;> simp_all [IsRound, IsPre]

private theorem gc2_pre_post {s : Correction.Site} (h : IsPre s = true) :
    IsPost s = false := by
  cases s <;> simp_all [IsPost, IsPre]

private theorem gc2_part_ready {s : Correction.Site} {x : Fin 2 × Bool}
    (h : Cr.part s = some x) : siteE s = .ready 0 := by
  cases s <;> simp_all [Cr.part, siteE]

section Tab
variable {S : CollSched L} {c w : Nat}

private theorem gc2_before (hk : picks p c = true) {r st o : Nat} (hst : st < 2)
    (hr : r + 1 ≤ nRc p L c) (ho : o < 6) :
    clk p (1 + r) (bandC st + o) < Stc p S c w (Rb p S c w (2 * r + st)) := by
  have h := stc_low (w := w) S hk (2 * r + st) (by omega)
  unfold tLow tAt rOff at h
  simp only [show 2 * r + st < 2 * nRc p L c by omega, ↓reduceIte,
    show (0 : Nat) < 24 by omega] at h
  have h1 : (2 * r + st) / 2 = r := by omega
  have h2 : (2 * r + st) % 2 = st := by omega
  rw [h1, h2] at h
  unfold clk at h ⊢
  simp only [bandC] at h ⊢
  omega

private theorem gc2_resc (hk : picks p c = true) {r st o : Nat} (hst : st < 2)
    (hr : r + 1 ≤ nRc p L c) (hd : dec p S c w (2 * r + st) = true) (ho : o < 25) :
    Stc p S c w (Rb p S c w (2 * r + st) + o) = clk p (1 + r) (bandC st + rOff o) := by
  rw [stc_resc S hk (by omega) hd ho]
  unfold tAt
  rw [show (2 * r + st) / 2 = r by omega, show (2 * r + st) % 2 = st by omega]

private theorem gc2_after (hk : picks p c = true) {r st o : Nat} (hst : st < 2)
    (hr : r + 1 ≤ nRc p L c) (ho : o < 100) :
    clk p (1 + r) (bandC st + o) < Stc p S c w (Rb p S c w (2 * r + st + 1)) := by
  have h := stc_low (w := w) S hk (2 * r + st + 1) (by omega)
  unfold tLow tAt rOff fT fOff at h
  simp only [show (0 : Nat) < 24 by omega, ↓reduceIte] at h
  split at h
  · have h1 : (2 * r + st + 1) / 2 = r + st := by omega
    have h2 : (2 * r + st + 1) % 2 = 1 - st := by omega
    rw [h1, h2] at h
    unfold clk span at h ⊢
    simp only [bandC] at h ⊢
    omega
  · have h1 : nRc p L c = r + 1 := by omega
    rw [h1] at h
    unfold clk span at h ⊢
    simp only [bandC, Nat.zero_div, Nat.zero_mod] at h ⊢
    omega

private theorem gc2_fin (hk : picks p c = true) {o : Nat} (ho : o < 64) :
    Stc p S c w (Rb p S c w (2 * nRc p L c) + o) = clk p (1 + nRc p L c) (fOff o) :=
  stc_fin S hk ho

private theorem gc2_fin_lt (hk : picks p c = true) {o x : Nat} (ho : o < 64)
    (hx : x < fOff o) :
    clk p (1 + nRc p L c) x < Stc p S c w (Rb p S c w (2 * nRc p L c) + o) := by
  rw [gc2_fin hk ho]; unfold clk; omega

private theorem gc2_past (hR : nRc p L c + 1 ≤ bmax p) {x : Nat} (hx : x < 3000) :
    clk p (1 + nRc p L c) x < Stc p S c w (Rb p S c w (2 * nRc p L c) + 64) := by
  rw [stc_past S le_rfl]
  have := Nat.mul_le_mul_left 4096 hR
  unfold doneBase endBase tailBase clk span
  omega

private theorem gc2_past' (hR : nRc p L c + 1 ≤ bmax p) {x n : Nat} (hx : x < 3000)
    (hn : Rb p S c w (2 * nRc p L c) + 64 ≤ n) : clk p (1 + nRc p L c) x < Stc p S c w n := by
  rw [stc_past S hn]
  have := Nat.mul_le_mul_left 4096 hR
  unfold doneBase endBase tailBase clk span
  omega

private theorem gc2_pre (hk : picks p c = true) {x : Nat} (hx : x < 4096) :
    clk p 0 x < Stc p S c w 0 := by
  have h := stc_low (w := w) S hk 0 (by omega)
  have h0 : Rb p S c w 0 = 0 := by simp [Rb, resc]
  rw [h0] at h
  unfold tLow tAt rOff fT fOff at h
  split at h <;> (unfold clk span at h ⊢; simp only [bandC, Nat.zero_div, Nat.zero_mod] at h; omega)

end Tab

/-- **The `tcgen05` table of a correction state**: at a collective site its time is the
schedule's at its count, elsewhere before it. -/
theorem cr_tcTab (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (hub : ¬ HasUb X) {S : CollSched L} {pr : Nat → Nat → Bool} (hI : InputWords p X)
    (hK : InputWordsK p X) (hSc : Follows L S .correction (corrColl p L pr) (corrTotal p L))
    (hrb : ∀ g < L.threads, ∀ k, RecvBefore L X S g k) {g k : Nat} (hg : g < L.threads)
    (hw : Iface.IsCorr L g) (hk : k ≤ (X.tr g).length) {d : Correction.Control.D}
    (hσ : Frame.stateAt (Thread.ctl p L) X g k = some (some (.inr ⟨.correction, d⟩))) :
    (tcSite d.site = true → Cr.time p L g d (cnt X g k) =
      Stc p S (g / L.block) (Thread.warp L g) (((X.tr g).take k).countP isTcColl)) ∧
    (tcSite d.site = false → Cr.time p L g d (cnt X g k) <
      Stc p S (g / L.block) (Thread.warp L g) (((X.tr g).take k).countP isTcColl)) := by
  have hr := TraceCorr.role_corr hw
  have hge := stc_ge (p := p) S (g / L.block) (Thread.warp L g)
  by_cases hsm : d.site = .setmax
  · refine ⟨fun h => (by rw [hsm] at h; cases h), fun _ => ?_⟩
    have := hge (((X.tr g).take k).countP isTcColl)
    simp only [Cr.time, Cr.part, Cr.endOff, hsm, ↓reduceIte]
    unfold pipeBase primeBase at this; omega
  obtain ⟨r2, nv', hFit, hSide, hnv, hnbc⟩ :=
    (corrFits hp hX hub hSc hg hr k d hk hσ).2 (hrb g hg k) (.inr hsm)
  obtain ⟨hTc, hTr⟩ := tinv hp hX hub hI hK hSc hrb hg hr k d hk hσ
  rw [hTc]
  have hle := fits_le hp hFit
  have hce : colls X g k = shc X g k + vtc X g k := colls_eq X g k
  have hns : cnt X g k Execution.isShfl = shc X g k := rfl
  unfold Cr.time
  rcases hpt : Cr.part d.site with _ | ⟨st', past⟩
  · have htc := gc2_none_tc hpt
    refine ⟨fun h => (by rw [htc] at h; cases h), fun _ => ?_⟩
    rw [gc2_none_pos hpt]
    simp only
    cases hl : lateOf d.site
    · simp only [Bool.toNat_false, Nat.zero_mul]
      have h0 := hge 0
      have hlt : Cr.late d.site = false := by rw [gc2_late]; exact hl
      rcases hend : Cr.endOff d.site with _ | ⟨l, o⟩
      · simp only
        by_cases hb1 : d.site = .bar1
        · simp only [hb1, reduceCtorEq, ↓reduceIte]
          unfold pipeBase primeBase at h0; omega
        simp only [hsm, hb1, ↓reduceIte, hlt, Bool.false_eq_true]
        have hb := fits_early hp hFit (by
          show Out.late (siteE d.site) = false
          rw [gc2_outLate]; exact hlt)
        have hbal : Cr.ballots d.site ≤ 1 := by unfold Cr.ballots; split <;> omega
        have := gc2_passTime_le scanBase (cnt X g k Execution.isShfl + Cr.ballots d.site)
          (Cr.coll d.site)
        unfold pipeBase primeBase cmax at h0
        omega
      · obtain ⟨hl', ho⟩ := lagR_endOff_late hend
        rw [hlt] at hl'
        subst hl'
        simp only [endT, Bool.false_eq_true, ↓reduceIte]
        unfold pipeBase at h0; omega
    · simp only [Bool.toNat_true, Nat.one_mul]
      rw [stc_past S le_rfl]
      have hlt : Cr.late d.site = true := by rw [gc2_late]; exact hl
      rcases hend : Cr.endOff d.site with _ | ⟨l, o⟩
      · simp only
        have hb1 : d.site ≠ .bar1 := fun h => by rw [h] at hlt; cases hlt
        simp only [hsm, hb1, ↓reduceIte, hlt]
        have hbal : Cr.ballots d.site ≤ 1 := by unfold Cr.ballots; split <;> omega
        have := gc2_passTime_le (endBase p) (cnt X g k Execution.isShfl + Cr.ballots d.site)
          (Cr.coll d.site)
        unfold doneBase cmax
        omega
      · obtain ⟨hl', ho⟩ := lagR_endOff_late hend
        rw [hlt] at hl'
        subst hl'
        simp only [endT, ↓reduceIte]
        omega
  · have hs0 : (toE d).site = .ready 0 := gc2_part_ready hpt
    obtain ⟨hn1, hpk⟩ := gc2_cpos hp hs0 hFit
    have hj : colls X g k - n1 p (g / L.block) = 2 * r2 + phV d.site := by omega
    have hcg : g / L.block < L.grid := by
      have hth : g < L.grid * L.block := hg
      exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hth)
    obtain ⟨t, htm⟩ := (Agree.picks_iff hp hcg).mp hpk
    have hnR : nRc p L (g / L.block) = t.n - 1 := (nR_c hp g).symm.trans (corr_rounds hp hg htm)
    have htn1 := Agree.tile_n_pos hp htm
    have htnb := Agree.tile_n_le_bmax htm
    have hRb : nRc p L (g / L.block) + 1 ≤ bmax p := by omega
    obtain ⟨-, r1, hc⟩ := TraceCorr.ledgerU hp hX hg hw k d hk hσ fun _ _ _ he => noUb_get hub he
    have hB := corr_bars hp hX hub hg hw k d hk hσ (.inr hsm)
    have hcb : ((X.tr g).take k).countP (Execution.isBarId Iface.barTmem) =
        TraceCorr.cnt d.site r1 .b2 := hc .b2
    have hc0 : ((X.tr g).take k).countP (Execution.isBarId (Iface.statId 0
        (Iface.warp L g - 8))) = TraceCorr.cnt d.site r1 (.sb 0) := hc (.sb 0)
    have hc1 : ((X.tr g).take k).countP (Execution.isBarId (Iface.statId 1
        (Iface.warp L g - 8))) = TraceCorr.cnt d.site r1 (.sb 1) := hc (.sb 1)
    simp only [bcnt] at hnbc
    have heq := gc2_r_eq d.site (r1 := r1) (r2 := r2) (by omega)
    have hcl2 : ∀ st', cnt X g k (Correction.cls L g (.nb st')) =
        TraceCorr.cnt d.site r2 (.sb st') := fun st' => by
      rw [← heq st', ← hc (.sb st')]; simp only [cnt, gc2_nb_cls hw]; rfl
    have hRnd : IsRound d.site = true → r2 + 1 ≤ nRc p L (g / L.block) := fun h => by
      simp only [Side, h, ↓reduceIte] at hSide
      obtain ⟨-, hR0, hR1, -⟩ := hSide
      have := nR_of_ge (p := p) (L := L) (g := g) hR0
      rw [nR_c hp g] at this
      omega
    have hPst : IsPost d.site = true → r2 = nRc p L (g / L.block) := fun h => by
      have hr0 : IsRound d.site = false := post_round h
      simp only [Side, h, hr0, ↓reduceIte, Bool.false_eq_true] at hSide
      rw [hSide.2, nR_c hp g]
    have hpre : IsPre d.site = true → r2 = 0 := fun h => by
      have hr0 := gc2_pre_round h
      have hp0 := gc2_pre_post h
      simp only [Side, h, hr0, hp0, ↓reduceIte, Bool.false_eq_true] at hSide
      exact hSide.2
    have hDec := hTr
    rw [hj] at hDec
    simp only
    rw [hj, hcl2 st']
    clear hTc hTr hFit hle hnv hnbc hB hcb hc0 hc1 heq hcl2 hc hn1 hj hce hns hSide
    rcases d with ⟨site, v, kk⟩
    simp only at hpt hDec hRnd hPst hpre ⊢
    clear hσ hsm
    cases site <;> simp only [Cr.part, reduceCtorEq, Option.some.injEq, Prod.mk.injEq] at hpt
    case nb st =>
      obtain ⟨rfl, rfl⟩ := hpt
      have h0 := hpre rfl
      subst h0
      have key := gc2_pre (S := S) (w := Thread.warp L g) hpk (x := bandC st.val + 0)
        (by simp only [bandC]; omega)
      rcases TraceCorr.fin2 st with rfl | rfl <;> gc2_fin
    case free =>
      obtain ⟨rfl, rfl⟩ := hpt
      have h0 := hpre rfl
      subst h0
      have key := gc2_pre (S := S) (w := Thread.warp L g) hpk (x := bandC 0 + 62)
        (by simp only [bandC]; omega)
      gc2_fin
    case rbar st =>
      obtain ⟨rfl, rfl⟩ := hpt
      have hR := hRnd rfl
      have key := gc2_before (S := S) (w := Thread.warp L g) hpk (r := r2) (st := st.val)
        (o := 0) st.isLt hR (by omega)
      rcases TraceCorr.fin2 st with rfl | rfl <;> gc2_fin
    case rscale st =>
      obtain ⟨rfl, rfl⟩ := hpt
      have hR := hRnd rfl
      have key := gc2_before (S := S) (w := Thread.warp L g) hpk (r := r2) (st := st.val)
        (o := 2) st.isLt hR (by omega)
      rcases TraceCorr.fin2 st with rfl | rfl <;> gc2_fin
    case rvote st =>
      obtain ⟨rfl, rfl⟩ := hpt
      have hR := hRnd rfl
      have key := gc2_before (S := S) (w := Thread.warp L g) hpk (r := r2) (st := st.val)
        (o := 4) st.isLt hR (by omega)
      rcases TraceCorr.fin2 st with rfl | rfl <;> gc2_fin
    case rld st c =>
      obtain ⟨rfl, rfl⟩ := hpt
      have hR := hRnd rfl
      obtain ⟨hd, -⟩ := hDec rfl
      have hc := c.isLt
      have key := gc2_resc (S := S) (w := Thread.warp L g) hpk (r := r2) (st := st.val)
        (o := 3 * c.val) st.isLt hR (by simpa [phV] using hd) (by omega)
      rw [gc2_rOff (by omega)] at key
      rcases TraceCorr.fin2 st with rfl | rfl <;> gc2_fin
    case rldw st c =>
      obtain ⟨rfl, rfl⟩ := hpt
      have hR := hRnd rfl
      obtain ⟨hd, -⟩ := hDec rfl
      have hc := c.isLt
      have key := gc2_resc (S := S) (w := Thread.warp L g) hpk (r := r2) (st := st.val)
        (o := 3 * c.val + 1) st.isLt hR (by simpa [phV] using hd) (by omega)
      rw [gc2_rOff (by omega)] at key
      rcases TraceCorr.fin2 st with rfl | rfl <;> gc2_fin
    case rst st c =>
      obtain ⟨rfl, rfl⟩ := hpt
      have hR := hRnd rfl
      obtain ⟨hd, -⟩ := hDec rfl
      have hc := c.isLt
      have key := gc2_resc (S := S) (w := Thread.warp L g) hpk (r := r2) (st := st.val)
        (o := 3 * c.val + 2) st.isLt hR (by simpa [phV] using hd) (by omega)
      rw [gc2_rOff (by omega)] at key
      rcases TraceCorr.fin2 st with rfl | rfl <;> gc2_fin
    case rwait st =>
      obtain ⟨rfl, rfl⟩ := hpt
      have hR := hRnd rfl
      obtain ⟨hd, -⟩ := hDec rfl
      have key := gc2_resc (S := S) (w := Thread.warp L g) hpk (r := r2) (st := st.val)
        (o := 24) st.isLt hR (by simpa [phV] using hd) (by omega)
      rw [show rOff 24 = 56 from rfl] at key
      rcases TraceCorr.fin2 st with rfl | rfl <;> gc2_fin
    case rarr st kk' =>
      obtain ⟨rfl, rfl⟩ := hpt
      have hR := hRnd rfl
      have hk2 := kk'.isLt
      have key := gc2_after (S := S) (w := Thread.warp L g) hpk (r := r2) (st := st.val)
        (o := 58 + 2 * kk'.val) st.isLt hR (by omega)
      rcases TraceCorr.fin2 st with rfl | rfl <;> rcases TraceCorr.fin2 kk' with rfl | rfl <;>
        gc2_fin
    all_goals (try (obtain ⟨rfl, rfl⟩ := hpt))
    all_goals (rw [hPst rfl])
    case farr0 =>
      have key := gc2_fin_lt (S := S) (w := Thread.warp L g) hpk (o := 0)
        (x := bandC 0 + 100) (by omega) (by simp only [fOff, bandC]; omega)
      gc2_fin
    case fbar st =>
      have key := gc2_fin_lt (S := S) (w := Thread.warp L g) hpk (o := 32 * st.val)
        (x := bandC st.val + 102) (by omega) (by simp only [fOff, bandC]; omega)
      rcases TraceCorr.fin2 st with rfl | rfl <;> gc2_fin
    case fsum st =>
      have key := gc2_fin_lt (S := S) (w := Thread.warp L g) hpk (o := 32 * st.val)
        (x := bandC st.val + 104) (by omega) (by simp only [fOff, bandC]; omega)
      rcases TraceCorr.fin2 st with rfl | rfl <;> gc2_fin
    case fmax st =>
      have key := gc2_fin_lt (S := S) (w := Thread.warp L g) hpk (o := 32 * st.val)
        (x := bandC st.val + 106) (by omega) (by simp only [fOff, bandC]; omega)
      rcases TraceCorr.fin2 st with rfl | rfl <;> gc2_fin
    case farr st =>
      have key := gc2_fin_lt (S := S) (w := Thread.warp L g) hpk (o := 32 * st.val)
        (x := bandC st.val + 108) (by omega) (by simp only [fOff, bandC]; omega)
      rcases TraceCorr.fin2 st with rfl | rfl <;> gc2_fin
    case fw st q =>
      have hq := q.isLt
      have key := gc2_fin_lt (S := S) (w := Thread.warp L g) hpk (o := 32 * st.val)
        (x := bandC st.val + (110 + 2 * q.val)) (by omega) (by simp only [fOff, bandC]; omega)
      rcases TraceCorr.fin2 st with rfl | rfl <;> rcases TraceCorr.fin2 q with rfl | rfl <;>
        gc2_fin
    case fld st i =>
      have hi := i.isLt
      have key := gc2_fin (S := S) (w := Thread.warp L g) hpk (o := 32 * st.val + 2 * i.val)
        (by omega)
      rw [← Nat.add_assoc] at key
      rcases TraceCorr.fin2 st with rfl | rfl <;> gc2_fin
    case fwl st i =>
      have hi := i.isLt
      have key := gc2_fin (S := S) (w := Thread.warp L g) hpk
        (o := 32 * st.val + 2 * i.val + 1) (by omega)
      rw [← Nat.add_assoc, ← Nat.add_assoc] at key
      rcases TraceCorr.fin2 st with rfl | rfl <;> gc2_fin
    case fst st i q =>
      have hi := i.isLt
      have hq := q.isLt
      by_cases hlt : 32 * st.val + 2 * i.val + 2 < 64
      · rcases TraceCorr.fin2 st with rfl | rfl
        · have key := gc2_fin_lt (S := S) (w := Thread.warp L g) hpk
            (o := 2 * i.val + 2) (x := bandC 0 + (118 + 8 * i.val + q.val))
            (by omega) (by simp only [fOff, bandC]; omega)
          rw [← Nat.add_assoc] at key
          gc2_fin
        · have hi15 : i.val < 15 := by simp only [Fin.val_one] at hlt; omega
          have key := gc2_fin_lt (S := S) (w := Thread.warp L g) hpk
            (o := 32 + 2 * i.val + 2) (x := bandC 1 + (118 + 8 * i.val + q.val))
            (by omega) (by simp only [fOff, bandC]; omega)
          rw [← Nat.add_assoc, ← Nat.add_assoc] at key
          gc2_simp
          rw [Nat.add_assoc (Rb p S (g / L.block) (Thread.warp L g) (2 * nRc p L (g / L.block)))
            32]
          omega
      · have key := gc2_past' (S := S) (w := Thread.warp L g) hRb
          (x := bandC st.val + (118 + 8 * i.val + q.val))
          (n := Rb p S (g / L.block) (Thread.warp L g) (2 * nRc p L (g / L.block)) +
            32 * st.val + 2 * i.val + 2) (by simp only [bandC]; omega) (by omega)
        rcases TraceCorr.fin2 st with rfl | rfl <;> gc2_fin
    case fence st =>
      rcases TraceCorr.fin2 st with rfl | rfl
      · have key := gc2_fin_lt (S := S) (w := Thread.warp L g) hpk (o := 32)
          (x := bandC 0 + 242) (by omega) (by simp only [fOff, bandC]; omega)
        gc2_fin
      · have key := gc2_past' (S := S) (w := Thread.warp L g) hRb (x := bandC 1 + 242)
          (n := Rb p S (g / L.block) (Thread.warp L g) (2 * nRc p L (g / L.block)) + 32 * 1 +
            32) (by simp only [bandC]; omega) (by omega)
        gc2_fin
    case fdone st q =>
      have hq := q.isLt
      rcases TraceCorr.fin2 st with rfl | rfl
      · have key := gc2_fin_lt (S := S) (w := Thread.warp L g) hpk (o := 32)
          (x := bandC 0 + (244 + 2 * q.val)) (by omega) (by simp only [fOff, bandC]; omega)
        rcases TraceCorr.fin2 q with rfl | rfl <;> gc2_fin
      · have key := gc2_past' (S := S) (w := Thread.warp L g) hRb
          (x := bandC 1 + (244 + 2 * q.val))
          (n := Rb p S (g / L.block) (Thread.warp L g) (2 * nRc p L (g / L.block)) + 32 * 1 +
            32) (by simp only [bandC]; omega) (by omega)
        rcases TraceCorr.fin2 q with rfl | rfl <;> gc2_fin
    case lse q =>
      have hq := q.isLt
      have key := gc2_past' (S := S) (w := Thread.warp L g) hRb
        (x := bandC 1 + (250 + 2 * q.val))
        (n := Rb p S (g / L.block) (Thread.warp L g) (2 * nRc p L (g / L.block)) + 64)
        (by simp only [bandC]; omega) (by omega)
      rcases TraceCorr.fin2 q with rfl | rfl <;> gc2_fin

set_option hygiene false in
/-- Unfolds the times of two neighbouring part sites. -/
macro "gc2_tt" : tactic => `(tactic| (
  simp only [Cr.time, Cr.part, Cr.tailOff, Cr.roundOff, Option.getD_none, Option.getD_some,
    hnb, clk, Correction.Control.erase, Correction.D.mk', Fin.val_zero, Fin.val_add]
  omega))

/-- **A correction state after a `tcgen05` collective is later than the collective's.** -/
theorem gc2_step {g : Nat} {d d' : Correction.Control.D} {e : Event}
    (hts : tcSite d.site = true) (hn : Correction.Control.succ p L g d e = some (some d'))
    (n n' : Ghost)
    (hnb : ∀ st, n' (Correction.cls L g (.nb st)) = n (Correction.cls L g (.nb st))) :
    Cr.time p L g d n < Cr.time p L g d' n' := by
  rcases d with ⟨site, v, kk⟩
  cases site <;> simp only [tcSite, Bool.false_eq_true] at hts
  case rld st c =>
    obtain ⟨pc, kd⟩ := e
    cases kd <;> simp only [Correction.Control.succ, reduceCtorEq] at hn
    rename_i tk
    cases tk <;> simp only [reduceCtorEq, Option.some.injEq] at hn
    subst hn
    gc2_tt
  case rldw st c =>
    simp only [Correction.Control.succ, Correction.succ, Correction.Control.D.scheduler] at hn
    by_cases hk1 : kk = 1
    · simp only [hk1, ↓reduceIte, Option.map_some, Option.some.injEq] at hn
      subst hn
      gc2_tt
    · simp [hk1] at hn
  case rst st c =>
    simp only [Correction.Control.succ, Correction.succ, Correction.Control.D.scheduler] at hn
    have hc := c.isLt
    by_cases h7 : c.val = 7
    · simp only [h7, ↓reduceIte, Option.map_some, Option.some.injEq] at hn
      subst hn
      gc2_tt
    · simp only [h7, ↓reduceIte, Option.map_some, Option.some.injEq] at hn
      subst hn
      gc2_tt
  case rwait st =>
    simp only [Correction.Control.succ, Correction.succ, Correction.Control.D.scheduler,
      Option.map_some, Option.some.injEq] at hn
    subst hn
    gc2_tt
  case fld st j =>
    obtain ⟨pc, kd⟩ := e
    cases kd <;> simp only [Correction.Control.succ, reduceCtorEq] at hn
    rename_i tk
    cases tk <;> simp only [reduceCtorEq, Option.some.injEq] at hn
    subst hn
    gc2_tt
  case fwl st j =>
    simp only [Correction.Control.succ, Correction.succ, Correction.Control.D.scheduler,
      Option.map_some, Option.some.injEq] at hn
    subst hn
    gc2_tt

private theorem gc2_hR (hp : Pre p L m) {g : Nat} (hg : g < L.threads)
    (hpk : picks p (g / L.block) = true) : nRc p L (g / L.block) + 1 ≤ bmax p := by
  have hcg : g / L.block < L.grid := by
    have hth : g < L.grid * L.block := hg
    exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hth)
  obtain ⟨t, htm⟩ := (Agree.picks_iff hp hcg).mp hpk
  have hnR : nRc p L (g / L.block) = t.n - 1 := (nR_c hp g).symm.trans (corr_rounds hp hg htm)
  have := Agree.tile_n_pos hp htm
  have := Agree.tile_n_le_bmax htm
  omega

private theorem gc2_mono (hp : Pre p L m) {g : Nat} (hg : g < L.threads) (S : CollSched L)
    (w n : Nat) : Stc p S (g / L.block) w n < Stc p S (g / L.block) w (n + 1) := by
  cases hpk : picks p (g / L.block)
  · simp only [Stc, hpk, Bool.false_eq_true, ↓reduceIte]; omega
  · exact stc_mono S (gc2_hR hp hg hpk) n

private theorem gc2_le (hp : Pre p L m) {g : Nat} (hg : g < L.threads) (S : CollSched L)
    (w : Nat) {a b : Nat} (h : a ≤ b) : Stc p S (g / L.block) w a ≤ Stc p S (g / L.block) w b := by
  induction b with
  | zero => rw [Nat.le_zero.mp h]
  | succ b ih =>
    rcases Nat.eq_or_lt_of_le h with rfl | h
    · exact le_rfl
    · exact (ih (by omega)).trans (gc2_mono hp hg S w b).le

private theorem gc2_corr {g : Nat} (hG : RoleGrp L .correction g) : Iface.IsCorr L g := by
  have h := hG
  simp only [RoleGrp] at h
  unfold Role.ofWarp at h
  unfold Iface.IsCorr Iface.warp
  unfold Thread.warp at h
  split_ifs at h; omega

private theorem gc2_nbF {g : Nat} {pc : Nat} {a : TcKind} (st : Fin 2) :
    Correction.cls L g (.nb st) ⟨pc, .tc a⟩ = false := rfl

/-- **A correction state's time is at most the `tcgen05` schedule at its count**, before it
off the collective sites (the startup's too). -/
private theorem gc2_tab (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (hub : ¬ HasUb X) {S : CollSched L} {pr : Nat → Nat → Bool} (hI : InputWords p X)
    (hK : InputWordsK p X) (hSc : Follows L S .correction (corrColl p L pr) (corrTotal p L))
    (hrb : ∀ g < L.threads, ∀ k, RecvBefore L X S g k) {g k : Nat} (hg : g < L.threads)
    (hw : Iface.IsCorr L g) (hk : k ≤ (X.tr g).length) {σ : (ctl p L g).D}
    (hσ : Frame.stateAt (ctl p L) X g k = some (some σ)) :
    time p L g (σ, cnt X g k) ≤
      Stc p S (g / L.block) (Thread.warp L g) (((X.tr g).take k).countP isTcColl) ∧
    (∀ e, X.get (g, k) = some e → isTcColl e = false →
      time p L g (σ, cnt X g k) <
        Stc p S (g / L.block) (Thread.warp L g) (((X.tr g).take k).countP isTcColl)) := by
  have hge := stc_ge (p := p) S (g / L.block) (Thread.warp L g)
    (((X.tr g).take k).countP isTcColl)
  rcases σ with s | ⟨i, d⟩
  · have := startTime_le hσ
    have h1 : startTime s < pipeBase p := by unfold pipeBase primeBase; omega
    exact ⟨(show startTime s ≤ _ by omega), fun _ _ _ => (show startTime s < _ by omega)⟩
  have hi := Thread.no_stub hp hX hg hσ
  rw [TraceCorr.role_corr hw] at hi
  subst hi
  have hT := cr_tcTab hp hX hub hI hK hSc hrb hg hw hk hσ
  change Cr.time p L g d (cnt X g k) ≤ _ ∧ (∀ e, _ → _ → Cr.time p L g d (cnt X g k) < _)
  cases hts : tcSite d.site
  · exact ⟨(hT.2 hts).le, fun _ _ _ => hT.2 hts⟩
  · refine ⟨(hT.1 hts).le, fun e he hte => ?_⟩
    have hu := noUb_get hub he
    obtain ⟨t, ins, o, hat, hin, hc, hf⟩ := Thread.fires hp hX he hu hσ
    have hE := Correction.Control.shape hp hat hin hc hf hu
    rw [tc_site hE hu, hts] at hte
    cases hte

/-- **The correction warps' blocked `tcgen05` collectives**: a lane of the warp short of a
blocked lane's collective is behind it (the collectives' times, `Stc`). -/
theorem corr_tc (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (ht : Frame.Tracked (ctl p L) X) (hub : ¬ HasUb X) {S : CollSched L}
    {pr : Nat → Nat → Bool} (hI : InputWords p X) (hK : InputWordsK p X)
    (hSc : Follows L S .correction (corrColl p L pr) (corrTotal p L))
    (hrb : ∀ g < L.threads, ∀ k, RecvBefore L X S g k) :
    BlockedLag p L X (RoleGrp L .correction) isTcColl (TcW X) := by
  intro g h hg hG hpd _ hW hw hc
  obtain ⟨k0, ⟨⟨e, he, hte⟩, hk0⟩⟩ := hW
  have hh : h < L.threads := hw.1.2.1
  have hGh : RoleGrp L .correction h := roleGrp_closed hw hG
  have hwg := gc2_corr hG
  have hwh := gc2_corr hGh
  have hcta : g / L.block = h / L.block := hw.1.2.2
  have hwp : Thread.warp L g = Thread.warp L h := hw.2
  have hT := tcRole_corr hp hX ht hub hI hK hSc hrb
  obtain ⟨pc, kd⟩ := e
  obtain ⟨a, rfl⟩ := isTcColl_kind hte
  have h1 := (hT.1 hg hG he hte).2
  simp only at hk0
  rw [hk0] at h1 hc
  -- `h` has not exited
  have hnx : ∀ k pc', X.get (h, k) ≠ some ⟨pc', .exit⟩ := fun k pc' hx => by
    have := hT.2 hh hGh hx
    change corrN p S (h / L.block) (Thread.warp L h) ≤ _ at this
    change k0 < corrN p S (g / L.block) (Thread.warp L g) at h1
    rw [hcta, hwp] at h1
    omega
  refine ⟨⟨hh, noCanceled hX, fun pc' hx => hnx _ _ (exit_get hx)⟩, ?_⟩
  -- `g` is past its collective
  have hlen : 0 < (X.tr g).length := by
    have := (List.getElem?_eq_some_iff.mp
      (show (X.tr g)[(X.tr g).length - 1]? = _ from he)).1
    omega
  have hue : ∀ f, (Event.mk pc (.tc a)).kind ≠ .ub f := fun f h => by cases h
  obtain ⟨σK, hσK⟩ := Thread.followed hp hX ht he hue
  have hgK : Stc p S (g / L.block) (Thread.warp L g) k0 < threadTime (timed p L) X g := by
    rcases σK with s | ⟨i, d⟩
    · rw [noTc_start hp hX hg he hue ⟨s, hσK⟩] at hte; cases hte
    have hi := Thread.no_stub hp hX hg hσK
    rw [TraceCorr.role_corr hwg] at hi
    subst hi
    have hTab := cr_tcTab hp hX hub hI hK hSc hrb hg hwg (Nat.sub_le _ _) hσK
    obtain ⟨t, ins, o, hat, hin, hc', hf⟩ := Thread.fires hp hX he hue hσK
    have hE := Correction.Control.shape hp hat hin hc' hf hue
    have hts : tcSite d.site = true := by rw [← tc_site hE hue]; exact hte
    have htK := hTab.1 hts
    rw [hk0] at htK
    rcases hσ' : Frame.stateAt (ctl p L) X g (X.tr g).length with _ | _ | σ'
    · rw [threadTime_stop hσK hσ']
      change Cr.time p L g d _ + 1 > _
      omega
    · exact (ht g _ hpd.1 hσ').elim
    · rw [threadTime_of hσ']
      have hst := Thread.step_role (R := roleCtl p L) hσK he
      rw [Nat.sub_add_cancel hlen, hσ'] at hst
      rcases hn : (roleCtl p L g .correction).next d ⟨pc, .tc a⟩ with _ | _ | d'
      · rw [hn] at hst; cases hst
      · rw [hn] at hst; cases hst
      rw [hn] at hst
      simp only [Option.map_some, Option.some.injEq] at hst
      subst hst
      change _ < Cr.time p L g d' _
      have hcs : ∀ f, cnt X g (X.tr g).length f =
          cnt X g ((X.tr g).length - 1) f + if f ⟨pc, .tc a⟩ then 1 else 0 := fun f => by
        have := Thread.countP_succ (X := X) he f
        rw [Nat.sub_add_cancel hlen] at this
        exact this
      have hn' : Correction.Control.succ p L g d ⟨pc, .tc a⟩ = some (some d') := hn
      have := gc2_step (p := p) (L := L) (g := g) hts hn' (cnt X g ((X.tr g).length - 1))
        (cnt X g (X.tr g).length) fun st => by rw [hcs, gc2_nbF]; rfl
      omega
  -- `h` is at most at its next collective
  have hpos : 0 < threadTime (timed p L) X g := by omega
  rcases threadTime_cases (p := p) (L := L) (X := X) (g := h) with
    ⟨σ, hσ, htt⟩ | ⟨σ, hσ, hnone, htt⟩ | htt
  · rw [htt]
    have hb := (gc2_tab hp hX hub hI hK hSc hrb hh hwh le_rfl hσ).1
    simp only [List.take_length] at hb
    have := gc2_le hp hh S (Thread.warp L h) hc
    rw [← hcta, ← hwp] at this
    rw [← hcta, ← hwp] at hb
    omega
  · rw [htt]
    have hl0 : 0 < (X.tr h).length := by
      rcases Nat.eq_zero_or_pos (X.tr h).length with h0 | h0
      · rw [h0] at hσ hnone; rw [hσ] at hnone; cases hnone
      · exact h0
    obtain ⟨eh, heh⟩ := Thread.get_of_lt (X := X) (g := h) (show (X.tr h).length - 1 < _ by omega)
    have hsh := Thread.countP_succ (X := X) heh isTcColl
    rw [Nat.sub_add_cancel hl0, List.take_length] at hsh
    have hb := gc2_tab hp hX hub hI hK hSc hrb hh hwh (Nat.sub_le _ _) hσ
    rw [← hcta, ← hwp] at hb
    cases htc : isTcColl eh
    · have h2 := hb.2 eh heh htc
      have := gc2_le hp hg S (Thread.warp L g) (show ((X.tr h).take ((X.tr h).length - 1)).countP
        isTcColl ≤ k0 by rw [htc] at hsh; simp at hsh; omega)
      omega
    · have h2 := hb.1
      have := gc2_le hp hg S (Thread.warp L g) (show ((X.tr h).take ((X.tr h).length - 1)).countP
        isTcColl + 1 ≤ k0 by rw [htc] at hsh; simp at hsh; omega)
      have := gc2_mono hp hg S (Thread.warp L g) (((X.tr h).take ((X.tr h).length - 1)).countP
        isTcColl)
      omega
  · omega

/-- **The correction warps' group lag** from their warp schedule (`tcgen05` collectives:
`corr_tc`; `bar.arrive 2`: `bar2ArrLag`). -/
theorem corrGroupLag_sched (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (ht : Frame.Tracked (ctl p L) X) (hub : ¬ HasUb X) (hf : Iface.ThreadFacts L X)
    {S : CollSched L} {pr : Nat → Nat → Bool} (hI : InputWords p X) (hK : InputWordsK p X)
    (hSs : TraceSoft.SoftSched p L S)
    (hSc : Follows L S .correction (corrColl p L pr) (corrTotal p L))
    (hSm : TraceScanMma.MmaSched p L S) (hrb : ∀ g < L.threads, ∀ k, RecvBefore L X S g k)
    (hcoll : ∃ (isC : ∀ g, (ctl p L g).D → Bool) (S : Nat × Nat → Nat → Nat),
      WarpSched p L X (RoleGrp L .correction) isC S ∧ ∀ c n, 0 < S c n) :
    GroupLag p L X (RoleGrp L .correction) :=
  corrGroupLag hp hX ht hub hf hcoll (corr_tc hp hX ht hub hI hK hSc hrb)
    (bar2ArrLag hp hX ht hub hf hSs hSc hSm hrb)

end GroupCorr2

end
end PTX.Kernels.TmlFa4Fwd.Proof.CollPins

namespace PTX.Kernels.TmlFa4Fwd.Proof.CollPins
open PTX PTX.V5 PTX.V5.Progress PTX.Kernels.TmlFa4Fwd.Proof.Thread
open PTX.Kernels.TmlFa4Fwd.Proof.Time

noncomputable section

variable {p : Params} {L : Launch} {m : Mem0} {X : Execution}

/-! ## The MMA warp's warp schedule -/

/-- The places of the pipeline's collectives before the loop, in its loop rounds, after it. -/
@[expose] def preQ : List Nat := [3, 4, 5, 7, 10, 11, 13, 15]
@[expose] def loopQ : List Nat := [22, 23, 24, 25, 30, 31, 33, 36, 37, 38, 42, 44, 46, 48]
@[expose] def tailQ : List Nat := [60, 62, 66, 67, 68, 69, 74, 75, 76, 80, 82, 84]

/-- The time of the pipeline's collective `o` with `nL` loop rounds. -/
@[expose] def gmPipe (p : Params) (nL o : Nat) : Nat :=
  if o < 8 then clk p 0 (2 * preQ.getD o 0)
  else if o - 8 < 14 * nL then clk p ((o - 8) / 14 + 1) (2 * loopQ.getD ((o - 8) % 14) 0)
  else clk p (nL + 1) (2 * tailQ.getD (o - 8 - 14 * nL) 0)

/-- The loop rounds of the CTA's MMA pipeline, bounded by the slots. -/
@[expose] def gmNL (p : Params) (L : Launch) (c : Nat) : Nat :=
  min (TraceScanMma.nLoopC p L c) (bmax p - 1)

/-- **The MMA warp's warp schedule** (key `(cta, warp)`): the startup's shuffles, the Q
broadcast and the first pass from `scanBase`, with a tile the pipeline's places, then the
second pass from `endBase`; past the collectives, after the end. -/
@[expose] def mmaS (p : Params) (L : Launch) (key : Nat × Nat) (n : Nat) : Nat :=
  let c := key.1
  let P := TraceScan.passLen p c false
  let PL := 20 + 14 * gmNL p L c
  if n < 3 then NextLag.startS n
  else if n < 4 + P then scanBase + 2 * n
  else if TraceScan.picks p c = true ∧ n < 4 + P + PL then gmPipe p (gmNL p L c) (n - 4 - P)
  else if TraceScan.picks p c = true ∧ n < 4 + P + PL + TraceScan.passLen p c true then
    endBase p + 2 * (n - 1 - PL)
  else doneBase p + 16 + 2 * n

theorem gm_passLen_le (hp : Pre p L m) (c : Nat) (late : Bool) :
    TraceScan.passLen p c late ≤ 7 * p.batch + 10 := by
  have hE := TraceScan.end_endFrom (c := c) (late := late) hp (p.batch + 1) 0
    (fun _ h => absurd h (Nat.not_lt_zero _)) (by omega)
  have h1 := TraceScan.reached_le hp hE.1
  have h2 := TraceScan.selN_pos (TraceScan.balv p c late (TraceScan.endR p c late))
  unfold TraceScan.passLen TraceScan.endR at *
  split <;> omega

private theorem gm_getD {l : List Nat} (h : ∀ x ∈ l, x < 100) (i : Nat) : l.getD i 0 < 100 := by
  unfold List.getD
  cases hi : l[i]? with
  | none => simp
  | some x => simpa using h x (List.mem_of_getElem? hi)

private theorem gp_pre (p : Params) {nL o : Nat} (h : o < 8) :
    gmPipe p nL o = clk p 0 (2 * preQ.getD o 0) := by
  simp [gmPipe, h]

private theorem gp_loop (p : Params) {nL o : Nat} (h1 : 8 ≤ o) (h2 : o - 8 < 14 * nL) :
    gmPipe p nL o = clk p ((o - 8) / 14 + 1) (2 * loopQ.getD ((o - 8) % 14) 0) := by
  simp [gmPipe, show ¬ o < 8 by omega, h2]

private theorem gp_tail (p : Params) {nL o : Nat} (h1 : 8 ≤ o) (h2 : ¬ o - 8 < 14 * nL) :
    gmPipe p nL o = clk p (nL + 1) (2 * tailQ.getD (o - 8 - 14 * nL) 0) := by
  simp [gmPipe, show ¬ o < 8 by omega, h2]

private theorem gm_pipe_lt (p : Params) {nL o : Nat} (hnL : nL + 1 ≤ bmax p) :
    gmPipe p nL o < tailBase p := by
  have h1 := gm_getD (l := preQ) (by decide) o
  have h2 := gm_getD (l := loopQ) (by decide) ((o - 8) % 14)
  have h3 := gm_getD (l := tailQ) (by decide) (o - 8 - 14 * nL)
  unfold tailBase
  by_cases ha : o < 8
  · rw [gp_pre p ha]; exact clk_lt_of_slot (by omega) (by unfold span; omega)
  by_cases hb : o - 8 < 14 * nL
  · rw [gp_loop p (by omega) hb]
    have : (o - 8) / 14 < nL := by omega
    exact clk_lt_of_slot (by omega) (by unfold span; omega)
  · rw [gp_tail p (by omega) hb]; exact clk_lt_of_slot (by omega) (by unfold span; omega)

private theorem gm_pipe_ge (p : Params) (nL o : Nat) : pipeBase p ≤ gmPipe p nL o := by
  unfold gmPipe clk; split_ifs <;> omega

private theorem gm_pipe_mono (p : Params) {nL o : Nat} (ho : o + 1 < 20 + 14 * nL) :
    gmPipe p nL o < gmPipe p nL (o + 1) := by
  have hL := gm_getD (l := loopQ) (by decide) ((o - 8) % 14)
  by_cases h7 : o + 1 < 8
  · rw [gp_pre p h7, gp_pre p (by omega)]
    apply clk_lt_of_off
    have : o < 7 := by omega
    interval_cases o <;> decide
  by_cases h8 : o + 1 = 8
  · obtain rfl : o = 7 := by omega
    rw [gp_pre p (by omega)]
    have hp7 : preQ.getD 7 0 = 15 := rfl
    rw [hp7]
    by_cases hl : 7 + 1 - 8 < 14 * nL
    · rw [gp_loop p (by omega) hl]; exact clk_lt_of_slot (by omega) (by unfold span; omega)
    · rw [gp_tail p (by omega) hl]; exact clk_lt_of_slot (by omega) (by unfold span; omega)
  by_cases hl : o + 1 - 8 < 14 * nL
  · have hl' : o - 8 < 14 * nL := by omega
    rw [gp_loop p (by omega) hl, gp_loop p (by omega) hl']
    by_cases hw : (o + 1 - 8) % 14 = 0
    · exact clk_lt_of_slot (by omega) (by unfold span; omega)
    · have he : (o + 1 - 8) / 14 = (o - 8) / 14 := by omega
      have hm : (o + 1 - 8) % 14 = (o - 8) % 14 + 1 := by omega
      rw [he, hm]
      apply clk_lt_of_off
      have : (o - 8) % 14 < 13 := by omega
      generalize (o - 8) % 14 = j at this
      interval_cases j <;> decide
  · rw [gp_tail p (by omega) hl]
    by_cases hl' : o - 8 < 14 * nL
    · rw [gp_loop p (by omega) hl']
      exact clk_lt_of_slot (by omega) (by unfold span; omega)
    · rw [gp_tail p (by omega) hl']
      apply clk_lt_of_off
      have hj : o + 1 - 8 - 14 * nL = o - 8 - 14 * nL + 1 := by omega
      rw [hj]
      have : o - 8 - 14 * nL < 11 := by omega
      generalize o - 8 - 14 * nL = j at this
      interval_cases j <;> decide

theorem mmaS_mono (hp : Pre p L m) (c : Nat × Nat) (n : Nat) :
    mmaS p L c n < mmaS p L c (n + 1) := by
  have hP := gm_passLen_le hp c.1 false
  have hPl := gm_passLen_le hp c.1 true
  have hnL : gmNL p L c.1 + 1 ≤ bmax p := by
    have : 1 ≤ bmax p := by unfold bmax; omega
    unfold gmNL; omega
  have htl : tailBase p + span = endBase p := rfl
  have hdn : endBase p + 4 * cmax p + 8 = doneBase p := rfl
  have hpb : scanBase + 2 * (7 * p.batch + 15) < pipeBase p := by
    unfold pipeBase primeBase cmax; omega
  have hpd : tailBase p ≤ doneBase p := by
    unfold doneBase endBase; omega
  have hpt : pipeBase p ≤ tailBase p := by unfold tailBase clk; omega
  have hsp : 0 < span := by unfold span; omega
  unfold mmaS
  dsimp only
  generalize hPd : TraceScan.passLen p c.1 false = P at *
  generalize hPld : TraceScan.passLen p c.1 true = Pl at *
  generalize hN : gmNL p L c.1 = nL at *
  by_cases h3 : n + 1 < 3
  · simp only [h3, show n < 3 by omega, ↓reduceIte]
    have : n < 2 := by omega
    interval_cases n <;> decide
  by_cases h3' : n + 1 = 3
  · obtain rfl : n = 2 := by omega
    simp only [show (2 : Nat) < 3 from by decide, show ¬ (2 + 1 < 3) from by decide,
      show 2 + 1 < 4 + P from by omega, ↓reduceIte]
    simp [NextLag.startS, scanBase]
  simp only [h3, show ¬ n < 3 by omega, ↓reduceIte]
  have hc : cmax p = 7 * (p.batch + 3) + 6 := rfl
  by_cases ha : n + 1 < 4 + P
  · simp only [ha, show n < 4 + P by omega, ↓reduceIte]; omega
  simp only [ha, ↓reduceIte]
  by_cases hpk : TraceScan.picks p c.1 = true
  · simp only [hpk, true_and]
    by_cases hb : n + 1 < 4 + P + (20 + 14 * nL)
    · simp only [hb, ↓reduceIte]
      by_cases ha' : n < 4 + P
      · simp only [ha', ↓reduceIte]
        have := gm_pipe_ge p nL (n + 1 - 4 - P)
        omega
      · simp only [ha', show n < 4 + P + (20 + 14 * nL) by omega, ↓reduceIte]
        have := gm_pipe_mono p (nL := nL) (o := n - 4 - P) (by omega)
        rw [show n - 4 - P + 1 = n + 1 - 4 - P by omega] at this
        exact this
    · simp only [hb, ↓reduceIte]
      have ha' : ¬ n < 4 + P := by omega
      simp only [ha', ↓reduceIte]
      by_cases hb' : n < 4 + P + (20 + 14 * nL)
      · simp only [hb', ↓reduceIte]
        have := gm_pipe_lt p (o := n - 4 - P) hnL
        split_ifs <;> omega
      · simp only [hb', ↓reduceIte]
        split_ifs <;> omega
  · rw [Bool.not_eq_true] at hpk
    simp only [hpk, Bool.false_eq_true, false_and, ↓reduceIte]
    split_ifs <;> omega

theorem mmaS_pos (p : Params) (L : Launch) (c : Nat × Nat) (n : Nat) : 0 < mmaS p L c n := by
  have h1 := gm_pipe_ge p (gmNL p L c.1) (n - 4 - TraceScan.passLen p c.1 false)
  have h2 : 0 < pipeBase p := by unfold pipeBase primeBase scanBase; omega
  have h3 : 0 < endBase p := by unfold endBase span; omega
  unfold mmaS
  dsimp only
  split_ifs with h
  · have : n < 3 := h
    interval_cases n <;> decide
  all_goals omega

/-! ### The schedule's regions -/

section Regions
variable (key : Nat × Nat)

theorem gm_S_first {n : Nat} (h3 : 3 ≤ n) (h : n < 4 + TraceScan.passLen p key.1 false) :
    mmaS p L key n = scanBase + 2 * n := by
  simp [mmaS, show ¬ n < 3 by omega, h]

theorem gm_S_ge {n : Nat} (h3 : 3 ≤ n) (hn : n ≤ 7 * p.batch + 15) :
    scanBase + 2 * n ≤ mmaS p L key n := by
  have hpb : scanBase + 2 * (7 * p.batch + 15) < pipeBase p := by
    unfold pipeBase primeBase cmax; omega
  have hpd : pipeBase p ≤ doneBase p := by
    unfold doneBase endBase tailBase clk; omega
  have := gm_pipe_ge p (gmNL p L key.1) (n - 4 - TraceScan.passLen p key.1 false)
  have he : pipeBase p ≤ endBase p := by unfold endBase tailBase clk; omega
  unfold mmaS
  dsimp only
  split_ifs <;> omega

theorem gm_S_pipe {n : Nat} (hpk : TraceScan.picks p key.1 = true)
    (h1 : 4 + TraceScan.passLen p key.1 false ≤ n)
    (h2 : n < 4 + TraceScan.passLen p key.1 false + (20 + 14 * gmNL p L key.1)) :
    mmaS p L key n = gmPipe p (gmNL p L key.1) (n - 4 - TraceScan.passLen p key.1 false) := by
  simp [mmaS, show ¬ n < 3 by omega, show ¬ n < 4 + TraceScan.passLen p key.1 false by omega,
    hpk, h2]

theorem gm_S_late {n : Nat} (hpk : TraceScan.picks p key.1 = true)
    (h1 : 4 + TraceScan.passLen p key.1 false + (20 + 14 * gmNL p L key.1) ≤ n)
    (h2 : n < 4 + TraceScan.passLen p key.1 false + (20 + 14 * gmNL p L key.1) +
      TraceScan.passLen p key.1 true) :
    mmaS p L key n = endBase p + 2 * (n - 1 - (20 + 14 * gmNL p L key.1)) := by
  simp [mmaS, show ¬ n < 3 by omega, show ¬ n < 4 + TraceScan.passLen p key.1 false by omega,
    hpk, h2, show ¬ n < 4 + TraceScan.passLen p key.1 false + (20 + 14 * gmNL p L key.1) by
      omega]

theorem gm_S_late_ge {n : Nat} (hpk : TraceScan.picks p key.1 = true)
    (h1 : 4 + TraceScan.passLen p key.1 false + (20 + 14 * gmNL p L key.1) ≤ n) :
    endBase p + 2 * (n - 1 - (20 + 14 * gmNL p L key.1)) ≤ mmaS p L key n := by
  have hdn : endBase p + 4 * cmax p + 8 = doneBase p := rfl
  simp only [mmaS, show ¬ n < 3 by omega,
    show ¬ n < 4 + TraceScan.passLen p key.1 false by omega, hpk, true_and,
    show ¬ n < 4 + TraceScan.passLen p key.1 false + (20 + 14 * gmNL p L key.1) by omega,
    ↓reduceIte]
  split_ifs <;> omega

theorem gm_S_done {n : Nat} (h0 : 4 + TraceScan.passLen p key.1 false ≤ n)
    (h : TraceScan.picks p key.1 = true → 4 + TraceScan.passLen p key.1 false +
      (20 + 14 * gmNL p L key.1) + TraceScan.passLen p key.1 true ≤ n) :
    mmaS p L key n = doneBase p + 16 + 2 * n := by
  unfold mmaS
  dsimp only
  cases hpk : TraceScan.picks p key.1
  · simp [show ¬ n < 3 by omega, show ¬ n < 4 + TraceScan.passLen p key.1 false by omega]
  · have := h hpk
    simp [show ¬ n < 3 by omega, show ¬ n < 4 + TraceScan.passLen p key.1 false by omega,
      show ¬ n < 4 + TraceScan.passLen p key.1 false + (20 + 14 * gmNL p L key.1) by omega,
      show ¬ n < 4 + TraceScan.passLen p key.1 false + (20 + 14 * gmNL p L key.1) +
        TraceScan.passLen p key.1 true by omega]

end Regions

/-! ### The pipeline's places -/

/-- The places of the pipeline's collectives. -/
@[expose] def isCollQ (q : Nat) : Bool := preQ.contains q || loopQ.contains q || tailQ.contains q

/-- The pipeline's collectives before place `q` in the first round. -/
@[expose] def c0 (q : Nat) : Nat := Mma.shAt q 0 + Mma.electAll q 0

private theorem gm_pq_lin (x q r : Nat) :
    Mma.pq x q r = Mma.pq x q 0 + (if 20 ≤ x ∧ x < 60 then r else 0) := by
  unfold Mma.pq; split_ifs <;> omega

theorem gm_idx_lin (q r : Nat) : Mma.shAt q r + Mma.electAll q r = c0 q + 14 * r := by
  simp only [c0, Mma.shAt, Mma.electAll]
  rw [gm_pq_lin 3 q r, gm_pq_lin 4 q r, gm_pq_lin 10 q r, gm_pq_lin 22 q r, gm_pq_lin 23 q r,
    gm_pq_lin 24 q r, gm_pq_lin 30 q r, gm_pq_lin 36 q r, gm_pq_lin 37 q r, gm_pq_lin 66 q r,
    gm_pq_lin 67 q r, gm_pq_lin 68 q r, gm_pq_lin 74 q r, gm_pq_lin 75 q r, gm_pq_lin 5 q r,
    gm_pq_lin 11 q r, gm_pq_lin 31 q r, gm_pq_lin 44 q r, gm_pq_lin 7 q r, gm_pq_lin 13 q r,
    gm_pq_lin 15 q r, gm_pq_lin 33 q r, gm_pq_lin 42 q r, gm_pq_lin 46 q r, gm_pq_lin 48 q r,
    gm_pq_lin 60 q r, gm_pq_lin 62 q r, gm_pq_lin 80 q r, gm_pq_lin 82 q r, gm_pq_lin 84 q r,
    gm_pq_lin 25 q r, gm_pq_lin 38 q r, gm_pq_lin 69 q r, gm_pq_lin 76 q r]
  norm_num
  omega

private theorem gm_T1 : ∀ q < 20, isCollQ q = true → c0 q < 8 ∧ preQ.getD (c0 q) 0 = q := by
  decide +kernel

private theorem gm_T2 : ∀ q < 60, 20 ≤ q → isCollQ q = true →
    8 ≤ c0 q ∧ c0 q < 22 ∧ loopQ.getD (c0 q - 8) 0 = q := by
  decide +kernel

private theorem gm_T3 : ∀ q < 100, 60 ≤ q → isCollQ q = true →
    8 ≤ c0 q ∧ c0 q < 20 ∧ tailQ.getD (c0 q - 8) 0 = q := by
  decide +kernel

private theorem gm_N1 : ∀ q < 20, isCollQ q = false →
    c0 q ≤ 8 ∧ (c0 q < 8 → q < preQ.getD (c0 q) 0) := by
  decide +kernel

private theorem gm_N2 : ∀ q < 60, 20 ≤ q → isCollQ q = false →
    8 ≤ c0 q ∧ c0 q ≤ 22 ∧ (c0 q < 22 → q < loopQ.getD (c0 q - 8) 0) := by
  decide +kernel

private theorem gm_N3 : ∀ q < 86, 60 ≤ q → isCollQ q = false →
    8 ≤ c0 q ∧ c0 q ≤ 20 ∧ (c0 q < 20 → q < tailQ.getD (c0 q - 8) 0) := by
  decide +kernel

/-- A pipeline site is below place 86, and a collective site exactly at a collective place. -/
theorem gm_pipe_site {s : Mma.Site} (hpi : s.pipe = true) :
    s.ord < 86 ∧ (collSite s).isSome = isCollQ s.ord := by
  cases s <;> simp only [Mma.Site.pipe, Bool.false_eq_true] at hpi
  all_goals first
    | (rename_i a b; fin_cases a <;> fin_cases b <;> decide)
    | (rename_i a; fin_cases a <;> decide)

/-- **The pipeline's collective at place `q` with `r` rounds done** is at its schedule time;
a state at another place is before the next collective's time, or after the last. -/
theorem gm_pipe_time (p : Params) {q r nL : Nat} (hq : q < 86) (hpre : q < 20 → r = 0)
    (hloop : 20 ≤ q → q < 60 → r < nL) (htail : 60 ≤ q → r = nL) :
    (isCollQ q = true → c0 q + 14 * r < 20 + 14 * nL ∧
      gmPipe p nL (c0 q + 14 * r) = Mm.pipeT p q r) ∧
    (isCollQ q = false → (c0 q + 14 * r < 20 + 14 * nL ∧
      Mm.pipeT p q r < gmPipe p nL (c0 q + 14 * r)) ∨
      (c0 q + 14 * r = 20 + 14 * nL ∧ 60 ≤ q)) := by
  have hsp : 200 < span := by unfold span; omega
  have hgL := gm_getD (l := loopQ) (by decide) ((c0 q + 14 * r - 8) % 14)
  refine ⟨fun hc => ?_, fun hc => ?_⟩
  · by_cases h20 : q < 20
    · obtain rfl := hpre h20
      obtain ⟨h1, h2⟩ := gm_T1 q h20 hc
      rw [Mm.pipeT_pre p h20, gp_pre p (by omega)]
      refine ⟨by omega, ?_⟩
      simp only [Nat.mul_zero, Nat.add_zero, h2]
    by_cases h60 : q < 60
    · have hr := hloop (by omega) h60
      obtain ⟨h1, h2, h3⟩ := gm_T2 q h60 (by omega) hc
      rw [Mm.pipeT_round p (by omega), gp_loop p (by omega) (by omega)]
      have e1 : (c0 q + 14 * r - 8) / 14 = r := by omega
      have e2 : (c0 q + 14 * r - 8) % 14 = c0 q - 8 := by omega
      rw [e1, e2, h3]
      exact ⟨by omega, rfl⟩
    · obtain rfl := htail (by omega)
      obtain ⟨h1, h2, h3⟩ := gm_T3 q (by omega) (by omega) hc
      rw [Mm.pipeT_round p (by omega), gp_tail p (by omega) (by omega)]
      have e1 : c0 q + 14 * r - 8 - 14 * r = c0 q - 8 := by omega
      rw [e1, h3]
      exact ⟨by omega, rfl⟩
  · by_cases h20 : q < 20
    · obtain rfl := hpre h20
      obtain ⟨h1, h2⟩ := gm_N1 q h20 hc
      left
      rw [Mm.pipeT_pre p h20]
      simp only [Nat.mul_zero, Nat.add_zero]
      refine ⟨by omega, ?_⟩
      by_cases h8 : c0 q < 8
      · rw [gp_pre p h8]; exact clk_lt_of_off (by have := h2 h8; omega)
      · have he : c0 q = 8 := by omega
        rw [he]
        by_cases hl : 8 - 8 < 14 * nL
        · rw [gp_loop p (by omega) hl]; exact clk_lt_of_slot (by omega) (by omega)
        · rw [gp_tail p (by omega) hl]; exact clk_lt_of_slot (by omega) (by omega)
    by_cases h60 : q < 60
    · have hr := hloop (by omega) h60
      obtain ⟨h1, h2, h3⟩ := gm_N2 q h60 (by omega) hc
      left
      rw [Mm.pipeT_round p (by omega)]
      refine ⟨by omega, ?_⟩
      by_cases h22 : c0 q < 22
      · rw [gp_loop p (by omega) (by omega)]
        have e1 : (c0 q + 14 * r - 8) / 14 = r := by omega
        have e2 : (c0 q + 14 * r - 8) % 14 = c0 q - 8 := by omega
        rw [e1, e2]
        exact clk_lt_of_off (by have := h3 h22; omega)
      · have he : c0 q = 22 := by omega
        rw [he]
        by_cases hl : 22 + 14 * r - 8 < 14 * nL
        · rw [gp_loop p (by omega) hl]; exact clk_lt_of_slot (by omega) (by omega)
        · rw [gp_tail p (by omega) hl]; exact clk_lt_of_slot (by omega) (by omega)
    · obtain rfl := htail (by omega)
      obtain ⟨h1, h2, h3⟩ := gm_N3 q hq (by omega) hc
      by_cases h20' : c0 q < 20
      · left
        rw [Mm.pipeT_round p (by omega), gp_tail p (by omega) (by omega)]
        refine ⟨by omega, ?_⟩
        have e1 : c0 q + 14 * r - 8 - 14 * r = c0 q - 8 := by omega
        rw [e1]
        exact clk_lt_of_off (by have := h3 h20'; omega)
      · right; exact ⟨by omega, by omega⟩

/-- **The reference counts of a scan state of the MMA warp**: past its pass's start, in the
second pass only with a tile, its ballots the pass's and its site's. -/
theorem gm_scan_nv (hp : Pre p L m) {g : Nat} {c : Mma.D} {ns nv : Nat}
    (hF : TraceScan.Fits p L g (TraceScanMma.pi c) ns nv) (hpi : c.site.pipe = false)
    (hea : c.site.early = false) (hend : Mm.endOff c.site = none) :
    3 + (if c.site.late then TraceScan.passLen p (g / L.block) false else 0) ≤ ns + nv ∧
      (c.site.late = true → TraceScan.picks p (g / L.block) = true) ∧
      (Mm.coll c.site = true → nv = (if c.site.late then 1 else 0) + Mm.ballots c.site) ∧
      (if c.site.late then 1 else 0) + Mm.ballots c.site ≤ nv ∧
      (Mm.coll c.site = false → Mm.ballots c.site = 0) := by
  obtain ⟨site, v⟩ := c
  cases site <;> simp only [Mma.Site.pipe, Mma.Site.early, Mm.endOff,
    reduceCtorEq, Option.some_ne_none] at hpi hea hend
  all_goals simp only [TraceScan.Fits, TraceScanMma.pi_site, TraceScanMma.piS] at hF
  case word k | down k | up k _ | total k =>
    obtain ⟨r, n0, v0, hP, -, hns, hnv, -⟩ := hF
    have hpk := (TraceScan.passStart_pos hp hP).2
    have hn := (TraceScan.passStart_pos hp hP).1
    have hv : v0 = if k.late then 1 else 0 := by
      cases hk : k.late <;> rw [hk] at hP <;> unfold TraceScan.PassStart at hP
      · simp at hP ⊢; omega
      · obtain ⟨_, _, _, -, h⟩ := hP; simp [h]
    simp only [Mma.Site.late, TraceScanMma.scanLate_eq, Mm.coll, Mm.ballots]
    cases hk : k.late <;> simp only [hk] at hv hn hpk <;> simp_all <;> omega
  case vote l | pre l | tiles l =>
    obtain ⟨R, n0, v0, hP, -, hns, hnv, -⟩ := hF
    have hpk := (TraceScan.passStart_pos hp hP).2
    have hn := (TraceScan.passStart_pos hp hP).1
    have hv : v0 = if l then 1 else 0 := by
      cases l <;> unfold TraceScan.PassStart at hP
      · simp at hP ⊢; omega
      · obtain ⟨_, _, _, -, h⟩ := hP; simp [h]
    have := TraceScan.selN_pos (TraceScanMma.pi ⟨.tiles l, v⟩).bal
    simp only [Mma.Site.late, Mm.coll, Mm.ballots]
    cases l <;> simp_all <;> omega
  case q0 =>
    obtain ⟨R, bal, ⟨-, h1, h2⟩⟩ := hF
    simp only [Mma.Site.late, Mm.coll, Mm.ballots]; simp; omega
  case q1 =>
    obtain ⟨R, bal, ⟨-, h1, h2⟩, -⟩ := hF
    simp only [Mma.Site.late, Mm.coll, Mm.ballots]; simp; omega
  case uk =>
    obtain ⟨R, bal, ⟨-, h1, h2⟩, -⟩ := hF
    simp only [Mma.Site.late, Mm.coll, Mm.ballots]; simp; omega

theorem gm_reached_le (hp : Pre p L m) {c r : Nat} {late : Bool}
    (h : TraceScan.Reached p c late r) : r ≤ TraceScan.endR p c late := by
  have hE := TraceScan.end_endFrom (c := c) (late := late) hp (p.batch + 1) 0
    (fun _ h => absurd h (Nat.not_lt_zero _)) (by omega)
  by_contra hlt
  have := h _ (show TraceScan.endFrom p c late (p.batch + 1) 0 < r by
    unfold TraceScan.endR at hlt; omega)
  rw [hE.2] at this
  cases this

theorem gm_passLen_ge (c : Nat) (late : Bool) :
    7 * (TraceScan.endR p c late + 1) ≤ TraceScan.passLen p c late := by
  unfold TraceScan.passLen; split <;> omega

/-- **A collective scan state is before its pass's end.** -/
theorem gm_scan_lt (hp : Pre p L m) {g : Nat} {d : Epilogue.D} {ns nv : Nat}
    (hF : TraceScan.Fits p L g d ns nv) (hc : Out.coll d.site = true) :
    ns + nv < 3 + (if TraceScan.Corr.eLate d.site then TraceScan.passLen p (g / L.block) false
      else 0) + TraceScan.passLen p (g / L.block) (TraceScan.Corr.eLate d.site) := by
  cases hs : d.site <;> simp only [Out.coll, Epilogue.Site.shfl, Epilogue.Site.ballot, hs,
    Bool.false_eq_true, Bool.or_false, Bool.false_or] at hc <;>
    simp only [TraceScan.Fits, hs] at hF <;> simp only [TraceScan.Corr.eLate]
  case down k =>
    obtain ⟨r, n0, v0, hP, hR, h1, h2, -⟩ := hF
    have hn0 := (TraceScan.passStart_pos hp hP).1
    have hr := gm_reached_le hp hR.1
    have hpl := gm_passLen_ge (p := p) (g / L.block) k.late
    by_cases hk : k.late = true
    · simp only [hk, ↓reduceIte] at hn0 hr hpl ⊢; omega
    · rw [Bool.not_eq_true] at hk
      simp only [hk, Bool.false_eq_true, ↓reduceIte] at hn0 hr hpl ⊢; omega
  case up k j =>
    obtain ⟨r, n0, v0, hP, hR, h1, h2, -⟩ := hF
    have hn0 := (TraceScan.passStart_pos hp hP).1
    have hr := gm_reached_le hp hR.1
    have := j.isLt
    have hpl := gm_passLen_ge (p := p) (g / L.block) k.late
    by_cases hk : k.late = true
    · simp only [hk, ↓reduceIte] at hn0 hr hpl ⊢; omega
    · rw [Bool.not_eq_true] at hk
      simp only [hk, Bool.false_eq_true, ↓reduceIte] at hn0 hr hpl ⊢; omega
  case total k =>
    obtain ⟨r, n0, v0, hP, hR, h1, h2, -⟩ := hF
    have hn0 := (TraceScan.passStart_pos hp hP).1
    have hr := gm_reached_le hp hR.1
    have hpl := gm_passLen_ge (p := p) (g / L.block) k.late
    by_cases hk : k.late = true
    · simp only [hk, ↓reduceIte] at hn0 hr hpl ⊢; omega
    · rw [Bool.not_eq_true] at hk
      simp only [hk, Bool.false_eq_true, ↓reduceIte] at hn0 hr hpl ⊢; omega
  case vote l =>
    obtain ⟨R, n0, v0, hP, hE, h1, h2, -⟩ := hF
    have hn0 := (TraceScan.passStart_pos hp hP).1
    obtain rfl := TraceScan.endR_eq hp hE.1
    have hv : TraceScan.votes p (g / L.block) l = true := by
      simp [TraceScan.votes, hE.2.2.2.2]
    have := TraceScan.selN_pos (TraceScan.balv p (g / L.block) l (TraceScan.endR p (g / L.block) l))
    have hpl : TraceScan.passLen p (g / L.block) l = 7 * (TraceScan.endR p (g / L.block) l + 1) +
        (1 + TraceScan.selN (TraceScan.balv p (g / L.block) l
          (TraceScan.endR p (g / L.block) l))) := by
      unfold TraceScan.passLen; simp only [hv, ↓reduceIte]
    rw [hpl]
    cases l <;> simp only [Bool.false_eq_true, ↓reduceIte] at hn0 ⊢ <;> omega
  case pre l =>
    obtain ⟨R, n0, v0, hP, hE, h1, h2, -⟩ := hF
    have hn0 := (TraceScan.passStart_pos hp hP).1
    obtain rfl := TraceScan.endR_eq hp hE.1
    have hv : TraceScan.votes p (g / L.block) l = true := by
      simp [TraceScan.votes, hE.2.2.2.2]
    have := TraceScan.selN_pos (TraceScan.balv p (g / L.block) l (TraceScan.endR p (g / L.block) l))
    have hpl : TraceScan.passLen p (g / L.block) l = 7 * (TraceScan.endR p (g / L.block) l + 1) +
        (1 + TraceScan.selN (TraceScan.balv p (g / L.block) l
          (TraceScan.endR p (g / L.block) l))) := by
      unfold TraceScan.passLen; simp only [hv, ↓reduceIte]
    rw [hpl]
    cases l <;> simp only [Bool.false_eq_true, ↓reduceIte] at hn0 ⊢ <;> omega
  case tiles l =>
    obtain ⟨R, n0, v0, hP, hE, h1, h2, -, hB, -⟩ := hF
    have hn0 := (TraceScan.passStart_pos hp hP).1
    obtain rfl := TraceScan.endR_eq hp hE.1
    have hbal := hB.unique (TraceScan.balOf_balv _)
    rw [hbal] at h1
    have hv : TraceScan.votes p (g / L.block) l = true := by
      simp [TraceScan.votes, hE.2.2.2.2]
    have := TraceScan.selN_pos (TraceScan.balv p (g / L.block) l (TraceScan.endR p (g / L.block) l))
    have hpl : TraceScan.passLen p (g / L.block) l = 7 * (TraceScan.endR p (g / L.block) l + 1) +
        (1 + TraceScan.selN (TraceScan.balv p (g / L.block) l
          (TraceScan.endR p (g / L.block) l))) := by
      unfold TraceScan.passLen; simp only [hv, ↓reduceIte]
    rw [hpl]
    cases l <;> simp only [Bool.false_eq_true, ↓reduceIte] at hn0 ⊢ <;> omega

theorem gm_ord {s : Mma.Site} (h : s.pipe = false) : s.ord = if s.late then 100 else 0 := by
  cases s <;> simp only [Mma.Site.pipe, reduceCtorEq] at h <;>
    simp only [Mma.Site.ord, Mma.Site.late]
  all_goals rfl

/-- The pipeline's collectives with `nL` loop rounds. -/
private theorem gm_pipeLen (nL : Nat) : Mma.shAt 100 nL + Mma.electAll 100 nL = 20 + 14 * nL := by
  rw [gm_idx_lin]; rfl

/-- The CTA's tile bounds its loop rounds. -/
theorem gm_nL (hp : Pre p L m) {g : Nat} (hg : g < L.threads) {t : Iface.Tile}
    (hT : tileMap p L (g / L.block) = some t) :
    gmNL p L (g / L.block) = TraceScanMma.nLoop p L g ∧ TraceScanMma.nLoop p L g + 1 ≤ bmax p := by
  have h1 := Agree.mma_nLoop hp hg hT
  have h2 := Agree.tile_n_le_bmax hT
  have h3 := Agree.tile_n_pos hp hT
  have h4 := TraceScanMma.nLoop_cta (p := p) (L := L) (g := g) hp
  unfold gmNL
  omega

/-- A scan site of the MMA warp is its output-warp site's pass and collective kind. -/
theorem gm_piS {s : Mma.Site} (hpi : s.pipe = false) (hea : s.early = false)
    (hend : Mm.endOff s = none) :
    Out.late (TraceScanMma.piS s) = s.late ∧
      TraceScan.Corr.eLate (TraceScanMma.piS s) = s.late ∧
      Out.coll (TraceScanMma.piS s) = Mm.coll s := by
  cases s <;> simp only [Mma.Site.pipe, Mma.Site.early, Mm.endOff, reduceCtorEq,
    Option.some_ne_none] at hpi hea hend
  all_goals first
    | (rename_i k; cases k <;> exact ⟨rfl, rfl, rfl⟩)
    | exact ⟨rfl, rfl, rfl⟩

open TraceSched TraceScanMma in
/-- **`WarpSched.time` of an MMA pipeline-machine state.** -/
theorem gm_time_role (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (ht : Frame.Tracked (ctl p L) X) (hub : ¬ HasUb X) {S : CollSched L} (hS : MmaSched p L S)
    {g k : Nat} (hg : g < L.threads) (hw : Role.ofWarp (warp L g) = .mma)
    (hrb : RecvBefore L X S g k) (hk : k ≤ (X.tr g).length) {c : Mma.D}
    (hσ : Frame.stateAt (ctl p L) X g k = some (some (.inr ⟨.mma, .inr ⟨(), c⟩⟩))) :
    ((Mm.coll c.site || (collSite c.site).isSome) = true →
      Mm.time p c (cnt X g k) = mmaS p L (NextLag.wkey L g) (NextLag.ncoll X g k)) ∧
    ((Mm.coll c.site || (collSite c.site).isSome) = false →
      Mm.time p c (cnt X g k) < mmaS p L (NextLag.wkey L g) (NextLag.ncoll X g k)) := by
  obtain ⟨r, w, hQ, -, -, -⟩ := TraceMma.ledger hp hX hg hk hσ fun _ _ _ he => noUb_get hub he
  have hE : ((X.tr g).take k).countP (Mma.cls L g .won) +
      ((X.tr g).take k).countP (Mma.cls L g .lost) = Mma.electAll c.site.ord r := by
    rw [hQ.won, hQ.lost]; split <;> omega
  obtain ⟨hMF, hps, -⟩ := Agree.mmaFits hp hX hub hS hg hw hk hσ hrb
  have hcnt := mma_counts hp hX ht hub hg hw k
  rw [hE] at hcnt
  have hns : cnt X g k Execution.isShfl = TraceScan.shc X g k := rfl
  change NextLag.ncoll X g k = _ at hcnt
  have hkey : (NextLag.wkey L g).1 = g / L.block := rfl
  have hPb := gm_passLen_le hp (g / L.block) false
  have hsb : 1 ≤ scanBase := by unfold scanBase; omega
  by_cases hea : c.site.early = true
  · simp only [MFits, hea, ↓reduceIte] at hMF
    obtain ⟨h3, h0⟩ := hMF
    have hS3 := gm_S_first (p := p) (L := L) (NextLag.wkey L g) (n := 3) le_rfl (by omega)
    rcases early_of hea with hs | hs | hs <;> obtain ⟨site, v⟩ := c <;> simp only at hs <;>
      subst hs
    all_goals
      have hr0 : r = 0 := hQ.pre (by simp [Mma.Site.ord])
      subst hr0
      have he0 : Mma.electAll 0 0 = 0 := by decide
      simp only [Mma.Site.ord, he0, h3, h0] at hcnt
      rw [hcnt, hS3]
      have hps0 : v.ps = 0 := hQ.ps
      simp [Mm.time, Mma.Site.pipe, Mm.endOff, Mm.scans, Mm.ballots, Mm.coll, collSite,
        Mma.Site.late, passTime, hns, h3, hps0]
  have hea' : c.site.early = false := by simpa using hea
  obtain ⟨ns', hns', hF, hu⟩ := mfits_elim hea' hMF
  by_cases hpi : c.site.pipe = true
  · -- the pipeline
    have hsr := piS_pipe hpi
    obtain ⟨hlen, hpk⟩ := pipe_pos hp hF hsr
    obtain ⟨t, hT⟩ := (Agree.picks_iff hp (TraceCross.cta_lt hg)).1 hpk
    obtain ⟨hgN, hNb⟩ := gm_nL hp hg hT
    obtain ⟨hB, -⟩ := blocks_eq hp hF hsr (hu hpi)
    have hB' : Mma.Bs p L g c.v = mmaBlocks p L g := by simp only [Mma.Bs, mmaBlocks, hB]
    obtain ⟨hq, hcq⟩ := gm_pipe_site hpi
    have hloop : 20 ≤ c.site.ord → c.site.ord < 60 → r < nLoop p L g := by
      intro h1 h2
      have := (hQ.loop ⟨h1, h2⟩).1
      rw [hB'] at this
      exact nLoop_loop this
    have htail : 60 ≤ c.site.ord → r = nLoop p L g := by
      intro h1
      have := hQ.tail ⟨h1, by omega⟩
      rw [hB'] at this
      exact (nLoop_tail this).symm
    have hoff : off p L g c = 1 + c.v.ps := by
      simp [off, (pipe_early hpi).2, hpi]
    have hlin := gm_idx_lin c.site.ord r
    have hn : NextLag.ncoll X g k = 4 + TraceScan.passLen p (g / L.block) false +
        (c0 c.site.ord + 14 * r) := by
      rw [hcnt, hns', hoff, hQ.ps]; omega
    have htime : Mm.time p c (cnt X g k) = Mm.pipeT p c.site.ord r := by
      simp only [Mm.time, hpi, ↓reduceIte]
      by_cases h20 : c.site.ord < 20
      · rw [Mm.pipeT_pre p h20, Mm.pipeT_pre p h20]
      · rw [Mm.round_eq (by omega) hq hQ.ps]
    have hmc : Mm.coll c.site = false := by
      obtain ⟨site, v⟩ := c
      cases site <;> simp_all [Mma.Site.pipe, Mm.coll]
    rw [hmc, Bool.false_or, hcq, hn, htime]
    rw [← hgN] at hloop htail
    obtain ⟨hC, hN⟩ := gm_pipe_time p hq hQ.pre hloop htail
    refine ⟨fun hc => ?_, fun hc => ?_⟩
    · obtain ⟨h1, h2⟩ := hC hc
      rw [gm_S_pipe (NextLag.wkey L g) (by rw [hkey]; exact hpk) (by rw [hkey]; omega)
        (by rw [hkey]; omega), hkey]
      rw [show 4 + TraceScan.passLen p (g / L.block) false + (c0 c.site.ord + 14 * r) - 4 -
        TraceScan.passLen p (g / L.block) false = c0 c.site.ord + 14 * r by omega]
      exact h2.symm
    · rcases hN hc with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [gm_S_pipe (NextLag.wkey L g) (by rw [hkey]; exact hpk) (by rw [hkey]; omega)
          (by rw [hkey]; omega), hkey]
        rw [show 4 + TraceScan.passLen p (g / L.block) false + (c0 c.site.ord + 14 * r) - 4 -
          TraceScan.passLen p (g / L.block) false = c0 c.site.ord + 14 * r by omega]
        exact h2
      · have hl := gm_S_late_ge (p := p) (L := L) (NextLag.wkey L g) (n := 4 +
          TraceScan.passLen p (g / L.block) false + (c0 c.site.ord + 14 * r))
          (by rw [hkey]; exact hpk) (by rw [hkey]; omega)
        have hr := htail h2
        have hlt : Mm.pipeT p c.site.ord r < tailBase p := by
          rw [Mm.pipeT_round p (by omega)]
          unfold tailBase
          exact clk_lt_of_slot (by rw [hgN] at hr; omega) (by unfold span; omega)
        have : tailBase p ≤ endBase p := by unfold endBase; omega
        omega
  have hpi' : c.site.pipe = false := by simpa using hpi
  have hord := gm_ord hpi'
  have hmc : (collSite c.site).isSome = false := by
    obtain ⟨site, v⟩ := c
    cases site <;> simp_all [Mma.Site.pipe, collSite]
  rw [hmc, Bool.or_false]
  by_cases hend : ∃ l o, Mm.endOff c.site = some (l, o)
  · -- the end
    obtain ⟨l, o, hlo⟩ := hend
    have hs' : piS c.site = .exit l ∧ o ≤ 8 ∧ Mm.coll c.site = false ∧ c.site.late = l ∧
        off p L g c = 1 + (if l then pipeLen p L g else 0) := by
      obtain ⟨site, v⟩ := c
      cases site <;> simp only [Mm.endOff, reduceCtorEq, Option.some.injEq,
        Prod.mk.injEq] at hlo <;> obtain ⟨rfl, rfl⟩ := hlo <;>
        exact ⟨rfl, by omega, rfl, rfl, by simp [off, Mma.Site.late, Mma.Site.pipe]⟩
    obtain ⟨hpS, ho8, hco, hlt, hof⟩ := hs'
    rw [hco]
    refine ⟨fun h => (by cases h), fun _ => ?_⟩
    have htot := TraceScan.fits_exit hp hF (by rw [pi_site, hpS])
    have htl := Agree.fits_exit_tile hp hg hF (by rw [pi_site, hpS])
    have htime : Mm.time p c (cnt X g k) = endT p l o := by
      simp only [Mm.time, hpi', Bool.false_eq_true, ↓reduceIte, hlo]
    rw [htime]
    have hpd : primeBase p + 1000 + 8 < doneBase p := by
      unfold doneBase endBase tailBase clk pipeBase; omega
    cases l
    · -- no tile
      have hnone : tileMap p L (g / L.block) = none := by
        cases h : tileMap p L (g / L.block) with
        | none => rfl
        | some t => rw [h] at htl; cases htl
      have hpk := Agree.picks_none hp (TraceCross.cta_lt hg) hnone
      have hr0 : r = 0 := hQ.pre (by rw [hord, hlt]; decide)
      subst hr0
      rw [hord, hlt] at hcnt
      simp only [Bool.false_eq_true, ↓reduceIte] at hcnt hof
      have he0 : Mma.electAll 0 0 = 0 := by decide
      rw [he0] at hcnt
      simp only [TraceScan.epiTotal, hpk, Bool.false_eq_true, ↓reduceIte] at htot
      rw [gm_S_done (NextLag.wkey L g) (by rw [hkey]; rw [hcnt, hns', hof]; omega)
        (by rw [hkey, hpk]; intro h; cases h)]
      simp only [endT, Bool.false_eq_true, ↓reduceIte]
      omega
    · -- with a tile
      obtain ⟨t, hT⟩ := Option.isSome_iff_exists.mp htl.symm
      have hpk := (Agree.picks_iff hp (TraceCross.cta_lt hg)).2 ⟨t, hT⟩
      obtain ⟨hgN, hNb⟩ := gm_nL hp hg hT
      have hps' := hps hlt
      have hsh := hQ.ps
      rw [hord, hlt] at hsh
      simp only [↓reduceIte] at hsh
      have hsh' : Mma.shAt 100 r = 8 + 6 * r := by
        simp [Mma.shAt, Mma.pq]; omega
      have hrn : r = nLoop p L g := by unfold pipeLen at hps'; omega
      have hel := gm_pipeLen r
      rw [hord, hlt] at hcnt
      simp only [↓reduceIte] at hcnt hof
      simp only [TraceScan.epiTotal, hpk, ↓reduceIte] at htot
      rw [gm_S_done (NextLag.wkey L g) (by rw [hkey]; rw [hcnt, hns', hof]; omega)
        (by rw [hkey, hgN]; intro _; rw [hcnt, hns', hof]; unfold pipeLen; omega)]
      simp only [endT, ↓reduceIte]
      omega
  · -- the scan states
    have hend' : Mm.endOff c.site = none := by
      cases h : Mm.endOff c.site with
      | none => rfl
      | some x => exact absurd ⟨x.1, x.2, h⟩ hend
    have hb1 : c.site ≠ .bar1 := fun h => by rw [h] at hea'; cases hea'
    obtain ⟨hge, hpkl, hcnv, hle, hb0⟩ := gm_scan_nv hp hF hpi' hea' hend'
    have hPS := gm_piS hpi' hea' hend'
    have hscans : Mm.scans c (cnt X g k) = ns' + 1 + Mm.ballots c.site := by
      unfold Mm.scans
      rw [hns, hns']
      cases hl : c.site.late
      · have hr0 : r = 0 := hQ.pre (by rw [hord, hl]; decide)
        subst hr0
        have hps0 : c.v.ps = 0 := by rw [hQ.ps, hord, hl]; decide
        simp [off, hl, hpi', hps0]
      · simp only [off, hl, hps hl, ↓reduceIte]; omega
    have htime : Mm.time p c (cnt X g k) = passTime (if c.site.late then endBase p else scanBase)
        (ns' + 1 + Mm.ballots c.site) (Mm.coll c.site) := by
      simp [Mm.time, hpi', hend', hb1, hscans]
    rw [htime]
    cases hl : c.site.late
    · -- the first pass
      have hr0 : r = 0 := hQ.pre (by rw [hord, hl]; decide)
      subst hr0
      rw [hord, hl] at hcnt
      have he0 : Mma.electAll 0 0 = 0 := by decide
      simp only [hl, Bool.false_eq_true, ↓reduceIte, he0] at hcnt hge hle
      have hof : off p L g c = 1 := by simp [off, hl, hpi']
      rw [hns', hof] at hcnt
      have hb := Agree.fits_early hp hF (by rw [pi_site, hPS.1, hl])
      refine ⟨fun hc => ?_, fun hc => ?_⟩
      · have hnv := hcnv hc
        simp only [hl, Bool.false_eq_true, ↓reduceIte, Nat.zero_add] at hnv
        have hcoll : Out.coll (piS c.site) = true := by rw [hPS.2.2, hc]
        have hlt := gm_scan_lt hp hF (by rw [pi_site]; exact hcoll)
        have hel : TraceScan.Corr.eLate (piS c.site) = false := by rw [hPS.2.1, hl]
        rw [pi_site, hel] at hlt
        simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hlt
        rw [hcnt, gm_S_first (NextLag.wkey L g) (by omega) (by rw [hkey]; omega)]
        simp [passTime, hc]
        omega
      · have hS := gm_S_ge (p := p) (L := L) (NextLag.wkey L g) (n := NextLag.ncoll X g k)
          (by omega) (by omega)
        simp only [passTime, hc, Bool.false_eq_true, ↓reduceIte]
        rw [hb0 hc]
        omega
    · -- the second pass
      have hpk := hpkl hl
      obtain ⟨t, hT⟩ := (Agree.picks_iff hp (TraceCross.cta_lt hg)).1 hpk
      obtain ⟨hgN, hNb⟩ := gm_nL hp hg hT
      have hps' := hps hl
      have hsh := hQ.ps
      rw [hord, hl] at hsh
      simp only [↓reduceIte] at hsh
      have hsh' : Mma.shAt 100 r = 8 + 6 * r := by
        simp [Mma.shAt, Mma.pq]; omega
      have hrn : r = nLoop p L g := by unfold pipeLen at hps'; omega
      have hel := gm_pipeLen r
      rw [hord, hl] at hcnt
      simp only [hl, ↓reduceIte] at hcnt hge hle
      have hof : off p L g c = 1 + pipeLen p L g := by simp [off, hl]
      rw [hns', hof] at hcnt
      have hn : NextLag.ncoll X g k =
          ns' + TraceScan.vtc X g k + 1 + (20 + 14 * gmNL p L (g / L.block)) := by
        rw [hcnt, hgN]; unfold pipeLen; omega
      refine ⟨fun hc => ?_, fun hc => ?_⟩
      · have hnv := hcnv hc
        simp only [hl, ↓reduceIte] at hnv
        have hcoll : Out.coll (piS c.site) = true := by rw [hPS.2.2, hc]
        have hlt := gm_scan_lt hp hF (by rw [pi_site]; exact hcoll)
        have hel : TraceScan.Corr.eLate (piS c.site) = true := by rw [hPS.2.1, hl]
        rw [pi_site, hel] at hlt
        simp only [↓reduceIte] at hlt
        rw [hn, gm_S_late (NextLag.wkey L g) (by rw [hkey]; exact hpk) (by rw [hkey]; omega)
          (by rw [hkey]; omega), hkey]
        simp [passTime, hc]
        omega
      · have hS := gm_S_late_ge (p := p) (L := L) (NextLag.wkey L g)
          (n := NextLag.ncoll X g k) (by rw [hkey]; exact hpk) (by rw [hkey, hn]; omega)
        rw [hkey, hn] at hS
        rw [hn]
        simp only [passTime, hc, Bool.false_eq_true, ↓reduceIte]
        rw [hb0 hc]
        have : 1 ≤ endBase p := by unfold endBase span; omega
        omega

/-! ### The MMA warp's warp schedule -/

/-- The MMA lane's collective sites: the startup's shuffles, the Q broadcast and the scans'
shuffles and ballots, the pipeline's broadcasts and elections. -/
@[expose] def mmaC (p : Params) (L : Launch) (g : Nat) : (ctl p L g).D → Bool
  | .inl s => match s.site with | .sh _ => true | _ => false
  | .inr ⟨.mma, .inr ⟨_, d⟩⟩ => Mm.coll d.site || (collSite d.site).isSome
  | .inr _ => false

/-- **`WarpSched.ev` of the MMA warp.** -/
theorem mma_ev (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (hub : ¬ HasUb X) {g k : Nat} (hg : g < L.threads) (hw : Role.ofWarp (warp L g) = .mma)
    {σ : (ctl p L g).D} {e : Event} (hσ : Frame.stateAt (ctl p L) X g k = some (some σ))
    (he : X.get (g, k) = some e) : isWarpColl e = mmaC p L g σ := by
  have hnu := Time.noUb_get hub he
  have hw0 : warp L g ≠ 0 := by rw [ofWarp_mma hp hw]; omega
  rcases σ with s | ⟨i, d⟩
  · rw [(start_kind0 hp hX hub hg hw0 hσ he).2.2]
    have hE := start_ev hp hX he hnu hσ
    have hx := inl_exit (R := roleCtl p L) hσ
    have hei := NextLag.no_ei hp hX hg hw0 hσ
    obtain ⟨pc, kd⟩ := e
    obtain ⟨site, x1, x2, x3⟩ := s
    cases site with
    | sh j =>
      rcases j with ⟨_ | _ | _ | j, hj⟩ <;>
        first | (obtain ⟨r, ok, h⟩ := hE; simp only at h; subst h; rfl) | omega
    | elect j => cases hei
    | init n => cases hei
    | fence => have h : kd = .fenceMbarInit := hE; subst h; rfl
    | bar => have h : kd = .bar 0 none .sync := hE; subst h; rfl
    | enter r => simp [exit] at hx
  · have hi := no_stub hp hX hg hσ
    rw [hw] at hi
    subst hi
    rcases d with s | ⟨u, c⟩
    · obtain ⟨pc, kd⟩ := e
      rcases TraceMma.start_kind' hp hX hσ he hnu with ⟨-, _, _, _, h⟩ |
        ⟨-, ⟨_, _, _, h⟩ | ⟨_, _, h⟩⟩ <;> (simp only at h; subst h; rfl)
    · cases u
      obtain ⟨t, ins, o, hat, -, hc, hf⟩ := fires hp hX he hnu hσ
      have hev : Mma.Ev p L g c e := Mma.shape hp hat hc hf
      obtain ⟨pc, kd⟩ := e
      obtain ⟨site, v⟩ := c
      simp only at hnu
      cases site <;> simp only [Mma.Ev] at hev <;> mma_destruct hev <;>
        first | rfl | (subst_vars; rfl) | simp_all

/-- The MMA lane's collectives before a startup state: its shuffles. -/
private theorem gm_start_counts (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (ht : Frame.Tracked (ctl p L) X) (hub : ¬ HasUb X) {g k : Nat} (hg : g < L.threads)
    (hw : Role.ofWarp (warp L g) = .mma) {s : Startup.D}
    (hσ : Frame.stateAt (ctl p L) X g k = some (some (.inl s))) :
    NextLag.ncoll X g k = TraceScan.shc X g k := by
  have hw0 : warp L g ≠ 0 := by rw [ofWarp_mma hp hw]; omega
  have hc := mma_counts hp hX ht hub hg hw k
  have hv := NextLag.start_vtc hp hX hg hσ
  have hel : ((X.tr g).take k).countP isElF = 0 := by
    apply countP_zero
    intro j hj e' he'
    obtain ⟨s', hσ'⟩ := inl_le (R := roleCtl p L) hσ hj.le
    exact (start_kind0 hp hX hub hg hw0 hσ' he').2.1
  rw [countP_elF (L := L) g] at hel
  change NextLag.ncoll X g k = _ at hc
  simp only [TraceScan.vtc] at hv hc
  omega

/-- The MMA lane's shuffles and ballots before a state of its allocation prefix. -/
private theorem gm_mstart_counts (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (hub : ¬ HasUb X) {g : Nat} (hg : g < L.threads) :
    ∀ k (d : (roleCtl p L g .mma).D), k ≤ (X.tr g).length →
      Frame.stateAt (ctl p L) X g k = some (some (.inr ⟨.mma, d⟩)) →
      ∀ s, d = .inl s → TraceScan.shc X g k = 3 ∧ TraceScan.vtc X g k = 0 := by
  refine Thread.lift (R := roleCtl p L) (i := .mma)
    (fun d k => ∀ s, d = .inl s → TraceScan.shc X g k = 3 ∧ TraceScan.vtc X g k = 0) ?_ ?_
  · intro k s e hσ he h1 _ _
    exact TraceScan.entry_counts hp hX hg hσ he h1
  · intro k d e d' hσ hP he hn s hs
    subst hs
    rcases d with s0 | ⟨u, c⟩
    · obtain ⟨h1, h2⟩ := hP s0 rfl
      have hnu := Time.noUb_get hub he
      have hk := TraceMma.start_kind' hp hX hσ he hnu
      have c1 := countP_succ (X := X) he Execution.isShfl
      have c2 := countP_succ (X := X) he TraceScan.isVoteE
      simp only [TraceScan.shc, TraceScan.vtc] at h1 h2 ⊢
      obtain ⟨pc, kd⟩ := e
      rcases hk with ⟨-, _, _, _, h⟩ | ⟨-, ⟨_, _, _, h⟩ | ⟨_, _, h⟩⟩ <;>
        (simp only at h; subst h; simp [Execution.isShfl, TraceScan.isVoteE] at c1 c2; omega)
    · exfalso
      change (Mma.succ p L g c e).map _ = _ at hn
      rcases hx : Mma.succ p L g c e with _ | _ | d1 <;> rw [hx] at hn <;>
        simp only [reduceCtorEq, Option.some.injEq, Option.map] at hn

/-- **`WarpSched.time` of the MMA warp.** -/
theorem mma_time (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (ht : Frame.Tracked (ctl p L) X) (hub : ¬ HasUb X) {S : TraceSched.CollSched L}
    (hS : TraceScanMma.MmaSched p L S)
    (hrb : ∀ g < L.threads, ∀ k, TraceSched.RecvBefore L X S g k) {g k : Nat}
    (hg : g < L.threads) (hw : Role.ofWarp (warp L g) = .mma) {σ : (ctl p L g).D}
    (hk : k ≤ (X.tr g).length) (hσ : Frame.stateAt (ctl p L) X g k = some (some σ)) :
    (mmaC p L g σ = true →
      Time.time p L g (σ, cnt X g k) = mmaS p L (NextLag.wkey L g) (NextLag.ncoll X g k)) ∧
    (mmaC p L g σ = false →
      Time.time p L g (σ, cnt X g k) < mmaS p L (NextLag.wkey L g) (NextLag.ncoll X g k)) := by
  have hw0 : warp L g ≠ 0 := by rw [ofWarp_mma hp hw]; omega
  have hPb := gm_passLen_le hp (g / L.block) false
  have hS3 := gm_S_first (p := p) (L := L) (NextLag.wkey L g) (n := 3) le_rfl (by omega)
  rcases σ with s | ⟨i, d⟩
  · have hnc := gm_start_counts hp hX ht hub hg hw hσ
    have hx := inl_exit (R := roleCtl p L) hσ
    have hei := NextLag.no_ei hp hX hg hw0 hσ
    obtain ⟨site, x1, x2, x3⟩ := s
    cases site with
    | sh j =>
      have hs := (words hp hX hg hσ).2.2.2 j rfl
      refine ⟨fun _ => ?_, fun h => by simp [mmaC] at h⟩
      simp only [Time.time, startTime]
      rw [hnc, show TraceScan.shc X g k = j.val from hs]
      fin_cases j <;> simp [mmaS, NextLag.startS, Startup.Site.pc]
    | elect j => cases hei
    | init n => cases hei
    | fence | bar =>
      have hs := TraceScan.start_shc hp hX hg k _ hσ (fun j h => by cases h)
      refine ⟨fun h => by simp [mmaC] at h, fun _ => ?_⟩
      rw [hnc, hs, hS3]
      simp [Time.time, startTime, Startup.Site.pc, scanBase]
    | enter r => simp [exit] at hx
  · have hi := no_stub hp hX hg hσ
    rw [hw] at hi
    subst hi
    rcases d with s | ⟨u, c⟩
    · have hx : s ≠ .enter := fun h => by subst h; exact TraceMma.not_enter hk hσ
      obtain ⟨h1, h2⟩ := gm_mstart_counts hp hX hub hg k _ hk hσ s rfl
      have hno : TraceMma.NoUb X g k := fun _ _ _ he => noUb_get hub he
      have hwon := TraceMma.ledger_start hp hX hg hk hσ hno .won (by intro h; cases h)
      have hlost := TraceMma.ledger_start hp hX hg hk hσ hno .lost (by intro h; cases h)
      have hc := mma_counts hp hX ht hub hg hw k
      rw [h1, h2, hwon, hlost] at hc
      change NextLag.ncoll X g k = 3 at hc
      refine ⟨fun h => by simp [mmaC] at h, fun _ => ?_⟩
      rw [hc, hS3]
      change Mm.startT s < _
      cases s <;> simp [Mm.startT, scanBase]
    · cases u
      exact gm_time_role hp hX ht hub hS hg hw (hrb g hg k) hk hσ

/-- **The MMA warp's warp schedule** (`mmaS`, collective sites `mmaC`) from its schedule-free
fields, under the scan premises (`MmaSched`, `RecvBefore`). -/
theorem mmaSched (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (ht : Frame.Tracked (ctl p L) X) (hub : ¬ HasUb X) {S : TraceSched.CollSched L}
    (hS : TraceScanMma.MmaSched p L S)
    (hrb : ∀ g < L.threads, ∀ k, TraceSched.RecvBefore L X S g k)
    (hR : NextLag.WarpSchedRest p L X (NextLag.RoleGrp L .mma) (mmaC p L)) :
    NextLag.WarpSched p L X (NextLag.RoleGrp L .mma) (mmaC p L) (mmaS p L) where
  mono c n := mmaS_mono hp c n
  ev hg hG hσ he := mma_ev hp hX hub hg hG hσ he
  time hg hG hk hσ := mma_time hp hX ht hub hS hrb hg hG hk hσ
  stop := hR.stop
  tmpl := hR.tmpl
  same := hR.same
  rel := hR.rel
  exit := hR.exit

/-! ### The MMA warp's blocked lags -/

/-- The MMA warp's first state's event is its register request. -/
private theorem gm_init_req (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (hub : ¬ HasUb X) {h j : Nat} {e : Event}
    (hσ : Frame.stateAt (ctl p L) X h j =
      some (some (.inr ⟨.mma, (roleCtl p L h .mma).init⟩)))
    (he : X.get (h, j) = some e) : SetMaxNReg.isRequest e = true := by
  have hnu := Time.noUb_get hub he
  obtain ⟨pc, kd⟩ := e
  rcases TraceMma.start_kind' hp hX hσ he hnu with ⟨-, _, _, _, h⟩ | ⟨hs, -⟩
  · simp only at h; subst h; rfl
  · exact absurd rfl hs

/-- An MMA lane at a role state before its trace's end has made its register request. -/
private theorem gm_role_req (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (hub : ¬ HasUb X) {h j : Nat} (hh : h < L.threads)
    (hG : Role.ofWarp (warp L h) = .mma) {i : Role}
    {d : (roleCtl p L h i).D} (hσ : Frame.stateAt (ctl p L) X h j = some (some (.inr ⟨i, d⟩)))
    (hj : j < (X.tr h).length) : 0 < (X.tr h).countP SetMaxNReg.isRequest := by
  have hi := no_stub hp hX hh hσ
  rw [hG] at hi
  subst hi
  obtain ⟨k0, hk0, s, e, -, -, h3, -⟩ := inr_entry (R := roleCtl p L) hσ
  obtain ⟨e', he'⟩ := get_of_lt (X := X) (g := h) (show k0 + 1 < (X.tr h).length by omega)
  have hq := gm_init_req hp hX hub h3 he'
  exact List.countP_pos_iff.mpr ⟨e', List.mem_of_getElem? he', hq⟩

/-- **An MMA lane without a register request** has not exited and is no later than the first
scan's base. -/
private theorem gm_quiet (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (ht : Frame.Tracked (ctl p L) X) (hub : ¬ HasUb X) {h : Nat} (hh : h < L.threads)
    (hG : Role.ofWarp (warp L h) = .mma) (h0 : (X.tr h).countP SetMaxNReg.isRequest = 0) :
    (∀ k pc, X.get (h, k) ≠ some ⟨pc, .exit⟩) ∧ threadTime (timed p L) X h ≤ scanBase := by
  have hnr : ∀ {j i} {d : (roleCtl p L h i).D},
      Frame.stateAt (ctl p L) X h j = some (some (.inr ⟨i, d⟩)) → j < (X.tr h).length →
      False := fun hσ hj => by
    have := gm_role_req hp hX hub hh hG hσ hj; omega
  refine ⟨fun k pc hk => ?_, ?_⟩
  · have hnu := Time.noUb_get hub hk
    have hkl : k < (X.tr h).length := (List.getElem?_eq_some_iff.mp hk).1
    obtain ⟨σ, hσ⟩ := followed hp hX ht hk hnu
    rcases σ with s | ⟨i, d⟩
    · exact start_not_exit (start_ev hp hX hk hnu hσ) (inl_exit (R := roleCtl p L) hσ) rfl
    · exact hnr hσ hkl
  · rcases threadTime_cases (p := p) (L := L) (X := X) (g := h) with
      ⟨σ, hσ, htt⟩ | ⟨σ, hσ, hnone, htt⟩ | htt
    · rw [htt]
      rcases σ with s | ⟨i, d⟩
      · have := startTime_le hσ; simp only [Time.time, scanBase]; omega
      · have hi := no_stub hp hX hh hσ
        rw [hG] at hi
        subst hi
        obtain ⟨k0, hk0, s, e, -, -, h3, -⟩ := inr_entry (R := roleCtl p L) hσ
        rcases Nat.lt_or_ge (k0 + 1) (X.tr h).length with hlt | hge
        · exact (hnr h3 hlt).elim
        · have hk' : k0 + 1 = (X.tr h).length := by omega
          rw [hk'] at h3
          rw [h3] at hσ
          simp only [Option.some.injEq, Sum.inr.injEq, Sigma.mk.inj_iff, heq_eq_eq, true_and]
            at hσ
          subst hσ
          show Mm.startT Mma.Start.set ≤ scanBase
          simp [Mm.startT]
    · rw [htt]
      rcases σ with s | ⟨i, d⟩
      · have := startTime_le hσ; simp only [Time.time, scanBase]; omega
      · have hl : 0 < (X.tr h).length := by
          rcases Nat.eq_zero_or_pos (X.tr h).length with h0 | h0
          · rw [h0, Frame.stateAt_zero] at hnone; cases hnone
          · exact h0
        exact (hnr hσ (by omega)).elim
    · rw [htt]; exact Nat.zero_le _

/-- **The MMA warp's blocked register requests**: a lane of the warp without a request is in its
startup or at the role's first state, before the blocked lane's next state. -/
theorem mma_reg (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (ht : Frame.Tracked (ctl p L) X) (hub : ¬ HasUb X) (hf : Iface.ThreadFacts L X) :
    NextLag.BlockedLag p L X (NextLag.RoleGrp L .mma) SetMaxNReg.isRequest (RegWait L X) := by
  intro g h hg hG _ _ hR hw hc
  obtain ⟨pc, inc, n, inst, hreq, -⟩ := hR
  obtain ⟨k0, s, hk, h1, h3⟩ :=
    NextLag.req_entry hp hX ht (NextLag.wl_roleFacts hp hX ht hf) hg hreq
  rw [hG] at h3
  have hreq' : X.get (g, (X.tr g).length - 1) = some ⟨pc, .setMaxReg inc n inst⟩ := hreq
  have hzero : ((X.tr g).take ((X.tr g).length - 1)).countP SetMaxNReg.isRequest = 0 := by
    rw [hk]
    refine TraceStart.start_countP hp hX hg h1 _ (fun j e _ hK => ?_) fun e x hx => ?_
    · rcases hK with ⟨_, _, _, _, _, _, h⟩ | ⟨_, _, h⟩ | ⟨_, h, -⟩ | h | h <;>
        simp [SetMaxNReg.isRequest, h]
    · simp [SetMaxNReg.isRequest, hx]
  rw [hzero] at hc
  have hh : h < L.threads := hw.1.2.1
  obtain ⟨hnx, hth⟩ := gm_quiet hp hX ht hub hh (NextLag.roleGrp_closed hw hG) (by omega)
  refine ⟨⟨hh, noCanceled hX, fun pc' hx => hnx _ _ (exit_get hx)⟩, ?_⟩
  have hd' : Frame.stateAt (ctl p L) X g (X.tr g).length =
      some (some (.inr ⟨.mma, .inl .alloc⟩)) := by
    have hlt : (X.tr g).length - 1 < (X.tr g).length := (List.getElem?_eq_some_iff.mp hreq').1
    rw [show (X.tr g).length = (X.tr g).length - 1 + 1 by omega, Frame.stateAt_succ hreq', h3]
    rfl
  rw [threadTime_of hd']
  simp only [Time.time, roleTime, Mm.startT]
  omega

/-- No MMA lane makes a `bar.arrive`. -/
theorem mma_no_arrive (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (ht : Frame.Tracked (ctl p L) X) {g j pc id : Nat} {cnt : Option Nat} (hg : g < L.threads)
    (hw : Role.ofWarp (warp L g) = .mma)
    (he : X.get (g, j) = some ⟨pc, .bar id cnt .arrive⟩) : False := by
  have hnu : ∀ f, Kind.bar id cnt .arrive ≠ .ub f := fun f h => by cases h
  rcases start_or_role hp hX ht he hnu with hs | hq
  · rcases TraceStart.start_kind hp hX hg he hnu hs with
      ⟨_, _, _, _, _, _, h⟩ | ⟨_, _, h⟩ | ⟨_, h, -⟩ | h | h <;> cases h
  · have h12 : Role.ofWarp (warp L g) = .mma := hw
    have hq' : InRole p L X g j .mma := by
      obtain ⟨hr, hd⟩ := hq
      exact ⟨h12, h12 ▸ hd⟩
    have hk := TraceMma.role_kind hp hX hq' he
    simp only [TraceMma.MmaKind, TraceMma.CodeKind] at hk
    rcases hk with ⟨_, _, _, h⟩ | ⟨_, _, _, h⟩ | ⟨_, _, h⟩ | h | ⟨_, _, h⟩ |
      ⟨_, _, _, _, _, _, h⟩ | ⟨_, _, _, h⟩ | ⟨_, _, _, _, h⟩ | ⟨_, _, h⟩ |
      ⟨_, _, _, _, h⟩ | ⟨_, h⟩ | ⟨_, _, h⟩ | h | ⟨_, h⟩ <;> cases h

/-- **The MMA warp's group lag** from its warp schedule's schedule-free fields and the blocked
lag of its `tcgen05` collectives. -/
theorem mmaGroupLag (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (ht : Frame.Tracked (ctl p L) X) (hub : ¬ HasUb X) (hf : Iface.ThreadFacts L X)
    {S : TraceSched.CollSched L} (hS : TraceScanMma.MmaSched p L S)
    (hrb : ∀ g < L.threads, ∀ k, TraceSched.RecvBefore L X S g k)
    (hR : NextLag.WarpSchedRest p L X (NextLag.RoleGrp L .mma) (mmaC p L))
    (htc : NextLag.BlockedLag p L X (NextLag.RoleGrp L .mma) isTcColl (NextLag.TcW X)) :
    NextLag.GroupLag p L X (NextLag.RoleGrp L .mma) where
  closed := NextLag.roleGrp_closed
  coll := ⟨mmaC p L, mmaS p L, mmaSched hp hX ht hub hS hrb hR, mmaS_pos p L⟩
  reg := mma_reg hp hX ht hub hf
  tc := htc
  bar := by
    intro _ _ _ hg hG _ _ hW _ _
    obtain ⟨pc, cnt, he⟩ := hW
    exact (mma_no_arrive hp hX ht hg hG he).elim
  shape := fun hg hG he => (mma_no_arrive hp hX ht hg hG he).elim

/-! ### Times against the end -/

/-- A scan state is before its pass's end. -/
theorem gm_scan_lt' (hp : Pre p L m) {g : Nat} {d : Epilogue.D} {ns nv : Nat}
    (hF : TraceScan.Fits p L g d ns nv)
    (hc : Out.coll d.site = true ∨ ∃ k, d.site = .word k) :
    ns + nv < 3 + (if TraceScan.Corr.eLate d.site then TraceScan.passLen p (g / L.block) false
      else 0) + TraceScan.passLen p (g / L.block) (TraceScan.Corr.eLate d.site) := by
  rcases hc with hc | ⟨k, hs⟩
  · exact gm_scan_lt hp hF hc
  simp only [TraceScan.Fits, hs] at hF
  simp only [hs, TraceScan.Corr.eLate]
  obtain ⟨r, n0, v0, hP, hR, h1, h2, -⟩ := hF
  have hn0 := (TraceScan.passStart_pos hp hP).1
  have hr := gm_reached_le hp hR.1
  have hpl := gm_passLen_ge (p := p) (g / L.block) k.late
  by_cases hk : k.late = true
  · simp only [hk, ↓reduceIte] at hn0 hr hpl ⊢; omega
  · rw [Bool.not_eq_true] at hk
    simp only [hk, Bool.false_eq_true, ↓reduceIte] at hn0 hr hpl ⊢; omega

theorem gm_endT_ge (p : Params) (T : Bool) (o : Nat) : primeBase p + 1000 + o ≤ endT p T o := by
  unfold endT doneBase endBase tailBase clk pipeBase
  split <;> omega

open TraceSched TraceScanMma in
/-- **An MMA state before its end's barrier-2 site is two before it.** -/
theorem gm_time_bound (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (hub : ¬ HasUb X) {S : CollSched L} (hS : MmaSched p L S)
    {g k : Nat} (hg : g < L.threads) (hw : Role.ofWarp (warp L g) = .mma)
    (hrb : RecvBefore L X S g k) (hk : k ≤ (X.tr g).length) {c : Mma.D}
    (hσ : Frame.stateAt (ctl p L) X g k = some (some (.inr ⟨.mma, .inr ⟨(), c⟩⟩)))
    (hs : ∀ l, c.site ≠ .bar2 l ∧ c.site ≠ .dealloc l ∧ c.site ≠ .exit l) :
    Mm.time p c (cnt X g k) + 2 ≤ endT p (tileMap p L (g / L.block)).isSome 4 := by
  obtain ⟨r, w, hQ, -, -, -⟩ := TraceMma.ledger hp hX hg hk hσ fun _ _ _ he => noUb_get hub he
  obtain ⟨hMF, hps, -⟩ := Agree.mmaFits hp hX hub hS hg hw hk hσ hrb
  have hns : cnt X g k Execution.isShfl = TraceScan.shc X g k := rfl
  have hPb := gm_passLen_le hp (g / L.block) false
  have hPl := gm_passLen_le hp (g / L.block) true
  have hE4 := gm_endT_ge p (tileMap p L (g / L.block)).isSome 4
  have hpr : scanBase + 2 * (7 * p.batch + 20) < primeBase p := by
    unfold primeBase cmax; omega
  by_cases hea : c.site.early = true
  · simp only [MFits, hea, ↓reduceIte] at hMF
    obtain ⟨h3, h0⟩ := hMF
    rcases early_of hea with hs' | hs' | hs' <;> obtain ⟨site, v⟩ := c <;> simp only at hs' <;>
      subst hs'
    all_goals
      have hr0 : r = 0 := hQ.pre (by simp [Mma.Site.ord])
      subst hr0
      have hps0 : v.ps = 0 := hQ.ps
      simp [Mm.time, Mma.Site.pipe, Mm.endOff, Mm.scans, Mm.ballots, Mm.coll,
        Mma.Site.late, passTime, hns, h3, hps0]
      omega
  have hea' : c.site.early = false := by simpa using hea
  obtain ⟨ns', hns', hF, hu⟩ := mfits_elim hea' hMF
  have hdn : endBase p + 4 * cmax p + 8 = doneBase p := rfl
  have htd : tailBase p + span = endBase p := rfl
  by_cases hpi : c.site.pipe = true
  · have hsr := piS_pipe hpi
    obtain ⟨-, hpk⟩ := pipe_pos hp hF hsr
    obtain ⟨t, hT⟩ := (Agree.picks_iff hp (TraceCross.cta_lt hg)).1 hpk
    obtain ⟨hgN, hNb⟩ := gm_nL hp hg hT
    obtain ⟨hB, -⟩ := blocks_eq hp hF hsr (hu hpi)
    have hB' : Mma.Bs p L g c.v = mmaBlocks p L g := by simp only [Mma.Bs, mmaBlocks, hB]
    obtain ⟨hq, -⟩ := gm_pipe_site hpi
    have hrl : r ≤ nLoop p L g := by
      by_cases h20 : c.site.ord < 20
      · rw [hQ.pre h20]; omega
      by_cases h60 : c.site.ord < 60
      · have := (hQ.loop ⟨by omega, h60⟩).1
        rw [hB'] at this
        exact (nLoop_loop this).le
      · have := hQ.tail ⟨by omega, by omega⟩
        rw [hB'] at this
        exact (nLoop_tail this).ge
    have htime : Mm.time p c (cnt X g k) = Mm.pipeT p c.site.ord r := by
      simp only [Mm.time, hpi, ↓reduceIte]
      by_cases h20 : c.site.ord < 20
      · rw [Mm.pipeT_pre p h20, Mm.pipeT_pre p h20]
      · rw [Mm.round_eq (by omega) hq hQ.ps]
    have hlt : Mm.pipeT p c.site.ord r < tailBase p := by
      unfold Mm.pipeT tailBase
      exact clk_lt_of_slot (by split <;> omega) (by unfold span; omega)
    rw [htime, hT]
    simp only [Option.isSome_some, endT, ↓reduceIte]
    omega
  have hpi' : c.site.pipe = false := by simpa using hpi
  have hord := gm_ord hpi'
  by_cases hend : ∃ l o, Mm.endOff c.site = some (l, o)
  · obtain ⟨l, o, hlo⟩ := hend
    have hrel : c.site = .relinq l ∧ o = 0 := by
      obtain ⟨site, v⟩ := c
      cases site <;> simp only [Mm.endOff, reduceCtorEq, Option.some.injEq,
        Prod.mk.injEq] at hlo
      · exact ⟨by rw [hlo.1], hlo.2.symm⟩
      all_goals (obtain ⟨rfl, -⟩ := hlo; simp at hs)
    obtain ⟨hr1, rfl⟩ := hrel
    have htl := Agree.fits_exit_tile hp hg hF (by rw [pi_site, hr1]; rfl)
    have htime : Mm.time p c (cnt X g k) = endT p l 0 := by
      simp only [Mm.time, hpi', Bool.false_eq_true, ↓reduceIte, hlo]
    rw [htime, ← htl]
    unfold endT; split <;> omega
  have hend' : Mm.endOff c.site = none := by
    cases h : Mm.endOff c.site with
    | none => rfl
    | some x => exact absurd ⟨x.1, x.2, h⟩ hend
  have hb1 : c.site ≠ .bar1 := fun h => by rw [h] at hea'; cases hea'
  obtain ⟨hge, hpkl, -, hle, -⟩ := gm_scan_nv hp hF hpi' hea' hend'
  have hPS := gm_piS hpi' hea' hend'
  have hscans : Mm.scans c (cnt X g k) = ns' + 1 + Mm.ballots c.site := by
    unfold Mm.scans
    rw [hns, hns']
    cases hl : c.site.late
    · have hr0 : r = 0 := hQ.pre (by rw [hord, hl]; decide)
      subst hr0
      have hps0 : c.v.ps = 0 := by rw [hQ.ps, hord, hl]; decide
      simp [off, hl, hpi', hps0]
    · simp only [off, hl, hps hl, ↓reduceIte]; omega
  have htime : Mm.time p c (cnt X g k) = passTime (if c.site.late then endBase p else scanBase)
      (ns' + 1 + Mm.ballots c.site) (Mm.coll c.site) := by
    simp [Mm.time, hpi', hend', hb1, hscans]
  have hpt : ∀ b n co, passTime b n co ≤ b + 2 * n := by
    intro b n co; unfold passTime; split <;> omega
  rw [htime]
  cases hl : c.site.late
  · simp only [hl, Bool.false_eq_true, ↓reduceIte] at hle hge ⊢
    have hb := Agree.fits_early hp hF (by rw [pi_site, hPS.1, hl])
    have := hpt scanBase (ns' + 1 + Mm.ballots c.site) (Mm.coll c.site)
    omega
  · simp only [hl, ↓reduceIte] at hle hge ⊢
    have hpk := hpkl hl
    obtain ⟨t, hT⟩ := (Agree.picks_iff hp (TraceCross.cta_lt hg)).1 hpk
    rw [hT]
    simp only [Option.isSome_some, endT, ↓reduceIte]
    have hlt := gm_scan_lt' hp hF (by
      obtain ⟨site, v⟩ := c
      cases site <;> simp_all [Out.coll, TraceScanMma.piS, Mm.coll, Epilogue.Site.shfl,
        Epilogue.Site.ballot, Mma.Site.pipe, Mma.Site.early, Mm.endOff, Mma.Site.late])
    rw [pi_site, hPS.2.1, hl] at hlt
    simp only [↓reduceIte] at hlt
    have := hpt (endBase p) (ns' + 1 + Mm.ballots c.site) (Mm.coll c.site)
    have hc : cmax p = 7 * (p.batch + 3) + 6 := rfl
    omega

/-! ### The blocked lag of the resource operations -/

/-- An MMA lane's warp-collective `tcgen05` events are its resource operations. -/
private theorem gm_tcColl (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (htr : Frame.Tracked (ctl p L) X) (hub : ¬ HasUb X) {g k : Nat} (hg : g < L.threads)
    (hw : Role.ofWarp (warp L g) = .mma) {e : Event} (he : X.get (g, k) = some e) :
    isTcColl e = Tmem.Pair.isTmemOp e := by
  have hue := noUb_get hub he
  have hw0 : warp L g ≠ 0 := by rw [ofWarp_mma hp hw]; omega
  rcases start_or_role hp hX htr he hue with ⟨s, hs⟩ | hq
  · obtain ⟨pc, kd⟩ := e
    rcases TraceStart.start_kind hp hX hg he hue ⟨s, hs⟩ with ⟨_, _, _, _, _, _, h⟩ |
      ⟨_, _, h⟩ | ⟨_, h, -⟩ | h | h <;> simp only at h <;> subst h <;> rfl
  · have hq' : InRole p L X g k .mma := by
      obtain ⟨-, hd⟩ := hq
      exact ⟨hw, hw ▸ hd⟩
    have hk := TraceMma.role_kind hp hX hq' he
    obtain ⟨pc, kd⟩ := e
    simp only [TraceMma.MmaKind, TraceMma.CodeKind] at hk
    rcases hk with ⟨_, _, _, h⟩ | ⟨_, _, _, h⟩ | ⟨_, _, h⟩ | h | ⟨_, _, h⟩ |
      ⟨_, _, _, _, _, _, h⟩ | ⟨_, _, _, h⟩ | ⟨_, _, _, _, h⟩ | ⟨_, _, h⟩ |
      ⟨_, _, _, _, h⟩ | ⟨_, h⟩ | ⟨_, _, h⟩ | h | ⟨_, h⟩ <;>
      (subst h; rfl)

private theorem gm_tc_count (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (htr : Frame.Tracked (ctl p L) X) (hub : ¬ HasUb X) {g : Nat} (hg : g < L.threads)
    (hw : Role.ofWarp (warp L g) = .mma) (k : Nat) :
    ((X.tr g).take k).countP isTcColl = Tmem.Pair.tmemOps ((X.tr g).take k) := by
  unfold Tmem.Pair.tmemOps
  apply List.countP_congr
  intro e hmem
  obtain ⟨j, hj, hje⟩ := List.getElem_of_mem hmem
  rw [List.length_take] at hj
  have hget : X.get (g, j) = some e := by
    change (X.tr g)[j]? = some e
    rw [← hje, List.getElem_take]; exact List.getElem?_eq_getElem _
  rw [gm_tcColl hp hX htr hub hg hw hget]

/-- **The state of an MMA lane's resource operation**: the allocation's, a relinquishment's or a
deallocation's site. -/
private theorem gm_res_state (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (htr : Frame.Tracked (ctl p L) X) {g k pc : Nat} (hg : g < L.threads)
    (hm : Iface.IsMma L g) {grp : CtaGroup} {dst : Option Loc} {act : Tmem.Request}
    (he : X.get (g, k) = some ⟨pc, .tc (.resource grp dst act)⟩) :
    (Frame.stateAt (ctl p L) X g k = some (some (.inr ⟨.mma, .inl .alloc⟩)) ∧
        ∃ n, act = .alloc n) ∨
      (∃ l v, Frame.stateAt (ctl p L) X g k =
        some (some (.inr ⟨.mma, .inr ⟨(), ⟨.relinq l, v⟩⟩⟩)) ∧ act = .relinquish) ∨
      ∃ l v, Frame.stateAt (ctl p L) X g k =
        some (some (.inr ⟨.mma, .inr ⟨(), ⟨.dealloc l, v⟩⟩⟩)) ∧ ∃ a n, act = .dealloc a n := by
  have hue : ∀ f, Kind.tc (.resource grp dst act) ≠ .ub f := fun f h => by cases h
  obtain ⟨-, d, hσ⟩ := TraceMma.in_mma hp hX htr hg hm he hue rfl
  obtain ⟨t, ins, o, hat, -, hc, hf⟩ := fires hp hX he hue hσ
  rcases d with s | ⟨u, c⟩
  · have hx : s.exit = none := by
      cases s
      · rfl
      · rfl
      · rfl
      · exact absurd hσ (fun h => TraceMma.not_enter
          (List.getElem?_eq_some_iff.mp he).1.le h)
    rcases TraceMma.start_event hp hat hc hf hx with ⟨-, inst, h⟩ | ⟨hs, h⟩ | ⟨-, bs, h⟩ <;>
      cases h
    subst hs
    exact .inl ⟨hσ, _, rfl⟩
  · cases u
    have hev : Mma.Ev p L g c _ := Mma.shape hp hat hc hf
    have hop := TraceMma.ev_op hev hue
    simp only [Tmem.Pair.isTmemOp] at hop
    obtain ⟨site, v⟩ := c
    cases site <;> simp only [TraceMma.opSite, Bool.true_eq_false] at hop
    case relinq l =>
      have h := TraceMma.relinq_event (d := ⟨.relinq l, v⟩) (t := t) hp hc hf rfl
      simp only [Kind.tc.injEq, TcKind.resource.injEq] at h
      exact .inr (.inl ⟨l, v, hσ, h.2.2⟩)
    case dealloc l =>
      obtain ⟨a, h, -⟩ := TraceMma.dealloc_event hp hat hc hf hue rfl
      simp only [Kind.tc.injEq, TcKind.resource.injEq] at h
      exact .inr (.inr ⟨l, v, hσ, a, 512, h.2.2⟩)

open TraceSched TraceScanMma in
/-- **An MMA state against its resource operations**: before any, at most the allocation's
state; before the second, two before the end's barrier-2 site; before the third, at most the
deallocation's. -/
private theorem gm_state_bound (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (hub : ¬ HasUb X) {S : CollSched L} (hS : MmaSched p L S)
    (hrb : ∀ g < L.threads, ∀ k, RecvBefore L X S g k) {h j K : Nat} (hh : h < L.threads)
    (hw : Role.ofWarp (warp L h) = .mma) {σ : (ctl p L h).D} (hj : j ≤ (X.tr h).length)
    (hσ : Frame.stateAt (ctl p L) X h j = some (some σ))
    (hops : Tmem.Pair.tmemOps ((X.tr h).take j) ≤ K) :
    (K = 0 → Time.time p L h (σ, cnt X h j) ≤ scanBase ∨ σ = .inr ⟨.mma, .inl .alloc⟩) ∧
    (K = 1 → Time.time p L h (σ, cnt X h j) + 2 ≤
      endT p (tileMap p L (h / L.block)).isSome 4) ∧
    (K = 2 → Time.time p L h (σ, cnt X h j) ≤ endT p (tileMap p L (h / L.block)).isSome 6) := by
  have hE := gm_endT_ge p (tileMap p L (h / L.block)).isSome 4
  have hE6 := gm_endT_ge p (tileMap p L (h / L.block)).isSome 6
  have hsp : scanBase + 50 ≤ primeBase p := by unfold primeBase cmax; omega
  have hno : TraceMma.NoUb X h j := fun _ _ _ he => noUb_get hub he
  have hsb : scanBase = 256 := rfl
  rcases σ with s | ⟨i, d⟩
  · have h1 := startTime_le hσ
    have h2 : Time.time p L h (.inl s, cnt X h j) = startTime s := rfl
    rw [h2]
    refine ⟨fun _ => .inl (by omega), fun _ => by omega, fun _ => by omega⟩
  have hi := no_stub hp hX hh hσ
  rw [hw] at hi
  subst hi
  have hH := TraceMma.hist hp hX hh j _ hj hσ hno
  rcases d with s | ⟨u, c⟩
  · obtain ⟨-, hops', -, -⟩ := hH
    have hx : s ≠ .enter := fun h' => by subst h'; exact TraceMma.not_enter hj hσ
    simp only [Time.time, roleTime]
    refine ⟨fun hK => ?_, fun _ => ?_, fun _ => ?_⟩
    · subst hK
      cases s
      · exact .inl (by simp [Mm.startT])
      · exact .inr rfl
      · simp at hops'; omega
      · exact absurd rfl hx
    · cases s <;> simp only [Mm.startT] <;> omega
    · cases s <;> simp only [Mm.startT] <;> omega
  · cases u
    obtain ⟨-, hops', -, -⟩ := hH
    rw [hops'] at hops
    simp only [Time.time, roleTime]
    have hfit : c.site.early = false →
        ∃ ns', TraceScan.Fits p L h (pi c) ns' (TraceScan.vtc X h j) := by
      intro hea
      obtain ⟨hMF, -, -⟩ := Agree.mmaFits hp hX hub hS hh hw hj hσ (hrb h hh j)
      obtain ⟨ns', -, hF, -⟩ := mfits_elim hea hMF
      exact ⟨ns', hF⟩
    refine ⟨fun hK => ?_, fun hK => ?_, fun hK => ?_⟩
    · subst hK
      obtain ⟨site, v⟩ := c
      cases site <;> simp [TraceMma.opsN] at hops
    · subst hK
      refine gm_time_bound hp hX hub hS hh hw (hrb h hh j) hj hσ fun l => ?_
      obtain ⟨site, v⟩ := c
      refine ⟨?_, ?_, ?_⟩ <;> rintro rfl <;> simp [TraceMma.opsN] at hops
    · subst hK
      have h46 : endT p (tileMap p L (h / L.block)).isSome 4 + 2 =
          endT p (tileMap p L (h / L.block)).isSome 6 := by
        unfold endT; split <;> omega
      by_cases hb : ∃ l, c.site = .bar2 l ∨ c.site = .dealloc l
      · obtain ⟨l, hl⟩ := hb
        have hea : c.site.early = false := by rcases hl with h' | h' <;> rw [h'] <;> rfl
        obtain ⟨ns', hF⟩ := hfit hea
        have htl := Agree.fits_exit_tile hp hh hF (l := l)
          (by rw [pi_site]; rcases hl with h' | h' <;> rw [h'] <;> rfl)
        rw [← htl]
        rcases hl with h' | h'
        · simp [Mm.time, h', Mma.Site.pipe, Mm.endOff]
          unfold endT; split <;> omega
        · simp [Mm.time, h', Mma.Site.pipe, Mm.endOff]
      · have := gm_time_bound hp hX hub hS hh hw (hrb h hh j) hj hσ fun l => by
          obtain ⟨site, v⟩ := c
          refine ⟨fun h' => hb ⟨l, .inl h'⟩, fun h' => hb ⟨l, .inr h'⟩, ?_⟩
          rintro rfl; simp [TraceMma.opsN] at hops
        omega

private theorem gm_next_wr {g k : Nat} {e : Event}
    (hσ : Frame.stateAt (ctl p L) X g k = some (some (.inr ⟨.mma, .inl .alloc⟩)))
    (he : X.get (g, k) = some e) (hl0 : laneOf L g = 0) :
    Frame.stateAt (ctl p L) X g (k + 1) = some (some (.inr ⟨.mma, .inl .wr⟩)) := by
  rw [Thread.step_role hσ he]
  simp [hl0, Mma.S, SiteMachine.enter, Mma.Start.exit]

private theorem gm_next_bar1 {g k : Nat} {e : Event}
    (hσ : Frame.stateAt (ctl p L) X g k = some (some (.inr ⟨.mma, .inl .alloc⟩)))
    (he : X.get (g, k) = some e) (hl0 : ¬ laneOf L g = 0) :
    Frame.stateAt (ctl p L) X g (k + 1) =
      some (some (.inr ⟨.mma, .inr ⟨(), (Mma.code p L g).init⟩⟩)) := by
  rw [Thread.step_role hσ he]
  simp [hl0, Mma.S, SiteMachine.enter, Mma.Start.exit]

private theorem gm_time_init (n : Ghost) {g : Nat} :
    Mm.time p (Mma.code p L g).init n = scanBase + 3 := by
  simp [Mm.time, Mma.Site.pipe, Mm.endOff]

private theorem gm_next_bar2 {g k : Nat} {e : Event} {l : Bool} {v : Mma.V}
    (hσ : Frame.stateAt (ctl p L) X g k = some (some (.inr ⟨.mma, .inr ⟨(), ⟨.relinq l, v⟩⟩⟩)))
    (he : X.get (g, k) = some e) :
    Frame.stateAt (ctl p L) X g (k + 1) =
      some (some (.inr ⟨.mma, .inr ⟨(), ⟨.bar2 l, v⟩⟩⟩)) := by
  rw [Thread.step_role hσ he]
  rfl

private theorem gm_next_exit {g k : Nat} {e : Event} {l : Bool} {v : Mma.V}
    (hσ : Frame.stateAt (ctl p L) X g k = some (some (.inr ⟨.mma, .inr ⟨(), ⟨.dealloc l, v⟩⟩⟩)))
    (he : X.get (g, k) = some e) :
    Frame.stateAt (ctl p L) X g (k + 1) =
      some (some (.inr ⟨.mma, .inr ⟨(), ⟨.exit l, v⟩⟩⟩)) := by
  rw [Thread.step_role hσ he]
  rfl


open TraceSched TraceScanMma in
/-- The end's flag of an MMA state at an end site is its CTA's tile. -/
private theorem gm_end_tile (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (hub : ¬ HasUb X) {S : CollSched L} (hS : MmaSched p L S)
    (hrb : ∀ g < L.threads, ∀ k, RecvBefore L X S g k) {g k : Nat} (hg : g < L.threads)
    (hw : Role.ofWarp (warp L g) = .mma) (hk : k ≤ (X.tr g).length) {s : Mma.Site} {v : Mma.V}
    (hσ : Frame.stateAt (ctl p L) X g k = some (some (.inr ⟨.mma, .inr ⟨(), ⟨s, v⟩⟩⟩)))
    {l : Bool} (hs : piS s = .exit l) (hea : s.early = false) :
    l = (tileMap p L (g / L.block)).isSome := by
  obtain ⟨hMF, -, -⟩ := Agree.mmaFits hp hX hub hS hg hw hk hσ (hrb g hg k)
  obtain ⟨ns', -, hF, -⟩ := mfits_elim hea hMF
  exact Agree.fits_exit_tile hp hg hF (by rw [pi_site]; exact hs)

theorem gm_endT_add (p : Params) (T : Bool) (o : Nat) : endT p T o = endT p T 0 + o := by
  unfold endT; split <;> omega

open TraceSched TraceScanMma in
/-- **The MMA warp's blocked `tcgen05` collectives**: a lane of the warp short of a blocked
lane's resource operation is before it. -/
theorem mma_tc (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (hf : Iface.ThreadFacts L X) (htr : Frame.Tracked (ctl p L) X) (hub : ¬ HasUb X)
    (hq : Protocol.TmemProto L X) {S : CollSched L} (hS : MmaSched p L S)
    (hrb : ∀ g < L.threads, ∀ k, RecvBefore L X S g k) :
    NextLag.BlockedLag p L X (NextLag.RoleGrp L .mma) isTcColl (NextLag.TcW X) := by
  intro g h hg hG hpd _ hW hw hc
  obtain ⟨k, ⟨ev, he, hcl⟩, hk⟩ := hW
  have he' : X.get (g, (X.tr g).length - 1) = some ev := he
  have hk' : ((X.tr g).take ((X.tr g).length - 1)).countP isTcColl = k := hk
  clear he hk
  have he := he'
  have hk := hk'
  clear he' hk'
  have hh : h < L.threads := hw.1.2.1
  have hGh : Role.ofWarp (warp L h) = .mma := NextLag.roleGrp_closed hw hG
  have hcta : h / L.block = g / L.block := hw.1.2.2.symm
  have hTR := tcRole_mma hp hX hf htr hq
  obtain ⟨pc, kd⟩ := ev
  obtain ⟨tk, rfl⟩ := isTcColl_kind hcl
  have hk3 := (hTR.1 hg hG he hcl).2
  simp only at hk3
  rw [hk] at hk3 hc
  have hpdh : Frame.Pending L X h := ⟨hh, noCanceled hX, fun pc' hx => by
    have := hTR.2 hh hGh (exit_get hx); simp only at this; omega⟩
  refine ⟨hpdh, ?_⟩
  have hlen : 0 < (X.tr g).length := by
    have : (X.tr g).length - 1 < (X.tr g).length := (List.getElem?_eq_some_iff.mp he).1
    omega
  have hm : Iface.IsMma L g := ofWarp_mma hp hG
  have hres : Tmem.Pair.isTmemOp ⟨pc, .tc tk⟩ = true := by
    rw [← gm_tcColl hp hX htr hub hg hG he]; exact hcl
  obtain ⟨grp, dst, act, rfl⟩ : ∃ grp dst act, tk = .resource grp dst act := by
    cases tk <;> simp [Tmem.Pair.isTmemOp] at hres
    exact ⟨_, _, _, rfl⟩
  have hops : Tmem.Pair.tmemOps ((X.tr g).take ((X.tr g).length - 1)) = k := by
    rw [← gm_tc_count hp hX htr hub hg hG]; exact hk
  have hnoG : TraceMma.NoUb X g ((X.tr g).length - 1) := fun _ _ _ he => noUb_get hub he
  have hlast : (X.tr g).length = (X.tr g).length - 1 + 1 := by omega
  have hbound : ∀ j, Tmem.Pair.tmemOps ((X.tr h).take j) ≤ k := by
    intro j
    have := gm_tc_count hp hX htr hub hh hGh j
    have h2 : ((X.tr h).take j).countP isTcColl ≤ (X.tr h).countP isTcColl :=
      (List.take_sublist _ _).countP_le
    omega
  have hSB := fun {j} {σ : (ctl p L h).D} (hj : j ≤ (X.tr h).length)
    (hσ : Frame.stateAt (ctl p L) X h j = some (some σ)) =>
    gm_state_bound hp hX hub hS hrb hh hGh hj hσ (hbound j)
  rw [hcta] at hSB
  have hE4 := gm_endT_ge p (tileMap p L (g / L.block)).isSome 4
  have hsb : scanBase = 256 := rfl
  rcases gm_res_state hp hX htr hg hm he with ⟨hσ, n, rfl⟩ | ⟨l, v, hσ, rfl⟩ |
    ⟨l, v, hσ, a, n, rfl⟩
  · -- after the allocation
    have hk0 : k = 0 := by
      have hH := TraceMma.hist hp hX hg _ _ (by omega) hσ hnoG
      have := hH.2.1; simp at this; omega
    subst hk0
    have hg2 : scanBase + 2 ≤ threadTime (timed p L) X g := by
      by_cases hl0 : laneOf L g = 0
      · have hd := gm_next_wr hσ he hl0
        rw [← hlast] at hd
        rw [threadTime_of hd]
        simp [Time.time, roleTime, Mm.startT]
      · have hd := gm_next_bar1 hσ he hl0
        rw [← hlast] at hd
        rw [threadTime_of hd]
        show scanBase + 2 ≤ Mm.time p (Mma.code p L g).init (cnt X g (X.tr g).length)
        rw [gm_time_init]; omega
    rcases threadTime_cases (p := p) (L := L) (X := X) (g := h) with
      ⟨σ, hσh, htt⟩ | ⟨σ, hσh, hnone, htt⟩ | htt
    · rw [htt]
      rcases (hSB le_rfl hσh).1 rfl with h1 | h1
      · omega
      · subst h1
        simp [Time.time, roleTime, Mm.startT] at hg2 ⊢
        omega
    · rw [htt]
      have hl1 : 0 < (X.tr h).length := by
        rcases Nat.eq_zero_or_pos (X.tr h).length with h0 | h0
        · rw [h0, Frame.stateAt_zero] at hnone; cases hnone
        · exact h0
      rcases (hSB (by omega) hσh).1 rfl with h1 | h1
      · omega
      · subst h1
        obtain ⟨e', he'⟩ := get_of_lt (X := X) (g := h) (show (X.tr h).length - 1 <
          (X.tr h).length by omega)
        exfalso
        by_cases hl0 : laneOf L h = 0
        · have := gm_next_wr hσh he' hl0
          rw [show (X.tr h).length - 1 + 1 = (X.tr h).length by omega, hnone] at this
          cases this
        · have := gm_next_bar1 hσh he' hl0
          rw [show (X.tr h).length - 1 + 1 = (X.tr h).length by omega, hnone] at this
          cases this
    · rw [htt]; omega
  · -- after the relinquishment
    have hk1 : k = 1 := by
      have hH := TraceMma.hist hp hX hg _ _ (by omega) hσ hnoG
      have := hH.2.1; simp [TraceMma.opsN] at this; omega
    subst hk1
    have hd := gm_next_bar2 hσ he
    rw [← hlast] at hd
    have htl := gm_end_tile hp hX hub hS hrb hg hG le_rfl hd rfl rfl
    have hgt : threadTime (timed p L) X g = endT p l 4 := by
      rw [threadTime_of hd]
      simp [Time.time, roleTime, Mm.time, Mma.Site.pipe, Mm.endOff]
    rw [hgt, htl]
    rcases threadTime_cases (p := p) (L := L) (X := X) (g := h) with
      ⟨σ, hσh, htt⟩ | ⟨σ, hσh, hnone, htt⟩ | htt
    · rw [htt]; have := (hSB le_rfl hσh).2.1 rfl; omega
    · rw [htt]; have := (hSB (by omega) hσh).2.1 rfl; omega
    · rw [htt]; omega
  · -- after the deallocation
    have hk2 : k = 2 := by
      have hH := TraceMma.hist hp hX hg _ _ (by omega) hσ hnoG
      have := hH.2.1; simp [TraceMma.opsN] at this; omega
    subst hk2
    have hd := gm_next_exit hσ he
    rw [← hlast] at hd
    have htl := gm_end_tile hp hX hub hS hrb hg hG le_rfl hd rfl rfl
    have hgt : threadTime (timed p L) X g = endT p l 8 := by
      rw [threadTime_of hd]
      simp [Time.time, roleTime, Mm.time, Mma.Site.pipe, Mm.endOff]
    rw [hgt, htl, gm_endT_add p _ 8]
    have h6 := gm_endT_add p (tileMap p L (g / L.block)).isSome 6
    rcases threadTime_cases (p := p) (L := L) (X := X) (g := h) with
      ⟨σ, hσh, htt⟩ | ⟨σ, hσh, hnone, htt⟩ | htt
    · rw [htt]; have := (hSB le_rfl hσh).2.2 rfl; omega
    · rw [htt]; have := (hSB (by omega) hσh).2.2 rfl; omega
    · rw [htt]; omega

/-- **The MMA warp's group lag** from its warp schedule's schedule-free fields. -/
theorem mmaGroupLag' (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (ht : Frame.Tracked (ctl p L) X) (hub : ¬ HasUb X) (hf : Iface.ThreadFacts L X)
    (hq : Protocol.TmemProto L X) {S : TraceSched.CollSched L}
    (hS : TraceScanMma.MmaSched p L S)
    (hrb : ∀ g < L.threads, ∀ k, TraceSched.RecvBefore L X S g k)
    (hR : NextLag.WarpSchedRest p L X (NextLag.RoleGrp L .mma) (mmaC p L)) :
    NextLag.GroupLag p L X (NextLag.RoleGrp L .mma) :=
  mmaGroupLag hp hX ht hub hf hS hrb hR (mma_tc hp hX hf ht hub hq hS hrb)

end
end PTX.Kernels.TmlFa4Fwd.Proof.CollPins

namespace PTX.Kernels.TmlFa4Fwd.Proof.CollPins
open PTX PTX.V5 PTX.V5.Core PTX.V5.Progress PTX.Kernels.TmlFa4Fwd.Proof.Thread
open PTX.Kernels.TmlFa4Fwd.Proof.Time PTX.Kernels.TmlFa4Fwd.Proof.Next
open PTX.Kernels.TmlFa4Fwd.Proof.NextColl PTX.Kernels.TmlFa4Fwd.Proof.NextLag

noncomputable section

variable {p : Params} {L : Launch} {m : Mem0} {X : Execution}

section GroupSoft3

/-! ## The softmax lanes' `tcgen05` time schedule -/

/-- The time offset in its slot of collective `j` of a round of stage `st` (`pl`: a plain
round). -/
@[expose] def gOff (st : Nat) (pl : Bool) (j : Nat) : Nat :=
  if pl then
    if j < 8 then bandS st + 4 + 3 * (j / 2) + j % 2
    else if j < 11 then bandP st + 2 * (j - 8)
    else if j = 11 then bandP st + 8
    else if j = 12 then bandP st + 13
    else bandP st + 16
  else
    if j < 4 then bandS st + 4 + 3 * j
    else if j < 7 then bandP st + (j - 4)
    else if j = 7 then bandP st + 4
    else if j = 8 then bandP st + 8
    else if j = 9 then bandP st + 13
    else bandP st + 16

/-- The stage of softmax warp `w`. -/
@[expose] def stOf (w : Nat) : Nat := if w < 4 then 0 else 1

/-- **The softmax lanes' `tcgen05` schedule**: collective `n` of warp `w` of CTA `c` at its
round's slot, past the last at the end. -/
@[expose] def softSt (p : Params) (L : Launch) (cw : Nat × Nat) (n : Nat) : Nat :=
  if n < softTcN p L cw.1 cw.2 then
    if n < 11 * (nBW p L cw.1 cw.2 + 1) then clk p (n / 11) (gOff (stOf cw.2) false (n % 11))
    else clk p (nBW p L cw.1 cw.2 + 1 + (n - 11 * (nBW p L cw.1 cw.2 + 1)) / 14)
      (gOff (stOf cw.2) true ((n - 11 * (nBW p L cw.1 cw.2 + 1)) % 14))
  else doneBase p + 7 + n

theorem gs3_gOff_lt (st : Nat) (hst : st ≤ 1) (pl : Bool) (j : Nat) : gOff st pl j < 2400 := by
  unfold gOff bandS bandP; split_ifs <;> omega

theorem gs3_gOff_ge (st : Nat) (hst : st ≤ 1) (pl : Bool) (j : Nat) :
    bandS st + 4 ≤ gOff st pl j := by
  unfold gOff bandS bandP; split_ifs <;> omega

theorem gs3_stOf (w : Nat) : stOf w ≤ 1 := by unfold stOf; split <;> omega

theorem gs3_nBW_le {c w : Nat} {t : Iface.Tile} (ht : Thread.tileMap p L c = some t) :
    nBW p L c w ≤ t.n - 1 := by
  simp only [nBW, ht, TraceSoft.biasRounds]; omega

theorem gs3_N {c w : Nat} {t : Iface.Tile} (ht : Thread.tileMap p L c = some t) :
    softTcN p L c w = tbase (nBW p L c w) t.n := by
  simp only [softTcN, ht]

theorem gs3_N0 {c w : Nat} (ht : Thread.tileMap p L c = none) : softTcN p L c w = 0 := by
  simp only [softTcN, ht]

/-- A collective of round `u`. -/
theorem gs3_in {c w u j : Nat} {t : Iface.Tile} (ht : Thread.tileMap p L c = some t)
    (hu : u < t.n) (hj : j < if nBW p L c w < u then 14 else 11) :
    softSt p L (c, w) (tbase (nBW p L c w) u + j) =
      clk p u (gOff (stOf w) (decide (nBW p L c w < u)) j) := by
  have hN := gs3_N (w := w) ht
  have hB := gs3_nBW_le (w := w) ht
  simp only [softSt]
  rw [hN]
  generalize nBW p L c w = nB at hB hj ⊢
  simp only [tbase]
  by_cases hu' : nB < u
  · simp only [hu', ↓reduceIte, decide_true] at hj ⊢
    split_ifs <;> first | omega | (congr 1 <;> first | omega | (congr 1; omega))
  · simp only [hu', ↓reduceIte, decide_false] at hj ⊢
    split_ifs <;> first | omega | (congr 1 <;> first | omega | (congr 1; omega))

/-- The first collective of the round after round `u`. -/
theorem gs3_next {c w u : Nat} {t : Iface.Tile} (ht : Thread.tileMap p L c = some t)
    (hu : u < t.n) :
    clk p (u + 1) (bandS (stOf w) + 4) ≤ softSt p L (c, w) (tbase (nBW p L c w) (u + 1)) := by
  rcases Nat.lt_or_ge (u + 1) t.n with h | h
  · have := gs3_in (w := w) (j := 0) ht h (by split <;> omega)
    rw [Nat.add_zero] at this
    rw [this]
    have := gs3_gOff_ge (stOf w) (gs3_stOf w) (decide (nBW p L c w < u + 1)) 0
    unfold clk at *; omega
  · have hN := gs3_N (w := w) ht
    have hb := Agree.tile_n_le_bmax ht
    have hst := gs3_stOf w
    simp only [softSt]
    rw [show u + 1 = t.n by omega, hN]
    simp only [lt_self_iff_false, ↓reduceIte]
    generalize stOf w = st at hst ⊢
    unfold clk doneBase endBase tailBase clk span bandS; omega

/-- The last collective of round `u`. -/
theorem gs3_last {c w u : Nat} {t : Iface.Tile} (ht : Thread.tileMap p L c = some t)
    (hu : u < t.n) :
    softSt p L (c, w) (tbase (nBW p L c w) (u + 1) - 1) = clk p u (bandP (stOf w) + 16) := by
  have hB := gs3_nBW_le (w := w) ht
  have hj : (if nBW p L c w < u then 14 else 11) - 1 < if nBW p L c w < u then 14 else 11 := by
    split <;> omega
  have h := gs3_in (w := w) ht hu hj
  have he : tbase (nBW p L c w) u + ((if nBW p L c w < u then 14 else 11) - 1) =
      tbase (nBW p L c w) (u + 1) - 1 := by
    unfold tbase; split_ifs <;> omega
  rw [he] at h
  rw [h]
  congr 1
  unfold gOff
  by_cases hu' : nBW p L c w < u <;> simp [hu']

/-- Past the last collective. -/
theorem gs3_past {c w n : Nat} (hn : softTcN p L c w ≤ n) :
    softSt p L (c, w) n = doneBase p + 7 + n := by
  simp [softSt, show ¬ n < softTcN p L c w by omega]

/-- Every collective is in the pipeline. -/
theorem gs3_ge (p : Params) (L : Launch) (cw : Nat × Nat) (n : Nat) :
    pipeBase p ≤ softSt p L cw n := by
  simp only [softSt]
  split_ifs <;> simp only [clk, doneBase, endBase, tailBase] <;> omega

/-- The rounds of a collective. -/
theorem gs3_dec {nB tn n : Nat} (hn : n < tbase nB tn) :
    ∃ u j, u < tn ∧ j < (if nB < u then 14 else 11) ∧ n = tbase nB u + j := by
  simp only [tbase] at hn ⊢
  by_cases h : n < 11 * (nB + 1)
  · refine ⟨n / 11, n % 11, ?_, ?_, ?_⟩
    · split_ifs at hn <;> omega
    · split_ifs <;> omega
    · split_ifs <;> omega
  · refine ⟨nB + 1 + (n - 11 * (nB + 1)) / 14, (n - 11 * (nB + 1)) % 14, ?_, ?_, ?_⟩
    · split_ifs at hn <;> omega
    · split_ifs <;> omega
    · split_ifs <;> omega

theorem gs3_gOff_succ (st : Nat) (hst : st ≤ 1) (pl : Bool) {j : Nat}
    (hj : j + 1 < if pl then 14 else 11) :
    gOff st pl j < gOff st pl (j + 1) := by
  unfold gOff bandS bandP
  cases pl <;> simp only [Bool.false_eq_true, ↓reduceIte] at hj ⊢ <;> split_ifs <;> omega

theorem gs3_tbase_succ (nB u : Nat) :
    tbase nB (u + 1) = tbase nB u + (if nB < u then 14 else 11) := by
  simp only [tbase]; split_ifs <;> omega

/-- A collective's time before the tail. -/
theorem gs3_lt_tail {c w n : Nat} (hn : n < softTcN p L c w) :
    softSt p L (c, w) n < tailBase p := by
  cases ht : Thread.tileMap p L c with
  | none => rw [gs3_N0 ht] at hn; omega
  | some t =>
    have hN := gs3_N (w := w) ht
    have hB := gs3_nBW_le (w := w) ht
    have hb := Agree.tile_n_le_bmax ht
    have hst := gs3_stOf w
    rw [hN] at hn
    obtain ⟨u, j, hu, hj, rfl⟩ := gs3_dec hn
    rw [gs3_in ht hu hj]
    have := gs3_gOff_lt (stOf w) hst (decide (nBW p L c w < u)) j
    simp only [tailBase, clk, span]
    have : 4096 * u + 4096 ≤ 4096 * (bmax p + 1) := by omega
    omega

/-- **The schedule increases.** -/
theorem gs3_mono (p : Params) (L : Launch) (cw : Nat × Nat) (n : Nat) :
    softSt p L cw n < softSt p L cw (n + 1) := by
  obtain ⟨c, w⟩ := cw
  rcases Nat.lt_or_ge n (softTcN p L c w) with h2 | h2
  · cases ht : Thread.tileMap p L c with
    | none => rw [gs3_N0 ht] at h2; omega
    | some t =>
      have hN := gs3_N (w := w) ht
      have hB := gs3_nBW_le (w := w) ht
      have hst := gs3_stOf w
      have h2' := h2
      rw [hN] at h2'
      obtain ⟨u, j, hu, hj, rfl⟩ := gs3_dec h2'
      rw [gs3_in ht hu hj]
      by_cases hj1 : j + 1 < if nBW p L c w < u then 14 else 11
      · rw [Nat.add_assoc, gs3_in ht hu (by simpa using hj1)]
        have := gs3_gOff_succ (stOf w) hst (decide (nBW p L c w < u)) (j := j) (by simpa using hj1)
        simp only [clk]; omega
      · have he : tbase (nBW p L c w) u + j + 1 = tbase (nBW p L c w) (u + 1) := by
          rw [gs3_tbase_succ]; omega
        rw [he]
        have h1 := gs3_next (w := w) ht hu
        have := gs3_gOff_lt (stOf w) hst (decide (nBW p L c w < u)) j
        have := gs3_gOff_ge (stOf w) hst false 0
        simp only [clk, span] at h1 ⊢
        omega
  · rw [gs3_past (p := p) (L := L) h2, gs3_past (p := p) (L := L) (by omega : _ ≤ n + 1)]
    omega

/-! ## The collective count up to the trace's end -/

section Inv
open TraceSoft TraceScan TraceSched
variable {S : CollSched L} {g : Nat}

/-- A softmax lane past the scheduler scan has a tile, up to its trace's end. -/
theorem gs3_tile (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (hub : ¬ HasUb X) (hS : SoftSched p L S) (hrb : ∀ k, RecvBefore L X S g k)
    (hg : g < L.threads) (hr : Role.ofWarp (Thread.warp L g) = .softmax) {k : Nat}
    {d : Softmax.Control.D} (hk : k ≤ (X.tr g).length)
    (hσ : Frame.stateAt (Thread.ctl p L) X g k = some (some (.inr ⟨.softmax, d⟩)))
    (hpost : TraceSoft.Post d.site) : ∃ t, Thread.tileMap p L (g / L.block) = some t := by
  have hF := Agree.smFits hp hX hub hS hg hr k d hk hσ (hrb k)
  obtain ⟨R, bal, hC, -, -⟩ := fits_post hF hpost
  have hc : g / L.block < L.grid := by
    have : g < L.grid * L.block := hg
    exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact this)
  obtain ⟨b, hW, -⟩ := pick_vals hp hc hC.1.1.pre
  exact ⟨_, Thread.tileMap_eq hc hW⟩

/-- **The round facts** up to the trace's end. -/
theorem gs3_rf (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (hub : ¬ HasUb X) (hS : SoftSched p L S) (hrb : ∀ k, RecvBefore L X S g k)
    (hg : g < L.threads) (hr : Role.ofWarp (Thread.warp L g) = .softmax) {k : Nat}
    {d : Softmax.Control.D} (hk : k ≤ (X.tr g).length)
    (hσ : Frame.stateAt (Thread.ctl p L) X g k = some (some (.inr ⟨.softmax, d⟩))) :
    RF (nBOf p L g) (nOf p L g) d.site (ctOf L X g k).C := by
  have hw := soft_warp hr
  have hI := Local.inputWords hp hX
  have hU := Local.usedKWords' hp hX
  have hno : NoUb X g k := fun _ _ _ he => Time.noUb_get hub he
  have hpost : (∃ r, rk d.site = some r) ∨ FinS d.site → TraceSoft.Post d.site := by
    rcases d with ⟨site, v, kk, acc⟩
    rintro (⟨r, h⟩ | h) <;> cases site <;> simp_all [rk, FinS, TraceSoft.Post]
  refine ⟨fun r hrk => ?_, fun hf => ?_⟩
  · obtain ⟨t, hT⟩ := gs3_tile hp hX hub hS hrb hg hr hk hσ (hpost (.inl ⟨r, hrk⟩))
    obtain ⟨u, hC, hu, h1, h2, h3⟩ := round_of hp hX hI hU hS hrb hg hw hT hk hσ hno hrk
    simp only [nBOf, nOf, hT]
    rw [hC]
    exact ⟨by omega, by omega, by simpa using h1, by simpa using h2, by simpa using h3⟩
  · obtain ⟨t, hT⟩ := gs3_tile hp hX hub hS hrb hg hr hk hσ (hpost (.inr hf))
    have := (fin_of hp hX hI hU hS hrb hg hw hT hk hσ hno hf).2.2.1
    simp only [nOf, hT]
    exact this

/-- **The collective count** up to the trace's end. -/
theorem gs3_stinv (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (hub : ¬ HasUb X) (hS : SoftSched p L S) (hrb : ∀ k, RecvBefore L X S g k)
    (hg : g < L.threads) (hr : Role.ofWarp (Thread.warp L g) = .softmax) :
    ∀ k (d : Softmax.Control.D), k ≤ (X.tr g).length →
      Frame.stateAt (Thread.ctl p L) X g k = some (some (.inr ⟨.softmax, d⟩)) →
      ((X.tr g).take k).countP isTcColl =
        tcAt (nBOf p L g) (nOf p L g) d.site d.k (ctOf L X g k).C := by
  have hw := soft_warp hr
  refine Thread.lift (R := Thread.roleCtl p L) (i := .softmax)
    (fun d k => ((X.tr g).take k).countP isTcColl =
      tcAt (nBOf p L g) (nOf p L g) d.site d.k (ctOf L X g k).C) ?_ ?_
  · intro k s e hσ he h1
    have hz := zero_entry hp hX hw hσ he
    have hC : (ctOf L X g (k + 1)).C = 0 := hz.2.1
    rw [hC]
    change _ = tcAt _ _ Softmax.Site.setmax 0 0
    simp only [tcAt, rk, lateS, finB, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
    apply Thread.countP_zero
    intro j hj f hf
    obtain ⟨sj, hsj⟩ := Thread.inl_le (R := Thread.roleCtl p L) hσ (show j ≤ k by omega)
    have hub' := Time.noUb_get hub hf
    rcases start_kinds hp hX hf hub' hsj with ⟨_, _, _, _, _, _, h⟩ | ⟨_, _, _, h⟩ |
      ⟨_, _, h⟩ | h | h <;> obtain ⟨pc, kd⟩ := f <;> simp only at h <;> subst h <;> rfl
  · intro k d e d' hσ hb he hn
    change Softmax.Control.succ p L g d e = some (some d') at hn
    have hk : k < (X.tr g).length := (List.getElem?_eq_some_iff.mp he).1
    have hue := Time.noUb_get hub he
    have hσ' : Frame.stateAt (Thread.ctl p L) X g (k + 1) =
        some (some (.inr ⟨.softmax, d'⟩)) := by
      rw [Thread.step_role (R := Thread.roleCtl p L) hσ he]
      change (Softmax.Control.succ p L g d e).map _ = _
      rw [hn]; rfl
    have hC : (ctOf L X g (k + 1)).C =
        (ctOf L X g k).C + b2n (okPoll (Softmax.bl L g 192) e) := by
      rw [ctOf_succ he]; rfl
    have hev := (ev_at hp hX hg he hue hσ).1
    obtain ⟨t0, ins, o, -, -, -, hf⟩ := Thread.fires hp hX he hue hσ
    have hpc := PTX.Proof.fires_event_pc hf
    have hrf := gs3_rf hp hX hub hS hrb hg hr hk.le hσ
    have hrf' := gs3_rf hp hX hub hS hrb hg hr (show k + 1 ≤ _ by omega) hσ'
    obtain ⟨pc, kd⟩ := e
    rw [hC] at hrf' ⊢
    have h1 := tstep d d' pc kd (ctOf L X g k).C hev hpc hue hn nB_le hrf hrf'
    rw [Thread.countP_succ he, h1, hb]
    rfl

end Inv

/-! ## The round sites' times against the schedule -/

/-- The sites whose event is a warp-collective `tcgen05` event. -/
@[expose] def tcS : Softmax.Site → Bool
  | .sld .. | .sldw _ | .pst .. | .pwst .. => true
  | _ => false

/-- The offset in its slot of a round state of stage `st`. -/
@[expose] def smOff (st : Nat) (d : Softmax.Control.D) : Nat :=
  match Sm.place st d.site with
  | some (b, _, o) => b + o + Sm.subOff d
  | none => 0

/-- The slot shift of a round site: stage 1's closing poll is in the next slot. -/
@[expose] def rSh (st : Nat) : Softmax.Site → Nat
  | .pwend _ => if st = 0 then 0 else 1
  | _ => 0

/-- The schedule facts of a round state: its collective index `j` in the round, its slot shift
`sh` and offset `o`. -/
@[expose] def RoundOk (st : Nat) (pl : Bool) (j sh o : Nat) (tc : Bool) : Prop :=
  j ≤ (if pl then 14 else 11) ∧
  (tc = true → j < (if pl then 14 else 11) ∧ sh = 0 ∧ o = gOff st pl j) ∧
  (tc = false → (sh = 0 ∧ (j < (if pl then 14 else 11) → o < gOff st pl j) ∧ o < 4096) ∨
    (sh = 1 ∧ j = (if pl then 14 else 11) ∧ o < bandS st + 4)) ∧
  ((sh = 0 ∧ (1 ≤ j → gOff st pl (j - 1) < o)) ∨ (sh = 1 ∧ 1 ≤ j))

theorem gs3_sub1 (v : Softmax.Control.V) (k : Fin 4) (acc : List Value) (h : 0 < 4) :
    Sm.subOff ⟨.pst .first ⟨0, h⟩, v, k, acc⟩ = min k.val 1 := rfl

theorem gs3_sub2 (v : Softmax.Control.V) (k : Fin 4) (acc : List Value) (h : 0 < 4) :
    Sm.subOff ⟨.pst .bias ⟨0, h⟩, v, k, acc⟩ = min k.val 1 := rfl

set_option hygiene false in
local macro "gs3_ok" : tactic => `(tactic| (
  simp only [Fin.zero_eta, Fin.mk_zero] at *
  simp only [RoundOk, toff, rSh, smOff, Sm.place, gs3_sub1, gs3_sub2, Sm.subOff, gOff, tcS,
    bandS, bandP,
    Softmax.rdOf, Softmax.Site.delayed, decide_true, decide_false, reduceCtorEq, ↓reduceIte,
    Bool.true_eq_false, Bool.false_eq_true, List.getD_cons_zero, List.getD_cons_succ,
    Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, Nat.reduceAdd, Nat.reduceMul,
    true_and, and_true, false_and, and_false, true_implies, false_implies, implies_true,
    or_false, false_or, and_self, Nat.reduceSub, Nat.reduceDiv, Nat.reduceMod, Nat.reduceLT,
    Nat.reduceEqDiff] <;>
  (try split_ifs) <;> (try dsimp only) <;> omega))

/-- **The schedule facts of every round site.** -/
theorem gs3_site_ok {d : Softmax.Control.D} {r : Softmax.Rd} (hrk : TraceSoft.rk d.site = some r)
    {st : Nat} (hst : st ≤ 1) :
    RoundOk st (decide (r = .plain)) (toff d.site d.k) (rSh st d.site) (smOff st d)
      (tcS d.site) := by
  rcases d with ⟨site, v, k, acc⟩
  have hk := k.isLt
  cases site <;> simp only [TraceSoft.rk, reduceCtorEq, Option.some.injEq] at hrk <;>
    subst hrk
  case sld r c => cases r <;> fin_cases c <;> gs3_ok
  case sldw c => fin_cases c <;> gs3_ok
  case pst r q => cases r <;> fin_cases q <;> gs3_ok
  case pwst r j => cases r <;> fin_cases j <;> gs3_ok
  case bld b c => have := c.isLt; cases b <;> gs3_ok
  all_goals (try (rename_i b; cases b)) <;> gs3_ok

/-- **A round state against the schedule**: at its collective it is the schedule's time, else
before its next collective, and after its previous one. -/
theorem gs3_round {c w u : Nat} {t : Iface.Tile} (ht : Thread.tileMap p L c = some t)
    (hu : u < t.n) {j sh o : Nat} {tc : Bool}
    (hok : RoundOk (stOf w) (decide (nBW p L c w < u)) j sh o tc) :
    (tc = true → clk p (u + sh) o = softSt p L (c, w) (tbase (nBW p L c w) u + j)) ∧
    (tc = false → clk p (u + sh) o < softSt p L (c, w) (tbase (nBW p L c w) u + j)) ∧
    (1 ≤ tbase (nBW p L c w) u + j →
      softSt p L (c, w) (tbase (nBW p L c w) u + j - 1) < clk p (u + sh) o) := by
  have hst := gs3_stOf w
  obtain ⟨hj, htc, hnt, hlow⟩ := hok
  simp only [decide_eq_true_eq] at hj htc hnt hlow
  have hnx := gs3_next (w := w) ht hu
  have hts := gs3_tbase_succ (nBW p L c w) u
  refine ⟨fun h => ?_, fun h => ?_, fun h1 => ?_⟩
  · obtain ⟨hj', rfl, rfl⟩ := htc h
    rw [gs3_in ht hu hj', Nat.add_zero]
  · rcases hnt h with ⟨rfl, hlt, ho⟩ | ⟨rfl, rfl, ho⟩
    · by_cases hj' : j < if nBW p L c w < u then 14 else 11
      · rw [gs3_in ht hu hj']
        have := hlt hj'
        simp only [clk, span, Nat.add_zero] at *; omega
      · have he : tbase (nBW p L c w) u + j = tbase (nBW p L c w) (u + 1) := by omega
        rw [he]
        simp only [clk, span, Nat.add_zero] at hnx ⊢; omega
    · rw [← hts]
      simp only [clk, span] at hnx ⊢; omega
  · rcases Nat.eq_zero_or_pos j with rfl | hjp
    · rcases hlow with ⟨rfl, -⟩ | ⟨-, h⟩
      · have hu1 : 1 ≤ u := by
          rcases Nat.eq_zero_or_pos u with rfl | h
          · simp [tbase] at h1
          · exact h
        have hl := gs3_last (w := w) ht (show u - 1 < t.n by omega)
        rw [show u - 1 + 1 = u by omega] at hl
        rw [Nat.add_zero, hl]
        simp only [clk, span, bandP]; omega
      · omega
    · have hj1 : j - 1 < if nBW p L c w < u then 14 else 11 := by omega
      have he : tbase (nBW p L c w) u + j - 1 = tbase (nBW p L c w) u + (j - 1) := by omega
      rw [he, gs3_in ht hu hj1]
      have hg := gs3_gOff_lt (stOf w) hst (decide (nBW p L c w < u)) (j - 1)
      rcases hlow with ⟨rfl, h⟩ | ⟨rfl, -⟩
      · have := h hjp
        simp only [clk, span, Nat.add_zero] at *; omega
      · simp only [clk, span]; omega

/-! ## Every softmax state against the schedule -/

/-- The S-full polls of a round site past its round's base (the poll at `ws` not yet). -/
@[expose] def sOf : Softmax.Site → Nat
  | .ws _ => 0
  | _ => 1

theorem gs3_led_S {z ldr : Bool} {d : Softmax.Control.D} {c : TraceSoft.Ct} {r : Softmax.Rd}
    (hL : TraceSoft.Led z ldr d c) (hrk : TraceSoft.rk d.site = some r) :
    c.S + 1 = c.C + sOf d.site := by
  rcases d with ⟨site, v, k, acc⟩
  revert hL
  cases site <;> simp only [TraceSoft.rk, reduceCtorEq] at hrk <;>
    simp only [TraceSoft.Led, TraceSoft.Rnd, sOf] <;> intro hL <;>
    first
    | (obtain ⟨u, ⟨h1, h2, -⟩, -⟩ := hL; omega)
    | (obtain ⟨-, u, ⟨h1, h2, -⟩, -⟩ := hL; omega)

theorem gs3_slot {st : Nat} {s : Softmax.Site} {r : Softmax.Rd} (hrk : TraceSoft.rk s = some r)
    {b o : Nat} {past : Bool} (hpl : Sm.place st s = some (b, past, o)) :
    sOf s = rSh st s + (if past then 1 else 0) := by
  cases s <;> simp only [TraceSoft.rk, reduceCtorEq] at hrk <;>
    simp only [Sm.place, Option.some.injEq, Prod.mk.injEq] at hpl <;>
    (try split_ifs at hpl) <;>
    (try simp only [Option.some.injEq, Prod.mk.injEq] at hpl) <;>
    (try obtain ⟨-, rfl, -⟩ := hpl) <;> simp_all [sOf, rSh]

theorem gs3_place_some {st : Nat} {s : Softmax.Site} {r : Softmax.Rd}
    (hrk : TraceSoft.rk s = some r) : ∃ b past o, Sm.place st s = some (b, past, o) := by
  cases s <;> simp only [TraceSoft.rk, reduceCtorEq] at hrk <;> simp only [Sm.place] <;>
    (try split) <;> exact ⟨_, _, _, rfl⟩

theorem gs3_place_none {st : Nat} {s : Softmax.Site} (hrk : TraceSoft.rk s = none)
    (hf : ¬ TraceSoft.FinS s) : Sm.place st s = none := by
  cases s <;> simp_all [TraceSoft.rk, TraceSoft.FinS, Sm.place]

theorem gs3_tcS_none {s : Softmax.Site} (hrk : TraceSoft.rk s = none) : tcS s = false := by
  cases s <;> simp_all [TraceSoft.rk, tcS]

theorem gs3_acq (L : Launch) (g : Nat) :
    Softmax.cls L g (.acquire 80) = okPoll (Softmax.bl L g 80) := by
  funext e
  obtain ⟨pc, kd⟩ := e
  cases kd <;> try rfl

theorem gs3_late (s : Softmax.Site) : Sm.late s = TraceSoft.lateS s := by
  cases s <;> rfl

theorem gs3_outLate (s : Softmax.Site) :
    Time.Out.late (TraceSoft.siteE s) = TraceSoft.lateS s := by
  cases s <;> rfl

theorem gs3_ballots (s : Softmax.Site) : Sm.ballots s ≤ 1 := by
  unfold Sm.ballots; split <;> omega

theorem gs3_passTime_le (b c : Nat) (co : Bool) : passTime b c co ≤ b + 2 * c := by
  unfold passTime; split <;> omega

theorem gs3_pre {s : Softmax.Site} {o : Nat} (h : Sm.pre s = some o) :
    TraceSoft.lateS s = false ∧ o ≤ 3 := by
  cases s <;> simp only [Sm.pre, reduceCtorEq, Option.some.injEq] at h <;> subst h <;>
    simp [TraceSoft.lateS]

theorem gs3_end {s : Softmax.Site} {l : Bool} {o : Nat} (h : Sm.endOff s = some (l, o)) :
    l = TraceSoft.lateS s ∧ o ≤ 6 := by
  cases s <;> simp only [Sm.endOff, reduceCtorEq, Option.some.injEq, Prod.mk.injEq] at h <;>
    obtain ⟨rfl, rfl⟩ := h <;> simp [TraceSoft.lateS]

section Tab
open TraceSoft TraceScan TraceSched
variable {S : CollSched L} {g : Nat}

/-- **A softmax state against the schedule**: at a collective site it is the schedule's time at
its count, elsewhere before it, and after the previous collective. -/
theorem gs3_tab (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (hub : ¬ HasUb X) (hS : SoftSched p L S) (hrb : ∀ k, RecvBefore L X S g k)
    (hg : g < L.threads) (hr : Role.ofWarp (Thread.warp L g) = .softmax) {k : Nat}
    {d : Softmax.Control.D} (hk : k ≤ (X.tr g).length)
    (hσ : Frame.stateAt (Thread.ctl p L) X g k = some (some (.inr ⟨.softmax, d⟩))) :
    (tcS d.site = true → Sm.time p L g d (cnt X g k) =
      softSt p L (wkey L g) (((X.tr g).take k).countP isTcColl)) ∧
    (tcS d.site = false → Sm.time p L g d (cnt X g k) <
      softSt p L (wkey L g) (((X.tr g).take k).countP isTcColl)) ∧
    (1 ≤ ((X.tr g).take k).countP isTcColl →
      softSt p L (wkey L g) (((X.tr g).take k).countP isTcColl - 1) <
        Sm.time p L g d (cnt X g k)) := by
  have hw := soft_warp hr
  have hc := gs3_stinv hp hX hub hS hrb hg hr k d hk hσ
  have hno : NoUb X g k := fun _ _ _ he => Time.noUb_get hub he
  have hL := led hp hX hg hw hk hσ hno
  have hRF := gs3_rf hp hX hub hS hrb hg hr hk hσ
  have hkey : wkey L g = (Iface.cta L g, Thread.warp L g) := rfl
  have hnB := nBW_eq hp g
  have hN := softTcN_eq hp g
  have hst : Sm.stage L g = stOf (Thread.warp L g) := rfl
  have hSc : cnt X g k (Softmax.cls L g (.acquire 80)) = (ctOf L X g k).S := by
    simp only [cnt, gs3_acq, ctOf, ctL]
  have hst1 := gs3_stOf (Thread.warp L g)
  rw [hkey, hc]
  cases hrk : rk d.site with
  | some r =>
    obtain ⟨h1, h2, -, -, h5⟩ := hRF.1 r hrk
    obtain ⟨t, ht⟩ : ∃ t, Thread.tileMap p L (Iface.cta L g) = some t := by
      cases h : Thread.tileMap p L (g / L.block) with
      | none => simp [nOf, h] at h2
      | some t => exact ⟨t, h⟩
    have hn : nOf p L g = t.n := by
      have : Thread.tileMap p L (g / L.block) = some t := ht
      simp [nOf, this]
    have hb := Agree.tile_n_le_bmax ht
    have hu : (ctOf L X g k).C - 1 < t.n := by omega
    have hok := gs3_site_ok hrk hst1
    have hpl : decide (r = .plain) =
        decide (nBW p L (Iface.cta L g) (Thread.warp L g) < (ctOf L X g k).C - 1) := by
      rw [hnB]; exact decide_eq_decide.mpr h5
    rw [hpl] at hok
    have hR := gs3_round ht hu hok
    have htc : tcAt (nBOf p L g) (nOf p L g) d.site d.k (ctOf L X g k).C =
        tbase (nBW p L (Iface.cta L g) (Thread.warp L g)) ((ctOf L X g k).C - 1) +
          toff d.site d.k := by
      simp only [tcAt, hrk, hnB]
    obtain ⟨b, past, o, hpl'⟩ := gs3_place_some (st := stOf (Thread.warp L g)) hrk
    have hslot := gs3_slot hrk hpl'
    have hS1 := gs3_led_S hL hrk
    have hT : Sm.time p L g d (cnt X g k) = clk p ((ctOf L X g k).C - 1 +
        rSh (stOf (Thread.warp L g)) d.site) (smOff (stOf (Thread.warp L g)) d) := by
      simp only [Sm.time, hst, hpl', smOff, hSc]
      congr 1
      simp only [slotOf]
      have : rSh (stOf (Thread.warp L g)) d.site ≤ 1 := by
        unfold rSh; split <;> (try split) <;> omega
      split <;> simp_all <;> omega
    rw [htc, hT]
    exact hR
  | none =>
    have htcS := gs3_tcS_none hrk
    simp only [htcS, Bool.false_eq_true, false_implies, true_implies, true_and]
    have hF := Agree.smFits hp hX hub hS hg hr k d hk hσ (hrb k)
    have hle := Agree.fits_le hp hF
    have hns : cnt X g k Execution.isShfl = shc X g k := rfl
    have hbal := gs3_ballots d.site
    -- the tile when the count is positive
    have htile : ∀ x, 1 ≤ tcAt (nBOf p L g) (nOf p L g) d.site d.k x →
        ∃ t, Thread.tileMap p L (Iface.cta L g) = some t := by
      intro x hx
      cases h : Thread.tileMap p L (g / L.block) with
      | none =>
        have h0 : nOf p L g = 0 := by simp [nOf, h]
        have h0' : nBOf p L g = 0 := by simp [nBOf, h]
        simp [tcAt, hrk, h0, h0', tbase] at hx
      | some t => exact ⟨t, h⟩
    by_cases hfin : FinS d.site
    · -- the final statistics: after the last collective
      have hpost : finB d.site = true := by
        rcases d with ⟨site, v, kk, acc⟩
        cases site <;> simp_all [FinS, finB]
      have htc : tcAt (nBOf p L g) (nOf p L g) d.site d.k (ctOf L X g k).C =
          tbase (nBOf p L g) (nOf p L g) := by
        simp [tcAt, hrk, hpost]
      rw [htc, ← hN]
      have hC := hRF.2 hfin
      obtain ⟨t, ht⟩ := htile _ (by
        rw [htc]
        have : 1 ≤ nOf p L g := by
          obtain ⟨t, ht⟩ := gs3_tile hp hX hub hS hrb hg hr hk hσ (by
            rcases d with ⟨site, v, kk, acc⟩
            cases site <;> simp_all [FinS, TraceSoft.Post])
          have := Agree.tile_n_pos hp ht
          simp [nOf, ht]; omega
        unfold tbase; split <;> omega)
      have hn : nOf p L g = t.n := by
        have : Thread.tileMap p L (g / L.block) = some t := ht
        simp [nOf, this]
      have hb := Agree.tile_n_le_bmax ht
      have htn := Agree.tile_n_pos hp ht
      -- the S-full polls
      have hSn : (ctOf L X g k).S = t.n := by
        rcases d with ⟨site, v, kk, acc⟩
        cases site <;> simp only [FinS] at hfin <;> simp only [Led, Fin'] at hL <;>
          obtain ⟨n', -, h1, h2, -⟩ := hL <;> omega
      have hlast := gs3_last (w := Thread.warp L g) ht (show t.n - 1 < t.n by omega)
      rw [show t.n - 1 + 1 = t.n by omega] at hlast
      have hNt := gs3_N (w := Thread.warp L g) ht
      have hT : clk p (t.n - 1) (bandP (stOf (Thread.warp L g)) + 16) <
            Sm.time p L g d (cnt X g k) ∧ Sm.time p L g d (cnt X g k) < tailBase p := by
        rcases d with ⟨site, v, kk, acc⟩
        have hj : ∀ j : Fin 2, j.val < 2 := fun j => j.isLt
        by_cases h4 : Thread.warp L g < 4 <;>
          cases site <;> simp only [FinS] at hfin <;>
          simp only [Sm.time, hst, stOf, h4, ↓reduceIte, Sm.place, hSc, hSn, Sm.subOff,
            slotOf, tailBase, clk, span, bandP, bandS, reduceCtorEq, one_ne_zero] <;>
          (try (rename_i j; have := hj j)) <;> omega
      refine ⟨?_, fun _ => ?_⟩
      · rw [gs3_past (le_refl _)]
        simp only [doneBase, endBase] at *; omega
      · rw [hNt, show nBW p L (Iface.cta L g) (Thread.warp L g) = _ from rfl, hlast]
        exact hT.1
    · have hpn : Sm.place (Sm.stage L g) d.site = none := gs3_place_none hrk hfin
      have hfb : finB d.site = false := by
        rcases d with ⟨site, v, kk, acc⟩
        cases site <;> simp_all [FinS, finB]
      cases hlt : lateS d.site
      · -- before the rounds: no collective yet, before the pipeline
        have htc : tcAt (nBOf p L g) (nOf p L g) d.site d.k (ctOf L X g k).C = 0 := by
          simp [tcAt, hrk, hlt, hfb]
        rw [htc]
        have hge := gs3_ge p L (Iface.cta L g, Thread.warp L g) 0
        have hT : Sm.time p L g d (cnt X g k) < pipeBase p := by
          simp only [Sm.time, hpn]
          split
          · rename_i o hpr
            have := (gs3_pre hpr).2
            simp only [pipeBase]; omega
          · split
            · rename_i l o hend
              obtain ⟨rfl, ho⟩ := gs3_end hend
              rw [hlt]
              simp only [endT, Bool.false_eq_true, ↓reduceIte, pipeBase]; omega
            · have he := Agree.fits_early hp hF (by
                show Time.Out.late (siteE d.site) = false
                rw [gs3_outLate, hlt])
              rw [gs3_late, hlt]
              have := gs3_passTime_le scanBase (cnt X g k Execution.isShfl + Sm.ballots d.site)
                (Sm.coll d.site)
              simp only [Bool.false_eq_true, ↓reduceIte, pipeBase, primeBase, cmax,
                scanBase] at this ⊢
              split_ifs <;> omega
        refine ⟨by omega, fun h => by omega⟩
      · -- after the rounds: past the last collective
        have htc : tcAt (nBOf p L g) (nOf p L g) d.site d.k (ctOf L X g k).C =
            tbase (nBOf p L g) (nOf p L g) := by
          simp [tcAt, hrk, hlt]
        rw [htc, ← hN]
        have hT : endBase p - 1 ≤ Sm.time p L g d (cnt X g k) ∧
            Sm.time p L g d (cnt X g k) ≤ doneBase p + 6 := by
          simp only [Sm.time, hpn]
          split
          · rename_i o hpr
            rw [(gs3_pre hpr).1] at hlt; cases hlt
          · split
            · rename_i l o hend
              obtain ⟨rfl, ho⟩ := gs3_end hend
              rw [hlt]
              simp only [endT, ↓reduceIte, doneBase]; omega
            · rw [gs3_late, hlt]
              have h1 := gs3_passTime_le (endBase p)
                (cnt X g k Execution.isShfl + Sm.ballots d.site) (Sm.coll d.site)
              have h2 := passTime_ge (endBase p)
                (cnt X g k Execution.isShfl + Sm.ballots d.site) (Sm.coll d.site)
              have hs : d.site ≠ .setmax ∧ d.site ≠ .bar1 := by
                constructor <;> intro h <;> rw [h] at hlt <;> cases hlt
              simp only [hs.1, hs.2, ↓reduceIte]
              simp only [doneBase, cmax] at h1 ⊢
              omega
        refine ⟨?_, fun h1 => ?_⟩
        · rw [gs3_past (le_refl _)]; omega
        · have := gs3_lt_tail (p := p) (L := L) (c := Iface.cta L g) (w := Thread.warp L g)
            (n := softTcN p L (Iface.cta L g) (Thread.warp L g) - 1) (by omega)
          simp only [endBase, span] at hT
          omega

end Tab

/-! ## The collective schedule and the blocked lag -/

/-- A softmax state's event is a warp-collective `tcgen05` event exactly at a collective site. -/
theorem gs3_ev_tc {p : Params} {L : Launch} {g : Nat} {d : Softmax.Control.D} {e : Event}
    (hev : Softmax.Control.Ev p L g d e) (hub : ∀ f, e.kind ≠ .ub f) :
    isTcColl e = tcS d.site := by
  obtain ⟨pc, kd⟩ := e
  simp only at hub
  cases h : tcS d.site
  · by_contra hne
    have htc : isTcColl ⟨pc, kd⟩ = true := by simpa using hne
    obtain ⟨a, rfl⟩ := isTcColl_kind htc
    rcases d with ⟨site, v, kk, acc⟩
    cases site <;> simp only [tcS, reduceCtorEq] at h <;>
      simp [Softmax.Control.Ev, Softmax.rdOrUb] at hev
  · rcases d with ⟨site, v, kk, acc⟩
    cases site <;> simp only [tcS, Bool.false_eq_true] at h <;>
      simp only [Softmax.Control.Ev, Softmax.tcLdOrUb] at hev
    case sld r c =>
      rcases hev with ⟨a, vals, sh, rfl⟩ | ⟨f, rfl⟩
      · rfl
      · exact absurd rfl (hub f)
    case sldw c =>
      split at hev
      · rcases hev with rfl | ⟨f, rfl⟩
        · rfl
        · exact absurd rfl (hub f)
      · rcases hev with ⟨a, vals, sh, rfl⟩ | ⟨f, rfl⟩
        · rfl
        · exact absurd rfl (hub f)
    case pst r q =>
      split at hev
      · rw [hev]; rfl
      · rcases hev with ⟨a, vals, sh, rfl⟩ | ⟨f, rfl⟩
        · rfl
        · exact absurd rfl (hub f)
    case pwst r j =>
      rcases hev with rfl | ⟨f, rfl⟩
      · rfl
      · exact absurd rfl (hub f)

section Sched
open TraceSoft TraceScan TraceSched
variable {S : CollSched L}

/-- The ghost-counted state of a softmax lane, and its time. -/
private theorem gs3_tm {g k : Nat} {d : ((timed p L).code g).D}
    (h : Frame.stateAt (timed p L).code X g k = some (some d)) :
    ∃ σ, Frame.stateAt (Thread.ctl p L) X g k = some (some σ) ∧ d = (σ, cnt X g k) := by
  change Frame.stateAt (tm p L) X g k = _ at h
  rw [stateAt_tm] at h
  rcases hσ : Frame.stateAt (Thread.ctl p L) X g k with _ | _ | σ
  · rw [hσ] at h; simp at h
  · rw [hσ] at h; cases h
  · rw [hσ] at h
    exact ⟨σ, rfl, (Option.some.inj (Option.some.inj h)).symm⟩

/-- **The softmax lanes' state table against the schedule** (any state). -/
theorem gs3_state (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (hub : ¬ HasUb X) (hS : SoftSched p L S)
    (hrb : ∀ g < L.threads, ∀ k, RecvBefore L X S g k) {g k : Nat} (hg : g < L.threads)
    (hG : RoleGrp L .softmax g) {σ : (Thread.ctl p L g).D} (hk : k ≤ (X.tr g).length)
    (hσ : Frame.stateAt (Thread.ctl p L) X g k = some (some σ)) :
    ∃ tc : Bool, (∀ e, X.get (g, k) = some e → isTcColl e = tc) ∧
      (tc = true → time p L g (σ, cnt X g k) =
        softSt p L (wkey L g) (((X.tr g).take k).countP isTcColl)) ∧
      (tc = false → time p L g (σ, cnt X g k) <
        softSt p L (wkey L g) (((X.tr g).take k).countP isTcColl)) ∧
      (1 ≤ ((X.tr g).take k).countP isTcColl →
        softSt p L (wkey L g) (((X.tr g).take k).countP isTcColl - 1) <
          time p L g (σ, cnt X g k)) := by
  rcases σ with s | ⟨i, d⟩
  · refine ⟨false, fun e he => ?_, nofun, fun _ => ?_, fun h1 => ?_⟩
    · have hue := Time.noUb_get hub he
      rcases start_kinds hp hX he hue hσ with ⟨_, _, _, _, _, _, h⟩ | ⟨_, _, _, h⟩ |
        ⟨_, _, h⟩ | h | h <;> obtain ⟨pc, kd⟩ := e <;> simp only at h <;> subst h <;> rfl
    · have := startTime_le hσ
      have := gs3_ge p L (wkey L g) (((X.tr g).take k).countP isTcColl)
      simp only [time, pipeBase, primeBase, scanBase] at *; omega
    · exfalso
      have h0 : ((X.tr g).take k).countP isTcColl = 0 := by
        apply Thread.countP_zero
        intro j hj f hf
        obtain ⟨sj, hsj⟩ := Thread.inl_le (R := Thread.roleCtl p L) hσ hj.le
        rcases start_kinds hp hX hf (Time.noUb_get hub hf) hsj with
          ⟨_, _, _, _, _, _, h⟩ | ⟨_, _, _, h⟩ | ⟨_, _, h⟩ | h | h <;> obtain ⟨pc, kd⟩ := f <;>
          simp only at h <;> subst h <;> rfl
      omega
  · have hi := no_stub hp hX hg hσ
    rw [hG] at hi
    subst hi
    have hT := gs3_tab hp hX hub hS (hrb g hg) hg hG hk hσ
    refine ⟨tcS d.site, fun e he => ?_, hT.1, hT.2.1, hT.2.2⟩
    exact gs3_ev_tc (ev_at hp hX hg he (Time.noUb_get hub he) hσ).1 (Time.noUb_get hub he)

/-- **The softmax lanes' `tcgen05` collective schedule.** -/
theorem softTcSched (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (hub : ¬ HasUb X) (hS : SoftSched p L S)
    (hrb : ∀ g < L.threads, ∀ k, RecvBefore L X S g k) :
    CollSched (timed p L) X isTcColl (wkey L) (RoleGrp L .softmax) (softSt p L) where
  atEv := by
    intro g k d e hg hG h he hc
    obtain ⟨σ, hσ, rfl⟩ := gs3_tm h
    have hk : k ≤ (X.tr g).length := (List.getElem?_eq_some_iff.mp he).1.le
    obtain ⟨tc, htc, h1, -, -⟩ := gs3_state hp hX hub hS hrb hg hG hk hσ
    rw [htc e he] at hc
    exact h1 hc
  nonEv := by
    intro g k d e hg hG h he hc
    obtain ⟨σ, hσ, rfl⟩ := gs3_tm h
    have hk : k ≤ (X.tr g).length := (List.getElem?_eq_some_iff.mp he).1.le
    obtain ⟨tc, htc, -, h2, -⟩ := gs3_state hp hX hub hS hrb hg hG hk hσ
    rw [htc e he] at hc
    exact h2 hc
  endLe := by
    intro g d hg hG h
    obtain ⟨σ, hσ, rfl⟩ := gs3_tm h
    obtain ⟨tc, -, h1, h2, -⟩ := gs3_state hp hX hub hS hrb hg hG le_rfl hσ
    rw [List.take_length] at h1 h2
    cases tc
    · exact (h2 rfl).le
    · exact (h1 rfl).le
  mono := gs3_mono p L

/-- **The softmax lanes' blocked `tcgen05` collectives** (`GroupLag.tc`): a lane of the warp
short of a blocked lane's collective is behind it. -/
theorem softTcLag (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (ht : Frame.Tracked (Thread.ctl p L) X) (hub : ¬ HasUb X) (hS : SoftSched p L S)
    (hrb : ∀ g < L.threads, ∀ k, RecvBefore L X S g k) :
    BlockedLag p L X (RoleGrp L .softmax) isTcColl (TcW X) := by
  have hs := softTcSched hp hX hub hS hrb
  have hR := tcRole_soft hp hX ht hS hrb
  intro g h hg hG _ _ hW hw hc
  obtain ⟨k0, ⟨e, he, hce⟩, -⟩ := hW
  have hlen : 0 < (X.tr g).length := by
    have := (List.getElem?_eq_some_iff.mp
      (show (X.tr g)[(X.tr g).length - 1]? = some e from he)).1
    omega
  have hue := Time.noUb_get hub he
  obtain ⟨σ, hσ⟩ := followed hp hX ht he hue
  refine lag_blocked roleGrp_closed hs hG hw hlen ⟨e, he, hce⟩ ?_ ⟨_, stateAt_tm_some hσ⟩ ?_ hc
    hX
  · intro d hd
    obtain ⟨σ', hσ', rfl⟩ := gs3_tm hd
    rw [hσ] at hσ'
    obtain rfl := Option.some.inj (Option.some.inj hσ')
    obtain ⟨tc, htc, h1, -, -⟩ :=
      gs3_state hp hX hub hS hrb hg hG (by omega) hσ
    have htrue := (htc e he).symm.trans hce
    have hT := h1 htrue
    change time p L g (σ, cnt X g ((X.tr g).length - 1)) < _
    have hsucc : ((X.tr g).take ((X.tr g).length - 1 + 1)).countP isTcColl =
        ((X.tr g).take ((X.tr g).length - 1)).countP isTcColl + 1 := by
      rw [Thread.countP_succ he, hce]; rfl
    rw [show (X.tr g).length - 1 + 1 = (X.tr g).length by omega] at hsucc
    rcases hσn : Frame.stateAt (Thread.ctl p L) X g (X.tr g).length with _ | _ | σn
    · rw [threadTime_stop hσ hσn]
      omega
    · exact absurd hσn (ht g _ hg)
    · rw [threadTime_of hσn]
      obtain ⟨tc', -, -, -, h3⟩ := gs3_state hp hX hub hS hrb hg hG le_rfl hσn
      have := h3 (by rw [List.take_length] at hsucc ⊢; omega)
      rw [List.take_length] at this hsucc
      rw [hsucc, Nat.add_sub_cancel] at this
      omega
  · intro j pc hx
    obtain ⟨pc0, kd⟩ := e
    obtain ⟨a, rfl⟩ := isTcColl_kind hce
    have h1 := (hR.1 hg hG he hce).2
    have h2 := hR.2 hw.1.2.1 (roleGrp_closed hw hG) hx
    have hc' : Iface.cta L g = Iface.cta L h := hw.1.2.2
    have hw' : Thread.warp L g = Thread.warp L h := hw.2
    rw [hc', hw'] at h1
    omega

end Sched

end GroupSoft3

end
end PTX.Kernels.TmlFa4Fwd.Proof.CollPins

namespace PTX.Kernels.TmlFa4Fwd.Proof.CollPins
open PTX PTX.V5 PTX.V5.Core PTX.V5.Progress PTX.Kernels.TmlFa4Fwd.Proof.Thread
open PTX.Kernels.TmlFa4Fwd.Proof.Time PTX.Kernels.TmlFa4Fwd.Proof.NextLag
open PTX.Kernels.TmlFa4Fwd.Proof.TraceSched
open PTX.Kernels.TmlFa4Fwd.Proof.TraceScan PTX.Kernels.TmlFa4Fwd.Proof.TraceScan.Corr

noncomputable section

variable {p : Params} {L : Launch} {m : Mem0} {X : Execution}

section WarpCorr

/-! ## The correction warps' warp schedule -/

/-- The rescale rounds of CTA `c`, bounded by the slots. -/
@[expose] def wcR (p : Params) (L : Launch) (c : Nat) : Nat := min (nRc p L c) (bmax p - 1)

/-- **The correction warps' warp schedule** (key `(cta, warp)`): the startup's shuffles, the
first pass from `scanBase`, with a tile the rescale ballots in their stage bands, then the second
pass from `endBase` (its ballots counted apart, as `Cr.time`); past the collectives, after the
end. -/
@[expose] def corrS (p : Params) (L : Launch) (key : Nat × Nat) (n : Nat) : Nat :=
  let c := key.1
  let P := TraceScan.passLen p c false
  let V := 2 * wcR p L c
  if n < 3 then NextLag.startS n
  else if n < 3 + P then scanBase + 2 * n
  else if TraceScan.picks p c = true ∧ n < 3 + P + V then
    clk p (1 + (n - 3 - P) / 2) (bandC ((n - 3 - P) % 2) + 4)
  else if TraceScan.picks p c = true ∧ n < 3 + P + V + TraceScan.passLen p c true then
    endBase p + 2 * (n - V - 1)
  else doneBase p + 16 + 2 * n

/-- The correction lanes' collective sites: the startup's shuffles, the scan's shuffles and
ballots, and the rescale ballots. -/
@[expose] def corrC (p : Params) (L : Launch) (g : Nat) : (ctl p L g).D → Bool
  | .inl s => match s.site with | .sh _ => true | _ => false
  | .inr ⟨.correction, d⟩ => cshfl d.site || cvt d.site
  | .inr _ => false

theorem wcR_le (p : Params) (L : Launch) (c : Nat) : wcR p L c + 1 ≤ bmax p := by
  have : 1 ≤ bmax p := by unfold bmax; omega
  unfold wcR; omega

theorem corrS_mono (hp : Pre p L m) (c : Nat × Nat) (n : Nat) :
    corrS p L c n < corrS p L c (n + 1) := by
  have hP := gm_passLen_le hp c.1 false
  have hP7 := gm_passLen_ge (p := p) c.1 false
  have hPl := gm_passLen_le hp c.1 true
  have hR := wcR_le p L c.1
  have htl : tailBase p + span = endBase p := rfl
  have hdn : endBase p + 4 * cmax p + 8 = doneBase p := rfl
  have hpb : scanBase + 2 * (7 * p.batch + 15) < pipeBase p := by
    unfold pipeBase primeBase cmax; omega
  have hrt : ∀ s o, s ≤ bmax p → o < span → clk p s o < tailBase p := fun s o hs ho => by
    unfold tailBase; exact clk_lt_of_slot (by omega) ho
  have hcp : ∀ s o, pipeBase p ≤ clk p s o := fun s o => by unfold clk; omega
  unfold corrS
  dsimp only
  generalize hPd : TraceScan.passLen p c.1 false = P at *
  generalize hPld : TraceScan.passLen p c.1 true = Pl at *
  generalize hN : wcR p L c.1 = R at *
  by_cases h3 : n + 1 < 3
  · simp only [h3, show n < 3 by omega, ↓reduceIte]
    have : n < 2 := by omega
    interval_cases n <;> decide
  by_cases h3' : n + 1 = 3
  · obtain rfl : n = 2 := by omega
    have hP0 : 2 + 1 < 3 + P := by omega
    simp only [show (2 : Nat) < 3 from by decide, show ¬ (2 + 1 < 3) from by decide, hP0,
      ↓reduceIte]
    simp [NextLag.startS, scanBase]
  simp only [h3, show ¬ n < 3 by omega, ↓reduceIte]
  have hc : cmax p = 7 * (p.batch + 3) + 6 := rfl
  by_cases ha : n + 1 < 3 + P
  · simp only [ha, show n < 3 + P by omega, ↓reduceIte]; omega
  simp only [ha, ↓reduceIte]
  by_cases hpk : TraceScan.picks p c.1 = true
  · simp only [hpk, true_and]
    by_cases hb : n + 1 < 3 + P + 2 * R
    · simp only [hb, ↓reduceIte]
      by_cases ha' : n < 3 + P
      · simp only [ha', ↓reduceIte]
        have := hcp (1 + (n + 1 - 3 - P) / 2) (bandC ((n + 1 - 3 - P) % 2) + 4)
        omega
      · simp only [ha', show n < 3 + P + 2 * R by omega, ↓reduceIte]
        by_cases hev : (n - 3 - P) % 2 = 0
        · have e1 : (n + 1 - 3 - P) / 2 = (n - 3 - P) / 2 := by omega
          have e2 : (n + 1 - 3 - P) % 2 = 1 := by omega
          rw [e1, e2, hev]
          exact clk_lt_of_off (by simp only [bandC]; omega)
        · have e1 : (n + 1 - 3 - P) / 2 = (n - 3 - P) / 2 + 1 := by omega
          rw [e1]
          have : (n - 3 - P) % 2 < 2 := Nat.mod_lt _ (by omega)
          exact clk_lt_of_slot (by omega) (by simp only [bandC, span]; omega)
    · simp only [hb, ↓reduceIte]
      have hlate : ∀ x, x < span → n - 3 - P < 2 * R →
          clk p (1 + (n - 3 - P) / 2) x < endBase p := fun x hx h => by
        have := hrt (1 + (n - 3 - P) / 2) x (by omega) hx
        omega
      by_cases ha' : n < 3 + P
      · simp only [ha', ↓reduceIte]
        unfold endBase tailBase clk at *
        split_ifs <;> omega
      · by_cases hb' : n < 3 + P + 2 * R
        · simp only [ha', hb', ↓reduceIte]
          have h2 : (n - 3 - P) % 2 < 2 := Nat.mod_lt _ (by omega)
          have := hlate (bandC ((n - 3 - P) % 2) + 4) (by simp only [bandC, span]; omega)
            (by omega)
          split_ifs <;> omega
        · simp only [ha', hb', ↓reduceIte]
          split_ifs <;> omega
  · rw [Bool.not_eq_true] at hpk
    simp only [hpk, Bool.false_eq_true, false_and, ↓reduceIte]
    split_ifs <;> unfold endBase tailBase clk doneBase at * <;> omega

theorem corrS_pos (p : Params) (L : Launch) (c : Nat × Nat) (n : Nat) : 0 < corrS p L c n := by
  have h2 : 0 < pipeBase p := by unfold pipeBase primeBase scanBase; omega
  have h3 : 0 < endBase p := by unfold endBase span; omega
  unfold corrS
  dsimp only
  split_ifs with h
  · have : n < 3 := h
    interval_cases n <;> decide
  all_goals (try unfold clk); all_goals omega

/-- **`WarpSched.ev` of the correction warps**: an event is a warp collective exactly at a
collective site. -/
theorem wc_ev (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (ht : Frame.Tracked (ctl p L) X) (hub : ¬ HasUb X) {g k : Nat} (hg : g < L.threads)
    (hw : RoleGrp L .correction g) {σ : (ctl p L g).D} {e : Event}
    (hσ : Frame.stateAt (ctl p L) X g k = some (some σ)) (he : X.get (g, k) = some e) :
    isWarpColl e = corrC p L g σ := by
  have hnu := Time.noUb_get hub he
  have hok := corr_okEv hp hX ht hub hg hw he
  rcases σ with s | ⟨i, d⟩
  · obtain ⟨pc, kd⟩ := e
    have hE := start_ev hp hX he hnu hσ
    have hx := inl_exit (R := roleCtl p L) hσ
    have hei := no_ei hp hX hg (by have := ofWarp_corr hp hw; omega) hσ
    obtain ⟨site, x1, x2, x3⟩ := s
    cases site with
    | sh j =>
      rcases j with ⟨_ | _ | _ | j, hj⟩ <;>
        first | (obtain ⟨r, ok, h⟩ := hE; simp only at h; subst h; rfl) | omega
    | elect j => cases hei
    | init n => cases hei
    | fence => have h : kd = .fenceMbarInit := hE; subst h; rfl
    | bar => have h : kd = .bar 0 none .sync := hE; subst h; rfl
    | enter r => simp [exit] at hx
  · have hi := no_stub hp hX hg hσ
    rw [hw] at hi
    subst hi
    obtain ⟨t, ins, o, hat, hin, hc, hf⟩ := fires hp hX he hnu hσ
    have hev := Correction.Control.shape hp hat hin hc hf hnu
    obtain ⟨h1, h2, -⟩ := cev_counts hev hnu
    simp only [corrC]
    rw [wc_ok hok]
    have e1 : Execution.isShfl e = cshfl d.site := by
      simp only [TraceScan.sh] at h1
      revert h1; generalize Execution.isShfl e = a; generalize cshfl d.site = b
      cases a <;> cases b <;> simp
    have e2 : TraceScan.isVoteE e = cvt d.site := by
      simp only [TraceScan.vt] at h2
      revert h2; generalize TraceScan.isVoteE e = a; generalize cvt d.site = b
      cases a <;> cases b <;> simp
    rw [e1, e2]

/-! ### The schedule's regions -/

section Regions
variable (key : Nat × Nat)

theorem wc_S_first {n : Nat} (h3 : 3 ≤ n) (h : n < 3 + TraceScan.passLen p key.1 false) :
    corrS p L key n = scanBase + 2 * n := by
  simp [corrS, show ¬ n < 3 by omega, h]

theorem wc_S_ge (hp : Pre p L m) {n : Nat} (h3 : 3 ≤ n) (hn : n ≤ 7 * p.batch + 15) :
    scanBase + 2 * n ≤ corrS p L key n := by
  have hpb : scanBase + 2 * (7 * p.batch + 15) < pipeBase p := by
    unfold pipeBase primeBase cmax; omega
  have hcp : ∀ s o, pipeBase p ≤ clk p s o := fun s o => by unfold clk; omega
  have he : pipeBase p ≤ endBase p := by unfold endBase tailBase clk; omega
  have hd : endBase p ≤ doneBase p := by unfold doneBase; omega
  have := hcp (1 + (n - 3 - TraceScan.passLen p key.1 false) / 2)
    (bandC ((n - 3 - TraceScan.passLen p key.1 false) % 2) + 4)
  have _ := hp
  unfold corrS
  dsimp only
  split_ifs <;> omega

theorem wc_S_rvote {i : Nat} (hpk : TraceScan.picks p key.1 = true) (hi : i < 2 * wcR p L key.1) :
    corrS p L key (3 + TraceScan.passLen p key.1 false + i) =
      clk p (1 + i / 2) (bandC (i % 2) + 4) := by
  simp [corrS, hpk, hi, show ¬ 3 + TraceScan.passLen p key.1 false + i < 3 by omega,
    show 3 + TraceScan.passLen p key.1 false + i - 3 - TraceScan.passLen p key.1 false = i by
      omega]

theorem wc_S_late {n : Nat} (hpk : TraceScan.picks p key.1 = true)
    (h1 : 3 + TraceScan.passLen p key.1 false + 2 * wcR p L key.1 ≤ n)
    (h2 : n < 3 + TraceScan.passLen p key.1 false + 2 * wcR p L key.1 +
      TraceScan.passLen p key.1 true) :
    corrS p L key n = endBase p + 2 * (n - 2 * wcR p L key.1 - 1) := by
  simp [corrS, hpk, show ¬ n < 3 by omega, show ¬ n < 3 + TraceScan.passLen p key.1 false by
    omega, show ¬ n < 3 + TraceScan.passLen p key.1 false + 2 * wcR p L key.1 by omega, h2]

theorem wc_S_done {n : Nat} (h0 : 3 + TraceScan.passLen p key.1 false ≤ n)
    (h : TraceScan.picks p key.1 = true → 3 + TraceScan.passLen p key.1 false +
      2 * wcR p L key.1 + TraceScan.passLen p key.1 true ≤ n) :
    corrS p L key n = doneBase p + 16 + 2 * n := by
  unfold corrS
  dsimp only
  cases hpk : TraceScan.picks p key.1
  · simp [show ¬ n < 3 by omega, show ¬ n < 3 + TraceScan.passLen p key.1 false by omega]
  · have := h hpk
    simp [show ¬ n < 3 by omega, show ¬ n < 3 + TraceScan.passLen p key.1 false by omega,
      show ¬ n < 3 + TraceScan.passLen p key.1 false + 2 * wcR p L key.1 by omega,
      show ¬ n < 3 + TraceScan.passLen p key.1 false + 2 * wcR p L key.1 +
        TraceScan.passLen p key.1 true by omega]

/-- Past the rescale ballots, the schedule is the second pass's or after the end. -/
theorem wc_S_ge_end {n : Nat} (hpk : TraceScan.picks p key.1 = true)
    (h1 : 3 + TraceScan.passLen p key.1 false + 2 * wcR p L key.1 ≤ n) :
    endBase p + 2 * (n - 2 * wcR p L key.1 - 1) ≤ corrS p L key n := by
  by_cases h2 : n < 3 + TraceScan.passLen p key.1 false + 2 * wcR p L key.1 +
      TraceScan.passLen p key.1 true
  · rw [wc_S_late key hpk h1 h2]
  · rw [wc_S_done key (by omega) (fun _ => by omega)]
    unfold doneBase; omega

end Regions

/-! ### Scan states -/

/-- The output-warp images of the correction lanes' scan sites and tile reads. -/
@[expose] def wcScan : Epilogue.Site → Bool
  | .word _ | .down _ | .up _ _ | .total _ | .vote _ | .pre _ | .tiles _ | .q0 | .q1
  | .ready 0 => true
  | _ => false

/-- The pass's ballot before a site, as `Cr.ballots`. -/
@[expose] def ballotsE : Epilogue.Site → Nat
  | .pre _ | .tiles _ => 1
  | _ => 0

/-- **The reference counts of a scan state**: past its pass's start, in the second pass only with
a tile, its ballots the pass's and its site's. -/
theorem wc_scan_nv (hp : Pre p L m) {g : Nat} {d : Epilogue.D} {ns nv : Nat}
    (hF : TraceScan.Fits p L g d ns nv) (hs : wcScan d.site = true) :
    3 + (if Out.late d.site then TraceScan.passLen p (g / L.block) false else 0) ≤ ns + nv ∧
      (Out.late d.site = true → TraceScan.picks p (g / L.block) = true) ∧
      (Out.coll d.site = true → nv = (if Out.late d.site then 1 else 0) + ballotsE d.site) ∧
      (if Out.late d.site then 1 else 0) + ballotsE d.site ≤ nv ∧
      (Out.coll d.site = false → ballotsE d.site = 0) := by
  obtain ⟨site, w, dn, tl, u1, u2, u4, u8, u16, tot, grp, acc, gx, cur, bal, pv, nt, c0, c1⟩ := d
  cases site <;> simp only [wcScan, Bool.false_eq_true] at hs
  all_goals simp only [TraceScan.Fits] at hF
  case word k | down k | up k _ | total k =>
    obtain ⟨r, n0, v0, hP, -, hns, hnv, -⟩ := hF
    have hpk := (TraceScan.passStart_pos hp hP).2
    have hn := (TraceScan.passStart_pos hp hP).1
    have hv : v0 = if k.late then 1 else 0 := by
      cases hk : k.late <;> rw [hk] at hP <;> unfold TraceScan.PassStart at hP
      · simp at hP ⊢; omega
      · obtain ⟨_, _, _, -, h⟩ := hP; simp [h]
    clear hP
    simp only [Out.late, Out.coll, ballotsE, Epilogue.Site.shfl, Epilogue.Site.ballot]
    by_cases hk : k.late = true
    · simp only [hk, ↓reduceIte] at hv hn hpk ⊢; first | (simp_all; done) | (simp_all; omega)
    · simp only [hk, Bool.false_eq_true, ↓reduceIte] at hv hn hpk ⊢
      first | (simp_all; done) | (simp_all; omega)
  case vote l | pre l | tiles l =>
    obtain ⟨R, n0, v0, hP, -, hns, hnv, -⟩ := hF
    have hpk := (TraceScan.passStart_pos hp hP).2
    have hn := (TraceScan.passStart_pos hp hP).1
    have hv : v0 = if l then 1 else 0 := by
      cases l <;> unfold TraceScan.PassStart at hP
      · simp at hP ⊢; omega
      · obtain ⟨_, _, _, -, h⟩ := hP; simp [h]
    have := TraceScan.selN_pos bal
    clear hP
    simp only [Out.late, Out.coll, ballotsE, Epilogue.Site.shfl, Epilogue.Site.ballot]
    cases l <;> simp_all <;> omega
  case q0 =>
    obtain ⟨R, bal, ⟨-, h1, h2⟩⟩ := hF
    simp only [Out.late, Out.coll, ballotsE, Epilogue.Site.shfl, Epilogue.Site.ballot]; simp; omega
  case q1 =>
    obtain ⟨R, bal, ⟨-, h1, h2⟩, -⟩ := hF
    simp only [Out.late, Out.coll, ballotsE, Epilogue.Site.shfl, Epilogue.Site.ballot]; simp; omega
  case ready st =>
    obtain ⟨R, bal, ⟨-, h1, h2⟩, -⟩ := hF
    simp only [Out.late, Out.coll, ballotsE, Epilogue.Site.shfl, Epilogue.Site.ballot]; simp; omega

/-- With a tile the rescale rounds are the schedule's. -/
theorem wc_R_eq (hp : Pre p L m) {g : Nat} (hg : g < L.threads)
    (hpk : TraceScan.picks p (g / L.block) = true) : nR p L g = wcR p L (g / L.block) := by
  have hcg : g / L.block < L.grid := by
    have hth : g < L.grid * L.block := hg
    exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hth)
  obtain ⟨t, htm⟩ := (Agree.picks_iff hp hcg).mp hpk
  have h1 := corr_rounds hp hg htm
  have h2 := Agree.tile_n_le_bmax htm
  have h3 := nR_c hp g
  unfold wcR
  omega

private theorem wc_scanLate (k : Epilogue.Scan) : Correction.scanLate k = k.late := by
  cases k <;> rfl

/-- The scan sites' and tile reads' classes. -/
private theorem wc_scanSite {s : Correction.Site} (hs : wcScan (siteE s) = true)
    (hpt : Cr.part s = none) :
    Cr.late s = Out.late (siteE s) ∧ Cr.coll s = Out.coll (siteE s) ∧
      (cshfl s || cvt s) = Cr.coll s ∧ Cr.ballots s = ballotsE (siteE s) ∧
      lateOf s = Cr.late s ∧ Cr.endOff s = none ∧ s ≠ .setmax ∧ s ≠ .bar1 ∧
      IsRound s = false ∧ IsPost s = false ∧ IsPre s = false ∧ phV s = 0 ∧
      TraceScan.Corr.eLate (siteE s) = Out.late (siteE s) := by
  cases s <;> simp_all [wcScan, siteE, Cr.part, Cr.late, Out.late, Cr.coll, Out.coll,
    Epilogue.Site.shfl, Epilogue.Site.ballot, cshfl, cvt, Cr.ballots, ballotsE, lateOf,
    Cr.endOff, IsRound, IsPost, IsPre, phV, TraceScan.Corr.eLate, wc_scanLate]

/-- **The time of a correction scan state** (or tile read) against the schedule. -/
theorem wc_scan_time (hp : Pre p L m) {g : Nat} (hg : g < L.threads)
    {d : Correction.Control.D} {ns nv' r : Nat} (hFit : TraceScan.Fits p L g (toE d) ns nv')
    (hSide : Side p L g d r) (hs : wcScan (siteE d.site) = true) (hpt : Cr.part d.site = none)
    (gh : Ghost) (hgh : gh Execution.isShfl = ns) :
    ((cshfl d.site || cvt d.site) = true →
      Cr.time p L g d gh = corrS p L (wkey L g) (ns + (nv' + 2 * r + phV d.site))) ∧
    ((cshfl d.site || cvt d.site) = false →
      Cr.time p L g d gh < corrS p L (wkey L g) (ns + (nv' + 2 * r + phV d.site))) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩ := wc_scanSite hs hpt
  have hts : (toE d).site = siteE d.site := rfl
  obtain ⟨n1, n2, n3, n4, n5⟩ := wc_scan_nv hp hFit (by rw [hts]; exact hs)
  rw [hts] at n1 n2 n3 n4 n5
  have hc : (wkey L g).1 = g / L.block := rfl
  have hlt := fun h => gm_scan_lt hp hFit (by rw [hts]; exact h)
  rw [hts, h13] at hlt
  have hP7 := gm_passLen_ge (p := p) (g / L.block) false
  simp only [Side, h9, h10, h11, Bool.false_eq_true, ↓reduceIte] at hSide
  rw [h12, h3]
  have ht : Cr.time p L g d gh = passTime (if Cr.late d.site then endBase p else scanBase)
      (ns + ballotsE (siteE d.site)) (Cr.coll d.site) := by
    simp only [Cr.time, hpt, h6, h7, h8, ↓reduceIte, hgh, h4]
  have hr : r = if Out.late (siteE d.site) = true then nR p L g else 0 := by
    have := hSide; rwa [h5, h1] at this
  clear hSide
  rw [ht, h1, h2]
  cases hl : Out.late (siteE d.site)
  · rw [hl] at hr
    simp only [Bool.false_eq_true, ↓reduceIte] at hr
    subst hr
    simp only [hl, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at n1 n3 n4 hlt ⊢
    have hfe := Agree.fits_early hp hFit (by rw [hts]; exact hl)
    constructor
    · intro hco
      have := n3 hco
      rw [wc_S_first (wkey L g) (by omega) (by rw [hc]; have := hlt hco; omega)]
      simp only [passTime, hco, ↓reduceIte]
      omega
    · intro hco
      have := n5 hco
      have hge := wc_S_ge (wkey L g) hp (n := ns + nv') (by omega) (by omega)
      simp only [passTime, hco, Bool.false_eq_true, ↓reduceIte]
      omega
  · rw [hl] at hr
    simp only [↓reduceIte] at hr
    have hpk := n2 hl
    have hR := wc_R_eq hp hg hpk
    rw [hR] at hr
    rw [hr]
    simp only [hl, ↓reduceIte, Nat.add_zero] at n1 n3 n4 hlt ⊢
    constructor
    · intro hco
      have := n3 hco
      have hl2 := hlt hco
      rw [wc_S_late (wkey L g) (by rw [hc]; exact hpk) (by rw [hc]; omega) (by rw [hc]; omega)]
      have hb : 1 ≤ endBase p := by unfold endBase span; omega
      simp only [passTime, hco, ↓reduceIte, hc]
      omega
    · intro hco
      have := n5 hco
      have hge := wc_S_ge_end (p := p) (L := L) (wkey L g)
        (n := ns + (nv' + 2 * wcR p L (g / L.block)))
        (by rw [hc]; exact hpk) (by rw [hc]; omega)
      simp only [hc] at hge
      simp only [passTime, hco, Bool.false_eq_true, ↓reduceIte]
      omega

/-! ### End states -/

/-- The counts at a return: past the pass's collectives. -/
theorem wc_exitN (hp : Pre p L m) {g : Nat} {d : Epilogue.D} {ns nv : Nat} {l : Bool}
    (hF : TraceScan.Fits p L g d ns nv) (hs : d.site = .exit l) :
    ns + nv = 3 + (if l then TraceScan.passLen p (g / L.block) false else 0) +
      TraceScan.passLen p (g / L.block) l := by
  simp only [TraceScan.Fits, hs] at hF
  obtain ⟨n0, v0, hP, R, hE, hcase⟩ := hF
  have hn := (TraceScan.passStart_pos hp hP).1
  rcases hcase with ⟨hv, hns, hnv⟩ | ⟨b, hB, hv, hns, hnv, -⟩
  · rw [pl_novote hp hE hv]; omega
  · rw [pl_vote hp hE hv, ← hB.unique (TraceScan.balOf_balv R)]; omega

private theorem wc_endSite {s : Correction.Site} {l : Bool} {o : Nat}
    (h : Cr.endOff s = some (l, o)) :
    siteE s = .exit l ∧ Cr.part s = none ∧ lateOf s = l ∧ o ≤ 6 ∧ IsRound s = false ∧
      IsPost s = false ∧ IsPre s = false ∧ phV s = 0 ∧ cshfl s = false ∧ cvt s = false := by
  cases s <;> simp only [Cr.endOff, Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at h <;>
    obtain ⟨rfl, rfl⟩ := h <;> simp [siteE, Cr.part, lateOf, IsRound, IsPost, IsPre, phV, cshfl,
      cvt]

/-- **The time of a correction end state** is before the schedule's next. -/
theorem wc_end_time (hp : Pre p L m) {g : Nat} (hg : g < L.threads) {d : Correction.Control.D}
    {ns nv' r : Nat} (hFit : TraceScan.Fits p L g (toE d) ns nv') (hSide : Side p L g d r)
    {l : Bool} {o : Nat} (hend : Cr.endOff d.site = some (l, o)) (gh : Ghost) :
    Cr.time p L g d gh < corrS p L (wkey L g) (ns + (nv' + 2 * r + phV d.site)) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, -, -⟩ := wc_endSite hend
  have hts : (toE d).site = .exit l := h1
  have hN := wc_exitN hp hFit hts
  have hpk := (cfits_exit hp hFit hts).2
  have hc : (wkey L g).1 = g / L.block := rfl
  have ht : Cr.time p L g d gh = endT p l o := by simp only [Cr.time, h2, hend]
  simp only [Side, h5, h6, h7, h3, Bool.false_eq_true, ↓reduceIte] at hSide
  rw [ht, h8]
  have hd : primeBase p + 1000 ≤ doneBase p := by
    unfold doneBase endBase tailBase clk pipeBase; omega
  cases l
  · simp only [Bool.false_eq_true, ↓reduceIte] at hSide hN
    subst hSide
    rw [wc_S_done (wkey L g) (by rw [hc]; omega) (fun h => by rw [hc] at h; rw [hpk] at h; cases h)]
    simp only [endT, Bool.false_eq_true, ↓reduceIte]
    omega
  · simp only [↓reduceIte] at hSide hN
    rw [hSide, wc_R_eq hp hg hpk]
    rw [wc_S_done (wkey L g) (by rw [hc]; omega) (fun _ => by rw [hc]; omega)]
    simp only [endT, ↓reduceIte]
    omega

/-! ### The rescale rounds and the final stage -/

section Part
variable (key : Nat × Nat)

theorem wcF_at (hpk : TraceScan.picks p key.1 = true) {r st : Nat} (hst : st < 2)
    (hr : r + 1 ≤ wcR p L key.1) :
    clk p (1 + r) (bandC st + 4) =
      corrS p L key (3 + TraceScan.passLen p key.1 false + (2 * r + st)) := by
  rw [wc_S_rvote key hpk (by omega), show (2 * r + st) / 2 = r by omega,
    show (2 * r + st) % 2 = st by omega]

theorem wcF_before (hpk : TraceScan.picks p key.1 = true) {r st o : Nat} (hst : st < 2)
    (hr : r + 1 ≤ wcR p L key.1) (ho : o < 4) :
    clk p (1 + r) (bandC st + o) <
      corrS p L key (3 + TraceScan.passLen p key.1 false + (2 * r + st)) := by
  rw [← wcF_at key hpk hst hr]; exact clk_lt_of_off (by omega)

theorem wcF_post (hp : Pre p L m) (hpk : TraceScan.picks p key.1 = true) {x : Nat}
    (hx : x < 4096) :
    clk p (1 + wcR p L key.1) x <
      corrS p L key (3 + TraceScan.passLen p key.1 false + 2 * wcR p L key.1) := by
  have hR := wcR_le p L key.1
  have hP7 := gm_passLen_ge (p := p) key.1 true
  have _ := hp
  rw [wc_S_late key hpk (by omega) (by omega)]
  have : clk p (1 + wcR p L key.1) x < tailBase p := by
    unfold tailBase; exact clk_lt_of_slot (by omega) (by unfold span; omega)
  unfold endBase; omega

theorem wcF_after (hp : Pre p L m) (hpk : TraceScan.picks p key.1 = true) {r st o : Nat}
    (hst : st < 2) (hr : r + 1 ≤ wcR p L key.1) (ho : o < 100) :
    clk p (1 + r) (bandC st + o) <
      corrS p L key (3 + TraceScan.passLen p key.1 false + (2 * r + st + 1)) := by
  by_cases h : 2 * r + st + 1 < 2 * wcR p L key.1
  · rw [wc_S_rvote key hpk h]
    rcases (show st = 0 ∨ st = 1 by omega) with rfl | rfl
    · rw [show (2 * r + 0 + 1) / 2 = r by omega, show (2 * r + 0 + 1) % 2 = 1 by omega]
      exact clk_lt_of_off (by simp only [bandC]; omega)
    · rw [show (2 * r + 1 + 1) / 2 = r + 1 by omega, show (2 * r + 1 + 1) % 2 = 0 by omega]
      exact clk_lt_of_slot (by omega) (by simp only [bandC, span]; omega)
  · have hR : wcR p L key.1 = r + 1 := by omega
    have := wcF_post key hp hpk (x := 0) (by omega)
    rw [hR] at this
    rw [show 2 * r + st + 1 = 2 * (r + 1) by omega]
    calc clk p (1 + r) (bandC st + o) < clk p (1 + (r + 1)) 0 :=
          clk_lt_of_slot (by omega) (by simp only [bandC, span]; omega)
      _ < _ := this

theorem wcF_pre (hp : Pre p L m) (hpk : TraceScan.picks p key.1 = true) {x : Nat}
    (hx : x < 4096) :
    clk p 0 x < corrS p L key (3 + TraceScan.passLen p key.1 false) := by
  by_cases h : 0 < wcR p L key.1
  · have := wcF_before (L := L) key hpk (r := 0) (st := 0) (o := 0) (by omega) (by omega) (by omega)
    simp only [Nat.mul_zero, Nat.add_zero] at this
    unfold clk at this ⊢
    simp only [bandC, span] at this
    omega
  · have := wcF_post key hp hpk (x := 0) (by omega)
    have h0 : wcR p L key.1 = 0 := by omega
    simp only [h0, Nat.mul_zero, Nat.add_zero] at this
    unfold clk at this ⊢
    simp only [span] at this
    omega

end Part

private theorem wc_nb_cls {g : Nat} (hw : Iface.IsCorr L g) (st : Fin 2) :
    Correction.cls L g (.nb st) =
      Execution.isBarId (Iface.statId st.val (Iface.warp L g - 8)) := by
  funext e
  obtain ⟨pc, kd⟩ := e
  cases kd
  case bar id c md =>
    simp only [Correction.cls, Execution.isBarId, TraceCorr.nbW_toNat hw.1 hw.2]
    by_cases h : id = Iface.statId st.val (Iface.warp L g - 8) <;> simp [h]
  all_goals rfl

private theorem wc_r_eq (s : Correction.Site) {r1 r2 : Nat}
    (h : Corr.baseB s + 2 * r2 = 1 + TraceCorr.cnt s r1 .b2 + TraceCorr.cnt s r1 (.sb 0) +
      TraceCorr.cnt s r1 (.sb 1)) (st : Fin 2) :
    TraceCorr.cnt s r1 (.sb st) = TraceCorr.cnt s r2 (.sb st) := by
  rcases TraceCorr.fin2 st with rfl | rfl
  all_goals cases s
  all_goals (try (rename_i a; rcases TraceCorr.fin2 a with rfl | rfl))
  all_goals (try (rename_i a b; rcases TraceCorr.fin2 a with rfl | rfl))
  all_goals (try (rename_i a; rcases TraceCorr.fin2 a with rfl | rfl))
  all_goals (try (rename_i a b; cases (a : Epilogue.Scan)))
  all_goals (try (rename_i l; cases l))
  all_goals (simp only [TraceCorr.cnt, TraceCorr.vec, TraceCorr.final1, TraceCorr.first1,
    Corr.baseB, Correction.scanLate, ↓reduceIte, Bool.false_eq_true] at h ⊢)
  all_goals omega

private theorem wc_cpos (hp : Pre p L m) {g : Nat} {d : Correction.Control.D}
    {ns nv' : Nat} (hs : (toE d).site = .ready 0) (hFit : Fits p L g (toE d) ns nv') :
    ns + nv' = 3 + passLen p (g / L.block) false ∧ picks p (g / L.block) = true := by
  have hk := mid_picks hp hs hFit
  simp only [Fits, hs] at hFit
  obtain ⟨R, bal, ⟨hC, hns, hnv'⟩, -, -⟩ := hFit
  have hv : votes p (g / L.block) false = true := by
    simp only [picks, Bool.and_eq_true] at hk; exact hk.1
  refine ⟨?_, hk⟩
  obtain ⟨rfl, rfl, -⟩ := picked_eq hp hC.1
  simp only [passLen, hv, ↓reduceIte]
  omega

private theorem wc_part_ready {s : Correction.Site} {x : Fin 2 × Bool}
    (h : Cr.part s = some x) : siteE s = .ready 0 := by
  cases s <;> simp_all [Cr.part, siteE]

private theorem wc_part_cls {s : Correction.Site} {x : Fin 2 × Bool}
    (h : Cr.part s = some x) : cshfl s = false ∧ (cvt s = true ↔ ∃ st, s = .rvote st) := by
  cases s <;> simp_all [Cr.part, cshfl, cvt]

set_option hygiene false in
/-- Normalizes a part site's time and the schedule bound `key`, and closes the comparison. -/
macro "wc_fin" : tactic => `(tactic| (
  simp only [TraceCorr.cnt, TraceCorr.vec, TraceCorr.final1, TraceCorr.first1, Cr.tailOff,
    Cr.roundOff, phV,
    Fin.val_zero, Fin.val_one, Fin.isValue, Nat.add_zero, Nat.zero_add, Nat.mul_zero,
    Option.getD_none, Option.getD_some, ↓reduceIte, Bool.false_eq_true, Nat.sub_zero,
    Nat.add_sub_cancel, slotOf, bandC, Nat.add_assoc, Nat.reduceAdd, hc'] at key ⊢
  unfold clk span at key ⊢
  first | omega | (constructor <;> intro h <;> first | omega | (simp [cshfl, cvt] at h))))

/-- **The time of a correction state of the tile's part** (the rescale rounds and the final
stage) against the schedule. -/
theorem wc_part_time (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (hub : ¬ HasUb X) {S : CollSched L} {pr : Nat → Nat → Bool}
    (hSc : Follows L S .correction (corrColl p L pr) (corrTotal p L))
    (hrb : ∀ g < L.threads, ∀ k, RecvBefore L X S g k) {g k : Nat} (hg : g < L.threads)
    (hw : Iface.IsCorr L g) (hk : k ≤ (X.tr g).length) {d : Correction.Control.D}
    (hσ : Frame.stateAt (Thread.ctl p L) X g k = some (some (.inr ⟨.correction, d⟩)))
    {x : Fin 2 × Bool} (hpt : Cr.part d.site = some x) :
    ((cshfl d.site || cvt d.site) = true →
      Cr.time p L g d (cnt X g k) = corrS p L (wkey L g) (shc X g k + vtc X g k)) ∧
    ((cshfl d.site || cvt d.site) = false →
      Cr.time p L g d (cnt X g k) < corrS p L (wkey L g) (shc X g k + vtc X g k)) := by
  have hr := TraceCorr.role_corr hw
  have hsm : d.site ≠ .setmax := fun h => by rw [h] at hpt; cases hpt
  obtain ⟨r2, nv', hFit, hSide, hnv, hnbc⟩ :=
    (Agree.corrFits hp hX hub hSc hg hr k d hk hσ).2 (hrb g hg k) (.inr hsm)
  have hs0 : (toE d).site = .ready 0 := wc_part_ready hpt
  obtain ⟨hn1, hpk⟩ := wc_cpos hp hs0 hFit
  have hRw : nR p L g = wcR p L (g / L.block) := wc_R_eq hp hg hpk
  have hRb := wcR_le p L (g / L.block)
  obtain ⟨-, r1, hc⟩ := TraceCorr.ledgerU hp hX hg hw k d hk hσ fun _ _ _ he => noUb_get hub he
  have hB := Agree.corr_bars hp hX hub hg hw k d hk hσ (.inr hsm)
  have hcb : ((X.tr g).take k).countP (Execution.isBarId Iface.barTmem) =
      TraceCorr.cnt d.site r1 .b2 := hc .b2
  have hc0 : ((X.tr g).take k).countP (Execution.isBarId (Iface.statId 0
      (Iface.warp L g - 8))) = TraceCorr.cnt d.site r1 (.sb 0) := hc (.sb 0)
  have hc1 : ((X.tr g).take k).countP (Execution.isBarId (Iface.statId 1
      (Iface.warp L g - 8))) = TraceCorr.cnt d.site r1 (.sb 1) := hc (.sb 1)
  simp only [bcnt] at hnbc
  have heq := wc_r_eq d.site (r1 := r1) (r2 := r2) (by omega)
  have hcl2 : ∀ st', cnt X g k (Correction.cls L g (.nb st')) =
      TraceCorr.cnt d.site r2 (.sb st') := fun st' => by
    rw [← heq st', ← hc (.sb st')]; simp only [cnt, wc_nb_cls hw]; rfl
  have hRnd : IsRound d.site = true → r2 + 1 ≤ wcR p L (g / L.block) := fun h => by
    simp only [Side, h, ↓reduceIte] at hSide
    obtain ⟨-, hR0, hR1, -⟩ := hSide
    have := nR_of_ge (p := p) (L := L) (g := g) hR0
    omega
  have hPst : IsPost d.site = true → r2 = wcR p L (g / L.block) := fun h => by
    have hr0 : IsRound d.site = false := post_round h
    simp only [Side, h, hr0, ↓reduceIte, Bool.false_eq_true] at hSide
    rw [hSide.2, hRw]
  have hpre : IsPre d.site = true → r2 = 0 := fun h => by
    have hr0 : IsRound d.site = false := by
      rcases d with ⟨site, v, kk⟩; cases site <;> simp_all [IsRound, IsPre]
    have hp0 : IsPost d.site = false := by
      rcases d with ⟨site, v, kk⟩; cases site <;> simp_all [IsPost, IsPre]
    simp only [Side, h, hr0, hp0, ↓reduceIte, Bool.false_eq_true] at hSide
    exact hSide.2
  have hc' : (wkey L g).1 = g / L.block := rfl
  have hn : shc X g k + vtc X g k =
      3 + TraceScan.passLen p (wkey L g).1 false + (2 * r2 + phV d.site) := by
    rw [hc']; omega
  rw [hn]
  simp only [Cr.time, hpt]
  rw [hcl2 x.1]
  clear hFit hnv hnbc hB hcb hc0 hc1 heq hcl2 hc hn1 hn hSide hRw
  rcases d with ⟨site, v, kk⟩
  simp only at hpt hRnd hPst hpre ⊢
  clear hσ hsm hs0
  have hR1 := wcR_le p L (g / L.block)
  cases site <;> simp only [Cr.part, reduceCtorEq, Option.some.injEq] at hpt
  all_goals (try (subst hpt))
  case nb st =>
    have h0 := hpre rfl
    subst h0
    have key := wcF_pre (L := L) (wkey L g) hp hpk (x := bandC st.val + 0)
      (by simp only [bandC]; omega)
    rcases TraceCorr.fin2 st with rfl | rfl <;> wc_fin
  case free =>
    have h0 := hpre rfl
    subst h0
    have key := wcF_pre (L := L) (wkey L g) hp hpk (x := bandC 0 + 62)
      (by simp only [bandC]; omega)
    wc_fin
  case rbar st =>
    have hR := hRnd rfl
    have key := wcF_before (L := L) (wkey L g) hpk (r := r2) (st := st.val) (o := 0) st.isLt hR
      (by omega)
    rcases TraceCorr.fin2 st with rfl | rfl <;> wc_fin
  case rscale st =>
    have hR := hRnd rfl
    have key := wcF_before (L := L) (wkey L g) hpk (r := r2) (st := st.val) (o := 2) st.isLt hR
      (by omega)
    rcases TraceCorr.fin2 st with rfl | rfl <;> wc_fin
  case rvote st =>
    have hR := hRnd rfl
    have key := wcF_at (L := L) (wkey L g) hpk (r := r2) (st := st.val) st.isLt hR
    rcases TraceCorr.fin2 st with rfl | rfl <;> wc_fin
  case rld st c =>
    have hR := hRnd rfl
    have hc := c.isLt
    have key := wcF_after (L := L) (wkey L g) hp hpk (r := r2) (st := st.val) (o := 6 + 6 * c.val)
      st.isLt hR (by omega)
    rcases TraceCorr.fin2 st with rfl | rfl <;> wc_fin
  case rldw st c =>
    have hR := hRnd rfl
    have hc := c.isLt
    have key := wcF_after (L := L) (wkey L g) hp hpk (r := r2) (st := st.val) (o := 8 + 6 * c.val)
      st.isLt hR (by omega)
    rcases TraceCorr.fin2 st with rfl | rfl <;> wc_fin
  case rst st c =>
    have hR := hRnd rfl
    have hc := c.isLt
    have key := wcF_after (L := L) (wkey L g) hp hpk (r := r2) (st := st.val)
      (o := 10 + 6 * c.val) st.isLt hR (by omega)
    rcases TraceCorr.fin2 st with rfl | rfl <;> wc_fin
  case rwait st =>
    have hR := hRnd rfl
    have key := wcF_after (L := L) (wkey L g) hp hpk (r := r2) (st := st.val) (o := 56)
      st.isLt hR (by omega)
    rcases TraceCorr.fin2 st with rfl | rfl <;> wc_fin
  case rarr st q =>
    have hR := hRnd rfl
    have hq := q.isLt
    have key := wcF_after (L := L) (wkey L g) hp hpk (r := r2) (st := st.val)
      (o := 58 + 2 * q.val) st.isLt hR (by omega)
    rcases TraceCorr.fin2 st with rfl | rfl <;> rcases TraceCorr.fin2 q with rfl | rfl <;> wc_fin
  all_goals (rw [hPst rfl])
  case farr0 =>
    have key := wcF_post (L := L) (wkey L g) hp hpk (x := bandC 0 + 100)
      (by simp only [bandC]; omega)
    wc_fin
  case fbar st =>
    have key := wcF_post (L := L) (wkey L g) hp hpk (x := bandC st.val + 102)
      (by simp only [bandC]; omega)
    rcases TraceCorr.fin2 st with rfl | rfl <;> wc_fin
  case fsum st =>
    have key := wcF_post (L := L) (wkey L g) hp hpk (x := bandC st.val + 104)
      (by simp only [bandC]; omega)
    rcases TraceCorr.fin2 st with rfl | rfl <;> wc_fin
  case fmax st =>
    have key := wcF_post (L := L) (wkey L g) hp hpk (x := bandC st.val + 106)
      (by simp only [bandC]; omega)
    rcases TraceCorr.fin2 st with rfl | rfl <;> wc_fin
  case farr st =>
    have key := wcF_post (L := L) (wkey L g) hp hpk (x := bandC st.val + 108)
      (by simp only [bandC]; omega)
    rcases TraceCorr.fin2 st with rfl | rfl <;> wc_fin
  case fw st q =>
    have hq := q.isLt
    have key := wcF_post (L := L) (wkey L g) hp hpk (x := bandC st.val + (110 + 2 * q.val))
      (by simp only [bandC]; omega)
    rcases TraceCorr.fin2 st with rfl | rfl <;> rcases TraceCorr.fin2 q with rfl | rfl <;> wc_fin
  case fld st i =>
    have hi := i.isLt
    have key := wcF_post (L := L) (wkey L g) hp hpk (x := bandC st.val + (114 + 8 * i.val))
      (by simp only [bandC]; omega)
    rcases TraceCorr.fin2 st with rfl | rfl <;> wc_fin
  case fwl st i =>
    have hi := i.isLt
    have key := wcF_post (L := L) (wkey L g) hp hpk (x := bandC st.val + (116 + 8 * i.val))
      (by simp only [bandC]; omega)
    rcases TraceCorr.fin2 st with rfl | rfl <;> wc_fin
  case fst st i q =>
    have hi := i.isLt
    have hq := q.isLt
    have key := wcF_post (L := L) (wkey L g) hp hpk
      (x := bandC st.val + (118 + 8 * i.val + q.val)) (by simp only [bandC]; omega)
    rcases TraceCorr.fin2 st with rfl | rfl <;> wc_fin
  case fence st =>
    have key := wcF_post (L := L) (wkey L g) hp hpk (x := bandC st.val + 242)
      (by simp only [bandC]; omega)
    rcases TraceCorr.fin2 st with rfl | rfl <;> wc_fin
  case fdone st q =>
    have hq := q.isLt
    have key := wcF_post (L := L) (wkey L g) hp hpk (x := bandC st.val + (244 + 2 * q.val))
      (by simp only [bandC]; omega)
    rcases TraceCorr.fin2 st with rfl | rfl <;> rcases TraceCorr.fin2 q with rfl | rfl <;> wc_fin
  case lse q =>
    have hq := q.isLt
    have key := wcF_post (L := L) (wkey L g) hp hpk (x := bandC 1 + (250 + 2 * q.val))
      (by simp only [bandC]; omega)
    rcases TraceCorr.fin2 q with rfl | rfl <;> wc_fin

/-! ### The time table -/

theorem wc_S_ge3 (hp : Pre p L m) (key : Nat × Nat) {n : Nat} (h3 : 3 ≤ n) :
    scanBase + 6 ≤ corrS p L key n := by
  have hP7 := gm_passLen_ge (p := p) key.1 false
  have hcp : ∀ s o, pipeBase p ≤ clk p s o := fun s o => by unfold clk; omega
  have hpb : scanBase + 6 ≤ pipeBase p := by unfold pipeBase primeBase; omega
  have he : pipeBase p ≤ endBase p := by unfold endBase tailBase clk; omega
  have hd : endBase p ≤ doneBase p := by unfold doneBase; omega
  have := hcp (1 + (n - 3 - TraceScan.passLen p key.1 false) / 2)
    (bandC ((n - 3 - TraceScan.passLen p key.1 false) % 2) + 4)
  have _ := hp
  unfold corrS
  dsimp only
  split_ifs <;> omega

/-- A correction lane is past the startup's three shuffles. -/
theorem wc_three (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X) {g k : Nat}
    (hg : g < L.threads) {d : Correction.Control.D}
    (hσ : Frame.stateAt (ctl p L) X g k = some (some (.inr ⟨.correction, d⟩))) :
    3 ≤ TraceScan.shc X g k := by
  obtain ⟨k0, hk0, s, e, h1, h2, h3, -⟩ := inr_entry (R := roleCtl p L) hσ
  have hc := (TraceScan.entry_counts hp hX hg h1 h2 h3).1
  have := countP_mono (X := X) (g := g) Execution.isShfl (show k0 + 1 ≤ k by omega)
  simp only [TraceScan.shc] at hc ⊢
  omega

private theorem wc_classes (s : Correction.Site) :
    s = .setmax ∨ s = .bar1 ∨ (∃ j, s = .arr j) ∨ (∃ x, Cr.part s = some x) ∨
      (∃ l o, Cr.endOff s = some (l, o)) ∨ (wcScan (siteE s) = true ∧ Cr.part s = none) := by
  cases s <;> simp [Cr.part, Cr.endOff, wcScan, siteE]

theorem wc_isCorr (hp : Pre p L m) {g : Nat} (hw : RoleGrp L .correction g) :
    Iface.IsCorr L g := by
  have hw16 : warp L g < 16 := by
    have := Nat.mod_lt g (show 0 < L.block by rw [hp.block]; omega)
    unfold warp; rw [hp.block] at this ⊢; omega
  have h8 := ofWarp_corr hp hw
  have hw' : Role.ofWarp (warp L g) = .correction := hw
  refine ⟨h8, ?_⟩
  change warp L g < 12
  revert hw' hw16 h8
  generalize warp L g = w
  intro h16 h8 hw'
  interval_cases w <;> first | omega | (simp [Role.ofWarp] at hw')

/-- **`WarpSched.time` of the correction warps.** -/
theorem wc_time (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (ht : Frame.Tracked (ctl p L) X) (hub : ¬ HasUb X) {S : CollSched L}
    {pr : Nat → Nat → Bool}
    (hSc : Follows L S .correction (corrColl p L pr) (corrTotal p L))
    (hrb : ∀ g < L.threads, ∀ k, RecvBefore L X S g k) {g k : Nat} (hg : g < L.threads)
    (hw : RoleGrp L .correction g) {σ : (ctl p L g).D} (hk : k ≤ (X.tr g).length)
    (hσ : Frame.stateAt (ctl p L) X g k = some (some σ)) :
    (corrC p L g σ = true →
      Time.time p L g (σ, cnt X g k) = corrS p L (wkey L g) (ncoll X g k)) ∧
    (corrC p L g σ = false →
      Time.time p L g (σ, cnt X g k) < corrS p L (wkey L g) (ncoll X g k)) := by
  have hnc := corr_counts hp hX ht hub hg hw k
  rw [hnc]
  have hP7 := gm_passLen_ge (p := p) (g / L.block) false
  rcases σ with s | ⟨i, d⟩
  · have hv0 := start_vtc hp hX hg hσ
    have hx := inl_exit (R := roleCtl p L) hσ
    have hei := no_ei hp hX hg (by have := ofWarp_corr hp hw; omega) hσ
    obtain ⟨site, x1, x2, x3⟩ := s
    cases site with
    | sh j =>
      have hs := (words hp hX hg hσ).2.2.2 j rfl
      refine ⟨fun _ => ?_, fun h => by simp [corrC] at h⟩
      simp only [Time.time, startTime]
      rw [show TraceScan.shc X g k = j.val from hs, hv0]
      fin_cases j <;> simp [corrS, NextLag.startS, Startup.Site.pc]
    | elect j => cases hei
    | init n => cases hei
    | fence | bar =>
      have hs := TraceScan.start_shc hp hX hg k _ hσ (fun j h => by cases h)
      refine ⟨fun h => by simp [corrC] at h, fun _ => ?_⟩
      rw [hs, hv0, wc_S_first (wkey L g) (by omega) (by simp only [wkey]; omega)]
      simp [Time.time, startTime, scanBase, Startup.Site.pc]
    | enter r => simp [exit] at hx
  · have hi := no_stub hp hX hg hσ
    rw [hw] at hi
    subst hi
    have h3 := wc_three hp hX hg hσ
    have hT : Time.time p L g (.inr ⟨.correction, d⟩, cnt X g k) =
        Cr.time p L g d (cnt X g k) := rfl
    have hC : corrC p L g (.inr ⟨.correction, d⟩) = (cshfl d.site || cvt d.site) := rfl
    rw [hT, hC]
    have hr : Role.ofWarp (Thread.warp L g) = .correction := hw
    by_cases hsm : d.site = .setmax
    · have hge := wc_S_ge3 hp (wkey L g) (n := TraceScan.shc X g k + TraceScan.vtc X g k)
        (by omega)
      refine ⟨fun h => (by rw [hsm] at h; cases h), fun _ => ?_⟩
      simp only [Cr.time, hsm, Cr.part, Cr.endOff, ↓reduceIte]
      omega
    obtain ⟨r, nv', hFit, hSide, hnv, -⟩ :=
      (Agree.corrFits hp hX hub hSc hg hr k d hk hσ).2 (hrb g hg k) (.inr hsm)
    have hn : TraceScan.shc X g k + TraceScan.vtc X g k =
        TraceScan.shc X g k + (nv' + 2 * r + phV d.site) := by rw [hnv]
    rcases wc_classes d.site with h | h | ⟨j, h⟩ | ⟨x, h⟩ | ⟨l, o, h⟩ | ⟨h1, h2⟩
    · exact absurd h hsm
    · have hge := wc_S_ge3 hp (wkey L g) (n := TraceScan.shc X g k + TraceScan.vtc X g k)
        (by omega)
      refine ⟨fun h' => (by rw [h] at h'; cases h'), fun _ => ?_⟩
      simp only [Cr.time, h, Cr.part, Cr.endOff, reduceCtorEq, ↓reduceIte]
      omega
    · have hts : (toE d).site = .start := by simp only [toE, h, siteE]
      simp only [Fits, hts] at hFit
      obtain ⟨hns, hnv0⟩ := hFit
      simp only [Side, h, IsRound, IsPost, IsPre, lateOf, Bool.false_eq_true, ↓reduceIte]
        at hSide
      rw [hn, hns, hnv0, hSide, h]
      simp only [phV]
      refine ⟨fun h' => (by simp [cshfl, cvt] at h'), fun _ => ?_⟩
      rw [wc_S_first (wkey L g) (by omega) (by simp only [wkey]; omega)]
      simp only [Cr.time, h, Cr.part, Cr.endOff, reduceCtorEq, ↓reduceIte, Cr.coll, Cr.ballots,
        Cr.late, passTime]
      rw [show cnt X g k Execution.isShfl = TraceScan.shc X g k from rfl, hns]
      simp [scanBase]
    · exact wc_part_time hp hX hub hSc hrb hg (wc_isCorr hp hw) hk hσ h
    · obtain ⟨-, -, -, -, -, -, -, -, h9, h10⟩ := wc_endSite h
      rw [hn]
      refine ⟨fun h' => (by simp [h9, h10] at h'), fun _ => ?_⟩
      exact wc_end_time hp hg hFit hSide h _
    · rw [hn]
      exact wc_scan_time hp hg hFit hSide h1 h2 _ rfl

/-- **The correction warps' warp schedule** (`corrS`, collective sites `corrC`) from its
schedule-free fields. -/
theorem corrWarpSched_of (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (ht : Frame.Tracked (ctl p L) X) (hub : ¬ HasUb X) {S : CollSched L}
    {pr : Nat → Nat → Bool}
    (hSc : Follows L S .correction (corrColl p L pr) (corrTotal p L))
    (hrb : ∀ g < L.threads, ∀ k, RecvBefore L X S g k)
    (hR : WarpSchedRest p L X (RoleGrp L .correction) (corrC p L)) :
    ∃ (isC : ∀ g, (ctl p L g).D → Bool) (S' : Nat × Nat → Nat → Nat),
      WarpSched p L X (RoleGrp L .correction) isC S' ∧ ∀ c n, 0 < S' c n :=
  ⟨corrC p L, corrS p L,
    { mono := corrS_mono hp
      ev := fun hg hG hσ he => wc_ev hp hX ht hub hg hG hσ he
      time := fun hg hG hk hσ => wc_time hp hX ht hub hSc hrb hg hG hk hσ
      stop := hR.stop
      tmpl := hR.tmpl
      same := hR.same
      rel := hR.rel
      exit := hR.exit }, corrS_pos p L⟩

/-- **The correction group's lag** from the schedule-free fields of its warp schedule. -/
theorem corrGroupLag_rest (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (ht : Frame.Tracked (ctl p L) X) (hub : ¬ HasUb X) (hf : Iface.ThreadFacts L X)
    {S : CollSched L} {pr : Nat → Nat → Bool} (hI : InputWords p X) (hK : InputWordsK p X)
    (hSs : TraceSoft.SoftSched p L S)
    (hSc : Follows L S .correction (corrColl p L pr) (corrTotal p L))
    (hSm : TraceScanMma.MmaSched p L S) (hrb : ∀ g < L.threads, ∀ k, RecvBefore L X S g k)
    (hR : WarpSchedRest p L X (RoleGrp L .correction) (corrC p L)) :
    GroupLag p L X (RoleGrp L .correction) :=
  corrGroupLag_sched hp hX ht hub hf hI hK hSs hSc hSm hrb
    (corrWarpSched_of hp hX ht hub hSc hrb hR)

end WarpCorr

end
end PTX.Kernels.TmlFa4Fwd.Proof.CollPins

namespace PTX.Kernels.TmlFa4Fwd.Proof.CollPins
open PTX PTX.V5 PTX.V5.Core PTX.V5.Progress PTX.Kernels.TmlFa4Fwd.Proof.Thread
open PTX.Kernels.TmlFa4Fwd.Proof.NextLag PTX.Kernels.TmlFa4Fwd.Proof.Time

noncomputable section

variable {p : Params} {L : Launch} {m : Mem0} {X : Execution}

/-! ## The MMA warp's schedule-free fields (`NextLag.WarpSchedRest`) -/

section GroupMmaRest

/-- An MMA pipeline state stops only at an event that does not block. -/
private theorem wm_succ_none {g : Nat} {c : Mma.D} {e : Event} (hE : Mma.Ev p L g c e)
    (hue : ∀ f, e.kind ≠ .ub f) (hn : Mma.succ p L g c e = none) :
    e.kind.resume ≠ .blocking false := by
  obtain ⟨pc, kd⟩ := e
  obtain ⟨site, v⟩ := c
  cases site <;> simp only [Mma.Ev] at hE <;> simp only [Mma.succ] at hn <;> mma_destruct hE <;>
    simp_all [Kind.resume]

/-- An MMA lane's machine stops only at an event that does not block. -/
private theorem wm_stop_kind (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    {g k : Nat} (hg : g < L.threads) (hG : RoleGrp L .mma g) {σ : (ctl p L g).D}
    {e : Event} (hk : k ≤ (X.tr g).length) (hσ : Frame.stateAt (ctl p L) X g k = some (some σ))
    (he : X.get (g, k) = some e) (hue : ∀ f, e.kind ≠ .ub f)
    (hn : (ctl p L g).next σ e = none) : e.kind.resume ≠ .blocking false := by
  rcases σ with s | ⟨i, d⟩
  · have hE := start_ev hp hX he hue hσ
    have hx := inl_exit (R := roleCtl p L) hσ
    have hn' : Startup.succ L g s e = none :=
      Option.map_eq_none_iff.mp ((br_next_inl (R := roleCtl p L)).mp hn)
    obtain ⟨site, x1, x2, x3⟩ := s
    obtain ⟨pc, kd⟩ := e
    cases site with
    | sh j =>
      rcases j with ⟨_ | _ | _ | j, hj⟩ <;>
        first | (obtain ⟨r, ok, h⟩ := hE; simp only at h; subst h; simp [Kind.resume]) | omega
    | elect j =>
      rcases hE with ⟨inst, ld, -, h⟩ | ⟨x, h⟩
      · simp only at h; subst h; simp [Kind.resume]
      · exact absurd h (hue x)
    | init n => simp [Startup.succ] at hn'; split at hn' <;> simp at hn'
    | fence => simp [Startup.succ] at hn'
    | bar => simp [Startup.succ] at hn'
    | enter r => simp [exit] at hx
  · have hi := no_stub hp hX hg hσ
    rw [hG] at hi
    subst hi
    have hn1 := Option.map_eq_none_iff.mp ((br_next_inr (R := roleCtl p L)).mp hn)
    rcases d with s | ⟨u, c⟩
    · exfalso
      cases s
      case enter => exact TraceMma.not_enter hk hσ
      all_goals
        simp [roleCtl, Mma.M, SiteMachine.branch, Mma.S] at hn1
    · obtain ⟨t, ins, o, hat, -, hc, hf⟩ := fires hp hX he hue hσ
      have hE : Mma.Ev p L g c e := Mma.shape hp hat hc hf
      change (Mma.succ p L g c e).map _ = none at hn1
      exact wm_succ_none hE hue (Option.map_eq_none_iff.mp hn1)

/-- **`WarpSchedRest.stop` of the MMA warp.** -/
theorem wm_stop (hp : Pre p L m) (hmax : Maximal L kernel Assumptions.all m X)
    (htr : Frame.Tracked (ctl p L) X) (hub : ¬ HasUb X) {g : Nat} (hg : g < L.threads)
    (hG : RoleGrp L .mma g) (hpd : Frame.Pending L X g) :
    Frame.stateAt (ctl p L) X g (X.tr g).length ≠ none := by
  have hX := hmax.1
  intro hσ
  obtain ⟨t, hrun⟩ := Frame.run_some hX hub hpd
  obtain ⟨t1, f, hl, hout⟩ := Frame.end_dead (ctlSound hp) hg hrun hσ
  have hlen : 0 < (X.tr g).length := by
    rcases Nat.eq_zero_or_pos (X.tr g).length with h0 | h0
    · rw [h0, Frame.stateAt_zero] at hσ; cases hσ
    · exact h0
  obtain ⟨e, he⟩ := get_of_lt (X := X) (g := g) (show (X.tr g).length - 1 < (X.tr g).length by
    omega)
  have hue := Time.noUb_get hub he
  obtain ⟨σ, hσ0⟩ := followed hp hX htr he hue
  have hn : (ctl p L g).next σ e = none := by
    have h := Frame.stateAt_succ (C := ctl p L) (X := X) (g := g) he
    rw [show (X.tr g).length - 1 + 1 = (X.tr g).length by omega, hσ, hσ0] at h
    exact h.symm
  have hk := wm_stop_kind hp hX hg hG (by omega) hσ0 he hue hn
  refine no_ub_reach hmax hg (Step.Released.of_get fun q hq => ?_) hrun hl hout
  rw [he] at hq
  cases hq
  exact hk

/-! ### The templates at the MMA warp's collective sites -/

/-- A warp-collective template fires a warp collective of its static part. -/
private theorem wm_fire {pc : Nat} {m : Tmpl} {s : CollShape} (h : tmplShape m = some s) :
    ∃ e o, Fires pc m e o ∧ kindShape e.kind = some s ∧ isWarpColl e = true := by
  cases m <;> simp only [tmplShape, reduceCtorEq, Option.some.injEq] at h <;> subst h
  case shfl md a b c k => exact ⟨⟨pc, .shfl md a b c (.pred false) false⟩, _, ⟨_, _, rfl, rfl⟩,
    rfl, rfl⟩
  case elect mask k => exact ⟨⟨pc, .elect mask 0 0⟩, _, ⟨_, _, rfl, rfl⟩, rfl, rfl⟩
  case warpBar mask t => exact ⟨⟨pc, .warpBar mask 0⟩, _, ⟨_, rfl, rfl⟩, rfl, rfl⟩
  case vote mask a k => exact ⟨⟨pc, .vote mask a 0⟩, _, ⟨_, rfl, rfl⟩, rfl, rfl⟩

/-- The pipeline sites' collective test. -/
private theorem wm_mmaC_inr {g : Nat} (c : Mma.D) :
    mmaC p L g (.inr ⟨.mma, .inr ⟨(), c⟩⟩) = (Mm.coll c.site || (collSite c.site).isSome) := rfl

/-- **An MMA pipeline event that is a warp collective** is at a collective site, with a full
mask. -/
private theorem wm_ev_coll {g : Nat} {c : Mma.D} {e : Event} (hev : Mma.Ev p L g c e)
    (hw : isWarpColl e = true) :
    (Mm.coll c.site || (collSite c.site).isSome) = true ∧
      ∀ s, kindShape e.kind = some s → s.Full := by
  obtain ⟨pc, kd⟩ := e
  obtain ⟨site, v⟩ := c
  cases site <;> simp only [Mma.Ev] at hev <;> mma_destruct hev <;>
    simp_all [isWarpColl, Mm.coll, collSite, kindShape, CollShape.Full]

/-- **`WarpSchedRest.tmpl` of the MMA warp.** -/
theorem wm_tmpl (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X) {g : Nat}
    (hg : g < L.threads) (hG : RoleGrp L .mma g) {σ : (ctl p L g).D} {t : TState}
    {ins : Instr} (hσ : Frame.stateAt (ctl p L) X g (X.tr g).length = some (some σ))
    (hat : (ctl p L g).AtD σ t) (hc : kernel.code[(ctl p L g).pc σ]? = some ins)
    (hs : (tmplShape (eventTmpl Assumptions.all L g t ins.op)).isSome = true) :
    mmaC p L g σ = true ∧
      ∀ s, tmplShape (eventTmpl Assumptions.all L g t ins.op) = some s → s.Full := by
  obtain ⟨s, hs'⟩ := Option.isSome_iff_exists.mp hs
  obtain ⟨e, o, hfi, hk, hw⟩ := wm_fire (pc := (ctl p L g).pc σ) hs'
  rw [hs']
  have hw0 : warp L g ≠ 0 := by rw [ofWarp_mma hp hG]; omega
  rcases σ with s0 | ⟨i, d⟩
  · have hE : Startup.Ev L g s0 e := Startup.shape hp hat hc hfi
    have hx := inl_exit (R := roleCtl p L) hσ
    have hei := NextLag.no_ei hp hX hg hw0 hσ
    obtain ⟨site, x1, x2, x3⟩ := s0
    obtain ⟨pc, kd⟩ := e
    cases site with
    | sh j =>
      refine ⟨rfl, fun s' h' => ?_⟩
      cases h'
      rcases j with ⟨_ | _ | _ | j, hj⟩
      all_goals first
        | omega
        | (obtain ⟨r, ok, h⟩ := hE; simp only at h; subst h
           simp only [kindShape, Option.some.injEq] at hk; subst hk; trivial)
    | elect j => cases hei
    | init n => cases hei
    | fence => have h : kd = .fenceMbarInit := hE; subst h; cases hw
    | bar => have h : kd = .bar 0 none .sync := hE; subst h; cases hw
    | enter r => simp [exit] at hx
  · have hi := no_stub hp hX hg hσ
    rw [hG] at hi
    subst hi
    rcases d with s1 | ⟨u, c⟩
    · exfalso
      have hx : s1.exit = none := by
        cases s1
        · rfl
        · rfl
        · rfl
        · exact absurd hσ (fun h => TraceMma.not_enter le_rfl h)
      rcases TraceMma.start_event hp hat hc hfi hx with ⟨-, inst, h⟩ | ⟨-, h⟩ | ⟨-, bs, h⟩ <;>
        (subst h; cases hw)
    · cases u
      have hev : Mma.Ev p L g c e := Mma.shape hp hat hc hfi
      obtain ⟨hcoll, hfull⟩ := wm_ev_coll hev hw
      exact ⟨hcoll, fun s' h' => by cases h'; exact hfull _ hk⟩

/-! ### Release at a collective site -/

/-- An MMA pipeline step into a collective site is no blocking-unready event. -/
private theorem wm_succ_coll {g : Nat} {c d : Mma.D} {e : Event} (hE : Mma.Ev p L g c e)
    (hue : ∀ f, e.kind ≠ .ub f) (hn : Mma.succ p L g c e = some (some d))
    (hC : (Mm.coll d.site || (collSite d.site).isSome) = true) :
    e.kind.resume ≠ .blocking false := by
  obtain ⟨pc, kd⟩ := e
  obtain ⟨site, v⟩ := c
  cases site <;> simp only [Mma.Ev] at hE <;> mma_destruct hE <;>
    simp only [Mma.succ, Option.some.injEq] at hn <;> (try subst hn) <;>
    simp_all [Kind.resume, TcKind.resume, Mm.coll, collSite]

/-- The role's first state is no collective site. -/
private theorem wm_init_mmaC {g : Nat} (i : Role) :
    mmaC p L g (.inr ⟨i, (roleCtl p L g i).init⟩) = false := by
  cases i <;> rfl

private theorem wm_enterOf_site (s : Startup.D) : ∃ r, (Startup.enterOf s).site = .enter r := by
  unfold Startup.enterOf
  split_ifs <;> exact ⟨_, rfl⟩

/-- **A step into a collective state of an MMA lane is no blocking-unready event.** -/
private theorem wm_into_coll (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    {h k : Nat} (hh : h < L.threads) (hG : RoleGrp L .mma h) {τ0 τ : (ctl p L h).D}
    {e : Event} (hτ0 : Frame.stateAt (ctl p L) X h k = some (some τ0))
    (he : X.get (h, k) = some e) (hue : ∀ f, e.kind ≠ .ub f)
    (hn : (ctl p L h).next τ0 e = some (some τ)) (hC : mmaC p L h τ = true) :
    e.kind.resume ≠ .blocking false := by
  rcases τ0 with s | ⟨i, d0⟩
  · have hE := start_ev hp hX he hue hτ0
    obtain ⟨site, x1, x2, x3⟩ := s
    obtain ⟨pc, kd⟩ := e
    cases site with
    | sh j =>
      rcases j with ⟨_ | _ | _ | j, hj⟩
      all_goals first
        | omega
        | (obtain ⟨r, ok, h⟩ := hE; simp only at h; subst h; simp [Kind.resume])
    | elect j =>
      rcases hE with ⟨inst, ld, -, h⟩ | ⟨x, h⟩
      · simp only at h; subst h; simp [Kind.resume]
      · exact absurd h (hue x)
    | init n =>
      rcases hE with ⟨ml, c, h⟩ | ⟨x, h⟩
      · simp only at h; subst h; simp [Kind.resume]
      · exact absurd h (hue x)
    | fence =>
      have h : kd = .fenceMbarInit := hE
      subst h; simp [Kind.resume]
    | bar =>
      exfalso
      rcases τ with s' | ⟨i, d⟩
      · have h1 := (br_next_inl (R := roleCtl p L)).mp hn
        change ((some (some (Startup.enterOf ⟨.bar, x1, x2, x3⟩))).map _) = _ at h1
        simp only [Option.map_some, Option.some.injEq] at h1
        unfold SiteMachine.enter at h1
        obtain ⟨r, hr⟩ := wm_enterOf_site ⟨.bar, x1, x2, x3⟩
        split at h1
        · cases h1
        · rename_i hx
          simp [exit, hr] at hx
      · obtain ⟨-, -, -, hd⟩ := br_next_inl_inr (R := roleCtl p L) hn
        cases eq_of_heq hd
        rw [wm_init_mmaC] at hC
        cases hC
    | enter r => exact absurd (inl_exit (R := roleCtl p L) hτ0) (by simp [exit])
  · have hi := no_stub hp hX hh hτ0
    rw [hG] at hi
    subst hi
    rcases τ with s' | ⟨j, d⟩
    · exact (br_next_inr_inl (R := roleCtl p L) hn).elim
    obtain ⟨rfl, hsucc⟩ := br_next_inr_some (R := roleCtl p L) hn
    rcases d0 with s0 | ⟨u, c⟩
    · exfalso
      cases s0 <;> rcases d with s1 | ⟨u, c1⟩ <;>
        simp [roleCtl, Mma.M, SiteMachine.branch, Mma.S, SiteMachine.enter,
          Mma.Start.exit] at hsucc
      all_goals first
        | (subst_vars; simp [mmaC, Mm.coll, collSite] at hC; done)
        | (generalize (if laneOf L h = 0 then Mma.Start.wr else Mma.Start.enter) = s' at hsucc
           cases s' <;> simp at hsucc
           cases hsucc
           cases u
           simp [mmaC, Mm.coll, collSite] at hC)
    · obtain ⟨t, ins, o, hat, -, hc, hf⟩ := fires hp hX he hue hτ0
      have hE : Mma.Ev p L h c e := Mma.shape hp hat hc hf
      rcases d with s1 | ⟨u', c1⟩
      · simp [roleCtl, Mma.M, SiteMachine.branch] at hsucc
      · cases u'
        change (Mma.succ p L h c e).map _ = _ at hsucc
        rcases hx : Mma.succ p L h c e with _ | _ | d1 <;> rw [hx] at hsucc <;>
          simp only [Option.map_some, Option.map_none, reduceCtorEq, Option.some.injEq] at hsucc
        cases u
        simp only [Sum.inr.injEq] at hsucc
        cases hsucc
        exact wm_succ_coll hE hue hx hC

/-! ### Positions of the MMA warp's collective sites -/

/-- The MMA site of a scan site of the output warp. -/
@[expose] def wm_mOf : Epilogue.Site → Mma.Site
  | .down k => .down k
  | .up k j => .up k j
  | .total k => .total k
  | .vote l => .vote l
  | .pre l => .pre l
  | .tiles l => .tiles l
  | _ => .bar1

/-- The pipeline's collective places and their pcs. -/
@[expose] def wm_qL : List (Nat × Nat) :=
  [(3, 2151), (4, 2152), (10, 2214), (22, 2307), (23, 2308), (24, 2310), (30, 2361), (36, 2423),
    (37, 2425), (66, 2558), (67, 2559), (68, 2561), (74, 2599), (75, 2601), (5, 2153),
    (11, 2215), (31, 2363), (44, 2464), (25, 2311), (38, 2426), (69, 2562), (76, 2602), (7, 2205),
    (13, 2267), (15, 2271), (33, 2415), (42, 2459), (46, 2516), (48, 2520), (60, 2534),
    (62, 2538), (80, 2635), (82, 2639), (84, 2643)]

/-- The pc of the pipeline's collective place `q`. -/
@[expose] def wm_qPc (q : Nat) : Nat := ((wm_qL.find? (fun x => x.1 == q)).map Prod.snd).getD 0

theorem wm_qPc_site {s : Mma.Site} {b : Bool} (h : collSite s = some b) :
    wm_qPc s.ord = s.pc := by
  cases s <;> simp only [collSite, reduceCtorEq] at h
  all_goals (rename_i k; fin_cases k <;> rfl)

/-- The place of the pipeline's collective `o` with `nL` loop rounds. -/
@[expose] def wm_pipeQ (nL o : Nat) : Nat :=
  if o < 8 then preQ.getD o 0
  else if o - 8 < 14 * nL then loopQ.getD ((o - 8) % 14) 0
  else tailQ.getD (o - 8 - 14 * nL) 0

private theorem wm_T1 : ∀ q < 20, isCollQ q = true → c0 q < 8 ∧ preQ.getD (c0 q) 0 = q := by
  decide +kernel

private theorem wm_T2 : ∀ q < 60, 20 ≤ q → isCollQ q = true →
    8 ≤ c0 q ∧ c0 q < 22 ∧ loopQ.getD (c0 q - 8) 0 = q := by
  decide +kernel

private theorem wm_T3 : ∀ q < 100, 60 ≤ q → isCollQ q = true →
    8 ≤ c0 q ∧ c0 q < 20 ∧ tailQ.getD (c0 q - 8) 0 = q := by
  decide +kernel

theorem wm_pipeQ_eq {q r nL : Nat} (hq : q < 86) (hc : isCollQ q = true)
    (hpre : q < 20 → r = 0) (hloop : 20 ≤ q → q < 60 → r < nL) (htail : 60 ≤ q → r = nL) :
    wm_pipeQ nL (c0 q + 14 * r) = q := by
  unfold wm_pipeQ
  by_cases h20 : q < 20
  · obtain rfl := hpre h20
    obtain ⟨h1, h2⟩ := wm_T1 q h20 hc
    simp only [Nat.mul_zero, Nat.add_zero, h1, ↓reduceIte]
    exact h2
  by_cases h60 : q < 60
  · have hr := hloop (by omega) h60
    obtain ⟨h1, h2, h3⟩ := wm_T2 q h60 (by omega) hc
    simp only [show ¬ c0 q + 14 * r < 8 by omega, show c0 q + 14 * r - 8 < 14 * nL by omega,
      show (c0 q + 14 * r - 8) % 14 = c0 q - 8 by omega, ↓reduceIte]
    exact h3
  · obtain rfl := htail (by omega)
    obtain ⟨h1, h2, h3⟩ := wm_T3 q (by omega) (by omega) hc
    simp only [show ¬ c0 q + 14 * r < 8 by omega, show ¬ c0 q + 14 * r - 8 < 14 * r by omega,
      show c0 q + 14 * r - 8 - 14 * r = c0 q - 8 by omega, ↓reduceIte]
    exact h3

/-- **The pc of an MMA lane's collective with `n` collectives before it.** -/
@[expose] def wm_pcOf (p : Params) (L : Launch) (c n : Nat) : Nat :=
  if h : n < 3 then (Startup.Site.sh ⟨n, h⟩).pc
  else if n = 3 then 1916
  else if n - 4 < TraceScan.passLen p c false then
    (wm_mOf (ge_scanSite p c false (n - 4))).pc
  else if n - 4 - TraceScan.passLen p c false < 20 + 14 * TraceScanMma.nLoopC p L c then
    wm_qPc (wm_pipeQ (TraceScanMma.nLoopC p L c) (n - 4 - TraceScan.passLen p c false))
  else (wm_mOf (ge_scanSite p c true
    (n - 4 - TraceScan.passLen p c false - (20 + 14 * TraceScanMma.nLoopC p L c)))).pc

/-- **The MMA lane's collectives in all**: the first pass's end, or with a tile the second's. -/
@[expose] def wm_tot (p : Params) (L : Launch) (c : Nat) : Nat :=
  if TraceScan.picks p c = true then
    4 + TraceScan.passLen p c false + (20 + 14 * TraceScanMma.nLoopC p L c) +
      TraceScan.passLen p c true
  else 4 + TraceScan.passLen p c false

/-! ### The code at the collective sites -/

/-- The pcs of the MMA warp's shuffles and ballots (the startup's included). -/
@[expose] def wm_pcs : List Nat :=
  [25, 34, 35, 1916, 1941, 2001, 2654, 2709, 1960, 1964, 1968, 1972, 1976, 2022, 2025, 2028,
    2031, 2034, 2673, 2676, 2679, 2682, 2685, 2730, 2733, 2736, 2739, 2742, 1980, 2037, 2688,
    2745, 2756, 2050, 2761, 2057, 2762, 2061, 2151, 2152, 2214, 2307, 2308, 2310, 2361, 2423,
    2425, 2558, 2559, 2561, 2599, 2601]

private theorem wm_pcsCode : wm_pcs.all (fun pc => match kernel.code[pc]? with
    | some ins => ge_collIns ins
    | none => false) = true := by kernel_rfl

private theorem wm_code {pc : Nat} (hm : pc ∈ wm_pcs) {ins : Instr}
    (hc : kernel.code[pc]? = some ins) : ge_collIns ins = true := by
  have h := List.all_eq_true.mp wm_pcsCode pc hm
  rw [hc] at h
  exact h

private theorem wm_collIns_tmpl {A : List Assumption} {g : Nat} {t : TState} {ins : Instr}
    (h : ge_collIns ins = true) :
    (∃ s, tmplShape (eventTmpl A L g t ins.op) = some s) ∨
      ∃ f, eventTmpl A L g t ins.op = .ub f := by
  obtain ⟨gd, op⟩ := ins
  cases op <;> simp only [ge_collIns, Bool.false_eq_true] at h
  rename_i w
  simp only [eventTmpl, warpTmpl]
  split
  case h_1 =>
    unfold shflTmpl
    split
    · split_ifs <;> simp [tmplShape]
    all_goals simp
  case h_2 =>
    unfold voteTmpl
    split
    · split_ifs <;> simp [tmplShape]
    all_goals simp
  all_goals first | exact .inr ⟨_, rfl⟩ | (exfalso; simp_all)

/-- An `elect.sync` over the full warp into a predicate. -/
@[expose] def wm_isElect : Instr → Bool
  | ⟨_, .warp ⟨.elect, none, [_, some _], [], some (.imm x)⟩⟩ => x == -1
  | _ => false

/-- The pcs of the MMA warp's elections. -/
@[expose] def wm_epcs : List Nat :=
  [2153, 2215, 2363, 2464, 2311, 2426, 2562, 2602, 2205, 2267, 2271, 2415, 2459, 2516, 2520,
    2534, 2538, 2635, 2639, 2643]

private theorem wm_epcsCode : wm_epcs.all (fun pc => match kernel.code[pc]? with
    | some ins => wm_isElect ins
    | none => false) = true := by kernel_rfl

private theorem wm_ecode {pc : Nat} (hm : pc ∈ wm_epcs) {ins : Instr}
    (hc : kernel.code[pc]? = some ins) : wm_isElect ins = true := by
  have h := List.all_eq_true.mp wm_epcsCode pc hm
  rw [hc] at h
  exact h

/-- A full-warp election's template is an election over the full mask. -/
private theorem wm_elect_tmpl {A : List Assumption} {g : Nat} {t : TState} {ins : Instr}
    (h : wm_isElect ins = true) :
    tmplShape (eventTmpl A L g t ins.op) = some (.elect 4294967295) := by
  have hl : laneOf L g < 32 := by unfold laneOf; omega
  have hm : electMember 4294967295 (laneOf L g) := full_member hl
  unfold wm_isElect at h
  split at h
  · rename_i gd d0 d x
    simp only [beq_iff_eq] at h
    subst h
    simp [eventTmpl, warpTmpl, WarpInstr.rule, electTmpl, readBits, tmplShape]
    have ht : (truncBits 32 (18446744073709551615#64)).toNat = 4294967295 := by decide
    simp only [pure, Except.pure, ht, hm, ↓reduceIte]
  · cases h

/-- The pcs of the MMA warp's collective sites. -/
private theorem wm_site_pc {s : Mma.Site} :
    (Mm.coll s = true ∨ collSite s = some true → s.pc ∈ wm_pcs) ∧
      (collSite s = some false → s.pc ∈ wm_epcs) := by
  cases s <;> simp only [Mm.coll, collSite, reduceCtorEq, Bool.false_eq_true, false_or,
    or_false, Option.some.injEq, Bool.true_eq_false, forall_const, and_true, true_and,
    and_self, IsEmpty.forall_iff]
  all_goals first
    | decide
    | (rename_i k; cases k <;> decide)
    | (rename_i k j; cases k <;> fin_cases j <;> decide)
    | (rename_i k; fin_cases k <;> decide)

/-! ### The static part and pc at a collective end site -/

/-- An MMA lane's collectives before a startup state: its shuffles. -/
private theorem wm_start_counts (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (ht : Frame.Tracked (ctl p L) X) (hub : ¬ HasUb X) {g k : Nat} (hg : g < L.threads)
    (hw : Role.ofWarp (warp L g) = .mma) {s : Startup.D}
    (hσ : Frame.stateAt (ctl p L) X g k = some (some (.inl s))) :
    NextLag.ncoll X g k = TraceScan.shc X g k := by
  have hw0 : warp L g ≠ 0 := by rw [ofWarp_mma hp hw]; omega
  have hc := mma_counts hp hX ht hub hg hw k
  have hv := NextLag.start_vtc hp hX hg hσ
  have hel : ((X.tr g).take k).countP isElF = 0 := by
    apply countP_zero
    intro j hj e' he'
    obtain ⟨s', hσ'⟩ := inl_le (R := roleCtl p L) hσ hj.le
    exact (start_kind0 hp hX hub hg hw0 hσ' he').2.1
  rw [countP_elF (L := L) g] at hel
  change NextLag.ncoll X g k = _ at hc
  simp only [TraceScan.vtc] at hv hc
  omega

open TraceSched TraceScanMma in
/-- **A warp collective an MMA pipeline state fires** has the static part `mmaF` of the lane's
count (`mma_role` at a state, the event not yet recorded). -/
private theorem wm_role (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (hub : ¬ HasUb X) {S : CollSched L} (hS : MmaSched p L S) {g : Nat} (hg : g < L.threads)
    (hw : Role.ofWarp (warp L g) = .mma) (hrb : ∀ k, RecvBefore L X S g k) {k : Nat}
    (hk : k ≤ (X.tr g).length) {c : Mma.D} {e : Event}
    (hσ : Frame.stateAt (ctl p L) X g k = some (some (.inr ⟨.mma, .inr ⟨(), c⟩⟩)))
    (hev : Mma.Ev p L g c e) (hnu : ∀ f, e.kind ≠ .ub f) (hc : isWarpColl e = true) :
    kindShape e.kind = some (mmaF p L (NextLag.wkey L g) (TraceScan.shc X g k +
      TraceScan.vtc X g k + (((X.tr g).take k).countP (Mma.cls L g .won) +
        ((X.tr g).take k).countP (Mma.cls L g .lost)))) := by
  have hno : TraceMma.NoUb X g k := fun _ _ _ he => noUb_get hub he
  obtain ⟨hMF, hps, -⟩ := Agree.mmaFits hp hX hub hS hg hw hk hσ (hrb k)
  obtain ⟨r, w, hQ, -, -, -⟩ := TraceMma.ledger hp hX hg hk hσ hno
  have hE : ((X.tr g).take k).countP (Mma.cls L g .won) +
      ((X.tr g).take k).countP (Mma.cls L g .lost) = Mma.electAll c.site.ord r := by
    rw [hQ.won, hQ.lost]; split <;> omega
  have hN : nLoop p L g = nLoopC p L (g / L.block) := nLoop_cta hp
  rw [hE]
  change kindShape e.kind = some (mmaF p L (g / L.block, warp L g) _)
  by_cases hea : c.site.early = true
  · simp only [MFits, hea, ↓reduceIte] at hMF
    obtain ⟨h3, h0⟩ := hMF
    rcases early_of hea with hs | hs | hs
    · exfalso; obtain ⟨pc, kd⟩ := e; simp only [Mma.Ev, hs] at hev
      subst hev; cases hc
    · exfalso; obtain ⟨pc, kd⟩ := e; simp only [Mma.Ev, hs] at hev
      rcases hev with ⟨_, _, h⟩ | ⟨f, h⟩ <;> (subst h; cases hc)
    · have hr0 : r = 0 := hQ.pre (by rw [hs]; decide)
      subst hr0
      obtain ⟨pc, kd⟩ := e
      simp only [Mma.Ev, hs] at hev
      obtain ⟨recv, ok, h⟩ := hev
      subst h
      rw [hs]
      rw [h3, h0]
      rfl
  have hea' : c.site.early = false := by simpa using hea
  simp only [MFits, hea', Bool.false_eq_true, ↓reduceIte] at hMF
  obtain ⟨ns', hns, hF, hu⟩ := hMF
  by_cases hpi : c.site.pipe = true
  · have hsr : piS c.site = .ready 0 := piS_pipe hpi
    have hlen := ready_len hp hF hsr
    have hoff : off p L g c = 1 + c.v.ps := by
      simp [off, (pipe_early hpi).2, hpi]
    obtain ⟨hB, -⟩ := blocks_eq hp hF hsr (hu hpi)
    have hB' : Mma.Bs p L g c.v = mmaBlocks p L g := by simp only [Mma.Bs, mmaBlocks, hB]
    obtain ⟨b, hb, hshape⟩ := pipe_coll hpi hev hnu hc
    have hq := coll_ord_lt hb
    have hloop : 20 ≤ c.site.ord → c.site.ord < 60 → r < nLoopC p L (g / L.block) := by
      intro h1 h2
      have := (hQ.loop ⟨h1, h2⟩).1
      rw [hB'] at this
      rw [← hN]; exact nLoop_loop this
    have htail : 60 ≤ c.site.ord → r = nLoopC p L (g / L.block) := by
      intro h1
      have := hQ.tail ⟨h1, hq⟩
      rw [hB'] at this
      rw [← hN]; exact (nLoop_tail this).symm
    obtain ⟨hlt, hpb⟩ := pipe_idx hb hQ.pre hloop htail
    rw [hshape, hns, hoff, hQ.ps,
      show ns' + (1 + Mma.shAt c.site.ord r) + TraceScan.vtc X g k + Mma.electAll c.site.ord r =
        4 + TraceScan.passLen p (g / L.block) false +
          (Mma.shAt c.site.ord r + Mma.electAll c.site.ord r) by omega,
      mmaF_pipe (key := (g / L.block, warp L g)) hlt]
    unfold pipeS
    rw [hpb]
  · have hpi' : c.site.pipe = false := by simpa using hpi
    obtain ⟨hevE, hlate, hord⟩ := scan_ev hpi' hea' hev hnu hc
    obtain ⟨o, h1, h2, hshape⟩ := scan_pos hp hF hevE hc
    simp only [pi_site, hlate] at h1 h2 hshape
    rw [hshape, hns]
    cases hl : c.site.late
    · simp only [hl, Bool.false_eq_true, ↓reduceIte] at hord
      have hr0 : r = 0 := hQ.pre (by rw [hord]; decide)
      subst hr0
      obtain ⟨h1a, h1b⟩ := h1 hl
      have hoff : off p L g c = 1 := by simp [off, hl, hpi']
      rw [hoff, hord]
      have he0 : Mma.electAll 0 0 = 0 := by decide
      rw [he0, show ns' + 1 + TraceScan.vtc X g k + 0 = 4 + o by omega]
      exact congrArg some (mmaF_first (key := (g / L.block, warp L g)) h1b).symm
    · simp only [hl, ↓reduceIte] at hord
      have h1a := h2 hl
      have hoff : off p L g c = 1 + pipeLen p L g := by simp [off, hl]
      have hps' := hps hl
      have hsh := hQ.ps
      rw [hord] at hsh
      have hsh' : Mma.shAt 100 r = 8 + 6 * r := by
        simp [Mma.shAt, Mma.pq]; omega
      have hel : Mma.electAll 100 r = 12 + 8 * r := by
        simp [Mma.electAll, Mma.pq]; omega
      have hrn : r = nLoopC p L (g / L.block) := by
        unfold pipeLen at hps'; omega
      rw [hoff, hord, hel]
      unfold pipeLen at hps' ⊢
      rw [show ns' + (1 + (3 + 6 * nLoop p L g + 5)) + TraceScan.vtc X g k + (12 + 8 * r) =
        4 + TraceScan.passLen p (g / L.block) false +
          (20 + 14 * nLoopC p L (g / L.block)) + o by rw [← hN]; omega,
        mmaF_late (key := (g / L.block, warp L g))]

/-- No undefined behaviour at a shuffle or ballot site of the MMA pipeline machine. -/
private theorem wm_ev_noub {g : Nat} {c : Mma.D} {pc : Nat} {f : Fault}
    (hev : Mma.Ev p L g c ⟨pc, .ub f⟩) (hs : Mm.coll c.site = true ∨ collSite c.site = some true) :
    False := by
  obtain ⟨site, v⟩ := c
  cases site <;> simp only [Mm.coll, collSite, reduceCtorEq, Bool.false_eq_true, false_or,
    or_false, Option.some.injEq] at hs <;> simp [Mma.Ev] at hev

/-- **The template at an MMA pipeline-machine collective end site** has the static part `mmaF`
of the lane's count. -/
private theorem wm_tshape (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (hub : ¬ HasUb X) {S : TraceSched.CollSched L} (hS : TraceScanMma.MmaSched p L S) {g : Nat}
    (hg : g < L.threads) (hw : Role.ofWarp (warp L g) = .mma)
    (hrb : ∀ k, TraceSched.RecvBefore L X S g k) {c : Mma.D} {t : TState} {ins : Instr}
    (hσ : Frame.stateAt (ctl p L) X g (X.tr g).length =
      some (some (.inr ⟨.mma, .inr ⟨(), c⟩⟩)))
    (hC : (Mm.coll c.site || (collSite c.site).isSome) = true)
    (hat : (ctl p L g).AtD (.inr ⟨.mma, .inr ⟨(), c⟩⟩) t)
    (hcd : kernel.code[(ctl p L g).pc (.inr ⟨.mma, .inr ⟨(), c⟩⟩)]? = some ins) :
    tmplShape (eventTmpl Assumptions.all L g t ins.op) =
      some (mmaF p L (NextLag.wkey L g) (TraceScan.shc X g (X.tr g).length +
        TraceScan.vtc X g (X.tr g).length +
        (((X.tr g).take (X.tr g).length).countP (Mma.cls L g .won) +
          ((X.tr g).take (X.tr g).length).countP (Mma.cls L g .lost)))) := by
  have hpc : (ctl p L g).pc (.inr ⟨.mma, .inr ⟨(), c⟩⟩) = c.site.pc := rfl
  rw [hpc] at hcd
  have hnoub : ∀ f, eventTmpl Assumptions.all L g t ins.op = .ub f →
      Mm.coll c.site = true ∨ collSite c.site = some true → False := by
    intro f hf hs
    have hfi : Fires c.site.pc (eventTmpl Assumptions.all L g t ins.op)
        ⟨c.site.pc, .ub f⟩ none := by rw [hf]; exact ⟨rfl, rfl⟩
    exact wm_ev_noub (Mma.shape hp hat hcd hfi) hs
  obtain ⟨s, hs⟩ : ∃ s, tmplShape (eventTmpl Assumptions.all L g t ins.op) = some s := by
    cases hb : collSite c.site with
    | some b =>
      cases b
      · exact ⟨_, wm_elect_tmpl (wm_ecode (wm_site_pc.2 hb) hcd)⟩
      · rcases wm_collIns_tmpl (A := Assumptions.all) (L := L) (g := g) (t := t)
          (wm_code (wm_site_pc.1 (.inr hb)) hcd) with ⟨s, hs⟩ | ⟨f, hf⟩
        · exact ⟨s, hs⟩
        · exact (hnoub f hf (.inr hb)).elim
    | none =>
      have hm : Mm.coll c.site = true := by simpa [hb] using hC
      rcases wm_collIns_tmpl (A := Assumptions.all) (L := L) (g := g) (t := t)
        (wm_code (wm_site_pc.1 (.inl hm)) hcd) with ⟨s, hs⟩ | ⟨f, hf⟩
      · exact ⟨s, hs⟩
      · exact (hnoub f hf (.inl hm)).elim
  obtain ⟨e, o, hfi, hk, hw'⟩ := wm_fire (pc := c.site.pc) hs
  have hev : Mma.Ev p L g c e := Mma.shape hp hat hcd hfi
  have hnu : ∀ f, e.kind ≠ .ub f := by
    intro f h; rw [h] at hk; simp [kindShape] at hk
  rw [hs, ← hk]
  exact wm_role hp hX hub hS hg hw hrb le_rfl hσ hev hnu hw'

/-! ### The scan sites -/

private theorem wm_scan_eq {c : Nat} {k : Epilogue.Scan} {r : Nat}
    (h : TraceScan.ScanRound p c k r) : ge_scanSite.ge_scan k.late r = k := by
  obtain ⟨-, hr⟩ := h
  cases k <;> by_cases h0 : r = 0 <;> simp_all [ge_scanSite.ge_scan, Epilogue.Scan.late]

/-- **The position of a collective site** of a state holding the reference values: in pass
`late`, at offset `o` of the pass, at the site `ge_scanSite`. -/
private theorem wm_coll_pos (hp : Pre p L m) {g : Nat} {d : Epilogue.D} {ns nv : Nat}
    (hF : TraceScan.Fits p L g d ns nv) (hc : Out.coll d.site = true) :
    ∃ late n0 v0 o, TraceScan.PassStart p (g / L.block) late n0 v0 ∧ ns + nv = n0 + v0 + o ∧
      o < TraceScan.passLen p (g / L.block) late ∧
      d.site = ge_scanSite p (g / L.block) late o := by
  have round : ∀ {k : Epilogue.Scan} {r j : Nat}, TraceScan.ScanRound p (g / L.block) k r →
      j < 7 → 7 * r + j < 7 * (TraceScan.endR p (g / L.block) k.late + 1) ∧
        7 * r + j < TraceScan.passLen p (g / L.block) k.late := by
    intro k r j hR hj
    have h1 := hR.1.le_end (TraceScan.end_endR hp (c := g / L.block) (late := k.late))
    have h2 := NextLag.pl_reached hp hR.1
    omega
  cases hs : d.site <;> simp only [Out.coll, hs, Epilogue.Site.shfl, Epilogue.Site.ballot,
    Bool.false_eq_true, Bool.or_false, Bool.false_or] at hc <;>
    simp only [TraceScan.Fits, hs] at hF
  case down k =>
    obtain ⟨r, n0, v0, hP, hR, h1, h2, -⟩ := hF
    obtain ⟨hlt, hpl⟩ := round (j := 0) hR (by omega)
    refine ⟨k.late, n0, v0, 7 * r + 0, hP, by omega, hpl, ?_⟩
    unfold ge_scanSite
    simp only [hlt, ↓reduceIte, show (7 * r + 0) % 7 = 0 by omega,
      show (7 * r + 0) / 7 = r by omega, wm_scan_eq hR]
  case up k j =>
    obtain ⟨r, n0, v0, hP, hR, h1, h2, -⟩ := hF
    obtain ⟨hlt, hpl⟩ := round (j := 1 + j.val) hR (by omega)
    refine ⟨k.late, n0, v0, 7 * r + (1 + j.val), hP, by omega, hpl, ?_⟩
    unfold ge_scanSite
    have hm : (7 * r + (1 + j.val)) % 7 = 1 + j.val := by omega
    simp only [hlt, ↓reduceIte, hm, show 1 + j.val ≠ 0 by omega, show 1 + j.val < 6 by omega,
      dite_true, show (7 * r + (1 + j.val)) / 7 = r by omega, wm_scan_eq hR,
      Epilogue.Site.up.injEq, true_and]
    ext; simp
  case total k =>
    obtain ⟨r, n0, v0, hP, hR, h1, h2, -⟩ := hF
    obtain ⟨hlt, hpl⟩ := round (j := 6) hR (by omega)
    refine ⟨k.late, n0, v0, 7 * r + 6, hP, by omega, hpl, ?_⟩
    unfold ge_scanSite
    simp only [hlt, ↓reduceIte, show (7 * r + 6) % 7 = 6 by omega, show (6 : Nat) ≠ 0 by omega,
      show ¬ (6 : Nat) < 6 by omega, dite_false, show (7 * r + 6) / 7 = r by omega,
      wm_scan_eq hR]
  case vote late =>
    obtain ⟨R, n0, v0, hP, hE, h1, h2, -⟩ := hF
    obtain rfl := (TraceScan.endR_eq hp hE.1).symm
    have hl := NextLag.pl_vote hp hE.1 hE.2.2.2.2
    refine ⟨late, n0, v0, 7 * (TraceScan.endR p (g / L.block) late + 1), hP, by omega,
      by omega, ?_⟩
    unfold ge_scanSite
    simp
  case pre late =>
    obtain ⟨R, n0, v0, hP, hE, h1, h2, -, hB, hb⟩ := hF
    obtain rfl := (TraceScan.endR_eq hp hE.1).symm
    have hl := NextLag.pl_vote hp hE.1 hE.2.2.2.2
    have hbal := hB.unique (TraceScan.balOf_balv _)
    rw [hbal] at hb
    have hs1 := TraceScan.selN_pos (TraceScan.balv p (g / L.block) late
      (TraceScan.endR p (g / L.block) late))
    refine ⟨late, n0, v0, 7 * (TraceScan.endR p (g / L.block) late + 1) + 1, hP, by omega,
      by omega, ?_⟩
    unfold ge_scanSite
    simp [hb]
  case tiles late =>
    obtain ⟨R, n0, v0, hP, hE, h1, h2, -, hB, -⟩ := hF
    obtain rfl := (TraceScan.endR_eq hp hE.1).symm
    have hl := NextLag.pl_vote hp hE.1 hE.2.2.2.2
    have hbal := hB.unique (TraceScan.balOf_balv _)
    rw [hbal] at h1
    have hs1 := TraceScan.selN_pos (TraceScan.balv p (g / L.block) late
      (TraceScan.endR p (g / L.block) late))
    refine ⟨late, n0, v0, 7 * (TraceScan.endR p (g / L.block) late + 1) +
      TraceScan.selN (TraceScan.balv p (g / L.block) late (TraceScan.endR p (g / L.block) late)),
      hP, by omega, by omega, ?_⟩
    unfold ge_scanSite
    unfold TraceScan.selN at hs1 ⊢
    split_ifs at hs1 ⊢ <;> simp_all

/-- The MMA scan sites against the output warp's. -/
private theorem wm_scan_facts {s : Mma.Site} (hc : Mm.coll s = true) (hea : s.early = false) :
    Out.coll (TraceScanMma.piS s) = true ∧ wm_mOf (TraceScanMma.piS s) = s ∧
      TraceScan.Corr.eLate (TraceScanMma.piS s) = s.late := by
  cases s <;> simp only [Mm.coll, Mma.Site.early, Bool.false_eq_true, reduceCtorEq] at hc hea <;>
    simp [TraceScanMma.piS, Out.coll, Epilogue.Site.shfl, Epilogue.Site.ballot, wm_mOf,
      TraceScan.Corr.eLate, Mma.Site.late, TraceScanMma.scanLate_eq]

private theorem wm_eLate (p : Params) (c : Nat) (late : Bool) (o : Nat) :
    TraceScan.Corr.eLate (ge_scanSite p c late o) = late := by
  unfold ge_scanSite
  cases late <;> split_ifs <;>
    simp [TraceScan.Corr.eLate, ge_scanSite.ge_scan, Epilogue.Scan.late] <;> split_ifs <;> rfl

/-! ### The MMA lane at a collective end site -/

open TraceSched TraceScanMma in
/-- **An MMA lane at a collective end site**: its pc is `wm_pcOf` of its count of collectives,
its template's static part `mmaF` of it, and the count is below `wm_tot`. -/
private theorem wm_end (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (htr : Frame.Tracked (ctl p L) X) (hub : ¬ HasUb X) {S : CollSched L} (hS : MmaSched p L S)
    {x : Nat} (hx : x < L.threads) (hG : RoleGrp L .mma x) (hrb : ∀ k, RecvBefore L X S x k)
    {σ : (ctl p L x).D}
    (hσ : Frame.stateAt (ctl p L) X x (X.tr x).length = some (some σ))
    (hC : mmaC p L x σ = true) :
    (ctl p L x).pc σ = wm_pcOf p L (x / L.block) (ncoll X x (X.tr x).length) ∧
      (∀ t, (ctl p L x).AtD σ t → ∀ ins, kernel.code[(ctl p L x).pc σ]? = some ins →
        tmplShape (eventTmpl Assumptions.all L x t ins.op) =
          some (mmaF p L (NextLag.wkey L x) (ncoll X x (X.tr x).length))) ∧
      ncoll X x (X.tr x).length < wm_tot p L (x / L.block) := by
  have hw0 : warp L x ≠ 0 := by rw [ofWarp_mma hp hG]; omega
  have htot : 4 + TraceScan.passLen p (x / L.block) false ≤ wm_tot p L (x / L.block) := by
    unfold wm_tot; split <;> omega
  rcases σ with s0 | ⟨i, d⟩
  · have hx3 := inl_exit (R := roleCtl p L) hσ
    have hei := NextLag.no_ei hp hX hx hw0 hσ
    have hnc := wm_start_counts hp hX htr hub hx hG hσ
    obtain ⟨site, x1, x2, x3⟩ := s0
    cases site with
    | sh j =>
      have hsh : TraceScan.shc X x (X.tr x).length = j.val := (words hp hX hx hσ).2.2.2 j rfl
      rw [hnc, hsh]
      have hpc : wm_pcOf p L (x / L.block) j.val = (Startup.Site.sh j).pc := by
        unfold wm_pcOf; simp [j.isLt]
      refine ⟨hpc.symm, fun t hat ins hc => ?_, by have := j.isLt; omega⟩
      rw [mmaF_lt4 _ (by have := j.isLt; omega)]
      have hm : (Startup.Site.sh j).pc ∈ wm_pcs := by fin_cases j <;> decide
      rcases wm_collIns_tmpl (A := Assumptions.all) (L := L) (g := x) (t := t)
        (wm_code hm hc) with ⟨s, hs⟩ | ⟨f, hf⟩
      · obtain ⟨e, o, hfi, hk, -⟩ := wm_fire (pc := (Startup.Site.sh j).pc) hs
        have hE : Startup.Ev L x ⟨.sh j, x1, x2, x3⟩ e := Startup.shape hp hat hc hfi
        obtain ⟨pc, kd⟩ := e
        rw [hs]
        rcases j with ⟨_ | _ | _ | j, hj⟩
        all_goals first
          | omega
          | (obtain ⟨r, ok, h⟩ := hE; simp only at h; subst h
             simp only [kindShape] at hk; exact hk.symm)
      · have hfi : Fires (Startup.Site.sh j).pc (eventTmpl Assumptions.all L x t ins.op)
            ⟨(Startup.Site.sh j).pc, .ub f⟩ none := by rw [hf]; exact ⟨rfl, rfl⟩
        have hE : Startup.Ev L x ⟨.sh j, x1, x2, x3⟩ _ := Startup.shape hp hat hc hfi
        exfalso
        rcases j with ⟨_ | _ | _ | j, hj⟩
        all_goals first
          | omega
          | (obtain ⟨r, ok, h⟩ := hE; cases h)
    | elect j => cases hei
    | init n => cases hei
    | fence => simp [mmaC] at hC
    | bar => simp [mmaC] at hC
    | enter r => simp [exit] at hx3
  have hi := no_stub hp hX hx hσ
  rw [hG] at hi
  subst hi
  rcases d with s1 | ⟨u, c⟩
  · simp [mmaC] at hC
  cases u
  have hC' : (Mm.coll c.site || (collSite c.site).isSome) = true := hC
  have hcnt := mma_counts hp hX htr hub hx hG (X.tr x).length
  change ncoll X x (X.tr x).length = _ at hcnt
  have hpcd : (ctl p L x).pc (.inr ⟨.mma, .inr ⟨(), c⟩⟩) = c.site.pc := rfl
  have hno : TraceMma.NoUb X x (X.tr x).length := fun _ _ _ he => noUb_get hub he
  obtain ⟨hMF, hps, -⟩ := Agree.mmaFits hp hX hub hS hx hG le_rfl hσ (hrb _)
  obtain ⟨r, w, hQ, -, -, -⟩ := TraceMma.ledger hp hX hx le_rfl hσ hno
  have hE : ((X.tr x).take (X.tr x).length).countP (Mma.cls L x .won) +
      ((X.tr x).take (X.tr x).length).countP (Mma.cls L x .lost) =
        Mma.electAll c.site.ord r := by
    rw [hQ.won, hQ.lost]; split <;> omega
  have hN : nLoop p L x = nLoopC p L (x / L.block) := nLoop_cta hp
  suffices key : c.site.pc = wm_pcOf p L (x / L.block) (TraceScan.shc X x (X.tr x).length +
      TraceScan.vtc X x (X.tr x).length + Mma.electAll c.site.ord r) ∧
      TraceScan.shc X x (X.tr x).length + TraceScan.vtc X x (X.tr x).length +
        Mma.electAll c.site.ord r < wm_tot p L (x / L.block) by
    refine ⟨by rw [hpcd, hcnt, hE]; exact key.1,
      fun t hat ins hc => by rw [wm_tshape hp hX hub hS hx hG hrb hσ hC' hat hc, hcnt],
      by rw [hcnt, hE]; exact key.2⟩
  by_cases hea : c.site.early = true
  · simp only [MFits, hea, ↓reduceIte] at hMF
    obtain ⟨h3, h0⟩ := hMF
    rcases early_of hea with hs | hs | hs
    · simp [hs, Mm.coll, collSite] at hC'
    · simp [hs, Mm.coll, collSite] at hC'
    · have hr0 : r = 0 := hQ.pre (by rw [hs]; decide)
      subst hr0
      rw [hs, h3, h0, show Mma.electAll (Mma.Site.ord .bcast) 0 = 0 by decide]
      refine ⟨?_, by omega⟩
      unfold wm_pcOf
      simp [Mma.Site.pc]
  have hea' : c.site.early = false := by simpa using hea
  simp only [MFits, hea', Bool.false_eq_true, ↓reduceIte] at hMF
  obtain ⟨ns', hns, hF, hu⟩ := hMF
  rw [hns]
  by_cases hpi : c.site.pipe = true
  · have hsr : piS c.site = .ready 0 := piS_pipe hpi
    have hlen := ready_len hp hF hsr
    have hpk : TraceScan.picks p (x / L.block) = true := by
      have hF' := hF
      simp only [TraceScan.Fits, pi_site, hsr] at hF'
      obtain ⟨R, bal, ⟨⟨hPk, -⟩, -, -⟩, -, -⟩ := hF'
      exact (TraceScan.picked_eq hp hPk).2.2
    have hoff : off p L x c = 1 + c.v.ps := by
      simp [off, (pipe_early hpi).2, hpi]
    obtain ⟨hB, -⟩ := blocks_eq hp hF hsr (hu hpi)
    have hB' : Mma.Bs p L x c.v = mmaBlocks p L x := by simp only [Mma.Bs, mmaBlocks, hB]
    have hmc : Mm.coll c.site = false := by
      obtain ⟨site, v⟩ := c
      cases site <;> simp_all [Mma.Site.pipe, Mm.coll]
    obtain ⟨b, hb⟩ : ∃ b, collSite c.site = some b := by
      rw [hmc, Bool.false_or] at hC'
      exact Option.isSome_iff_exists.mp hC'
    have hq := coll_ord_lt hb
    have hloop : 20 ≤ c.site.ord → c.site.ord < 60 → r < nLoopC p L (x / L.block) := by
      intro h1 h2
      have := (hQ.loop ⟨h1, h2⟩).1
      rw [hB'] at this
      rw [← hN]; exact nLoop_loop this
    have htail : 60 ≤ c.site.ord → r = nLoopC p L (x / L.block) := by
      intro h1
      have := hQ.tail ⟨h1, hq⟩
      rw [hB'] at this
      rw [← hN]; exact (nLoop_tail this).symm
    obtain ⟨hlt, -⟩ := pipe_idx hb hQ.pre hloop htail
    rw [gm_idx_lin] at hlt
    have hps0 := hQ.ps
    have hidx := gm_idx_lin c.site.ord r
    obtain ⟨h86, hcq⟩ := gm_pipe_site hpi
    rw [hb] at hcq
    have hn : ns' + off p L x c + TraceScan.vtc X x (X.tr x).length +
        Mma.electAll c.site.ord r =
        4 + TraceScan.passLen p (x / L.block) false + (c0 c.site.ord + 14 * r) := by
      rw [hoff, hps0]; omega
    rw [hn]
    refine ⟨?_, ?_⟩
    · unfold wm_pcOf
      simp only [show ¬ 4 + TraceScan.passLen p (x / L.block) false + (c0 c.site.ord + 14 * r) < 3
          by omega, dite_false,
        show 4 + TraceScan.passLen p (x / L.block) false + (c0 c.site.ord + 14 * r) ≠ 3 by omega,
        ↓reduceIte,
        show ¬ 4 + TraceScan.passLen p (x / L.block) false + (c0 c.site.ord + 14 * r) - 4 <
          TraceScan.passLen p (x / L.block) false by omega,
        show 4 + TraceScan.passLen p (x / L.block) false + (c0 c.site.ord + 14 * r) - 4 -
          TraceScan.passLen p (x / L.block) false = c0 c.site.ord + 14 * r by omega, hlt]
      rw [wm_pipeQ_eq h86 hcq.symm hQ.pre hloop htail, wm_qPc_site hb]
    · unfold wm_tot
      rw [hpk]
      simp only [↓reduceIte]
      omega
  have hpi' : c.site.pipe = false := by simpa using hpi
  have hcs : collSite c.site = none := by
    obtain ⟨site, v⟩ := c
    cases site <;> simp_all [Mma.Site.pipe, collSite]
  have hCm : Mm.coll c.site = true := by simpa [hcs] using hC'
  obtain ⟨hOc, hmOf, hlate⟩ := wm_scan_facts hCm hea'
  obtain ⟨late, n0, v0, o, hP, hn, ho, hsite⟩ := wm_coll_pos hp hF (by rw [pi_site]; exact hOc)
  rw [pi_site] at hsite
  have hl : c.site.late = late := by rw [← hlate, hsite, wm_eLate]
  have hpc : c.site.pc = (wm_mOf (ge_scanSite p (x / L.block) late o)).pc := by
    rw [← hsite, hmOf]
  have hord := gm_ord hpi'
  rw [hpc]
  cases late
  · rw [hl] at hord
    simp only [Bool.false_eq_true, ↓reduceIte] at hord
    have hr0 : r = 0 := hQ.pre (by rw [hord]; decide)
    subst hr0
    obtain ⟨rfl, rfl⟩ := NextLag.pl_start1 hP
    have hoff : off p L x c = 1 := by simp [off, hl, hpi']
    rw [hoff, hord, show Mma.electAll 0 0 = 0 by decide,
      show ns' + 1 + TraceScan.vtc X x (X.tr x).length + 0 = 4 + o by omega]
    refine ⟨?_, by omega⟩
    unfold wm_pcOf
    simp only [show ¬ 4 + o < 3 by omega, dite_false, show 4 + o ≠ 3 by omega, ↓reduceIte,
      show 4 + o - 4 = o by omega, ho]
  · rw [hl] at hord
    simp only [↓reduceIte] at hord
    have hoff : off p L x c = 1 + pipeLen p L x := by simp [off, hl]
    have hps' := hps hl
    have hsh0 := hQ.ps
    rw [hord] at hsh0
    have hsh' : Mma.shAt 100 r = 8 + 6 * r := by
      simp [Mma.shAt, Mma.pq]; omega
    have hel : Mma.electAll 100 r = 12 + 8 * r := by
      simp [Mma.electAll, Mma.pq]; omega
    have hrn : r = nLoopC p L (x / L.block) := by
      unfold pipeLen at hps'; omega
    have h2 := NextLag.pl_start2 hp hP
    have hpk : TraceScan.picks p (x / L.block) = true := by
      simp only [TraceScan.PassStart, ↓reduceIte] at hP
      obtain ⟨R, bal, hPk, -, -⟩ := hP
      exact (TraceScan.picked_eq hp hPk).2.2
    rw [hoff, hord, hel]
    unfold pipeLen at hps' ⊢
    rw [show ns' + (1 + (3 + 6 * nLoop p L x + 5)) + TraceScan.vtc X x (X.tr x).length +
      (12 + 8 * r) = 4 + TraceScan.passLen p (x / L.block) false +
        (20 + 14 * nLoopC p L (x / L.block)) + o by rw [← hN]; omega]
    refine ⟨?_, ?_⟩
    · unfold wm_pcOf
      generalize TraceScan.passLen p (x / L.block) false = P
      generalize nLoopC p L (x / L.block) = N
      simp only [show ¬ 4 + P + (20 + 14 * N) + o < 3 by omega, dite_false,
        show 4 + P + (20 + 14 * N) + o ≠ 3 by omega, ↓reduceIte,
        show ¬ 4 + P + (20 + 14 * N) + o - 4 < P by omega,
        show ¬ 4 + P + (20 + 14 * N) + o - 4 - P < 20 + 14 * N by omega,
        show 4 + P + (20 + 14 * N) + o - 4 - P - (20 + 14 * N) = o by omega]
    · unfold wm_tot
      rw [hpk]
      simp only [↓reduceIte]
      omega

open TraceSched TraceScanMma in
/-- **`WarpSchedRest.same` of the MMA warp.** -/
theorem wm_same (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (htr : Frame.Tracked (ctl p L) X) (hub : ¬ HasUb X) {S : CollSched L} (hS : MmaSched p L S)
    (hrb : ∀ g < L.threads, ∀ k, RecvBefore L X S g k) {g h : Nat}
    {σ : (ctl p L g).D} {τ : (ctl p L h).D} {t t' : TState} {ins : Instr}
    (hw : SameWarp L g h) (hG : RoleGrp L .mma g)
    (hσ : Frame.stateAt (ctl p L) X g (X.tr g).length = some (some σ))
    (hτ : Frame.stateAt (ctl p L) X h (X.tr h).length = some (some τ))
    (hCg : mmaC p L g σ = true) (hCh : mmaC p L h τ = true)
    (hn : ncoll X g (X.tr g).length = ncoll X h (X.tr h).length)
    (hat : (ctl p L g).AtD σ t) (hat' : (ctl p L h).AtD τ t')
    (hc : kernel.code[(ctl p L g).pc σ]? = some ins) :
    (ctl p L g).pc σ = (ctl p L h).pc τ ∧
      tmplShape (eventTmpl Assumptions.all L h t' ins.op) =
        tmplShape (eventTmpl Assumptions.all L g t ins.op) := by
  have hg : g < L.threads := hw.1.1
  have hh : h < L.threads := hw.1.2.1
  have hGh := roleGrp_closed hw hG
  have hcta : g / L.block = h / L.block := hw.1.2.2
  obtain ⟨p1, s1, -⟩ := wm_end hp hX htr hub hS hg hG (hrb g hg) hσ hCg
  obtain ⟨p2, s2, -⟩ := wm_end hp hX htr hub hS hh hGh (hrb h hh) hτ hCh
  have hpc : (ctl p L g).pc σ = (ctl p L h).pc τ := by rw [p1, p2, hcta, hn]
  refine ⟨hpc, ?_⟩
  rw [s1 t hat ins hc, s2 t' hat' ins (hpc ▸ hc), wkey_eq hw, hn]

/-- The CTA of a launched thread is a grid CTA. -/
private theorem wm_cta_lt (hp : Pre p L m) {g : Nat} (hg : g < L.threads) :
    g / L.block < L.grid := by
  have hb := hp.block
  have : L.threads = L.grid * L.block := rfl
  exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; omega)

open TraceSched TraceScanMma in
/-- **An exited MMA lane made all its collectives**: `wm_tot` of its CTA. -/
private theorem wm_exit_tot (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (htr : Frame.Tracked (ctl p L) X) (hub : ¬ HasUb X) {S : CollSched L} (hS : MmaSched p L S)
    {h j pc : Nat} (hh : h < L.threads) (hG : RoleGrp L .mma h)
    (hrb : ∀ k, RecvBefore L X S h k) (hx : X.get (h, j) = some ⟨pc, .exit⟩) :
    ncoll X h (X.tr h).length = wm_tot p L (h / L.block) := by
  have hj : j + 1 = (X.tr h).length := by
    obtain ⟨r, hr⟩ := hX.thr h hh
    exact run_end_last hr (j := j) hx (.inr rfl)
  have hue : ∀ f, (Event.mk pc .exit).kind ≠ .ub f := fun f h => by cases h
  obtain ⟨τ, hτ⟩ := followed hp hX htr hx hue
  rcases τ with s | ⟨i, d⟩
  · exact absurd rfl (start_not_exit (start_ev hp hX hx hue hτ)
      (inl_exit (R := roleCtl p L) hτ))
  have hi := no_stub hp hX hh hτ
  rw [hG] at hi
  subst hi
  rcases d with s1 | ⟨u, c⟩
  · exfalso
    rcases TraceMma.start_kind' hp hX hτ hx hue with ⟨-, _, _, _, h⟩ |
      ⟨-, ⟨_, _, _, h⟩ | ⟨_, _, h⟩⟩ <;> cases h
  cases u
  obtain ⟨t, ins, o, hat, -, hc, hfi⟩ := fires hp hX hx hue hτ
  have hE : Mma.Ev p L h c ⟨pc, .exit⟩ := Mma.shape hp hat hc hfi
  obtain ⟨l, hsx⟩ : ∃ l, c.site = .exit l := by
    obtain ⟨site, v⟩ := c
    cases site <;> simp only [Mma.Ev] at hE <;> mma_destruct hE <;> simp_all
  have hjl : j ≤ (X.tr h).length := by omega
  have hc1 : ncoll X h (X.tr h).length = ncoll X h j := by
    have := countP_succ (X := X) hx isWarpColl
    simp only [ncoll]
    rw [← hj, this]
    simp [isWarpColl]
  have hcnt := mma_counts hp hX htr hub hh hG j
  change ncoll X h j = _ at hcnt
  rw [hc1, hcnt]
  have hno : TraceMma.NoUb X h j := fun _ _ _ he => noUb_get hub he
  obtain ⟨hMF, hps, -⟩ := Agree.mmaFits hp hX hub hS hh hG hjl hτ (hrb j)
  obtain ⟨r, w, hQ, -, -, -⟩ := TraceMma.ledger hp hX hh hjl hτ hno
  have hEl : ((X.tr h).take j).countP (Mma.cls L h .won) +
      ((X.tr h).take j).countP (Mma.cls L h .lost) = Mma.electAll c.site.ord r := by
    rw [hQ.won, hQ.lost]; split <;> omega
  rw [hEl]
  have hea : c.site.early = false := by rw [hsx]; rfl
  have hpi : c.site.pipe = false := by rw [hsx]; rfl
  simp only [MFits, hea, Bool.false_eq_true, ↓reduceIte] at hMF
  obtain ⟨ns', hns, hF, -⟩ := hMF
  rw [hns]
  have hs : (pi c).site = .exit l := by rw [pi_site, hsx]; rfl
  have hl : l = (Thread.tileMap p L (h / L.block)).isSome :=
    Agree.fits_exit_tile hp hh hF hs
  have hpk : TraceScan.picks p (h / L.block) = l := by
    have hc := wm_cta_lt hp hh
    cases ht : Thread.tileMap p L (h / L.block) with
    | none => rw [ht] at hl; rw [hl]; exact Agree.picks_none hp hc ht
    | some tt =>
      rw [ht] at hl; rw [hl]
      exact (Agree.picks_iff hp hc).mpr ⟨tt, ht⟩
  -- the pass's collectives
  have hF' := hF
  simp only [TraceScan.Fits, hs] at hF'
  obtain ⟨n0', v0', hP', R, hE', hcase⟩ := hF'
  have hNh : ns' + TraceScan.vtc X h j = n0' + v0' + TraceScan.passLen p (h / L.block) l := by
    rcases hcase with ⟨hv, h1, h2⟩ | ⟨b, hB, hv, h1, h2, -⟩
    · rw [NextLag.pl_novote hp hE' hv]; omega
    · rw [NextLag.pl_vote hp hE' hv, ← hB.unique (TraceScan.balOf_balv R)]; omega
  have hN : nLoop p L h = nLoopC p L (h / L.block) := nLoop_cta hp
  have hord := gm_ord hpi
  unfold wm_tot
  rw [hpk]
  cases l
  · have hlf : c.site.late = false := by rw [hsx]; rfl
    simp only [hlf, Bool.false_eq_true, ↓reduceIte] at hord
    have hr0 : r = 0 := hQ.pre (by rw [hord]; decide)
    subst hr0
    obtain ⟨rfl, rfl⟩ := NextLag.pl_start1 hP'
    have hoff : off p L h c = 1 := by simp [off, hsx, Mma.Site.late, Mma.Site.pipe]
    rw [hoff, hord, show Mma.electAll 0 0 = 0 by decide]
    simp only [Bool.false_eq_true, ↓reduceIte]
    omega
  · have hlt : c.site.late = true := by rw [hsx]; rfl
    simp only [hlt, ↓reduceIte] at hord
    have hoff : off p L h c = 1 + pipeLen p L h := by simp [off, hlt]
    have hps' := hps hlt
    have hsh0 := hQ.ps
    rw [hord] at hsh0
    have hsh' : Mma.shAt 100 r = 8 + 6 * r := by
      simp [Mma.shAt, Mma.pq]; omega
    have hel : Mma.electAll 100 r = 12 + 8 * r := by
      simp [Mma.electAll, Mma.pq]; omega
    have h2 := NextLag.pl_start2 hp hP'
    rw [hoff, hord, hel]
    simp only [↓reduceIte]
    unfold pipeLen at hps' ⊢
    rw [hN] at hps' ⊢
    omega

open TraceSched TraceScanMma in
/-- **`WarpSchedRest.exit` of the MMA warp.** -/
theorem wm_exit (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (htr : Frame.Tracked (ctl p L) X) (hub : ¬ HasUb X) {S : CollSched L} (hS : MmaSched p L S)
    (hrb : ∀ g < L.threads, ∀ k, RecvBefore L X S g k) {g h j pc : Nat}
    {σ : (ctl p L g).D} (hw : SameWarp L g h) (hG : RoleGrp L .mma g)
    (hσ : Frame.stateAt (ctl p L) X g (X.tr g).length = some (some σ))
    (hC : mmaC p L g σ = true) (hx : X.get (h, j) = some ⟨pc, .exit⟩) :
    ncoll X g (X.tr g).length < ncoll X h (X.tr h).length := by
  have hg : g < L.threads := hw.1.1
  have hh : h < L.threads := hw.1.2.1
  have hGh := roleGrp_closed hw hG
  have hcta : g / L.block = h / L.block := hw.1.2.2
  obtain ⟨-, -, hlt⟩ := wm_end hp hX htr hub hS hg hG (hrb g hg) hσ hC
  rw [wm_exit_tot hp hX htr hub hS hh hGh (hrb h hh) hx, ← hcta]
  exact hlt

/-- **`WarpSchedRest.rel` of the MMA warp**: a lane at a collective end site was not stopped by
a blocking event, so it is released. -/
theorem wm_rel (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (htr : Frame.Tracked (ctl p L) X) (hub : ¬ HasUb X) {g h : Nat}
    {τ : (ctl p L h).D} (hw : SameWarp L g h) (hG : RoleGrp L .mma g)
    (hτ : Frame.stateAt (ctl p L) X h (X.tr h).length = some (some τ))
    (hCh : mmaC p L h τ = true) : Step.Released L X h := by
  have hh : h < L.threads := hw.1.2.1
  have hGh := roleGrp_closed hw hG
  rcases Nat.eq_zero_or_pos (X.tr h).length with h0 | hpos
  · exact released_nil (List.eq_nil_of_length_eq_zero h0)
  obtain ⟨e, he⟩ := get_of_lt (X := X) (g := h) (show (X.tr h).length - 1 < (X.tr h).length by
    omega)
  have hue := Time.noUb_get hub he
  refine Step.Released.of_get fun q hq => ?_
  rw [he] at hq
  cases hq
  obtain ⟨τ0, hτ0⟩ := followed hp hX htr he hue
  have hnx : (ctl p L h).next τ0 e = some (some τ) := by
    have h1 := Frame.stateAt_succ (C := ctl p L) (X := X) (g := h) he
    rw [show (X.tr h).length - 1 + 1 = (X.tr h).length by omega, hτ, hτ0] at h1
    exact h1.symm
  exact wm_into_coll hp hX hh hGh hτ0 he hue hnx hCh

open TraceSched TraceScanMma in
/-- **The schedule-free fields of the MMA warp's warp schedule** (`NextLag.WarpSchedRest`). -/
theorem mmaSchedRest (hp : Pre p L m) (hmax : Maximal L kernel Assumptions.all m X)
    (htr : Frame.Tracked (ctl p L) X) (hub : ¬ HasUb X) {S : CollSched L}
    (hS : MmaSched p L S) (hrb : ∀ g < L.threads, ∀ k, RecvBefore L X S g k) :
    WarpSchedRest p L X (RoleGrp L .mma) (mmaC p L) where
  stop hg hG hpd := wm_stop hp hmax htr hub hg hG hpd
  tmpl hg hG hσ hat _ hc hs := wm_tmpl hp hmax.1 hg hG hσ hat hc hs
  same hw hG hσ hτ hCg hCh hn hat hat' hc _ _ _ _ :=
    wm_same hp hmax.1 htr hub hS hrb hw hG hσ hτ hCg hCh hn hat hat' hc
  rel hw hG _ hτ _ hCh _ _ := wm_rel hp hmax.1 htr hub hw hG hτ hCh
  exit hw hG hσ hC hx := wm_exit hp hmax.1 htr hub hS hrb hw hG hσ hC hx

open TraceSched TraceScanMma in
/-- **The MMA warp's group lag** (`NextRest.mma`), with `S := Facts.schedS p L X`:
`hS := Facts.follows_mma`, `hrb` from `Facts.sched_core`. -/
theorem mmaGroupLag_all (hp : Pre p L m) (hmax : Maximal L kernel Assumptions.all m X)
    (htr : Frame.Tracked (ctl p L) X) (hub : ¬ HasUb X) (hf : Iface.ThreadFacts L X)
    (hq : Protocol.TmemProto L X) {S : CollSched L} (hS : MmaSched p L S)
    (hrb : ∀ g < L.threads, ∀ k, RecvBefore L X S g k) :
    GroupLag p L X (RoleGrp L .mma) :=
  mmaGroupLag' hp hmax.1 htr hub hf hq hS hrb (mmaSchedRest hp hmax htr hub hS hrb)

end GroupMmaRest

end
end PTX.Kernels.TmlFa4Fwd.Proof.CollPins

namespace PTX.Kernels.TmlFa4Fwd.Proof.CollPins
open PTX PTX.V5 PTX.V5.Core PTX.V5.Progress PTX.Kernels.TmlFa4Fwd.Proof.Thread
open PTX.Kernels.TmlFa4Fwd.Proof.NextLag PTX.Kernels.TmlFa4Fwd.Proof.Time

noncomputable section

variable {p : Params} {L : Launch} {m : Mem0} {X : Execution}

section GroupSoftW

/-! ## The softmax warps' warp schedule -/

/-- The pcs of warp 0's sixteen startup elections. -/
@[expose] def elL : List Nat :=
  [46, 56, 62, 73, 80, 90, 96, 105, 111, 119, 125, 135, 141, 151, 157, 166]

/-- The time of warp 0's startup election `j`: its pc. -/
@[expose] def elT (j : Nat) : Nat := elL.getD j 0

theorem ws_elT_pc (j : Fin 16) : elT j.val = Startup.electPc j := by
  fin_cases j <;> rfl

theorem ws_elT_mono {j : Nat} (h : j + 1 < 16) : elT j < elT (j + 1) := by
  have : j < 15 := by omega
  interval_cases j <;> decide

theorem ws_elT_ge {j : Nat} (h : j < 16) : 46 ≤ elT j := by
  interval_cases j <;> decide

theorem ws_elT_lt (j : Nat) : elT j ≤ 166 := by
  unfold elT
  by_cases h : j < 16
  · interval_cases j <;> decide
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp [elL]; omega)]; simp

/-- **The softmax warps' warp schedule** (key `(cta, warp)`): the startup's shuffles (and warp
0's elections) at their pcs, the first pass from `scanBase`, a round's warp barrier and election
in its slot's P part, the second pass from `endBase`, past the last at the end. -/
@[expose] def softW (p : Params) (L : Launch) (key : Nat × Nat) (n : Nat) : Nat :=
  let E := E0 key.2
  let P := TraceScan.passLen p key.1 false
  let N := nC p L key.1
  if n < 3 then NextLag.startS n
  else if n < 3 + E then elT (n - 3)
  else if n < 3 + E + P then scanBase + 2 * (n - E)
  else if n < 3 + E + P + 2 * N then
    clk p ((n - 3 - E - P) / 2) (bandP (stOf key.2) + 18 + 2 * ((n - 3 - E - P) % 2))
  else if n < 3 + E + P + 2 * N + TraceScan.passLen p key.1 true then
    endBase p + 2 * (n - E - 2 * N - 1)
  else doneBase p + 7 + n

theorem ws_nC_le (c : Nat) : nC p L c ≤ bmax p := by
  unfold nC
  split
  · rename_i t ht; exact Agree.tile_n_le_bmax ht
  · omega

theorem ws_E0 (w : Nat) : E0 w = 0 ∨ E0 w = 16 := by
  unfold E0; split <;> simp

theorem softW_mono (hp : Pre p L m) (c : Nat × Nat) (n : Nat) :
    softW p L c n < softW p L c (n + 1) := by
  have hP := gm_passLen_le hp c.1 false
  have hPl := gm_passLen_le hp c.1 true
  have hN := ws_nC_le (p := p) (L := L) c.1
  have htl : tailBase p + span = endBase p := rfl
  have hdn : endBase p + 4 * cmax p + 8 = doneBase p := rfl
  have hpb : scanBase + 2 * (7 * p.batch + 15) < pipeBase p := by
    unfold pipeBase primeBase cmax; omega
  have hpt : clk p (bmax p) 4096 ≤ tailBase p := by unfold tailBase clk span; omega
  have hst : stOf c.2 ≤ 1 := gs3_stOf c.2
  have hel := ws_elT_lt
  have helm : ∀ j, j + 1 < 16 → elT j < elT (j + 1) := fun j h => ws_elT_mono h
  have helg : ∀ j, j < 16 → 46 ≤ elT j := fun j h => ws_elT_ge h
  have hE := ws_E0 c.2
  have hclk : ∀ s o, clk p s o = pipeBase p + span * s + o := fun _ _ => rfl
  have hs2 : NextLag.startS 2 = 36 := rfl
  have hs1 : NextLag.startS 1 = 34 := rfl
  have hs0 : NextLag.startS 0 = 25 := rfl
  have hsS : ∀ k, k < 3 → NextLag.startS k ≤ 36 ∧ (k + 1 < 3 → NextLag.startS k <
      NextLag.startS (k + 1)) := by
    intro k hk; interval_cases k <;> decide
  have hpe : pipeBase p + 4096 * bmax p + 4096 ≤ endBase p := by
    unfold endBase tailBase clk span; omega
  have hpp : 300 < pipeBase p := by unfold pipeBase primeBase scanBase; omega
  have i1 := hsS n
  have hcm : cmax p = 7 * (p.batch + 3) + 6 := rfl
  have i2 := helm (n - 3)
  have i3 := helg (n + 1 - 3)
  have i4 := hel (n - 3)
  unfold softW
  dsimp only
  generalize TraceScan.passLen p c.1 false = P at *
  generalize TraceScan.passLen p c.1 true = Pl at *
  generalize nC p L c.1 = N at *
  generalize E0 c.2 = E at *
  generalize stOf c.2 = st at *
  rw [hclk, hclk]
  simp only [scanBase, bandP, span] at *
  have hsp := Nat.div_add_mod (n - 3 - E - P) 2
  have hsp2 := Nat.div_add_mod (n + 1 - 3 - E - P) 2
  have hm := Nat.mod_lt (n - 3 - E - P) (show 0 < 2 by omega)
  have hm2 := Nat.mod_lt (n + 1 - 3 - E - P) (show 0 < 2 by omega)
  split_ifs with h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 <;>
    first | omega | (rw [show n + 1 - 3 = n - 3 + 1 by omega]; exact i2 (by omega))

theorem softW_pos (p : Params) (L : Launch) (c : Nat × Nat) (n : Nat) : 0 < softW p L c n := by
  have h2 : 0 < pipeBase p := by unfold pipeBase primeBase scanBase; omega
  have h3 : 0 < endBase p := by unfold endBase span; omega
  have hg : ∀ j, j < 16 → 46 ≤ elT j := fun j h => ws_elT_ge h
  have hE := ws_E0 c.2
  unfold softW
  dsimp only
  split_ifs with h h' <;> (try simp only [clk] at *)
  · interval_cases n <;> decide
  · have := hg (n - 3) (by omega); omega
  all_goals omega

/-- A round's warp barrier or election site. -/
@[expose] def softPE : Softmax.Site → Bool
  | .pws _ | .pel _ => true
  | _ => false

/-- The softmax lanes' collective sites: the startup's shuffles and elections, the scan's
shuffles and ballots, and the rounds' warp barriers and elections. -/
@[expose] def softC (p : Params) (L : Launch) (g : Nat) : (ctl p L g).D → Bool
  | .inl s => match s.site with | .sh _ | .elect _ => true | _ => false
  | .inr ⟨.softmax, d⟩ =>
    Sm.coll (Softmax.Control.D.site d) || softPE (Softmax.Control.D.site d)
  | .inr _ => false

theorem ws_ev_role {g : Nat} {d : Softmax.Control.D} {e : Event}
    (hev : Softmax.Control.Ev p L g d e) (hub : ∀ f, e.kind ≠ .ub f) :
    isWarpColl e = (Sm.coll d.site || softPE d.site) := by
  obtain ⟨pc, kd⟩ := e
  rcases d with ⟨site, v, k, acc⟩
  simp only at hub
  cases site <;> simp only [Softmax.Control.Ev, Softmax.rdOrUb, Softmax.tcLdOrUb] at hev <;>
    simp only [Sm.coll, softPE, Bool.or_false, Bool.false_or]
  all_goals (cases kd <;> simp_all [isWarpColl])

section Inv
open TraceSoft TraceScan TraceSched
variable {S : CollSched L} {g : Nat}

/-- **The election and warp-barrier count** up to the trace's end. -/
theorem ws_einv (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (hub : ¬ HasUb X) (hS : SoftSched p L S) (hrb : ∀ k, RecvBefore L X S g k)
    (hg : g < L.threads) (hr : Role.ofWarp (Thread.warp L g) = .softmax) :
    ∀ k (d : Softmax.Control.D), k ≤ (X.tr g).length →
      Frame.stateAt (Thread.ctl p L) X g k = some (some (.inr ⟨.softmax, d⟩)) →
      ebc X g k = E0 (warp L g) + ebAt (nBOf p L g) (nOf p L g) d.site d.k (ctOf L X g k).C := by
  have hw := soft_warp hr
  refine Thread.lift (R := Thread.roleCtl p L) (i := .softmax)
    (fun d k => ebc X g k =
      E0 (warp L g) + ebAt (nBOf p L g) (nOf p L g) d.site d.k (ctOf L X g k).C) ?_ ?_
  · intro k s e hσ he h1
    rw [entry_eb hp hX hub hg hσ he h1]
    have hz := zero_entry hp hX hw hσ he
    have hC : (ctOf L X g (k + 1)).C = 0 := hz.2.1
    rw [hC]
    change _ = _ + ebAt _ _ Softmax.Site.setmax 0 0
    simp [ebAt, rk, lateS, finB]
  · intro k d e d' hσ hb he hn
    change Softmax.Control.succ p L g d e = some (some d') at hn
    have hk : k < (X.tr g).length := (List.getElem?_eq_some_iff.mp he).1
    have hue := Time.noUb_get hub he
    have hσ' : Frame.stateAt (Thread.ctl p L) X g (k + 1) =
        some (some (.inr ⟨.softmax, d'⟩)) := by
      rw [Thread.step_role (R := Thread.roleCtl p L) hσ he]
      change (Softmax.Control.succ p L g d e).map _ = _
      rw [hn]; rfl
    have hC : (ctOf L X g (k + 1)).C =
        (ctOf L X g k).C + b2n (okPoll (Softmax.bl L g 192) e) := by
      rw [ctOf_succ he]; rfl
    have hev := (ev_at hp hX hg he hue hσ).1
    obtain ⟨t0, ins, o, -, -, -, hf⟩ := Thread.fires hp hX he hue hσ
    have hpc := PTX.Proof.fires_event_pc hf
    have hrf := gs3_rf hp hX hub hS hrb hg hr hk.le hσ
    have hrf' := gs3_rf hp hX hub hS hrb hg hr (show k + 1 ≤ _ by omega) hσ'
    obtain ⟨pc, kd⟩ := e
    rw [hC] at hrf' ⊢
    have h1 := estep d d' pc kd (ctOf L X g k).C hev hpc hue hn nB_le hrf hrf'
    simp only [ebc] at hb ⊢
    rw [Thread.countP_succ he, h1, hb]
    simp only [b2n]
    omega

end Inv

open TraceSoft in
/-- **`WarpSched.ev` of the softmax warps.** -/
theorem ws_ev (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (hub : ¬ HasUb X) {g k : Nat} (hg : g < L.threads) (hw : RoleGrp L .softmax g)
    {σ : (ctl p L g).D} {e : Event} (hσ : Frame.stateAt (ctl p L) X g k = some (some σ))
    (he : X.get (g, k) = some e) : isWarpColl e = softC p L g σ := by
  have hnu := Time.noUb_get hub he
  rcases σ with s | ⟨i, d⟩
  · have hE := start_ev hp hX he hnu hσ
    have hx := inl_exit (R := roleCtl p L) hσ
    obtain ⟨pc, kd⟩ := e
    obtain ⟨site, x1, x2, x3⟩ := s
    cases site with
    | sh j =>
      rcases j with ⟨_ | _ | _ | j, hj⟩ <;>
        first | (obtain ⟨r, ok, h⟩ := hE; simp only at h; subst h; rfl) | omega
    | elect j =>
      rcases hE with ⟨inst, ld, -, h⟩ | ⟨f, h⟩
      · simp only at h; subst h; rfl
      · exact absurd h (hnu f)
    | init n =>
      rcases hE with ⟨l, c, h⟩ | ⟨f, h⟩
      · simp only at h; subst h; rfl
      · exact absurd h (hnu f)
    | fence => have h : kd = .fenceMbarInit := hE; subst h; rfl
    | bar => have h : kd = .bar 0 none .sync := hE; subst h; rfl
    | enter r => simp [exit] at hx
  · have hi := no_stub hp hX hg hσ
    rw [hw] at hi
    subst hi
    exact ws_ev_role (ev_at hp hX hg he hnu hσ).1 hnu

/-- The offsets of the round sites against the round's warp barrier and election. -/
theorem ws_off {st : Nat} (hst : st ≤ 1) {d : Softmax.Control.D} {r : Softmax.Rd}
    (hrk : TraceSoft.rk d.site = some r) :
    Sm.coll d.site = false ∧ rSh st d.site ≤ 1 ∧ smOff st d < 4096 ∧ ebOff d.site ≤ 2 ∧
      (softPE d.site = true → rSh st d.site = 0 ∧
        smOff st d = bandP st + 18 + 2 * ebOff d.site ∧ ebOff d.site ≤ 1) ∧
      (softPE d.site = false → ebOff d.site ≠ 1 ∧ (ebOff d.site = 0 →
        rSh st d.site = 0 ∧ smOff st d < bandP st + 18)) ∧
      (rSh st d.site = 1 → smOff st d < bandP st + 18) := by
  rcases d with ⟨site, v, k, acc⟩
  have hk := k.isLt
  cases site <;> simp only [TraceSoft.rk, reduceCtorEq] at hrk <;>
    simp only [Sm.coll, rSh, smOff, Sm.place, Sm.subOff, softPE, ebOff, bandP, bandS] <;>
    interval_cases st <;> simp
  all_goals first
    | omega
    | (rename_i q; have := q.isLt; split_ifs <;> omega)
    | (rename_i q; have := q.isLt; omega)
    | (rename_i r q; have := q.isLt; (repeat' split) <;> omega)

/-! ### The reference counts of the softmax sites -/

section Counts
open TraceSoft TraceScan

/-- A site the scan's reference maps to `ready 0` has passed the first scan. -/
theorem ws_ready (hp : Pre p L m) {g : Nat} {d : Softmax.Control.D} {ns nv : Nat}
    (hF : Fits p L g (toE d) ns nv) (hs : siteE d.site = .ready 0) :
    ns + nv = 3 + passLen p (g / L.block) false :=
  ready_len hp hF hs

/-- The request reads: past the first scan. -/
theorem ws_pre (hp : Pre p L m) {g : Nat} {d : Softmax.Control.D} {ns nv o : Nat}
    (hF : Fits p L g (toE d) ns nv) (hpr : Sm.pre d.site = some o) :
    ns + nv = 3 + passLen p (g / L.block) false := by
  rcases d with ⟨site, v, k, acc⟩
  cases site <;> simp only [Sm.pre, reduceCtorEq] at hpr
  case uk | wq => exact ws_ready hp hF rfl
  case q0 =>
    simp only [Fits, toE, siteE] at hF
    obtain ⟨R, bal, ⟨⟨hPk, -⟩, rfl, rfl⟩⟩ := hF
    obtain ⟨rfl, rfl, -⟩ := picked_eq hp hPk
    rw [NextLag.pl_vote hp hPk.1 hPk.2.2.1]
    omega
  case q1 =>
    simp only [Fits, toE, siteE] at hF
    obtain ⟨R, bal, ⟨⟨hPk, -⟩, rfl, rfl⟩, -⟩ := hF
    obtain ⟨rfl, rfl, -⟩ := picked_eq hp hPk
    rw [NextLag.pl_vote hp hPk.1 hPk.2.2.1]
    omega

/-- The end: past the first scan, and past the second if after it. -/
theorem ws_end (hp : Pre p L m) {g : Nat} {d : Softmax.Control.D} {ns nv o : Nat} {l : Bool}
    (hF : Fits p L g (toE d) ns nv) (hend : Sm.endOff d.site = some (l, o)) :
    ns + nv = 3 + passLen p (g / L.block) false +
      (if l then passLen p (g / L.block) true else 0) := by
  have hE : (toE d).site = .exit l := by
    rcases d with ⟨site, v, k, acc⟩
    cases site <;> simp only [Sm.endOff, reduceCtorEq, Option.some.injEq, Prod.mk.injEq] at hend
    all_goals (obtain ⟨rfl, -⟩ := hend; rfl)
  simp only [Fits, hE] at hF
  obtain ⟨n0, v0, hP, R, hEnd, hcase⟩ := hF
  have hpl : ns + nv = n0 + v0 + passLen p (g / L.block) l := by
    rcases hcase with ⟨hv, hns, hnv⟩ | ⟨b, hB, hv, hns, hnv, -⟩
    · rw [NextLag.pl_novote hp hEnd hv]; omega
    · rw [NextLag.pl_vote hp hEnd hv, ← hB.unique (balOf_balv R)]; omega
  have := (passStart_pos hp hP).1
  cases l <;> simp only [Bool.false_eq_true, ↓reduceIte] at this ⊢ <;> omega

theorem ws_v0 {c n0 v0 : Nat} {late : Bool} (hP : PassStart p c late n0 v0) :
    v0 = if late then 1 else 0 := by
  cases late <;> unfold PassStart at hP
  · simp at hP ⊢; omega
  · obtain ⟨_, _, _, -, h⟩ := hP; simp [h]

/-- **A scan state**: its pass's counts, its ballots the pass's and its site's. -/
theorem ws_scan (hp : Pre p L m) {g : Nat} {d : Softmax.Control.D} {ns nv : Nat}
    (hF : Fits p L g (toE d) ns nv)
    (hs : Sm.coll d.site = true ∨ ∃ k, d.site = .word k) :
    3 + (if lateS d.site then passLen p (g / L.block) false else 0) ≤ ns + nv ∧
      ns + nv < 3 + (if lateS d.site then passLen p (g / L.block) false else 0) +
        passLen p (g / L.block) (lateS d.site) ∧
      nv = (if lateS d.site then 1 else 0) + Sm.ballots d.site := by
  have hlt := gm_scan_lt' hp hF (by
    rcases hs with hs | ⟨k, hs⟩
    · left
      rcases d with ⟨site, v, k, acc⟩
      cases site <;> simp only [Sm.coll, Bool.false_eq_true] at hs <;> rfl
    · right; exact ⟨k, by simp [toE, hs, siteE]⟩)
  have hl : Corr.eLate (toE d).site = lateS d.site := by
    rcases d with ⟨site, v, k, acc⟩
    rcases hs with hs | ⟨k', hs⟩ <;>
      cases site <;> simp only [Sm.coll, Bool.false_eq_true, reduceCtorEq] at hs <;> rfl
  rw [hl] at hlt
  refine ⟨?_, hlt, ?_⟩
  all_goals
    rcases d with ⟨site, v, kk, acc⟩
    rcases hs with hs | ⟨k', hs⟩ <;>
      cases site <;> simp only [Sm.coll, Bool.false_eq_true, reduceCtorEq] at hs <;>
      simp only [Fits, toE, siteE] at hF
  all_goals
    obtain ⟨r, n0, v0, hP, -, hns, hnv, -⟩ := hF
    have hn := (passStart_pos hp hP).1
    have hv := ws_v0 hP
    simp only [lateS, Sm.ballots] at *
    first
    | (rename_i x y; cases x <;> simp [Epilogue.Scan.late] at * <;> omega)
    | (rename_i x; cases x <;> simp [Epilogue.Scan.late] at * <;> omega)

end Counts

/-! ### The schedule's regions -/

section Regions
variable (key : Nat × Nat)

theorem ws_W_start {n : Nat} (h : n < 3) : softW p L key n = NextLag.startS n := by
  simp [softW, h]

theorem ws_W_el {n : Nat} (h1 : 3 ≤ n) (h2 : n < 3 + E0 key.2) :
    softW p L key n = elT (n - 3) := by
  simp [softW, show ¬ n < 3 by omega, h2]

theorem ws_W_first {n : Nat} (h1 : 3 + E0 key.2 ≤ n)
    (h2 : n < 3 + E0 key.2 + TraceScan.passLen p key.1 false) :
    softW p L key n = scanBase + 2 * (n - E0 key.2) := by
  simp [softW, show ¬ n < 3 by omega, show ¬ n < 3 + E0 key.2 by omega, h2]

theorem ws_W_round {i : Nat} (hi : i < 2 * nC p L key.1) :
    softW p L key (3 + E0 key.2 + TraceScan.passLen p key.1 false + i) =
      clk p (i / 2) (bandP (stOf key.2) + 18 + 2 * (i % 2)) := by
  unfold softW
  dsimp only
  split_ifs <;> first | omega | (congr 3 <;> omega)

theorem ws_W_late {n : Nat}
    (h1 : 3 + E0 key.2 + TraceScan.passLen p key.1 false + 2 * nC p L key.1 ≤ n)
    (h2 : n < 3 + E0 key.2 + TraceScan.passLen p key.1 false + 2 * nC p L key.1 +
      TraceScan.passLen p key.1 true) :
    softW p L key n = endBase p + 2 * (n - E0 key.2 - 2 * nC p L key.1 - 1) := by
  unfold softW
  dsimp only
  split_ifs <;> omega

theorem ws_W_done {n : Nat}
    (h : 3 + E0 key.2 + TraceScan.passLen p key.1 false + 2 * nC p L key.1 +
      TraceScan.passLen p key.1 true ≤ n) :
    softW p L key n = doneBase p + 7 + n := by
  unfold softW
  dsimp only
  split_ifs <;> omega

theorem ws_W_tail {n : Nat}
    (h : 3 + E0 key.2 + TraceScan.passLen p key.1 false + 2 * nC p L key.1 ≤ n) :
    tailBase p < softW p L key n := by
  have h1 : tailBase p < endBase p := by unfold endBase span; omega
  have h2 : endBase p ≤ doneBase p := by unfold doneBase; omega
  by_cases hl : n < 3 + E0 key.2 + TraceScan.passLen p key.1 false + 2 * nC p L key.1 +
      TraceScan.passLen p key.1 true
  · rw [ws_W_late key h hl]; omega
  · rw [ws_W_done key (by omega)]; omega

theorem ws_W_pipe {n : Nat} (h : 3 + E0 key.2 + TraceScan.passLen p key.1 false ≤ n) :
    pipeBase p ≤ softW p L key n := by
  have h1 : pipeBase p ≤ tailBase p := by unfold tailBase clk; omega
  by_cases hr : n < 3 + E0 key.2 + TraceScan.passLen p key.1 false + 2 * nC p L key.1
  · obtain ⟨i, rfl⟩ : ∃ i, n = 3 + E0 key.2 + TraceScan.passLen p key.1 false + i :=
      ⟨n - (3 + E0 key.2 + TraceScan.passLen p key.1 false), by omega⟩
    rw [ws_W_round key (by omega)]
    unfold clk; omega
  · have := ws_W_tail (p := p) (L := L) key (n := n) (by omega); omega

end Regions

/-! ### The startup's times -/

theorem okM_eb' {e : Event} (h1 : okM e = true) (h2 : isElF e = false) :
    isEB e = false := by
  obtain ⟨pc, k⟩ := e
  cases k <;> simp_all [okM, isElF, isEB]


theorem ws_init (n : Fin 34) : Startup.initPc n < 256 ∧
    (blkL.getD n.val 0 + 1 < 16 → Startup.initPc n < elT (blkL.getD n.val 0 + 1)) := by
  fin_cases n <;> decide

theorem ws_P7 (hp : Pre p L m) (c : Nat) : 7 ≤ TraceScan.passLen p c false :=
  NextLag.pl_reached hp (c := c) (late := false) (r := 0)
    (fun _ h => absurd h (Nat.not_lt_zero _))

/-- **`WarpSched.time` at a startup state of a softmax lane.** -/
theorem ws_time_start (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (hub : ¬ HasUb X) {g k : Nat} (hg : g < L.threads) {s : Startup.D}
    (hσ : Frame.stateAt (ctl p L) X g k = some (some (.inl s))) :
    (softC p L g (.inl s) = true →
      startTime s = softW p L (wkey L g) (ncoll X g k)) ∧
    (softC p L g (.inl s) = false →
      startTime s < softW p L (wkey L g) (ncoll X g k)) := by
  have hP7 := ws_P7 hp (g / L.block)
  have hv0 := NextLag.start_vtc hp hX hg hσ
  have hx := inl_exit (R := roleCtl p L) hσ
  have hnc : ncoll X g k = TraceScan.shc X g k + TraceScan.vtc X g k + ebc X g k :=
    countP_wc _
  have hkey : wkey L g = (g / L.block, warp L g) := rfl
  rw [hnc, hkey, hv0]
  by_cases hw0 : warp L g = 0
  · obtain ⟨i1, i2⟩ := st_inv0 hp hX hub hg hw0 k s hσ
    have hE : E0 (warp L g) = 16 := by simp [E0, hw0]
    rw [i1, i2]
    obtain ⟨site, x1, x2, x3⟩ := s
    cases site with
    | sh j =>
      refine ⟨fun _ => ?_, fun h => by simp [softC] at h⟩
      rw [show shS (Startup.Site.sh j) + 0 + elS (Startup.Site.sh j) = j.val by
        simp [shS, elS], ws_W_start _ j.isLt]
      fin_cases j <;> rfl
    | elect j =>
      refine ⟨fun _ => ?_, fun h => by simp [softC] at h⟩
      rw [show shS (Startup.Site.elect j) + 0 + elS (Startup.Site.elect j) = 3 + j.val by
        simp [shS, elS], ws_W_el _ (by omega) (by simp only [hE]; omega)]
      simp only [startTime, reduceCtorEq, ↓reduceIte, Startup.Site.pc]
      rw [← ws_elT_pc j]
      congr 1; omega
    | init n =>
      refine ⟨fun h => by simp [softC] at h, fun _ => ?_⟩
      have h1 := ws_init n
      have hb : blkL.getD n.val 0 + 1 ≤ 16 := by
        have := n.isLt; revert this; generalize n.val = x; intro hx
        interval_cases x <;> decide
      simp only [startTime, reduceCtorEq, ↓reduceIte, Startup.Site.pc, shS, elS]
      by_cases hl : blkL.getD n.val 0 + 1 < 16
      · rw [ws_W_el _ (by omega) (by simp only [hE]; omega)]
        rw [show 3 + 0 + (blkL.getD n.val 0 + 1) - 3 = blkL.getD n.val 0 + 1 by omega]
        exact h1.2 hl
      · rw [ws_W_first _ (by simp only [hE]; omega) (by simp only [hE]; omega)]
        simp only [scanBase]; omega
    | fence =>
      refine ⟨fun h => by simp [softC] at h, fun _ => ?_⟩
      simp only [shS, elS]
      rw [ws_W_first _ (by simp only [hE]; omega) (by simp only [hE]; omega)]
      simp [startTime, Startup.Site.pc, scanBase]; omega
    | bar =>
      refine ⟨fun h => by simp [softC] at h, fun _ => ?_⟩
      simp only [shS, elS]
      rw [ws_W_first _ (by simp only [hE]; omega) (by simp only [hE]; omega)]
      simp [startTime, Startup.Site.pc, scanBase]; omega
    | enter r => simp [exit] at hx
  · have hE : E0 (warp L g) = 0 := by simp [E0, hw0]
    have he0 : ebc X g k = 0 := by
      apply countP_zero
      intro j hj f hf
      obtain ⟨sj, hsj⟩ := inl_le (R := roleCtl p L) hσ hj.le
      obtain ⟨a1, a2, -⟩ := start_kind0 hp hX hub hg hw0 hsj hf
      exact okM_eb' a1 a2
    have hei := NextLag.no_ei hp hX hg hw0 hσ
    rw [he0]
    obtain ⟨site, x1, x2, x3⟩ := s
    cases site with
    | sh j =>
      have hs := (words hp hX hg hσ).2.2.2 j rfl
      refine ⟨fun _ => ?_, fun h => by simp [softC] at h⟩
      change TraceScan.shc X g k = j.val at hs
      rw [hs, show j.val + 0 + 0 = j.val by omega, ws_W_start _ j.isLt]
      fin_cases j <;> rfl
    | elect j => cases hei
    | init n => cases hei
    | fence | bar =>
      have hs := TraceScan.start_shc hp hX hg k _ hσ (fun j h => by cases h)
      refine ⟨fun h => by simp [softC] at h, fun _ => ?_⟩
      rw [hs, ws_W_first _ (by simp only [hE]; omega) (by simp only [hE]; omega)]
      simp [startTime, Startup.Site.pc, scanBase]; omega
    | enter r => simp [exit] at hx

/-! ### The role's times -/

theorem ws_sub_le (d : Softmax.Control.D) : Sm.subOff d ≤ 1 := by
  unfold Sm.subOff
  split <;> omega

theorem ws_place_lt {st : Nat} (hst : st ≤ 1) {d : Softmax.Control.D} {b o : Nat}
    {past : Bool} (h : Sm.place st d.site = some (b, past, o)) : b + o + Sm.subOff d < 4096 := by
  have hsub := ws_sub_le d
  generalize Sm.subOff d = u at hsub ⊢
  rcases d with ⟨site, v, k, acc⟩
  cases site <;> simp only [Sm.place, reduceCtorEq] at h
  all_goals (try split at h)
  all_goals
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    simp only [bandP, bandS]
  all_goals omega

theorem ws_nc_site {s : Softmax.Site}
    (h : (∃ o, Sm.pre s = some o) ∨ (∃ lo, Sm.endOff s = some lo) ∨ s = .setmax ∨ s = .bar1) :
    Sm.coll s = false ∧ softPE s = false := by
  rcases h with ⟨o, h⟩ | ⟨lo, h⟩ | rfl | rfl
  · cases s <;> simp_all [Sm.pre, Sm.coll, softPE]
  · cases s <;> simp_all [Sm.endOff, Sm.coll, softPE]
  · exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩

theorem ws_pe_rk {s : Softmax.Site} (h : softPE s = true) : ∃ r, TraceSoft.rk s = some r := by
  cases s <;> simp_all [softPE, TraceSoft.rk]

theorem ws_rk_ready {s : Softmax.Site} {r : Softmax.Rd} (h : TraceSoft.rk s = some r) :
    TraceSoft.siteE s = .ready 0 := by
  cases s <;> simp_all [TraceSoft.rk, TraceSoft.siteE]

theorem ws_fin_ready {s : Softmax.Site} (h : TraceSoft.FinS s) : TraceSoft.siteE s = .ready 0 := by
  cases s <;> simp_all [TraceSoft.FinS, TraceSoft.siteE]

theorem ws_clk_lt {s o1 o2 : Nat} (h : o1 < o2) : clk p s o1 < clk p s o2 := by
  unfold clk; omega

theorem ws_clk_next {s s' o1 o2 : Nat} (h : s < s') (ho : o1 < 4096) :
    clk p s o1 < clk p s' o2 := by
  unfold clk span; omega

theorem ws_clk_tail {s o : Nat} (hs : s ≤ bmax p) (ho : o < 4096) : clk p s o < tailBase p := by
  unfold tailBase clk span; omega

section Role
open TraceSoft TraceScan TraceSched
variable {S : CollSched L} {g : Nat}

/-- **`WarpSched.time` at a softmax role state.** -/
theorem ws_time_role (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (hub : ¬ HasUb X) (hS : SoftSched p L S) (hrb : ∀ k, RecvBefore L X S g k)
    (hg : g < L.threads) (hr : Role.ofWarp (Thread.warp L g) = .softmax) {k : Nat}
    {d : Softmax.Control.D} (hk : k ≤ (X.tr g).length)
    (hσ : Frame.stateAt (Thread.ctl p L) X g k = some (some (.inr ⟨.softmax, d⟩))) :
    ((Sm.coll d.site || softPE d.site) = true →
      Sm.time p L g d (cnt X g k) = softW p L (wkey L g) (ncoll X g k)) ∧
    ((Sm.coll d.site || softPE d.site) = false →
      Sm.time p L g d (cnt X g k) < softW p L (wkey L g) (ncoll X g k)) := by
  have hw := soft_warp hr
  have hF := Agree.smFits hp hX hub hS hg hr k d hk hσ (hrb k)
  have hEI := ws_einv hp hX hub hS hrb hg hr k d hk hσ
  have hnc : ncoll X g k = shc X g k + vtc X g k + ebc X g k := countP_wc _
  have hkey : wkey L g = (g / L.block, warp L g) := rfl
  have hN : nOf p L g = nC p L (g / L.block) := rfl
  have hst : Sm.stage L g = stOf (Thread.warp L g) := rfl
  have hst1 := gs3_stOf (Thread.warp L g)
  have hP7 := ws_P7 hp (g / L.block)
  have hns : cnt X g k Execution.isShfl = shc X g k := rfl
  have hpt : ∀ x o, x ≤ bmax p → o < 4096 → clk p x o < tailBase p := by
    intro x o hx ho; unfold tailBase clk span; nlinarith
  have hpe : primeBase p + 1006 < pipeBase p := by unfold pipeBase; omega
  rw [hnc, hEI, hkey]
  cases hrk : rk d.site with
  | some r =>
    obtain ⟨h1, h2, -, -, h5⟩ := (gs3_rf hp hX hub hS hrb hg hr hk hσ).1 r hrk
    have hready := ws_ready hp hF (ws_rk_ready hrk)
    obtain ⟨t, ht⟩ : ∃ t, Thread.tileMap p L (Iface.cta L g) = some t := by
      cases h : Thread.tileMap p L (g / L.block) with
      | none => simp [nOf, h] at h2
      | some t => exact ⟨t, h⟩
    have hn : nOf p L g = t.n := by
      have : Thread.tileMap p L (g / L.block) = some t := ht
      simp [nOf, this]
    have hb := Agree.tile_n_le_bmax ht
    have hno : NoUb X g k := fun _ _ _ he => Time.noUb_get hub he
    have hL := led hp hX hg hw hk hσ hno
    obtain ⟨b, past, o, hpl'⟩ := gs3_place_some (st := stOf (Thread.warp L g)) hrk
    have hslot := gs3_slot hrk hpl'
    have hS1 := gs3_led_S hL hrk
    have hSc : cnt X g k (Softmax.cls L g (.acquire 80)) = (ctOf L X g k).S := by
      simp only [cnt, gs3_acq, ctOf, ctL]
    have hT : Sm.time p L g d (cnt X g k) = clk p ((ctOf L X g k).C - 1 +
        rSh (stOf (Thread.warp L g)) d.site) (smOff (stOf (Thread.warp L g)) d) := by
      simp only [Sm.time, hst, hpl', smOff, hSc]
      congr 1
      simp only [slotOf]
      have : rSh (stOf (Thread.warp L g)) d.site ≤ 1 := by
        unfold rSh; split <;> (try split) <;> omega
      split <;> simp_all <;> omega
    obtain ⟨O1, O2, O3, O4, O5, O6, O7⟩ := ws_off hst1 hrk
    have heb : ebAt (nBOf p L g) (nOf p L g) d.site d.k (ctOf L X g k).C =
        2 * ((ctOf L X g k).C - 1) + ebOff d.site := by
      simp only [ebAt, hrk]
    rw [heb, hT, O1, Bool.false_or]
    generalize hC : (ctOf L X g k).C = C at *
    generalize hsh : rSh (stOf (Thread.warp L g)) d.site = sh at *
    generalize hof : smOff (stOf (Thread.warp L g)) d = of at *
    generalize hE : E0 (warp L g) = E at *
    rw [hn] at h2
    have hNt : nC p L (g / L.block) = t.n := hn
    have hcount : shc X g k + vtc X g k + (E + (2 * (C - 1) + ebOff d.site)) =
        3 + E0 (g / L.block, warp L g).2 + passLen p (g / L.block, warp L g).1 false +
          (2 * (C - 1) + ebOff d.site) := by
      simp only [← hE]; omega
    rw [hcount]
    have hkst : stOf (g / L.block, warp L g).2 = stOf (Thread.warp L g) := rfl
    clear hL hF hEI hpl' hslot hS1 hSc hT
    cases hpe' : softPE d.site
    · obtain ⟨Q1, Q2⟩ := O6 hpe'
      refine ⟨nofun, fun _ => ?_⟩
      rcases Nat.lt_or_ge (ebOff d.site) 1 with h0 | h0
      · obtain ⟨rfl, Q3⟩ := Q2 (by omega)
        rw [ws_W_round _ (by simp only [hNt]; omega), hkst,
          show (2 * (C - 1) + ebOff d.site) / 2 = C - 1 + 0 by omega,
          show (2 * (C - 1) + ebOff d.site) % 2 = 0 by omega]
        exact ws_clk_lt (by omega)
      · have h22 : ebOff d.site = 2 := by omega
        rw [h22]
        by_cases hCN : C < t.n
        · rw [ws_W_round _ (by simp only [hNt]; omega), hkst,
            show (2 * (C - 1) + 2) / 2 = C by omega, show (2 * (C - 1) + 2) % 2 = 0 by omega]
          rcases Nat.lt_or_ge sh 1 with hs0 | hs1
          · exact ws_clk_next (by omega) O3
          · have : sh = 1 := by omega
            subst this
            have := O7 rfl
            rw [show C - 1 + 1 = C by omega]
            exact ws_clk_lt (by omega)
        · have h1' := ws_W_tail (p := p) (L := L) (g / L.block, warp L g)
            (n := 3 + E0 (g / L.block, warp L g).2 + passLen p (g / L.block, warp L g).1 false +
              (2 * (C - 1) + 2)) (by simp only [hNt]; omega)
          have h2' := ws_clk_tail (p := p) (s := C - 1 + sh) (o := of) (by omega) O3
          omega
    · obtain ⟨Q1, Q2, Q3⟩ := O5 hpe'
      refine ⟨fun _ => ?_, nofun⟩
      rw [ws_W_round _ (by simp only [hNt]; omega), hkst, Q1, Q2]
      congr 1 <;> omega
  | none =>
    have hpe0 : softPE d.site = false := by
      cases h : softPE d.site
      · rfl
      · obtain ⟨r, hr'⟩ := ws_pe_rk h; rw [hrk] at hr'; cases hr'
    rw [hpe0, Bool.or_false]
    have hfb : ∀ x, ebAt (nBOf p L g) (nOf p L g) d.site d.k x =
        if lateS d.site || finB d.site then 2 * nC p L (g / L.block) else 0 := by
      intro x; simp only [ebAt, hrk]; rfl
    rw [hfb]
    have hkst : (g / L.block, warp L g).1 = g / L.block := rfl
    by_cases hfin : FinS d.site
    · -- the final statistics: after the rounds, before the tail
      have hfb1 : finB d.site = true := by
        rcases d with ⟨site, v, kk, acc⟩
        cases site <;> simp_all [FinS, finB]
      have hready := ws_ready hp hF (ws_fin_ready hfin)
      have hco : Sm.coll d.site = false := by
        rcases d with ⟨site, v, kk, acc⟩
        cases site <;> simp_all [FinS, Sm.coll]
      rw [hco]
      refine ⟨nofun, fun _ => ?_⟩
      have h1 := ws_W_tail (p := p) (L := L) (g / L.block, warp L g)
        (n := shc X g k + vtc X g k + (E0 (warp L g) + 2 * nC p L (g / L.block)))
        (by dsimp only; omega)
      simp only [hfb1, Bool.or_true, ↓reduceIte]
      refine lt_trans ?_ h1
      obtain ⟨b, past, o, hpl⟩ :
          ∃ b past o, Sm.place (Sm.stage L g) d.site = some (b, past, o) := by
        rcases d with ⟨site, v, kk, acc⟩
        cases site <;> simp only [FinS] at hfin <;> simp only [Sm.place] <;>
          (try split) <;> exact ⟨_, _, _, rfl⟩
      simp only [Sm.time, hpl]
      exact ws_clk_tail (by simp [slotOf]) (ws_place_lt (by rw [hst]; exact hst1) hpl)
    · have hpn : Sm.place (Sm.stage L g) d.site = none := gs3_place_none hrk hfin
      have hfb0 : finB d.site = false := by
        rcases d with ⟨site, v, kk, acc⟩
        cases site <;> simp_all [FinS, finB]
      simp only [hfb0, Bool.or_false]
      simp only [Sm.time, hpn]
      have hpb : pipeBase p ≤ endBase p := by unfold endBase tailBase clk; omega
      cases hpr : Sm.pre d.site with
      | some o =>
        simp only []
        obtain ⟨hl, ho⟩ := gs3_pre hpr
        have hc := ws_pre hp hF hpr
        rw [(ws_nc_site (.inl ⟨o, hpr⟩)).1, hl]
        refine ⟨nofun, fun _ => ?_⟩
        have := ws_W_pipe (p := p) (L := L) (g / L.block, warp L g)
          (n := shc X g k + vtc X g k + (E0 (warp L g) + 0)) (by dsimp only; omega)
        simp only [Bool.false_eq_true, ↓reduceIte]
        omega
      | none =>
      cases hend : Sm.endOff d.site with
      | some lo =>
        obtain ⟨l, o⟩ := lo
        simp only []
        obtain ⟨hl, ho⟩ := gs3_end hend
        have hc := ws_end hp hF hend
        rw [(ws_nc_site (.inr (.inl ⟨_, hend⟩))).1, ← hl]
        refine ⟨nofun, fun _ => ?_⟩
        cases l
        · simp only [Bool.false_eq_true, ↓reduceIte, endT, Nat.add_zero] at hc ⊢
          have := ws_W_pipe (p := p) (L := L) (g / L.block, warp L g)
            (n := shc X g k + vtc X g k + E0 (warp L g)) (by dsimp only; omega)
          omega
        · simp only [↓reduceIte, endT] at hc ⊢
          rw [ws_W_done (p := p) (L := L) (g / L.block, warp L g)
            (n := shc X g k + vtc X g k + (E0 (warp L g) + 2 * nC p L (g / L.block)))
            (by dsimp only; omega)]
          omega
      | none =>
        simp only []
        by_cases h0 : d.site = .setmax ∨ d.site = .bar1
        · have hst0 : (toE d).site = .start := by
            rcases h0 with h0 | h0 <;> simp [toE, h0, siteE]
          simp only [Fits, hst0] at hF
          obtain ⟨hs3, hv0⟩ := hF
          have hl0 : lateS d.site = false := by rcases h0 with h0 | h0 <;> rw [h0] <;> rfl
          rw [(ws_nc_site (.inr (.inr h0))).1, hl0]
          refine ⟨nofun, fun _ => ?_⟩
          simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
          rw [ws_W_first (p := p) (L := L) (g / L.block, warp L g)
            (n := shc X g k + vtc X g k + E0 (warp L g)) (by dsimp only; omega)
            (by dsimp only; omega)]
          dsimp only
          rcases h0 with h0 | h0 <;> simp only [h0, ↓reduceIte, scanBase, reduceCtorEq] <;>
            omega
        · have hs : Sm.coll d.site = true ∨ ∃ k, d.site = .word k := by
            rcases d with ⟨site, v, kk, acc⟩
            cases site <;> simp_all [Sm.coll, rk, FinS, Sm.pre, Sm.endOff]
          obtain ⟨c1, c2, c3⟩ := ws_scan hp hF hs
          have hs1 : d.site ≠ .setmax := fun h => h0 (.inl h)
          have hs2 : d.site ≠ .bar1 := fun h => h0 (.inr h)
          simp only [hs1, hs2, ↓reduceIte, gs3_late, hns]
          cases hl : lateS d.site
          · simp only [hl, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at c1 c2 c3 ⊢
            rw [ws_W_first (p := p) (L := L) (g / L.block, warp L g)
              (n := shc X g k + vtc X g k + E0 (warp L g)) (by dsimp only; omega)
              (by dsimp only; omega)]
            dsimp only
            have := passTime_eq scanBase (shc X g k + Sm.ballots d.site) (by simp [scanBase])
            refine ⟨fun h => ?_, fun h => ?_⟩
            · rw [h, this.1]; omega
            · rw [h]; omega
          · simp only [hl, ↓reduceIte] at c1 c2 c3 ⊢
            rw [ws_W_late (p := p) (L := L) (g / L.block, warp L g)
              (n := shc X g k + vtc X g k + (E0 (warp L g) + 2 * nC p L (g / L.block)))
              (by dsimp only; omega) (by dsimp only; omega)]
            dsimp only
            have := passTime_eq (endBase p) (shc X g k + Sm.ballots d.site)
              (by unfold endBase span; omega)
            refine ⟨fun h => ?_, fun h => ?_⟩
            · rw [h, this.1]; omega
            · rw [h]; omega

end Role

/-- **`WarpSched.time` of the softmax warps.** -/
theorem ws_time (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (hub : ¬ HasUb X) {S : TraceSched.CollSched L} (hS : TraceSoft.SoftSched p L S)
    (hrb : ∀ g < L.threads, ∀ k, TraceSched.RecvBefore L X S g k) {g k : Nat}
    (hg : g < L.threads) (hw : RoleGrp L .softmax g) {σ : (ctl p L g).D}
    (hk : k ≤ (X.tr g).length) (hσ : Frame.stateAt (ctl p L) X g k = some (some σ)) :
    (softC p L g σ = true →
      Time.time p L g (σ, cnt X g k) = softW p L (wkey L g) (ncoll X g k)) ∧
    (softC p L g σ = false →
      Time.time p L g (σ, cnt X g k) < softW p L (wkey L g) (ncoll X g k)) := by
  rcases σ with s | ⟨i, d⟩
  · exact ws_time_start hp hX hub hg hσ
  · have hi := no_stub hp hX hg hσ
    rw [hw] at hi
    subst hi
    exact ws_time_role hp hX hub hS (hrb g hg) hg hw hk hσ

/-- **The softmax warps' warp schedule** (`softC`, `softW`), given its schedule-free fields. -/
theorem softWarpSched (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (hub : ¬ HasUb X) {S : TraceSched.CollSched L} (hS : TraceSoft.SoftSched p L S)
    (hrb : ∀ g < L.threads, ∀ k, TraceSched.RecvBefore L X S g k)
    (hR : WarpSchedRest p L X (RoleGrp L .softmax) (softC p L)) :
    WarpSched p L X (RoleGrp L .softmax) (softC p L) (softW p L) where
  mono c n := softW_mono hp c n
  ev hg hG hσ he := ws_ev hp hX hub hg hG hσ he
  time hg hG hk hσ := ws_time hp hX hub hS hrb hg hG hk hσ
  stop := hR.stop
  tmpl := hR.tmpl
  same := hR.same
  rel := hR.rel
  exit := hR.exit

/-- **The softmax warps' group lag**, given the schedule-free fields of its warp schedule. -/
theorem softGroupLag_rest (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (ht : Frame.Tracked (ctl p L) X) (hub : ¬ HasUb X) (hf : Iface.ThreadFacts L X)
    {S : TraceSched.CollSched L} {pr : Nat → Nat → Bool} (hSs : TraceSoft.SoftSched p L S)
    (hSc : TraceScan.Follows L S .correction (TraceScan.Corr.corrColl p L pr)
      (TraceScan.Corr.corrTotal p L))
    (hSm : TraceScanMma.MmaSched p L S)
    (hrb : ∀ g < L.threads, ∀ k, TraceSched.RecvBefore L X S g k)
    (hR : WarpSchedRest p L X (RoleGrp L .softmax) (softC p L)) :
    GroupLag p L X (RoleGrp L .softmax) :=
  softGroupLag hp hX ht hub hf
    ⟨softC p L, softW p L, softWarpSched hp hX hub hSs hrb hR, softW_pos p L⟩
    (softTcLag hp hX ht hub hSs hrb) (bar2ArrLag hp hX ht hub hf hSs hSc hSm hrb)
    (softStatArrLag hp hX ht hub hSs hrb)

end GroupSoftW

end
end PTX.Kernels.TmlFa4Fwd.Proof.CollPins

namespace PTX.Kernels.TmlFa4Fwd.Proof.CollPins
open PTX PTX.V5 PTX.V5.Core PTX.V5.Progress PTX.Kernels.TmlFa4Fwd.Proof.Thread
open PTX.Kernels.TmlFa4Fwd.Proof.NextLag PTX.Kernels.TmlFa4Fwd.Proof.Time
open PTX.Kernels.TmlFa4Fwd.Proof.TraceSched
open PTX.Kernels.TmlFa4Fwd.Proof.TraceScan PTX.Kernels.TmlFa4Fwd.Proof.TraceScan.Corr

noncomputable section

variable {p : Params} {L : Launch} {m : Mem0} {X : Execution}

section RestCorr

/-! ## Generic helpers -/

/-- A warp-collective template fires a warp collective of its static part. -/
private theorem rs_fire {pc : Nat} {m : Tmpl} {s : CollShape} (h : tmplShape m = some s) :
    ∃ e o, Fires pc m e o ∧ kindShape e.kind = some s ∧ isWarpColl e = true := by
  cases m <;> simp only [tmplShape, reduceCtorEq, Option.some.injEq] at h <;> subst h
  case shfl md a b c k => exact ⟨⟨pc, .shfl md a b c (.pred false) false⟩, _, ⟨_, _, rfl, rfl⟩,
    rfl, rfl⟩
  case elect mask k => exact ⟨⟨pc, .elect mask 0 0⟩, _, ⟨_, _, rfl, rfl⟩, rfl, rfl⟩
  case warpBar mask t => exact ⟨⟨pc, .warpBar mask 0⟩, _, ⟨_, rfl, rfl⟩, rfl, rfl⟩
  case vote mask a k => exact ⟨⟨pc, .vote mask a 0⟩, _, ⟨_, rfl, rfl⟩, rfl, rfl⟩

/-- A role's first state is no collective site of the correction warps. -/
private theorem rs_init_C {g : Nat} (i : Role) :
    corrC p L g (.inr ⟨i, (roleCtl p L g i).init⟩) = false := by
  cases i <;> rfl

/-- A correction state's successor is defined at every blocking event of its table. -/
private theorem rs_noNone {g : Nat} {site : Correction.Site} {v : Correction.Control.V}
    {kk : Fin 4} {pc : Nat} {kd : Kind} (hu : ∀ f, kd ≠ .ub f)
    (hE : Correction.Control.Ev p L g ⟨site, v, kk⟩ ⟨pc, kd⟩)
    (hn' : Correction.Control.succ p L g ⟨site, v, kk⟩ ⟨pc, kd⟩ = none)
    (hb : kd.resume = .blocking false) : False := by
  cases kd <;> simp [Kind.resume] at hb
  all_goals (try (rename_i tk; cases tk <;> simp [TcKind.resume] at hb))
  all_goals (cases site <;>
    (try simp [Correction.Control.Ev, Correction.Ev, Correction.Control.D.scheduler,
      Correction.rdOrUb] at hE))
  all_goals first
    | (simp [Correction.Control.succ, Correction.succ, Correction.Control.D.scheduler] at hn';
        done)
    | (simp [Correction.Control.succ, Correction.succ, Correction.Control.D.scheduler] at hn'
       by_cases hk1 : kk = 1 <;> simp [hk1] at hn'; done)
    | (rename_i j; fin_cases j <;>
        simp [Correction.Control.succ, Correction.succ, Correction.Control.D.scheduler,
          Correction.enterRounds, Correction.D.ite] at hn')

/-! ## `stop` -/

/-- A correction lane's machine stops only at an event that does not block. -/
private theorem rs_stop_kind (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    {g k : Nat} (hg : g < L.threads) (hG : RoleGrp L .correction g) {σ : (ctl p L g).D}
    {e : Event} (hσ : Frame.stateAt (ctl p L) X g k = some (some σ))
    (he : X.get (g, k) = some e) (hue : ∀ f, e.kind ≠ .ub f)
    (hn : (ctl p L g).next σ e = none) : e.kind.resume ≠ .blocking false := by
  rcases σ with s | ⟨i, d⟩
  · have hE := start_ev hp hX he hue hσ
    have hx := inl_exit (R := roleCtl p L) hσ
    have hn' : Startup.succ L g s e = none :=
      Option.map_eq_none_iff.mp ((br_next_inl (R := roleCtl p L)).mp hn)
    obtain ⟨site, x1, x2, x3⟩ := s
    obtain ⟨pc, kd⟩ := e
    cases site with
    | sh j =>
      rcases j with ⟨_ | _ | _ | j, hj⟩ <;>
        first | (obtain ⟨r, ok, h⟩ := hE; simp only at h; subst h; simp [Kind.resume]) | omega
    | elect j =>
      rcases hE with ⟨inst, ld, -, h⟩ | ⟨x, h⟩
      · simp only at h; subst h; simp [Kind.resume]
      · exact absurd h (hue x)
    | init n => simp [Startup.succ] at hn'; split at hn' <;> simp at hn'
    | fence => simp [Startup.succ] at hn'
    | bar => simp [Startup.succ] at hn'
    | enter r => simp [exit] at hx
  · have hi := no_stub hp hX hg hσ
    rw [hG] at hi
    subst hi
    obtain ⟨t, ins, o, hat, hin, hc, hf⟩ := fires hp hX he hue hσ
    have hE := Correction.Control.shape hp hat hin hc hf hue
    have hn' : Correction.Control.succ p L g d e = none :=
      Option.map_eq_none_iff.mp ((br_next_inr (R := roleCtl p L)).mp hn)
    obtain ⟨pc, kd⟩ := e
    rcases d with ⟨site, v, kk⟩
    intro hb
    exact rs_noNone hue hE hn' hb

/-- **`WarpSchedRest.stop` of the correction warps.** -/
theorem rs_stop (hp : Pre p L m) (hmax : Maximal L kernel Assumptions.all m X)
    (htr : Frame.Tracked (ctl p L) X) (hub : ¬ HasUb X) {g : Nat} (hg : g < L.threads)
    (hG : RoleGrp L .correction g) (hpd : Frame.Pending L X g) :
    Frame.stateAt (ctl p L) X g (X.tr g).length ≠ none := by
  have hX := hmax.1
  intro hσ
  obtain ⟨t, hrun⟩ := Frame.run_some hX hub hpd
  obtain ⟨t1, f, hl, hout⟩ := Frame.end_dead (ctlSound hp) hg hrun hσ
  have hlen : 0 < (X.tr g).length := by
    rcases Nat.eq_zero_or_pos (X.tr g).length with h0 | h0
    · rw [h0, Frame.stateAt_zero] at hσ; cases hσ
    · exact h0
  obtain ⟨e, he⟩ := get_of_lt (X := X) (g := g) (show (X.tr g).length - 1 < (X.tr g).length by
    omega)
  have hue := Time.noUb_get hub he
  obtain ⟨σ, hσ0⟩ := followed hp hX htr he hue
  have hn : (ctl p L g).next σ e = none := by
    have h := Frame.stateAt_succ (C := ctl p L) (X := X) (g := g) he
    rw [show (X.tr g).length - 1 + 1 = (X.tr g).length by omega, hσ, hσ0] at h
    exact h.symm
  have hk := rs_stop_kind hp hX hg hG hσ0 he hue hn
  refine no_ub_reach hmax hg (Step.Released.of_get fun q hq => ?_) hrun hl hout
  rw [he] at hq
  cases hq
  exact hk

/-! ## `tmpl` -/

/-- A correction-lane event that is a warp collective is at a collective site, with a full
mask. -/
private theorem rs_ev_coll {g : Nat} {d : Correction.Control.D} {e : Event}
    (hev : Correction.Control.Ev p L g d e) (hw : isWarpColl e = true) :
    (cshfl d.site || cvt d.site) = true ∧ ∀ s, kindShape e.kind = some s → s.Full := by
  obtain ⟨pc, kd⟩ := e
  rcases d with ⟨site, v, kk⟩
  cases kd <;> simp only [isWarpColl, Bool.false_eq_true] at hw
  all_goals (cases site <;>
    simp [Correction.Control.Ev, Correction.Ev, Correction.Control.D.scheduler,
      Correction.rdOrUb, cshfl, cvt, kindShape, CollShape.Full] at hev ⊢)
  all_goals first | exact hev.1 | exact hev

/-- **`WarpSchedRest.tmpl` of the correction warps.** -/
theorem rs_tmpl (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X) {g : Nat}
    (hg : g < L.threads) (hG : RoleGrp L .correction g) {σ : (ctl p L g).D} {t : TState}
    {ins : Instr} (hσ : Frame.stateAt (ctl p L) X g (X.tr g).length = some (some σ))
    (hat : (ctl p L g).AtD σ t) (hinv : (ctl p L g).inv σ)
    (hc : kernel.code[(ctl p L g).pc σ]? = some ins)
    (hs : (tmplShape (eventTmpl Assumptions.all L g t ins.op)).isSome = true) :
    corrC p L g σ = true ∧
      ∀ s, tmplShape (eventTmpl Assumptions.all L g t ins.op) = some s → s.Full := by
  obtain ⟨s, hs'⟩ := Option.isSome_iff_exists.mp hs
  obtain ⟨e, o, hfi, hk, hw⟩ := rs_fire (pc := (ctl p L g).pc σ) hs'
  rw [hs']
  have hue : ∀ f, e.kind ≠ .ub f := fun f h => by
    obtain ⟨pc, kd⟩ := e; simp only at h; subst h; simp [isWarpColl] at hw
  rcases σ with s0 | ⟨i, d⟩
  · have hE : Startup.Ev L g s0 e := Startup.shape hp hat hc hfi
    have hx := inl_exit (R := roleCtl p L) hσ
    have hei := no_ei hp hX hg (by have := ofWarp_corr hp hG; omega) hσ
    obtain ⟨site, x1, x2, x3⟩ := s0
    obtain ⟨pc, kd⟩ := e
    cases site with
    | sh j =>
      refine ⟨rfl, fun s' h' => ?_⟩
      cases h'
      rcases j with ⟨_ | _ | _ | j, hj⟩
      all_goals first
        | omega
        | (obtain ⟨r, ok, h⟩ := hE; simp only at h; subst h
           simp only [kindShape, Option.some.injEq] at hk; subst hk; trivial)
    | elect j => cases hei
    | init n => cases hei
    | fence => have h : kd = .fenceMbarInit := hE; subst h; cases hw
    | bar => have h : kd = .bar 0 none .sync := hE; subst h; cases hw
    | enter r => simp [exit] at hx
  · have hi := no_stub hp hX hg hσ
    rw [hG] at hi
    subst hi
    have hev := Correction.Control.shape hp hat hinv hc hfi hue
    obtain ⟨hcoll, hfull⟩ := rs_ev_coll hev hw
    exact ⟨hcoll, fun s' h' => by cases h'; exact hfull _ hk⟩

/-! ## `rel` -/

/-- A correction state's successor after a blocking event of its table is no collective site. -/
private theorem rs_noBlkColl {g : Nat} {site : Correction.Site} {v : Correction.Control.V}
    {kk : Fin 4} {pc : Nat} {kd : Kind} {d : Correction.Control.D}
    (hE : Correction.Control.Ev p L g ⟨site, v, kk⟩ ⟨pc, kd⟩)
    (hs : Correction.Control.succ p L g ⟨site, v, kk⟩ ⟨pc, kd⟩ = some (some d))
    (hC : (cshfl d.site || cvt d.site) = true)
    (hb : kd.resume = .blocking false) : False := by
  cases kd <;> simp [Kind.resume] at hb
  all_goals (try (rename_i tk; cases tk <;> simp [TcKind.resume] at hb))
  all_goals (cases site <;>
    (try simp [Correction.Control.Ev, Correction.Ev, Correction.Control.D.scheduler,
      Correction.rdOrUb] at hE))
  all_goals first
    | (simp [Correction.Control.succ, Correction.succ, Correction.Control.D.scheduler,
        Correction.Control.erase] at hs
       subst hs; simp [cshfl, cvt] at hC)
    | (simp [Correction.Control.succ, Correction.succ, Correction.Control.D.scheduler,
        Correction.Control.erase] at hs
       by_cases hk1 : kk = 1 <;> simp [hk1] at hs
       subst hs; simp [cshfl, cvt] at hC)
    | (rename_i j; fin_cases j <;>
        simp [Correction.Control.succ, Correction.succ, Correction.Control.D.scheduler,
          Correction.Control.erase, Correction.enterRounds, Correction.D.ite] at hs <;>
        (try split_ifs at hs) <;> subst hs <;>
        first | (simp [cshfl, cvt] at hC; done) | simp_all [cshfl, cvt])

/-- The startup's last state enters a role. -/
private theorem rs_enterOf_site (s : Startup.D) : ∃ r, (Startup.enterOf s).site = .enter r := by
  unfold Startup.enterOf
  split_ifs <;> exact ⟨_, rfl⟩

/-- **No correction lane reaches a collective site by a blocking event.** -/
private theorem rs_last_blk (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    {h k : Nat} (hh : h < L.threads) (hG : RoleGrp L .correction h) {τ0 τ : (ctl p L h).D}
    {e : Event} (hτ0 : Frame.stateAt (ctl p L) X h k = some (some τ0))
    (he : X.get (h, k) = some e) (hue : ∀ f, e.kind ≠ .ub f)
    (hn : (ctl p L h).next τ0 e = some (some τ)) (hC : corrC p L h τ = true)
    (hb : e.kind.resume = .blocking false) : False := by
  rcases τ0 with s | ⟨i, d0⟩
  · have hE := start_ev hp hX he hue hτ0
    have hei := no_ei hp hX hh (by have := ofWarp_corr hp hG; omega) hτ0
    obtain ⟨site, x1, x2, x3⟩ := s
    obtain ⟨pc, kd⟩ := e
    cases site with
    | sh j =>
      rcases j with ⟨_ | _ | _ | j, hj⟩
      all_goals first
        | omega
        | (obtain ⟨r, ok, h⟩ := hE; simp only at h; subst h; simp [Kind.resume] at hb)
    | elect j => cases hei
    | init n => cases hei
    | fence =>
      have h : kd = .fenceMbarInit := hE
      subst h; simp [Kind.resume] at hb
    | bar =>
      rcases τ with s' | ⟨i, d⟩
      · have h1 := (br_next_inl (R := roleCtl p L)).mp hn
        change ((some (some (Startup.enterOf ⟨.bar, x1, x2, x3⟩))).map _) = _ at h1
        simp only [Option.map_some, Option.some.injEq] at h1
        unfold SiteMachine.enter at h1
        obtain ⟨r, hr⟩ := rs_enterOf_site ⟨.bar, x1, x2, x3⟩
        split at h1
        · cases h1
        · rename_i hx
          simp [exit, hr] at hx
      · obtain ⟨-, -, -, hd⟩ := br_next_inl_inr (R := roleCtl p L) hn
        cases eq_of_heq hd
        rw [rs_init_C] at hC
        cases hC
    | enter r => exact absurd (inl_exit (R := roleCtl p L) hτ0) (by simp [exit])
  · have hi := no_stub hp hX hh hτ0
    rw [hG] at hi
    subst hi
    obtain ⟨t, ins, o, hat, hin, hc, hf⟩ := fires hp hX he hue hτ0
    have hE := Correction.Control.shape hp hat hin hc hf hue
    rcases τ with s' | ⟨j, d⟩
    · exact (br_next_inr_inl (R := roleCtl p L) hn).elim
    obtain ⟨rfl, hsucc⟩ := br_next_inr_some (R := roleCtl p L) hn
    change Correction.Control.succ p L h d0 e = some (some d) at hsucc
    have hC' : (cshfl d.site || cvt d.site) = true := hC
    obtain ⟨pc, kd⟩ := e
    rcases d0 with ⟨site, v, kk⟩
    exact rs_noBlkColl hE hsucc hC' hb

/-- **`WarpSchedRest.rel` of the correction warps**: a lane at a collective end site reached it
by an event that does not block, so it is released. -/
theorem rs_rel (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (htr : Frame.Tracked (ctl p L) X) (hub : ¬ HasUb X) {h : Nat} {τ : (ctl p L h).D}
    (hh : h < L.threads) (hGh : RoleGrp L .correction h)
    (hτ : Frame.stateAt (ctl p L) X h (X.tr h).length = some (some τ))
    (hCh : corrC p L h τ = true) : Step.Released L X h := by
  rcases Nat.eq_zero_or_pos (X.tr h).length with h0 | hpos
  · exact released_nil (List.eq_nil_of_length_eq_zero h0)
  obtain ⟨e, he⟩ := get_of_lt (X := X) (g := h) (show (X.tr h).length - 1 < (X.tr h).length by
    omega)
  have hue := Time.noUb_get hub he
  by_cases hb : e.kind.resume = .blocking false
  swap
  · exact Step.Released.of_get fun q hq => by rw [he] at hq; cases hq; exact hb
  obtain ⟨τ0, hτ0⟩ := followed hp hX htr he hue
  have hnx : (ctl p L h).next τ0 e = some (some τ) := by
    have h1 := Frame.stateAt_succ (C := ctl p L) (X := X) (g := h) he
    rw [show (X.tr h).length - 1 + 1 = (X.tr h).length by omega, hτ, hτ0] at h1
    exact h1.symm
  exact (rs_last_blk hp hX hh hGh hτ0 he hue hnx hCh hb).elim

/-! ## Positions of the collective sites -/

private theorem rs_scan_eq {c : Nat} {k : Epilogue.Scan} {r : Nat}
    (h : TraceScan.ScanRound p c k r) : ge_scanSite.ge_scan k.late r = k := by
  obtain ⟨-, hr⟩ := h
  cases k <;> by_cases h0 : r = 0 <;> simp_all [ge_scanSite.ge_scan, Epilogue.Scan.late]

/-- **The position of a collective site** of a state holding the reference values: in pass
`late`, at offset `o` of the pass, at the site `ge_scanSite`. -/
private theorem rs_coll_pos (hp : Pre p L m) {g : Nat} {d : Epilogue.D} {ns nv : Nat}
    (hF : TraceScan.Fits p L g d ns nv) (hc : Out.coll d.site = true) :
    ∃ late n0 v0 o, TraceScan.PassStart p (g / L.block) late n0 v0 ∧ ns + nv = n0 + v0 + o ∧
      o < TraceScan.passLen p (g / L.block) late ∧
      d.site = ge_scanSite p (g / L.block) late o := by
  have round : ∀ {k : Epilogue.Scan} {r j : Nat}, TraceScan.ScanRound p (g / L.block) k r →
      j < 7 → 7 * r + j < 7 * (TraceScan.endR p (g / L.block) k.late + 1) ∧
        7 * r + j < TraceScan.passLen p (g / L.block) k.late := by
    intro k r j hR hj
    have h1 := hR.1.le_end (TraceScan.end_endR hp (c := g / L.block) (late := k.late))
    have h2 := NextLag.pl_reached hp hR.1
    omega
  cases hs : d.site <;> simp only [Out.coll, hs, Epilogue.Site.shfl, Epilogue.Site.ballot,
    Bool.false_eq_true, Bool.or_false, Bool.false_or] at hc <;>
    simp only [TraceScan.Fits, hs] at hF
  case down k =>
    obtain ⟨r, n0, v0, hP, hR, h1, h2, -⟩ := hF
    obtain ⟨hlt, hpl⟩ := round (j := 0) hR (by omega)
    refine ⟨k.late, n0, v0, 7 * r + 0, hP, by omega, hpl, ?_⟩
    unfold ge_scanSite
    simp only [hlt, ↓reduceIte, show (7 * r + 0) % 7 = 0 by omega,
      show (7 * r + 0) / 7 = r by omega, rs_scan_eq hR]
  case up k j =>
    obtain ⟨r, n0, v0, hP, hR, h1, h2, -⟩ := hF
    obtain ⟨hlt, hpl⟩ := round (j := 1 + j.val) hR (by omega)
    refine ⟨k.late, n0, v0, 7 * r + (1 + j.val), hP, by omega, hpl, ?_⟩
    unfold ge_scanSite
    have hm : (7 * r + (1 + j.val)) % 7 = 1 + j.val := by omega
    simp only [hlt, ↓reduceIte, hm, show 1 + j.val ≠ 0 by omega, show 1 + j.val < 6 by omega,
      dite_true, show (7 * r + (1 + j.val)) / 7 = r by omega, rs_scan_eq hR,
      Epilogue.Site.up.injEq, true_and]
    ext; simp
  case total k =>
    obtain ⟨r, n0, v0, hP, hR, h1, h2, -⟩ := hF
    obtain ⟨hlt, hpl⟩ := round (j := 6) hR (by omega)
    refine ⟨k.late, n0, v0, 7 * r + 6, hP, by omega, hpl, ?_⟩
    unfold ge_scanSite
    simp only [hlt, ↓reduceIte, show (7 * r + 6) % 7 = 6 by omega, show (6 : Nat) ≠ 0 by omega,
      show ¬ (6 : Nat) < 6 by omega, dite_false, show (7 * r + 6) / 7 = r by omega,
      rs_scan_eq hR]
  case vote late =>
    obtain ⟨R, n0, v0, hP, hE, h1, h2, -⟩ := hF
    obtain rfl := (TraceScan.endR_eq hp hE.1).symm
    have hl := NextLag.pl_vote hp hE.1 hE.2.2.2.2
    refine ⟨late, n0, v0, 7 * (TraceScan.endR p (g / L.block) late + 1), hP, by omega,
      by omega, ?_⟩
    unfold ge_scanSite
    simp
  case pre late =>
    obtain ⟨R, n0, v0, hP, hE, h1, h2, -, hB, hb⟩ := hF
    obtain rfl := (TraceScan.endR_eq hp hE.1).symm
    have hl := NextLag.pl_vote hp hE.1 hE.2.2.2.2
    have hbal := hB.unique (TraceScan.balOf_balv _)
    rw [hbal] at hb
    have hs1 := TraceScan.selN_pos (TraceScan.balv p (g / L.block) late
      (TraceScan.endR p (g / L.block) late))
    refine ⟨late, n0, v0, 7 * (TraceScan.endR p (g / L.block) late + 1) + 1, hP, by omega,
      by omega, ?_⟩
    unfold ge_scanSite
    simp [hb]
  case tiles late =>
    obtain ⟨R, n0, v0, hP, hE, h1, h2, -, hB, -⟩ := hF
    obtain rfl := (TraceScan.endR_eq hp hE.1).symm
    have hl := NextLag.pl_vote hp hE.1 hE.2.2.2.2
    have hbal := hB.unique (TraceScan.balOf_balv _)
    rw [hbal] at h1
    have hs1 := TraceScan.selN_pos (TraceScan.balv p (g / L.block) late
      (TraceScan.endR p (g / L.block) late))
    refine ⟨late, n0, v0, 7 * (TraceScan.endR p (g / L.block) late + 1) +
      TraceScan.selN (TraceScan.balv p (g / L.block) late (TraceScan.endR p (g / L.block) late)),
      hP, by omega, by omega, ?_⟩
    unfold ge_scanSite
    unfold TraceScan.selN at hs1 ⊢
    split_ifs at hs1 ⊢ <;> simp_all



/-- The correction pc of a scan site of the output warp. -/
@[expose] def rs_cpc : Epilogue.Site → Nat
  | .down k => (Correction.Site.down k).pc
  | .up k j => (Correction.Site.up k j).pc
  | .total k => (Correction.Site.total k).pc
  | .vote l => (Correction.Site.vote l).pc
  | .pre l => (Correction.Site.pre l).pc
  | .tiles l => (Correction.Site.tiles l).pc
  | _ => 0

/-- The rescale rounds of CTA `c`. -/
abbrev rs_nR (p : Params) (L : Launch) (c : Nat) : Nat := TraceScan.Corr.nR p L (c * L.block)

/-- The pc of a correction lane's collective with `n` collectives before it. -/
@[expose] def rs_pcOf (p : Params) (L : Launch) (c n : Nat) : Nat :=
  if h : n < 3 then (Startup.Site.sh ⟨n, h⟩).pc
  else if n - 3 < TraceScan.passLen p c false then rs_cpc (ge_scanSite p c false (n - 3))
  else if n - 3 - TraceScan.passLen p c false < 2 * rs_nR p L c then
    8009 + 219 * ((n - 3 - TraceScan.passLen p c false) % 2)
  else rs_cpc (ge_scanSite p c true (n - 3 - TraceScan.passLen p c false - 2 * rs_nR p L c))

/-- The collectives of a correction lane of CTA `c`. -/
@[expose] def rs_tot (p : Params) (L : Launch) (c : Nat) : Nat :=
  3 + TraceScan.passLen p c false +
    (if TraceScan.picks p c then 2 * rs_nR p L c + TraceScan.passLen p c true else 0)

private theorem rs_eLate_scan (c : Nat) (late : Bool) (o : Nat) :
    TraceScan.Corr.eLate (ge_scanSite p c late o) = late := by
  unfold ge_scanSite
  split_ifs <;> cases late <;>
    simp [TraceScan.Corr.eLate, ge_scanSite.ge_scan] <;> split_ifs <;> rfl

private theorem rs_scanLate (k : Epilogue.Scan) : Correction.scanLate k = k.late := by
  cases k <;> rfl

/-- The scan-like collective sites. -/
private theorem rs_scanlike {s : Correction.Site} (hC : (cshfl s || cvt s) = true)
    (hrv : ∀ st, s ≠ .rvote st) :
    IsRound s = false ∧ IsPost s = false ∧ IsPre s = false ∧
      TraceScan.Corr.eLate (siteE s) = lateOf s ∧ phV s = 0 ∧ Out.coll (siteE s) = true ∧
      s.pc = rs_cpc (siteE s) := by
  cases s <;> simp_all [cshfl, cvt, IsRound, IsPost, IsPre, TraceScan.Corr.eLate, siteE, lateOf,
    phV, Out.coll, Epilogue.Site.shfl, Epilogue.Site.ballot, rs_cpc, rs_scanLate]

private theorem rs_evE {d : Correction.Control.D} {e : Event}
    (hC : (cshfl d.site || cvt d.site) = true)
    (hrv : ∀ st, d.site ≠ .rvote st) (hE : EvE p L g (toE d) e) : Epilogue.Ev p L g (toE d) e := by
  rcases d with ⟨site, v, kk⟩
  cases site <;> simp_all [cshfl, cvt] <;> exact hE

/-- **A correction lane at a collective role state**: its pc, its count below the total, and the
static part of a warp collective there. -/
private theorem rs_rpos (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (hub : ¬ HasUb X) {S : CollSched L} {pr : Nat → Nat → Bool}
    (hSc : Follows L S .correction (corrColl p L pr) (corrTotal p L))
    (hrb : ∀ g < L.threads, ∀ k, RecvBefore L X S g k) {g k : Nat} (hg : g < L.threads)
    (hr : Role.ofWarp (Thread.warp L g) = .correction) {d : Correction.Control.D}
    (hk : k ≤ (X.tr g).length)
    (hσ : Frame.stateAt (Thread.ctl p L) X g k = some (some (.inr ⟨.correction, d⟩)))
    (hC : (cshfl d.site || cvt d.site) = true) :
    d.site.pc = rs_pcOf p L (g / L.block) (shc X g k + vtc X g k) ∧
      shc X g k + vtc X g k < rs_tot p L (g / L.block) ∧
      ∀ e, Correction.Control.Ev p L g d e → EvE p L g (toE d) e → isWarpColl e = true →
        kindShape e.kind = some (corrF p L (wkey L g) (shc X g k + vtc X g k)) := by
  have hsm : d.site ≠ .setmax := fun h => by rw [h] at hC; simp [cshfl, cvt] at hC
  obtain ⟨r, nv', hFit, hSide, hnv, -⟩ :=
    (Agree.corrFits hp hX hub hSc hg hr k d hk hσ).2 (hrb g hg k) (.inr hsm)
  have hR : nR p L g = rs_nR p L (g / L.block) := nR_block hp g
  have hF : corrF p L (wkey L g) = passVF p (g / L.block) (2 * rs_nR p L (g / L.block)) := rfl
  rw [hF]
  have hP1 := gm_passLen_ge (p := p) (g / L.block) false
  by_cases hrv : ∃ st, d.site = .rvote st
  · obtain ⟨st, hst⟩ := hrv
    rcases d with ⟨site, v, kk⟩
    simp only at hst
    subst hst
    have hRd : IsRound (Correction.Site.rvote st) = true := rfl
    simp only [Side, hRd, ↓reduceIte] at hSide
    obtain ⟨-, hR0, hR1, -⟩ := hSide
    simp only [Fits] at hFit
    obtain ⟨R, bal, ⟨hC1, hns, hnv'⟩, -, -⟩ := hFit
    obtain ⟨rfl, rfl, hpk⟩ := picked_eq hp hC1.1
    have hv : votes p (g / L.block) false = true := by
      simp only [picks, Bool.and_eq_true] at hpk; exact hpk.1
    have hn := nR_of_ge (p := p) (L := L) (g := g) hR0
    have hph : phV (Correction.Site.rvote st) = st.val := rfl
    simp only at hnv
    have hst2 := st.isLt
    have hpos : shc X g k + vtc X g k =
        3 + passLen p (g / L.block) false + (2 * r + st.val) := by
      simp only [passLen, hv, ↓reduceIte]
      omega
    rw [hpos]
    have hlt : 2 * r + st.val < 2 * rs_nR p L (g / L.block) := by omega
    refine ⟨?_, ?_, ?_⟩
    · unfold rs_pcOf
      simp only [show ¬ 3 + passLen p (g / L.block) false + (2 * r + st.val) < 3 by omega,
        dite_false, show ¬ 3 + passLen p (g / L.block) false + (2 * r + st.val) - 3 <
          passLen p (g / L.block) false by omega,
        show 3 + passLen p (g / L.block) false + (2 * r + st.val) - 3 -
          passLen p (g / L.block) false = 2 * r + st.val by omega, hlt, ↓reduceIte,
        show (2 * r + st.val) % 2 = st.val by omega]
      rfl
    · unfold rs_tot
      simp only [hpk, ↓reduceIte]
      omega
    · intro e hev _ _
      obtain ⟨pred, b, hk'⟩ := hev
      obtain ⟨pc, kd⟩ := e
      simp only at hk'
      subst hk'
      unfold passVF
      simp only [show ¬ 3 + passLen p (g / L.block) false + (2 * r + st.val) < 3 by omega,
        show ¬ 3 + passLen p (g / L.block) false + (2 * r + st.val) - 3 <
          passLen p (g / L.block) false by omega,
        show 3 + passLen p (g / L.block) false + (2 * r + st.val) - 3 -
          passLen p (g / L.block) false = 2 * r + st.val by omega, hlt, ↓reduceIte]
      rfl
  · push Not at hrv
    obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := rs_scanlike hC hrv
    simp only [Side, h1, h2, h3, Bool.false_eq_true, ↓reduceIte] at hSide
    have hc6 : Out.coll (toE d).site = true := h6
    obtain ⟨late, n0, v0, o, hP, hn, ho, hsite⟩ := rs_coll_pos hp hFit hc6
    have hl : lateOf d.site = late := by
      rw [← h4]; change TraceScan.Corr.eLate (toE d).site = late; rw [hsite, rs_eLate_scan]
    obtain ⟨hn0, hpk⟩ := TraceScan.passStart_pos hp hP
    rw [hl] at hSide
    have hnv2 : vtc X g k = nv' + 2 * r := by rw [hnv, h5, Nat.add_zero]
    have hpc : d.site.pc = rs_cpc (ge_scanSite p (g / L.block) late o) := by
      rw [h7, ← hsite]; rfl
    have hsh : ∀ e, Correction.Control.Ev p L g d e → EvE p L g (toE d) e →
        isWarpColl e = true → kindShape e.kind = some (passVF p (g / L.block)
          (2 * rs_nR p L (g / L.block)) (shc X g k + nv' +
            cond late (2 * rs_nR p L (g / L.block)) 0)) := by
      intro e _ hE hw
      have h := scan_site (x := 2 * rs_nR p L (g / L.block)) hp hFit (rs_evE hC hrv hE) hw
      rw [show TraceScan.Corr.eLate (toE d).site = late by rw [hsite, rs_eLate_scan]] at h
      exact h
    cases late
    · simp only [Bool.false_eq_true, ↓reduceIte] at hSide hn0
      subst hSide
      have hN : shc X g k + vtc X g k = 3 + o := by omega
      rw [hN]
      refine ⟨?_, ?_, ?_⟩
      · rw [hpc]; unfold rs_pcOf
        simp only [show ¬ 3 + o < 3 by omega, dite_false, show 3 + o - 3 = o by omega, ho,
          ↓reduceIte]
      · unfold rs_tot; split_ifs <;> omega
      · intro e hev hE hw
        rw [hsh e hev hE hw, Bool.cond_false, show shc X g k + nv' + 0 = 3 + o by omega]
    · simp only [↓reduceIte] at hSide hn0
      have hpk' := hpk rfl
      rw [hSide, hR] at hnv2
      have hN : shc X g k + vtc X g k = 3 + passLen p (g / L.block) false +
          2 * rs_nR p L (g / L.block) + o := by omega
      rw [hN]
      refine ⟨?_, ?_, ?_⟩
      · rw [hpc]; unfold rs_pcOf
        simp only [show ¬ 3 + passLen p (g / L.block) false + 2 * rs_nR p L (g / L.block) + o
            < 3 by omega, dite_false,
          show ¬ 3 + passLen p (g / L.block) false + 2 * rs_nR p L (g / L.block) + o - 3 <
            passLen p (g / L.block) false by omega,
          show ¬ 3 + passLen p (g / L.block) false + 2 * rs_nR p L (g / L.block) + o - 3 -
            passLen p (g / L.block) false < 2 * rs_nR p L (g / L.block) by omega,
          ↓reduceIte,
          show 3 + passLen p (g / L.block) false + 2 * rs_nR p L (g / L.block) + o - 3 -
            passLen p (g / L.block) false - 2 * rs_nR p L (g / L.block) = o by omega]
      · unfold rs_tot; simp only [hpk', ↓reduceIte]; omega
      · intro e hev hE hw
        rw [hsh e hev hE hw, Bool.cond_true, show shc X g k + nv' + 2 * rs_nR p L (g / L.block) =
          3 + passLen p (g / L.block) false + 2 * rs_nR p L (g / L.block) + o by omega]

@[expose] def rs_collIns (ins : Instr) : Bool :=
  match ins.op with
  | .warp w => match w.rule, w.kind, w.dsts, w.srcs, w.mask with
    | some .threadShfl, .shfl _, some _ :: _, [_, _, _], some _ => true
    | some .threadVote, .vote .ballot _, [some _], [.reg _], some _ => true
    | _, _, _, _, _ => false
  | _ => false

private theorem rs_collIns_tmpl {A : List Assumption} {g : Nat} {t : TState} {ins : Instr}
    (h : rs_collIns ins = true) :
    (∃ s, tmplShape (eventTmpl A L g t ins.op) = some s) ∨
      ∃ f, eventTmpl A L g t ins.op = .ub f := by
  obtain ⟨gd, op⟩ := ins
  cases op <;> simp only [rs_collIns, Bool.false_eq_true] at h
  rename_i w
  simp only [eventTmpl, warpTmpl]
  split
  case h_1 =>
    unfold shflTmpl
    split
    · split_ifs <;> simp [tmplShape]
    all_goals simp
  case h_2 =>
    unfold voteTmpl
    split
    · split_ifs <;> simp [tmplShape]
    all_goals simp
  all_goals first | exact .inr ⟨_, rfl⟩ | (exfalso; simp_all)

/-- The pcs of the correction warps' collective sites (the startup's three shuffles included). -/
@[expose] def rs_pcs : List Nat :=
  [25, 34, 35, 7762, 7823, 9090, 9146, 7781, 7785, 7789, 7793, 7797, 7844, 7847, 7850, 7853,
    7856, 9110, 9113, 9116, 9119, 9122, 9167, 9170, 9173, 9176, 9179, 7801, 7859, 9125, 9182,
    9194, 7873, 9199, 7880, 9200, 7884, 8009, 8228]

private theorem rs_pcsCode : rs_pcs.all (fun pc => match kernel.code[pc]? with
    | some ins => rs_collIns ins
    | none => false) = true := by kernel_rfl

private theorem rs_code {pc : Nat} (hm : pc ∈ rs_pcs) {ins : Instr}
    (hc : kernel.code[pc]? = some ins) : rs_collIns ins = true := by
  have h := List.all_eq_true.mp rs_pcsCode pc hm
  rw [hc] at h
  exact h

private theorem rs_site_pc {s : Correction.Site} (h : (cshfl s || cvt s) = true) :
    s.pc ∈ rs_pcs := by
  cases s <;> simp only [cshfl, cvt, Bool.false_eq_true, Bool.or_false, Bool.false_or] at h
  all_goals first
    | (rename_i k; cases k <;> decide)
    | (rename_i k j; cases k <;> fin_cases j <;> decide)
    | (rename_i j; fin_cases j <;> decide)


/-! ## End states, `same` and `exit` -/

/-- **A correction lane at a collective end state**: its pc and count, and the static part of
its site's template when that is no undefined behaviour. -/
private theorem rs_end (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (htr : Frame.Tracked (ctl p L) X) (hub : ¬ HasUb X) {S : CollSched L}
    {pr : Nat → Nat → Bool}
    (hSc : Follows L S .correction (corrColl p L pr) (corrTotal p L))
    (hrb : ∀ g < L.threads, ∀ k, RecvBefore L X S g k) {x : Nat} (hx : x < L.threads)
    (hG : RoleGrp L .correction x) {σ : (ctl p L x).D}
    (hσ : Frame.stateAt (ctl p L) X x (X.tr x).length = some (some σ))
    (hC : corrC p L x σ = true) :
    (ctl p L x).pc σ = rs_pcOf p L (x / L.block) (ncoll X x (X.tr x).length) ∧
      ncoll X x (X.tr x).length < rs_tot p L (x / L.block) ∧
      ∀ {t : TState} {ins : Instr}, (ctl p L x).AtD σ t → (ctl p L x).inv σ →
        kernel.code[(ctl p L x).pc σ]? = some ins →
        (∀ f, eventTmpl Assumptions.all L x t ins.op ≠ .ub f) →
        tmplShape (eventTmpl Assumptions.all L x t ins.op) =
          some (corrF p L (wkey L x) (ncoll X x (X.tr x).length)) := by
  have hnc := corr_counts hp hX htr hub hx hG (X.tr x).length
  rw [hnc]
  have htot3 : 3 ≤ rs_tot p L (x / L.block) := by unfold rs_tot; omega
  rcases σ with s0 | ⟨i, d⟩
  · have hx3 := inl_exit (R := roleCtl p L) hσ
    have hei := no_ei hp hX hx (by have := ofWarp_corr hp hG; omega) hσ
    have hv0 := start_vtc hp hX hx hσ
    obtain ⟨site, x1, x2, x3⟩ := s0
    cases site with
    | sh j =>
      have hsh : TraceScan.shc X x (X.tr x).length = j.val := (words hp hX hx hσ).2.2.2 j rfl
      rw [hsh, hv0, Nat.add_zero]
      have hpf : corrF p L (wkey L x) j.val = .shfl .idx 0 31 := by
        unfold corrF passVF; simp [show j.val < 3 from j.isLt]
      have hpc : rs_pcOf p L (x / L.block) j.val = (Startup.Site.sh j).pc := by
        unfold rs_pcOf; simp [j.isLt]
      refine ⟨hpc.symm, by have := j.isLt; omega, fun {t ins} hat _ hc hnu => ?_⟩
      rw [hpf]
      have hm : (Startup.Site.sh j).pc ∈ rs_pcs := by fin_cases j <;> decide
      rcases rs_collIns_tmpl (A := Assumptions.all) (L := L) (g := x) (t := t)
        (rs_code hm hc) with ⟨s, hs⟩ | ⟨f, hf⟩
      · obtain ⟨e, o, hfi, hk, -⟩ := rs_fire (pc := (Startup.Site.sh j).pc) hs
        have hE : Startup.Ev L x ⟨.sh j, x1, x2, x3⟩ e := Startup.shape hp hat hc hfi
        obtain ⟨pc, kd⟩ := e
        rw [hs]
        rcases j with ⟨_ | _ | _ | j, hj⟩
        all_goals first
          | omega
          | (obtain ⟨r, ok, h⟩ := hE; simp only at h; subst h
             simp only [kindShape] at hk; exact hk.symm)
      · exact absurd hf (hnu f)
    | elect j => cases hei
    | init n => cases hei
    | fence => simp [corrC] at hC
    | bar => simp [corrC] at hC
    | enter r => simp [exit] at hx3
  · have hi := no_stub hp hX hx hσ
    rw [hG] at hi
    subst hi
    have hcoll : (cshfl d.site || cvt d.site) = true := hC
    obtain ⟨hpc, hlt, hsh⟩ := rs_rpos hp hX hub hSc hrb hx hG le_rfl hσ hcoll
    have hpcd : (ctl p L x).pc (.inr ⟨.correction, d⟩) = d.site.pc := rfl
    refine ⟨by rw [hpcd, hpc], hlt, fun {t ins} hat hinv hc hnu => ?_⟩
    rw [hpcd] at hc
    rcases rs_collIns_tmpl (A := Assumptions.all) (L := L) (g := x) (t := t)
      (rs_code (rs_site_pc hcoll) hc) with ⟨s, hs⟩ | ⟨f, hf⟩
    · obtain ⟨e, o, hfi, hk, hw⟩ := rs_fire (pc := d.site.pc) hs
      have hue : ∀ f, e.kind ≠ .ub f := fun f h => by
        obtain ⟨pc, kd⟩ := e; simp only at h; subst h; simp [isWarpColl] at hw
      have hev := Correction.Control.shape hp hat hinv hc hfi hue
      have hE := evE_of (cta_eq hp hx) hat hinv hc hfi hev
      rw [hs, ← hk]
      exact hsh e hev hE hw
    · exact absurd hf (hnu f)

/-- **`WarpSchedRest.same` of the correction warps**, for templates that are no undefined
behaviour and states that satisfy their invariants (the premises `NextLag.coll_of` has; the
field as stated quantifies over all concrete states, where a ballot's predicate register is
free). -/
theorem rs_same (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (htr : Frame.Tracked (ctl p L) X) (hub : ¬ HasUb X) {S : CollSched L}
    {pr : Nat → Nat → Bool}
    (hSc : Follows L S .correction (corrColl p L pr) (corrTotal p L))
    (hrb : ∀ g < L.threads, ∀ k, RecvBefore L X S g k) {g h : Nat}
    {σ : (ctl p L g).D} {τ : (ctl p L h).D} {t t' : TState} {ins : Instr}
    (hw : SameWarp L g h) (hG : RoleGrp L .correction g)
    (hσ : Frame.stateAt (ctl p L) X g (X.tr g).length = some (some σ))
    (hτ : Frame.stateAt (ctl p L) X h (X.tr h).length = some (some τ))
    (hCg : corrC p L g σ = true) (hCh : corrC p L h τ = true)
    (hn : ncoll X g (X.tr g).length = ncoll X h (X.tr h).length)
    (hat : (ctl p L g).AtD σ t) (hat' : (ctl p L h).AtD τ t')
    (hc : kernel.code[(ctl p L g).pc σ]? = some ins)
    (hinv : (ctl p L g).inv σ) (hinv' : (ctl p L h).inv τ)
    (hnu : ∀ f, eventTmpl Assumptions.all L g t ins.op ≠ .ub f)
    (hnu' : ∀ ins', kernel.code[(ctl p L h).pc τ]? = some ins' →
      ∀ f, eventTmpl Assumptions.all L h t' ins'.op ≠ .ub f) :
    (ctl p L g).pc σ = (ctl p L h).pc τ ∧
      tmplShape (eventTmpl Assumptions.all L h t' ins.op) =
        tmplShape (eventTmpl Assumptions.all L g t ins.op) := by
  have hg : g < L.threads := hw.1.1
  have hh : h < L.threads := hw.1.2.1
  have hGh := roleGrp_closed hw hG
  have hcta : g / L.block = h / L.block := hw.1.2.2
  obtain ⟨p1, -, s1⟩ := rs_end hp hX htr hub hSc hrb hg hG hσ hCg
  obtain ⟨p2, -, s2⟩ := rs_end hp hX htr hub hSc hrb hh hGh hτ hCh
  have hpc : (ctl p L g).pc σ = (ctl p L h).pc τ := by rw [p1, p2, hcta, hn]
  refine ⟨hpc, ?_⟩
  rw [s1 hat hinv hc hnu, s2 hat' hinv' (hpc ▸ hc) (hnu' ins (hpc ▸ hc)), wkey_eq hw, hn]

/-- **`WarpSchedRest.exit` of the correction warps**: an exited lane made all its collectives,
more than a lane of its warp at a collective site. -/
theorem rs_exit (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (htr : Frame.Tracked (ctl p L) X) (hub : ¬ HasUb X) {S : CollSched L}
    {pr : Nat → Nat → Bool}
    (hSc : Follows L S .correction (corrColl p L pr) (corrTotal p L))
    (hrb : ∀ g < L.threads, ∀ k, RecvBefore L X S g k) {g h j pc : Nat}
    {σ : (ctl p L g).D} (hw : SameWarp L g h) (hG : RoleGrp L .correction g)
    (hσ : Frame.stateAt (ctl p L) X g (X.tr g).length = some (some σ))
    (hC : corrC p L g σ = true) (hx : X.get (h, j) = some ⟨pc, .exit⟩) :
    ncoll X g (X.tr g).length < ncoll X h (X.tr h).length := by
  have hg : g < L.threads := hw.1.1
  have hh : h < L.threads := hw.1.2.1
  have hGh := roleGrp_closed hw hG
  have hcta : g / L.block = h / L.block := hw.1.2.2
  obtain ⟨-, hlt, -⟩ := rs_end hp hX htr hub hSc hrb hg hG hσ hC
  rw [hcta] at hlt
  have hj : j + 1 = (X.tr h).length := by
    obtain ⟨r, hr⟩ := hX.thr h hh
    exact run_end_last hr (j := j) hx (.inr rfl)
  have hue : ∀ f, (Event.mk pc .exit).kind ≠ .ub f := fun f h => by cases h
  obtain ⟨τ, hτ⟩ := followed hp hX htr hx hue
  rcases τ with s | ⟨i, d⟩
  · exact absurd rfl (start_not_exit (start_ev hp hX hx hue hτ)
      (inl_exit (R := roleCtl p L) hτ))
  have hi := no_stub hp hX hh hτ
  rw [hGh] at hi
  subst hi
  obtain ⟨t, ins, o, hat, hin, hc, hfi⟩ := fires hp hX hx hue hτ
  have hev := Correction.Control.shape hp hat hin hc hfi hue
  obtain ⟨l, hsx⟩ : ∃ l, d.site = .exit l := by
    rcases d with ⟨site, v, kk⟩
    cases site <;> simp [Correction.Control.Ev, Correction.Ev, Correction.Control.D.scheduler,
      Correction.rdOrUb] at hev ⊢
  have hsm : d.site ≠ .setmax := by rw [hsx]; simp
  obtain ⟨r, nv', hFit, hSide, hnv, -⟩ :=
    (Agree.corrFits hp hX hub hSc hh hGh j d (by omega) hτ).2 (hrb h hh j) (.inr hsm)
  have hts : (toE d).site = .exit l := by simp only [toE, hsx, siteE]
  have hN := wc_exitN hp hFit hts
  have hpk := (cfits_exit hp hFit hts).2
  simp only [Side, hsx, IsRound, IsPost, IsPre, lateOf, Bool.false_eq_true, ↓reduceIte]
    at hSide
  have hph : phV d.site = 0 := by rw [hsx]; rfl
  have hR : nR p L h = rs_nR p L (h / L.block) := nR_block hp h
  have hnc := corr_counts hp hX htr hub hh hGh (X.tr h).length
  have hs1 := countP_succ (X := X) hx Execution.isShfl
  have hv1 := countP_succ (X := X) hx TraceScan.isVoteE
  have hnh : ncoll X h (X.tr h).length = TraceScan.shc X h j + TraceScan.vtc X h j := by
    rw [hnc]
    simp only [TraceScan.shc, TraceScan.vtc]
    rw [← hj, hs1, hv1]
    simp [Execution.isShfl, TraceScan.isVoteE]
  rw [hnh]
  unfold rs_tot at hlt
  rw [hpk] at hlt
  cases l
  · simp only [Bool.false_eq_true, ↓reduceIte] at hSide hN hlt
    omega
  · simp only [↓reduceIte] at hSide hN hlt
    rw [hR] at hSide
    omega

/-- **The schedule-free fields of the correction warps' warp schedule.** -/
theorem corrSchedRest (hp : Pre p L m) (hmax : Maximal L kernel Assumptions.all m X)
    (htr : Frame.Tracked (ctl p L) X) (hub : ¬ HasUb X) {S : CollSched L}
    {pr : Nat → Nat → Bool}
    (hSc : Follows L S .correction (corrColl p L pr) (corrTotal p L))
    (hrb : ∀ g < L.threads, ∀ k, RecvBefore L X S g k) :
    WarpSchedRest p L X (RoleGrp L .correction) (corrC p L) where
  stop hg hG hpd := rs_stop hp hmax htr hub hg hG hpd
  tmpl hg hG hσ hat hinv hc hs := rs_tmpl hp hmax.1 hg hG hσ hat hinv hc hs
  same hw hG hσ hτ hCg hCh hn hat hat' hc hinv hinv' hnu hnu' :=
    rs_same hp hmax.1 htr hub hSc hrb hw hG hσ hτ hCg hCh hn hat hat' hc hinv hinv' hnu hnu'
  rel hw hG _ hτ _ hCh _ _ :=
    rs_rel hp hmax.1 htr hub hw.1.2.1 (roleGrp_closed hw hG) hτ hCh
  exit hw hG hσ hC hx := rs_exit hp hmax.1 htr hub hSc hrb hw hG hσ hC hx

end RestCorr


/-- **The correction warps' group lag.** -/
theorem corrGroupLag_all (hp : Pre p L m) (hmax : Maximal L kernel Assumptions.all m X)
    (htr : Frame.Tracked (ctl p L) X) (hub : ¬ HasUb X) (hf : Iface.ThreadFacts L X)
    {S : CollSched L} {pr : Nat → Nat → Bool} (hI : InputWords p X) (hK : InputWordsK p X)
    (hSs : TraceSoft.SoftSched p L S)
    (hSc : Follows L S .correction (corrColl p L pr) (corrTotal p L))
    (hSm : TraceScanMma.MmaSched p L S) (hrb : ∀ g < L.threads, ∀ k, RecvBefore L X S g k) :
    GroupLag p L X (RoleGrp L .correction) :=
  corrGroupLag_rest hp hmax.1 htr hub hf hI hK hSs hSc hSm hrb
    (corrSchedRest hp hmax htr hub hSc hrb)

end
end PTX.Kernels.TmlFa4Fwd.Proof.CollPins

namespace PTX.Kernels.TmlFa4Fwd.Proof.CollPins
open PTX PTX.V5 PTX.V5.Core PTX.V5.Progress PTX.Kernels.TmlFa4Fwd.Proof.Thread
open PTX.Kernels.TmlFa4Fwd.Proof.NextLag PTX.Kernels.TmlFa4Fwd.Proof.Time
open PTX.Kernels.TmlFa4Fwd.Proof.TraceSched

noncomputable section

variable {p : Params} {L : Launch} {m : Mem0} {X : Execution}

section RestSoft

/-! ## `stop` -/

/-- A softmax state's successor is defined at every blocking event of its table. -/
private theorem ss_noNone {g : Nat} {site : Softmax.Site} {v : Softmax.Control.V}
    {kk : Fin 4} {acc : List Value} {pc : Nat} {kd : Kind} (hu : ∀ f, kd ≠ .ub f)
    (hE : Softmax.Control.Ev p L g ⟨site, v, kk, acc⟩ ⟨pc, kd⟩)
    (hn' : Softmax.Control.succ p L g ⟨site, v, kk, acc⟩ ⟨pc, kd⟩ = none)
    (hb : kd.resume = .blocking false) : False := by
  cases kd <;> simp [Kind.resume] at hb
  all_goals (try (rename_i tk; cases tk <;> simp [TcKind.resume] at hb))
  all_goals (cases site <;>
    (try simp [Softmax.Control.Ev, Softmax.rdOrUb, Softmax.tcLdOrUb] at hE))
  all_goals first
    | (simp [Softmax.Control.succ] at hn'; done)
    | (simp [Softmax.Control.succ] at hn'; split at hn' <;> simp_all; done)
    | (rename_i r q; cases r <;> fin_cases q <;> simp [Softmax.Control.succ] at hn' <;>
        split at hn' <;> simp_all)

/-- A softmax lane's machine stops only at an event that does not block. -/
private theorem ss_stop_kind (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    {g k : Nat} (hg : g < L.threads) (hG : RoleGrp L .softmax g) {σ : (ctl p L g).D}
    {e : Event} (hσ : Frame.stateAt (ctl p L) X g k = some (some σ))
    (he : X.get (g, k) = some e) (hue : ∀ f, e.kind ≠ .ub f)
    (hn : (ctl p L g).next σ e = none) : e.kind.resume ≠ .blocking false := by
  rcases σ with s | ⟨i, d⟩
  · have hE := start_ev hp hX he hue hσ
    have hx := inl_exit (R := roleCtl p L) hσ
    have hn' : Startup.succ L g s e = none :=
      Option.map_eq_none_iff.mp ((br_next_inl (R := roleCtl p L)).mp hn)
    obtain ⟨site, x1, x2, x3⟩ := s
    obtain ⟨pc, kd⟩ := e
    cases site with
    | sh j =>
      rcases j with ⟨_ | _ | _ | j, hj⟩ <;>
        first | (obtain ⟨r, ok, h⟩ := hE; simp only at h; subst h; simp [Kind.resume]) | omega
    | elect j =>
      rcases hE with ⟨inst, ld, -, h⟩ | ⟨x, h⟩
      · simp only at h; subst h; simp [Kind.resume]
      · exact absurd h (hue x)
    | init n => simp [Startup.succ] at hn'; split at hn' <;> simp at hn'
    | fence => simp [Startup.succ] at hn'
    | bar => simp [Startup.succ] at hn'
    | enter r => simp [exit] at hx
  · have hi := no_stub hp hX hg hσ
    rw [hG] at hi
    subst hi
    obtain ⟨t, ins, o, hat, hin, hc, hf⟩ := fires hp hX he hue hσ
    have hE := Softmax.Control.shape hp hg hat hin.1 hc hf
    have hn' : Softmax.Control.succ p L g d e = none :=
      Option.map_eq_none_iff.mp ((br_next_inr (R := roleCtl p L)).mp hn)
    obtain ⟨pc, kd⟩ := e
    rcases d with ⟨site, v, kk, acc⟩
    intro hb
    exact ss_noNone hue hE hn' hb

/-- **`WarpSchedRest.stop` of the softmax warps.** -/
theorem ss_stop (hp : Pre p L m) (hmax : Maximal L kernel Assumptions.all m X)
    (htr : Frame.Tracked (ctl p L) X) (hub : ¬ HasUb X) {g : Nat} (hg : g < L.threads)
    (hG : RoleGrp L .softmax g) (hpd : Frame.Pending L X g) :
    Frame.stateAt (ctl p L) X g (X.tr g).length ≠ none := by
  have hX := hmax.1
  intro hσ
  obtain ⟨t, hrun⟩ := Frame.run_some hX hub hpd
  obtain ⟨t1, f, hl, hout⟩ := Frame.end_dead (ctlSound hp) hg hrun hσ
  have hlen : 0 < (X.tr g).length := by
    rcases Nat.eq_zero_or_pos (X.tr g).length with h0 | h0
    · rw [h0, Frame.stateAt_zero] at hσ; cases hσ
    · exact h0
  obtain ⟨e, he⟩ := get_of_lt (X := X) (g := g) (show (X.tr g).length - 1 < (X.tr g).length by
    omega)
  have hue := Time.noUb_get hub he
  obtain ⟨σ, hσ0⟩ := followed hp hX htr he hue
  have hn : (ctl p L g).next σ e = none := by
    have h := Frame.stateAt_succ (C := ctl p L) (X := X) (g := g) he
    rw [show (X.tr g).length - 1 + 1 = (X.tr g).length by omega, hσ, hσ0] at h
    exact h.symm
  have hk := ss_stop_kind hp hX hg hG hσ0 he hue hn
  refine no_ub_reach hmax hg (Step.Released.of_get fun q hq => ?_) hrun hl hout
  rw [he] at hq
  cases hq
  exact hk

/-! ## `tmpl` -/

private theorem ss_fire {pc : Nat} {m : Tmpl} {s : CollShape} (h : tmplShape m = some s) :
    ∃ e o, Fires pc m e o ∧ kindShape e.kind = some s ∧ isWarpColl e = true := by
  cases m <;> simp only [tmplShape, reduceCtorEq, Option.some.injEq] at h <;> subst h
  case shfl md a b c k => exact ⟨⟨pc, .shfl md a b c (.pred false) false⟩, _, ⟨_, _, rfl, rfl⟩,
    rfl, rfl⟩
  case elect mask k => exact ⟨⟨pc, .elect mask 0 0⟩, _, ⟨_, _, rfl, rfl⟩, rfl, rfl⟩
  case warpBar mask t => exact ⟨⟨pc, .warpBar mask 0⟩, _, ⟨_, rfl, rfl⟩, rfl, rfl⟩
  case vote mask a k => exact ⟨⟨pc, .vote mask a 0⟩, _, ⟨_, rfl, rfl⟩, rfl, rfl⟩

/-- A softmax-lane event that is a warp collective is at a collective site, with a full mask. -/
private theorem ss_ev_coll {g : Nat} {d : Softmax.Control.D} {e : Event}
    (hev : Softmax.Control.Ev p L g d e) (hw : isWarpColl e = true) :
    (Sm.coll d.site || softPE d.site) = true ∧ ∀ s, kindShape e.kind = some s → s.Full := by
  obtain ⟨pc, kd⟩ := e
  rcases d with ⟨site, v, kk, acc⟩
  cases kd <;> simp only [isWarpColl, Bool.false_eq_true] at hw
  all_goals (cases site <;>
    simp [Softmax.Control.Ev, Softmax.rdOrUb, Softmax.tcLdOrUb, Sm.coll, softPE, kindShape,
      CollShape.Full] at hev ⊢)
  all_goals first | exact hev.2 | exact hev.1 | exact hev

/-- **`WarpSchedRest.tmpl` of the softmax warps.** -/
theorem ss_tmpl (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X) {g : Nat}
    (hg : g < L.threads) (hG : RoleGrp L .softmax g) {σ : (ctl p L g).D} {t : TState}
    {ins : Instr} (hσ : Frame.stateAt (ctl p L) X g (X.tr g).length = some (some σ))
    (hat : (ctl p L g).AtD σ t) (hinv : (ctl p L g).inv σ)
    (hc : kernel.code[(ctl p L g).pc σ]? = some ins)
    (hs : (tmplShape (eventTmpl Assumptions.all L g t ins.op)).isSome = true) :
    softC p L g σ = true ∧
      ∀ s, tmplShape (eventTmpl Assumptions.all L g t ins.op) = some s → s.Full := by
  obtain ⟨s, hs'⟩ := Option.isSome_iff_exists.mp hs
  obtain ⟨e, o, hfi, hk, hw⟩ := ss_fire (pc := (ctl p L g).pc σ) hs'
  rw [hs']
  rcases σ with s0 | ⟨i, d⟩
  · have hE : Startup.Ev L g s0 e := Startup.shape hp hat hc hfi
    have hx := inl_exit (R := roleCtl p L) hσ
    obtain ⟨site, x1, x2, x3⟩ := s0
    obtain ⟨pc, kd⟩ := e
    cases site with
    | sh j =>
      refine ⟨rfl, fun s' h' => ?_⟩
      cases h'
      rcases j with ⟨_ | _ | _ | j, hj⟩
      all_goals first
        | omega
        | (obtain ⟨r, ok, h⟩ := hE; simp only at h; subst h
           simp only [kindShape, Option.some.injEq] at hk; subst hk; trivial)
    | elect j =>
      refine ⟨rfl, fun s' h' => ?_⟩
      cases h'
      rcases hE with ⟨inst, ld, -, h⟩ | ⟨x, h⟩ <;> simp only at h <;> subst h
      · simp only [kindShape, Option.some.injEq] at hk; subst hk; rfl
      · simp [isWarpColl] at hw
    | init n =>
      rcases hE with ⟨l, c, h⟩ | ⟨x, h⟩ <;> simp only at h <;> subst h <;>
        simp [isWarpColl] at hw
    | fence => have h : kd = .fenceMbarInit := hE; subst h; cases hw
    | bar => have h : kd = .bar 0 none .sync := hE; subst h; cases hw
    | enter r => simp [exit] at hx
  · have hi := no_stub hp hX hg hσ
    rw [hG] at hi
    subst hi
    have hev := Softmax.Control.shape hp hg hat hinv.1 hc hfi
    obtain ⟨hcoll, hfull⟩ := ss_ev_coll hev hw
    exact ⟨hcoll, fun s' h' => by cases h'; exact hfull _ hk⟩


/-! ## Positions -/

private theorem ss_scan_eq {c : Nat} {k : Epilogue.Scan} {r : Nat}
    (h : TraceScan.ScanRound p c k r) : ge_scanSite.ge_scan k.late r = k := by
  obtain ⟨-, hr⟩ := h
  cases k <;> by_cases h0 : r = 0 <;> simp_all [ge_scanSite.ge_scan, Epilogue.Scan.late]

/-- **The position of a collective site** of a state holding the reference values: in pass
`late`, at offset `o` of the pass, at the site `ge_scanSite`. -/
private theorem ss_coll_pos (hp : Pre p L m) {g : Nat} {d : Epilogue.D} {ns nv : Nat}
    (hF : TraceScan.Fits p L g d ns nv) (hc : Out.coll d.site = true) :
    ∃ late n0 v0 o, TraceScan.PassStart p (g / L.block) late n0 v0 ∧ ns + nv = n0 + v0 + o ∧
      o < TraceScan.passLen p (g / L.block) late ∧
      d.site = ge_scanSite p (g / L.block) late o := by
  have round : ∀ {k : Epilogue.Scan} {r j : Nat}, TraceScan.ScanRound p (g / L.block) k r →
      j < 7 → 7 * r + j < 7 * (TraceScan.endR p (g / L.block) k.late + 1) ∧
        7 * r + j < TraceScan.passLen p (g / L.block) k.late := by
    intro k r j hR hj
    have h1 := hR.1.le_end (TraceScan.end_endR hp (c := g / L.block) (late := k.late))
    have h2 := NextLag.pl_reached hp hR.1
    omega
  cases hs : d.site <;> simp only [Out.coll, hs, Epilogue.Site.shfl, Epilogue.Site.ballot,
    Bool.false_eq_true, Bool.or_false, Bool.false_or] at hc <;>
    simp only [TraceScan.Fits, hs] at hF
  case down k =>
    obtain ⟨r, n0, v0, hP, hR, h1, h2, -⟩ := hF
    obtain ⟨hlt, hpl⟩ := round (j := 0) hR (by omega)
    refine ⟨k.late, n0, v0, 7 * r + 0, hP, by omega, hpl, ?_⟩
    unfold ge_scanSite
    simp only [hlt, ↓reduceIte, show (7 * r + 0) % 7 = 0 by omega,
      show (7 * r + 0) / 7 = r by omega, ss_scan_eq hR]
  case up k j =>
    obtain ⟨r, n0, v0, hP, hR, h1, h2, -⟩ := hF
    obtain ⟨hlt, hpl⟩ := round (j := 1 + j.val) hR (by omega)
    refine ⟨k.late, n0, v0, 7 * r + (1 + j.val), hP, by omega, hpl, ?_⟩
    unfold ge_scanSite
    have hm : (7 * r + (1 + j.val)) % 7 = 1 + j.val := by omega
    simp only [hlt, ↓reduceIte, hm, show 1 + j.val ≠ 0 by omega, show 1 + j.val < 6 by omega,
      dite_true, show (7 * r + (1 + j.val)) / 7 = r by omega, ss_scan_eq hR,
      Epilogue.Site.up.injEq, true_and]
    ext; simp
  case total k =>
    obtain ⟨r, n0, v0, hP, hR, h1, h2, -⟩ := hF
    obtain ⟨hlt, hpl⟩ := round (j := 6) hR (by omega)
    refine ⟨k.late, n0, v0, 7 * r + 6, hP, by omega, hpl, ?_⟩
    unfold ge_scanSite
    simp only [hlt, ↓reduceIte, show (7 * r + 6) % 7 = 6 by omega, show (6 : Nat) ≠ 0 by omega,
      show ¬ (6 : Nat) < 6 by omega, dite_false, show (7 * r + 6) / 7 = r by omega,
      ss_scan_eq hR]
  case vote late =>
    obtain ⟨R, n0, v0, hP, hE, h1, h2, -⟩ := hF
    obtain rfl := (TraceScan.endR_eq hp hE.1).symm
    have hl := NextLag.pl_vote hp hE.1 hE.2.2.2.2
    refine ⟨late, n0, v0, 7 * (TraceScan.endR p (g / L.block) late + 1), hP, by omega,
      by omega, ?_⟩
    unfold ge_scanSite
    simp
  case pre late =>
    obtain ⟨R, n0, v0, hP, hE, h1, h2, -, hB, hb⟩ := hF
    obtain rfl := (TraceScan.endR_eq hp hE.1).symm
    have hl := NextLag.pl_vote hp hE.1 hE.2.2.2.2
    have hbal := hB.unique (TraceScan.balOf_balv _)
    rw [hbal] at hb
    have hs1 := TraceScan.selN_pos (TraceScan.balv p (g / L.block) late
      (TraceScan.endR p (g / L.block) late))
    refine ⟨late, n0, v0, 7 * (TraceScan.endR p (g / L.block) late + 1) + 1, hP, by omega,
      by omega, ?_⟩
    unfold ge_scanSite
    simp [hb]
  case tiles late =>
    obtain ⟨R, n0, v0, hP, hE, h1, h2, -, hB, -⟩ := hF
    obtain rfl := (TraceScan.endR_eq hp hE.1).symm
    have hl := NextLag.pl_vote hp hE.1 hE.2.2.2.2
    have hbal := hB.unique (TraceScan.balOf_balv _)
    rw [hbal] at h1
    have hs1 := TraceScan.selN_pos (TraceScan.balv p (g / L.block) late
      (TraceScan.endR p (g / L.block) late))
    refine ⟨late, n0, v0, 7 * (TraceScan.endR p (g / L.block) late + 1) +
      TraceScan.selN (TraceScan.balv p (g / L.block) late (TraceScan.endR p (g / L.block) late)),
      hP, by omega, by omega, ?_⟩
    unfold ge_scanSite
    unfold TraceScan.selN at hs1 ⊢
    split_ifs at hs1 ⊢ <;> simp_all




/-- The softmax pc of a scan site of the output warp. -/
@[expose] def ss_spc : Epilogue.Site → Nat
  | .down k => (Softmax.Site.down k).pc
  | .up k j => (Softmax.Site.up k j).pc
  | .total k => (Softmax.Site.total k).pc
  | .vote l => (Softmax.Site.vote l).pc
  | .pre l => (Softmax.Site.pre l).pc
  | .tiles l => (Softmax.Site.tiles l).pc
  | _ => 0

/-- The round kind of round `u` of a warp with `nB` Bias rounds. -/
@[expose] def ss_rd (nB u : Nat) : Softmax.Rd :=
  if u = 0 then .first else if u ≤ nB then .bias else .plain

/-- The pc of a softmax lane's collective with `n` collectives before it. -/
@[expose] def softPcOf (p : Params) (L : Launch) (c w n : Nat) : Nat :=
  if h : n < 3 then (Startup.Site.sh ⟨n, h⟩).pc
  else if n < 3 + E0 w then Startup.electPc ⟨(n - 3) % 16, Nat.mod_lt _ (by decide)⟩
  else if n - 3 - E0 w < TraceScan.passLen p c false then
    ss_spc (ge_scanSite p c false (n - 3 - E0 w))
  else if n - 3 - E0 w - TraceScan.passLen p c false < 2 * nC p L c then
    (if (n - 3 - E0 w - TraceScan.passLen p c false) % 2 = 0 then
      Softmax.Site.pws (ss_rd (nBW p L c w) ((n - 3 - E0 w - TraceScan.passLen p c false) / 2))
    else
      Softmax.Site.pel (ss_rd (nBW p L c w)
        ((n - 3 - E0 w - TraceScan.passLen p c false) / 2))).pc
  else ss_spc (ge_scanSite p c true
    (n - 3 - E0 w - TraceScan.passLen p c false - 2 * nC p L c))

/-- The collectives of a softmax lane of warp `w` of CTA `c`. -/
@[expose] def softTot (p : Params) (L : Launch) (c w : Nat) : Nat :=
  3 + E0 w + TraceScan.passLen p c false +
    (if TraceScan.picks p c then 2 * nC p L c + TraceScan.passLen p c true else 0)

/-- The scan-like collective sites. -/
private theorem ss_scanlike {s : Softmax.Site} (hC : Sm.coll s = true) :
    TraceSoft.rk s = none ∧ finB s = false ∧
      TraceSoft.lateS s = TraceScan.Corr.eLate (TraceSoft.siteE s) ∧
      Out.coll (TraceSoft.siteE s) = true ∧ s.pc = ss_spc (TraceSoft.siteE s) := by
  cases s <;> simp_all [Sm.coll, TraceSoft.rk, finB, TraceSoft.lateS, TraceSoft.siteE,
    TraceScan.Corr.eLate, Out.coll, Epilogue.Site.shfl, Epilogue.Site.ballot, ss_spc]

private theorem ss_eLate_scan (c : Nat) (late : Bool) (o : Nat) :
    TraceScan.Corr.eLate (ge_scanSite p c late o) = late := by
  unfold ge_scanSite
  split_ifs <;> cases late <;>
    simp [TraceScan.Corr.eLate, ge_scanSite.ge_scan] <;> split_ifs <;> rfl

private theorem ss_pe {s : Softmax.Site} (h : softPE s = true) :
    ∃ r, (s = .pws r ∧ ebOff s = 0) ∨ (s = .pel r ∧ ebOff s = 1) := by
  cases s <;> simp_all [softPE, ebOff]

private theorem ss_rd_eq {nB n C : Nat} {r : Softmax.Rd}
    (hR : 1 ≤ C ∧ C - 1 < n ∧ (r = .first ↔ C - 1 = 0) ∧
      (r = .bias ↔ 1 ≤ C - 1 ∧ C - 1 ≤ nB) ∧ (r = .plain ↔ nB < C - 1)) :
    ss_rd nB (C - 1) = r := by
  obtain ⟨-, -, h1, h2, h3⟩ := hR
  unfold ss_rd
  cases r <;> simp_all
  omega

section Pos
open TraceSoft TraceScan TraceSched
variable {S : CollSched L} {g : Nat}

/-- **A softmax lane at a collective role state**: its pc and its count below the total. -/
theorem ss_rpos (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (hub : ¬ HasUb X) (hS : SoftSched p L S) (hrb : ∀ k, RecvBefore L X S g k)
    (hg : g < L.threads) (hr : Role.ofWarp (Thread.warp L g) = .softmax) {k : Nat}
    {d : Softmax.Control.D} (hk : k ≤ (X.tr g).length)
    (hσ : Frame.stateAt (Thread.ctl p L) X g k = some (some (.inr ⟨.softmax, d⟩)))
    (hC : (Sm.coll d.site || softPE d.site) = true) :
    d.site.pc = softPcOf p L (g / L.block) (warp L g) (ncoll X g k) ∧
      ncoll X g k < softTot p L (g / L.block) (warp L g) := by
  have hF := Agree.smFits hp hX hub hS hg hr k d hk hσ (hrb k)
  have hEI := ws_einv hp hX hub hS hrb hg hr k d hk hσ
  have hnc : ncoll X g k = shc X g k + vtc X g k + ebc X g k := countP_wc _
  have hN : nOf p L g = nC p L (g / L.block) := rfl
  have hP7 := ws_P7 hp (g / L.block)
  have hgrid : g / L.block < L.grid := by
    have : g < L.grid * L.block := hg
    exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact this)
  rw [hnc, hEI]
  cases hcoll : Sm.coll d.site
  · simp only [hcoll, Bool.false_or] at hC
    obtain ⟨r, hs⟩ := ss_pe hC
    have hrk : rk d.site = some r := by rcases hs with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;> rfl
    have hR := (gs3_rf hp hX hub hS hrb hg hr hk hσ).1 r hrk
    have hl : shc X g k + vtc X g k = 3 + passLen p (g / L.block) false :=
      ready_len hp hF (ws_rk_ready hrk)
    have heb : ebAt (nBOf p L g) (nOf p L g) d.site d.k (ctOf L X g k).C =
        2 * ((ctOf L X g k).C - 1) + ebOff d.site := by
      simp only [ebAt, hrk]
    rw [heb]
    have hrd := ss_rd_eq hR
    rw [← nBW_eq hp g] at hrd
    obtain ⟨t, ht⟩ : ∃ t, Thread.tileMap p L (g / L.block) = some t := by
      cases h : Thread.tileMap p L (g / L.block) with
      | none => simp [nOf, h] at hR
      | some t => exact ⟨t, rfl⟩
    have hpk : picks p (g / L.block) = true := (Agree.picks_iff hp hgrid).mpr ⟨t, ht⟩
    have hlt : (ctOf L X g k).C - 1 < nC p L (g / L.block) := by rw [← hN]; exact hR.2.1
    have hcta : Iface.cta L g = g / L.block := rfl
    rw [hcta] at hrd
    rcases hs with ⟨hs, ho⟩ | ⟨hs, ho⟩ <;> rw [ho] <;> refine ⟨?_, ?_⟩
    · rw [hs]
      unfold softPcOf
      simp only [show ¬ (shc X g k + vtc X g k + (E0 (warp L g) + (2 * ((ctOf L X g k).C - 1) +
          0)) < 3) by omega, dite_false,
        show ¬ (shc X g k + vtc X g k + (E0 (warp L g) + (2 * ((ctOf L X g k).C - 1) + 0)) <
          3 + E0 (warp L g)) by omega, ↓reduceIte,
        show ¬ (shc X g k + vtc X g k + (E0 (warp L g) + (2 * ((ctOf L X g k).C - 1) + 0)) - 3 -
          E0 (warp L g) < passLen p (g / L.block) false) by omega,
        show shc X g k + vtc X g k + (E0 (warp L g) + (2 * ((ctOf L X g k).C - 1) + 0)) - 3 -
          E0 (warp L g) - passLen p (g / L.block) false = 2 * ((ctOf L X g k).C - 1) by omega,
        show 2 * ((ctOf L X g k).C - 1) < 2 * nC p L (g / L.block) by omega,
        show 2 * ((ctOf L X g k).C - 1) % 2 = 0 by omega,
        show 2 * ((ctOf L X g k).C - 1) / 2 = (ctOf L X g k).C - 1 by omega, hrd]
    · unfold softTot; simp only [hpk, ↓reduceIte]; omega
    · rw [hs]
      unfold softPcOf
      simp only [show ¬ (shc X g k + vtc X g k + (E0 (warp L g) + (2 * ((ctOf L X g k).C - 1) +
          1)) < 3) by omega, dite_false,
        show ¬ (shc X g k + vtc X g k + (E0 (warp L g) + (2 * ((ctOf L X g k).C - 1) + 1)) <
          3 + E0 (warp L g)) by omega, ↓reduceIte,
        show ¬ (shc X g k + vtc X g k + (E0 (warp L g) + (2 * ((ctOf L X g k).C - 1) + 1)) - 3 -
          E0 (warp L g) < passLen p (g / L.block) false) by omega,
        show shc X g k + vtc X g k + (E0 (warp L g) + (2 * ((ctOf L X g k).C - 1) + 1)) - 3 -
          E0 (warp L g) - passLen p (g / L.block) false = 2 * ((ctOf L X g k).C - 1) + 1 by omega,
        show 2 * ((ctOf L X g k).C - 1) + 1 < 2 * nC p L (g / L.block) by omega,
        show (2 * ((ctOf L X g k).C - 1) + 1) % 2 = 1 by omega,
        show (2 * ((ctOf L X g k).C - 1) + 1) / 2 = (ctOf L X g k).C - 1 by omega, hrd,
        one_ne_zero]
    · unfold softTot; simp only [hpk, ↓reduceIte]; omega
  · obtain ⟨hrk, hfin, hlate, hoc, hpc⟩ := ss_scanlike hcoll
    have hoc' : Out.coll (toE d).site = true := hoc
    obtain ⟨late, n0, v0, o, hP, hn, ho, hsite⟩ := ss_coll_pos hp hF hoc'
    obtain ⟨hn0, hpk⟩ := passStart_pos hp hP
    have hsite' : siteE d.site = ge_scanSite p (g / L.block) late o := hsite
    have hl : lateS d.site = late := by rw [hlate, hsite', ss_eLate_scan]
    have heb : ebAt (nBOf p L g) (nOf p L g) d.site d.k (ctOf L X g k).C =
        if late then 2 * nOf p L g else 0 := by
      simp only [ebAt, hrk, hfin, Bool.or_false, hl]
    rw [heb, hpc, hsite']
    cases late
    · simp only [Bool.false_eq_true, ↓reduceIte] at hn0 ⊢
      refine ⟨?_, ?_⟩
      · unfold softPcOf
        simp only [show ¬ (shc X g k + vtc X g k + (E0 (warp L g) + 0) < 3) by omega, dite_false,
          show ¬ (shc X g k + vtc X g k + (E0 (warp L g) + 0) < 3 + E0 (warp L g)) by omega,
          show shc X g k + vtc X g k + (E0 (warp L g) + 0) - 3 - E0 (warp L g) = o by omega,
          ho, ↓reduceIte]
      · unfold softTot; split_ifs <;> omega
    · simp only [↓reduceIte] at hn0 ⊢
      have hpk' := hpk rfl
      rw [hN]
      refine ⟨?_, ?_⟩
      · unfold softPcOf
        have e1 : shc X g k + vtc X g k + (E0 (warp L g) + 2 * nC p L (g / L.block)) - 3 -
            E0 (warp L g) - passLen p (g / L.block) false = o + 2 * nC p L (g / L.block) := by
          omega
        simp only [show ¬ (shc X g k + vtc X g k + (E0 (warp L g) + 2 * nC p L (g / L.block)) <
            3) by omega, dite_false,
          show ¬ (shc X g k + vtc X g k + (E0 (warp L g) + 2 * nC p L (g / L.block)) <
            3 + E0 (warp L g)) by omega,
          show ¬ (shc X g k + vtc X g k + (E0 (warp L g) + 2 * nC p L (g / L.block)) - 3 -
            E0 (warp L g) < passLen p (g / L.block) false) by omega, e1,
          show ¬ (o + 2 * nC p L (g / L.block) < 2 * nC p L (g / L.block)) by omega,
          ↓reduceIte, Nat.add_sub_cancel]
      · unfold softTot; simp only [hpk', ↓reduceIte]; omega

end Pos

private theorem ss_softF_first {key : Nat × Nat} {o : Nat}
    (ho : o < TraceScan.passLen p key.1 false) :
    softF p L key (3 + o + E0 key.2) = scanShape p key.1 false o := by
  unfold softF
  simp only [show ¬ 3 + o + E0 key.2 < 3 by omega, show ¬ 3 + o + E0 key.2 < 3 + E0 key.2 by
    omega, show 3 + o + E0 key.2 - E0 key.2 - 3 = o by omega, ho, ↓reduceIte]

private theorem ss_softF_mid {key : Nat × Nat} {i : Nat} (hi : i < 2 * nC p L key.1) :
    softF p L key (3 + TraceScan.passLen p key.1 false + E0 key.2 + i) =
      if i % 2 = 0 then .warpBar 4294967295 else .elect 4294967295 := by
  unfold softF
  generalize TraceScan.passLen p key.1 false = P at *
  simp only [show ¬ 3 + P + E0 key.2 + i < 3 by omega,
    show ¬ 3 + P + E0 key.2 + i < 3 + E0 key.2 by omega,
    show ¬ 3 + P + E0 key.2 + i - E0 key.2 - 3 < P by omega,
    show 3 + P + E0 key.2 + i - E0 key.2 - 3 - P = i by omega, hi, ↓reduceIte]

private theorem ss_softF_late {key : Nat × Nat} (o : Nat) :
    softF p L key (3 + TraceScan.passLen p key.1 false + E0 key.2 + 2 * nC p L key.1 + o) =
      scanShape p key.1 true o := by
  unfold softF
  generalize TraceScan.passLen p key.1 false = P
  generalize nC p L key.1 = N
  simp only [show ¬ 3 + P + E0 key.2 + 2 * N + o < 3 by omega,
    show ¬ 3 + P + E0 key.2 + 2 * N + o < 3 + E0 key.2 by omega,
    show ¬ 3 + P + E0 key.2 + 2 * N + o - E0 key.2 - 3 < P by omega,
    show ¬ 3 + P + E0 key.2 + 2 * N + o - E0 key.2 - 3 - P < 2 * N by omega,
    show 3 + P + E0 key.2 + 2 * N + o - E0 key.2 - 3 - P - 2 * N = o by omega, ↓reduceIte]

private theorem ss_eb_site {g : Nat} {d : Softmax.Control.D} {e : Event}
    (hev : Softmax.Control.Ev p L g d e) (hub : ∀ f, e.kind ≠ .ub f) (hc : isEB e = true) :
    (∃ r, d.site = .pws r ∧ kindShape e.kind = some (.warpBar 4294967295)) ∨
      (∃ r, d.site = .pel r ∧ kindShape e.kind = some (.elect 4294967295)) := by
  obtain ⟨pc, kd⟩ := e
  cases kd <;> simp only [isEB, Bool.false_eq_true] at hc
  all_goals
    rcases d with ⟨site, v, k, acc⟩
    cases site <;> simp [Softmax.Control.Ev, Softmax.rdOrUb, Softmax.tcLdOrUb] at hev
  · exact Or.inl ⟨_, rfl, by simp [kindShape, hev]⟩
  · exact Or.inr ⟨_, rfl, by simp [kindShape, hev.2]⟩

private theorem ss_scan_soft {g : Nat} {d : Softmax.Control.D} {e : Event}
    (hev : Softmax.Control.Ev p L g d e)
    (hc : Execution.isShfl e = true ∨ TraceScan.isVoteE e = true) :
    TraceSoft.rk d.site = none ∧ finB d.site = false ∧
      TraceSoft.lateS d.site = TraceScan.Corr.eLate (TraceSoft.siteE d.site) := by
  obtain ⟨pc, kd⟩ := e
  rcases hc with hc | hc <;> cases kd <;>
    simp only [Execution.isShfl, TraceScan.isVoteE, Bool.false_eq_true] at hc
  all_goals
    rcases d with ⟨site, v, k, acc⟩
    cases site <;> simp [Softmax.Control.Ev, Softmax.rdOrUb, Softmax.tcLdOrUb] at hev
  all_goals simp [TraceSoft.rk, finB, TraceSoft.lateS, TraceSoft.siteE, TraceScan.Corr.eLate]

/-! ## Startup positions and static parts -/

/-- **A softmax lane at a collective startup state**: its pc and its count below the total. -/
theorem ss_spos (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (hub : ¬ HasUb X) {g k : Nat} (hg : g < L.threads) {s : Startup.D}
    (hσ : Frame.stateAt (ctl p L) X g k = some (some (.inl s)))
    (hC : softC p L g (.inl s) = true) :
    s.site.pc = softPcOf p L (g / L.block) (warp L g) (ncoll X g k) ∧
      ncoll X g k < softTot p L (g / L.block) (warp L g) ∧
      (∀ j, s.site = .sh j → ncoll X g k = j.val) ∧
      (∀ j, s.site = .elect j → warp L g = 0 ∧ ncoll X g k = 3 + j.val) := by
  have hv0 := NextLag.start_vtc hp hX hg hσ
  have hnc : ncoll X g k = TraceScan.shc X g k + TraceScan.vtc X g k + ebc X g k := countP_wc _
  have hP7 := ws_P7 hp (g / L.block)
  have htot : 3 + E0 (warp L g) ≤ softTot p L (g / L.block) (warp L g) := by
    unfold softTot; omega
  rw [hnc, hv0]
  obtain ⟨site, x1, x2, x3⟩ := s
  by_cases hw0 : warp L g = 0
  · obtain ⟨i1, i2⟩ := st_inv0 hp hX hub hg hw0 k _ hσ
    have hE : E0 (warp L g) = 16 := by simp [E0, hw0]
    rw [i1, i2]
    cases site with
    | sh j =>
      simp only [shS, elS, Nat.add_zero]
      refine ⟨?_, by have := j.isLt; omega, fun j' h => by cases h; rfl, fun _ h => (by cases h)⟩
      unfold softPcOf
      simp only [j.isLt, dite_true]
    | elect j =>
      simp only [shS, elS, Nat.add_zero]
      refine ⟨?_, by have := j.isLt; omega, fun _ h => (by cases h),
        fun j' h => (by cases h; exact ⟨hw0, by omega⟩)⟩
      unfold softPcOf
      have hj := j.isLt
      simp only [show ¬ 3 + j.val < 3 by omega, dite_false, hE,
        show 3 + j.val < 3 + 16 by omega, ↓reduceIte]
      change Startup.electPc j = _
      congr 1
      ext; simp; omega
    | init n => simp [softC] at hC
    | fence => simp [softC] at hC
    | bar => simp [softC] at hC
    | enter r => simp [softC] at hC
  · have hE : E0 (warp L g) = 0 := by simp [E0, hw0]
    have he0 : ebc X g k = 0 := by
      apply countP_zero
      intro j hj f hf
      obtain ⟨sj, hsj⟩ := inl_le (R := roleCtl p L) hσ hj.le
      obtain ⟨a1, a2, -⟩ := start_kind0 hp hX hub hg hw0 hsj hf
      exact okM_eb' a1 a2
    have hei := NextLag.no_ei hp hX hg hw0 hσ
    rw [he0]
    cases site with
    | sh j =>
      have hs := (words hp hX hg hσ).2.2.2 j rfl
      change TraceScan.shc X g k = j.val at hs
      simp only [hs, Nat.add_zero]
      refine ⟨?_, by have := j.isLt; omega, fun j' h => by cases h; rfl, fun _ h => (by cases h)⟩
      unfold softPcOf
      simp only [j.isLt, dite_true]
    | elect j => cases hei
    | init n => cases hei
    | fence => simp [softC] at hC
    | bar => simp [softC] at hC
    | enter r => simp [softC] at hC

/-! ## The static parts at collective states -/

private theorem ss_softF_sh {key : Nat × Nat} {n : Nat} (h : n < 3) :
    softF p L key n = .shfl .idx 0 31 := by
  simp [softF, h]

private theorem ss_softF_el {key : Nat × Nat} {j : Nat} (hw : key.2 = 0) (hj : j < 16) :
    softF p L key (3 + j) = .elect 4294967295 := by
  simp [softF, E0, hw, show 3 + j < 3 + 16 by omega]

section Shape
open TraceSoft TraceScan TraceSched
variable {S : CollSched L} {g : Nat}

/-- **A warp collective a softmax role state can make** has the static part `softF` of the
lane's counts there (`soft_role` without the event in the trace). -/
theorem ss_rshape (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (hub : ¬ HasUb X) (hS : SoftSched p L S) (hrb : ∀ k, RecvBefore L X S g k)
    (hg : g < L.threads) (hr : Role.ofWarp (Thread.warp L g) = .softmax) {k : Nat}
    {d : Softmax.Control.D} (hk : k ≤ (X.tr g).length)
    (hσ : Frame.stateAt (Thread.ctl p L) X g k = some (some (.inr ⟨.softmax, d⟩)))
    {e : Event} (hevS : Softmax.Control.Ev p L g d e) (hEvE : EvE p L g (toE d) e)
    (hue : ∀ f, e.kind ≠ .ub f) (hc : isWarpColl e = true) :
    kindShape e.kind = some (softF p L (NextLag.wkey L g) (ncoll X g k)) := by
  have hF := Agree.smFits hp hX hub hS hg hr k d hk hσ (hrb k)
  have hEI := ws_einv hp hX hub hS hrb hg hr k d hk hσ
  have hnc : ncoll X g k = shc X g k + vtc X g k + ebc X g k := countP_wc _
  rw [hnc, hEI]
  change kindShape e.kind = some (softF p L (g / L.block, warp L g) _)
  have hN : nOf p L g = nC p L (g / L.block) := rfl
  cases hb : isEB e
  · have hc' : Execution.isShfl e = true ∨ isVoteE e = true := by
      obtain ⟨pc, kd⟩ := e
      cases kd <;> simp_all [isWarpColl, Execution.isShfl, isVoteE, isEB]
    obtain ⟨hrk, hfin, hlate⟩ := ss_scan_soft hevS hc'
    have hev := evE_ev hevS hc' hEvE
    obtain ⟨o, h1, h2, hshape⟩ := scan_pos hp hF hev hc
    have hsE : (toE d).site = siteE d.site := rfl
    rw [hsE] at h1 h2 hshape
    rw [hshape]
    simp only [ebAt, hrk, hfin, Bool.or_false, hlate]
    cases hl : Corr.eLate (siteE d.site)
    · obtain ⟨h1a, h1b⟩ := h1 hl
      simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      rw [h1a, ss_softF_first (key := (g / L.block, warp L g)) h1b]
    · have h2a := h2 hl
      simp only [↓reduceIte]
      rw [h2a, hN, show 3 + passLen p (g / L.block) false + o + (E0 (warp L g) +
        2 * nC p L (g / L.block)) = 3 + passLen p (g / L.block, warp L g).1 false +
          E0 (g / L.block, warp L g).2 + 2 * nC p L (g / L.block, warp L g).1 + o by
          simp only; omega, ss_softF_late (key := (g / L.block, warp L g))]
  · have hrf := gs3_rf hp hX hub hS hrb hg hr hk hσ
    have hlen : ∀ r, (d.site = .pws r ∨ d.site = .pel r) →
        shc X g k + vtc X g k = 3 + passLen p (g / L.block) false := by
      intro r hs
      refine ready_len hp hF ?_
      change siteE d.site = _
      rcases hs with hs | hs <;> rw [hs] <;> rfl
    rcases ss_eb_site hevS hue hb with ⟨r, hs, hsh⟩ | ⟨r, hs, hsh⟩
    · rw [hsh]
      have hR := hrf.1 r (by rw [hs]; rfl)
      have hl := hlen r (.inl hs)
      simp only [ebAt, hs, rk, ebOff, Nat.add_zero]
      rw [show shc X g k + vtc X g k + (E0 (warp L g) + 2 * ((ctOf L X g k).C - 1)) =
        3 + passLen p (g / L.block, warp L g).1 false + E0 (g / L.block, warp L g).2 +
          2 * ((ctOf L X g k).C - 1) by simp only; omega,
        ss_softF_mid (key := (g / L.block, warp L g)) (by rw [← hN]; omega)]
      simp
    · rw [hsh]
      have hR := hrf.1 r (by rw [hs]; rfl)
      have hl := hlen r (.inr hs)
      simp only [ebAt, hs, rk, ebOff]
      rw [show shc X g k + vtc X g k + (E0 (warp L g) + (2 * ((ctOf L X g k).C - 1) + 1)) =
        3 + passLen p (g / L.block, warp L g).1 false + E0 (g / L.block, warp L g).2 +
          (2 * ((ctOf L X g k).C - 1) + 1) by simp only; omega,
        ss_softF_mid (key := (g / L.block, warp L g)) (by rw [← hN]; omega)]
      simp

end Shape

/-! ## The code at the collective sites -/

private theorem ss_collIns_tmpl {A : List Assumption} {g : Nat} {t : TState} {ins : Instr}
    (h : ge_collIns ins = true) :
    (∃ s, tmplShape (eventTmpl A L g t ins.op) = some s) ∨
      ∃ f, eventTmpl A L g t ins.op = .ub f := by
  obtain ⟨gd, op⟩ := ins
  cases op <;> simp only [ge_collIns, Bool.false_eq_true] at h
  rename_i w
  simp only [eventTmpl, warpTmpl]
  split
  case h_1 =>
    unfold shflTmpl
    split
    · split_ifs <;> simp [tmplShape]
    all_goals simp
  case h_2 =>
    unfold voteTmpl
    split
    · split_ifs <;> simp [tmplShape]
    all_goals simp
  all_goals first | exact .inr ⟨_, rfl⟩ | (exfalso; simp_all)

/-- The pcs of the softmax warps' shuffles and ballots (the startup's included). -/
@[expose] def ss_pcs : List Nat :=
  [25, 34, 35, 3111, 3171, 7622, 7679, 3130, 3134, 3138, 3142, 3146, 3192, 3195, 3198, 3201,
    3204, 7642, 7645, 7648, 7651, 7654, 7700, 7703, 7706, 7709, 7712, 3150, 3207, 7657, 7715,
    7726, 3220, 7731, 3227, 7732, 3231]

private theorem ss_pcsCode : ss_pcs.all (fun pc => match kernel.code[pc]? with
    | some ins => ge_collIns ins
    | none => false) = true := by kernel_rfl

private theorem ss_code {pc : Nat} (hm : pc ∈ ss_pcs) {ins : Instr}
    (hc : kernel.code[pc]? = some ins) : ge_collIns ins = true := by
  have h := List.all_eq_true.mp ss_pcsCode pc hm
  rw [hc] at h
  exact h

/-- The pcs of the softmax warps' elections (warp 0's startup elections included). -/
@[expose] def ss_epcs : List Nat :=
  [46, 56, 62, 73, 80, 90, 96, 105, 111, 119, 125, 135, 141, 151, 157, 166, 4859, 6544, 7449]

private theorem ss_epcsCode : ss_epcs.all (fun pc => match kernel.code[pc]? with
    | some ins => wm_isElect ins
    | none => false) = true := by kernel_rfl

private theorem ss_ecode {pc : Nat} (hm : pc ∈ ss_epcs) {ins : Instr}
    (hc : kernel.code[pc]? = some ins) : wm_isElect ins = true := by
  have h := List.all_eq_true.mp ss_epcsCode pc hm
  rw [hc] at h
  exact h

private theorem ss_elect_tmpl {A : List Assumption} {g : Nat} {t : TState} {ins : Instr}
    (h : wm_isElect ins = true) :
    tmplShape (eventTmpl A L g t ins.op) = some (.elect 4294967295) := by
  have hl : laneOf L g < 32 := by unfold laneOf; omega
  have hm : electMember 4294967295 (laneOf L g) := full_member hl
  unfold wm_isElect at h
  split at h
  · rename_i gd d0 d x
    simp only [beq_iff_eq] at h
    subst h
    simp [eventTmpl, warpTmpl, WarpInstr.rule, electTmpl, readBits, tmplShape]
    have ht : (truncBits 32 (18446744073709551615#64)).toNat = 4294967295 := by decide
    simp only [pure, Except.pure, ht, hm, ↓reduceIte]
  · cases h

/-- A `bar.warp.sync` over the full warp. -/
@[expose] def ss_isWarpBar : Instr → Bool
  | ⟨_, .warp ⟨.barWarp, none, [], [], some (.imm x)⟩⟩ => x == -1
  | _ => false

/-- The pcs of the softmax warps' warp barriers. -/
@[expose] def ss_wpcs : List Nat := [4858, 6543, 7448]

private theorem ss_wpcsCode : ss_wpcs.all (fun pc => match kernel.code[pc]? with
    | some ins => ss_isWarpBar ins
    | none => false) = true := by kernel_rfl

private theorem ss_wcode {pc : Nat} (hm : pc ∈ ss_wpcs) {ins : Instr}
    (hc : kernel.code[pc]? = some ins) : ss_isWarpBar ins = true := by
  have h := List.all_eq_true.mp ss_wpcsCode pc hm
  rw [hc] at h
  exact h

private theorem ss_warpBar_tmpl {A : List Assumption} {g : Nat} {t : TState} {ins : Instr}
    (h : ss_isWarpBar ins = true) :
    tmplShape (eventTmpl A L g t ins.op) = some (.warpBar 4294967295) := by
  have hl : laneOf L g < 32 := by unfold laneOf; omega
  have hm : electMember 4294967295 (laneOf L g) := full_member hl
  unfold ss_isWarpBar at h
  split at h
  · rename_i gd x
    simp only [beq_iff_eq] at h
    subst h
    simp [eventTmpl, warpTmpl, WarpInstr.rule, warpBarTmpl, readBits, tmplShape]
    have ht : (truncBits 32 (18446744073709551615#64)).toNat = 4294967295 := by decide
    simp only [pure, Except.pure, ht, hm, ↓reduceIte]
  · cases h

/-- The template at a softmax collective site's pc is a warp collective or undefined
behaviour. -/
private theorem ss_site_tmpl {s : Softmax.Site} (hC : (Sm.coll s || softPE s) = true)
    {A : List Assumption} {g : Nat} {t : TState} {ins : Instr}
    (hc : kernel.code[s.pc]? = some ins) :
    (∃ sh, tmplShape (eventTmpl A L g t ins.op) = some sh) ∨
      ∃ f, eventTmpl A L g t ins.op = .ub f := by
  cases s
  case pws r => exact .inl ⟨_, ss_warpBar_tmpl (ss_wcode (by cases r <;> decide) hc)⟩
  case pel r => exact .inl ⟨_, ss_elect_tmpl (ss_ecode (by cases r <;> decide) hc)⟩
  case down k => exact ss_collIns_tmpl (ss_code (by cases k <;> decide) hc)
  case up k j => exact ss_collIns_tmpl (ss_code (by cases k <;> fin_cases j <;> decide) hc)
  case total k => exact ss_collIns_tmpl (ss_code (by cases k <;> decide) hc)
  case vote l => exact ss_collIns_tmpl (ss_code (by cases l <;> decide) hc)
  case pre l => exact ss_collIns_tmpl (ss_code (by cases l <;> decide) hc)
  case tiles l => exact ss_collIns_tmpl (ss_code (by cases l <;> decide) hc)
  all_goals simp [Sm.coll, softPE] at hC

/-! ## End states, `same` and `exit` -/

section EndS
open TraceSoft TraceScan TraceSched
variable {S : CollSched L}

/-- **A softmax lane at a collective end state**: its pc and count, and the static part of its
site's template when that is no undefined behaviour. -/
private theorem ss_end (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (hub : ¬ HasUb X) (hS : SoftSched p L S)
    (hrb : ∀ g < L.threads, ∀ k, RecvBefore L X S g k) {x : Nat} (hx : x < L.threads)
    (hG : RoleGrp L .softmax x) {σ : (ctl p L x).D}
    (hσ : Frame.stateAt (ctl p L) X x (X.tr x).length = some (some σ))
    (hC : softC p L x σ = true) :
    (ctl p L x).pc σ = softPcOf p L (x / L.block) (warp L x) (ncoll X x (X.tr x).length) ∧
      ncoll X x (X.tr x).length < softTot p L (x / L.block) (warp L x) ∧
      ∀ {t : TState} {ins : Instr}, (ctl p L x).AtD σ t → (ctl p L x).inv σ →
        kernel.code[(ctl p L x).pc σ]? = some ins →
        (∀ f, eventTmpl Assumptions.all L x t ins.op ≠ .ub f) →
        tmplShape (eventTmpl Assumptions.all L x t ins.op) =
          some (softF p L (wkey L x) (ncoll X x (X.tr x).length)) := by
  rcases σ with s0 | ⟨i, d⟩
  · obtain ⟨hpc, hlt, hsh, hel⟩ := ss_spos hp hX hub hx hσ hC
    refine ⟨hpc, hlt, fun {t ins} hat _ hc hnu => ?_⟩
    obtain ⟨site, x1, x2, x3⟩ := s0
    cases site with
    | sh j =>
      have hn := hsh j rfl
      rw [hn, ss_softF_sh j.isLt]
      have hm : (Startup.Site.sh j).pc ∈ ss_pcs := by fin_cases j <;> decide
      rcases ss_collIns_tmpl (A := Assumptions.all) (L := L) (g := x) (t := t)
        (ss_code hm hc) with ⟨s, hs⟩ | ⟨f, hf⟩
      · obtain ⟨e, o, hfi, hk, -⟩ := ss_fire (pc := (Startup.Site.sh j).pc) hs
        have hE : Startup.Ev L x ⟨.sh j, x1, x2, x3⟩ e := Startup.shape hp hat hc hfi
        obtain ⟨pc, kd⟩ := e
        rw [hs]
        rcases j with ⟨_ | _ | _ | j, hj⟩
        all_goals first
          | omega
          | (obtain ⟨r, ok, h⟩ := hE; simp only at h; subst h
             simp only [kindShape] at hk; exact hk.symm)
      · exact absurd hf (hnu f)
    | elect j =>
      obtain ⟨hw0, hn⟩ := hel j rfl
      rw [hn, ss_softF_el (key := wkey L x) hw0 j.isLt]
      have hm : (Startup.Site.elect j).pc ∈ ss_epcs := by fin_cases j <;> decide
      exact ss_elect_tmpl (ss_ecode hm hc)
    | init n => simp [softC] at hC
    | fence => simp [softC] at hC
    | bar => simp [softC] at hC
    | enter r => simp [softC] at hC
  · have hi := no_stub hp hX hx hσ
    rw [hG] at hi
    subst hi
    have hcoll : (Sm.coll d.site || softPE d.site) = true := hC
    obtain ⟨hpc, hlt⟩ := ss_rpos hp hX hub hS (hrb x hx) hx hG le_rfl hσ hcoll
    have hpcd : (ctl p L x).pc (.inr ⟨.softmax, d⟩) = d.site.pc := rfl
    refine ⟨by rw [hpcd, hpc], hlt, fun {t ins} hat hinv hc hnu => ?_⟩
    rw [hpcd] at hc
    rcases ss_site_tmpl (A := Assumptions.all) (L := L) (g := x) (t := t) hcoll hc with
      ⟨s, hs⟩ | ⟨f, hf⟩
    · obtain ⟨e, o, hfi, hk, hw⟩ := ss_fire (pc := d.site.pc) hs
      have hue : ∀ f, e.kind ≠ .ub f := fun f h => by
        obtain ⟨pc, kd⟩ := e; simp only at h; subst h; simp [isWarpColl] at hw
      have hev := Softmax.Control.shape hp hx hat hinv.1 hc hfi
      have hE := evE_of (cta_eq hp hx) hat hinv.1 hc hfi hev
      rw [hs, ← hk]
      exact ss_rshape hp hX hub hS (hrb x hx) hx hG le_rfl hσ hev hE hue hw
    · exact absurd hf (hnu f)

/-- **`WarpSchedRest.same` of the softmax warps.** -/
theorem ss_same (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (hub : ¬ HasUb X) (hS : SoftSched p L S)
    (hrb : ∀ g < L.threads, ∀ k, RecvBefore L X S g k) {g h : Nat}
    {σ : (ctl p L g).D} {τ : (ctl p L h).D} {t t' : TState} {ins : Instr}
    (hw : SameWarp L g h) (hG : RoleGrp L .softmax g)
    (hσ : Frame.stateAt (ctl p L) X g (X.tr g).length = some (some σ))
    (hτ : Frame.stateAt (ctl p L) X h (X.tr h).length = some (some τ))
    (hCg : softC p L g σ = true) (hCh : softC p L h τ = true)
    (hn : ncoll X g (X.tr g).length = ncoll X h (X.tr h).length)
    (hat : (ctl p L g).AtD σ t) (hat' : (ctl p L h).AtD τ t')
    (hc : kernel.code[(ctl p L g).pc σ]? = some ins)
    (hinv : (ctl p L g).inv σ) (hinv' : (ctl p L h).inv τ)
    (hnu : ∀ f, eventTmpl Assumptions.all L g t ins.op ≠ .ub f)
    (hnu' : ∀ ins', kernel.code[(ctl p L h).pc τ]? = some ins' →
      ∀ f, eventTmpl Assumptions.all L h t' ins'.op ≠ .ub f) :
    (ctl p L g).pc σ = (ctl p L h).pc τ ∧
      tmplShape (eventTmpl Assumptions.all L h t' ins.op) =
        tmplShape (eventTmpl Assumptions.all L g t ins.op) := by
  have hg : g < L.threads := hw.1.1
  have hh : h < L.threads := hw.1.2.1
  have hGh := roleGrp_closed hw hG
  have hcta : g / L.block = h / L.block := hw.1.2.2
  have hww : warp L g = warp L h := hw.2
  obtain ⟨p1, -, s1⟩ := ss_end hp hX hub hS hrb hg hG hσ hCg
  obtain ⟨p2, -, s2⟩ := ss_end hp hX hub hS hrb hh hGh hτ hCh
  have hpc : (ctl p L g).pc σ = (ctl p L h).pc τ := by rw [p1, p2, hcta, hww, hn]
  refine ⟨hpc, ?_⟩
  rw [s1 hat hinv hc hnu, s2 hat' hinv' (hpc ▸ hc) (hnu' ins (hpc ▸ hc)), wkey_eq hw, hn]

/-- **`WarpSchedRest.exit` of the softmax warps**: an exited lane made all its collectives,
more than a lane of its warp at a collective site. -/
theorem ss_exit (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (htr : Frame.Tracked (ctl p L) X) (hub : ¬ HasUb X) (hS : SoftSched p L S)
    (hrb : ∀ g < L.threads, ∀ k, RecvBefore L X S g k) {g h j pc : Nat}
    {σ : (ctl p L g).D} (hw : SameWarp L g h) (hG : RoleGrp L .softmax g)
    (hσ : Frame.stateAt (ctl p L) X g (X.tr g).length = some (some σ))
    (hC : softC p L g σ = true) (hx : X.get (h, j) = some ⟨pc, .exit⟩) :
    ncoll X g (X.tr g).length < ncoll X h (X.tr h).length := by
  have hg : g < L.threads := hw.1.1
  have hh : h < L.threads := hw.1.2.1
  have hGh := roleGrp_closed hw hG
  have hcta : g / L.block = h / L.block := hw.1.2.2
  have hww : warp L g = warp L h := hw.2
  obtain ⟨-, hlt, -⟩ := ss_end hp hX hub hS hrb hg hG hσ hC
  rw [hcta, hww] at hlt
  have hj : j + 1 = (X.tr h).length := by
    obtain ⟨r, hr⟩ := hX.thr h hh
    exact run_end_last hr (j := j) hx (.inr rfl)
  have hue : ∀ f, (Event.mk pc .exit).kind ≠ .ub f := fun f h => by cases h
  obtain ⟨τ, hτ⟩ := followed hp hX htr hx hue
  rcases τ with s | ⟨i, d⟩
  · exact absurd rfl (start_not_exit (start_ev hp hX hx hue hτ)
      (inl_exit (R := roleCtl p L) hτ))
  have hi := no_stub hp hX hh hτ
  rw [hGh] at hi
  subst hi
  obtain ⟨t, ins, o, hat, hin, hc, hfi⟩ := fires hp hX hx hue hτ
  have hev := Softmax.Control.shape hp hh hat hin.1 hc hfi
  obtain ⟨l, hsx⟩ : ∃ l, d.site = .exit l := by
    rcases d with ⟨site, v, kk, acc⟩
    cases site <;> simp [Softmax.Control.Ev, Softmax.rdOrUb, Softmax.tcLdOrUb] at hev ⊢
  have hF := Agree.smFits hp hX hub hS hh hGh j d (by omega) hτ (hrb h hh j)
  have hs' : (toE d).site = .exit l := by simp only [toE, hsx, siteE]
  have h1 := fits_exit hp hF hs'
  have htl := Agree.fits_exit_tile hp hh hF hs'
  have hEI := ws_einv hp hX hub hS (hrb h hh) hh hGh j d (by omega) hτ
  have heb : ebAt (nBOf p L h) (nOf p L h) d.site d.k (ctOf L X h j).C =
      if l then 2 * nOf p L h else 0 := by
    simp only [ebAt, hsx, rk, lateS, finB, Bool.or_false]
  have hnc : ncoll X h (X.tr h).length = shc X h j + vtc X h j + ebc X h j := by
    rw [← hj, show ncoll X h (j + 1) = ncoll X h j by
      simp only [ncoll]; rw [countP_succ hx]; simp [isWarpColl]]
    exact countP_wc _
  rw [hnc, hEI, heb]
  have hgrid : h / L.block < L.grid := by
    have : h < L.grid * L.block := hh
    exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact this)
  unfold epiTotal at h1
  unfold softTot at hlt
  have hN : nOf p L h = nC p L (h / L.block) := rfl
  cases l
  · have hnone : Thread.tileMap p L (h / L.block) = none := by
      cases ht : Thread.tileMap p L (h / L.block) with
      | none => rfl
      | some _ => rw [ht] at htl; cases htl
    have hpk := Agree.picks_none hp hgrid hnone
    simp only [hpk, Bool.false_eq_true, ↓reduceIte] at h1 hlt ⊢
    omega
  · obtain ⟨t0, ht0⟩ : ∃ t0, Thread.tileMap p L (h / L.block) = some t0 := by
      cases ht : Thread.tileMap p L (h / L.block) with
      | none => rw [ht] at htl; cases htl
      | some t0 => exact ⟨t0, rfl⟩
    have hpk : picks p (h / L.block) = true := (Agree.picks_iff hp hgrid).mpr ⟨t0, ht0⟩
    simp only [hpk, ↓reduceIte] at h1 hlt ⊢
    rw [hN]
    omega

end EndS

/-! ## `rel` -/

private theorem ss_noBlk {site : Softmax.Site} {v : Softmax.Control.V} {kk : Fin 4}
    {acc : List Value} {pc : Nat} {kd : Kind} {d : Softmax.Control.D}
    (hE : Softmax.Control.Ev p L g ⟨site, v, kk, acc⟩ ⟨pc, kd⟩)
    (hs : Softmax.Control.succ p L g ⟨site, v, kk, acc⟩ ⟨pc, kd⟩ = some (some d))
    (hC : (Sm.coll d.site || softPE d.site) = true) (hb : kd.resume = .blocking false) :
    (site = .bar1 ∧ d.site = .down .first) ∨ (site = .finarr ∧ d.site = .down .second) ∨
      ∃ r, site = .pwst r 1 ∧ d.site = .pws r := by
  cases kd <;> simp [Kind.resume] at hb
  all_goals (try (rename_i tk; cases tk <;> simp [TcKind.resume] at hb))
  all_goals (cases site <;>
    (try simp [Softmax.Control.Ev, Softmax.rdOrUb, Softmax.tcLdOrUb] at hE))
  all_goals simp only [Softmax.Control.succ, Softmax.Control.D.ite, Softmax.Control.passStart,
      Softmax.Control.scAt, Softmax.afterLoads, Softmax.pstNext] at hs
  all_goals (repeat' split at hs)
  all_goals (try simp only [Option.some.injEq, reduceCtorEq] at hs)
  all_goals (try subst hs)
  all_goals simp_all [Sm.coll, softPE]
  all_goals (rename_i k _; fin_cases k <;> simp_all)


private theorem ss_pc_inj {s t : Softmax.Site} (hC : (Sm.coll s || softPE s) = true)
    (ht : t = .down .first ∨ t = .down .second ∨ ∃ r, t = .pws r) (h : s.pc = t.pc) :
    s = t := by
  rcases ht with rfl | rfl | ⟨r, rfl⟩ <;> cases s <;> simp [Sm.coll, softPE] at hC
  all_goals (try cases r)
  all_goals (try (rename_i k j; have := j.isLt; cases k))
  all_goals (try (rename_i k; cases k))
  all_goals simp_all [Softmax.Site.pc, Softmax.Rd.pc]
  all_goals omega


private theorem ss_no_exit (hX : Consistent L kernel Assumptions.all m X) {h pc0 : Nat}
    {k0 : Kind} (hh : h < L.threads)
    (hl : X.get (h, (X.tr h).length - 1) = some ⟨pc0, k0⟩) (hk0 : k0 ≠ .exit) :
    ∀ k pc, X.get (h, k) ≠ some ⟨pc, .exit⟩ := by
  intro k pc hx
  obtain ⟨r, hr⟩ := hX.thr h hh
  have hj := run_end_last hr (j := k) hx (.inr rfl)
  rw [show (X.tr h).length - 1 = k by omega, hx] at hl
  cases hl
  exact hk0 rfl

private theorem ss_ready_at (hX : Consistent L kernel Assumptions.all m X) {g j pc : Nat}
    {kd : Kind} (hrel : Step.Released L X g) (hj : X.get (g, j) = some ⟨pc, kd⟩)
    (hb : kd.resume = .blocking false) : Ready L X (g, j) := by
  have hlt : j < (X.tr g).length := (List.getElem?_eq_some_iff.mp hj).1
  rcases Nat.lt_or_ge (j + 1) (X.tr g).length with h1 | h1
  · refine hX.dependency.ready _ ?_
    simp only [Returned, hj]
    split
    · rename_i h2; cases h2; simp [Kind.resume] at hb
    · rename_i h2; cases h2; simp only [hb]; exact h1
    · rename_i h2; cases h2
  · obtain rfl : j = (X.tr g).length - 1 := by omega
    exact hrel.ready _ _ hj hb

private theorem ss_nbW_ge {g : Nat} (hw : Iface.warp L g < 8) :
    3 ≤ (Softmax.nbW L g).toNat ∧ (Softmax.nbW L g).toNat ≤ 10 := by
  rw [TraceSoft.nbW_eq hw]
  unfold Iface.statId
  omega

/-- A softmax barrier-2 event is the first pass's `bar.sync` or the end's arrival. -/
private theorem ss_bar2_site {g : Nat} (hw : Iface.warp L g < 8) {d : Softmax.Control.D}
    {pc : Nat} {kj : Kind} (hEj : Softmax.Control.Ev p L g d ⟨pc, kj⟩)
    (hq : Execution.isBarId 2 ⟨pc, kj⟩ = true) :
    (d.site = .bar1 ∧ kj = .bar 2 (some 416) .sync) ∨ ∃ l, d.site = .barEnd l := by
  have h3 := ss_nbW_ge (L := L) hw
  obtain ⟨id, c, md, rfl⟩ : ∃ id c md, kj = .bar id c md := by
    cases kj <;> simp [Execution.isBarId] at hq
    exact ⟨_, _, _, rfl⟩
  simp only [Execution.isBarId, beq_iff_eq] at hq
  subst hq
  rcases d with ⟨site, v, kk, acc⟩
  cases site <;> simp [Softmax.Control.Ev, Softmax.rdOrUb, Softmax.tcLdOrUb] at hEj ⊢
  all_goals first
    | exact hEj
    | (split_ifs at hEj <;> simp at hEj)
    | omega

/-- A softmax event on the statistics barrier is a statistics arrival. -/
private theorem ss_barN_site {g : Nat} (hw : Iface.warp L g < 8) {d : Softmax.Control.D}
    {pc : Nat} {kj : Kind} (hEj : Softmax.Control.Ev p L g d ⟨pc, kj⟩)
    (hq : Execution.isBarId (Softmax.nbW L g).toNat ⟨pc, kj⟩ = true) :
    kj = .bar (Softmax.nbW L g).toNat (some 64) .arrive := by
  have h3 := ss_nbW_ge (L := L) hw
  obtain ⟨id, c, md, rfl⟩ : ∃ id c md, kj = .bar id c md := by
    cases kj <;> simp [Execution.isBarId] at hq
    exact ⟨_, _, _, rfl⟩
  simp only [Execution.isBarId, beq_iff_eq] at hq
  subst hq
  rcases d with ⟨site, v, kk, acc⟩
  cases site <;> (try simp [Softmax.Control.Ev, Softmax.rdOrUb, Softmax.tcLdOrUb] at hEj ⊢)
  all_goals first
    | exact hEj
    | omega
    | (split_ifs at hEj <;> omega)

/-- A softmax `tcgen05` event is no resource operation. -/
private theorem ss_tc_nonres {g : Nat} {d : Softmax.Control.D} {pc : Nat} {t : TcKind}
    (hEj : Softmax.Control.Ev p L g d ⟨pc, .tc t⟩) :
    ∀ grp dst act, t ≠ .resource grp dst act := by
  intro grp dst act h
  subst h
  rcases d with ⟨site, v, kk, acc⟩
  cases site <;> simp [Softmax.Control.Ev, Softmax.rdOrUb, Softmax.tcLdOrUb] at hEj

/-- The collectives of a softmax lane at a round's warp barrier: its credit polls. -/
private theorem ss_pws_n {S : CollSched L} (hp : Pre p L m)
    (hX : Consistent L kernel Assumptions.all m X) (hub : ¬ HasUb X)
    (hS : TraceSoft.SoftSched p L S) {g : Nat} (hrb : ∀ k, RecvBefore L X S g k)
    (hg : g < L.threads) (hr : Role.ofWarp (Thread.warp L g) = .softmax) {k : Nat}
    {d : Softmax.Control.D} (hk : k ≤ (X.tr g).length)
    (hσ : Frame.stateAt (Thread.ctl p L) X g k = some (some (.inr ⟨.softmax, d⟩)))
    {r : Softmax.Rd} (hs : d.site = .pws r) :
    ncoll X g k = 3 + TraceScan.passLen p (g / L.block) false + E0 (warp L g) +
      2 * ((TraceSoft.ctOf L X g k).C - 1) ∧ 1 ≤ (TraceSoft.ctOf L X g k).C := by
  have hF := Agree.smFits hp hX hub hS hg hr k d hk hσ (hrb k)
  have hEI := ws_einv hp hX hub hS hrb hg hr k d hk hσ
  have hnc : ncoll X g k = TraceScan.shc X g k + TraceScan.vtc X g k + ebc X g k :=
    countP_wc _
  have hrk : TraceSoft.rk d.site = some r := by rw [hs]; rfl
  have hR := (gs3_rf hp hX hub hS hrb hg hr hk hσ).1 r hrk
  have hl := ready_len hp hF (ws_rk_ready hrk)
  rw [hnc, hEI]
  simp only [ebAt, hs, ebOff, TraceSoft.rk]
  omega

section Rel
open TraceSoft TraceScan TraceSched
variable {S : CollSched L}

/-- **`WarpSchedRest.rel` of the softmax warps**: a lane at a collective end site whose last
event blocks (the first pass's `bar.sync 2`, the final statistics arrival, or a round's
`wait::st`) is released with a released lane of its warp at the same collective. -/
theorem ss_rel (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (htr : Frame.Tracked (ctl p L) X) (hub : ¬ HasUb X) (hS : SoftSched p L S)
    (hrb : ∀ g < L.threads, ∀ k, RecvBefore L X S g k) {g h : Nat}
    {σ : (ctl p L g).D} {τ : (ctl p L h).D} (hw : SameWarp L g h) (hG : RoleGrp L .softmax g)
    (hσ : Frame.stateAt (ctl p L) X g (X.tr g).length = some (some σ))
    (hτ : Frame.stateAt (ctl p L) X h (X.tr h).length = some (some τ))
    (hCg : softC p L g σ = true) (hCh : softC p L h τ = true)
    (hn : ncoll X g (X.tr g).length = ncoll X h (X.tr h).length)
    (hrel : Step.Released L X g) : Step.Released L X h := by
  have hg : g < L.threads := hw.1.1
  have hh : h < L.threads := hw.1.2.1
  have hGh := roleGrp_closed hw hG
  have hcta : g / L.block = h / L.block := hw.1.2.2
  have hww : warp L g = warp L h := hw.2
  have hw8g : warp L g < 8 := ofWarp_soft hG
  have hw8 : warp L h < 8 := ofWarp_soft hGh
  rcases Nat.eq_zero_or_pos (X.tr h).length with h0 | hpos
  · exact released_nil (List.eq_nil_of_length_eq_zero h0)
  obtain ⟨e, he⟩ := Thread.get_of_lt (X := X) (g := h)
    (show (X.tr h).length - 1 < (X.tr h).length by omega)
  have hue := Time.noUb_get hub he
  by_cases hb : e.kind.resume = .blocking false
  swap
  · exact Step.Released.of_get fun q hq => by rw [he] at hq; cases hq; exact hb
  obtain ⟨τ0, hτ0⟩ := followed hp hX htr he hue
  have hnx : (ctl p L h).next τ0 e = some (some τ) := by
    have h1 := Frame.stateAt_succ (C := ctl p L) (X := X) (g := h) he
    rw [show (X.tr h).length - 1 + 1 = (X.tr h).length by omega, hτ, hτ0] at h1
    exact h1.symm
  -- the pcs agree
  obtain ⟨p1, -, -⟩ := ss_end hp hX hub hS hrb hg hG hσ hCg
  obtain ⟨p2, -, -⟩ := ss_end hp hX hub hS hrb hh hGh hτ hCh
  have hpc : (ctl p L g).pc σ = (ctl p L h).pc τ := by rw [p1, p2, hcta, hww, hn]
  -- the blocking step into the collective site
  rcases τ0 with s0 | ⟨i, d0⟩
  · -- a startup event into a collective state does not block
    exfalso
    have hE := start_ev hp hX he hue hτ0
    obtain ⟨site, x1, x2, x3⟩ := s0
    obtain ⟨pc0, kd⟩ := e
    cases site with
    | sh j =>
      rcases j with ⟨_ | _ | _ | j, hj⟩ <;>
        first | omega | (obtain ⟨r, ok, h⟩ := hE; simp only at h; subst h; simp [Kind.resume] at hb)
    | elect j =>
      rcases hE with ⟨inst, ld, -, h⟩ | ⟨x, h⟩
      · simp only at h; subst h; simp [Kind.resume] at hb
      · exact hue x h
    | init n =>
      rcases hE with ⟨l, c, h⟩ | ⟨x, h⟩
      · simp only at h; subst h; simp [Kind.resume] at hb
      · exact hue x h
    | fence => have h : kd = .fenceMbarInit := hE; subst h; simp [Kind.resume] at hb
    | bar =>
      rcases τ with s' | ⟨i, d⟩
      · have h1 := (br_next_inl (R := roleCtl p L)).mp hnx
        change ((some (some (Startup.enterOf ⟨.bar, x1, x2, x3⟩))).map _) = _ at h1
        simp only [Option.map_some, Option.some.injEq] at h1
        unfold SiteMachine.enter at h1
        obtain ⟨r, hr⟩ : ∃ r, (Startup.enterOf ⟨.bar, x1, x2, x3⟩).site = .enter r := by
          unfold Startup.enterOf; split_ifs <;> exact ⟨_, rfl⟩
        split at h1
        · cases h1
        · rename_i hx; simp [exit, hr] at hx
      · obtain ⟨-, -, -, hd⟩ := br_next_inl_inr (R := roleCtl p L) hnx
        cases eq_of_heq hd
        cases i <;> simp [softC, Sm.coll, softPE] at hCh
    | enter r => exact absurd (inl_exit (R := roleCtl p L) hτ0) (by simp [exit])
  have hi := no_stub hp hX hh hτ0
  rw [hGh] at hi
  subst hi
  obtain ⟨t, ins, o, hat, hin, hc, hfi⟩ := fires hp hX he hue hτ0
  have hE := Softmax.Control.shape hp hh hat hin.1 hc hfi
  rcases τ with s' | ⟨j', d⟩
  · exact (br_next_inr_inl (R := roleCtl p L) hnx).elim
  obtain ⟨rfl, hsucc⟩ := br_next_inr_some (R := roleCtl p L) hnx
  change Softmax.Control.succ p L h d0 e = some (some d) at hsucc
  have hCd : (Sm.coll d.site || softPE d.site) = true := hCh
  obtain ⟨pc0, kd⟩ := e
  rcases d0 with ⟨site, v, kk, acc⟩
  have hcls := ss_noBlk hE hsucc hCd hb
  -- `g` is at the same site
  have hgs : ∃ dg : Softmax.Control.D,
      σ = .inr ⟨.softmax, dg⟩ ∧ dg.site = d.site := by
    have htgt : d.site = .down .first ∨ d.site = .down .second ∨ ∃ r, d.site = .pws r := by
      rcases hcls with ⟨-, h⟩ | ⟨-, h⟩ | ⟨r, -, h⟩
      · exact .inl h
      · exact .inr (.inl h)
      · exact .inr (.inr ⟨r, h⟩)
    have hpcd : (ctl p L h).pc (.inr ⟨.softmax, d⟩) = d.site.pc := rfl
    rw [hpcd] at hpc
    rcases σ with sg | ⟨ig, dg⟩
    · exfalso
      have hsg : (ctl p L g).pc (.inl sg) = sg.site.pc := rfl
      rw [hsg] at hpc
      obtain ⟨site, x1, x2, x3⟩ := sg
      have hlo : site.pc ≤ 166 := by
        cases site <;> simp [softC] at hCg
        · rename_i j; fin_cases j <;> decide
        · rename_i j; fin_cases j <;> decide
      rcases htgt with h' | h' | ⟨r, h'⟩ <;> rw [h'] at hpc <;>
        (try cases r) <;> simp [Softmax.Site.pc, Softmax.Rd.pc] at hpc <;> omega
    · have hig := no_stub hp hX hg hσ
      rw [hG] at hig
      subst hig
      exact ⟨dg, rfl, ss_pc_inj hCg htgt hpc⟩
  obtain ⟨dg, rfl, hdg⟩ := hgs
  have hnoex := ss_no_exit hX hh he (by
    intro h'; subst h'; simp [Kind.resume] at hb)
  have hnog : NoUb X g (X.tr g).length := fun _ _ _ he => Time.noUb_get hub he
  have hnoh : NoUb X h (X.tr h).length := fun _ _ _ he => Time.noUb_get hub he
  have hnoh' : NoUb X h ((X.tr h).length - 1) := fun _ _ _ he => Time.noUb_get hub he
  have hLg := TraceSoft.ledger hp hX hg hw8g le_rfl hσ hnog
  have hLh0 := TraceSoft.ledger hp hX hh hw8 (by omega) hτ0 hnoh'
  have hsw : SameWarp L g h := hw
  refine ⟨fun _ _ hq hbq => ?_⟩
  rw [he] at hq
  cases hq
  rcases hcls with ⟨hs0, hs1⟩ | ⟨hs0, hs1⟩ | ⟨r, hs0, hs1⟩
  · -- the first pass's `bar.sync 2`
    subst hs0
    have hk : kd = .bar 2 (some 416) .sync := hE
    subst hk
    have hT0 : ((X.tr h).take ((X.tr h).length - 1)).countP (Execution.isBarId 2) = 0 := by
      simp only [Led] at hLh0
      have := hLh0.2.2.2.2.2.2.2.1
      rw [ct_T2] at this
      exact this
    simp only [Led, hdg, hs1] at hLg
    have hT1 := hLg.2.2.2.2.2.2.2.1
    rw [ct_T2] at hT1
    change ((X.tr g).take (X.tr g).length).countP (Execution.isBarId 2) = 1 at hT1
    rw [List.take_length] at hT1
    obtain ⟨j, e', hj, hq, hjo⟩ := NamedBar.exists_ordinal (Execution.isBarId 2) (X.tr g)
      (r := 0) (by omega)
    have hj' : X.get (g, j) = some e' := hj
    have hue' := Time.noUb_get hub hj'
    obtain ⟨σj, hσj⟩ := followed hp hX htr hj' hue'
    obtain ⟨pcj, kj⟩ := e'
    rcases σj with sj | ⟨ij, dj⟩
    · rcases TraceStart.start_kind hp hX hg hj' hue' ⟨sj, hσj⟩ with
        ⟨_, _, _, _, _, _, h⟩ | ⟨_, _, h⟩ | ⟨_, h, -⟩ | h | h <;> simp only at h <;> subst h <;>
        simp [Execution.isBarId, Iface.barStart] at hq
    have hij := no_stub hp hX hg hσj
    rw [hG] at hij
    subst hij
    obtain ⟨tj, insj, oj, hatj, hinj, hcj, hfij⟩ := fires hp hX hj' hue' hσj
    have hEj := Softmax.Control.shape hp hg hatj hinj.1 hcj hfij
    have hjl : j < (X.tr g).length := (List.getElem?_eq_some_iff.mp hj).1
    have hLj := TraceSoft.ledger hp hX hg hw8g hjl.le hσj (fun _ _ _ he => Time.noUb_get hub he)
    rcases ss_bar2_site hw8g hEj hq with ⟨-, hform⟩ | ⟨l, hl⟩
    swap
    · exfalso
      simp only [Led, hl] at hLj
      rw [ct_T2] at hLj
      change ((X.tr g).take j).countP (Execution.isBarId 2) = 1 at hLj
      omega
    subst hform
    have hr := ss_ready_at hX hrel hj' (by simp [Kind.resume])
    exact PTX.Sched.bar_ready_lane hX hg hsw hj' hr he (by rw [hT0, hjo]) hnoex
  · -- the final statistics arrival
    subst hs0
    have hk : kd = .bar (Softmax.nbW L h).toNat (some 64) .arrive := hE
    subst hk
    have hid : (Softmax.nbW L h).toNat = (Softmax.nbW L g).toNat := by
      rw [TraceSoft.nbW_eq hw8, TraceSoft.nbW_eq hw8g]
      change Iface.statId (warp L h / 4) (warp L h % 4) =
        Iface.statId (warp L g / 4) (warp L g % 4)
      rw [hww]
    -- `h`'s statistics arrivals before its final one
    have hf0 : TraceSoft.FinS (Softmax.Site.finarr) := trivial
    have hRh := (gs3_rf hp hX hub hS (hrb h hh) hh hGh (by omega) hτ0).2 hf0
    obtain ⟨nh, hFh⟩ : ∃ n, TraceSoft.Fin' n v (TraceSoft.ctOf L X h ((X.tr h).length - 1)) 0 :=
      hLh0
    have hNh : (TraceSoft.ctOf L X h ((X.tr h).length - 1)).N = nOf p L h := by
      have := hFh.2.2.1; have := hFh.2.2.2.1; omega
    -- `g` has made at least one more
    have hlate : TraceCross.lateOf dg.site = true := by rw [hdg, hs1]; rfl
    obtain ⟨j0, hj0, d0, hσ0, hs0'⟩ := TraceCross.late_fin (p := p) (L := L) (X := X)
      (X.tr g).length dg le_rfl hσ hlate
    have hRg0 := (gs3_rf hp hX hub hS (hrb g hg) hg hG (by omega) hσ0).2
      (by rw [hs0']; trivial)
    have hCmono := Thread.countP_mono (X := X) (g := g)
      (okPoll (Softmax.bl L g 192)) (show j0 ≤ (X.tr g).length by omega)
    simp only [Led, hdg, hs1] at hLg
    obtain ⟨ng, hFg⟩ := hLg
    have hNg : nOf p L g + 1 ≤ (TraceSoft.ctOf L X g (X.tr g).length).N := by
      have h1 := hFg.2.2.1; have h2 := hFg.2.2.2.1
      change (TraceSoft.ctOf L X g j0).C ≤ (TraceSoft.ctOf L X g (X.tr g).length).C at hCmono
      omega
    have hnOf : nOf p L g = nOf p L h := by simp only [nOf, hcta]
    change nOf p L g + 1 ≤ ((X.tr g).take (X.tr g).length).countP
      (Execution.isBarId (Softmax.nbW L g).toNat) at hNg
    rw [List.take_length] at hNg
    obtain ⟨j, e', hj, hq, hjo⟩ := NamedBar.exists_ordinal
      (Execution.isBarId (Softmax.nbW L g).toNat) (X.tr g) (r := nOf p L g) (by omega)
    have hj' : X.get (g, j) = some e' := hj
    have hue' := Time.noUb_get hub hj'
    obtain ⟨σj, hσj⟩ := followed hp hX htr hj' hue'
    obtain ⟨pcj, kj⟩ := e'
    have h3 := ss_nbW_ge (L := L) hw8g
    rcases σj with sj | ⟨ij, dj⟩
    · rcases TraceStart.start_kind hp hX hg hj' hue' ⟨sj, hσj⟩ with
        ⟨_, _, _, _, _, _, h⟩ | ⟨_, _, h⟩ | ⟨_, h, -⟩ | h | h <;> simp only at h <;> subst h <;>
        simp [Execution.isBarId, Iface.barStart] at hq
      omega
    have hij := no_stub hp hX hg hσj
    rw [hG] at hij
    subst hij
    obtain ⟨tj, insj, oj, hatj, hinj, hcj, hfij⟩ := fires hp hX hj' hue' hσj
    have hEj := Softmax.Control.shape hp hg hatj hinj.1 hcj hfij
    have hform := ss_barN_site hw8g hEj hq
    subst hform
    have hr := ss_ready_at hX hrel hj' (by simp [Kind.resume])
    rw [hid] at he
    refine PTX.Sched.bar_ready_lane hX hg hsw hj' hr he ?_ hnoex
    rw [hjo, ← hid, hnOf]
    exact hNh
  · -- a round's `wait::st`
    subst hs0
    have hk : kd = .tc .waitSt := by
      rcases (hE : kd = .tc .waitSt ∨ ∃ f, kd = .ub f) with h | ⟨f, h⟩
      · exact h
      · exact absurd h (hue f)
    subst hk
    -- the counts of the two lanes at the warp barrier
    obtain ⟨n1, c1⟩ := ss_pws_n hp hX hub hS (hrb g hg) hg hG le_rfl hσ (hdg.trans hs1)
    obtain ⟨n2, c2⟩ := ss_pws_n hp hX hub hS (hrb h hh) hh hGh le_rfl hτ hs1
    have hP : TraceScan.passLen p (g / L.block) false =
        TraceScan.passLen p (h / L.block) false := by
      rw [hcta]
    have hE0 : E0 (warp L g) = E0 (warp L h) := by rw [hww]
    have hC : (TraceSoft.ctOf L X g (X.tr g).length).C = (TraceSoft.ctOf L X h (X.tr h).length).C
      := by omega
    have t1 := gs3_stinv hp hX hub hS (hrb g hg) hg hG _ dg le_rfl hσ
    have t2 := gs3_stinv hp hX hub hS (hrb h hh) hh hGh _ d le_rfl hτ
    have hnB : nBOf p L g = nBOf p L h := by
      rw [← nBW_eq hp g, ← nBW_eq hp h]
      change nBW p L (g / L.block) (warp L g) = nBW p L (h / L.block) (warp L h)
      rw [hcta, hww]
    have hnO : nOf p L g = nOf p L h := by simp only [nOf, hcta]
    have htc : ((X.tr g).take (X.tr g).length).countP isTcColl =
        ((X.tr h).take (X.tr h).length).countP isTcColl := by
      rw [t1, t2, hdg, hs1, hnB, hnO, hC]
      simp [tcAt, toff, TraceSoft.rk]
    have hs := Thread.countP_succ (X := X) he isTcColl
    rw [show (X.tr h).length - 1 + 1 = (X.tr h).length by omega] at hs
    simp only [isTcColl, ↓reduceIte] at hs
    rw [List.take_length, List.take_length] at htc
    rw [List.take_length] at hs
    obtain ⟨j, e', hj, hq, hjo⟩ := NamedBar.exists_ordinal isTcColl (X.tr g)
      (r := ((X.tr h).take ((X.tr h).length - 1)).countP isTcColl) (by omega)
    have hj' : X.get (g, j) = some e' := hj
    have hue' := Time.noUb_get hub hj'
    obtain ⟨σj, hσj⟩ := followed hp hX htr hj' hue'
    obtain ⟨pcj, kj⟩ := e'
    obtain ⟨tk, rfl⟩ := isTcColl_kind hq
    rcases σj with sj | ⟨ij, dj⟩
    · have := noTc_start hp hX hg hj' hue' ⟨sj, hσj⟩
      rw [hq] at this; cases this
    have hij := no_stub hp hX hg hσj
    rw [hG] at hij
    subst hij
    obtain ⟨tj, insj, oj, hatj, hinj, hcj, hfij⟩ := fires hp hX hj' hue' hσj
    have hEj := Softmax.Control.shape hp hg hatj hinj.1 hcj hfij
    have hr := ss_ready_at hX hrel hj' (by
      cases tk <;> simp_all [isTcColl, Kind.resume, TcKind.resume])
    exact PTX.Sched.tc_ready_lane hsw hj' (ss_tc_nonres hEj) ⟨⟨_, hj', hq⟩, hjo⟩ hr he
      (by intro grp dst act h; cases h) ⟨⟨_, he, rfl⟩, rfl⟩ le_rfl

end Rel

open TraceSched in
/-- **The schedule-free fields of the softmax warps' warp schedule** (`NextLag.WarpSchedRest`). -/
theorem softSchedRest (hp : Pre p L m) (hmax : Maximal L kernel Assumptions.all m X)
    (htr : Frame.Tracked (ctl p L) X) (hub : ¬ HasUb X) {S : CollSched L}
    (hS : TraceSoft.SoftSched p L S) (hrb : ∀ g < L.threads, ∀ k, RecvBefore L X S g k) :
    WarpSchedRest p L X (RoleGrp L .softmax) (softC p L) where
  stop hg hG hpd := ss_stop hp hmax htr hub hg hG hpd
  tmpl hg hG hσ hat hinv hc hs := ss_tmpl hp hmax.1 hg hG hσ hat hinv hc hs
  same hw hG hσ hτ hCg hCh hn hat hat' hc hinv hinv' hnu hnu' :=
    ss_same hp hmax.1 hub hS hrb hw hG hσ hτ hCg hCh hn hat hat' hc hinv hinv' hnu hnu'
  rel hw hG hσ hτ hCg hCh hn hrel := ss_rel hp hmax.1 htr hub hS hrb hw hG hσ hτ hCg hCh hn hrel
  exit hw hG hσ hC hx := ss_exit hp hmax.1 htr hub hS hrb hw hG hσ hC hx

open TraceSched in
/-- **The softmax warps' group lag** (`NextRest.soft`), with `S := Facts.schedS p L X`. -/
theorem softGroupLag_all (hp : Pre p L m) (hmax : Maximal L kernel Assumptions.all m X)
    (htr : Frame.Tracked (ctl p L) X) (hub : ¬ HasUb X) (hf : Iface.ThreadFacts L X)
    {S : CollSched L} {pr : Nat → Nat → Bool} (hSs : TraceSoft.SoftSched p L S)
    (hSc : TraceScan.Follows L S .correction (TraceScan.Corr.corrColl p L pr)
      (TraceScan.Corr.corrTotal p L))
    (hSm : TraceScanMma.MmaSched p L S) (hrb : ∀ g < L.threads, ∀ k, RecvBefore L X S g k) :
    GroupLag p L X (RoleGrp L .softmax) :=
  softGroupLag_rest hp hmax.1 htr hub hf hSs hSc hSm hrb
    (softSchedRest hp hmax htr hub hSs hrb)

end RestSoft

end
end PTX.Kernels.TmlFa4Fwd.Proof.CollPins
