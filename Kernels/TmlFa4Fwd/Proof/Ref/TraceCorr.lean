-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.TmlFa4Fwd.Proof.Ref.TraceCorrLedger
public import Kernels.TmlFa4Fwd.Proof.Ref.TraceCorrSite
import Kernels.TmlFa4Fwd.Proof.Ref.TraceStart
import Kernels.TmlFa4Fwd.Proof.Ref.CorrectionControlV5
import Kernels.TmlFa4Fwd.Proof.Cert.Shard6
import Lemmas.V5.SiteStep.Sync
import Lemmas.V5.Cert.ShardLookup
import Lemmas.V5.Core.Tmpl

public section

/-! # The correction warps' trace facts (`Ref/TraceCorr.lean`)

Thread facts of the correction role (warps 8-11) on its control machine
`Correction.Control.code` (`Thread.roleCtl p L g .correction`):

* **`rows`** (`Thread.RoleRows` for `Ref/Facts.lean`), on the count ledger of
  `Ref/TraceCorrLedger.lean`;
* **the rescale window** (`window`): within a stage's rescale round the lane moves forward one
  site per event until its P-full arrival, which orders its Tensor Memory loads, stores and
  store waits;
* **`corrFacts_of`**: `Iface.CorrFacts` from the lane-local facts proved here and the fields that
  are not lane-local (`corr_end`, `sync_not_final`, `o_final`).

Per-site addresses and payloads come from `Ref/TraceCorrSite.lean`. -/

namespace PTX.Kernels.TmlFa4Fwd.Proof.TraceCorr
open PTX PTX.V5 PTX.Kernels.TmlFa4Fwd.Proof.Thread PTX.Kernels.TmlFa4Fwd.Proof.Iface
open PTX.Kernels.TmlFa4Fwd.Proof.Arith32
open PTX.Kernels.TmlFa4Fwd.Proof.Correction (Site)
open PTX.Kernels.TmlFa4Fwd.Proof.TraceCorrSite (rldAddr fldAddr)

noncomputable section

section RowFacts

variable {p : Params} {L : Launch} {m : Mem0} {X : Execution}

theorem isCorr_of {g : Nat} (h : Role.ofWarp (Thread.warp L g) = .correction) : IsCorr L g := by
  unfold Role.ofWarp at h
  unfold IsCorr Iface.warp
  unfold Thread.warp at h
  split_ifs at h; omega
theorem cnt_sm {s : Site} (h : s ≠ .setmax) (r : Nat) : cnt s r .sm = 1 := by
  cases s
  case arr k => rcases fin2 k with rfl | rfl <;> rfl
  case nb k => rcases fin2 k with rfl | rfl <;> rfl
  case rbar st => rcases fin2 st with rfl | rfl <;> rfl
  case rscale st => rcases fin2 st with rfl | rfl <;> rfl
  case rvote st => rcases fin2 st with rfl | rfl <;> rfl
  case rld st _ => rcases fin2 st with rfl | rfl <;> rfl
  case rldw st _ => rcases fin2 st with rfl | rfl <;> rfl
  case rst st _ => rcases fin2 st with rfl | rfl <;> rfl
  case rwait st => rcases fin2 st with rfl | rfl <;> rfl
  case fbar st => rcases fin2 st with rfl | rfl <;> rfl
  case fsum st => rcases fin2 st with rfl | rfl <;> rfl
  case fmax st => rcases fin2 st with rfl | rfl <;> rfl
  case farr st => rcases fin2 st with rfl | rfl <;> rfl
  case fld st _ => rcases fin2 st with rfl | rfl <;> rfl
  case fwl st _ => rcases fin2 st with rfl | rfl <;> rfl
  case fst st _ _ => rcases fin2 st with rfl | rfl <;> rfl
  case fence st => rcases fin2 st with rfl | rfl <;> rfl
  case rarr st k => rcases fin2 st with rfl | rfl <;> rcases fin2 k with rfl | rfl <;> rfl
  case fw st k => rcases fin2 st with rfl | rfl <;> rcases fin2 k with rfl | rfl <;> rfl
  case fdone st k => rcases fin2 st with rfl | rfl <;> rcases fin2 k with rfl | rfl <;> rfl
  all_goals simp [cnt, vec, first1, final1] at h ⊢
  all_goals split_ifs <;> rfl

theorem setmax_kind (_hp : Pre p L m) {g : Nat} {d : Correction.Control.D} {t : TState}
    {ins : Instr} {e : Event} {o : Option TState} (hs : d.site = .setmax)
    (hc : kernel.code[d.site.pc]? = some ins)
    (hf : Fires d.site.pc (eventTmpl Assumptions.all L g t ins.op) e o) :
    ∃ inst, e.kind = .setMaxReg false 64 inst := by
  rw [hs] at hc hf
  obtain ⟨inst, he, _⟩ := PTX.V5.site_set_max_reg hc Cert.Shard6.code_setMaxReg_4 (by decide) hf
  exact ⟨inst, congrArg Event.kind he⟩

private def sAt (pc : Nat) : Option Instr :=
  PTX.V5.Cert.shardInstr Cert.Shard6.shardCode Cert.Shard6.basePc pc

private theorem sAt_kernel {pc : Nat} {ins : Instr} (h : sAt pc = some ins) :
    kernel.code[pc]? = some ins :=
  PTX.V5.Cert.shard_code Cert.Shard6.shardCode_ok h

private noncomputable def rldwCheck (st : Fin 2) (c : Fin 8) : Bool :=
  match sAt (Correction.Site.pc (.rld st c)) with
  | some ⟨none, .tcLd _ _ _ _⟩ => Assumptions.all.any (·.tcLdWait (Correction.Site.pc (.rld st c)))
  | _ => false

private theorem rldwCheck_all : ∀ (st : Fin 2) (c : Fin 8), rldwCheck st c = true := by
  decide +kernel

/-- **The wait of a rescale load** (`rldw`, sub-step 1) is a `tcgen05.wait::ld`. -/
theorem ev_rldw {g : Nat} {d : Correction.Control.D} {t : TState} {ins : Instr} {e : Event}
    {o : Option TState} (hat : Correction.Control.AtD p L g d t)
    (hc : kernel.code[d.site.pc]? = some ins)
    (hf : Fires d.site.pc (eventTmpl Assumptions.all L g t ins.op) e o) {st : Fin 2} {c : Fin 8}
    (hs : d.site = .rldw st c) (hk : d.k = 1) : e.kind = .tc .waitLd := by
  obtain ⟨hpc, hsub, -⟩ := hat
  have hck := rldwCheck_all st c
  unfold rldwCheck at hck
  have hpc' : d.site.pc = Correction.Site.pc (.rld st c) := by rw [hs]; rfl
  split at hck
  · next ds ta sh red h =>
    rw [hpc', sAt_kernel h] at hc
    obtain rfl := (Option.some.inj hc).symm
    rw [hpc'] at hf
    rw [PTX.V5.Core.tc_ld_wait_tmpl (by rw [hpc, hpc']; exact hck) (by rw [hsub, hk]; decide)] at hf
    exact congrArg Event.kind hf.1
  · cases hck

/-- The correction role makes no election. -/
theorem no_elect {g pc mask inst ld : Nat} {d : Correction.Control.D}
    (hev : Correction.Control.Ev p L g d ⟨pc, .elect mask inst ld⟩) : False := by
  obtain ⟨s, v, kk⟩ := d
  cases s <;>
    simp only [Correction.Control.Ev, Correction.Ev, Correction.Control.D.scheduler,
      Correction.rdOrUb] at hev <;>
    simp_all

/-- The correction role issues no MMA. -/
theorem no_mmaEv {g : Nat} {d : Correction.Control.D} {e : Event}
    (hev : Correction.Control.Ev p L g d e) (hm : isMmaEv e = true) : False := by
  obtain ⟨pc, kd⟩ := e
  cases kd <;> simp only [isMmaEv, reduceCtorEq] at hm
  rename_i tk
  cases tk <;> simp only [reduceCtorEq] at hm
  obtain ⟨s, v, kk⟩ := d
  cases s <;>
    simp only [Correction.Control.Ev, Correction.Ev, Correction.Control.D.scheduler,
      Correction.rdOrUb] at hev <;>
    simp_all

/-- **An event at a correction state**: its state, its shape, the ledger. -/
theorem at_role (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X) {g k : Nat}
    {e : Event} (hq : InRole p L X g k .correction) (he : At X g k e)
    (hub : ∀ f, e.kind ≠ .ub f) :
    ∃ d : Correction.Control.D,
      V5.Frame.stateAt (ctl p L) X g k = some (some (.inr ⟨.correction, d⟩)) ∧
      Correction.Control.Ev p L g d e ∧ IsCorr L g ∧ Ledger L X g d k := by
  obtain ⟨hr, d, hσ⟩ := hq
  have hg := V5.Frame.lt_of_get hX he
  have hw := isCorr_of hr
  obtain ⟨t, ins, o, hat, hinv, hc, hf⟩ := fires hp hX he hub hσ
  have hk : k < (X.tr g).length := (List.getElem?_eq_some_iff.mp he).1
  exact ⟨d, hσ, Correction.Control.shape hp hat hinv hc hf hub, hw, ledger hp hX hg hw k d hk hσ⟩

/-- The mbarrier object at an offset. -/
theorem mb_off {b : Mb} {o : Nat} (h : b.off = o) :
    (o = 96 → b = .pFull 0) ∧ (o = 104 → b = .pFull 1) ∧ (o = 192 → b = .credit 0) ∧
    (o = 200 → b = .credit 1) ∧ (o = 208 → b = .ready 0) ∧ (o = 216 → b = .ready 1) ∧
    (o = 144 → b = .oFull 0) ∧ (o = 152 → b = .oFull 1) ∧ (o = 224 → b = .free 0) ∧
    (o = 232 → b = .free 1) := by
  subst h
  cases b <;> simp only [Mb.off] <;> (try split_ifs) <;>
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    intro h <;> first | omega | (simp only [Mb.pFull.injEq, Mb.credit.injEq, Mb.ready.injEq,
      Mb.oFull.injEq, Mb.free.injEq, Fin.ext_iff]; omega)

theorem mb_inj {b b' : Mb} (h : b.off = b'.off) : b = b' := by
  cases b <;> cases b' <;>
    simp only [Mb.off, Mb.qFull.injEq, Mb.qEmpty.injEq, Mb.kvFull.injEq, Mb.kvEmpty.injEq,
      Mb.sFull.injEq, Mb.pFull.injEq, Mb.p2Full.injEq, Mb.oFull.injEq, Mb.credit.injEq,
      Mb.ready.injEq, Mb.free.injEq, Mb.biasFull.injEq, Mb.biasEmpty.injEq, Mb.unused.injEq,
      Fin.ext_iff, reduceCtorEq] at h ⊢ <;>
    (try split_ifs at h) <;> omega

theorem bl_eq {g o : Nat} {b : Mb} (h : Correction.bl L g o = b.loc L (cta L g)) : b.off = o := by
  simp only [Correction.bl, Mb.loc, Tm.bar, cta, Loc.mk.injEq] at h
  omega

theorem bl_of_off {g o : Nat} {b : Mb} (h : b.off = o) :
    Correction.bl L g o = b.loc L (cta L g) := by
  subst h; rfl

/-- The counts of the ledger, by name. -/
theorem cnt_arrs {g k : Nat} (b : Mb) (o : Ob) (h : o.f L g = arrivesOn (b.loc L (cta L g))) :
    arrs L X g k b = (pre X g k).countP (o.f L g) := by rw [h]; rfl

theorem cnt_polls {g k : Nat} (b : Mb) (o : Ob) (h : o.f L g = okPoll (b.loc L (cta L g))) :
    polls L X g k b = (pre X g k).countP (o.f L g) := by rw [h]; rfl

theorem cnt_bars {g k id : Nat} (o : Ob) (h : o.f L g = Execution.isBarId id) :
    bars X g k id = (pre X g k).countP (o.f L g) := by rw [h]; rfl

/-- The arrival objects of the correction sites. -/
theorem arr_obj {g : Nat} (hw : IsCorr L g) {s : Site}
    (h : (∃ k, s = .arr k) ∨ s = .free ∨ (∃ st k, s = .rarr st k) ∨ s = .farr0 ∨
      (∃ st, s = .farr st) ∨ ∃ st k, s = .fdone st k) :
    ∃ b : Mb, b.off = Correction.arrOff s ∧ b.Arriver L g ∧ b.txBytes = 0 ∧ b.elected = false := by
  rcases h with ⟨k, rfl⟩ | rfl | ⟨st, k, rfl⟩ | rfl | ⟨st, rfl⟩ | ⟨st, k, rfl⟩ <;>
    (try rcases fin2 st with rfl | rfl) <;> (try rcases fin2 k with rfl | rfl)
  all_goals first
    | exact ⟨.pFull 0, rfl, .inr hw, rfl, rfl⟩ | exact ⟨.pFull 1, rfl, .inr hw, rfl, rfl⟩
    | exact ⟨.credit 0, rfl, hw, rfl, rfl⟩ | exact ⟨.credit 1, rfl, hw, rfl, rfl⟩
    | exact ⟨.ready 0, rfl, hw, rfl, rfl⟩ | exact ⟨.ready 1, rfl, hw, rfl, rfl⟩

/-- The poll objects of the correction sites. -/
theorem poll_obj {g : Nat} (hw : IsCorr L g) {s : Site}
    (h : (∃ st k, s = .fw st k) ∨ ∃ l, s = .wend l) :
    ∃ b : Mb, b.off = Correction.pollOff s ∧ b.Poller L g := by
  rcases h with ⟨st, k, rfl⟩ | ⟨l, rfl⟩
  · rcases fin2 st with rfl | rfl <;> rcases fin2 k with rfl | rfl
    · exact ⟨.oFull 0, rfl, hw⟩
    · exact ⟨.free 0, rfl, hw⟩
    · exact ⟨.oFull 1, rfl, hw⟩
    · exact ⟨.free 1, rfl, hw⟩
  · exact ⟨.free 1, rfl, hw⟩

theorem nb_ge {g : Nat} (hw : IsCorr L g) (k : Fin 2) :
    3 ≤ (Correction.nbW L g k).toNat ∧ (Correction.nbW L g k).toNat < 11 := by
  rw [nbW_toNat hw.1 hw.2]; unfold statId; have := hw.2; omega

/-- **The `n`-th counted event**: a count over a prefix above `n` has an event at which the
count is `n` and the event counts. -/
theorem nth_event {g k n : Nat} (f : Event → Bool) (h : n < (pre X g k).countP f) :
    ∃ j < k, (pre X g j).countP f = n ∧ ∃ e, X.get (g, j) = some e ∧ f e = true := by
  induction k with
  | zero => simp [pre] at h
  | succ k ih =>
    by_cases hk : k < (X.tr g).length
    · obtain ⟨e, he⟩ := Thread.get_of_lt (X := X) hk
      have hs := Thread.countP_succ he f
      unfold pre at h ih
      rw [hs] at h
      by_cases hn : n < ((X.tr g).take k).countP f
      · obtain ⟨j, hj, h1, h2⟩ := ih hn
        exact ⟨j, by omega, h1, h2⟩
      · cases hf : f e <;> simp only [hf, Bool.false_eq_true, ↓reduceIte] at h
        · omega
        · exact ⟨k, by omega, by unfold pre; omega, e, he, hf⟩
    · have : (X.tr g).take (k + 1) = (X.tr g).take k := by
        rw [List.take_of_length_le (by omega), List.take_of_length_le (by omega)]
      unfold pre at h ih
      rw [this] at h
      obtain ⟨j, hj, h1⟩ := ih h
      exact ⟨j, by omega, h1⟩

section Rows

variable (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
include hp hX

local notation "Q" => fun g k => InRole p L X g k Role.correction

theorem row_own {g k : Nat} {e : Event} {mm : Loc} (hq : InRole p L X g k .correction)
    (he : At X g k e) (hm : namedMbar e.kind = some mm) : ∃ b : Mb, mm = b.loc L (cta L g) := by
  obtain ⟨pc, kd⟩ := e
  have hub : ∀ f, kd ≠ .ub f := by rintro f rfl; simp [namedMbar] at hm
  obtain ⟨d, -, hev, hw, -⟩ := at_role hp hX hq he hub
  cases kd <;> simp only [namedMbar, reduceCtorEq, Option.some.injEq] at hm
  case wait =>
    subst hm
    obtain ⟨-, -, hl, -, hs⟩ := wait_site hev
    obtain ⟨b, hb, -⟩ := poll_obj hw hs
    exact ⟨b, hl.trans (bl_of_off hb)⟩
  case arrive =>
    subst hm
    obtain ⟨-, -, -, -, hl, hs⟩ := arrive_site hev
    obtain ⟨b, hb, -⟩ := arr_obj hw hs
    exact ⟨b, hl.trans (bl_of_off hb)⟩
  case asyncArrive => exact (no_kind hev (.inr (.inr (.inr (.inr (.inl ⟨_, _, rfl⟩)))))).elim
  case mbInit => exact (no_kind hev (.inl ⟨_, _, rfl⟩)).elim
  case mbInval => exact (no_kind hev (.inr (.inl ⟨_, rfl⟩))).elim
  case tensorIssue => exact (no_kind hev (.inr (.inr (.inr (.inl ⟨_, _, rfl⟩))))).elim
  case tc tk =>
    cases tk <;> simp only [reduceCtorEq] at hm
    exact (no_kind hev (.inr (.inr (.inl ⟨_, rfl⟩)))).elim

theorem row_wait {g k : Nat} {e : Event} {b : Mb} {par : Nat} {ok acq : Bool} {sc : MbarScope}
    (hq : InRole p L X g k .correction) (he : At X g k e)
    (hk : e.kind = .wait (b.loc L (cta L g)) par ok acq sc) :
    b.Poller L g ∧ acq = true ∧ par % 2 = (polls L X g k b + b.pollOffset) % 2 := by
  obtain ⟨pc, kd⟩ := e
  simp only at hk
  subst hk
  obtain ⟨d, -, hev, hw, -, r, hc⟩ := at_role hp hX hq he (by simp)
  obtain ⟨hacq, -, hl, hpar, hs⟩ := wait_site hev
  have hb := bl_eq hl.symm
  rcases hs with ⟨st, kk, hs⟩ | ⟨l, hs⟩
  · rw [hs] at hb hpar
    rcases fin2 st with rfl | rfl <;> rcases fin2 kk with rfl | rfl <;>
      simp only [Correction.pollOff, Correction.pollPar] at hb hpar
    · obtain rfl := (mb_off hb).2.2.2.2.2.2.1 rfl
      refine ⟨hw, hacq, ?_⟩
      rw [cnt_polls _ (.oF 0) rfl, hc, hs, hpar]; simp [cnt, vec, Mb.pollOffset]
    · obtain rfl := (mb_off hb).2.2.2.2.2.2.2.2.1 rfl
      refine ⟨hw, hacq, ?_⟩
      rw [cnt_polls _ (.fr 0) rfl, hc, hs, hpar]; simp [cnt, vec, Mb.pollOffset]
    · obtain rfl := (mb_off hb).2.2.2.2.2.2.2.1 rfl
      refine ⟨hw, hacq, ?_⟩
      rw [cnt_polls _ (.oF 1) rfl, hc, hs, hpar]; simp [cnt, vec, Mb.pollOffset]
    · obtain rfl := (mb_off hb).2.2.2.2.2.2.2.2.2 rfl
      refine ⟨hw, hacq, ?_⟩
      rw [cnt_polls _ (.fr 1) rfl, hc, hs, hpar]; simp [cnt, vec, Mb.pollOffset]
  · rw [hs] at hb hpar
    simp only [Correction.pollOff, Correction.pollPar] at hb hpar
    obtain rfl := (mb_off hb).2.2.2.2.2.2.2.2.2 rfl
    refine ⟨hw, hacq, ?_⟩
    rw [cnt_polls _ (.fr 1) rfl, hc, hs, hpar]
    cases l <;> simp [cnt, vec, first1, final1, Mb.pollOffset]

theorem row_arrive {g k : Nat} {e : Event} {b : Mb} {tx c : Nat} {rel : Bool} {sc : MbarScope}
    (hq : InRole p L X g k .correction) (he : At X g k e)
    (hk : e.kind = .arrive (b.loc L (cta L g)) tx c rel sc) :
    b.Arriver L g ∧ tx = b.txBytes ∧ c = 1 ∧ rel = true := by
  obtain ⟨pc, kd⟩ := e
  simp only at hk
  subst hk
  obtain ⟨d, -, hev, hw, -⟩ := at_role hp hX hq he (by simp)
  obtain ⟨htx, hc, hrel, -, hl, hs⟩ := arrive_site hev
  obtain ⟨b', hb', harr, htx', -⟩ := arr_obj hw hs
  have hb := bl_eq hl.symm
  have : b = b' := mb_inj (hb.trans hb'.symm)
  subst this
  exact ⟨harr, htx.trans htx'.symm, hc, hrel⟩

theorem row_elected {g k : Nat} {e : Event} {mm : Loc} {b : Mb}
    (hq : InRole p L X g k .correction) (he : At X g k e) (hm : namedMbar e.kind = some mm)
    (hb : mm = b.loc L (cta L g)) (hel : b.elected = true)
    (hnw : ∀ par ok acq sc, e.kind ≠ .wait mm par ok acq sc) :
    ∃ j < k, ∃ pc inst, At X g j ⟨pc, .elect 4294967295 inst (lane L g)⟩ := by
  exfalso
  obtain ⟨pc, kd⟩ := e
  have hub : ∀ f, kd ≠ .ub f := by rintro f rfl; simp [namedMbar] at hm
  obtain ⟨d, -, hev, hw, -⟩ := at_role hp hX hq he hub
  cases kd <;> simp only [namedMbar, reduceCtorEq, Option.some.injEq] at hm
  case wait => subst hm; exact hnw _ _ _ _ rfl
  case arrive =>
    subst hm
    obtain ⟨-, -, -, -, hl, hs⟩ := arrive_site hev
    obtain ⟨b', hb', -, -, hel'⟩ := arr_obj hw hs
    have h1 := bl_eq (hl.symm.trans hb)
    have : b = b' := mb_inj (h1.trans hb'.symm)
    subst this
    rw [hel] at hel'; cases hel'
  case asyncArrive => exact no_kind hev (.inr (.inr (.inr (.inr (.inl ⟨_, _, rfl⟩)))))
  case mbInit => exact no_kind hev (.inl ⟨_, _, rfl⟩)
  case mbInval => exact no_kind hev (.inr (.inl ⟨_, rfl⟩))
  case tensorIssue => exact no_kind hev (.inr (.inr (.inr (.inl ⟨_, _, rfl⟩))))
  case tc tk =>
    cases tk <;> simp only [reduceCtorEq] at hm
    exact no_kind hev (.inr (.inr (.inl ⟨_, rfl⟩)))

theorem row_reg {g k : Nat} {e : Event} {inc : Bool} {n t : Nat}
    (hq : InRole p L X g k .correction) (he : At X g k e) (hk : e.kind = .setMaxReg inc n t) :
    (∀ j < k, ¬ InRole p L X g j .correction) ∧ inc = regInc (Thread.warp L g / 4) ∧
      n = regN (Thread.warp L g / 4) := by
  have hub : ∀ f, e.kind ≠ .ub f := by intro f h; rw [hk] at h; cases h
  obtain ⟨d, hσ, hev, hw, -, r, hc⟩ := at_role hp hX hq he hub
  obtain ⟨pc, kd⟩ := e
  simp only at hk
  subst hk
  have hs := reg_site hev
  obtain ⟨t', ins, o, -, -, hcode, hf⟩ := fires hp hX he hub hσ
  obtain ⟨inst, hkd⟩ := setmax_kind hp hs hcode hf
  simp only [Kind.setMaxReg.injEq] at hkd
  obtain ⟨rfl, rfl, -⟩ := hkd
  have hw4 : Thread.warp L g / 4 = 2 := by
    have := hw; unfold IsCorr Iface.warp at this; unfold Thread.warp; omega
  refine ⟨fun j hj hqj => ?_, by rw [hw4]; rfl, by rw [hw4]; rfl⟩
  have hk0 := hc .sm
  rw [hs] at hk0
  simp only [cnt] at hk0
  have hlen : k < (X.tr g).length := (List.getElem?_eq_some_iff.mp he).1
  obtain ⟨ej, hej⟩ := Thread.get_of_lt (X := X) (g := g) (show j < (X.tr g).length by omega)
  have hubj := not_last hX hej (by omega)
  obtain ⟨dj, -, hevj, -, -, rj, hcj⟩ := at_role hp hX hqj hej hubj
  have hmono := Thread.countP_mono (X := X) (g := g) ((Ob.sm).f L g) (show j + 1 ≤ k by omega)
  rw [Thread.countP_succ hej] at hmono
  change _ ≤ (pre X g k).countP _ at hmono
  rw [hk0] at hmono
  by_cases hsj : dj.site = .setmax
  · obtain ⟨sj, vj, kj⟩ := dj
    simp only at hsj
    subst hsj
    simp only [Correction.Control.Ev, Correction.Ev, Correction.Control.D.scheduler] at hevj
    obtain ⟨_, _, _, h⟩ := hevj
    obtain ⟨pcj, kdj⟩ := ej
    simp only at h
    subst h
    simp [Ob.f] at hmono
  · have := cnt_sm hsj rj
    have h2 := hcj .sm
    change (pre X g j).countP _ = _ at h2
    unfold pre at h2
    omega

/-- The CTA-barrier events of a correction lane, with the ledger. -/
theorem bar_info {g k pc id : Nat} {cnt' : Option Nat} {md : BarMode}
    (hq : InRole p L X g k .correction) (he : At X g k ⟨pc, .bar id cnt' md⟩) :
    IsCorr L g ∧ ((id = 2 ∧ cnt' = some 416 ∧
      ((md = .sync ∧ bars X g k barTmem = 0) ∨ (md = .arrive ∧ bars X g k barTmem = 1))) ∨
      (∃ kk : Fin 2, id = statId kk.val (Iface.warp L g - 8) ∧ cnt' = some 64 ∧ md = .sync)) := by
  obtain ⟨d, -, hev, hw, -, r, hc⟩ := at_role hp hX hq he (by simp)
  have hb := hc .b2
  rw [← cnt_bars (id := barTmem) .b2 rfl] at hb
  refine ⟨hw, ?_⟩
  rcases bar_site hev with ⟨hs, rfl, rfl, rfl⟩ | ⟨⟨l, hs⟩, rfl, rfl, rfl⟩ | ⟨hs, rfl, rfl, rfl⟩
  · rw [hs] at hb; exact .inl ⟨rfl, rfl, .inl ⟨rfl, by simp [hb, cnt, vec]⟩⟩
  · rw [hs] at hb; exact .inl ⟨rfl, rfl, .inr ⟨rfl, by cases l <;> simp [hb, cnt, vec]⟩⟩
  · exact .inr ⟨_, nbW_toNat hw.1 hw.2 _, rfl, rfl⟩

theorem row_bar_count {g k : Nat} {e : Event} {id : Nat} {cnt' : Option Nat} {md : BarMode}
    (hq : InRole p L X g k .correction) (he : At X g k e) (hk : e.kind = .bar id cnt' md) :
    cnt' = barCount id := by
  obtain ⟨pc, kd⟩ := e; simp only at hk; subst hk
  obtain ⟨hw, ⟨rfl, rfl, -⟩ | ⟨kk, rfl, rfl, -⟩⟩ := bar_info hp hX hq he
  · rfl
  · have := hw.2; have := hw.1; unfold Iface.warp at *
    unfold barCount barStart barTmem barSoft statId
    split_ifs <;> first | rfl | omega

theorem row_no_bar0 {g k : Nat} {e : Event} {cnt' : Option Nat} {md : BarMode}
    (hq : InRole p L X g k .correction) (he : At X g k e) : e.kind ≠ .bar barStart cnt' md := by
  intro hk
  obtain ⟨pc, kd⟩ := e; simp only at hk; subst hk
  obtain ⟨-, ⟨h, -⟩ | ⟨kk, h, -⟩⟩ := bar_info hp hX hq he
  · simp [barStart] at h
  · simp only [barStart, statId] at h; omega

theorem row_bar_group {g k pc id : Nat} {cnt' : Option Nat} {md : BarMode}
    (hq : InRole p L X g k .correction) (he : At X g k ⟨pc, .bar id cnt' md⟩) :
    Iface.warp L g ∈ barGroup id := by
  obtain ⟨hw, ⟨rfl, -⟩ | ⟨kk, rfl, -⟩⟩ := bar_info hp hX hq he
  · unfold barGroup barStart barTmem; simp only; have := hw.2; simp; omega
  · have h1 := hw.1; have h2 := hw.2
    unfold barGroup barStart barTmem barSoft statId
    have hk := kk.isLt
    split_ifs <;> first | omega | (simp; omega)

theorem row_arrive_ids {g k pc id : Nat} {cnt' : Option Nat}
    (hq : InRole p L X g k .correction) (he : At X g k ⟨pc, .bar id cnt' .arrive⟩) :
    id = barTmem ∨ ∃ st < 2, ∃ q < 4, id = statId st q := by
  obtain ⟨-, ⟨rfl, -⟩ | ⟨kk, -, -, h⟩⟩ := bar_info hp hX hq he
  · exact .inl rfl
  · cases h

theorem row_stat_mode {g k pc : Nat} {cnt' : Option Nat} {md : BarMode} {st q : Nat}
    (hq : InRole p L X g k .correction) (hst : st < 2) (hq4 : q < 4)
    (he : At X g k ⟨pc, .bar (statId st q) cnt' md⟩) :
    (Iface.warp L g = q + 4 * st ∧ md = .arrive) ∨ (Iface.warp L g = 8 + q ∧ md = .sync) := by
  obtain ⟨hw, ⟨h, -⟩ | ⟨kk, h, -, rfl⟩⟩ := bar_info hp hX hq he
  · unfold statId at h; omega
  · have := hw.1; have := hw.2; have := kk.isLt
    unfold statId at h
    exact .inr ⟨by omega, rfl⟩

theorem row_bar_sync {g k pc : Nat} {cnt' : Option Nat} {md : BarMode}
    (hq : InRole p L X g k .correction) (he : At X g k ⟨pc, .bar barTmem cnt' md⟩)
    (h : IsMma L g ∨ bars X g k barTmem = 0) : md = .sync := by
  obtain ⟨hw, ⟨-, -, ⟨rfl, -⟩ | ⟨rfl, hb⟩⟩ | ⟨kk, -, -, rfl⟩⟩ := bar_info hp hX hq he
  · rfl
  · rcases h with h | h
    · have := hw.2; unfold IsMma at h; omega
    · omega
  · rfl

theorem row_bar_exit {g k pc : Nat} (hq : InRole p L X g k .correction)
    (he : At X g k ⟨pc, .exit⟩) : 2 ≤ bars X g k barTmem := by
  obtain ⟨d, -, hev, -, -, r, hc⟩ := at_role hp hX hq he (by simp)
  obtain ⟨l, hs⟩ := exit_site hev
  rw [cnt_bars (id := barTmem) .b2 rfl, hc, hs]
  cases l <;> simp [cnt, vec]

/-- A correction lane that polls stage 0's O-full object polls both stages before exiting. -/
theorem o_polls_on_exit (ht : Frame.Tracked (ctl p L) X)
    {g k pc : Nat} (hw : IsCorr L g) (he : At X g k ⟨pc, .exit⟩)
    (h0 : 1 ≤ polls L X g k (.oFull 0)) (st : Fin 2) : 1 ≤ polls L X g k (.oFull st) := by
  have hq : InRole p L X g k .correction := by
    rcases start_or_role hp hX ht he (by simp) with hs | hr
    · have hg := Frame.lt_of_get hX he
      rcases TraceStart.start_kind hp hX hg he (by simp) hs with
        ⟨_, _, _, _, _, _, h⟩ | ⟨_, _, h⟩ | ⟨_, h, -⟩ | h | h <;> cases h
    · have hrw : Role.ofWarp (Thread.warp L g) = .correction := by
        unfold Role.ofWarp
        have h8 : 8 ≤ Thread.warp L g := hw.1
        have h12 : Thread.warp L g < 12 := hw.2
        split_ifs <;> first | rfl | omega
      rwa [hrw] at hr
  obtain ⟨d, -, hev, -, -, r, hc⟩ := at_role hp hX hq he (by simp)
  obtain ⟨late, hs⟩ := exit_site hev
  rw [cnt_polls (.oFull 0) (.oF 0) rfl, hc, hs] at h0
  rw [cnt_polls (.oFull st) (.oF st) rfl, hc, hs]
  cases late <;> fin_cases st <;> simp [cnt, vec] at h0 ⊢

theorem row_ldst {g k : Nat} {e : Event} (hq : InRole p L X g k .correction) (he : At X g k e)
    (hl : isLdSt e = true) : (IsSoft L g ∨ IsCorr L g) ∧ bars X g k barTmem = 1 := by
  obtain ⟨pc, kd⟩ := e
  have hub : ∀ f, kd ≠ .ub f := by rintro f rfl; simp [isLdSt] at hl
  obtain ⟨d, -, hev, hw, -, r, hc⟩ := at_role hp hX hq he hub
  refine ⟨.inr hw, ?_⟩
  rw [cnt_bars (id := barTmem) .b2 rfl, hc]
  have hs : (∃ st c, d.site = .rld st c) ∨ (∃ st c, d.site = .rldw st c) ∨
      (∃ st c, d.site = .rst st c) ∨ ∃ st j, d.site = .fld st j := by
    cases kd <;> simp only [isLdSt, reduceCtorEq] at hl
    rename_i tk
    cases tk <;> simp only [reduceCtorEq] at hl
    · exact ldst_site (.inl hev)
    · exact ldst_site (.inr hev)
  rcases hs with ⟨st, c, hs⟩ | ⟨st, c, hs⟩ | ⟨st, c, hs⟩ | ⟨st, c, hs⟩ <;> rw [hs] <;>
    rcases fin2 st with rfl | rfl <;> rfl

theorem row_bar2_last (ht : V5.Frame.Tracked (ctl p L) X) {g i j pc : Nat}
    {cnt' : Option Nat} {f : Event} (hq : InRole p L X g i .correction)
    (he : At X g i ⟨pc, .bar barTmem cnt' .arrive⟩) (hij : i < j) (hf : At X g j f) :
    isBarId barTmem f = false := by
  obtain ⟨-, ⟨-, -, ⟨h, -⟩ | ⟨-, hb⟩⟩ | ⟨kk, -, -, h⟩⟩ := bar_info hp hX hq he
  · cases h
  · by_contra hbf
    have hbf' : isBarId barTmem f = true := by simpa using hbf
    have hub : ∀ x, f.kind ≠ .ub x := by
      intro x h; obtain ⟨pcf, kf⟩ := f; simp only at h; subst h
      simp [isBarId, Execution.isBarId] at hbf'
    have h2 : 2 ≤ bars X g j barTmem := by
      have h1 := Thread.countP_succ (X := X) he (isBarId barTmem)
      have hm := Thread.countP_mono (X := X) (g := g) (isBarId barTmem) (show i + 1 ≤ j by omega)
      rw [show isBarId barTmem ⟨pc, .bar barTmem cnt' .arrive⟩ = true by
        simp [isBarId, Execution.isBarId]] at h1
      unfold bars pre at hb ⊢
      simp only [ite_true] at h1
      omega
    rcases start_or_role hp hX ht hf hub with ⟨s, hs⟩ | hqj
    · obtain ⟨d, hσ⟩ := hq.2
      obtain ⟨s', hs'⟩ := Thread.inl_le (R := roleCtl p L) hs hij.le
      rw [hσ] at hs'; cases hs'
    · rw [hq.1] at hqj
      obtain ⟨pcf, kf⟩ := f
      have hk : ∃ id c md, kf = .bar id c md := by
        cases kf <;> simp [isBarId, Execution.isBarId] at hbf'
        exact ⟨_, _, _, rfl⟩
      obtain ⟨id, c, md, rfl⟩ := hk
      simp [isBarId, Execution.isBarId] at hbf'
      subst hbf'
      obtain ⟨-, ⟨-, -, ⟨-, h3⟩ | ⟨-, h3⟩⟩ | ⟨kk, h3, -⟩⟩ := bar_info hp hX hqj hf
      · omega
      · omega
      · unfold barTmem statId at h3; omega
  · cases h

/-- **The correction role's rows**, given the shape of its Tensor Memory accesses. -/
theorem rows_of (ht : V5.Frame.Tracked (ctl p L) X)
    (hsh : ∀ {g k pc a vals sh}, g < L.threads → InRole p L X g k .correction →
      (At X g k ⟨pc, .tc (.ld a vals sh)⟩ ∨ At X g k ⟨pc, .tc (.st a vals sh)⟩) →
      sh = .s32x32b) :
    RoleRows L X (fun g k => InRole p L X g k .correction) where
  own _ hq he hm := row_own hp hX hq he hm
  wait _ hq he hk := row_wait hp hX hq he hk
  arrive _ hq he hk := row_arrive hp hX hq he hk
  commit _ hq he hk := by
    obtain ⟨d, -, hev, -⟩ := at_role hp hX hq he (by rw [hk]; simp)
    exact (no_kind hev (.inr (.inr (.inl ⟨_, hk⟩)))).elim
  issue _ hq he hk := by
    obtain ⟨d, -, hev, -⟩ := at_role hp hX hq he (by rw [hk]; simp)
    exact (no_kind hev (.inr (.inr (.inr (.inl ⟨_, _, hk⟩))))).elim
  arriveOn _ hq he hk := by
    obtain ⟨d, -, hev, -⟩ := at_role hp hX hq he (by rw [hk]; simp)
    exact (no_kind hev (.inr (.inr (.inr (.inr (.inl ⟨_, _, hk⟩)))))).elim
  no_init _ hq he hk := by
    obtain ⟨d, -, hev, -⟩ := at_role hp hX hq he (by rw [hk]; simp)
    exact no_kind hev (.inl ⟨_, _, hk⟩)
  no_inval _ hq he hk := by
    obtain ⟨d, -, hev, -⟩ := at_role hp hX hq he (by rw [hk]; simp)
    exact no_kind hev (.inr (.inl ⟨_, hk⟩))
  elected _ hq he hm hb hel hnw := row_elected hp hX hq he hm hb hel hnw
  no_cp c _ hq he hk := by
    obtain ⟨d, -, hev, -⟩ := at_role hp hX hq he (by rw [hk]; simp)
    exact no_kind hev (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨_, hk⟩))))))))
  no_shift s _ hq he hk := by
    obtain ⟨d, -, hev, -⟩ := at_role hp hX hq he (by rw [hk]; simp)
    exact no_kind hev (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨_, hk⟩)))))))))
  tmem_ops _ hq he hk := by
    obtain ⟨d, -, hev, -⟩ := at_role hp hX hq he (by rw [hk]; simp)
    exact (no_kind hev
      (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨_, _, _, hk⟩)))))))))).elim
  bar_count _ hq he hk := row_bar_count hp hX hq he hk
  no_bar0 _ hq he := row_no_bar0 hp hX hq he
  no_clc _ hq he hk := by
    obtain ⟨d, -, hev, -⟩ := at_role hp hX hq he (by rw [hk]; simp)
    exact no_kind hev (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨_, _, hk⟩)))))))
  copy_group _ hq he hk := by
    obtain ⟨d, -, hev, -⟩ := at_role hp hX hq he (by rw [hk]; simp)
    exact (no_kind hev (.inr (.inr (.inr (.inr (.inr (.inl ⟨_, hk⟩))))))).elim
  reg _ hq he hk := row_reg hp hX hq he hk
  commit_self _ hq he hk := by
    obtain ⟨d, -, hev, -⟩ := at_role hp hX hq he (by rw [hk]; simp)
    exact (no_kind hev (.inr (.inr (.inl ⟨_, hk⟩)))).elim
  bar_group _ hq he := row_bar_group hp hX hq he
  arrive_ids _ hq he := row_arrive_ids hp hX hq he
  bar2_last _ hq he hij hf := row_bar2_last hp hX ht hq he hij hf
  stat_mode _ hq hst hq4 he := row_stat_mode hp hX hq hst hq4 he
  bar_warp _ hq he := by
    obtain ⟨hw, -⟩ := bar_info hp hX hq he
    have := hw.2; unfold Iface.warp at this; unfold Thread.warp; omega
  bar_sync _ hq he h := row_bar_sync hp hX hq he h
  bar_exit _ hq _ he := row_bar_exit hp hX hq he
  ldst _ hq he hl := row_ldst hp hX hq he hl
  ldst_shape hg hq he := hsh hg hq he
  commit_rank _ hq he hk _ := by
    obtain ⟨d, -, hev, -⟩ := at_role hp hX hq he (by rw [hk]; simp)
    exact (no_kind hev (.inr (.inr (.inl ⟨_, hk⟩)))).elim
  elect_full _ hq he := by
    obtain ⟨d, -, hev, -⟩ := at_role hp hX hq he (by simp)
    exact (no_elect hev).elim
  no_mma {_ _ e} _ hq he hm := by
    have hub : ∀ f, e.kind ≠ Kind.ub f := fun f h => by
      obtain ⟨pc, kd⟩ := e; simp only at h; subst h; simp [isMmaEv] at hm
    obtain ⟨d, -, hev, -⟩ := at_role hp hX hq he hub
    exact (no_mmaEv hev hm).elim

end Rows

/-! ## The rescale window of a stage -/

/-- The position of a site in the rescale window of stage `st` (from its named barrier to its
P-full arrival). -/
@[expose] def win (st : Fin 2) : Site → Option Nat
  | .rbar s => if s = st then some 0 else none
  | .rscale s => if s = st then some 1 else none
  | .rvote s => if s = st then some 2 else none
  | .rld s c => if s = st then some (3 + 3 * c.val) else none
  | .rldw s c => if s = st then some (4 + 3 * c.val) else none
  | .rst s c => if s = st then some (5 + 3 * c.val) else none
  | .rwait s => if s = st then some 27 else none
  | .rarr s k => if s = st ∧ k = 0 then some 28 else none
  | _ => none

theorem win_28 {st : Fin 2} {s : Site} (h : win st s = some 28) : s = .rarr st 0 := by
  cases s <;> simp only [win] at h <;> (try split_ifs at h with h1) <;>
    simp only [Option.some.injEq, reduceCtorEq] at h <;> (try omega)
  obtain ⟨rfl, rfl⟩ := h1; rfl

theorem win_step {g : Nat} {st : Fin 2} {d d' : Correction.Control.D} {e : Event} {a : Nat}
    (hev : Correction.Control.Ev p L g d e) (hub : ∀ f, e.kind ≠ .ub f)
    (hn : Correction.Control.succ p L g d e = some (some d')) (hk : KOk d)
    (ha : win st d.site = some a) (h28 : a ≠ 28) :
    ∃ b, win st d'.site = some b ∧ a < b ∧ (3 ≤ a → b = a + 1) := by
  obtain ⟨s, v, kk⟩ := d
  obtain ⟨pc, kd⟩ := e
  cases s <;> simp only [win] at ha <;> (try cases ha)
  case rbar s' =>
    split_ifs at ha with h; cases ha; subst h
    unfold Correction.Control.succ at hn; simp only at hn
    obtain ⟨d0, hs, rfl⟩ := map_erase hn
    simp only [Correction.succ, Correction.Control.D.scheduler, Option.some.injEq] at hs
    subst hs
    exact ⟨1, by simp [win], by omega, by omega⟩
  case rscale s' =>
    split_ifs at ha with h; cases ha; subst h
    simp only [Correction.Control.Ev, Correction.Ev, Correction.Control.D.scheduler,
      Correction.rdOrUb] at hev
    rcases hev with ⟨_, _, rfl⟩ | ⟨f, rfl⟩
    · simp only [Correction.Control.succ, Option.some.injEq] at hn
      subst hn
      exact ⟨2, by simp [win], by omega, by omega⟩
    · exact (hub f rfl).elim
  case rvote s' =>
    split_ifs at ha with h; cases ha; subst h
    simp only [Correction.Control.Ev] at hev
    obtain ⟨_, b, rfl⟩ := hev
    unfold Correction.Control.succ at hn; simp only at hn
    obtain ⟨d0, hs, rfl⟩ := map_erase hn
    simp only [Correction.succ, Correction.Control.D.scheduler, Option.some.injEq] at hs
    obtain ⟨h | h, -⟩ := hs ▸ afterVote_site s' _ (BitVec.ofNat 64 b.toNat)
    · exact ⟨28, by rw [erase_site, h]; simp [win], by omega, by omega⟩
    · exact ⟨3, by rw [erase_site, h]; simp [win], by omega, by omega⟩
  case rld s' c =>
    split_ifs at ha with h; cases ha; subst h
    simp only [Correction.Control.Ev, Correction.Ev, Correction.Control.D.scheduler] at hev
    rcases hev with ⟨_, _, _, rfl⟩ | ⟨f, rfl⟩
    · simp only [Correction.Control.succ, Option.some.injEq] at hn
      subst hn
      exact ⟨4 + 3 * c.val, by simp [win], by omega, by omega⟩
    · exact (hub f rfl).elim
  case rldw s' c =>
    split_ifs at ha with h; cases ha; subst h
    have hk1 : kk = 1 := hk s' c rfl
    subst hk1
    unfold Correction.Control.succ at hn; simp only at hn
    obtain ⟨d0, hs, rfl⟩ := map_erase hn
    simp only [Correction.succ, Correction.Control.D.scheduler, ↓reduceIte, Option.some.injEq] at hs
    subst hs
    exact ⟨5 + 3 * c.val, by simp [win], by omega, by omega⟩
  case rst s' c =>
    split_ifs at ha with h; cases ha; subst h
    unfold Correction.Control.succ at hn; simp only at hn
    obtain ⟨d0, hs, rfl⟩ := map_erase hn
    simp only [Correction.succ, Correction.Control.D.scheduler] at hs
    split_ifs at hs with hc
    · simp only [Option.some.injEq] at hs
      subst hs
      exact ⟨27, by simp [win], by omega, by omega⟩
    · simp only [Option.some.injEq] at hs
      subst hs
      have : (c + 1).val = c.val + 1 := by
        rw [Fin.val_add_one_of_lt]
        exact lt_of_le_of_ne (Nat.le_of_lt_succ c.isLt) (fun h => hc (by rw [h]; rfl))
      exact ⟨3 + 3 * (c + 1).val, by simp [win], by omega, by omega⟩
  case rwait s' =>
    split_ifs at ha with h; cases ha; subst h
    unfold Correction.Control.succ at hn; simp only at hn
    obtain ⟨d0, hs, rfl⟩ := map_erase hn
    simp only [Correction.succ, Correction.Control.D.scheduler, Option.some.injEq] at hs
    subst hs
    exact ⟨28, by simp [win], by omega, by omega⟩
  case rarr s' k =>
    split_ifs at ha with h; cases ha; exact (h28 rfl).elim

theorem win_succ {g : Nat} {st : Fin 2} {d : Correction.Control.D} {e : Event} {a : Nat}
    (hev : Correction.Control.Ev p L g d e) (hub : ∀ f, e.kind ≠ .ub f) (hk : KOk d)
    (ha : win st d.site = some a) (h28 : a ≠ 28) :
    ∃ d', Correction.Control.succ p L g d e = some (some d') := by
  obtain ⟨s, v, kk⟩ := d
  obtain ⟨pc, kd⟩ := e
  cases s <;> simp only [win] at ha <;> (try cases ha)
  case rbar s' =>
    split_ifs at ha with h; cases ha
    simp [Correction.Control.succ, Correction.succ, Correction.Control.D.scheduler]
  case rwait s' =>
    split_ifs at ha with h; cases ha
    simp [Correction.Control.succ, Correction.succ, Correction.Control.D.scheduler]
  case rarr s' k => split_ifs at ha with h; cases ha; exact (h28 rfl).elim
  case rldw s' c =>
    split_ifs at ha with h; cases ha; subst h
    have hk1 : kk = 1 := hk s' c rfl
    subst hk1
    simp [Correction.Control.succ, Correction.succ, Correction.Control.D.scheduler]
  case rscale s' =>
    split_ifs at ha with h; cases ha
    simp only [Correction.Control.Ev, Correction.Ev, Correction.Control.D.scheduler,
      Correction.rdOrUb] at hev
    rcases hev with ⟨_, _, rfl⟩ | ⟨f, rfl⟩
    · simp [Correction.Control.succ]
    · exact (hub f rfl).elim
  case rld s' c =>
    split_ifs at ha with h; cases ha
    simp only [Correction.Control.Ev, Correction.Ev, Correction.Control.D.scheduler] at hev
    rcases hev with ⟨_, _, _, rfl⟩ | ⟨f, rfl⟩
    · simp [Correction.Control.succ]
    · exact (hub f rfl).elim
  case rvote s' =>
    split_ifs at ha with h; cases ha
    simp only [Correction.Control.Ev] at hev
    obtain ⟨_, b, rfl⟩ := hev
    simp [Correction.Control.succ, Correction.succ, Correction.Control.D.scheduler]
  case rst s' c =>
    split_ifs at ha with h; cases ha
    simp only [Correction.Control.succ, Correction.succ, Correction.Control.D.scheduler]
    split_ifs <;> simp

/-- **The rescale window**: from a state of stage `st`'s window, as long as the lane makes no
P-full arrival on `st`, it stays in the window, moving forward at every event (by exactly one
past the ballot). -/
theorem window (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X) {g i : Nat}
    (hg : g < L.threads) (hw : IsCorr L g) {st : Fin 2} {d0 : Correction.Control.D} {a : Nat}
    (hσ0 : V5.Frame.stateAt (ctl p L) X g i = some (some (.inr ⟨.correction, d0⟩)))
    (ha : win st d0.site = some a) :
    ∀ n, i + n < (X.tr g).length →
      (pre X g (i + n)).countP ((Ob.pF st).f L g) = (pre X g i).countP ((Ob.pF st).f L g) →
      ∃ d : Correction.Control.D, ∃ b,
        V5.Frame.stateAt (ctl p L) X g (i + n) = some (some (.inr ⟨.correction, d⟩)) ∧
        win st d.site = some b ∧ a + n ≤ b ∧ (3 ≤ a → b = a + n) := by
  intro n
  induction n with
  | zero => intro _ _; exact ⟨d0, a, hσ0, ha, by omega, by omega⟩
  | succ n ih =>
    intro hlen hcnt
    rw [show i + (n + 1) = i + n + 1 by omega] at hlen hcnt ⊢
    have hmono := Thread.countP_mono (X := X) (g := g) ((Ob.pF st).f L g)
      (show i + n ≤ i + n + 1 by omega)
    have hmono0 := Thread.countP_mono (X := X) (g := g) ((Ob.pF st).f L g)
      (show i ≤ i + n by omega)
    unfold pre at hcnt
    have hcn : (pre X g (i + n)).countP ((Ob.pF st).f L g) =
        (pre X g i).countP ((Ob.pF st).f L g) := by unfold pre; omega
    obtain ⟨d, b, hσ, hb, hab, hab3⟩ := ih (by omega) hcn
    obtain ⟨e, he⟩ := Thread.get_of_lt (X := X) (show i + n < (X.tr g).length by omega)
    have hub := not_last hX he (show i + n + 1 < (X.tr g).length by omega)
    obtain ⟨t, ins, o, hat, hinv, hc, hf⟩ := fires hp hX he hub hσ
    have hev := Correction.Control.shape hp hat hinv hc hf hub
    obtain ⟨hK, -⟩ := ledger hp hX hg hw (i + n) d (by omega) hσ
    have hsucc := Thread.countP_succ he ((Ob.pF st).f L g)
    by_cases h28 : b = 28
    · exfalso
      subst h28
      have hs := win_28 hb
      obtain ⟨pc, kd⟩ := e
      obtain ⟨s, v, kk⟩ := d
      simp only at hs
      subst hs
      rcases fin2 st with rfl | rfl
      · simp only [Correction.Control.Ev, Correction.Ev, Correction.Control.D.scheduler,
          Correction.arrOff] at hev
        have hf : (Ob.pF 0).f L g ⟨pc, kd⟩ = true := by
          rw [hev]; simp [Ob.f, Mb.loc, Mb.off, Tm.bar, Correction.bl, cta, arrivesOn, sourceArrive]
        rw [hf] at hsucc
        unfold pre at hcn
        simp only [↓reduceIte] at hsucc
        omega
      · simp only [Correction.Control.Ev, Correction.Ev, Correction.Control.D.scheduler,
          Correction.arrOff] at hev
        have hf : (Ob.pF 1).f L g ⟨pc, kd⟩ = true := by
          rw [hev]; simp [Ob.f, Mb.loc, Mb.off, Tm.bar, Correction.bl, cta, arrivesOn, sourceArrive]
        rw [hf] at hsucc
        unfold pre at hcn
        simp only [↓reduceIte] at hsucc
        omega
    · obtain ⟨d', hn⟩ := win_succ hev hub hK hb h28
      obtain ⟨b', hb', hbb, hb3⟩ := win_step hev hub hn hK hb h28
      refine ⟨d', b', ?_, hb', by omega, fun h3 => by
        have := hab3 h3; have := hb3 (by omega); omega⟩
      rw [Thread.step_role (R := roleCtl p L) hσ he]
      change (Correction.Control.succ p L g d e).map _ = _
      rw [hn]; rfl

/-! ## The correction facts -/

section Facts

variable (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
  (ht : V5.Frame.Tracked (ctl p L) X)
include hp hX ht

omit hp hX ht in
theorem role_corr {g : Nat} (hw : IsCorr L g) : Role.ofWarp (Thread.warp L g) = .correction := by
  have h1 := hw.1; have h2 := hw.2
  unfold Iface.warp at h1 h2
  unfold Role.ofWarp Thread.warp
  split_ifs <;> first | rfl | omega

/-- A correction lane's arrival is at a correction state. -/
theorem inrole_arrive {g k : Nat} {e : Event} {mm : Loc} {tx c : Nat} {rel : Bool}
    {sc : MbarScope} (hw : IsCorr L g) (he : At X g k e) (hk : e.kind = .arrive mm tx c rel sc) :
    InRole p L X g k .correction := by
  have hg := V5.Frame.lt_of_get hX he
  have hub : ∀ f, e.kind ≠ .ub f := by intro f h; rw [hk] at h; cases h
  rcases start_or_role hp hX ht he hub with hs | hq
  · exfalso
    rcases TraceStart.start_kind hp hX hg he hub hs with
      ⟨_, _, _, _, _, _, h⟩ | ⟨_, _, h⟩ | ⟨_, h, -⟩ | h | h <;> rw [hk] at h <;> cases h
  · rwa [role_corr hw] at hq

/-- A correction lane's arrival on object `b`: its site and the ledger. -/
theorem arr_info {g k : Nat} {e : Event} {b : Mb} {tx c : Nat} {rel : Bool} {sc : MbarScope}
    (hw : IsCorr L g) (he : At X g k e) (hk : e.kind = .arrive (b.loc L (cta L g)) tx c rel sc) :
    ∃ d : Correction.Control.D, ∃ r, (∀ o, (pre X g k).countP (o.f L g) = cnt d.site r o) ∧
      b.off = Correction.arrOff d.site ∧
      ((∃ k, d.site = .arr k) ∨ d.site = .free ∨ (∃ st k, d.site = .rarr st k) ∨
        d.site = .farr0 ∨ (∃ st, d.site = .farr st) ∨ ∃ st k, d.site = .fdone st k) := by
  have hq := inrole_arrive hp hX ht hw he hk
  obtain ⟨pc, kd⟩ := e
  simp only at hk
  subst hk
  obtain ⟨d, -, hev, -, -, r, hc⟩ := at_role hp hX hq he (by simp)
  obtain ⟨-, -, -, -, hl, hs⟩ := arrive_site hev
  exact ⟨d, r, hc, bl_eq hl.symm, hs⟩

theorem fact_ready_gate {g k : Nat} {e : Event} {st : Fin 2} {tx c : Nat} {rel : Bool}
    {sc : MbarScope} (hring : RingFacts L X) (hg : g < L.threads) (he : At X g k e)
    (hk : e.kind = .arrive ((Mb.ready st).loc L (cta L g)) tx c rel sc) :
    arrs L X g k (.ready st) < polls L X g k (.free st) ∧ arrs L X g k (.ready st) = 0 := by
  have hw : IsCorr L g := (hring.arrive hg he hk).1
  obtain ⟨d, r, hc, hoff, hs⟩ := arr_info hp hX ht hw he hk
  rw [cnt_arrs _ (.rd st) rfl, cnt_polls _ (.fr st) rfl, hc, hc]
  rcases fin2 st with rfl | rfl <;>
  rcases hs with ⟨kk, hs⟩ | hs | ⟨s1, kk, hs⟩ | hs | ⟨s1, hs⟩ | ⟨s1, kk, hs⟩ <;>
    rw [hs] at hoff ⊢ <;>
    (try rcases fin2 s1 with rfl | rfl) <;> (try rcases fin2 kk with rfl | rfl) <;>
    simp [Correction.arrOff, Mb.off] at hoff <;> simp [cnt, vec]

theorem fact_credit_gate {g k : Nat} {e : Event} {st : Fin 2} {tx c : Nat} {rel : Bool}
    {sc : MbarScope} (hring : RingFacts L X) (hg : g < L.threads) (he : At X g k e)
    (hk : e.kind = .arrive ((Mb.credit st).loc L (cta L g)) tx c rel sc) :
    arrs L X g k (.credit st) < bars X g k (statId st (Iface.warp L g - 8)) := by
  have hw : IsCorr L g := (hring.arrive hg he hk).1
  obtain ⟨d, r, hc, hoff, hs⟩ := arr_info hp hX ht hw he hk
  rw [cnt_arrs _ (.cr st) rfl, cnt_bars (.sb st) rfl, hc, hc]
  rcases fin2 st with rfl | rfl <;>
  rcases hs with ⟨kk, hs⟩ | hs | ⟨s1, kk, hs⟩ | hs | ⟨s1, hs⟩ | ⟨s1, kk, hs⟩ <;>
    rw [hs] at hoff ⊢ <;>
    (try rcases fin2 s1 with rfl | rfl) <;> (try rcases fin2 kk with rfl | rfl) <;>
    simp [Correction.arrOff, Mb.off] at hoff <;> simp [cnt, vec]

/-- A correction lane's CTA-barrier event on its statistics barrier is at a correction state. -/
theorem inrole_bar {g k pc id : Nat} {cnt' : Option Nat} {md : BarMode} (hw : IsCorr L g)
    (he : At X g k ⟨pc, .bar id cnt' md⟩) (hid : id ≠ barStart) :
    InRole p L X g k .correction := by
  have hg := V5.Frame.lt_of_get hX he
  rcases start_or_role hp hX ht he (by simp) with hs | hq
  · exfalso
    rcases TraceStart.start_kind hp hX hg he (by simp) hs with
      ⟨_, _, _, _, _, _, h⟩ | ⟨_, _, h⟩ | ⟨_, h, -⟩ | h | h <;> simp at h
    exact hid h.1
  · rwa [role_corr hw] at hq

theorem fact_p_route {g k : Nat} {e : Event} {st : Fin 2} {tx c : Nat} {rel : Bool}
    {sc : MbarScope} (_hg : g < L.threads) (hw : IsCorr L g) (he : At X g k e)
    (hk : e.kind = .arrive ((Mb.pFull st).loc L (cta L g)) tx c rel sc)
    (h1 : 1 ≤ arrs L X g k (.pFull st)) :
    (∃ j < k, ∃ pc, At X g j ⟨pc, .bar (statId st.val (Iface.warp L g - 8)) (some 64) .sync⟩ ∧
        bars X g j (statId st.val (Iface.warp L g - 8)) = arrs L X g k (.pFull st)) ∨
      ∃ j < k, ∃ pc par acq sc', At X g j ⟨pc, .wait ((Mb.oFull st).loc L (cta L g)) par true
        acq sc'⟩ := by
  obtain ⟨d, r, hc, hoff, hs⟩ := arr_info hp hX ht hw he hk
  have ha := cnt_arrs (L := L) (g := g) (X := X) (k := k) (.pFull st) (.pF st) rfl
  have hb := cnt_bars (L := L) (g := g) (X := X) (k := k)
    (id := statId st.val (Iface.warp L g - 8)) (.sb st) rfl
  have hpo := cnt_polls (L := L) (g := g) (X := X) (k := k) (.oFull st) (.oF st) rfl
  rw [hc] at ha hb hpo
  -- the site: an arrival on `pFull st` after the first
  have key : arrs L X g k (.pFull st) < bars X g k (statId st.val (Iface.warp L g - 8)) ∨
      0 < polls L X g k (.oFull st) := by
    rw [ha, hb, hpo]
    rw [ha] at h1
    rcases fin2 st with rfl | rfl <;>
    rcases hs with ⟨kk, hs⟩ | hs | ⟨s1, kk, hs⟩ | hs | ⟨s1, hs⟩ | ⟨s1, kk, hs⟩ <;>
      rw [hs] at hoff h1 ⊢ <;>
      (try rcases fin2 s1 with rfl | rfl) <;> (try rcases fin2 kk with rfl | rfl) <;>
      simp [Correction.arrOff, Mb.off] at hoff <;> simp [cnt, vec] at h1 ⊢
  rcases key with hlt | hpos
  · left
    obtain ⟨j, hj, hcj, ej, hej, hfj⟩ := nth_event (X := X)
      (Execution.isBarId (statId st.val (Iface.warp L g - 8))) hlt
    obtain ⟨pcj, kj⟩ := ej
    have hb' : ∃ c' md', kj = .bar (statId st.val (Iface.warp L g - 8)) c' md' := by
      cases kj <;> simp [Execution.isBarId] at hfj
      exact ⟨_, _, by rw [hfj]⟩
    obtain ⟨c', md', rfl⟩ := hb'
    have hqj := inrole_bar hp hX ht hw hej (by unfold barStart statId; omega)
    obtain ⟨-, ⟨h2, -⟩ | ⟨kk, h2, rfl, rfl⟩⟩ := bar_info hp hX hqj hej
    · unfold statId at h2; omega
    · exact ⟨j, hj, pcj, hej, hcj⟩
  · right
    obtain ⟨j, hj, -, ej, hej, hfj⟩ := nth_event (X := X) (n := 0)
      (okPoll ((Mb.oFull st).loc L (cta L g))) hpos
    obtain ⟨pcj, kj⟩ := ej
    cases kj <;> simp only [okPoll, sourceWaitSuccess, reduceCtorEq] at hfj
    rename_i m' par ok acq sc'
    cases ok
    · cases hfj
    · simp only [decide_eq_true_eq] at hfj
      subst hfj
      exact ⟨j, hj, pcj, par, acq, sc', hej⟩

end Facts

end RowFacts

section TmemFacts

variable {p : Params} {L : Launch} {m : Mem0} {X : Execution}

section Tc

variable (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
  (ht : V5.Frame.Tracked (ctl p L) X)
include hp hX ht

/-- A correction lane's Tensor Memory access is at a correction state. -/
theorem inrole_tc {g k pc : Nat} {tk : TcKind} (hw : IsCorr L g)
    (he : At X g k ⟨pc, .tc tk⟩) : InRole p L X g k .correction := by
  have hg := V5.Frame.lt_of_get hX he
  rcases start_or_role hp hX ht he (by simp) with hs | hq
  · exfalso
    rcases TraceStart.start_kind hp hX hg he (by simp) hs with
      ⟨_, _, _, _, _, _, h⟩ | ⟨_, _, h⟩ | ⟨_, h, -⟩ | h | h <;> simp at h
  · rwa [role_corr hw] at hq

omit ht in
/-- **A Tensor Memory load of a correction lane**: a rescale load or a final load. -/
theorem tld_info {g k pc a : Nat} {vals : List Value} {sh : TcShape}
    (hq : InRole p L X g k .correction) (he : At X g k ⟨pc, .tc (.ld a vals sh)⟩) :
    ∃ d : Correction.Control.D,
      V5.Frame.stateAt (ctl p L) X g k = some (some (.inr ⟨.correction, d⟩)) ∧
      Ledger L X g d k ∧ sh = .s32x32b ∧
      ((∃ st c, d.site = .rld st c ∧ a = rldAddr g st c ∧ vals.length = 16) ∨
        (∃ st j, d.site = .fld st j ∧ a = fldAddr g st j ∧ vals.length = 8)) := by
  obtain ⟨d, hσ, hev, hw, hL⟩ := at_role hp hX hq he (by simp)
  obtain ⟨t, ins, o, hat, hinv, hc, hf⟩ := fires hp hX he (by simp) hσ
  refine ⟨d, hσ, hL, ?_⟩
  rcases ldst_site (.inl hev) with ⟨st, c, hs⟩ | ⟨st, c, hs⟩ | ⟨st, c, hs⟩ | ⟨st, j, hs⟩
  · obtain ⟨vals', hl, hk⟩ := TraceCorrSite.ev_rld hp hat hinv hc hf (by simp) hs
    simp only [Kind.tc.injEq, TcKind.ld.injEq] at hk
    obtain ⟨rfl, rfl, rfl⟩ := hk
    exact ⟨rfl, .inl ⟨st, c, hs, rfl, hl⟩⟩
  · have := ev_rldw hat hc hf hs (hL.1 st c hs)
    cases this
  · simp only [Correction.Control.Ev, Correction.Ev, Correction.Control.D.scheduler, hs] at hev
    rcases hev with ⟨_, _, _, h⟩ | ⟨_, h⟩ <;> cases h
  · obtain ⟨vals', hl, hk⟩ := TraceCorrSite.ev_fld hp hat hc hf (by simp) hs
    simp only [Kind.tc.injEq, TcKind.ld.injEq] at hk
    obtain ⟨rfl, rfl, rfl⟩ := hk
    exact ⟨rfl, .inr ⟨st, j, hs, rfl, hl⟩⟩

omit ht in
/-- **A Tensor Memory store of a correction lane** is a rescale store. -/
theorem tst_info {g k pc a : Nat} {vals : List Value} {sh : TcShape}
    (hq : InRole p L X g k .correction) (he : At X g k ⟨pc, .tc (.st a vals sh)⟩) :
    ∃ d : Correction.Control.D,
      V5.Frame.stateAt (ctl p L) X g k = some (some (.inr ⟨.correction, d⟩)) ∧
      Ledger L X g d k ∧ sh = .s32x32b ∧
      ∃ st c, d.site = .rst st c ∧ a = rldAddr g st c ∧ vals.length = 16 := by
  obtain ⟨d, hσ, hev, hw, hL⟩ := at_role hp hX hq he (by simp)
  obtain ⟨t, ins, o, hat, hinv, hc, hf⟩ := fires hp hX he (by simp) hσ
  refine ⟨d, hσ, hL, ?_⟩
  rcases ldst_site (.inr hev) with ⟨st, c, hs⟩ | ⟨st, c, hs⟩ | ⟨st, c, hs⟩ | ⟨st, j, hs⟩
  · simp only [Correction.Control.Ev, Correction.Ev, Correction.Control.D.scheduler, hs] at hev
    rcases hev with ⟨_, _, _, h⟩ | ⟨_, h⟩ <;> cases h
  · have := ev_rldw hat hc hf hs (hL.1 st c hs)
    cases this
  · obtain ⟨vals', -, hl, hk⟩ := TraceCorrSite.ev_rst hp hat hc hf (by simp) hs
    simp only [Kind.tc.injEq, TcKind.st.injEq] at hk
    obtain ⟨rfl, rfl, rfl⟩ := hk
    exact ⟨rfl, st, c, hs, rfl, hl⟩
  · simp only [Correction.Control.Ev, Correction.Ev, Correction.Control.D.scheduler, hs] at hev
    rcases hev with ⟨_, _, _, h⟩ | ⟨_, h⟩ <;> cases h

omit hp hX ht in
theorem pArr_eq {g i : Nat} (st : Fin 2) :
    Tm.pArr L X g st.val i = (pre X g i).countP ((Ob.pF st).f L g) := rfl

omit hp ht in
/-- The event after an index has a non-UB event after it. -/
theorem next_nonub {g i f : Nat} (hf : Tm.NonTcAfter X g i f) :
    ∃ e1, X.get (g, i + 1) = some e1 ∧ ∀ x, e1.kind ≠ .ub x := by
  obtain ⟨hif, ev, hev, -, hnub⟩ := hf
  have hlen : f < (X.tr g).length := (List.getElem?_eq_some_iff.mp hev).1
  by_cases h : f = i + 1
  · subst h; exact ⟨ev, hev, hnub⟩
  · obtain ⟨e1, he1⟩ := Thread.get_of_lt (X := X) (g := g) (show i + 1 < (X.tr g).length by omega)
    exact ⟨e1, he1, not_last hX he1 (by omega)⟩

omit ht in
/-- **The wait after a Tensor Memory load**: a later event that is neither a `tcgen05`
operation nor undefined behaviour makes the load's next event a `wait::ld`. -/
theorem ld_wait {g i pc a : Nat} {vals : List Value} {sh : TcShape}
    (hq : InRole p L X g i .correction) (he : At X g i ⟨pc, .tc (.ld a vals sh)⟩) :
    ∀ f, Tm.NonTcAfter X g i f → ∃ pc', X.get (g, i + 1) = some ⟨pc', .tc .waitLd⟩ := by
  intro f hf
  obtain ⟨e1, he1, hub1⟩ := next_nonub hX hf
  obtain ⟨d, hσ, ⟨hK, -⟩, -, hcase⟩ := tld_info hp hX hq he
  have hstep := Thread.step_role (R := roleCtl p L) hσ he
  obtain ⟨pc1, k1⟩ := e1
  refine ⟨pc1, ?_⟩
  rw [he1]
  rcases hcase with ⟨st, c, hs, -, -⟩ | ⟨st, j, hs, -, -⟩
  · obtain ⟨s, v, kk⟩ := d
    simp only at hs
    subst hs
    have hσ1 : V5.Frame.stateAt (ctl p L) X g (i + 1) =
        some (some (.inr ⟨.correction, ⟨.rldw st c, v, 1⟩⟩)) := by
      rw [hstep]; rfl
    obtain ⟨t, ins, o, hat, -, hc, hf'⟩ := fires hp hX he1 hub1 hσ1
    have := ev_rldw hat hc hf' rfl rfl
    simp only at this
    rw [this]
  · obtain ⟨s, v, kk⟩ := d
    simp only at hs
    subst hs
    have hσ1 : V5.Frame.stateAt (ctl p L) X g (i + 1) =
        some (some (.inr ⟨.correction, ⟨.fwl st j, v, 0⟩⟩)) := by
      rw [hstep]; rfl
    obtain ⟨t, ins, o, hat, hinv, hc, hf'⟩ := fires hp hX he1 hub1 hσ1
    have hev := Correction.Control.shape hp hat hinv hc hf' hub1
    simp only [Correction.Control.Ev, Correction.Ev, Correction.Control.D.scheduler] at hev
    rw [hev]

theorem fact_ld_round {h i a : Nat} {vals : List Value} (_hh : h < L.threads)
    (h8 : 8 ≤ Iface.warp L h) (h12 : Iface.warp L h < 12) (hl : X.TLd (h, i) a vals .s32x32b) :
    ∃ st < 2, (∀ j < vals.length, Tm.InO st (tcDataCell32 L h a j)) ∧
      (∀ e, Tm.NonTcAfter X h i e → ∃ pc, X.get (h, i + 1) = some ⟨pc, .tc .waitLd⟩) ∧
      1 ≤ Tm.pArr L X h st i := by
  obtain ⟨pc, he⟩ := hl
  have hq := inrole_tc hp hX ht ⟨h8, h12⟩ he
  obtain ⟨d, hσ, ⟨hK, r, hc⟩, -, hcase⟩ := tld_info hp hX hq he
  rcases hcase with ⟨st, c, hs, rfl, hlen⟩ | ⟨st, j, hs, rfl, hlen⟩
  · refine ⟨st.val, st.isLt, fun j hj => ?_, ld_wait hp hX hq he, ?_⟩
    · rw [TraceCorrSite.cell_rld hp]; unfold Tm.InO; simp only; omega
    · rw [pArr_eq, hc, hs]; rcases fin2 st with rfl | rfl <;> simp [cnt, vec]
  · refine ⟨st.val, st.isLt, fun i hi => ?_, ld_wait hp hX hq he, ?_⟩
    · rw [TraceCorrSite.cell_fld hp]; unfold Tm.InO; simp only; omega
    · rw [pArr_eq, hc, hs]; rcases fin2 st with rfl | rfl <;> simp [cnt, vec]

omit hp hX ht in
/-- The events of the window past the ballot are `tcgen05` operations; the store wait's is a
`wait::st`. -/
theorem win_tc {g : Nat} {st : Fin 2} {d : Correction.Control.D} {e : Event} {b : Nat}
    (hev : Correction.Control.Ev p L g d e) (hub : ∀ f, e.kind ≠ .ub f)
    (hb : win st d.site = some b) (h3 : 3 ≤ b) (h27 : b ≤ 27) :
    (∃ tk, e.kind = .tc tk) ∧ (b = 27 → e.kind = .tc .waitSt) := by
  obtain ⟨s, v, kk⟩ := d
  obtain ⟨pc, kd⟩ := e
  simp only at hub ⊢
  cases s <;> simp only [win] at hb <;> (try split_ifs at hb) <;>
    simp only [Option.some.injEq, reduceCtorEq] at hb <;> (try omega) <;>
    simp only [Correction.Control.Ev, Correction.Ev, Correction.Control.D.scheduler] at hev
  all_goals first
    | (rcases hev with h | ⟨_, _, _, h⟩ | ⟨f, h⟩ <;> first | exact (hub _ h).elim |
        (subst h; exact ⟨⟨_, rfl⟩, by omega⟩))
    | (rcases hev with ⟨_, _, _, h⟩ | ⟨f, h⟩ <;> first | exact (hub _ h).elim |
        (subst h; exact ⟨⟨_, rfl⟩, by omega⟩))
    | (rcases hev with h | ⟨f, h⟩ <;> first | exact (hub _ h).elim |
        (subst h; exact ⟨⟨_, rfl⟩, fun _ => rfl⟩))

omit ht in
/-- **The store wait of a rescale store**: after a rescale store, a later event that is neither
a `tcgen05` operation nor undefined behaviour follows the stage's `wait::st`, made before the
stage's next P-full arrival. -/
theorem st_wait {g k pc a : Nat} {vals : List Value} {sh : TcShape}
    (hq : InRole p L X g k .correction) (he : At X g k ⟨pc, .tc (.st a vals sh)⟩) :
    ∃ st : Fin 2, (∀ j < vals.length, Tm.InO st.val (tcDataCell32 L g a j)) ∧
      1 ≤ Tm.pArr L X g st.val k ∧
      ∀ f, Tm.NonTcAfter X g k f → ∃ w pc', k < w ∧ w < f ∧
        At X g w ⟨pc', .tc .waitSt⟩ ∧ Tm.pArr L X g st.val w = Tm.pArr L X g st.val k := by
  have hg := V5.Frame.lt_of_get hX he
  have hw := isCorr_of hq.1
  obtain ⟨d, hσ, ⟨hK, r, hc⟩, -, st, c, hs, rfl, hlen⟩ := tst_info hp hX hq he
  refine ⟨st, fun j hj => ?_, ?_, fun f hf => ?_⟩
  · rw [TraceCorrSite.cell_rld hp]; unfold Tm.InO; simp only; omega
  · rw [pArr_eq, hc, hs]; rcases fin2 st with rfl | rfl <;> simp [cnt, vec]
  obtain ⟨hkf, ev, hevf, hntc, hnub⟩ := hf
  have hflen : f < (X.tr g).length := (List.getElem?_eq_some_iff.mp hevf).1
  have hwin : win st d.site = some (5 + 3 * c.val) := by rw [hs]; simp [win]
  have hc7 := c.isLt
  -- the lane walks the window from the store
  have reach : ∀ n, n ≤ 23 - 3 * c.val → k + n ≤ f →
      (pre X g (k + n)).countP ((Ob.pF st).f L g) = (pre X g k).countP ((Ob.pF st).f L g) ∧
      ∃ d' : Correction.Control.D,
        V5.Frame.stateAt (ctl p L) X g (k + n) = some (some (.inr ⟨.correction, d'⟩)) ∧
        win st d'.site = some (5 + 3 * c.val + n) := by
    intro n
    induction n with
    | zero => intro _ _; exact ⟨rfl, d, hσ, hwin⟩
    | succ n ih =>
      intro hn hkn
      obtain ⟨hcn, d', hσ', hb'⟩ := ih (by omega) (by omega)
      obtain ⟨e', he'⟩ := Thread.get_of_lt (X := X) (g := g)
        (show k + n < (X.tr g).length by omega)
      have hub' := not_last hX he' (show k + n + 1 < (X.tr g).length by omega)
      obtain ⟨t, ins, o, hat, hinv, hc', hf'⟩ := fires hp hX he' hub' hσ'
      have hev' := Correction.Control.shape hp hat hinv hc' hf' hub'
      obtain ⟨⟨tk, htk⟩, -⟩ := win_tc hev' hub' hb' (by omega) (by omega)
      have hcnt : (pre X g (k + (n + 1))).countP ((Ob.pF st).f L g) =
          (pre X g k).countP ((Ob.pF st).f L g) := by
        have h1 := Thread.countP_succ he' ((Ob.pF st).f L g)
        have h2 : (Ob.pF st).f L g e' = false := by
          obtain ⟨pc', kd'⟩ := e'; simp only at htk; subst htk; simp [Ob.f, arrivesOn, sourceArrive]
        rw [h2] at h1
        unfold pre at hcn ⊢
        rw [show k + (n + 1) = k + n + 1 by omega, h1]
        simpa using hcn
      refine ⟨hcnt, ?_⟩
      obtain ⟨d'', b, hσ'', hb'', -, hbe⟩ :=
        window hp hX hg hw hσ hwin (n + 1) (by omega) hcnt
      exact ⟨d'', hσ'', by rw [hb'', hbe (by omega)]⟩
  -- the lane reaches the store wait before `f`
  have hfar : k + (23 - 3 * c.val) ≤ f := by
    by_contra hlt
    obtain ⟨-, d', hσ', hb'⟩ := reach (f - k) (by omega) (by omega)
    rw [show k + (f - k) = f by omega] at hσ'
    obtain ⟨t, ins, o, hat, hinv, hc', hf'⟩ := fires hp hX hevf hnub hσ'
    have hev' := Correction.Control.shape hp hat hinv hc' hf' hnub
    obtain ⟨⟨tk, htk⟩, -⟩ := win_tc hev' hnub hb' (by omega) (by omega)
    exact hntc tk htk
  obtain ⟨hcn, d', hσ', hb'⟩ := reach (22 - 3 * c.val) (by omega) (by omega)
  obtain ⟨e', he'⟩ := Thread.get_of_lt (X := X) (g := g)
    (show k + (22 - 3 * c.val) < (X.tr g).length by omega)
  have hub' := not_last hX he' (show k + (22 - 3 * c.val) + 1 < (X.tr g).length by omega)
  obtain ⟨t, ins, o, hat, hinv, hc', hf'⟩ := fires hp hX he' hub' hσ'
  have hev' := Correction.Control.shape hp hat hinv hc' hf' hub'
  obtain ⟨-, hws⟩ := win_tc hev' hub' hb' (by omega) (by omega)
  have hws' := hws (by omega)
  obtain ⟨pc', kd'⟩ := e'
  simp only at hws'
  subst hws'
  refine ⟨k + (22 - 3 * c.val), pc', by omega, by omega, he', ?_⟩
  rw [pArr_eq, pArr_eq, hcn]

omit ht in
/-- A rescale store's window position. -/
theorem st_win {g i pc a : Nat} {vals : List Value} {sh : TcShape}
    (hq : InRole p L X g i .correction) (he : At X g i ⟨pc, .tc (.st a vals sh)⟩) :
    ∃ d : Correction.Control.D, ∃ st : Fin 2, ∃ c : Fin 8,
      V5.Frame.stateAt (ctl p L) X g i = some (some (.inr ⟨.correction, d⟩)) ∧
      win st d.site = some (5 + 3 * c.val) ∧ a = rldAddr g st c ∧ vals.length = 16 := by
  obtain ⟨d, hσ, -, -, st, c, hs, rfl, hlen⟩ := tst_info hp hX hq he
  exact ⟨d, st, c, hσ, by rw [hs]; simp [win], rfl, hlen⟩

theorem fact_st_one {h i i' a a' j j' st : Nat} {vals vals' : List Value} (_hh : h < L.threads)
    (h8 : 8 ≤ Iface.warp L h) (h12 : Iface.warp L h < 12) (hs : X.TSt (h, i) a vals .s32x32b)
    (hs' : X.TSt (h, i') a' vals' .s32x32b) (hj : j < vals.length) (hj' : j' < vals'.length)
    (hcell : tcDataCell32 L h a j = tcDataCell32 L h a' j')
    (_hO : Tm.InO st (tcDataCell32 L h a j)) (hp' : Tm.pArr L X h st i = Tm.pArr L X h st i') :
    i = i' := by
  have hw : IsCorr L h := ⟨h8, h12⟩
  have hg := _hh
  obtain ⟨pc, he⟩ := hs
  obtain ⟨pc', he'⟩ := hs'
  obtain ⟨d, s1, c1, hσ, hw1, rfl, hl⟩ := st_win hp hX (inrole_tc hp hX ht hw he) he
  obtain ⟨d', s2, c2, hσ', hw2, rfl, hl'⟩ := st_win hp hX (inrole_tc hp hX ht hw he') he'
  rw [TraceCorrSite.cell_rld hp, TraceCorrSite.cell_rld hp] at hcell
  simp only [TcMma.Cell.mk.injEq, true_and] at hcell
  have hs12 : s1 = s2 := by have := s1.isLt; have := s2.isLt; ext; omega
  subst hs12
  have hc12 : c1 = c2 := by ext; omega
  subst hc12
  unfold Tm.InO at _hO
  rw [TraceCorrSite.cell_rld hp] at _hO
  simp only at _hO
  have hst : st = s1.val := by omega
  subst hst
  rw [pArr_eq, pArr_eq] at hp'
  have hlen : i < (X.tr h).length := (List.getElem?_eq_some_iff.mp he).1
  have hlen' : i' < (X.tr h).length := (List.getElem?_eq_some_iff.mp he').1
  rcases lt_trichotomy i i' with hlt | heq | hlt
  · obtain ⟨d'', b, hσ'', hb'', -, hbe⟩ :=
      window hp hX hg hw hσ hw1 (i' - i) (by omega) (by rw [show i + (i' - i) = i' by omega]; omega)
    rw [show i + (i' - i) = i' by omega, hσ'] at hσ''
    cases hσ''
    rw [hw2] at hb''
    cases hb''
    have := hbe (by omega)
    omega
  · exact heq
  · obtain ⟨d'', b, hσ'', hb'', -, hbe⟩ :=
      window hp hX hg hw hσ' hw2 (i - i') (by omega)
        (by rw [show i' + (i - i') = i by omega]; omega)
    rw [show i' + (i - i') = i by omega, hσ] at hσ''
    cases hσ''
    rw [hw1] at hb''
    cases hb''
    have := hbe (by omega)
    omega

theorem fact_ld_st {h i i' a a' j j' st : Nat} {vals vals' : List Value} (hh : h < L.threads)
    (h8 : 8 ≤ Iface.warp L h) (h12 : Iface.warp L h < 12) (hl : X.TLd (h, i) a vals .s32x32b)
    (hs' : X.TSt (h, i') a' vals' .s32x32b) (hj : j < vals.length) (hj' : j' < vals'.length)
    (hcell : tcDataCell32 L h a j = tcDataCell32 L h a' j')
    (hO : Tm.InO st (tcDataCell32 L h a j)) (hp' : Tm.pArr L X h st i = Tm.pArr L X h st i') :
    i < i' := by
  have hw : IsCorr L h := ⟨h8, h12⟩
  obtain ⟨pc, he⟩ := hl
  obtain ⟨pc', he'⟩ := hs'
  have hq := inrole_tc hp hX ht hw he
  obtain ⟨d', s2, c2, hσ', hw2, rfl, hl'⟩ := st_win hp hX (inrole_tc hp hX ht hw he') he'
  obtain ⟨d, hσ, -, -, hcase⟩ := tld_info hp hX hq he
  rw [TraceCorrSite.cell_rld hp] at hcell
  have hlen : i < (X.tr h).length := (List.getElem?_eq_some_iff.mp he).1
  rcases Nat.lt_or_ge i i' with hlt | hge
  · exact hlt
  exfalso
  have hne : i ≠ i' := by
    rintro rfl; rw [he] at he'; cases he'
  -- the stage of the cell
  have hst : st = s2.val := by
    unfold Tm.InO at hO; rw [hcell] at hO; simp only at hO; have := s2.isLt; omega
  subst hst
  rw [pArr_eq, pArr_eq] at hp'
  obtain ⟨d'', b, hσ'', hb'', -, hbe⟩ :=
    window hp hX hh hw hσ' hw2 (i - i') (by omega) (by rw [show i' + (i - i') = i by omega]; omega)
  rw [show i' + (i - i') = i by omega, hσ] at hσ''
  cases hσ''
  have hb := hbe (by omega)
  rcases hcase with ⟨s1, c1, hs, rfl, hl⟩ | ⟨s1, j1, hs, rfl, hl⟩
  · rw [TraceCorrSite.cell_rld hp] at hcell
    simp only [TcMma.Cell.mk.injEq, true_and] at hcell
    rw [hs] at hb''
    simp only [win] at hb''
    split_ifs at hb'' with h1
    simp only [Option.some.injEq] at hb''
    subst h1
    have : c1 = c2 := by ext; omega
    subst this
    omega
  · rw [hs] at hb''
    simp [win] at hb''

/-- **The correction facts**, given the fields that need the shared-memory and LSE sites. -/
theorem corrFacts_of (hring : RingFacts L X)
    (hstat : ∀ {g k e} {a : Acc} {bs : List (Option Byte)}, g < L.threads → IsCorr L g →
      At X g k e → e.kind = .rd a bs → a.loc.space = .shared →
      Sh.Contains L (cta L g) .stats a.loc)
    (hstage : ∀ {g k e} {a : Acc} {bs : List Byte}, g < L.threads → IsCorr L g → At X g k e →
      e.kind = .wr a bs → a.loc.space = .shared →
      ∃ st : Fin 2, Sh.Contains L (cta L g) (.staging st) a.loc ∧
        arrs L X g k (.ready st) < polls L X g k (.free st) ∧ polls L X g k (.oFull st) = 1)
    (hlse : ∀ {g k e} {a : Acc} {bs : List Byte}, g < L.threads → IsCorr L g → At X g k e →
      e.kind = .wr a bs → a.loc.space = .global → a.size = 4)
    (hend : ∀ {g h i j pc cnt md e}, g < L.threads → h < L.threads → IsCorr L g → IsMma L h →
      cta L g = cta L h → At X g i ⟨pc, .bar barTmem cnt md⟩ → bars X g i barTmem = 1 →
      At X h j e → isMmaEv e = true → 1 ≤ polls L X g i (.oFull 0))
    (hsnf : ∀ {y k e h i pc cnt md} {st : Fin 2} {tx c : Nat} {rel : Bool}
      {sc : MbarScope}, y < L.threads → IsCorr L y → At X y k e →
      e.kind = .arrive ((Mb.pFull st).loc L (cta L y)) tx c rel sc →
      (∀ j < k, ∀ pc' par acq sc', ¬ At X y j ⟨pc', .wait ((Mb.oFull st).loc L (cta L y)) par true
        acq sc'⟩) →
      h < L.threads → IsSoft L h → cta L h = cta L y →
      Iface.warp L h = Iface.warp L y - 8 + 4 * st.val →
      At X h i ⟨pc, .bar (statId st.val (Iface.warp L y - 8)) cnt md⟩ →
      bars X h i (statId st.val (Iface.warp L y - 8)) = arrs L X y k (.pFull st) →
      polls L X h i (.sFull st) ≠ bars X h i (statId st.val (Iface.warp L y - 8)))
    (hof : ∀ {y k e g i f h} {sp : TcCommit.Spec} {st : Fin 2} {tx c : Nat} {rel : Bool}
      {sc : MbarScope}, y < L.threads → IsCorr L y → At X y k e →
      e.kind = .arrive ((Mb.pFull st).loc L (cta L y)) tx c rel sc → g < L.threads →
      cta L g = cta L y → At X g i f → f.kind = .tc (.commit sp) →
      sp.mbar = (Mb.oFull st).loc L (cta L g) → h < L.threads → cta L h = cta L y → IsMma L h →
      arrs L X y k (.pFull st) ≤ polls L X h (X.tr h).length (.pFull st))
    (hsrr : ∀ {y j pc a bs} {st : Fin 2} {n : Nat}, y < L.threads → IsCorr L y →
      At X y j ⟨pc, .rd a bs⟩ → a.loc = statLoc L (cta L y) st (row L y) n →
      bars X y j (statId st (Iface.warp L y - 8)) = arrs L X y j (.credit st) + 1)
    (hff : ∀ {h i pc a bs kr evr} {st : Fin 2}, h < L.threads → IsCorr L h →
      At X h i ⟨pc, .wr a bs⟩ → FstAt L h st a → At X h kr evr →
      arrivesOn ((Mb.ready st).loc L (cta L h)) evr = true →
      ∃ kf, i < kf ∧ kf < kr ∧ X.IsProxyFence (h, kf) (.async (some (.shared .cta))) none)
    (hfa : ∀ {h i ev} {st : Fin 2}, h < L.threads → IsCorr L h → At X h i ev →
      arrivesOn ((Mb.ready st).loc L (cta L h)) ev = true → ∀ d < 128, ∃ j < i, ∃ pc a bs,
        At X h j ⟨pc, .wr a bs⟩ ∧ a.loc = stageLoc L (cta L h) st.val (row L h) d 0 ∧ a.size = 4)
    (hoa : ∀ {h i a st} {vals : List Value}, h < L.threads →
      8 ≤ Iface.warp L h → Iface.warp L h < 12 →
      (X.TLd (h, i) a vals .s32x32b ∨ X.TSt (h, i) a vals .s32x32b) →
      (∀ j < vals.length, Tm.InO st (tcDataCell32 L h a j)) →
      (∃ j < i, ∃ pc, At X h j ⟨pc, .bar (statId st (Iface.warp L h - 8)) (some 64) .sync⟩ ∧
        bars X h j (statId st (Iface.warp L h - 8)) = Tm.pArr L X h st i ∧
        ∀ {g e pc' cnt md}, g < L.threads → cta L g = cta L h →
          Iface.warp L g = Iface.warp L h - 8 + 4 * st →
          At X g e ⟨pc', .bar (statId st (Iface.warp L h - 8)) cnt md⟩ →
          bars X g e (statId st (Iface.warp L h - 8)) = Tm.pArr L X h st i →
          Tm.sPolls L X g st e = Tm.pArr L X h st i + 1) ∨
      ∃ j < i, ∃ pc par acq sc, At X h j ⟨pc, .wait (Tm.oFull L (cta L h) st) par true acq sc⟩) :
    CorrFacts L X where
  st {g k a vals} _ hw hs := by
    obtain ⟨pc, he⟩ := hs
    obtain ⟨st, hc, -, hf⟩ := st_wait hp hX (inrole_tc hp hX ht hw he) he
    exact ⟨st.val, st.isLt, hc, fun f hf' => by
      obtain ⟨w, pc', h1, h2, h3, -⟩ := hf f hf'; exact ⟨w, pc', h1, h2, h3⟩⟩
  ready_gate hg he hk := (fact_ready_gate hp hX ht hring hg he hk).1
  credit_gate hg he hk := fact_credit_gate hp hX ht hring hg he hk
  stat_rd := hstat
  stage_wr := hstage
  lse_wr := hlse
  ld_round hh h8 h12 hl := fact_ld_round hp hX ht hh h8 h12 hl
  st_round {h i a vals} _ h8 h12 hs := by
    obtain ⟨pc, he⟩ := hs
    obtain ⟨st, hc, h1, hf⟩ := st_wait hp hX (inrole_tc hp hX ht ⟨h8, h12⟩ he) he
    exact ⟨st.val, st.isLt, hc, h1, fun f hf' => hf f hf'⟩
  ld_st hh h8 h12 hl hs hj hj' hc hO hpa := fact_ld_st hp hX ht hh h8 h12 hl hs hj hj' hc hO hpa
  st_one hh h8 h12 hs hs' hj hj' hc hO hpa :=
    fact_st_one hp hX ht hh h8 h12 hs hs' hj hj' hc hO hpa
  ready_once hg he hk := (fact_ready_gate hp hX ht hring hg he hk).2
  p_route hg hw he hk h1 := fact_p_route hp hX ht hg hw he hk h1
  corr_end := hend
  sync_not_final := hsnf
  o_final := hof
  stat_rd_round := hsrr
  fst_fence := hff
  fst_all := hfa
  o_access := hoa

/-- **The correction role's rows.** -/
theorem rows : RoleRows L X (fun g k => InRole p L X g k .correction) :=
  rows_of hp hX ht fun _ hq he => by
    rcases he with he | he
    · exact (tld_info hp hX hq he).choose_spec.2.2.1
    · exact (tst_info hp hX hq he).choose_spec.2.2.1

end Tc

end TmemFacts

section MemFacts

variable {p : Params} {L : Launch} {m : Mem0} {X : Execution}

/-- The reads of the correction role. -/
theorem rd_site {g pc : Nat} {d : Correction.Control.D} {a : Acc} {bs : List (Option Byte)}
    (hev : Correction.Control.Ev p L g d ⟨pc, .rd a bs⟩) :
    ((∃ k, d.site = .word k) ∨ d.site = .q0 ∨ d.site = .q1 ∨ d.site = .uk) ∨
      ∃ st : Fin 2, d.site = .rscale st ∨ d.site = .fsum st ∨ d.site = .fmax st := by
  obtain ⟨s, v, kk⟩ := d
  cases s <;>
    simp only [Correction.Control.Ev, Correction.Ev, Correction.Control.D.scheduler,
      Correction.rdOrUb] at hev <;>
    simp_all

/-- The writes of the correction role. -/
theorem wr_site {g pc : Nat} {d : Correction.Control.D} {a : Acc} {bs : List Byte}
    (hev : Correction.Control.Ev p L g d ⟨pc, .wr a bs⟩) :
    (∃ st j h, d.site = .fst st j h) ∨ ∃ h, d.site = .lse h := by
  obtain ⟨s, v, kk⟩ := d
  cases s <;>
    simp only [Correction.Control.Ev, Correction.Ev, Correction.Control.D.scheduler,
      Correction.rdOrUb] at hev <;>
    simp_all

variable (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
  (ht : V5.Frame.Tracked (ctl p L) X)
include hp hX ht

/-- A correction lane's memory access is at a correction state. -/
theorem inrole_mem {g k pc : Nat} {kd : Kind} (hw : IsCorr L g) (he : At X g k ⟨pc, kd⟩)
    (hk : (∃ a bs, kd = .rd a bs) ∨ ∃ a bs, kd = .wr a bs) : InRole p L X g k .correction := by
  have hg := V5.Frame.lt_of_get hX he
  have hub : ∀ f, kd ≠ .ub f := by
    rintro f rfl; rcases hk with ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> cases h
  rcases start_or_role hp hX ht he hub with hs | hq
  · exfalso
    rcases TraceStart.start_kind hp hX hg he hub hs with
      ⟨_, _, _, _, _, _, h⟩ | ⟨_, _, h⟩ | ⟨_, h, -⟩ | h | h <;> simp only at h <;> subst h <;>
      rcases hk with ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> cases h
  · rwa [role_corr hw] at hq

/-- An access's state, shape and site machine data, for the site lemmas. -/
theorem mem_fires {g k pc : Nat} {kd : Kind} (hw : IsCorr L g) (he : At X g k ⟨pc, kd⟩)
    (hk : (∃ a bs, kd = .rd a bs) ∨ ∃ a bs, kd = .wr a bs) :
    ∃ d : Correction.Control.D, ∃ t ins o,
      V5.Frame.stateAt (ctl p L) X g k = some (some (.inr ⟨.correction, d⟩)) ∧
      Ledger L X g d k ∧ Correction.Control.Ev p L g d ⟨pc, kd⟩ ∧
      Correction.Control.AtD p L g d t ∧ (Correction.Control.code p L g).inv d ∧
      kernel.code[d.site.pc]? = some ins ∧
      Fires d.site.pc (eventTmpl Assumptions.all L g t ins.op) ⟨pc, kd⟩ o := by
  have hq := inrole_mem hp hX ht hw he hk
  have hub : ∀ f, kd ≠ .ub f := by
    rintro f rfl; rcases hk with ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> cases h
  obtain ⟨d, hσ, hev, -, hL⟩ := at_role hp hX hq he hub
  obtain ⟨t, ins, o, hat, hinv, hc, hf⟩ := fires hp hX he hub hσ
  exact ⟨d, t, ins, o, hσ, hL, hev, hat, hinv, hc, hf⟩

theorem fact_stat_rd {g k : Nat} {e : Event} {a : Acc} {bs : List (Option Byte)}
    (hw : IsCorr L g) (he : At X g k e) (hk : e.kind = .rd a bs)
    (hsp : a.loc.space = .shared) : Sh.Contains L (cta L g) .stats a.loc := by
  obtain ⟨pc, kd⟩ := e
  simp only at hk
  subst hk
  obtain ⟨d, t, ins, o, -, -, hev, hat, hinv, hc, hf⟩ := mem_fires hp hX ht hw he (.inl ⟨_, _, rfl⟩)
  rcases rd_site hev with hs | ⟨st, hs⟩
  · obtain ⟨bs', h⟩ := TraceCorrSite.ev_scan hat hinv hc hf (by simp) hs
    simp only [Kind.rd.injEq] at h
    obtain ⟨rfl, -⟩ := h
    cases hsp
  · obtain ⟨bs', h⟩ := TraceCorrSite.ev_stat hp hat hinv hc hf (by simp) hs
    simp only [statRd, Kind.rd.injEq] at h
    obtain ⟨rfl, -⟩ := h
    have hn : TraceCorrSite.statN d.site ≤ 1 := by
      rcases hs with h | h | h <;> rw [h] <;> simp [TraceCorrSite.statN]
    have hr : row L g < 128 := Nat.mod_lt _ (by decide)
    have := st.isLt
    refine ⟨rfl, rfl, .inl ⟨?_, ?_⟩⟩ <;> simp only [statLoc, Sh.base, Sh.size] <;> omega

theorem fact_mem_wr {g k : Nat} {e : Event} {a : Acc} {bs : List Byte}
    (hw : IsCorr L g) (he : At X g k e) (hk : e.kind = .wr a bs) :
    (a.loc.space = .shared ∧ a.size = 4 ∧ ∃ st : Fin 2,
      Sh.Contains L (cta L g) (.staging st) a.loc ∧
      arrs L X g k (.ready st) < polls L X g k (.free st) ∧ polls L X g k (.oFull st) = 1) ∨
    (a.loc.space = .global ∧ a.size = 4) := by
  obtain ⟨pc, kd⟩ := e
  simp only at hk
  subst hk
  obtain ⟨d, t, ins, o, -, ⟨-, r, hcnt⟩, hev, hat, hinv, hc, hf⟩ :=
    mem_fires hp hX ht hw he (.inr ⟨_, _, rfl⟩)
  rcases wr_site hev with ⟨st, j, h, hs⟩ | ⟨h, hs⟩
  · obtain ⟨bs', hk⟩ := TraceCorrSite.ev_fst hp hat hc hf (by simp) hs
    simp only [Kind.wr.injEq] at hk
    obtain ⟨rfl, -⟩ := hk
    refine .inl ⟨rfl, rfl, st, ?_, ?_⟩
    · have hr : row L g < 128 := Nat.mod_lt _ (by decide)
      have hkk := d.k.isLt
      have hj := j.isLt
      have hh := h.isLt
      have hst : (⟨st.val % 2, Nat.mod_lt _ (by decide)⟩ : Fin 2) = st :=
        Fin.ext (Nat.mod_eq_of_lt st.isLt)
      have hx : (8 * j.val + 4 * h.val + d.k.val) % 32 / 4 ^^^ row L g % 8 < 8 :=
        Nat.xor_lt_two_pow (n := 3) (by omega) (by omega)
      refine ⟨rfl, rfl, .inl ⟨?_, ?_⟩⟩ <;> simp only [stageLoc, Sh.base, Sh.size] <;> omega
    · rw [cnt_arrs _ (.rd st) rfl, cnt_polls _ (.fr st) rfl, cnt_polls (.oFull st) (.oF st) rfl,
        hcnt, hcnt, hcnt, hs]
      rcases fin2 st with rfl | rfl <;> simp [cnt, vec]
  · obtain ⟨bs', hk⟩ := TraceCorrSite.ev_lse hat hinv hc hf (by simp) hs
    simp only [Kind.wr.injEq] at hk
    obtain ⟨rfl, -⟩ := hk
    exact .inr ⟨rfl, rfl⟩

omit ht in
/-- **The ledger** (for the time table, WP6): at every correction state reached without
undefined behaviour, the lane's counts are the site's (`CorrLedger`). -/
theorem ledgerAt {g k : Nat} {d : Correction.Control.D} (hg : g < L.threads)
    (hk : k ≤ (X.tr g).length)
    (hσ : V5.Frame.stateAt (ctl p L) X g k = some (some (.inr ⟨.correction, d⟩)))
    (hno : NoUb X g k) : CorrLedger L g d (fun f => ((X.tr g).take k).countP f) :=
  ledgerU hp hX hg (isCorr_of (no_stub hp hX hg hσ).symm) k d hk hσ hno

omit ht in
/-- **The poll of a correction state** (state-level `RingFacts.wait`, for `ThreadNext`): a poll
the state's site makes is of an object the lane polls, with the parity of its successful polls
of it. -/
theorem pollAt {g k : Nat} {d : Correction.Control.D} (hg : g < L.threads)
    (hk : k ≤ (X.tr g).length)
    (hσ : V5.Frame.stateAt (ctl p L) X g k = some (some (.inr ⟨.correction, d⟩)))
    (hno : NoUb X g k) {e : Event} (hE : Correction.Control.Ev p L g d e) {mm : Loc} {par : Nat}
    {ok acq : Bool} {sc : MbarScope} (hw' : e.kind = .wait mm par ok acq sc) :
    ∃ b : Mb, b.Poller L g ∧ mm = b.loc L (cta L g) ∧
      par % 2 = (polls L X g k b + b.pollOffset) % 2 := by
  have hw := isCorr_of (no_stub hp hX hg hσ).symm
  obtain ⟨-, r, hc⟩ := ledgerU hp hX hg hw k d hk hσ hno
  obtain ⟨pc, kd⟩ := e
  simp only at hw'
  subst hw'
  obtain ⟨-, -, hl, hpar, hs⟩ := wait_site hE
  rcases hs with ⟨st, kk, hs⟩ | ⟨l, hs⟩
  · rw [hs] at hl hpar
    rcases fin2 st with rfl | rfl <;> rcases fin2 kk with rfl | rfl <;>
      simp only [Correction.pollOff, Correction.pollPar] at hl hpar
    · refine ⟨.oFull 0, hw, hl, ?_⟩
      rw [cnt_polls _ (.oF 0) rfl, hc, hs, hpar]; simp [cnt, vec, Mb.pollOffset]
    · refine ⟨.free 0, hw, hl, ?_⟩
      rw [cnt_polls _ (.fr 0) rfl, hc, hs, hpar]; simp [cnt, vec, Mb.pollOffset]
    · refine ⟨.oFull 1, hw, hl, ?_⟩
      rw [cnt_polls _ (.oF 1) rfl, hc, hs, hpar]; simp [cnt, vec, Mb.pollOffset]
    · refine ⟨.free 1, hw, hl, ?_⟩
      rw [cnt_polls _ (.fr 1) rfl, hc, hs, hpar]; simp [cnt, vec, Mb.pollOffset]
  · rw [hs] at hl hpar
    simp only [Correction.pollOff, Correction.pollPar] at hl hpar
    refine ⟨.free 1, hw, hl, ?_⟩
    rw [cnt_polls _ (.fr 1) rfl, hc, hs, hpar]
    cases l <;> simp [cnt, vec, first1, final1, Mb.pollOffset]

end MemFacts

/-! ## The final staging writes -/

section Staging

variable {p : Params} {L : Launch} {m : Mem0} {X : Execution} {g : Nat}

/-- The staging columns of stage `st` the lane has written at a state: those of the final
chunks before the state's (all 128 once the stage's final writes are done). -/
@[expose] def cov (st : Fin 2) (d : Correction.Control.D) : Nat :=
  match d.site with
  | .fld s j | .fwl s j => if s = st then 8 * j.val else if st.val < s.val then 128 else 0
  | .fst s j h =>
    if s = st then 8 * j.val + 4 * h.val + d.k.val else if st.val < s.val then 128 else 0
  | .fence s | .fdone s _ => if st.val ≤ s.val then 128 else 0
  | .fbar s | .fsum s | .fmax s | .farr s | .fw s _ => if st.val < s.val then 128 else 0
  | .lse _ => 128
  | .barEnd l | .exit l => if l then 128 else 0
  | s => match scanCls s with | some l => if l then 128 else 0 | none => 0

theorem cov_le (st : Fin 2) (d : Correction.Control.D) : cov st d ≤ 128 := by
  obtain ⟨s, v, kk⟩ := d
  have hk := kk.isLt
  cases s <;> simp only [cov, scanCls] <;> (repeat' split) <;> omega

theorem cov_zero {st : Fin 2} {x : Correction.D} {s : Site}
    (h : x.site = s) (hf : ∀ a b c, s ≠ .fst a b c) (hs : cov st ⟨s, {}, 0⟩ = 0) :
    cov st (Correction.Control.erase x) = 0 := by
  obtain ⟨s', v, kk⟩ := x
  simp only at h
  subst h
  cases s'
  case fst => exact absurd rfl (hf _ _ _)
  all_goals simp_all [cov, scanCls]

theorem cov_scan {st : Fin 2} {d : Correction.Control.D} {l : Bool}
    (h : scanCls d.site = some l) : cov st d = if l then 128 else 0 := by
  obtain ⟨s, v, kk⟩ := d
  cases s <;> simp_all [cov, scanCls]

set_option hygiene false in
/-- The coverage step at a site whose successors are written out by `Correction.succ`. -/
macro "cov_go" : tactic => `(tactic| (
    unfold Correction.Control.succ at hn; simp only at hn
    obtain ⟨d0, hs, rfl⟩ := map_erase hn
    simp only [Correction.succ, Correction.Control.D.scheduler] at hs
    (repeat' split at hs) <;>
    (try simp only [Correction.word32, Option.some.injEq, reduceCtorEq] at hs) <;>
    (repeat' split at hs) <;> (try simp only [Option.some.injEq, reduceCtorEq] at hs) <;>
    (try subst hs) <;> left <;> simp [cov, scanCls] <;> split_ifs <;> omega))

/-- **One step of the staging coverage**: it grows only at a final write, by that write's
column. -/
theorem cov_step {st : Fin 2} {d d' : Correction.Control.D} {e : Event}
    (hn : Correction.Control.succ p L g d e = some (some d')) :
    cov st d' ≤ cov st d ∨ ∃ j h, d.site = .fst st j h ∧ cov st d' = cov st d + 1 ∧
      cov st d = 8 * j.val + 4 * h.val + d.k.val := by
  by_cases h128 : cov st d = 128
  · exact .inl (h128 ▸ cov_le st d')
  obtain ⟨s, v, kk⟩ := d
  cases s
  case rscale | fsum | fmax | rld =>
    left
    simp only [Correction.Control.succ] at hn
    split at hn <;> simp only [Option.some.injEq, reduceCtorEq] at hn
    subst hn; simp [cov, scanCls]
  case fld s j =>
    left
    simp only [Correction.Control.succ] at hn
    split at hn <;> simp only [Option.some.injEq, reduceCtorEq] at hn
    subst hn; simp [cov]
  case fdone s k =>
    rcases fin2 s with rfl | rfl <;> rcases fin2 k with rfl | rfl
    case inr.inr =>
      exact absurd (by have := st.isLt; simp [cov]; omega) h128
    all_goals
      left
      unfold Correction.Control.succ at hn; simp only at hn
      obtain ⟨d0, hs, rfl⟩ := map_erase hn
      simp only [Correction.succ, Correction.Control.D.scheduler, Option.some.injEq] at hs
      subst hs
      rcases fin2 st with rfl | rfl <;> simp [cov]
  case lse => exact absurd (by simp [cov]) h128
  case fst s j h =>
    unfold Correction.Control.succ at hn; simp only at hn
    obtain ⟨d0, hs, rfl⟩ := map_erase hn
    simp only [Correction.succ, Correction.Control.D.scheduler] at hs
    have hj := j.isLt
    have hk := kk.isLt
    have key : (kk.val < 3 ∧ d0 = ⟨.fst s j h, v.scheduler, kk + 1⟩) ∨
        (3 ≤ kk.val ∧ h.val = 0 ∧ d0 = ⟨.fst s j 1, v.scheduler, 0⟩) ∨
        (3 ≤ kk.val ∧ h.val ≠ 0 ∧ j.val = 15 ∧ d0 = ⟨.fence s, v.scheduler, 0⟩) ∨
        (3 ≤ kk.val ∧ h.val ≠ 0 ∧ j.val ≠ 15 ∧ d0 = ⟨.fld s (j + 1), v.scheduler, 0⟩) := by
      by_cases h1 : kk.val < 3
      · simp only [h1, ↓reduceIte] at hs; cases hs; exact .inl ⟨h1, rfl⟩
      · simp only [h1, ↓reduceIte] at hs
        by_cases h2 : h.val = 0
        · simp only [h2, ↓reduceIte] at hs; cases hs; exact .inr (.inl ⟨by omega, h2, rfl⟩)
        · simp only [h2, ↓reduceIte] at hs
          by_cases h3 : j.val = 15
          · simp only [h3, ↓reduceIte] at hs; cases hs
            exact .inr (.inr (.inl ⟨by omega, h2, h3, rfl⟩))
          · simp only [h3, ↓reduceIte] at hs; cases hs
            exact .inr (.inr (.inr ⟨by omega, h2, h3, rfl⟩))
    have hj1 : j.val ≠ 15 → (j + 1).val = j.val + 1 := fun h3 => by
      rw [Fin.val_add_one_of_lt]; exact lt_of_le_of_ne (Nat.le_of_lt_succ j.isLt)
        (fun h => h3 (by rw [h]; rfl))
    have hh : h.val = 0 ∨ h.val = 1 := by omega
    by_cases hst : s = st
    · subst hst
      right
      refine ⟨j, h, rfl, ?_, by simp [cov]⟩
      rcases key with ⟨h1, rfl⟩ | ⟨h1, h2, rfl⟩ | ⟨h1, h2, h3, rfl⟩ | ⟨h1, h2, h3, rfl⟩
      · have : (kk + 1).val = kk.val + 1 := by
          rw [Fin.val_add_one_of_lt (by rw [Fin.lt_def]; simp; omega)]
        simp only [cov, erase_site, erase_k, ↓reduceIte, this]; omega
      · simp only [cov, erase_site, erase_k, ↓reduceIte]; simp; omega
      · simp only [cov, erase_site, ↓reduceIte, le_refl]; omega
      · simp only [cov, erase_site, ↓reduceIte, hj1 h3]; omega
    · left
      have hst' : st.val ≠ s.val := fun h => hst (Fin.ext h.symm)
      rcases key with ⟨h1, rfl⟩ | ⟨h1, h2, rfl⟩ | ⟨h1, h2, h3, rfl⟩ | ⟨h1, h2, h3, rfl⟩ <;>
        first | (simp [cov, hst]; done) | (simp [cov, hst]; split_ifs <;> omega)
  case arr k =>
    left
    unfold Correction.Control.succ at hn; simp only at hn
    obtain ⟨d0, hs, rfl⟩ := map_erase hn
    rcases fin2 k with rfl | rfl <;>
      simp only [Correction.succ, Correction.Control.D.scheduler, Option.some.injEq] at hs
    · subst hs; simp [cov, scanCls]
    · subst hs
      rw [cov_scan (show scanCls (Correction.Control.erase _).site = some false by
        rw [erase_site]; exact passStart_cls false _)]
      simp [cov, scanCls]
  case nb k =>
    left
    unfold Correction.Control.succ at hn; simp only at hn
    obtain ⟨d0, hs, rfl⟩ := map_erase hn
    rcases fin2 k with rfl | rfl <;>
      simp only [Correction.succ, Correction.Control.D.scheduler, Option.some.injEq] at hs
    · subst hs; simp [cov, scanCls]
    · subst hs
      rcases (enterRounds_site (p := p) (L := L) (g := g) _).1 with h | h
      · exact (cov_zero h (by simp) (by simp [cov, scanCls])).le.trans (Nat.zero_le _)
      · exact (cov_zero h (by simp) (by simp [cov, scanCls])).le.trans (Nat.zero_le _)
  case total k =>
    left
    unfold Correction.Control.succ at hn; simp only at hn
    obtain ⟨d0, hs, rfl⟩ := map_erase hn
    simp only [Correction.succ, Correction.Control.D.scheduler] at hs
    split at hs
    · obtain ⟨x, rfl⟩ := word32_eq hs
      rw [cov_scan (show scanCls (Correction.Control.erase _).site = some (Correction.scanLate k) by
        rw [erase_site]; exact afterTotal_cls k _ x),
        cov_scan (d := ⟨.total k, v, kk⟩) rfl]
    · cases hs
  case vote l =>
    left
    unfold Correction.Control.succ at hn; simp only at hn
    obtain ⟨d0, hs, rfl⟩ := map_erase hn
    simp only [Correction.succ, Correction.Control.D.scheduler] at hs
    split at hs
    · simp only [Option.some.injEq] at hs
      rw [cov_scan (d := ⟨.vote l, v, kk⟩) rfl]
      rcases D.ite_cases _ _ _ with h | h <;> rw [h] at hs <;> subst hs <;>
        rw [cov_scan (st := st) (show scanCls (Correction.Control.erase _).site = some l from rfl)]
    · cases hs
  case tiles l =>
    left
    unfold Correction.Control.succ at hn; simp only at hn
    obtain ⟨d0, hs, rfl⟩ := map_erase hn
    obtain ⟨h1 | h1, -⟩ := tiles_succ hs
    · obtain ⟨rfl, h2⟩ := h1
      exact (cov_le _ _).trans (by simp [cov, scanCls])
    · obtain ⟨rfl, h2 | h2⟩ := h1 <;> simp [cov, scanCls, h2]
  case rvote st' =>
    left
    unfold Correction.Control.succ at hn; simp only at hn
    obtain ⟨d0, hs, rfl⟩ := map_erase hn
    simp only [Correction.succ, Correction.Control.D.scheduler] at hs
    split at hs
    · rename_i b _
      simp only [Option.some.injEq] at hs; subst hs
      rcases (afterVote_site st' _ (BitVec.ofNat 64 b.toNat)).1 with h | h
      · exact (cov_zero h (by simp) (by simp [cov, scanCls])).le.trans (Nat.zero_le _)
      · exact (cov_zero h (by simp) (by simp [cov, scanCls])).le.trans (Nat.zero_le _)
    · cases hs
  case rarr st' k =>
    left
    unfold Correction.Control.succ at hn; simp only at hn
    obtain ⟨d0, hs, rfl⟩ := map_erase hn
    rcases fin2 st' with rfl | rfl <;> rcases fin2 k with rfl | rfl <;>
      simp only [Correction.succ, Correction.Control.D.scheduler, Option.some.injEq] at hs <;>
      subst hs
    · simp [cov, scanCls]
    · simp [cov, scanCls]
    · simp [cov, scanCls]
    · rcases (roundEnd_site _).1 with h | h
      · exact (cov_zero h (by simp) (by simp [cov, scanCls])).le.trans (Nat.zero_le _)
      · exact (cov_zero h (by simp) (by simp [cov, scanCls])).le.trans (Nat.zero_le _)
  case rldw st' c =>
    left
    unfold Correction.Control.succ at hn; simp only at hn
    obtain ⟨d0, hs, rfl⟩ := map_erase hn
    simp only [Correction.succ, Correction.Control.D.scheduler] at hs
    by_cases hk1 : kk = 1
    · simp only [hk1, ↓reduceIte, Option.some.injEq] at hs; subst hs; simp [cov, scanCls]
    · simp [hk1] at hs
  case rst st' c =>
    left
    unfold Correction.Control.succ at hn; simp only at hn
    obtain ⟨d0, hs, rfl⟩ := map_erase hn
    simp only [Correction.succ, Correction.Control.D.scheduler] at hs
    by_cases hc : c.val = 7
    · simp only [hc, ↓reduceIte, Option.some.injEq] at hs; subst hs; simp [cov, scanCls]
    · simp only [hc, ↓reduceIte, Option.some.injEq] at hs; subst hs; simp [cov, scanCls]
  case pre l =>
    left
    unfold Correction.Control.succ at hn; simp only at hn
    obtain ⟨d0, hs, rfl⟩ := map_erase hn
    simp only [Correction.succ, Correction.Control.D.scheduler] at hs
    split at hs
    · obtain ⟨x, rfl⟩ := word32_eq hs
      cases l <;> simp [cov, scanCls]
    · cases hs
  all_goals cov_go

/-- **The written staging columns**: at a correction state reached without undefined
behaviour, every column of stage `st` below the coverage was written by the lane. -/
theorem covered (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X) :
    ∀ k d, k ≤ (X.tr g).length →
      V5.Frame.stateAt (ctl p L) X g k = some (some (.inr ⟨.correction, d⟩)) → NoUb X g k →
      ∀ (st : Fin 2) c, c < cov st d → ∃ j < k, ∃ pc a bs, At X g j ⟨pc, .wr a bs⟩ ∧
        a.loc = stageLoc L (cta L g) st.val (row L g) c 0 ∧ a.size = 4 := by
  have key := Thread.lift (p := p) (L := L) (X := X) (R := roleCtl p L) (g := g)
    (i := .correction) (fun d k => NoUb X g k → ∀ (st : Fin 2) c, c < cov st d →
      ∃ j < k, ∃ pc a bs, At X g j ⟨pc, .wr a bs⟩ ∧
        a.loc = stageLoc L (cta L g) st.val (row L g) c 0 ∧ a.size = 4)
    (fun _ _ _ _ _ _ _ st c hc => by simp [cov, scanCls] at hc)
    (fun k d e d' hσ hP he hn hno st c hc => by
      have hub := hno k (by omega) e he
      have hP' := hP (fun j hj => hno j (by omega))
      rcases cov_step (st := st) hn with hle | ⟨j, h, hs, hcov, hcd⟩
      · obtain ⟨j', hj', h'⟩ := hP' st c (by omega)
        exact ⟨j', by omega, h'⟩
      · by_cases hlt : c < cov st d
        · obtain ⟨j', hj', h'⟩ := hP' st c hlt
          exact ⟨j', by omega, h'⟩
        · obtain ⟨t, ins, o, hat, -, hcode, hf⟩ := fires hp hX he hub hσ
          obtain ⟨bs, hk⟩ := TraceCorrSite.ev_fst hp hat hcode hf hub hs
          obtain ⟨pc, kd⟩ := e
          simp only at hk
          subst hk
          exact ⟨k, by omega, pc, _, bs, he, by
            show stageLoc _ _ _ _ _ _ = _; congr 1; omega, rfl⟩)
  intro k d hk h hno
  exact key k d hk h hno

end Staging


/-! ## The statistics rounds, the staging coverage and the facts -/

section Final

variable {p : Params} {L : Launch} {m : Mem0} {X : Execution}
variable (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
  (ht : V5.Frame.Tracked (ctl p L) X)
include hp hX ht

/-- A statistics read of stage `st` follows the round's sync: one more sync than credit
arrivals of the stage. -/
theorem fact_stat_rd_round {y j pc : Nat} {a : Acc} {bs : List (Option Byte)} {st : Fin 2}
    {n : Nat} (hw : IsCorr L y) (he : At X y j ⟨pc, .rd a bs⟩)
    (hl : a.loc = statLoc L (cta L y) st (row L y) n) :
    bars X y j (statId st (Iface.warp L y - 8)) = arrs L X y j (.credit st) + 1 := by
  obtain ⟨d, t, ins, o, -, ⟨-, r, hcnt⟩, hev, hat, hinv, hc, hf⟩ :=
    mem_fires hp hX ht hw he (.inl ⟨_, _, rfl⟩)
  rw [cnt_bars (.sb st) rfl, cnt_arrs _ (.cr st) rfl, hcnt, hcnt]
  rcases rd_site hev with hs | ⟨st', hs⟩
  · obtain ⟨bs', h⟩ := TraceCorrSite.ev_scan hat hinv hc hf (by simp) hs
    simp only [Kind.rd.injEq] at h
    obtain ⟨rfl, -⟩ := h
    simp [statLoc] at hl
  · obtain ⟨bs', h⟩ := TraceCorrSite.ev_stat hp hat hinv hc hf (by simp) hs
    simp only [statRd, Kind.rd.injEq] at h
    obtain ⟨rfl, -⟩ := h
    have hn : TraceCorrSite.statN d.site ≤ 1 := by
      rcases hs with h | h | h <;> rw [h] <;> simp [TraceCorrSite.statN]
    have hr : row L y < 128 := Nat.mod_lt _ (by decide)
    simp only [statLoc, Loc.mk.injEq, true_and] at hl
    have h1 := st.isLt
    have h2 := st'.isLt
    have hst : st = st' := Fin.ext (by omega)
    subst hst
    rcases hs with hs | hs | hs <;> rw [hs] <;> rcases fin2 st with rfl | rfl <;>
      simp [cnt, vec] <;>
      omega

/-- **Before its ready arrival on stage `st` the lane has written every staging word of its row
in the stage.** -/
theorem fact_fst_all {h i : Nat} {ev : Event} {st : Fin 2} (hw : IsCorr L h) (he : At X h i ev)
    (ha : arrivesOn ((Mb.ready st).loc L (cta L h)) ev = true) :
    ∀ d < 128, ∃ j < i, ∃ pc a bs, At X h j ⟨pc, .wr a bs⟩ ∧
      a.loc = stageLoc L (cta L h) st.val (row L h) d 0 ∧ a.size = 4 := by
  have hg := V5.Frame.lt_of_get hX he
  obtain ⟨pc, kd⟩ := ev
  have hk : ∃ tx c rel sc, kd = .arrive ((Mb.ready st).loc L (cta L h)) tx c rel sc := by
    cases kd <;> simp [arrivesOn, sourceArrive] at ha
    exact ⟨_, _, _, _, by rw [ha]⟩
  obtain ⟨tx, c, rel, sc, rfl⟩ := hk
  have hq := inrole_arrive hp hX ht hw he rfl
  obtain ⟨d, hσ, hev, -, -⟩ := at_role hp hX hq he (by simp)
  obtain ⟨-, -, -, -, hl, hs⟩ := arrive_site hev
  have hoff := bl_eq hl.symm
  have hlen : i < (X.tr h).length := (List.getElem?_eq_some_iff.mp he).1
  have hcov : cov st d = 128 := by
    obtain ⟨s0, v, kk0⟩ := d
    simp only at hoff hs
    rcases fin2 st with rfl | rfl <;>
    rcases hs with ⟨kk, rfl⟩ | rfl | ⟨s1, kk, rfl⟩ | rfl | ⟨s1, rfl⟩ | ⟨s1, kk, rfl⟩ <;>
      (try rcases fin2 s1 with rfl | rfl) <;> (try rcases fin2 kk with rfl | rfl) <;>
      simp [Correction.arrOff, Mb.off] at hoff <;> simp [cov]
  intro dd hdd
  exact covered hp hX i d hlen.le hσ (noUb_of_lt hX hlen) st dd (by omega)

private theorem fstFenceCount {g i pc a bs} {st : Fin 2}
    (hw : IsCorr L g) (he : At X g i ⟨pc, .wr a bs⟩) (hfst : FstAt L g st a) :
    (pre X g i).countP (Ob.f L g .fence) = st.val := by
  obtain ⟨d, t, ins, o, -, ⟨-, r, hcnt⟩, hev, hat, hinv, hc, hf⟩ :=
    mem_fires hp hX ht hw he (.inr ⟨_, _, rfl⟩)
  obtain ⟨-, q, hq, w, hw4, hloc⟩ := hfst
  rcases wr_site hev with ⟨st', j, k, hs⟩ | ⟨k, hs⟩
  · obtain ⟨bs', hk⟩ := TraceCorrSite.ev_fst hp hat hc hf (by simp) hs
    have ha := congrArg Acc.loc (Kind.wr.inj hk).1
    rw [hloc] at ha
    let c := 8 * j.val + 4 * k.val + d.k.val
    have hcol : c < 128 := by
      have := j.isLt
      have := k.isLt
      have := d.k.isLt
      dsimp only [c]
      omega
    have hxor : c % 32 / 4 ^^^ row L g % 8 < 8 :=
      Nat.xor_lt_two_pow (n := 3) (by omega) (by omega)
    have hbound := congrArg Loc.addr ha
    change _ = (stageLoc L (cta L g) st'.val (row L g) c 0).addr at hbound
    simp only [stageLoc, Sh.base, Nat.mod_eq_of_lt st'.isLt] at hbound
    obtain rfl : st = st' := Fin.ext (by omega)
    rw [hcnt, hs]
    rcases fin2 st with rfl | rfl <;> simp [cnt, vec]
  · obtain ⟨bs', hk⟩ := TraceCorrSite.ev_lse hat hinv hc hf (by simp) hs
    have ha := congrArg Acc.loc (Kind.wr.inj hk).1
    rw [hloc] at ha
    cases ha

private theorem readyFenceCount {g i ev} {st : Fin 2}
    (hw : IsCorr L g) (he : At X g i ev)
    (ha : arrivesOn ((Mb.ready st).loc L (cta L g)) ev = true) :
    (pre X g i).countP (Ob.f L g .fence) = st.val + 1 := by
  obtain ⟨pc, kd⟩ := ev
  have hk : ∃ tx c rel sc, kd = .arrive ((Mb.ready st).loc L (cta L g)) tx c rel sc := by
    cases kd <;> simp [arrivesOn, sourceArrive] at ha
    exact ⟨_, _, _, _, by rw [ha]⟩
  obtain ⟨tx, c, rel, sc, rfl⟩ := hk
  obtain ⟨d, r, hcnt, hoff, hs⟩ := arr_info hp hX ht hw he rfl
  rw [hcnt]
  rcases fin2 st with rfl | rfl <;>
    rcases hs with ⟨k, hs⟩ | hs | ⟨s, k, hs⟩ | hs | ⟨s, hs⟩ | ⟨s, k, hs⟩ <;>
    (try rcases fin2 s with rfl | rfl) <;> (try rcases fin2 k with rfl | rfl) <;>
    simp [hs, Correction.arrOff, Mb.off] at hoff <;> simp [hs, cnt, vec]

private theorem fenceKind {g k pc : Nat} {pr : ProxyFence} {sc : Option MbarScope}
    (hw : IsCorr L g) (he : At X g k ⟨pc, .fenceProxy pr sc⟩) :
    X.IsProxyFence (g, k) (.async (some (.shared .cta))) none := by
  have hub : ∀ f, (Kind.fenceProxy pr sc) ≠ .ub f := by intro f h; cases h
  have hq : InRole p L X g k .correction := by
    rcases start_or_role hp hX ht he hub with hs | hq
    · have hg := V5.Frame.lt_of_get hX he
      rcases TraceStart.start_kind hp hX hg he hub hs with
        ⟨_, _, _, _, _, _, h⟩ | ⟨_, _, h⟩ | ⟨_, h, -⟩ | h | h <;> cases h
    · rwa [role_corr hw] at hq
  obtain ⟨d, hσ, hev, -, -⟩ := at_role hp hX hq he hub
  obtain ⟨t, ins, o, -, -, hc, hf⟩ := fires hp hX he hub hσ
  have hs : ∃ st, d.site = .fence st := by
    obtain ⟨s, v, kk⟩ := d
    cases s <;> simp_all [Correction.Control.Ev, Correction.Ev,
      Correction.Control.D.scheduler, Correction.rdOrUb]
  obtain ⟨st, hs⟩ := hs
  change kernel.code[d.site.pc]? = some ins at hc
  change Fires d.site.pc (eventTmpl Assumptions.all L g t ins.op)
    ⟨pc, .fenceProxy pr sc⟩ o at hf
  rw [hs] at hc hf
  have hcode : kernel.code[(Site.fence st).pc]? =
      some ⟨none, .fence (.proxy (.async (some (.shared .cta))) none none)⟩ := by
    rcases fin2 st with rfl | rfl
    · exact Cert.Shard6.code_fence_3
    · exact Cert.Shard6.code_fence_4
  obtain ⟨he', -⟩ := V5.site_fence_proxy hc hcode hf
  rw [he'] at he
  exact ⟨_, he⟩

/-- A ready arrival has observed the program-order proxy fence after each store of that stage. -/
theorem fact_fst_fence {g i pc a bs kr evr} {st : Fin 2}
    (hw : IsCorr L g) (he : At X g i ⟨pc, .wr a bs⟩) (hfst : FstAt L g st a)
    (hready : At X g kr evr) (ha : arrivesOn ((Mb.ready st).loc L (cta L g)) evr = true) :
    ∃ kf, i < kf ∧ kf < kr ∧ X.IsProxyFence (g, kf) (.async (some (.shared .cta))) none := by
  have hwc := fstFenceCount hp hX ht hw he hfst
  have hrc := readyFenceCount hp hX ht hw hready ha
  obtain ⟨kf, hfr, hcount, ev, hf, hkind⟩ :=
    nth_event (X := X) (g := g) (k := kr) (n := st.val) (Ob.f L g .fence) (by omega)
  obtain ⟨pcf, kd⟩ := ev
  cases kd <;> simp only [Ob.f, Bool.false_eq_true] at hkind
  case fenceProxy pr sc =>
    have hif : i < kf := by
      by_contra hle
      rcases Nat.lt_or_eq_of_le (Nat.le_of_not_lt hle) with hlt | rfl
      · have hs := Thread.countP_succ hf (Ob.f L g .fence)
        have hm := Thread.countP_mono (X := X) (g := g) (Ob.f L g .fence)
          (show kf + 1 ≤ i by omega)
        simp only [pre] at hwc hcount
        have hkind' : Ob.f L g .fence ⟨pcf, .fenceProxy pr sc⟩ = true := rfl
        simp only [hkind', ↓reduceIte, hcount] at hs
        omega
      · rw [he] at hf
        cases hf
    exact ⟨kf, hif, hfr, fenceKind hp hX ht hw hf⟩

/-- **The correction facts**, given the cross-role round counts
used by `corr_end`, `sync_not_final`, `o_final` and `o_access`. -/
theorem corrFacts (hring : RingFacts L X)
    (hend : ∀ {g h i j pc cnt md e}, g < L.threads → h < L.threads → IsCorr L g → IsMma L h →
      cta L g = cta L h → At X g i ⟨pc, .bar barTmem cnt md⟩ → bars X g i barTmem = 1 →
      At X h j e → isMmaEv e = true → 1 ≤ polls L X g i (.oFull 0))
    (hsnf : ∀ {y k e h i pc cnt md} {st : Fin 2} {tx c : Nat} {rel : Bool}
      {sc : MbarScope}, y < L.threads → IsCorr L y → At X y k e →
      e.kind = .arrive ((Mb.pFull st).loc L (cta L y)) tx c rel sc →
      (∀ j < k, ∀ pc' par acq sc', ¬ At X y j ⟨pc', .wait ((Mb.oFull st).loc L (cta L y)) par true
        acq sc'⟩) →
      h < L.threads → IsSoft L h → cta L h = cta L y →
      Iface.warp L h = Iface.warp L y - 8 + 4 * st.val →
      At X h i ⟨pc, .bar (statId st.val (Iface.warp L y - 8)) cnt md⟩ →
      bars X h i (statId st.val (Iface.warp L y - 8)) = arrs L X y k (.pFull st) →
      polls L X h i (.sFull st) ≠ bars X h i (statId st.val (Iface.warp L y - 8)))
    (hof : ∀ {y k e g i f h} {sp : TcCommit.Spec} {st : Fin 2} {tx c : Nat} {rel : Bool}
      {sc : MbarScope}, y < L.threads → IsCorr L y → At X y k e →
      e.kind = .arrive ((Mb.pFull st).loc L (cta L y)) tx c rel sc → g < L.threads →
      cta L g = cta L y → At X g i f → f.kind = .tc (.commit sp) →
      sp.mbar = (Mb.oFull st).loc L (cta L g) → h < L.threads → cta L h = cta L y → IsMma L h →
      arrs L X y k (.pFull st) ≤ polls L X h (X.tr h).length (.pFull st))
    (hoa : ∀ {h i a st} {vals : List Value}, h < L.threads →
      8 ≤ Iface.warp L h → Iface.warp L h < 12 →
      (X.TLd (h, i) a vals .s32x32b ∨ X.TSt (h, i) a vals .s32x32b) →
      (∀ j < vals.length, Tm.InO st (tcDataCell32 L h a j)) →
      (∃ j < i, ∃ pc, At X h j ⟨pc, .bar (statId st (Iface.warp L h - 8)) (some 64) .sync⟩ ∧
        bars X h j (statId st (Iface.warp L h - 8)) = Tm.pArr L X h st i ∧
        ∀ {g e pc' cnt md}, g < L.threads → cta L g = cta L h →
          Iface.warp L g = Iface.warp L h - 8 + 4 * st →
          At X g e ⟨pc', .bar (statId st (Iface.warp L h - 8)) cnt md⟩ →
          bars X g e (statId st (Iface.warp L h - 8)) = Tm.pArr L X h st i →
          Tm.sPolls L X g st e = Tm.pArr L X h st i + 1) ∨
      ∃ j < i, ∃ pc par acq sc, At X h j ⟨pc, .wait (Tm.oFull L (cta L h) st) par true acq sc⟩) :
    CorrFacts L X :=
  corrFacts_of hp hX ht hring
    (fun _ hw he hk hsp => fact_stat_rd hp hX ht hw he hk hsp)
    (fun _ hw he hk hsp => by
      rcases fact_mem_wr hp hX ht hw he hk with ⟨-, -, h⟩ | ⟨h, -⟩
      · exact h
      · rw [h] at hsp; cases hsp)
    (fun _ hw he hk hsp => by
      rcases fact_mem_wr hp hX ht hw he hk with ⟨h, -⟩ | ⟨-, h⟩
      · rw [h] at hsp; cases hsp
      · exact h)
    hend hsnf hof (fun hy hw he hl => fact_stat_rd_round hp hX ht hw he hl)
    (fun _ hw he hf hr ha => fact_fst_fence hp hX ht hw he hf hr ha)
    (fun _ hw he ha => fact_fst_all hp hX ht hw he ha) hoa


end Final

end
end PTX.Kernels.TmlFa4Fwd.Proof.TraceCorr
