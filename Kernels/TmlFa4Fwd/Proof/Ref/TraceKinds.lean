-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.TmlFa4Fwd.Proof.Ref.TraceLoader
public import Kernels.TmlFa4Fwd.Proof.Ref.TraceEpi
public import Kernels.TmlFa4Fwd.Proof.Ref.TraceMma
public import Kernels.TmlFa4Fwd.Proof.Ref.TraceSoft
public import Kernels.TmlFa4Fwd.Proof.Ref.TraceCorr
import Kernels.TmlFa4Fwd.Proof.Ref.TraceStart
import Kernels.TmlFa4Fwd.Proof.Ref.CorrectionControlV5

public section

/-! # Which roles make which events (`Ref/TraceKinds.lean`)

Under tracking, an event that is not undefined behaviour fires at a startup state or at a state
of its warp's role (`Thread.start_or_role`). Every role's trace file classifies the kinds of its
events; `role_kinds` collects them over all threads: an event that the startup never makes is a
softmax kind (`TraceSoft.SoftKind`), a correction event (`Correction.Control.Ev`), an MMA kind
(`TraceMma.MmaKind`), an output kind (`TraceEpi.EpiKind`) or a loader class
(`TraceLoader.EvCls`), by the warp of its thread.

From it, the all-thread facts that one role's facts take about the other roles:

* `copy_ld`: only the loader warps issue `cp.async`;
* `store_epi`: only the output warp issues tensor stores;
* `TraceLoader.ldFacts_all`, `TraceEpi.epiFacts_all`: `Iface.LdFacts` and `Iface.EpiFacts` with
  those discharged. -/

namespace PTX.Kernels.TmlFa4Fwd.Proof.TraceKinds
open PTX PTX.V5 PTX.V5.Core PTX.Kernels.TmlFa4Fwd.Proof.Iface PTX.Kernels.TmlFa4Fwd.Proof.Thread

noncomputable section

variable {p : Params} {L : Launch} {m : Mem0} {X : Execution}

/-- **The kinds of an event, by its thread's role.** -/
theorem role_kinds (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (ht : Frame.Tracked (ctl p L) X) {g k : Nat} {e : Event} (he : At X g k e)
    (hub : ∀ f, e.kind ≠ .ub f) (hns : ¬ TraceStart.StartKind L X g k e) :
    (IsSoft L g ∧ TraceSoft.SoftKind L g e.kind) ∨
    (IsCorr L g ∧ ∃ d, Correction.Control.Ev p L g d e) ∨
    (IsMma L g ∧ TraceMma.MmaKind e.kind) ∨
    (IsEpi L g ∧ ∃ d, TraceEpi.EpiKind L g d e.kind) ∨
    (IsLd L g ∧ TraceLoader.EvCls L X g k e) := by
  have hg := Frame.lt_of_get hX he
  rcases start_or_role hp hX ht he hub with hs | hq
  · exact (hns (TraceStart.start_kind hp hX hg he hub hs)).elim
  have hw : Thread.warp L g = Iface.warp L g := rfl
  have hb := hp.block
  have hlt : Iface.warp L g < 16 := by
    have := Nat.mod_lt g (show 0 < L.block by omega)
    unfold Iface.warp; omega
  by_cases h8 : Iface.warp L g < 8
  · have hr : Role.ofWarp (Thread.warp L g) = .softmax := by simp [Role.ofWarp, hw, h8]
    rw [hr] at hq
    exact .inl ⟨h8, TraceSoft.kind_at hp hX hg hq he hub⟩
  by_cases h12 : Iface.warp L g < 12
  · have hr : Role.ofWarp (Thread.warp L g) = .correction := by simp [Role.ofWarp, hw, h8, h12]
    rw [hr] at hq
    obtain ⟨d, -, hE, -⟩ := TraceCorr.at_role hp hX hq he hub
    exact .inr (.inl ⟨⟨by omega, h12⟩, d, hE⟩)
  by_cases h12' : Iface.warp L g = 12
  · have hr : Role.ofWarp (Thread.warp L g) = .mma := by simp [Role.ofWarp, hw, h12']
    rw [hr] at hq
    exact .inr (.inr (.inl ⟨h12', TraceMma.role_kind hp hX hq he⟩))
  by_cases h13 : Iface.warp L g = 13
  · have hr : Role.ofWarp (Thread.warp L g) = .epilogue := by
      simp [Role.ofWarp, hw, h13]
    rw [hr] at hq
    obtain ⟨d, -, hE, -⟩ := TraceEpi.at_epi hp hX hq he hub
    exact .inr (.inr (.inr (.inl ⟨h13, d, hE⟩)))
  · have hld : IsLd L g := by unfold IsLd; omega
    obtain ⟨b, hb'⟩ := TraceLoader.ld_wOf hld
    have hr : Role.ofWarp (Thread.warp L g) = .loader b := by
      rw [hw, hb']; cases b <;> rfl
    rw [hr] at hq
    obtain ⟨-, -, -, hC⟩ := TraceLoader.at_ld hp hX hq he hub
    exact .inr (.inr (.inr (.inr ⟨hld, hC⟩)))

/-- A correction event is no tensor store. -/
theorem corr_no_store {g : Nat} {d : Correction.Control.D} {e : Event} {a : Nat}
    {sp : TensorStore.Spec} (hev : Correction.Control.Ev p L g d e) :
    e.kind ≠ .tensorStore a sp := by
  intro hk
  obtain ⟨pc, kd⟩ := e
  simp only at hk
  subst hk
  obtain ⟨s, v, kk⟩ := d
  cases s <;>
    simp only [Correction.Control.Ev, Correction.Ev, Correction.Control.D.scheduler,
      Correction.rdOrUb] at hev <;>
    simp_all

/-- A correction event is no `cp.async`. -/
theorem corr_no_copy {g : Nat} {d : Correction.Control.D} {e : Event} {s : AsyncCopy.Spec}
    (hev : Correction.Control.Ev p L g d e) : e.kind ≠ .copy s := by
  intro hk
  obtain ⟨pc, kd⟩ := e
  simp only at hk
  subst hk
  obtain ⟨st, v, kk⟩ := d
  cases st <;>
    simp only [Correction.Control.Ev, Correction.Ev, Correction.Control.D.scheduler,
      Correction.rdOrUb] at hev <;>
    simp_all

/-- **Only the loader warps issue `cp.async`.** -/
theorem copy_ld (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (ht : Frame.Tracked (ctl p L) X) {g k pc : Nat} {s : AsyncCopy.Spec}
    (he : At X g k ⟨pc, .copy s⟩) : IsLd L g := by
  rcases role_kinds hp hX ht he (by intros; simp) (by
      rintro (⟨_, _, _, _, _, _, h⟩ | ⟨_, _, h⟩ | ⟨_, h, -⟩ | h | h) <;> cases h) with
    ⟨-, h⟩ | ⟨-, d, h⟩ | ⟨-, h⟩ | ⟨-, d, h⟩ | ⟨h, -⟩
  · simp [TraceSoft.SoftKind] at h
  · exact (corr_no_copy h rfl).elim
  · simp [TraceMma.MmaKind, TraceMma.CodeKind] at h
  · simp [TraceEpi.EpiKind] at h
  · exact h

/-- **Only the output warp issues tensor stores.** -/
theorem store_epi (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (ht : Frame.Tracked (ctl p L) X) {g k pc a : Nat} {sp : TensorStore.Spec}
    (he : At X g k ⟨pc, .tensorStore a sp⟩) : IsEpi L g := by
  rcases role_kinds hp hX ht he (by intros; simp) (by
      rintro (⟨_, _, _, _, _, _, h⟩ | ⟨_, _, h⟩ | ⟨_, h, -⟩ | h | h) <;> cases h) with
    ⟨-, h⟩ | ⟨-, d, h⟩ | ⟨-, h⟩ | ⟨h, -⟩ | ⟨-, h⟩
  · simp [TraceSoft.SoftKind] at h
  · exact (corr_no_store h rfl).elim
  · simp [TraceMma.MmaKind, TraceMma.CodeKind] at h
  · exact h
  · simp [TraceLoader.EvCls, TraceLoader.QuietK] at h

end
end PTX.Kernels.TmlFa4Fwd.Proof.TraceKinds

namespace PTX.Kernels.TmlFa4Fwd.Proof.TraceLoader
open PTX PTX.V5 PTX.Kernels.TmlFa4Fwd.Proof.Iface PTX.Kernels.TmlFa4Fwd.Proof.Thread

/-- **The loader warps' facts** (`Iface.LdFacts`), over all threads. -/
theorem ldFacts_all {p : Params} {L : Launch} {m : Mem0} {X : Execution} (hp : Pre p L m)
    (hX : Consistent L kernel Assumptions.all m X) :
    Frame.Tracked (ctl p L) X → RingFacts L X → LdFacts L X := fun ht hring =>
  ldFacts hp hX ht hring fun _ he => TraceKinds.copy_ld hp hX ht he

end PTX.Kernels.TmlFa4Fwd.Proof.TraceLoader

namespace PTX.Kernels.TmlFa4Fwd.Proof.TraceEpi
open PTX PTX.V5 PTX.Kernels.TmlFa4Fwd.Proof.Iface PTX.Kernels.TmlFa4Fwd.Proof.Thread

/-- **The output warp's facts** (`Iface.EpiFacts`), over all threads. -/
theorem epiFacts_all {p : Params} {L : Launch} {m : Mem0} {X : Execution} (hp : Pre p L m)
    (hX : Consistent L kernel Assumptions.all m X) :
    Frame.Tracked (ctl p L) X → RingFacts L X → EpiFacts L X := fun ht hring =>
  epiFacts hp hX ht hring fun _ he => TraceKinds.store_epi hp hX ht he

end PTX.Kernels.TmlFa4Fwd.Proof.TraceEpi
