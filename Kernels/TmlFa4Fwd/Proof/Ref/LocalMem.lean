-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.TmlFa4Fwd.Proof.Iface.Contract
public import Kernels.TmlFa4Fwd.Proof.Lib.Static
public import Lemmas.V5.Domain.LocalMem
public import Kernels.TmlFa4Fwd.Proof.Ref.TraceLoader
public import Kernels.TmlFa4Fwd.Proof.Ref.TraceEpi
public import Kernels.TmlFa4Fwd.Proof.Ref.TraceMma
public import Kernels.TmlFa4Fwd.Proof.Ref.TraceSoft
public import Kernels.TmlFa4Fwd.Proof.Ref.TraceCorr
public import Kernels.TmlFa4Fwd.Proof.Ref.ValuesLoader
public import Lemmas.Hw.Tensor.LoadBox
import Kernels.TmlFa4Fwd.Proof.Ref.TraceStart
import Tactics.KernelRfl

public section

/-! # The memory events of the roles (`Ref/LocalMem.lean`)

The value-free fields of `Iface.MemEvents`, assembled in `Local.memEvents`:

* `Gen`: generic facts of the decoded program and the event templates (`rd_local`, `wr_space`,
  `no_bulkPrefetch`);
* `Kinds`: who issues `cp.async` copies, tensor stores and tensor loads, and the boxes of the
  tensor loads (`copy_ld`, `store_epi`, `tma_box`), per role from `Thread.start_or_role`;
* `Sh`: the words of the ordinary shared reads and writes, per role (`rd_sh`, `wr_sh`). -/

namespace PTX.Kernels.TmlFa4Fwd.Proof.LocalMem.Gen
open PTX PTX.V5 PTX.V5.Core PTX.V5.Domain PTX.V5.Cert
open PTX.Kernels.TmlFa4Fwd.Proof.Iface (At)

noncomputable section

variable {L : Launch} {m : Mem0} {X : Execution}

private theorem noMatrixCode' : kernel.code.all (fun ins => !Scan.matrixOp ins.op) = true := by
  kernel_rfl

private theorem noBulkPrefetchCode' :
    kernel.code.all (fun ins => !Scan.bulkPrefetchOp ins.op) = true := by
  kernel_rfl

private theorem loadTmpl_not_local {A : List Assumption} {g : Nat} {t : TState}
    {sp : Space} {nc : Bool} {w : Nat} {ds : List Nat} {base : Nat} {off : Int}
    {a : Acc} {k : List (Option Byte) → TState}
    (h : loadTmpl A L g t sp nc w ds base off = .read a k) : a.loc.space ≠ .local := by
  unfold loadTmpl at h
  simp only [bind, Except.bind] at h
  cases h2 : effAddr L g t sp base off with
  | error _ => simp [h2] at h
  | ok loc =>
    simp only [h2] at h
    cases ha : elemAcc loc (w / 8) ds.length t.sub with
    | error _ => simp [ha] at h
    | ok a' =>
      simp only [ha] at h
      split at h
      · split at h <;> cases h
      · simp only [Tmpl.read.injEq] at h; obtain ⟨rfl, -⟩ := h
        unfold elemAcc at ha
        split at ha
        · cases ha
        · simp only [pure, Except.pure, Except.ok.injEq] at ha
          rw [← ha]; simpa [Loc.at] using effAddr_not_local h2

private theorem acquire_not_local {A : List Assumption} {g : Nat} {t : TState}
    {sc : MbarScope} {sp : Space} {w d base : Nat} {off : Int}
    {a : Acc} {k : List (Option Byte) → TState}
    (h : acquireLoadTmpl A L g t sc sp w d base off = .read a k) : a.loc.space ≠ .local := by
  unfold acquireLoadTmpl at h
  cases h0 : loadTmpl A L g t sp false w [d] base off with
  | read a0 k0 =>
    simp only [h0, Tmpl.read.injEq] at h
    obtain ⟨rfl, -⟩ := h
    simpa using loadTmpl_not_local h0
  | _ => simp [h0] at h

private theorem accessTmpl_local {A : List Assumption} {g : Nat} {t : TState}
    {ma : MemAccess} {a : Acc} {k : List (Option Byte) → TState}
    (h : accessTmpl A L g t ma = .read a k) (hl : a.loc.space = .local) : a.loc.cta = g := by
  unfold accessTmpl at h
  split at h
  · unfold bulkInitTmpl at h; dsimp only at h; split at h <;> cases h
  · split at h
    · cases h
    · rename_i acc hacc
      split at h
      · split at h <;> cases h
      · simp only [Tmpl.read.injEq] at h
        obtain ⟨rfl, -⟩ := h
        exact accessAcc_local_owner hacc hl
  · repeat' (first | split at h | (dsimp only at h; split at h) | cases h)
  · cases h

/-- **Ordinary local reads are of the lane's own local memory** (`MemEvents.rd_local`). -/
theorem rd_local (hX : Consistent L kernel Assumptions.all m X) :
    ∀ {g k pc a bs}, g < L.threads → At X g k ⟨pc, .rd a bs⟩ → a.loc.space = .local →
      a.loc.cta = g := by
  intro g k pc a bs _ he hl
  rcases get_source hX he with ⟨_, hf⟩ | ⟨t, ins, _, _, hc, hf⟩
  · cases hf
  have hcls := fires_eventClass hf
  have hnm := List.all_eq_true.mp noMatrixCode' ins (List.mem_of_getElem? hc)
  obtain ⟨kk, hm⟩ := fires_read_tmpl hf
  cases hOp : ins.op with
  | mem ma =>
    cases hkind : ma.kind <;> simp [hOp, hkind, opEventClass, EventInClass] at hcls
    rw [hOp] at hm
    simp only [eventTmpl, memTmpl, hkind] at hm
    split at hm
    · split at hm
      · exact (acquire_not_local hm hl).elim
      · exact (loadTmpl_not_local hm hl).elim
      · contradiction
      · contradiction
      · exact accessTmpl_local hm hl
    · unfold atomTmpl at hm; dsimp only at hm; repeat' (first | split at hm | cases hm)
    · split at hm
      · exact accessTmpl_local hm hl
      · cases hm
  | matrix _ => simp [hOp, Scan.matrixOp] at hnm
  | fence f => cases f <;> simp [hOp, opEventClass, EventInClass] at hcls
  | warp w =>
    cases hw : w.kind with
    | vote vm _ => cases vm <;> simp [hOp, hw, opEventClass, EventInClass] at hcls
    | _ => simp [hOp, hw, opEventClass, EventInClass] at hcls
  | _ => simp [hOp, opEventClass, EventInClass] at hcls

/-- **No bulk prefetch** (`MemEvents.no_bulkPrefetch`). -/
theorem no_bulkPrefetch (hX : Consistent L kernel Assumptions.all m X) :
    ∀ {g k pc a}, g < L.threads → At X g k ⟨pc, .bulkPrefetch a⟩ → False :=
  fun _ he => noBulkPrefetch_of_scan hX noBulkPrefetchCode' he

/-- **Every write is to shared, local or global memory** (`MemEvents.wr_space`). -/
theorem wr_space (hX : Consistent L kernel Assumptions.all m X) :
    ∀ {r a}, X.Intent r a true →
      a.loc.space = .shared ∨ a.loc.space = .local ∨ a.loc.space = .global := by
  intro r a hw
  have key : a.loc.space ≠ .const →
      a.loc.space = .shared ∨ a.loc.space = .local ∨ a.loc.space = .global := by
    intro h; cases hs : a.loc.space <;> simp_all
  rcases r with e | ⟨i, part⟩
  · rcases hw with ⟨_, _, hBad⟩ | ⟨bs, hW, _⟩ | ⟨old, new, pc, he⟩
    · cases hBad
    · exact key (noConstantWrite hX hW)
    · exact (noActualRmw hX ⟨pc, he⟩).elim
  · obtain ⟨hw, hfp⟩ := hw
    cases part <;> try cases hw
    case async.writeStore.refl x y k =>
      obtain ⟨s, addr, _, hLoc, _⟩ := hfp
      exact .inr (.inr (Execution.store_writeLoc_global hLoc))
    case async.writeLoad.refl x y k =>
      obtain ⟨s, addr, hIssue, hLoc, _⟩ := hfp
      have hs := (actualTensorRoute hX hIssue).2.1
      simp only [TensorCopy.writeLoc, Option.map_eq_some_iff] at hLoc
      obtain ⟨_, _, hLoc⟩ := hLoc
      rw [← hLoc]
      simp [TensorBox.sharedLoc, hs]
    case async.writeCta.refl c =>
      obtain ⟨s, targets, hi, _, _⟩ := hfp
      exact (noClcIssue hX hi).elim
    case async.writeCopy.refl =>
      obtain ⟨s, hCopy, _, rfl⟩ := hfp
      exact .inl (actualCopyShape hX hCopy).dstShared
    case async.writePrefetch.refl => exact hfp.elim
    case async.writeElem.refl j =>
      obtain ⟨s, hCopy, hElem⟩ := hfp
      simp [AsyncCopy.Spec.elems, AsyncCopy.Spec.elemOffsets, (actualCopyShape hX hCopy).whole]
        at hElem

end
end PTX.Kernels.TmlFa4Fwd.Proof.LocalMem.Gen

namespace PTX.Kernels.TmlFa4Fwd.Proof.LocalMem.Kinds
open PTX PTX.V5 PTX.V5.Core PTX.Kernels.TmlFa4Fwd.Proof.Iface PTX.Kernels.TmlFa4Fwd.Proof.Thread
open PTX.Kernels.TmlFa4Fwd.Proof.Arith32

noncomputable section

variable {p : Params} {L : Launch} {m : Mem0} {X : Execution}

/-! ## Who issues copies and tensor stores -/

private theorem role_kinds (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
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

private theorem corr_no_store {g : Nat} {d : Correction.Control.D} {e : Event} {a : Nat}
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

private theorem corr_no_copy {g : Nat} {d : Correction.Control.D} {e : Event}
    {s : AsyncCopy.Spec} (hev : Correction.Control.Ev p L g d e) : e.kind ≠ .copy s := by
  intro hk
  obtain ⟨pc, kd⟩ := e
  simp only at hk
  subst hk
  obtain ⟨st, v, kk⟩ := d
  cases st <;>
    simp only [Correction.Control.Ev, Correction.Ev, Correction.Control.D.scheduler,
      Correction.rdOrUb] at hev <;>
    simp_all

/-- **Only the loader lanes issue `cp.async` copies** (`Iface.MemEvents.copy_ld`). -/
theorem copy_ld (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (htr : Frame.Tracked (ctl p L) X) :
    ∀ {g k pc sp}, g < L.threads → At X g k ⟨pc, .copy sp⟩ → IsLd L g := by
  intro g k pc s _ he
  rcases role_kinds hp hX htr he (by intros; simp) (by
      rintro (⟨_, _, _, _, _, _, h⟩ | ⟨_, _, h⟩ | ⟨_, h, -⟩ | h | h) <;> cases h) with
    ⟨-, h⟩ | ⟨-, d, h⟩ | ⟨-, h⟩ | ⟨-, d, h⟩ | ⟨h, -⟩
  · simp [TraceSoft.SoftKind] at h
  · exact (corr_no_copy h rfl).elim
  · simp [TraceMma.MmaKind, TraceMma.CodeKind] at h
  · simp [TraceEpi.EpiKind] at h
  · exact h

/-- **Only the output warp issues tensor stores** (`Iface.MemEvents.store_epi`). -/
theorem store_epi (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (htr : Frame.Tracked (ctl p L) X) :
    ∀ {g k pc al sp}, g < L.threads → At X g k ⟨pc, .tensorStore al sp⟩ → IsEpi L g := by
  intro g k pc a sp _ he
  rcases role_kinds hp hX htr he (by intros; simp) (by
      rintro (⟨_, _, _, _, _, _, h⟩ | ⟨_, _, h⟩ | ⟨_, h, -⟩ | h | h) <;> cases h) with
    ⟨-, h⟩ | ⟨-, d, h⟩ | ⟨-, h⟩ | ⟨h, -⟩ | ⟨-, h⟩
  · simp [TraceSoft.SoftKind] at h
  · exact (corr_no_store h rfl).elim
  · simp [TraceMma.MmaKind, TraceMma.CodeKind] at h
  · exact h
  · simp [TraceLoader.EvCls, TraceLoader.QuietK] at h

/-! ## The tensor loads' boxes -/

/-- The object offset of TMA group `tg`'s completion mbarrier (`Loader.tmaBarSpec`). -/
private def barOff : Fin 7 → Nat
  | 0 => 0 | 1 => 320 | 2 => 8 | 3 => 328 | 4 => 320 | 5 => 328 | 6 => 320

/-- A destination offset `d` (a 16384-byte box) lies in the stage of the object at offset `o`. -/
private def boxOk (o d : Nat) : Bool :=
  (o == 0 && 3072 ≤ d && d + 16384 ≤ 35840) || (o == 8 && 35840 ≤ d && d + 16384 ≤ 68608) ||
  (o == 320 && 166912 ≤ d && d + 16384 ≤ 199680) ||
  (o == 328 && 199680 ≤ d && d + 16384 ≤ 232448)

private def chk (tg : Fin 7) (c : Fin 2) : Bool :=
  match kernel.code[Loader.tcPc tg c]? with
  | some ⟨none, .cpTensor false false 2535 (.ofNat d) _ _ _ _ none .tile _⟩ => boxOk (barOff tg) d
  | _ => false

private theorem chk_all : (List.finRange 7).all (fun tg => (List.finRange 2).all (chk tg)) =
    true := by kernel_rfl

private theorem chk_of (tg : Fin 7) (c : Fin 2) : chk tg c = true :=
  List.all_eq_true.mp (List.all_eq_true.mp chk_all tg (List.mem_finRange tg)) c
    (List.mem_finRange c)

private theorem bar_loc (hp : Pre p L m) (g : Nat) (tg : Fin 7) :
    Loader.smLoc L g (Loader.tmaBarSpec L tg).1 (Loader.tmaBarSpec L tg).2 =
      ⟨.shared, g / L.block, L.sharedBase + barOff tg⟩ := by
  have := hp.shared.2.1
  fin_cases tg <;>
    simp only [Loader.tmaBarSpec, barOff, Loader.smLoc, Loader.sbW, addi, r32, i32, wrapAddr,
      truncBits, BitVec.toNat_ofNat, BitVec.toNat_add, BitVec.toNat_ofInt, Loc.mk.injEq,
      true_and] <;> omega

private theorem base_loc (hp : Pre p L m) {g d : Nat} {t : TState} {b : Loc}
    (hsb : t.regs 2535 = some (Loader.w32 (Loader.sbW L))) (hd : d < 2 ^ 20)
    (h : sharedEffAddr L g t false 2535 (Int.ofNat d) = .ok b) :
    b = ⟨.shared, g / L.block, L.sharedBase + d⟩ := by
  have := hp.shared.2.1
  simp only [sharedEffAddr, readReg, hsb, readBits, bind, Except.bind, pure, Except.pure,
    Except.ok.injEq] at h
  subst h
  have hm : (Int.ofNat d % ((2 ^ 64 : Nat) : Int)).toNat = d := by
    rw [Int.ofNat_eq_natCast]; omega
  simp only [Loader.sbW, truncBits, BitVec.toNat_ofNat, BitVec.toNat_add, BitVec.toNat_ofInt,
    Loc.mk.injEq, true_and, hm]
  omega

private theorem box_range {sp : TensorCopy.Spec} {x y z : Nat} {l : Loc}
    (h : (⟨sp.outer, sp.descriptor⟩ : (o : Nat) × TensorDescriptor.Descriptor o) =
        ⟨2, p.qMap⟩ ∨
      (⟨sp.outer, sp.descriptor⟩ : (o : Nat) × TensorDescriptor.Descriptor o) = ⟨2, p.biasMap⟩)
    (hw : TensorCopy.writeLoc sp x y z = some l) :
    l.space = sp.sharedBase.space ∧ l.cta = sp.sharedBase.cta ∧ sp.sharedBase.addr ≤ l.addr ∧
      l.addr < sp.sharedBase.addr + 16384 := by
  rcases sp with ⟨⟨so, sd, sorg, ssb, srows⟩, smb, sca, sgr⟩
  simp only at h ⊢
  rcases h with h | h <;> obtain ⟨rfl, hd⟩ := Sigma.mk.inj h <;> cases eq_of_heq hd <;>
    exact TensorCopy.writeLoc_b128_64 (R := 128)
      (by simp [TensorTile.count, TensorTile.step, Params.qMap, Params.biasMap])
      (by simp [TensorTile.rows, TensorTile.rowsOf, TensorTile.count, TensorTile.step,
        Params.qMap, Params.biasMap]) rfl rfl hw

private theorem finish {g o d : Nat} {sp : TensorCopy.Spec} {l : Loc} (hb : boxOk o d = true)
    (hmb : sp.mbar = ⟨.shared, g / L.block, L.sharedBase + o⟩) (hs : l.space = .shared)
    (hc : l.cta = g / L.block) (h1 : L.sharedBase + d ≤ l.addr)
    (h2 : l.addr < L.sharedBase + d + 16384) : ∃ st : Fin 2,
      (sp.mbar = (Mb.qFull st).loc L (cta L g) ∧ Sh.Contains L (cta L g) (.q st) l) ∨
      (sp.mbar = (Mb.biasFull st).loc L (cta L g) ∧ Sh.Contains L (cta L g) (.bias st) l) := by
  simp only [boxOk, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hb
  rcases hb with ((⟨⟨rfl, ha⟩, hb⟩ | ⟨⟨rfl, ha⟩, hb⟩) | ⟨⟨rfl, ha⟩, hb⟩) |
    ⟨⟨rfl, ha⟩, hb⟩
  · refine ⟨0, .inl ⟨by rw [hmb]; rfl, hs, hc, .inl ⟨?_, ?_⟩⟩⟩ <;> simp [Sh.base, Sh.size] <;>
      omega
  · refine ⟨1, .inl ⟨by rw [hmb]; rfl, hs, hc, .inl ⟨?_, ?_⟩⟩⟩ <;> simp [Sh.base, Sh.size] <;>
      omega
  · refine ⟨0, .inr ⟨by rw [hmb]; rfl, hs, hc, .inl ⟨?_, ?_⟩⟩⟩ <;> simp [Sh.base, Sh.size] <;>
      omega
  · refine ⟨1, .inr ⟨by rw [hmb]; rfl, hs, hc, .inl ⟨?_, ?_⟩⟩⟩ <;> simp [Sh.base, Sh.size] <;>
      omega

/-- **The tensor loads are warp 14's, into a Q or a Bias stage, completing on its object**
(`Iface.MemEvents.tma_box`). -/
theorem tma_box (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (ht : ThreadFacts L X) (htr : Frame.Tracked (ctl p L) X) :
    ∀ {g k pc al sp x y z l}, g < L.threads → At X g k ⟨pc, .tensorIssue al sp⟩ →
      TensorCopy.writeLoc sp x y z = some l → Iface.warp L g = 14 ∧ ∃ st : Fin 2,
        (sp.mbar = (Mb.qFull st).loc L (cta L g) ∧ Sh.Contains L (cta L g) (.q st) l) ∨
        (sp.mbar = (Mb.biasFull st).loc L (cta L g) ∧ Sh.Contains L (cta L g) (.bias st) l) := by
  intro g k pc al sp x y z l hg he hw
  have hk : (Event.mk pc (.tensorIssue al sp)).kind = .tensorIssue al sp := rfl
  obtain ⟨c0, -, hcp⟩ := ht.ring.issue hg he hk
  have h14 : Iface.warp L g = 14 := by cases c0 <;> simp_all [Mb.Copier]
  refine ⟨h14, ?_⟩
  obtain ⟨tg, c, v, kk, t, ins, o, -, hat, hc, hf, hE⟩ :=
    ValuesLoader.issue_at hp hX htr ht.ring hg he hk
  have hmb : sp.mbar =
      Loader.smLoc L g (Loader.tmaBarSpec L tg).1 (Loader.tmaBarSpec L tg).2 := by
    rcases hE with ⟨a', s', hk', hm'⟩ | ⟨f, hu⟩
    · simp only [Kind.tensorIssue.injEq] at hk'
      obtain ⟨rfl, rfl⟩ := hk'
      exact hm'
    · cases hu
  rw [bar_loc hp] at hmb
  have hck := chk_of tg c
  unfold chk at hck
  split at hck
  · rename_i d map cs mb moff hint hcode
    obtain rfl := Option.some.inj
      ((show kernel.code[(Loader.Site.tc tg c).pc]? = _ from hc).symm.trans hcode)
    have h := ValuesLoader.tensor_issue hf hk
    have hd : d < 2 ^ 20 := by
      simp only [boxOk, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq,
        decide_eq_true_eq] at hck
      omega
    have hbase := base_loc hp (ValuesLoader.sb_reg hat) hd (TensorCopy.tensorLoadCopy_dst h)
    have hA := ValuesLoader.copy_mapAddress (ValuesLoader.copy_map h)
    have hmap := ValuesLoader.tc_map hp hat hc hf rfl hk
    have hdesc : (⟨sp.outer, sp.descriptor⟩ : (o : Nat) × TensorDescriptor.Descriptor o) =
          ⟨2, p.qMap⟩ ∨
        (⟨sp.outer, sp.descriptor⟩ : (o : Nat) × TensorDescriptor.Descriptor o) =
          ⟨2, p.biasMap⟩ := by
      unfold ValuesLoader.tcMapAddress at hmap
      split_ifs at hmap
      · obtain ⟨-, -, -, hq, -⟩ := hp.maps 9 p.qMapAddress ⟨2, p.qMap⟩ (by simp)
        exact .inl (Option.some.inj (hA.2.symm.trans (hmap ▸ hq)))
      · obtain ⟨-, -, -, hq, -⟩ := hp.maps 11 p.biasMapAddress ⟨2, p.biasMap⟩ (by simp)
        exact .inr (Option.some.inj (hA.2.symm.trans (hmap ▸ hq)))
    obtain ⟨h1, h2, h3, h4⟩ := box_range hdesc hw
    rw [hbase] at h1 h2 h3 h4
    exact finish hck hmb h1 h2 h3 h4
  · cases hck

end
end PTX.Kernels.TmlFa4Fwd.Proof.LocalMem.Kinds

namespace PTX.Kernels.TmlFa4Fwd.Proof.LocalMem.Sh
open PTX PTX.V5 PTX.Kernels.TmlFa4Fwd.Proof.Iface PTX.Kernels.TmlFa4Fwd.Proof.Thread

noncomputable section

variable {p : Params} {L : Launch} {m : Mem0} {X : Execution}

/-! ## Loader and epilogue: no shared accesses -/

private theorem ld_rd {g w pc : Nat} {d : Loader.D} {a : Acc} {bs : List (Option Byte)}
    (hev : Loader.Ev p L g w d ⟨pc, .rd a bs⟩) : a.loc.space ≠ .shared := by
  obtain ⟨s, v, kk⟩ := d
  cases s <;> simp [Loader.Ev, Loader.wordAcc, Loader.lacc, Loc.at] at hev <;>
    (try split at hev) <;> (try obtain ⟨_, -, rfl, -⟩ := hev) <;> simp_all

private theorem ld_wr {g w pc : Nat} {d : Loader.D} {a : Acc} {bs : List Byte}
    (hev : Loader.Ev p L g w d ⟨pc, .wr a bs⟩) : a.loc.space ≠ .shared := by
  obtain ⟨s, v, kk⟩ := d
  cases s <;> simp [Loader.Ev, Loader.wordAcc, Loader.lacc, Loc.at] at hev <;>
    (try split at hev) <;> (try obtain ⟨_, -, rfl, -⟩ := hev) <;> simp_all

private theorem epi_rd {g pc : Nat} {d : Epilogue.D} {a : Acc} {bs : List (Option Byte)}
    (hev : Epilogue.Ev p L g d ⟨pc, .rd a bs⟩) : a.loc.space ≠ .shared := by
  rcases d with ⟨s⟩
  cases s <;> simp [Epilogue.Ev, Epilogue.wordAcc, globalLoc] at hev <;>
    (try obtain ⟨_, -, rfl, -⟩ := hev) <;> simp_all

private theorem mma_site {g pc : Nat} {d : Mma.D} {a : Acc} {bs : List (Option Byte)}
    (hev : Mma.Ev p L g d ⟨pc, .rd a bs⟩) (hsp : a.loc.space = .shared) :
    d.site = .ldAlloc := by
  obtain ⟨s, v⟩ := d
  cases s <;> simp [Mma.Ev, Mma.wordAcc, globalLoc] at hev <;>
    (try obtain ⟨_, -, rfl, -⟩ := hev) <;> simp_all

/-! ## Size and alignment of a direct weak load -/

private theorem bind_ok {α β ε : Type} {x : Except ε α} {f : α → Except ε β} {b : β}
    (h : (x >>= f) = .ok b) : ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x with
  | error e => cases h
  | ok a => exact ⟨a, rfl, h⟩

/-- A non-UB read of a direct weak load of `w`-bit elements reads `w / 8` aligned bytes. -/
private theorem load_acc {A : List Assumption} {g pc epc base bw : Nat} {t : TState}
    {ma : MemAccess} {sp : Space} {acc : Acc} {bs : List (Option Byte)} {o : Option TState}
    (hr : ma.rule = some .threadAccess) (hl : ma.locSpace? = some sp)
    (hb : ma.addr.base = .reg base bw) (hk : ma.kind = .load) (hs : ma.sem = .weak)
    (hf : Fires pc (eventTmpl A L g t (.mem ma)) ⟨epc, .rd acc bs⟩ o) :
    acc.size = ma.elem.width / 8 ∧ acc.loc.addr % (ma.elem.width / 8) = 0 := by
  change Fires pc (memTmpl A L g t ma) _ o at hf
  rw [memTmpl_direct_weakLoad hr hl hb hk hs] at hf
  obtain ⟨k', hm⟩ := V5.Domain.fires_read_tmpl hf
  unfold loadTmpl at hm
  split at hm
  · cases hm
  · rename_i a ha
    have hacc : a = acc := by
      repeat' (first | split at hm | (cases hm; done))
      all_goals first | (cases hm; done) | (simp only [Tmpl.read.injEq] at hm; exact hm.1)
    subst hacc
    obtain ⟨loc, -, he⟩ := bind_ok ha
    unfold elemAcc at he
    split at he
    · cases he
    · rename_i hal
      simp only [pure, Except.pure, Except.ok.injEq] at he
      subst he
      refine ⟨rfl, ?_⟩
      simp only [Loc.at]
      have h0 : loc.addr % (ma.elem.width / 8 * ma.regs.length) = 0 := by
        simp only [not_or] at hal; exact Classical.not_not.mp hal.2
      rw [Nat.add_mul_mod_self_left, ← Nat.mod_mul_right_mod, h0, Nat.zero_mod]

/-! ## The softmax Bias loads -/

/-- A direct weak 32-bit shared load. -/
private def bldOk : Option Instr → Bool
  | some ⟨_, .mem ma⟩ => decide (ma.rule = some .threadAccess) &&
      decide (ma.locSpace? = some .shared) &&
      (match ma.addr.base with | .reg _ _ => true | _ => false) && decide (ma.kind = .load) &&
      decide (ma.sem = .weak) && decide (ma.elem.width = 32)
  | _ => false

private theorem bld_check : (List.finRange 16).all (fun c =>
    bldOk kernel.code[(Softmax.Site.bld false c).pc]? &&
      bldOk kernel.code[(Softmax.Site.bld true c).pc]?) = true := by kernel_rfl

private theorem bld_ok (b : Bool) (c : Fin 16) :
    bldOk kernel.code[(Softmax.Site.bld b c).pc]? = true := by
  have h := List.all_eq_true.mp bld_check c (List.mem_finRange c)
  simp only [Bool.and_eq_true] at h
  cases b
  · exact h.1
  · exact h.2

/-- A Bias load reads four 4-aligned bytes. -/
private theorem bld_acc {g pc epc : Nat} {t : TState} {ins : Instr} {acc : Acc}
    {bs : List (Option Byte)} {o : Option TState} {b : Bool} {c : Fin 16}
    (hpc : pc = (Softmax.Site.bld b c).pc) (hc : kernel.code[pc]? = some ins)
    (hf : Fires pc (eventTmpl Assumptions.all L g t ins.op) ⟨epc, .rd acc bs⟩ o) :
    acc.size = 4 ∧ acc.loc.addr % 4 = 0 := by
  have h := bld_ok b c
  rw [← hpc, hc] at h
  obtain ⟨gd, op⟩ := ins
  cases op <;> simp only [bldOk, Bool.false_eq_true] at h
  rename_i ma
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨hr, hl⟩, hb⟩, hk⟩, hs⟩, hw⟩ := h
  revert hb
  cases hbase : ma.addr.base <;> intro hb <;> simp only [Bool.false_eq_true] at hb
  have := load_acc hr hl hbase hk hs hf
  rw [hw] at this
  exact this

/-! ## Per role -/

section Roles
variable (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
  (htr : V5.Frame.Tracked (Thread.ctl p L) X)
include hp hX htr

private theorem soft_rd {g k pc : Nat} {a : Acc} {bs : List (Option Byte)}
    (hg : g < L.threads) (hw : Iface.warp L g < 8) (he : At X g k ⟨pc, .rd a bs⟩)
    (hsp : a.loc.space = .shared) : BiasRdAt L g a := by
  have hub : ∀ f, (Event.mk pc (.rd a bs)).kind ≠ .ub f := fun f h => by cases h
  obtain ⟨d, hσ⟩ := TraceSoft.soft_state hp hX htr hw he hub (by simp)
  obtain ⟨hE, -⟩ := TraceSoft.ev_at hp hX hg he hub hσ
  have hx := TraceSoft.evX_at hp hX hg hw he hub hσ
  rcases TraceSoft.rd_site hE rfl with ⟨b, c, hs⟩ | ⟨s, hs⟩ | hs | hs | hs
  · simp only [TraceSoft.EvX, hs] at hx
    obtain ⟨a', bs', hk', -, h2⟩ := hx
    simp only [Kind.rd.injEq] at hk'
    obtain ⟨rfl, rfl⟩ := hk'
    obtain ⟨t, ins, o, -, -, hc, hf⟩ := Thread.fires hp hX he hub hσ
    obtain ⟨hsz, hal⟩ := bld_acc (show d.site.pc = _ by rw [hs]) hc hf
    have hsh := hp.shared
    obtain ⟨-, hcta, hin⟩ := h2
    simp only [Sh.base, Sh.size, reduceCtorEq, false_and, or_false] at hin
    refine ⟨hsz, hsp, hcta, ?_, ?_⟩ <;> simp only [softStage] <;> omega
  all_goals
    simp only [TraceSoft.EvX, hs] at hx
    obtain ⟨a', bs', hk', h1⟩ := hx
    simp only [Kind.rd.injEq] at hk'
    rw [hk'.1, h1] at hsp; cases hsp

private theorem soft_wr {g k pc : Nat} {a : Acc} {bs : List Byte}
    (hg : g < L.threads) (hw : Iface.warp L g < 8) (he : At X g k ⟨pc, .wr a bs⟩) :
    StatWrAt L g a := by
  have hub : ∀ f, (Event.mk pc (.wr a bs)).kind ≠ .ub f := fun f h => by cases h
  obtain ⟨d, hσ⟩ := TraceSoft.soft_state hp hX htr hw he hub (by simp)
  obtain ⟨hE, -⟩ := TraceSoft.ev_at hp hX hg he hub hσ
  have hx := TraceSoft.evX_at hp hX hg hw he hub hσ
  rcases TraceSoft.wr_site hE rfl with ⟨pl, hs⟩ | ⟨j, hs⟩
  · simp only [TraceSoft.EvX, hs] at hx
    obtain ⟨a', bs', hk', hl, hsz⟩ := hx
    simp only [Kind.wr.injEq] at hk'
    obtain ⟨rfl, rfl⟩ := hk'
    exact ⟨hsz, 0, by decide, hl⟩
  · simp only [TraceSoft.EvX, hs] at hx
    obtain ⟨a', bs', hk', hl, hsz⟩ := hx
    simp only [Kind.wr.injEq] at hk'
    obtain ⟨rfl, rfl⟩ := hk'
    exact ⟨hsz, j.val, j.isLt, hl⟩

private theorem corr_rd {g k pc : Nat} {a : Acc} {bs : List (Option Byte)}
    (hw : IsCorr L g) (he : At X g k ⟨pc, .rd a bs⟩) (hsp : a.loc.space = .shared) :
    StatRdAt L g a := by
  obtain ⟨d, t, ins, o, -, -, hev, hat, hinv, hc, hf⟩ :=
    TraceCorr.mem_fires hp hX htr hw he (.inl ⟨_, _, rfl⟩)
  rcases TraceCorr.rd_site hev with hs | ⟨st, hs⟩
  · obtain ⟨bs', h⟩ := TraceCorrSite.ev_scan hat hinv hc hf (by simp) hs
    simp only [Kind.rd.injEq] at h
    obtain ⟨rfl, -⟩ := h
    cases hsp
  · obtain ⟨bs', h⟩ := TraceCorrSite.ev_stat hp hat hinv hc hf (by simp) hs
    simp only [statRd, Kind.rd.injEq] at h
    obtain ⟨rfl, -⟩ := h
    have hn : TraceCorrSite.statN d.site ≤ 1 := by
      rcases hs with h | h | h <;> rw [h] <;> simp [TraceCorrSite.statN]
    exact ⟨rfl, st.val, st.isLt, _, by omega, rfl⟩

private theorem corr_wr {g k pc : Nat} {a : Acc} {bs : List Byte}
    (hw : IsCorr L g) (he : At X g k ⟨pc, .wr a bs⟩) (hsp : a.loc.space = .shared) :
    ∃ st, FstAt L g st a := by
  obtain ⟨d, t, ins, o, -, -, hev, hat, hinv, hc, hf⟩ :=
    TraceCorr.mem_fires hp hX htr hw he (.inr ⟨_, _, rfl⟩)
  rcases TraceCorr.wr_site hev with ⟨st, j, h, hs⟩ | ⟨h, hs⟩
  · obtain ⟨bs', hk⟩ := TraceCorrSite.ev_fst hp hat hc hf (by simp) hs
    simp only [Kind.wr.injEq] at hk
    obtain ⟨rfl, -⟩ := hk
    have hr : row L g < 128 := Nat.mod_lt _ (by decide)
    have hkk := d.k.isLt
    have hj := j.isLt
    have hh := h.isLt
    have hst := st.isLt
    have hx : (8 * j.val + 4 * h.val + d.k.val) % 32 / 4 ^^^ row L g % 8 < 8 :=
      Nat.xor_lt_two_pow (n := 3) (by omega) (by omega)
    refine ⟨st, rfl, (8 * j.val + 4 * h.val + d.k.val) / 32, by omega,
      16 * ((8 * j.val + 4 * h.val + d.k.val) % 32 / 4 ^^^ row L g % 8) +
        4 * ((8 * j.val + 4 * h.val + d.k.val) % 4), by omega, ?_⟩
    simp only [stageLoc, Sh.base, Loc.mk.injEq, true_and]
    omega
  · obtain ⟨bs', hk⟩ := TraceCorrSite.ev_lse hat hinv hc hf (by simp) hs
    simp only [Kind.wr.injEq] at hk
    obtain ⟨rfl, -⟩ := hk
    cases hsp

private theorem mma_rd {g k pc : Nat} {a : Acc} {bs : List (Option Byte)}
    (hg : g < L.threads) (hm : IsMma L g) (he : At X g k ⟨pc, .rd a bs⟩)
    (hsp : a.loc.space = .shared) : AllocAt L g a := by
  have hub : ∀ f, (Event.mk pc (.rd a bs)).kind ≠ .ub f := fun f h => by cases h
  obtain ⟨-, d, hσ⟩ := TraceMma.in_mma hp hX htr hg hm he hub rfl
  rcases TraceMma.role_event hp hX hσ he hub with ⟨s, rfl, h⟩ | ⟨c, rfl, hev⟩
  · rcases h with ⟨-, _, _, _, h⟩ | ⟨-, ⟨_, _, _, h⟩ | ⟨_, _, h⟩⟩ <;> cases h
  · have hs := mma_site hev hsp
    obtain ⟨t, ins, o, hat, -, hc, hf⟩ := Thread.fires hp hX he hub hσ
    obtain ⟨ra, bs', hk, hloc, hsz⟩ := TraceMma.ldAlloc_event hp hat hc hf hs
    simp only [Kind.rd.injEq] at hk
    obtain ⟨rfl, -⟩ := hk
    exact ⟨hsz, hloc⟩

private theorem mma_wr {g k pc : Nat} {a : Acc} {bs : List Byte}
    (hg : g < L.threads) (hm : IsMma L g) (he : At X g k ⟨pc, .wr a bs⟩) : AllocAt L g a := by
  have hub : ∀ f, (Event.mk pc (.wr a bs)).kind ≠ .ub f := fun f h => by cases h
  obtain ⟨-, d, hσ⟩ := TraceMma.in_mma hp hX htr hg hm he hub rfl
  have hk : k ≤ (X.tr g).length := (List.getElem?_eq_some_iff.mp he).1.le
  rcases TraceMma.role_event hp hX hσ he hub with ⟨s, rfl, -⟩ | ⟨c, rfl, hev⟩
  · obtain ⟨t, ins, o, hat, -, hc, hf⟩ := Thread.fires hp hX he hub hσ
    have hx : s.exit = none := by
      cases s <;> first | rfl | exact absurd hσ (fun h => TraceMma.not_enter hk h)
    rcases TraceMma.start_event hp hat hc hf hx with ⟨-, _, h⟩ | ⟨-, h⟩ | ⟨-, bs', h⟩
    · cases h
    · cases h
    · simp only [Event.mk.injEq, Kind.wr.injEq] at h
      obtain ⟨-, rfl, -⟩ := h
      exact ⟨rfl, rfl⟩
  · have := TraceMma.ev_kind hev
    simp [TraceMma.CodeKind] at this

omit hX htr in
private theorem warp_lt (g : Nat) : Thread.warp L g < 16 := by
  have hb := hp.block
  have := Nat.mod_lt g (show 0 < L.block by omega)
  unfold Thread.warp; omega

omit htr in
private theorem not_start {g k : Nat} {e : Event} (hg : g < L.threads) (he : At X g k e)
    (hub : ∀ f, e.kind ≠ .ub f) (hs : InStart p L X g k)
    (hk : (∃ a bs, e.kind = .rd a bs) ∨ ∃ a bs, e.kind = .wr a bs) : False := by
  rcases TraceStart.start_kind hp hX hg he hub hs with
    ⟨_, _, _, _, _, _, h⟩ | ⟨_, _, h⟩ | ⟨_, h, -⟩ | h | h <;>
    rcases hk with ⟨_, _, h'⟩ | ⟨_, _, h'⟩ <;> rw [h] at h' <;> cases h'

/-- **`MemEvents.rd_sh`**: the ordinary shared reads are Bias words (softmax), statistics words
(correction) and the allocation word (MMA). -/
theorem rd_sh : ∀ {g k pc a bs}, g < L.threads → At X g k ⟨pc, .rd a bs⟩ →
    a.loc.space = .shared →
    (IsSoft L g ∧ BiasRdAt L g a) ∨ (IsCorr L g ∧ StatRdAt L g a) ∨
      (IsMma L g ∧ AllocAt L g a) := by
  intro g k pc a bs hg he hsp
  have hub : ∀ f, (Event.mk pc (.rd a bs)).kind ≠ .ub f := fun f h => by cases h
  rcases start_or_role hp hX htr he hub with hs | hq
  · exact (not_start hp hX hg he hub hs (.inl ⟨_, _, rfl⟩)).elim
  have hw16 := warp_lt hp g
  cases hr : Role.ofWarp (Thread.warp L g) with
  | softmax =>
    have hw := TraceSoft.ofWarp_soft hr
    exact .inl ⟨hw, soft_rd hp hX htr hg hw he hsp⟩
  | correction =>
    have hw := TraceCorr.isCorr_of hr
    exact .inr (.inl ⟨hw, corr_rd hp hX htr hw he hsp⟩)
  | mma =>
    have hw : IsMma L g := by
      unfold Role.ofWarp at hr; change Thread.warp L g = 12
      split_ifs at hr; omega
    exact .inr (.inr ⟨hw, mma_rd hp hX htr hg hw he hsp⟩)
  | epilogue =>
    rw [hr] at hq
    obtain ⟨-, d, hσ⟩ := hq
    exact absurd hsp (epi_rd (TraceEpi.ev hp hX he hub hσ))
  | loader b =>
    rw [hr] at hq
    obtain ⟨d, -, hEv, -⟩ := TraceLoader.at_ld hp hX hq he hub
    exact absurd hsp (ld_rd hEv)
  | stub r =>
    exfalso; unfold Role.ofWarp at hr; split_ifs at hr; omega

/-- **`MemEvents.wr_sh`**: the ordinary shared writes are statistics words (softmax), final O
words (correction) and the allocation word (MMA). -/
theorem wr_sh : ∀ {g k pc a bs}, g < L.threads → At X g k ⟨pc, .wr a bs⟩ →
    a.loc.space = .shared →
    (IsSoft L g ∧ StatWrAt L g a) ∨ (IsCorr L g ∧ ∃ st, FstAt L g st a) ∨
      (IsMma L g ∧ AllocAt L g a) := by
  intro g k pc a bs hg he hsp
  have hub : ∀ f, (Event.mk pc (.wr a bs)).kind ≠ .ub f := fun f h => by cases h
  rcases start_or_role hp hX htr he hub with hs | hq
  · exact (not_start hp hX hg he hub hs (.inr ⟨_, _, rfl⟩)).elim
  have hw16 := warp_lt hp g
  cases hr : Role.ofWarp (Thread.warp L g) with
  | softmax =>
    have hw := TraceSoft.ofWarp_soft hr
    exact .inl ⟨hw, soft_wr hp hX htr hg hw he⟩
  | correction =>
    have hw := TraceCorr.isCorr_of hr
    exact .inr (.inl ⟨hw, corr_wr hp hX htr hw he hsp⟩)
  | mma =>
    have hw : IsMma L g := by
      unfold Role.ofWarp at hr; change Thread.warp L g = 12
      split_ifs at hr; omega
    exact .inr (.inr ⟨hw, mma_wr hp hX htr hg hw he⟩)
  | epilogue =>
    rw [hr] at hq
    obtain ⟨-, d, hσ⟩ := hq
    have hd := TraceEpi.epiKind (TraceEpi.ev hp hX he hub hσ)
    simp [TraceEpi.EpiKind] at hd
  | loader b =>
    rw [hr] at hq
    obtain ⟨d, -, hEv, -⟩ := TraceLoader.at_ld hp hX hq he hub
    exact absurd hsp (ld_wr hEv)
  | stub r =>
    exfalso; unfold Role.ofWarp at hr; split_ifs at hr; omega

end Roles

end
end PTX.Kernels.TmlFa4Fwd.Proof.LocalMem.Sh
