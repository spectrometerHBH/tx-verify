-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.TmlFa4Fwd.Proof.Iface.Contract
public import Kernels.TmlFa4Fwd.Proof.Lib.Static
public import Kernels.TmlFa4Fwd.Proof.Ref.TraceScanEpi
public import Kernels.TmlFa4Fwd.Proof.Ref.TraceSoftScan
public import Lemmas.Tensor.TensorMulticast
public import Lemmas.V5.Domain.Ops
public import Lemmas.Protocol.ObjectSource
public import Lemmas.Protocol.Region
public import Lemmas.Protocol.RegionOrder
public import Lemmas.Tensor.TensorCopy
public import Kernels.TmlFa4Fwd.Proof.Ref.LocalMem
public import Kernels.TmlFa4Fwd.Proof.Ref.LocalUb
public import Kernels.TmlFa4Fwd.Proof.Ref.Tiles
public import Kernels.TmlFa4Fwd.Proof.Protocol.Values.OutRoute
import Kernels.TmlFa4Fwd.Proof.Cert.Shard6
import Tactics.KernelRfl
import Kernels.TmlFa4Fwd.Assumptions.Transparency
public import Lemmas.Register.RegisterFrame
public import Lemmas.V5.Domain.WarpUniform

public section

/-! # Local safety and the asynchronous obligations' static facts (`Ref/Local.lean`)

The classes of `Unsafe` that the decoded program or one thread decides (`Iface.LocalSafety`) and
the machine and static facts of the asynchronous obligations (`Iface.AsyncFacts`).

* Decided by the decoded program alone (`Lib/Static.lean` and the scans below): no cluster
  launch control, no cluster barrier, no warp matrix instruction, single-CTA commits, canonical
  polls, plain tile tensor stores and whole `cp.async` copies (no reduction), no releasing write,
  no read-modify-write, no thread fence, no `cp.async.wait_group`.
* From the launch (`Pre`): the tensor maps of the tensor loads (the Q and Bias maps: valid,
  zero-filled BF16, backed when large), the O and LSE regions apart from the inputs
  (`outputs_pinned`).
* From premises the thread layer proves elsewhere (named structures below, with their provers):
  the global write frame (`Iface.MemEvents.wr_global`), the maps of the tensor loads
  (`Iface.LdValues.tma_map`), the inputs the copies read (`CopyInputs`, `TensorInputs`), the
  sites of the LSE stores (`LseSites`), the CTAs of the shared uses (`OwnFacts`), and the
  thread-machine classes `noUb`, `noUnalloc`, `noAligned`, `noWarpDivergent` (`ThreadClasses`). -/

namespace PTX.Kernels.TmlFa4Fwd.Proof.Local
open PTX PTX.V5 PTX.V5.Core PTX.V5.Domain PTX.V5.Cert TensorDescriptor
open PTX.Kernels.TmlFa4Fwd.Proof.Iface (MemEvents LocalSafety AsyncFacts CpSrc IsCorr At)

noncomputable section

variable {p : Params} {L : Launch} {m : Mem0} {X : Execution}

/-! ## Static classes -/

section Static
variable (hX : Consistent L kernel Assumptions.all m X)
include hX

/-- **ERR-POLL-SHAPE**: every poll is a canonical spin. -/
theorem noPollShape : ¬ PollShapeUnsafe kernel X := by
  rintro ⟨i, pc, mb, q, ok, acq, sc, he, hn, -⟩
  exact hn (poll_canonical hX he)

/-- **ERR-REDUCTION-NO-RULE**: the tensor stores are plain tile writes and the `cp.async` copies
are whole copies. -/
theorem noTensorStore : ¬ TensorStoreUnsafe Assumptions.all X := by
  rintro (⟨i, o, red, -, -, ho, hRed, -⟩ | hCopy)
  · obtain ⟨⟨address, hi⟩, -⟩ := hX.store i o ho
    change o.spec.reduce = some red at hRed
    rw [(actualTensorStoreForm hX hi).2.2] at hRed
    cases hRed
  · refine TensorStore.not_copyReduceNoRule_of_none (fun i s hi r hr => ?_) hCopy
    rw [(actualCopyShape hX hi).whole] at hr
    cases hr

end Static

/-! ## The tensor maps -/

/-- A tensor load instruction of the code: unicast, in tile mode. -/
private def plainLoad : Op → Bool
  | .cpTensor _ _ _ _ _ _ _ _ none .tile _ => true
  | .cpTensor .. => false
  | _ => true

private theorem plainLoadCode : kernel.code.all (fun ins => plainLoad ins.op) = true := by
  kernel_rfl

/-- A tensor store instruction of the code is in tile mode. -/
private def tileStore : Op → Bool
  | .cpTensorStore _ _ _ _ _ .tile _ => true
  | .cpTensorStore .. => false
  | _ => true

private theorem tileStoreCode : kernel.code.all (fun ins => tileStore ins.op) = true := by
  kernel_rfl

/-- **A tensor load uses the launch's map at its address**, in tile mode. -/
theorem load_map (hX : Consistent L kernel Assumptions.all m X) {i : EvId} {pc a : Nat}
    {s : TensorCopy.Spec} (he : X.get i = some ⟨pc, .tensorIssue a s⟩) :
    ∃ d, L.tensorMaps a = some ⟨s.outer, d⟩ ∧ TensorDescriptor.Valid d ∧ s.descriptor = d := by
  rcases get_source hX he with ⟨_, hu⟩ | ⟨t, ins, _, _, hCode, hf⟩
  · cases hu
  have hcls := fires_eventClass hf
  have hn := List.all_eq_true.mp plainLoadCode ins (List.mem_of_getElem? hCode)
  cases hOp : ins.op with
  | cpTensor ca group dst off map coord mb moff mask mode policy =>
    rw [hOp] at hf hn
    cases mask with
    | some _ => simp [plainLoad] at hn
    | none =>
      cases mode with
      | fourRows => simp [plainLoad] at hn
      | tile =>
        change Fires _ (tensorTmpl L i.1 t
          (.cpTensor ca group dst off map coord mb moff none .tile policy)) _ _ at hf
        simp only [tensorTmpl, ofExec, bind, Except.bind, pure, Except.pure] at hf
        rcases hpol : cachePolicyRead L i.1 t policy with f | u
        · simp [hpol, Fires] at hf
        rcases hc : tensorLoadCopy L i.1 t ca group dst off map coord mb moff .tile with
          f | ⟨a', s'⟩
        · simp [hpol, hc, Fires] at hf
        by_cases hr : TensorRoute L (i.1 / L.block) s'.clusterAddress s'.group s'.sharedBase
            s'.mbar
        · simp only [hpol, hc, hr, Fires] at hf
          simp only [ite_true] at hf
          obtain ⟨hev, -⟩ := hf
          simp only [Event.mk.injEq, Kind.tensorIssue.injEq] at hev
          obtain ⟨-, rfl, rfl⟩ := hev
          obtain ⟨-, -, d, hd, hv, hdesc, -⟩ := tensorLoadCopy_ok hc
          exact ⟨d, hd, hv, hdesc⟩
        · simp [hpol, hc, hr, Fires, throw, throwThe, MonadExceptOf.throw] at hf
  | mem ma => cases hk : ma.kind <;> simp [hOp, hk, opEventClass, EventInClass] at hcls
  | fence f => cases f <;> simp [hOp, opEventClass, EventInClass] at hcls
  | warp w =>
    cases hw : w.kind with
    | vote vm _ => cases vm <;> simp [hOp, hw, opEventClass, EventInClass] at hcls
    | _ => simp [hOp, hw, opEventClass, EventInClass] at hcls
  | _ => simp [hOp, opEventClass, EventInClass] at hcls

/-- **A tensor store uses the launch's map at its address**, in tile mode. -/
theorem store_map (hX : Consistent L kernel Assumptions.all m X) {i : EvId} {pc a : Nat}
    {s : TensorStore.Spec} (he : X.get i = some ⟨pc, .tensorStore a s⟩) :
    ∃ d, L.tensorMaps a = some ⟨s.outer, d⟩ ∧ s.descriptor = d := by
  rcases get_source hX he with ⟨_, hu⟩ | ⟨t, ins, _, _, hCode, hf⟩
  · cases hu
  have hop := Domain.fires_tensorStore_op hf rfl
  have hn := List.all_eq_true.mp tileStoreCode ins (List.mem_of_getElem? hCode)
  cases hOp : ins.op <;> simp only [hOp, Domain.tensorStoreOp, Bool.false_eq_true] at hop
  case cpTensorStore map cs src off policy mode reduce =>
    rw [hOp] at hf hn
    cases mode with
    | fourRows => simp [tileStore] at hn
    | tile =>
      obtain ⟨-, ⟨d, hd, hdesc⟩, -⟩ := fires_cpTensorStore_spec hf a s rfl
      exact ⟨d, hd, hdesc⟩

/-- The map addresses of the tensor loads and stores (`Iface.LdValues.tma_map`,
`Iface.EpiValues.map` with `Iface.MemEvents.store_epi`). -/
structure TmaMaps (p : Params) (X : Execution) : Prop where
  load : ∀ {i a} {s : TensorCopy.Spec}, X.TensorIssue i a s →
    a = p.qMapAddress ∨ a = p.biasMapAddress
  store : ∀ {i a} {s : TensorStore.Spec}, X.TensorStoreIssue i a s → a = p.oMapAddress

/-- The maps from the loader's and the output warp's value facts. -/
theorem tmaMaps_of (hX : Consistent L kernel Assumptions.all m X) {T : Iface.TileMap}
    (hld : Iface.LdValues p L X T) (hepi : Iface.EpiValues p L X T) (hmem : MemEvents p L X) :
    TmaMaps p X where
  load := fun ⟨_, he⟩ => hld.tma_map (Proof.event_thread_lt hX he) he rfl
  store := fun ⟨_, he⟩ => hepi.map (Proof.event_thread_lt hX he)
    (hmem.store_epi (Proof.event_thread_lt hX he) he) he rfl

/-- A launch map's descriptor, read off the binding. -/
private theorem map_desc {a o : Nat} {d : Descriptor o} {o' : Nat} {d' : Descriptor o'}
    (h1 : L.tensorMaps a = some ⟨o, d⟩) (h2 : L.tensorMaps a = some ⟨o', d'⟩) :
    d.fill = d'.fill ∧ d.format = d'.format ∧ d.allocationClass = d'.allocationClass ∧
      d.base = d'.base := by
  have h := Option.some.inj (h1.symm.trans h2)
  cases h
  exact ⟨rfl, rfl, rfl, rfl⟩

private theorem map_bytes {a o : Nat} {d : Descriptor o} {o' : Nat} {d' : Descriptor o'}
    (h1 : L.tensorMaps a = some ⟨o, d⟩) (h2 : L.tensorMaps a = some ⟨o', d'⟩) :
    TensorTransfer.bytes d = TensorTransfer.bytes d' := by
  have h := Option.some.inj (h1.symm.trans h2)
  cases h
  rfl

/-- **The descriptor of a tensor load** is the Q or Bias map's. -/
theorem load_desc (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (hT : TmaMaps p X) {i : EvId} {a : Nat} {s : TensorCopy.Spec} (hi : X.TensorIssue i a s) :
    TensorDescriptor.Valid s.descriptor ∧ s.descriptor.fill = .zero ∧
      s.descriptor.format = .bf16 ∧
      (s.descriptor.allocationClass = .large → TensorLargeBacking L m s.descriptor.base) := by
  obtain ⟨pc, he⟩ := id hi
  obtain ⟨d, hd, hv, rfl⟩ := load_map hX he
  rcases hT.load hi with rfl | rfl
  · obtain ⟨-, -, -, hq, -, hb⟩ := hp.maps 9 p.qMapAddress ⟨2, p.qMap⟩ (by simp)
    obtain ⟨h1, h2, h3, h4⟩ := map_desc hd hq
    refine ⟨hv, h1.trans rfl, h2.trans rfl, fun hl => ?_⟩
    rw [h4]; exact hb (h3 ▸ hl)
  · obtain ⟨-, -, -, hq, -, hb⟩ := hp.maps 11 p.biasMapAddress ⟨2, p.biasMap⟩ (by simp)
    obtain ⟨h1, h2, h3, h4⟩ := map_desc hd hq
    refine ⟨hv, h1.trans rfl, h2.trans rfl, fun hl => ?_⟩
    rw [h4]; exact hb (h3 ▸ hl)

/-- **ERR-TENSOR-FILL-VALUE**: a tensor load writes a copied byte or a BF16 zero. -/
theorem noTensor (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (hT : TmaMaps p X) : ¬ TensorUnsafe X := by
  rintro ⟨i, o, slot, content, ho, hw, hBad⟩
  obtain ⟨⟨address, hi⟩, hok, -⟩ := hX.tensor i o ho
  obtain ⟨-, hFill, hFormat, -⟩ := load_desc hp hX hT hi
  have he := hok.writes slot content hw
  unfold TensorCopy.source at he
  cases hLoc : o.spec.globalAddress slot with
  | none =>
    simp only [hLoc, hFill, hFormat] at he
    subst content
    simp [TensorCopy.Content.byte, TensorCopy.zeroValue] at hBad
  | some a =>
    rw [hLoc] at he
    obtain ⟨b, -, rfl⟩ := he
    cases hBad

/-- **ERR-TENSOR-LARGE-OOB**: the maps of the loads and stores have the launch's backing, and
there is no tensor prefetch. -/
theorem noTensorAllocation (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (hT : TmaMaps p X) : ¬ TensorAllocationUnsafe L m X := by
  rintro ⟨i, ⟨address, s, hi, hBad⟩ | ⟨address, s, hi, hBad⟩ | ⟨address, s, hi, -⟩⟩
  · exact hBad.2.2 ((load_desc hp hX hT hi).2.2.2 hBad.1)
  · obtain ⟨pc, he⟩ := id hi
    obtain ⟨d, hd, hdesc⟩ := store_map hX he
    rw [hT.store hi] at hd
    obtain ⟨-, -, -, hq, -, hb⟩ := hp.maps 10 p.oMapAddress ⟨3, p.oMap⟩ (by simp)
    obtain ⟨-, -, h3, h4⟩ := map_desc hd hq
    apply hBad.2.2
    have hl := hBad.1
    change s.descriptor.allocationClass = .large at hl
    rw [hdesc] at hl ⊢
    rw [h4]; exact hb (h3 ▸ hl)
  · exact noTensorPrefetch hX hi

/-! ## The input frame -/

private theorem leByte_inj {n x y : Nat} (hx : x < 256 ^ n) (hy : y < 256 ^ n)
    (h : ∀ k < n, leByte x k = leByte y k) : x = y := by
  have key : ∀ j ≤ n, x % 256 ^ j = y % 256 ^ j := by
    intro j
    induction j with
    | zero => intro _; simp only [pow_zero, Nat.mod_one]
    | succ j ih =>
      intro hj
      have hk := congrArg BitVec.toNat (h j (by omega))
      simp only [leByte, BitVec.toNat_ofNat] at hk
      rw [Nat.mod_pow_succ, Nat.mod_pow_succ, ih (by omega), hk]
  have := key n le_rfl
  rwa [Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at this

private theorem ofNat64_inj {x y : Nat} (hx : x < 2 ^ 64) (hy : y < 2 ^ 64)
    (h : BitVec.ofNat 64 x = BitVec.ofNat 64 y) : x = y := by
  have := congrArg BitVec.toNat h
  simp only [BitVec.toNat_ofNat] at this
  rwa [Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at this

private theorem scalar_eq {p P : Params} (hp : Pre p L m) (hP : Pre P L m) {i : Nat}
    {f : Params → Nat} (hpi : (i, f p) ∈ p.scalarWords) (hPi : (i, f P) ∈ P.scalarWords) :
    f P = f p := by
  obtain ⟨hlt, hv⟩ := hp.values _ hpi
  obtain ⟨hLt, hV⟩ := hP.values _ hPi
  exact ofNat64_inj (by omega) (by omega) (Option.some.inj (hV.symm.trans hv))

private theorem object_eq {p P : Params} (hp : Pre p L m) (hP : Pre P L m) {i off bytes : Nat}
    {f : Params → Nat} (hpi : (i, off, bytes, f p) ∈ p.objectWords)
    (hPi : (i, off, bytes, f P) ∈ P.objectWords) : f P = f p := by
  obtain ⟨hlt, hv⟩ := hp.objectBytes _ _ _ _ hpi
  obtain ⟨hLt, hV⟩ := hP.objectBytes _ _ _ _ hPi
  exact leByte_inj hLt hlt fun k hk => Option.some.inj ((hV k hk).symm.trans (hv k hk))

private theorem map_eq {p P : Params} (hp : Pre p L m) (hP : Pre P L m) {i outer : Nat}
    {f : Params → Nat} {d : Params → Descriptor outer}
    (hpi : (i, f p, (⟨outer, d p⟩ : (outer : Nat) × Descriptor outer)) ∈
      [(9, p.qMapAddress, ⟨2, p.qMap⟩), (10, p.oMapAddress, ⟨3, p.oMap⟩),
        (11, p.biasMapAddress, ⟨2, p.biasMap⟩)])
    (hPi : (i, f P, (⟨outer, d P⟩ : (outer : Nat) × Descriptor outer)) ∈
      [(9, P.qMapAddress, ⟨2, P.qMap⟩), (10, P.oMapAddress, ⟨3, P.oMap⟩),
        (11, P.biasMapAddress, ⟨2, P.biasMap⟩)]) :
    d P = d p := by
  obtain ⟨hpo, -, -, hpt, -⟩ := hp.maps _ _ _ hpi
  obtain ⟨hPo, -, -, hPt, -⟩ := hP.maps _ _ _ hPi
  have hAddr : f P = f p := by
    have := hPo.symm.trans hpo
    simp only [Option.some.injEq, Prod.mk.injEq] at this
    exact this.2
  rw [hAddr] at hPt
  have hSig := Option.some.inj (hPt.symm.trans hpt)
  exact eq_of_heq (Sigma.mk.inj hSig).2

/-- **The O and LSE regions are fixed by the launch** (old `Lib/OutputGeom.outputs_pinned`). -/
theorem outputs_pinned {p P : Params} (hp : Pre p L m) (hP : Pre P L m) :
    P.oRegion = p.oRegion ∧ P.lseRegion = p.lseRegion := by
  have hHeads : P.heads = p.heads :=
    scalar_eq (i := 17) (f := Params.heads) hp hP (by simp [Params.scalarWords])
      (by simp [Params.scalarWords])
  have hQ : P.qMap = p.qMap :=
    map_eq (i := 9) (f := Params.qMapAddress) (d := Params.qMap) hp hP (by simp) (by simp)
  have hO : P.oMap = p.oMap :=
    map_eq (i := 10) (f := Params.oMapAddress) (d := Params.oMap) hp hP (by simp) (by simp)
  have hTotal : P.totalQ = p.totalQ := congrArg (fun d : Descriptor 2 => d.extent 1) hQ
  have hBase : P.oBase = p.oBase := by
    have h := congrArg Descriptor.base hO
    simp only [Params.oMap] at h
    have := hp.raggedBase
    have := hP.raggedBase
    rw [hHeads] at h
    omega
  have hLse : P.lseBase = p.lseBase :=
    object_eq (i := 4) (off := 0) (bytes := 8) (f := Params.lseBase) hp hP
      (by simp [Params.objectWords]) (by simp [Params.objectWords])
  have hStride : P.lseStride = p.lseStride :=
    object_eq (i := 4) (off := 16) (bytes := 8) (f := Params.lseStride) hp hP
      (by simp [Params.objectWords]) (by simp [Params.objectWords])
  simp only [Params.oRegion, Params.lseRegion, hHeads, hTotal, hBase, hLse, hStride, and_self]

/-- **No write of the execution touches an input byte**: every global write is of the output or
the LSE (`Iface.MemEvents.wr_global`), and the launch keeps them apart from the inputs of every
parameter set it satisfies. -/
theorem noInputWrite (hp : Pre p L m) (hmem : MemEvents p L X) :
    ¬ Assumptions.inputReadOnly.ub L m X := by
  rintro ⟨w, a, l, hw, hc, P, hP, r, hr, hl⟩
  have hsp : a.loc.space = .global := hc.1.symm.trans hl.1
  obtain ⟨hO, hL⟩ := outputs_pinned hp hP
  obtain ⟨-, hsep⟩ := hP.separate
  obtain ⟨h1, h2⟩ := hsep r hr
  obtain ⟨-, -, hl3, hl4⟩ := hl
  rcases hmem.wr_global hw hsp hc with ⟨-, -, ho3, ho4⟩ | ⟨-, -, ho3, ho4⟩
  · rw [← hO] at ho3 ho4
    unfold Region.Apart at h1
    omega
  · rw [← hL] at ho3 ho4
    unfold Region.Apart at h2
    omega

/-- No write covers a byte of an input array. -/
@[expose] def InputsUnwritten (p : Params) (X : Execution) : Prop :=
  ∀ r ∈ p.inputRegions, ∀ l, r.Contains l → ∀ w a bs, X.MemWrites w a bs → ¬ a.Covers l

theorem inputsUnwritten (hp : Pre p L m) (h : ¬ Assumptions.inputReadOnly.ub L m X) :
    InputsUnwritten p X :=
  fun r hr l hl w a _ hw hc => h ⟨w, a, l, hw.intent, hc, p, hp, r, hr, hl⟩

/-- **The kernel assumptions' undefined behaviour** does not occur: only the read-only input
assumption has one, and no write touches an input. -/
theorem noAssume (hp : Pre p L m) (hmem : MemEvents p L X) :
    ∀ a ∈ Assumptions.all, ¬ a.ub L m X :=
  fun a ha hu => noAssumptionUb (noInputWrite hp hmem) ⟨a, ha, hu⟩

/-! ## The MMAs -/

open TcMma in
/-- **The spec of an MMA** (`Iface.MmaFacts.mma`): a QK MMA into stage `st`'s scores with both
operands in shared memory, or a PV MMA into stage `st`'s output with A in stage `st`'s
probabilities, both of the issuing CTA. -/
theorem mma_spec (hX : Consistent L kernel Assumptions.all m X) (hm : Iface.MmaFacts L X)
    {i : EvId} {d : Nat} {s : OperandSpec} {acc : Bool} {mask : List Nat}
    (hi : X.MmaIssue i d s acc mask) :
    s.lowCta = i.1 / L.block ∧ s.highCta = i.1 / L.block ∧ ∃ st < 2,
      (d = 128 * st ∧ s.descriptor = Tm.qkDsc ∧ s.aTmem = none) ∨
      (d = 256 + 128 * st ∧ s.descriptor = Tm.pvDsc ∧
        ∃ j < 8, s.aTmem = some (128 * st + 64 + 8 * j)) := by
  obtain ⟨pc, he⟩ := id hi
  have hg := Proof.event_thread_lt hX he
  have hmma := hm.mma_role hg he rfl
  obtain ⟨st, hst, u, j, h | h⟩ := hm.mma hg hmma he rfl
  · obtain ⟨pc', da, db, he'⟩ := h.issue
    rw [he] at he'
    simp only [Option.some.injEq, Event.mk.injEq, Kind.tc.injEq, TcKind.mma.injEq] at he'
    obtain ⟨-, rfl, rfl, -, -⟩ := he'
    exact ⟨rfl, rfl, st, hst, .inl ⟨rfl, rfl, rfl⟩⟩
  · obtain ⟨pc', db, he'⟩ := h.issue
    rw [he] at he'
    simp only [Option.some.injEq, Event.mk.injEq, Kind.tc.injEq, TcKind.mma.injEq] at he'
    obtain ⟨-, rfl, rfl, -, -⟩ := he'
    exact ⟨rfl, rfl, st, hst, .inr ⟨rfl, rfl, j.val, j.isLt, rfl⟩⟩

open TcMma in
private theorem pv_aCell {s : OperandSpec} {index : Nat} {cell : Cell} {pos st j : Nat}
    (hD : s.descriptor = Tm.pvDsc) (ha : s.aTmem = some (128 * st + 64 + 8 * j)) (hst : st < 2)
    (hj : j < 8) (h : aCell s index = some (cell, pos)) : cell.column < 256 := by
  unfold aCell at h
  rw [ha] at h
  simp only [Option.bind_some] at h
  split at h
  · simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, -⟩ := h
    have hb : s.descriptor.kind.k * s.descriptor.kind.width = 32 := by rw [hD]; rfl
    simp only [hb]
    have := Nat.mod_lt index (show 0 < 32 by decide)
    omega
  · cases h

open TcMma in
private theorem result_column {s : OperandSpec} {base row col : Nat} {mask : List Nat}
    {cell : Cell} (hD : s.descriptor.m = 128 * s.descriptor.group.size)
    (h : writeCell s base mask row col = some cell) : base % 2 ^ 16 ≤ cell.column := by
  unfold writeCell at h
  simp only [bind, Option.bind] at h
  split at h
  · cases h
  split at h
  · cases h
  rename_i c hc
  simp only at h
  have hcell : c = cell := by
    split at h
    · cases h
    · simp only at h
      split at h
      · exact Option.some.inj h
      · cases h
  subst hcell
  unfold resultCell at hc
  simp only [hD, ↓reduceIte] at hc
  split at hc
  · simp only [Option.some.injEq] at hc
    subst hc
    exact Nat.le_add_right _ _
  · cases hc

/-- **No MMA reads a Tensor Memory A cell its accumulator's MMAs write**: only the PV MMAs read
A from Tensor Memory, below column 256, and they accumulate from column 256. -/
theorem apart (hX : Consistent L kernel Assumptions.all m X) (hm : Iface.MmaFacts L X) :
    TcMma.ATmemApart X := by
  intro j d s acc mask hj index cell pos ha w d' s' acc' mask' row col hw hsame hcell
  obtain ⟨-, -, st, hst, h⟩ := mma_spec hX hm hj
  obtain ⟨-, -, st', hst', h'⟩ := mma_spec hX hm hw
  have hD' : s'.descriptor.m = 128 * s'.descriptor.group.size := by
    rcases h' with ⟨-, hd, -⟩ | ⟨-, hd, -⟩ <;> rw [hd] <;> rfl
  have hle := result_column hD' hcell
  rcases h with ⟨-, -, hn⟩ | ⟨rfl, hd, jj, hjj, hat⟩
  · simp [TcMma.aCell, hn] at ha
  · have hlt := pv_aCell hd hat hst hjj ha
    have hdd := hsame.1
    omega

/-! ## The asynchronous obligations' facts -/

/-- The bytes a `cp.async` copy reads are input bytes with launch values (old `CpInputs`).
Prover: WP2 (`Ref/TraceLoader` / `Ref/ValuesLoader`, the copies' sources through the page
table, old `ld_cp_src`). -/
@[expose] def CopyInputs (p : Params) (m : Mem0) (X : Execution) : Prop :=
  ∀ i s, X.Copy i s → ∀ k < s.src.size, m (s.src.loc.at k) ≠ none ∧
    ∃ r ∈ p.inputRegions, r.Contains (s.src.loc.at k)

/-- The global bytes a tensor load reads are input bytes with launch values (old
`input_source`). Prover: WP2 (`Ref/ValuesLoader`, the Q and Bias boxes). -/
@[expose] def TensorInputs (p : Params) (m : Mem0) (X : Execution) : Prop :=
  ∀ i a s, X.TensorIssue i a s → ∀ slot b, TensorCopy.source s slot = .global b →
    (∃ v, m ⟨.global, 0, b⟩ = some (some v)) ∧ ∃ r ∈ p.inputRegions, r.Contains ⟨.global, 0, b⟩

private theorem noBulkPrefetchCode :
    kernel.code.all (fun ins => !Scan.bulkPrefetchOp ins.op) = true := by
  kernel_rfl

private theorem noAsyncWaitCode : kernel.code.all (fun ins => !Scan.asyncWaitOp ins.op) = true :=
  by kernel_rfl

/-- **The `cp.async` copies' sources**: whole 16-byte copies completing through async groups,
covered by no group wait, reading input bytes that no write covers. -/
theorem cpSrc (hX : Consistent L kernel Assumptions.all m X) (hIn : InputsUnwritten p X)
    (hcp : CopyInputs p m X) : CpSrc m X := by
  intro i s hi
  have hs := actualCopyShape hX hi
  refine ⟨hs.completion, hs.whole, hs.noData, ?_, hs.srcSize, fun k hk => (hcp i s hi k hk).1,
    fun k hk w t bs hw => ?_⟩
  · rintro (mode | _) w hgw
    · exact not_bulkWaitsFor_of_copy hi (by rw [hs.completion]; simp) hgw
    · obtain ⟨pc, n, hget, -⟩ : AsyncGroupWaitsFor X i w := hgw
      exact noAsyncWait_of_scan hX noAsyncWaitCode hget
  · obtain ⟨-, r, hr, hc⟩ := hcp i s hi k hk
    exact hIn r hr _ hc w t bs hw

/-- **The tensor loads' sources**: routed, of a valid map with a nonempty box, reading input bytes
with launch values that no write covers. -/
theorem tensorSources (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (hT : TmaMaps p X) (hIn : InputsUnwritten p X) (ht : TensorInputs p m X) :
    TensorSources L m X := by
  intro i a s hi
  obtain ⟨pc, he⟩ := id hi
  obtain ⟨d, hd, hv, hdesc⟩ := load_map hX he
  refine ⟨actualTensorRoute hX hi, hdesc ▸ hv, ?_, fun slot b hb => ?_⟩
  · rw [hdesc]
    rcases hT.load hi with rfl | rfl
    · obtain ⟨-, -, -, hq, -⟩ := hp.maps 9 p.qMapAddress ⟨2, p.qMap⟩ (by simp)
      rw [map_bytes hd hq]
      simp [TensorTransfer.bytes, Params.qMap, TensorTile.rows, TensorTile.rowsOf,
        TensorTile.count, TensorTile.step, Format.bytes]
    · obtain ⟨-, -, -, hq, -⟩ := hp.maps 11 p.biasMapAddress ⟨2, p.biasMap⟩ (by simp)
      rw [map_bytes hd hq]
      simp [TensorTransfer.bytes, Params.biasMap, TensorTile.rows, TensorTile.rowsOf,
        TensorTile.count, TensorTile.step, Format.bytes]
  · obtain ⟨hv, r, hr, hc⟩ := ht i a s hi slot b hb
    exact ⟨_, hv.choose_spec, fun w dst bytes hw => hIn r hr _ hc w dst bytes hw⟩

/-- **The machine and static facts of the asynchronous obligations**, from the loader's input
facts (`CopyInputs`, `TensorInputs`), the maps of the tensor loads and stores (`TmaMaps`), the
global write frame (`Iface.MemEvents`) and the MMAs (`Iface.MmaFacts`). -/
theorem asyncFacts_of (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (hmem : MemEvents p L X) (hm : Iface.MmaFacts L X) (hT : TmaMaps p X)
    (hcp : CopyInputs p m X) (ht : TensorInputs p m X) : AsyncFacts L m X where
  tensor := tensorSources hp hX hT (inputsUnwritten hp (noInputWrite hp hmem)) ht
  cp := cpSrc hX (inputsUnwritten hp (noInputWrite hp hmem)) hcp
  apart := apart hX hm
  layout := Mma.actualMmaLayoutInjective hX
  noRelease := fun _ _ _ _ he => noReleasingStore hX he
  noRmw := fun _ _ _ _ _ he => noAtomicEvent hX he
  noFence := fun _ _ _ => noThreadFence hX
  spin := fun _ _ _ _ _ _ _ he => poll_canonical hX he

/-! ## The CTA of every shared use -/

/-- A CTA of the cluster of a CTA is that CTA: clusters have one CTA. -/
theorem cluster_eq (hp : Pre p L m) {a b : Nat} (h : CtaInCluster L a b) : b = a := by
  have hOne := hp.cluster.2.2
  have h1 := hp.cluster.1
  obtain ⟨-, -, h⟩ := h
  simpa [Launch.oneDim_clusterOfCta hOne, h1] using h.symm

/-- **A tensor store's source is of its own CTA.** -/
theorem store_own (hX : Consistent L kernel Assumptions.all m X) {i : EvId} {a : Nat}
    {s : TensorStore.Spec} (hi : X.TensorStoreIssue i a s) : s.sharedBase.cta = i.1 / L.block := by
  obtain ⟨pc, he⟩ := hi
  rcases get_source hX he with ⟨_, hu⟩ | ⟨t, ins, _, _, hCode, hf⟩
  · cases hu
  have hop := Domain.fires_tensorStore_op hf rfl
  cases hOp : ins.op <;> simp only [hOp, Domain.tensorStoreOp, Bool.false_eq_true] at hop
  case cpTensorStore map cs src off policy mode reduce =>
    rw [hOp] at hf
    exact (sharedEffAddr_local (fires_cpTensorStore_spec hf a s rfl).2.2).2

/-- **A tensor load's destination and mbarrier are of its own CTA.** -/
theorem load_own (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X) {i : EvId}
    {a : Nat} {s : TensorCopy.Spec} (hi : X.TensorIssue i a s) :
    s.sharedBase.cta = i.1 / L.block ∧ s.mbar.cta = i.1 / L.block := by
  obtain ⟨-, -, -, h1, h2, -⟩ := actualTensorRoute hX hi
  exact ⟨cluster_eq hp h1, cluster_eq hp h2⟩

/-- **A named mbarrier is of the naming thread's CTA** (`Iface.RingFacts.own`). -/
theorem mbar_own (hX : Consistent L kernel Assumptions.all m X) (hring : Iface.RingFacts L X)
    {i : EvId} {ev : Event} {l : Loc} (he : X.get i = some ev)
    (hn : Iface.namedMbar ev.kind = some l) : l.cta = i.1 / L.block := by
  obtain ⟨b, rfl⟩ := hring.own (Proof.event_thread_lt hX he) he hn
  rfl

/-- A commit's targets are its named mbarrier, of its CTA. -/
theorem commit_own (hX : Consistent L kernel Assumptions.all m X) (hring : Iface.RingFacts L X)
    {i : EvId} {pc : Nat} {sp : TcCommit.Spec} {rank : Fin 16} {l : Loc}
    (he : X.get i = some ⟨pc, .tc (.commit sp)⟩) (ht : TcCommit.target sp rank = some l) :
    l.cta = i.1 / L.block := by
  obtain ⟨b, -, -, hm⟩ := hring.commit (Proof.event_thread_lt hX he) he rfl
  rw [hm _ _ ht]
  exact mbar_own hX hring he rfl

/-- **Every shared use is of the issuer's own CTA** (old `Life/Own.lean`, `Life/Use.use_ok`):
a thread's shared accesses (`Iface.MemEvents.rd_sh`, `Lib/Static.sharedWriteOwned`), the
mbarriers it names (`Iface.RingFacts.own`), the MMAs' operands (`Iface.MmaFacts`), the tensor
loads' and stores' shared operands, and the `cp.async` destinations. -/
theorem sharedOwn (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (hring : Iface.RingFacts L X) (hm : Iface.MmaFacts L X) (hmem : MemEvents p L X) :
    ∀ e c, SharedUse L X e c → c = e.issuer.1 / L.block := by
  have hcp : ∀ i c, ¬ X.CpIssue i c := fun i c ⟨pc, he⟩ =>
    hm.no_cp c (Proof.event_thread_lt hX he) he rfl
  have hclc : ∀ i s tg, ¬ X.ClcIssue i s tg := fun _ _ _ hi => noClcIssue hX hi
  have hmma : ∀ {i : EvId} {d : Nat} {s : TcMma.OperandSpec} {acc : Bool} {mask : List Nat},
      X.MmaIssue i d s acc mask → s.lowCta = i.1 / L.block ∧ s.highCta = i.1 / L.block :=
    fun hi => ⟨(mma_spec hX hm hi).1, (mma_spec hX hm hi).2.1⟩
  intro e c huse
  rcases huse with ⟨-, ⟨a, w, hint, hsp, hcta⟩ | ⟨addr, act, hact⟩⟩ |
      ⟨i, s, rfl, -, hgrp⟩ | ⟨i, address, s, x, y, k, rfl, hi, -, hcta⟩ |
      ⟨i, address, s, rfl, hi, hcta⟩ | ⟨i, q, rfl, hfin, hsu⟩
  · rcases e with i | ⟨i, q⟩
    · rw [← hcta]
      rcases hint with ⟨bs, ⟨pc, he⟩, -⟩ | ⟨bs, hw, -⟩ | ⟨old, new, pc, he⟩
      · have hg := Proof.event_thread_lt hX he
        rcases hmem.rd_sh hg he hsp with ⟨-, -, -, h3, -⟩ | ⟨-, -, st, -, n, -, hl⟩ |
            ⟨-, -, hl⟩
        · exact h3
        · rw [hl]; rfl
        · rw [hl]; rfl
      · exact sharedWriteOwned hX hw hsp
      · exact (noAtomicEvent hX he).elim
    · cases q with
      | mmaRead isB idx =>
        obtain ⟨-, -, hfp⟩ := hint
        rcases hfp with ⟨d, sp, acc, mask, hmi, hbl⟩ | ⟨c', k', cta, hcpi, -⟩
        · obtain ⟨h1, h2⟩ := hmma hmi
          rw [← hcta]
          rcases TcMma.OperandSpec.byteLoc_cta hbl with h | h <;> rw [h] <;> assumption
        · exact (hcp _ _ hcpi).elim
      | readStore x y k =>
        obtain ⟨-, sp, addr, hti, hl, -⟩ := hint
        simp only [TensorStore.readLoc, Option.map_eq_some_iff] at hl
        obtain ⟨slot, -, hl⟩ := hl
        rw [← hcta, ← hl]
        show _ = i.1 / L.block
        rw [← store_own hX hti]; rfl
      | readLoad x y k =>
        obtain ⟨-, sp, addr, -, hl, -⟩ := hint
        rw [Execution.tensor_readLoc_global hl] at hsp
        cases hsp
      | readPrefetch x y k =>
        obtain ⟨-, sp, addr, -, hl, -⟩ := hint
        rw [TensorTransfer.sourceLoc_global hl] at hsp
        cases hsp
      | readCopy =>
        obtain ⟨-, ⟨s, hcopy, rfl⟩ | hb⟩ := hint
        · rw [(actualCopyShape hX hcopy).srcGlobal] at hsp
          cases hsp
        · obtain ⟨pc, he⟩ := hb
          exact (noBulkPrefetch_of_scan hX noBulkPrefetchCode he).elim
      | writeStore x y k =>
        obtain ⟨-, sp, addr, -, hl, -⟩ := hint
        rw [Execution.store_writeLoc_global hl] at hsp
        cases hsp
      | oldStore x y k =>
        obtain ⟨-, sp, addr, -, -, hl, -⟩ := hint
        rw [Execution.store_writeLoc_global hl] at hsp
        cases hsp
      | writeLoad x y k =>
        obtain ⟨-, sp, addr, hti, hl, -⟩ := hint
        simp only [TensorCopy.writeLoc, Option.map_eq_some_iff] at hl
        obtain ⟨slot, -, hl⟩ := hl
        rw [← hcta, ← hl]
        show _ = i.1 / L.block
        rw [← (load_own hp hX hti).1]; rfl
      | writeCta c' =>
        obtain ⟨-, s, tg, hcl, -⟩ := hint
        exact (hclc _ _ _ hcl).elim
      | writeCopy =>
        obtain ⟨-, s, hcopy, -, rfl⟩ := hint
        rw [← hcta]
        exact (actualCopyFrame hX hcopy).2
      | writeElem j =>
        obtain ⟨-, s, hcopy, hel⟩ := hint
        simp [AsyncCopy.Spec.elems, AsyncCopy.Spec.elemOffsets, (actualCopyShape hX hcopy).whole]
          at hel
      | oldElem j =>
        obtain ⟨-, s, r, hcopy, hw, -⟩ := hint
        rw [(actualCopyShape hX hcopy).whole] at hw
        cases hw
      | _ => exact hint.2.elim
  · have hsrc := AsyncCopy.objectAction_source
      (r := (⟨e, act, { state := none }, none⟩ : MBarrier.Record AsyncCopy.Ref)) hact
    have hloc : ∀ {i : EvId} {ev : Event}, X.get i = some ev →
        Iface.namedMbar ev.kind = some ⟨.shared, c, addr⟩ → c = i.1 / L.block :=
      fun he hn => mbar_own hX hring he hn
    cases hsrc with
    | init hid he _ => subst hid; exact hloc he rfl
    | inval hid he _ => subst hid; exact hloc he rfl
    | arrive hid he _ => subst hid; exact hloc he rfl
    | wait hid he _ => subst hid; exact hloc he rfl
    | increment hid he _ => subst hid; exact hloc he rfl
    | tensor hid he hm' _ =>
      subst hid
      have := (load_own hp hX ⟨_, he⟩).2
      rw [hm'] at this
      exact this
    | arriveOn hid he hm' _ _ => subst hid; subst hm'; exact hloc he rfl
    | bulk hid he hc _ _ =>
      have h1 := (actualCopyShape hX ⟨_, he⟩).completion
      rw [hc] at h1
      cases h1
    | commit hid he ht _ => subst hid; exact commit_own hX hring he ht
    | clc hid he _ _ _ => exact (hclc _ _ _ ⟨_, he⟩).elim
  · exact cluster_eq hp hgrp.1
  · rw [← hcta]; exact (load_own hp hX hi).1
  · rw [← hcta]; exact store_own hX hi
  · rcases hfin with ⟨s, l, hcopy, hcm, rfl⟩ | ⟨s, hcopy, -, rfl⟩ |
        ⟨l, noinc, -, rfl⟩ | ⟨-, rfl⟩ | ⟨s, tg, c', hcl, -, rfl⟩ |
        ⟨a, s, -, rfl⟩ | ⟨a, s, -, rfl⟩ | ⟨s, rank, l, -, -, rfl⟩
    · have h1 := (actualCopyShape hX hcopy).completion
      rw [hcm] at h1
      cases h1
    · obtain ⟨s', hcopy', -, hd | hd⟩ := hsu
      · rw [← hd.2]; exact (actualCopyFrame hX hcopy').2
      · rw [(actualCopyShape hX hcopy').srcGlobal] at hd
        cases hd.1
    · exact hsu.elim
    · rcases hsu with ⟨d, s, acc, mask, hmi, hlh⟩ | ⟨cp, hcpi, -⟩
      · obtain ⟨h1, h2⟩ := hmma hmi
        rcases hlh with h | h <;> rw [h] <;> assumption
      · exact (hcp _ _ hcpi).elim
    · exact (hclc _ _ _ hcl).elim
    · obtain ⟨address, s, hti, -, hcta⟩ := hsu
      rw [← hcta]; exact (load_own hp hX hti).2
    · exact hsu.elim
    · obtain ⟨s, l, ⟨pc, he⟩, htg, hcta⟩ := hsu
      rw [← hcta]; exact commit_own hX hring he htg

/-! ## Warp divergence of the poll branches

Every lane-compared instruction is the branch of a wait loop (`pollGuards`), every such branch is
a `pollAgree` site (`pollBranch_sel`), and every local step lands at the next position or off the
poll branches (`localLands`; the software exponentiation segments end off them). With the polls
of one position ordered (`Iface.SchedFacts.poll_synced`) no warp diverges. -/

private def insTargets (ins : Instr) : List Nat :=
  match ins.op with
  | .bra t _ => [t]
  | .brx _ ts _ => ts
  | _ => []

private def allTargets (K : Kernel) : List Nat := K.code.flatMap insTargets

private theorem branchTarget_eq (K : Kernel) (pc : Nat) :
    Domain.branchTarget K pc = (allTargets K).contains pc := by
  unfold Domain.branchTarget allTargets
  rw [Bool.eq_iff_iff]
  simp only [List.any_eq_true, List.contains_iff_mem, List.mem_flatMap]
  constructor
  · rintro ⟨ins, hm, h⟩
    refine ⟨ins, hm, ?_⟩
    unfold insTargets
    split at h <;> simp_all
  · rintro ⟨ins, hm, h⟩
    refine ⟨ins, hm, ?_⟩
    unfold insTargets at h
    split at h <;> simp_all

/-- The shape of a poll branch: a guarded `bra.uni` after the unguarded poll writing its guard. -/
private def pollShape (K : Kernel) (pc : Nat) : Bool :=
  match K.code[pc]?, K.code[pc - 1]? with
  | some ⟨some (p, _), .bra _ true⟩, some ⟨none, .mbarWait dst ..⟩ => p == dst
  | _, _ => false

private def guardsT (K : Kernel) (T : List Nat) : Bool :=
  K.code.zipIdx.all fun q => !Domain.laneCompared q.1 ||
    (decide (0 < q.2) && !T.contains q.2 && pollShape K q.2)

private theorem guardsT_ok : guardsT kernel (allTargets kernel) = true := by kernel_rfl

/-- **Every lane-compared instruction is a poll branch.** -/
theorem pollGuards : Domain.pollGuardsOk kernel = true := by
  have h := guardsT_ok
  unfold guardsT at h
  unfold Domain.pollGuardsOk
  convert h using 3
  unfold Domain.pollBranch pollShape
  rw [branchTarget_eq]
  rfl

private theorem selCheck : kernel.code.zipIdx.all (fun q => match q.1 with
    | ⟨some _, .bra _ true⟩ => !pollShape kernel q.2 || Assumptions.pollAgreeSites.contains q.2
    | _ => true) = true := by
  kernel_rfl

/-- **Every poll branch is a `pollAgree` site.** -/
theorem pollBranch_sel {pc : Nat} (h : PTX.V5.pollBranch kernel pc = true) :
    Assumptions.all.any (·.uniPoll pc) = true := by
  rw [Assumptions.all_uniPoll]
  have hs : pollShape kernel pc = true := by
    change Domain.pollBranch kernel pc = true at h
    unfold Domain.pollBranch at h
    simp only [Bool.and_eq_true] at h
    exact h.2
  obtain ⟨ins, hins, p, q, tgt, hop⟩ : ∃ ins, kernel.code[pc]? = some ins ∧
      ∃ p q tgt, ins = ⟨some (p, q), .bra tgt true⟩ := by
    unfold pollShape at hs
    split at hs
    · rename_i h1 _
      exact ⟨_, h1, _, _, _, rfl⟩
    · cases hs
  have hm : (ins, pc) ∈ kernel.code.zipIdx := List.mem_zipIdx_iff_getElem?.mpr hins
  have := List.all_eq_true.mp selCheck _ hm
  subst hop
  simpa [hs] using this

/-! ### The kernel assumptions' local rules -/

private theorem lg2_frame {L : Launch} {g : Nat} {t t' : TState} {op : Op}
    (h : Assumptions.lg2.localRule L g t op = some (.ok t')) :
    PTX.Proof.LocalFrame op t t' := by
  simp only [Assumptions.lg2] at h
  cases ho : Assumptions.lg2Operands op with
  | none => simp [ho] at h
  | some p =>
    rcases p with ⟨d, a⟩
    simp only [ho, bind, Option.bind] at h
    split at h
    · cases h
    · cases hr : Assumption.readFinite t .f32 a with
      | none => simp [hr, Assumption.bindRead] at h
      | some ev =>
        cases ev with
        | error f => simp [hr, Assumption.bindRead] at h
        | ok x =>
          simp only [hr, Assumption.bindRead] at h
          split at h
          · simp only [pure, Except.pure, Option.some.injEq, Except.ok.injEq] at h
            subst h
            cases op with
            | float f =>
              simp only [Assumptions.lg2Operands] at ho
              cases hop : f.op <;> simp only [hop] at ho
              all_goals try cases ho
              cases hds : f.dsts with
              | nil => simp [hds] at ho
              | cons d0 ds =>
                cases d0 <;> cases ds <;> simp only [hds] at ho
                all_goals try cases ho
                cases hss : f.srcs with
                | nil => simp [hss] at ho
                | cons s0 ss =>
                  cases s0 <;> cases ss <;> simp only [hss] at ho
                  all_goals try cases ho
                  split at ho
                  · simp only [Option.some.injEq, Prod.mk.injEq] at ho
                    rcases ho with ⟨rfl, rfl⟩
                    refine ⟨.inl rfl, rfl, rfl, rfl, fun r hr' => ?_⟩
                    exact Function.update_of_ne (fun he => hr' (by
                      subst he; simp [PTX.Proof.writesRegs, hds])) _ _
                  · cases ho
            | _ => simp [Assumptions.lg2Operands] at ho
          · cases h

private theorem bf16Convert_frame {L : Launch} {g : Nat} {t t' : TState} {op : Op}
    (h : Assumptions.bf16Convert.localRule L g t op = some (.ok t')) :
    PTX.Proof.LocalFrame op t t' := by
  simp only [Assumptions.bf16Convert] at h
  cases hw : Assumptions.biasWidenOperands op with
  | some p =>
    rcases p with ⟨d, a⟩
    simp only [hw] at h
    split at h
    · cases h
    · cases hr : Assumption.readFinite t .bf16 a with
      | none => simp [hr, Assumption.bindRead] at h
      | some ev =>
        cases ev with
        | error f => simp [hr, Assumption.bindRead] at h
        | ok x =>
          simp only [hr, Assumption.bindRead, pure, Except.pure, Option.some.injEq,
            Except.ok.injEq] at h
          subst h
          cases op with
          | cvt c =>
            simp only [Assumptions.biasWidenOperands] at hw
            split at hw
            · split at hw
              · simp only [Option.some.injEq, Prod.mk.injEq] at hw
                rcases hw with ⟨rfl, rfl⟩
                refine ⟨.inl rfl, rfl, rfl, rfl, fun r hr' => ?_⟩
                exact Function.update_of_ne (fun he => hr' (by
                  subst he; simp [PTX.Proof.writesRegs])) _ _
              · cases hw
            · cases hw
          | _ => simp [Assumptions.biasWidenOperands] at hw
  | none =>
    simp only [hw] at h
    cases hp : Assumptions.probPackOperands op with
    | none => simp [hp, bind, Option.bind] at h
    | some p =>
      rcases p with ⟨d, a, b⟩
      simp only [hp, bind, Option.bind] at h
      split at h
      · cases h
      · cases hra : Assumption.readFinite t .f32 a with
        | none => simp [hra, Assumption.bindRead] at h
        | some eva =>
          cases eva with
          | error f => simp [hra, Assumption.bindRead] at h
          | ok x =>
            cases hrb : Assumption.readFinite t .f32 b with
            | none => simp [hra, hrb, Assumption.bindRead] at h
            | some evb =>
              cases evb with
              | error f => simp [hra, hrb, Assumption.bindRead] at h
              | ok y =>
                simp only [hra, hrb, Assumption.bindRead, pure, Except.pure, Option.some.injEq,
                  Except.ok.injEq] at h
                subst h
                cases op with
                | cvt c =>
                  simp only [Assumptions.probPackOperands] at hp
                  split at hp
                  · split at hp
                    · simp only [Option.some.injEq, Prod.mk.injEq] at hp
                      rcases hp with ⟨rfl, rfl, rfl⟩
                      refine ⟨.inl rfl, rfl, rfl, rfl, fun r hr' => ?_⟩
                      exact Function.update_of_ne (fun he => hr' (by
                        subst he; simp [PTX.Proof.writesRegs])) _ _
                    · cases hp
                  · cases hp
                | _ => simp [Assumptions.probPackOperands] at hp

private theorem rulesFrame_all : PTX.Proof.RulesFrame Assumptions.all := by
  intro a ha L g t op t' hr
  simp only [Assumptions.all, Assumptions.numeric, Assumptions.synchronization,
    List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with ((rfl | rfl | rfl | rfl | rfl) | (rfl | rfl | rfl | rfl)) | rfl
  · exact PTX.Proof.idealReal_frame hr
  · exact PTX.Proof.approxExact_frame hr
  · exact lg2_frame hr
  · exact bf16Convert_frame hr
  · simp [Assumptions.swExp2, Assumption.segmentExact] at hr
  · simp [Assumptions.pollAgree, Assumption.pollAgreeAt] at hr
  · simp [Assumptions.commitOrder, Assumption.commitOrderAt] at hr
  · simp [Assumptions.tcLdDataflow, Assumption.tcLdDataflowAt] at hr
  · simp [Assumptions.delayedTmem] at hr
  · simp [Assumptions.inputReadOnly] at hr

/-- The software exponentiation segments end off the poll sites. -/
private theorem segStops :
    Assumptions.swExp2Sites.all (fun pc => Assumption.cuteExp2.shapes.all fun sh =>
      !Assumptions.pollAgreeSites.contains (pc + sh.body.length)) = true := by kernel_rfl

private theorem execSwExp2_pc {m : Assumption.SegMatch Assumption.CuteSlot} {t t' : TState}
    (h : Assumptions.execSwExp2 m t = .ok t') : t'.pc = m.stop := by
  unfold Assumptions.execSwExp2 at h
  simp only [bind, Except.bind, pure, Except.pure] at h
  repeat' split at h
  all_goals first
    | cases h; rfl
    | simp_all

private theorem segLands : Domain.SegLandsAll kernel Assumptions.all := by
  intro a ha L g t t' ht
  simp only [Assumptions.all, Assumptions.numeric, Assumptions.synchronization, List.cons_append,
    List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  case inr.inr.inr.inr.inl =>
    right
    simp only [Assumptions.swExp2] at ht
    split_ifs at ht with hs
    obtain ⟨m, hm, hex⟩ := Option.map_eq_some_iff.mp ht
    have h := List.all_eq_true.mp segStops _ (by simpa using hs.1 : t.pc ∈ Assumptions.swExp2Sites)
    unfold Assumption.SegTemplate.matchAt at hm
    obtain ⟨sh, hsh, hm'⟩ := List.exists_of_findSome?_eq_some hm
    obtain ⟨asg, -, rfl⟩ := Option.map_eq_some_iff.mp hm'
    have h := List.all_eq_true.mp h sh hsh
    rw [execSwExp2_pc hex]
    by_contra hb
    have hb' : Domain.pollBranch kernel (t.pc + sh.body.length) = true := by simpa using hb
    have := pollBranch_sel hb'
    rw [Assumptions.all_uniPoll] at this
    rw [this] at h
    cases h
  all_goals exact absurd ht (by intro h; cases h)

/-- Every local step lands at the next position or off the poll branches. -/
theorem localLands : Domain.LocalLands kernel Assumptions.all L :=
  Domain.LocalLands.of_rules rulesFrame_all segLands

/-- **ERR-NONUNIFORM-GUARD**, from the polls of one position being ordered. -/
theorem noWarpDivergent (hs : PollSynced L kernel Assumptions.all X) :
    ¬ WarpDivergent L kernel Assumptions.all X :=
  Domain.not_warpDivergent_synced pollGuards localLands hs

/-! ## Aligned instructions -/

private theorem noClusterMember (hX : Consistent L kernel Assumptions.all m X) {e : EvId}
    {ev : Event} (he : X.get e = some ev) : isCluster ev = false := by
  obtain ⟨pc, k⟩ := ev
  cases k <;> try rfl
  exact (noClusterEvent hX he).elim

/-- **ERR-ALIGNED-MISMATCH**, from its warp-collective `tcgen05`, CTA barrier and `setmaxnreg`
classes (`AlignedParts`); the kernel has no cluster barrier and no warp matrix instruction. -/
theorem noAligned_of (hX : Consistent L kernel Assumptions.all m X)
    (htc : ¬ (AlignedClass.tc.Divergent L kernel X ∨ AlignedClass.tc.Exited L kernel X))
    (hbar : ¬ (AlignedClass.bar.Divergent L kernel X ∨ AlignedClass.bar.Exited L kernel X))
    (hreg : ¬ (AlignedClass.setMaxReg.Divergent L kernel X ∨
      AlignedClass.setMaxReg.Exited L kernel X)) :
    ¬ AlignedMismatch L kernel X := by
  rintro ⟨c, hc⟩
  cases c with
  | tc => exact htc hc
  | bar => exact hbar hc
  | setMaxReg => exact hreg hc
  | cluster =>
    rcases hc with ⟨e, f, pe, pf, ke, kf, -, he, -, hme, -⟩ | ⟨e, f, ev, -, he, hme, -⟩
    · rw [AlignedClass.member, noClusterMember hX he] at hme; cases hme
    · have hme' : isCluster ev = true := hme
      rw [noClusterMember hX he] at hme'; cases hme'
  | matrix =>
    rcases hc with ⟨e, f, pe, pf, ke, kf, -, he, -, hme, -⟩ | ⟨e, f, ev, -, he, hme, -⟩
    · rw [AlignedClass.member, noMatrixEvent hX he] at hme; cases hme
    · have hme' : isMatrix ev = true := hme
      rw [noMatrixEvent hX he] at hme'; cases hme'

/-! ## The global writes -/

/-- The LSE stores (`Lib/Static.lseStoreSites`) are a correction lane's. Prover: the role
machines' sites (WP1 / WP5: no role machine but the correction's has a site at pc 9073 or 9082;
`Ref/Trace.start_or_role` and `fires`). -/
@[expose] def LseSites (L : Launch) (X : Execution) : Prop :=
  ∀ {g k e}, g < L.threads → X.get (g, k) = some e → e.pc ∈ lseStoreSites → IsCorr L g

/-- **Every generic global write is a correction lane's** (the LSE stores). -/
theorem globalWr (hX : Consistent L kernel Assumptions.all m X) (hlse : LseSites L X)
    {g k : Nat} {e : Event} {a : Acc} {bs : List Byte} (hg : g < L.threads)
    (he : X.get (g, k) = some e) (hk : e.kind = .wr a bs) (hsp : a.loc.space = .global) :
    IsCorr L g := by
  obtain ⟨pc, kd⟩ := e
  simp only at hk
  subst hk
  have hw : X.Intent (.thread (g, k)) a true := .inr (.inl ⟨bs, ⟨pc, he⟩, rfl⟩)
  rcases globalWriteIntentSources hX hw hsp with ⟨i, pc', bs', hi, hpc, hget⟩ |
      ⟨i, x, y, kk, pc', addr, spec, hi, -⟩
  · cases hi
    rw [he] at hget
    obtain ⟨rfl, -⟩ := Event.mk.inj (Option.some.inj hget)
    exact hlse hg he hpc
  · cases hi

/-! ## Local safety -/

/-- **The classes of `LocalSafety` that need the thread machines' own facts**, stated as the
premises of `localSafety_of`. Provers and blockers (WP6 status, `/tmp/tml_v5_status_WP6_local.md`):

* `noUb`: per role, no followed site fires undefined behaviour (`V5.Frame.noUb_of_first_stop`
  with each role's `ref_safe`); the softmax and correction lanes need their score/statistics
  payloads to be numbers (old `SmWarp.noUb_of_scores`, `CorrWarp.noUb_of_data`: value facts).
* `noUnalloc`: the bytes every access touches (shared windows from `MemEvents.rd_sh/wr_sh`, the
  lanes' local stacks, the input words the loads read, the copies' and tensor loads' sources
  `CopyInputs`/`TensorInputs`, the output regions, the mbarrier operands `RingFacts.own`).
* `alignedTc`, `alignedBar`, `alignedReg`: the warp-collective `tcgen05`, CTA barrier and
  `setmaxnreg` classes of `AlignedMismatch` (warp uniformity of the roles' schedules, WP1
  `TraceSched` / `Facts.BarUniform`, the softmax and correction `tcgen05` ledgers). -/
structure ThreadClasses (L : Launch) (m : Mem0) (X : Execution) : Prop where
  noUb : ¬ HasUb X
  noUnalloc : ¬ Unalloc m X
  alignedTc : ¬ (AlignedClass.tc.Divergent L kernel X ∨ AlignedClass.tc.Exited L kernel X)
  alignedBar : ¬ (AlignedClass.bar.Divergent L kernel X ∨ AlignedClass.bar.Exited L kernel X)
  alignedReg : ¬ (AlignedClass.setMaxReg.Divergent L kernel X ∨
    AlignedClass.setMaxReg.Exited L kernel X)

/-- **Local safety**, from the thread facts (`Iface.ThreadFacts`), the memory events
(`Iface.MemEvents`), the maps of the tensor instructions (`TmaMaps`), the LSE sites and the
thread-machine classes (`ThreadClasses`). -/
theorem localSafety_of (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (ht : Iface.ThreadFacts L X) (hmem : MemEvents p L X) (hT : TmaMaps p X)
    (hlse : LseSites L X) (hc : ThreadClasses L m X) : LocalSafety L m X where
  noUb := hc.noUb
  noUnalloc := hc.noUnalloc
  noAssume := noAssume hp hmem
  noAligned := noAligned_of hX hc.alignedTc hc.alignedBar hc.alignedReg
  noWarpDivergent := noWarpDivergent ht.sched.poll_synced
  noClc := noClcUnsafe hX
  noTensor := noTensor hp hX hT
  noTensorStore := noTensorStore hX
  noTensorAllocation := noTensorAllocation hp hX hT
  noPollShape := noPollShape hX
  noTcCommit := noTcCommitUnsafe hp hX
  noCluster := noClusterFault hX
  noMatrix := noMatrixUnsafe hX
  globalWr := fun hg he hk hsp => globalWr hX hlse hg he hk hsp
  sharedOwn := sharedOwn hp hX ht.ring ht.mma hmem

/-! ## The scheduler's and the loader's input words -/

/-- **A read of an input word returns its launch word**: a 4-byte global read of a word that
lies in an input region and holds the 32-bit value `x` in the launch memory rebuilds to `x`. -/
theorem inputWord (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X) {n x : Nat}
    (hin : ∀ k < 4, ∃ r ∈ p.inputRegions, r.Contains ((globalLoc n).at k))
    (hv : HasValue m (globalLoc n) (b32 x)) {g k pc : Nat} {bs : List (Option Byte)}
    (he : X.get (g, k) = some ⟨pc, .rd { loc := globalLoc n, size := 4 } bs⟩) :
    rebuild 3 bs = .ok (b32 x) := by
  have := inputReadValue hp hX (i := (g, k)) ⟨pc, he⟩ rfl hin hv
  rw [this]
  exact rebuild_b32 x

/-- **`TraceScan.InputWords`**: the scan's reads of the cumulative query offsets
(`b ≤ batch`) return their launch words. -/
theorem inputWords (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X) :
    TraceScan.InputWords p X := fun _ _ _ b _ hb he =>
  inputWord hp hX (cuQ_input hb) (hp.cuQ b hb) he

/-- A used-K word of a request of the batch is an input word. -/
theorem usedK_input {b : Nat} (hb : b < p.batch) :
    ∀ k < 4, ∃ r ∈ p.inputRegions, r.Contains ((globalLoc (p.usedKBase + 4 * b)).at k) := by
  intro k hk
  refine ⟨⟨p.usedKBase, 4 * p.batch⟩, by simp [Params.inputRegions], ?_⟩
  simp only [Region.Contains, globalLoc, Loc.at, true_and]
  omega

/-- **The reads of the used-K words return their launch words** (the K lengths). -/
theorem usedKWords (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X) :
    ∀ g k pc b bs, b < p.batch →
      X.get (g, k) = some ⟨pc, .rd { loc := globalLoc (p.usedKBase + 4 * b), size := 4 } bs⟩ →
      rebuild 3 bs = .ok (.bits 32 (BitVec.ofNat 64 (p.kLength b))) :=
  fun _ _ _ b _ hb he => inputWord hp hX (usedK_input hb) (hp.usedK b hb) he

/-- **`TraceSoftScan.UsedKWords`** (WP4's statement): the used-K word reads return the K
lengths. -/
theorem usedKWords' (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X) :
    TraceSoft.UsedKWords p X :=
  fun g k pc b bs hb he => usedKWords hp hX g k pc b bs hb he

/-- A page-table word of a request's used pages is an input word. -/
theorem page_input {b i : Nat} (hb : b < p.batch) (hi : i < (p.kLength b + 15) / 16)
    (hs : (p.kLength b + 15) / 16 ≤ p.pageTableStride) :
    ∀ k < 4, ∃ r ∈ p.inputRegions,
      r.Contains ((globalLoc (p.pageTableBase + 4 * (b * p.pageTableStride + i))).at k) := by
  intro k hk
  refine ⟨⟨p.pageTableBase, 4 * p.batch * p.pageTableStride⟩, by simp [Params.inputRegions], ?_⟩
  simp only [Region.Contains, globalLoc, Loc.at, true_and]
  have h1 : b * p.pageTableStride + i < p.batch * p.pageTableStride := by
    have : b * p.pageTableStride + p.pageTableStride ≤ p.batch * p.pageTableStride := by
      rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hb
    omega
  constructor
  · omega
  · rw [Nat.mul_assoc]; omega

/-- **The reads of the page-table words return their launch words** (the page indices), for
the used pages of each request. -/
theorem pageWords (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X) :
    ∀ g k pc b i bs, b < p.batch → i < (p.kLength b + 15) / 16 →
      X.get (g, k) = some ⟨pc, .rd { loc := globalLoc (p.pageTableBase +
        4 * (b * p.pageTableStride + i)), size := 4 } bs⟩ →
      rebuild 3 bs = .ok (.bits 32 (BitVec.ofNat 64 (p.page b i))) :=
  fun _ _ _ b i _ hb hi he =>
    inputWord hp hX (page_input hb hi (hp.pageTable b hb).1) (hp.pageBytes b hb i hi) he

end
end PTX.Kernels.TmlFa4Fwd.Proof.Local

namespace PTX.Kernels.TmlFa4Fwd.Proof.Local.Glob
open PTX PTX.V5 PTX.V5.Core PTX.V5.Domain PTX.Kernels.TmlFa4Fwd.Proof.Iface
open PTX.Kernels.TmlFa4Fwd.Proof.Thread

noncomputable section

variable {p : Params} {L : Launch} {m : Mem0} {X : Execution}

/-! ## The generic global writes are the correction lanes' -/

/-- A loader write is local. -/
private theorem ld_wr_local {g w : Nat} {d : Loader.D} {e : Event} {a : Acc} {bs : List Byte}
    (hev : Loader.Ev p L g w d e) (hk : e.kind = .wr a bs) : a.loc.space = .local := by
  obtain ⟨s, v, kk⟩ := d
  cases s <;> simp only [Loader.Ev, hk] at hev <;> (try split at hev) <;>
    simp [Loader.lacc, Loc.at] at hev
  all_goals obtain ⟨_, _, rfl, -⟩ := hev; rfl

private theorem warp_lt (hp : Pre p L m) (g : Nat) : Iface.warp L g < 16 := by
  have hb := hp.block
  have := Nat.mod_lt g (show 0 < L.block by omega)
  unfold Iface.warp; omega

/-- **Every generic global write is a correction lane's**, from the roles' write sites (no
value facts, no LSE-site premise). -/
theorem globalWr_corr (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (ht : ThreadFacts L X) (htr : Frame.Tracked (ctl p L) X) {g k : Nat} {e : Event} {a : Acc}
    {bs : List Byte} (hg : g < L.threads) (he : X.get (g, k) = some e) (hk : e.kind = .wr a bs)
    (hsp : a.loc.space = .global) : IsCorr L g := by
  have hw16 := warp_lt hp g
  have hub : ∀ f, e.kind ≠ .ub f := fun f h => by rw [hk] at h; cases h
  by_cases h8 : Iface.warp L g < 8
  · have h := (TraceSoft.stat_wr p hp hX htr hg h8 he hk).1.1
    rw [hsp] at h; cases h
  by_cases h12 : Iface.warp L g < 12
  · exact ⟨by omega, h12⟩
  by_cases h12' : Iface.warp L g = 12
  · obtain ⟨pc, kd⟩ := e
    simp only at hk; subst hk
    obtain ⟨j, -, -, hj⟩ := TraceMma.alloc_writer hp hX htr hg h12' he
    have h := ht.mma.alloc_dst hg hj
    simp only [Option.some.injEq] at h
    rw [h] at hsp; cases hsp
  by_cases h13 : Iface.warp L g = 13
  · have h := ht.epi.no_rdwr hg h13 he hk
    rw [hsp] at h; cases h
  exfalso
  rcases start_or_role hp hX htr he hub with hs | hq
  · rcases TraceStart.start_kind hp hX hg he hub hs with
      ⟨_, _, _, _, _, _, h⟩ | ⟨_, _, h⟩ | ⟨_, h, -⟩ | h | h <;> rw [hk] at h <;> cases h
  · have hr : ∃ b, Role.ofWarp (Thread.warp L g) = .loader b := by
      change ∃ b, Role.ofWarp (Iface.warp L g) = _
      unfold Role.ofWarp
      by_cases h14 : Iface.warp L g = 14
      · exact ⟨false, by simp [h14]⟩
      · exact ⟨true, by simp [show Iface.warp L g = 15 by omega]⟩
    obtain ⟨b, hb⟩ := hr
    rw [hb] at hq
    obtain ⟨d, -, hEv, -⟩ := TraceLoader.at_ld hp hX hq he hub
    have h := ld_wr_local hEv hk
    rw [hsp] at h; cases h

/-! ## The LSE store sites -/

private theorem store_ins {ins : Instr} {e : Event} {g pc : Nat} {t : TState} {o : Option TState}
    (hins : ins = Cert.Shard6.instr_store_80 ∨ ins = Cert.Shard6.instr_store_81)
    (hf : Fires pc (eventTmpl Assumptions.all L g t ins.op) e o) (hub : ∀ f, e.kind ≠ .ub f) :
    ∃ a bs, e.kind = .wr a bs ∧ a.loc.space = .global := by
  have hcls := fires_eventClass hf
  have hc : opEventClass ins.op = .store := by rcases hins with rfl | rfl <;> rfl
  rw [hc] at hcls
  obtain ⟨epc, kd⟩ := e
  cases kd <;> simp only [EventInClass] at hcls
  case ub f => exact (hub f rfl).elim
  case wr a bs =>
    refine ⟨a, bs, rfl, ?_⟩
    have hs : storeSpace ins.op = some .global ∧ dynamicAccess ins.op = false := by
      rcases hins with rfl | rfl <;> exact ⟨rfl, by decide⟩
    rcases fires_write_space hf rfl with h | h
    · rw [hs.1] at h; exact (Option.some.inj h).symm
    · rw [hs.2] at h; cases h

/-- **An event at an LSE store site is a global write** (or undefined behaviour). -/
theorem lse_kind (hX : Consistent L kernel Assumptions.all m X) {i : EvId} {e : Event}
    (he : X.get i = some e) (hub : ∀ f, e.kind ≠ .ub f) (hpc : e.pc ∈ lseStoreSites) :
    ∃ a bs, e.kind = .wr a bs ∧ a.loc.space = .global := by
  rcases get_source hX he with ⟨f, hf⟩ | ⟨t, ins, o, -, hc, hf⟩
  · exact (hub f hf).elim
  have hins : ins = Cert.Shard6.instr_store_80 ∨ ins = Cert.Shard6.instr_store_81 := by
    simp only [lseStoreSites, List.mem_cons, List.not_mem_nil, or_false] at hpc
    rcases hpc with h | h <;> rw [h] at hc
    · exact .inl (Option.some.inj (hc.symm.trans Cert.Shard6.code_store_80))
    · exact .inr (Option.some.inj (hc.symm.trans Cert.Shard6.code_store_81))
  exact store_ins hins hf hub

/-- **The LSE store sites are the correction lanes'**, for the events that are not undefined
behaviour. -/
theorem lseSites_of_ub (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (ht : ThreadFacts L X) (htr : Frame.Tracked (ctl p L) X) {g k : Nat} {e : Event}
    (hg : g < L.threads) (he : X.get (g, k) = some e) (hub : ∀ f, e.kind ≠ .ub f)
    (hpc : e.pc ∈ lseStoreSites) : IsCorr L g := by
  obtain ⟨a, bs, hk, hsp⟩ := lse_kind hX he hub hpc
  exact globalWr_corr hp hX ht htr hg he hk hsp

/-- **`Local.LseSites`** in an execution without undefined behaviour. -/
theorem lseSites (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (ht : ThreadFacts L X) (htr : Frame.Tracked (ctl p L) X) (hnu : ¬ HasUb X) :
    Local.LseSites L X := by
  intro g k e hg he hpc
  refine lseSites_of_ub hp hX ht htr hg he (fun f h => hnu ⟨(g, k), e.pc, f, ?_⟩) hpc
  rw [he]; obtain ⟨pc, kd⟩ := e; simp only at h; rw [h]

/-! ## The maps and inputs of the tensor loads, the sources of the copies -/

/-- **The maps of the tensor loads and stores** (value-free), given `MemEvents.store_epi`. -/
theorem tmaMaps (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (ht : ThreadFacts L X) (htr : Frame.Tracked (ctl p L) X)
    (hst : ∀ {g k pc al sp}, g < L.threads → At X g k ⟨pc, .tensorStore al sp⟩ → IsEpi L g) :
    Local.TmaMaps p X where
  load := fun ⟨_, he⟩ =>
    ValuesLoader.tma_map hp hX htr ht.ring (PTX.Proof.event_thread_lt hX he) he rfl
  store := fun ⟨_, he⟩ => TraceEpi.map hp hX htr (PTX.Proof.event_thread_lt hX he)
    (hst (PTX.Proof.event_thread_lt hX he) he) he rfl

/-- **The global bytes a tensor load reads are input bytes with launch values.** -/
theorem tensorInputs (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (ht : ThreadFacts L X) (htr : Frame.Tracked (ctl p L) X) : Local.TensorInputs p m X :=
  ValuesLoader.tensor_inputs hp hX htr ht.ring

private theorem kv_byte (hp : Pre p L m) {lay : CacheLayout} {page h r d k : Nat}
    (hlay : lay = p.kLayout ∨ lay = p.vLayout) (hpg : page < p.pages) (hh : h < p.kvHeads)
    (hr : r < 16) (hd : d < 128) (hd8 : d % 8 = 0) (hk : k < 16) :
    m ((lay.loc page h r d).at k) ≠ none ∧
      ∃ reg ∈ p.inputRegions, reg.Contains ((lay.loc page h r d).at k) := by
  have hat : (lay.loc page h r d).at k = (lay.loc page h r (d + k / 2)).at (k % 2) := by
    simp only [CacheLayout.loc, globalLoc, Loc.at, Loc.mk.injEq, true_and]
    omega
  have hd' : d + k / 2 < 128 := by omega
  have h1 : page * lay.pageStride ≤ (p.pages - 1) * lay.pageStride :=
    Nat.mul_le_mul_right _ (by omega)
  have h2 : h * lay.headStride ≤ (p.kvHeads - 1) * lay.headStride :=
    Nat.mul_le_mul_right _ (by omega)
  have h3 : r * lay.rowStride ≤ 15 * lay.rowStride := Nat.mul_le_mul_right _ (by omega)
  have hin : (lay.region p.pages p.kvHeads).Contains ((lay.loc page h r d).at k) := by
    simp only [Region.Contains, CacheLayout.region, CacheLayout.loc, globalLoc, Loc.at]
    exact ⟨trivial, trivial, by omega, by omega⟩
  rcases hlay with rfl | rfl
  · refine ⟨?_, _, by simp [Params.inputRegions], hin⟩
    rw [hat, (hp.kvBytes page hpg h hh r hr _ hd').1 (k % 2) (by change k % 2 < 2; omega)]
    simp
  · refine ⟨?_, _, by simp [Params.inputRegions], hin⟩
    rw [hat, (hp.kvBytes page hpg h hh r hr _ hd').2 (k % 2) (by change k % 2 < 2; omega)]
    simp

/-- **The `cp.async` sources are input bytes with launch values**, from the loader's
`LdValues.kv_any` and `MemEvents.copy_ld`. -/
theorem copyInputs (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (hv : LdValues p L X (Thread.tileMap p L))
    (hcp : ∀ {g k pc sp}, g < L.threads → At X g k ⟨pc, .copy sp⟩ → IsLd L g) :
    Local.CopyInputs p m X := by
  rintro ⟨g, j⟩ s ⟨pc, he⟩ k hk
  have hg := Frame.lt_of_get hX he
  rcases hv.kv_any hg (hcp hg he) he with h0 | ⟨h16, lay, page, h, r, d, hlay, hpg, hh, hr, hd,
    hd8, hloc⟩
  · omega
  · rw [hloc]
    exact kv_byte hp hlay hpg hh hr hd hd8 (by omega)

/-! ## The global writes -/

private theorem covers_eq {a : Acc} {l : Loc} (hs : a.size = 1) (hc : a.Covers l) : l = a.loc := by
  obtain ⟨h1, h2, h3, h4⟩ := hc
  rw [hs] at h4
  generalize a.loc = x at *
  obtain ⟨sp, c, ad⟩ := l
  obtain ⟨sp', c', ad'⟩ := x
  simp only at h1 h2 h3 h4
  subst h1 h2
  congr 1
  omega

/-- **The location of a correction lane's global write**: the LSE word of a valid row of its
tile (the location half of `CorrValues.lse`). -/
@[expose] def LseLoc (p : Params) (L : Launch) (X : Execution) (T : TileMap) : Prop :=
  ∀ {g k e} {a : Acc} {bs : List Byte}, g < L.threads → IsCorr L g → At X g k e →
    e.kind = .wr a bs → a.loc.space = .global → ∀ t, T (cta L g) = some t →
    ∃ st < 2, t.Valid p st (row L g) ∧
      a.loc = p.lseLoc (p.qOffset t.batch + t.rowOf st (row L g)) t.head ∧ a.size = 4

/-- **Every global write is of the output or the LSE** (`MemEvents.wr_global`), from the value
facts (the LSE words of the valid rows, the writeback boxes) and `MemEvents.store_epi`. -/
theorem wr_global (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (ht : ThreadFacts L X) (htr : Frame.Tracked (ctl p L) X)
    (htl : TileFacts L X (Thread.tileMap p L)) (hepv : EpiValues p L X (Thread.tileMap p L))
    (hlse : LseLoc p L X (Thread.tileMap p L))
    (hst : ∀ {g k pc al sp}, g < L.threads → At X g k ⟨pc, .tensorStore al sp⟩ → IsEpi L g) :
    ∀ {r a l}, X.Intent r a true → a.loc.space = .global → a.Covers l →
      p.oRegion.Contains l ∨ p.lseRegion.Contains l := by
  intro r a l hw hsp hc
  rcases globalWriteIntentSources hX hw hsp with ⟨⟨g, j⟩, pc, bs, rfl, -, he⟩ |
      ⟨⟨g, j⟩, x, y, k, pc, addr, spec, rfl, -, he, hloc, hsz⟩
  · have hg := Frame.lt_of_get hX he
    have hcr := globalWr_corr hp hX ht htr hg he rfl hsp
    obtain ⟨t, hT⟩ := htl.wr_tile hg he hsp
    obtain ⟨st, -, hval, hal, hsz⟩ := hlse hg hcr he rfl hsp t hT
    have hok := (Thread.tileOk hp hT).2
    have hq := Values.packedRow_lt hp hok.batch hval
    have hh := hok.head
    obtain ⟨h1, h2, h3, h4⟩ := hc
    rw [hsz] at h4
    rw [hal] at h1 h2 h3 h4
    simp only [Params.lseLoc, globalLoc] at h1 h2 h3 h4
    have hmul := Nat.mul_le_mul_right p.lseStride (show t.head ≤ p.heads - 1 by omega)
    exact .inr ⟨h1, h2, by simp only [Params.lseRegion]; omega,
      by simp only [Params.lseRegion]; omega⟩
  · have hg := Frame.lt_of_get hX he
    have hepi := hst hg he
    obtain ⟨t, hT⟩ := htl.store_tile hg he
    obtain ⟨st, sub, rfl⟩ := hepv.store_spec hg hepi he rfl t hT
    have hok := (Thread.tileOk hp hT).2
    rw [Values.writebackWriteLoc hp st sub x y k hok.batch hok.head] at hloc
    split_ifs at hloc with hcond
    obtain ⟨hx, -, hk, hrow⟩ := hcond
    have hl := covers_eq hsz hc
    rw [← Option.some.inj hloc] at hl
    rw [hl]
    exact .inl (Values.outputByte_in (Values.packedRow_lt hp hok.batch hrow) hok.head
      (by have := sub.isLt; omega) hk)

end
end PTX.Kernels.TmlFa4Fwd.Proof.Local.Glob

namespace PTX.Kernels.TmlFa4Fwd.Proof.Local
open PTX PTX.V5 PTX.Kernels.TmlFa4Fwd.Proof.Iface

variable {p : Params} {L : Launch} {m : Mem0} {X : Execution}

/-! ## The exported bundles -/

/-- **The memory events of each role** (`Iface.MemEvents`). Only `wr_global` uses the value facts
(the LSE words of the tile rows and the O boxes of the tensor stores). -/
theorem memEvents (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (ht : ThreadFacts L X) (htr : V5.Frame.Tracked (Thread.ctl p L) X)
    (htl : TileFacts L X (Thread.tileMap p L)) (hepv : EpiValues p L X (Thread.tileMap p L))
    (hlse : Glob.LseLoc p L X (Thread.tileMap p L)) : MemEvents p L X where
  rd_sh := LocalMem.Sh.rd_sh hp hX htr
  wr_sh := LocalMem.Sh.wr_sh hp hX htr
  rd_local := LocalMem.Gen.rd_local hX
  copy_ld := LocalMem.Kinds.copy_ld hp hX htr
  tma_box := LocalMem.Kinds.tma_box hp hX ht htr
  store_epi := LocalMem.Kinds.store_epi hp hX htr
  no_bulkPrefetch := LocalMem.Gen.no_bulkPrefetch hX
  wr_space := LocalMem.Gen.wr_space hX
  wr_global := Glob.wr_global hp hX ht htr htl hepv hlse (LocalMem.Kinds.store_epi hp hX htr)

/-- **The machine and static facts of the asynchronous obligations** (`Iface.AsyncFacts`). The
value facts give the `cp.async` sources (`LdValues.kv_any`). -/
theorem asyncFacts (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (ht : ThreadFacts L X) (htr : V5.Frame.Tracked (Thread.ctl p L) X) (hmem : MemEvents p L X)
    (hv : LdValues p L X (Thread.tileMap p L)) : AsyncFacts L m X :=
  asyncFacts_of hp hX hmem ht.mma (Glob.tmaMaps hp hX ht htr hmem.store_epi)
    (Glob.copyInputs hp hX hv hmem.copy_ld) (Glob.tensorInputs hp hX ht htr)

/-- **Local safety** (`Iface.LocalSafety`) from the open thread-machine facts: no undefined
behaviour (`hnu`, see `LocalUb.NoUb.noUb`), the global input reads (`hrd`, see
`LocalUb.GReads.globalReads`), the closed-form CTA-barrier pcs (`hB`) and `tcgen05` collectives
(`hT`). -/
theorem localSafety (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (ht : ThreadFacts L X) (htr : V5.Frame.Tracked (Thread.ctl p L) X) (hmem : MemEvents p L X)
    {D : Nat → RowData} (hv : ValueFacts p L X (Thread.tileMap p L) D) (hnu : ¬ HasUb X)
    (hrd : LocalUb.Unalloc.GlobalReads m X) (hB : LocalUb.Aligned.BarPcs L X)
    (hT : LocalUb.Aligned.TcSched L X) : LocalSafety L m X :=
  localSafety_of hp hX ht hmem (Glob.tmaMaps hp hX ht htr hmem.store_epi)
    (Glob.lseSites hp hX ht htr hnu)
    ⟨hnu, LocalUb.Unalloc.noUnalloc hp hX ht htr hmem hv hrd, LocalUb.Aligned.alignedTc hT,
      LocalUb.Aligned.alignedBar hp hX ht htr hB, LocalUb.Aligned.alignedReg hp hX ht htr⟩

end PTX.Kernels.TmlFa4Fwd.Proof.Local
