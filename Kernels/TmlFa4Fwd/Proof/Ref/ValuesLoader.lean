-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.TmlFa4Fwd.Proof.Ref.Trace
public import Kernels.TmlFa4Fwd.Proof.Iface.Values
import Kernels.TmlFa4Fwd.Proof.Ref.TraceStart
import Kernels.TmlFa4Fwd.Proof.Ref.LoaderV5
import Tactics.KernelRfl
import Tactics.PccClose
import Lemmas.V5.SiteStep.Tma

public section

/-! # The loader's tensor copies (`Ref/ValuesLoader.lean`)

Warp 14's TMA copies (`cp.async.bulk.tensor`) read off the loader machine's TMA sites `tc tg c`:
the tensor map (the map register holds parameter 9's or 11's pointer, `tc_map`), the copied box
(the Q groups' coordinate registers, `Loader.QBoxRegs`, `q_box_at`) and the global bytes the
copies read (in bounds of the Q or Bias tensor, `q_input`, `bias_input`).

* `tma_map`, `tma_bytes`: `Iface.LdValues.tma_map` and `Iface.LdFacts.tma_bytes`;
* `q_box`: `Iface.LdValues.q_box`, given the tile coordinates the loader state holds (`QRefs`,
  from the scheduler scan);
* `tensor_inputs`: the body of `Local.TensorInputs`. -/
namespace PTX.Kernels.TmlFa4Fwd.Proof.ValuesLoader
open PTX PTX.V5 PTX.V5.Core PTX.Kernels.TmlFa4Fwd.Proof.Iface PTX.Kernels.TmlFa4Fwd.Proof.Thread
open PTX.Kernels.TmlFa4Fwd.Proof.Arith32 PTX.Kernels.TmlFa4Fwd.Proof.Loader
noncomputable section

variable {p : Params} {L : Launch} {m : Mem0} {X : Execution}

theorem tc_check : (List.finRange 7).all (fun tg => (List.finRange 2).all (fun c =>
    match kernel.code[tcPc tg c]? with
    | some ⟨none, .cpTensor false false _ _ (.reg _) _ _ _ none .tile _⟩ => true
    | _ => false)) = true := by kernel_rfl


/-- A tensor copy issue fires the copy that `tensorLoadCopy` computes. -/
theorem tensor_issue {L : Launch} {g pc dreg mb : Nat} {t : TState} {doff moff : Int}
    {map : Opnd} {cs : List Opnd} {hint : Option Opnd} {e : Event} {o : Option TState}
    {a : Nat} {s : TensorCopy.Spec}
    (hf : Fires pc (tensorTmpl L g t (.cpTensor false false dreg doff map cs mb moff none .tile
      hint)) e o) (hk : e.kind = .tensorIssue a s) :
    tensorLoadCopy L g t false false dreg doff map cs mb moff .tile = .ok (a, s) := by
  obtain ⟨epc, ek⟩ := e
  simp only at hk
  subst hk
  simp only [tensorTmpl, bind, Except.bind, pure, Except.pure] at hf
  repeat' split at hf
  all_goals first
    | (simp [ofExec, Fires] at hf; done)
    | (simp only [ofExec, Fires, Event.mk.injEq, Kind.tensorIssue.injEq] at hf
       obtain ⟨⟨-, rfl, rfl⟩, -⟩ := hf
       assumption)

theorem tc_site {g w : Nat} {d : D} {e : Event} {a : Nat} {s : TensorCopy.Spec}
    (hE : Ev p L g w d e) (hk : e.kind = .tensorIssue a s) : ∃ tg c, d.site = .tc tg c := by
  rcases d with ⟨st, v, kk⟩
  cases st
  case word sk =>
    cases sk <;> simp only [Ev] at hE <;> rcases hE with ⟨_, h⟩ | ⟨_, h⟩ <;> simp_all
  case tc tg c => exact ⟨tg, c, rfl⟩
  all_goals simp only [Ev] at hE
  all_goals simp_all

/-- The map of a copy. -/
theorem copy_map {L : Launch} {g dreg mb : Nat} {t : TState} {doff moff : Int}
    {map : Opnd} {cs : List Opnd} {a : Nat} {s : TensorCopy.Spec}
    (h : tensorLoadCopy L g t false false dreg doff map cs mb moff .tile = .ok (a, s)) :
    tensorMap L g t map cs .tile = .ok (a, ⟨s.outer, s.descriptor⟩) := by
  unfold tensorLoadCopy at h
  cases hm : tensorMap L g t map cs .tile with
  | error f => simp [hm, bind, Except.bind] at h
  | ok r =>
    obtain ⟨a', o, d⟩ := r
    simp only [hm, bind, Except.bind, pure, Except.pure] at h
    repeat' split at h
    all_goals first
      | (cases h; done)
      | (simp at h; done)
      | (simp only [Except.ok.injEq, Prod.mk.injEq] at h
         obtain ⟨rfl, rfl⟩ := h
         rfl)

/-- The parts of a copy. -/
theorem copy_parts {L : Launch} {g dreg mb : Nat} {t : TState} {doff moff : Int}
    {map : Opnd} {cs : List Opnd} {a : Nat} {s : TensorCopy.Spec}
    (h : tensorLoadCopy L g t false false dreg doff map cs mb moff .tile = .ok (a, s)) :
    ∃ dst mbar vs, sharedEffAddr L g t false dreg doff = .ok dst ∧
      mbarLoc L g t mb moff = .ok mbar ∧ cs.mapM (readBits L g t 32) = .ok vs ∧
      s.origin = (fun axis : Fin (s.outer + 1) =>
        (BitVec.ofNat 32 (vs.getD axis.val 0).toNat).toInt) ∧
      s.sharedBase = dst ∧ s.rows = none ∧ s.mbar = mbar := by
  unfold tensorLoadCopy at h
  cases hm : tensorMap L g t map cs .tile with
  | error f => simp [hm, bind, Except.bind] at h
  | ok r =>
    obtain ⟨a', o, d⟩ := r
    simp only [hm, bind, Except.bind, pure, Except.pure] at h
    repeat' split at h
    all_goals first
      | (cases h; done)
      | (simp at h; done)
      | (simp only [Except.ok.injEq, Prod.mk.injEq] at h
         obtain ⟨rfl, rfl⟩ := h
         exact ⟨_, _, _, by assumption, by assumption, by assumption, rfl, rfl, rfl, rfl⟩)
      | exact absurd (by assumption : false = true) (by decide)

/-- The map address of a copy. -/
theorem copy_mapAddress {L : Launch} {g : Nat} {t : TState} {map : Opnd} {cs : List Opnd}
    {a o : Nat} {d : TensorDescriptor.Descriptor o}
    (h : tensorMap L g t map cs .tile = .ok (a, ⟨o, d⟩)) :
    tensorMapAddress L g t map = .ok a ∧ L.tensorMaps a = some ⟨o, d⟩ := by
  unfold tensorMap at h
  cases hm : tensorMapAddress L g t map with
  | error f => simp [hm, bind, Except.bind] at h
  | ok r =>
    simp only [hm, bind, Except.bind, pure, Except.pure] at h
    repeat' split at h
    all_goals first
      | (cases h; done)
      | (simp at h; done)
      | (simp only [Except.ok.injEq, Prod.mk.injEq] at h
         obtain ⟨rfl, h2⟩ := h
         refine ⟨rfl, ?_⟩
         rwa [← h2])

/-- The map address of a map register holding parameter `i`'s pointer. -/
theorem mapAddress_param (hp : Pre p L m) {g R : Nat} {t : TState} {i addr : Nat}
    {b : (outer : Nat) × TensorDescriptor.Descriptor outer}
    (hi : (i, addr, b) ∈ [(9, p.qMapAddress, ⟨2, p.qMap⟩), (10, p.oMapAddress, ⟨3, p.oMap⟩),
      (11, p.biasMapAddress, ⟨2, p.biasMap⟩)])
    (hr : t.regs R = some (tmap i)) {a : Nat} (h : tensorMapAddress L g t (.reg R) = .ok a) :
    a = addr := by
  obtain ⟨hpo, -⟩ := hp.maps i addr b hi
  simp only [tensorMapAddress, readValue, readReg, hr, bind, Except.bind, pure, Except.pure,
    hpo] at h
  repeat' split at h
  all_goals first | (cases h; done) | (simp at h; done) | (simp at h; omega)

/-- The instruction of a TMA copy site. -/
theorem tc_code (tg : Fin 7) (c : Fin 2) : ∃ dreg doff cs mb moff hint,
    kernel.code[tcPc tg c]? = some ⟨none, .cpTensor false false dreg doff
      (.reg (cpTensorMapAt (tcPc tg c))) cs mb moff none .tile hint⟩ := by
  have h := List.all_eq_true.mp (List.all_eq_true.mp tc_check tg (List.mem_finRange tg)) c
    (List.mem_finRange c)
  split at h
  · rename_i dreg doff R cs mb moff hint hc
    have hR : cpTensorMapAt (tcPc tg c) = R := by
      unfold cpTensorMapAt; rw [show kernel.code[tcPc tg c]? = _ from hc]
    exact ⟨dreg, doff, cs, mb, moff, hint, hR ▸ hc⟩
  · cases h

/-- **The tensor copy at a TMA site** of a loader state: its map and copy. -/
theorem tc_fires {g : Nat} {t : TState} {ins : Instr} {e : Event}
    {o : Option TState} {a : Nat} {sp : TensorCopy.Spec} {tg' : Fin 7} {c' : Fin 2}
    (hc : kernel.code[(Site.tc tg' c').pc]? = some ins)
    (hf : Fires (Site.tc tg' c').pc (eventTmpl Assumptions.all L g t ins.op) e o)
    (hk : e.kind = .tensorIssue a sp) :
    ∃ dreg doff cs mb moff, tensorLoadCopy L g t false false dreg doff
      (.reg (cpTensorMapAt (tcPc tg' c'))) cs mb moff .tile = .ok (a, sp) := by
  obtain ⟨dreg, doff, cs, mb, moff, hint, hcode⟩ := tc_code tg' c'
  have hi := Option.some.inj ((show kernel.code[(Site.tc tg' c').pc]? = _ from hc).symm.trans hcode)
  subst hi
  exact ⟨dreg, doff, cs, mb, moff, tensor_issue hf hk⟩

/-- The map of the copy at TMA site `tc tg c`. -/
@[expose] def tcMapAddress (p : Params) (tg : Fin 7) : Nat :=
  if tg.val = 0 ∨ tg.val = 2 then p.qMapAddress else p.biasMapAddress

/-- **The map of a TMA copy** of a loader state. -/
theorem tc_map (hp : Pre p L m) {g w : Nat} {d : D} {t : TState} {ins : Instr} {e : Event}
    {o : Option TState} {a : Nat} {sp : TensorCopy.Spec} {tg : Fin 7} {c : Fin 2}
    (hat : AtD p L g w d t) (hc : kernel.code[d.site.pc]? = some ins)
    (hf : Fires d.site.pc (eventTmpl Assumptions.all L g t ins.op) e o) (hs : d.site = .tc tg c)
    (hk : e.kind = .tensorIssue a sp) : a = tcMapAddress p tg := by
  rcases d with ⟨st, v, kk⟩
  simp only at hs
  subst hs
  obtain ⟨dreg, doff, cs, mb, moff, h⟩ := tc_fires hc hf hk
  have hr : t.regs (cpTensorMapAt (tcPc tg c)) =
      some (tmap (if tg.val = 0 ∨ tg.val = 2 then 9 else 11)) := hat.2.2.2.2.2.2.2.1
  have hA := (copy_mapAddress (copy_map h)).1
  unfold tcMapAddress
  split_ifs at hr ⊢
  · exact mapAddress_param hp (b := ⟨2, p.qMap⟩) (by simp) hr hA
  · exact mapAddress_param hp (b := ⟨2, p.biasMap⟩) (by simp) hr hA

/-- **A tensor copy issue is a loader warp-14 event at a TMA site**, with the site's register
state and instruction. -/
theorem issue_at (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (ht : Frame.Tracked (ctl p L) X) (hring : RingFacts L X) {g k : Nat} {e : Event} {a : Nat}
    {sp : TensorCopy.Spec} (hg : g < L.threads) (he : At X g k e)
    (hk : e.kind = .tensorIssue a sp) :
    ∃ (tg : Fin 7) (c : Fin 2) (v : V) (kk : Fin 2) (t : TState) (ins : Instr) (o : Option TState),
      Frame.stateAt (ctl p L) X g k = some (some (.inr ⟨.loader false, ⟨.tc tg c, v, kk⟩⟩)) ∧
      AtD p L g 14 ⟨.tc tg c, v, kk⟩ t ∧ kernel.code[(Site.tc tg c).pc]? = some ins ∧
      Fires (Site.tc tg c).pc (eventTmpl Assumptions.all L g t ins.op) e o ∧
      Ev p L g 14 ⟨.tc tg c, v, kk⟩ e := by
  have hub : ∀ f, e.kind ≠ .ub f := by rw [hk]; intros; simp
  obtain ⟨c0, -, hcp⟩ := hring.issue hg he hk
  have hw : Iface.warp L g = 14 := by cases c0 <;> simp_all [Mb.Copier]
  have hr' : Role.ofWarp (Thread.warp L g) = .loader false := by
    change Role.ofWarp (Iface.warp L g) = _
    rw [hw]; rfl
  rcases role_at hp hX ht he hub hr' with hs | ⟨d, hσ⟩
  · exfalso
    rcases TraceStart.start_kind hp hX hg he hub hs with
      ⟨_, _, _, _, _, _, h⟩ | ⟨_, _, h⟩ | ⟨_, h, -⟩ | h | h <;> rw [hk] at h <;> cases h
  · obtain ⟨t, ins, o, hat, hinv, hc, hf⟩ := fires hp hX he hub hσ
    have hE := Loader.shape hp hinv hat hc hf
    obtain ⟨tg, c, hs⟩ := tc_site hE hk
    rcases d with ⟨st, v, kk⟩
    simp only at hs
    subst hs
    exact ⟨tg, c, v, kk, t, ins, o, hσ, hat, hc, hf, hE⟩

/-- **The maps of the tensor loads** (`LdValues.tma_map`). -/
theorem tma_map (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (ht : Frame.Tracked (ctl p L) X) (hring : RingFacts L X) {g k : Nat} {e : Event} {a : Nat}
    {sp : TensorCopy.Spec} (hg : g < L.threads) (he : At X g k e)
    (hk : e.kind = .tensorIssue a sp) : a = p.qMapAddress ∨ a = p.biasMapAddress := by
  obtain ⟨tg, c, v, kk, t, ins, o, -, hat, hc, hf, -⟩ := issue_at hp hX ht hring hg he hk
  rw [tc_map hp hat hc hf rfl hk]
  unfold tcMapAddress
  split_ifs
  · exact .inl rfl
  · exact .inr rfl

theorem map_eq {a o o' : Nat} {d : TensorDescriptor.Descriptor o}
    {d' : TensorDescriptor.Descriptor o'}
    (h1 : L.tensorMaps a = some ⟨o, d⟩) (h2 : L.tensorMaps a = some ⟨o', d'⟩) :
    TensorTransfer.bytes d = TensorTransfer.bytes d' := by
  have h := Option.some.inj (h1.symm.trans h2)
  cases h
  rfl

/-- **Every tensor copy moves a 16384-byte box** (`LdFacts.tma_bytes`). -/
theorem tma_bytes (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (ht : Frame.Tracked (ctl p L) X) (hring : RingFacts L X) {g k : Nat} {e : Event} {a : Nat}
    {sp : TensorCopy.Spec} (hg : g < L.threads) (he : At X g k e)
    (hk : e.kind = .tensorIssue a sp) : TensorTransfer.bytes sp.descriptor = 16384 := by
  obtain ⟨tg, c, v, kk, t, ins, o, -, hat, hc, hf, -⟩ := issue_at hp hX ht hring hg he hk
  obtain ⟨dreg, doff, cs, mb, moff, h⟩ := tc_fires hc hf hk
  have hM := (copy_mapAddress (copy_map h)).2
  rcases tma_map hp hX ht hring hg he hk with rfl | rfl
  · obtain ⟨-, -, -, hq, -⟩ := hp.maps 9 p.qMapAddress ⟨2, p.qMap⟩ (by simp)
    rw [map_eq hM hq]
    simp [TensorTransfer.bytes, Params.qMap, TensorTile.rows, TensorTile.rowsOf,
      TensorTile.count, TensorTile.step, TensorDescriptor.Format.bytes]
  · obtain ⟨-, -, -, hq, -⟩ := hp.maps 11 p.biasMapAddress ⟨2, p.biasMap⟩ (by simp)
    rw [map_eq hM hq]
    simp [TensorTransfer.bytes, Params.biasMap, TensorTile.rows, TensorTile.rowsOf,
      TensorTile.count, TensorTile.step, TensorDescriptor.Format.bytes]

/-- A global source byte of a tensor copy is a byte of an in-bounds element of its map. -/
theorem global_of_source {s : TensorCopy.Spec} {slot : TensorTransfer.Slot s.descriptor} {b : Nat}
    (h : TensorCopy.source s slot = .global b) :
    ∃ c : Fin (s.outer + 1) → Int,
      TensorAddress.InBounds (TensorDescriptor.geometry s.descriptor) c ∧
      ∃ byte < s.descriptor.format.bytes,
        b = TensorAddress.byteAddress (TensorDescriptor.geometry s.descriptor) c byte := by
  unfold TensorCopy.source at h
  split at h
  · rename_i a ha
    simp only [TensorTransfer.Source.global.injEq] at h
    subst h
    simp only [TensorBox.globalAddress,
      TensorTransfer.globalAddress, TensorAddress.lookup] at ha
    split at ha
    · rename_i hc
      simp only [Option.some.injEq] at ha
      exact ⟨_, hc.1, slot.2.2.val, slot.2.2.isLt, ha.symm⟩
    · cases ha
  · cases h

theorem q_input (hp : Pre p L m) {o : Nat} {d : TensorDescriptor.Descriptor o}
    (hd : (⟨o, d⟩ : (o : Nat) × TensorDescriptor.Descriptor o) = ⟨2, p.qMap⟩)
    {c : Fin (o + 1) → Int} (hc : TensorAddress.InBounds (TensorDescriptor.geometry d) c)
    {byte : Nat} (hbyte : byte < d.format.bytes) :
    (∃ v, m ⟨.global, 0, TensorAddress.byteAddress (TensorDescriptor.geometry d) c byte⟩ =
      some (some v)) ∧ ∃ r ∈ p.inputRegions,
      r.Contains ⟨.global, 0, TensorAddress.byteAddress (TensorDescriptor.geometry d) c byte⟩ := by
  obtain ⟨rfl, hd⟩ := Sigma.mk.inj hd
  cases eq_of_heq hd
  have h0 := hc 0
  have h1 := hc 1
  have h2 := hc 2
  simp [TensorDescriptor.geometry, Params.qMap] at h0 h1 h2 hbyte
  have hbf : TensorDescriptor.Format.bf16.bytes = 2 := rfl
  rw [hbf] at hbyte
  have ha : TensorAddress.byteAddress (TensorDescriptor.geometry p.qMap) c byte =
      (p.qLoc (c 1).toNat (c 2).toNat (c 0).toNat).addr + byte := by
    simp only [TensorAddress.byteAddress, TensorDescriptor.geometry, Params.qMap,
      Params.qLoc, globalLoc]
    simp [Fin.sum_univ_succ, hbf]
    ring
  rw [ha]
  obtain ⟨v, hv⟩ : ∃ v, m ((p.qLoc (c 1).toNat (c 2).toNat (c 0).toNat).at byte) = some (some v) :=
    ⟨_, hp.qBytes _ (by omega) _ (by omega) _ (by omega) byte (by change byte < 2; omega)⟩
  refine ⟨⟨v, hv⟩, _, List.mem_cons_self .., ?_⟩
  simp only [Region.Contains, Params.qLoc, globalLoc, true_and]
  have hq : (c 1).toNat < p.totalQ := by omega
  have hh : (c 2).toNat < p.heads := by omega
  have hd0 : (c 0).toNat < 128 := by omega
  have hm : ((c 1).toNat * p.heads + (c 2).toNat + 1) ≤ p.totalQ * p.heads := by
    have : ((c 1).toNat + 1) * p.heads ≤ p.totalQ * p.heads := Nat.mul_le_mul_right _ hq
    nlinarith
  constructor
  · omega
  · nlinarith

theorem bias_input (hp : Pre p L m) {o : Nat} {d : TensorDescriptor.Descriptor o}
    (hd : (⟨o, d⟩ : (o : Nat) × TensorDescriptor.Descriptor o) = ⟨2, p.biasMap⟩)
    {c : Fin (o + 1) → Int} (hc : TensorAddress.InBounds (TensorDescriptor.geometry d) c)
    {byte : Nat} (hbyte : byte < d.format.bytes) :
    (∃ v, m ⟨.global, 0, TensorAddress.byteAddress (TensorDescriptor.geometry d) c byte⟩ =
      some (some v)) ∧ ∃ r ∈ p.inputRegions,
      r.Contains ⟨.global, 0, TensorAddress.byteAddress (TensorDescriptor.geometry d) c byte⟩ := by
  obtain ⟨rfl, hd⟩ := Sigma.mk.inj hd
  cases eq_of_heq hd
  have h0 := hc 0
  have h1 := hc 1
  have h2 := hc 2
  simp [TensorDescriptor.geometry, Params.biasMap] at h0 h1 h2 hbyte
  have hbf : TensorDescriptor.Format.bf16.bytes = 2 := rfl
  rw [hbf] at hbyte
  have ha : TensorAddress.byteAddress (TensorDescriptor.geometry p.biasMap) c byte =
      (p.biasLoc (c 1).toNat (c 2).toNat (c 0).toNat).addr + byte := by
    simp only [TensorAddress.byteAddress, TensorDescriptor.geometry, Params.biasMap,
      Params.biasLoc, globalLoc]
    simp [Fin.sum_univ_succ, hbf]
    ring
  rw [ha]
  have hq : (c 1).toNat < p.totalQ + 128 := by omega
  have hh : (c 2).toNat < p.heads := by omega
  have hd0 : (c 0).toNat < 1280 := by omega
  obtain ⟨v, hv⟩ : ∃ v, m ((p.biasLoc (c 1).toNat (c 2).toNat (c 0).toNat).at byte) =
      some (some v) := by
    refine ⟨_, hp.biasBytes _ hq _ hh _ hd0 byte ?_⟩
    cases p.bias (c 1).toNat (c 2).toNat (c 0).toNat <;> (change byte < 2; omega)
  refine ⟨⟨v, hv⟩, _, List.mem_cons_of_mem _ (List.mem_cons_self ..), ?_⟩
  simp only [Region.Contains, Params.biasLoc, globalLoc, true_and]
  have hm : ((c 1).toNat * p.heads + (c 2).toNat + 1) ≤ (p.totalQ + 128) * p.heads := by
    have : ((c 1).toNat + 1) * p.heads ≤ (p.totalQ + 128) * p.heads := Nat.mul_le_mul_right _ hq
    nlinarith
  constructor
  · omega
  · nlinarith

/-- **The global bytes a tensor load reads are input bytes with launch values** (the body of
`Local.TensorInputs`). -/
theorem tensor_inputs (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (ht : Frame.Tracked (ctl p L) X) (hring : RingFacts L X) :
    ∀ i a s, X.TensorIssue i a s → ∀ slot b, TensorCopy.source s slot = .global b →
      (∃ v, m ⟨.global, 0, b⟩ = some (some v)) ∧
        ∃ r ∈ p.inputRegions, r.Contains ⟨.global, 0, b⟩ := by
  rintro ⟨g, k⟩ a s ⟨pc, hi⟩ slot b hb
  have hg := Frame.lt_of_get hX hi
  have hk : (Event.mk pc (.tensorIssue a s)).kind = .tensorIssue a s := rfl
  obtain ⟨tg, c, v, kk, t, ins, o, -, hat, hc, hf, -⟩ := issue_at hp hX ht hring hg hi hk
  obtain ⟨dreg, doff, cs, mb, moff, h⟩ := tc_fires hc hf hk
  have hM := (copy_mapAddress (copy_map h)).2
  obtain ⟨cc, hcc, byte, hbyte, rfl⟩ := global_of_source hb
  rcases tma_map hp hX ht hring hg hi hk with rfl | rfl
  · obtain ⟨-, -, -, hq, -⟩ := hp.maps 9 p.qMapAddress ⟨2, p.qMap⟩ (by simp)
    exact q_input hp (Option.some.inj (hM.symm.trans hq)) hcc hbyte
  · obtain ⟨-, -, -, hq, -⟩ := hp.maps 11 p.biasMapAddress ⟨2, p.biasMap⟩ (by simp)
    exact bias_input hp (Option.some.inj (hM.symm.trans hq)) hcc hbyte

/-- **The box of a Q copy**, from its instruction and registers. -/
theorem q_box_site (hp : Pre p L m) {g pc doff mapR c0R c1R c2R : Nat} {moff : Int}
    {hint : Option Opnd} {t : TState} {ins : Instr} {e : Event} {o : Option TState} {a : Nat}
    {sp : TensorCopy.Spec} {x0 x1 x2 : BitVec 64}
    (hcode : kernel.code[pc]? = some ⟨none, .cpTensor false false 2535 doff (.reg mapR)
      [.reg c0R, .reg c1R, .reg c2R] 2535 moff none .tile hint⟩)
    (hc : kernel.code[pc]? = some ins)
    (hf : Fires pc (eventTmpl Assumptions.all L g t ins.op) e o) (hk : e.kind = .tensorIssue a sp)
    (hmap : t.regs mapR = some (tmap 9)) (h0 : t.regs c0R = some (w32 x0))
    (h1 : t.regs c1R = some (w32 x1)) (h2 : t.regs c2R = some (w32 x2))
    (hsb : t.regs 2535 = some (w32 (sbW L))) :
    a = p.qMapAddress ∧ sp.toTensorBox = ⟨2, p.qMap,
      ![(BitVec.ofNat 32 (truncBits 32 x0).toNat).toInt,
        (BitVec.ofNat 32 (truncBits 32 x1).toNat).toInt,
        (BitVec.ofNat 32 (truncBits 32 x2).toNat).toInt],
      ⟨.shared, g / L.block, (truncBits 32 (sbW L + BitVec.ofInt 64 doff)).toNat⟩, none⟩ := by
  obtain rfl := Option.some.inj (hc.symm.trans hcode)
  have h := tensor_issue hf hk
  have hA := (copy_mapAddress (copy_map h))
  have ha : a = p.qMapAddress := mapAddress_param hp (b := ⟨2, p.qMap⟩) (by simp) hmap hA.1
  subst ha
  obtain ⟨-, -, -, hq, -⟩ := hp.maps 9 p.qMapAddress ⟨2, p.qMap⟩ (by simp)
  have hd := Option.some.inj (hA.2.symm.trans hq)
  obtain ⟨dst, mbar, vs, hdst, -, hvs, horg, hsbase, hrows, -⟩ := copy_parts h
  refine ⟨rfl, ?_⟩
  rcases sp with ⟨⟨so, sd, sorg, ssb, srows⟩, smb, sca, sgr⟩
  simp only at hd horg hsbase hrows
  obtain ⟨rfl, hd⟩ := Sigma.mk.inj hd
  cases eq_of_heq hd
  subst hsbase hrows
  simp only [List.mapM_cons, List.mapM_nil, readBits, readReg, h0, h1, h2, bind, Except.bind,
    pure, Except.pure] at hvs
  simp only [Except.ok.injEq] at hvs
  subst hvs
  simp only [sharedEffAddr, readReg, hsb, readBits, bind, Except.bind, pure, Except.pure,
    Except.ok.injEq] at hdst
  subst hdst horg
  simp only [TensorBox.mk.injEq, heq_eq_eq, true_and, and_true]
  have hs := hp.shared.2.1
  refine ⟨?_, ?_⟩
  · funext axis
    fin_cases axis <;> rfl
  · have hsb32 : truncBits 32 (sbW L) = sbW L := by
      apply BitVec.eq_of_toNat_eq; simp [sbW, truncBits]; omega
    rw [hsb32]

theorem code_q00 : kernel.code[tcPc 0 0]? = some ⟨none, .cpTensor false false 2535 3072
    (.reg 7580) [.reg 1894, .reg 1087, .reg 7169] 2535 0 none .tile (some (.reg 7581))⟩ := by
  kernel_rfl
theorem code_q01 : kernel.code[tcPc 0 1]? = some ⟨none, .cpTensor false false 2535 19456
    (.reg 7582) [.reg 1896, .reg 1087, .reg 7169] 2535 0 none .tile (some (.reg 7583))⟩ := by
  kernel_rfl
theorem code_q20 : kernel.code[tcPc 2 0]? = some ⟨none, .cpTensor false false 2535 35840
    (.reg 7590) [.reg 1913, .reg 1912, .reg 7169] 2535 8 none .tile (some (.reg 7591))⟩ := by
  kernel_rfl
theorem code_q21 : kernel.code[tcPc 2 1]? = some ⟨none, .cpTensor false false 2535 52224
    (.reg 7592) [.reg 1916, .reg 1915, .reg 7169] 2535 8 none .tile (some (.reg 7593))⟩ := by
  kernel_rfl

theorem regs_q00 : cpTensorMapAt (tcPc 0 0) = 7580 ∧ cpTensorCoordAt (tcPc 0 0) 0 = 1894 ∧
    cpTensorCoordAt (tcPc 0 0) 1 = 1087 ∧ cpTensorCoordAt (tcPc 0 0) 2 = 7169 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide +kernel
theorem regs_q01 : cpTensorMapAt (tcPc 0 1) = 7582 ∧ cpTensorCoordAt (tcPc 0 1) 0 = 1896 ∧
    cpTensorCoordAt (tcPc 0 1) 1 = 1087 ∧ cpTensorCoordAt (tcPc 0 1) 2 = 7169 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide +kernel
theorem regs_q20 : cpTensorMapAt (tcPc 2 0) = 7590 ∧ cpTensorCoordAt (tcPc 2 0) 0 = 1913 ∧
    cpTensorCoordAt (tcPc 2 0) 1 = 1912 ∧ cpTensorCoordAt (tcPc 2 0) 2 = 7169 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide +kernel
theorem regs_q21 : cpTensorMapAt (tcPc 2 1) = 7592 ∧ cpTensorCoordAt (tcPc 2 1) 0 = 1916 ∧
    cpTensorCoordAt (tcPc 2 1) 1 = 1915 ∧ cpTensorCoordAt (tcPc 2 1) 2 = 7169 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide +kernel

private theorem smLoc_sb' (hp : Pre p L m) {g : Nat} (o : Int) (h0 : 0 ≤ o) (ho : o < 2 ^ 20) :
    smLoc L g (sbW L) o = ⟨.shared, g / L.block, L.sharedBase + o.toNat⟩ := by
  have := hp.shared.2.1
  simp only [smLoc, sbW, wrapAddr, truncBits, BitVec.toNat_ofNat, BitVec.toNat_add,
    BitVec.toNat_ofInt, Loc.mk.injEq, true_and]
  omega

private theorem smLoc_addi' (hp : Pre p L m) {g : Nat} (o : Int) (h0 : 0 ≤ o) (ho : o < 2 ^ 20) :
    smLoc L g (addi (sbW L) o) 0 = ⟨.shared, g / L.block, L.sharedBase + o.toNat⟩ := by
  have := hp.shared.2.1
  simp only [smLoc, addi, r32, i32, sbW, wrapAddr, truncBits, BitVec.toNat_ofNat,
    BitVec.toNat_add, BitVec.toNat_ofInt, Loc.mk.injEq, true_and]
  omega

/-- The TMA group of a copy completing on a Q-full object: group 0 (stage 0) or 2 (stage 1). -/
theorem q_group (hp : Pre p L m) {g : Nat} {tg : Fin 7} {st : Fin 2}
    (h : smLoc L g (tmaBarSpec L tg).1 (tmaBarSpec L tg).2 = (Mb.qFull st).loc L (cta L g)) :
    (tg.val = 0 ∧ st.val = 0) ∨ (tg.val = 2 ∧ st.val = 1) := by
  have hl : (Mb.qFull st).loc L (cta L g) = ⟨.shared, g / L.block, L.sharedBase + 8 * st.val⟩ :=
    rfl
  rw [hl] at h
  rcases tg with ⟨_ | _ | _ | _ | _ | _ | _ | n, ht⟩ <;> obtain ⟨_ | _ | n', hs⟩ := st <;>
    simp only [tmaBarSpec] at h <;>
    first
      | omega
      | (rw [smLoc_sb' hp _ (by norm_num) (by norm_num)] at h; simp at h; done)
      | (rw [smLoc_sb' hp _ (by norm_num) (by norm_num)] at h; simp at h; omega)
      | (rw [smLoc_addi' hp _ (by norm_num) (by norm_num)] at h; simp at h)
      | simp

theorem toInt_w {N : Nat} (h : N < 2 ^ 31) :
    (BitVec.ofNat 32 (truncBits 32 (BitVec.ofNat 64 N)).toNat).toInt = N := by
  have h1 : (truncBits 32 (BitVec.ofNat 64 N)).toNat = N := by
    simp [truncBits]; omega
  rw [h1, BitVec.toInt_eq_toNat_of_msb]
  · simp; omega
  · simp [BitVec.msb_eq_decide]; omega

theorem trunc_add {N : Nat} (h : N + 128 < 2 ^ 32) :
    truncBits 32 (BitVec.ofNat 64 N + i32 128) = BitVec.ofNat 64 (N + 128) := by
  apply BitVec.eq_of_toNat_eq
  simp [i32, truncBits]
  omega

/-- The tile coordinates the loader state holds at its TMA copies (from the scheduler scan;
WP2-C's reference invariant): the first query row of stage 0 and the head of the CTA's tile. -/
@[expose] def QRefs (p : Params) (L : Launch) (X : Execution) (T : TileMap) : Prop :=
  ∀ {g k : Nat} {v : V} {kk : Fin 2} {tg : Fin 7} {c : Fin 2}, g < L.threads →
    Frame.stateAt (ctl p L) X g k = some (some (.inr ⟨.loader false, ⟨.tc tg c, v, kk⟩⟩)) →
    ∀ t, T (cta L g) = some t →
      add32 v.sc.c0 v.su.r741 = BitVec.ofNat 64 (p.qOffset t.batch + t.row) ∧
      v.co.head = BitVec.ofNat 64 t.head ∧ p.qOffset t.batch + t.row + 128 < 2 ^ 31 ∧
      t.head < 2 ^ 31

theorem qBoxLoc_eq (c st q : Nat) (hst : st < 2) :
    qBoxLoc L c st q = ⟨.shared, c, L.sharedBase + (3072 + 32768 * st + 16384 * q)⟩ := by
  simp only [qBoxLoc, Sh.base, Loc.mk.injEq, true_and]
  rw [Nat.mod_eq_of_lt hst]
  omega

theorem box_eq (hp : Pre p L m) {g : Nat} {x0 x1 x2 : BitVec 64} {N0 N1 N2 off : Nat}
    (h0 : x0 = BitVec.ofNat 64 N0) (h1 : x1 = BitVec.ofNat 64 N1) (h2 : x2 = BitVec.ofNat 64 N2)
    (hb0 : N0 < 2 ^ 31) (hb1 : N1 < 2 ^ 31) (hb2 : N2 < 2 ^ 31) (hoff : off < 2 ^ 20) :
    (⟨2, p.qMap, ![(BitVec.ofNat 32 (truncBits 32 x0).toNat).toInt,
        (BitVec.ofNat 32 (truncBits 32 x1).toNat).toInt,
        (BitVec.ofNat 32 (truncBits 32 x2).toNat).toInt],
      ⟨.shared, g / L.block, (truncBits 32 (sbW L + BitVec.ofInt 64 off)).toNat⟩, none⟩ :
        TensorBox) =
      ⟨2, p.qMap, ![(N0 : Int), (N1 : Int), (N2 : Int)],
        ⟨.shared, g / L.block, L.sharedBase + off⟩, none⟩ := by
  subst h0 h1 h2
  have hs := hp.shared.2.1
  simp only [TensorBox.mk.injEq, heq_eq_eq, true_and, and_true]
  refine ⟨?_, ?_⟩
  · funext i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> first
        | exact toInt_w hb0 | exact toInt_w hb1 | exact toInt_w hb2
  · simp only [sbW, truncBits, BitVec.toNat_ofNat, BitVec.toNat_add, BitVec.toNat_ofInt,
      Loc.mk.injEq, true_and]
    omega

theorem sb_reg {g w : Nat} {d : D} {t : TState} (hat : AtD p L g w d t) :
    t.regs 2535 = some (w32 (sbW L)) := by
  have h := hat.2.2.2.2.1.2.2.2.2.1
  rw [show dstRegAt 25 = 2535 by decide +kernel] at h
  simpa [b32, w32, sbW] using h

/-- **The box of a Q copy** at a TMA site of a loader state holding the tile coordinates. -/
theorem q_box_at (hp : Pre p L m) {g w : Nat} {v : V} {kk : Fin 2} {tt : TState} {ins : Instr}
    {e : Event} {o : Option TState} {a : Nat} {sp : TensorCopy.Spec} {tg : Fin 7} {c : Fin 2}
    {st : Fin 2} {N H : Nat} (hat : AtD p L g w ⟨.tc tg c, v, kk⟩ tt)
    (hc : kernel.code[(Site.tc tg c).pc]? = some ins)
    (hf : Fires (Site.tc tg c).pc (eventTmpl Assumptions.all L g tt ins.op) e o)
    (hk : e.kind = .tensorIssue a sp)
    (hmb : sp.mbar = smLoc L g (tmaBarSpec L tg).1 (tmaBarSpec L tg).2)
    (hm : sp.mbar = (Mb.qFull st).loc L (cta L g))
    (hx1 : add32 v.sc.c0 v.su.r741 = BitVec.ofNat 64 N) (hx2 : v.co.head = BitVec.ofNat 64 H)
    (hb1 : N + 128 < 2 ^ 31) (hb2 : H < 2 ^ 31) :
    ∃ q < 2, a = p.qMapAddress ∧ sp.toTensorBox = ⟨2, p.qMap, ![((64 * q : Nat) : Int),
      ((N + 128 * st.val : Nat) : Int), ((H : Nat) : Int)], qBoxLoc L (cta L g) st.val q,
      none⟩ := by
  have hgrp := q_group hp (hmb.symm.trans hm)
  have hsb := sb_reg hat
  have hmapR := hat.2.2.2.2.2.2.2.1
  have hQB := hat.2.2.2.2.2.2.2.2.1
  rcases hgrp with ⟨htg, hst⟩ | ⟨htg, hst⟩
  · obtain rfl : tg = 0 := Fin.ext htg
    obtain rfl : st = 0 := Fin.ext hst
    obtain ⟨h0, h1, h2⟩ := hQB.1 (.inl rfl)
    simp only [Fin.val_zero, true_or, ↓reduceIte] at hmapR h1
    rw [hx1] at h1
    rw [hx2] at h2
    obtain rfl | rfl : c = 0 ∨ c = 1 := by fin_cases c <;> simp
    · rw [regs_q00.1] at hmapR
      rw [regs_q00.2.1] at h0
      rw [regs_q00.2.2.1] at h1
      rw [regs_q00.2.2.2] at h2
      obtain ⟨ha, hbox⟩ := q_box_site hp code_q00 hc hf hk hmapR h0 h1 h2 hsb
      refine ⟨0, by decide, ha, hbox.trans ?_⟩
      rw [box_eq hp (N0 := 0) (by decide) rfl rfl (by decide) (by omega) hb2 (by decide)]
      rw [qBoxLoc_eq _ _ _ (by decide)]
      congr 1
    · rw [regs_q01.1] at hmapR
      rw [regs_q01.2.1] at h0
      rw [regs_q01.2.2.1] at h1
      rw [regs_q01.2.2.2] at h2
      obtain ⟨ha, hbox⟩ := q_box_site hp code_q01 hc hf hk hmapR h0 h1 h2 hsb
      refine ⟨1, by decide, ha, hbox.trans ?_⟩
      rw [box_eq hp (N0 := 64) (by decide) rfl rfl (by decide) (by omega) hb2 (by decide)]
      rw [qBoxLoc_eq _ _ _ (by decide)]
      congr 1
  · obtain rfl : tg = 2 := Fin.ext htg
    obtain rfl : st = 1 := Fin.ext hst
    obtain ⟨h0, h1, h2⟩ := hQB.1 (.inr rfl)
    simp at hmapR h1
    rw [hx1, trunc_add (by omega)] at h1
    rw [hx2] at h2
    obtain rfl | rfl : c = 0 ∨ c = 1 := by fin_cases c <;> simp
    · rw [regs_q20.1] at hmapR
      rw [regs_q20.2.1] at h0
      rw [regs_q20.2.2.1] at h1
      rw [regs_q20.2.2.2] at h2
      obtain ⟨ha, hbox⟩ := q_box_site hp code_q20 hc hf hk hmapR h0 h1 h2 hsb
      refine ⟨0, by decide, ha, hbox.trans ?_⟩
      rw [box_eq hp (N0 := 0) (by decide) rfl rfl (by decide) (by omega) hb2 (by decide)]
      rw [qBoxLoc_eq _ _ _ (by decide)]
      congr 1
    · rw [regs_q21.1] at hmapR
      rw [regs_q21.2.1] at h0
      rw [regs_q21.2.2.1] at h1
      rw [regs_q21.2.2.2] at h2
      obtain ⟨ha, hbox⟩ := q_box_site hp code_q21 hc hf hk hmapR h0 h1 h2 hsb
      refine ⟨1, by decide, ha, hbox.trans ?_⟩
      rw [box_eq hp (N0 := 64) (by decide) rfl rfl (by decide) (by omega) hb2 (by decide)]
      rw [qBoxLoc_eq _ _ _ (by decide)]
      congr 1

/-- **The Q boxes** (`LdValues.q_box`), given the tile coordinates of the loader state. -/
theorem q_box (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (ht : Frame.Tracked (ctl p L) X) (hring : RingFacts L X) {T : TileMap} (hQ : QRefs p L X T)
    {g k : Nat} {e : Event} {a : Nat} {sp : TensorCopy.Spec} {st : Fin 2} (hg : g < L.threads)
    (he : At X g k e) (hk : e.kind = .tensorIssue a sp)
    (hm : sp.mbar = (Mb.qFull st).loc L (cta L g)) (t : Tile) (hT : T (cta L g) = some t) :
    ∃ q < 2, a = p.qMapAddress ∧ sp.toTensorBox = ⟨2, p.qMap, ![((64 * q : Nat) : Int),
      ((p.qOffset t.batch + t.row + 128 * st.val : Nat) : Int), ((t.head : Nat) : Int)],
      qBoxLoc L (cta L g) st.val q, none⟩ := by
  obtain ⟨tg, c, v, kk, tt, ins, o, hσ, hat, hc, hf, hE⟩ := issue_at hp hX ht hring hg he hk
  have hub : ∀ f, e.kind ≠ .ub f := by rw [hk]; intros; simp
  have hmb : sp.mbar = smLoc L g (tmaBarSpec L tg).1 (tmaBarSpec L tg).2 := by
    rcases hE with ⟨a', s', hk', hm'⟩ | ⟨f, hu⟩
    · rw [hk] at hk'
      simp only [Kind.tensorIssue.injEq] at hk'
      obtain ⟨rfl, rfl⟩ := hk'
      exact hm'
    · exact absurd hu (hub f)
  obtain ⟨hx1, hx2, hb1, hb2⟩ := hQ hg hσ t hT
  exact q_box_at hp hat hc hf hk hmb hm hx1 hx2 hb1 hb2


/-- The copy instructions of the TMA sites: base register `2535`, the map and coordinate
registers of `cpTensorMapAt` / `cpTensorCoordAt`. -/
theorem tc_regs_check : (List.finRange 7).all (fun tg => (List.finRange 2).all (fun c =>
    match kernel.code[tcPc tg c]? with
    | some ⟨none, .cpTensor false false 2535 _ (.reg mR) [.reg r0, .reg r1, .reg r2] _ _ none
        .tile _⟩ =>
      mR == cpTensorMapAt (tcPc tg c) && r0 == cpTensorCoordAt (tcPc tg c) 0 &&
        r1 == cpTensorCoordAt (tcPc tg c) 1 && r2 == cpTensorCoordAt (tcPc tg c) 2
    | _ => false)) = true := by kernel_rfl

theorem tc_code_regs (tg : Fin 7) (c : Fin 2) : ∃ doff mb moff hint,
    kernel.code[tcPc tg c]? = some ⟨none, .cpTensor false false 2535 doff
      (.reg (cpTensorMapAt (tcPc tg c)))
      [.reg (cpTensorCoordAt (tcPc tg c) 0), .reg (cpTensorCoordAt (tcPc tg c) 1),
        .reg (cpTensorCoordAt (tcPc tg c) 2)] mb moff none .tile hint⟩ := by
  have h := List.all_eq_true.mp (List.all_eq_true.mp tc_regs_check tg (List.mem_finRange tg)) c
    (List.mem_finRange c)
  split at h
  · rename_i doff mR r0 r1 r2 mb moff hint hc
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩ := h
    exact ⟨doff, mb, moff, hint, hc⟩
  · cases h

/-- **The box of a Bias copy**, from its map and coordinate registers. -/
theorem bias_box_site (hp : Pre p L m) {g : Nat} {tg : Fin 7} {c : Fin 2} {t : TState}
    {ins : Instr} {e : Event} {o : Option TState} {a : Nat} {sp : TensorCopy.Spec}
    {x0 x1 x2 : BitVec 64}
    (hc : kernel.code[(Site.tc tg c).pc]? = some ins)
    (hf : Fires (Site.tc tg c).pc (eventTmpl Assumptions.all L g t ins.op) e o)
    (hk : e.kind = .tensorIssue a sp)
    (hmap : t.regs (cpTensorMapAt (tcPc tg c)) = some (tmap 11))
    (h0 : t.regs (cpTensorCoordAt (tcPc tg c) 0) = some (w32 x0))
    (h1 : t.regs (cpTensorCoordAt (tcPc tg c) 1) = some (w32 x1))
    (h2 : t.regs (cpTensorCoordAt (tcPc tg c) 2) = some (w32 x2))
    (hsb : t.regs 2535 = some (w32 (sbW L))) :
    a = p.biasMapAddress ∧ ∃ doff : Int, sp.toTensorBox = ⟨2, p.biasMap,
      ![(BitVec.ofNat 32 (truncBits 32 x0).toNat).toInt,
        (BitVec.ofNat 32 (truncBits 32 x1).toNat).toInt,
        (BitVec.ofNat 32 (truncBits 32 x2).toNat).toInt],
      ⟨.shared, g / L.block, (truncBits 32 (sbW L + BitVec.ofInt 64 doff)).toNat⟩, none⟩ := by
  obtain ⟨doff, mb, moff, hint, hcode⟩ := tc_code_regs tg c
  have hi := Option.some.inj ((show kernel.code[(Site.tc tg c).pc]? = _ from hc).symm.trans hcode)
  subst hi
  have h := tensor_issue hf hk
  have hA := (copy_mapAddress (copy_map h))
  have ha : a = p.biasMapAddress :=
    mapAddress_param hp (b := ⟨2, p.biasMap⟩) (by simp) hmap hA.1
  subst ha
  obtain ⟨-, -, -, hq, -⟩ := hp.maps 11 p.biasMapAddress ⟨2, p.biasMap⟩ (by simp)
  have hd := Option.some.inj (hA.2.symm.trans hq)
  obtain ⟨dst, mbar, vs, hdst, -, hvs, horg, hsbase, hrows, -⟩ := copy_parts h
  refine ⟨rfl, doff, ?_⟩
  rcases sp with ⟨⟨so, sd, sorg, ssb, srows⟩, smb, sca, sgr⟩
  simp only at hd horg hsbase hrows
  obtain ⟨rfl, hd⟩ := Sigma.mk.inj hd
  cases eq_of_heq hd
  subst hsbase hrows
  simp only [List.mapM_cons, List.mapM_nil, readBits, readReg, h0, h1, h2, bind, Except.bind,
    pure, Except.pure] at hvs
  simp only [Except.ok.injEq] at hvs
  subst hvs
  simp only [sharedEffAddr, readReg, hsb, readBits, bind, Except.bind, pure, Except.pure,
    Except.ok.injEq] at hdst
  subst hdst horg
  simp only [TensorBox.mk.injEq, heq_eq_eq, true_and, and_true]
  have hs := hp.shared.2.1
  refine ⟨?_, ?_⟩
  · funext axis
    fin_cases axis <;> rfl
  · have hsb32 : truncBits 32 (sbW L) = sbW L := by
      apply BitVec.eq_of_toNat_eq; simp [sbW, truncBits]; omega
    rw [hsb32]

/-- **The box of a Bias copy** at a TMA site of a loader state (`Loader.QBoxRegs`): the round's
key block `biasCol`, the stage's first row and the head. -/
theorem bias_box_at (hp : Pre p L m) {g w : Nat} {v : V} {kk : Fin 2} {tt : TState} {ins : Instr}
    {e : Event} {o : Option TState} {a : Nat} {sp : TensorCopy.Spec} {tg : Fin 7} {c : Fin 2}
    (hat : AtD p L g w ⟨.tc tg c, v, kk⟩ tt)
    (hc : kernel.code[(Site.tc tg c).pc]? = some ins)
    (hf : Fires (Site.tc tg c).pc (eventTmpl Assumptions.all L g tt ins.op) e o)
    (hk : e.kind = .tensorIssue a sp) (h0 : tg.val ≠ 0) (h2 : tg.val ≠ 2) :
    a = p.biasMapAddress ∧ ∃ doff : Int, sp.toTensorBox = ⟨2, p.biasMap,
      ![(BitVec.ofNat 32 (truncBits 32 (biasCol v tg c)).toNat).toInt,
        (BitVec.ofNat 32 (truncBits 32 (if tg.val = 3 ∨ tg.val = 5 then
          truncBits 32 (add32 v.sc.c0 v.su.r741 + i32 128) else
          add32 v.sc.c0 v.su.r741)).toNat).toInt,
        (BitVec.ofNat 32 (truncBits 32 v.co.head).toNat).toInt],
      ⟨.shared, g / L.block, (truncBits 32 (sbW L + BitVec.ofInt 64 doff)).toNat⟩, none⟩ := by
  have hsb := sb_reg hat
  have hmapR := hat.2.2.2.2.2.2.2.1
  simp only [h0, h2, or_self, ↓reduceIte] at hmapR
  obtain ⟨x0, x1, x2⟩ := hat.2.2.2.2.2.2.2.2.1.2 h0 h2
  exact bias_box_site hp hc hf hk hmapR x0 x1 x2 hsb


/-! ## No undefined behaviour at the loader's sites

The sites of the loader machine whose event-shape table (`Loader.Ev`) admits undefined
behaviour fire none from a concrete state of the site: the scheduler and request reads
(`rd_noUb`: 4-aligned words of cu_q and used-K) and the page-table loads (`pgLd_noUb`: the warm
and steady rows are 4-aligned, `ptRow_al`; the first period's row `rd11` is a premise), the local
stores (`st_noUb`), the elections (`elect_noUb`), the row copies (`cp_noUb`: destination words
`cpDst_al`, source sizes `SzReady`; the global source address is a premise) and the tensor copies
(`tc_noUb`: map, slot, barrier, coordinates `QBoxRegs`, `biasCol_al`; the cache-policy register is
a premise, `AtD` does not record it). `site_noUb` assembles them with `Loader.shape`. -/

private theorem nu_reg {L : Launch} {g w r : Nat} {t : TState} {x : BitVec 64}
    (hr : t.regs r = some (.bits w x)) :
    readBits L g t w (.reg r) = .ok (truncBits w x) := by
  simp [readBits, readReg, hr, bind, Except.bind, pure, Except.pure]

/-- A 32-bit global load from a 4-aligned address is no undefined behaviour. -/
private theorem nu_ldg {L : Launch} {g pc r : Nat} {off : Int}
    {a : MemAccess} {t : TState} {e : Event} {o : Option TState} {x : BitVec 64}
    (hr : a.rule = some .threadAccess) (ha : a.kind = .load) (hsp : a.space = some .global)
    (hsem : a.sem = .weak) (hnc : a.nc = false) (hext : a.ext = .same) (hh : a.hints = {})
    (hregs : a.regs.length = 1) (hw : a.elem.width = 32) (hbase : a.addr.base = .reg r 64)
    (hoff : a.addr.off = off) (hsub : t.sub = 0) (hreg : t.regs r = some (.bits 64 x))
    (hal : (truncBits 64 x + BitVec.ofInt 64 off).toNat % 4 = 0)
    (hf : Fires pc (eventTmpl Assumptions.all L g t (.mem a)) e o) :
    ∀ f, e.kind ≠ .ub f := by
  have hlsp : a.locSpace? = some .global := by
    simp [MemAccess.locSpace?, ha, hext, hh, hsp, hbase]
  simp only [eventTmpl, memTmpl, hr, hlsp, hbase, ha, hsem, hnc, hoff, hregs, hw, loadTmpl,
    effAddr, nu_reg hreg, bind, Except.bind, pure, Except.pure, hsub] at hf
  cases hel : elemAcc ⟨.global, 0, (truncBits 64 x + BitVec.ofInt 64 off).toNat⟩ (32 / 8) 1 0 with
  | error f =>
    simp only [elemAcc, Nat.reduceDiv, Nat.reduceMul, hal, ne_eq, not_true_eq_false,
      Nat.succ_ne_zero, or_self, ↓reduceIte, pure, Except.pure, reduceCtorEq] at hel
  | ok acc =>
    simp only [hel, Bool.false_eq_true, ↓reduceIte, Fires] at hf
    obtain ⟨bs, -, he, -⟩ := hf
    intro f hk
    rw [he] at hk
    cases hk

/-- A local store of a register's own width to an aligned address is no undefined behaviour. -/
private theorem nu_stl {L : Launch} {g pc r rs bw : Nat} {off : Int}
    {a : MemAccess} {t : TState} {e : Event} {o : Option TState} {x y : BitVec 64}
    (hr : a.rule = some .threadAccess) (ha : a.kind = .store) (hsp : a.space = some .local)
    (hsem : a.sem = .weak) (hnc : a.nc = false) (hh : a.hints = {}) (hvec : a.vec = 1)
    (hw : a.elem.width = bw) (hbw : bw = 32 ∨ bw = 64)
    (hbase : a.addr.base = .reg r 64) (hoff : a.addr.off = off)
    (hsrcs : a.srcs = [.reg rs]) (hsub : t.sub = 0)
    (hreg : t.regs r = some (.bits 64 x)) (hval : t.regs rs = some (.bits bw y))
    (hal : wrapAddr 64 x off % (bw / 8) = 0)
    (hf : Fires pc (eventTmpl Assumptions.all L g t (.mem a)) e o) :
    ∀ f, e.kind ≠ .ub f := by
  have hlsp : a.locSpace? = none := by simp [MemAccess.locSpace?, hsp]
  have htr : wrapAddr 64 (truncBits 64 x) off = wrapAddr 64 x off := by
    simp [wrapAddr, truncBits]
  have hloc : accessLoc L g t a = .ok ⟨.local, g, wrapAddr 64 x off⟩ := by
    simp [accessLoc, hsp, hbase, hoff, nu_reg hreg, bind, Except.bind, pure,
      Except.pure, htr]
  have hrv : readValue L g t bw (.reg rs) = .ok (.bits bw y) := by
    rcases hbw with rfl | rfl <;> simp [readValue, readReg, hval, pure, Except.pure]
  have hstr : a.strongLocOk .local = true := by simp [MemAccess.strongLocOk, hsem]
  have hgo : a.hints.globalOnly = false := by rw [hh]; rfl
  have hsv : storeValue bw (.bits bw y) = .ok (.bits bw y) := storeValue_of_bytes rfl
  have hbw0 : bw / 8 ≠ 0 := by omega
  have hel : elemAcc ⟨.local, g, wrapAddr 64 x off⟩ (bw / 8) 1 0 =
      .ok { loc := (⟨.local, g, wrapAddr 64 x off⟩ : Loc).at (bw / 8 * 0), size := bw / 8 } := by
    simp only [elemAcc, Nat.mul_one, hal, hbw0, ne_eq, not_true_eq_false, or_self, ↓reduceIte,
      pure, Except.pure]
  simp only [eventTmpl, memTmpl, hr, hlsp, ha, hnc, hvec, hsrcs, hsub, accessTmpl,
    accessAcc, hloc, hw, bind, Except.bind, hgo, hstr,
    List.getElem?_cons_zero, Bool.false_or, Bool.false_and,
    show ((1 : Nat) == 8) = false by decide, show ((1 : Nat) == 4) = false by decide,
    ↓reduceIte, hrv, hel, hsv, Functor.map, Except.map, Fires] at hf
  intro f hk
  rw [hf.1] at hk
  cases hk

/-- An election with the full member mask is no undefined behaviour. -/
private theorem nu_elect {L : Launch} {g pc : Nat} {ty : Option DType} {dst : Option Nat}
    {pr : Nat} {t : TState} {e : Event} {o : Option TState}
    (hf : Fires pc (eventTmpl Assumptions.all L g t
      (.warp ⟨.elect, ty, [dst, some pr], [], some (.imm (-1))⟩)) e o) :
    ∀ f, e.kind ≠ .ub f := by
  have hm : readBits L g t 32 (.imm (-1)) = .ok (BitVec.ofNat 64 (2 ^ 32 - 1)) := by
    pcc_close [readBits, truncBits, pure, Except.pure]
  simp only [eventTmpl, warpTmpl, WarpInstr.rule, electTmpl, hm] at hf
  split_ifs at hf with hmem
  · simp only [Fires] at hf
    obtain ⟨inst, ld, h, -⟩ := hf
    intro f hk
    rw [h] at hk
    cases hk
  · exfalso
    apply hmem
    have hl : laneOf L g < 32 := Nat.mod_lt _ (by decide)
    refine ⟨hl, ?_⟩
    rw [BitVec.toNat_ofNat, show (2 ^ 32 - 1) % 2 ^ 64 = 2 ^ 32 - 1 by norm_num,
      Nat.testBit_two_pow_sub_one]
    simpa using hl

private theorem nu_tr64 (x : BitVec 64) : truncBits 64 x = x := by
  apply BitVec.eq_of_toNat_eq; simp [truncBits, x.isLt]

/-- A 16-byte `cp.async` with aligned addresses and a source size of at most 16 is no undefined
behaviour. -/
private theorem nu_cp {L : Launch} {g pc db sb r : Nat} {doff soff : Int}
    {t : TState} {e : Event} {o : Option TState} {dw sw z : BitVec 64}
    (hd : t.regs db = some (.bits 32 dw)) (hs : t.regs sb = some (.bits 64 sw))
    (hz : t.regs r = some (.bits 32 z)) (hz16 : (truncBits 32 z).toNat ≤ 16)
    (hda : wrapAddr 32 dw doff % 16 = 0) (hsa : (sw + BitVec.ofInt 64 soff).toNat % 16 = 0)
    (hf : Fires pc (eventTmpl Assumptions.all L g t
      (.cpAsync db doff sb soff 16 (.size (.reg r)) none)) e o) :
    ∀ f, e.kind ≠ .ub f := by
  have htr32 : (truncBits 32 (truncBits 32 dw + BitVec.ofInt 64 doff)).toNat =
      wrapAddr 32 dw doff := by
    simp only [wrapAddr, truncBits, BitVec.toNat_ofNat, BitVec.toNat_add]
    omega
  have hss : cpAsyncSourceSize L g t 16 (.size (.reg r)) = .ok (truncBits 32 z).toNat := by
    simp [cpAsyncSourceSize, nu_reg hz, hz16, bind, Except.bind, pure, Except.pure]
  simp only [eventTmpl, cpAsyncTmpl, sharedEffAddr, effAddr, readReg, hd, nu_reg hd,
    nu_reg hs, htr32, bulkPolicy, bind, Except.bind, pure, Except.pure, nu_tr64, hda, hsa,
    hss] at hf
  simp only [Nat.ofNat_pos, and_self, ↓reduceIte, ofExec, Fires] at hf
  intro f hk
  rw [hf.1] at hk
  cases hk

/-! ### The loader's global loads -/

/-- A 32-bit global load at `pc` from base register `base` plus `off`. -/
@[expose] def ldgOk (pc base : Nat) (off : Int) : Bool :=
  match kernel.code[pc]? with
  | some ⟨none, .mem a⟩ =>
    (a.rule == some .threadAccess) && (a.kind == .load) && (a.space == some .global) &&
    (a.sem == .weak) && (a.nc == false) && (a.ext == .same) && (a.hints == {}) &&
    (a.regs.length == 1) && (a.elem.width == 32) && (a.addr.base == .reg base 64) &&
    (a.addr.off == off)
  | _ => false

theorem ldg_chk : (ldgOk 186 (dstRegAt 185) 0 && ldgOk 245 (dstRegAt 244) 0 &&
    ldgOk 1750 (dstRegAt 1749) 0 && ldgOk 1805 (dstRegAt 1804) 0 &&
    ldgOk 381 (dstRegAt 380) 0 && ldgOk 382 (dstRegAt 380) 4 && ldgOk 385 (dstRegAt 384) 0 &&
    ldgOk 503 (dstRegAt 502) 0 && ldgOk 946 (dstRegAt 945) 0 &&
    ldgOk 1416 (dstRegAt 1415) 0) = true := by decide +kernel

private theorem nu_ldg_site {L : Launch} {g pc base : Nat} {off : Int} {t : TState}
    {ins : Instr} {e : Event} {o : Option TState} {x : BitVec 64}
    (hok : ldgOk pc base off = true) (hc : kernel.code[pc]? = some ins) (hsub : t.sub = 0)
    (hreg : t.regs base = some (.bits 64 x))
    (hal : (truncBits 64 x + BitVec.ofInt 64 off).toNat % 4 = 0)
    (hf : Fires pc (eventTmpl Assumptions.all L g t ins.op) e o) : ∀ f, e.kind ≠ .ub f := by
  unfold ldgOk at hok
  split at hok
  · rename_i a hcode
    simp only [Bool.and_eq_true, beq_iff_eq] at hok
    obtain rfl := Option.some.inj (hc.symm.trans hcode)
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩ := hok
    exact nu_ldg h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 hsub hreg hal hf
  · contradiction

/-! ### The loader's local stores -/

/-- A local store at `pc` of register `src` (`bw` bits) to base register `base`. -/
@[expose] def stlOk (pc base src bw : Nat) : Bool :=
  match kernel.code[pc]? with
  | some ⟨none, .mem a⟩ =>
    (a.rule == some .threadAccess) && (a.kind == .store) && (a.space == some .local) &&
    (a.sem == .weak) && (a.nc == false) && (a.hints == {}) && (a.vec == 1) &&
    (a.elem.width == bw) && (a.addr.base == .reg base 64) && (a.addr.off == 0) &&
    (a.srcs == [.reg src])
  | _ => false

theorem stl_chk : (stlOk 506 (dstRegAt 505) (dstRegAt 499) 32 &&
    stlOk 511 (dstRegAt 507) (dstRegAt 510) 32 &&
    stlOk 949 (dstRegAt 948) (dstRegAt 938) 32 && stlOk 953 (dstRegAt 950) (dstRegAt 952) 32 &&
    stlOk 1419 (dstRegAt 1418) (dstRegAt 1412) 32 &&
    stlOk 1423 (dstRegAt 1420) (dstRegAt 1422) 32) = true := by decide +kernel

theorem stl_pt_chk : (List.finRange 6).all (fun k =>
    stlOk (ptPPc k.val + 9) (dstRegAt (ptPPc k.val + 8)) (dstRegAt (ptPPc k.val + 6)) 64) =
    true := by decide +kernel

private theorem nu_stl_site {L : Launch} {g pc base src bw : Nat} {t : TState}
    {ins : Instr} {e : Event} {o : Option TState} {x y : BitVec 64}
    (hok : stlOk pc base src bw = true) (hbw : bw = 32 ∨ bw = 64)
    (hc : kernel.code[pc]? = some ins) (hsub : t.sub = 0)
    (hreg : t.regs base = some (.bits 64 x)) (hval : t.regs src = some (.bits bw y))
    (hal : wrapAddr 64 x 0 % (bw / 8) = 0)
    (hf : Fires pc (eventTmpl Assumptions.all L g t ins.op) e o) : ∀ f, e.kind ≠ .ub f := by
  unfold stlOk at hok
  split at hok
  · rename_i a hcode
    simp only [Bool.and_eq_true, beq_iff_eq] at hok
    obtain rfl := Option.some.inj (hc.symm.trans hcode)
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩ := hok
    exact nu_stl h1 h2 h3 h4 h5 h6 h7 h8 hbw h9 h10 h11 hsub hreg hval hal hf
  · contradiction

/-! ### The loader's elections -/

/-- An election with the full member mask at `pc`. -/
@[expose] def electOk (pc : Nat) : Bool :=
  match kernel.code[pc]? with
  | some ⟨none, .warp ⟨.elect, _, [_, some _], [], some (.imm (-1))⟩⟩ => true
  | _ => false

theorem elect_chk : (electOk 1896 && (List.finRange 7).all (fun tg =>
    (List.finRange 3).all (fun j => electOk (tePc tg j)))) = true := by decide +kernel

private theorem nu_elect_site {L : Launch} {g pc : Nat} {t : TState} {ins : Instr} {e : Event}
    {o : Option TState} (hok : electOk pc = true) (hc : kernel.code[pc]? = some ins)
    (hf : Fires pc (eventTmpl Assumptions.all L g t ins.op) e o) : ∀ f, e.kind ≠ .ub f := by
  unfold electOk at hok
  split at hok
  · rename_i hcode
    obtain rfl := Option.some.inj (hc.symm.trans hcode)
    exact nu_elect hf
  · contradiction

/-! ### The loader's row copies -/

/-- The 16-byte row copy `c` of row `i` of packet `k`: its destination register (the packet's
even or odd row base), source register, source-size register (the K half's) and offsets. -/
@[expose] def cpOk (k : Nat) (i : Fin 16) (c : Fin 2) : Bool :=
  match kernel.code[cpPc k i + c.val]? with
  | some ⟨none, .cpAsync db doff sb soff 16 (.size (.reg r)) none⟩ =>
    (db == if i.val % 2 = 0 then cpAsyncDstAt (cpPc k 0) else cpAsyncDstAt (cpPc k 1)) &&
    (sb == cpAsyncSrcAt (cpPc k i)) &&
    (r == cpAsyncSzAt (cpPc (if k % 2 = 1 then k - 1 else k) i)) &&
    (doff == ((2048 * (i.val / 2) + 16384 * c.val + if k = 1 then 32768 else 0 : Nat) : Int)) &&
    (soff == if c.val = 0 then 0 else 128)
  | _ => false

theorem cp_chk : (List.finRange 6).all (fun k => (List.finRange 16).all (fun i =>
    (List.finRange 2).all (fun c => cpOk k.val i c))) = true := by decide +kernel

private theorem nu_cp_site {L : Launch} {g k : Nat} {i : Fin 16} {c : Fin 2} {t : TState}
    {ins : Instr} {e : Event} {o : Option TState} {dw sw z : BitVec 64}
    (hok : cpOk k i c = true) (hc : kernel.code[cpPc k i + c.val]? = some ins)
    (hd : t.regs (if i.val % 2 = 0 then cpAsyncDstAt (cpPc k 0) else cpAsyncDstAt (cpPc k 1)) =
      some (.bits 32 dw))
    (hs : t.regs (cpAsyncSrcAt (cpPc k i)) = some (.bits 64 sw))
    (hz : t.regs (cpAsyncSzAt (cpPc (if k % 2 = 1 then k - 1 else k) i)) = some (.bits 32 z))
    (hz16 : (truncBits 32 z).toNat ≤ 16) (hdw : dw.toNat % 16 = 0)
    (hsa : (sw + BitVec.ofInt 64 (if c.val = 0 then 0 else 128)).toNat % 16 = 0)
    (hf : Fires (cpPc k i + c.val) (eventTmpl Assumptions.all L g t ins.op) e o) :
    ∀ f, e.kind ≠ .ub f := by
  unfold cpOk at hok
  split at hok
  · rename_i db doff sb soff r hcode
    simp only [Bool.and_eq_true, beq_iff_eq] at hok
    obtain ⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := hok
    obtain rfl := Option.some.inj (hc.symm.trans hcode)
    refine nu_cp hd hs hz hz16 ?_ hsa hf
    simp only [wrapAddr, truncBits, BitVec.toNat_ofNat, BitVec.toNat_add, BitVec.toNat_ofInt]
    have h16 : (((2048 * (i.val / 2) + 16384 * c.val + if k = 1 then 32768 else 0 : Nat) : Int) %
        ((2 ^ 64 : Nat) : Int)).toNat % 16 = 0 := by
      split <;> omega
    generalize (((2048 * (i.val / 2) + 16384 * c.val + if k = 1 then 32768 else 0 : Nat) : Int) %
        ((2 ^ 64 : Nat) : Int)).toNat = b at h16 ⊢
    omega
  · contradiction

/-! ### The loader's tensor copies -/

/-- The cache-policy register of the tensor copy at `pc`. -/
@[expose] def tcPolAt (pc : Nat) : Nat :=
  match kernel.code[pc]? with
  | some ⟨_, .cpTensor _ _ _ _ _ _ _ _ _ _ (some (.reg r))⟩ => r
  | _ => 0

/-- The tensor copy `c` of TMA group `tg`: destination base register `2535` plus a multiple of
128 inside the shared window, the map, coordinate and cache-policy registers, and the barrier
register (the group's or `2535`) plus a multiple of 8. -/
@[expose] def tcOk (tg : Fin 7) (c : Fin 2) : Bool :=
  match kernel.code[tcPc tg c]? with
  | some ⟨none, .cpTensor false false 2535 doff (.reg mR) [.reg r0, .reg r1, .reg r2] mb moff
      none .tile (some (.reg pr))⟩ =>
    (mR == cpTensorMapAt (tcPc tg c)) && (r0 == cpTensorCoordAt (tcPc tg c) 0) &&
    (r1 == cpTensorCoordAt (tcPc tg c) 1) && (r2 == cpTensorCoordAt (tcPc tg c) 2) &&
    (pr == tcPolAt (tcPc tg c)) && decide (0 ≤ doff) && (doff % 128 == 0) &&
    decide (doff < 232448) && (moff % 8 == 0) &&
    (mb == if tg.val = 1 ∨ tg.val = 4 ∨ tg.val = 6 then cpTensorBarAt (tcPc tg 0) else 2535)
  | _ => false

theorem tc_ok_chk : (List.finRange 7).all (fun tg => (List.finRange 2).all (fun c =>
    tcOk tg c)) = true := by decide +kernel

private theorem nu_mbar {L : Launch} {g r : Nat} {t : TState} {x : BitVec 64} {off : Int}
    (hr : t.regs r = some (.bits 32 x)) (hx : x.toNat % 8 = 0) (h8 : off % 8 = 0) :
    mbarLoc L g t r off = .ok (smLoc L g x off) := by
  have htr : (truncBits 32 (truncBits 32 x + BitVec.ofInt 64 off)).toNat = wrapAddr 32 x off := by
    simp only [wrapAddr, truncBits, BitVec.toNat_ofNat, BitVec.toNat_add]
    omega
  have hal : wrapAddr 32 x off % 8 = 0 := by
    simp only [wrapAddr, truncBits, BitVec.toNat_ofNat, BitVec.toNat_add, BitVec.toNat_ofInt]
    have e : ((off % ((2 ^ 64 : Nat) : Int)).toNat) % 8 = 0 := by omega
    generalize (off % ((2 ^ 64 : Nat) : Int)).toNat = b at e ⊢
    omega
  simp only [mbarLoc, sharedEffAddr, effAddr, readReg, hr, nu_reg hr, htr, bind,
    Except.bind, pure, Except.pure, smLoc, hal, ↓reduceIte]

/-- A tile-mode tensor load of a 2-D `bf16` map, to a 128-aligned slot of the shared window,
with an 8-aligned barrier, an 8-element aligned column coordinate and a defined cache policy, is
no undefined behaviour. -/
private theorem nu_tc (hp : Pre p L m) {g : Nat} (hg : g < L.threads) {pc : Nat} {ins : Instr}
    {t : TState} {e : Event} {o : Option TState} {doff moff : Int} {mR r0 r1 r2 mb pr a : Nat}
    {desc : TensorDescriptor.Descriptor 2} {x0 x1 x2 xp xb : BitVec 64}
    (hcode : kernel.code[pc]? = some ⟨none, .cpTensor false false 2535 doff (.reg mR)
      [.reg r0, .reg r1, .reg r2] mb moff none .tile (some (.reg pr))⟩)
    (hc : kernel.code[pc]? = some ins)
    (hta : tensorMapAddress L g t (.reg mR) = .ok a) (ha64 : a % 64 = 0)
    (hmaps : L.tensorMaps a = some ⟨2, desc⟩) (hv : TensorDescriptor.Valid desc)
    (hfmt : desc.format.bytes = 2)
    (hsb : t.regs 2535 = some (w32 (sbW L))) (hd0 : 0 ≤ doff) (hd128 : doff % 128 = 0)
    (hdlt : doff < 232448) (hb : t.regs mb = some (.bits 32 xb)) (hb8 : xb.toNat % 8 = 0)
    (hm8 : moff % 8 = 0)
    (h0 : t.regs r0 = some (.bits 32 x0)) (h1 : t.regs r1 = some (.bits 32 x1))
    (h2 : t.regs r2 = some (.bits 32 x2)) (hx0 : (truncBits 32 x0).toNat % 8 = 0)
    (hpol : t.regs pr = some (.bits 64 xp))
    (hf : Fires pc (eventTmpl Assumptions.all L g t ins.op) e o) : ∀ f, e.kind ≠ .ub f := by
  have hsh := hp.shared
  have hm : tensorMap L g t (.reg mR) [.reg r0, .reg r1, .reg r2] .tile = .ok (a, ⟨2, desc⟩) :=
    tensorMap_of_address hta ha64 hmaps rfl hv (.inl rfl)
  have hdo : doff = ((doff.toNat : Nat) : Int) := (Int.toNat_of_nonneg hd0).symm
  have hd : sharedEffAddr L g t false 2535 doff =
      .ok ⟨.shared, g / L.block, L.sharedBase + doff.toNat⟩ := by
    rw [hdo, Int.toNat_natCast]
    exact sharedEffAddr_b32_off (k := doff.toNat) hsb (by omega)
  have hmb : (if false then mbarClusterLoc L g t mb moff else mbarLoc L g t mb moff) =
      .ok (smLoc L g xb moff) := nu_mbar hb hb8 hm8
  have hvs : [Opnd.reg r0, .reg r1, .reg r2].mapM (readBits L g t 32) =
      .ok [truncBits 32 x0, truncBits 32 x1, truncBits 32 x2] := by
    simp [List.mapM_cons, List.mapM_nil, nu_reg h0, nu_reg h1, nu_reg h2, bind, Except.bind,
      pure, Except.pure]
  have hbox : TensorDescriptor.BoxAligned (TensorMode.transfer .tile desc)
      (fun axis => (BitVec.ofNat 32
        ([truncBits 32 x0, truncBits 32 x1, truncBits 32 x2].getD axis.val 0).toNat).toInt) := by
    simp only [TensorDescriptor.BoxAligned, TensorMode.transfer, Fin.val_zero,
      List.getD_cons_zero, hfmt]
    have hlt : (truncBits 32 x0).toNat < 2 ^ 32 := by
      simp only [truncBits, BitVec.toNat_ofNat]; omega
    rw [BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat]
    generalize (truncBits 32 x0).toNat = n at hx0 hlt
    rw [Nat.mod_eq_of_lt hlt]
    split <;> omega
  have hCta : g / L.block < L.grid := (Nat.div_lt_iff_lt_mul (by rw [hp.block]; decide)).2 hg
  have hCl : CtaInCluster L (g / L.block) (g / L.block) := ⟨hCta, hCta, rfl⟩
  have hr : TensorRoute L (g / L.block) false (if false then .two else .one)
      ⟨.shared, g / L.block, L.sharedBase + doff.toNat⟩ (smLoc L g xb moff) :=
    ⟨hp.launch.1, rfl, rfl, hCl, hCl, fun _ => ⟨rfl, rfl⟩,
      (sameCtaGroup_iff L .one _ _).2 ⟨hCl, rfl⟩⟩
  have hpo : cachePolicyRead L g t (some (.reg pr)) = .ok () := by
    simp [cachePolicyRead, nu_reg hpol, bind, Except.bind, pure, Except.pure]
  obtain ⟨he, -⟩ := site_cp_tensor_gen hc hcode hm hd (by simp only; omega) hmb hvs hbox hr hpo hf
  intro f hk
  rw [he] at hk
  cases hk

private theorem nu_al_sub32 {x y : BitVec 64} (hx : Al 3 x) (hy : Al 3 y) : Al 3 (sub32 x y) := by
  unfold Al at *
  simp only [sub32, r32, truncBits, BitVec.toNat_ofNat, BitVec.toNat_sub]
  omega

/-- The column coordinate of a Bias copy is a multiple of 8. -/
theorem biasCol_al (v : V) (tg : Fin 7) (c : Fin 2) : Al 3 (biasCol v tg c) := by
  unfold biasCol
  fin_cases c <;> split_ifs <;> (repeat (first | (with_reducible apply nu_al_sub32) | al_step))

private theorem nu_al_trunc {x : BitVec 64} (h : Al 3 x) : (truncBits 32 x).toNat % 8 = 0 := by
  unfold Al at h
  simp only [truncBits, BitVec.toNat_ofNat]
  omega

/-- **No tensor copy of a loader state fires undefined behaviour**, given its cache-policy
register (set by the copy's path, not recorded by `AtD`). -/
theorem tc_noUb (hp : Pre p L m) {g w : Nat} (hg : g < L.threads) {tg : Fin 7} {c : Fin 2}
    {v : V} {k : Fin 2} {t : TState} {ins : Instr} {e : Event} {o : Option TState}
    (hat : AtD p L g w ⟨.tc tg c, v, k⟩ t)
    (hc : kernel.code[(Site.tc tg c).pc]? = some ins)
    (hf : Fires (Site.tc tg c).pc (eventTmpl Assumptions.all L g t ins.op) e o)
    (hpol : ∃ x, t.regs (tcPolAt (tcPc tg c)) = some (.bits 64 x)) : ∀ f, e.kind ≠ .ub f := by
  have hok := List.all_eq_true.mp (List.all_eq_true.mp tc_ok_chk tg (List.mem_finRange tg)) c
    (List.mem_finRange c)
  unfold tcOk at hok
  split at hok
  · rename_i doff mR r0 r1 r2 mb moff pr hcode
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hok
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, hd0⟩, hd128⟩, hdlt⟩, hm8⟩, hmb⟩ := hok
    have hsb := sb_reg hat
    have hsh := hp.shared
    have hsb8 : (sbW L).toNat % 8 = 0 := by simp only [sbW, BitVec.toNat_ofNat]; omega
    have h320 : (addi (sbW L) 320).toNat % 8 = 0 :=
      al_addi (k := 3) (by decide) hsb8 (by unfold Al; decide)
    have hbar : ∃ xb, t.regs mb = some (.bits 32 xb) ∧ xb.toNat % 8 = 0 := by
      have hT := hat.2.2.2.2.2.1.2.2
      by_cases h146 : tg.val = 1 ∨ tg.val = 4 ∨ tg.val = 6
      · simp only [h146, ↓reduceIte] at hmb
        subst hmb
        fin_cases tg <;> simp at h146
        · exact ⟨_, hT.1, h320⟩
        · exact ⟨_, hT.1, h320⟩
        · exact ⟨_, hT.1, h320⟩
      · simp only [h146, ↓reduceIte] at hmb
        subst hmb
        exact ⟨_, hsb, hsb8⟩
    obtain ⟨xb, hb, hb8⟩ := hbar
    obtain ⟨xp, hxp⟩ := hpol
    have hmapR := hat.2.2.2.2.2.2.2.1
    have hQB : QBoxRegs v tg c t := hat.2.2.2.2.2.2.2.2.1
    by_cases hq : tg.val = 0 ∨ tg.val = 2
    · obtain ⟨h0, h1, h2⟩ := hQB.1 hq
      simp only [hq, ↓reduceIte] at hmapR
      obtain ⟨hm1, hm2, hm5, hm3, hm4, -⟩ := hp.maps 9 p.qMapAddress ⟨2, p.qMap⟩ (by simp)
      have hta : tensorMapAddress L g t (.reg (cpTensorMapAt (tcPc tg c))) = .ok p.qMapAddress :=
        tensorMapAddress_param_reg hmapR hm1 (by simp [mapParam, ParamObjectDecl.bytes]; omega)
      exact nu_tc hp hg hcode hc hta hm2 hm3 hm4 rfl hsb hd0 hd128 hdlt hb hb8 hm8 h0 h1 h2
        (by fin_cases c <;> decide) hxp hf
    · have hq0 : tg.val ≠ 0 := fun h => hq (.inl h)
      have hq2 : tg.val ≠ 2 := fun h => hq (.inr h)
      obtain ⟨h0, h1, h2⟩ := hQB.2 hq0 hq2
      simp only [hq, ↓reduceIte] at hmapR
      obtain ⟨hm1, hm2, hm5, hm3, hm4, -⟩ := hp.maps 11 p.biasMapAddress ⟨2, p.biasMap⟩ (by simp)
      have hta : tensorMapAddress L g t (.reg (cpTensorMapAt (tcPc tg c))) =
          .ok p.biasMapAddress :=
        tensorMapAddress_param_reg hmapR hm1 (by simp [mapParam, ParamObjectDecl.bytes]; omega)
      exact nu_tc hp hg hcode hc hta hm2 hm3 hm4 rfl hsb hd0 hd128 hdlt hb hb8 hm8 h0 h1 h2
        (nu_al_trunc (biasCol_al v tg c)) hxp hf
  · contradiction

/-! ### Row copies at a loader state -/

private theorem nu_shl1 {x : BitVec 64} (h : Al 3 x) : Al 4 (shl x 1) := by
  unfold Al at h ⊢
  unfold shl
  have h1 : (i32 1).toNat = 1 := by decide
  rw [h1]
  simp only [show ¬ (1 ≥ 32) by decide, ↓reduceIte, truncBits, BitVec.toNat_ofNat,
    BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, r32]
  omega

/-- The destination words of the row copies are multiples of 16. -/
theorem cpDst_al (hp : Pre p L m) (g : Nat) (v : V) (per : Per) (half : Bool) :
    Al 4 (cpDstWord L g v per half) ∧ Al 4 (cpDstWordOdd L g v per half) := by
  have hsb : Al 4 (sbW L) := by
    have := hp.shared.1
    unfold Al; simp only [sbW, BitVec.toNat_ofNat]; omega
  have hc : Al 4 (shl (andi (shl (tidW L g) 3) 56) 1) :=
    nu_shl1 (al_andi (by unfold Al; decide))
  cases per <;> cases half <;> simp only [cpDstWord, cpDstWordOdd] <;> constructor <;> al_tac

/-- The lane's column offset of its row copies (`RowRegsAt`). -/
abbrev cpCol (L : Launch) (g : Nat) (per : Per) (half : Bool) : BitVec 64 :=
  if per = .warm ∧ half then and64 (zext (shl (tidW L g) 4)) 112
  else wideU2 (andi (shl (tidW L g) 3) 56)

private theorem nu_pk_lt (per : Per) (half : Bool) : pk per half < 6 := by
  cases per <;> cases half <;> decide

private theorem nu_szK (per : Per) (half : Bool) :
    (if half then pk per half - 1 else pk per half) =
      (if pk per half % 2 = 1 then pk per half - 1 else pk per half) := by
  cases per <;> cases half <;> rfl

/-- **No row copy of a loader state fires undefined behaviour** when its global source address
(the row's pair of words plus the lane's column, plus 0 or 128) is a multiple of 16. -/
theorem cp_noUb (hp : Pre p L m) {g w : Nat} {per : Per} {half : Bool} {i : Fin 16} {c : Fin 2}
    {v : V} {k : Fin 2} {t : TState} {ins : Instr} {e : Event} {o : Option TState}
    (hat : AtD p L g w ⟨.cp per half i c, v, k⟩ t)
    (hc : kernel.code[(Site.cp per half i c).pc]? = some ins)
    (hf : Fires (Site.cp per half i c).pc (eventTmpl Assumptions.all L g t ins.op) e o)
    (hsrc : (add64 (v.x0 ||| v.x1 <<< 32) (cpCol L g per half) +
      BitVec.ofInt 64 (cpOff c)).toNat % 16 = 0) : ∀ f, e.kind ≠ .ub f := by
  have hok := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp cp_chk
    ⟨pk per half, nu_pk_lt per half⟩ (List.mem_finRange _)) i (List.mem_finRange _)) c
    (List.mem_finRange _)
  have hP := hat.2.2.2.2.2.1
  have hR := hat.2.2.2.2.2.2
  have hs : t.regs (cpAsyncSrcAt (cpPc (pk per half) i)) =
      some (w64 (add64 (v.x0 ||| v.x1 <<< 32) (cpCol L g per half))) :=
    hR.2.2.2.2.2.2.2.2 rfl
  have hz := hP.2.1 i (by cases half <;> simp)
  rw [nu_szK] at hz
  have hz16 : (truncBits 32 (sel (scmpi .gt .s (if per = .prime then lenPrime L g v else v.len)
      (8 * i.val)) (i32 16) (i32 0))).toNat ≤ 16 := by
    generalize scmpi .gt .s _ _ = b
    cases b <;> decide
  have hD := cpDst_al hp g v per half
  have hsa : (add64 (v.x0 ||| v.x1 <<< 32) (cpCol L g per half) +
      BitVec.ofInt 64 (if c.val = 0 then 0 else 128)).toNat % 16 = 0 := hsrc
  by_cases hev : i.val % 2 = 0
  · have hd : t.regs (cpAsyncDstAt (cpPc (pk per half) 0)) =
        some (w32 (cpDstWord L g v per half)) := hR.2.2.2.1 (.inr rfl)
    exact nu_cp_site hok hc (by simpa [hev] using hd) hs hz hz16 hD.1 hsa hf
  · have hd : t.regs (cpAsyncDstAt (cpPc (pk per half) 1)) =
        some (w32 (cpDstWordOdd L g v per half)) := by
      refine hR.2.2.2.2.1 ?_
      by_cases hi1 : i.val = 1
      · exact .inr ⟨hi1, rfl⟩
      · exact .inl (by omega)
    exact nu_cp_site hok hc (by simpa [hev] using hd) hs hz hz16 hD.2 hsa hf

/-! ### Reads, page-table loads, local stores and elections at a loader state -/

private theorem nu_addrU_al {base : Nat} (hb : base % 4 = 0) (i : BitVec 64) :
    (truncBits 64 (vbits (addrU base i)) + BitVec.ofInt 64 0).toNat % 4 = 0 := by
  have h4 : (i32 4).toNat = 4 := rfl
  simp only [vbits, h4]
  simp only [truncBits, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofInt]
  omega

private theorem nu_mul4 (z : Int) : ((z * 4) % 2 ^ 64).toNat % 4 = 0 := by
  have h1 : 0 ≤ (z * 4) % 2 ^ 64 := Int.emod_nonneg _ (by decide)
  have h2 : ((((z * 4) % 2 ^ 64).toNat : Nat) : Int) = (z * 4) % 2 ^ 64 := Int.toNat_of_nonneg h1
  omega

private theorem nu_addrS_al {base : Nat} (hb : base % 4 = 0) (i : BitVec 64) {off : Int}
    (ho : off % 4 = 0) :
    (truncBits 64 (vbits (addrS base i)) + BitVec.ofInt 64 off).toNat % 4 = 0 := by
  have h4 : toSigned 32 (i32 4) = 4 := by decide
  have hm := nu_mul4 (toSigned 32 (r32 i))
  have ho' : 0 ≤ off % 2 ^ 64 := Int.emod_nonneg _ (by decide)
  have ho2 : (((off % 2 ^ 64).toNat : Nat) : Int) = off % 2 ^ 64 := Int.toNat_of_nonneg ho'
  simp only [vbits, h4]
  simp only [truncBits, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofInt] at hm ⊢
  omega

private theorem nu_wide4_al {b : BitVec 64} (hb : b.toNat % 4 = 0) (r : BitVec 64) :
    (truncBits 64 (add64 b (wide4 r)) + BitVec.ofInt 64 0).toNat % 4 = 0 := by
  have h4 : toSigned 32 (i32 4) = 4 := by decide
  have hm := nu_mul4 (toSigned 32 (r32 r))
  simp only [wide4, mulWide, h4, show ((some IType.s == some IType.s) = true) = True by decide,
    ↓reduceIte]
  simp only [add64, r64, truncBits, BitVec.toNat_add, BitVec.toNat_ofNat,
    BitVec.toNat_ofInt] at hm ⊢
  omega

private theorem nu_shl64_2 (x : BitVec 64) : (shl64 x 2).toNat % 4 = 0 := by
  have h2 : (i32 2).toNat = 2 := by decide
  show (if (i32 2).toNat ≥ 64 then (0 : BitVec 64)
    else truncBits 64 (r64 x <<< (i32 2).toNat)).toNat % 4 = 0
  rw [h2]
  simp only [show ¬ (2 ≥ 64) by decide, ↓reduceIte, truncBits, BitVec.toNat_ofNat,
    BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  omega

/-- The warm and steady page-table rows are 4-aligned. -/
theorem ptRow_al (hp : Pre p L m) (v : V) : (ptRow p v).toNat % 4 = 0 := by
  have hb : p.pageTableBase % 4 = 0 := hp.alignment.2.2.2.2.2.2.2.2.2.2.1
  have hs := nu_shl64_2 (mul64 (BitVec.ofNat 64 p.pageTableStride) (sext (chosen v.sc)))
  show (add64 (BitVec.ofNat 64 p.pageTableBase) (shl64 (mul64 (BitVec.ofNat 64 p.pageTableStride)
    (sext (chosen v.sc))) 2)).toNat % 4 = 0
  generalize shl64 (mul64 (BitVec.ofNat 64 p.pageTableStride) (sext (chosen v.sc))) 2 = y at hs
  simp only [add64, r64, truncBits, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

private theorem nu_sub0 {p : Params} {L : Launch} {g w : Nat} {d : D} {t : TState}
    (hat : AtD p L g w d t) (hinv : (code p L g w).inv d) (hm : d.site.midOk d.k = False) :
    t.sub = 0 := by
  rw [hat.2.2.1]
  rcases hinv with h | h
  · rw [h]; rfl
  · rw [hm] at h; exact h.elim

private theorem ldg_each : ldgOk 186 (dstRegAt 185) 0 = true ∧ ldgOk 245 (dstRegAt 244) 0 = true ∧
    ldgOk 1750 (dstRegAt 1749) 0 = true ∧ ldgOk 1805 (dstRegAt 1804) 0 = true ∧
    ldgOk 381 (dstRegAt 380) 0 = true ∧ ldgOk 382 (dstRegAt 380) 4 = true ∧
    ldgOk 385 (dstRegAt 384) 0 = true ∧ ldgOk 503 (dstRegAt 502) 0 = true ∧
    ldgOk 946 (dstRegAt 945) 0 = true ∧ ldgOk 1416 (dstRegAt 1415) 0 = true := by
  have h := ldg_chk
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩

/-- **The scheduler and request reads of a loader state fire no undefined behaviour**: 4-aligned
words of the launch's cu_q and used-K arrays. -/
theorem rd_noUb (hp : Pre p L m) {g w : Nat} {d : D} {t : TState} {ins : Instr} {e : Event}
    {o : Option TState} (hat : AtD p L g w d t) (hinv : (code p L g w).inv d)
    (hc : kernel.code[d.site.pc]? = some ins)
    (hf : Fires d.site.pc (eventTmpl Assumptions.all L g t ins.op) e o)
    (hs : (∃ k, d.site = .word k) ∨ d.site = .q0 ∨ d.site = .q1 ∨ d.site = .uk) :
    ∀ f, e.kind ≠ .ub f := by
  have hcq : p.cuQBase % 4 = 0 := hp.alignment.2.2.2.2.2.2.2.2.1
  have huk : p.usedKBase % 4 = 0 := hp.alignment.2.2.2.2.2.2.2.2.2.1
  have hL := ldg_each
  obtain ⟨site, v, kk⟩ := d
  dsimp only at hs
  rcases hs with ⟨k, rfl⟩ | rfl | rfl | rfl
  · have hsub := nu_sub0 hat hinv rfl
    cases k
    · exact nu_ldg_site hL.1 hc hsub hat.2.2.2.2.2.2.2 (nu_addrU_al hcq _) hf
    · exact nu_ldg_site hL.2.1 hc hsub hat.2.2.2.2.2.2.2 (nu_addrS_al hcq _ (by decide)) hf
    · exact nu_ldg_site hL.2.2.1 hc hsub hat.2.2.2.2.2.2.2 (nu_addrU_al hcq _) hf
    · exact nu_ldg_site hL.2.2.2.1 hc hsub hat.2.2.2.2.2.2.2 (nu_addrS_al hcq _ (by decide)) hf
  · exact nu_ldg_site hL.2.2.2.2.1 hc (nu_sub0 hat hinv rfl) hat.2.2.2.2.2.2.2.2.2.1
      (nu_addrS_al hcq _ (by decide)) hf
  · exact nu_ldg_site hL.2.2.2.2.2.1 hc (nu_sub0 hat hinv rfl) hat.2.2.2.2.2.2.2.2.2.1
      (nu_addrS_al hcq _ (by decide)) hf
  · exact nu_ldg_site hL.2.2.2.2.2.2.1 hc (nu_sub0 hat hinv rfl) hat.2.2.2.2.2.2.2.2.1
      (nu_addrS_al huk _ (by decide)) hf

/-- **The page-table loads of a loader state fire no undefined behaviour** when the first
period's table row `rd11` is 4-aligned (the warm and steady rows are, `ptRow_al`). -/
theorem pgLd_noUb (hp : Pre p L m) {g w : Nat} {per : Per} {it : Fin 2} {v : V} {k : Fin 2}
    {t : TState} {ins : Instr} {e : Event} {o : Option TState}
    (hat : AtD p L g w ⟨.pgLd per it, v, k⟩ t) (hinv : (code p L g w).inv ⟨.pgLd per it, v, k⟩)
    (hc : kernel.code[(Site.pgLd per it).pc]? = some ins)
    (hf : Fires (Site.pgLd per it).pc (eventTmpl Assumptions.all L g t ins.op) e o)
    (hrd : per = .prime → v.su.rd11.toNat % 4 = 0) : ∀ f, e.kind ≠ .ub f := by
  have hsub := nu_sub0 hat hinv rfl
  have hL := ldg_each
  cases per
  · exact nu_ldg_site hL.2.2.2.2.2.2.2.1 hc hsub (hat.2.2.2.2.2.2.2.2.2.2.2.2.1 rfl)
      (nu_wide4_al (hrd rfl) _) hf
  · exact nu_ldg_site hL.2.2.2.2.2.2.2.2.1 hc hsub (hat.2.2.2.2.2.2.2.2.2.2.2.2.2.1 rfl)
      (nu_wide4_al (ptRow_al hp v) _) hf
  · exact nu_ldg_site hL.2.2.2.2.2.2.2.2.2 hc hsub (hat.2.2.2.2.2.2.2.2.2.2.2.2.2.1 rfl)
      (nu_wide4_al (ptRow_al hp v) _) hf

private theorem stl_each : stlOk 506 (dstRegAt 505) (dstRegAt 499) 32 = true ∧
    stlOk 511 (dstRegAt 507) (dstRegAt 510) 32 = true ∧
    stlOk 949 (dstRegAt 948) (dstRegAt 938) 32 = true ∧
    stlOk 953 (dstRegAt 950) (dstRegAt 952) 32 = true ∧
    stlOk 1419 (dstRegAt 1418) (dstRegAt 1412) 32 = true ∧
    stlOk 1423 (dstRegAt 1420) (dstRegAt 1422) 32 = true := by
  have h := stl_chk
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6⟩

private theorem nu_lb4 (hp : Pre p L m) (o : Nat) (ho : o % 4 = 0) (it : Fin 2) :
    wrapAddr 64 (add64 (lb L o) (wideU4 (i32 it.val))) 0 % (32 / 8) = 0 := by
  have hl := hp.localMemory.1
  have hw : (wideU4 (i32 it.val)).toNat % 4 = 0 := by fin_cases it <;> decide
  generalize wideU4 (i32 it.val) = y at hw
  simp only [wrapAddr, add64, r64, lb, truncBits, BitVec.toNat_add, BitVec.toNat_ofNat,
    BitVec.toNat_ofInt]
  omega

private theorem nu_shl64_3 (x : BitVec 64) : (shl64 x 3).toNat % 8 = 0 := by
  have h3 : (i32 3).toNat = 3 := by decide
  show (if (i32 3).toNat ≥ 64 then (0 : BitVec 64)
    else truncBits 64 (r64 x <<< (i32 3).toNat)).toNat % 8 = 0
  rw [h3]
  simp only [show ¬ (3 ≥ 64) by decide, ↓reduceIte, truncBits, BitVec.toNat_ofNat,
    BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  omega

private theorem nu_lb8 (hp : Pre p L m) (k : Nat) (it : Fin 2) :
    wrapAddr 64 (add64 (if k = 2 ∨ k = 4 then lb L 32 else lb L 0) (shl64 (m64 it.val) 3)) 0 %
      (64 / 8) = 0 := by
  have hl := hp.localMemory.1
  have hw := nu_shl64_3 (m64 it.val)
  generalize shl64 (m64 it.val) 3 = y at hw
  split <;> simp only [wrapAddr, add64, r64, lb, truncBits, BitVec.toNat_add, BitVec.toNat_ofNat,
    BitVec.toNat_ofInt] <;> omega

/-- **The local stores of a loader state fire no undefined behaviour**: the page-table word and
row of the page loop (4-aligned) and the row pointers of the pointer loops (8-aligned), at the
lane's 32-byte aligned local window. -/
theorem st_noUb (hp : Pre p L m) {g w : Nat} {d : D} {t : TState} {ins : Instr} {e : Event}
    {o : Option TState} (hat : AtD p L g w d t) (hinv : (code p L g w).inv d)
    (hc : kernel.code[d.site.pc]? = some ins)
    (hf : Fires d.site.pc (eventTmpl Assumptions.all L g t ins.op) e o)
    (hs : (∃ per it, d.site = .pgSt per it) ∨ (∃ per it, d.site = .rwSt per it) ∨
      ∃ per half it, d.site = .ptS per half it) : ∀ f, e.kind ≠ .ub f := by
  have hS := stl_each
  obtain ⟨site, v, kk⟩ := d
  dsimp only at hs
  rcases hs with ⟨per, it, rfl⟩ | ⟨per, it, rfl⟩ | ⟨per, half, it, rfl⟩
  · have hsub := nu_sub0 hat hinv rfl
    have hal := nu_lb4 hp 96 (by decide) it
    cases per
    · have h := hat.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide)
      exact nu_stl_site hS.1 (.inl rfl) hc hsub h.2.2 h.1 hal hf
    · have h := hat.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide)
      exact nu_stl_site hS.2.2.1 (.inl rfl) hc hsub h.2.2 h.1 hal hf
    · have h := hat.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide)
      exact nu_stl_site hS.2.2.2.2.1 (.inl rfl) hc hsub h.2.2 h.1 hal hf
  · have hsub := nu_sub0 hat hinv rfl
    have hal := nu_lb4 hp 64 (by decide) it
    cases per
    · have h := hat.2.2.2.2.2.2.2.2.2.2.2.2.2.2 (by decide)
      exact nu_stl_site hS.2.1 (.inl rfl) hc hsub h.1 h.2 hal hf
    · have h := hat.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 (by decide)
      exact nu_stl_site hS.2.2.2.1 (.inl rfl) hc hsub h.1 h.2 hal hf
    · have h := hat.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 (by decide)
      exact nu_stl_site hS.2.2.2.2.2 (.inl rfl) hc hsub h.1 h.2 hal hf
  · have hsub := nu_sub0 hat hinv rfl
    have hok := List.all_eq_true.mp stl_pt_chk ⟨pk per half, nu_pk_lt per half⟩
      (List.mem_finRange _)
    have h := hat.2.2.2.2.2.2.1.2.2.2.2.2 (by decide)
    exact nu_stl_site hok (.inr rfl) hc hsub h.2.2 h.2.1 (nu_lb8 hp _ it) hf

/-- **The elections of a loader state fire no undefined behaviour** (full member mask). -/
theorem elect_noUb {L : Launch} {g : Nat} {d : D} {t : TState} {ins : Instr} {e : Event}
    {o : Option TState} (hc : kernel.code[d.site.pc]? = some ins)
    (hf : Fires d.site.pc (eventTmpl Assumptions.all L g t ins.op) e o)
    (hs : (∃ tg j, d.site = .te tg j) ∨ d.site = .de) : ∀ f, e.kind ≠ .ub f := by
  have h := elect_chk
  simp only [Bool.and_eq_true] at h
  obtain ⟨site, v, kk⟩ := d
  dsimp only at hs
  rcases hs with ⟨tg, j, rfl⟩ | rfl
  · exact nu_elect_site (List.all_eq_true.mp (List.all_eq_true.mp h.2 tg (List.mem_finRange _))
      j (List.mem_finRange _)) hc hf
  · exact nu_elect_site h.1 hc hf

/-- **No site of a loader state fires undefined behaviour**, given the row copies' global source
alignment (`hcp`), the first period's page-table row alignment (`hpg`) and the tensor copies'
cache-policy registers (`hpol`). -/
theorem site_noUb (hp : Pre p L m) {g w : Nat} (hg : g < L.threads) {d : D} {t : TState}
    {ins : Instr} {e : Event} {o : Option TState} (hat : AtD p L g w d t)
    (hinv : (code p L g w).inv d) (hc : kernel.code[d.site.pc]? = some ins)
    (hf : Fires d.site.pc (eventTmpl Assumptions.all L g t ins.op) e o)
    (hcp : ∀ per half i c, d.site = .cp per half i c →
      (add64 (d.v.x0 ||| d.v.x1 <<< 32) (cpCol L g per half) +
        BitVec.ofInt 64 (cpOff c)).toNat % 16 = 0)
    (hpg : ∀ it, d.site = .pgLd .prime it → d.v.su.rd11.toNat % 4 = 0)
    (hpol : ∀ tg c, d.site = .tc tg c → ∃ x, t.regs (tcPolAt (tcPc tg c)) = some (.bits 64 x)) :
    ∀ f, e.kind ≠ .ub f := by
  have hev := Loader.shape hp hinv hat hc hf
  obtain ⟨site, v, kk⟩ := d
  cases site
  case word k => exact rd_noUb hp hat hinv hc hf (.inl ⟨k, rfl⟩)
  case q0 => exact rd_noUb hp hat hinv hc hf (.inr (.inl rfl))
  case q1 => exact rd_noUb hp hat hinv hc hf (.inr (.inr (.inl rfl)))
  case uk => exact rd_noUb hp hat hinv hc hf (.inr (.inr (.inr rfl)))
  case pgLd per it =>
    exact pgLd_noUb hp hat hinv hc hf (fun h => by subst h; exact hpg it rfl)
  case pgSt per it => exact st_noUb hp hat hinv hc hf (.inl ⟨per, it, rfl⟩)
  case rwSt per it => exact st_noUb hp hat hinv hc hf (.inr (.inl ⟨per, it, rfl⟩))
  case ptS per half it => exact st_noUb hp hat hinv hc hf (.inr (.inr ⟨per, half, it, rfl⟩))
  case te tg j => exact elect_noUb hc hf (.inl ⟨tg, j, rfl⟩)
  case de => exact elect_noUb hc hf (.inr rfl)
  case cp per half i c => exact cp_noUb hp hat hc hf (hcp per half i c rfl)
  case tc tg c => exact tc_noUb hp hg hat hc hf (hpol tg c rfl)
  all_goals
    intro f hk
    obtain ⟨pc, kd⟩ := e
    simp only at hk
    subst hk
    simp [Ev] at hev


/-- The cache-policy register of a TMA copy is `Loader.cpTensorPolAt`'s. -/
theorem tcPolAt_eq (tg : Fin 7) (c : Fin 2) :
    tcPolAt (tcPc tg c) = cpTensorPolAt (tcPc tg c) := by
  fin_cases tg <;> fin_cases c <;> decide +kernel

/-- **A TMA copy site holds its 64-bit cache-policy word** (`Loader.SiteRegs (.tc tg c)`). -/
theorem tc_pol {g w : Nat} {d : D} {t : TState} {tg : Fin 7} {c : Fin 2}
    (hat : AtD p L g w d t) (hs : d.site = .tc tg c) :
    ∃ x, t.regs (tcPolAt (tcPc tg c)) = some (.bits 64 x) := by
  rcases d with ⟨st, v, kk⟩
  simp only at hs
  subst hs
  rw [tcPolAt_eq]
  exact ⟨_, hat.2.2.2.2.2.2.2.2.2⟩
end
end PTX.Kernels.TmlFa4Fwd.Proof.ValuesLoader
