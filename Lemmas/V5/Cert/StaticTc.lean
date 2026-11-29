-- SPDX-License-Identifier: Apache-2.0
module

public import Core.Tc.TcMmaValue
public import Lemmas.Flow.NotRmw
public import Lemmas.Flow.NotTcMma
public import Lemmas.Flow.NotThreadFence
public import Lemmas.Flow.PollFacts
public import Lemmas.Flow.TcStBytes
public import Lemmas.Flow.TcStLen
public import Lemmas.Order.GuardSnoc
public import Lemmas.Execution.ShapeExecution
public import Lemmas.Execution.EventFrameSource

@[expose] public section

/-! # Kernel-independent static scans for `tcgen05` collectors, guarded sync, and TMEM word width

Upstreams the three modules previously copy-pasted verbatim across `FlashMlaSparseDecodeH64`,
`InklingRelDecode`, and `TmlFa4Fwd` (`Lib/MmaCollector.lean`, `Lib/Guarded.lean`, and
`Lib/TmemWords.lean`), parameterized over any `K : Kernel` via `by decide +kernel` scan
hypotheses. -/

namespace PTX.V5.Cert
open PTX PTX.Flow PTX.EventFrame TcMma

noncomputable section

variable {K : Kernel} {A : List Assumption} {L : Launch} {m : Mem0} {X : Execution}

/-! ## Collector non-reuse (`CollectorSafe`) -/

def noReuseOp : Op → Bool
  | .tcMma op => !op.collectorA.reuses && !op.collectorB.reuses
  | _ => true

private def hasNoReuse : Tmpl → Prop
  | .tc (.mma _ s _ _) _ => s.collector.a.reuses = false ∧ s.collector.b.reuses = false
  | _ => True

private theorem ofExec_hasNoReuse {r : Exec Tmpl} (h : AllOk hasNoReuse r) :
    hasNoReuse (ofExec r) := by
  cases r with
  | error => trivial
  | ok _ => exact h

private theorem fires_hasNoReuse {pc dst : Nat} {s : TcMma.OperandSpec} {acc : Bool}
    {mask : List Nat} {tmpl : Tmpl} {o : Option TState}
    (hf : Fires pc tmpl ⟨pc, .tc (.mma dst s acc mask)⟩ o) (hg : hasNoReuse tmpl) :
    s.collector.a.reuses = false ∧ s.collector.b.reuses = false := by
  cases tmpl <;> simp [Fires] at hf
  case tc k _ =>
    rcases hf with ⟨rfl, _⟩
    exact hg

private theorem mmaTmplNoReuse (l : Launch) (g : Nat) (t : TState) (mi : TcMmaInstr)
    (hm : mi.collectorA.reuses = false ∧ mi.collectorB.reuses = false) :
    hasNoReuse (mmaTmpl l g t mi) := by
  unfold mmaTmpl
  split
  · simp only [mmaSmemTmpl]
    apply ofExec_hasNoReuse
    repeat' first | trivial | (apply allOk_bind; intro) | (apply allOk_ite) | split
  · simp only [mmaTmemTmpl]
    apply ofExec_hasNoReuse
    repeat' first | trivial | (apply allOk_bind; intro) | (apply allOk_ite) | split
  · trivial

theorem mmaNoReuse_of_scan (hX : Consistent L K A m X)
    (hscan : K.code.all (fun i => noReuseOp i.op) = true)
    {i : EvId} {dst : Nat} {s : TcMma.OperandSpec} {acc : Bool} {mask : List Nat}
    (hi : X.MmaIssue i dst s acc mask) :
    s.collector.a.reuses = false ∧ s.collector.b.reuses = false := by
  obtain ⟨pc, he⟩ := hi
  rcases get_source hX he with ⟨_, hBad⟩ | ⟨t, ins, _, _, hc, hf⟩
  · cases hBad
  have hOp := fires_tcMma_op hf rfl
  have hSingle := List.all_eq_true.mp hscan ins (List.mem_of_getElem? hc)
  cases hInstr : ins.op <;> simp only [hInstr, tcMmaOp, Bool.false_eq_true] at hOp
  rename_i op
  have hr : op.collectorA.reuses = false ∧ op.collectorB.reuses = false := by
    simpa [hInstr, noReuseOp] using hSingle
  rw [hInstr] at hf
  change Fires pc (mmaTmpl L i.1 t op) ⟨pc, .tc (.mma dst s acc mask)⟩ _ at hf
  exact fires_hasNoReuse hf (mmaTmplNoReuse L i.1 t op hr)

theorem collectorSafe_of_scan (hX : Consistent L K A m X)
    (hscan : K.code.all (fun i => noReuseOp i.op) = true) : TcMma.CollectorSafe X :=
  TcMma.collectorSafe_of_noReuse fun _ _ _ _ _ hi => mmaNoReuse_of_scan hX hscan hi

/-! ## Guarded synchronization (`SyncGuarded`) -/

theorem noReleasingStore_of_scan (hX : Consistent L K A m X)
    (hscan : K.code.all (fun ins => !PTX.releaseOp ins.op) = true)
    {i : EvId} {pc : Nat} {a : Acc} {bs : List Byte}
    (he : X.get i = some ⟨pc, .wr a bs⟩) : a.release = false := by
  rcases get_source hX he with ⟨_, hu⟩ | ⟨_, ins, _, _, hc, hf⟩
  · cases hu
  have hOp : PTX.releaseOp ins.op = false := by
    simpa using List.all_eq_true.mp hscan ins (List.mem_of_getElem? hc)
  exact fires_write_release hf hOp rfl

theorem noAtomicEvent_of_scan (hX : Consistent L K A m X)
    (hscan : K.code.all (fun ins => !atomicOp ins.op) = true)
    {i : EvId} {pc : Nat} {a : Acc} {old : List (Option Byte)} {new : Option (List Byte)}
    (he : X.get i = some ⟨pc, .rmw a old new⟩) : False :=
  no_kind_of_code hX atomicOp (fun k => ∃ a old new, k = .rmw a old new)
    (fun _ ⟨_, _, _, hk⟩ => by cases hk)
    (fun hf ⟨_, _, _, hk⟩ => fires_rmw_op hf hk) hscan he ⟨_, _, _, rfl⟩

theorem noThreadFence_of_scan (hX : Consistent L K A m X)
    (hscan : K.code.all (fun ins => !threadFenceOp ins.op) = true)
    {i : EvId} {s : FenceSem} {scope : MbarScope} : ¬ X.ThreadFence i s scope := by
  rintro ⟨_, he⟩
  exact no_kind_of_code hX threadFenceOp (fun k => ∃ s scope, k = .fence s scope)
    (fun _ ⟨_, _, hk⟩ => by cases hk)
    (fun hf ⟨_, _, hk⟩ => fires_threadFence_op hf hk) hscan he ⟨_, _, rfl⟩

theorem guarded_of_scans (hX : Consistent L K A m X)
    (hrel : K.code.all (fun ins => !PTX.releaseOp ins.op) = true)
    (hatom : K.code.all (fun ins => !atomicOp ins.op) = true)
    (hfence : K.code.all (fun ins => !threadFenceOp ins.op) = true)
    (hpoll : ∀ w pc mb q acq sc, X.get w = some ⟨pc, .wait mb q true acq sc⟩ →
      ∃ exit, K.CanonicalSpin pc exit)
    (hf : ∀ mb r, r ∈ X.objects mb → r.fault = none) : SyncGuarded L K X where
  spin := hpoll
  noMemSync i j := ⟨noSynchronizesWith_of (fun _ _ _ _ he => noReleasingStore_of_scan hX hrel he)
    (fun _ _ _ _ _ he => (noAtomicEvent_of_scan hX hatom he).elim) i j,
    not_fenceSync_of_noFence (fun _ _ _ => noThreadFence_of_scan hX hfence) i j⟩
  noFault mb _ _ r _ hr _ _ _ := hf mb r (List.mem_of_getElem? hr)

/-! ## TMEM 4-byte word width (`tcgen05.cp` / `tcgen05.st`) -/

def notPackedTcSt : Op → Bool
  | .tcSt _ _ (.packed16 _) => false
  | _ => true

theorem cpWord_bytes {c : TcCopy.Spec} {bytes : List (Option Byte)} {row col : Nat} {v : Value}
    (h : TcCopy.cpWord c bytes row col = some v) : v.bytes = 4 := by
  unfold TcCopy.cpWord at h
  split at h
  · simp only [TcCopy.word, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨_, -, _, -, _, -, _, -, rfl⟩ := h
    rfl
  · simp only [TcCopy.decompressedWord, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.pure_def, Option.some.injEq] at h
    obtain ⟨_, -, rfl⟩ := h
    rfl

private theorem st_shape {g pc : Nat} {t : TState} {e : Event} {o : Option TState} {ta : Nat}
    {ss : List Opnd} {s' : TcShape} (hnp : ∀ s, s' ≠ .packed16 s)
    (hf : Fires pc (eventTmpl A L g t (.tcSt ta ss s')) e o) {a : Nat} {vals : List Value}
    {sh : TcShape} (hk : e.kind = .tc (.st a vals sh)) : sh = s' := by
  obtain ⟨u, _, hf⟩ := fires_tcSt_core hf hk (by intro h; cases h)
  rw [tcTmpl_tcSt_plain hnp] at hf
  cases ha : readBits L g u 32 (.reg ta) <;> cases hm : ss.mapM (readValue L g u 32) <;>
    simp only [ofExec, ha, hm, bind, Except.bind, pure, Except.pure, throw, throwThe,
      MonadExceptOf.throw] at hf <;>
    split_ifs at hf <;> simp only [Fires] at hf <;> rw [hf.1] at hk <;>
    simp only [reduceCtorEq, Kind.tc.injEq, TcKind.st.injEq] at hk
  exact hk.2.2.symm

theorem tcSt_value_bytes_of_scan (hX : Consistent L K A m X)
    (hscan : K.code.all (fun i => notPackedTcSt i.op) = true)
    {st : EvId} {a : Nat} {vals : List Value} {sh : TcShape}
    (hs : X.TSt st a vals sh) {v : Value} (hv : v ∈ vals) : v.bytes = 4 := by
  obtain ⟨pc, he⟩ := hs
  rcases get_source hX he with ⟨_, hb⟩ | ⟨t, ins, o, -, hc, hf⟩
  · cases hb
  have hop := fires_tcSt_op hf rfl
  have hn := List.all_eq_true.mp hscan ins (List.mem_of_getElem? hc)
  cases hIns : ins.op <;> simp only [hIns, tcStOp, Bool.false_eq_true] at hop
  rename_i ta ss s'
  have hnp : ∀ s, s' ≠ .packed16 s := by
    rintro s rfl
    simp [hIns, notPackedTcSt] at hn
  rw [hIns] at hf
  have hsh := st_shape hnp hf rfl
  exact fires_tcSt_bytes hf rfl (by rw [hsh]; exact hnp) v hv

end
end PTX.V5.Cert
