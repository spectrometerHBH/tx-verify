-- SPDX-License-Identifier: Apache-2.0
module

public import Core.Tc.TcMmaValue
public import Lemmas.V5.NotEvent
public import Lemmas.V5.Domain.Trace
public import Lemmas.V5.Cert.StaticSafe

@[expose] public section

/-! # Kernel-independent static scans for `tcgen05` collectors, guarded sync, and TMEM word width

Upstreams the three modules previously copy-pasted verbatim across `FlashMlaSparseDecodeH64`,
`InklingRelDecode`, and `TmlFa4Fwd` (`Lib/MmaCollector.lean`, `Lib/Guarded.lean`, and
`Lib/TmemWords.lean`), parameterized over any `K : Kernel` via `by decide +kernel` scan
hypotheses. -/

namespace PTX.V5.Cert
open PTX PTX.EventFrame TcMma

noncomputable section

variable {K : Kernel} {A : List Assumption} {L : Launch} {m : Mem0} {X : Execution}

namespace Scan

-- Keep the original scan predicates reducible for existing certificates.
abbrev releaseOp : Op → Bool := Domain.releaseOp

def atomicOp : Op → Bool
  | .mem a => decide (a.rule = some .threadAtomic)
  | _ => false

def threadFenceOp : Op → Bool
  | .fence (.thread ..) => true
  | _ => false

def tcShiftOp : Op → Bool
  | .tcShift .. => true
  | _ => false

end Scan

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
  rcases Core.get_source hX he with ⟨_, hBad⟩ | ⟨t, ins, _, _, hc, hf⟩
  · cases hBad
  have hclass : opEventClass ins.op = .tcMma := by
    have h := fires_eventClass hf
    generalize opEventClass ins.op = c at h ⊢
    cases c <;> first | rfl | cases h
  have hSingle := List.all_eq_true.mp hscan ins (List.mem_of_getElem? hc)
  cases hInstr : ins.op
  all_goals simp only [hInstr, opEventClass] at hclass
  all_goals try contradiction
  all_goals try (split at hclass <;> contradiction)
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
    (hscan : K.code.all (fun ins => !Scan.releaseOp ins.op) = true)
    {i : EvId} {pc : Nat} {a : Acc} {bs : List Byte}
    (he : X.get i = some ⟨pc, .wr a bs⟩) : a.release = false := by
  rcases Core.get_source hX he with ⟨_, hu⟩ | ⟨_, ins, _, _, hc, hf⟩
  · cases hu
  have hOp : Scan.releaseOp ins.op = false := by
    simpa using List.all_eq_true.mp hscan ins (List.mem_of_getElem? hc)
  exact Domain.fires_write_release hf hOp rfl

theorem noAtomicEvent_of_scan (hX : Consistent L K A m X)
    (hscan : K.code.all (fun ins => !Scan.atomicOp ins.op) = true)
    {i : EvId} {pc : Nat} {a : Acc} {old : List (Option Byte)} {new : Option (List Byte)}
    (he : X.get i = some ⟨pc, .rmw a old new⟩) : False := by
  rcases Core.get_source hX he with ⟨_, hu⟩ | ⟨_, ins, _, _, hc, hf⟩
  · cases hu
  have hall := List.all_eq_true.mp hscan ins (List.mem_of_getElem? hc)
  have hclass : opEventClass ins.op = .rmw := by
    have h := fires_eventClass hf
    generalize opEventClass ins.op = c at h ⊢
    cases c <;> first | rfl | cases h
  cases hop : ins.op
  all_goals simp only [hop, opEventClass] at hclass
  all_goals try contradiction
  case warp | fence => split at hclass <;> contradiction
  case mem ma =>
    have hr : ma.rule ≠ some .threadAtomic := by simpa [hop, Scan.atomicOp] using hall
    rw [hop] at hf
    simp only [eventTmpl, memTmpl] at hf
    repeat' first
      | contradiction
      | (simp only [accessTmpl, acquireLoadTmpl, releaseStoreTmpl, loadTmpl,
          storeTmpl, bulkInitTmpl] at hf)
      | split at hf
      | simp [Fires] at hf

theorem noThreadFence_of_scan (hX : Consistent L K A m X)
    (hscan : K.code.all (fun ins => !Scan.threadFenceOp ins.op) = true)
    {i : EvId} {s : FenceSem} {scope : MbarScope} : ¬ X.ThreadFence i s scope := by
  rintro ⟨_, he⟩
  refine not_event_of_code hX (bad := isThreadFenceClass)
    (pred := fun k => k = .fence s scope) ?_ (by intro f h; cases h) ?_ he rfl
  · apply List.all_eq_true.mpr
    intro ⟨gd, op⟩ hi
    have h := List.all_eq_true.mp hscan _ hi
    change (!Scan.threadFenceOp op) = true at h
    change (!isThreadFenceClass (opEventClass op)) = true
    cases op with
    | fence f => cases f <;> exact h
    | mem ma =>
      simp only [opEventClass]
      split <;> rfl
    | warp w =>
      simp only [opEventClass]
      split <;> rfl
    | _ => rfl
  · rintro c _ h rfl
    cases c <;> simp_all [EventInClass, isThreadFenceClass]

theorem guarded_of_scans (hX : Consistent L K A m X)
    (hrel : K.code.all (fun ins => !Scan.releaseOp ins.op) = true)
    (hatom : K.code.all (fun ins => !Scan.atomicOp ins.op) = true)
    (hfence : K.code.all (fun ins => !Scan.threadFenceOp ins.op) = true)
    (hpoll : ∀ w pc mb q acq sc, X.get w = some ⟨pc, .wait mb q true acq sc⟩ →
      ∃ exit, K.CanonicalSpin pc exit)
    (hf : ∀ mb r, r ∈ X.objects mb → r.fault = none) : SyncGuarded L K X where
  spin := hpoll
  noMemSync i j := by
    refine ⟨?_, not_fenceSync_of_noFence (fun _ _ _ => noThreadFence_of_scan hX hfence) i j⟩
    rintro ⟨a, _, bs, _, ⟨pc, hw⟩ | ⟨_, _, hw⟩, -, hrelease, -⟩
    · rw [noReleasingStore_of_scan hX hrel (a := a) (bs := bs) (pc := pc) hw] at hrelease
      cases hrelease
    · exact noAtomicEvent_of_scan hX hatom hw
  noFault mb _ _ r _ hr _ _ _ := hf mb r (List.mem_of_getElem? hr)

/-! ## TMEM 4-byte word width (`tcgen05.cp` / `tcgen05.st`) -/

/-- A kernel without `tcgen05.shift` fires no shift event. -/
theorem no_shift_of_code (hX : Consistent L K A m X)
    (hscan : K.code.all (fun ins => !Scan.tcShiftOp ins.op) = true) {i : EvId} {e : Event}
    (he : X.get i = some e) (s : TcShift.Spec) : e.kind ≠ .tc (.shift s) := by
  refine not_event_of_code hX (bad := (· == .tcShift)) (pred := (· = .tc (.shift s)))
    ?_ (by intro f h; cases h) ?_ he
  · apply List.all_eq_true.mpr
    intro ins hi
    have hop : ∀ op, (opEventClass op == .tcShift) = Scan.tcShiftOp op := by
      intro op
      cases op with
      | mem | warp => simp only [opEventClass]; split <;> rfl
      | fence f => cases f <;> rfl
      | _ => rfl
    simpa only [hop] using List.all_eq_true.mp hscan ins hi
  · rintro c _ h rfl
    cases c <;> first | rfl | cases h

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

private theorem plain_tcSt_bytes {g pc : Nat} {t : TState} {o : Option TState}
    {ta a : Nat} {ss : List Opnd} {sh shape : TcShape} {vals : List Value}
    (hnp : ∀ s, shape ≠ .packed16 s)
    (hf : Fires pc (tcTmpl L g t (.tcSt ta ss shape)) ⟨pc, .tc (.st a vals sh)⟩ o) :
    ∀ v ∈ vals, v.bytes = 4 := by
  rw [tcTmpl_tcSt_plain hnp] at hf
  cases ha : readBits L g t 32 (.reg ta) <;> cases hm : ss.mapM (readValue L g t 32) <;>
    simp only [ofExec, ha, hm, bind, Except.bind, pure, Except.pure, throw, throwThe,
      MonadExceptOf.throw] at hf <;>
    split_ifs at hf <;> simp [Fires] at hf
  obtain ⟨⟨_, rfl, _⟩, _⟩ := hf
  intro v hv
  exact of_decide_eq_true (List.all_eq_true.mp (by assumption) v hv)

theorem tcSt_value_bytes_of_scan (hX : Consistent L K A m X)
    (hscan : K.code.all (fun i => notPackedTcSt i.op) = true)
    {st : EvId} {a : Nat} {vals : List Value} {sh : TcShape}
    (hs : X.TSt st a vals sh) {v : Value} (hv : v ∈ vals) : v.bytes = 4 := by
  obtain ⟨pc, he⟩ := hs
  rcases Core.get_source hX he with ⟨_, hb⟩ | ⟨t, ins, o, -, hc, hf⟩
  · cases hb
  have hclass : opEventClass ins.op = .tcSt := by
    have h := fires_eventClass hf
    generalize opEventClass ins.op = c at h ⊢
    cases c <;> first | rfl | cases h
  have hn := List.all_eq_true.mp hscan ins (List.mem_of_getElem? hc)
  cases hIns : ins.op
  all_goals simp only [hIns, opEventClass] at hclass
  all_goals try contradiction
  all_goals try (split at hclass <;> contradiction)
  rename_i ta ss s'
  have hnp : ∀ s, s' ≠ .packed16 s := by
    rintro s rfl
    simp [hIns, notPackedTcSt] at hn
  rw [hIns] at hf
  simp only [eventTmpl, tcStTmpl] at hf
  split at hf
  · split at hf
    · split at hf <;> simp [Fires] at hf
    · exact plain_tcSt_bytes hnp hf v hv
  · exact plain_tcSt_bytes hnp hf v hv

end
end PTX.V5.Cert

namespace PTX

-- Export aliases so kernels can also import the original scan declarations.
export V5.Cert.Scan (atomicOp threadFenceOp tcShiftOp)
export V5.Cert (no_shift_of_code)
export V5.Domain (releaseOp)

end PTX
