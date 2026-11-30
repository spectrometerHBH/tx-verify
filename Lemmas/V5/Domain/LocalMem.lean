-- SPDX-License-Identifier: Apache-2.0
module

public import Lemmas.Protocol.LocalMemory
public import Lemmas.Protocol.Region
public import Lemmas.V5.Core.Exec
public import Lemmas.V5.Core.Values
public import Lemmas.V5.Domain.Ops
public import Lemmas.V5.NotEvent

@[expose] public section

/-! # Flow-free `.local` memory ownership and framing (`PTX.V5.Domain`)

Provides thread-private `.local` memory ownership and last-store read framing with zero
`Lemmas.Flow.*` imports:

* `local_write_owner`: in every consistent execution, any memory write covering a `.local`
  location belongs to that location's owner thread (`l.cta`).
* `local_read_byte`, `local_read_bytes`, `local_read_src`: byte-level and footprint-level
  framing from the thread's own last covering write.
* `rebuild4_ok`, `rebuild8_ok`, `rebuild4_sx64`, `rebuild4_b64_lo`, `rebuild4_b64_hi`:
  rebuilding exact 32-bit, sign-extended 64-bit, 64-bit, and 64-bit half words.
* `local_read_from_lastStore`, `local_read_from_lastStore_sx64`,
  `local_read_from_lastStore_b64`, `local_read_from_lastStore_b64_lo`,
  `local_read_from_lastStore_b64_hi`: end-to-end last-store-to-rebuild theorems for `.local`
  loads. -/

namespace PTX.V5.Domain

open PTX PTX.V5 PTX.V5.Core

noncomputable section

variable {K : Kernel} {A : List Assumption} {L : Launch} {mem0 : Mem0} {X : Execution}
variable {g : Nat} {t : TState}

/-! ## Helpers for address space and owner -/

private theorem readSharedAddress_shared {w : Nat} {generic cluster : Bool} {a : Opnd} {l : Loc}
    (h : readSharedAddress L g t w generic cluster a = .ok l) : l.space = .shared := by
  unfold readSharedAddress at h
  repeat' first
    | (simp only [bind, Except.bind, pure, Except.pure] at h; split at h)
    | split at h
  all_goals cases h
  all_goals rfl

private theorem sharedEffAddr_shared {cluster : Bool} {base : Nat} {off : Int} {l : Loc}
    (h : sharedEffAddr L g t cluster base off = .ok l) : l.space = .shared := by
  unfold sharedEffAddr at h
  simp only [bind, Except.bind, pure, Except.pure] at h
  split at h
  · cases h
  · split at h
    · split at h
      · cases h
      · rename_i loc hl
        cases h
        exact readSharedAddress_shared (l := loc) hl
    · split at h
      · cases h
      · cases h; rfl

theorem effAddr_not_local {sp : Space} {base : Nat} {off : Int} {loc : Loc}
    (h : effAddr L g t sp base off = .ok loc) : loc.space ≠ .local := by
  rw [effAddr_space h]
  cases sp with
  | global => decide
  | shared => decide
  | «local» | const => cases h

/-- A thread's `.local` `accessLoc` always targets its own thread ID `g`. -/
theorem accessLoc_local_owner {a : MemAccess} {loc : Loc}
    (h : accessLoc L g t a = .ok loc) (hl : loc.space = .local) : loc.cta = g := by
  unfold accessLoc at h
  simp only [bind, Except.bind, pure, Except.pure, throw, throwThe,
    MonadExceptOf.throw] at h
  split at h
  all_goals (repeat' (first | split at h | (cases h; done)))
  all_goals first
    | (simp only [Except.ok.injEq] at h; subst h; first | rfl | cases hl)
    | (rw [effAddr_space h] at hl; cases hl)
    | (rw [sharedEffAddr_shared h] at hl; cases hl)
    | (unfold absLoc at h; split_ifs at h
       simp only [pure, Except.pure, Except.ok.injEq] at h
       subst h; first | rfl | cases hl)

/-- A thread's `.local` `accessAcc` footprint always targets its own thread ID `g`. -/
theorem accessAcc_local_owner {a : MemAccess} {acc : Acc} (h : accessAcc L g t a = .ok acc)
    (hl : acc.loc.space = .local) : acc.loc.cta = g := by
  have hmap : ∀ {α : Type} {f : α → Acc} {x : Exec α} {r : Acc}, f <$> x = .ok r →
      ∃ y, x = .ok y ∧ f y = r := by
    intro α f x r hx
    cases x with
    | error e => simp at hx
    | ok y => exact ⟨y, rfl, by simpa using hx⟩
  unfold accessAcc at h
  simp only [bind, Except.bind] at h
  cases hloc : accessLoc L g t a with
  | error f => simp only [hloc, reduceCtorEq] at h
  | ok loc =>
    simp only [hloc] at h
    repeat' (first | split at h | contradiction)
    obtain ⟨acc0, h0, he⟩ := hmap h
    obtain ⟨h1, h2⟩ := elemAcc_local h0
    subst he
    rw [semAcc_loc] at hl ⊢
    rw [h2]
    exact accessLoc_local_owner hloc (h1 ▸ hl)

private theorem storeTmpl_not_local {sp : Space} {w base : Nat} {off : Int} {srcs : List Opnd}
    {a : Acc} {bs : List Byte} {u : TState}
    (h : storeTmpl L g t sp w base off srcs = .write a bs u) : a.loc.space ≠ .local := by
  unfold storeTmpl at h
  split at h
  · cases h
  · rename_i a' heq
    simp only [bind, Except.bind] at heq
    split at heq
    · cases heq
    · rename_i loc hloc
      unfold elemAcc at heq
      split at heq
      · cases heq
      · simp only [pure, Except.pure, Except.ok.injEq] at heq
        subst heq
        repeat' (first | split at h | (cases h; done))
        simp only [Tmpl.write.injEq] at h
        obtain ⟨rfl, -, -⟩ := h
        simp only [Loc.at]
        exact effAddr_not_local hloc

private theorem accessTmpl_local_owner {ma : MemAccess} {a : Acc} {bs : List Byte} {u : TState}
    (h : accessTmpl A L g t ma = .write a bs u) (hl : a.loc.space = .local) : a.loc.cta = g := by
  unfold accessTmpl at h
  split at h
  · unfold bulkInitTmpl at h
    dsimp only at h
    split at h
    · cases h
    · rename_i loc n hr
      simp only [Tmpl.write.injEq] at h
      obtain ⟨rfl, -, -⟩ := h
      simp only [bind, Except.bind, pure, Except.pure, throw, throwThe,
        MonadExceptOf.throw] at hr
      cases hloc : accessLoc L g t ma with
      | error f => simp only [hloc] at hr; cases hr
      | ok l =>
        simp only [hloc] at hr
        repeat' (first | split at hr | (cases hr; done))
        all_goals
          simp only [Except.ok.injEq, Prod.mk.injEq] at hr
          obtain ⟨rfl, -⟩ := hr
          exact accessLoc_local_owner hloc hl
  · repeat' (first | split at h | cases h)
  · split at h
    · cases h
    · rename_i acc hacc
      split at h
      · cases h
      · dsimp only at h
        split at h
        · cases h
        · simp only [Tmpl.write.injEq] at h
          obtain ⟨rfl, -, -⟩ := h
          exact accessAcc_local_owner hacc hl
  · cases h

/-- A thread's write event in `.local` memory targets its own thread ID `g`. -/
theorem fires_write_local_owner {op : Op} {pc epc : Nat} {a : Acc} {bs : List Byte}
    {o : Option TState} (hf : Fires pc (eventTmpl A L g t op) ⟨epc, .wr a bs⟩ o)
    (hl : a.loc.space = .local) : a.loc.cta = g := by
  have hop := fires_write_op hf rfl
  rcases fires_write_tmpl hf with ⟨u, hm⟩ | ⟨u, hm, -⟩
  swap
  · exfalso
    cases op
    case mem m =>
      have h := memTmpl_isMem (A := A) (L := L) (g := g) (t := t) (a := m)
      simp only [eventTmpl] at hm
      rw [hm] at h
      exact h.elim
    all_goals simp only [writeOp, Bool.false_eq_true] at hop
    case matrix m =>
      simp only [eventTmpl, matrixTmpl, matrixMoveTmpl] at hm
      repeat' (first | split at hm | cases hm)
    case tcAlloc group base off nc =>
      simp only [eventTmpl, tcTmpl, bind, Except.bind, pure, Except.pure, throw, throwThe,
        MonadExceptOf.throw] at hm
      repeat' (first | split at hm | (simp [ofExec] at hm; done))
      simp only [ofExec, Tmpl.tcAllocStore.injEq] at hm
      obtain ⟨hloc, -⟩ := hm
      rw [← hloc, effAddr_space (by assumption)] at hl
      cases hl
  cases op <;> simp only [writeOp, Bool.false_eq_true] at hop
  case mem m =>
    simp only [eventTmpl, memTmpl] at hm
    split at hm
    · split at hm
      · have hk : m.kind = .load := by assumption
        simp [hk] at hop
      · have hk : m.kind = .load := by assumption
        simp [hk] at hop
      · simp only [releaseStoreTmpl] at hm
        split at hm
        · rename_i a0 bs0 t0 h0
          simp only [Tmpl.write.injEq] at hm
          obtain ⟨rfl, -, -⟩ := hm
          exact (storeTmpl_not_local h0 hl).elim
        · rename_i hne
          exact absurd hm (hne a bs u)
      · exact (storeTmpl_not_local hm hl).elim
      · exact accessTmpl_local_owner hm hl
    · exact absurd hm atomTmpl_noWrite
    · split at hm
      · exact accessTmpl_local_owner hm hl
      · cases hm
  case matrix m =>
    have hsp := matrixTmpl_write_spec hm
    rw [hsp.1] at hl
    cases hl
  case tcAlloc group base off nc =>
    simp only [eventTmpl, tcTmpl, bind, Except.bind, pure, Except.pure, throw, throwThe,
      MonadExceptOf.throw] at hm
    repeat' (first | split at hm | simp [ofExec] at hm)

private theorem bind_ok {α β ε : Type} {x : Except ε α} {f : α → Except ε β} {b : β}
    (h : (x >>= f) = .ok b) : ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x with
  | error e => cases h
  | ok a => exact ⟨a, rfl, h⟩

/-- An atomic RMW never targets `.local` memory (Core restricts `atom`/`red` to `.global` or
`.shared`). -/
theorem fires_rmw_not_local {op : Op} {pc epc : Nat} {a : Acc} {old : List (Option Byte)}
    {new : Option (List Byte)} {o : Option TState}
    (hf : Fires pc (eventTmpl A L g t op) ⟨epc, .rmw a old new⟩ o) : a.loc.space ≠ .local := by
  have hcls := fires_eventClass hf
  have hrmw : opEventClass op = .rmw := by
    cases h : opEventClass op <;> simp [h, EventInClass] at hcls ⊢
  cases op
  case mem m =>
    have hna : m.rule ≠ some .threadAccess := by
      cases hk : m.kind <;> simp [opEventClass, hk] at hrmw
      all_goals simp [MemAccess.rule, hk]
    have hmem : eventTmpl A L g t (.mem m) = atomTmpl A L g t m ∨
        ∃ f, eventTmpl A L g t (.mem m) = .ub f := by
      simp only [eventTmpl, memTmpl]
      split
      · rename_i h1 _ _
        exact absurd h1 hna
      · exact .inl rfl
      · split
        · rename_i h1
          exact absurd h1 hna
        · exact .inr ⟨_, rfl⟩
    rcases hmem with hmem | ⟨f, hmem⟩
    · rw [hmem] at hf
      unfold atomTmpl at hf
      dsimp only at hf
      split at hf
      · simp [Fires] at hf
      · rename_i op' acc vs hr'
        simp only [Fires] at hf
        obtain ⟨old', -, he, -⟩ := hf
        simp only [Event.mk.injEq, Kind.rmw.injEq] at he
        obtain ⟨-, rfl, -, -⟩ := he
        split at hr'
        · rename_i op0 _
          obtain ⟨loc, -, hr2⟩ := bind_ok hr'
          have hne : ∀ {α : Type} {f : Unit → Exec α} {x : α} {e : Fault},
              ((throw e : Exec Unit) >>= f) ≠ .ok x := by
            intro α f x e h; cases h
          by_cases h1 : loc.space = .global ∨ loc.space = .shared
          · rw [ite_eq_left h1] at hr2
            by_cases h2 : ((m.hints.policy.isSome || m.vec != 1) && loc.space != .global) = true
            · rw [ite_eq_left h2] at hr2
              exact absurd hr2 hne
            · rw [ite_eq_right h2] at hr2
              obtain ⟨acc0, hacc, hr3⟩ := bind_ok hr2
              obtain ⟨vs0, -, hr4⟩ := bind_ok hr3
              simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hr4
              obtain ⟨-, rfl, -⟩ := hr4
              obtain ⟨h3, -⟩ := elemAcc_local hacc
              simp only [atomAcc]
              rw [h3]
              rcases h1 with h1 | h1 <;> rw [h1] <;> decide
          · rw [ite_eq_right h1] at hr2
            exact absurd hr2 hne
        · cases hr'
    · rw [hmem] at hf
      simp [Fires] at hf
  case fence f => cases f <;> simp [opEventClass] at hrmw
  case warp w =>
    cases hw : w.kind with
    | vote md _ => cases md <;> simp [opEventClass, hw] at hrmw
    | _ => simp [opEventClass, hw] at hrmw
  all_goals simp [opEventClass] at hrmw

private theorem ofExec_eq_ok {r : Exec Tmpl} {m : Tmpl} (hm : ∀ f, m ≠ .ub f)
    (h : ofExec r = m) : r = .ok m := by
  cases r with
  | error f => exact absurd h.symm (hm f)
  | ok m' => exact congrArg _ h

private theorem asyncStoreLoc_not_local {sp : Option StateSpace} {sh : Bool} {a : Addr} {l : Loc}
    (h : asyncStoreLoc L g t sp sh a = .ok l) : l.space ≠ .local := by
  unfold asyncStoreLoc at h
  simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at h
  repeat' (first | split at h | (cases h; done))
  all_goals
    simp only [Except.ok.injEq] at h
    subst h
    intro hl
    simp_all

/-- A linear copy's destination is never in `.local` memory. -/
theorem fires_copy_dst_not_local {op : Op} {pc epc : Nat} {s : AsyncCopy.Spec} {o : Option TState}
    (hf : Fires pc (eventTmpl A L g t op) ⟨epc, .copy s⟩ o) : s.dst.loc.space ≠ .local := by
  have hcls := fires_eventClass hf
  have hcp : opEventClass op = .copy := by
    cases h : opEventClass op <;> simp [h, EventInClass] at hcls ⊢
  obtain ⟨u, hm⟩ : ∃ u, eventTmpl A L g t op = .copy s u := by
    generalize eventTmpl A L g t op = m at hf
    cases m <;> simp only [Fires] at hf <;> aesop
  cases op
  case cpBulk c =>
    simp only [eventTmpl, widenMbarScope] at hm
    have hm' : tmaTmpl L g t (.cpBulk c) = .copy s u := by
      split at hm
      · split at hm <;> first | cases hm | exact hm
      · exact hm
    simp only [tmaTmpl] at hm'
    have hr := ofExec_eq_ok (fun f h => by cases h) hm'
    unfold bulkCopyTmpl at hr
    simp only [bind, Except.bind, pure, Except.pure, throw, throwThe,
      MonadExceptOf.throw, bulkMulticast] at hr
    repeat' (first | split at hr | (cases hr; done))
    all_goals
      simp only [Except.ok.injEq, Tmpl.copy.injEq] at hr
      obtain ⟨rfl, -⟩ := hr
      dsimp only [bulkSpec]
      first
        | exact effAddr_not_local (by assumption)
        | exact fun h => by rw [sharedEffAddr_shared (by assumption)] at h; cases h
  case cpAsync db doff sb soff size source policy =>
    simp only [eventTmpl, cpAsyncTmpl] at hm
    have hr := ofExec_eq_ok (fun f h => by cases h) hm
    simp only [bind, Except.bind, pure, Except.pure, throw, throwThe,
      MonadExceptOf.throw] at hr
    repeat' (first | split at hr | (cases hr; done))
    simp only [Except.ok.injEq, Tmpl.copy.injEq] at hr
    obtain ⟨rfl, -⟩ := hr
    exact effAddr_not_local (by assumption)
  case asyncStore st =>
    simp only [eventTmpl, asyncStoreTmpl] at hm
    have hr := ofExec_eq_ok (fun f h => by cases h) hm
    simp only [bind, Except.bind, pure, Except.pure, throw, throwThe,
      MonadExceptOf.throw] at hr
    repeat' (first | split at hr | (cases hr; done))
    all_goals
      simp only [Except.ok.injEq, Tmpl.copy.injEq] at hr
      obtain ⟨rfl, -⟩ := hr
      exact asyncStoreLoc_not_local (by assumption)
  case mem m => cases hk : m.kind <;> simp [opEventClass, hk] at hcp
  case fence f => cases f <;> simp [opEventClass] at hcp
  case warp w =>
    cases hw : w.kind with
    | vote md _ => cases md <;> simp [opEventClass, hw] at hcp
    | _ => simp [opEventClass, hw] at hcp
  all_goals simp [opEventClass] at hcp

private theorem copy_elem_space {s : AsyncCopy.Spec} {j : Nat} {a : Acc}
    (h : s.elems[j]? = some a) : a.loc.space = s.dst.loc.space := by
  simp only [AsyncCopy.Spec.elems, List.getElem?_map, Option.map_eq_some_iff] at h
  obtain ⟨k, -, rfl⟩ := h
  rfl

/-- A tensor load's shared base is in `.shared` memory. -/
theorem fires_tensorIssue_base_shared {op : Op} {pc epc a : Nat} {s : TensorCopy.Spec}
    {o : Option TState} (hf : Fires pc (eventTmpl A L g t op) ⟨epc, .tensorIssue a s⟩ o) :
    s.sharedBase.space = .shared := by
  have hcls := fires_eventClass hf
  have hti : opEventClass op = .tensorIssue := by
    cases h : opEventClass op <;> simp [h, EventInClass] at hcls ⊢
  obtain ⟨u, hm⟩ : ∃ u, eventTmpl A L g t op = .tensorIssue a s u := by
    generalize eventTmpl A L g t op = m at hf
    cases m <;> simp only [Fires] at hf <;> aesop
  cases op
  case cpTensor =>
    simp only [eventTmpl, tensorTmpl] at hm
    have hr := ofExec_eq_ok (fun f h => by cases h) hm
    simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw,
      tensorMulticast] at hr
    repeat' (first | split at hr | (cases hr; done))
    all_goals
      simp only [Except.ok.injEq, Tmpl.tensorIssue.injEq] at hr
      obtain ⟨-, rfl, -⟩ := hr
      exact (‹TensorRoute _ _ _ _ _ _›).2.1
  case mem m => cases hk : m.kind <;> simp [opEventClass, hk] at hti
  case fence f => cases f <;> simp [opEventClass] at hti
  case warp w =>
    cases hw : w.kind with
    | vote md _ => cases md <;> simp [opEventClass, hw] at hti
    | _ => simp [opEventClass, hw] at hti
  all_goals simp [opEventClass] at hti

/-- A CLC request's response buffer is in `.shared` memory. -/
theorem fires_clcIssue_response_shared {op : Op} {pc epc : Nat} {sp : Clc.Spec} {tg : List Nat}
    {o : Option TState} (hf : Fires pc (eventTmpl A L g t op) ⟨epc, .clcIssue sp tg⟩ o) :
    sp.response.space = .shared := by
  have hcls := fires_eventClass hf
  have hci : opEventClass op = .clcIssue := by
    cases h : opEventClass op <;> simp [h, EventInClass] at hcls ⊢
  obtain ⟨u, hm⟩ : ∃ u, eventTmpl A L g t op = .clcIssue sp tg u := by
    generalize eventTmpl A L g t op = m at hf
    cases m <;> simp only [Fires] at hf <;> aesop
  cases op
  case clcTryCancel =>
    simp only [eventTmpl, clcTmpl] at hm
    have hr := ofExec_eq_ok (fun f h => by cases h) hm
    simp only [bind, Except.bind, pure, Except.pure, throw, throwThe,
      MonadExceptOf.throw] at hr
    repeat' (first | split at hr | (cases hr; done))
    all_goals
      simp only [Except.ok.injEq, Tmpl.clcIssue.injEq] at hr
      obtain ⟨rfl, -, -⟩ := hr
      exact effAddr_space (by assumption)
  case mem m => cases hk : m.kind <;> simp [opEventClass, hk] at hci
  case fence f => cases f <;> simp [opEventClass] at hci
  case warp w =>
    cases hw : w.kind with
    | vote md _ => cases md <;> simp [opEventClass, hw] at hci
    | _ => simp [opEventClass, hw] at hci
  all_goals simp [opEventClass] at hci

/-! ## Local memory write ownership -/

/-- **Local write ownership**: in every consistent execution, any memory write covering a `.local`
location `l` is a write event of thread `l.cta`. -/
theorem local_write_owner (hX : Consistent L K A mem0 X)
    {w : AsyncCopy.Ref} {a : Acc} {bs : List Byte} {l : Loc}
    (hw : X.MemWrites w a bs) (hl : l.space = .local) (hc : a.Covers l) :
    ∃ j, w = .thread (l.cta, j) ∧ X.Access (l.cta, j) a true := by
  obtain ⟨hsp, hcta, -⟩ := hc
  have hal : a.loc.space = .local := hsp ▸ hl
  have src : ∀ {i : EvId} {e : Event}, X.get i = some e → (∀ f, e.kind ≠ .ub f) →
      ∃ (t : TState) (ins : Instr) (o : Option TState),
        Fires e.pc (eventTmpl A L i.1 t ins.op) e o := by
    intro i e he hub
    rcases get_source hX he with ⟨f, hf⟩ | ⟨t, ins, o, -, -, hf⟩
    · exact absurd hf (hub f)
    · exact ⟨t, ins, o, hf⟩
  rcases w with i | ⟨i, part⟩
  · rcases hw with ⟨pc, he⟩ | ⟨old, pc, he⟩
    · obtain ⟨t, ins, o, hf⟩ := src he (fun f h => by cases h)
      have hown := fires_write_local_owner hf hal
      obtain ⟨g', j⟩ := i
      simp only at hown
      subst hown
      exact ⟨j, by rw [hcta], .inr (.inl ⟨bs, ⟨pc, by rw [hcta]; exact he⟩, rfl⟩)⟩
    · obtain ⟨t, ins, o, hf⟩ := src he (fun f h => by cases h)
      exact (fires_rmw_not_local hf hal).elim
  · exfalso
    cases part
    all_goals try exact hw.elim
    case writeCopy =>
      obtain ⟨sp, ⟨pc, he⟩, -, rfl, -⟩ := hw
      obtain ⟨t, ins, o, hf⟩ := src he (fun f h => by cases h)
      exact fires_copy_dst_not_local hf hal
    case writeElem j =>
      obtain ⟨sp, ⟨pc, he⟩, hel, -⟩ := hw
      obtain ⟨t, ins, o, hf⟩ := src he (fun f h => by cases h)
      exact fires_copy_dst_not_local hf (copy_elem_space hel ▸ hal)
    case writeLoad x y k =>
      obtain ⟨ob, addr, b, -, ⟨pc, he⟩, hloc, -⟩ := hw
      obtain ⟨t, ins, o, hf⟩ := src he (fun f h => by cases h)
      have hb := fires_tensorIssue_base_shared hf
      simp only [TensorCopy.writeLoc, Option.map_eq_some_iff] at hloc
      obtain ⟨slot, -, hloc⟩ := hloc
      rw [← hloc] at hal
      simp only [TensorBox.sharedLoc] at hal
      rw [hb] at hal
      cases hal
    case writeStore x y k =>
      obtain ⟨ob, addr, b, -, -, hloc, -⟩ := hw
      rw [Execution.store_writeLoc_global hloc] at hal
      cases hal
    case writeCta c =>
      obtain ⟨sp, targets, ⟨pc, he⟩, -, -, r, -, rfl, -⟩ := hw
      obtain ⟨t, ins, o, hf⟩ := src he (fun f h => by cases h)
      have hr := fires_clcIssue_response_shared hf
      simp only at hal
      rw [hr] at hal
      cases hal

/-- Specialization of `local_write_owner` to an explicit location `⟨.local, g, off⟩`. -/
theorem local_write_owner_at (hX : Consistent L K A mem0 X)
    {w : AsyncCopy.Ref} {a : Acc} {bs : List Byte} {g off : Nat}
    (hw : X.MemWrites w a bs) (hc : a.Covers ⟨.local, g, off⟩) :
    ∃ j, w = .thread (g, j) ∧ X.Access (g, j) a true :=
  local_write_owner hX hw rfl hc

/-! ## Byte-level and footprint-level `.local` read framing -/

/-- A byte of a `.local` load is the byte of the thread's last covering store. -/
theorem local_read_byte (hX : Consistent L K A mem0 X)
    {g w e k : Nat} {a dst : Acc} {bs : List (Option Byte)} {written : List Byte}
    (hr : X.Reads (g, e) a bs) (hw : X.Writes (g, w) dst written) (hk : k < a.size)
    (hc : dst.Covers (a.loc.at k)) (hl : a.loc.space = .local) (hwe : w < e)
    (hlast : ∀ j d, X.Access (g, j) d true → d.Covers (a.loc.at k) → j ≤ w ∨ e < j) :
    bs[k]? = some (wbyte dst written (a.loc.at k)) := by
  have hlk : (a.loc.at k).space = .local := by simpa [Loc.at] using hl
  have hg : (a.loc.at k).cta = g := by
    obtain ⟨j, hj, -⟩ := local_write_owner hX (w := .thread (g, w)) (Or.inl hw) hlk hc
    simp only [AsyncCopy.Ref.thread.injEq, Prod.mk.injEq] at hj
    exact hj.1.symm
  exact local_read_byte_of_last_write hX hr hw hk hc hwe
    (fun ref d bytes hm hc' => by
      obtain ⟨j, hj, ha⟩ := local_write_owner hX hm hlk hc'
      exact ⟨j, by rw [hj, hg], by rw [← hg]; exact ha⟩)
    hlast

/-- A `.local` load with the same footprint as the thread's last covering store returns its exact
bytes. -/
theorem local_read_bytes (hX : Consistent L K A mem0 X)
    {g w e : Nat} {a dst : Acc} {bs : List (Option Byte)} {written : List Byte}
    (hr : X.Reads (g, e) a bs) (hw : X.Writes (g, w) dst written) (hloc : dst.loc = a.loc)
    (hsize : dst.size = a.size) (hlen : written.length = a.size) (hl : a.loc.space = .local)
    (hwe : w < e)
    (hlast : ∀ j d, X.Access (g, j) d true → (∃ k < a.size, d.Covers (a.loc.at k)) →
      j ≤ w ∨ e < j) :
    bs = written.map some := by
  have hbl : bs.length = a.size := (hX.rf (.thread (g, e)) a bs (Or.inl hr)).1
  have hcov : ∀ k < a.size, dst.Covers (a.loc.at k) := fun k hk => by
    rw [show dst = { dst with loc := a.loc, size := a.size } by cases dst; simp_all]
    exact Acc.covers_at hk
  apply List.ext_getElem?
  intro k
  by_cases hk : k < a.size
  · rw [local_read_byte hX hr hw hk (hcov k hk) hl hwe
      (fun j d ha hc => hlast j d ha ⟨k, hk, hc⟩)]
    simp only [wbyte, Loc.at, hloc, Nat.add_sub_cancel_left, List.getElem?_map,
      List.getElem?_eq_getElem (show k < written.length by omega), Option.map_some]
  · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by simp; omega)]

/-- A `.local` load inside a wider store (`a.loc = dst.loc.at off`, `off + a.size ≤ dst.size`)
returns the corresponding sub-slice of bytes. -/
theorem local_read_sub_bytes (hX : Consistent L K A mem0 X)
    {g w e off : Nat} {a dst : Acc} {bs : List (Option Byte)} {written : List Byte}
    (hr : X.Reads (g, e) a bs) (hw : X.Writes (g, w) dst written)
    (hloc : a.loc = dst.loc.at off) (hfit : off + a.size ≤ dst.size)
    (hlen : written.length = dst.size) (hl : a.loc.space = .local) (hwe : w < e)
    (hlast : ∀ j d, X.Access (g, j) d true → (∃ k < a.size, d.Covers (a.loc.at k)) →
      j ≤ w ∨ e < j) :
    ∀ k < a.size, bs[k]? = some (written[off + k]?) := by
  intro k hk
  have hcov : dst.Covers (a.loc.at k) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp [Loc.at, hloc]
    · simp [Loc.at, hloc]
    · simp [Loc.at, hloc]; omega
    · simp [Loc.at, hloc]; omega
  rw [local_read_byte hX hr hw hk hcov hl hwe (fun j d ha hc => hlast j d ha ⟨k, hk, hc⟩)]
  have hsub : (a.loc.at k).addr - dst.loc.addr = off + k := by
    simp only [Loc.at, hloc]
    omega
  simp only [wbyte, hsub]

/-- Every byte of a `.local` read covered by an earlier write of `g` comes from some earlier
covering write of `g`. -/
theorem local_read_src (hX : Consistent L K A mem0 X) {g e k w : Nat} {a dst : Acc}
    {bs : List (Option Byte)} {written : List Byte}
    (hr : X.Reads (g, e) a bs) (hl : a.loc.space = .local) (hg : a.loc.cta = g)
    (hk : k < a.size) (hw : X.Writes (g, w) dst written) (hwe : w < e)
    (hc : dst.Covers (a.loc.at k)) :
    ∃ j dst' bytes, j < e ∧ X.MemWrites (.thread (g, j)) dst' bytes ∧
      dst'.Covers (a.loc.at k) ∧ bs[k]? = some (wbyte dst' bytes (a.loc.at k)) := by
  have hwa : X.Access (g, w) dst true := Or.inr (Or.inl ⟨written, hw, rfl⟩)
  have hra : X.Access (g, e) a false := Or.inl ⟨bs, hr, rfl⟩
  have hca := Acc.covers_at hk
  have hh := hX.hidden (.thread (g, e)) a bs k (.thread (g, w)) dst written (Or.inl hr) hk
    (Or.inl hw) hc
    (.direct (.inl (.single (.inl (po_of_overlap hwa hra rfl hwe ⟨a.loc.at k, hc, hca⟩)))))
  have hrf := (hX.rf (.thread (g, e)) a bs (Or.inl hr)).2 k hk
  cases hs : X.rf (.thread (g, e)) k with
  | none => simp [hs] at hh
  | some source =>
    rw [hs] at hrf
    obtain ⟨dst', bytes, hsource, hcov, hvalue⟩ := hrf
    have hlk : (a.loc.at k).space = .local := by simpa [Loc.at] using hl
    have hcta : (a.loc.at k).cta = g := by simpa [Loc.at] using hg
    obtain ⟨j, hj, ha⟩ := local_write_owner hX hsource hlk hcov
    rw [hcta] at hj ha
    subst hj
    refine ⟨j, dst', bytes, ?_, hsource, hcov, hvalue⟩
    rcases Nat.lt_trichotomy j e with hje | rfl | hej
    · exact hje
    · exfalso
      obtain ⟨pc, hpc⟩ := hr
      rcases ha with ⟨_, -, hf⟩ | ⟨_, ⟨pc', h'⟩, -⟩ | ⟨_, _, ⟨pc', h'⟩⟩
      · cases hf
      · rw [hpc] at h'; cases h'
      · rw [hpc] at h'; cases h'
    · exact (hX.noFuture (.thread (g, e)) a bs k (.thread (g, j)) (Or.inl hr) hk hs
        (.direct (.inl (.single (.inl (po_of_overlap hra ha rfl hej
          ⟨a.loc.at k, hca, hcov⟩)))))).elim

/-! ## Word rebuilding helpers -/

/-- Exact 32-bit word rebuild from its 4 bytes. -/
theorem rebuild4_ok (x : BitVec 64) :
    rebuild 3 ((Value.bits 32 x).toBytes.map some) = .ok (.bits 32 x) :=
  rebuild_scalar (v := .bits 32 x) (by simp [Value.bytes]) rfl

/-- Exact 64-bit word rebuild from its 8 bytes. -/
theorem rebuild8_ok (x : BitVec 64) :
    rebuild 3 ((Value.bits 64 x).toBytes.map some) = .ok (.bits 64 x) :=
  rebuild_scalar (v := .bits 64 x) (by simp [Value.bytes]) rfl

/-- Exact sign-extended 64-bit rebuild from a 32-bit word's 4 bytes. -/
theorem rebuild4_sx64 (x : BitVec 64) :
    (rebuild 3 ((Value.bits 32 x).toBytes.map some) >>= extendLoaded (.sign 64) 32) =
      .ok ((MemExt.sign 64).extendBits 32 x) := by
  rw [rebuild4_ok]
  simp only [bind, Except.bind, extendLoaded, Value.bitPattern, pure, Except.pure,
    BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- Low 32-bit half rebuild from the first 4 bytes of a 64-bit word. -/
theorem rebuild4_b64_lo (v : BitVec 64) :
    rebuild 3 ((List.range 4).map fun k => some ((Value.bits 64 v).byteAt k)) =
      .ok (.bits 32 (BitVec.ofNat 64 (v.toNat % 2 ^ 32))) := by
  simpa using rebuild_b64_half v false

/-- High 32-bit half rebuild from the upper 4 bytes of a 64-bit word. -/
theorem rebuild4_b64_hi (v : BitVec 64) :
    rebuild 3 ((List.range 4).map fun k => some ((Value.bits 64 v).byteAt (4 + k))) =
      .ok (.bits 32 (BitVec.ofNat 64 (v.toNat / 2 ^ 32 % 2 ^ 32))) := by
  simpa [Nat.pow_succ] using rebuild_b64_half v true

/-! ## End-to-end `local_read_from_lastStore` theorems -/

private theorem no_write_between_imp {g k0 k1 : Nat} {a : Acc}
    (hno : ∀ j d, k0 < j → j < k1 → X.Access (g, j) d true →
      ∀ k < a.size, ¬ d.Covers (a.loc.at k))
    (hr : X.Reads (g, k1) a bs) :
    ∀ j d, X.Access (g, j) d true → (∃ k < a.size, d.Covers (a.loc.at k)) →
      j ≤ k0 ∨ k1 < j := by
  intro j d ha ⟨k, hk, hc⟩
  by_contra h
  have h1 : k0 < j := by omega
  have h2 : j ≤ k1 := by omega
  rcases Nat.eq_or_lt_of_le h2 with rfl | hlt
  · obtain ⟨pc, hpc⟩ := hr
    rcases ha with ⟨_, -, hf⟩ | ⟨_, ⟨pc', h'⟩, -⟩ | ⟨_, _, ⟨pc', h'⟩⟩
    · cases hf
    · rw [hpc] at h'; cases h'
    · rw [hpc] at h'; cases h'
  · exact hno j d h1 hlt ha k hk hc

/-- **32-bit `.local` read from last store**: if thread `g` stored a 32-bit word `v` at
`⟨.local, g, base⟩` at `k0 < k1` with no intervening overlapping write by `g` in `(k0, k1)`,
then thread `g`'s 4-byte `.local` read at `k1` rebuilds to `.bits 32 v`. -/
theorem local_read_from_lastStore (hX : Consistent L K A mem0 X)
    {g base k0 k1 : Nat} {v : BitVec 64} {bs : List (Option Byte)} {dst a : Acc}
    (hwe : k0 < k1)
    (hdst : dst.loc = ⟨.local, g, base⟩ ∧ dst.size = 4)
    (ha : a.loc = ⟨.local, g, base⟩ ∧ a.size = 4)
    (hw : X.Writes (g, k0) dst (Value.bits 32 v).toBytes)
    (hr : X.Reads (g, k1) a bs)
    (hno : ∀ j d, k0 < j → j < k1 → X.Access (g, j) d true →
      ∀ k < 4, ¬ d.Covers ⟨.local, g, base + k⟩) :
    rebuild 3 bs = .ok (.bits 32 v) := by
  have hbs : bs = (Value.bits 32 v).toBytes.map some :=
    local_read_bytes hX hr hw (hdst.1.trans ha.1.symm) (hdst.2.trans ha.2.symm)
      (by simp [Value.toBytes, Value.bytes, ha.2]) (by rw [ha.1]) hwe
      (no_write_between_imp (fun j d h1 h2 hac k hk => by
        rw [ha.2] at hk
        simpa [Loc.at, ha.1] using hno j d h1 h2 hac k hk) hr)
  rw [hbs]
  exact rebuild4_ok v

/-- **Sign-extended 64-bit `.local` read from 32-bit last store**. -/
theorem local_read_from_lastStore_sx64 (hX : Consistent L K A mem0 X)
    {g base k0 k1 : Nat} {v : BitVec 64} {bs : List (Option Byte)} {dst a : Acc}
    (hwe : k0 < k1)
    (hdst : dst.loc = ⟨.local, g, base⟩ ∧ dst.size = 4)
    (ha : a.loc = ⟨.local, g, base⟩ ∧ a.size = 4)
    (hw : X.Writes (g, k0) dst (Value.bits 32 v).toBytes)
    (hr : X.Reads (g, k1) a bs)
    (hno : ∀ j d, k0 < j → j < k1 → X.Access (g, j) d true →
      ∀ k < 4, ¬ d.Covers ⟨.local, g, base + k⟩) :
    (rebuild 3 bs >>= extendLoaded (.sign 64) 32) =
      .ok ((MemExt.sign 64).extendBits 32 v) := by
  rw [local_read_from_lastStore hX hwe hdst ha hw hr hno]
  simp only [bind, Except.bind, extendLoaded, Value.bitPattern, pure, Except.pure,
    BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- **64-bit `.local` read from 64-bit last store**. -/
theorem local_read_from_lastStore_b64 (hX : Consistent L K A mem0 X)
    {g base k0 k1 : Nat} {v : BitVec 64} {bs : List (Option Byte)} {dst a : Acc}
    (hwe : k0 < k1)
    (hdst : dst.loc = ⟨.local, g, base⟩ ∧ dst.size = 8)
    (ha : a.loc = ⟨.local, g, base⟩ ∧ a.size = 8)
    (hw : X.Writes (g, k0) dst (Value.bits 64 v).toBytes)
    (hr : X.Reads (g, k1) a bs)
    (hno : ∀ j d, k0 < j → j < k1 → X.Access (g, j) d true →
      ∀ k < 8, ¬ d.Covers ⟨.local, g, base + k⟩) :
    rebuild 3 bs = .ok (.bits 64 v) := by
  have hbs : bs = (Value.bits 64 v).toBytes.map some :=
    local_read_bytes hX hr hw (hdst.1.trans ha.1.symm) (hdst.2.trans ha.2.symm)
      (by simp [Value.toBytes, Value.bytes, ha.2]) (by rw [ha.1]) hwe
      (no_write_between_imp (fun j d h1 h2 hac k hk => by
        rw [ha.2] at hk
        simpa [Loc.at, ha.1] using hno j d h1 h2 hac k hk) hr)
  rw [hbs]
  exact rebuild8_ok v

/-- **Low 32-bit half `.local` read from 64-bit last store**. -/
theorem local_read_from_lastStore_b64_lo (hX : Consistent L K A mem0 X)
    {g base k0 k1 : Nat} {v : BitVec 64} {bs : List (Option Byte)} {dst a : Acc}
    (hwe : k0 < k1)
    (hdst : dst.loc = ⟨.local, g, base⟩ ∧ dst.size = 8)
    (ha : a.loc = ⟨.local, g, base⟩ ∧ a.size = 4)
    (hw : X.Writes (g, k0) dst (Value.bits 64 v).toBytes)
    (hr : X.Reads (g, k1) a bs)
    (hno : ∀ j d, k0 < j → j < k1 → X.Access (g, j) d true →
      ∀ k < 4, ¬ d.Covers ⟨.local, g, base + k⟩) :
    rebuild 3 bs = .ok (.bits 32 (BitVec.ofNat 64 (v.toNat % 2 ^ 32))) := by
  have hbl : bs.length = 4 := by
    rw [← ha.2]; exact (hX.rf (.thread (g, k1)) a bs (Or.inl hr)).1
  have hsub := local_read_sub_bytes (off := 0) hX hr hw
    (by simp [Loc.at, hdst.1, ha.1]) (by omega)
    (by simp [Value.toBytes, Value.bytes, hdst.2]) (by rw [ha.1]) hwe
    (no_write_between_imp (fun j d h1 h2 hac k hk => by
      rw [ha.2] at hk
      simpa [Loc.at, ha.1] using hno j d h1 h2 hac k hk) hr)
  have hbs : bs = (List.range 4).map fun k => some ((Value.bits 64 v).byteAt k) := by
    apply List.ext_getElem?
    intro k
    by_cases hk : k < 4
    · rw [hsub k (by omega)]
      simp [Value.toBytes, Value.bytes, hk, show k < 8 by omega]
    · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by simp; omega)]
  rw [hbs]
  exact rebuild4_b64_lo v

/-- **High 32-bit half `.local` read from 64-bit last store**. -/
theorem local_read_from_lastStore_b64_hi (hX : Consistent L K A mem0 X)
    {g base k0 k1 : Nat} {v : BitVec 64} {bs : List (Option Byte)} {dst a : Acc}
    (hwe : k0 < k1)
    (hdst : dst.loc = ⟨.local, g, base⟩ ∧ dst.size = 8)
    (ha : a.loc = ⟨.local, g, base + 4⟩ ∧ a.size = 4)
    (hw : X.Writes (g, k0) dst (Value.bits 64 v).toBytes)
    (hr : X.Reads (g, k1) a bs)
    (hno : ∀ j d, k0 < j → j < k1 → X.Access (g, j) d true →
      ∀ k < 4, ¬ d.Covers ⟨.local, g, base + 4 + k⟩) :
    rebuild 3 bs = .ok (.bits 32 (BitVec.ofNat 64 (v.toNat / 2 ^ 32 % 2 ^ 32))) := by
  have hbl : bs.length = 4 := by
    rw [← ha.2]; exact (hX.rf (.thread (g, k1)) a bs (Or.inl hr)).1
  have hsub := local_read_sub_bytes (off := 4) hX hr hw
    (by simp [Loc.at, hdst.1, ha.1]) (by omega)
    (by simp [Value.toBytes, Value.bytes, hdst.2]) (by rw [ha.1]) hwe
    (no_write_between_imp (fun j d h1 h2 hac k hk => by
      rw [ha.2] at hk
      simpa [Loc.at, ha.1] using hno j d h1 h2 hac k hk) hr)
  have hbs : bs = (List.range 4).map fun k => some ((Value.bits 64 v).byteAt (4 + k)) := by
    apply List.ext_getElem?
    intro k
    by_cases hk : k < 4
    · rw [hsub k (by omega)]
      simp [Value.toBytes, Value.bytes, hk, show 4 + k < 8 by omega]
    · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by simp; omega)]
  rw [hbs]
  exact rebuild4_b64_hi v

end

end PTX.V5.Domain
