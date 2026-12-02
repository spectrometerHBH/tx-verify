-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.TmlFa4Fwd.Assumptions.Transparency
public import Lemmas.V5.Cert.TypedRun
public import Lemmas.V5.Core.Tmpl
public import Lemmas.V5.SiteStep.Sync
public import Lemmas.V5.SiteStep.Mem
public import Lemmas.V5.Step.Combinators
public import Lemmas.Exec.Execution.EventFrameSource
public import Lemmas.Hw.Register.RegisterFrame

public section

/-! Register tags, event checks and register framing shared by strict landings. -/

namespace PTX.Kernels.TmlFa4Fwd.Proof.StrictEvent
open PTX PTX.Assumption PTX.V5 PTX.V5.Cert PTX.V5.Step PTX.V5.Core

theorem lookup_append {l1 l2 : List (Nat × VTag)} {a : Nat} :
    (l1 ++ l2).lookup a = (l1.lookup a).or (l2.lookup a) := by
  induction l1 with
  | nil => simp
  | cons x l ih =>
    obtain ⟨k, v⟩ := x
    simp only [List.cons_append, List.lookup_cons]
    split <;> simp_all

theorem lookup_filter_key {l : List (Nat × VTag)} {q : Nat → Bool} {a : Nat} :
    (l.filter fun x => q x.1).lookup a = if q a then l.lookup a else none := by
  induction l with
  | nil => simp
  | cons x l ih =>
    obtain ⟨k, v⟩ := x
    by_cases hak : a = k
    · subst hak
      cases hq : q a <;> simp [hq, ih]
    · have hb : (a == k) = false := by simpa using hak
      cases hq : q k <;> simp [hq, List.lookup_cons, hb, ih]

theorem mem_of_lookup {l : List (Nat × VTag)} {a : Nat} {b : VTag} (h : l.lookup a = some b) :
    (a, b) ∈ l := by
  induction l with
  | nil => simp at h
  | cons x l ih =>
    obtain ⟨k, v⟩ := x
    simp only [List.lookup_cons] at h
    split at h
    · rename_i hk
      cases h
      simp only [beq_iff_eq] at hk
      subst hk
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih h)

/-- The state register an arrival clears. -/
@[expose] def nwW : Op → List Nat
  | .mbarArrive _ _ _ _ _ _ _ (some r) => [r]
  | _ => []

theorem widen_cb {P : TState → Prop} {A : List Assumption} {site : Nat} {m : Tmpl}
    (h : PTX.EventFrame.CallbackFrame P m) :
    PTX.EventFrame.CallbackFrame P (widenMbarScope A site m) := by
  unfold widenMbarScope
  split
  · cases m
    all_goals try exact h
    case arrive m tx t count release scope =>
      cases release <;> cases scope <;> exact h
    case wait m parity k acquire scope =>
      cases acquire <;> cases scope <;> exact h
  · exact h

/-- A weak scalar load into `d` located directly. -/
@[expose] def ldOk (ins : Instr) (d : Nat) : Bool :=
  match ins.op with
  | .mem a => a.rule == some .threadAccess && a.locSpace?.isSome && a.kind == .load &&
      a.sem == .weak && !a.nc && a.regs == [d] &&
      match a.addr.base with
      | .reg _ _ => true
      | _ => false
  | _ => false

theorem fires_ld {L : Launch} {g s d : Nat} {t u : TState} {e : Event} {ins : Instr}
    (hok : ldOk ins d = true)
    (hf : Fires s (eventTmpl Assumptions.all L g t ins.op) e (some u)) :
    ∃ acc bs, e = ⟨s, .rd acc bs⟩ ∧ u = afterLoad t [d] bs := by
  obtain ⟨gd, op⟩ := ins
  cases op <;> simp only [ldOk, reduceCtorEq] at hok
  rename_i a
  simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', Option.isSome_iff_exists] at hok
  obtain ⟨⟨⟨⟨⟨⟨hr, sp, hsp⟩, hk⟩, hsem⟩, hnc⟩, hd⟩, hb⟩ := hok
  split at hb
  · rename_i b bw hbase
    simp only at hf
    simp only [eventTmpl] at hf
    rw [memTmpl_direct_weakLoad hr hsp hbase hk hsem, hnc, hd] at hf
    simp only [loadTmpl, Bool.false_eq_true, ↓reduceIte, bind, Except.bind] at hf
    cases heff : effAddr L g t sp b a.addr.off with
    | error f => simp only [heff, Fires] at hf; cases hf.2
    | ok loc =>
      simp only [heff] at hf
      cases ha : elemAcc loc (a.elem.width / 8) ([d] : List Nat).length t.sub with
      | error f => simp only [ha, Fires] at hf; cases hf.2
      | ok acc =>
        simp only [ha, Fires] at hf
        obtain ⟨bs, -, he, ho⟩ := hf
        exact ⟨acc, bs, he, Option.some.inj ho⟩
  · cases hb

/-- A full-warp shuffle into `d`. -/
@[expose] def shOk (ins : Instr) (d : Nat) : Bool :=
  ins.guard.isNone && match ins.op with
  | .warp w => w.rule == some .threadShfl && match w.kind, w.srcs, w.mask with
    | .shfl md, [a, b, c], some msk => w == ⟨.shfl md, w.ty, [some d], [a, b, c], some msk⟩
    | _, _, _ => false
  | _ => false

theorem fires_sh {L : Launch} {g s d : Nat} {t u : TState} {e : Event} {ins : Instr}
    (hok : shOk ins d = true)
    (hf : Fires s (eventTmpl Assumptions.all L g t ins.op) e (some u)) :
    ∃ md a b c recv ok, e = ⟨s, .shfl md a b c recv ok⟩ ∧ u = next (setReg t d recv) := by
  obtain ⟨gd, op⟩ := ins
  simp only [shOk, Bool.and_eq_true] at hok
  obtain ⟨-, hok⟩ := hok
  cases op <;> simp only [Bool.false_eq_true] at hok
  rename_i w
  simp only [Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨hr, hok⟩ := hok
  split at hok
  · rename_i md a b c msk hk hs hm
    simp only [beq_iff_eq] at hok
    have hr' := hr
    rw [hok] at hr'
    simp only at hf
    rw [hok] at hf
    simp only [eventTmpl, warpTmpl, hr', List.head?_nil, Option.join_none] at hf
    unfold shflTmpl at hf
    split at hf
    · split_ifs at hf
      · simp only [Fires] at hf
        obtain ⟨recv, ok, he, hu⟩ := hf
        exact ⟨_, _, _, _, recv, ok, he, Option.some.inj hu⟩
      all_goals (simp only [Fires] at hf; cases hf.2)
    all_goals (simp only [Fires] at hf; cases hf.2)
  · cases hok

/-- A full-warp ballot into `d`. -/
@[expose] def vtOk (ins : Instr) (d : Nat) : Bool :=
  ins.guard.isNone && match ins.op with
  | .warp w => match w.srcs with
    | [.reg pr] => w == ⟨.vote .ballot false, some (.int .b 32), [some d], [.reg pr],
        some (.imm (-1))⟩
    | _ => false
  | _ => false

theorem fires_vt {L : Launch} {g s d : Nat} {t u : TState} {e : Event} {ins : Instr}
    (hb32 : L.block % 32 = 0) (hok : vtOk ins d = true)
    (hf : Fires s (eventTmpl Assumptions.all L g t ins.op) e (some u)) :
    ∃ b : BitVec 32, u = next (setReg t d (.bits 32 (BitVec.ofNat 64 b.toNat))) := by
  obtain ⟨gd, op⟩ := ins
  simp only [vtOk, Bool.and_eq_true] at hok
  obtain ⟨-, hok⟩ := hok
  cases op <;> simp only [Bool.false_eq_true] at hok
  rename_i w
  split at hok
  · rename_i p hs
    simp only [beq_iff_eq] at hok
    simp only at hf
    rw [hok] at hf
    have hm : readBits L g t 32 (.imm (-1)) = .ok (truncBits 32 (BitVec.ofInt 64 (-1))) := rfl
    simp only [eventTmpl, warpTmpl, WarpInstr.rule, voteTmpl, hm, hb32] at hf
    cases hr : readReg t p with
    | error f => simp only [readPred, hr, Fires] at hf; cases hf.2
    | ok pv =>
      cases pv with
      | pred b =>
        simp only [readPred, hr, Bool.bne_false, Fires] at hf
        obtain ⟨bal, -, ho⟩ := hf
        exact ⟨bal, Option.some.inj ho⟩
      | _ => simp only [readPred, hr, Fires] at hf; cases hf.2
  · cases hok

/-- A poll of an mbarrier into the predicate `d`. -/
@[expose] def wtOk (ins : Instr) (d : Nat) : Bool :=
  match ins.op with
  | .mbarWait p _ _ _ _ _ => p == d
  | _ => false

theorem fires_wt {L : Launch} {g s d : Nat} {t u : TState} {e : Event} {ins : Instr}
    (hok : wtOk ins d = true)
    (hf : Fires s (eventTmpl Assumptions.all L g t ins.op) e (some u)) :
    ∃ ok : Bool, u = next (setReg t d (.pred ok)) := by
  obtain ⟨gd, op⟩ := ins
  cases op <;> simp only [wtOk, reduceCtorEq] at hok
  rename_i p base off par acq sc
  simp only [beq_iff_eq] at hok
  subst hok
  refine PTX.EventFrame.callbackFrame_fires (P := fun u => ∃ ok : Bool,
    u = next (setReg t p (.pred ok))) ?_ hf
  simp only [eventTmpl]
  apply widen_cb
  simp only [tmaTmpl]
  apply PTX.EventFrame.ofExec_frame
  repeat' first | (apply PTX.EventFrame.allOk_bind; intro _)
  all_goals exact fun ok => ⟨ok, rfl⟩

theorem tcLd_cases {L : Launch} {g ta : Nat} {ds : List Nat} {t : TState} :
    (∃ f, tcTmpl L g t (.tcLd ds ta .s32x32b none) = .ub f) ∨
    ∃ a, tcTmpl L g t (.tcLd ds ta .s32x32b none) =
      .tcLd a ds.length .s32x32b (fun vals => setRegs (PTX.next t) ds vals) := by
  simp only [tcTmpl]
  by_cases hb : L.block % 32 = 0
  · simp only [hb, ↓reduceIte]
    by_cases hcnt : TcShape.s32x32b.countOk ds.length = true
    · simp only [hcnt, ↓reduceIte]
      cases hrb : readBits L g t 32 (.reg ta) with
      | error f => exact .inl ⟨f, by simp [bind, Except.bind, ofExec]⟩
      | ok a =>
        by_cases hok : tcDataAddressOk L g .s32x32b a.toNat = true
        · refine .inr ⟨a.toNat, ?_⟩
          simp [hok, bind, Except.bind, pure, Except.pure, ofExec, ldResult]
        · exact .inl ⟨.noRule, by
            simp [hok, bind, Except.bind, throw, throwThe, MonadExceptOf.throw, ofExec]⟩
    · exact .inl ⟨.noRule, by
        simp [hcnt, bind, Except.bind, throw, throwThe, MonadExceptOf.throw, ofExec]⟩
  · exact .inl ⟨.noRule, by
      simp [hb, bind, Except.bind, throw, throwThe, MonadExceptOf.throw, ofExec]⟩

theorem fires_rld {L : Launch} {g s ta : Nat} {ds : List Nat} {t u : TState} {e : Event}
    (hw : Assumptions.all.any (·.tcLdWait t.pc) = true) (hsub : t.sub = 0)
    (hf : Fires s (eventTmpl Assumptions.all L g t (.tcLd ds ta .s32x32b none)) e (some u)) :
    ∃ vals, u = { setRegs (PTX.next t) ds vals with pc := t.pc, sub := 1 } := by
  rw [tc_ld_load_tmpl hw hsub] at hf
  rcases tcLd_cases (L := L) (g := g) (ta := ta) (ds := ds) (t := t) with
    ⟨f, h⟩ | ⟨a, h⟩
  · rw [h] at hf; simp [Tmpl.thenWaitLd, Fires] at hf
  · rw [h] at hf; simp only [Tmpl.thenWaitLd, Fires] at hf
    obtain ⟨vals, -, -, ho⟩ := hf
    exact ⟨vals, Option.some.inj ho⟩

theorem setRegs_notMem {t : TState} {ds : List Nat} {vals : List Value} {r : Nat}
    (h : r ∉ ds) : (setRegs t ds vals).regs r = t.regs r := by
  induction ds generalizing t vals with
  | nil => rfl
  | cons d ds ih =>
    cases vals with
    | nil => rfl
    | cons v vs =>
      simp only [List.mem_cons, not_or] at h
      simp only [setRegs]
      rw [ih h.2]
      simp [setReg, Function.update_of_ne h.1]

theorem setRegs_skel {t : TState} {ds : List Nat} {vals : List Value} :
    (setRegs t ds vals).pc = t.pc ∧ (setRegs t ds vals).fault = t.fault := by
  induction ds generalizing t vals with
  | nil => exact ⟨rfl, rfl⟩
  | cons d ds ih =>
    cases vals with
    | nil => exact ⟨rfl, rfl⟩
    | cons v vs =>
      simp only [setRegs]
      exact ⟨ih.1.trans rfl, ih.2.trans rfl⟩

theorem setRegs_f32 {t : TState} {ds : List Nat} {vals : List Value} (hnd : ds.Nodup)
    (hlen : vals.length = ds.length) (hall : ∀ v ∈ vals, ∃ x, v = .float .f32 x) :
    EnvTyped (ds.map (·, .float .f32)) (setRegs t ds vals) := by
  induction ds generalizing t vals with
  | nil => intro r tg hl; simp at hl
  | cons d ds ih =>
    cases vals with
    | nil => simp at hlen
    | cons v vs =>
      simp only [List.nodup_cons] at hnd
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      intro r tg hl
      simp only [List.map_cons, List.lookup_cons] at hl
      simp only [setRegs]
      split at hl
      · rename_i hr
        cases hl
        simp only [beq_iff_eq] at hr
        subst hr
        rw [setRegs_notMem hnd.1]
        obtain ⟨x, rfl⟩ := hall v (List.mem_cons_self)
        exact ⟨_, by simp [setReg], x, rfl⟩
      · exact ih hnd.2 hlen (fun w hw => hall w (List.mem_cons_of_mem _ hw)) r tg hl

theorem envTyped_f32 {ds : List Nat} {t : TState}
    (h : ∀ r ∈ ds, ∃ x, t.regs r = some (.float .f32 x)) :
    EnvTyped (ds.map (·, .float .f32)) t := by
  intro r tg hl
  have hm := mem_of_lookup hl
  simp only [List.mem_map, Prod.mk.injEq] at hm
  obtain ⟨r', hr', rfl, rfl⟩ := hm
  obtain ⟨x, hx⟩ := h r' hr'
  exact ⟨_, hx, x, rfl⟩

end PTX.Kernels.TmlFa4Fwd.Proof.StrictEvent
