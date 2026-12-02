-- SPDX-License-Identifier: Apache-2.0
module

public import Core.Async.Tensor.TensorThread
public import Core.Sync.Elect
public import Lemmas.Exec.Assumption.Facts
public import Lemmas.Exec.Execution.EventFrame
public import Lemmas.Exec.Execution.EventFrameSource
public import Lemmas.Exec.Execution.ShapeExecution
public import Lemmas.Hw.Isa.Tmpl
public import Lemmas.Hw.Tensor.TensorMap
public import Lemmas.Hw.Tensor.TensorMulticast
public import Lemmas.Hw.TensorStore.TensorStoreCompleteConsistentValidity
public import Lemmas.V5.Core.Exec
public import Lemmas.V5.Core.Values
public import Lemmas.V5.NotEvent

@[expose] public section

/-! # V5 PTX Domain Operation Helpers (`PTX.V5.Domain`)

Clean, deduplicated, zero-`Lemmas/Flow` operation helpers for V5 kernel proofs:
- `ElectActor` & `ElectMask`: warp election leader uniqueness & mask extraction.
- `Shuffle`: warp-uniform `shfl.sync.idx` value extraction.
- `Bar`: `bar.sync` / `bulkCommit` firing lemmas.
- `WaitAcquire`: acquire/release flag and cluster-scope widening extraction for `wait`/`arrive`.
- `Resource` & `Alloc`: `tcgen05` resource (`alloc`/`dealloc`/`relinquish`) & 2-step alloc helpers.
- `Cvt`: `cvt.rn.f16x2.f32` ideal-real / Core pair conversion chains (`CvtCode`, `CvtFresh`).
- `WriteSpace`, `Store`, `StoreValid`, `Region`: store space, 32-bit shared vector stores,
  tensor-store validity/swizzle bounds, and read/alloc write footprints.
- `TensorRoute` & `TensorOrigin`: unicast `cpTensor` routing/descriptor and tensor load/store
  origin coordinate extraction. -/

namespace PTX.V5.Domain

open PTX PTX.V5 PTX.V5.Core

noncomputable section

/-! ## Event sources -/

def tcDataOp : Op → Bool
  | .tcLd .. | .tcWaitLd | .tcSt .. | .tcWaitSt => true
  | _ => false

def isTcData (e : Event) : Bool :=
  match e.kind with
  | .tc (.ld ..) | .tc .waitLd | .tc (.st ..) | .tc .waitSt => true
  | _ => false

def tensorStoreOp : Op → Bool
  | .cpTensorStore .. => true
  | _ => false

def bulkWaitOp : Op → Bool
  | .bulkWait .. => true
  | _ => false

private theorem tcDataOp_of_class {op : Op} {k : Kind}
    (h : EventInClass (opEventClass op) k)
    (hk : isTcData ⟨0, k⟩ = true) : tcDataOp op = true := by
  have hc : opEventClass op = .tcLd ∨ opEventClass op = .tcSt ∨
      opEventClass op = .tcWaitLd ∨ opEventClass op = .tcWaitSt := by
    cases k <;> simp [isTcData] at hk
    rename_i k
    cases k <;> simp at hk
    all_goals cases hc : opEventClass op <;> simp_all [EventInClass]
  cases op <;> simp [opEventClass, tcDataOp] at hc ⊢
  all_goals repeat' (split at hc <;> simp_all)

theorem fires_tcData_op {A : List Assumption} {L : Launch} {g pc : Nat}
    {t : TState} {op : Op} {e : Event} {o : Option TState}
    (hf : Fires pc (eventTmpl A L g t op) e o) (hk : isTcData e = true) :
    tcDataOp op = true := tcDataOp_of_class (fires_eventClass hf) hk

theorem fires_tensorStore_op {A : List Assumption} {L : Launch} {g pc : Nat}
    {t : TState} {op : Op} {e : Event} {o : Option TState}
    (hf : Fires pc (eventTmpl A L g t op) e o) {a : Nat} {sp : TensorStore.Spec}
    (hk : e.kind = .tensorStore a sp) : tensorStoreOp op = true := by
  have h := hk ▸ fires_eventClass hf
  have hc : opEventClass op = .tensorStore := by
    cases he : opEventClass op <;> simp_all [EventInClass]
  cases op <;> simp [opEventClass, tensorStoreOp] at hc ⊢
  all_goals repeat' (split at hc <;> simp_all)

theorem fires_bulkWait_op {A : List Assumption} {L : Launch} {g pc : Nat}
    {t : TState} {op : Op} {e : Event} {o : Option TState}
    (hf : Fires pc (eventTmpl A L g t op) e o) {m : BulkGroup.WaitMode} {r : Nat}
    (hk : e.kind = .bulkWait m r) : bulkWaitOp op = true := by
  have h := hk ▸ fires_eventClass hf
  have hc : opEventClass op = .bulkWait := by
    cases he : opEventClass op <;> simp_all [EventInClass]
  cases op <;> simp [opEventClass, bulkWaitOp] at hc ⊢
  all_goals repeat' (split at hc <;> simp_all)

theorem fires_exit_op {A : List Assumption} {L : Launch} {g pc : Nat}
    {t : TState} {op : Op} {e : Event} {o : Option TState}
    (hf : Fires pc (eventTmpl A L g t op) e o) (hk : e.kind = .exit) :
    op = .ret ∨ op = .exit := by
  have h := hk ▸ fires_eventClass hf
  have hc : opEventClass op = .exit := by
    cases he : opEventClass op <;> simp_all [EventInClass]
  cases op <;> simp [opEventClass] at hc ⊢
  all_goals repeat' (split at hc <;> simp_all)

theorem fires_poll_op {A : List Assumption} {L : Launch} {g pc : Nat}
    {t : TState} {op : Op} {e : Event} {o : Option TState}
    (hf : Fires pc (eventTmpl A L g t op) e o)
    {m : Loc} {p : Nat} {ok acq : Bool} {sc : MbarScope}
    (hk : e.kind = .wait m p ok acq sc) :
    ∃ dst base off parity acquire scope, op = .mbarWait dst base off parity acquire scope := by
  have h := hk ▸ fires_eventClass hf
  have hc : opEventClass op = .wait := by
    cases he : opEventClass op <;> simp_all [EventInClass]
  cases op <;> simp [opEventClass] at hc ⊢
  all_goals repeat' (split at hc <;> simp_all)
theorem fires_tcWaitLd {A : List Assumption} {L : Launch} {g pc : Nat}
    {t : TState} {e : Event} {o : Option TState} (hb : L.block % 32 = 0)
    (hf : Fires pc (eventTmpl A L g t .tcWaitLd) e o) : e = ⟨pc, .tc .waitLd⟩ := by
  simp only [eventTmpl, tcTmpl, hb, ofExec, pure, Except.pure, ↓reduceIte] at hf
  exact hf.1

theorem fires_tcWaitSt {A : List Assumption} {L : Launch} {g pc : Nat}
    {t u : TState} {e : Event}
    (hf : Fires pc (eventTmpl A L g t .tcWaitSt) e (some u)) :
    u = PTX.next t ∧ e = ⟨pc, .tc .waitSt⟩ := by
  simp only [eventTmpl, tcTmpl] at hf
  split_ifs at hf
  · exact ⟨Option.some.inj hf.2, hf.1⟩
  · simp [ofExec, Fires, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hf

/-- A non-packed Tensor Memory load returns one word per destination register. -/
theorem fires_tcLd_len {A : List Assumption} {L : Launch} {g pc : Nat} {t : TState}
    {ds : List Nat} {ta : Nat} {sh : TcShape} {red : Option TcLdRed} {e : Event}
    {o : Option TState} (hsh : ∀ s, sh ≠ .packed16 s)
    (hf : Fires pc (eventTmpl A L g t (.tcLd ds ta sh red)) e o)
    {a : Nat} {vals : List Value} {sh' : TcShape}
    (he : e.kind = .tc (.ld a vals sh')) : vals.length = ds.length := by
  have plain : tcTmpl L g t (.tcLd ds ta sh red) =
      ofExec (do
        unless L.block % 32 = 0 do throw .noRule
        unless sh.countOk ds.length do throw .noRule
        let addr ← readBits L g t 32 (.reg ta)
        unless tcDataAddressOk L g sh addr.toNat do throw .noRule
        pure (.tcLd addr.toNat ds.length sh fun vs => ldResult (PTX.next t) ds red vs)) := by
    cases sh <;> first | rfl | exact False.elim (hsh _ rfl)
  simp only [eventTmpl, tcLdTmpl, plain] at hf
  split_ifs at hf
  all_goals
    cases hr : readBits L g t 32 (.reg ta) <;>
      (try simp [hr, ofExec, bind, Except.bind, pure, Except.pure,
        throw, throwThe, MonadExceptOf.throw] at hf)
  all_goals (try split_ifs at hf); simp only [Tmpl.thenWaitLd, Fires] at hf
  all_goals first
    | (obtain ⟨rfl, _⟩ := hf; cases he)
    | (obtain ⟨vs, hlen, rfl, _⟩ := hf
       injection he with h
       injection h with _ hv _
       exact hv ▸ hlen)

/-! ## 1. ElectActor & ElectMask -/

/-- A CTA, warp position and lane identify exactly one launched thread. -/
theorem sameWarp_eq_of_lane_eq {L : Launch} {g h : Nat}
    (hw : SameWarp L g h) (hl : laneOf L g = laneOf L h) : g = h := by
  obtain ⟨⟨_, _, hc⟩, hwarp⟩ := hw
  unfold laneOf at hl
  have hg := Nat.mod_add_div g L.block
  have hh := Nat.mod_add_div h L.block
  have hg' := Nat.mod_add_div (g % L.block) 32
  have hh' := Nat.mod_add_div (h % L.block) 32
  rw [hc] at hg
  omega

/-- Two actual equal-mask elections cannot select different physical threads of the same warp,
even if their source PCs and instance labels differ. -/
theorem selected_elect_thread_unique {L : Launch} {X : Execution}
    (hok : ElectOk L X) {e f : EvId} {pc pc' mask inst inst' leader leader' : Nat}
    (he : X.Elect e pc mask inst leader) (hf : X.Elect f pc' mask inst' leader')
    (hw : SameWarp L e.1 f.1) (hs : laneOf L e.1 = leader)
    (hs' : laneOf L f.1 = leader') : e.1 = f.1 := by
  apply sameWarp_eq_of_lane_eq hw
  rw [hs, hs', hok.2.2 e f pc pc' mask inst inst' leader leader' he hf hw]

/-- Whether an instruction is an `elect.sync`. -/
def electOp : Op → Bool
  | .warp ⟨.elect, _, _, _, _⟩ => true
  | _ => false

/-- The event of an `elect.sync` is an election of the mask its operand holds. -/
theorem electTmpl_fires {L : Launch} {g : Nat} {t : TState} {d : Option Nat} {p : Nat}
    {mk : Opnd} {pc : Nat} {e : Event} {o : Option TState} {mask inst l : Nat}
    (hf : Fires pc (electTmpl L g t d p mk) e o) (hk : e.kind = .elect mask inst l) :
    e.pc = pc ∧ ∃ bits, readBits L g t 32 mk = .ok bits ∧ bits.toNat = mask := by
  unfold electTmpl at hf
  split at hf
  · obtain ⟨rfl, -⟩ := hf; cases hk
  · rename_i bits hb
    split at hf
    · obtain ⟨i, v, rfl, -⟩ := hf
      cases hk
      exact ⟨rfl, bits, hb, rfl⟩
    · obtain ⟨rfl, -⟩ := hf; cases hk

/-- An election event is fired by an `elect.sync` at its position whose mask operand holds the
event's mask. -/
theorem elect_op {A : List Assumption} {L : Launch} {g : Nat} {t : TState} {op : Op}
    {pc : Nat} {e : Event} {o : Option TState} {mask inst l : Nat}
    (hf : Fires pc (eventTmpl A L g t op) e o) (hk : e.kind = .elect mask inst l) :
    ∃ ty d p mk, op = .warp ⟨.elect, ty, [d, some p], [], some mk⟩ ∧
      e.pc = pc ∧ ∃ bits, readBits L g t 32 mk = .ok bits ∧ bits.toNat = mask := by
  have hcls := fires_eventClass hf
  rw [hk] at hcls
  have heq : opEventClass op = .elect := by
    cases h : opEventClass op <;> simp [h, EventInClass] at hcls ⊢
  cases op
  case warp w =>
    rcases w with ⟨kind, ty, dsts, srcs, mo⟩
    have hkind : kind = .elect := by
      cases kind <;> simp [opEventClass] at heq ⊢
      rename_i vk _; cases vk <;> simp at heq
    subst hkind
    cases dsts with
    | nil => simp [eventTmpl, warpTmpl, Fires] at hf; rw [hf.1] at hk; cases hk
    | cons d ds =>
      cases ds with
      | nil => simp [eventTmpl, warpTmpl, Fires] at hf; rw [hf.1] at hk; cases hk
      | cons p1 ds' =>
        cases p1 with
        | none => simp [eventTmpl, warpTmpl, Fires] at hf; rw [hf.1] at hk; cases hk
        | some p =>
          cases ds' with
          | cons _ _ => simp [eventTmpl, warpTmpl, Fires] at hf; rw [hf.1] at hk; cases hk
          | nil =>
            cases srcs with
            | cons _ _ => simp [eventTmpl, warpTmpl, Fires] at hf; rw [hf.1] at hk; cases hk
            | nil =>
              cases mo with
              | none => simp [eventTmpl, warpTmpl, Fires] at hf; rw [hf.1] at hk; cases hk
              | some mk =>
                exact ⟨ty, d, p, mk, rfl, electTmpl_fires hf hk⟩
  case fence f => cases f <;> simp [opEventClass] at heq
  all_goals simp only [opEventClass] at heq
  all_goals (repeat' split at heq) <;> simp at heq

/-- An event of a thread's run is fired by an instruction of the code at the event's position. -/
theorem run_estep {K : Kernel} {A : List Assumption} {L : Launch} {g : Nat} {t : TState}
    {es : List Event} {o : Option TState} (h : Run K A L g t es o) {e : Event} (he : e ∈ es) :
    ∃ t1 o', EStep K A L g t1 e o' := by
  induction h with
  | nil => cases he
  | step _ hs _ ih =>
    rcases List.mem_cons.mp he with rfl | he
    · exact ⟨_, _, hs⟩
    · exact ih he
  | last _ hs =>
    cases List.mem_singleton.mp he
    exact ⟨_, _, hs⟩

/-- The mask of an election event of a thread's trace: the event is fired by an `elect.sync` of
the code at its position, whose mask operand evaluates to the event's mask. -/
theorem elect_mask {K : Kernel} {A : List Assumption} {L : Launch} {g : Nat} {es : List Event}
    (hp : Produces K A L g es) {e : Event} (he : e ∈ es) {mask inst l : Nat}
    (hk : e.kind = .elect mask inst l) :
    ∃ ins ty d p mk, K.code[e.pc]? = some ins ∧
      ins.op = .warp ⟨.elect, ty, [d, some p], [], some mk⟩ ∧
      ∃ t bits, readBits L g t 32 mk = .ok bits ∧ bits.toNat = mask := by
  obtain ⟨o, hr⟩ := hp
  obtain ⟨t, o', m, hm, hf⟩ := run_estep hr he
  rcases out_ev hm with ⟨f, rfl⟩ | ⟨ins, hc, rfl⟩
  · obtain ⟨rfl, -⟩ := hf; cases hk
  · obtain ⟨ty, d, p, mk, hop, hpc, bits, hb, hbm⟩ := elect_op hf hk
    exact ⟨ins, ty, d, p, mk, hpc ▸ hc, hop, t, bits, hb, hbm⟩

/-! ## 2. Shuffle -/

theorem laneZero_sameWarp {L : Launch} (hpos : 0 < L.block) {g : Nat} (hg : g < L.threads) :
    SameWarp L g (g - laneOf L g) ∧ laneOf L (g - laneOf L g) = 0 := by
  have hl : laneOf L g ≤ g % L.block := by unfold laneOf; omega
  have hb : g - laneOf L g = g / L.block * L.block + (g % L.block - laneOf L g) := by
    have := Nat.div_add_mod g L.block
    rw [Nat.mul_comm] at this
    omega
  have hlt : g % L.block - laneOf L g < L.block := by
    have := Nat.mod_lt g hpos
    omega
  have hdiv : (g - laneOf L g) / L.block = g / L.block := by
    rw [hb, Nat.add_comm, Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt hlt, Nat.zero_add]
  have hmod : (g - laneOf L g) % L.block = g % L.block - laneOf L g := by
    rw [hb, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt]
  refine ⟨⟨⟨hg, lt_of_le_of_lt (Nat.sub_le _ _) hg, hdiv.symm⟩, ?_⟩, ?_⟩
  · rw [hmod]; unfold laneOf; omega
  · show (g - laneOf L g) % L.block % 32 = 0
    rw [hmod]; unfold laneOf; omega

/-- The `n`-th shuffle of a warp-uniform operand from lane 0 receives its own operand. -/
theorem nth_shfl_value {L : Launch} {K : Kernel} {A : List Assumption} {mem0 : Mem0}
    {X : Execution} (hX : Consistent L K A mem0 X) (hpos : 0 < L.block) {n : Nat}
    {v : Nat → Value}
    (hnth : ∀ h < L.threads, ∀ i pc m a b c r o, X.ShflK (h, i) n →
      X.get (h, i) = some ⟨pc, .shfl m a b c r o⟩ → a = v h)
    (hv : ∀ g h, SameWarp L g h → v h = v g)
    (hexit : ∀ h < L.threads, ¬ ShflExited X h n)
    {g i pc : Nat} (hg : g < L.threads) {a : Value} {recv : Value} {ok : Bool}
    (he : X.get (g, i) = some ⟨pc, .shfl .idx a 0 31 recv ok⟩) (hk : X.ShflK (g, i) n) :
    recv = v g ∧ ok = true := by
  obtain ⟨hok, hsource⟩ := hX.shfl g i n pc .idx a 0 31 recv ok he hk
  have hsrc : shflSource .idx (laneOf L g) 0 31 = (0, true) := by simp [shflSource]
  rw [hsrc] at hok hsource
  simp only [Nat.add_zero] at hok hsource
  obtain ⟨hw, -⟩ := laneZero_sameWarp hpos hg
  have hq : g - laneOf L g < L.threads := hw.1.2.1
  rcases hsource with ⟨j, pc', b', c', r', o', hpeer, hepeer⟩ | hx
  · exact ⟨(hnth _ hq j pc' .idx recv b' c' r' o' hpeer hepeer).trans (hv g _ hw), hok⟩
  · exact absurd hx (hexit _ hq)

/-- Every thread's first event is a full-warp shuffle from lane 0 of a warp-uniform operand `v`:
each thread receives its own operand. -/
theorem first_shfl_value {L : Launch} {K : Kernel} {A : List Assumption} {mem0 : Mem0}
    {X : Execution} (hX : Consistent L K A mem0 X) (hpos : 0 < L.block) {pc : Nat}
    {v : Nat → Value}
    (hfirst : ∀ h < L.threads, ∀ ev, X.get (h, 0) = some ev →
      ∃ recv ok, ev = ⟨pc, .shfl .idx (v h) 0 31 recv ok⟩)
    (hv : ∀ g h, SameWarp L g h → v h = v g)
    {g : Nat} (hg : g < L.threads) {recv : Value} {ok : Bool}
    (he : X.get (g, 0) = some ⟨pc, .shfl .idx (v g) 0 31 recv ok⟩) :
    recv = v g ∧ ok = true := by
  have head : ∀ h < L.threads, ∀ k ev, X.get (h, k) = some ev →
      ∃ f, X.get (h, 0) = some f ∧ X.ShflK (h, 0) 0 ∧
        ∃ recv ok, f = ⟨pc, .shfl .idx (v h) 0 31 recv ok⟩ := by
    intro h hh k ev hk
    have hne : X.tr h ≠ [] := by
      intro hn; simp only [Execution.get, hn, List.getElem?_nil] at hk; cases hk
    obtain ⟨f, rest, htr⟩ := List.exists_cons_of_ne_nil hne
    have hf : X.get (h, 0) = some f := by simp only [Execution.get, htr, List.getElem?_cons_zero]
    obtain ⟨recv, ok, rfl⟩ := hfirst h hh f hf
    exact ⟨_, hf, ⟨⟨_, _, _, _, _, _, _, hf⟩, rfl⟩, recv, ok, rfl⟩
  refine nth_shfl_value hX hpos (n := 0) ?_ hv ?_ hg he ⟨⟨_, _, _, _, _, _, _, he⟩, rfl⟩
  · intro h hh i pc' m a b c r o hk hget
    obtain ⟨f, hf, hk0, recv', ok', rfl⟩ := head h hh i _ hget
    obtain rfl : i = 0 := Proof.shfl_index_unique hk hk0
    rw [hf] at hget
    simp only [Option.some.injEq, Event.mk.injEq, Kind.shfl.injEq] at hget
    exact hget.2.2.1.symm
  · rintro h hh ⟨k, pc', hex, hcnt⟩
    obtain ⟨f, hf, -, recv', ok', rfl⟩ := head h hh k _ hex
    cases k with
    | zero => rw [hf] at hex; cases hex
    | succ k =>
      obtain ⟨f', rest, htr⟩ : ∃ f' rest, X.tr h = f' :: rest := by
        cases htr : X.tr h with
        | nil => simp [Execution.get, htr] at hf
        | cons f' rest => exact ⟨f', rest, rfl⟩
      have : f' = ⟨pc, .shfl .idx (v h) 0 31 recv' ok'⟩ := by
        simpa [Execution.get, htr] using hf
      subst this
      rw [htr] at hcnt
      simp [List.take_succ_cons, List.countP_cons, Execution.isShfl] at hcnt

/-! ## 3. Bar -/

/-- A `bar.sync id, n` with `id` in a register and a count other than zero and the block size
fires the arrival on `id` with count `n`. -/
theorem fires_barN {A : List Assumption} {L : Launch} {g : Nat} {t : TState} {r : Nat}
    {id n pc : Nat} {al : Bool} {e : Event} {o : Option TState} (hr : t.regs r = some (b32 id))
    (hid : id < 16) (hn : n < 2 ^ 32) (hn32 : n % 32 = 0) (hn0 : n ≠ 0) (hnb : n ≠ L.block)
    (hf : Fires pc (eventTmpl A L g t (.barSyncN (.reg r) (.imm n) al)) e o) :
    e = ⟨pc, .bar id (some n)⟩ := by
  have hid' : id < 2 ^ 32 := by omega
  simp only [eventTmpl, barTmpl, readBits_b32 hr hid', readBits_imm hn] at hf
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show id < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt (show n < 2 ^ 64 by omega),
    show ¬ 16 ≤ id by omega, ↓reduceIte, hn32, hn0, hnb, or_self] at hf
  exact hf.1

/-- Such a `bar.sync id, n` is the arrival on `id` with count `n`. -/
theorem tmpl_barN {A : List Assumption} {L : Launch} {g : Nat} {t : TState} {r : Nat}
    {id n : Nat} {al : Bool} (hr : t.regs r = some (b32 id)) (hid : id < 16) (hn : n < 2 ^ 32)
    (hn32 : n % 32 = 0) (hn0 : n ≠ 0) (hnb : n ≠ L.block) :
    ∃ t', eventTmpl A L g t (.barSyncN (.reg r) (.imm n) al) = .bar id t' (some n) := by
  have hid' : id < 2 ^ 32 := by omega
  simp only [eventTmpl, barTmpl, readBits_b32 hr hid', readBits_imm hn, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (show id < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show n < 2 ^ 64 by omega),
    show ¬ 16 ≤ id by omega, ↓reduceIte, hn32, hn0, hnb, or_self]
  exact ⟨_, rfl⟩

/-- A bulk commit fires a commit. -/
theorem fires_bulkCommit {A : List Assumption} {L : Launch} {g : Nat} {t : TState} {pc : Nat}
    {e : Event} {o : Option TState} (hf : Fires pc (eventTmpl A L g t .bulkCommit) e o) :
    e = ⟨pc, .bulkCommit⟩ :=
  hf.1

/-! ## 4. WaitAcquire -/

/-- A poll event is fired by a wait instruction with its acquire flag, widened to cluster scope
under the assumption. -/
theorem fires_wait_flags {A : List Assumption} {L : Launch} {g : Nat} {t : TState} {op : Op}
    {pc : Nat} {e : Event} {o : Option TState} (hf : Fires pc (eventTmpl A L g t op) e o)
    {m : Loc} {p : Nat} {ok acq : Bool} {sc : MbarScope} (hk : e.kind = .wait m p ok acq sc) :
    ∃ p' b off par sc0, op = .mbarWait p' b off par acq sc0 ∧
      (A.any (·.clusterScopeMbar t.pc) = true → acq = true → sc0 = .cta → sc = .cluster) := by
  have hcls := fires_eventClass hf
  rw [hk] at hcls
  have heq : opEventClass op = .wait := by
    cases h : opEventClass op <;> simp [h, EventInClass] at hcls ⊢
  cases op
  case mbarWait p' b off par acq' sc' =>
    simp only [eventTmpl, tmaTmpl, bind, Except.bind, pure, Except.pure] at hf
    cases hm : mbarLoc L g t b off with
    | error f =>
      simp only [hm, ofExec, widenMbarScope, ite_self, Fires] at hf
      rw [hf.1] at hk; cases hk
    | ok m' =>
      cases hq : readBits L g t 32 par with
      | error f =>
        simp only [hm, hq, ofExec, widenMbarScope, ite_self, Fires] at hf
        rw [hf.1] at hk; cases hk
      | ok q =>
        simp only [hm, hq, ofExec] at hf
        cases acq' <;> cases sc' <;> simp only [widenMbarScope] at hf <;>
          split_ifs at hf with hA <;>
          (simp only [Fires] at hf
           obtain ⟨ok', he, -⟩ := hf
           rw [he] at hk
           obtain ⟨-, -, -, h1, h2⟩ := Kind.wait.inj hk
           subst h1 h2
           exact ⟨_, _, _, _, _, rfl, by simp_all⟩)
  case fence f => cases f <;> simp [opEventClass] at heq
  all_goals simp only [opEventClass] at heq
  all_goals (repeat' split at heq) <;> simp at heq

/-- An arrival is fired by an arrive instruction with its release flag, widened to cluster scope
under the assumption. -/
theorem fires_arrive_flags {A : List Assumption} {L : Launch} {g : Nat} {t : TState} {op : Op}
    {pc : Nat} {e : Event} {o : Option TState} (hf : Fires pc (eventTmpl A L g t op) e o)
    {m : Loc} {tx c : Nat} {rel : Bool} {sc : MbarScope} (hk : e.kind = .arrive m tx c rel sc) :
    ∃ b off tx' c' cl sc0 st, op = .mbarArrive b off tx' c' cl rel sc0 st ∧
      (A.any (·.clusterScopeMbar t.pc) = true → rel = true → sc0 = .cta → sc = .cluster) := by
  have hcls := fires_eventClass hf
  rw [hk] at hcls
  have heq : opEventClass op = .arrive := by
    cases h : opEventClass op <;> simp [h, EventInClass] at hcls ⊢
  cases op
  case mbarArrive b off tx' c' cl rel' sc' st =>
    simp only [eventTmpl, tmaTmpl, bind, Except.bind, pure, Except.pure] at hf
    cases rel' <;> cases sc'
    all_goals repeat' split at hf
    all_goals simp only [ofExec, widenMbarScope] at hf
    all_goals (try split_ifs at hf)
    all_goals (try simp only [Fires] at hf)
    all_goals rw [hf.1] at hk
    all_goals first
      | (cases hk; done)
      | (obtain ⟨-, -, -, h1, h2⟩ := Kind.arrive.inj hk
         subst h1 h2
         exact ⟨_, _, _, _, _, _, _, rfl, by simp_all⟩)
  case fence f => cases f <;> simp [opEventClass] at heq
  all_goals simp only [opEventClass] at heq
  all_goals (repeat' split at heq) <;> simp at heq

/-! ## 5. Resource & Alloc -/

/-- Whether an instruction is a paired Tensor Memory instruction. -/
def tmemOp : Op → Bool
  | .tcAlloc .. | .tcDealloc .. | .tcRelinquish .. => true
  | _ => false

/-- A paired Tensor Memory operation is fired by a paired Tensor Memory instruction. -/
theorem fires_resource_op {A : List Assumption} {L : Launch} {g : Nat} {t : TState} {op : Op}
    {pc : Nat} {e : Event} {o : Option TState} (hf : Fires pc (eventTmpl A L g t op) e o)
    {group : CtaGroup} {dst : Option Loc} {act : Tmem.Request}
    (hk : e.kind = .tc (.resource group dst act)) : tmemOp op = true := by
  have hcls := fires_eventClass hf
  rw [hk] at hcls
  have heq : opEventClass op = .tcAlloc ∨ opEventClass op = .tcResource := by
    cases h : opEventClass op <;> simp [h, EventInClass] at hcls ⊢
  cases op
  case tcAlloc => rfl
  case tcDealloc => rfl
  case tcRelinquish => rfl
  case fence f => cases f <;> simp [opEventClass] at heq
  all_goals simp only [opEventClass] at heq
  all_goals (repeat' split at heq) <;> simp at heq

/-- The template of a paired Tensor Memory instruction of group `group` before the allocation's
address store: undefined behaviour or the request. -/
def TmemTmpl (group : CtaGroup) : Tmpl → Prop
  | .ub _ => True
  | .tc (.resource grp _ _) _ => grp = group
  | _ => False

theorem ofExec_tmemTmpl {group : CtaGroup} {r : Exec Tmpl}
    (h : PTX.EventFrame.AllOk (TmemTmpl group) r) : TmemTmpl group (ofExec r) := by
  cases r with
  | error => trivial
  | ok m => exact h

/-- The allocation's template before its address store. -/
theorem tmemTmpl_alloc {A : List Assumption} {L : Launch} {g : Nat} {t : TState}
    {group : CtaGroup} {base : Nat} {off : Int} {nc : Opnd} (hs : t.sub = 0) :
    TmemTmpl group (eventTmpl A L g t (.tcAlloc group base off nc)) := by
  simp only [eventTmpl, tcTmpl, hs]
  apply ofExec_tmemTmpl
  repeat' first
    | (apply PTX.EventFrame.allOk_bind; intro _)
    | contradiction
    | split
    | exact rfl

/-- The deallocation's template. -/
theorem tmemTmpl_dealloc {A : List Assumption} {L : Launch} {g : Nat} {t : TState}
    {group : CtaGroup} {ta nc : Opnd} :
    TmemTmpl group (eventTmpl A L g t (.tcDealloc group ta nc)) := by
  simp only [eventTmpl, tcTmpl]
  apply ofExec_tmemTmpl
  repeat' first
    | (apply PTX.EventFrame.allOk_bind; intro _)
    | split
    | exact rfl

/-- The permit relinquishment's template. -/
theorem tmemTmpl_relinquish {A : List Assumption} {L : Launch} {g : Nat} {t : TState}
    {group : CtaGroup} : TmemTmpl group (eventTmpl A L g t (.tcRelinquish group)) := by
  simp only [eventTmpl, tcTmpl]
  apply ofExec_tmemTmpl
  repeat' first
    | (apply PTX.EventFrame.allOk_bind; intro _)
    | split
    | exact rfl

/-- An event of a paired Tensor Memory template is its undefined behaviour or its operation. -/
theorem fires_tmemTmpl {group : CtaGroup} {m : Tmpl} (hm : TmemTmpl group m) {pc : Nat}
    {e : Event} {o : Option TState} (hf : Fires pc m e o) :
    (∃ f, e = ⟨pc, .ub f⟩) ∨ ∃ dst act, e = ⟨pc, .tc (.resource group dst act)⟩ := by
  cases m <;> simp only [TmemTmpl] at hm
  · simp only [Fires] at hf
    exact .inl ⟨_, hf.1⟩
  · rename_i k u
    cases k <;> simp only at hm
    simp only [Fires] at hf
    subst hm
    exact .inr ⟨_, _, hf.1⟩

/-- The allocation's request is fired before its address store, with the column count its operand
holds. -/
theorem fires_tcAlloc_resource {A : List Assumption} {L : Launch} {g : Nat} {t : TState}
    {group : CtaGroup} {base : Nat} {off : Int} {nc : Opnd} {pc : Nat} {e : Event}
    {o : Option TState}
    (hf : Fires pc (eventTmpl A L g t (.tcAlloc group base off nc)) e o)
    {grp : CtaGroup} {dst : Option Loc} {act : Tmem.Request}
    (hk : e.kind = .tc (.resource grp dst act)) :
    t.sub = 0 ∧ grp = group ∧ ∃ n, readBits L g t 32 nc = .ok n ∧ act = .alloc n.toNat := by
  simp only [eventTmpl, tcTmpl] at hf
  obtain ⟨epc, ek⟩ := e
  simp only at hk
  subst hk
  cases hd : effAddr L g t .shared base off with
  | error f =>
    simp [ofExec, hd, bind, Except.bind, throw, throwThe, MonadExceptOf.throw, Fires] at hf
    split_ifs at hf <;> simp at hf
  | ok d =>
  cases hn : readBits L g t 32 nc with
  | error f =>
    simp [ofExec, hd, hn, bind, Except.bind, throw, throwThe, MonadExceptOf.throw, Fires] at hf
    split_ifs at hf <;> simp at hf
  | ok n =>
    simp only [hd, hn, bind, Except.bind, pure, Except.pure, throw, throwThe,
      MonadExceptOf.throw] at hf
    split_ifs at hf
    all_goals simp only [ofExec, Fires] at hf
    all_goals first
      | (simp at hf; done)
      | (obtain ⟨he, -⟩ := hf
         simp only [Event.mk.injEq, Kind.tc.injEq, TcKind.resource.injEq] at he
         obtain ⟨-, rfl, -, rfl⟩ := he
         exact ⟨‹t.sub = 0›, rfl, n, rfl, rfl⟩)

/-- The deallocation's operation names the column count its operand holds. -/
theorem fires_tcDealloc_resource {A : List Assumption} {L : Launch} {g : Nat} {t : TState}
    {group : CtaGroup} {ta nc : Opnd} {pc : Nat} {e : Event} {o : Option TState}
    (hf : Fires pc (eventTmpl A L g t (.tcDealloc group ta nc)) e o)
    {grp : CtaGroup} {dst : Option Loc} {act : Tmem.Request}
    (hk : e.kind = .tc (.resource grp dst act)) :
    grp = group ∧ dst = none ∧ ∃ n a, readBits L g t 32 nc = .ok n ∧ act = .dealloc a n.toNat := by
  simp only [eventTmpl, tcTmpl] at hf
  obtain ⟨epc, ek⟩ := e
  simp only at hk
  subst hk
  cases ha : readBits L g t 32 ta with
  | error f =>
    simp [ofExec, ha, bind, Except.bind, throw, throwThe, MonadExceptOf.throw, Fires] at hf
    split_ifs at hf <;> simp at hf
  | ok a =>
  cases hn : readBits L g t 32 nc with
  | error f =>
    simp [ofExec, ha, hn, bind, Except.bind, throw, throwThe, MonadExceptOf.throw, Fires] at hf
    split_ifs at hf <;> simp at hf
  | ok n =>
    simp only [ha, hn, bind, Except.bind, pure, Except.pure, throw, throwThe,
      MonadExceptOf.throw] at hf
    split_ifs at hf
    all_goals simp only [ofExec, Fires] at hf
    all_goals first
      | (simp at hf; done)
      | (simp only [Event.mk.injEq, Kind.tc.injEq, TcKind.resource.injEq] at hf
         obtain ⟨⟨-, rfl, rfl, rfl⟩, -⟩ := hf
         exact ⟨rfl, rfl, n, _, rfl, rfl⟩)

/-- The permit relinquishment's operation. -/
theorem fires_tcRelinquish_resource {A : List Assumption} {L : Launch} {g : Nat} {t : TState}
    {group : CtaGroup} {pc : Nat} {e : Event} {o : Option TState}
    (hf : Fires pc (eventTmpl A L g t (.tcRelinquish group)) e o)
    {grp : CtaGroup} {dst : Option Loc} {act : Tmem.Request}
    (hk : e.kind = .tc (.resource grp dst act)) :
    grp = group ∧ dst = none ∧ act = .relinquish := by
  simp only [eventTmpl, tcTmpl] at hf
  obtain ⟨epc, ek⟩ := e
  simp only at hk
  subst hk
  split_ifs at hf
  all_goals simp [ofExec, Fires, bind, Except.bind, pure, Except.pure, throw, throwThe,
    MonadExceptOf.throw] at hf
  exact hf.1.2

/-- After the allocation event lane 0 goes on to the address store; the other lanes continue at
the next instruction. -/
theorem fires_tcAlloc {A : List Assumption} {L : Launch} {g : Nat} {t u : TState}
    {group : CtaGroup} {base : Nat} {off : Int} {nc : Opnd} {pc : Nat} {e : Event}
    (hs : t.sub = 0)
    (hf : Fires pc (eventTmpl A L g t (.tcAlloc group base off nc)) e (some u)) :
    ∃ dst n, e = ⟨pc, .tc (.resource group (some dst) (.alloc n))⟩ ∧
      u = if laneOf L g = 0 then { t with sub := 1 } else next t := by
  simp only [eventTmpl, tcTmpl] at hf
  cases hd : effAddr L g t .shared base off with
  | error f =>
    simp [ofExec, hd, bind, Except.bind, throw, throwThe, MonadExceptOf.throw, Fires] at hf
    split_ifs at hf <;> simp at hf
  | ok dst =>
    cases hn : readBits L g t 32 nc with
    | error f =>
      simp [ofExec, hd, hn, bind, Except.bind, throw, throwThe, MonadExceptOf.throw, Fires] at hf
      split_ifs at hf <;> simp at hf
    | ok n =>
      simp [ofExec, hd, hn, hs, bind, Except.bind, pure, Except.pure, throw, throwThe,
        MonadExceptOf.throw] at hf
      split_ifs at hf <;> simp only [Fires] at hf
      all_goals first
        | (simp at hf; done)
        | (obtain ⟨rfl, hu⟩ := hf; exact ⟨dst, n.toNat, rfl, by simp_all⟩)

/-- The first allocation sub-step cannot fire a write. -/
theorem alloc_zero_notWrite {A : List Assumption} {L : Launch} {g pc : Nat} {t : TState}
    {group : CtaGroup} {base : Nat} {off : Int} {nc : Opnd} {e : Event}
    {o : Option TState} {a : Acc} {bs : List Byte} (hs : t.sub = 0)
    (hf : Fires pc (eventTmpl A L g t (.tcAlloc group base off nc)) e o)
    (hk : e.kind = .wr a bs) : False := by
  cases o with
  | some u =>
    obtain ⟨_, _, rfl, _⟩ := fires_tcAlloc hs hf
    cases hk
  | none =>
    simp only [eventTmpl, tcTmpl, hs, ↓reduceIte] at hf
    cases hd : effAddr L g t .shared base off <;>
      cases hn : readBits L g t 32 nc <;>
      simp [ofExec, hd, hn, bind, Except.bind, pure, Except.pure,
        throw, throwThe, MonadExceptOf.throw] at hf
    all_goals split_ifs at hf <;> simp only [Fires] at hf
    all_goals obtain ⟨rfl, _⟩ := hf; cases hk

/-- On lane 0 the second event stores the address, with its column open; the thread then
continues at the next instruction. -/
theorem fires_tcAlloc_write {A : List Assumption} {L : Launch} {g : Nat} {t u : TState}
    {group : CtaGroup} {base : Nat} {off : Int} {nc : Opnd} {pc : Nat} {e : Event}
    (hs : t.sub = 1)
    (hf : Fires pc (eventTmpl A L g t (.tcAlloc group base off nc)) e (some u)) :
    ∃ a bs, e = ⟨pc, .wr a bs⟩ ∧ u = { t with pc := t.pc + 1, sub := 0 } := by
  simp only [eventTmpl, tcTmpl] at hf
  cases hd : effAddr L g t .shared base off with
  | error f =>
    simp [ofExec, hd, bind, Except.bind, throw, throwThe, MonadExceptOf.throw, Fires] at hf
    split_ifs at hf <;> simp at hf
  | ok dst =>
    cases hn : readBits L g t 32 nc with
    | error f =>
      simp [ofExec, hd, hn, bind, Except.bind, throw, throwThe, MonadExceptOf.throw, Fires] at hf
      split_ifs at hf <;> simp at hf
    | ok n =>
      simp [ofExec, hd, hn, hs, bind, Except.bind, pure, Except.pure, throw, throwThe,
        MonadExceptOf.throw] at hf
      split_ifs at hf
      all_goals first
        | (simp [Fires] at hf; done)
        | (simp only [Fires] at hf
           obtain ⟨col, -, rfl, hu⟩ := hf
           exact ⟨_, _, rfl, Option.some.inj hu⟩)

/-- After its first sub-step the allocation's template is its address store or undefined
behaviour. -/
theorem eventTmpl_alloc_store {A : List Assumption} {L : Launch} {g : Nat} {t : TState}
    {group : CtaGroup} {base : Nat} {off : Int} {nc : Opnd} (hs : t.sub ≠ 0) :
    (∃ f, eventTmpl A L g t (.tcAlloc group base off nc) = .ub f) ∨
      ∃ dst u, eventTmpl A L g t (.tcAlloc group base off nc) = .tcAllocStore dst u := by
  simp only [eventTmpl, tcTmpl]
  cases effAddr L g t .shared base off with
  | error f =>
    left
    simp [ofExec, bind, Except.bind, throw, throwThe, MonadExceptOf.throw]
    split_ifs <;> simp
  | ok dst =>
    cases readBits L g t 32 nc with
    | error f =>
      left
      simp [ofExec, bind, Except.bind, throw, throwThe, MonadExceptOf.throw]
      split_ifs <;> simp
    | ok n =>
      simp [ofExec, hs, bind, Except.bind, pure, Except.pure, throw, throwThe,
        MonadExceptOf.throw]
      split_ifs <;> simp

/-! ## 6. Float Read & Half-Precision Conversions (`Cvt`) -/

theorem bitsAsFloat_bytes {fmt : FloatFmt} {v : Value} {x : ℝ} (h : bitsAsFloat fmt v = .ok x) :
    v.bytes = fmt.bytes := by
  by_cases hv : ∃ f, v = .nan f
  · obtain ⟨f, rfl⟩ := hv
    by_cases hf : f = fmt <;>
      simp [bitsAsFloat, classify, hf, FVal.finite, bind, Except.bind, pure, Except.pure] at h
  · push Not at hv
    rw [bitsAsFloat_eq hv] at h
    split at h
    · split_ifs at h with hb; exact hb
    · cases h

theorem readEReal_ofDatum_finite {f : FVal} {x : ℝ} (h : f.finite = .ok x) :
    Assumption.readEReal.ofDatum (.ok f) = some (.ok (x : EReal)) := by
  cases f with
  | zero neg => cases h; simp [Assumption.readEReal.ofDatum, pure, Except.pure]
  | fin q => cases h; simp [Assumption.readEReal.ofDatum, pure, Except.pure]
  | inf neg => cases h
  | nan n => cases h

theorem readEReal_of_classify {fmt : FloatFmt} {v : Value} {x : ℝ}
    (h : (classify fmt v).bind FVal.finite = .ok x) :
    Assumption.readEReal.ofDatum (classify fmt v) = some (.ok (x : EReal)) := by
  cases hc : classify fmt v with
  | error e => rw [hc] at h; cases h
  | ok f =>
    rw [hc] at h
    simp only [Except.bind] at h
    exact readEReal_ofDatum_finite h

/-- A value that reads as a number of format `fmt` is that number as an extended real. -/
theorem readEReal_of_valFloat {fmt : FloatFmt} {v : Value} {x : ℝ}
    (h : valFloat fmt v = .ok x) : Assumption.readEReal fmt v = some (.ok (x : EReal)) := by
  cases v with
  | float f y =>
    by_cases hf : f = fmt
    · subst hf
      simp [valFloat, pure, Except.pure] at h
      subst h
      simp [Assumption.readEReal, pure, Except.pure]
    · simp only [valFloat, hf, ↓reduceIte, bitsAsFloat, Assumption.readEReal] at h ⊢
      exact readEReal_of_classify h
  | nan f =>
    by_cases hf : f = fmt <;>
      simp [valFloat, bitsAsFloat, classify, hf, FVal.finite, bind, Except.bind, pure,
        Except.pure] at h
  | _ =>
    simp only [valFloat, bitsAsFloat] at h
    exact readEReal_of_classify h

theorem readERealOpnd_reg {t : TState} {fmt : FloatFmt} {r : Nat} {v : Value}
    (h : t.regs r = some v) :
    Assumption.readERealOpnd t fmt (.reg r) = Assumption.readEReal fmt v := by
  simp [Assumption.readERealOpnd, readReg, h, pure, Except.pure]

theorem valFloat_bytes {fmt : FloatFmt} {v : Value} {x : ℝ} (h : valFloat fmt v = .ok x) :
    v.bytes = fmt.bytes := by
  cases v with
  | float f y =>
    simp only [valFloat] at h
    split_ifs at h with hf
    · subst hf; rfl
    · exact bitsAsFloat_bytes h
  | _ => exact bitsAsFloat_bytes h

/-- The half-precision value a conversion makes of a value. -/
def half (v : Value) : Value := .float .f16 ((valFloat .f32 v).toOption.getD 0)

theorem readFloat_reg {t : TState} {r : Nat} {v : Value} (h : t.regs r = some v) :
    readFloat t .f32 (.reg r) = valFloat .f32 v := by
  cases v <;> simp [readFloat, readReg, h, valFloat, bind, Except.bind, pure, Except.pure]

theorem half_of {v : Value} {x : ℝ} (h : valFloat .f32 v = .ok x) : half v = .float .f16 x := by
  simp [half, h, Except.toOption]

section Cvt
variable {K : Kernel} {A : List Assumption} {L : Launch} {g : Nat}

/-- `cvt.rn.f16x2.f32 d, a, b`. -/
abbrev cvtPairInstr (d a b : Nat) : CvtInstr :=
  { dst := .packed (.float .f16) 2, src := .float .f32, rnd := some .rn, d := d,
    srcs := [.reg a, .reg b] }

/-- The pair the Core rule of `cvt.rn.f16x2.f32 d, a, b` writes for `va` and `vb`. -/
def coreCvtPair (va vb : Value) : Exec Value := do
  let xa ← classify .f32 va
  let xb ← classify .f32 vb
  let hi ← cvtNum (cvtPairInstr 0 0 0) .f16 FloatFmt.f16.layout .rn false 1 xa
  let lo ← cvtNum (cvtPairInstr 0 0 0) .f16 FloatFmt.f16.layout .rn false 1 xb
  pure (.pair (lo.toValue .f16) (hi.toValue .f16))

theorem execLocal_cvtPair {t : TState} {d a b : Nat} {va vb : Value} (ha : t.regs a = some va)
    (hb : t.regs b = some vb) :
    execLocal L g t (.cvt (cvtPairInstr d a b)) =
      (coreCvtPair va vb).map fun v => PTX.next (setReg t d v) := by
  have hr : (Op.cvt (cvtPairInstr d a b)).rule = some .threadCvt := by
    simp [Op.rule, CvtInstr.rule, CvtInstr.exact]
  have hc : cvtNum (cvtPairInstr d a b) = cvtNum (cvtPairInstr 0 0 0) := rfl
  simp only [execLocal, hr]
  simp [execCvt, readCvtFloat, readReg, ha, hb, cvtScales, FType.layout?, FType.fmt?, cvtPack,
    CvtRnd.mode?, hc, coreCvtPair]
  generalize classify .f32 va = ca
  generalize classify .f32 vb = cb
  rcases ca with _ | xa
  · rfl
  rcases cb with _ | xb
  · rfl
  simp only [bind, Except.bind, Except.map, Functor.map]
  generalize cvtNum (cvtPairInstr 0 0 0) .f16 FloatFmt.f16.layout .rn false 1 xa = ya
  generalize cvtNum (cvtPairInstr 0 0 0) .f16 FloatFmt.f16.layout .rn false 1 xb = yb
  rcases ya with _ | ya <;> rcases yb with _ | yb <;> rfl

/-- What `cvt.rn.f16x2.f32 d, a, b` writes under an ideal-real assumption for the form. -/
def cvtPairE (va vb : Value) : Exec Value :=
  match Assumption.readEReal .f32 va with
  | some (.error e) => .error e
  | some (.ok x) => match Assumption.readEReal .f32 vb with
    | some (.error e) => .error e
    | some (.ok y) => .ok (.pair (Assumption.erealValue .f16 y) (Assumption.erealValue .f16 x))
    | none => coreCvtPair va vb
  | none => coreCvtPair va vb

/-- The pair a conversion writes (`b32 0` where it faults). -/
def cvtPairV (va vb : Value) : Value :=
  match cvtPairE va vb with
  | .ok v => v
  | .error _ => .bits 32 0

theorem cvtPairV_of_ok {va vb v : Value} (h : cvtPairE va vb = .ok v) : cvtPairV va vb = v := by
  simp [cvtPairV, h]

theorem exec_cvtPair (hA : Assumption.IdealFor A .cvtRnF16x2F32)
    (hD : Assumption.DeclineCore A .cvtRnF16x2F32) {t : TState} {d a b : Nat} {va vb : Value}
    (ha : t.regs a = some va) (hb : t.regs b = some vb) :
    execLocalA A L g t (.cvt (cvtPairInstr d a b)) =
      (cvtPairE va vb).map fun v => PTX.next (setReg t d v) := by
  have hf : Assumption.FloatForm.ofOp (.cvt (cvtPairInstr d a b)) = some .cvtRnF16x2F32 := by
    simp [Assumption.FloatForm.ofOp, CvtInstr.widenF16?, CvtInstr.packF16?, CvtInstr.plain]
  have hra := readERealOpnd_reg (fmt := .f32) ha
  have hrb := readERealOpnd_reg (fmt := .f32) hb
  have hI : Assumption.execIdealFloat L g t (.cvt (cvtPairInstr d a b)) =
      Assumption.bindRead (Assumption.readEReal .f32 va) fun x =>
        Assumption.bindRead (Assumption.readEReal .f32 vb) fun y =>
          some (pure (PTX.next (setReg t d
            (.pair (Assumption.erealValue .f16 y) (Assumption.erealValue .f16 x))))) := by
    simp [Assumption.execIdealFloat, CvtInstr.widenF16?, CvtInstr.packF16?, CvtInstr.plain, hra,
      hrb]
  unfold cvtPairE
  rcases hx : Assumption.readEReal .f32 va with _ | (e | x)
  · rw [hD L g t _ hf (by rw [hI, hx]; rfl), execLocal_cvtPair ha hb]
  · rw [hA L g t _ hf _ (by rw [hI, hx]; rfl)]; rfl
  · rcases hy : Assumption.readEReal .f32 vb with _ | (e | y)
    · rw [hD L g t _ hf (by rw [hI, hx, hy]; rfl), execLocal_cvtPair ha hb]
    · rw [hA L g t _ hf _ (by rw [hI, hx, hy]; rfl)]; rfl
    · rw [hA L g t _ hf _ (by rw [hI, hx, hy]; rfl)]; rfl

theorem cvtPairE_of_valFloat {va vb : Value} {x y : ℝ} (hx : valFloat .f32 va = .ok x)
    (hy : valFloat .f32 vb = .ok y) :
    cvtPairE va vb = .ok (.pair (.float .f16 y) (.float .f16 x)) := by
  have hv : ∀ z : ℝ, Assumption.erealValue .f16 (z : EReal) = .float .f16 z := fun z => by
    unfold Assumption.erealValue
    rw [ite_eq_right (EReal.coe_ne_top z), ite_eq_right (EReal.coe_ne_bot z)]
    rfl
  simp only [cvtPairE, readEReal_of_valFloat hx, readEReal_of_valFloat hy, hv]

theorem cvtPairV_of_valFloat {va vb : Value} {x y : ℝ} (hx : valFloat .f32 va = .ok x)
    (hy : valFloat .f32 vb = .ok y) : cvtPairV va vb = .pair (half vb) (half va) := by
  rw [cvtPairV_of_ok (cvtPairE_of_valFloat hx hy), half_of hx, half_of hy]

theorem toValue_f16_bytes (x : FVal) : (x.toValue .f16).bytes = 2 := by
  rcases x with neg | q | neg | p
  · cases neg <;> rfl
  · rfl
  · rfl
  · cases p <;> rfl

theorem erealValue_f16_bytes (x : EReal) : (Assumption.erealValue .f16 x).bytes = 2 := by
  unfold Assumption.erealValue
  split_ifs <;> rfl

theorem pair_f16_bytes (x y : FVal) :
    (Value.pair (x.toValue .f16) (y.toValue .f16)).bytes = 4 := by
  show (x.toValue .f16).bytes + (y.toValue .f16).bytes = 4
  rw [toValue_f16_bytes, toValue_f16_bytes]

/-- A converted pair has four bytes. -/
theorem cvtPairV_bytes (va vb : Value) : (cvtPairV va vb).bytes = 4 := by
  have hc : ∀ w, coreCvtPair va vb = .ok w → w.bytes = 4 := by
    intro w hw
    simp only [coreCvtPair, bind, Except.bind, pure, Except.pure] at hw
    repeat' split at hw
    all_goals first | (cases hw; exact pair_f16_bytes _ _) | cases hw
  unfold cvtPairV
  split
  · rename_i v h
    unfold cvtPairE at h
    repeat' split at h
    all_goals first
      | exact hc v h
      | (cases h
         show (Assumption.erealValue .f16 _).bytes + (Assumption.erealValue .f16 _).bytes = 4
         rw [erealValue_f16_bytes, erealValue_f16_bytes])
      | cases h
  · rfl

theorem out_cvtPair (hA : Assumption.IdealFor A .cvtRnF16x2F32)
    (hD : Assumption.DeclineCore A .cvtRnF16x2F32) {t : TState} {c : Nat × Nat × Nat}
    {va vb : Value}
    (hc : K.code[t.pc]? = some ⟨none, .cvt (cvtPairInstr c.1 c.2.1 c.2.2)⟩)
    (hf : t.fault = none) (ha : t.regs c.2.1 = some va) (hb : t.regs c.2.2 = some vb) :
    out K A L g t = match cvtPairE va vb with
      | .ok v => .tau (PTX.next (setReg t c.1 v))
      | .error f => .ev (.ub f) := by
  simp only [out, hf, hc, guardHolds, pure, Except.pure, Op.isLocal,
    exec_cvtPair (L := L) (g := g) hA hD ha hb]
  cases cvtPairE va vb <;> rfl

/-- The code holds the conversions `cs` from `pc` on. -/
def CvtCode (K : Kernel) : Nat → List (Nat × Nat × Nat) → Prop
  | _, [] => True
  | pc, c :: cs => K.code[pc]? = some ⟨none, .cvt (cvtPairInstr c.1 c.2.1 c.2.2)⟩ ∧
      CvtCode K (pc + 1) cs

/-- No conversion writes a register a later one reads or writes. -/
def CvtFresh : List (Nat × Nat × Nat) → Prop
  | [] => True
  | c :: cs => (∀ c' ∈ cs, c.1 ≠ c'.2.1 ∧ c.1 ≠ c'.2.2 ∧ c.1 ≠ c'.1) ∧ CvtFresh cs

instance decCvtFresh : (cs : List (Nat × Nat × Nat)) → Decidable (CvtFresh cs)
  | [] => isTrue trivial
  | c :: cs =>
    have := decCvtFresh cs
    inferInstanceAs (Decidable ((∀ c' ∈ cs, c.1 ≠ c'.2.1 ∧ c.1 ≠ c'.2.2 ∧ c.1 ≠ c'.1) ∧
      CvtFresh cs))

/-- A run of conversions that all have an outcome writes each destination with its pair and keeps
every other register. -/
theorem cvt_chain (hA : Assumption.IdealFor A .cvtRnF16x2F32)
    (hD : Assumption.DeclineCore A .cvtRnF16x2F32) :
    ∀ (cs : List (Nat × Nat × Nat)) (t : TState), CvtCode K t.pc cs → CvtFresh cs →
      t.fault = none → t.sub = 0 → t.acc = [] →
      (∀ c ∈ cs, ∃ va vb, t.regs c.2.1 = some va ∧ t.regs c.2.2 = some vb ∧
        ∃ v, cvtPairE va vb = .ok v) →
      ∃ t', Core.run K A L g cs.length t = some t' ∧ t'.pc = t.pc + cs.length ∧ t'.sub = 0 ∧
        t'.acc = [] ∧ t'.fault = none ∧
        (∀ c ∈ cs, ∀ va vb, t.regs c.2.1 = some va → t.regs c.2.2 = some vb →
          t'.regs c.1 = some (cvtPairV va vb)) ∧
        ∀ r, r ∉ cs.map (·.1) → t'.regs r = t.regs r
  | [], t, _, _, hf, hs, ha, _ => ⟨t, rfl, rfl, hs, ha, hf, by simp, fun _ _ => rfl⟩
  | c :: cs, t, ⟨hc, hcs⟩, ⟨hfr, hfs⟩, hf, hs, ha, hok => by
    obtain ⟨va, vb, hva, hvb, v, hv⟩ := hok c (by simp)
    have hout := out_cvtPair (K := K) (L := L) (g := g) hA hD hc hf hva hvb
    rw [hv] at hout
    set t1 := PTX.next (setReg t c.1 v) with ht1
    have hreg : ∀ r, r ≠ c.1 → t1.regs r = t.regs r := fun r hr => by
      simp [ht1, PTX.next, setReg, Function.update_of_ne hr]
    obtain ⟨t', hr, hpc, hs', ha', hf', hd, ho⟩ := cvt_chain hA hD cs t1
      (by simpa [ht1, PTX.next, setReg] using hcs) hfs
      (by simp [ht1, PTX.next, setReg, hf]) (by simp [ht1, PTX.next, setReg, hs])
      (by simp [ht1, PTX.next, setReg, ha])
      (fun c' hc' => by
        obtain ⟨va', vb', hva', hvb', hok'⟩ := hok c' (by simp [hc'])
        obtain ⟨h1, h2, -⟩ := hfr c' hc'
        exact ⟨va', vb', by rw [hreg _ (Ne.symm h1)]; exact hva',
          by rw [hreg _ (Ne.symm h2)]; exact hvb', hok'⟩)
    refine ⟨t', ?_, by rw [hpc]; simp [ht1, PTX.next, setReg]; omega, hs', ha', hf', ?_, ?_⟩
    · simp only [List.length_cons, Core.run, Core.tauStep, hout, Option.bind_some]
      exact hr
    · intro c' hc' va' vb' ha' hb'
      rcases List.mem_cons.mp hc' with rfl | hc'
      · have hnot : c'.1 ∉ cs.map (·.1) := by
          intro hm
          obtain ⟨c'', hc'', he⟩ := List.mem_map.mp hm
          exact (hfr c'' hc'').2.2 he.symm
        rw [hva] at ha'; rw [hvb] at hb'; cases ha'; cases hb'
        rw [ho _ hnot]
        simp [ht1, PTX.next, setReg, cvtPairV_of_ok hv]
      · obtain ⟨h1, h2, -⟩ := hfr c' hc'
        exact hd c' hc' va' vb' (by rw [hreg _ (Ne.symm h1)]; exact ha')
          (by rw [hreg _ (Ne.symm h2)]; exact hb')
    · intro r hr
      simp only [List.map_cons, List.mem_cons, not_or] at hr
      rw [ho r hr.2, hreg r hr.1]

/-- A run of conversions one of which faults kills the thread. -/
theorem cvt_chain_dead (hA : Assumption.IdealFor A .cvtRnF16x2F32)
    (hD : Assumption.DeclineCore A .cvtRnF16x2F32) :
    ∀ (cs : List (Nat × Nat × Nat)) (t : TState), CvtCode K t.pc cs → CvtFresh cs →
      t.fault = none →
      (∀ c ∈ cs, (∃ va, t.regs c.2.1 = some va) ∧ ∃ vb, t.regs c.2.2 = some vb) →
      (∃ c ∈ cs, ∀ va vb, t.regs c.2.1 = some va → t.regs c.2.2 = some vb →
        ∃ f, cvtPairE va vb = .error f) →
      Core.Machine.Dead (K := K) (A := A) (L := L) (g := g) t
  | [], _, _, _, _, _, ⟨_, hc, _⟩ => by simp at hc
  | c :: cs, t, ⟨hc, hcs⟩, ⟨hfr, hfs⟩, hf, hval, hbad => by
    obtain ⟨⟨va, hva⟩, ⟨vb, hvb⟩⟩ := hval c (by simp)
    have hout := out_cvtPair (K := K) (L := L) (g := g) hA hD hc hf hva hvb
    rcases hv : cvtPairE va vb with f | v
    · rw [hv] at hout
      exact Core.Machine.dead_of_ub hout
    · rw [hv] at hout
      have hreg : ∀ r, r ≠ c.1 → (PTX.next (setReg t c.1 v)).regs r = t.regs r := fun r hr => by
        simp [PTX.next, setReg, Function.update_of_ne hr]
      refine Core.Machine.dead_of_tau hout (cvt_chain_dead hA hD cs _
        (by simpa [PTX.next, setReg] using hcs) hfs (by simp [PTX.next, setReg, hf])
        (fun c' hc' => ?_) ?_)
      · obtain ⟨h1, h2, -⟩ := hfr c' hc'
        obtain ⟨⟨va', h1'⟩, ⟨vb', h2'⟩⟩ := hval c' (by simp [hc'])
        exact ⟨⟨va', by rw [hreg _ (Ne.symm h1)]; exact h1'⟩,
          ⟨vb', by rw [hreg _ (Ne.symm h2)]; exact h2'⟩⟩
      · obtain ⟨c', hc', hb⟩ := hbad
        rcases List.mem_cons.mp hc' with rfl | hc'
        · obtain ⟨f, hf'⟩ := hb va vb hva hvb; rw [hv] at hf'; cases hf'
        · obtain ⟨h1, h2, -⟩ := hfr c' hc'
          exact ⟨c', hc', fun va' vb' ha' hb' =>
            hb va' vb' (by rwa [hreg _ (Ne.symm h1)] at ha')
              (by rwa [hreg _ (Ne.symm h2)] at hb')⟩

end Cvt

/-! ## 7. WriteSpace, Store, StoreValid & Region -/

/-- The space an instruction writes, if it writes. -/
def storeSpace : Op → Option Space
  | .mem a => match a.kind with
    | .load => none
    | _ => a.locSpace?
  | .matrix m => match m.op with
    | .move mv => if mv.store then some .shared else none
    | _ => none
  | .tcAlloc .. => some .shared
  | _ => none

/-- Whether an instruction may fire a write event. -/
def writeOp : Op → Bool
  | .mem a => match a.kind with
    | .load => false
    | _ => true
  | .matrix m => match m.op with
    | .move mv => mv.store
    | _ => false
  | .tcAlloc .. => true
  | _ => false

theorem atomTmpl_noWrite {A : List Assumption} {L : Launch} {g : Nat} {t : TState}
    {a : MemAccess} {acc : Acc} {bs : List Byte} {u : TState} :
    atomTmpl A L g t a ≠ .write acc bs u := by
  unfold atomTmpl
  dsimp only
  repeat' first | split | (intro h; cases h)

theorem matrixRowLoc_spec {L : Launch} {g : Nat} {t : TState} {i : MatrixInstr} {loc : Loc}
    (h : matrixRowLoc L g t i = .ok loc) :
    loc.space = .shared ∧ loc.cta = g / L.block ∧ loc.addr % 16 = 0 := by
  unfold matrixRowLoc at h
  simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at h
  repeat' (first | split at h | (cases h; done))
  all_goals (simp only [Except.ok.injEq] at h; subst h; simp_all)

theorem matrixMoveTmpl_write_spec {L : Launch} {g : Nat} {t : TState} {i : MatrixInstr}
    {m : MatrixMove} {a : Acc} {bs : List Byte} {u : TState}
    (h : matrixMoveTmpl L g t i m = .write a bs u) :
    a.loc.space = .shared ∧ a.loc.cta = g / L.block ∧ a.size = 16 ∧ a.release = false := by
  unfold matrixMoveTmpl at h
  dsimp only at h
  split at h
  · split at h
    · split at h <;> cases h
    · split at h
      · cases h
      · rename_i loc hl
        simp only [Tmpl.write.injEq] at h
        obtain ⟨rfl, -, -⟩ := h
        obtain ⟨h1, h2, -⟩ := matrixRowLoc_spec hl
        exact ⟨h1, h2, rfl, rfl⟩
  · split at h
    · split at h <;> cases h
    · cases h

theorem matrixTmpl_write_spec {L : Launch} {g : Nat} {t : TState} {i : MatrixInstr}
    {a : Acc} {bs : List Byte} {u : TState} (h : matrixTmpl L g t i = .write a bs u) :
    a.loc.space = .shared ∧ a.loc.cta = g / L.block ∧ a.size = 16 ∧ a.release = false := by
  unfold matrixTmpl at h
  split at h
  · split at h
    · exact matrixMoveTmpl_write_spec h
    all_goals (first | (split at h <;> cases h) | cases h)
  · cases h

/-- A `.shared::cta` effective address is in the thread's own CTA shared memory. -/
theorem sharedEffAddr_local {L : Launch} {g : Nat} {t : TState} {base : Nat} {off : Int}
    {loc : Loc} (h : sharedEffAddr L g t false base off = .ok loc) :
    loc.space = .shared ∧ loc.cta = g / L.block := by
  unfold sharedEffAddr at h
  simp only [bind, Except.bind, pure, Except.pure] at h
  cases hr : readReg t base with
  | error f => simp [hr] at h
  | ok v =>
    simp only [hr] at h
    cases v with
    | ptr w gen sp o =>
      cases sp with
      | shared issuer cta =>
        cases h' : readSharedAddress L g t w false false (.reg base) with
        | error f => simp [h'] at h
        | ok loc' =>
          have hbad' : readSharedAddress L g t w false false (.reg base) ≠ .ok loc' := by
            intro h''
            unfold readSharedAddress at h''
            have hv' : readValue L g t w (.reg base) =
                .ok (.ptr w gen (.shared issuer cta) o) := hr
            simp only [bind, Except.bind, hv', Bool.false_eq_true, or_self, ite_false] at h''
            split_ifs at h''
          exact (hbad' h').elim
      | _ =>
        simp only at h
        split at h
        · cases h
        · cases h; exact ⟨rfl, rfl⟩
    | _ =>
      simp only at h
      split at h
      · cases h
      · cases h; exact ⟨rfl, rfl⟩

/-- A local mbarrier location is in the thread's own CTA shared memory. -/
theorem mbarLoc_local {L : Launch} {g : Nat} {t : TState} {base : Nat} {off : Int} {m : Loc}
    (h : mbarLoc L g t base off = .ok m) : m.space = .shared ∧ m.cta = g / L.block := by
  unfold mbarLoc effAddr at h
  simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at h
  cases hs : sharedEffAddr L g t false base off with
  | error f => simp [hs] at h
  | ok loc =>
    simp only [hs] at h
    split_ifs at h
    cases h
    exact sharedEffAddr_local hs

/-- An effective address is in the space it is computed for. -/
theorem effAddr_space {L : Launch} {g : Nat} {t : TState} {sp : Space} {base : Nat} {off : Int}
    {loc : Loc} (h : effAddr L g t sp base off = .ok loc) : loc.space = sp := by
  cases sp with
  | global =>
    simp only [effAddr, bind, Except.bind, pure, Except.pure] at h
    split at h
    · cases h
    · cases h; rfl
  | shared => exact (sharedEffAddr_local h).1
  | «local» | const => cases h

theorem accessLoc_local {L : Launch} {g : Nat} {t : TState} {a : MemAccess} {sp : Space}
    {loc : Loc} (hs : a.locSpace? = some sp) (h : accessLoc L g t a = .ok loc) :
    loc.space = sp ∧ (sp = .shared → loc.cta = g / L.block) := by
  unfold accessLoc at h
  unfold MemAccess.locSpace? at hs
  split at hs
  · split at hs
    · rename_i hsp hb
      simp only [hsp, hb] at h
      simp only [Option.some.injEq] at hs
      subst hs
      exact ⟨effAddr_space h, fun hc => by cases hc⟩
    · rename_i hsp hb
      simp only [hsp, hb] at h
      simp only [Option.some.injEq] at hs
      subst hs
      simp only [bind, Except.bind, pure, Except.pure, throw, throwThe,
        MonadExceptOf.throw] at h
      repeat' (first | split at h | (cases h; done))
      all_goals first
        | (have hl := sharedEffAddr_local h; exact ⟨hl.1, fun _ => hl.2⟩)
        | (simp only [Except.ok.injEq] at h; subst h; exact ⟨rfl, fun _ => rfl⟩)
    · cases hs
  · cases hs

theorem semAcc_loc (a : MemAccess) (acc : Acc) : (a.semAcc acc).loc = acc.loc := by
  cases h : a.sem <;> simp [MemAccess.semAcc, h]

theorem elemAcc_local {loc : Loc} {n c j : Nat} {acc : Acc} (h : elemAcc loc n c j = .ok acc) :
    acc.loc.space = loc.space ∧ acc.loc.cta = loc.cta := by
  unfold elemAcc at h
  split at h
  · cases h
  · cases h; exact ⟨rfl, rfl⟩

theorem accessAcc_local {L : Launch} {g : Nat} {t : TState} {a : MemAccess} {sp : Space}
    {acc : Acc} (hs : a.locSpace? = some sp) (h : accessAcc L g t a = .ok acc) :
    acc.loc.space = sp ∧ (sp = .shared → acc.loc.cta = g / L.block) := by
  have hmap : ∀ {α : Type} {f : α → Acc} {x : Exec α} {r : Acc}, f <$> x = .ok r →
      ∃ y, x = .ok y ∧ f y = r := by
    intro α f x r hx
    cases x with
    | error e => simp at hx
    | ok y => exact ⟨y, rfl, by simpa using hx⟩
  unfold accessAcc at h
  simp only [bind, Except.bind] at h
  cases hl : accessLoc L g t a with
  | error f => simp only [hl, reduceCtorEq] at h
  | ok loc =>
    simp only [hl] at h
    repeat' (first | split at h | contradiction)
    obtain ⟨acc0, h0, he⟩ := hmap h
    obtain ⟨h1, h2⟩ := elemAcc_local h0
    obtain ⟨h3, h4⟩ := accessLoc_local hs hl
    subst he
    simp only [semAcc_loc]
    exact ⟨by rw [h1]; exact h3, fun hs' => by rw [h2]; exact h4 hs'⟩

theorem storeTmpl_space {L : Launch} {g : Nat} {t : TState} {sp : Space} {w : Nat}
    {base : Nat} {off : Int} {srcs : List Opnd} {a : Acc} {bs : List Byte} {u : TState}
    (h : storeTmpl L g t sp w base off srcs = .write a bs u) : a.loc.space = sp := by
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
        exact effAddr_space hloc

theorem fires_write_tmpl {pc : Nat} {m : Tmpl} {epc : Nat} {a : Acc} {bs : List Byte}
    {o : Option TState} (hf : Fires pc m ⟨epc, .wr a bs⟩ o) :
    (∃ u, m = .write a bs u) ∨ ∃ u, m = .tcAllocStore a.loc u ∧ a = { loc := a.loc, size := 4 } :=
      by
  cases m <;> simp only [Fires] at hf
  case write => exact .inl ⟨_, by aesop⟩
  case tcAllocStore dst u =>
    obtain ⟨col, -, he, -⟩ := hf
    simp only [Event.mk.injEq, Kind.wr.injEq] at he
    obtain ⟨-, rfl, -⟩ := he
    exact .inr ⟨u, rfl, rfl⟩
  all_goals aesop

theorem fires_read_tmpl {pc : Nat} {m : Tmpl} {epc : Nat} {a : Acc} {bs : List (Option Byte)}
    {o : Option TState} (hf : Fires pc m ⟨epc, .rd a bs⟩ o) : ∃ k, m = .read a k := by
  cases m <;> simp only [Fires] at hf <;> aesop

/-- A write event is fired by an instruction with `writeOp op = true`. -/
theorem fires_write_op {A : List Assumption} {L : Launch} {g : Nat} {t : TState} {op : Op}
    {pc : Nat} {e : Event} {o : Option TState} (hf : Fires pc (eventTmpl A L g t op) e o)
    {a : Acc} {bs : List Byte} (hk : e.kind = .wr a bs) : writeOp op = true := by
  have hcls := fires_eventClass hf
  rw [hk] at hcls
  have heq : opEventClass op = .store ∨ opEventClass op = .matrix ∨ opEventClass op = .tcAlloc := by
    cases h : opEventClass op <;> simp [h, EventInClass] at hcls ⊢
  cases op
  case mem ma =>
    cases hk' : ma.kind <;> simp [opEventClass, hk', writeOp] at heq ⊢
  case matrix m =>
    obtain ⟨epc, ek⟩ := e; simp only at hk; subst hk
    rcases fires_write_tmpl hf with ⟨u, hm⟩ | ⟨u, hm, -⟩
    · simp only [eventTmpl, matrixTmpl] at hm
      split at hm
      · split at hm
        · rename_i mv hmv
          unfold matrixMoveTmpl at hm
          dsimp only at hm
          split at hm
          · split at hm
            · split at hm <;> cases hm
            · split at hm
              · cases hm
              · simp_all [writeOp]
          · split at hm
            · split at hm <;> cases hm
            · cases hm
        all_goals (try split at hm) <;> cases hm
      · cases hm
    · simp only [eventTmpl, matrixTmpl, matrixMoveTmpl] at hm
      repeat' (first | split at hm | cases hm)
  case tcAlloc => rfl
  case fence f => cases f <;> simp [opEventClass] at heq
  all_goals simp only [opEventClass] at heq
  all_goals (repeat' split at heq) <;> simp at heq

/-- A write is in its store's space, unless the store is a dynamic access. -/
theorem fires_write_space {A : List Assumption} {L : Launch} {g : Nat} {t : TState} {op : Op}
    {pc : Nat} {e : Event} {o : Option TState} (hf : Fires pc (eventTmpl A L g t op) e o)
    {a : Acc} {bs : List Byte} (hk : e.kind = .wr a bs) :
    storeSpace op = some a.loc.space ∨ dynamicAccess op = true := by
  by_cases hd : dynamicAccess op = true
  · exact .inr hd
  left
  have hop := fires_write_op hf hk
  obtain ⟨epc, ek⟩ := e; simp only at hk; subst hk
  rcases fires_write_tmpl hf with ⟨u, hm⟩ | ⟨u, hm, -⟩
  swap
  · cases op
    case mem m =>
      have h := memTmpl_isMem (A := A) (L := L) (g := g) (t := t) (a := m)
      simp only [eventTmpl] at hm; rw [hm] at h; exact h.elim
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
      simp only [storeSpace]
      rw [← hloc, effAddr_space (by assumption)]
  cases op <;> simp only [writeOp, Bool.false_eq_true] at hop
  case mem m =>
    simp only [eventTmpl, memTmpl] at hm
    split at hm
    · rename_i sp base _ _ hs _
      split at hm
      · have hk : m.kind = .load := by assumption
        rw [hk] at hop; cases hop
      · have hk : m.kind = .load := by assumption
        rw [hk] at hop; cases hop
      · have hk : m.kind = .store := by assumption
        simp only [releaseStoreTmpl] at hm
        split at hm
        · rename_i a0 bs0 t0 h0
          simp only [Tmpl.write.injEq] at hm
          obtain ⟨rfl, -, -⟩ := hm
          simp only [storeSpace, hk, storeTmpl_space h0]; assumption
        · rename_i hne; exact absurd hm (hne a bs u)
      · have hk : m.kind = .store := by assumption
        simp only [storeSpace, hk, storeTmpl_space hm]; assumption
      · cases hk : m.kind
        case store =>
          simp only [accessTmpl, hk] at hm
          split at hm
          · cases hm
          · rename_i acc hacc
            repeat' (first | split at hm | (cases hm; done))
            simp only [Tmpl.write.injEq] at hm
            obtain ⟨rfl, -, -⟩ := hm
            obtain ⟨h1, -⟩ := accessAcc_local hs hacc
            simp only [storeSpace, hk, hs, h1]
        case load =>
          simp only [accessTmpl, hk] at hm
          repeat' (first | split at hm | cases hm)
        all_goals (simp [MemAccess.locSpace?, hk] at hs)
    · exact absurd hm atomTmpl_noWrite
    · split at hm
      · exact absurd (dynamicAccess_of' (by assumption) (by assumption)) hd
      · cases hm
  case matrix m =>
    have hsp := matrixTmpl_write_spec hm
    cases hmv : m.op
    case move mv =>
      simp only [hmv] at hop
      have hstore : mv.store = true := by simpa using hop
      simp only [storeSpace, hmv, hstore, ite_true, hsp.1]
    all_goals (simp only [hmv] at hop; cases hop)
  case tcAlloc group base off nc =>
    simp only [eventTmpl, tcTmpl, bind, Except.bind, pure, Except.pure, throw, throwThe,
      MonadExceptOf.throw] at hm
    repeat' (first | split at hm | simp [ofExec] at hm)

/-- A write of element `t.sub` of a 32-bit shared vector store from address `a`. -/
theorem fires_stv32 {A : List Assumption} {L : Launch} {g : Nat} {t : TState} {base : Nat}
    {a : Nat} {srcs : List Opnd} {pc : Nat} {e : Event} {o : Option TState} {ik : IType}
    (hr : t.regs base = some (b32 a)) (ha : a < 2 ^ 32)
    (hn : srcs.length = 1 ∨ srcs.length = 2 ∨ srcs.length = 4)
    (hf : Fires pc (eventTmpl A L g t (.mem
      { kind := .store, space := some (.shared .cta), sem := .weak, elem := .int ik 32,
        vec := srcs.length, addr := ⟨.reg base 32, 0⟩, srcs := srcs })) e o) :
    ∀ acc bs, e.kind = .wr acc bs →
      acc.loc = ⟨.shared, g / L.block, a + 4 * t.sub⟩ ∧ acc.size = 4 := by
  intro acc bs hk
  have hrule : MemAccess.rule { kind := .store, space := some (.shared .cta), sem := .weak,
                                elem := .int ik 32, vec := srcs.length,
                                addr := ⟨.reg base 32, 0⟩, srcs := srcs } =
      some .threadAccess := by
    rcases hn with h | h | h <;> cases ik <;> simp [MemAccess.rule, memTypeOk, DType.width, h]
  rw [eventTmpl, memTmpl_store (sp := .shared) (base := base) (w := 32) hrule rfl rfl rfl
    (by simp)] at hf
  simp only [DType.width, storeTmpl, effAddr_b32 hr ha, bind, Except.bind] at hf
  cases hea : elemAcc ⟨.shared, g / L.block, a⟩ (32 / 8) srcs.length t.sub with
  | error f => simp only [hea, Fires] at hf; rw [hf.1] at hk; cases hk
  | ok a' =>
    simp only [hea] at hf
    rcases hs : srcs[t.sub]? with _ | op <;> simp only [hs] at hf
    · simp only [Fires] at hf; rw [hf.1] at hk; cases hk
    rcases hv : readValue L g t 32 op with f | v <;> simp only [hv] at hf
    · simp only [Fires] at hf; rw [hf.1] at hk; cases hk
    rcases hsv : storeValue 32 v with f | v' <;> simp only [hsv] at hf
    · simp only [Fires] at hf; rw [hf.1] at hk; cases hk
    simp only [Fires] at hf; rw [hf.1] at hk; cases hk
    unfold elemAcc at hea
    split_ifs at hea
    all_goals simp only [pure, Except.pure, Except.ok.injEq] at hea
    all_goals subst hea
    all_goals exact ⟨by simp [Loc.at], rfl⟩

/-- A stored value has the store's size in bytes. -/
theorem storeValue_toBytes_length {w : Nat} {v v' : Value} (h : storeValue w v = .ok v') :
    v'.toBytes.length = w / 8 := by
  unfold storeValue at h
  split at h
  · rename_i hb
    simp only [pure, Except.pure, Except.ok.injEq] at h
    subst h; simp [Value.toBytes, hb]
  · split at h
    · split at h
      · simp only [pure, Except.pure, Except.ok.injEq] at h
        subst h; simp [Value.toBytes, Value.bytes]
      · cases h
    · cases h

/-- A write of element `t.sub` of a 32-bit shared vector store has four bytes. -/
theorem fires_stv32_len {A : List Assumption} {L : Launch} {g : Nat} {t : TState} {base : Nat}
    {a : Nat} {srcs : List Opnd} {pc : Nat} {e : Event} {o : Option TState} {ik : IType}
    (hr : t.regs base = some (b32 a)) (ha : a < 2 ^ 32)
    (hn : srcs.length = 1 ∨ srcs.length = 2 ∨ srcs.length = 4)
    (hf : Fires pc (eventTmpl A L g t (.mem
      { kind := .store, space := some (.shared .cta), sem := .weak, elem := .int ik 32,
        vec := srcs.length, addr := ⟨.reg base 32, 0⟩, srcs := srcs })) e o) :
    ∀ acc bs, e.kind = .wr acc bs → bs.length = 4 := by
  intro acc bs hk
  have hrule : MemAccess.rule { kind := .store, space := some (.shared .cta), sem := .weak,
                                elem := .int ik 32, vec := srcs.length,
                                addr := ⟨.reg base 32, 0⟩, srcs := srcs } =
      some .threadAccess := by
    rcases hn with h | h | h <;> cases ik <;> simp [MemAccess.rule, memTypeOk, DType.width, h]
  rw [eventTmpl, memTmpl_store (sp := .shared) (base := base) (w := 32) hrule rfl rfl rfl
    (by simp)] at hf
  simp only [DType.width, storeTmpl, effAddr_b32 hr ha, bind, Except.bind] at hf
  cases hea : elemAcc ⟨.shared, g / L.block, a⟩ (32 / 8) srcs.length t.sub with
  | error f => simp only [hea, Fires] at hf; rw [hf.1] at hk; cases hk
  | ok a' =>
    simp only [hea] at hf
    rcases hs : srcs[t.sub]? with _ | op <;> simp only [hs] at hf
    · simp only [Fires] at hf; rw [hf.1] at hk; cases hk
    rcases hv : readValue L g t 32 op with f | v <;> simp only [hv] at hf
    · simp only [Fires] at hf; rw [hf.1] at hk; cases hk
    rcases hsv : storeValue 32 v with f | v' <;> simp only [hsv] at hf
    · simp only [Fires] at hf; rw [hf.1] at hk; cases hk
    simp only [Fires] at hf; rw [hf.1] at hk; cases hk
    exact storeValue_toBytes_length hsv

/-- A 32-bit shared vector store fires a write or undefined behaviour. -/
theorem fires_stv32_kind {A : List Assumption} {L : Launch} {g : Nat} {t : TState} {base : Nat}
    {a : Nat} {srcs : List Opnd} {pc : Nat} {e : Event} {o : Option TState} {ik : IType}
    (hr : t.regs base = some (b32 a)) (ha : a < 2 ^ 32)
    (hn : srcs.length = 1 ∨ srcs.length = 2 ∨ srcs.length = 4)
    (hf : Fires pc (eventTmpl A L g t (.mem
      { kind := .store, space := some (.shared .cta), sem := .weak, elem := .int ik 32,
        vec := srcs.length, addr := ⟨.reg base 32, 0⟩, srcs := srcs })) e o) :
    (∃ acc bs, e.kind = .wr acc bs) ∨ ∃ f, e.kind = .ub f := by
  have hrule : MemAccess.rule { kind := .store, space := some (.shared .cta), sem := .weak,
                                elem := .int ik 32, vec := srcs.length,
                                addr := ⟨.reg base 32, 0⟩, srcs := srcs } =
      some .threadAccess := by
    rcases hn with h | h | h <;> cases ik <;> simp [MemAccess.rule, memTypeOk, DType.width, h]
  rw [eventTmpl, memTmpl_store (sp := .shared) (base := base) (w := 32) hrule rfl rfl rfl
    (by simp)] at hf
  simp only [DType.width, storeTmpl, effAddr_b32 hr ha, bind, Except.bind] at hf
  cases hea : elemAcc ⟨.shared, g / L.block, a⟩ (32 / 8) srcs.length t.sub with
  | error f => simp only [hea, Fires] at hf; exact .inr ⟨f, by rw [hf.1]⟩
  | ok a' =>
    simp only [hea] at hf
    rcases hs : srcs[t.sub]? with _ | op <;> simp only [hs] at hf
    · simp only [Fires] at hf; exact .inr ⟨_, by rw [hf.1]⟩
    rcases hv : readValue L g t 32 op with f | v <;> simp only [hv] at hf
    · simp only [Fires] at hf; exact .inr ⟨_, by rw [hf.1]⟩
    rcases hsv : storeValue 32 v with f | v' <;> simp only [hsv] at hf
    · simp only [Fires] at hf; exact .inr ⟨_, by rw [hf.1]⟩
    simp only [Fires] at hf; exact .inl ⟨_, _, by rw [hf.1]⟩

/-- A tensor store's map, descriptor and shared source are its operands'. -/
theorem fires_cpTensorStore_spec {A : List Assumption} {L : Launch} {g : Nat} {t : TState}
    {map : Opnd} {cs : List Opnd} {src : Nat} {off : Int} {policy : Option Opnd}
    {mode : TensorMode} {reduce : Option AtomOp} {pc : Nat} {e : Event}
    {o : Option TState}
    (hf : Fires pc (eventTmpl A L g t (.cpTensorStore map cs src off policy mode reduce)) e o) :
    ∀ a s, e.kind = .tensorStore a s → tensorMapAddress L g t map = .ok a ∧
      (∃ d, L.tensorMaps a = some ⟨s.outer, d⟩ ∧ s.descriptor = mode.transfer d) ∧
      sharedEffAddr L g t false src off = .ok s.sharedBase := by
  intro a s hk
  simp only [eventTmpl, tensorStoreTmpl] at hf
  cases hs : tensorStoreSpec L g t map cs src off policy mode reduce with
  | error f => simp only [hs, bind, Except.bind, ofExec, Fires] at hf; rw [hf.1] at hk; cases hk
  | ok r =>
    obtain ⟨a', s'⟩ := r
    simp only [hs, bind, Except.bind, pure, Except.pure, ofExec, Fires] at hf
    rw [hf.1] at hk; cases hk
    unfold tensorStoreSpec at hs
    simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at hs
    rcases hm : tensorMap L g t map cs mode with f | ⟨a'', outer, d⟩ <;> rw [hm] at hs
    · cases hs
    obtain ⟨hma, hd, -, -⟩ := tensorMap_ok hm
    rcases hsrc : sharedEffAddr L g t false src off with f | sl <;> simp only [hsrc] at hs
    all_goals repeat' (split at hs <;> (try (cases hs; done)))
    all_goals (cases hs; exact ⟨hma, ⟨d, hd, rfl⟩, rfl⟩)

/-- A tensor store instruction fires a tensor store or undefined behaviour. -/
theorem fires_cpTensorStore_kind {A : List Assumption} {L : Launch} {g : Nat} {t : TState}
    {map : Opnd} {cs : List Opnd} {src : Nat} {off : Int} {policy : Option Opnd}
    {mode : TensorMode} {reduce : Option AtomOp} {pc : Nat} {e : Event}
    {o : Option TState}
    (hf : Fires pc (eventTmpl A L g t (.cpTensorStore map cs src off policy mode reduce)) e o) :
    (∃ a s, e.kind = .tensorStore a s) ∨ ∃ f, e.kind = .ub f := by
  simp only [eventTmpl, tensorStoreTmpl] at hf
  cases hs : tensorStoreSpec L g t map cs src off policy mode reduce with
  | error f =>
    simp only [hs, bind, Except.bind, ofExec, Fires] at hf
    exact .inr ⟨f, by rw [hf.1]⟩
  | ok r =>
    obtain ⟨a', s'⟩ := r
    simp only [hs, bind, Except.bind, pure, Except.pure, ofExec, Fires] at hf
    exact .inl ⟨a', s', by rw [hf.1]⟩

/-- A tile tensor store's specification is valid, has no row coordinates and has the instruction's
reduction. -/
theorem fires_cpTensorStore_form {A : List Assumption} {L : Launch} {g : Nat} {t : TState}
    {map : Opnd} {cs : List Opnd} {src : Nat} {off : Int} {policy : Option Opnd}
    {reduce : Option AtomOp} {pc : Nat} {e : Event} {o : Option TState}
    (hf : Fires pc (eventTmpl A L g t (.cpTensorStore map cs src off policy .tile reduce)) e o) :
    ∀ a s, e.kind = .tensorStore a s →
      TensorStore.Valid (g / L.block) s ∧ s.rows = none ∧ s.reduce = reduce := by
  intro a s hk
  simp only [eventTmpl, tensorStoreTmpl] at hf
  cases hs : tensorStoreSpec L g t map cs src off policy .tile reduce with
  | error f => simp only [hs, bind, Except.bind, ofExec, Fires] at hf; rw [hf.1] at hk; cases hk
  | ok r =>
    obtain ⟨a', s'⟩ := r
    simp only [hs, bind, Except.bind, pure, Except.pure, ofExec, Fires] at hf
    rw [hf.1] at hk; cases hk
    obtain ⟨-, -, -, -, -, hrows, hred⟩ := tensorStoreSpec_ok hs
    exact ⟨TensorStoreValidity.tile_valid hs, hrows.mpr rfl, hred⟩

/-- A swizzled byte stays within its 128-byte row. -/
theorem swizzle_offset_bounds (mode : TensorSwizzle.Mode) (base n : Nat) :
    128 * (n / 128) ≤ TensorSwizzle.offset mode base n ∧
      TensorSwizzle.offset mode base n < 128 * (n / 128) + 128 := by
  unfold TensorSwizzle.offset
  have h1 := (TensorSwizzle.chunk mode base (n / 128) (BitVec.ofNat 3 (n / 16))).isLt
  have h2 : n % 16 < 16 := Nat.mod_lt _ (by decide)
  constructor <;> omega

/-- A weak load into one register reads its element at the effective address. -/
theorem fires_ld_rd {A : List Assumption} {L : Launch} {g : Nat} {t : TState} {sp : Space}
    {a : MemAccess} {d base bw : Nat} {pc : Nat} {e : Event} {o : Option TState} {loc : Loc}
    (hd : effAddr L g t sp base 0 = .ok loc) (hsub : t.sub = 0)
    (hf : Fires pc (eventTmpl A L g t (.mem a)) e o)
    (hr : a.rule = some .threadAccess := by rfl) (hs : a.locSpace? = some sp := by rfl)
    (hb : a.addr.base = .reg base bw := by rfl) (hl : a.kind = .load := by rfl)
    (hnc : a.nc = false := by rfl) (hsem : a.sem = .weak := by rfl)
    (hregs : a.regs = [d] := by rfl) (hoff : a.addr.off = 0 := by rfl) :
    ∀ ac bs, e.kind = .rd ac bs → ac.loc = loc ∧ ac.size = a.elem.width / 8 := by
  intro ac bs hk
  rw [eventTmpl, memTmpl_load hr hs hb hl hsem, hnc, hregs, hoff] at hf
  simp only [loadTmpl, hd, hsub, bind, Except.bind, Bool.false_eq_true, ↓reduceIte] at hf
  cases helem : elemAcc loc (a.elem.width / 8) [d].length 0 with
  | error f => simp only [helem, Fires] at hf; rw [hf.1] at hk; cases hk
  | ok a' =>
    simp only [helem, Fires] at hf
    obtain ⟨bs', -, he, -⟩ := hf
    rw [he] at hk; cases hk
    unfold elemAcc at helem
    split_ifs at helem
    all_goals cases helem
    all_goals refine ⟨?_, rfl⟩
    all_goals simp only [Loc.at, Nat.mul_zero, Nat.add_zero]

/-- The address store of a Tensor Memory allocation writes the four bytes at the allocation's
effective address. -/
theorem fires_tcAlloc_wr {A : List Assumption} {L : Launch} {g : Nat} {t : TState}
    {group : CtaGroup} {base : Nat} {off : Int} {nc : Opnd} {pc : Nat} {e : Event}
    {o : Option TState} {dst : Loc} (hd : effAddr L g t .shared base off = .ok dst)
    (hf : Fires pc (eventTmpl A L g t (.tcAlloc group base off nc)) e o) :
    ∀ a bs, e.kind = .wr a bs → a.loc = dst ∧ a.size = 4 := by
  intro a bs hk
  obtain ⟨epc, ek⟩ := e; simp only at hk; subst hk
  simp only [eventTmpl, tcTmpl, hd] at hf
  cases hn : readBits L g t 32 nc with
  | error f =>
    simp [ofExec, hn, bind, Except.bind, throw, throwThe, MonadExceptOf.throw, Fires] at hf
    split_ifs at hf <;> simp at hf
  | ok n =>
    simp only [ofExec, hn, bind, Except.bind, pure, Except.pure, throw, throwThe,
      MonadExceptOf.throw] at hf
    split_ifs at hf
    all_goals first
      | (simp [Fires] at hf; done)
      | (simp only [Fires] at hf
         obtain ⟨col, -, he, -⟩ := hf
         simp only [Event.mk.injEq, Kind.wr.injEq] at he
         obtain ⟨-, rfl, -⟩ := he
         exact ⟨rfl, rfl⟩)

/-! ## 8. TensorRoute & TensorOrigin -/

/-- A unicast tensor load's copy is routed from the issuing CTA. -/
theorem tensorTmpl_unicast_route {L : Launch} {g : Nat} {t u : TState} {ca grp : Bool}
    {dst mb : Nat} {off moff : Int} {map : Opnd} {cs : List Opnd} {lm : TensorMode}
    {a : Nat} {s : TensorCopy.Spec}
    (h : tensorTmpl L g t (.cpTensor ca grp dst off map cs mb moff none lm) = .tensorIssue a s u) :
    TensorRoute L (g / L.block) s.clusterAddress s.group s.sharedBase s.mbar := by
  simp only [tensorTmpl, cachePolicyRead, ofExec, bind, Except.bind, pure, Except.pure, throw,
    throwThe, MonadExceptOf.throw] at h
  rcases hc : tensorLoadCopy L g t ca grp dst off map cs mb moff lm with f | ⟨a', s'⟩ <;>
    rw [hc] at h
  · cases h
  · dsimp only at h
    split_ifs at h with hr
    cases h
    exact hr

/-- A unicast tensor load through a cluster address issues a copy routed from the issuing CTA, of
a map with a valid descriptor. -/
theorem fires_cpTensor_route {A : List Assumption} {L : Launch} {g : Nat} {t u : TState}
    {grp : Bool} {dst mb : Nat} {off moff : Int} {map : Opnd} {cs : List Opnd} {lm : TensorMode}
    {pc : Nat} {e : Event}
    (hf : Fires pc (eventTmpl A L g t (.cpTensor true grp dst off map cs mb moff none lm)) e
      (some u)) {a : Nat} {s : TensorCopy.Spec} (hk : e.kind = .tensorIssue a s) :
    TensorCopy.RoutingOk L (g / L.block) s ∧
      ∃ d, L.tensorMaps a = some ⟨s.outer, d⟩ ∧ TensorDescriptor.Valid d ∧
        s.descriptor = lm.transfer d := by
  have hf' : Fires pc (tensorTmpl L g t (.cpTensor true grp dst off map cs mb moff none lm)) e
      (some u) := hf
  rcases tensorTmpl_cpTensor_unicast (L := L) (g := g) (t := t) (ca := true) (grp := grp)
    (dst := dst) (mb := mb) (off := off) (moff := moff) (map := map) (cs := cs) (lm := lm) with
    ⟨f, hT⟩ | ⟨a', s', hT⟩
  · rw [hT] at hf'; simp [Fires] at hf'
  · rw [hT] at hf'
    obtain ⟨rfl, -⟩ := hf'
    cases hk
    have hcopy := Core.tensorTmpl_unicast_issue hT
    obtain ⟨-, -, d, hd, hv, hdesc, -⟩ := tensorLoadCopy_ok hcopy
    exact ⟨tensorTmpl_unicast_route hT, d, hd, hv, hdesc⟩

/-- The first coordinate of a tensor load's origin is its first coordinate operand's low 32 bits. -/
theorem tensorLoadCopy_origin {L : Launch} {g : Nat} {t : TState} {ca grp : Bool} {dst mb : Nat}
    {off moff : Int} {map : Opnd} {c0 : Opnd} {cs : List Opnd} {lm : TensorMode} {a : Nat}
    {s : TensorCopy.Spec}
    (h : tensorLoadCopy L g t ca grp dst off map (c0 :: cs) mb moff lm = .ok (a, s)) :
    ∃ bits, readBits L g t 32 c0 = .ok bits ∧
      s.origin 0 = (BitVec.ofNat 32 bits.toNat).toInt := by
  unfold tensorLoadCopy at h
  simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw,
    List.mapM_cons] at h
  rcases hm : tensorMap L g t map (c0 :: cs) lm with f | ⟨a', outer, d⟩ <;> rw [hm] at h
  · cases h
  dsimp only at h
  rcases hx : readBits L g t 32 c0 with f | x
  · simp only [hx] at h; repeat' (split at h <;> (try (cases h)))
  · refine ⟨x, rfl, ?_⟩
    rcases hcs : cs.mapM (readBits L g t 32) with f | vs
    · simp only [hx, hcs] at h; repeat' (split at h <;> (try (cases h)))
    · simp only [hx, hcs] at h
      repeat' (split at h <;> (try (cases h; done)))
      all_goals (cases h; try rfl)

/-- A tensor load's origin. -/
theorem fires_cpTensor_origin {A : List Assumption} {L : Launch} {g : Nat} {t u : TState}
    {grp : Bool} {dst mb : Nat} {off moff : Int} {map : Opnd} {c0 : Opnd} {cs : List Opnd}
    {lm : TensorMode} {pc : Nat} {e : Event}
    (hf : Fires pc (eventTmpl A L g t (.cpTensor true grp dst off map (c0 :: cs) mb moff none lm)) e
      (some u)) :
    ∀ a s, e.kind = .tensorIssue a s → ∃ bits, readBits L g t 32 c0 = .ok bits ∧
      s.origin 0 = (BitVec.ofNat 32 bits.toNat).toInt := by
  intro a s hk
  have hf' : Fires pc (tensorTmpl L g t (.cpTensor true grp dst off map (c0 :: cs) mb moff none lm))
      e (some u) := hf
  rcases tensorTmpl_cpTensor_unicast (L := L) (g := g) (t := t) (ca := true) (grp := grp)
    (dst := dst) (mb := mb) (off := off) (moff := moff) (map := map) (cs := c0 :: cs) (lm := lm)
    with ⟨f, hT⟩ | ⟨a', s', hT⟩
  · rw [hT] at hf'; simp only [Fires] at hf'; rw [hf'.1] at hk; cases hk
  · rw [hT] at hf'
    obtain ⟨rfl, -⟩ := hf'
    have hcopy := Core.tensorTmpl_unicast_issue hT
    simp only [Kind.tensorIssue.injEq] at hk
    obtain ⟨rfl, rfl⟩ := hk
    exact tensorLoadCopy_origin hcopy

/-- The first coordinate of a tensor store's origin is its first coordinate operand's low 32
bits. -/
theorem tensorStoreSpec_origin {L : Launch} {g : Nat} {t : TState} {map : Opnd} {c0 : Opnd}
    {cs : List Opnd} {src : Nat} {off : Int} {policy : Option Opnd} {mode : TensorMode}
    {reduce : Option AtomOp} {a : Nat} {s : TensorStore.Spec}
    (h : tensorStoreSpec L g t map (c0 :: cs) src off policy mode reduce = .ok (a, s)) :
    ∃ bits, readBits L g t 32 c0 = .ok bits ∧
      s.origin 0 = (BitVec.ofNat 32 bits.toNat).toInt := by
  unfold tensorStoreSpec at h
  simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw,
    List.mapM_cons] at h
  rcases hm : tensorMap L g t map (c0 :: cs) mode with f | ⟨a', outer, d⟩ <;> rw [hm] at h
  · cases h
  dsimp only at h
  rcases hx : readBits L g t 32 c0 with f | x
  · simp only [hx] at h; repeat' (split at h <;> (try (cases h)))
  · refine ⟨x, rfl, ?_⟩
    rcases hcs : cs.mapM (readBits L g t 32) with f | vs
    · simp only [hx, hcs] at h; repeat' (split at h <;> (try (cases h)))
    · simp only [hx, hcs] at h
      repeat' (split at h <;> (try (cases h; done)))
      all_goals (cases h; try rfl)

/-- A tensor store's origin. -/
theorem fires_cpTensorStore_origin {A : List Assumption} {L : Launch} {g : Nat} {t : TState}
    {map : Opnd} {c0 : Opnd} {cs : List Opnd} {src : Nat} {off : Int} {policy : Option Opnd}
    {mode : TensorMode} {reduce : Option AtomOp} {pc : Nat} {e : Event}
    {o : Option TState}
    (hf : Fires pc (eventTmpl A L g t (.cpTensorStore map (c0 :: cs) src off policy mode reduce)) e
      o) :
    ∀ a s, e.kind = .tensorStore a s → ∃ bits, readBits L g t 32 c0 = .ok bits ∧
      s.origin 0 = (BitVec.ofNat 32 bits.toNat).toInt := by
  intro a s hk
  simp only [eventTmpl, tensorStoreTmpl] at hf
  cases hs : tensorStoreSpec L g t map (c0 :: cs) src off policy mode reduce with
  | error f => simp only [hs, bind, Except.bind, ofExec, Fires] at hf; rw [hf.1] at hk; cases hk
  | ok r =>
    obtain ⟨a', s'⟩ := r
    simp only [hs, bind, Except.bind, pure, Except.pure, ofExec, Fires] at hf
    rw [hf.1] at hk
    simp only [Kind.tensorStore.injEq] at hk
    obtain ⟨rfl, rfl⟩ := hk
    exact tensorStoreSpec_origin hs

end

end PTX.V5.Domain

namespace PTX
export PTX.V5.Domain (sameWarp_eq_of_lane_eq selected_elect_thread_unique)
end PTX
