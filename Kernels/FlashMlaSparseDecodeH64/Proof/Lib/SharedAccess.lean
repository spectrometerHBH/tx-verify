-- SPDX-License-Identifier: Apache-2.0
module

public import Lemmas.V5.Core.Values

public section

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX

/-- Element of a weak read from the thread's 32-bit shared address window, or a fault. -/
@[expose]
def RdAt (L : Launch) (g : Nat) (x : BitVec 64) (off : Int) (n j : Nat) (e : Event) : Prop :=
  let loc : Loc := ⟨.shared, g / L.block, wrapAddr 32 (truncBits 32 x) off⟩
  (∃ a bs, e.kind = .rd a bs ∧ a.loc = loc.at (n * j) ∧ a.size = n) ∨
    ∃ f, e.kind = .ub f

/-- Element of a weak write to the thread's 32-bit shared address window, or a fault. -/
@[expose]
def WrAt (L : Launch) (g : Nat) (x : BitVec 64) (off : Int) (n j : Nat) (e : Event) : Prop :=
  let loc : Loc := ⟨.shared, g / L.block, wrapAddr 32 (truncBits 32 x) off⟩
  (∃ a bs, e.kind = .wr a bs ∧ a.loc = loc.at (n * j) ∧ a.size = n) ∨
    ∃ f, e.kind = .ub f

/-- Scalar weak global write at the given address, or a fault. -/
@[expose]
def GWrAt (x : BitVec 64) (n : Nat) (e : Event) : Prop :=
  (∃ a bs, e.kind = .wr a bs ∧ a.loc = ⟨.global, 0, x.toNat⟩ ∧ a.size = n) ∨
    ∃ f, e.kind = .ub f

/-- Element of a weak store through a generic pointer to the current CTA, or a fault. -/
@[expose]
def GenWrAt (L : Launch) (g x off n j : Nat) (e : Event) : Prop :=
  let loc : Loc := ⟨.shared, g / L.block, x + off⟩
  (∃ a bs, e.kind = .wr a bs ∧ a.loc = loc.at (n * j) ∧ a.size = n) ∨
    ∃ f, e.kind = .ub f

variable {A : List Assumption} {L : Launch} {g : Nat} {t : TState}

/-- A register's 32-bit read truncates its stored word. -/
theorem readWord32 {r w : Nat} {x : BitVec 64} (h : t.regs r = some (.bits w x)) :
    readBits L g t 32 (.reg r) = .ok (truncBits 32 x) := by
  simp [readBits, readReg, h, bind, Except.bind, pure, Except.pure]

/-- The event template for an NC load emits an NC access or a fault. -/
theorem ncLoad_event {sp : Space} {w : Nat} {ds : List Nat} {base pc : Nat} {off : Int}
    {e : Event} {o : Option TState} (hf : Fires pc (loadTmpl A L g t sp true w ds base off) e o) :
    (∃ a bs, e.kind = .nc a bs) ∨ ∃ f, e.kind = .ub f := by
  simp only [loadTmpl, ↓reduceIte] at hf
  split at hf
  · exact .inr ⟨_, congrArg Event.kind hf.1⟩
  split at hf
  · obtain ⟨bs, _, he, _⟩ := hf
    exact .inl ⟨_, bs, congrArg Event.kind he⟩
  · exact .inr ⟨_, congrArg Event.kind hf.1⟩

/-- Effective address of a 32-bit register in the local shared window. -/
theorem sharedWordAddr {base : Nat} {off : Int} {x : BitVec 64}
    (hr : t.regs base = some (.bits 32 x)) :
    effAddr L g t .shared base off =
      .ok ⟨.shared, g / L.block, wrapAddr 32 (truncBits 32 x) off⟩ := by
  simp [effAddr, sharedEffAddr, readReg, readBits, hr, wrapAddr, bind, Except.bind,
    pure, Except.pure]

/-- Identify the footprint of a weak shared read from its address register. -/
theorem fires_rd_at {w base pc n j : Nat} {ds : List Nat} {off off' : Int}
    {x : BitVec 64} {e : Event} {o : Option TState} (hr : t.regs base = some (.bits 32 x))
    (hoff : off = off') (hw : w / 8 = n) (hj : t.sub = j)
    (hf : Fires pc (loadTmpl A L g t .shared false w ds base off) e o) :
    RdAt L g x off' n j e := by
  subst hoff hw hj
  simp only [loadTmpl, sharedWordAddr hr, bind, Except.bind, Bool.false_eq_true, ↓reduceIte,
    elemAcc] at hf
  split_ifs at hf
  · exact .inr ⟨_, congrArg Event.kind hf.1⟩
  · obtain ⟨bs, -, he, -⟩ := hf
    exact .inl ⟨_, bs, congrArg Event.kind he, rfl, rfl⟩

private theorem storeFootprint {sp : Space} {base w pc : Nat} {off : Int} {srcs : List Opnd}
    {loc : Loc} {e : Event} {o : Option TState} (ha : effAddr L g t sp base off = .ok loc)
    (hf : Fires pc (storeTmpl L g t sp w base off srcs) e o) :
    (∃ a bs, e.kind = .wr a bs ∧ a.loc = loc.at (w / 8 * t.sub) ∧ a.size = w / 8) ∨
      ∃ f, e.kind = .ub f := by
  simp only [storeTmpl, ha, bind, Except.bind, elemAcc] at hf
  split_ifs at hf <;> simp only [throw, throwThe, MonadExceptOf.throw, pure, Except.pure] at hf
  all_goals repeat' split at hf
  all_goals first
    | exact .inr ⟨_, congrArg Event.kind hf.1⟩
    | exact .inl ⟨_, _, congrArg Event.kind hf.1, rfl, rfl⟩

/-- Identify the footprint of a weak shared write from its address register. -/
theorem fires_wr_at {w base pc n j : Nat} {srcs : List Opnd} {off off' : Int}
    {x : BitVec 64} {e : Event} {o : Option TState} (hr : t.regs base = some (.bits 32 x))
    (hoff : off = off') (hw : w / 8 = n) (hj : t.sub = j)
    (hf : Fires pc (storeTmpl L g t .shared w base off srcs) e o) :
    WrAt L g x off' n j e := by
  subst hoff hw hj
  exact storeFootprint (sharedWordAddr hr) hf

/-- Effective address of a 64-bit global register at offset zero. -/
theorem globalWordAddr {base : Nat} {x : BitVec 64}
    (hr : t.regs base = some (.bits 64 x)) :
    effAddr L g t .global base 0 = .ok ⟨.global, 0, x.toNat⟩ := by
  have hr' : t.regs base = some (V5.Core.b64 x.toNat) := by
    simpa [V5.Core.b64] using hr
  exact V5.Core.effAddr_global hr' x.isLt

/-- Identify the footprint of a scalar weak global store from its 64-bit address register. -/
theorem fires_gwr_at {w base pc n : Nat} {srcs : List Opnd}
    {x : BitVec 64} {e : Event} {o : Option TState} (hr : t.regs base = some (.bits 64 x))
    (hw : w / 8 = n) (hj : t.sub = 0)
    (hf : Fires pc (storeTmpl L g t .global w base 0 srcs) e o) :
    GWrAt x n e := by
  subst hw
  simpa [GWrAt, Loc.at, hj] using storeFootprint (globalWordAddr hr) hf

private theorem genericSharedAddr {a : MemAccess} {r x off : Nat} {loc : Loc}
    (hs : a.space = none) (hb : a.addr.base = .reg r 64) (ho : a.addr.off = (off : Int))
    (hr : t.regs r = some (.ptr 64 true (.shared (g / L.block) (g / L.block))
      (BitVec.ofNat 64 x)))
    (hx : x < 2 ^ 32) (ha : accessLoc L g t a = .ok loc) :
    loc = ⟨.shared, g / L.block, x + off⟩ := by
  have hword : (BitVec.ofNat 64 x).toNat = x := V5.Core.toNat_ofNat_lt (by omega)
  simp only [accessLoc, hs, hb, ho, readReg, hr, readSharedAddress, readValue, bind,
    Except.bind, pure, Except.pure, hword, or_true, and_true, ite_true, hx, throw, throwThe,
    MonadExceptOf.throw] at ha
  by_cases hg : g < L.threads ∧ g / L.block < L.grid
  · simp only [hg, and_self, ite_true] at ha
    split_ifs at ha
    cases ha
    rfl
  · simp only [hg, ite_false] at ha
    cases ha

/-- Identify the footprint of a weak store through a generic shared pointer. -/
theorem fires_gen_wr_at {a : MemAccess} {pc r x off n j : Nat} {e : Event} {o : Option TState}
    (hk : a.kind = .store) (hsem : a.sem = .weak) (hs : a.space = none)
    (hb : a.addr.base = .reg r 64) (ho : a.addr.off = (off : Int))
    (hcheck : (a.nc || a.hints.globalOnly || a.vec == 8 || (a.vec == 4 && a.elem.width == 64)) =
      false)
    (hr : t.regs r = some (.ptr 64 true (.shared (g / L.block) (g / L.block))
      (BitVec.ofNat 64 x)))
    (hx : x < 2 ^ 32) (hn : a.elem.width / 8 = n) (hj : t.sub = j)
    (hrule : a.rule = some .threadAccess) (hloc : a.locSpace? = none)
    (hf : Fires pc (eventTmpl A L g t (.mem a)) e o) :
    GenWrAt L g x off n j e := by
  subst hn hj
  simp only [eventTmpl, memTmpl, hrule, hloc, ↓reduceIte, accessTmpl, hk,
    accessAcc_of_weak hsem, hcheck, Bool.false_and, Bool.false_eq_true, bind, Except.bind] at hf
  cases ha : accessLoc L g t a with
  | error f =>
    simp only [ha] at hf
    exact .inr ⟨_, congrArg Event.kind hf.1⟩
  | ok loc =>
    obtain rfl := genericSharedAddr hs hb ho hr hx ha
    simp only [ha, elemAcc] at hf
    split_ifs at hf <;>
      simp only [throw, throwThe, MonadExceptOf.throw, pure, Except.pure] at hf
    all_goals repeat' split at hf
    all_goals first
      | exact .inr ⟨_, congrArg Event.kind hf.1⟩
      | exact .inl ⟨_, _, congrArg Event.kind hf.1, rfl, rfl⟩

/-- An aligned shared vector load emits a read. -/
theorem sharedLoad_noFault {w base pc : Nat} {ds : List Nat} {off : Int}
    {x : BitVec 64} {e : Event} {o : Option TState} (hr : t.regs base = some (.bits 32 x))
    (hw : w / 8 ≠ 0) (hal : wrapAddr 32 (truncBits 32 x) off % (w / 8 * ds.length) = 0)
    (hf : Fires pc (loadTmpl A L g t .shared false w ds base off) e o) :
    ∀ f, e.kind ≠ .ub f := by
  let loc : Loc := ⟨.shared, g / L.block, wrapAddr 32 (truncBits 32 x) off⟩
  have hloc : effAddr L g t .shared base off = .ok loc := sharedWordAddr hr
  have ha := PTX.V5.Core.elemAcc_ok (j := t.sub) (Nat.pos_of_ne_zero hw)
    (show loc.addr % (w / 8 * ds.length) = 0 from hal)
  simp only [loadTmpl, hloc, bind, Except.bind, ha, Bool.false_eq_true, ↓reduceIte, Fires] at hf
  obtain ⟨_, _, he, _⟩ := hf
  intro f hk
  rw [he] at hk
  cases hk

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof
