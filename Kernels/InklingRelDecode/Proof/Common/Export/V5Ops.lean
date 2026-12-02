-- SPDX-License-Identifier: Apache-2.0
-- domain: consistent
module

public import Lemmas.V5.Core.Tmpl
public import Lemmas.Hw.Isa.Tmpl
public import Lemmas.Hw.Tensor.TensorMulticast
public import Lemmas.V5.Core.Values
public import Lemmas.V5.Frame
public import Lemmas.V5.Machine
public import Lemmas.Hw.Step.WarpLanes
public import Lemmas.V5.NotEvent
public import Lemmas.V5.Domain.Trace
public import Lemmas.V5.Domain.Ops
public import Kernels.InklingRelDecode.Proof.Iface.Objects

/-! ## Common.Export.V5Ops -/

section

public section

/-! # Event shapes of memory, tensor and Tensor Memory instructions, on V5

Flow-free statements of the instruction facts the exports read:

* a one-source weak store fires a write (`fires_st_kind`) of its source's bytes
  (`fires_st_srcBytes`), and advances when it continues (`fires_st_adv`);
* a scalar `st.global.b32` through a 64-bit base writes four bytes there (`fires_st_global`);
* a 32-bit `ld.shared` at an offset reads four bytes there (`fires_ld_shared`,
  `fires_ld_shared_size`);
* a unicast tensor load that continues fires its issue event (`fires_cpTensor_issue`);
* a Tensor Memory load fires its load event unless it is undefined behaviour (`fires_tcLd_kind`).
-/

namespace PTX.Kernels.InklingRelDecode.Proof.Export.V5Ops
open PTX PTX.V5.Core

noncomputable section

variable {A : List Assumption} {L : Launch} {g : Nat} {t : TState} {pc : Nat} {e : Event}

/-! ## Stores -/

/-- **A one-source weak store that is not undefined behaviour fires a write.** -/
theorem fires_st_kind {a : MemAccess} {sp : Space} {base w src : Nat} {o : Option TState}
    (hr : a.rule = some .threadAccess) (hs : a.locSpace? = some sp)
    (hb : a.addr.base = .reg base w) (hk : a.kind = .store) (hsem : a.sem = .weak)
    (hsrc : a.srcs = [.reg src]) (hf : Fires pc (eventTmpl A L g t (.mem a)) e o)
    (hu : ∀ f, e.kind ≠ .ub f) : ∃ acc bs, e.kind = .wr acc bs := by
  rw [eventTmpl, memTmpl_store hr hs hb hk hsem] at hf
  simp only [storeTmpl, hsrc] at hf
  split at hf
  · rename_i f _
    simp only [Fires] at hf
    exact absurd (by rw [hf.1]) (hu f)
  · split at hf
    · simp only [Fires] at hf
      exact absurd (by rw [hf.1]) (hu _)
    · split at hf
      · simp only [Fires] at hf
        exact absurd (by rw [hf.1]) (hu _)
      · simp only [Fires] at hf
        exact ⟨_, _, by rw [hf.1]⟩

/-- **A one-source weak store writes its source's bytes.** -/
theorem fires_st_srcBytes {a : MemAccess} {sp : Space} {base w src : Nat} {v : Value}
    {o : Option TState} (hr : a.rule = some .threadAccess) (hs : a.locSpace? = some sp)
    (hb : a.addr.base = .reg base w) (hk : a.kind = .store) (hsem : a.sem = .weak)
    (hsrc : a.srcs = [.reg src]) (hw : v.bytes = a.elem.width / 8) (hsub : t.sub = 0)
    (hv : t.regs src = some v) (hf : Fires pc (eventTmpl A L g t (.mem a)) e o)
    (hu : ∀ f, e.kind ≠ .ub f) : ∃ acc, e.kind = .wr acc v.toBytes := by
  rw [eventTmpl, memTmpl_store hr hs hb hk hsem] at hf
  simp only [storeTmpl, hsrc, hsub] at hf
  split at hf
  · rename_i f _
    simp only [Fires] at hf
    exact absurd (by rw [hf.1]) (hu f)
  · simp only [List.getElem?_cons_zero, readValue, readReg, hv, bind, Except.bind, pure,
      Except.pure, storeValue_of_bytes hw, Fires] at hf
    exact ⟨_, by rw [hf.1]⟩

/-- **A one-source weak store that continues advances** and keeps the registers. -/
theorem fires_st_adv {u : TState} {a : MemAccess} {sp : Space} {base w src : Nat}
    (hr : a.rule = some .threadAccess) (hs : a.locSpace? = some sp)
    (hb : a.addr.base = .reg base w) (hk : a.kind = .store) (hsem : a.sem = .weak)
    (hsrc : a.srcs = [.reg src]) (hf : Fires pc (eventTmpl A L g t (.mem a)) e (some u)) :
    t.sub = 0 ∧ u.pc = t.pc + 1 ∧ ∀ r, u.regs r = t.regs r := by
  rw [eventTmpl, memTmpl_store hr hs hb hk hsem] at hf
  have hsub : t.sub = 0 := by
    by_contra h
    have miss : ([Opnd.reg src] : List Opnd)[t.sub]? = none :=
      List.getElem?_eq_none (by simp; omega)
    simp only [storeTmpl, hsrc, miss] at hf
    split at hf <;> simp [Fires] at hf
  refine ⟨hsub, ?_⟩
  simp only [storeTmpl, hsrc] at hf
  split at hf
  · simp [Fires] at hf
  · split at hf
    · simp [Fires] at hf
    · split at hf
      · simp [Fires] at hf
      · simp only [Fires, Option.some.injEq] at hf
        obtain ⟨-, rfl⟩ := hf
        simp [afterStore]

/-- A scalar `st.global.b32` through a 64-bit base register: what `fires_st_global` needs of
the instruction. -/
@[expose] def GlobalStore (a : MemAccess) (base src : Nat) : Prop :=
  a.rule = some .threadAccess ∧ a.locSpace? = some .global ∧ a.addr.base = .reg base 64 ∧
    a.kind = .store ∧ a.sem = .weak ∧ a.elem.width = 32 ∧ a.addr.off = 0 ∧ a.srcs = [.reg src]

instance (a : MemAccess) (base src : Nat) : Decidable (GlobalStore a base src) := by
  unfold GlobalStore; infer_instance

/-- **A scalar global store writes the four bytes at its base address.** -/
theorem fires_st_global {u : Option TState} {base a src : Nat} {acc : Acc} {bs : List Byte}
    {m : MemAccess} (hm : GlobalStore m base src)
    (hr : t.regs base = some (b64 a)) (ha : a < 2 ^ 64) (hal : a % 4 = 0) (hs : t.sub = 0)
    (hf : Fires pc (eventTmpl A L g t (.mem m)) e u)
    (hk : e.kind = .wr acc bs) : acc.loc = ⟨.global, 0, a⟩ ∧ acc.size = 4 := by
  obtain ⟨hrule, hsp, hb, hkind, hsem, hw, hoff, hsrc⟩ := hm
  rw [eventTmpl, memTmpl_store (sp := .global) (base := base) (w := 64) hrule hsp hb hkind
    hsem, hw, hoff, hsrc] at hf
  change Fires pc (storeTmpl L g t .global 32 base 0 [.reg src]) e u at hf
  cases hv : t.regs src with
  | none =>
    unfold storeTmpl at hf
    rw [effAddr_global hr ha] at hf
    simp [hs, elemAcc, readValue, readReg, hv, Fires, bind, Except.bind, pure, Except.pure, hal,
      throw, throwThe, MonadExceptOf.throw] at hf
    rw [hf.1] at hk
    cases hk
  | some v =>
    have := storeTmpl_global (L := L) (g := g) (w := 32) (src := src) hs hr ha
      (by norm_num) (by simpa using hal) hv
    rw [this] at hf
    cases hs' : storeValue 32 v with
    | error f =>
      simp only [hs', Fires] at hf
      rw [hf.1] at hk; cases hk
    | ok v' =>
      simp only [hs', Fires] at hf
      rw [hf.1] at hk
      obtain ⟨rfl, -⟩ := Kind.wr.inj hk
      exact ⟨rfl, rfl⟩

/-! ## Shared loads -/

theorem effAddr_b32_off {base a off : Nat} (hr : t.regs base = some (b32 a))
    (ha : a + off < 2 ^ 32) :
    effAddr L g t .shared base (off : Int) = .ok ⟨.shared, g / L.block, a + off⟩ := by
  have h64 : a < 18446744073709551616 := by omega
  have h64' : off < 18446744073709551616 := by omega
  have hs : a + off < 18446744073709551616 := by omega
  have h32 : a + off < 4294967296 := ha
  simp only [effAddr, sharedEffAddr, readReg, hr, b32, readBits, bind, Except.bind, pure,
    Except.pure]
  congr
  simp only [truncBits, BitVec.toNat_ofNat, BitVec.toNat_add, BitVec.toNat_ofInt]
  have ho : ((off : Int) % ((2 ^ 64 : Nat) : Int)).toNat = off := by
    rw [Int.emod_eq_of_lt (by omega) (by omega)]; simp
  rw [ho]
  simp only [Nat.mod_eq_of_lt h64, Nat.mod_eq_of_lt (show a < 2 ^ 32 by omega),
    Nat.mod_eq_of_lt hs, Nat.mod_eq_of_lt ha]

/-- A 32-bit shared load at `a + off` reads there and continues with the bytes it read. -/
theorem fires_ld_shared {u : TState} {d base a off : Nat} {ik : IType}
    (hr : t.regs base = some (b32 a)) (ha : a + off < 2 ^ 32) (hs : t.sub = 0)
    (hf : Fires pc (eventTmpl A L g t (.mem
      { kind := .load, space := some (.shared .cta), sem := .weak, elem := .int ik 32,
        addr := ⟨.reg base 32, (off : Int)⟩, dsts := [some d] })) e (some u)) :
    ∃ ac bs, e = ⟨pc, .rd ac bs⟩ ∧ ac.loc = ⟨.shared, g / L.block, a + off⟩ ∧
      u = afterLoad t [d] bs := by
  rw [eventTmpl, memTmpl_load (sp := .shared) (base := base) (w := 32) (by cases ik <;> rfl) rfl
    rfl rfl rfl] at hf
  simp only [MemAccess.regs, DType.width, loadTmpl,
    effAddr_b32_off hr ha, bind, Except.bind, elemAcc, hs] at hf
  simp only [Bool.false_eq_true, ↓reduceIte] at hf
  split_ifs at hf
  all_goals first
    | (simp [throw, throwThe, MonadExceptOf.throw, Fires] at hf; done)
    | (exfalso; simp_all; done)
    | (obtain ⟨bs, -, rfl, hu⟩ := hf
       exact ⟨_, bs, rfl, by simp [Loc.at], Option.some.inj hu⟩)

/-- A 32-bit shared load at `a + off` reads four bytes. -/
theorem fires_ld_shared_size {u : TState} {d base a off : Nat} {ik : IType}
    (hr : t.regs base = some (b32 a)) (ha : a + off < 2 ^ 32) (hs : t.sub = 0)
    (hf : Fires pc (eventTmpl A L g t (.mem
      { kind := .load, space := some (.shared .cta), sem := .weak, elem := .int ik 32,
        addr := ⟨.reg base 32, (off : Int)⟩, dsts := [some d] })) e (some u)) :
    ∀ ac bs, e.kind = .rd ac bs → ac.size = 4 := by
  intro ac bs hk
  rw [eventTmpl, memTmpl_load (sp := .shared) (base := base) (w := 32) (by cases ik <;> rfl) rfl
    rfl rfl rfl] at hf
  simp only [MemAccess.regs, DType.width, loadTmpl,
    effAddr_b32_off hr ha, bind, Except.bind, elemAcc, hs] at hf
  simp only [Bool.false_eq_true, ↓reduceIte] at hf
  split_ifs at hf
  all_goals first
    | (simp [throw, throwThe, MonadExceptOf.throw, Fires] at hf; done)
    | (exfalso; simp_all; done)
    | (obtain ⟨bs', -, rfl, -⟩ := hf
       simp only [Kind.rd.injEq] at hk
       rw [← hk.1])

/-! ## Tensor loads and Tensor Memory loads -/

/-- **A unicast tensor load that continues fires its issue event** on its resolved mbarrier. -/
theorem fires_cpTensor_issue {u : TState} {ca grp : Bool} {dst mb : Nat} {off moff : Int}
    {map : Opnd} {cs : List Opnd} {lm : TensorMode} {pol : Option Opnd}
    (hf : Fires pc (eventTmpl A L g t (.cpTensor ca grp dst off map cs mb moff none lm pol)) e
      (some u)) :
    ∃ a s, e = ⟨pc, .tensorIssue a s⟩ ∧ u = next t ∧
      (if ca then mbarClusterLoc L g t mb moff else mbarLoc L g t mb moff) = .ok s.mbar := by
  have hf' : Fires pc (tensorTmpl L g t (.cpTensor ca grp dst off map cs mb moff none lm pol)) e
      (some u) := hf
  simp only [tensorTmpl, ofExec, bind, Except.bind, pure, Except.pure, throw, throwThe,
    MonadExceptOf.throw] at hf'
  rcases hp : cachePolicyRead L g t pol with f | ⟨⟩ <;> rw [hp] at hf'
  · simp [Fires] at hf'
  · rcases hc : tensorLoadCopy L g t ca grp dst off map cs mb moff lm with f | ⟨a, s⟩ <;>
      rw [hc] at hf'
    · simp [Fires] at hf'
    · dsimp only at hf'
      split_ifs at hf'
      · obtain ⟨he, hu⟩ := hf'
        exact ⟨a, s, he, Option.some.inj hu, (tensorLoadCopy_ok hc).2.1⟩
      · simp [Fires] at hf'

/-- **The event of a Tensor Memory load**, at a site no assumption selects with `tcLdWait`. -/
theorem fires_tcLd_kind {ds : List Nat} {ta : Nat} {sh : TcShape} {o : Option TState}
    (hsh : ∀ s, sh ≠ .packed16 s)
    (hf : Fires pc (eventTmpl A L g t (.tcLd ds ta sh)) e o)
    (hw : A.any (·.tcLdWait t.pc) = false) (hu : ∀ f, e.kind ≠ .ub f) :
    ∃ a vals, vals.length = ds.length ∧ e = ⟨pc, .tc (.ld a vals sh)⟩ := by
  rw [eventTmpl_tcLd_noWait hw, tcTmpl_tcLd_none hsh] at hf
  cases ha : readBits L g t 32 (.reg ta) with
  | error f =>
    simp [ofExec, ha, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at hf
    split_ifs at hf <;> simp only [Fires] at hf <;> (obtain ⟨rfl, -⟩ := hf; exact absurd rfl (hu _))
  | ok a =>
    simp [ofExec, ha, bind, Except.bind, pure, Except.pure, throw, throwThe,
      MonadExceptOf.throw] at hf
    split_ifs at hf <;> simp only [Fires] at hf
    all_goals first
      | (obtain ⟨rfl, -⟩ := hf; exact absurd rfl (hu _))
      | (obtain ⟨vals, hl, rfl, -⟩ := hf; exact ⟨_, vals, hl, rfl⟩)

/-! ## Named barriers -/

/-- A `bar.sync id, n` with immediate operands, a count other than zero and the block size, fires
the arrival on `id` with count `n`. -/
theorem fires_barSyncN_imm {o : Option TState} {id n : Nat} {al : Bool} (hid : id < 16)
    (hn : n < 2 ^ 32) (hn32 : n % 32 = 0) (hn0 : n ≠ 0) (hnb : n ≠ L.block)
    (hf : Fires pc (eventTmpl A L g t (.barSyncN (.imm id) (.imm n) al)) e o) :
    e = ⟨pc, .bar id (some n) .sync⟩ := by
  have himm : ∀ x : Nat, x < 2 ^ 32 →
      readBits L g t 32 (Opnd.imm (x : Int)) = .ok (BitVec.ofNat 64 x) := by
    intro x hx
    simp only [readBits, truncBits]
    congr 1
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_ofNat]
    omega
  simp only [eventTmpl, barTmpl, himm id (by omega), himm n hn, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (show id < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show n < 2 ^ 64 by omega),
    show ¬ 16 ≤ id by omega, ↓reduceIte, hn32, hn0, hnb, or_self] at hf
  exact hf.1

/-! ## Mbarrier waits and arrivals -/

/-- A poll at a site where no assumption widens the scope reads the object and the parity of the
instruction. -/
theorem fires_wait_exact {p base : Nat} {off : Int} {par : Opnd} {acq : Bool}
    {sc : MbarScope} {o : Option TState} {m : Loc} {q : BitVec 64}
    (hA : A.any (·.clusterScopeMbar t.pc) = false)
    (hm : mbarLoc L g t base off = .ok m) (hq : readBits L g t 32 par = .ok q)
    (hf : Fires pc (eventTmpl A L g t (.mbarWait p base off par acq sc)) e o) :
    ∃ ok, e.kind = .wait m (q.toNat % 2) ok acq sc := by
  simp only [eventTmpl, widenMbarScope, hA, Bool.false_eq_true, ↓reduceIte, tmaTmpl, hm, hq,
    bind, Except.bind, pure, Except.pure, ofExec, Fires] at hf
  obtain ⟨ok, hk, -⟩ := hf
  exact ⟨ok, by rw [hk]⟩

/-- An arrival at a site where no assumption widens the scope names the object, byte count,
arrival count, release flag and scope of the instruction. -/
theorem fires_arrive_exact {base : Nat} {off : Int} {tx count : Opnd} {rel : Bool}
    {sc : MbarScope} {st : Option Nat} {o : Option TState} {m : Loc}
    {b n : BitVec 64} (hA : A.any (·.clusterScopeMbar t.pc) = false)
    (hm : mbarLoc L g t base off = .ok m) (hb : readBits L g t 32 tx = .ok b)
    (hn : readBits L g t 32 count = .ok n)
    (hf : Fires pc (eventTmpl A L g t (.mbarArrive base off tx count false rel sc st)) e o) :
    e.kind = .arrive m b.toNat n.toNat rel sc := by
  simp only [eventTmpl, widenMbarScope, hA, Bool.false_eq_true, ↓reduceIte, tmaTmpl, hm, hb, hn,
    bind, Except.bind, pure, Except.pure, ofExec] at hf
  simp only [Fires] at hf
  rw [hf.1]

/-- **A poll's template** is undefined behaviour or a wait on some object with a parity below 2. -/
theorem eventTmpl_mbarWait_cases {p b : Nat} {off : Int} {par : Opnd} {acq : Bool}
    {sc : MbarScope} :
    (∃ f, eventTmpl A L g t (.mbarWait p b off par acq sc) = .ub f) ∨
      ∃ m q k sc', q < 2 ∧
        eventTmpl A L g t (.mbarWait p b off par acq sc) = .wait m q k acq sc' := by
  simp only [eventTmpl, tmaTmpl, bind, Except.bind, pure, Except.pure]
  cases hm : mbarLoc L g t b off with
  | error f =>
    left
    simp only [ofExec, widenMbarScope, ite_self]
    exact ⟨f, rfl⟩
  | ok m =>
    cases hq : readBits L g t 32 par with
    | error f =>
      left
      simp only [ofExec, widenMbarScope, ite_self]
      exact ⟨f, rfl⟩
    | ok q =>
      right
      simp only [ofExec]
      cases acq <;> cases sc <;> simp only [widenMbarScope] <;> split_ifs <;>
        exact ⟨m, _, _, _, Nat.mod_lt _ (by decide), rfl⟩

end

end PTX.Kernels.InklingRelDecode.Proof.Export.V5Ops

end
end

/-! ## Common.Export.V5Facts -/

section

public section

/-! # Small execution and register facts, on V5

Flow-free statements of facts the exports read: undefined behaviour ends a thread's trace
(`ub_last`), a 32-bit register read of a `b32` value (`readBits_b32'`) and the lanes of a warp
(`lane_facts`). -/

namespace PTX.Kernels.InklingRelDecode.Proof.Export.V5Facts
open PTX PTX.V5

variable {K : Kernel} {A : List Assumption} {L : Launch} {g : Nat}

/-- **Undefined behaviour is the last event of its thread.** -/
theorem ub_last {mem0 : Mem0} {X : Execution} (hX : Consistent L K A mem0 X) {j k pc : Nat}
    {f : Fault} {e : Event} (hj : X.get (g, j) = some ⟨pc, .ub f⟩) (he : X.get (g, k) = some e) :
    k ≤ j := by
  obtain ⟨o, hr⟩ := hX.thr g (V5.Frame.lt_of_get hX he)
  have h1 := run_end_last hr hj (.inl ⟨f, rfl⟩)
  have h2 := (List.getElem?_eq_some_iff.mp he).1
  change k < (X.tr g).length at h2
  omega

/-- A 32-bit read of a register holding `b32 x`. -/
theorem readBits_b32' {t : TState} {r x : Nat} (hr : t.regs r = some (V5.Core.b32 x)) :
    readBits L g t 32 (.reg r) = .ok (truncBits 32 (BitVec.ofNat 64 x)) := by
  simp [readBits, readReg, hr, V5.Core.b32, bind, Except.bind, pure, Except.pure]

/-- **The lanes of the warp of a lane of warp `w`**: lane `i` of the warp is launched, of warp
`w`, in the same CTA, has lane index `i`, and is in the same warp. -/
theorem lane_facts {w : Nat} (hb : L.block % 32 = 0) (hg : g < L.threads)
    (hw : g % L.block / 32 = w) {i : Nat} (hi : i < 32) :
    let h := g - laneOf L g + i
    h < L.threads ∧ h % L.block / 32 = w ∧ h / L.block = g / L.block ∧
      laneOf L h = i ∧ SameWarp L g h := by
  intro h
  obtain ⟨hs, hl⟩ := Step.sameWarp_lane hb hg hi
  obtain ⟨⟨-, hh, hc⟩, hwarp⟩ := hs
  exact ⟨hh, hwarp ▸ hw, hc.symm, hl, ⟨⟨hg, hh, hc⟩, hwarp⟩⟩

end PTX.Kernels.InklingRelDecode.Proof.Export.V5Facts

end
end

/-! ## Common.Export.OpClass -/

section

public section

/-! # The instruction class of an event, on V5

An event that only one instruction class (`V5.EventClass`) fires comes from an instruction of
that class. With `V5.Domain.OpPcsFast` over `isClass`, a kind of event is placed at a listed
position. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Export.OpClass
open PTX PTX.V5

/-- The instructions of class `c`. -/
@[expose] def isClass (c : EventClass) (op : Op) : Bool := opEventClass op == c

/-- **The class of a fired event's instruction**: an event whose kind only class `c` fires (apart
from undefined behaviour) comes from an instruction of class `c`. -/
theorem isClass_of {A : List Assumption} {L : Launch} {g pc : Nat} {t : TState} {op : Op}
    {e : Event} {o : Option TState} {c : EventClass} (hf : Fires pc (eventTmpl A L g t op) e o)
    (hk : ∀ c', EventInClass c' e.kind → c' = c) : isClass c op = true := by
  simp [isClass, hk _ (fires_eventClass hf)]

/-- A Tensor Core MMA comes from an MMA instruction. -/
theorem tcMma_of {A : List Assumption} {L : Launch} {g pc : Nat} {t : TState} {op : Op}
    {e : Event} {o : Option TState} {dst : Nat} {sp : TcMma.OperandSpec} {acc : Bool}
    {mask : List Nat} (hf : Fires pc (eventTmpl A L g t op) e o)
    (hk : e.kind = .tc (.mma dst sp acc mask)) : isClass .tcMma op = true :=
  isClass_of hf fun c h => by rw [hk] at h; cases c <;> first | rfl | exact h.elim

/-- A Tensor Core commit comes from a commit instruction. -/
theorem tcCommit_of {A : List Assumption} {L : Launch} {g pc : Nat} {t : TState} {op : Op}
    {e : Event} {o : Option TState} {sp : TcCommit.Spec}
    (hf : Fires pc (eventTmpl A L g t op) e o)
    (hk : e.kind = .tc (.commit sp)) : isClass .tcCommit op = true :=
  isClass_of hf fun c h => by rw [hk] at h; cases c <;> first | rfl | exact h.elim

/-- A poll comes from an `mbarrier` wait instruction. -/
theorem wait_of {A : List Assumption} {L : Launch} {g pc : Nat} {t : TState} {op : Op}
    {e : Event} {o : Option TState} {m : Loc} {p : Nat} {ok acq : Bool} {sc : MbarScope}
    (hf : Fires pc (eventTmpl A L g t op) e o)
    (hk : e.kind = .wait m p ok acq sc) : isClass .wait op = true :=
  isClass_of hf fun c h => by rw [hk] at h; cases c <;> first | rfl | exact h.elim

/-- An election comes from an `elect.sync` instruction. -/
theorem elect_of {A : List Assumption} {L : Launch} {g pc : Nat} {t : TState} {op : Op}
    {e : Event} {o : Option TState} {mask inst lane : Nat}
    (hf : Fires pc (eventTmpl A L g t op) e o)
    (hk : e.kind = .elect mask inst lane) : isClass .elect op = true :=
  isClass_of hf fun c h => by rw [hk] at h; cases c <;> first | rfl | exact h.elim

end PTX.Kernels.InklingRelDecode.Proof.Export.OpClass

end
end

/-! ## Common.Export.V5Write -/

section

public section

/-! # A write carries as many bytes as its footprint, on V5

Flow-free statement of `fires_write_length`: every write but a `movmatrix` row store
(`sizedWrite`) carries as many bytes as its footprint. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Export.V5Write
open PTX PTX.V5.Domain

noncomputable section

/-- A stored value is as wide as the element the store writes (`storeValue`). -/
theorem storeValue_bytes {w : Nat} {v v' : Value} (h : storeValue w v = .ok v') :
    v'.bytes = w / 8 := by
  unfold storeValue at h
  split at h
  · rename_i hv
    simp only [pure, Except.pure, Except.ok.injEq] at h
    subst h
    exact hv
  · split at h
    · split at h
      · simp only [pure, Except.pure, Except.ok.injEq] at h
        subst h
        rfl
      · cases h
    · cases h

/-- A store writes a value as wide as its element also when the value comes from a read
(`storeValue`). -/
theorem bind_storeValue_bytes {w : Nat} {r : Exec Value} {v' : Value}
    (h : (r >>= storeValue w) = .ok v') : v'.bytes = w / 8 := by
  cases r with
  | error f => simp only [bind, Except.bind] at h; cases h
  | ok v => exact storeValue_bytes h

/-- Whether an instruction's writes are as wide as their footprint: every write but a `movmatrix`
row store, whose row is the 16 bytes of a shared memory row of registers a step of the warp fills
(`matrixMoveTmpl`). -/
@[expose] def sizedWrite : Op → Bool
  | .matrix m => match m.op with
    | .move mv => !mv.store
    | _ => true
  | _ => true

theorem storeTmpl_bytes {L : Launch} {g : Nat} {t : TState} {sp : Space} {w : Nat}
    {base : Nat} {off : Int} {srcs : List Opnd} {a : Acc} {bs : List Byte} {u : TState}
    (h : storeTmpl L g t sp w base off srcs = .write a bs u) :
    bs.length = a.size ∧ a.release = false := by
  unfold storeTmpl at h
  split at h
  · cases h
  · rename_i a' heq
    have hrel := (bind_elemAcc heq).1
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
        obtain ⟨rfl, rfl, -⟩ := h
        rename_i v _ hv
        exact ⟨by simpa [Value.toBytes] using bind_storeValue_bytes hv, rfl⟩

/-- The memory semantics an access adds to its element's footprint keep its size
(`MemAccess.semAcc`). -/
theorem semAcc_size (a : MemAccess) (acc : Acc) : (a.semAcc acc).size = acc.size := by
  cases h : a.sem <;> simp [MemAccess.semAcc, h]

/-- The footprint of an access located by `accessLoc` is one element wide. -/
theorem accessAcc_size {L : Launch} {g : Nat} {t : TState} {a : MemAccess} {acc : Acc}
    (h : accessAcc L g t a = .ok acc) : acc.size = a.elem.width / 8 := by
  have hmap : ∀ {α : Type} {f : α → Acc} {x : Exec α} {r : Acc}, f <$> x = .ok r →
      ∃ y, x = .ok y ∧ f y = r := by
    intro α f x r hx
    cases x with
    | error e => simp at hx
    | ok y => exact ⟨y, rfl, by simpa using hx⟩
  unfold accessAcc at h
  simp only [bind, Except.bind] at h
  repeat' (first | split at h | contradiction)
  obtain ⟨acc0, h0, he⟩ := hmap h
  unfold elemAcc at h0
  split at h0
  · cases h0
  · simp only [pure, Except.pure, Except.ok.injEq] at h0
    subst h0
    subst he
    simp only [semAcc_size]

/-- A write of an access located by `accessLoc`, or of a `st.bulk`, carries as many bytes as its
footprint, and releases only when it is a store with `.release` or `.acq_rel` semantics
(`MemAccess.semAcc`). -/
theorem accessTmpl_bytes {A : List Assumption} {L : Launch} {g : Nat} {t : TState}
    {ma : MemAccess} {a : Acc} {bs : List Byte} {u : TState}
    (h : accessTmpl A L g t ma = .write a bs u) :
    bs.length = a.size ∧
      (a.release = true ↔ ma.kind = .store ∧ (ma.sem = .release ∨ ma.sem = .acqRel)) := by
  unfold accessTmpl bulkInitTmpl at h
  dsimp only at h
  split at h
  · split at h
    · cases h
    · simp only [Tmpl.write.injEq] at h
      obtain ⟨rfl, rfl, -⟩ := h
      obtain hk : ma.kind = .bulkInit := by assumption
      exact ⟨by simp, by simp [hk]⟩
  · repeat' (first | split at h | cases h)
  · split at h
    · cases h
    · rename_i acc hacc
      repeat' (first | split at h | (cases h; done))
      simp only [Tmpl.write.injEq] at h
      obtain ⟨rfl, rfl, -⟩ := h
      rename_i v _ hv
      obtain ⟨acc0, he, -, hrel, -⟩ := accessAcc_semAcc hacc
      obtain hk : ma.kind = .store := by assumption
      refine ⟨by simpa [Value.toBytes, accessAcc_size hacc] using bind_storeValue_bytes hv, ?_⟩
      rw [← he]
      simpa [hk] using MemAccess.semAcc_release ma acc0 hrel
  · cases h

/-- **A write carries as many bytes as its footprint** (`sizedWrite`). -/
theorem fires_write_length {A : List Assumption} {L : Launch} {g : Nat} {t : TState} {op : Op}
    {pc : Nat} {e : Event} {o : Option TState} (hf : Fires pc (eventTmpl A L g t op) e o)
    {a : Acc} {bs : List Byte} (hk : e.kind = .wr a bs) (hs : sizedWrite op = true) :
    bs.length = a.size := by
  have hop := fires_write_op hf hk
  obtain ⟨epc, ek⟩ := e
  simp only at hk
  subst hk
  rcases fires_write_tmpl hf with ⟨u, hm⟩ | ⟨u, hm, ha⟩
  · cases op <;> simp only [writeOp, Bool.false_eq_true] at hop
    case mem ma =>
      simp only [eventTmpl, memTmpl] at hm
      split at hm
      · split at hm
        · have hk : ma.kind = .load := by assumption
          simp [hk] at hop
        · have hk : ma.kind = .load := by assumption
          simp [hk] at hop
        · simp only [releaseStoreTmpl] at hm
          split at hm
          · rename_i a0 bs0 t0 h0
            simp only [Tmpl.write.injEq] at hm
            obtain ⟨rfl, rfl, -⟩ := hm
            exact (storeTmpl_bytes h0).1
          · rename_i hne
            exact absurd hm (hne a bs u)
        · exact (storeTmpl_bytes hm).1
        · cases hk : ma.kind
          case store => exact (accessTmpl_bytes hm).1
          case bulkInit => exact (accessTmpl_bytes hm).1
          all_goals (simp only [accessTmpl, hk] at hm; repeat' (first | split at hm | cases hm))
      · exact absurd hm atomTmpl_noWrite
      · split at hm
        · exact (accessTmpl_bytes hm).1
        · cases hm
    case matrix m =>
      cases hmo : m.op
      case move mv =>
        simp only [hmo] at hop
        simp only [sizedWrite, hmo, Bool.not_eq_true'] at hs
        simp only [hop] at hs
        exact absurd hs (by simp)
      all_goals (simp only [hmo] at hop; cases hop)
    case tcAlloc group base off nc =>
      simp only [eventTmpl, tcTmpl, bind, Except.bind, pure, Except.pure, throw, throwThe,
        MonadExceptOf.throw] at hm
      repeat' (first | split at hm | simp [ofExec] at hm)
  · simp only [Fires, hm] at hf
    obtain ⟨col, -, he, -⟩ := hf
    simp only [Event.mk.injEq, Kind.wr.injEq] at he
    obtain ⟨-, h1, rfl⟩ := he
    rw [h1]
    simp [Value.toBytes, Value.bytes]

end

end PTX.Kernels.InklingRelDecode.Proof.Export.V5Write

end
end

/-! ## Common.Export.Mbar -/

section

public section
namespace PTX.Kernels.InklingRelDecode.Proof
open PTX MbarRow

structure MbarRows (Q : Params) (L : Launch) (X : Execution) : Prop where
  startup : MbarRow.Startup Q L X
  prologue : MbarRow.Prologue Q L X
  softmax : MbarRow.Softmax Q L X
  epilogue : MbarRow.Epilogue Q L X
  dispatch : MbarRow.Dispatch Q L X
  loader : MbarRow.Loader Q L X
  mma : MbarRow.Mma Q L X
  place : MbarRow.Place Q L X

inductive MbarUse (Q : Params) (L : Launch) (X : Execution) (g k : Nat)
    (e : Event) (l : Loc) : Prop where
  | startup (atPc : StartupAt L g e.pc) (use : StartupUse L X g k e l)
  | prologue (atPc : PrologueAt L g e.pc) (use : PrologueUse L X g k e l)
  | softmax (atPc : SoftmaxAt L g e.pc) (use : SoftmaxUse L X g k e l)
  | epilogue (atPc : EpilogueAt L g e.pc) (use : EpilogueUse L X g k e l)
  | dispatch (atPc : DispatchAt L g e.pc) (use : DispatchUse L X g k e l)
  | loader (atPc : LoaderAt L g e.pc) (use : LoaderUse Q L X g k e l)
  | mma (atPc : MmaAt L g e.pc) (use : MmaUse L X g k e l)

theorem mbar_use {Q : Params} {L : Launch} {X : Execution} {g k : Nat} {e : Event} {l : Loc}
    (rows : MbarRows Q L X) (hg : g < L.threads) (he : X.get (g,k) = some e)
    (hm : RowCert.MbarOf e l) : MbarUse Q L X g k e l := by
  rcases rows.place hg he hm with h | h | h | h | h | h | h
  · exact .startup h (rows.startup hg he h hm)
  · exact .prologue h (rows.prologue.2 hg he h hm)
  · exact .softmax h (rows.softmax hg he h hm)
  · exact .epilogue h (rows.epilogue hg he h hm)
  · exact .dispatch h (rows.dispatch hg he h hm)
  · exact .loader h (rows.loader hg he h hm)
  · exact .mma h (rows.mma hg he h hm)

end PTX.Kernels.InklingRelDecode.Proof

end
end
