-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.InklingRelDecode.Proof.Contracts
public import Kernels.InklingRelDecode.Proof.Ref.Epilogue
public import Kernels.InklingRelDecode.Spec
public import Lemmas.V5.Core.Exec
public import Kernels.InklingRelDecode.Proof.Lib.Word32
public import Kernels.InklingRelDecode.Proof.Lib.Strict5
public import Kernels.InklingRelDecode.Proof.Iface.Objects
public import Lemmas.V5.Machine
public import Kernels.InklingRelDecode.Proof.Lib.RescaleSkip
public import Kernels.InklingRelDecode.Proof.Lib.TcOperands
public import Lemmas.Tmem.PairProtocol
public import Kernels.InklingRelDecode.Proof.Lib.Frame5

/-! ## Epilogue.Sites -/

section

public section
namespace PTX.Kernels.InklingRelDecode.Proof.Epilogue
open PTX


@[expose] def allSites : List Site :=
  [.wait,.shfl,.load,.waitLd,.lse] ++ (List.finRange 64).map Site.store ++
    [.join,.setMax,.roleWord,.sync1,.sync0,.dealloc,.exit]

theorem sites_nodup : (allSites.map Site.pc).Nodup := by decide +kernel

theorem Site.pc_range (s : Site) : 2565≤s.pc ∧ s.pc≤2855 := by
  cases s <;> first | decide | (rename_i k; revert k; decide +kernel)

end PTX.Kernels.InklingRelDecode.Proof.Epilogue

end
end

/-! ## Epilogue.Control.Machine -/

section

public section
namespace PTX.Kernels.InklingRelDecode.Proof.Epilogue.Control
open PTX.V5.Core (b32 b64)
open PTX PTX.Proof Loader.Word32

/-- The float payloads affect neither the store guards nor the mbarrier row. The O load
address, allocation word and final barrier remain live, and so do the registers the store
addresses are computed from and the addresses themselves. -/
@[expose] def ctl (r : Nat) : Bool :=
  r ∈ [3,173,174,175,176,462,463,464,478,491,496,497,533,610,624,1760,1827,1828,1829,1830,
    1896,1897,1898,1899,1900,1956,2023,2024,2379,2444,2445] || (2380 ≤ r && r ≤ 2443)

theorem bitsOf_eq_regBits (v : Value) : bitsOf v = (Ref.Mma.wordBits v) := by
  cases v <;> rfl

@[expose] noncomputable def Entry.firstToken (e : Entry) := (Lib.word e.firstWord).toNat

@[expose] def u32 (n : Nat) := b32 (n % 2^32)
@[expose] def u64 (n : Nat) := b64 (n % 2^64)
export Lib (sx)

/-- The tile index of a thread: `(first + tokens * split + token) * 12 + head`, as a word. -/
@[expose] noncomputable def Entry.tile (e : Entry) (t : Nat) :=
  ((e.firstToken + (e.tokens * e.split + token t)) * 12 + (e.head + headInGroup t)) % 2^32

/-- The address of the first word of the output row, and of the thread's column. -/
@[expose]
noncomputable def Entry.rowAddr (e : Entry) (t : Nat) := e.outBase + sx (e.tile t * 128 % 2^32) * 4

@[expose] noncomputable def scalarValue (e : Entry) (L : Launch) (g : Nat) (r : Nat) : Value :=
  let t := g%L.block
  match r with
  | 3 => .pred (decide (t<32)) | 173 => .pred e.skip | 175 => .pred e.valid
  | 478 => b32 e.split | 496 => b32 (token t) | 497 => u32 (e.head + headInGroup t)
  | 533 => b32 e.tokens | 610 => e.firstWord | 1956 => b64 (t/16%2*64)
  | 2023 => b64 e.outBase | 2024 => b64 e.lseBase
  | 1896 => u32 (e.tokens * e.split + token t)
  | 1897 => u32 (e.firstToken + (e.tokens * e.split + token t))
  | 1898 => b32 (e.tile t) | 1900 => u32 (e.tile t * 128)
  | 2379 => u64 (e.lseBase + sx (e.tile t) * 4) | 2444 => u64 (e.rowAddr t)
  | 2445 => u64 (t/16%2*64*4)
  | 174 => .pred (lead t && e.valid) | 176 => .pred (lead t)
  | 462 => b32 t | 463 => e.base | 464 => b32 (t/32)
  | 491 => Lib.addBase e.base 256 | 624 => b32 ((L.sharedBase+Iface.oFinal)%2^32)
  | 1760 => b32 0 | 1899 => .bits 32 (andi (BitVec.ofNat 64 t) 16)
  | _ => if 2380 ≤ r ∧ r ≤ 2443 then u64 (e.rowAddr t + t/16%2*256 + 4*(r-2380)) else b32 0

@[expose]
noncomputable def valueOf (e : Entry) (L : Launch) (g : Nat) (v : Value) (r : Nat) : Value :=
  let b := (Lib.word v).toNat
  if r = 1827 then Lib.addBase (Lib.addBase e.base 256) (b%4*2^21)
  else if r = 1828 then v
  else if r = 1829 then b32 (b*2^21%2^32)
  else if r = 1830 then b32 (b%4*2^21)
  else scalarValue e L g r

theorem first_inv (e : Entry) (t : Nat) (v : Value) : Inv e t ⟨firstStore e.valid (lead t),v⟩ := by
  unfold firstStore; split_ifs <;> trivial

theorem store_inv {e : Entry} {t : Nat} (v : Value) (h : e.valid=true) (n : Nat) :
    Inv e t ⟨storeAt n,v⟩ := by
  unfold storeAt; split <;> first | exact h | trivial

theorem inv_next {e L g d dn ev} (hi : Inv e (g%L.block) d)
    (move : next e L g d ev=some (some dn)) : Inv e (g%L.block) dn := by
  obtain ⟨s,v⟩ := d
  cases s <;> simp only [next] at move
  all_goals repeat' split at move
  all_goals cases move
  all_goals first | trivial | exact hi.1 | exact first_inv .. | exact store_inv _ hi _

end PTX.Kernels.InklingRelDecode.Proof.Epilogue.Control

end
end

/-! ## Epilogue.Ledger -/

section

public section
namespace PTX.Kernels.InklingRelDecode.Proof.Epilogue
open PTX PTX.Proof Control

/-- The number of successful final polls in this lane's prefix. -/
@[expose] def polls (d : D) : Nat := if d.site = .wait then 0 else 1

end PTX.Kernels.InklingRelDecode.Proof.Epilogue
end

public section
namespace PTX.Kernels.InklingRelDecode.Proof.Epilogue
open PTX PTX.Proof Control

@[expose] def Ref (d : D) (n : Nat) : Prop := n = polls d

theorem ref_init : Ref {} 0 := rfl

end PTX.Kernels.InklingRelDecode.Proof.Epilogue
end

public section
namespace PTX.Kernels.InklingRelDecode.Proof.Epilogue
open PTX PTX.Proof Control

theorem final_only (s : Site) (h : s ≠ .wait) : s.pc ≠ 2565 := by
  cases s <;> first | contradiction | decide | (rename_i j; revert j; decide +kernel)

theorem bump_away {ev : Event} (hp : ev.pc ≠ 2565) : V5.okPollAt 2565 ev = false := by
  obtain ⟨p,k⟩ := ev
  cases k <;> try rfl
  rename_i _ _ ok _ _
  cases ok <;> simp_all [V5.okPollAt]

end PTX.Kernels.InklingRelDecode.Proof.Epilogue
end

public section
namespace PTX.Kernels.InklingRelDecode.Proof.Epilogue
open PTX PTX.Proof Control

private theorem stores_past (n : Nat) : storeAt n ≠ .wait := by
  unfold storeAt; split <;> nofun

private theorem gate_past (a b : Bool) : firstStore a b ≠ .wait := by
  cases a <;> cases b <;> decide

theorem ref_next {ent L g d dn ev n} (ref : Ref d n) (pc : ev.pc = d.site.pc)
    (hn : Control.next ent L g d ev = some (some dn)) :
    Ref dn (n+(V5.okPollAt 2565 ev).toNat) := by
  obtain ⟨s,v⟩ := d
  obtain rfl := ref
  by_cases h : s=.wait
  · subst s
    obtain ⟨p,k⟩ := ev
    cases pc
    simp only [Control.next] at hn
    split at hn <;> try contradiction
    rename_i _ _ _ ok _ _
    cases ok <;> cases hn
    · rfl
    · cases ent.skip <;> simp [Ref,polls,V5.okPollAt,gate_past]
  · have off := bump_away (pc ▸ final_only s h)
    simp only [Ref,polls,off,Bool.toNat_false,Nat.add_zero,ite_eq_right h]
    cases s <;> try contradiction
    all_goals simp only [Control.next] at hn
    all_goals repeat' split at hn
    all_goals try contradiction
    all_goals cases hn
    all_goals simp [gate_past,stores_past]

end PTX.Kernels.InklingRelDecode.Proof.Epilogue
end

public section
namespace PTX.Kernels.InklingRelDecode.Proof.Epilogue
open PTX Control

/-- The output words occupy consecutive positions between the optional LSE store and the join. -/
@[expose] def Site.position : Site → Nat
  | .wait => 0 | .shfl => 1 | .load => 2 | .waitLd => 3 | .lse => 4
  | .store j => 5+j.val | .join => 69 | .setMax => 70 | .roleWord => 71
  | .sync1 => 72 | .sync0 => 73 | .dealloc => 74 | .exit => 75

@[expose] def measure (d : D) := 75-d.site.position

theorem position_bound (s : Site) : s.position ≤ 75 := by
  cases s <;> simp only [Site.position] <;> omega

theorem measure_bound (d : D) : measure d ≤ 75 := Nat.sub_le ..

end PTX.Kernels.InklingRelDecode.Proof.Epilogue
end

public section
namespace PTX.Kernels.InklingRelDecode.Proof.Epilogue
open PTX Control

@[expose] def startTime := Lib.Slots.finish
@[expose] def time (d : D) := startTime + 4*d.site.position

theorem time_floor (d : D) : 2 ≤ time d :=
  Nat.le_trans (by decide : 2 ≤ startTime) (Nat.le_add_right ..)

theorem final_wait_time (v : Value) : time ⟨.wait,v⟩ = Lib.Slots.finalWait :=
  Nat.add_zero Lib.Slots.finish

theorem final_bar_times (v : Value) :
    time ⟨.join,v⟩ = startTime+276 ∧ time ⟨.sync1,v⟩ = startTime+288 ∧
      time ⟨.sync0,v⟩ = startTime+292 := ⟨rfl,rfl,rfl⟩

end PTX.Kernels.InklingRelDecode.Proof.Epilogue
end

public section
namespace PTX.Kernels.InklingRelDecode.Proof.Epilogue
open PTX Control

private theorem store_after (j : Fin 64) : (Site.store j).position < (storeAt (j.val+1)).position :=
  (by decide +kernel : ∀ k : Fin 64, (Site.store k).position < (storeAt (k.val+1)).position) j

private theorem gate_after (a b : Bool) : 3 < (firstStore a b).position := by
  cases a <;> cases b <;> decide

theorem measure_next {e L g d dn ev} (h : Control.next e L g d ev = some (some dn)) :
    measure dn + ev.counts.toNat ≤ measure d := by
  have cnt : ev.counts.toNat ≤ 1 := by cases ev.counts <;> decide
  have bound := position_bound dn.site
  obtain ⟨s,v⟩ := d
  cases s with
  | wait =>
    obtain ⟨p,k⟩ := ev
    cases k with
    | wait l q ok a sc =>
      cases ok <;> cases h
      · exact Nat.le_refl _
      · change 75-(if e.skip then firstStore e.valid (lead (g%L.block)) else Site.shfl).position
            + 1 ≤ 75
        split
        · have lo := gate_after e.valid (lead (g%L.block)); omega
        · decide
    | _ => cases h
  | store j =>
    cases h
    have lt := store_after j
    change 75-(storeAt (j.val+1)).position+_ ≤ 75-(Site.store j).position
    have bd := position_bound (storeAt (j.val+1)); omega
  | waitLd =>
    cases h
    have lo := gate_after e.valid (lead (g%L.block))
    change 75-(firstStore e.valid (lead (g%L.block))).position+_ ≤ 72
    omega
  | sync0 =>
    cases h
    unfold measure
    split <;> simp only [Site.position] <;> omega
  | shfl =>
    simp only [Control.next] at h
    split at h <;> try contradiction
    cases h
    change 73+_ ≤ 74; omega
  | exit => cases h
  | _ =>
    cases h
    simp only [measure,Site.position]
    omega

end PTX.Kernels.InklingRelDecode.Proof.Epilogue
end

end

/-! ## Epilogue.Meta -/

section

public section
namespace PTX.Kernels.InklingRelDecode.Proof.Epilogue
open PTX Control

/-- The epilogue enters at phase two and publishes the exit word during phase three. -/
@[expose] def publicationPhase : Site → Nat
  | .setMax | .roleWord | .sync1 => 3
  | .sync0 | .dealloc | .exit => 4
  | _ => 2

private theorem site_hit_pub (s : Site) :
    s.pc ∈ Lib.barOneSites ↔ s = .join ∨ s = .sync1 := by
  cases s <;> first | decide | (rename_i j; revert j; decide +kernel)

/-- A continuing epilogue step counts the two whole-CTA barriers. -/
theorem publication_next {entry L g d ev dn}
    (hn : Control.next entry L g d ev = some (some dn)) :
    publicationPhase dn.site = publicationPhase d.site +
      (if d.site.pc ∈ Lib.barOneSites then 1 else 0) := by
  simp only [site_hit_pub]
  obtain ⟨s,v⟩ := d
  cases s <;> simp only [Control.next,firstStore,storeAt] at hn
  all_goals repeat' split at hn
  all_goals cases hn
  all_goals rfl

end PTX.Kernels.InklingRelDecode.Proof.Epilogue
end

public section

/-! # The broadcast word of the epilogue

The epilogue shuffles the warp index once, unless the launch has no block (`Entry.skip`), and
holds the word it receives at the load. A step into the load is the shuffle's, the sites before
the shuffle are the wait and the shuffle itself, and every other site follows the shuffle or the
skip. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Epilogue
open _root_.PTX.Kernels.InklingRelDecode.Proof.Epilogue.Control

/-- The sites after the epilogue's shuffle, or that skip it. -/
@[expose] def pastShfl : Site → Bool
  | .wait | .shfl => false
  | _ => true

theorem held_next {e L g d ev dn} (step : Control.next e L g d ev = some (some dn)) :
    (dn.site = .load → d.site = .shfl ∧ ∃ m a b c ok, ev.kind = .shfl m a b c dn.received ok) ∧
    ((dn.site = .wait ∨ dn.site = .shfl) → d.site = .wait) ∧
    (pastShfl dn.site = true → pastShfl d.site = true ∨ d.site = .shfl ∨
      (d.site = .wait ∧ e.skip = true)) := by
  obtain ⟨s,v⟩ := d
  cases s <;> simp only [Control.next,firstStore,storeAt] at step
  all_goals repeat' split at step
  all_goals cases step
  all_goals simp_all [pastShfl]

end PTX.Kernels.InklingRelDecode.Proof.Epilogue
end

public section

/-! # The `tcgen05` data events of the epilogue

The epilogue loads the O tile (`tcgen05.ld` at pc 2607 and its wait at pc 2608) unless the launch
has no block (`Entry.skip`). `epiCount skip s P` is the number of events at the data position `P`
before the thread at site `s`. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Epilogue
open _root_.PTX.Kernels.InklingRelDecode.Proof.Epilogue.Control

/-- The sites after the O load. -/
@[expose] def afterLoad : Site → Bool
  | .wait | .shfl | .load => false
  | _ => true

/-- The sites after the wait for the O load. -/
@[expose] def afterWaitLd : Site → Bool
  | .wait | .shfl | .load | .waitLd => false
  | _ => true

/-- The number of events at the data position `P` before site `s`. -/
@[expose] def epiCount (skip : Bool) (s : Site) (P : Nat) : Nat :=
  if skip then 0
  else if P = 2607 then (afterLoad s).toNat
  else if P = 2608 then (afterWaitLd s).toNat
  else 0

/-- The load's sites are reached only when the load is not skipped. -/
@[expose]
def Live (e : Entry) (s : Site) : Prop := (s = .shfl ∨ s = .load ∨ s = .waitLd) → e.skip = false

theorem count_next {e L g d ev dn} (P : Nat) (hP : P = 2607 ∨ P = 2608) (live : Live e d.site)
    (step : Control.next e L g d ev = some (some dn)) :
    epiCount e.skip dn.site P = epiCount e.skip d.site P + (d.site.pc == P).toNat ∧
      Live e dn.site := by
  obtain ⟨s,v⟩ := d
  unfold Live at live ⊢
  cases s <;> simp only [Control.next,firstStore,storeAt] at step
  all_goals repeat' split at step
  all_goals cases step
  all_goals simp only [epiCount,afterLoad,afterWaitLd,Site.pc] at live ⊢
  all_goals rcases hP with rfl|rfl
  all_goals simp (config := {decide := true}) at live ⊢
  all_goals first | omega | (simp only [storePc]; omega) | simp_all

end PTX.Kernels.InklingRelDecode.Proof.Epilogue
end

public section
namespace PTX.Kernels.InklingRelDecode.Proof.Epilogue
open PTX Control

/-- The epilogue enters with two requests made and makes the third at its `setMax`. -/
@[expose] def requestPhase : Site → Nat
  | .roleWord | .sync1 | .sync0 | .dealloc | .exit => 3
  | _ => 2

private theorem site_hit_Requests (s : Site) : s.pc ∈ Lib.requestPcs ↔ s = .setMax := by
  cases s <;> first | decide | (rename_i j; revert j; decide +kernel)

/-- A continuing epilogue step counts the request. -/
theorem request_next {entry L g d ev dn}
    (hn : Control.next entry L g d ev = some (some dn)) :
    requestPhase dn.site = requestPhase d.site +
      (if d.site.pc ∈ Lib.requestPcs then 1 else 0) := by
  simp only [site_hit_Requests]
  obtain ⟨s,v⟩ := d
  cases s <;> simp only [Control.next,firstStore,storeAt] at hn
  all_goals repeat' split at hn
  all_goals cases hn
  all_goals rfl

end PTX.Kernels.InklingRelDecode.Proof.Epilogue
end

public section
namespace PTX.Kernels.InklingRelDecode.Proof.Epilogue
open PTX PTX.Proof Control

section
variable {A : List Assumption} {L : Launch} {g : Nat} {t : TState} {pc : Nat} {e : Event}

/-- The deallocation frees the column and the count of its operands. -/
private theorem fires_tcDealloc_at {o : Option TState} {group : CtaGroup} {ta nc : Opnd}
    {a n : BitVec 64}
    (ha : readBits L g t 32 ta = .ok a) (hn : readBits L g t 32 nc = .ok n)
    (hf : Fires pc (eventTmpl A L g t (.tcDealloc group ta nc)) e o)
    {grp : CtaGroup} {dst : Option Loc} {act : Tmem.Request}
    (hk : e.kind = .tc (.resource grp dst act)) :
    grp = group ∧ dst = none ∧ act = .dealloc a.toNat n.toNat := by
  simp only [eventTmpl, tcTmpl, ha, hn, bind, Except.bind, pure, Except.pure] at hf
  obtain ⟨epc, ek⟩ := e
  simp only at hk
  subst hk
  split_ifs at hf
  all_goals simp only [ofExec, Fires, throw, throwThe, MonadExceptOf.throw] at hf
  all_goals first
    | (simp at hf; done)
    | (simp only [Event.mk.injEq, Kind.tc.injEq, TcKind.resource.injEq] at hf
       obtain ⟨⟨-, rfl, rfl, rfl⟩, -⟩ := hf
       exact ⟨rfl, rfl, rfl⟩)

/-- A deallocation's operation frees the column and the count its operands hold. -/
private theorem fires_tcDealloc_ops {o : Option TState} {group : CtaGroup} {ta nc : Opnd}
    (hf : Fires pc (eventTmpl A L g t (.tcDealloc group ta nc)) e o)
    {grp : CtaGroup} {dst : Option Loc} {act : Tmem.Request}
    (hk : e.kind = .tc (.resource grp dst act)) :
    ∃ a n, readBits L g t 32 ta = .ok a ∧ readBits L g t 32 nc = .ok n ∧
      act = .dealloc a.toNat n.toNat := by
  cases ha : readBits L g t 32 ta with
  | error f =>
    simp only [eventTmpl, tcTmpl, ha, bind, Except.bind] at hf
    obtain ⟨epc, ek⟩ := e
    simp only at hk
    subst hk
    split_ifs at hf <;> simp [ofExec, Fires, throw, throwThe, MonadExceptOf.throw] at hf
  | ok a =>
  cases hn : readBits L g t 32 nc with
  | error f =>
    simp only [eventTmpl, tcTmpl, ha, hn, bind, Except.bind] at hf
    obtain ⟨epc, ek⟩ := e
    simp only at hk
    subst hk
    split_ifs at hf <;> simp [ofExec, Fires, throw, throwThe, MonadExceptOf.throw] at hf
  | ok n => exact ⟨a, n, rfl, rfl, (fires_tcDealloc_at ha hn hf hk).2.2⟩

end

/-- Every observed deallocation frees exactly 512 columns in group one.
Its starting column is supplied by the recorded allocation word. -/
theorem dealloc_kind {L g t o grp dst act} {ev : Event}
    (fire : Fires 2851
      (eventTmpl Assumptions.all L g t (.tcDealloc .one (.reg 463) (.imm 512))) ev o)
    (kind : ev.kind=.tc (.resource grp dst act)) :
    ∃ a, grp=.one ∧ dst=none ∧ act=.dealloc a.toNat 512 ∧
      readBits L g t 32 (.reg 463)=.ok a := by
  obtain ⟨a,n,addr,size,req⟩ := fires_tcDealloc_ops fire kind
  have imm : readBits L g t 32 (.imm 512)=.ok (512 : BitVec 64) := rfl
  obtain rfl := Except.ok.inj (size.symm.trans imm)
  obtain ⟨one,none,-⟩ := fires_tcDealloc_at addr size fire kind
  exact ⟨a,one,none,req,addr⟩

/-- A lane of warp zero can only reach its return by consuming the deallocation. -/
theorem exit_count {e L g d ev sn} (low : g%L.block<32)
    (step : Control.next e L g d ev=some (some sn)) :
    (decide (sn.site.pc=2855)).toNat =
      (decide (d.site.pc=2855)).toNat+(decide (d.site.pc=2851)).toNat := by
  have pcs (s : Site) : (s.pc=2855 ↔ s=.exit) ∧ (s.pc=2851 ↔ s=.dealloc) := by
    cases s <;> repeat' first | decide +kernel | (rename_i j; revert j)
  simp only [(pcs _).1,(pcs _).2]
  obtain ⟨s,v⟩ := d
  cases s <;> simp only [Control.next,low,ite_true,firstStore,storeAt] at step
  all_goals repeat' split at step
  all_goals cases step
  all_goals rfl

end PTX.Kernels.InklingRelDecode.Proof.Epilogue
end

public section
namespace PTX.Kernels.InklingRelDecode.Proof.Epilogue
open PTX Control

theorem final_step {entry L g d ev dn} (hn : Control.next entry L g d ev = some (some dn)) :
    Lib.afterFinal dn.site.pc = Lib.afterFinal d.site.pc + (Lib.finalSync d.site.pc).toNat := by
  have last (s : Site) : Lib.finalSync s.pc = decide (s=.sync0) := by
    cases s <;> repeat' first | decide +kernel | (rename_i j; revert j)
  have post (s : Site) : Lib.afterFinal s.pc = (decide (s=.dealloc ∨ s=.exit)).toNat := by
    cases s <;> repeat' first | decide +kernel | (rename_i j; revert j)
  simp only [last,post]
  obtain ⟨s,v⟩ := d
  cases s <;> simp only [Control.next,firstStore,storeAt] at hn
  all_goals repeat' split at hn
  all_goals cases hn
  all_goals rfl

end PTX.Kernels.InklingRelDecode.Proof.Epilogue
end

public section
namespace PTX.Kernels.InklingRelDecode.Proof.Epilogue.Control
open PTX PTX.Proof Loader.Word32

/-- The register of the output word `j` holds the row address plus the column offset. -/
theorem valueOf_word {e : Entry} {L : Launch} {g : Nat} {v : Value} {j : Nat} (hj : j < 64) :
    valueOf e L g v (2380+j) =
      u64 (e.rowAddr (g%L.block) + g%L.block/16%2*256 + 4*j) := by
  have h1 : 2380 + j ≠ 1827 := by omega
  have h2 : 2380 + j ≠ 1828 := by omega
  have h3 : 2380 + j ≠ 1829 := by omega
  have h4 : 2380 + j ≠ 1830 := by omega
  simp only [valueOf, h1, h2, h3, h4, ↓reduceIte]
  unfold scalarValue
  split <;> try (exfalso; omega)
  all_goals (rename_i hne; simp only [show 2380 ≤ 2380 + j ∧ 2380 + j ≤ 2443 by omega, and_self,
    ↓reduceIte, Nat.add_sub_cancel_left])

/-- The register of the LSE store holds the address of the thread's row. -/
theorem valueOf_lse {e : Entry} {L : Launch} {g : Nat} {v : Value} :
    valueOf e L g v 2379 = u64 (e.lseBase + sx (e.tile (g%L.block)) * 4) := rfl

/-- The lane that stores the LSE is in the low half of its row's pair. -/
theorem lead_bit {t : Nat} (h : lead t = true) : t / 16 % 2 = 0 := by
  unfold lead at h
  simp only [PTX.compare, truncBits, BitVec.toNat_ofNat] at h
  have h' := of_decide_eq_true h
  have e0 : (BitVec.ofInt 64 0).toNat = 0 := by decide
  have e16 : (BitVec.ofInt 64 16).toNat = 16 := by decide
  rw [e0, e16] at h'
  simp only [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.zero_mod, Int.natCast_inj] at h'
  have a1 : t % 2^64 % 2^32 % 2^64 = t % 2^32 := by omega
  have a2 : 16 % 2^32 % 2^64 = 16 := by norm_num
  rw [a1, a2] at h'
  have le : (t % 2^32 &&& 16) ≤ 16 := Nat.and_le_right
  rw [Nat.mod_eq_of_lt (by omega : (t % 2^32 &&& 16) < 2^32),
    Nat.mod_eq_of_lt (by omega : (t % 2^32 &&& 16) < 2^64)] at h'
  have h2 := Nat.testBit_and (t % 2^32) 16 4
  rw [h'] at h2
  have h3 : Nat.testBit (t % 2^32) 4 = false := by
    have : Nat.testBit 16 4 = true := by decide
    rw [this] at h2
    simpa using h2.symm
  rw [Nat.testBit_eq_decide_div_mod_eq] at h3
  simp only [decide_eq_false_iff_not] at h3
  have : t % 2^32 / 2^4 % 2 = t / 16 % 2 := by omega
  omega
end PTX.Kernels.InklingRelDecode.Proof.Epilogue.Control
end

section
namespace PTX.Kernels.InklingRelDecode.Proof.Epilogue.Control
open PTX

/-- No event payload stops an active Epilogue fragment. -/
public theorem no_stop {ent L g d e} :
    next ent L g d e ≠ some none := by
  intro stop
  cases hs : d.site <;> simp only [next,hs] at stop
  all_goals repeat' first | (solve | cases stop) | split at stop

end PTX.Kernels.InklingRelDecode.Proof.Epilogue.Control
end

public section
namespace PTX.Kernels.InklingRelDecode.Proof.Epilogue
open PTX Control

theorem reg_ledger (s : Site) :
    Lib.ledgerOk s.pc (publicationPhase s) (requestPhase s) = true := by
  cases s <;> repeat' first | decide +kernel | (rename_i j; revert j)

theorem request_group (s : Site) (h : s.pc ∈ Lib.requestPcs) : Lib.dataReq s.pc = true := by
  revert h
  cases s <;> repeat' first | decide +kernel | (rename_i j; revert j)

end PTX.Kernels.InklingRelDecode.Proof.Epilogue
end

end
