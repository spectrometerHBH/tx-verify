-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.InklingRelDecode.Proof.Epilogue.Control.Machine
public import Kernels.InklingRelDecode.Proof.Lib.BarOne
public import Kernels.InklingRelDecode.Proof.Lib.TcDataEvent
public import Kernels.InklingRelDecode.Proof.Lib.RegLedger
public import Lemmas.Tmem.PairProtocol
public import Kernels.InklingRelDecode.Proof.Lib.BarSync
import Lemmas.Flow.TmemOperands
import Kernels.InklingRelDecode.Proof.Cert.Code5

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
open PTX PTX.Flow Control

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
open PTX PTX.Flow PTX.Proof Arith32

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
  unfold lead scmpi at h
  simp only [PTX.compare, andi, W, r32, truncBits, BitVec.toNat_ofNat] at h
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
open PTX PTX.Flow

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
