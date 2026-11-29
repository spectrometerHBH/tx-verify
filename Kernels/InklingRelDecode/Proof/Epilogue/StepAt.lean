-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.InklingRelDecode.Proof.Epilogue.Control.Machine
public import Kernels.InklingRelDecode.Proof.Iface.MbarRows
public import Kernels.InklingRelDecode.Proof.Epilogue.Steps.Base
public import Kernels.InklingRelDecode.Proof.Epilogue.Steps.Wait
import Kernels.InklingRelDecode.Flow.Code.Part040
import Lemmas.Flow.Ledger
import Lemmas.Flow.TcTmpl
import Lemmas.Flow.Events
import Kernels.InklingRelDecode.Proof.Epilogue.Steps.Load
import Kernels.InklingRelDecode.Proof.Epilogue.Steps.Exit

@[expose] public section
namespace PTX.Kernels.InklingRelDecode.Proof.Epilogue
open PTX PTX.Flow PTX.Proof Control

/-- The only mbarrier operation after the data-role handoff is the final O wait. -/
def ObjectEv (L : Launch) (g : Nat) (site : Site) (ev : Event) : Prop :=
  site = .wait → PTX.MbarRow.Wait ev (MbarRow.loc L g Iface.oFinal) 0

end PTX.Kernels.InklingRelDecode.Proof.Epilogue
end

public section
namespace PTX.Kernels.InklingRelDecode.Proof.Epilogue
open PTX PTX.Flow PTX.Proof Control

set_option maxRecDepth 100000
theorem object_shape {Q L m g ent v s t ins ev o} (hp : Pre Q L m)
    (ht : (code ent L g).AtD ⟨s,v⟩ t) (hc : kernel.code[s.pc]? = some ins)
    (hf : Fires s.pc (eventTmpl Assumptions.all L g t ins.op) ev o) : ObjectEv L g s ev := by
  rintro rfl
  obtain rfl := Option.some.inj (hc.symm.trans Flow.code_2565)
  obtain ⟨_,_,_,_,regs⟩ := ht
  have range := hp.sharedRange
  have align := hp.sharedAlignment
  have small : L.sharedBase + Iface.oFinal < 2^32 := by
    change L.sharedBase+213328 < 2^32
    unfold sharedBytes at range; omega
  have addr := holds_mem regs (mem_factsFrom (show 624 ∈ ctlLive 2565 by decide))
  change t.regs 624 = some (b32 ((L.sharedBase+Iface.oFinal)%2^32)) at addr
  rw [Nat.mod_eq_of_lt small] at addr
  have loc : mbarLoc L g t 624 0 = .ok (MbarRow.loc L g Iface.oFinal) := by
    apply mbarLoc_b32 addr small
    unfold Iface.oFinal; omega
  have par := holds_mem regs (mem_factsFrom (show 1760 ∈ ctlLive 2565 by decide))
  exact fires_wait_exact (by rfl) loc (readBits_b32 (a := 0) par (by decide)) hf

end PTX.Kernels.InklingRelDecode.Proof.Epilogue
end

public section
namespace PTX.Kernels.InklingRelDecode.Proof.Epilogue.Control
open PTX PTX.Flow PTX.Proof

theorem inv_next {e L g d dn ev} (hi : Inv e (g%L.block) d)
    (move : next e L g d ev=some (some dn)) : Inv e (g%L.block) dn := by
  obtain ⟨s,v⟩ := d
  cases s <;> simp only [next] at move
  all_goals repeat' split at move
  all_goals cases move
  all_goals first | trivial | exact hi.1 | exact first_inv .. | exact store_inv _ hi _

end PTX.Kernels.InklingRelDecode.Proof.Epilogue.Control
end

public section
namespace PTX.Kernels.InklingRelDecode.Proof.Epilogue.Control
open PTX PTX.Flow PTX.Proof

theorem stepAt {e L g} (d : D) : (code e L g).StepAtU d := by
  obtain ⟨s,v⟩ := d
  cases s with
  | wait => exact step_wait
  | shfl => exact step_shfl
  | load => exact step_load
  | waitLd => exact step_waitLd
  | lse => exact step_lse
  | store j => exact step_store j
  | join => exact step_join
  | setMax => exact step_setMax
  | roleWord => exact step_roleWord
  | sync1 => exact step_sync1
  | sync0 => exact step_sync0
  | dealloc => exact step_dealloc
  | exit => exact step_exit

end PTX.Kernels.InklingRelDecode.Proof.Epilogue.Control
end
