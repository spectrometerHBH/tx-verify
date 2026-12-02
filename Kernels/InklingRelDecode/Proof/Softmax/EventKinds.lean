-- SPDX-License-Identifier: Apache-2.0
-- domain: consistent
module

import Lemmas.Hw.Register.EventRegFrame
public import Lemmas.V5.Step.OutRun
import Tactics.KernelRfl
public import Kernels.InklingRelDecode.Proof.Iface.Objects

/-! ## Softmax.Ev -/

section

public section
namespace PTX.Kernels.InklingRelDecode.Proof.Softmax
open PTX Control MbarRow RowCert

/-- The three observable mbarrier shapes, indexed by the current loop iteration. -/
@[expose] def ObjectEv (L : Launch) (g i : Nat) (s : Site) (ev : Event) : Prop :=
  match s with
  | .waitS => Wait ev (loc L g (Iface.sReady (slot2 i))) (i/2%2)
  | .waitO => Wait ev (loc L g Iface.oDone) ((i+1)%2)
  | .arrive => Arrive ev (loc L g (Iface.pReady (slot2 i))) 0
  | _ => True

end PTX.Kernels.InklingRelDecode.Proof.Softmax

end
end
