-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.InklingRelDecode.Assumptions
public import Kernels.InklingRelDecode.Proof.Iface.MbarRows.Base
import Kernels.InklingRelDecode.Proof.Common.RoleView.Prologue

namespace PTX.Kernels.InklingRelDecode.Proof.Prologue.Export
open PTX PTX.Frame

/-- A prologue barrier cannot belong to any later Softmax round. -/
public theorem preload_ordinal_bound {Q L m X g k pc cnt} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (get : X.IsBarrier (g,k) 0 cnt pc)
    (lo : 180≤pc) (hi : pc<574) :
    ((X.tr g).take k).countP (Execution.isBarId 0)≤3+5*Iface.preloadCount Q L (g/L.block) :=
  Common.RoleView.prologue_preload_ordinal_bound hp hX get lo hi

end PTX.Kernels.InklingRelDecode.Proof.Prologue.Export
