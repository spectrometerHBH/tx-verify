-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.FlashKdaFwd.Proof.Ref.Thread_DataLib

/-! # Parameter names used to construct the launch facts -/

public section

namespace PTX.Kernels.FlashKdaFwd.Proof.Thread
open PTX PTX.Kernels.FlashKdaFwd

theorem paramName_0 : paramName 0 = param "0" := by param_name_eq
theorem paramName_10 : paramName 10 = param "10" := by param_name_eq
theorem paramName_11 : paramName 11 = param "11" := by param_name_eq

end PTX.Kernels.FlashKdaFwd.Proof.Thread
