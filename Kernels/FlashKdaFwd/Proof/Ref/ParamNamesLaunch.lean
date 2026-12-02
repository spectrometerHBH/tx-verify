-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.FlashKdaFwd.Proof.Ref.Thread_DataLib

/-! # Parameter names used to construct the launch facts -/

public section

namespace PTX.Kernels.FlashKdaFwd.Proof.Thread
open PTX PTX.Kernels.FlashKdaFwd

theorem paramName_12 : paramName 12 = param "12" := by param_name_eq
theorem paramName_13 : paramName 13 = param "13" := by param_name_eq
theorem paramName_16 : paramName 16 = param "16" := by param_name_eq

end PTX.Kernels.FlashKdaFwd.Proof.Thread
