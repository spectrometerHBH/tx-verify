-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.FlashKdaFwd.Proof.Ref.Thread_DataLib

/-! # Parameter names for tensor maps in the specification -/

public section

namespace PTX.Kernels.FlashKdaFwd.Proof.Ref
open PTX PTX.Kernels.FlashKdaFwd PTX.Kernels.FlashKdaFwd.Proof.Thread

theorem paramName_1 : paramName 1 = param "1" := by param_name_eq
theorem paramName_2 : paramName 2 = param "2" := by param_name_eq
theorem paramName_3 : paramName 3 = param "3" := by param_name_eq
theorem paramName_4 : paramName 4 = param "4" := by param_name_eq
theorem paramName_5 : paramName 5 = param "5" := by param_name_eq
theorem paramName_6 : paramName 6 = param "6" := by param_name_eq
theorem paramName_7 : paramName 7 = param "7" := by param_name_eq
theorem paramName_8 : paramName 8 = param "8" := by param_name_eq
theorem paramName_9 : paramName 9 = param "9" := by param_name_eq

end PTX.Kernels.FlashKdaFwd.Proof.Ref
