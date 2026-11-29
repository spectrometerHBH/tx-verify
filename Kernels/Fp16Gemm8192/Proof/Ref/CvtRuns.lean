-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.Fp16Gemm8192.Proof.Ref.Pcs
public import Lemmas.Flow.Cvt
import Kernels.Fp16Gemm8192.Proof.Cert.Code1

public section

namespace PTX.Kernels.Fp16Gemm8192.Proof.Ref
open PTX PTX.Flow PTX.Kernels.Fp16Gemm8192.Flow

theorem cvtRuns_code :
    ∀ r ∈ Ref.refCvtRuns, PTX.Flow.CvtCode PTX.Kernels.Fp16Gemm8192.kernel r.1 r.2 := by
  intro r hr
  simp only [Ref.refCvtRuns, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl
  · exact ⟨code_751, code_752, code_753, code_754, code_755, code_756, code_757, code_758, trivial⟩
  · exact ⟨code_761, code_762, code_763, code_764, code_765, code_766, code_767, code_768, trivial⟩
  · exact ⟨code_771, code_772, code_773, code_774, code_775, code_776, code_777, code_778, trivial⟩
  · exact ⟨code_781, code_782, code_783, code_784, code_785, code_786, code_787, code_788, trivial⟩
  · exact ⟨code_791, code_792, code_793, code_794, code_795, code_796, code_797, code_798, trivial⟩
  · exact ⟨code_801, code_802, code_803, code_804, code_805, code_806, code_807, code_808, trivial⟩
  · exact ⟨code_811, code_812, code_813, code_814, code_815, code_816, code_817, code_818, trivial⟩
  · exact ⟨code_821, code_822, code_823, code_824, code_825, code_826, code_827, code_828, trivial⟩
  · exact ⟨code_831, code_832, code_833, code_834, code_835, code_836, code_837, code_838, trivial⟩
  · exact ⟨code_841, code_842, code_843, code_844, code_845, code_846, code_847, code_848, trivial⟩
  · exact ⟨code_851, code_852, code_853, code_854, code_855, code_856, code_857, code_858, trivial⟩
  · exact ⟨code_861, code_862, code_863, code_864, code_865, code_866, code_867, code_868, trivial⟩
  · exact ⟨code_871, code_872, code_873, code_874, code_875, code_876, code_877, code_878, trivial⟩
  · exact ⟨code_881, code_882, code_883, code_884, code_885, code_886, code_887, code_888, trivial⟩
  · exact ⟨code_891, code_892, code_893, code_894, code_895, code_896, code_897, code_898, trivial⟩
  · exact ⟨code_901, code_902, code_903, code_904, code_905, code_906, code_907, code_908, trivial⟩

end PTX.Kernels.Fp16Gemm8192.Proof.Ref
