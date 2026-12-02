-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.TmlFa4Fwd.Data.Decoded

@[expose] public section

/-! Generated instruction data for the Shard4 certificate. -/

namespace PTX.Kernels.TmlFa4Fwd.Proof.Cert.Shard4
open PTX

abbrev basePc : Nat := 3104

def shardCode : List Instr := PTX.Kernels.TmlFa4Fwd.Decoded.code97 ++
    PTX.Kernels.TmlFa4Fwd.Decoded.code98 ++ PTX.Kernels.TmlFa4Fwd.Decoded.code99 ++
    PTX.Kernels.TmlFa4Fwd.Decoded.code100 ++ PTX.Kernels.TmlFa4Fwd.Decoded.code101 ++
    PTX.Kernels.TmlFa4Fwd.Decoded.code102 ++ PTX.Kernels.TmlFa4Fwd.Decoded.code103 ++
    PTX.Kernels.TmlFa4Fwd.Decoded.code104 ++ PTX.Kernels.TmlFa4Fwd.Decoded.code105 ++
    PTX.Kernels.TmlFa4Fwd.Decoded.code106 ++ PTX.Kernels.TmlFa4Fwd.Decoded.code107 ++
    PTX.Kernels.TmlFa4Fwd.Decoded.code108 ++ PTX.Kernels.TmlFa4Fwd.Decoded.code109 ++
    PTX.Kernels.TmlFa4Fwd.Decoded.code110 ++ PTX.Kernels.TmlFa4Fwd.Decoded.code111 ++
    PTX.Kernels.TmlFa4Fwd.Decoded.code112 ++ PTX.Kernels.TmlFa4Fwd.Decoded.code113 ++
    PTX.Kernels.TmlFa4Fwd.Decoded.code114 ++ PTX.Kernels.TmlFa4Fwd.Decoded.code115 ++
    PTX.Kernels.TmlFa4Fwd.Decoded.code116 ++ PTX.Kernels.TmlFa4Fwd.Decoded.code117 ++
    PTX.Kernels.TmlFa4Fwd.Decoded.code118 ++ PTX.Kernels.TmlFa4Fwd.Decoded.code119 ++
    PTX.Kernels.TmlFa4Fwd.Decoded.code120 ++ PTX.Kernels.TmlFa4Fwd.Decoded.code121 ++
    PTX.Kernels.TmlFa4Fwd.Decoded.code122 ++ PTX.Kernels.TmlFa4Fwd.Decoded.code123 ++
    PTX.Kernels.TmlFa4Fwd.Decoded.code124 ++ PTX.Kernels.TmlFa4Fwd.Decoded.code125 ++
    PTX.Kernels.TmlFa4Fwd.Decoded.code126 ++ PTX.Kernels.TmlFa4Fwd.Decoded.code127 ++
    PTX.Kernels.TmlFa4Fwd.Decoded.code128 ++ PTX.Kernels.TmlFa4Fwd.Decoded.code129 ++
    PTX.Kernels.TmlFa4Fwd.Decoded.code130 ++ PTX.Kernels.TmlFa4Fwd.Decoded.code131 ++
    PTX.Kernels.TmlFa4Fwd.Decoded.code132 ++ PTX.Kernels.TmlFa4Fwd.Decoded.code133 ++
    PTX.Kernels.TmlFa4Fwd.Decoded.code134 ++ PTX.Kernels.TmlFa4Fwd.Decoded.code135 ++
    PTX.Kernels.TmlFa4Fwd.Decoded.code136 ++ PTX.Kernels.TmlFa4Fwd.Decoded.code137 ++
    PTX.Kernels.TmlFa4Fwd.Decoded.code138 ++ PTX.Kernels.TmlFa4Fwd.Decoded.code139 ++
    PTX.Kernels.TmlFa4Fwd.Decoded.code140 ++ PTX.Kernels.TmlFa4Fwd.Decoded.code141 ++
    PTX.Kernels.TmlFa4Fwd.Decoded.code142 ++ PTX.Kernels.TmlFa4Fwd.Decoded.code143 ++
    PTX.Kernels.TmlFa4Fwd.Decoded.code144 ++ PTX.Kernels.TmlFa4Fwd.Decoded.code145 ++
    PTX.Kernels.TmlFa4Fwd.Decoded.code146 ++ PTX.Kernels.TmlFa4Fwd.Decoded.code147 ++
    PTX.Kernels.TmlFa4Fwd.Decoded.code148 ++ PTX.Kernels.TmlFa4Fwd.Decoded.code149 ++
    PTX.Kernels.TmlFa4Fwd.Decoded.code150 ++ PTX.Kernels.TmlFa4Fwd.Decoded.code151 ++
    PTX.Kernels.TmlFa4Fwd.Decoded.code152 ++ PTX.Kernels.TmlFa4Fwd.Decoded.code153 ++
    PTX.Kernels.TmlFa4Fwd.Decoded.code154 ++ PTX.Kernels.TmlFa4Fwd.Decoded.code155 ++
    PTX.Kernels.TmlFa4Fwd.Decoded.code156 ++ PTX.Kernels.TmlFa4Fwd.Decoded.code157 ++
    PTX.Kernels.TmlFa4Fwd.Decoded.code158 ++ PTX.Kernels.TmlFa4Fwd.Decoded.code159 ++
    PTX.Kernels.TmlFa4Fwd.Decoded.code160 ++ PTX.Kernels.TmlFa4Fwd.Decoded.code161 ++
    PTX.Kernels.TmlFa4Fwd.Decoded.code162 ++ PTX.Kernels.TmlFa4Fwd.Decoded.code163 ++
    PTX.Kernels.TmlFa4Fwd.Decoded.code164 ++ PTX.Kernels.TmlFa4Fwd.Decoded.code165 ++
    PTX.Kernels.TmlFa4Fwd.Decoded.code166 ++ PTX.Kernels.TmlFa4Fwd.Decoded.code167 ++
    PTX.Kernels.TmlFa4Fwd.Decoded.code168 ++ PTX.Kernels.TmlFa4Fwd.Decoded.code169

def instr_tc_15 : Instr :=
    { guard := none,
      op := PTX.Op.tcLd [2881, 2882, 2883, 2884, 2885, 2886, 2887, 2888, 2889, 2890, 2891, 2892,
          2893, 2894, 2895, 2896, 2897, 2898, 2899, 2900, 2901, 2902, 2903, 2904, 2905, 2906, 2907,
          2908, 2909, 2910, 2911, 2912] 2788 (PTX.TcShape.s32x32b) none }

def instr_tc_16 : Instr :=
    { guard := none,
      op := PTX.Op.tcLd [2914, 2915, 2916, 2917, 2918, 2919, 2920, 2921, 2922, 2923, 2924, 2925,
          2926, 2927, 2928, 2929, 2930, 2931, 2932, 2933, 2934, 2935, 2936, 2937, 2938, 2939, 2940,
          2941, 2942, 2943, 2944, 2945] 2913 (PTX.TcShape.s32x32b) none }

def instr_tc_17 : Instr :=
    { guard := none,
      op := PTX.Op.tcLd [2946, 2947, 2948, 2949, 2950, 2951, 2952, 2953, 2954, 2955, 2956, 2957,
          2958, 2959, 2960, 2961, 2962, 2963, 2964, 2965, 2966, 2967, 2968, 2969, 2970, 2971, 2972,
          2973, 2974, 2975, 2976, 2977] 2789 (PTX.TcShape.s32x32b) none }

def instr_tc_18 : Instr :=
    { guard := none,
      op := PTX.Op.tcLd [2979, 2980, 2981, 2982, 2983, 2984, 2985, 2986, 2987, 2988, 2989, 2990,
          2991, 2992, 2993, 2994, 2995, 2996, 2997, 2998, 2999, 3000, 3001, 3002, 3003, 3004, 3005,
          3006, 3007, 3008, 3009, 3010] 2978 (PTX.TcShape.s32x32b) none }

def instr_load_53 : Instr :=
    { guard := none,
      op := PTX.Op.mem
        { kind := PTX.MemKind.load, space := some (PTX.StateSpace.shared (PTX.SharedWindow.cta)),
          sem := PTX.Sem.weak, scope := none, elem := PTX.DType.int (PTX.IType.b) 32, vec := 4,
          ext := PTX.MemExt.same, nc := false, noftz := false,
          hints := { cop := none, l1 := none, l2 := none, prefetch := none, policy := none },
          addr := { base := PTX.AddrBase.reg 2784 32, off := 0 },
          dsts := [some 3011, some 3012, some 3013, some 3014], srcs := [], mmio := false } }

def instr_load_54 : Instr :=
    { guard := none,
      op := PTX.Op.mem
        { kind := PTX.MemKind.load, space := some (PTX.StateSpace.shared (PTX.SharedWindow.cta)),
          sem := PTX.Sem.weak, scope := none, elem := PTX.DType.int (PTX.IType.b) 32, vec := 4,
          ext := PTX.MemExt.same, nc := false, noftz := false,
          hints := { cop := none, l1 := none, l2 := none, prefetch := none, policy := none },
          addr := { base := PTX.AddrBase.reg 2846 32, off := 0 },
          dsts := [some 3015, some 3016, some 3017, some 3018], srcs := [], mmio := false } }

def instr_load_55 : Instr :=
    { guard := none,
      op := PTX.Op.mem
        { kind := PTX.MemKind.load, space := some (PTX.StateSpace.shared (PTX.SharedWindow.cta)),
          sem := PTX.Sem.weak, scope := none, elem := PTX.DType.int (PTX.IType.b) 32, vec := 4,
          ext := PTX.MemExt.same, nc := false, noftz := false,
          hints := { cop := none, l1 := none, l2 := none, prefetch := none, policy := none },
          addr := { base := PTX.AddrBase.reg 2842 32, off := 0 },
          dsts := [some 3019, some 3020, some 3021, some 3022], srcs := [], mmio := false } }

def instr_load_56 : Instr :=
    { guard := none,
      op := PTX.Op.mem
        { kind := PTX.MemKind.load, space := some (PTX.StateSpace.shared (PTX.SharedWindow.cta)),
          sem := PTX.Sem.weak, scope := none, elem := PTX.DType.int (PTX.IType.b) 32, vec := 4,
          ext := PTX.MemExt.same, nc := false, noftz := false,
          hints := { cop := none, l1 := none, l2 := none, prefetch := none, policy := none },
          addr := { base := PTX.AddrBase.reg 2838 32, off := 0 },
          dsts := [some 3023, some 3024, some 3025, some 3026], srcs := [], mmio := false } }

def instr_load_57 : Instr :=
    { guard := none,
      op := PTX.Op.mem
        { kind := PTX.MemKind.load, space := some (PTX.StateSpace.shared (PTX.SharedWindow.cta)),
          sem := PTX.Sem.weak, scope := none, elem := PTX.DType.int (PTX.IType.b) 32, vec := 4,
          ext := PTX.MemExt.same, nc := false, noftz := false,
          hints := { cop := none, l1 := none, l2 := none, prefetch := none, policy := none },
          addr := { base := PTX.AddrBase.reg 2834 32, off := 0 },
          dsts := [some 3027, some 3028, some 3029, some 3030], srcs := [], mmio := false } }

def instr_load_58 : Instr :=
    { guard := none,
      op := PTX.Op.mem
        { kind := PTX.MemKind.load, space := some (PTX.StateSpace.shared (PTX.SharedWindow.cta)),
          sem := PTX.Sem.weak, scope := none, elem := PTX.DType.int (PTX.IType.b) 32, vec := 4,
          ext := PTX.MemExt.same, nc := false, noftz := false,
          hints := { cop := none, l1 := none, l2 := none, prefetch := none, policy := none },
          addr := { base := PTX.AddrBase.reg 2830 32, off := 0 },
          dsts := [some 3031, some 3032, some 3033, some 3034], srcs := [], mmio := false } }

def instr_load_59 : Instr :=
    { guard := none,
      op := PTX.Op.mem
        { kind := PTX.MemKind.load, space := some (PTX.StateSpace.shared (PTX.SharedWindow.cta)),
          sem := PTX.Sem.weak, scope := none, elem := PTX.DType.int (PTX.IType.b) 32, vec := 4,
          ext := PTX.MemExt.same, nc := false, noftz := false,
          hints := { cop := none, l1 := none, l2 := none, prefetch := none, policy := none },
          addr := { base := PTX.AddrBase.reg 2826 32, off := 0 },
          dsts := [some 3035, some 3036, some 3037, some 3038], srcs := [], mmio := false } }

def instr_load_60 : Instr :=
    { guard := none,
      op := PTX.Op.mem
        { kind := PTX.MemKind.load, space := some (PTX.StateSpace.shared (PTX.SharedWindow.cta)),
          sem := PTX.Sem.weak, scope := none, elem := PTX.DType.int (PTX.IType.b) 32, vec := 4,
          ext := PTX.MemExt.same, nc := false, noftz := false,
          hints := { cop := none, l1 := none, l2 := none, prefetch := none, policy := none },
          addr := { base := PTX.AddrBase.reg 2822 32, off := 0 },
          dsts := [some 3039, some 3040, some 3041, some 3042], srcs := [], mmio := false } }

def instr_load_61 : Instr :=
    { guard := none,
      op := PTX.Op.mem
        { kind := PTX.MemKind.load, space := some (PTX.StateSpace.shared (PTX.SharedWindow.cta)),
          sem := PTX.Sem.weak, scope := none, elem := PTX.DType.int (PTX.IType.b) 32, vec := 4,
          ext := PTX.MemExt.same, nc := false, noftz := false,
          hints := { cop := none, l1 := none, l2 := none, prefetch := none, policy := none },
          addr := { base := PTX.AddrBase.reg 2784 32, off := 16384 },
          dsts := [some 3043, some 3044, some 3045, some 3046], srcs := [], mmio := false } }

def instr_load_62 : Instr :=
    { guard := none,
      op := PTX.Op.mem
        { kind := PTX.MemKind.load, space := some (PTX.StateSpace.shared (PTX.SharedWindow.cta)),
          sem := PTX.Sem.weak, scope := none, elem := PTX.DType.int (PTX.IType.b) 32, vec := 4,
          ext := PTX.MemExt.same, nc := false, noftz := false,
          hints := { cop := none, l1 := none, l2 := none, prefetch := none, policy := none },
          addr := { base := PTX.AddrBase.reg 2818 32, off := 0 },
          dsts := [some 3047, some 3048, some 3049, some 3050], srcs := [], mmio := false } }

def instr_load_63 : Instr :=
    { guard := none,
      op := PTX.Op.mem
        { kind := PTX.MemKind.load, space := some (PTX.StateSpace.shared (PTX.SharedWindow.cta)),
          sem := PTX.Sem.weak, scope := none, elem := PTX.DType.int (PTX.IType.b) 32, vec := 4,
          ext := PTX.MemExt.same, nc := false, noftz := false,
          hints := { cop := none, l1 := none, l2 := none, prefetch := none, policy := none },
          addr := { base := PTX.AddrBase.reg 2814 32, off := 0 },
          dsts := [some 3051, some 3052, some 3053, some 3054], srcs := [], mmio := false } }

def instr_load_64 : Instr :=
    { guard := none,
      op := PTX.Op.mem
        { kind := PTX.MemKind.load, space := some (PTX.StateSpace.shared (PTX.SharedWindow.cta)),
          sem := PTX.Sem.weak, scope := none, elem := PTX.DType.int (PTX.IType.b) 32, vec := 4,
          ext := PTX.MemExt.same, nc := false, noftz := false,
          hints := { cop := none, l1 := none, l2 := none, prefetch := none, policy := none },
          addr := { base := PTX.AddrBase.reg 2810 32, off := 0 },
          dsts := [some 3055, some 3056, some 3057, some 3058], srcs := [], mmio := false } }

def instr_load_65 : Instr :=
    { guard := none,
      op := PTX.Op.mem
        { kind := PTX.MemKind.load, space := some (PTX.StateSpace.shared (PTX.SharedWindow.cta)),
          sem := PTX.Sem.weak, scope := none, elem := PTX.DType.int (PTX.IType.b) 32, vec := 4,
          ext := PTX.MemExt.same, nc := false, noftz := false,
          hints := { cop := none, l1 := none, l2 := none, prefetch := none, policy := none },
          addr := { base := PTX.AddrBase.reg 2806 32, off := 0 },
          dsts := [some 3059, some 3060, some 3061, some 3062], srcs := [], mmio := false } }

def instr_load_66 : Instr :=
    { guard := none,
      op := PTX.Op.mem
        { kind := PTX.MemKind.load, space := some (PTX.StateSpace.shared (PTX.SharedWindow.cta)),
          sem := PTX.Sem.weak, scope := none, elem := PTX.DType.int (PTX.IType.b) 32, vec := 4,
          ext := PTX.MemExt.same, nc := false, noftz := false,
          hints := { cop := none, l1 := none, l2 := none, prefetch := none, policy := none },
          addr := { base := PTX.AddrBase.reg 2802 32, off := 0 },
          dsts := [some 3063, some 3064, some 3065, some 3066], srcs := [], mmio := false } }

def instr_load_67 : Instr :=
    { guard := none,
      op := PTX.Op.mem
        { kind := PTX.MemKind.load, space := some (PTX.StateSpace.shared (PTX.SharedWindow.cta)),
          sem := PTX.Sem.weak, scope := none, elem := PTX.DType.int (PTX.IType.b) 32, vec := 4,
          ext := PTX.MemExt.same, nc := false, noftz := false,
          hints := { cop := none, l1 := none, l2 := none, prefetch := none, policy := none },
          addr := { base := PTX.AddrBase.reg 2798 32, off := 0 },
          dsts := [some 3067, some 3068, some 3069, some 3070], srcs := [], mmio := false } }

def instr_load_68 : Instr :=
    { guard := none,
      op := PTX.Op.mem
        { kind := PTX.MemKind.load, space := some (PTX.StateSpace.shared (PTX.SharedWindow.cta)),
          sem := PTX.Sem.weak, scope := none, elem := PTX.DType.int (PTX.IType.b) 32, vec := 4,
          ext := PTX.MemExt.same, nc := false, noftz := false,
          hints := { cop := none, l1 := none, l2 := none, prefetch := none, policy := none },
          addr := { base := PTX.AddrBase.reg 2794 32, off := 0 },
          dsts := [some 3071, some 3072, some 3073, some 3074], srcs := [], mmio := false } }

def instr_load_69 : Instr :=
    { guard := none,
      op := PTX.Op.mem
        { kind := PTX.MemKind.load, space := some (PTX.StateSpace.shared (PTX.SharedWindow.cta)),
          sem := PTX.Sem.weak, scope := none, elem := PTX.DType.int (PTX.IType.b) 32, vec := 4,
          ext := PTX.MemExt.same, nc := false, noftz := false,
          hints := { cop := none, l1 := none, l2 := none, prefetch := none, policy := none },
          addr := { base := PTX.AddrBase.reg 4170 32, off := 0 },
          dsts := [some 4171, some 4172, some 4173, some 4174], srcs := [], mmio := false } }

def instr_load_70 : Instr :=
    { guard := none,
      op := PTX.Op.mem
        { kind := PTX.MemKind.load, space := some (PTX.StateSpace.shared (PTX.SharedWindow.cta)),
          sem := PTX.Sem.weak, scope := none, elem := PTX.DType.int (PTX.IType.b) 32, vec := 4,
          ext := PTX.MemExt.same, nc := false, noftz := false,
          hints := { cop := none, l1 := none, l2 := none, prefetch := none, policy := none },
          addr := { base := PTX.AddrBase.reg 4034 32, off := 0 },
          dsts := [some 4175, some 4176, some 4177, some 4178], srcs := [], mmio := false } }

def instr_load_71 : Instr :=
    { guard := none,
      op := PTX.Op.mem
        { kind := PTX.MemKind.load, space := some (PTX.StateSpace.shared (PTX.SharedWindow.cta)),
          sem := PTX.Sem.weak, scope := none, elem := PTX.DType.int (PTX.IType.b) 32, vec := 4,
          ext := PTX.MemExt.same, nc := false, noftz := false,
          hints := { cop := none, l1 := none, l2 := none, prefetch := none, policy := none },
          addr := { base := PTX.AddrBase.reg 4030 32, off := 0 },
          dsts := [some 4179, some 4180, some 4181, some 4182], srcs := [], mmio := false } }

def instr_load_72 : Instr :=
    { guard := none,
      op := PTX.Op.mem
        { kind := PTX.MemKind.load, space := some (PTX.StateSpace.shared (PTX.SharedWindow.cta)),
          sem := PTX.Sem.weak, scope := none, elem := PTX.DType.int (PTX.IType.b) 32, vec := 4,
          ext := PTX.MemExt.same, nc := false, noftz := false,
          hints := { cop := none, l1 := none, l2 := none, prefetch := none, policy := none },
          addr := { base := PTX.AddrBase.reg 4026 32, off := 0 },
          dsts := [some 4183, some 4184, some 4185, some 4186], srcs := [], mmio := false } }

def instr_load_73 : Instr :=
    { guard := none,
      op := PTX.Op.mem
        { kind := PTX.MemKind.load, space := some (PTX.StateSpace.shared (PTX.SharedWindow.cta)),
          sem := PTX.Sem.weak, scope := none, elem := PTX.DType.int (PTX.IType.b) 32, vec := 4,
          ext := PTX.MemExt.same, nc := false, noftz := false,
          hints := { cop := none, l1 := none, l2 := none, prefetch := none, policy := none },
          addr := { base := PTX.AddrBase.reg 4022 32, off := 0 },
          dsts := [some 4187, some 4188, some 4189, some 4190], srcs := [], mmio := false } }

def instr_load_74 : Instr :=
    { guard := none,
      op := PTX.Op.mem
        { kind := PTX.MemKind.load, space := some (PTX.StateSpace.shared (PTX.SharedWindow.cta)),
          sem := PTX.Sem.weak, scope := none, elem := PTX.DType.int (PTX.IType.b) 32, vec := 4,
          ext := PTX.MemExt.same, nc := false, noftz := false,
          hints := { cop := none, l1 := none, l2 := none, prefetch := none, policy := none },
          addr := { base := PTX.AddrBase.reg 4018 32, off := 0 },
          dsts := [some 4191, some 4192, some 4193, some 4194], srcs := [], mmio := false } }

def instr_load_75 : Instr :=
    { guard := none,
      op := PTX.Op.mem
        { kind := PTX.MemKind.load, space := some (PTX.StateSpace.shared (PTX.SharedWindow.cta)),
          sem := PTX.Sem.weak, scope := none, elem := PTX.DType.int (PTX.IType.b) 32, vec := 4,
          ext := PTX.MemExt.same, nc := false, noftz := false,
          hints := { cop := none, l1 := none, l2 := none, prefetch := none, policy := none },
          addr := { base := PTX.AddrBase.reg 4014 32, off := 0 },
          dsts := [some 4195, some 4196, some 4197, some 4198], srcs := [], mmio := false } }

def instr_load_76 : Instr :=
    { guard := none,
      op := PTX.Op.mem
        { kind := PTX.MemKind.load, space := some (PTX.StateSpace.shared (PTX.SharedWindow.cta)),
          sem := PTX.Sem.weak, scope := none, elem := PTX.DType.int (PTX.IType.b) 32, vec := 4,
          ext := PTX.MemExt.same, nc := false, noftz := false,
          hints := { cop := none, l1 := none, l2 := none, prefetch := none, policy := none },
          addr := { base := PTX.AddrBase.reg 4010 32, off := 0 },
          dsts := [some 4199, some 4200, some 4201, some 4202], srcs := [], mmio := false } }

def instr_load_77 : Instr :=
    { guard := none,
      op := PTX.Op.mem
        { kind := PTX.MemKind.load, space := some (PTX.StateSpace.shared (PTX.SharedWindow.cta)),
          sem := PTX.Sem.weak, scope := none, elem := PTX.DType.int (PTX.IType.b) 32, vec := 4,
          ext := PTX.MemExt.same, nc := false, noftz := false,
          hints := { cop := none, l1 := none, l2 := none, prefetch := none, policy := none },
          addr := { base := PTX.AddrBase.reg 4170 32, off := 16384 },
          dsts := [some 4203, some 4204, some 4205, some 4206], srcs := [], mmio := false } }

def instr_load_78 : Instr :=
    { guard := none,
      op := PTX.Op.mem
        { kind := PTX.MemKind.load, space := some (PTX.StateSpace.shared (PTX.SharedWindow.cta)),
          sem := PTX.Sem.weak, scope := none, elem := PTX.DType.int (PTX.IType.b) 32, vec := 4,
          ext := PTX.MemExt.same, nc := false, noftz := false,
          hints := { cop := none, l1 := none, l2 := none, prefetch := none, policy := none },
          addr := { base := PTX.AddrBase.reg 4006 32, off := 0 },
          dsts := [some 4207, some 4208, some 4209, some 4210], srcs := [], mmio := false } }

def instr_load_79 : Instr :=
    { guard := none,
      op := PTX.Op.mem
        { kind := PTX.MemKind.load, space := some (PTX.StateSpace.shared (PTX.SharedWindow.cta)),
          sem := PTX.Sem.weak, scope := none, elem := PTX.DType.int (PTX.IType.b) 32, vec := 4,
          ext := PTX.MemExt.same, nc := false, noftz := false,
          hints := { cop := none, l1 := none, l2 := none, prefetch := none, policy := none },
          addr := { base := PTX.AddrBase.reg 4002 32, off := 0 },
          dsts := [some 4211, some 4212, some 4213, some 4214], srcs := [], mmio := false } }

def instr_load_80 : Instr :=
    { guard := none,
      op := PTX.Op.mem
        { kind := PTX.MemKind.load, space := some (PTX.StateSpace.shared (PTX.SharedWindow.cta)),
          sem := PTX.Sem.weak, scope := none, elem := PTX.DType.int (PTX.IType.b) 32, vec := 4,
          ext := PTX.MemExt.same, nc := false, noftz := false,
          hints := { cop := none, l1 := none, l2 := none, prefetch := none, policy := none },
          addr := { base := PTX.AddrBase.reg 3998 32, off := 0 },
          dsts := [some 4215, some 4216, some 4217, some 4218], srcs := [], mmio := false } }

def instr_load_81 : Instr :=
    { guard := none,
      op := PTX.Op.mem
        { kind := PTX.MemKind.load, space := some (PTX.StateSpace.shared (PTX.SharedWindow.cta)),
          sem := PTX.Sem.weak, scope := none, elem := PTX.DType.int (PTX.IType.b) 32, vec := 4,
          ext := PTX.MemExt.same, nc := false, noftz := false,
          hints := { cop := none, l1 := none, l2 := none, prefetch := none, policy := none },
          addr := { base := PTX.AddrBase.reg 3994 32, off := 0 },
          dsts := [some 4219, some 4220, some 4221, some 4222], srcs := [], mmio := false } }

def instr_load_82 : Instr :=
    { guard := none,
      op := PTX.Op.mem
        { kind := PTX.MemKind.load, space := some (PTX.StateSpace.shared (PTX.SharedWindow.cta)),
          sem := PTX.Sem.weak, scope := none, elem := PTX.DType.int (PTX.IType.b) 32, vec := 4,
          ext := PTX.MemExt.same, nc := false, noftz := false,
          hints := { cop := none, l1 := none, l2 := none, prefetch := none, policy := none },
          addr := { base := PTX.AddrBase.reg 3990 32, off := 0 },
          dsts := [some 4223, some 4224, some 4225, some 4226], srcs := [], mmio := false } }

def instr_load_83 : Instr :=
    { guard := none,
      op := PTX.Op.mem
        { kind := PTX.MemKind.load, space := some (PTX.StateSpace.shared (PTX.SharedWindow.cta)),
          sem := PTX.Sem.weak, scope := none, elem := PTX.DType.int (PTX.IType.b) 32, vec := 4,
          ext := PTX.MemExt.same, nc := false, noftz := false,
          hints := { cop := none, l1 := none, l2 := none, prefetch := none, policy := none },
          addr := { base := PTX.AddrBase.reg 3986 32, off := 0 },
          dsts := [some 4227, some 4228, some 4229, some 4230], srcs := [], mmio := false } }

def instr_load_84 : Instr :=
    { guard := none,
      op := PTX.Op.mem
        { kind := PTX.MemKind.load, space := some (PTX.StateSpace.shared (PTX.SharedWindow.cta)),
          sem := PTX.Sem.weak, scope := none, elem := PTX.DType.int (PTX.IType.b) 32, vec := 4,
          ext := PTX.MemExt.same, nc := false, noftz := false,
          hints := { cop := none, l1 := none, l2 := none, prefetch := none, policy := none },
          addr := { base := PTX.AddrBase.reg 3982 32, off := 0 },
          dsts := [some 4231, some 4232, some 4233, some 4234], srcs := [], mmio := false } }


def instr_tc_19 : Instr :=
    { guard := none,
      op := PTX.Op.tcSt 3223 [PTX.Opnd.reg 3893, PTX.Opnd.reg 3894, PTX.Opnd.reg 3891, PTX.Opnd.reg
          3892, PTX.Opnd.reg 3889, PTX.Opnd.reg 3890, PTX.Opnd.reg 3887, PTX.Opnd.reg 3888,
          PTX.Opnd.reg 3885, PTX.Opnd.reg 3886, PTX.Opnd.reg 3883, PTX.Opnd.reg 3884, PTX.Opnd.reg
          3881, PTX.Opnd.reg 3882, PTX.Opnd.reg 3879, PTX.Opnd.reg 3880] (PTX.TcShape.s32x32b) }

def instr_tc_20 : Instr :=
    { guard := none,
      op := PTX.Op.tcSt 3226 [PTX.Opnd.reg 3909, PTX.Opnd.reg 3910, PTX.Opnd.reg 3907, PTX.Opnd.reg
          3908, PTX.Opnd.reg 3905, PTX.Opnd.reg 3906, PTX.Opnd.reg 3903, PTX.Opnd.reg 3904,
          PTX.Opnd.reg 3901, PTX.Opnd.reg 3902, PTX.Opnd.reg 3899, PTX.Opnd.reg 3900, PTX.Opnd.reg
          3897, PTX.Opnd.reg 3898, PTX.Opnd.reg 3895, PTX.Opnd.reg 3896] (PTX.TcShape.s32x32b) }

def instr_tc_21 : Instr :=
    { guard := none,
      op := PTX.Op.tcSt 3225 [PTX.Opnd.reg 3925, PTX.Opnd.reg 3926, PTX.Opnd.reg 3923, PTX.Opnd.reg
          3924, PTX.Opnd.reg 3921, PTX.Opnd.reg 3922, PTX.Opnd.reg 3919, PTX.Opnd.reg 3920,
          PTX.Opnd.reg 3917, PTX.Opnd.reg 3918, PTX.Opnd.reg 3915, PTX.Opnd.reg 3916, PTX.Opnd.reg
          3913, PTX.Opnd.reg 3914, PTX.Opnd.reg 3911, PTX.Opnd.reg 3912] (PTX.TcShape.s32x32b) }

def instr_tc_23 : Instr :=
    { guard := none,
      op := PTX.Op.tcSt 3224 [PTX.Opnd.reg 3942, PTX.Opnd.reg 3943, PTX.Opnd.reg 3940, PTX.Opnd.reg
          3941, PTX.Opnd.reg 3938, PTX.Opnd.reg 3939, PTX.Opnd.reg 3936, PTX.Opnd.reg 3937,
          PTX.Opnd.reg 3934, PTX.Opnd.reg 3935, PTX.Opnd.reg 3932, PTX.Opnd.reg 3933, PTX.Opnd.reg
          3930, PTX.Opnd.reg 3931, PTX.Opnd.reg 3928, PTX.Opnd.reg 3929] (PTX.TcShape.s32x32b) }

def instr_tc_25 : Instr :=
    { guard := none,
      op := PTX.Op.tcLd [4038, 4039, 4040, 4041, 4042, 4043, 4044, 4045, 4046, 4047, 4048, 4049,
          4050, 4051, 4052, 4053, 4054, 4055, 4056, 4057, 4058, 4059, 4060, 4061, 4062, 4063, 4064,
          4065, 4066, 4067, 4068, 4069] 3970 (PTX.TcShape.s32x32b) none }

def instr_tc_26 : Instr :=
    { guard := none,
      op := PTX.Op.tcLd [4070, 4071, 4072, 4073, 4074, 4075, 4076, 4077, 4078, 4079, 4080, 4081,
          4082, 4083, 4084, 4085, 4086, 4087, 4088, 4089, 4090, 4091, 4092, 4093, 4094, 4095, 4096,
          4097, 4098, 4099, 4100, 4101] 3972 (PTX.TcShape.s32x32b) none }

def instr_tc_27 : Instr :=
    { guard := none,
      op := PTX.Op.tcLd [4102, 4103, 4104, 4105, 4106, 4107, 4108, 4109, 4110, 4111, 4112, 4113,
          4114, 4115, 4116, 4117, 4118, 4119, 4120, 4121, 4122, 4123, 4124, 4125, 4126, 4127, 4128,
          4129, 4130, 4131, 4132, 4133] 3973 (PTX.TcShape.s32x32b) none }

def instr_tc_28 : Instr :=
    { guard := none,
      op := PTX.Op.tcLd [4134, 4135, 4136, 4137, 4138, 4139, 4140, 4141, 4142, 4143, 4144, 4145,
          4146, 4147, 4148, 4149, 4150, 4151, 4152, 4153, 4154, 4155, 4156, 4157, 4158, 4159, 4160,
          4161, 4162, 4163, 4164, 4165] 3971 (PTX.TcShape.s32x32b) none }
end PTX.Kernels.TmlFa4Fwd.Proof.Cert.Shard4
