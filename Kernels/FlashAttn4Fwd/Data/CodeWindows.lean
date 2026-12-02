-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.FlashAttn4Fwd.Data.Decoded

public section

/-! # Decoded instruction windows used by the role proofs

A window groups the same decoded chunks as its certificate shard. Exposing these windows
lets tactics reduce concrete paths across module boundaries while proofs import the
certificate shards privately. -/

namespace PTX.Kernels.FlashAttn4Fwd.Decoded
open PTX

abbrev window0 : List Instr := code0 ++
    code1 ++ code2 ++
    code3 ++ code4 ++
    code5 ++ code6 ++
    code7 ++ code8 ++
    code9 ++ code10 ++
    code11 ++ code12 ++
    code13 ++ code14 ++
    code15

abbrev window1 : List Instr := code16 ++
    code17 ++ code18 ++
    code19 ++ code20 ++
    code21 ++ code22 ++
    code23 ++ code24 ++
    code25 ++ code26 ++
    code27 ++ code28 ++
    code29 ++ code30 ++
    code31

abbrev window2 : List Instr := code32 ++
    code33 ++ code34 ++
    code35 ++ code36 ++
    code37 ++ code38 ++
    code39 ++ code40 ++
    code41 ++ code42 ++
    code43 ++ code44 ++
    code45 ++ code46 ++
    code47

abbrev window3 : List Instr := code48 ++
    code49 ++ code50 ++
    code51 ++ code52 ++
    code53 ++ code54 ++
    code55 ++ code56 ++
    code57 ++ code58 ++
    code59 ++ code60 ++
    code61 ++ code62 ++
    code63

abbrev window4 : List Instr := code64 ++
    code65 ++ code66 ++
    code67 ++ code68 ++
    code69 ++ code70 ++
    code71 ++ code72 ++
    code73 ++ code74 ++
    code75 ++ code76 ++
    code77 ++ code78 ++
    code79

abbrev window5 : List Instr := code80 ++
    code81 ++ code82 ++
    code83 ++ code84 ++
    code85 ++ code86 ++
    code87 ++ code88 ++
    code89 ++ code90 ++
    code91 ++ code92 ++
    code93 ++ code94 ++
    code95

abbrev window6 : List Instr := code96 ++
    code97 ++ code98 ++
    code99 ++ code100 ++
    code101 ++ code102 ++
    code103 ++ code104 ++
    code105 ++ code106 ++
    code107 ++ code108 ++
    code109 ++ code110 ++
    code111

abbrev window7 : List Instr := code112 ++
    code113 ++ code114 ++
    code115 ++ code116 ++
    code117 ++ code118 ++
    code119 ++ code120 ++
    code121 ++ code122 ++
    code123 ++ code124 ++
    code125 ++ code126 ++
    code127

abbrev window9 : List Instr := code144 ++
    code145 ++ code146 ++
    code147 ++ code148 ++
    code149 ++ code150 ++
    code151 ++ code152 ++
    code153

end PTX.Kernels.FlashAttn4Fwd.Decoded
