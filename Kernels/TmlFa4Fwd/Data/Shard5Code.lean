-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.TmlFa4Fwd.Data.Decoded

@[expose] public section

/-! Generated instruction data for the Shard5 certificate. -/

namespace PTX.Kernels.TmlFa4Fwd.Proof.Cert.Shard5
open PTX

abbrev basePc : Nat := 5440

def shardCode : List Instr := PTX.Kernels.TmlFa4Fwd.Decoded.code170 ++
    PTX.Kernels.TmlFa4Fwd.Decoded.code171 ++ PTX.Kernels.TmlFa4Fwd.Decoded.code172 ++
    PTX.Kernels.TmlFa4Fwd.Decoded.code173 ++ PTX.Kernels.TmlFa4Fwd.Decoded.code174 ++
    PTX.Kernels.TmlFa4Fwd.Decoded.code175 ++ PTX.Kernels.TmlFa4Fwd.Decoded.code176 ++
    PTX.Kernels.TmlFa4Fwd.Decoded.code177 ++ PTX.Kernels.TmlFa4Fwd.Decoded.code178 ++
    PTX.Kernels.TmlFa4Fwd.Decoded.code179 ++ PTX.Kernels.TmlFa4Fwd.Decoded.code180 ++
    PTX.Kernels.TmlFa4Fwd.Decoded.code181 ++ PTX.Kernels.TmlFa4Fwd.Decoded.code182 ++
    PTX.Kernels.TmlFa4Fwd.Decoded.code183 ++ PTX.Kernels.TmlFa4Fwd.Decoded.code184 ++
    PTX.Kernels.TmlFa4Fwd.Decoded.code185 ++ PTX.Kernels.TmlFa4Fwd.Decoded.code186 ++
    PTX.Kernels.TmlFa4Fwd.Decoded.code187 ++ PTX.Kernels.TmlFa4Fwd.Decoded.code188 ++
    PTX.Kernels.TmlFa4Fwd.Decoded.code189 ++ PTX.Kernels.TmlFa4Fwd.Decoded.code190 ++
    PTX.Kernels.TmlFa4Fwd.Decoded.code191 ++ PTX.Kernels.TmlFa4Fwd.Decoded.code192 ++
    PTX.Kernels.TmlFa4Fwd.Decoded.code193 ++ PTX.Kernels.TmlFa4Fwd.Decoded.code194 ++
    PTX.Kernels.TmlFa4Fwd.Decoded.code195 ++ PTX.Kernels.TmlFa4Fwd.Decoded.code196 ++
    PTX.Kernels.TmlFa4Fwd.Decoded.code197 ++ PTX.Kernels.TmlFa4Fwd.Decoded.code198 ++
    PTX.Kernels.TmlFa4Fwd.Decoded.code199 ++ PTX.Kernels.TmlFa4Fwd.Decoded.code200 ++
    PTX.Kernels.TmlFa4Fwd.Decoded.code201 ++ PTX.Kernels.TmlFa4Fwd.Decoded.code202 ++
    PTX.Kernels.TmlFa4Fwd.Decoded.code203 ++ PTX.Kernels.TmlFa4Fwd.Decoded.code204 ++
    PTX.Kernels.TmlFa4Fwd.Decoded.code205 ++ PTX.Kernels.TmlFa4Fwd.Decoded.code206 ++
    PTX.Kernels.TmlFa4Fwd.Decoded.code207 ++ PTX.Kernels.TmlFa4Fwd.Decoded.code208 ++
    PTX.Kernels.TmlFa4Fwd.Decoded.code209 ++ PTX.Kernels.TmlFa4Fwd.Decoded.code210 ++
    PTX.Kernels.TmlFa4Fwd.Decoded.code211 ++ PTX.Kernels.TmlFa4Fwd.Decoded.code212 ++
    PTX.Kernels.TmlFa4Fwd.Decoded.code213 ++ PTX.Kernels.TmlFa4Fwd.Decoded.code214 ++
    PTX.Kernels.TmlFa4Fwd.Decoded.code215 ++ PTX.Kernels.TmlFa4Fwd.Decoded.code216 ++
    PTX.Kernels.TmlFa4Fwd.Decoded.code217 ++ PTX.Kernels.TmlFa4Fwd.Decoded.code218 ++
    PTX.Kernels.TmlFa4Fwd.Decoded.code219 ++ PTX.Kernels.TmlFa4Fwd.Decoded.code220 ++
    PTX.Kernels.TmlFa4Fwd.Decoded.code221 ++ PTX.Kernels.TmlFa4Fwd.Decoded.code222 ++
    PTX.Kernels.TmlFa4Fwd.Decoded.code223 ++ PTX.Kernels.TmlFa4Fwd.Decoded.code224 ++
    PTX.Kernels.TmlFa4Fwd.Decoded.code225 ++ PTX.Kernels.TmlFa4Fwd.Decoded.code226 ++
    PTX.Kernels.TmlFa4Fwd.Decoded.code227 ++ PTX.Kernels.TmlFa4Fwd.Decoded.code228 ++
    PTX.Kernels.TmlFa4Fwd.Decoded.code229 ++ PTX.Kernels.TmlFa4Fwd.Decoded.code230 ++
    PTX.Kernels.TmlFa4Fwd.Decoded.code231 ++ PTX.Kernels.TmlFa4Fwd.Decoded.code232 ++
    PTX.Kernels.TmlFa4Fwd.Decoded.code233 ++ PTX.Kernels.TmlFa4Fwd.Decoded.code234 ++
    PTX.Kernels.TmlFa4Fwd.Decoded.code235 ++ PTX.Kernels.TmlFa4Fwd.Decoded.code236 ++
    PTX.Kernels.TmlFa4Fwd.Decoded.code237 ++ PTX.Kernels.TmlFa4Fwd.Decoded.code238 ++
    PTX.Kernels.TmlFa4Fwd.Decoded.code239 ++ PTX.Kernels.TmlFa4Fwd.Decoded.code240 ++
    PTX.Kernels.TmlFa4Fwd.Decoded.code241


def instr_tc_29 : Instr :=
    { guard := none,
      op := PTX.Op.tcSt 4821 [PTX.Opnd.reg 5048, PTX.Opnd.reg 5049, PTX.Opnd.reg 5050, PTX.Opnd.reg
          5051, PTX.Opnd.reg 5052, PTX.Opnd.reg 5053, PTX.Opnd.reg 5054, PTX.Opnd.reg 5055,
          PTX.Opnd.reg 5056, PTX.Opnd.reg 5057, PTX.Opnd.reg 5058, PTX.Opnd.reg 5059, PTX.Opnd.reg
          5060, PTX.Opnd.reg 5061, PTX.Opnd.reg 5062, PTX.Opnd.reg 5063] (PTX.TcShape.s32x32b) }

def instr_tc_30 : Instr :=
    { guard := none,
      op := PTX.Op.tcSt 4824 [PTX.Opnd.reg 5064, PTX.Opnd.reg 5065, PTX.Opnd.reg 5066, PTX.Opnd.reg
          5067, PTX.Opnd.reg 5068, PTX.Opnd.reg 5069, PTX.Opnd.reg 5070, PTX.Opnd.reg 5071,
          PTX.Opnd.reg 5072, PTX.Opnd.reg 5073, PTX.Opnd.reg 5074, PTX.Opnd.reg 5075, PTX.Opnd.reg
          5076, PTX.Opnd.reg 5077, PTX.Opnd.reg 5078, PTX.Opnd.reg 5079] (PTX.TcShape.s32x32b) }

def instr_tc_31 : Instr :=
    { guard := none,
      op := PTX.Op.tcSt 4823 [PTX.Opnd.reg 5080, PTX.Opnd.reg 5081, PTX.Opnd.reg 5082, PTX.Opnd.reg
          5083, PTX.Opnd.reg 5084, PTX.Opnd.reg 5085, PTX.Opnd.reg 5086, PTX.Opnd.reg 5087,
          PTX.Opnd.reg 5088, PTX.Opnd.reg 5089, PTX.Opnd.reg 5090, PTX.Opnd.reg 5091, PTX.Opnd.reg
          5092, PTX.Opnd.reg 5093, PTX.Opnd.reg 5094, PTX.Opnd.reg 5095] (PTX.TcShape.s32x32b) }

def instr_tc_33 : Instr :=
    { guard := none,
      op := PTX.Op.tcSt 4822 [PTX.Opnd.reg 5099, PTX.Opnd.reg 5100, PTX.Opnd.reg 5101, PTX.Opnd.reg
          5102, PTX.Opnd.reg 5103, PTX.Opnd.reg 5104, PTX.Opnd.reg 5105, PTX.Opnd.reg 5106,
          PTX.Opnd.reg 5107, PTX.Opnd.reg 5108, PTX.Opnd.reg 5109, PTX.Opnd.reg 5110, PTX.Opnd.reg
          5111, PTX.Opnd.reg 5112, PTX.Opnd.reg 5113, PTX.Opnd.reg 5114] (PTX.TcShape.s32x32b) }

def instr_tc_35 : Instr :=
    { guard := none,
      op := PTX.Op.tcLd [5188, 5189, 5190, 5191, 5192, 5193, 5194, 5195, 5196, 5197, 5198, 5199,
          5200, 5201, 5202, 5203, 5204, 5205, 5206, 5207, 5208, 5209, 5210, 5211, 5212, 5213, 5214,
          5215, 5216, 5217, 5218, 5219] 5180 (PTX.TcShape.s32x32b) none }

def instr_tc_36 : Instr :=
    { guard := none,
      op := PTX.Op.tcLd [5220, 5221, 5222, 5223, 5224, 5225, 5226, 5227, 5228, 5229, 5230, 5231,
          5232, 5233, 5234, 5235, 5236, 5237, 5238, 5239, 5240, 5241, 5242, 5243, 5244, 5245, 5246,
          5247, 5248, 5249, 5250, 5251] 5182 (PTX.TcShape.s32x32b) none }

def instr_tc_37 : Instr :=
    { guard := none,
      op := PTX.Op.tcLd [5252, 5253, 5254, 5255, 5256, 5257, 5258, 5259, 5260, 5261, 5262, 5263,
          5264, 5265, 5266, 5267, 5268, 5269, 5270, 5271, 5272, 5273, 5274, 5275, 5276, 5277, 5278,
          5279, 5280, 5281, 5282, 5283] 5183 (PTX.TcShape.s32x32b) none }

def instr_tc_38 : Instr :=
    { guard := none,
      op := PTX.Op.tcLd [5284, 5285, 5286, 5287, 5288, 5289, 5290, 5291, 5292, 5293, 5294, 5295,
          5296, 5297, 5298, 5299, 5300, 5301, 5302, 5303, 5304, 5305, 5306, 5307, 5308, 5309, 5310,
          5311, 5312, 5313, 5314, 5315] 5181 (PTX.TcShape.s32x32b) none }

def instr_tc_39 : Instr :=
    { guard := none,
      op := PTX.Op.tcSt 5183 [PTX.Opnd.reg 5747, PTX.Opnd.reg 5748, PTX.Opnd.reg 5745, PTX.Opnd.reg
          5746, PTX.Opnd.reg 5743, PTX.Opnd.reg 5744, PTX.Opnd.reg 5741, PTX.Opnd.reg 5742,
          PTX.Opnd.reg 5739, PTX.Opnd.reg 5740, PTX.Opnd.reg 5737, PTX.Opnd.reg 5738, PTX.Opnd.reg
          5735, PTX.Opnd.reg 5736, PTX.Opnd.reg 5733, PTX.Opnd.reg 5734] (PTX.TcShape.s32x32b) }

def instr_tc_40 : Instr :=
    { guard := none,
      op := PTX.Op.tcSt 5185 [PTX.Opnd.reg 5763, PTX.Opnd.reg 5764, PTX.Opnd.reg 5761, PTX.Opnd.reg
          5762, PTX.Opnd.reg 5759, PTX.Opnd.reg 5760, PTX.Opnd.reg 5751, PTX.Opnd.reg 5752,
          PTX.Opnd.reg 5757, PTX.Opnd.reg 5758, PTX.Opnd.reg 5755, PTX.Opnd.reg 5756, PTX.Opnd.reg
          5753, PTX.Opnd.reg 5754, PTX.Opnd.reg 5749, PTX.Opnd.reg 5750] (PTX.TcShape.s32x32b) }

def instr_tc_41 : Instr :=
    { guard := none,
      op := PTX.Op.tcSt 5181 [PTX.Opnd.reg 5779, PTX.Opnd.reg 5780, PTX.Opnd.reg 5777, PTX.Opnd.reg
          5778, PTX.Opnd.reg 5775, PTX.Opnd.reg 5776, PTX.Opnd.reg 5767, PTX.Opnd.reg 5768,
          PTX.Opnd.reg 5773, PTX.Opnd.reg 5774, PTX.Opnd.reg 5771, PTX.Opnd.reg 5772, PTX.Opnd.reg
          5769, PTX.Opnd.reg 5770, PTX.Opnd.reg 5765, PTX.Opnd.reg 5766] (PTX.TcShape.s32x32b) }

def instr_tc_43 : Instr :=
    { guard := none,
      op := PTX.Op.tcSt 5184 [PTX.Opnd.reg 5796, PTX.Opnd.reg 5797, PTX.Opnd.reg 5794, PTX.Opnd.reg
          5795, PTX.Opnd.reg 5792, PTX.Opnd.reg 5793, PTX.Opnd.reg 5790, PTX.Opnd.reg 5791,
          PTX.Opnd.reg 5788, PTX.Opnd.reg 5789, PTX.Opnd.reg 5786, PTX.Opnd.reg 5787, PTX.Opnd.reg
          5784, PTX.Opnd.reg 5785, PTX.Opnd.reg 5782, PTX.Opnd.reg 5783] (PTX.TcShape.s32x32b) }
end PTX.Kernels.TmlFa4Fwd.Proof.Cert.Shard5
