-- SPDX-License-Identifier: Apache-2.0
module

import Mathlib.Tactic.IntervalCases
import Tactics.KernelRfl
public import Kernels.FlashKdaFwd.Proof.Ref.ComputeHeadRuns
public import Kernels.FlashKdaFwd.Proof.Ref.ComputeTailRuns
public import Kernels.FlashKdaFwd.Proof.Values.TileAlgebra
public import Kernels.FlashKdaFwd.Proof.Values.Sites
public import Kernels.FlashKdaFwd.Proof.Ref.Chain
import Kernels.FlashKdaFwd.Proof.Ref.InstructionLookup
import Kernels.FlashKdaFwd.Proof.Cert.Shard0
import Kernels.FlashKdaFwd.Proof.Cert.Shard1
import Kernels.FlashKdaFwd.Proof.Cert.Shard2
import Kernels.FlashKdaFwd.Proof.Cert.Shard3
import Kernels.FlashKdaFwd.Proof.Cert.Shard4
import Kernels.FlashKdaFwd.Proof.Cert.Shard5
import Kernels.FlashKdaFwd.Proof.Cert.Shard6
import Kernels.FlashKdaFwd.Proof.Cert.Shard7
import Kernels.FlashKdaFwd.Proof.Ref.TransitionEquationsV5

public section

/-! # Scalar runs and matrix steps in the tile induction -/

section

/-! # The runs of scalar instructions of the tile loop, on forms (generated)

After some events of the tile loop the thread machine evaluates a run of scalar instructions
(`Run.r<pc>`: the gates, the residuals, the narrowing and packing of accumulators, the state
updates). For each such run: `M<pc>`, the table of the data registers before the run (after the
event that precedes it); `I<pc>`, the registers the run reads; `O<pc>`, the registers it leaves;
and `r<pc>_spec`: on a register file that satisfies `I<pc>` the run's condition holds (no
instruction faults: the lane is alive after the run) and the registers it leaves satisfy
`O<pc>`. Each proof applies the instruction rules of `Proof/Values/Forms.lean` in program
order, as found by executing the run on forms in `Gen/values.py`. -/

namespace PTX.Kernels.FlashKdaFwd.Proof.Values.Gen
open PTX PTX.PCC
open PTX.Kernels.FlashKdaFwd.Proof.Thread
open PTX.Kernels.FlashKdaFwd.Math.Fragments

noncomputable section

-- Every specification takes the lane bound, whether its run unpacks a register or not.
set_option linter.unusedVariables false

/-- The data registers before run `r2316`: those live at instruction 2315 and the ones its event
writes. -/
@[expose]
def M2316 : Table :=
  [(1488, .regC (.project .kd 0 0 8) 0), (1489, .regC (.project .kd 0 0 8) 1),
   (1490, .regC (.project .kd 0 0 8) 2), (1491, .regC (.project .kd 0 0 8) 3),
   (1502, .regC (.project .kd 0 1 8) 0), (1503, .regC (.project .kd 0 1 8) 1),
   (1504, .regC (.project .kd 0 1 8) 2), (1505, .regC (.project .kd 0 1 8) 3),
   (1524, .regC (.project .kd 1 0 8) 0), (1525, .regC (.project .kd 1 0 8) 1),
   (1526, .regC (.project .kd 1 0 8) 2), (1527, .regC (.project .kd 1 0 8) 3),
   (1534, .regC (.project .kd 1 1 8) 0), (1535, .regC (.project .kd 1 1 8) 1),
   (1536, .regC (.project .kd 1 1 8) 2), (1537, .regC (.project .kd 1 1 8) 3), (1552, .rawA 0 0),
   (1553, .rawA 0 1), (1554, .rawA 0 2), (1555, .rawA 0 3), (1557, .rawA 1 0), (1558, .rawA 1 1),
   (1559, .rawA 1 2), (1560, .rawA 1 3), (1579, .regA (.inv) 0), (1580, .regA (.inv) 1),
   (1581, .regA (.inv) 2), (1582, .regA (.inv) 3), (1630, .regC (.project .qd 0 0 8) 0),
   (1631, .regC (.project .qd 0 0 8) 1), (1632, .regC (.project .qd 0 0 8) 2),
   (1633, .regC (.project .qd 0 0 8) 3), (1636, .regC (.project .qd 0 1 8) 0),
   (1637, .regC (.project .qd 0 1 8) 1), (1638, .regC (.project .qd 0 1 8) 2),
   (1639, .regC (.project .qd 0 1 8) 3), (1654, .regC (.project .qd 1 0 8) 0),
   (1655, .regC (.project .qd 1 0 8) 1), (1656, .regC (.project .qd 1 0 8) 2),
   (1657, .regC (.project .qd 1 0 8) 3), (1660, .regC (.project .qd 1 1 8) 0),
   (1661, .regC (.project .qd 1 1 8) 1), (1662, .regC (.project .qd 1 1 8) 2),
   (1663, .regC (.project .qd 1 1 8) 3), (1949, .logitZ 0), (2118, .carry 5 1 1 3),
   (2119, .carry 5 1 1 2), (2120, .carry 5 1 1 1), (2121, .carry 5 1 1 0), (2122, .carry 5 1 0 3),
   (2123, .carry 5 1 0 2), (2124, .carry 5 1 0 1), (2125, .carry 5 1 0 0), (2126, .carry 5 0 1 3),
   (2127, .carry 5 0 1 2), (2128, .carry 5 0 1 1), (2129, .carry 5 0 1 0), (2130, .carry 5 0 0 3),
   (2131, .carry 5 0 0 2), (2132, .carry 5 0 0 1), (2133, .carry 5 0 0 0), (2134, .carry 4 1 1 3),
   (2135, .carry 4 1 1 2), (2136, .carry 4 1 1 1), (2137, .carry 4 1 1 0), (2138, .carry 4 1 0 3),
   (2139, .carry 4 1 0 2), (2140, .carry 4 1 0 1), (2141, .carry 4 1 0 0), (2142, .carry 4 0 1 3),
   (2143, .carry 4 0 1 2), (2144, .carry 4 0 1 1), (2145, .carry 4 0 1 0), (2146, .carry 4 0 0 3),
   (2147, .carry 4 0 0 2), (2148, .carry 4 0 0 1), (2149, .carry 4 0 0 0), (2150, .carry 3 1 1 3),
   (2151, .carry 3 1 1 2), (2152, .carry 3 1 1 1), (2153, .carry 3 1 1 0), (2154, .carry 3 1 0 3),
   (2155, .carry 3 1 0 2), (2156, .carry 3 1 0 1), (2157, .carry 3 1 0 0), (2158, .carry 3 0 1 3),
   (2159, .carry 3 0 1 2), (2160, .carry 3 0 1 1), (2161, .carry 3 0 1 0), (2162, .carry 3 0 0 3),
   (2163, .carry 3 0 0 2), (2164, .carry 3 0 0 1), (2165, .carry 3 0 0 0), (2166, .carry 2 1 1 3),
   (2167, .carry 2 1 1 2), (2168, .carry 2 1 1 1), (2169, .carry 2 1 1 0), (2170, .carry 2 1 0 3),
   (2171, .carry 2 1 0 2), (2172, .carry 2 1 0 1), (2173, .carry 2 1 0 0), (2174, .carry 2 0 1 3),
   (2175, .carry 2 0 1 2), (2176, .carry 2 0 1 1), (2177, .carry 2 0 1 0), (2178, .carry 2 0 0 3),
   (2179, .carry 2 0 0 2), (2180, .carry 2 0 0 1), (2181, .carry 2 0 0 0), (2182, .carry 1 1 1 3),
   (2183, .carry 1 1 1 2), (2184, .carry 1 1 1 1), (2185, .carry 1 1 1 0), (2186, .carry 1 1 0 3),
   (2187, .carry 1 1 0 2), (2188, .carry 1 1 0 1), (2189, .carry 1 1 0 0), (2190, .carry 1 0 1 3),
   (2191, .carry 1 0 1 2), (2192, .carry 1 0 1 1), (2193, .carry 1 0 1 0), (2194, .carry 1 0 0 3),
   (2195, .carry 1 0 0 2), (2196, .carry 1 0 0 1), (2197, .carry 1 0 0 0), (2198, .carry 0 1 1 3),
   (2199, .carry 0 1 1 2), (2200, .carry 0 1 1 1), (2201, .carry 0 1 1 0), (2202, .carry 0 1 0 3),
   (2203, .carry 0 1 0 2), (2204, .carry 0 1 0 1), (2205, .carry 0 1 0 0), (2206, .carry 0 0 1 3),
   (2207, .carry 0 0 1 2), (2208, .carry 0 0 1 1), (2209, .carry 0 0 1 0), (2210, .carry 0 0 0 3),
   (2211, .carry 0 0 0 2), (2212, .carry 0 0 0 1), (2213, .carry 0 0 0 0), (2214, .carry 6 0 0 0),
   (2215, .carry 6 0 0 1), (2216, .carry 6 0 0 2), (2217, .carry 6 0 0 3), (2218, .carry 6 0 1 0),
   (2219, .carry 6 0 1 1), (2220, .carry 6 0 1 2), (2221, .carry 6 0 1 3), (2222, .carry 6 1 0 0),
   (2223, .carry 6 1 0 1), (2224, .carry 6 1 0 2), (2225, .carry 6 1 0 3), (2226, .carry 6 1 1 0),
   (2227, .carry 6 1 1 1), (2228, .carry 6 1 1 2), (2229, .carry 6 1 1 3), (2230, .carry 7 0 0 0),
   (2231, .carry 7 0 0 1), (2232, .carry 7 0 0 2), (2233, .carry 7 0 0 3), (2234, .carry 7 0 1 0),
   (2235, .carry 7 0 1 1), (2236, .carry 7 0 1 2), (2237, .carry 7 0 1 3), (2238, .carry 7 1 0 0),
   (2239, .carry 7 1 0 1), (2240, .carry 7 1 0 2), (2241, .carry 7 1 0 3), (2242, .carry 7 1 1 0),
   (2243, .carry 7 1 1 1), (2244, .carry 7 1 1 2), (2245, .carry 7 1 1 3)]

/-- The registers that run `r2316` reads, with their forms before it. -/
@[expose]
def I2316 : Table :=
  [(1949, .logitZ 0)]

/-- The registers that run `r2316` leaves, with their forms. -/
@[expose]
def O2316 : Table :=
  [(1952, .gate 0)]

/-- **Run `r2316`** (5 instructions from 2316): on inputs that hold their forms no instruction
faults, and the registers it leaves hold theirs. -/
theorem r2316_spec {x : Inputs} {w l : ℕ} (hl : l < 32) {V : ℕ → Value}
    (h : Table.Holds I2316 x w l V) :
    Run.r2316_cond V ∧ Table.Outs x w l (Run.r2316_facts1 V) O2316 := by
  have s2316 : _ ∧ (Form.logitH 0).Holds x w l (Run.r2316_v2316 V) :=
    Fx.shl_logit (e := 0) (h.get (r := 1949) (f := .logitZ 0) (by decide))
  have s2317 : _ ∧ (Form.logitK 0).Holds x w l (Run.r2316_v2317 V) :=
    Fx.mulK (e := 0) s2316.2
  have s2318 : _ ∧ (Form.logitE 0).Holds x w l (Run.r2316_v2318 V) :=
    Fx.ex2 (e := 0) s2317.2
  have s2319 : _ ∧ (Form.logitP 0).Holds x w l (Run.r2316_v2319 V) :=
    Fx.addK (e := 0) s2318.2
  have s2320 : _ ∧ (Form.gate 0).Holds x w l (Run.r2316_v2320 V) :=
    Fx.rcp (e := 0) s2319.2
  have hc : Run.r2316_cond V := by
    unfold Run.r2316_cond
    repeat' apply And.intro
    any_goals exact True.intro
    exacts [s2316.1, s2317.1, s2318.1, s2319.1, s2320.1]
  refine ⟨hc, ?_⟩
  exact
    Table.Outs.cons rfl s2320.2 <|
    Table.Outs.nil

/-- The data registers before run `r2322`: those live at instruction 2321 and the ones its event
writes. -/
@[expose]
def M2322 : Table :=
  [(1488, .regC (.project .kd 0 0 8) 0), (1489, .regC (.project .kd 0 0 8) 1),
   (1490, .regC (.project .kd 0 0 8) 2), (1491, .regC (.project .kd 0 0 8) 3),
   (1502, .regC (.project .kd 0 1 8) 0), (1503, .regC (.project .kd 0 1 8) 1),
   (1504, .regC (.project .kd 0 1 8) 2), (1505, .regC (.project .kd 0 1 8) 3),
   (1524, .regC (.project .kd 1 0 8) 0), (1525, .regC (.project .kd 1 0 8) 1),
   (1526, .regC (.project .kd 1 0 8) 2), (1527, .regC (.project .kd 1 0 8) 3),
   (1534, .regC (.project .kd 1 1 8) 0), (1535, .regC (.project .kd 1 1 8) 1),
   (1536, .regC (.project .kd 1 1 8) 2), (1537, .regC (.project .kd 1 1 8) 3), (1552, .rawA 0 0),
   (1553, .rawA 0 1), (1554, .rawA 0 2), (1555, .rawA 0 3), (1557, .rawA 1 0), (1558, .rawA 1 1),
   (1559, .rawA 1 2), (1560, .rawA 1 3), (1579, .regA (.inv) 0), (1580, .regA (.inv) 1),
   (1581, .regA (.inv) 2), (1582, .regA (.inv) 3), (1630, .regC (.project .qd 0 0 8) 0),
   (1631, .regC (.project .qd 0 0 8) 1), (1632, .regC (.project .qd 0 0 8) 2),
   (1633, .regC (.project .qd 0 0 8) 3), (1636, .regC (.project .qd 0 1 8) 0),
   (1637, .regC (.project .qd 0 1 8) 1), (1638, .regC (.project .qd 0 1 8) 2),
   (1639, .regC (.project .qd 0 1 8) 3), (1654, .regC (.project .qd 1 0 8) 0),
   (1655, .regC (.project .qd 1 0 8) 1), (1656, .regC (.project .qd 1 0 8) 2),
   (1657, .regC (.project .qd 1 0 8) 3), (1660, .regC (.project .qd 1 1 8) 0),
   (1661, .regC (.project .qd 1 1 8) 1), (1662, .regC (.project .qd 1 1 8) 2),
   (1663, .regC (.project .qd 1 1 8) 3), (1952, .gate 0), (1953, .logitZ 1), (2118, .carry 5 1 1 3),
   (2119, .carry 5 1 1 2), (2120, .carry 5 1 1 1), (2121, .carry 5 1 1 0), (2122, .carry 5 1 0 3),
   (2123, .carry 5 1 0 2), (2124, .carry 5 1 0 1), (2125, .carry 5 1 0 0), (2126, .carry 5 0 1 3),
   (2127, .carry 5 0 1 2), (2128, .carry 5 0 1 1), (2129, .carry 5 0 1 0), (2130, .carry 5 0 0 3),
   (2131, .carry 5 0 0 2), (2132, .carry 5 0 0 1), (2133, .carry 5 0 0 0), (2134, .carry 4 1 1 3),
   (2135, .carry 4 1 1 2), (2136, .carry 4 1 1 1), (2137, .carry 4 1 1 0), (2138, .carry 4 1 0 3),
   (2139, .carry 4 1 0 2), (2140, .carry 4 1 0 1), (2141, .carry 4 1 0 0), (2142, .carry 4 0 1 3),
   (2143, .carry 4 0 1 2), (2144, .carry 4 0 1 1), (2145, .carry 4 0 1 0), (2146, .carry 4 0 0 3),
   (2147, .carry 4 0 0 2), (2148, .carry 4 0 0 1), (2149, .carry 4 0 0 0), (2150, .carry 3 1 1 3),
   (2151, .carry 3 1 1 2), (2152, .carry 3 1 1 1), (2153, .carry 3 1 1 0), (2154, .carry 3 1 0 3),
   (2155, .carry 3 1 0 2), (2156, .carry 3 1 0 1), (2157, .carry 3 1 0 0), (2158, .carry 3 0 1 3),
   (2159, .carry 3 0 1 2), (2160, .carry 3 0 1 1), (2161, .carry 3 0 1 0), (2162, .carry 3 0 0 3),
   (2163, .carry 3 0 0 2), (2164, .carry 3 0 0 1), (2165, .carry 3 0 0 0), (2166, .carry 2 1 1 3),
   (2167, .carry 2 1 1 2), (2168, .carry 2 1 1 1), (2169, .carry 2 1 1 0), (2170, .carry 2 1 0 3),
   (2171, .carry 2 1 0 2), (2172, .carry 2 1 0 1), (2173, .carry 2 1 0 0), (2174, .carry 2 0 1 3),
   (2175, .carry 2 0 1 2), (2176, .carry 2 0 1 1), (2177, .carry 2 0 1 0), (2178, .carry 2 0 0 3),
   (2179, .carry 2 0 0 2), (2180, .carry 2 0 0 1), (2181, .carry 2 0 0 0), (2182, .carry 1 1 1 3),
   (2183, .carry 1 1 1 2), (2184, .carry 1 1 1 1), (2185, .carry 1 1 1 0), (2186, .carry 1 1 0 3),
   (2187, .carry 1 1 0 2), (2188, .carry 1 1 0 1), (2189, .carry 1 1 0 0), (2190, .carry 1 0 1 3),
   (2191, .carry 1 0 1 2), (2192, .carry 1 0 1 1), (2193, .carry 1 0 1 0), (2194, .carry 1 0 0 3),
   (2195, .carry 1 0 0 2), (2196, .carry 1 0 0 1), (2197, .carry 1 0 0 0), (2198, .carry 0 1 1 3),
   (2199, .carry 0 1 1 2), (2200, .carry 0 1 1 1), (2201, .carry 0 1 1 0), (2202, .carry 0 1 0 3),
   (2203, .carry 0 1 0 2), (2204, .carry 0 1 0 1), (2205, .carry 0 1 0 0), (2206, .carry 0 0 1 3),
   (2207, .carry 0 0 1 2), (2208, .carry 0 0 1 1), (2209, .carry 0 0 1 0), (2210, .carry 0 0 0 3),
   (2211, .carry 0 0 0 2), (2212, .carry 0 0 0 1), (2213, .carry 0 0 0 0), (2214, .carry 6 0 0 0),
   (2215, .carry 6 0 0 1), (2216, .carry 6 0 0 2), (2217, .carry 6 0 0 3), (2218, .carry 6 0 1 0),
   (2219, .carry 6 0 1 1), (2220, .carry 6 0 1 2), (2221, .carry 6 0 1 3), (2222, .carry 6 1 0 0),
   (2223, .carry 6 1 0 1), (2224, .carry 6 1 0 2), (2225, .carry 6 1 0 3), (2226, .carry 6 1 1 0),
   (2227, .carry 6 1 1 1), (2228, .carry 6 1 1 2), (2229, .carry 6 1 1 3), (2230, .carry 7 0 0 0),
   (2231, .carry 7 0 0 1), (2232, .carry 7 0 0 2), (2233, .carry 7 0 0 3), (2234, .carry 7 0 1 0),
   (2235, .carry 7 0 1 1), (2236, .carry 7 0 1 2), (2237, .carry 7 0 1 3), (2238, .carry 7 1 0 0),
   (2239, .carry 7 1 0 1), (2240, .carry 7 1 0 2), (2241, .carry 7 1 0 3), (2242, .carry 7 1 1 0),
   (2243, .carry 7 1 1 1), (2244, .carry 7 1 1 2), (2245, .carry 7 1 1 3)]

/-- The registers that run `r2322` reads, with their forms before it. -/
@[expose]
def I2322 : Table :=
  [(1488, .regC (.project .kd 0 0 8) 0), (1489, .regC (.project .kd 0 0 8) 1),
   (1490, .regC (.project .kd 0 0 8) 2), (1491, .regC (.project .kd 0 0 8) 3),
   (1502, .regC (.project .kd 0 1 8) 0), (1503, .regC (.project .kd 0 1 8) 1),
   (1504, .regC (.project .kd 0 1 8) 2), (1505, .regC (.project .kd 0 1 8) 3), (1552, .rawA 0 0),
   (1553, .rawA 0 1), (1554, .rawA 0 2), (1555, .rawA 0 3), (1952, .gate 0), (1953, .logitZ 1)]

/-- The registers that run `r2322` leaves, with their forms. -/
@[expose]
def O2322 : Table :=
  [(1575, .rowPair (.residual 0 0) 0), (1576, .rowPair (.residual 0 0) 1),
   (1577, .rowPair (.residual 0 1) 0), (1578, .rowPair (.residual 0 1) 1), (1956, .gate 1)]

/-- **Run `r2322`** (53 instructions from 2322): on inputs that hold their forms no instruction
faults, and the registers it leaves hold theirs. -/
theorem r2322_spec {x : Inputs} {w l : ℕ} (hl : l < 32) {V : ℕ → Value}
    (h : Table.Holds I2322 x w l V) :
    Run.r2322_cond V ∧ Table.Outs x w l (Run.r2322_facts10 V) O2322 := by
  have s2322 : _ ∧ (Form.logitH 1).Holds x w l (Run.r2322_v2322 V) :=
    Fx.shl_logit (e := 1) (h.get (r := 1953) (f := .logitZ 1) (by decide))
  have s2323 : _ ∧ (Form.logitK 1).Holds x w l (Run.r2322_v2323 V) :=
    Fx.mulK (e := 1) s2322.2
  have s2324 : _ ∧ (Form.logitE 1).Holds x w l (Run.r2322_v2324 V) :=
    Fx.ex2 (e := 1) s2323.2
  have s2325 : _ ∧ (Form.logitP 1).Holds x w l (Run.r2322_v2325 V) :=
    Fx.addK (e := 1) s2324.2
  have s2326 : _ ∧ (Form.gate 1).Holds x w l (Run.r2322_v2326 V) :=
    Fx.rcp (e := 1) s2325.2
  have u2327 : _ ∧ (Form.vRaw16 0 0 0).Holds x w l (Run.r2322_v2327_0 V) ∧
      (Form.vRaw16 0 0 1).Holds x w l (Run.r2322_v2327_1 V) :=
    Fx.unpack (bi := 0) (r := 0) (q := 0) (r' := 0) hl (by decide) rfl rfl
      (h.get (r := 1552) (f := .rawA 0 0) (by decide))
  have s2328 : _ ∧ (Form.vBitsZ 0 0 0).Holds x w l (Run.r2322_v2328 V) :=
    Fx.zext (bi := 0) (q := 0) (r := 0) u2327.2.1
  have s2329 : _ ∧ (Form.vBitsH 0 0 0).Holds x w l (Run.r2322_v2329 V) :=
    Fx.shl_v (bi := 0) (q := 0) (r := 0) s2328.2
  have s2330 : _ ∧ (Form.diff 0 0 0).Holds x w l (Run.r2322_v2330 V) :=
    Fx.sub (bi := 0) (q := 0) (r := 0) s2329.2
      (h.get (r := 1488) (f := .regC (.project .kd 0 0 8) 0) (by decide))
  have s2331 : _ ∧ (Form.regC (.residual 0 0) 0).Holds x w l (Run.r2322_v2331 V) :=
    Fx.mul (bi := 0) (q := 0) (r := 0) (e := 0) rfl (h.get (r := 1952) (f := .gate 0) (by decide))
      s2330.2
  have s2332 : _ ∧ (Form.narrowC (.residual 0 0) 0).Holds x w l (Run.r2322_v2332 V) :=
    Fx.narrow (M := .residual 0 0) (r := 0) s2331.2
  have u2333 : _ ∧ (Form.vRaw16 0 0 2).Holds x w l (Run.r2322_v2333_0 V) ∧
      (Form.vRaw16 0 0 3).Holds x w l (Run.r2322_v2333_1 V) :=
    Fx.unpack (bi := 0) (r := 1) (q := 0) (r' := 2) hl (by decide) rfl rfl
      (h.get (r := 1553) (f := .rawA 0 1) (by decide))
  have s2334 : _ ∧ (Form.vBitsZ 0 0 2).Holds x w l (Run.r2322_v2334 V) :=
    Fx.zext (bi := 0) (q := 0) (r := 2) u2333.2.1
  have s2335 : _ ∧ (Form.vBitsH 0 0 2).Holds x w l (Run.r2322_v2335 V) :=
    Fx.shl_v (bi := 0) (q := 0) (r := 2) s2334.2
  have s2336 : _ ∧ (Form.diff 0 0 2).Holds x w l (Run.r2322_v2336 V) :=
    Fx.sub (bi := 0) (q := 0) (r := 2) s2335.2
      (h.get (r := 1490) (f := .regC (.project .kd 0 0 8) 2) (by decide))
  have s2337 : _ ∧ (Form.regC (.residual 0 0) 2).Holds x w l (Run.r2322_v2337 V) :=
    Fx.mul (bi := 0) (q := 0) (r := 2) (e := 1) rfl s2326.2 s2336.2
  have s2338 : _ ∧ (Form.narrowC (.residual 0 0) 2).Holds x w l (Run.r2322_v2338 V) :=
    Fx.narrow (M := .residual 0 0) (r := 2) s2337.2
  have u2339 : _ ∧ (Form.vRaw16 0 1 0).Holds x w l (Run.r2322_v2339_0 V) ∧
      (Form.vRaw16 0 1 1).Holds x w l (Run.r2322_v2339_1 V) :=
    Fx.unpack (bi := 0) (r := 2) (q := 1) (r' := 0) hl (by decide) rfl rfl
      (h.get (r := 1554) (f := .rawA 0 2) (by decide))
  have s2340 : _ ∧ (Form.vBitsZ 0 1 0).Holds x w l (Run.r2322_v2340 V) :=
    Fx.zext (bi := 0) (q := 1) (r := 0) u2339.2.1
  have s2341 : _ ∧ (Form.vBitsH 0 1 0).Holds x w l (Run.r2322_v2341 V) :=
    Fx.shl_v (bi := 0) (q := 1) (r := 0) s2340.2
  have s2342 : _ ∧ (Form.diff 0 1 0).Holds x w l (Run.r2322_v2342 V) :=
    Fx.sub (bi := 0) (q := 1) (r := 0) s2341.2
      (h.get (r := 1502) (f := .regC (.project .kd 0 1 8) 0) (by decide))
  have s2343 : _ ∧ (Form.regC (.residual 0 1) 0).Holds x w l (Run.r2322_v2343 V) :=
    Fx.mul (bi := 0) (q := 1) (r := 0) (e := 0) rfl (h.get (r := 1952) (f := .gate 0) (by decide))
      s2342.2
  have s2344 : _ ∧ (Form.narrowC (.residual 0 1) 0).Holds x w l (Run.r2322_v2344 V) :=
    Fx.narrow (M := .residual 0 1) (r := 0) s2343.2
  have u2345 : _ ∧ (Form.vRaw16 0 1 2).Holds x w l (Run.r2322_v2345_0 V) ∧
      (Form.vRaw16 0 1 3).Holds x w l (Run.r2322_v2345_1 V) :=
    Fx.unpack (bi := 0) (r := 3) (q := 1) (r' := 2) hl (by decide) rfl rfl
      (h.get (r := 1555) (f := .rawA 0 3) (by decide))
  have s2346 : _ ∧ (Form.vBitsZ 0 1 2).Holds x w l (Run.r2322_v2346 V) :=
    Fx.zext (bi := 0) (q := 1) (r := 2) u2345.2.1
  have s2347 : _ ∧ (Form.vBitsH 0 1 2).Holds x w l (Run.r2322_v2347 V) :=
    Fx.shl_v (bi := 0) (q := 1) (r := 2) s2346.2
  have s2348 : _ ∧ (Form.diff 0 1 2).Holds x w l (Run.r2322_v2348 V) :=
    Fx.sub (bi := 0) (q := 1) (r := 2) s2347.2
      (h.get (r := 1504) (f := .regC (.project .kd 0 1 8) 2) (by decide))
  have s2349 : _ ∧ (Form.regC (.residual 0 1) 2).Holds x w l (Run.r2322_v2349 V) :=
    Fx.mul (bi := 0) (q := 1) (r := 2) (e := 1) rfl s2326.2 s2348.2
  have s2350 : _ ∧ (Form.narrowC (.residual 0 1) 2).Holds x w l (Run.r2322_v2350 V) :=
    Fx.narrow (M := .residual 0 1) (r := 2) s2349.2
  have s2351 : _ ∧ (Form.vBitsZ 0 0 1).Holds x w l (Run.r2322_v2351 V) :=
    Fx.zext (bi := 0) (q := 0) (r := 1) u2327.2.2
  have s2352 : _ ∧ (Form.vBitsH 0 0 1).Holds x w l (Run.r2322_v2352 V) :=
    Fx.shl_v (bi := 0) (q := 0) (r := 1) s2351.2
  have s2353 : _ ∧ (Form.diff 0 0 1).Holds x w l (Run.r2322_v2353 V) :=
    Fx.sub (bi := 0) (q := 0) (r := 1) s2352.2
      (h.get (r := 1489) (f := .regC (.project .kd 0 0 8) 1) (by decide))
  have s2354 : _ ∧ (Form.regC (.residual 0 0) 1).Holds x w l (Run.r2322_v2354 V) :=
    Fx.mul (bi := 0) (q := 0) (r := 1) (e := 0) rfl (h.get (r := 1952) (f := .gate 0) (by decide))
      s2353.2
  have s2355 : _ ∧ (Form.narrowC (.residual 0 0) 1).Holds x w l (Run.r2322_v2355 V) :=
    Fx.narrow (M := .residual 0 0) (r := 1) s2354.2
  have s2356 : _ ∧ (Form.rowPair (.residual 0 0) 0).Holds x w l (Run.r2322_v2356 V) :=
    Fx.pack (M := .residual 0 0) (p := 0) s2332.2 s2355.2
  have s2357 : _ ∧ (Form.vBitsZ 0 0 3).Holds x w l (Run.r2322_v2357 V) :=
    Fx.zext (bi := 0) (q := 0) (r := 3) u2333.2.2
  have s2358 : _ ∧ (Form.vBitsH 0 0 3).Holds x w l (Run.r2322_v2358 V) :=
    Fx.shl_v (bi := 0) (q := 0) (r := 3) s2357.2
  have s2359 : _ ∧ (Form.diff 0 0 3).Holds x w l (Run.r2322_v2359 V) :=
    Fx.sub (bi := 0) (q := 0) (r := 3) s2358.2
      (h.get (r := 1491) (f := .regC (.project .kd 0 0 8) 3) (by decide))
  have s2360 : _ ∧ (Form.regC (.residual 0 0) 3).Holds x w l (Run.r2322_v2360 V) :=
    Fx.mul (bi := 0) (q := 0) (r := 3) (e := 1) rfl s2326.2 s2359.2
  have s2361 : _ ∧ (Form.narrowC (.residual 0 0) 3).Holds x w l (Run.r2322_v2361 V) :=
    Fx.narrow (M := .residual 0 0) (r := 3) s2360.2
  have s2362 : _ ∧ (Form.rowPair (.residual 0 0) 1).Holds x w l (Run.r2322_v2362 V) :=
    Fx.pack (M := .residual 0 0) (p := 1) s2338.2 s2361.2
  have s2363 : _ ∧ (Form.vBitsZ 0 1 1).Holds x w l (Run.r2322_v2363 V) :=
    Fx.zext (bi := 0) (q := 1) (r := 1) u2339.2.2
  have s2364 : _ ∧ (Form.vBitsH 0 1 1).Holds x w l (Run.r2322_v2364 V) :=
    Fx.shl_v (bi := 0) (q := 1) (r := 1) s2363.2
  have s2365 : _ ∧ (Form.diff 0 1 1).Holds x w l (Run.r2322_v2365 V) :=
    Fx.sub (bi := 0) (q := 1) (r := 1) s2364.2
      (h.get (r := 1503) (f := .regC (.project .kd 0 1 8) 1) (by decide))
  have s2366 : _ ∧ (Form.regC (.residual 0 1) 1).Holds x w l (Run.r2322_v2366 V) :=
    Fx.mul (bi := 0) (q := 1) (r := 1) (e := 0) rfl (h.get (r := 1952) (f := .gate 0) (by decide))
      s2365.2
  have s2367 : _ ∧ (Form.narrowC (.residual 0 1) 1).Holds x w l (Run.r2322_v2367 V) :=
    Fx.narrow (M := .residual 0 1) (r := 1) s2366.2
  have s2368 : _ ∧ (Form.rowPair (.residual 0 1) 0).Holds x w l (Run.r2322_v2368 V) :=
    Fx.pack (M := .residual 0 1) (p := 0) s2344.2 s2367.2
  have s2369 : _ ∧ (Form.vBitsZ 0 1 3).Holds x w l (Run.r2322_v2369 V) :=
    Fx.zext (bi := 0) (q := 1) (r := 3) u2345.2.2
  have s2370 : _ ∧ (Form.vBitsH 0 1 3).Holds x w l (Run.r2322_v2370 V) :=
    Fx.shl_v (bi := 0) (q := 1) (r := 3) s2369.2
  have s2371 : _ ∧ (Form.diff 0 1 3).Holds x w l (Run.r2322_v2371 V) :=
    Fx.sub (bi := 0) (q := 1) (r := 3) s2370.2
      (h.get (r := 1505) (f := .regC (.project .kd 0 1 8) 3) (by decide))
  have s2372 : _ ∧ (Form.regC (.residual 0 1) 3).Holds x w l (Run.r2322_v2372 V) :=
    Fx.mul (bi := 0) (q := 1) (r := 3) (e := 1) rfl s2326.2 s2371.2
  have s2373 : _ ∧ (Form.narrowC (.residual 0 1) 3).Holds x w l (Run.r2322_v2373 V) :=
    Fx.narrow (M := .residual 0 1) (r := 3) s2372.2
  have s2374 : _ ∧ (Form.rowPair (.residual 0 1) 1).Holds x w l (Run.r2322_v2374 V) :=
    Fx.pack (M := .residual 0 1) (p := 1) s2350.2 s2373.2
  have hc : Run.r2322_cond V := by
    unfold Run.r2322_cond
    repeat' apply And.intro
    any_goals exact True.intro
    exacts [s2322.1, s2323.1, s2324.1, s2325.1, s2326.1, u2327.1, s2328.1, s2329.1, s2330.1,
      s2331.1, s2332.1, u2333.1, s2334.1, s2335.1, s2336.1, s2337.1, s2338.1, u2339.1, s2340.1,
      s2341.1, s2342.1, s2343.1, s2344.1, u2345.1, s2346.1, s2347.1, s2348.1, s2349.1, s2350.1,
      s2351.1, s2352.1, s2353.1, s2354.1, s2355.1, s2356.1, s2357.1, s2358.1, s2359.1, s2360.1,
      s2361.1, s2362.1, s2363.1, s2364.1, s2365.1, s2366.1, s2367.1, s2368.1, s2369.1, s2370.1,
      s2371.1, s2372.1, s2373.1, s2374.1]
  refine ⟨hc, ?_⟩
  exact
    Table.Outs.cons rfl s2356.2 <|
    Table.Outs.cons rfl s2362.2 <|
    Table.Outs.cons rfl s2368.2 <|
    Table.Outs.cons rfl s2374.2 <|
    Table.Outs.cons rfl s2326.2 <|
    Table.Outs.nil

/-- The data registers before run `r2381`: those live at instruction 2380 and the ones its event
writes. -/
@[expose]
def M2381 : Table :=
  [(1524, .regC (.project .kd 1 0 8) 0), (1525, .regC (.project .kd 1 0 8) 1),
   (1526, .regC (.project .kd 1 0 8) 2), (1527, .regC (.project .kd 1 0 8) 3),
   (1534, .regC (.project .kd 1 1 8) 0), (1535, .regC (.project .kd 1 1 8) 1),
   (1536, .regC (.project .kd 1 1 8) 2), (1537, .regC (.project .kd 1 1 8) 3), (1557, .rawA 1 0),
   (1558, .rawA 1 1), (1559, .rawA 1 2), (1560, .rawA 1 3), (1579, .regA (.inv) 0),
   (1580, .regA (.inv) 1), (1581, .regA (.inv) 2), (1582, .regA (.inv) 3),
   (1585, .regB (.residual 0 1) 0), (1586, .regB (.residual 0 1) 1),
   (1587, .regC (.correction 0 0) 0), (1588, .regC (.correction 0 0) 1),
   (1589, .regC (.correction 0 0) 2), (1590, .regC (.correction 0 0) 3),
   (1591, .regC (.correction 0 1) 0), (1592, .regC (.correction 0 1) 1),
   (1593, .regC (.correction 0 1) 2), (1594, .regC (.correction 0 1) 3),
   (1630, .regC (.project .qd 0 0 8) 0), (1631, .regC (.project .qd 0 0 8) 1),
   (1632, .regC (.project .qd 0 0 8) 2), (1633, .regC (.project .qd 0 0 8) 3),
   (1636, .regC (.project .qd 0 1 8) 0), (1637, .regC (.project .qd 0 1 8) 1),
   (1638, .regC (.project .qd 0 1 8) 2), (1639, .regC (.project .qd 0 1 8) 3),
   (1654, .regC (.project .qd 1 0 8) 0), (1655, .regC (.project .qd 1 0 8) 1),
   (1656, .regC (.project .qd 1 0 8) 2), (1657, .regC (.project .qd 1 0 8) 3),
   (1660, .regC (.project .qd 1 1 8) 0), (1661, .regC (.project .qd 1 1 8) 1),
   (1662, .regC (.project .qd 1 1 8) 2), (1663, .regC (.project .qd 1 1 8) 3), (1952, .gate 0),
   (1956, .gate 1), (2118, .carry 5 1 1 3), (2119, .carry 5 1 1 2), (2120, .carry 5 1 1 1),
   (2121, .carry 5 1 1 0), (2122, .carry 5 1 0 3), (2123, .carry 5 1 0 2), (2124, .carry 5 1 0 1),
   (2125, .carry 5 1 0 0), (2126, .carry 5 0 1 3), (2127, .carry 5 0 1 2), (2128, .carry 5 0 1 1),
   (2129, .carry 5 0 1 0), (2130, .carry 5 0 0 3), (2131, .carry 5 0 0 2), (2132, .carry 5 0 0 1),
   (2133, .carry 5 0 0 0), (2134, .carry 4 1 1 3), (2135, .carry 4 1 1 2), (2136, .carry 4 1 1 1),
   (2137, .carry 4 1 1 0), (2138, .carry 4 1 0 3), (2139, .carry 4 1 0 2), (2140, .carry 4 1 0 1),
   (2141, .carry 4 1 0 0), (2142, .carry 4 0 1 3), (2143, .carry 4 0 1 2), (2144, .carry 4 0 1 1),
   (2145, .carry 4 0 1 0), (2146, .carry 4 0 0 3), (2147, .carry 4 0 0 2), (2148, .carry 4 0 0 1),
   (2149, .carry 4 0 0 0), (2150, .carry 3 1 1 3), (2151, .carry 3 1 1 2), (2152, .carry 3 1 1 1),
   (2153, .carry 3 1 1 0), (2154, .carry 3 1 0 3), (2155, .carry 3 1 0 2), (2156, .carry 3 1 0 1),
   (2157, .carry 3 1 0 0), (2158, .carry 3 0 1 3), (2159, .carry 3 0 1 2), (2160, .carry 3 0 1 1),
   (2161, .carry 3 0 1 0), (2162, .carry 3 0 0 3), (2163, .carry 3 0 0 2), (2164, .carry 3 0 0 1),
   (2165, .carry 3 0 0 0), (2166, .carry 2 1 1 3), (2167, .carry 2 1 1 2), (2168, .carry 2 1 1 1),
   (2169, .carry 2 1 1 0), (2170, .carry 2 1 0 3), (2171, .carry 2 1 0 2), (2172, .carry 2 1 0 1),
   (2173, .carry 2 1 0 0), (2174, .carry 2 0 1 3), (2175, .carry 2 0 1 2), (2176, .carry 2 0 1 1),
   (2177, .carry 2 0 1 0), (2178, .carry 2 0 0 3), (2179, .carry 2 0 0 2), (2180, .carry 2 0 0 1),
   (2181, .carry 2 0 0 0), (2182, .carry 1 1 1 3), (2183, .carry 1 1 1 2), (2184, .carry 1 1 1 1),
   (2185, .carry 1 1 1 0), (2186, .carry 1 1 0 3), (2187, .carry 1 1 0 2), (2188, .carry 1 1 0 1),
   (2189, .carry 1 1 0 0), (2190, .carry 1 0 1 3), (2191, .carry 1 0 1 2), (2192, .carry 1 0 1 1),
   (2193, .carry 1 0 1 0), (2194, .carry 1 0 0 3), (2195, .carry 1 0 0 2), (2196, .carry 1 0 0 1),
   (2197, .carry 1 0 0 0), (2198, .carry 0 1 1 3), (2199, .carry 0 1 1 2), (2200, .carry 0 1 1 1),
   (2201, .carry 0 1 1 0), (2202, .carry 0 1 0 3), (2203, .carry 0 1 0 2), (2204, .carry 0 1 0 1),
   (2205, .carry 0 1 0 0), (2206, .carry 0 0 1 3), (2207, .carry 0 0 1 2), (2208, .carry 0 0 1 1),
   (2209, .carry 0 0 1 0), (2210, .carry 0 0 0 3), (2211, .carry 0 0 0 2), (2212, .carry 0 0 0 1),
   (2213, .carry 0 0 0 0), (2214, .carry 6 0 0 0), (2215, .carry 6 0 0 1), (2216, .carry 6 0 0 2),
   (2217, .carry 6 0 0 3), (2218, .carry 6 0 1 0), (2219, .carry 6 0 1 1), (2220, .carry 6 0 1 2),
   (2221, .carry 6 0 1 3), (2222, .carry 6 1 0 0), (2223, .carry 6 1 0 1), (2224, .carry 6 1 0 2),
   (2225, .carry 6 1 0 3), (2226, .carry 6 1 1 0), (2227, .carry 6 1 1 1), (2228, .carry 6 1 1 2),
   (2229, .carry 6 1 1 3), (2230, .carry 7 0 0 0), (2231, .carry 7 0 0 1), (2232, .carry 7 0 0 2),
   (2233, .carry 7 0 0 3), (2234, .carry 7 0 1 0), (2235, .carry 7 0 1 1), (2236, .carry 7 0 1 2),
   (2237, .carry 7 0 1 3), (2238, .carry 7 1 0 0), (2239, .carry 7 1 0 1), (2240, .carry 7 1 0 2),
   (2241, .carry 7 1 0 3), (2242, .carry 7 1 1 0), (2243, .carry 7 1 1 1), (2244, .carry 7 1 1 2),
   (2245, .carry 7 1 1 3)]

/-- The registers that run `r2381` reads, with their forms before it. -/
@[expose]
def I2381 : Table :=
  [(1524, .regC (.project .kd 1 0 8) 0), (1525, .regC (.project .kd 1 0 8) 1),
   (1526, .regC (.project .kd 1 0 8) 2), (1527, .regC (.project .kd 1 0 8) 3),
   (1534, .regC (.project .kd 1 1 8) 0), (1535, .regC (.project .kd 1 1 8) 1),
   (1536, .regC (.project .kd 1 1 8) 2), (1537, .regC (.project .kd 1 1 8) 3), (1557, .rawA 1 0),
   (1558, .rawA 1 1), (1559, .rawA 1 2), (1560, .rawA 1 3), (1587, .regC (.correction 0 0) 0),
   (1588, .regC (.correction 0 0) 1), (1589, .regC (.correction 0 0) 2),
   (1590, .regC (.correction 0 0) 3), (1591, .regC (.correction 0 1) 0),
   (1592, .regC (.correction 0 1) 1), (1593, .regC (.correction 0 1) 2),
   (1594, .regC (.correction 0 1) 3), (1952, .gate 0), (1956, .gate 1)]

/-- The registers that run `r2381` leaves, with their forms. -/
@[expose]
def O2381 : Table :=
  [(1603, .rowPair (.residual 1 0) 0), (1604, .rowPair (.residual 1 0) 1),
   (1605, .rowPair (.residual 1 1) 0), (1606, .rowPair (.residual 1 1) 1),
   (1620, .rowPair (.correction 0 0) 0), (1621, .rowPair (.correction 0 0) 1),
   (1622, .rowPair (.correction 0 1) 0), (1623, .rowPair (.correction 0 1) 1)]

/-- **Run `r2381`** (60 instructions from 2381): on inputs that hold their forms no instruction
faults, and the registers it leaves hold theirs. -/
theorem r2381_spec {x : Inputs} {w l : ℕ} (hl : l < 32) {V : ℕ → Value}
    (h : Table.Holds I2381 x w l V) :
    Run.r2381_cond V ∧ Table.Outs x w l (Run.r2381_facts10 V) O2381 := by
  have s2381 : _ ∧ (Form.narrowC (.correction 0 0) 0).Holds x w l (Run.r2381_v2381 V) :=
    Fx.narrow (M := .correction 0 0) (r := 0)
      (h.get (r := 1587) (f := .regC (.correction 0 0) 0) (by decide))
  have s2382 : _ ∧ (Form.narrowC (.correction 0 0) 1).Holds x w l (Run.r2381_v2382 V) :=
    Fx.narrow (M := .correction 0 0) (r := 1)
      (h.get (r := 1588) (f := .regC (.correction 0 0) 1) (by decide))
  have s2383 : _ ∧ (Form.rowPair (.correction 0 0) 0).Holds x w l (Run.r2381_v2383 V) :=
    Fx.pack (M := .correction 0 0) (p := 0) s2381.2 s2382.2
  have s2384 : _ ∧ (Form.narrowC (.correction 0 0) 2).Holds x w l (Run.r2381_v2384 V) :=
    Fx.narrow (M := .correction 0 0) (r := 2)
      (h.get (r := 1589) (f := .regC (.correction 0 0) 2) (by decide))
  have s2385 : _ ∧ (Form.narrowC (.correction 0 0) 3).Holds x w l (Run.r2381_v2385 V) :=
    Fx.narrow (M := .correction 0 0) (r := 3)
      (h.get (r := 1590) (f := .regC (.correction 0 0) 3) (by decide))
  have s2386 : _ ∧ (Form.rowPair (.correction 0 0) 1).Holds x w l (Run.r2381_v2386 V) :=
    Fx.pack (M := .correction 0 0) (p := 1) s2384.2 s2385.2
  have s2387 : _ ∧ (Form.narrowC (.correction 0 1) 0).Holds x w l (Run.r2381_v2387 V) :=
    Fx.narrow (M := .correction 0 1) (r := 0)
      (h.get (r := 1591) (f := .regC (.correction 0 1) 0) (by decide))
  have s2388 : _ ∧ (Form.narrowC (.correction 0 1) 1).Holds x w l (Run.r2381_v2388 V) :=
    Fx.narrow (M := .correction 0 1) (r := 1)
      (h.get (r := 1592) (f := .regC (.correction 0 1) 1) (by decide))
  have s2389 : _ ∧ (Form.rowPair (.correction 0 1) 0).Holds x w l (Run.r2381_v2389 V) :=
    Fx.pack (M := .correction 0 1) (p := 0) s2387.2 s2388.2
  have s2390 : _ ∧ (Form.narrowC (.correction 0 1) 2).Holds x w l (Run.r2381_v2390 V) :=
    Fx.narrow (M := .correction 0 1) (r := 2)
      (h.get (r := 1593) (f := .regC (.correction 0 1) 2) (by decide))
  have s2391 : _ ∧ (Form.narrowC (.correction 0 1) 3).Holds x w l (Run.r2381_v2391 V) :=
    Fx.narrow (M := .correction 0 1) (r := 3)
      (h.get (r := 1594) (f := .regC (.correction 0 1) 3) (by decide))
  have s2392 : _ ∧ (Form.rowPair (.correction 0 1) 1).Holds x w l (Run.r2381_v2392 V) :=
    Fx.pack (M := .correction 0 1) (p := 1) s2390.2 s2391.2
  have u2393 : _ ∧ (Form.vRaw16 1 0 0).Holds x w l (Run.r2381_v2393_0 V) ∧
      (Form.vRaw16 1 0 1).Holds x w l (Run.r2381_v2393_1 V) :=
    Fx.unpack (bi := 1) (r := 0) (q := 0) (r' := 0) hl (by decide) rfl rfl
      (h.get (r := 1557) (f := .rawA 1 0) (by decide))
  have s2394 : _ ∧ (Form.vBitsZ 1 0 0).Holds x w l (Run.r2381_v2394 V) :=
    Fx.zext (bi := 1) (q := 0) (r := 0) u2393.2.1
  have s2395 : _ ∧ (Form.vBitsH 1 0 0).Holds x w l (Run.r2381_v2395 V) :=
    Fx.shl_v (bi := 1) (q := 0) (r := 0) s2394.2
  have s2396 : _ ∧ (Form.diff 1 0 0).Holds x w l (Run.r2381_v2396 V) :=
    Fx.sub (bi := 1) (q := 0) (r := 0) s2395.2
      (h.get (r := 1524) (f := .regC (.project .kd 1 0 8) 0) (by decide))
  have s2397 : _ ∧ (Form.regC (.residual 1 0) 0).Holds x w l (Run.r2381_v2397 V) :=
    Fx.mul (bi := 1) (q := 0) (r := 0) (e := 0) rfl (h.get (r := 1952) (f := .gate 0) (by decide))
      s2396.2
  have s2398 : _ ∧ (Form.narrowC (.residual 1 0) 0).Holds x w l (Run.r2381_v2398 V) :=
    Fx.narrow (M := .residual 1 0) (r := 0) s2397.2
  have u2399 : _ ∧ (Form.vRaw16 1 0 2).Holds x w l (Run.r2381_v2399_0 V) ∧
      (Form.vRaw16 1 0 3).Holds x w l (Run.r2381_v2399_1 V) :=
    Fx.unpack (bi := 1) (r := 1) (q := 0) (r' := 2) hl (by decide) rfl rfl
      (h.get (r := 1558) (f := .rawA 1 1) (by decide))
  have s2400 : _ ∧ (Form.vBitsZ 1 0 2).Holds x w l (Run.r2381_v2400 V) :=
    Fx.zext (bi := 1) (q := 0) (r := 2) u2399.2.1
  have s2401 : _ ∧ (Form.vBitsH 1 0 2).Holds x w l (Run.r2381_v2401 V) :=
    Fx.shl_v (bi := 1) (q := 0) (r := 2) s2400.2
  have s2402 : _ ∧ (Form.diff 1 0 2).Holds x w l (Run.r2381_v2402 V) :=
    Fx.sub (bi := 1) (q := 0) (r := 2) s2401.2
      (h.get (r := 1526) (f := .regC (.project .kd 1 0 8) 2) (by decide))
  have s2403 : _ ∧ (Form.regC (.residual 1 0) 2).Holds x w l (Run.r2381_v2403 V) :=
    Fx.mul (bi := 1) (q := 0) (r := 2) (e := 1) rfl (h.get (r := 1956) (f := .gate 1) (by decide))
      s2402.2
  have s2404 : _ ∧ (Form.narrowC (.residual 1 0) 2).Holds x w l (Run.r2381_v2404 V) :=
    Fx.narrow (M := .residual 1 0) (r := 2) s2403.2
  have u2405 : _ ∧ (Form.vRaw16 1 1 0).Holds x w l (Run.r2381_v2405_0 V) ∧
      (Form.vRaw16 1 1 1).Holds x w l (Run.r2381_v2405_1 V) :=
    Fx.unpack (bi := 1) (r := 2) (q := 1) (r' := 0) hl (by decide) rfl rfl
      (h.get (r := 1559) (f := .rawA 1 2) (by decide))
  have s2406 : _ ∧ (Form.vBitsZ 1 1 0).Holds x w l (Run.r2381_v2406 V) :=
    Fx.zext (bi := 1) (q := 1) (r := 0) u2405.2.1
  have s2407 : _ ∧ (Form.vBitsH 1 1 0).Holds x w l (Run.r2381_v2407 V) :=
    Fx.shl_v (bi := 1) (q := 1) (r := 0) s2406.2
  have s2408 : _ ∧ (Form.diff 1 1 0).Holds x w l (Run.r2381_v2408 V) :=
    Fx.sub (bi := 1) (q := 1) (r := 0) s2407.2
      (h.get (r := 1534) (f := .regC (.project .kd 1 1 8) 0) (by decide))
  have s2409 : _ ∧ (Form.regC (.residual 1 1) 0).Holds x w l (Run.r2381_v2409 V) :=
    Fx.mul (bi := 1) (q := 1) (r := 0) (e := 0) rfl (h.get (r := 1952) (f := .gate 0) (by decide))
      s2408.2
  have s2410 : _ ∧ (Form.narrowC (.residual 1 1) 0).Holds x w l (Run.r2381_v2410 V) :=
    Fx.narrow (M := .residual 1 1) (r := 0) s2409.2
  have u2411 : _ ∧ (Form.vRaw16 1 1 2).Holds x w l (Run.r2381_v2411_0 V) ∧
      (Form.vRaw16 1 1 3).Holds x w l (Run.r2381_v2411_1 V) :=
    Fx.unpack (bi := 1) (r := 3) (q := 1) (r' := 2) hl (by decide) rfl rfl
      (h.get (r := 1560) (f := .rawA 1 3) (by decide))
  have s2412 : _ ∧ (Form.vBitsZ 1 1 2).Holds x w l (Run.r2381_v2412 V) :=
    Fx.zext (bi := 1) (q := 1) (r := 2) u2411.2.1
  have s2413 : _ ∧ (Form.vBitsH 1 1 2).Holds x w l (Run.r2381_v2413 V) :=
    Fx.shl_v (bi := 1) (q := 1) (r := 2) s2412.2
  have s2414 : _ ∧ (Form.diff 1 1 2).Holds x w l (Run.r2381_v2414 V) :=
    Fx.sub (bi := 1) (q := 1) (r := 2) s2413.2
      (h.get (r := 1536) (f := .regC (.project .kd 1 1 8) 2) (by decide))
  have s2415 : _ ∧ (Form.regC (.residual 1 1) 2).Holds x w l (Run.r2381_v2415 V) :=
    Fx.mul (bi := 1) (q := 1) (r := 2) (e := 1) rfl (h.get (r := 1956) (f := .gate 1) (by decide))
      s2414.2
  have s2416 : _ ∧ (Form.narrowC (.residual 1 1) 2).Holds x w l (Run.r2381_v2416 V) :=
    Fx.narrow (M := .residual 1 1) (r := 2) s2415.2
  have s2417 : _ ∧ (Form.vBitsZ 1 0 1).Holds x w l (Run.r2381_v2417 V) :=
    Fx.zext (bi := 1) (q := 0) (r := 1) u2393.2.2
  have s2418 : _ ∧ (Form.vBitsH 1 0 1).Holds x w l (Run.r2381_v2418 V) :=
    Fx.shl_v (bi := 1) (q := 0) (r := 1) s2417.2
  have s2419 : _ ∧ (Form.diff 1 0 1).Holds x w l (Run.r2381_v2419 V) :=
    Fx.sub (bi := 1) (q := 0) (r := 1) s2418.2
      (h.get (r := 1525) (f := .regC (.project .kd 1 0 8) 1) (by decide))
  have s2420 : _ ∧ (Form.regC (.residual 1 0) 1).Holds x w l (Run.r2381_v2420 V) :=
    Fx.mul (bi := 1) (q := 0) (r := 1) (e := 0) rfl (h.get (r := 1952) (f := .gate 0) (by decide))
      s2419.2
  have s2421 : _ ∧ (Form.narrowC (.residual 1 0) 1).Holds x w l (Run.r2381_v2421 V) :=
    Fx.narrow (M := .residual 1 0) (r := 1) s2420.2
  have s2422 : _ ∧ (Form.rowPair (.residual 1 0) 0).Holds x w l (Run.r2381_v2422 V) :=
    Fx.pack (M := .residual 1 0) (p := 0) s2398.2 s2421.2
  have s2423 : _ ∧ (Form.vBitsZ 1 0 3).Holds x w l (Run.r2381_v2423 V) :=
    Fx.zext (bi := 1) (q := 0) (r := 3) u2399.2.2
  have s2424 : _ ∧ (Form.vBitsH 1 0 3).Holds x w l (Run.r2381_v2424 V) :=
    Fx.shl_v (bi := 1) (q := 0) (r := 3) s2423.2
  have s2425 : _ ∧ (Form.diff 1 0 3).Holds x w l (Run.r2381_v2425 V) :=
    Fx.sub (bi := 1) (q := 0) (r := 3) s2424.2
      (h.get (r := 1527) (f := .regC (.project .kd 1 0 8) 3) (by decide))
  have s2426 : _ ∧ (Form.regC (.residual 1 0) 3).Holds x w l (Run.r2381_v2426 V) :=
    Fx.mul (bi := 1) (q := 0) (r := 3) (e := 1) rfl (h.get (r := 1956) (f := .gate 1) (by decide))
      s2425.2
  have s2427 : _ ∧ (Form.narrowC (.residual 1 0) 3).Holds x w l (Run.r2381_v2427 V) :=
    Fx.narrow (M := .residual 1 0) (r := 3) s2426.2
  have s2428 : _ ∧ (Form.rowPair (.residual 1 0) 1).Holds x w l (Run.r2381_v2428 V) :=
    Fx.pack (M := .residual 1 0) (p := 1) s2404.2 s2427.2
  have s2429 : _ ∧ (Form.vBitsZ 1 1 1).Holds x w l (Run.r2381_v2429 V) :=
    Fx.zext (bi := 1) (q := 1) (r := 1) u2405.2.2
  have s2430 : _ ∧ (Form.vBitsH 1 1 1).Holds x w l (Run.r2381_v2430 V) :=
    Fx.shl_v (bi := 1) (q := 1) (r := 1) s2429.2
  have s2431 : _ ∧ (Form.diff 1 1 1).Holds x w l (Run.r2381_v2431 V) :=
    Fx.sub (bi := 1) (q := 1) (r := 1) s2430.2
      (h.get (r := 1535) (f := .regC (.project .kd 1 1 8) 1) (by decide))
  have s2432 : _ ∧ (Form.regC (.residual 1 1) 1).Holds x w l (Run.r2381_v2432 V) :=
    Fx.mul (bi := 1) (q := 1) (r := 1) (e := 0) rfl (h.get (r := 1952) (f := .gate 0) (by decide))
      s2431.2
  have s2433 : _ ∧ (Form.narrowC (.residual 1 1) 1).Holds x w l (Run.r2381_v2433 V) :=
    Fx.narrow (M := .residual 1 1) (r := 1) s2432.2
  have s2434 : _ ∧ (Form.rowPair (.residual 1 1) 0).Holds x w l (Run.r2381_v2434 V) :=
    Fx.pack (M := .residual 1 1) (p := 0) s2410.2 s2433.2
  have s2435 : _ ∧ (Form.vBitsZ 1 1 3).Holds x w l (Run.r2381_v2435 V) :=
    Fx.zext (bi := 1) (q := 1) (r := 3) u2411.2.2
  have s2436 : _ ∧ (Form.vBitsH 1 1 3).Holds x w l (Run.r2381_v2436 V) :=
    Fx.shl_v (bi := 1) (q := 1) (r := 3) s2435.2
  have s2437 : _ ∧ (Form.diff 1 1 3).Holds x w l (Run.r2381_v2437 V) :=
    Fx.sub (bi := 1) (q := 1) (r := 3) s2436.2
      (h.get (r := 1537) (f := .regC (.project .kd 1 1 8) 3) (by decide))
  have s2438 : _ ∧ (Form.regC (.residual 1 1) 3).Holds x w l (Run.r2381_v2438 V) :=
    Fx.mul (bi := 1) (q := 1) (r := 3) (e := 1) rfl (h.get (r := 1956) (f := .gate 1) (by decide))
      s2437.2
  have s2439 : _ ∧ (Form.narrowC (.residual 1 1) 3).Holds x w l (Run.r2381_v2439 V) :=
    Fx.narrow (M := .residual 1 1) (r := 3) s2438.2
  have s2440 : _ ∧ (Form.rowPair (.residual 1 1) 1).Holds x w l (Run.r2381_v2440 V) :=
    Fx.pack (M := .residual 1 1) (p := 1) s2416.2 s2439.2
  have hc : Run.r2381_cond V := by
    unfold Run.r2381_cond
    repeat' apply And.intro
    any_goals exact True.intro
    exacts [s2381.1, s2382.1, s2383.1, s2384.1, s2385.1, s2386.1, s2387.1, s2388.1, s2389.1,
      s2390.1, s2391.1, s2392.1, u2393.1, s2394.1, s2395.1, s2396.1, s2397.1, s2398.1, u2399.1,
      s2400.1, s2401.1, s2402.1, s2403.1, s2404.1, u2405.1, s2406.1, s2407.1, s2408.1, s2409.1,
      s2410.1, u2411.1, s2412.1, s2413.1, s2414.1, s2415.1, s2416.1, s2417.1, s2418.1, s2419.1,
      s2420.1, s2421.1, s2422.1, s2423.1, s2424.1, s2425.1, s2426.1, s2427.1, s2428.1, s2429.1,
      s2430.1, s2431.1, s2432.1, s2433.1, s2434.1, s2435.1, s2436.1, s2437.1, s2438.1, s2439.1,
      s2440.1]
  refine ⟨hc, ?_⟩
  exact
    Table.Outs.cons rfl s2422.2 <|
    Table.Outs.cons rfl s2428.2 <|
    Table.Outs.cons rfl s2434.2 <|
    Table.Outs.cons rfl s2440.2 <|
    Table.Outs.cons rfl s2383.2 <|
    Table.Outs.cons rfl s2386.2 <|
    Table.Outs.cons rfl s2389.2 <|
    Table.Outs.cons rfl s2392.2 <|
    Table.Outs.nil

/-- The data registers before run `r2447`: those live at instruction 2446 and the ones its event
writes. -/
@[expose]
def M2447 : Table :=
  [(1579, .regA (.inv) 0), (1580, .regA (.inv) 1), (1581, .regA (.inv) 2), (1582, .regA (.inv) 3),
   (1609, .regB (.residual 1 1) 0), (1610, .regB (.residual 1 1) 1),
   (1611, .regC (.correction 1 0) 0), (1612, .regC (.correction 1 0) 1),
   (1613, .regC (.correction 1 0) 2), (1614, .regC (.correction 1 0) 3),
   (1615, .regC (.correction 1 1) 0), (1616, .regC (.correction 1 1) 1),
   (1617, .regC (.correction 1 1) 2), (1618, .regC (.correction 1 1) 3),
   (1620, .rowPair (.correction 0 0) 0), (1621, .rowPair (.correction 0 0) 1),
   (1622, .rowPair (.correction 0 1) 0), (1623, .rowPair (.correction 0 1) 1),
   (1630, .regC (.project .qd 0 0 8) 0), (1631, .regC (.project .qd 0 0 8) 1),
   (1632, .regC (.project .qd 0 0 8) 2), (1633, .regC (.project .qd 0 0 8) 3),
   (1636, .regC (.project .qd 0 1 8) 0), (1637, .regC (.project .qd 0 1 8) 1),
   (1638, .regC (.project .qd 0 1 8) 2), (1639, .regC (.project .qd 0 1 8) 3),
   (1654, .regC (.project .qd 1 0 8) 0), (1655, .regC (.project .qd 1 0 8) 1),
   (1656, .regC (.project .qd 1 0 8) 2), (1657, .regC (.project .qd 1 0 8) 3),
   (1660, .regC (.project .qd 1 1 8) 0), (1661, .regC (.project .qd 1 1 8) 1),
   (1662, .regC (.project .qd 1 1 8) 2), (1663, .regC (.project .qd 1 1 8) 3),
   (2118, .carry 5 1 1 3), (2119, .carry 5 1 1 2), (2120, .carry 5 1 1 1), (2121, .carry 5 1 1 0),
   (2122, .carry 5 1 0 3), (2123, .carry 5 1 0 2), (2124, .carry 5 1 0 1), (2125, .carry 5 1 0 0),
   (2126, .carry 5 0 1 3), (2127, .carry 5 0 1 2), (2128, .carry 5 0 1 1), (2129, .carry 5 0 1 0),
   (2130, .carry 5 0 0 3), (2131, .carry 5 0 0 2), (2132, .carry 5 0 0 1), (2133, .carry 5 0 0 0),
   (2134, .carry 4 1 1 3), (2135, .carry 4 1 1 2), (2136, .carry 4 1 1 1), (2137, .carry 4 1 1 0),
   (2138, .carry 4 1 0 3), (2139, .carry 4 1 0 2), (2140, .carry 4 1 0 1), (2141, .carry 4 1 0 0),
   (2142, .carry 4 0 1 3), (2143, .carry 4 0 1 2), (2144, .carry 4 0 1 1), (2145, .carry 4 0 1 0),
   (2146, .carry 4 0 0 3), (2147, .carry 4 0 0 2), (2148, .carry 4 0 0 1), (2149, .carry 4 0 0 0),
   (2150, .carry 3 1 1 3), (2151, .carry 3 1 1 2), (2152, .carry 3 1 1 1), (2153, .carry 3 1 1 0),
   (2154, .carry 3 1 0 3), (2155, .carry 3 1 0 2), (2156, .carry 3 1 0 1), (2157, .carry 3 1 0 0),
   (2158, .carry 3 0 1 3), (2159, .carry 3 0 1 2), (2160, .carry 3 0 1 1), (2161, .carry 3 0 1 0),
   (2162, .carry 3 0 0 3), (2163, .carry 3 0 0 2), (2164, .carry 3 0 0 1), (2165, .carry 3 0 0 0),
   (2166, .carry 2 1 1 3), (2167, .carry 2 1 1 2), (2168, .carry 2 1 1 1), (2169, .carry 2 1 1 0),
   (2170, .carry 2 1 0 3), (2171, .carry 2 1 0 2), (2172, .carry 2 1 0 1), (2173, .carry 2 1 0 0),
   (2174, .carry 2 0 1 3), (2175, .carry 2 0 1 2), (2176, .carry 2 0 1 1), (2177, .carry 2 0 1 0),
   (2178, .carry 2 0 0 3), (2179, .carry 2 0 0 2), (2180, .carry 2 0 0 1), (2181, .carry 2 0 0 0),
   (2182, .carry 1 1 1 3), (2183, .carry 1 1 1 2), (2184, .carry 1 1 1 1), (2185, .carry 1 1 1 0),
   (2186, .carry 1 1 0 3), (2187, .carry 1 1 0 2), (2188, .carry 1 1 0 1), (2189, .carry 1 1 0 0),
   (2190, .carry 1 0 1 3), (2191, .carry 1 0 1 2), (2192, .carry 1 0 1 1), (2193, .carry 1 0 1 0),
   (2194, .carry 1 0 0 3), (2195, .carry 1 0 0 2), (2196, .carry 1 0 0 1), (2197, .carry 1 0 0 0),
   (2198, .carry 0 1 1 3), (2199, .carry 0 1 1 2), (2200, .carry 0 1 1 1), (2201, .carry 0 1 1 0),
   (2202, .carry 0 1 0 3), (2203, .carry 0 1 0 2), (2204, .carry 0 1 0 1), (2205, .carry 0 1 0 0),
   (2206, .carry 0 0 1 3), (2207, .carry 0 0 1 2), (2208, .carry 0 0 1 1), (2209, .carry 0 0 1 0),
   (2210, .carry 0 0 0 3), (2211, .carry 0 0 0 2), (2212, .carry 0 0 0 1), (2213, .carry 0 0 0 0),
   (2214, .carry 6 0 0 0), (2215, .carry 6 0 0 1), (2216, .carry 6 0 0 2), (2217, .carry 6 0 0 3),
   (2218, .carry 6 0 1 0), (2219, .carry 6 0 1 1), (2220, .carry 6 0 1 2), (2221, .carry 6 0 1 3),
   (2222, .carry 6 1 0 0), (2223, .carry 6 1 0 1), (2224, .carry 6 1 0 2), (2225, .carry 6 1 0 3),
   (2226, .carry 6 1 1 0), (2227, .carry 6 1 1 1), (2228, .carry 6 1 1 2), (2229, .carry 6 1 1 3),
   (2230, .carry 7 0 0 0), (2231, .carry 7 0 0 1), (2232, .carry 7 0 0 2), (2233, .carry 7 0 0 3),
   (2234, .carry 7 0 1 0), (2235, .carry 7 0 1 1), (2236, .carry 7 0 1 2), (2237, .carry 7 0 1 3),
   (2238, .carry 7 1 0 0), (2239, .carry 7 1 0 1), (2240, .carry 7 1 0 2), (2241, .carry 7 1 0 3),
   (2242, .carry 7 1 1 0), (2243, .carry 7 1 1 1), (2244, .carry 7 1 1 2), (2245, .carry 7 1 1 3)]

/-- The registers that run `r2447` reads, with their forms before it. -/
@[expose]
def I2447 : Table :=
  [(1611, .regC (.correction 1 0) 0), (1612, .regC (.correction 1 0) 1),
   (1613, .regC (.correction 1 0) 2), (1614, .regC (.correction 1 0) 3),
   (1615, .regC (.correction 1 1) 0), (1616, .regC (.correction 1 1) 1),
   (1617, .regC (.correction 1 1) 2), (1618, .regC (.correction 1 1) 3)]

/-- The registers that run `r2447` leaves, with their forms. -/
@[expose]
def O2447 : Table :=
  [(1648, .rowPair (.correction 1 0) 0), (1649, .rowPair (.correction 1 0) 1),
   (1650, .rowPair (.correction 1 1) 0), (1651, .rowPair (.correction 1 1) 1)]

/-- **Run `r2447`** (12 instructions from 2447): on inputs that hold their forms no instruction
faults, and the registers it leaves hold theirs. -/
theorem r2447_spec {x : Inputs} {w l : ℕ} (hl : l < 32) {V : ℕ → Value}
    (h : Table.Holds I2447 x w l V) :
    Run.r2447_cond V ∧ Table.Outs x w l (Run.r2447_facts1 V) O2447 := by
  have s2447 : _ ∧ (Form.narrowC (.correction 1 0) 0).Holds x w l (Run.r2447_v2447 V) :=
    Fx.narrow (M := .correction 1 0) (r := 0)
      (h.get (r := 1611) (f := .regC (.correction 1 0) 0) (by decide))
  have s2448 : _ ∧ (Form.narrowC (.correction 1 0) 1).Holds x w l (Run.r2447_v2448 V) :=
    Fx.narrow (M := .correction 1 0) (r := 1)
      (h.get (r := 1612) (f := .regC (.correction 1 0) 1) (by decide))
  have s2449 : _ ∧ (Form.rowPair (.correction 1 0) 0).Holds x w l (Run.r2447_v2449 V) :=
    Fx.pack (M := .correction 1 0) (p := 0) s2447.2 s2448.2
  have s2450 : _ ∧ (Form.narrowC (.correction 1 0) 2).Holds x w l (Run.r2447_v2450 V) :=
    Fx.narrow (M := .correction 1 0) (r := 2)
      (h.get (r := 1613) (f := .regC (.correction 1 0) 2) (by decide))
  have s2451 : _ ∧ (Form.narrowC (.correction 1 0) 3).Holds x w l (Run.r2447_v2451 V) :=
    Fx.narrow (M := .correction 1 0) (r := 3)
      (h.get (r := 1614) (f := .regC (.correction 1 0) 3) (by decide))
  have s2452 : _ ∧ (Form.rowPair (.correction 1 0) 1).Holds x w l (Run.r2447_v2452 V) :=
    Fx.pack (M := .correction 1 0) (p := 1) s2450.2 s2451.2
  have s2453 : _ ∧ (Form.narrowC (.correction 1 1) 0).Holds x w l (Run.r2447_v2453 V) :=
    Fx.narrow (M := .correction 1 1) (r := 0)
      (h.get (r := 1615) (f := .regC (.correction 1 1) 0) (by decide))
  have s2454 : _ ∧ (Form.narrowC (.correction 1 1) 1).Holds x w l (Run.r2447_v2454 V) :=
    Fx.narrow (M := .correction 1 1) (r := 1)
      (h.get (r := 1616) (f := .regC (.correction 1 1) 1) (by decide))
  have s2455 : _ ∧ (Form.rowPair (.correction 1 1) 0).Holds x w l (Run.r2447_v2455 V) :=
    Fx.pack (M := .correction 1 1) (p := 0) s2453.2 s2454.2
  have s2456 : _ ∧ (Form.narrowC (.correction 1 1) 2).Holds x w l (Run.r2447_v2456 V) :=
    Fx.narrow (M := .correction 1 1) (r := 2)
      (h.get (r := 1617) (f := .regC (.correction 1 1) 2) (by decide))
  have s2457 : _ ∧ (Form.narrowC (.correction 1 1) 3).Holds x w l (Run.r2447_v2457 V) :=
    Fx.narrow (M := .correction 1 1) (r := 3)
      (h.get (r := 1618) (f := .regC (.correction 1 1) 3) (by decide))
  have s2458 : _ ∧ (Form.rowPair (.correction 1 1) 1).Holds x w l (Run.r2447_v2458 V) :=
    Fx.pack (M := .correction 1 1) (p := 1) s2456.2 s2457.2
  have hc : Run.r2447_cond V := by
    unfold Run.r2447_cond
    repeat' apply And.intro
    any_goals exact True.intro
    exacts [s2447.1, s2448.1, s2449.1, s2450.1, s2451.1, s2452.1, s2453.1, s2454.1, s2455.1,
      s2456.1, s2457.1, s2458.1]
  refine ⟨hc, ?_⟩
  exact
    Table.Outs.cons rfl s2449.2 <|
    Table.Outs.cons rfl s2452.2 <|
    Table.Outs.cons rfl s2455.2 <|
    Table.Outs.cons rfl s2458.2 <|
    Table.Outs.nil

/-- The data registers before run `r2467`: those live at instruction 2466 and the ones its event
writes. -/
@[expose]
def M2467 : Table :=
  [(1624, .regA (.mqk) 0), (1625, .regA (.mqk) 1), (1626, .regA (.mqk) 2), (1627, .regA (.mqk) 3),
   (1628, .regB (.correction 0 0) 0), (1629, .regB (.correction 0 0) 1),
   (1634, .regB (.correction 0 1) 0), (1635, .regB (.correction 0 1) 1),
   (1636, .regC (.project .qd 0 1 8) 0), (1637, .regC (.project .qd 0 1 8) 1),
   (1638, .regC (.project .qd 0 1 8) 2), (1639, .regC (.project .qd 0 1 8) 3),
   (1640, .regC (.output 0 0) 0), (1641, .regC (.output 0 0) 1), (1642, .regC (.output 0 0) 2),
   (1643, .regC (.output 0 0) 3), (1644, .regC (.output 0 1) 0), (1645, .regC (.output 0 1) 1),
   (1646, .regC (.output 0 1) 2), (1647, .regC (.output 0 1) 3),
   (1648, .rowPair (.correction 1 0) 0), (1649, .rowPair (.correction 1 0) 1),
   (1650, .rowPair (.correction 1 1) 0), (1651, .rowPair (.correction 1 1) 1),
   (1654, .regC (.project .qd 1 0 8) 0), (1655, .regC (.project .qd 1 0 8) 1),
   (1656, .regC (.project .qd 1 0 8) 2), (1657, .regC (.project .qd 1 0 8) 3),
   (1660, .regC (.project .qd 1 1 8) 0), (1661, .regC (.project .qd 1 1 8) 1),
   (1662, .regC (.project .qd 1 1 8) 2), (1663, .regC (.project .qd 1 1 8) 3),
   (2118, .carry 5 1 1 3), (2119, .carry 5 1 1 2), (2120, .carry 5 1 1 1), (2121, .carry 5 1 1 0),
   (2122, .carry 5 1 0 3), (2123, .carry 5 1 0 2), (2124, .carry 5 1 0 1), (2125, .carry 5 1 0 0),
   (2126, .carry 5 0 1 3), (2127, .carry 5 0 1 2), (2128, .carry 5 0 1 1), (2129, .carry 5 0 1 0),
   (2130, .carry 5 0 0 3), (2131, .carry 5 0 0 2), (2132, .carry 5 0 0 1), (2133, .carry 5 0 0 0),
   (2134, .carry 4 1 1 3), (2135, .carry 4 1 1 2), (2136, .carry 4 1 1 1), (2137, .carry 4 1 1 0),
   (2138, .carry 4 1 0 3), (2139, .carry 4 1 0 2), (2140, .carry 4 1 0 1), (2141, .carry 4 1 0 0),
   (2142, .carry 4 0 1 3), (2143, .carry 4 0 1 2), (2144, .carry 4 0 1 1), (2145, .carry 4 0 1 0),
   (2146, .carry 4 0 0 3), (2147, .carry 4 0 0 2), (2148, .carry 4 0 0 1), (2149, .carry 4 0 0 0),
   (2150, .carry 3 1 1 3), (2151, .carry 3 1 1 2), (2152, .carry 3 1 1 1), (2153, .carry 3 1 1 0),
   (2154, .carry 3 1 0 3), (2155, .carry 3 1 0 2), (2156, .carry 3 1 0 1), (2157, .carry 3 1 0 0),
   (2158, .carry 3 0 1 3), (2159, .carry 3 0 1 2), (2160, .carry 3 0 1 1), (2161, .carry 3 0 1 0),
   (2162, .carry 3 0 0 3), (2163, .carry 3 0 0 2), (2164, .carry 3 0 0 1), (2165, .carry 3 0 0 0),
   (2166, .carry 2 1 1 3), (2167, .carry 2 1 1 2), (2168, .carry 2 1 1 1), (2169, .carry 2 1 1 0),
   (2170, .carry 2 1 0 3), (2171, .carry 2 1 0 2), (2172, .carry 2 1 0 1), (2173, .carry 2 1 0 0),
   (2174, .carry 2 0 1 3), (2175, .carry 2 0 1 2), (2176, .carry 2 0 1 1), (2177, .carry 2 0 1 0),
   (2178, .carry 2 0 0 3), (2179, .carry 2 0 0 2), (2180, .carry 2 0 0 1), (2181, .carry 2 0 0 0),
   (2182, .carry 1 1 1 3), (2183, .carry 1 1 1 2), (2184, .carry 1 1 1 1), (2185, .carry 1 1 1 0),
   (2186, .carry 1 1 0 3), (2187, .carry 1 1 0 2), (2188, .carry 1 1 0 1), (2189, .carry 1 1 0 0),
   (2190, .carry 1 0 1 3), (2191, .carry 1 0 1 2), (2192, .carry 1 0 1 1), (2193, .carry 1 0 1 0),
   (2194, .carry 1 0 0 3), (2195, .carry 1 0 0 2), (2196, .carry 1 0 0 1), (2197, .carry 1 0 0 0),
   (2198, .carry 0 1 1 3), (2199, .carry 0 1 1 2), (2200, .carry 0 1 1 1), (2201, .carry 0 1 1 0),
   (2202, .carry 0 1 0 3), (2203, .carry 0 1 0 2), (2204, .carry 0 1 0 1), (2205, .carry 0 1 0 0),
   (2206, .carry 0 0 1 3), (2207, .carry 0 0 1 2), (2208, .carry 0 0 1 1), (2209, .carry 0 0 1 0),
   (2210, .carry 0 0 0 3), (2211, .carry 0 0 0 2), (2212, .carry 0 0 0 1), (2213, .carry 0 0 0 0),
   (2214, .carry 6 0 0 0), (2215, .carry 6 0 0 1), (2216, .carry 6 0 0 2), (2217, .carry 6 0 0 3),
   (2218, .carry 6 0 1 0), (2219, .carry 6 0 1 1), (2220, .carry 6 0 1 2), (2221, .carry 6 0 1 3),
   (2222, .carry 6 1 0 0), (2223, .carry 6 1 0 1), (2224, .carry 6 1 0 2), (2225, .carry 6 1 0 3),
   (2226, .carry 6 1 1 0), (2227, .carry 6 1 1 1), (2228, .carry 6 1 1 2), (2229, .carry 6 1 1 3),
   (2230, .carry 7 0 0 0), (2231, .carry 7 0 0 1), (2232, .carry 7 0 0 2), (2233, .carry 7 0 0 3),
   (2234, .carry 7 0 1 0), (2235, .carry 7 0 1 1), (2236, .carry 7 0 1 2), (2237, .carry 7 0 1 3),
   (2238, .carry 7 1 0 0), (2239, .carry 7 1 0 1), (2240, .carry 7 1 0 2), (2241, .carry 7 1 0 3),
   (2242, .carry 7 1 1 0), (2243, .carry 7 1 1 1), (2244, .carry 7 1 1 2), (2245, .carry 7 1 1 3)]

/-- The registers that run `r2467` reads, with their forms before it. -/
@[expose]
def I2467 : Table :=
  [(1640, .regC (.output 0 0) 0), (1641, .regC (.output 0 0) 1), (1642, .regC (.output 0 0) 2),
   (1643, .regC (.output 0 0) 3), (1644, .regC (.output 0 1) 0), (1645, .regC (.output 0 1) 1),
   (1646, .regC (.output 0 1) 2), (1647, .regC (.output 0 1) 3)]

/-- The registers that run `r2467` leaves, with their forms. -/
@[expose]
def O2467 : Table :=
  [(1673, .rowPair (.output 0 0) 0), (1674, .rowPair (.output 0 0) 1),
   (1675, .rowPair (.output 0 1) 0), (1676, .rowPair (.output 0 1) 1)]

/-- **Run `r2467`** (12 instructions from 2467): on inputs that hold their forms no instruction
faults, and the registers it leaves hold theirs. -/
theorem r2467_spec {x : Inputs} {w l : ℕ} (hl : l < 32) {V : ℕ → Value}
    (h : Table.Holds I2467 x w l V) :
    Run.r2467_cond V ∧ Table.Outs x w l (Run.r2467_facts1 V) O2467 := by
  have s2467 : _ ∧ (Form.narrowC (.output 0 0) 0).Holds x w l (Run.r2467_v2467 V) :=
    Fx.narrow (M := .output 0 0) (r := 0)
      (h.get (r := 1640) (f := .regC (.output 0 0) 0) (by decide))
  have s2468 : _ ∧ (Form.narrowC (.output 0 0) 1).Holds x w l (Run.r2467_v2468 V) :=
    Fx.narrow (M := .output 0 0) (r := 1)
      (h.get (r := 1641) (f := .regC (.output 0 0) 1) (by decide))
  have s2469 : _ ∧ (Form.rowPair (.output 0 0) 0).Holds x w l (Run.r2467_v2469 V) :=
    Fx.pack (M := .output 0 0) (p := 0) s2467.2 s2468.2
  have s2470 : _ ∧ (Form.narrowC (.output 0 0) 2).Holds x w l (Run.r2467_v2470 V) :=
    Fx.narrow (M := .output 0 0) (r := 2)
      (h.get (r := 1642) (f := .regC (.output 0 0) 2) (by decide))
  have s2471 : _ ∧ (Form.narrowC (.output 0 0) 3).Holds x w l (Run.r2467_v2471 V) :=
    Fx.narrow (M := .output 0 0) (r := 3)
      (h.get (r := 1643) (f := .regC (.output 0 0) 3) (by decide))
  have s2472 : _ ∧ (Form.rowPair (.output 0 0) 1).Holds x w l (Run.r2467_v2472 V) :=
    Fx.pack (M := .output 0 0) (p := 1) s2470.2 s2471.2
  have s2473 : _ ∧ (Form.narrowC (.output 0 1) 0).Holds x w l (Run.r2467_v2473 V) :=
    Fx.narrow (M := .output 0 1) (r := 0)
      (h.get (r := 1644) (f := .regC (.output 0 1) 0) (by decide))
  have s2474 : _ ∧ (Form.narrowC (.output 0 1) 1).Holds x w l (Run.r2467_v2474 V) :=
    Fx.narrow (M := .output 0 1) (r := 1)
      (h.get (r := 1645) (f := .regC (.output 0 1) 1) (by decide))
  have s2475 : _ ∧ (Form.rowPair (.output 0 1) 0).Holds x w l (Run.r2467_v2475 V) :=
    Fx.pack (M := .output 0 1) (p := 0) s2473.2 s2474.2
  have s2476 : _ ∧ (Form.narrowC (.output 0 1) 2).Holds x w l (Run.r2467_v2476 V) :=
    Fx.narrow (M := .output 0 1) (r := 2)
      (h.get (r := 1646) (f := .regC (.output 0 1) 2) (by decide))
  have s2477 : _ ∧ (Form.narrowC (.output 0 1) 3).Holds x w l (Run.r2467_v2477 V) :=
    Fx.narrow (M := .output 0 1) (r := 3)
      (h.get (r := 1647) (f := .regC (.output 0 1) 3) (by decide))
  have s2478 : _ ∧ (Form.rowPair (.output 0 1) 1).Holds x w l (Run.r2467_v2478 V) :=
    Fx.pack (M := .output 0 1) (p := 1) s2476.2 s2477.2
  have hc : Run.r2467_cond V := by
    unfold Run.r2467_cond
    repeat' apply And.intro
    any_goals exact True.intro
    exacts [s2467.1, s2468.1, s2469.1, s2470.1, s2471.1, s2472.1, s2473.1, s2474.1, s2475.1,
      s2476.1, s2477.1, s2478.1]
  refine ⟨hc, ?_⟩
  exact
    Table.Outs.cons rfl s2469.2 <|
    Table.Outs.cons rfl s2472.2 <|
    Table.Outs.cons rfl s2475.2 <|
    Table.Outs.cons rfl s2478.2 <|
    Table.Outs.nil

/-- The data registers before run `r2485`: those live at instruction 2484 and the ones its event
writes. -/
@[expose]
def M2485 : Table :=
  [(1624, .regA (.mqk) 0), (1625, .regA (.mqk) 1), (1626, .regA (.mqk) 2), (1627, .regA (.mqk) 3),
   (1628, .regB (.correction 0 0) 0), (1629, .regB (.correction 0 0) 1),
   (1634, .regB (.correction 0 1) 0), (1635, .regB (.correction 0 1) 1),
   (1652, .regB (.correction 1 0) 0), (1653, .regB (.correction 1 0) 1),
   (1658, .regB (.correction 1 1) 0), (1659, .regB (.correction 1 1) 1),
   (1660, .regC (.project .qd 1 1 8) 0), (1661, .regC (.project .qd 1 1 8) 1),
   (1662, .regC (.project .qd 1 1 8) 2), (1663, .regC (.project .qd 1 1 8) 3),
   (1664, .regC (.output 1 0) 0), (1665, .regC (.output 1 0) 1), (1666, .regC (.output 1 0) 2),
   (1667, .regC (.output 1 0) 3), (1668, .regC (.output 1 1) 0), (1669, .regC (.output 1 1) 1),
   (1670, .regC (.output 1 1) 2), (1671, .regC (.output 1 1) 3), (1673, .rowPair (.output 0 0) 0),
   (1674, .rowPair (.output 0 0) 1), (1675, .rowPair (.output 0 1) 0),
   (1676, .rowPair (.output 0 1) 1), (2118, .carry 5 1 1 3), (2119, .carry 5 1 1 2),
   (2120, .carry 5 1 1 1), (2121, .carry 5 1 1 0), (2122, .carry 5 1 0 3), (2123, .carry 5 1 0 2),
   (2124, .carry 5 1 0 1), (2125, .carry 5 1 0 0), (2126, .carry 5 0 1 3), (2127, .carry 5 0 1 2),
   (2128, .carry 5 0 1 1), (2129, .carry 5 0 1 0), (2130, .carry 5 0 0 3), (2131, .carry 5 0 0 2),
   (2132, .carry 5 0 0 1), (2133, .carry 5 0 0 0), (2134, .carry 4 1 1 3), (2135, .carry 4 1 1 2),
   (2136, .carry 4 1 1 1), (2137, .carry 4 1 1 0), (2138, .carry 4 1 0 3), (2139, .carry 4 1 0 2),
   (2140, .carry 4 1 0 1), (2141, .carry 4 1 0 0), (2142, .carry 4 0 1 3), (2143, .carry 4 0 1 2),
   (2144, .carry 4 0 1 1), (2145, .carry 4 0 1 0), (2146, .carry 4 0 0 3), (2147, .carry 4 0 0 2),
   (2148, .carry 4 0 0 1), (2149, .carry 4 0 0 0), (2150, .carry 3 1 1 3), (2151, .carry 3 1 1 2),
   (2152, .carry 3 1 1 1), (2153, .carry 3 1 1 0), (2154, .carry 3 1 0 3), (2155, .carry 3 1 0 2),
   (2156, .carry 3 1 0 1), (2157, .carry 3 1 0 0), (2158, .carry 3 0 1 3), (2159, .carry 3 0 1 2),
   (2160, .carry 3 0 1 1), (2161, .carry 3 0 1 0), (2162, .carry 3 0 0 3), (2163, .carry 3 0 0 2),
   (2164, .carry 3 0 0 1), (2165, .carry 3 0 0 0), (2166, .carry 2 1 1 3), (2167, .carry 2 1 1 2),
   (2168, .carry 2 1 1 1), (2169, .carry 2 1 1 0), (2170, .carry 2 1 0 3), (2171, .carry 2 1 0 2),
   (2172, .carry 2 1 0 1), (2173, .carry 2 1 0 0), (2174, .carry 2 0 1 3), (2175, .carry 2 0 1 2),
   (2176, .carry 2 0 1 1), (2177, .carry 2 0 1 0), (2178, .carry 2 0 0 3), (2179, .carry 2 0 0 2),
   (2180, .carry 2 0 0 1), (2181, .carry 2 0 0 0), (2182, .carry 1 1 1 3), (2183, .carry 1 1 1 2),
   (2184, .carry 1 1 1 1), (2185, .carry 1 1 1 0), (2186, .carry 1 1 0 3), (2187, .carry 1 1 0 2),
   (2188, .carry 1 1 0 1), (2189, .carry 1 1 0 0), (2190, .carry 1 0 1 3), (2191, .carry 1 0 1 2),
   (2192, .carry 1 0 1 1), (2193, .carry 1 0 1 0), (2194, .carry 1 0 0 3), (2195, .carry 1 0 0 2),
   (2196, .carry 1 0 0 1), (2197, .carry 1 0 0 0), (2198, .carry 0 1 1 3), (2199, .carry 0 1 1 2),
   (2200, .carry 0 1 1 1), (2201, .carry 0 1 1 0), (2202, .carry 0 1 0 3), (2203, .carry 0 1 0 2),
   (2204, .carry 0 1 0 1), (2205, .carry 0 1 0 0), (2206, .carry 0 0 1 3), (2207, .carry 0 0 1 2),
   (2208, .carry 0 0 1 1), (2209, .carry 0 0 1 0), (2210, .carry 0 0 0 3), (2211, .carry 0 0 0 2),
   (2212, .carry 0 0 0 1), (2213, .carry 0 0 0 0), (2214, .carry 6 0 0 0), (2215, .carry 6 0 0 1),
   (2216, .carry 6 0 0 2), (2217, .carry 6 0 0 3), (2218, .carry 6 0 1 0), (2219, .carry 6 0 1 1),
   (2220, .carry 6 0 1 2), (2221, .carry 6 0 1 3), (2222, .carry 6 1 0 0), (2223, .carry 6 1 0 1),
   (2224, .carry 6 1 0 2), (2225, .carry 6 1 0 3), (2226, .carry 6 1 1 0), (2227, .carry 6 1 1 1),
   (2228, .carry 6 1 1 2), (2229, .carry 6 1 1 3), (2230, .carry 7 0 0 0), (2231, .carry 7 0 0 1),
   (2232, .carry 7 0 0 2), (2233, .carry 7 0 0 3), (2234, .carry 7 0 1 0), (2235, .carry 7 0 1 1),
   (2236, .carry 7 0 1 2), (2237, .carry 7 0 1 3), (2238, .carry 7 1 0 0), (2239, .carry 7 1 0 1),
   (2240, .carry 7 1 0 2), (2241, .carry 7 1 0 3), (2242, .carry 7 1 1 0), (2243, .carry 7 1 1 1),
   (2244, .carry 7 1 1 2), (2245, .carry 7 1 1 3)]

/-- The registers that run `r2485` reads, with their forms before it. -/
@[expose]
def I2485 : Table :=
  [(1664, .regC (.output 1 0) 0), (1665, .regC (.output 1 0) 1), (1666, .regC (.output 1 0) 2),
   (1667, .regC (.output 1 0) 3), (1668, .regC (.output 1 1) 0), (1669, .regC (.output 1 1) 1),
   (1670, .regC (.output 1 1) 2), (1671, .regC (.output 1 1) 3)]

/-- The registers that run `r2485` leaves, with their forms. -/
@[expose]
def O2485 : Table :=
  [(1678, .rowPair (.output 1 0) 0), (1679, .rowPair (.output 1 0) 1),
   (1680, .rowPair (.output 1 1) 0), (1681, .rowPair (.output 1 1) 1)]

/-- **Run `r2485`** (12 instructions from 2485): on inputs that hold their forms no instruction
faults, and the registers it leaves hold theirs. -/
theorem r2485_spec {x : Inputs} {w l : ℕ} (hl : l < 32) {V : ℕ → Value}
    (h : Table.Holds I2485 x w l V) :
    Run.r2485_cond V ∧ Table.Outs x w l (Run.r2485_facts1 V) O2485 := by
  have s2485 : _ ∧ (Form.narrowC (.output 1 0) 0).Holds x w l (Run.r2485_v2485 V) :=
    Fx.narrow (M := .output 1 0) (r := 0)
      (h.get (r := 1664) (f := .regC (.output 1 0) 0) (by decide))
  have s2486 : _ ∧ (Form.narrowC (.output 1 0) 1).Holds x w l (Run.r2485_v2486 V) :=
    Fx.narrow (M := .output 1 0) (r := 1)
      (h.get (r := 1665) (f := .regC (.output 1 0) 1) (by decide))
  have s2487 : _ ∧ (Form.rowPair (.output 1 0) 0).Holds x w l (Run.r2485_v2487 V) :=
    Fx.pack (M := .output 1 0) (p := 0) s2485.2 s2486.2
  have s2488 : _ ∧ (Form.narrowC (.output 1 0) 2).Holds x w l (Run.r2485_v2488 V) :=
    Fx.narrow (M := .output 1 0) (r := 2)
      (h.get (r := 1666) (f := .regC (.output 1 0) 2) (by decide))
  have s2489 : _ ∧ (Form.narrowC (.output 1 0) 3).Holds x w l (Run.r2485_v2489 V) :=
    Fx.narrow (M := .output 1 0) (r := 3)
      (h.get (r := 1667) (f := .regC (.output 1 0) 3) (by decide))
  have s2490 : _ ∧ (Form.rowPair (.output 1 0) 1).Holds x w l (Run.r2485_v2490 V) :=
    Fx.pack (M := .output 1 0) (p := 1) s2488.2 s2489.2
  have s2491 : _ ∧ (Form.narrowC (.output 1 1) 0).Holds x w l (Run.r2485_v2491 V) :=
    Fx.narrow (M := .output 1 1) (r := 0)
      (h.get (r := 1668) (f := .regC (.output 1 1) 0) (by decide))
  have s2492 : _ ∧ (Form.narrowC (.output 1 1) 1).Holds x w l (Run.r2485_v2492 V) :=
    Fx.narrow (M := .output 1 1) (r := 1)
      (h.get (r := 1669) (f := .regC (.output 1 1) 1) (by decide))
  have s2493 : _ ∧ (Form.rowPair (.output 1 1) 0).Holds x w l (Run.r2485_v2493 V) :=
    Fx.pack (M := .output 1 1) (p := 0) s2491.2 s2492.2
  have s2494 : _ ∧ (Form.narrowC (.output 1 1) 2).Holds x w l (Run.r2485_v2494 V) :=
    Fx.narrow (M := .output 1 1) (r := 2)
      (h.get (r := 1670) (f := .regC (.output 1 1) 2) (by decide))
  have s2495 : _ ∧ (Form.narrowC (.output 1 1) 3).Holds x w l (Run.r2485_v2495 V) :=
    Fx.narrow (M := .output 1 1) (r := 3)
      (h.get (r := 1671) (f := .regC (.output 1 1) 3) (by decide))
  have s2496 : _ ∧ (Form.rowPair (.output 1 1) 1).Holds x w l (Run.r2485_v2496 V) :=
    Fx.pack (M := .output 1 1) (p := 1) s2494.2 s2495.2
  have hc : Run.r2485_cond V := by
    unfold Run.r2485_cond
    repeat' apply And.intro
    any_goals exact True.intro
    exacts [s2485.1, s2486.1, s2487.1, s2488.1, s2489.1, s2490.1, s2491.1, s2492.1, s2493.1,
      s2494.1, s2495.1, s2496.1]
  refine ⟨hc, ?_⟩
  exact
    Table.Outs.cons rfl s2487.2 <|
    Table.Outs.cons rfl s2490.2 <|
    Table.Outs.cons rfl s2493.2 <|
    Table.Outs.cons rfl s2496.2 <|
    Table.Outs.nil

/-- The data registers before run `r2523`: those live at instruction 2522 and the ones its event
writes. -/
@[expose]
def M2523 : Table :=
  [(1628, .regB (.correction 0 0) 0), (1629, .regB (.correction 0 0) 1),
   (1634, .regB (.correction 0 1) 0), (1635, .regB (.correction 0 1) 1),
   (1652, .regB (.correction 1 0) 0), (1653, .regB (.correction 1 0) 1),
   (1658, .regB (.correction 1 1) 0), (1659, .regB (.correction 1 1) 1),
   (1683, .regC (.update 0 0 0) 0), (1684, .regC (.update 0 0 0) 1),
   (1685, .regC (.update 0 0 0) 2), (1686, .regC (.update 0 0 0) 3),
   (1691, .regC (.update 0 1 0) 0), (1692, .regC (.update 0 1 0) 1),
   (1693, .regC (.update 0 1 0) 2), (1694, .regC (.update 0 1 0) 3),
   (1695, .regC (.update 1 0 0) 0), (1696, .regC (.update 1 0 0) 1),
   (1697, .regC (.update 1 0 0) 2), (1698, .regC (.update 1 0 0) 3),
   (1699, .regC (.update 1 1 0) 0), (1700, .regC (.update 1 1 0) 1),
   (1701, .regC (.update 1 1 0) 2), (1702, .regC (.update 1 1 0) 3), (1716, .regA (.keyBlockT 1) 0),
   (1717, .regA (.keyBlockT 1) 1), (1718, .regA (.keyBlockT 1) 2), (1719, .regA (.keyBlockT 1) 3),
   (2015, .decay 0 0), (2016, .decay 0 1), (2017, .decay 1 0), (2018, .decay 1 1),
   (2118, .carry 5 1 1 3), (2119, .carry 5 1 1 2), (2120, .carry 5 1 1 1), (2121, .carry 5 1 1 0),
   (2122, .carry 5 1 0 3), (2123, .carry 5 1 0 2), (2124, .carry 5 1 0 1), (2125, .carry 5 1 0 0),
   (2126, .carry 5 0 1 3), (2127, .carry 5 0 1 2), (2128, .carry 5 0 1 1), (2129, .carry 5 0 1 0),
   (2130, .carry 5 0 0 3), (2131, .carry 5 0 0 2), (2132, .carry 5 0 0 1), (2133, .carry 5 0 0 0),
   (2134, .carry 4 1 1 3), (2135, .carry 4 1 1 2), (2136, .carry 4 1 1 1), (2137, .carry 4 1 1 0),
   (2138, .carry 4 1 0 3), (2139, .carry 4 1 0 2), (2140, .carry 4 1 0 1), (2141, .carry 4 1 0 0),
   (2142, .carry 4 0 1 3), (2143, .carry 4 0 1 2), (2144, .carry 4 0 1 1), (2145, .carry 4 0 1 0),
   (2146, .carry 4 0 0 3), (2147, .carry 4 0 0 2), (2148, .carry 4 0 0 1), (2149, .carry 4 0 0 0),
   (2150, .carry 3 1 1 3), (2151, .carry 3 1 1 2), (2152, .carry 3 1 1 1), (2153, .carry 3 1 1 0),
   (2154, .carry 3 1 0 3), (2155, .carry 3 1 0 2), (2156, .carry 3 1 0 1), (2157, .carry 3 1 0 0),
   (2158, .carry 3 0 1 3), (2159, .carry 3 0 1 2), (2160, .carry 3 0 1 1), (2161, .carry 3 0 1 0),
   (2162, .carry 3 0 0 3), (2163, .carry 3 0 0 2), (2164, .carry 3 0 0 1), (2165, .carry 3 0 0 0),
   (2166, .carry 2 1 1 3), (2167, .carry 2 1 1 2), (2168, .carry 2 1 1 1), (2169, .carry 2 1 1 0),
   (2170, .carry 2 1 0 3), (2171, .carry 2 1 0 2), (2172, .carry 2 1 0 1), (2173, .carry 2 1 0 0),
   (2174, .carry 2 0 1 3), (2175, .carry 2 0 1 2), (2176, .carry 2 0 1 1), (2177, .carry 2 0 1 0),
   (2178, .carry 2 0 0 3), (2179, .carry 2 0 0 2), (2180, .carry 2 0 0 1), (2181, .carry 2 0 0 0),
   (2182, .carry 1 1 1 3), (2183, .carry 1 1 1 2), (2184, .carry 1 1 1 1), (2185, .carry 1 1 1 0),
   (2186, .carry 1 1 0 3), (2187, .carry 1 1 0 2), (2188, .carry 1 1 0 1), (2189, .carry 1 1 0 0),
   (2190, .carry 1 0 1 3), (2191, .carry 1 0 1 2), (2192, .carry 1 0 1 1), (2193, .carry 1 0 1 0),
   (2194, .carry 1 0 0 3), (2195, .carry 1 0 0 2), (2196, .carry 1 0 0 1), (2197, .carry 1 0 0 0),
   (2198, .carry 0 1 1 3), (2199, .carry 0 1 1 2), (2200, .carry 0 1 1 1), (2201, .carry 0 1 1 0),
   (2202, .carry 0 1 0 3), (2203, .carry 0 1 0 2), (2204, .carry 0 1 0 1), (2205, .carry 0 1 0 0),
   (2206, .carry 0 0 1 3), (2207, .carry 0 0 1 2), (2208, .carry 0 0 1 1), (2209, .carry 0 0 1 0),
   (2210, .carry 0 0 0 3), (2211, .carry 0 0 0 2), (2212, .carry 0 0 0 1), (2213, .carry 0 0 0 0),
   (2214, .carry 6 0 0 0), (2215, .carry 6 0 0 1), (2216, .carry 6 0 0 2), (2217, .carry 6 0 0 3),
   (2218, .carry 6 0 1 0), (2219, .carry 6 0 1 1), (2220, .carry 6 0 1 2), (2221, .carry 6 0 1 3),
   (2222, .carry 6 1 0 0), (2223, .carry 6 1 0 1), (2224, .carry 6 1 0 2), (2225, .carry 6 1 0 3),
   (2226, .carry 6 1 1 0), (2227, .carry 6 1 1 1), (2228, .carry 6 1 1 2), (2229, .carry 6 1 1 3),
   (2230, .carry 7 0 0 0), (2231, .carry 7 0 0 1), (2232, .carry 7 0 0 2), (2233, .carry 7 0 0 3),
   (2234, .carry 7 0 1 0), (2235, .carry 7 0 1 1), (2236, .carry 7 0 1 2), (2237, .carry 7 0 1 3),
   (2238, .carry 7 1 0 0), (2239, .carry 7 1 0 1), (2240, .carry 7 1 0 2), (2241, .carry 7 1 0 3),
   (2242, .carry 7 1 1 0), (2243, .carry 7 1 1 1), (2244, .carry 7 1 1 2), (2245, .carry 7 1 1 3)]

/-- The registers that run `r2523` reads, with their forms before it. -/
@[expose]
def I2523 : Table :=
  [(1683, .regC (.update 0 0 0) 0), (1684, .regC (.update 0 0 0) 1),
   (1685, .regC (.update 0 0 0) 2), (1686, .regC (.update 0 0 0) 3),
   (1691, .regC (.update 0 1 0) 0), (1692, .regC (.update 0 1 0) 1),
   (1693, .regC (.update 0 1 0) 2), (1694, .regC (.update 0 1 0) 3), (2015, .decay 0 0),
   (2016, .decay 0 1), (2206, .carry 0 0 1 3), (2207, .carry 0 0 1 2), (2208, .carry 0 0 1 1),
   (2209, .carry 0 0 1 0), (2210, .carry 0 0 0 3), (2211, .carry 0 0 0 2), (2212, .carry 0 0 0 1),
   (2213, .carry 0 0 0 0)]

/-- The registers that run `r2523` leaves, with their forms. -/
@[expose]
def O2523 : Table :=
  [(1704, .rowPair (.nextState 0 0 0) 0), (1705, .rowPair (.nextState 0 0 0) 1),
   (1706, .rowPair (.nextState 0 1 0) 0), (1707, .rowPair (.nextState 0 1 0) 1),
   (2206, .regC (.nextState 0 1 0) 3), (2207, .regC (.nextState 0 1 0) 2),
   (2208, .regC (.nextState 0 1 0) 1), (2209, .regC (.nextState 0 1 0) 0),
   (2210, .regC (.nextState 0 0 0) 3), (2211, .regC (.nextState 0 0 0) 2),
   (2212, .regC (.nextState 0 0 0) 1), (2213, .regC (.nextState 0 0 0) 0)]

/-- **Run `r2523`** (20 instructions from 2523): on inputs that hold their forms no instruction
faults, and the registers it leaves hold theirs. -/
theorem r2523_spec {x : Inputs} {w l : ℕ} (hl : l < 32) {V : ℕ → Value}
    (h : Table.Holds I2523 x w l V) :
    Run.r2523_cond V ∧ Table.Outs x w l (Run.r2523_facts2 V) O2523 := by
  have s2523 : _ ∧ (Form.regC (.nextState 0 0 0) 0).Holds x w l (Run.r2523_v2523 V) :=
    Fx.fma (m := 0) (bi := 0) (q := 0) (r := 0) (e := 0) rfl
      (h.get (r := 2213) (f := .carry 0 0 0 0) (by decide))
      (h.get (r := 2015) (f := .decay 0 0) (by decide))
      (h.get (r := 1683) (f := .regC (.update 0 0 0) 0) (by decide))
  have s2524 : _ ∧ (Form.narrowC (.nextState 0 0 0) 0).Holds x w l (Run.r2523_v2524 V) :=
    Fx.narrow (M := .nextState 0 0 0) (r := 0) s2523.2
  have s2525 : _ ∧ (Form.regC (.nextState 0 0 0) 1).Holds x w l (Run.r2523_v2525 V) :=
    Fx.fma (m := 0) (bi := 0) (q := 0) (r := 1) (e := 0) rfl
      (h.get (r := 2212) (f := .carry 0 0 0 1) (by decide))
      (h.get (r := 2015) (f := .decay 0 0) (by decide))
      (h.get (r := 1684) (f := .regC (.update 0 0 0) 1) (by decide))
  have s2526 : _ ∧ (Form.narrowC (.nextState 0 0 0) 1).Holds x w l (Run.r2523_v2526 V) :=
    Fx.narrow (M := .nextState 0 0 0) (r := 1) s2525.2
  have s2527 : _ ∧ (Form.rowPair (.nextState 0 0 0) 0).Holds x w l (Run.r2523_v2527 V) :=
    Fx.pack (M := .nextState 0 0 0) (p := 0) s2524.2 s2526.2
  have s2528 : _ ∧ (Form.regC (.nextState 0 0 0) 2).Holds x w l (Run.r2523_v2528 V) :=
    Fx.fma (m := 0) (bi := 0) (q := 0) (r := 2) (e := 1) rfl
      (h.get (r := 2211) (f := .carry 0 0 0 2) (by decide))
      (h.get (r := 2016) (f := .decay 0 1) (by decide))
      (h.get (r := 1685) (f := .regC (.update 0 0 0) 2) (by decide))
  have s2529 : _ ∧ (Form.narrowC (.nextState 0 0 0) 2).Holds x w l (Run.r2523_v2529 V) :=
    Fx.narrow (M := .nextState 0 0 0) (r := 2) s2528.2
  have s2530 : _ ∧ (Form.regC (.nextState 0 0 0) 3).Holds x w l (Run.r2523_v2530 V) :=
    Fx.fma (m := 0) (bi := 0) (q := 0) (r := 3) (e := 1) rfl
      (h.get (r := 2210) (f := .carry 0 0 0 3) (by decide))
      (h.get (r := 2016) (f := .decay 0 1) (by decide))
      (h.get (r := 1686) (f := .regC (.update 0 0 0) 3) (by decide))
  have s2531 : _ ∧ (Form.narrowC (.nextState 0 0 0) 3).Holds x w l (Run.r2523_v2531 V) :=
    Fx.narrow (M := .nextState 0 0 0) (r := 3) s2530.2
  have s2532 : _ ∧ (Form.rowPair (.nextState 0 0 0) 1).Holds x w l (Run.r2523_v2532 V) :=
    Fx.pack (M := .nextState 0 0 0) (p := 1) s2529.2 s2531.2
  have s2533 : _ ∧ (Form.regC (.nextState 0 1 0) 0).Holds x w l (Run.r2523_v2533 V) :=
    Fx.fma (m := 0) (bi := 0) (q := 1) (r := 0) (e := 0) rfl
      (h.get (r := 2209) (f := .carry 0 0 1 0) (by decide))
      (h.get (r := 2015) (f := .decay 0 0) (by decide))
      (h.get (r := 1691) (f := .regC (.update 0 1 0) 0) (by decide))
  have s2534 : _ ∧ (Form.narrowC (.nextState 0 1 0) 0).Holds x w l (Run.r2523_v2534 V) :=
    Fx.narrow (M := .nextState 0 1 0) (r := 0) s2533.2
  have s2535 : _ ∧ (Form.regC (.nextState 0 1 0) 1).Holds x w l (Run.r2523_v2535 V) :=
    Fx.fma (m := 0) (bi := 0) (q := 1) (r := 1) (e := 0) rfl
      (h.get (r := 2208) (f := .carry 0 0 1 1) (by decide))
      (h.get (r := 2015) (f := .decay 0 0) (by decide))
      (h.get (r := 1692) (f := .regC (.update 0 1 0) 1) (by decide))
  have s2536 : _ ∧ (Form.narrowC (.nextState 0 1 0) 1).Holds x w l (Run.r2523_v2536 V) :=
    Fx.narrow (M := .nextState 0 1 0) (r := 1) s2535.2
  have s2537 : _ ∧ (Form.rowPair (.nextState 0 1 0) 0).Holds x w l (Run.r2523_v2537 V) :=
    Fx.pack (M := .nextState 0 1 0) (p := 0) s2534.2 s2536.2
  have s2538 : _ ∧ (Form.regC (.nextState 0 1 0) 2).Holds x w l (Run.r2523_v2538 V) :=
    Fx.fma (m := 0) (bi := 0) (q := 1) (r := 2) (e := 1) rfl
      (h.get (r := 2207) (f := .carry 0 0 1 2) (by decide))
      (h.get (r := 2016) (f := .decay 0 1) (by decide))
      (h.get (r := 1693) (f := .regC (.update 0 1 0) 2) (by decide))
  have s2539 : _ ∧ (Form.narrowC (.nextState 0 1 0) 2).Holds x w l (Run.r2523_v2539 V) :=
    Fx.narrow (M := .nextState 0 1 0) (r := 2) s2538.2
  have s2540 : _ ∧ (Form.regC (.nextState 0 1 0) 3).Holds x w l (Run.r2523_v2540 V) :=
    Fx.fma (m := 0) (bi := 0) (q := 1) (r := 3) (e := 1) rfl
      (h.get (r := 2206) (f := .carry 0 0 1 3) (by decide))
      (h.get (r := 2016) (f := .decay 0 1) (by decide))
      (h.get (r := 1694) (f := .regC (.update 0 1 0) 3) (by decide))
  have s2541 : _ ∧ (Form.narrowC (.nextState 0 1 0) 3).Holds x w l (Run.r2523_v2541 V) :=
    Fx.narrow (M := .nextState 0 1 0) (r := 3) s2540.2
  have s2542 : _ ∧ (Form.rowPair (.nextState 0 1 0) 1).Holds x w l (Run.r2523_v2542 V) :=
    Fx.pack (M := .nextState 0 1 0) (p := 1) s2539.2 s2541.2
  have hc : Run.r2523_cond V := by
    unfold Run.r2523_cond
    repeat' apply And.intro
    any_goals exact True.intro
    exacts [s2523.1, s2524.1, s2525.1, s2526.1, s2527.1, s2528.1, s2529.1, s2530.1, s2531.1,
      s2532.1, s2533.1, s2534.1, s2535.1, s2536.1, s2537.1, s2538.1, s2539.1, s2540.1, s2541.1,
      s2542.1]
  refine ⟨hc, ?_⟩
  exact
    Table.Outs.cons rfl s2527.2 <|
    Table.Outs.cons rfl s2532.2 <|
    Table.Outs.cons rfl s2537.2 <|
    Table.Outs.cons rfl s2542.2 <|
    Table.Outs.cons rfl s2540.2 <|
    Table.Outs.cons rfl s2538.2 <|
    Table.Outs.cons rfl s2535.2 <|
    Table.Outs.cons rfl s2533.2 <|
    Table.Outs.cons rfl s2530.2 <|
    Table.Outs.cons rfl s2528.2 <|
    Table.Outs.cons rfl s2525.2 <|
    Table.Outs.cons rfl s2523.2 <|
    Table.Outs.nil

/-- The data registers before run `r2544`: those live at instruction 2543 and the ones its event
writes. -/
@[expose]
def M2544 : Table :=
  [(1628, .regB (.correction 0 0) 0), (1629, .regB (.correction 0 0) 1),
   (1634, .regB (.correction 0 1) 0), (1635, .regB (.correction 0 1) 1),
   (1652, .regB (.correction 1 0) 0), (1653, .regB (.correction 1 0) 1),
   (1658, .regB (.correction 1 1) 0), (1659, .regB (.correction 1 1) 1),
   (1695, .regC (.update 1 0 0) 0), (1696, .regC (.update 1 0 0) 1),
   (1697, .regC (.update 1 0 0) 2), (1698, .regC (.update 1 0 0) 3),
   (1699, .regC (.update 1 1 0) 0), (1700, .regC (.update 1 1 0) 1),
   (1701, .regC (.update 1 1 0) 2), (1702, .regC (.update 1 1 0) 3),
   (1704, .rowPair (.nextState 0 0 0) 0), (1705, .rowPair (.nextState 0 0 0) 1),
   (1706, .rowPair (.nextState 0 1 0) 0), (1707, .rowPair (.nextState 0 1 0) 1),
   (1716, .regA (.keyBlockT 1) 0), (1717, .regA (.keyBlockT 1) 1), (1718, .regA (.keyBlockT 1) 2),
   (1719, .regA (.keyBlockT 1) 3), (2015, .decay 0 0), (2016, .decay 0 1), (2017, .decay 1 0),
   (2018, .decay 1 1), (2118, .carry 5 1 1 3), (2119, .carry 5 1 1 2), (2120, .carry 5 1 1 1),
   (2121, .carry 5 1 1 0), (2122, .carry 5 1 0 3), (2123, .carry 5 1 0 2), (2124, .carry 5 1 0 1),
   (2125, .carry 5 1 0 0), (2126, .carry 5 0 1 3), (2127, .carry 5 0 1 2), (2128, .carry 5 0 1 1),
   (2129, .carry 5 0 1 0), (2130, .carry 5 0 0 3), (2131, .carry 5 0 0 2), (2132, .carry 5 0 0 1),
   (2133, .carry 5 0 0 0), (2134, .carry 4 1 1 3), (2135, .carry 4 1 1 2), (2136, .carry 4 1 1 1),
   (2137, .carry 4 1 1 0), (2138, .carry 4 1 0 3), (2139, .carry 4 1 0 2), (2140, .carry 4 1 0 1),
   (2141, .carry 4 1 0 0), (2142, .carry 4 0 1 3), (2143, .carry 4 0 1 2), (2144, .carry 4 0 1 1),
   (2145, .carry 4 0 1 0), (2146, .carry 4 0 0 3), (2147, .carry 4 0 0 2), (2148, .carry 4 0 0 1),
   (2149, .carry 4 0 0 0), (2150, .carry 3 1 1 3), (2151, .carry 3 1 1 2), (2152, .carry 3 1 1 1),
   (2153, .carry 3 1 1 0), (2154, .carry 3 1 0 3), (2155, .carry 3 1 0 2), (2156, .carry 3 1 0 1),
   (2157, .carry 3 1 0 0), (2158, .carry 3 0 1 3), (2159, .carry 3 0 1 2), (2160, .carry 3 0 1 1),
   (2161, .carry 3 0 1 0), (2162, .carry 3 0 0 3), (2163, .carry 3 0 0 2), (2164, .carry 3 0 0 1),
   (2165, .carry 3 0 0 0), (2166, .carry 2 1 1 3), (2167, .carry 2 1 1 2), (2168, .carry 2 1 1 1),
   (2169, .carry 2 1 1 0), (2170, .carry 2 1 0 3), (2171, .carry 2 1 0 2), (2172, .carry 2 1 0 1),
   (2173, .carry 2 1 0 0), (2174, .carry 2 0 1 3), (2175, .carry 2 0 1 2), (2176, .carry 2 0 1 1),
   (2177, .carry 2 0 1 0), (2178, .carry 2 0 0 3), (2179, .carry 2 0 0 2), (2180, .carry 2 0 0 1),
   (2181, .carry 2 0 0 0), (2182, .carry 1 1 1 3), (2183, .carry 1 1 1 2), (2184, .carry 1 1 1 1),
   (2185, .carry 1 1 1 0), (2186, .carry 1 1 0 3), (2187, .carry 1 1 0 2), (2188, .carry 1 1 0 1),
   (2189, .carry 1 1 0 0), (2190, .carry 1 0 1 3), (2191, .carry 1 0 1 2), (2192, .carry 1 0 1 1),
   (2193, .carry 1 0 1 0), (2194, .carry 1 0 0 3), (2195, .carry 1 0 0 2), (2196, .carry 1 0 0 1),
   (2197, .carry 1 0 0 0), (2198, .carry 0 1 1 3), (2199, .carry 0 1 1 2), (2200, .carry 0 1 1 1),
   (2201, .carry 0 1 1 0), (2202, .carry 0 1 0 3), (2203, .carry 0 1 0 2), (2204, .carry 0 1 0 1),
   (2205, .carry 0 1 0 0), (2206, .regC (.nextState 0 1 0) 3), (2207, .regC (.nextState 0 1 0) 2),
   (2208, .regC (.nextState 0 1 0) 1), (2209, .regC (.nextState 0 1 0) 0),
   (2210, .regC (.nextState 0 0 0) 3), (2211, .regC (.nextState 0 0 0) 2),
   (2212, .regC (.nextState 0 0 0) 1), (2213, .regC (.nextState 0 0 0) 0), (2214, .carry 6 0 0 0),
   (2215, .carry 6 0 0 1), (2216, .carry 6 0 0 2), (2217, .carry 6 0 0 3), (2218, .carry 6 0 1 0),
   (2219, .carry 6 0 1 1), (2220, .carry 6 0 1 2), (2221, .carry 6 0 1 3), (2222, .carry 6 1 0 0),
   (2223, .carry 6 1 0 1), (2224, .carry 6 1 0 2), (2225, .carry 6 1 0 3), (2226, .carry 6 1 1 0),
   (2227, .carry 6 1 1 1), (2228, .carry 6 1 1 2), (2229, .carry 6 1 1 3), (2230, .carry 7 0 0 0),
   (2231, .carry 7 0 0 1), (2232, .carry 7 0 0 2), (2233, .carry 7 0 0 3), (2234, .carry 7 0 1 0),
   (2235, .carry 7 0 1 1), (2236, .carry 7 0 1 2), (2237, .carry 7 0 1 3), (2238, .carry 7 1 0 0),
   (2239, .carry 7 1 0 1), (2240, .carry 7 1 0 2), (2241, .carry 7 1 0 3), (2242, .carry 7 1 1 0),
   (2243, .carry 7 1 1 1), (2244, .carry 7 1 1 2), (2245, .carry 7 1 1 3)]

/-- The registers that run `r2544` reads, with their forms before it. -/
@[expose]
def I2544 : Table :=
  [(1695, .regC (.update 1 0 0) 0), (1696, .regC (.update 1 0 0) 1),
   (1697, .regC (.update 1 0 0) 2), (1698, .regC (.update 1 0 0) 3),
   (1699, .regC (.update 1 1 0) 0), (1700, .regC (.update 1 1 0) 1),
   (1701, .regC (.update 1 1 0) 2), (1702, .regC (.update 1 1 0) 3), (2015, .decay 0 0),
   (2016, .decay 0 1), (2198, .carry 0 1 1 3), (2199, .carry 0 1 1 2), (2200, .carry 0 1 1 1),
   (2201, .carry 0 1 1 0), (2202, .carry 0 1 0 3), (2203, .carry 0 1 0 2), (2204, .carry 0 1 0 1),
   (2205, .carry 0 1 0 0)]

/-- The registers that run `r2544` leaves, with their forms. -/
@[expose]
def O2544 : Table :=
  [(1708, .rowPair (.nextState 1 0 0) 0), (1709, .rowPair (.nextState 1 0 0) 1),
   (1710, .rowPair (.nextState 1 1 0) 0), (1711, .rowPair (.nextState 1 1 0) 1),
   (2198, .regC (.nextState 1 1 0) 3), (2199, .regC (.nextState 1 1 0) 2),
   (2200, .regC (.nextState 1 1 0) 1), (2201, .regC (.nextState 1 1 0) 0),
   (2202, .regC (.nextState 1 0 0) 3), (2203, .regC (.nextState 1 0 0) 2),
   (2204, .regC (.nextState 1 0 0) 1), (2205, .regC (.nextState 1 0 0) 0)]

/-- **Run `r2544`** (20 instructions from 2544): on inputs that hold their forms no instruction
faults, and the registers it leaves hold theirs. -/
theorem r2544_spec {x : Inputs} {w l : ℕ} (hl : l < 32) {V : ℕ → Value}
    (h : Table.Holds I2544 x w l V) :
    Run.r2544_cond V ∧ Table.Outs x w l (Run.r2544_facts2 V) O2544 := by
  have s2544 : _ ∧ (Form.regC (.nextState 1 0 0) 0).Holds x w l (Run.r2544_v2544 V) :=
    Fx.fma (m := 0) (bi := 1) (q := 0) (r := 0) (e := 0) rfl
      (h.get (r := 2205) (f := .carry 0 1 0 0) (by decide))
      (h.get (r := 2015) (f := .decay 0 0) (by decide))
      (h.get (r := 1695) (f := .regC (.update 1 0 0) 0) (by decide))
  have s2545 : _ ∧ (Form.narrowC (.nextState 1 0 0) 0).Holds x w l (Run.r2544_v2545 V) :=
    Fx.narrow (M := .nextState 1 0 0) (r := 0) s2544.2
  have s2546 : _ ∧ (Form.regC (.nextState 1 0 0) 1).Holds x w l (Run.r2544_v2546 V) :=
    Fx.fma (m := 0) (bi := 1) (q := 0) (r := 1) (e := 0) rfl
      (h.get (r := 2204) (f := .carry 0 1 0 1) (by decide))
      (h.get (r := 2015) (f := .decay 0 0) (by decide))
      (h.get (r := 1696) (f := .regC (.update 1 0 0) 1) (by decide))
  have s2547 : _ ∧ (Form.narrowC (.nextState 1 0 0) 1).Holds x w l (Run.r2544_v2547 V) :=
    Fx.narrow (M := .nextState 1 0 0) (r := 1) s2546.2
  have s2548 : _ ∧ (Form.rowPair (.nextState 1 0 0) 0).Holds x w l (Run.r2544_v2548 V) :=
    Fx.pack (M := .nextState 1 0 0) (p := 0) s2545.2 s2547.2
  have s2549 : _ ∧ (Form.regC (.nextState 1 0 0) 2).Holds x w l (Run.r2544_v2549 V) :=
    Fx.fma (m := 0) (bi := 1) (q := 0) (r := 2) (e := 1) rfl
      (h.get (r := 2203) (f := .carry 0 1 0 2) (by decide))
      (h.get (r := 2016) (f := .decay 0 1) (by decide))
      (h.get (r := 1697) (f := .regC (.update 1 0 0) 2) (by decide))
  have s2550 : _ ∧ (Form.narrowC (.nextState 1 0 0) 2).Holds x w l (Run.r2544_v2550 V) :=
    Fx.narrow (M := .nextState 1 0 0) (r := 2) s2549.2
  have s2551 : _ ∧ (Form.regC (.nextState 1 0 0) 3).Holds x w l (Run.r2544_v2551 V) :=
    Fx.fma (m := 0) (bi := 1) (q := 0) (r := 3) (e := 1) rfl
      (h.get (r := 2202) (f := .carry 0 1 0 3) (by decide))
      (h.get (r := 2016) (f := .decay 0 1) (by decide))
      (h.get (r := 1698) (f := .regC (.update 1 0 0) 3) (by decide))
  have s2552 : _ ∧ (Form.narrowC (.nextState 1 0 0) 3).Holds x w l (Run.r2544_v2552 V) :=
    Fx.narrow (M := .nextState 1 0 0) (r := 3) s2551.2
  have s2553 : _ ∧ (Form.rowPair (.nextState 1 0 0) 1).Holds x w l (Run.r2544_v2553 V) :=
    Fx.pack (M := .nextState 1 0 0) (p := 1) s2550.2 s2552.2
  have s2554 : _ ∧ (Form.regC (.nextState 1 1 0) 0).Holds x w l (Run.r2544_v2554 V) :=
    Fx.fma (m := 0) (bi := 1) (q := 1) (r := 0) (e := 0) rfl
      (h.get (r := 2201) (f := .carry 0 1 1 0) (by decide))
      (h.get (r := 2015) (f := .decay 0 0) (by decide))
      (h.get (r := 1699) (f := .regC (.update 1 1 0) 0) (by decide))
  have s2555 : _ ∧ (Form.narrowC (.nextState 1 1 0) 0).Holds x w l (Run.r2544_v2555 V) :=
    Fx.narrow (M := .nextState 1 1 0) (r := 0) s2554.2
  have s2556 : _ ∧ (Form.regC (.nextState 1 1 0) 1).Holds x w l (Run.r2544_v2556 V) :=
    Fx.fma (m := 0) (bi := 1) (q := 1) (r := 1) (e := 0) rfl
      (h.get (r := 2200) (f := .carry 0 1 1 1) (by decide))
      (h.get (r := 2015) (f := .decay 0 0) (by decide))
      (h.get (r := 1700) (f := .regC (.update 1 1 0) 1) (by decide))
  have s2557 : _ ∧ (Form.narrowC (.nextState 1 1 0) 1).Holds x w l (Run.r2544_v2557 V) :=
    Fx.narrow (M := .nextState 1 1 0) (r := 1) s2556.2
  have s2558 : _ ∧ (Form.rowPair (.nextState 1 1 0) 0).Holds x w l (Run.r2544_v2558 V) :=
    Fx.pack (M := .nextState 1 1 0) (p := 0) s2555.2 s2557.2
  have s2559 : _ ∧ (Form.regC (.nextState 1 1 0) 2).Holds x w l (Run.r2544_v2559 V) :=
    Fx.fma (m := 0) (bi := 1) (q := 1) (r := 2) (e := 1) rfl
      (h.get (r := 2199) (f := .carry 0 1 1 2) (by decide))
      (h.get (r := 2016) (f := .decay 0 1) (by decide))
      (h.get (r := 1701) (f := .regC (.update 1 1 0) 2) (by decide))
  have s2560 : _ ∧ (Form.narrowC (.nextState 1 1 0) 2).Holds x w l (Run.r2544_v2560 V) :=
    Fx.narrow (M := .nextState 1 1 0) (r := 2) s2559.2
  have s2561 : _ ∧ (Form.regC (.nextState 1 1 0) 3).Holds x w l (Run.r2544_v2561 V) :=
    Fx.fma (m := 0) (bi := 1) (q := 1) (r := 3) (e := 1) rfl
      (h.get (r := 2198) (f := .carry 0 1 1 3) (by decide))
      (h.get (r := 2016) (f := .decay 0 1) (by decide))
      (h.get (r := 1702) (f := .regC (.update 1 1 0) 3) (by decide))
  have s2562 : _ ∧ (Form.narrowC (.nextState 1 1 0) 3).Holds x w l (Run.r2544_v2562 V) :=
    Fx.narrow (M := .nextState 1 1 0) (r := 3) s2561.2
  have s2563 : _ ∧ (Form.rowPair (.nextState 1 1 0) 1).Holds x w l (Run.r2544_v2563 V) :=
    Fx.pack (M := .nextState 1 1 0) (p := 1) s2560.2 s2562.2
  have hc : Run.r2544_cond V := by
    unfold Run.r2544_cond
    repeat' apply And.intro
    any_goals exact True.intro
    exacts [s2544.1, s2545.1, s2546.1, s2547.1, s2548.1, s2549.1, s2550.1, s2551.1, s2552.1,
      s2553.1, s2554.1, s2555.1, s2556.1, s2557.1, s2558.1, s2559.1, s2560.1, s2561.1, s2562.1,
      s2563.1]
  refine ⟨hc, ?_⟩
  exact
    Table.Outs.cons rfl s2548.2 <|
    Table.Outs.cons rfl s2553.2 <|
    Table.Outs.cons rfl s2558.2 <|
    Table.Outs.cons rfl s2563.2 <|
    Table.Outs.cons rfl s2561.2 <|
    Table.Outs.cons rfl s2559.2 <|
    Table.Outs.cons rfl s2556.2 <|
    Table.Outs.cons rfl s2554.2 <|
    Table.Outs.cons rfl s2551.2 <|
    Table.Outs.cons rfl s2549.2 <|
    Table.Outs.cons rfl s2546.2 <|
    Table.Outs.cons rfl s2544.2 <|
    Table.Outs.nil

/-- The data registers before run `r2573`: those live at instruction 2572 and the ones its event
writes. -/
@[expose]
def M2573 : Table :=
  [(1628, .regB (.correction 0 0) 0), (1629, .regB (.correction 0 0) 1),
   (1634, .regB (.correction 0 1) 0), (1635, .regB (.correction 0 1) 1),
   (1652, .regB (.correction 1 0) 0), (1653, .regB (.correction 1 0) 1),
   (1658, .regB (.correction 1 1) 0), (1659, .regB (.correction 1 1) 1),
   (1712, .regC (.update 0 0 1) 0), (1713, .regC (.update 0 0 1) 1),
   (1714, .regC (.update 0 0 1) 2), (1715, .regC (.update 0 0 1) 3),
   (1720, .regC (.update 0 1 1) 0), (1721, .regC (.update 0 1 1) 1),
   (1722, .regC (.update 0 1 1) 2), (1723, .regC (.update 0 1 1) 3),
   (1724, .regC (.update 1 0 1) 0), (1725, .regC (.update 1 0 1) 1),
   (1726, .regC (.update 1 0 1) 2), (1727, .regC (.update 1 0 1) 3),
   (1728, .regC (.update 1 1 1) 0), (1729, .regC (.update 1 1 1) 1),
   (1730, .regC (.update 1 1 1) 2), (1731, .regC (.update 1 1 1) 3), (1746, .regA (.keyBlockT 2) 0),
   (1747, .regA (.keyBlockT 2) 1), (1748, .regA (.keyBlockT 2) 2), (1749, .regA (.keyBlockT 2) 3),
   (2017, .decay 1 0), (2018, .decay 1 1), (2019, .decay 2 0), (2020, .decay 2 1),
   (2118, .carry 5 1 1 3), (2119, .carry 5 1 1 2), (2120, .carry 5 1 1 1), (2121, .carry 5 1 1 0),
   (2122, .carry 5 1 0 3), (2123, .carry 5 1 0 2), (2124, .carry 5 1 0 1), (2125, .carry 5 1 0 0),
   (2126, .carry 5 0 1 3), (2127, .carry 5 0 1 2), (2128, .carry 5 0 1 1), (2129, .carry 5 0 1 0),
   (2130, .carry 5 0 0 3), (2131, .carry 5 0 0 2), (2132, .carry 5 0 0 1), (2133, .carry 5 0 0 0),
   (2134, .carry 4 1 1 3), (2135, .carry 4 1 1 2), (2136, .carry 4 1 1 1), (2137, .carry 4 1 1 0),
   (2138, .carry 4 1 0 3), (2139, .carry 4 1 0 2), (2140, .carry 4 1 0 1), (2141, .carry 4 1 0 0),
   (2142, .carry 4 0 1 3), (2143, .carry 4 0 1 2), (2144, .carry 4 0 1 1), (2145, .carry 4 0 1 0),
   (2146, .carry 4 0 0 3), (2147, .carry 4 0 0 2), (2148, .carry 4 0 0 1), (2149, .carry 4 0 0 0),
   (2150, .carry 3 1 1 3), (2151, .carry 3 1 1 2), (2152, .carry 3 1 1 1), (2153, .carry 3 1 1 0),
   (2154, .carry 3 1 0 3), (2155, .carry 3 1 0 2), (2156, .carry 3 1 0 1), (2157, .carry 3 1 0 0),
   (2158, .carry 3 0 1 3), (2159, .carry 3 0 1 2), (2160, .carry 3 0 1 1), (2161, .carry 3 0 1 0),
   (2162, .carry 3 0 0 3), (2163, .carry 3 0 0 2), (2164, .carry 3 0 0 1), (2165, .carry 3 0 0 0),
   (2166, .carry 2 1 1 3), (2167, .carry 2 1 1 2), (2168, .carry 2 1 1 1), (2169, .carry 2 1 1 0),
   (2170, .carry 2 1 0 3), (2171, .carry 2 1 0 2), (2172, .carry 2 1 0 1), (2173, .carry 2 1 0 0),
   (2174, .carry 2 0 1 3), (2175, .carry 2 0 1 2), (2176, .carry 2 0 1 1), (2177, .carry 2 0 1 0),
   (2178, .carry 2 0 0 3), (2179, .carry 2 0 0 2), (2180, .carry 2 0 0 1), (2181, .carry 2 0 0 0),
   (2182, .carry 1 1 1 3), (2183, .carry 1 1 1 2), (2184, .carry 1 1 1 1), (2185, .carry 1 1 1 0),
   (2186, .carry 1 1 0 3), (2187, .carry 1 1 0 2), (2188, .carry 1 1 0 1), (2189, .carry 1 1 0 0),
   (2190, .carry 1 0 1 3), (2191, .carry 1 0 1 2), (2192, .carry 1 0 1 1), (2193, .carry 1 0 1 0),
   (2194, .carry 1 0 0 3), (2195, .carry 1 0 0 2), (2196, .carry 1 0 0 1), (2197, .carry 1 0 0 0),
   (2198, .regC (.nextState 1 1 0) 3), (2199, .regC (.nextState 1 1 0) 2),
   (2200, .regC (.nextState 1 1 0) 1), (2201, .regC (.nextState 1 1 0) 0),
   (2202, .regC (.nextState 1 0 0) 3), (2203, .regC (.nextState 1 0 0) 2),
   (2204, .regC (.nextState 1 0 0) 1), (2205, .regC (.nextState 1 0 0) 0),
   (2206, .regC (.nextState 0 1 0) 3), (2207, .regC (.nextState 0 1 0) 2),
   (2208, .regC (.nextState 0 1 0) 1), (2209, .regC (.nextState 0 1 0) 0),
   (2210, .regC (.nextState 0 0 0) 3), (2211, .regC (.nextState 0 0 0) 2),
   (2212, .regC (.nextState 0 0 0) 1), (2213, .regC (.nextState 0 0 0) 0), (2214, .carry 6 0 0 0),
   (2215, .carry 6 0 0 1), (2216, .carry 6 0 0 2), (2217, .carry 6 0 0 3), (2218, .carry 6 0 1 0),
   (2219, .carry 6 0 1 1), (2220, .carry 6 0 1 2), (2221, .carry 6 0 1 3), (2222, .carry 6 1 0 0),
   (2223, .carry 6 1 0 1), (2224, .carry 6 1 0 2), (2225, .carry 6 1 0 3), (2226, .carry 6 1 1 0),
   (2227, .carry 6 1 1 1), (2228, .carry 6 1 1 2), (2229, .carry 6 1 1 3), (2230, .carry 7 0 0 0),
   (2231, .carry 7 0 0 1), (2232, .carry 7 0 0 2), (2233, .carry 7 0 0 3), (2234, .carry 7 0 1 0),
   (2235, .carry 7 0 1 1), (2236, .carry 7 0 1 2), (2237, .carry 7 0 1 3), (2238, .carry 7 1 0 0),
   (2239, .carry 7 1 0 1), (2240, .carry 7 1 0 2), (2241, .carry 7 1 0 3), (2242, .carry 7 1 1 0),
   (2243, .carry 7 1 1 1), (2244, .carry 7 1 1 2), (2245, .carry 7 1 1 3)]

/-- The registers that run `r2573` reads, with their forms before it. -/
@[expose]
def I2573 : Table :=
  [(1712, .regC (.update 0 0 1) 0), (1713, .regC (.update 0 0 1) 1),
   (1714, .regC (.update 0 0 1) 2), (1715, .regC (.update 0 0 1) 3),
   (1720, .regC (.update 0 1 1) 0), (1721, .regC (.update 0 1 1) 1),
   (1722, .regC (.update 0 1 1) 2), (1723, .regC (.update 0 1 1) 3), (2017, .decay 1 0),
   (2018, .decay 1 1), (2190, .carry 1 0 1 3), (2191, .carry 1 0 1 2), (2192, .carry 1 0 1 1),
   (2193, .carry 1 0 1 0), (2194, .carry 1 0 0 3), (2195, .carry 1 0 0 2), (2196, .carry 1 0 0 1),
   (2197, .carry 1 0 0 0)]

/-- The registers that run `r2573` leaves, with their forms. -/
@[expose]
def O2573 : Table :=
  [(1733, .rowPair (.nextState 0 0 1) 0), (1734, .rowPair (.nextState 0 0 1) 1),
   (1735, .rowPair (.nextState 0 1 1) 0), (1736, .rowPair (.nextState 0 1 1) 1),
   (2190, .regC (.nextState 0 1 1) 3), (2191, .regC (.nextState 0 1 1) 2),
   (2192, .regC (.nextState 0 1 1) 1), (2193, .regC (.nextState 0 1 1) 0),
   (2194, .regC (.nextState 0 0 1) 3), (2195, .regC (.nextState 0 0 1) 2),
   (2196, .regC (.nextState 0 0 1) 1), (2197, .regC (.nextState 0 0 1) 0)]

/-- **Run `r2573`** (20 instructions from 2573): on inputs that hold their forms no instruction
faults, and the registers it leaves hold theirs. -/
theorem r2573_spec {x : Inputs} {w l : ℕ} (hl : l < 32) {V : ℕ → Value}
    (h : Table.Holds I2573 x w l V) :
    Run.r2573_cond V ∧ Table.Outs x w l (Run.r2573_facts2 V) O2573 := by
  have s2573 : _ ∧ (Form.regC (.nextState 0 0 1) 0).Holds x w l (Run.r2573_v2573 V) :=
    Fx.fma (m := 1) (bi := 0) (q := 0) (r := 0) (e := 0) rfl
      (h.get (r := 2197) (f := .carry 1 0 0 0) (by decide))
      (h.get (r := 2017) (f := .decay 1 0) (by decide))
      (h.get (r := 1712) (f := .regC (.update 0 0 1) 0) (by decide))
  have s2574 : _ ∧ (Form.narrowC (.nextState 0 0 1) 0).Holds x w l (Run.r2573_v2574 V) :=
    Fx.narrow (M := .nextState 0 0 1) (r := 0) s2573.2
  have s2575 : _ ∧ (Form.regC (.nextState 0 0 1) 1).Holds x w l (Run.r2573_v2575 V) :=
    Fx.fma (m := 1) (bi := 0) (q := 0) (r := 1) (e := 0) rfl
      (h.get (r := 2196) (f := .carry 1 0 0 1) (by decide))
      (h.get (r := 2017) (f := .decay 1 0) (by decide))
      (h.get (r := 1713) (f := .regC (.update 0 0 1) 1) (by decide))
  have s2576 : _ ∧ (Form.narrowC (.nextState 0 0 1) 1).Holds x w l (Run.r2573_v2576 V) :=
    Fx.narrow (M := .nextState 0 0 1) (r := 1) s2575.2
  have s2577 : _ ∧ (Form.rowPair (.nextState 0 0 1) 0).Holds x w l (Run.r2573_v2577 V) :=
    Fx.pack (M := .nextState 0 0 1) (p := 0) s2574.2 s2576.2
  have s2578 : _ ∧ (Form.regC (.nextState 0 0 1) 2).Holds x w l (Run.r2573_v2578 V) :=
    Fx.fma (m := 1) (bi := 0) (q := 0) (r := 2) (e := 1) rfl
      (h.get (r := 2195) (f := .carry 1 0 0 2) (by decide))
      (h.get (r := 2018) (f := .decay 1 1) (by decide))
      (h.get (r := 1714) (f := .regC (.update 0 0 1) 2) (by decide))
  have s2579 : _ ∧ (Form.narrowC (.nextState 0 0 1) 2).Holds x w l (Run.r2573_v2579 V) :=
    Fx.narrow (M := .nextState 0 0 1) (r := 2) s2578.2
  have s2580 : _ ∧ (Form.regC (.nextState 0 0 1) 3).Holds x w l (Run.r2573_v2580 V) :=
    Fx.fma (m := 1) (bi := 0) (q := 0) (r := 3) (e := 1) rfl
      (h.get (r := 2194) (f := .carry 1 0 0 3) (by decide))
      (h.get (r := 2018) (f := .decay 1 1) (by decide))
      (h.get (r := 1715) (f := .regC (.update 0 0 1) 3) (by decide))
  have s2581 : _ ∧ (Form.narrowC (.nextState 0 0 1) 3).Holds x w l (Run.r2573_v2581 V) :=
    Fx.narrow (M := .nextState 0 0 1) (r := 3) s2580.2
  have s2582 : _ ∧ (Form.rowPair (.nextState 0 0 1) 1).Holds x w l (Run.r2573_v2582 V) :=
    Fx.pack (M := .nextState 0 0 1) (p := 1) s2579.2 s2581.2
  have s2583 : _ ∧ (Form.regC (.nextState 0 1 1) 0).Holds x w l (Run.r2573_v2583 V) :=
    Fx.fma (m := 1) (bi := 0) (q := 1) (r := 0) (e := 0) rfl
      (h.get (r := 2193) (f := .carry 1 0 1 0) (by decide))
      (h.get (r := 2017) (f := .decay 1 0) (by decide))
      (h.get (r := 1720) (f := .regC (.update 0 1 1) 0) (by decide))
  have s2584 : _ ∧ (Form.narrowC (.nextState 0 1 1) 0).Holds x w l (Run.r2573_v2584 V) :=
    Fx.narrow (M := .nextState 0 1 1) (r := 0) s2583.2
  have s2585 : _ ∧ (Form.regC (.nextState 0 1 1) 1).Holds x w l (Run.r2573_v2585 V) :=
    Fx.fma (m := 1) (bi := 0) (q := 1) (r := 1) (e := 0) rfl
      (h.get (r := 2192) (f := .carry 1 0 1 1) (by decide))
      (h.get (r := 2017) (f := .decay 1 0) (by decide))
      (h.get (r := 1721) (f := .regC (.update 0 1 1) 1) (by decide))
  have s2586 : _ ∧ (Form.narrowC (.nextState 0 1 1) 1).Holds x w l (Run.r2573_v2586 V) :=
    Fx.narrow (M := .nextState 0 1 1) (r := 1) s2585.2
  have s2587 : _ ∧ (Form.rowPair (.nextState 0 1 1) 0).Holds x w l (Run.r2573_v2587 V) :=
    Fx.pack (M := .nextState 0 1 1) (p := 0) s2584.2 s2586.2
  have s2588 : _ ∧ (Form.regC (.nextState 0 1 1) 2).Holds x w l (Run.r2573_v2588 V) :=
    Fx.fma (m := 1) (bi := 0) (q := 1) (r := 2) (e := 1) rfl
      (h.get (r := 2191) (f := .carry 1 0 1 2) (by decide))
      (h.get (r := 2018) (f := .decay 1 1) (by decide))
      (h.get (r := 1722) (f := .regC (.update 0 1 1) 2) (by decide))
  have s2589 : _ ∧ (Form.narrowC (.nextState 0 1 1) 2).Holds x w l (Run.r2573_v2589 V) :=
    Fx.narrow (M := .nextState 0 1 1) (r := 2) s2588.2
  have s2590 : _ ∧ (Form.regC (.nextState 0 1 1) 3).Holds x w l (Run.r2573_v2590 V) :=
    Fx.fma (m := 1) (bi := 0) (q := 1) (r := 3) (e := 1) rfl
      (h.get (r := 2190) (f := .carry 1 0 1 3) (by decide))
      (h.get (r := 2018) (f := .decay 1 1) (by decide))
      (h.get (r := 1723) (f := .regC (.update 0 1 1) 3) (by decide))
  have s2591 : _ ∧ (Form.narrowC (.nextState 0 1 1) 3).Holds x w l (Run.r2573_v2591 V) :=
    Fx.narrow (M := .nextState 0 1 1) (r := 3) s2590.2
  have s2592 : _ ∧ (Form.rowPair (.nextState 0 1 1) 1).Holds x w l (Run.r2573_v2592 V) :=
    Fx.pack (M := .nextState 0 1 1) (p := 1) s2589.2 s2591.2
  have hc : Run.r2573_cond V := by
    unfold Run.r2573_cond
    repeat' apply And.intro
    any_goals exact True.intro
    exacts [s2573.1, s2574.1, s2575.1, s2576.1, s2577.1, s2578.1, s2579.1, s2580.1, s2581.1,
      s2582.1, s2583.1, s2584.1, s2585.1, s2586.1, s2587.1, s2588.1, s2589.1, s2590.1, s2591.1,
      s2592.1]
  refine ⟨hc, ?_⟩
  exact
    Table.Outs.cons rfl s2577.2 <|
    Table.Outs.cons rfl s2582.2 <|
    Table.Outs.cons rfl s2587.2 <|
    Table.Outs.cons rfl s2592.2 <|
    Table.Outs.cons rfl s2590.2 <|
    Table.Outs.cons rfl s2588.2 <|
    Table.Outs.cons rfl s2585.2 <|
    Table.Outs.cons rfl s2583.2 <|
    Table.Outs.cons rfl s2580.2 <|
    Table.Outs.cons rfl s2578.2 <|
    Table.Outs.cons rfl s2575.2 <|
    Table.Outs.cons rfl s2573.2 <|
    Table.Outs.nil

/-- The data registers before run `r2594`: those live at instruction 2593 and the ones its event
writes. -/
@[expose]
def M2594 : Table :=
  [(1628, .regB (.correction 0 0) 0), (1629, .regB (.correction 0 0) 1),
   (1634, .regB (.correction 0 1) 0), (1635, .regB (.correction 0 1) 1),
   (1652, .regB (.correction 1 0) 0), (1653, .regB (.correction 1 0) 1),
   (1658, .regB (.correction 1 1) 0), (1659, .regB (.correction 1 1) 1),
   (1724, .regC (.update 1 0 1) 0), (1725, .regC (.update 1 0 1) 1),
   (1726, .regC (.update 1 0 1) 2), (1727, .regC (.update 1 0 1) 3),
   (1728, .regC (.update 1 1 1) 0), (1729, .regC (.update 1 1 1) 1),
   (1730, .regC (.update 1 1 1) 2), (1731, .regC (.update 1 1 1) 3),
   (1733, .rowPair (.nextState 0 0 1) 0), (1734, .rowPair (.nextState 0 0 1) 1),
   (1735, .rowPair (.nextState 0 1 1) 0), (1736, .rowPair (.nextState 0 1 1) 1),
   (1746, .regA (.keyBlockT 2) 0), (1747, .regA (.keyBlockT 2) 1), (1748, .regA (.keyBlockT 2) 2),
   (1749, .regA (.keyBlockT 2) 3), (2017, .decay 1 0), (2018, .decay 1 1), (2019, .decay 2 0),
   (2020, .decay 2 1), (2118, .carry 5 1 1 3), (2119, .carry 5 1 1 2), (2120, .carry 5 1 1 1),
   (2121, .carry 5 1 1 0), (2122, .carry 5 1 0 3), (2123, .carry 5 1 0 2), (2124, .carry 5 1 0 1),
   (2125, .carry 5 1 0 0), (2126, .carry 5 0 1 3), (2127, .carry 5 0 1 2), (2128, .carry 5 0 1 1),
   (2129, .carry 5 0 1 0), (2130, .carry 5 0 0 3), (2131, .carry 5 0 0 2), (2132, .carry 5 0 0 1),
   (2133, .carry 5 0 0 0), (2134, .carry 4 1 1 3), (2135, .carry 4 1 1 2), (2136, .carry 4 1 1 1),
   (2137, .carry 4 1 1 0), (2138, .carry 4 1 0 3), (2139, .carry 4 1 0 2), (2140, .carry 4 1 0 1),
   (2141, .carry 4 1 0 0), (2142, .carry 4 0 1 3), (2143, .carry 4 0 1 2), (2144, .carry 4 0 1 1),
   (2145, .carry 4 0 1 0), (2146, .carry 4 0 0 3), (2147, .carry 4 0 0 2), (2148, .carry 4 0 0 1),
   (2149, .carry 4 0 0 0), (2150, .carry 3 1 1 3), (2151, .carry 3 1 1 2), (2152, .carry 3 1 1 1),
   (2153, .carry 3 1 1 0), (2154, .carry 3 1 0 3), (2155, .carry 3 1 0 2), (2156, .carry 3 1 0 1),
   (2157, .carry 3 1 0 0), (2158, .carry 3 0 1 3), (2159, .carry 3 0 1 2), (2160, .carry 3 0 1 1),
   (2161, .carry 3 0 1 0), (2162, .carry 3 0 0 3), (2163, .carry 3 0 0 2), (2164, .carry 3 0 0 1),
   (2165, .carry 3 0 0 0), (2166, .carry 2 1 1 3), (2167, .carry 2 1 1 2), (2168, .carry 2 1 1 1),
   (2169, .carry 2 1 1 0), (2170, .carry 2 1 0 3), (2171, .carry 2 1 0 2), (2172, .carry 2 1 0 1),
   (2173, .carry 2 1 0 0), (2174, .carry 2 0 1 3), (2175, .carry 2 0 1 2), (2176, .carry 2 0 1 1),
   (2177, .carry 2 0 1 0), (2178, .carry 2 0 0 3), (2179, .carry 2 0 0 2), (2180, .carry 2 0 0 1),
   (2181, .carry 2 0 0 0), (2182, .carry 1 1 1 3), (2183, .carry 1 1 1 2), (2184, .carry 1 1 1 1),
   (2185, .carry 1 1 1 0), (2186, .carry 1 1 0 3), (2187, .carry 1 1 0 2), (2188, .carry 1 1 0 1),
   (2189, .carry 1 1 0 0), (2190, .regC (.nextState 0 1 1) 3), (2191, .regC (.nextState 0 1 1) 2),
   (2192, .regC (.nextState 0 1 1) 1), (2193, .regC (.nextState 0 1 1) 0),
   (2194, .regC (.nextState 0 0 1) 3), (2195, .regC (.nextState 0 0 1) 2),
   (2196, .regC (.nextState 0 0 1) 1), (2197, .regC (.nextState 0 0 1) 0),
   (2198, .regC (.nextState 1 1 0) 3), (2199, .regC (.nextState 1 1 0) 2),
   (2200, .regC (.nextState 1 1 0) 1), (2201, .regC (.nextState 1 1 0) 0),
   (2202, .regC (.nextState 1 0 0) 3), (2203, .regC (.nextState 1 0 0) 2),
   (2204, .regC (.nextState 1 0 0) 1), (2205, .regC (.nextState 1 0 0) 0),
   (2206, .regC (.nextState 0 1 0) 3), (2207, .regC (.nextState 0 1 0) 2),
   (2208, .regC (.nextState 0 1 0) 1), (2209, .regC (.nextState 0 1 0) 0),
   (2210, .regC (.nextState 0 0 0) 3), (2211, .regC (.nextState 0 0 0) 2),
   (2212, .regC (.nextState 0 0 0) 1), (2213, .regC (.nextState 0 0 0) 0), (2214, .carry 6 0 0 0),
   (2215, .carry 6 0 0 1), (2216, .carry 6 0 0 2), (2217, .carry 6 0 0 3), (2218, .carry 6 0 1 0),
   (2219, .carry 6 0 1 1), (2220, .carry 6 0 1 2), (2221, .carry 6 0 1 3), (2222, .carry 6 1 0 0),
   (2223, .carry 6 1 0 1), (2224, .carry 6 1 0 2), (2225, .carry 6 1 0 3), (2226, .carry 6 1 1 0),
   (2227, .carry 6 1 1 1), (2228, .carry 6 1 1 2), (2229, .carry 6 1 1 3), (2230, .carry 7 0 0 0),
   (2231, .carry 7 0 0 1), (2232, .carry 7 0 0 2), (2233, .carry 7 0 0 3), (2234, .carry 7 0 1 0),
   (2235, .carry 7 0 1 1), (2236, .carry 7 0 1 2), (2237, .carry 7 0 1 3), (2238, .carry 7 1 0 0),
   (2239, .carry 7 1 0 1), (2240, .carry 7 1 0 2), (2241, .carry 7 1 0 3), (2242, .carry 7 1 1 0),
   (2243, .carry 7 1 1 1), (2244, .carry 7 1 1 2), (2245, .carry 7 1 1 3)]

/-- The registers that run `r2594` reads, with their forms before it. -/
@[expose]
def I2594 : Table :=
  [(1724, .regC (.update 1 0 1) 0), (1725, .regC (.update 1 0 1) 1),
   (1726, .regC (.update 1 0 1) 2), (1727, .regC (.update 1 0 1) 3),
   (1728, .regC (.update 1 1 1) 0), (1729, .regC (.update 1 1 1) 1),
   (1730, .regC (.update 1 1 1) 2), (1731, .regC (.update 1 1 1) 3), (2017, .decay 1 0),
   (2018, .decay 1 1), (2182, .carry 1 1 1 3), (2183, .carry 1 1 1 2), (2184, .carry 1 1 1 1),
   (2185, .carry 1 1 1 0), (2186, .carry 1 1 0 3), (2187, .carry 1 1 0 2), (2188, .carry 1 1 0 1),
   (2189, .carry 1 1 0 0)]

/-- The registers that run `r2594` leaves, with their forms. -/
@[expose]
def O2594 : Table :=
  [(1738, .rowPair (.nextState 1 0 1) 0), (1739, .rowPair (.nextState 1 0 1) 1),
   (1740, .rowPair (.nextState 1 1 1) 0), (1741, .rowPair (.nextState 1 1 1) 1),
   (2182, .regC (.nextState 1 1 1) 3), (2183, .regC (.nextState 1 1 1) 2),
   (2184, .regC (.nextState 1 1 1) 1), (2185, .regC (.nextState 1 1 1) 0),
   (2186, .regC (.nextState 1 0 1) 3), (2187, .regC (.nextState 1 0 1) 2),
   (2188, .regC (.nextState 1 0 1) 1), (2189, .regC (.nextState 1 0 1) 0)]

/-- **Run `r2594`** (20 instructions from 2594): on inputs that hold their forms no instruction
faults, and the registers it leaves hold theirs. -/
theorem r2594_spec {x : Inputs} {w l : ℕ} (hl : l < 32) {V : ℕ → Value}
    (h : Table.Holds I2594 x w l V) :
    Run.r2594_cond V ∧ Table.Outs x w l (Run.r2594_facts2 V) O2594 := by
  have s2594 : _ ∧ (Form.regC (.nextState 1 0 1) 0).Holds x w l (Run.r2594_v2594 V) :=
    Fx.fma (m := 1) (bi := 1) (q := 0) (r := 0) (e := 0) rfl
      (h.get (r := 2189) (f := .carry 1 1 0 0) (by decide))
      (h.get (r := 2017) (f := .decay 1 0) (by decide))
      (h.get (r := 1724) (f := .regC (.update 1 0 1) 0) (by decide))
  have s2595 : _ ∧ (Form.narrowC (.nextState 1 0 1) 0).Holds x w l (Run.r2594_v2595 V) :=
    Fx.narrow (M := .nextState 1 0 1) (r := 0) s2594.2
  have s2596 : _ ∧ (Form.regC (.nextState 1 0 1) 1).Holds x w l (Run.r2594_v2596 V) :=
    Fx.fma (m := 1) (bi := 1) (q := 0) (r := 1) (e := 0) rfl
      (h.get (r := 2188) (f := .carry 1 1 0 1) (by decide))
      (h.get (r := 2017) (f := .decay 1 0) (by decide))
      (h.get (r := 1725) (f := .regC (.update 1 0 1) 1) (by decide))
  have s2597 : _ ∧ (Form.narrowC (.nextState 1 0 1) 1).Holds x w l (Run.r2594_v2597 V) :=
    Fx.narrow (M := .nextState 1 0 1) (r := 1) s2596.2
  have s2598 : _ ∧ (Form.rowPair (.nextState 1 0 1) 0).Holds x w l (Run.r2594_v2598 V) :=
    Fx.pack (M := .nextState 1 0 1) (p := 0) s2595.2 s2597.2
  have s2599 : _ ∧ (Form.regC (.nextState 1 0 1) 2).Holds x w l (Run.r2594_v2599 V) :=
    Fx.fma (m := 1) (bi := 1) (q := 0) (r := 2) (e := 1) rfl
      (h.get (r := 2187) (f := .carry 1 1 0 2) (by decide))
      (h.get (r := 2018) (f := .decay 1 1) (by decide))
      (h.get (r := 1726) (f := .regC (.update 1 0 1) 2) (by decide))
  have s2600 : _ ∧ (Form.narrowC (.nextState 1 0 1) 2).Holds x w l (Run.r2594_v2600 V) :=
    Fx.narrow (M := .nextState 1 0 1) (r := 2) s2599.2
  have s2601 : _ ∧ (Form.regC (.nextState 1 0 1) 3).Holds x w l (Run.r2594_v2601 V) :=
    Fx.fma (m := 1) (bi := 1) (q := 0) (r := 3) (e := 1) rfl
      (h.get (r := 2186) (f := .carry 1 1 0 3) (by decide))
      (h.get (r := 2018) (f := .decay 1 1) (by decide))
      (h.get (r := 1727) (f := .regC (.update 1 0 1) 3) (by decide))
  have s2602 : _ ∧ (Form.narrowC (.nextState 1 0 1) 3).Holds x w l (Run.r2594_v2602 V) :=
    Fx.narrow (M := .nextState 1 0 1) (r := 3) s2601.2
  have s2603 : _ ∧ (Form.rowPair (.nextState 1 0 1) 1).Holds x w l (Run.r2594_v2603 V) :=
    Fx.pack (M := .nextState 1 0 1) (p := 1) s2600.2 s2602.2
  have s2604 : _ ∧ (Form.regC (.nextState 1 1 1) 0).Holds x w l (Run.r2594_v2604 V) :=
    Fx.fma (m := 1) (bi := 1) (q := 1) (r := 0) (e := 0) rfl
      (h.get (r := 2185) (f := .carry 1 1 1 0) (by decide))
      (h.get (r := 2017) (f := .decay 1 0) (by decide))
      (h.get (r := 1728) (f := .regC (.update 1 1 1) 0) (by decide))
  have s2605 : _ ∧ (Form.narrowC (.nextState 1 1 1) 0).Holds x w l (Run.r2594_v2605 V) :=
    Fx.narrow (M := .nextState 1 1 1) (r := 0) s2604.2
  have s2606 : _ ∧ (Form.regC (.nextState 1 1 1) 1).Holds x w l (Run.r2594_v2606 V) :=
    Fx.fma (m := 1) (bi := 1) (q := 1) (r := 1) (e := 0) rfl
      (h.get (r := 2184) (f := .carry 1 1 1 1) (by decide))
      (h.get (r := 2017) (f := .decay 1 0) (by decide))
      (h.get (r := 1729) (f := .regC (.update 1 1 1) 1) (by decide))
  have s2607 : _ ∧ (Form.narrowC (.nextState 1 1 1) 1).Holds x w l (Run.r2594_v2607 V) :=
    Fx.narrow (M := .nextState 1 1 1) (r := 1) s2606.2
  have s2608 : _ ∧ (Form.rowPair (.nextState 1 1 1) 0).Holds x w l (Run.r2594_v2608 V) :=
    Fx.pack (M := .nextState 1 1 1) (p := 0) s2605.2 s2607.2
  have s2609 : _ ∧ (Form.regC (.nextState 1 1 1) 2).Holds x w l (Run.r2594_v2609 V) :=
    Fx.fma (m := 1) (bi := 1) (q := 1) (r := 2) (e := 1) rfl
      (h.get (r := 2183) (f := .carry 1 1 1 2) (by decide))
      (h.get (r := 2018) (f := .decay 1 1) (by decide))
      (h.get (r := 1730) (f := .regC (.update 1 1 1) 2) (by decide))
  have s2610 : _ ∧ (Form.narrowC (.nextState 1 1 1) 2).Holds x w l (Run.r2594_v2610 V) :=
    Fx.narrow (M := .nextState 1 1 1) (r := 2) s2609.2
  have s2611 : _ ∧ (Form.regC (.nextState 1 1 1) 3).Holds x w l (Run.r2594_v2611 V) :=
    Fx.fma (m := 1) (bi := 1) (q := 1) (r := 3) (e := 1) rfl
      (h.get (r := 2182) (f := .carry 1 1 1 3) (by decide))
      (h.get (r := 2018) (f := .decay 1 1) (by decide))
      (h.get (r := 1731) (f := .regC (.update 1 1 1) 3) (by decide))
  have s2612 : _ ∧ (Form.narrowC (.nextState 1 1 1) 3).Holds x w l (Run.r2594_v2612 V) :=
    Fx.narrow (M := .nextState 1 1 1) (r := 3) s2611.2
  have s2613 : _ ∧ (Form.rowPair (.nextState 1 1 1) 1).Holds x w l (Run.r2594_v2613 V) :=
    Fx.pack (M := .nextState 1 1 1) (p := 1) s2610.2 s2612.2
  have hc : Run.r2594_cond V := by
    unfold Run.r2594_cond
    repeat' apply And.intro
    any_goals exact True.intro
    exacts [s2594.1, s2595.1, s2596.1, s2597.1, s2598.1, s2599.1, s2600.1, s2601.1, s2602.1,
      s2603.1, s2604.1, s2605.1, s2606.1, s2607.1, s2608.1, s2609.1, s2610.1, s2611.1, s2612.1,
      s2613.1]
  refine ⟨hc, ?_⟩
  exact
    Table.Outs.cons rfl s2598.2 <|
    Table.Outs.cons rfl s2603.2 <|
    Table.Outs.cons rfl s2608.2 <|
    Table.Outs.cons rfl s2613.2 <|
    Table.Outs.cons rfl s2611.2 <|
    Table.Outs.cons rfl s2609.2 <|
    Table.Outs.cons rfl s2606.2 <|
    Table.Outs.cons rfl s2604.2 <|
    Table.Outs.cons rfl s2601.2 <|
    Table.Outs.cons rfl s2599.2 <|
    Table.Outs.cons rfl s2596.2 <|
    Table.Outs.cons rfl s2594.2 <|
    Table.Outs.nil

/-- The data registers before run `r2623`: those live at instruction 2622 and the ones its event
writes. -/
@[expose]
def M2623 : Table :=
  [(1628, .regB (.correction 0 0) 0), (1629, .regB (.correction 0 0) 1),
   (1634, .regB (.correction 0 1) 0), (1635, .regB (.correction 0 1) 1),
   (1652, .regB (.correction 1 0) 0), (1653, .regB (.correction 1 0) 1),
   (1658, .regB (.correction 1 1) 0), (1659, .regB (.correction 1 1) 1),
   (1742, .regC (.update 0 0 2) 0), (1743, .regC (.update 0 0 2) 1),
   (1744, .regC (.update 0 0 2) 2), (1745, .regC (.update 0 0 2) 3),
   (1750, .regC (.update 0 1 2) 0), (1751, .regC (.update 0 1 2) 1),
   (1752, .regC (.update 0 1 2) 2), (1753, .regC (.update 0 1 2) 3),
   (1754, .regC (.update 1 0 2) 0), (1755, .regC (.update 1 0 2) 1),
   (1756, .regC (.update 1 0 2) 2), (1757, .regC (.update 1 0 2) 3),
   (1758, .regC (.update 1 1 2) 0), (1759, .regC (.update 1 1 2) 1),
   (1760, .regC (.update 1 1 2) 2), (1761, .regC (.update 1 1 2) 3), (1776, .regA (.keyBlockT 3) 0),
   (1777, .regA (.keyBlockT 3) 1), (1778, .regA (.keyBlockT 3) 2), (1779, .regA (.keyBlockT 3) 3),
   (2019, .decay 2 0), (2020, .decay 2 1), (2021, .decay 3 0), (2022, .decay 3 1),
   (2118, .carry 5 1 1 3), (2119, .carry 5 1 1 2), (2120, .carry 5 1 1 1), (2121, .carry 5 1 1 0),
   (2122, .carry 5 1 0 3), (2123, .carry 5 1 0 2), (2124, .carry 5 1 0 1), (2125, .carry 5 1 0 0),
   (2126, .carry 5 0 1 3), (2127, .carry 5 0 1 2), (2128, .carry 5 0 1 1), (2129, .carry 5 0 1 0),
   (2130, .carry 5 0 0 3), (2131, .carry 5 0 0 2), (2132, .carry 5 0 0 1), (2133, .carry 5 0 0 0),
   (2134, .carry 4 1 1 3), (2135, .carry 4 1 1 2), (2136, .carry 4 1 1 1), (2137, .carry 4 1 1 0),
   (2138, .carry 4 1 0 3), (2139, .carry 4 1 0 2), (2140, .carry 4 1 0 1), (2141, .carry 4 1 0 0),
   (2142, .carry 4 0 1 3), (2143, .carry 4 0 1 2), (2144, .carry 4 0 1 1), (2145, .carry 4 0 1 0),
   (2146, .carry 4 0 0 3), (2147, .carry 4 0 0 2), (2148, .carry 4 0 0 1), (2149, .carry 4 0 0 0),
   (2150, .carry 3 1 1 3), (2151, .carry 3 1 1 2), (2152, .carry 3 1 1 1), (2153, .carry 3 1 1 0),
   (2154, .carry 3 1 0 3), (2155, .carry 3 1 0 2), (2156, .carry 3 1 0 1), (2157, .carry 3 1 0 0),
   (2158, .carry 3 0 1 3), (2159, .carry 3 0 1 2), (2160, .carry 3 0 1 1), (2161, .carry 3 0 1 0),
   (2162, .carry 3 0 0 3), (2163, .carry 3 0 0 2), (2164, .carry 3 0 0 1), (2165, .carry 3 0 0 0),
   (2166, .carry 2 1 1 3), (2167, .carry 2 1 1 2), (2168, .carry 2 1 1 1), (2169, .carry 2 1 1 0),
   (2170, .carry 2 1 0 3), (2171, .carry 2 1 0 2), (2172, .carry 2 1 0 1), (2173, .carry 2 1 0 0),
   (2174, .carry 2 0 1 3), (2175, .carry 2 0 1 2), (2176, .carry 2 0 1 1), (2177, .carry 2 0 1 0),
   (2178, .carry 2 0 0 3), (2179, .carry 2 0 0 2), (2180, .carry 2 0 0 1), (2181, .carry 2 0 0 0),
   (2182, .regC (.nextState 1 1 1) 3), (2183, .regC (.nextState 1 1 1) 2),
   (2184, .regC (.nextState 1 1 1) 1), (2185, .regC (.nextState 1 1 1) 0),
   (2186, .regC (.nextState 1 0 1) 3), (2187, .regC (.nextState 1 0 1) 2),
   (2188, .regC (.nextState 1 0 1) 1), (2189, .regC (.nextState 1 0 1) 0),
   (2190, .regC (.nextState 0 1 1) 3), (2191, .regC (.nextState 0 1 1) 2),
   (2192, .regC (.nextState 0 1 1) 1), (2193, .regC (.nextState 0 1 1) 0),
   (2194, .regC (.nextState 0 0 1) 3), (2195, .regC (.nextState 0 0 1) 2),
   (2196, .regC (.nextState 0 0 1) 1), (2197, .regC (.nextState 0 0 1) 0),
   (2198, .regC (.nextState 1 1 0) 3), (2199, .regC (.nextState 1 1 0) 2),
   (2200, .regC (.nextState 1 1 0) 1), (2201, .regC (.nextState 1 1 0) 0),
   (2202, .regC (.nextState 1 0 0) 3), (2203, .regC (.nextState 1 0 0) 2),
   (2204, .regC (.nextState 1 0 0) 1), (2205, .regC (.nextState 1 0 0) 0),
   (2206, .regC (.nextState 0 1 0) 3), (2207, .regC (.nextState 0 1 0) 2),
   (2208, .regC (.nextState 0 1 0) 1), (2209, .regC (.nextState 0 1 0) 0),
   (2210, .regC (.nextState 0 0 0) 3), (2211, .regC (.nextState 0 0 0) 2),
   (2212, .regC (.nextState 0 0 0) 1), (2213, .regC (.nextState 0 0 0) 0), (2214, .carry 6 0 0 0),
   (2215, .carry 6 0 0 1), (2216, .carry 6 0 0 2), (2217, .carry 6 0 0 3), (2218, .carry 6 0 1 0),
   (2219, .carry 6 0 1 1), (2220, .carry 6 0 1 2), (2221, .carry 6 0 1 3), (2222, .carry 6 1 0 0),
   (2223, .carry 6 1 0 1), (2224, .carry 6 1 0 2), (2225, .carry 6 1 0 3), (2226, .carry 6 1 1 0),
   (2227, .carry 6 1 1 1), (2228, .carry 6 1 1 2), (2229, .carry 6 1 1 3), (2230, .carry 7 0 0 0),
   (2231, .carry 7 0 0 1), (2232, .carry 7 0 0 2), (2233, .carry 7 0 0 3), (2234, .carry 7 0 1 0),
   (2235, .carry 7 0 1 1), (2236, .carry 7 0 1 2), (2237, .carry 7 0 1 3), (2238, .carry 7 1 0 0),
   (2239, .carry 7 1 0 1), (2240, .carry 7 1 0 2), (2241, .carry 7 1 0 3), (2242, .carry 7 1 1 0),
   (2243, .carry 7 1 1 1), (2244, .carry 7 1 1 2), (2245, .carry 7 1 1 3)]

/-- The registers that run `r2623` reads, with their forms before it. -/
@[expose]
def I2623 : Table :=
  [(1742, .regC (.update 0 0 2) 0), (1743, .regC (.update 0 0 2) 1),
   (1744, .regC (.update 0 0 2) 2), (1745, .regC (.update 0 0 2) 3),
   (1750, .regC (.update 0 1 2) 0), (1751, .regC (.update 0 1 2) 1),
   (1752, .regC (.update 0 1 2) 2), (1753, .regC (.update 0 1 2) 3), (2019, .decay 2 0),
   (2020, .decay 2 1), (2174, .carry 2 0 1 3), (2175, .carry 2 0 1 2), (2176, .carry 2 0 1 1),
   (2177, .carry 2 0 1 0), (2178, .carry 2 0 0 3), (2179, .carry 2 0 0 2), (2180, .carry 2 0 0 1),
   (2181, .carry 2 0 0 0)]

/-- The registers that run `r2623` leaves, with their forms. -/
@[expose]
def O2623 : Table :=
  [(1763, .rowPair (.nextState 0 0 2) 0), (1764, .rowPair (.nextState 0 0 2) 1),
   (1765, .rowPair (.nextState 0 1 2) 0), (1766, .rowPair (.nextState 0 1 2) 1),
   (2174, .regC (.nextState 0 1 2) 3), (2175, .regC (.nextState 0 1 2) 2),
   (2176, .regC (.nextState 0 1 2) 1), (2177, .regC (.nextState 0 1 2) 0),
   (2178, .regC (.nextState 0 0 2) 3), (2179, .regC (.nextState 0 0 2) 2),
   (2180, .regC (.nextState 0 0 2) 1), (2181, .regC (.nextState 0 0 2) 0)]

/-- **Run `r2623`** (20 instructions from 2623): on inputs that hold their forms no instruction
faults, and the registers it leaves hold theirs. -/
theorem r2623_spec {x : Inputs} {w l : ℕ} (hl : l < 32) {V : ℕ → Value}
    (h : Table.Holds I2623 x w l V) :
    Run.r2623_cond V ∧ Table.Outs x w l (Run.r2623_facts2 V) O2623 := by
  have s2623 : _ ∧ (Form.regC (.nextState 0 0 2) 0).Holds x w l (Run.r2623_v2623 V) :=
    Fx.fma (m := 2) (bi := 0) (q := 0) (r := 0) (e := 0) rfl
      (h.get (r := 2181) (f := .carry 2 0 0 0) (by decide))
      (h.get (r := 2019) (f := .decay 2 0) (by decide))
      (h.get (r := 1742) (f := .regC (.update 0 0 2) 0) (by decide))
  have s2624 : _ ∧ (Form.narrowC (.nextState 0 0 2) 0).Holds x w l (Run.r2623_v2624 V) :=
    Fx.narrow (M := .nextState 0 0 2) (r := 0) s2623.2
  have s2625 : _ ∧ (Form.regC (.nextState 0 0 2) 1).Holds x w l (Run.r2623_v2625 V) :=
    Fx.fma (m := 2) (bi := 0) (q := 0) (r := 1) (e := 0) rfl
      (h.get (r := 2180) (f := .carry 2 0 0 1) (by decide))
      (h.get (r := 2019) (f := .decay 2 0) (by decide))
      (h.get (r := 1743) (f := .regC (.update 0 0 2) 1) (by decide))
  have s2626 : _ ∧ (Form.narrowC (.nextState 0 0 2) 1).Holds x w l (Run.r2623_v2626 V) :=
    Fx.narrow (M := .nextState 0 0 2) (r := 1) s2625.2
  have s2627 : _ ∧ (Form.rowPair (.nextState 0 0 2) 0).Holds x w l (Run.r2623_v2627 V) :=
    Fx.pack (M := .nextState 0 0 2) (p := 0) s2624.2 s2626.2
  have s2628 : _ ∧ (Form.regC (.nextState 0 0 2) 2).Holds x w l (Run.r2623_v2628 V) :=
    Fx.fma (m := 2) (bi := 0) (q := 0) (r := 2) (e := 1) rfl
      (h.get (r := 2179) (f := .carry 2 0 0 2) (by decide))
      (h.get (r := 2020) (f := .decay 2 1) (by decide))
      (h.get (r := 1744) (f := .regC (.update 0 0 2) 2) (by decide))
  have s2629 : _ ∧ (Form.narrowC (.nextState 0 0 2) 2).Holds x w l (Run.r2623_v2629 V) :=
    Fx.narrow (M := .nextState 0 0 2) (r := 2) s2628.2
  have s2630 : _ ∧ (Form.regC (.nextState 0 0 2) 3).Holds x w l (Run.r2623_v2630 V) :=
    Fx.fma (m := 2) (bi := 0) (q := 0) (r := 3) (e := 1) rfl
      (h.get (r := 2178) (f := .carry 2 0 0 3) (by decide))
      (h.get (r := 2020) (f := .decay 2 1) (by decide))
      (h.get (r := 1745) (f := .regC (.update 0 0 2) 3) (by decide))
  have s2631 : _ ∧ (Form.narrowC (.nextState 0 0 2) 3).Holds x w l (Run.r2623_v2631 V) :=
    Fx.narrow (M := .nextState 0 0 2) (r := 3) s2630.2
  have s2632 : _ ∧ (Form.rowPair (.nextState 0 0 2) 1).Holds x w l (Run.r2623_v2632 V) :=
    Fx.pack (M := .nextState 0 0 2) (p := 1) s2629.2 s2631.2
  have s2633 : _ ∧ (Form.regC (.nextState 0 1 2) 0).Holds x w l (Run.r2623_v2633 V) :=
    Fx.fma (m := 2) (bi := 0) (q := 1) (r := 0) (e := 0) rfl
      (h.get (r := 2177) (f := .carry 2 0 1 0) (by decide))
      (h.get (r := 2019) (f := .decay 2 0) (by decide))
      (h.get (r := 1750) (f := .regC (.update 0 1 2) 0) (by decide))
  have s2634 : _ ∧ (Form.narrowC (.nextState 0 1 2) 0).Holds x w l (Run.r2623_v2634 V) :=
    Fx.narrow (M := .nextState 0 1 2) (r := 0) s2633.2
  have s2635 : _ ∧ (Form.regC (.nextState 0 1 2) 1).Holds x w l (Run.r2623_v2635 V) :=
    Fx.fma (m := 2) (bi := 0) (q := 1) (r := 1) (e := 0) rfl
      (h.get (r := 2176) (f := .carry 2 0 1 1) (by decide))
      (h.get (r := 2019) (f := .decay 2 0) (by decide))
      (h.get (r := 1751) (f := .regC (.update 0 1 2) 1) (by decide))
  have s2636 : _ ∧ (Form.narrowC (.nextState 0 1 2) 1).Holds x w l (Run.r2623_v2636 V) :=
    Fx.narrow (M := .nextState 0 1 2) (r := 1) s2635.2
  have s2637 : _ ∧ (Form.rowPair (.nextState 0 1 2) 0).Holds x w l (Run.r2623_v2637 V) :=
    Fx.pack (M := .nextState 0 1 2) (p := 0) s2634.2 s2636.2
  have s2638 : _ ∧ (Form.regC (.nextState 0 1 2) 2).Holds x w l (Run.r2623_v2638 V) :=
    Fx.fma (m := 2) (bi := 0) (q := 1) (r := 2) (e := 1) rfl
      (h.get (r := 2175) (f := .carry 2 0 1 2) (by decide))
      (h.get (r := 2020) (f := .decay 2 1) (by decide))
      (h.get (r := 1752) (f := .regC (.update 0 1 2) 2) (by decide))
  have s2639 : _ ∧ (Form.narrowC (.nextState 0 1 2) 2).Holds x w l (Run.r2623_v2639 V) :=
    Fx.narrow (M := .nextState 0 1 2) (r := 2) s2638.2
  have s2640 : _ ∧ (Form.regC (.nextState 0 1 2) 3).Holds x w l (Run.r2623_v2640 V) :=
    Fx.fma (m := 2) (bi := 0) (q := 1) (r := 3) (e := 1) rfl
      (h.get (r := 2174) (f := .carry 2 0 1 3) (by decide))
      (h.get (r := 2020) (f := .decay 2 1) (by decide))
      (h.get (r := 1753) (f := .regC (.update 0 1 2) 3) (by decide))
  have s2641 : _ ∧ (Form.narrowC (.nextState 0 1 2) 3).Holds x w l (Run.r2623_v2641 V) :=
    Fx.narrow (M := .nextState 0 1 2) (r := 3) s2640.2
  have s2642 : _ ∧ (Form.rowPair (.nextState 0 1 2) 1).Holds x w l (Run.r2623_v2642 V) :=
    Fx.pack (M := .nextState 0 1 2) (p := 1) s2639.2 s2641.2
  have hc : Run.r2623_cond V := by
    unfold Run.r2623_cond
    repeat' apply And.intro
    any_goals exact True.intro
    exacts [s2623.1, s2624.1, s2625.1, s2626.1, s2627.1, s2628.1, s2629.1, s2630.1, s2631.1,
      s2632.1, s2633.1, s2634.1, s2635.1, s2636.1, s2637.1, s2638.1, s2639.1, s2640.1, s2641.1,
      s2642.1]
  refine ⟨hc, ?_⟩
  exact
    Table.Outs.cons rfl s2627.2 <|
    Table.Outs.cons rfl s2632.2 <|
    Table.Outs.cons rfl s2637.2 <|
    Table.Outs.cons rfl s2642.2 <|
    Table.Outs.cons rfl s2640.2 <|
    Table.Outs.cons rfl s2638.2 <|
    Table.Outs.cons rfl s2635.2 <|
    Table.Outs.cons rfl s2633.2 <|
    Table.Outs.cons rfl s2630.2 <|
    Table.Outs.cons rfl s2628.2 <|
    Table.Outs.cons rfl s2625.2 <|
    Table.Outs.cons rfl s2623.2 <|
    Table.Outs.nil

/-- The data registers before run `r2644`: those live at instruction 2643 and the ones its event
writes. -/
@[expose]
def M2644 : Table :=
  [(1628, .regB (.correction 0 0) 0), (1629, .regB (.correction 0 0) 1),
   (1634, .regB (.correction 0 1) 0), (1635, .regB (.correction 0 1) 1),
   (1652, .regB (.correction 1 0) 0), (1653, .regB (.correction 1 0) 1),
   (1658, .regB (.correction 1 1) 0), (1659, .regB (.correction 1 1) 1),
   (1754, .regC (.update 1 0 2) 0), (1755, .regC (.update 1 0 2) 1),
   (1756, .regC (.update 1 0 2) 2), (1757, .regC (.update 1 0 2) 3),
   (1758, .regC (.update 1 1 2) 0), (1759, .regC (.update 1 1 2) 1),
   (1760, .regC (.update 1 1 2) 2), (1761, .regC (.update 1 1 2) 3),
   (1763, .rowPair (.nextState 0 0 2) 0), (1764, .rowPair (.nextState 0 0 2) 1),
   (1765, .rowPair (.nextState 0 1 2) 0), (1766, .rowPair (.nextState 0 1 2) 1),
   (1776, .regA (.keyBlockT 3) 0), (1777, .regA (.keyBlockT 3) 1), (1778, .regA (.keyBlockT 3) 2),
   (1779, .regA (.keyBlockT 3) 3), (2019, .decay 2 0), (2020, .decay 2 1), (2021, .decay 3 0),
   (2022, .decay 3 1), (2118, .carry 5 1 1 3), (2119, .carry 5 1 1 2), (2120, .carry 5 1 1 1),
   (2121, .carry 5 1 1 0), (2122, .carry 5 1 0 3), (2123, .carry 5 1 0 2), (2124, .carry 5 1 0 1),
   (2125, .carry 5 1 0 0), (2126, .carry 5 0 1 3), (2127, .carry 5 0 1 2), (2128, .carry 5 0 1 1),
   (2129, .carry 5 0 1 0), (2130, .carry 5 0 0 3), (2131, .carry 5 0 0 2), (2132, .carry 5 0 0 1),
   (2133, .carry 5 0 0 0), (2134, .carry 4 1 1 3), (2135, .carry 4 1 1 2), (2136, .carry 4 1 1 1),
   (2137, .carry 4 1 1 0), (2138, .carry 4 1 0 3), (2139, .carry 4 1 0 2), (2140, .carry 4 1 0 1),
   (2141, .carry 4 1 0 0), (2142, .carry 4 0 1 3), (2143, .carry 4 0 1 2), (2144, .carry 4 0 1 1),
   (2145, .carry 4 0 1 0), (2146, .carry 4 0 0 3), (2147, .carry 4 0 0 2), (2148, .carry 4 0 0 1),
   (2149, .carry 4 0 0 0), (2150, .carry 3 1 1 3), (2151, .carry 3 1 1 2), (2152, .carry 3 1 1 1),
   (2153, .carry 3 1 1 0), (2154, .carry 3 1 0 3), (2155, .carry 3 1 0 2), (2156, .carry 3 1 0 1),
   (2157, .carry 3 1 0 0), (2158, .carry 3 0 1 3), (2159, .carry 3 0 1 2), (2160, .carry 3 0 1 1),
   (2161, .carry 3 0 1 0), (2162, .carry 3 0 0 3), (2163, .carry 3 0 0 2), (2164, .carry 3 0 0 1),
   (2165, .carry 3 0 0 0), (2166, .carry 2 1 1 3), (2167, .carry 2 1 1 2), (2168, .carry 2 1 1 1),
   (2169, .carry 2 1 1 0), (2170, .carry 2 1 0 3), (2171, .carry 2 1 0 2), (2172, .carry 2 1 0 1),
   (2173, .carry 2 1 0 0), (2174, .regC (.nextState 0 1 2) 3), (2175, .regC (.nextState 0 1 2) 2),
   (2176, .regC (.nextState 0 1 2) 1), (2177, .regC (.nextState 0 1 2) 0),
   (2178, .regC (.nextState 0 0 2) 3), (2179, .regC (.nextState 0 0 2) 2),
   (2180, .regC (.nextState 0 0 2) 1), (2181, .regC (.nextState 0 0 2) 0),
   (2182, .regC (.nextState 1 1 1) 3), (2183, .regC (.nextState 1 1 1) 2),
   (2184, .regC (.nextState 1 1 1) 1), (2185, .regC (.nextState 1 1 1) 0),
   (2186, .regC (.nextState 1 0 1) 3), (2187, .regC (.nextState 1 0 1) 2),
   (2188, .regC (.nextState 1 0 1) 1), (2189, .regC (.nextState 1 0 1) 0),
   (2190, .regC (.nextState 0 1 1) 3), (2191, .regC (.nextState 0 1 1) 2),
   (2192, .regC (.nextState 0 1 1) 1), (2193, .regC (.nextState 0 1 1) 0),
   (2194, .regC (.nextState 0 0 1) 3), (2195, .regC (.nextState 0 0 1) 2),
   (2196, .regC (.nextState 0 0 1) 1), (2197, .regC (.nextState 0 0 1) 0),
   (2198, .regC (.nextState 1 1 0) 3), (2199, .regC (.nextState 1 1 0) 2),
   (2200, .regC (.nextState 1 1 0) 1), (2201, .regC (.nextState 1 1 0) 0),
   (2202, .regC (.nextState 1 0 0) 3), (2203, .regC (.nextState 1 0 0) 2),
   (2204, .regC (.nextState 1 0 0) 1), (2205, .regC (.nextState 1 0 0) 0),
   (2206, .regC (.nextState 0 1 0) 3), (2207, .regC (.nextState 0 1 0) 2),
   (2208, .regC (.nextState 0 1 0) 1), (2209, .regC (.nextState 0 1 0) 0),
   (2210, .regC (.nextState 0 0 0) 3), (2211, .regC (.nextState 0 0 0) 2),
   (2212, .regC (.nextState 0 0 0) 1), (2213, .regC (.nextState 0 0 0) 0), (2214, .carry 6 0 0 0),
   (2215, .carry 6 0 0 1), (2216, .carry 6 0 0 2), (2217, .carry 6 0 0 3), (2218, .carry 6 0 1 0),
   (2219, .carry 6 0 1 1), (2220, .carry 6 0 1 2), (2221, .carry 6 0 1 3), (2222, .carry 6 1 0 0),
   (2223, .carry 6 1 0 1), (2224, .carry 6 1 0 2), (2225, .carry 6 1 0 3), (2226, .carry 6 1 1 0),
   (2227, .carry 6 1 1 1), (2228, .carry 6 1 1 2), (2229, .carry 6 1 1 3), (2230, .carry 7 0 0 0),
   (2231, .carry 7 0 0 1), (2232, .carry 7 0 0 2), (2233, .carry 7 0 0 3), (2234, .carry 7 0 1 0),
   (2235, .carry 7 0 1 1), (2236, .carry 7 0 1 2), (2237, .carry 7 0 1 3), (2238, .carry 7 1 0 0),
   (2239, .carry 7 1 0 1), (2240, .carry 7 1 0 2), (2241, .carry 7 1 0 3), (2242, .carry 7 1 1 0),
   (2243, .carry 7 1 1 1), (2244, .carry 7 1 1 2), (2245, .carry 7 1 1 3)]

/-- The registers that run `r2644` reads, with their forms before it. -/
@[expose]
def I2644 : Table :=
  [(1754, .regC (.update 1 0 2) 0), (1755, .regC (.update 1 0 2) 1),
   (1756, .regC (.update 1 0 2) 2), (1757, .regC (.update 1 0 2) 3),
   (1758, .regC (.update 1 1 2) 0), (1759, .regC (.update 1 1 2) 1),
   (1760, .regC (.update 1 1 2) 2), (1761, .regC (.update 1 1 2) 3), (2019, .decay 2 0),
   (2020, .decay 2 1), (2166, .carry 2 1 1 3), (2167, .carry 2 1 1 2), (2168, .carry 2 1 1 1),
   (2169, .carry 2 1 1 0), (2170, .carry 2 1 0 3), (2171, .carry 2 1 0 2), (2172, .carry 2 1 0 1),
   (2173, .carry 2 1 0 0)]

/-- The registers that run `r2644` leaves, with their forms. -/
@[expose]
def O2644 : Table :=
  [(1768, .rowPair (.nextState 1 0 2) 0), (1769, .rowPair (.nextState 1 0 2) 1),
   (1770, .rowPair (.nextState 1 1 2) 0), (1771, .rowPair (.nextState 1 1 2) 1),
   (2166, .regC (.nextState 1 1 2) 3), (2167, .regC (.nextState 1 1 2) 2),
   (2168, .regC (.nextState 1 1 2) 1), (2169, .regC (.nextState 1 1 2) 0),
   (2170, .regC (.nextState 1 0 2) 3), (2171, .regC (.nextState 1 0 2) 2),
   (2172, .regC (.nextState 1 0 2) 1), (2173, .regC (.nextState 1 0 2) 0)]

/-- **Run `r2644`** (20 instructions from 2644): on inputs that hold their forms no instruction
faults, and the registers it leaves hold theirs. -/
theorem r2644_spec {x : Inputs} {w l : ℕ} (hl : l < 32) {V : ℕ → Value}
    (h : Table.Holds I2644 x w l V) :
    Run.r2644_cond V ∧ Table.Outs x w l (Run.r2644_facts2 V) O2644 := by
  have s2644 : _ ∧ (Form.regC (.nextState 1 0 2) 0).Holds x w l (Run.r2644_v2644 V) :=
    Fx.fma (m := 2) (bi := 1) (q := 0) (r := 0) (e := 0) rfl
      (h.get (r := 2173) (f := .carry 2 1 0 0) (by decide))
      (h.get (r := 2019) (f := .decay 2 0) (by decide))
      (h.get (r := 1754) (f := .regC (.update 1 0 2) 0) (by decide))
  have s2645 : _ ∧ (Form.narrowC (.nextState 1 0 2) 0).Holds x w l (Run.r2644_v2645 V) :=
    Fx.narrow (M := .nextState 1 0 2) (r := 0) s2644.2
  have s2646 : _ ∧ (Form.regC (.nextState 1 0 2) 1).Holds x w l (Run.r2644_v2646 V) :=
    Fx.fma (m := 2) (bi := 1) (q := 0) (r := 1) (e := 0) rfl
      (h.get (r := 2172) (f := .carry 2 1 0 1) (by decide))
      (h.get (r := 2019) (f := .decay 2 0) (by decide))
      (h.get (r := 1755) (f := .regC (.update 1 0 2) 1) (by decide))
  have s2647 : _ ∧ (Form.narrowC (.nextState 1 0 2) 1).Holds x w l (Run.r2644_v2647 V) :=
    Fx.narrow (M := .nextState 1 0 2) (r := 1) s2646.2
  have s2648 : _ ∧ (Form.rowPair (.nextState 1 0 2) 0).Holds x w l (Run.r2644_v2648 V) :=
    Fx.pack (M := .nextState 1 0 2) (p := 0) s2645.2 s2647.2
  have s2649 : _ ∧ (Form.regC (.nextState 1 0 2) 2).Holds x w l (Run.r2644_v2649 V) :=
    Fx.fma (m := 2) (bi := 1) (q := 0) (r := 2) (e := 1) rfl
      (h.get (r := 2171) (f := .carry 2 1 0 2) (by decide))
      (h.get (r := 2020) (f := .decay 2 1) (by decide))
      (h.get (r := 1756) (f := .regC (.update 1 0 2) 2) (by decide))
  have s2650 : _ ∧ (Form.narrowC (.nextState 1 0 2) 2).Holds x w l (Run.r2644_v2650 V) :=
    Fx.narrow (M := .nextState 1 0 2) (r := 2) s2649.2
  have s2651 : _ ∧ (Form.regC (.nextState 1 0 2) 3).Holds x w l (Run.r2644_v2651 V) :=
    Fx.fma (m := 2) (bi := 1) (q := 0) (r := 3) (e := 1) rfl
      (h.get (r := 2170) (f := .carry 2 1 0 3) (by decide))
      (h.get (r := 2020) (f := .decay 2 1) (by decide))
      (h.get (r := 1757) (f := .regC (.update 1 0 2) 3) (by decide))
  have s2652 : _ ∧ (Form.narrowC (.nextState 1 0 2) 3).Holds x w l (Run.r2644_v2652 V) :=
    Fx.narrow (M := .nextState 1 0 2) (r := 3) s2651.2
  have s2653 : _ ∧ (Form.rowPair (.nextState 1 0 2) 1).Holds x w l (Run.r2644_v2653 V) :=
    Fx.pack (M := .nextState 1 0 2) (p := 1) s2650.2 s2652.2
  have s2654 : _ ∧ (Form.regC (.nextState 1 1 2) 0).Holds x w l (Run.r2644_v2654 V) :=
    Fx.fma (m := 2) (bi := 1) (q := 1) (r := 0) (e := 0) rfl
      (h.get (r := 2169) (f := .carry 2 1 1 0) (by decide))
      (h.get (r := 2019) (f := .decay 2 0) (by decide))
      (h.get (r := 1758) (f := .regC (.update 1 1 2) 0) (by decide))
  have s2655 : _ ∧ (Form.narrowC (.nextState 1 1 2) 0).Holds x w l (Run.r2644_v2655 V) :=
    Fx.narrow (M := .nextState 1 1 2) (r := 0) s2654.2
  have s2656 : _ ∧ (Form.regC (.nextState 1 1 2) 1).Holds x w l (Run.r2644_v2656 V) :=
    Fx.fma (m := 2) (bi := 1) (q := 1) (r := 1) (e := 0) rfl
      (h.get (r := 2168) (f := .carry 2 1 1 1) (by decide))
      (h.get (r := 2019) (f := .decay 2 0) (by decide))
      (h.get (r := 1759) (f := .regC (.update 1 1 2) 1) (by decide))
  have s2657 : _ ∧ (Form.narrowC (.nextState 1 1 2) 1).Holds x w l (Run.r2644_v2657 V) :=
    Fx.narrow (M := .nextState 1 1 2) (r := 1) s2656.2
  have s2658 : _ ∧ (Form.rowPair (.nextState 1 1 2) 0).Holds x w l (Run.r2644_v2658 V) :=
    Fx.pack (M := .nextState 1 1 2) (p := 0) s2655.2 s2657.2
  have s2659 : _ ∧ (Form.regC (.nextState 1 1 2) 2).Holds x w l (Run.r2644_v2659 V) :=
    Fx.fma (m := 2) (bi := 1) (q := 1) (r := 2) (e := 1) rfl
      (h.get (r := 2167) (f := .carry 2 1 1 2) (by decide))
      (h.get (r := 2020) (f := .decay 2 1) (by decide))
      (h.get (r := 1760) (f := .regC (.update 1 1 2) 2) (by decide))
  have s2660 : _ ∧ (Form.narrowC (.nextState 1 1 2) 2).Holds x w l (Run.r2644_v2660 V) :=
    Fx.narrow (M := .nextState 1 1 2) (r := 2) s2659.2
  have s2661 : _ ∧ (Form.regC (.nextState 1 1 2) 3).Holds x w l (Run.r2644_v2661 V) :=
    Fx.fma (m := 2) (bi := 1) (q := 1) (r := 3) (e := 1) rfl
      (h.get (r := 2166) (f := .carry 2 1 1 3) (by decide))
      (h.get (r := 2020) (f := .decay 2 1) (by decide))
      (h.get (r := 1761) (f := .regC (.update 1 1 2) 3) (by decide))
  have s2662 : _ ∧ (Form.narrowC (.nextState 1 1 2) 3).Holds x w l (Run.r2644_v2662 V) :=
    Fx.narrow (M := .nextState 1 1 2) (r := 3) s2661.2
  have s2663 : _ ∧ (Form.rowPair (.nextState 1 1 2) 1).Holds x w l (Run.r2644_v2663 V) :=
    Fx.pack (M := .nextState 1 1 2) (p := 1) s2660.2 s2662.2
  have hc : Run.r2644_cond V := by
    unfold Run.r2644_cond
    repeat' apply And.intro
    any_goals exact True.intro
    exacts [s2644.1, s2645.1, s2646.1, s2647.1, s2648.1, s2649.1, s2650.1, s2651.1, s2652.1,
      s2653.1, s2654.1, s2655.1, s2656.1, s2657.1, s2658.1, s2659.1, s2660.1, s2661.1, s2662.1,
      s2663.1]
  refine ⟨hc, ?_⟩
  exact
    Table.Outs.cons rfl s2648.2 <|
    Table.Outs.cons rfl s2653.2 <|
    Table.Outs.cons rfl s2658.2 <|
    Table.Outs.cons rfl s2663.2 <|
    Table.Outs.cons rfl s2661.2 <|
    Table.Outs.cons rfl s2659.2 <|
    Table.Outs.cons rfl s2656.2 <|
    Table.Outs.cons rfl s2654.2 <|
    Table.Outs.cons rfl s2651.2 <|
    Table.Outs.cons rfl s2649.2 <|
    Table.Outs.cons rfl s2646.2 <|
    Table.Outs.cons rfl s2644.2 <|
    Table.Outs.nil

/-- The data registers before run `r2673`: those live at instruction 2672 and the ones its event
writes. -/
@[expose]
def M2673 : Table :=
  [(1628, .regB (.correction 0 0) 0), (1629, .regB (.correction 0 0) 1),
   (1634, .regB (.correction 0 1) 0), (1635, .regB (.correction 0 1) 1),
   (1652, .regB (.correction 1 0) 0), (1653, .regB (.correction 1 0) 1),
   (1658, .regB (.correction 1 1) 0), (1659, .regB (.correction 1 1) 1),
   (1772, .regC (.update 0 0 3) 0), (1773, .regC (.update 0 0 3) 1),
   (1774, .regC (.update 0 0 3) 2), (1775, .regC (.update 0 0 3) 3),
   (1780, .regC (.update 0 1 3) 0), (1781, .regC (.update 0 1 3) 1),
   (1782, .regC (.update 0 1 3) 2), (1783, .regC (.update 0 1 3) 3),
   (1784, .regC (.update 1 0 3) 0), (1785, .regC (.update 1 0 3) 1),
   (1786, .regC (.update 1 0 3) 2), (1787, .regC (.update 1 0 3) 3),
   (1788, .regC (.update 1 1 3) 0), (1789, .regC (.update 1 1 3) 1),
   (1790, .regC (.update 1 1 3) 2), (1791, .regC (.update 1 1 3) 3), (1806, .regA (.keyBlockT 4) 0),
   (1807, .regA (.keyBlockT 4) 1), (1808, .regA (.keyBlockT 4) 2), (1809, .regA (.keyBlockT 4) 3),
   (2021, .decay 3 0), (2022, .decay 3 1), (2023, .decay 4 0), (2024, .decay 4 1),
   (2118, .carry 5 1 1 3), (2119, .carry 5 1 1 2), (2120, .carry 5 1 1 1), (2121, .carry 5 1 1 0),
   (2122, .carry 5 1 0 3), (2123, .carry 5 1 0 2), (2124, .carry 5 1 0 1), (2125, .carry 5 1 0 0),
   (2126, .carry 5 0 1 3), (2127, .carry 5 0 1 2), (2128, .carry 5 0 1 1), (2129, .carry 5 0 1 0),
   (2130, .carry 5 0 0 3), (2131, .carry 5 0 0 2), (2132, .carry 5 0 0 1), (2133, .carry 5 0 0 0),
   (2134, .carry 4 1 1 3), (2135, .carry 4 1 1 2), (2136, .carry 4 1 1 1), (2137, .carry 4 1 1 0),
   (2138, .carry 4 1 0 3), (2139, .carry 4 1 0 2), (2140, .carry 4 1 0 1), (2141, .carry 4 1 0 0),
   (2142, .carry 4 0 1 3), (2143, .carry 4 0 1 2), (2144, .carry 4 0 1 1), (2145, .carry 4 0 1 0),
   (2146, .carry 4 0 0 3), (2147, .carry 4 0 0 2), (2148, .carry 4 0 0 1), (2149, .carry 4 0 0 0),
   (2150, .carry 3 1 1 3), (2151, .carry 3 1 1 2), (2152, .carry 3 1 1 1), (2153, .carry 3 1 1 0),
   (2154, .carry 3 1 0 3), (2155, .carry 3 1 0 2), (2156, .carry 3 1 0 1), (2157, .carry 3 1 0 0),
   (2158, .carry 3 0 1 3), (2159, .carry 3 0 1 2), (2160, .carry 3 0 1 1), (2161, .carry 3 0 1 0),
   (2162, .carry 3 0 0 3), (2163, .carry 3 0 0 2), (2164, .carry 3 0 0 1), (2165, .carry 3 0 0 0),
   (2166, .regC (.nextState 1 1 2) 3), (2167, .regC (.nextState 1 1 2) 2),
   (2168, .regC (.nextState 1 1 2) 1), (2169, .regC (.nextState 1 1 2) 0),
   (2170, .regC (.nextState 1 0 2) 3), (2171, .regC (.nextState 1 0 2) 2),
   (2172, .regC (.nextState 1 0 2) 1), (2173, .regC (.nextState 1 0 2) 0),
   (2174, .regC (.nextState 0 1 2) 3), (2175, .regC (.nextState 0 1 2) 2),
   (2176, .regC (.nextState 0 1 2) 1), (2177, .regC (.nextState 0 1 2) 0),
   (2178, .regC (.nextState 0 0 2) 3), (2179, .regC (.nextState 0 0 2) 2),
   (2180, .regC (.nextState 0 0 2) 1), (2181, .regC (.nextState 0 0 2) 0),
   (2182, .regC (.nextState 1 1 1) 3), (2183, .regC (.nextState 1 1 1) 2),
   (2184, .regC (.nextState 1 1 1) 1), (2185, .regC (.nextState 1 1 1) 0),
   (2186, .regC (.nextState 1 0 1) 3), (2187, .regC (.nextState 1 0 1) 2),
   (2188, .regC (.nextState 1 0 1) 1), (2189, .regC (.nextState 1 0 1) 0),
   (2190, .regC (.nextState 0 1 1) 3), (2191, .regC (.nextState 0 1 1) 2),
   (2192, .regC (.nextState 0 1 1) 1), (2193, .regC (.nextState 0 1 1) 0),
   (2194, .regC (.nextState 0 0 1) 3), (2195, .regC (.nextState 0 0 1) 2),
   (2196, .regC (.nextState 0 0 1) 1), (2197, .regC (.nextState 0 0 1) 0),
   (2198, .regC (.nextState 1 1 0) 3), (2199, .regC (.nextState 1 1 0) 2),
   (2200, .regC (.nextState 1 1 0) 1), (2201, .regC (.nextState 1 1 0) 0),
   (2202, .regC (.nextState 1 0 0) 3), (2203, .regC (.nextState 1 0 0) 2),
   (2204, .regC (.nextState 1 0 0) 1), (2205, .regC (.nextState 1 0 0) 0),
   (2206, .regC (.nextState 0 1 0) 3), (2207, .regC (.nextState 0 1 0) 2),
   (2208, .regC (.nextState 0 1 0) 1), (2209, .regC (.nextState 0 1 0) 0),
   (2210, .regC (.nextState 0 0 0) 3), (2211, .regC (.nextState 0 0 0) 2),
   (2212, .regC (.nextState 0 0 0) 1), (2213, .regC (.nextState 0 0 0) 0), (2214, .carry 6 0 0 0),
   (2215, .carry 6 0 0 1), (2216, .carry 6 0 0 2), (2217, .carry 6 0 0 3), (2218, .carry 6 0 1 0),
   (2219, .carry 6 0 1 1), (2220, .carry 6 0 1 2), (2221, .carry 6 0 1 3), (2222, .carry 6 1 0 0),
   (2223, .carry 6 1 0 1), (2224, .carry 6 1 0 2), (2225, .carry 6 1 0 3), (2226, .carry 6 1 1 0),
   (2227, .carry 6 1 1 1), (2228, .carry 6 1 1 2), (2229, .carry 6 1 1 3), (2230, .carry 7 0 0 0),
   (2231, .carry 7 0 0 1), (2232, .carry 7 0 0 2), (2233, .carry 7 0 0 3), (2234, .carry 7 0 1 0),
   (2235, .carry 7 0 1 1), (2236, .carry 7 0 1 2), (2237, .carry 7 0 1 3), (2238, .carry 7 1 0 0),
   (2239, .carry 7 1 0 1), (2240, .carry 7 1 0 2), (2241, .carry 7 1 0 3), (2242, .carry 7 1 1 0),
   (2243, .carry 7 1 1 1), (2244, .carry 7 1 1 2), (2245, .carry 7 1 1 3)]

/-- The registers that run `r2673` reads, with their forms before it. -/
@[expose]
def I2673 : Table :=
  [(1772, .regC (.update 0 0 3) 0), (1773, .regC (.update 0 0 3) 1),
   (1774, .regC (.update 0 0 3) 2), (1775, .regC (.update 0 0 3) 3),
   (1780, .regC (.update 0 1 3) 0), (1781, .regC (.update 0 1 3) 1),
   (1782, .regC (.update 0 1 3) 2), (1783, .regC (.update 0 1 3) 3), (2021, .decay 3 0),
   (2022, .decay 3 1), (2158, .carry 3 0 1 3), (2159, .carry 3 0 1 2), (2160, .carry 3 0 1 1),
   (2161, .carry 3 0 1 0), (2162, .carry 3 0 0 3), (2163, .carry 3 0 0 2), (2164, .carry 3 0 0 1),
   (2165, .carry 3 0 0 0)]

/-- The registers that run `r2673` leaves, with their forms. -/
@[expose]
def O2673 : Table :=
  [(1793, .rowPair (.nextState 0 0 3) 0), (1794, .rowPair (.nextState 0 0 3) 1),
   (1795, .rowPair (.nextState 0 1 3) 0), (1796, .rowPair (.nextState 0 1 3) 1),
   (2158, .regC (.nextState 0 1 3) 3), (2159, .regC (.nextState 0 1 3) 2),
   (2160, .regC (.nextState 0 1 3) 1), (2161, .regC (.nextState 0 1 3) 0),
   (2162, .regC (.nextState 0 0 3) 3), (2163, .regC (.nextState 0 0 3) 2),
   (2164, .regC (.nextState 0 0 3) 1), (2165, .regC (.nextState 0 0 3) 0)]

/-- **Run `r2673`** (20 instructions from 2673): on inputs that hold their forms no instruction
faults, and the registers it leaves hold theirs. -/
theorem r2673_spec {x : Inputs} {w l : ℕ} (hl : l < 32) {V : ℕ → Value}
    (h : Table.Holds I2673 x w l V) :
    Run.r2673_cond V ∧ Table.Outs x w l (Run.r2673_facts2 V) O2673 := by
  have s2673 : _ ∧ (Form.regC (.nextState 0 0 3) 0).Holds x w l (Run.r2673_v2673 V) :=
    Fx.fma (m := 3) (bi := 0) (q := 0) (r := 0) (e := 0) rfl
      (h.get (r := 2165) (f := .carry 3 0 0 0) (by decide))
      (h.get (r := 2021) (f := .decay 3 0) (by decide))
      (h.get (r := 1772) (f := .regC (.update 0 0 3) 0) (by decide))
  have s2674 : _ ∧ (Form.narrowC (.nextState 0 0 3) 0).Holds x w l (Run.r2673_v2674 V) :=
    Fx.narrow (M := .nextState 0 0 3) (r := 0) s2673.2
  have s2675 : _ ∧ (Form.regC (.nextState 0 0 3) 1).Holds x w l (Run.r2673_v2675 V) :=
    Fx.fma (m := 3) (bi := 0) (q := 0) (r := 1) (e := 0) rfl
      (h.get (r := 2164) (f := .carry 3 0 0 1) (by decide))
      (h.get (r := 2021) (f := .decay 3 0) (by decide))
      (h.get (r := 1773) (f := .regC (.update 0 0 3) 1) (by decide))
  have s2676 : _ ∧ (Form.narrowC (.nextState 0 0 3) 1).Holds x w l (Run.r2673_v2676 V) :=
    Fx.narrow (M := .nextState 0 0 3) (r := 1) s2675.2
  have s2677 : _ ∧ (Form.rowPair (.nextState 0 0 3) 0).Holds x w l (Run.r2673_v2677 V) :=
    Fx.pack (M := .nextState 0 0 3) (p := 0) s2674.2 s2676.2
  have s2678 : _ ∧ (Form.regC (.nextState 0 0 3) 2).Holds x w l (Run.r2673_v2678 V) :=
    Fx.fma (m := 3) (bi := 0) (q := 0) (r := 2) (e := 1) rfl
      (h.get (r := 2163) (f := .carry 3 0 0 2) (by decide))
      (h.get (r := 2022) (f := .decay 3 1) (by decide))
      (h.get (r := 1774) (f := .regC (.update 0 0 3) 2) (by decide))
  have s2679 : _ ∧ (Form.narrowC (.nextState 0 0 3) 2).Holds x w l (Run.r2673_v2679 V) :=
    Fx.narrow (M := .nextState 0 0 3) (r := 2) s2678.2
  have s2680 : _ ∧ (Form.regC (.nextState 0 0 3) 3).Holds x w l (Run.r2673_v2680 V) :=
    Fx.fma (m := 3) (bi := 0) (q := 0) (r := 3) (e := 1) rfl
      (h.get (r := 2162) (f := .carry 3 0 0 3) (by decide))
      (h.get (r := 2022) (f := .decay 3 1) (by decide))
      (h.get (r := 1775) (f := .regC (.update 0 0 3) 3) (by decide))
  have s2681 : _ ∧ (Form.narrowC (.nextState 0 0 3) 3).Holds x w l (Run.r2673_v2681 V) :=
    Fx.narrow (M := .nextState 0 0 3) (r := 3) s2680.2
  have s2682 : _ ∧ (Form.rowPair (.nextState 0 0 3) 1).Holds x w l (Run.r2673_v2682 V) :=
    Fx.pack (M := .nextState 0 0 3) (p := 1) s2679.2 s2681.2
  have s2683 : _ ∧ (Form.regC (.nextState 0 1 3) 0).Holds x w l (Run.r2673_v2683 V) :=
    Fx.fma (m := 3) (bi := 0) (q := 1) (r := 0) (e := 0) rfl
      (h.get (r := 2161) (f := .carry 3 0 1 0) (by decide))
      (h.get (r := 2021) (f := .decay 3 0) (by decide))
      (h.get (r := 1780) (f := .regC (.update 0 1 3) 0) (by decide))
  have s2684 : _ ∧ (Form.narrowC (.nextState 0 1 3) 0).Holds x w l (Run.r2673_v2684 V) :=
    Fx.narrow (M := .nextState 0 1 3) (r := 0) s2683.2
  have s2685 : _ ∧ (Form.regC (.nextState 0 1 3) 1).Holds x w l (Run.r2673_v2685 V) :=
    Fx.fma (m := 3) (bi := 0) (q := 1) (r := 1) (e := 0) rfl
      (h.get (r := 2160) (f := .carry 3 0 1 1) (by decide))
      (h.get (r := 2021) (f := .decay 3 0) (by decide))
      (h.get (r := 1781) (f := .regC (.update 0 1 3) 1) (by decide))
  have s2686 : _ ∧ (Form.narrowC (.nextState 0 1 3) 1).Holds x w l (Run.r2673_v2686 V) :=
    Fx.narrow (M := .nextState 0 1 3) (r := 1) s2685.2
  have s2687 : _ ∧ (Form.rowPair (.nextState 0 1 3) 0).Holds x w l (Run.r2673_v2687 V) :=
    Fx.pack (M := .nextState 0 1 3) (p := 0) s2684.2 s2686.2
  have s2688 : _ ∧ (Form.regC (.nextState 0 1 3) 2).Holds x w l (Run.r2673_v2688 V) :=
    Fx.fma (m := 3) (bi := 0) (q := 1) (r := 2) (e := 1) rfl
      (h.get (r := 2159) (f := .carry 3 0 1 2) (by decide))
      (h.get (r := 2022) (f := .decay 3 1) (by decide))
      (h.get (r := 1782) (f := .regC (.update 0 1 3) 2) (by decide))
  have s2689 : _ ∧ (Form.narrowC (.nextState 0 1 3) 2).Holds x w l (Run.r2673_v2689 V) :=
    Fx.narrow (M := .nextState 0 1 3) (r := 2) s2688.2
  have s2690 : _ ∧ (Form.regC (.nextState 0 1 3) 3).Holds x w l (Run.r2673_v2690 V) :=
    Fx.fma (m := 3) (bi := 0) (q := 1) (r := 3) (e := 1) rfl
      (h.get (r := 2158) (f := .carry 3 0 1 3) (by decide))
      (h.get (r := 2022) (f := .decay 3 1) (by decide))
      (h.get (r := 1783) (f := .regC (.update 0 1 3) 3) (by decide))
  have s2691 : _ ∧ (Form.narrowC (.nextState 0 1 3) 3).Holds x w l (Run.r2673_v2691 V) :=
    Fx.narrow (M := .nextState 0 1 3) (r := 3) s2690.2
  have s2692 : _ ∧ (Form.rowPair (.nextState 0 1 3) 1).Holds x w l (Run.r2673_v2692 V) :=
    Fx.pack (M := .nextState 0 1 3) (p := 1) s2689.2 s2691.2
  have hc : Run.r2673_cond V := by
    unfold Run.r2673_cond
    repeat' apply And.intro
    any_goals exact True.intro
    exacts [s2673.1, s2674.1, s2675.1, s2676.1, s2677.1, s2678.1, s2679.1, s2680.1, s2681.1,
      s2682.1, s2683.1, s2684.1, s2685.1, s2686.1, s2687.1, s2688.1, s2689.1, s2690.1, s2691.1,
      s2692.1]
  refine ⟨hc, ?_⟩
  exact
    Table.Outs.cons rfl s2677.2 <|
    Table.Outs.cons rfl s2682.2 <|
    Table.Outs.cons rfl s2687.2 <|
    Table.Outs.cons rfl s2692.2 <|
    Table.Outs.cons rfl s2690.2 <|
    Table.Outs.cons rfl s2688.2 <|
    Table.Outs.cons rfl s2685.2 <|
    Table.Outs.cons rfl s2683.2 <|
    Table.Outs.cons rfl s2680.2 <|
    Table.Outs.cons rfl s2678.2 <|
    Table.Outs.cons rfl s2675.2 <|
    Table.Outs.cons rfl s2673.2 <|
    Table.Outs.nil

/-- The data registers before run `r2694`: those live at instruction 2693 and the ones its event
writes. -/
@[expose]
def M2694 : Table :=
  [(1628, .regB (.correction 0 0) 0), (1629, .regB (.correction 0 0) 1),
   (1634, .regB (.correction 0 1) 0), (1635, .regB (.correction 0 1) 1),
   (1652, .regB (.correction 1 0) 0), (1653, .regB (.correction 1 0) 1),
   (1658, .regB (.correction 1 1) 0), (1659, .regB (.correction 1 1) 1),
   (1784, .regC (.update 1 0 3) 0), (1785, .regC (.update 1 0 3) 1),
   (1786, .regC (.update 1 0 3) 2), (1787, .regC (.update 1 0 3) 3),
   (1788, .regC (.update 1 1 3) 0), (1789, .regC (.update 1 1 3) 1),
   (1790, .regC (.update 1 1 3) 2), (1791, .regC (.update 1 1 3) 3),
   (1793, .rowPair (.nextState 0 0 3) 0), (1794, .rowPair (.nextState 0 0 3) 1),
   (1795, .rowPair (.nextState 0 1 3) 0), (1796, .rowPair (.nextState 0 1 3) 1),
   (1806, .regA (.keyBlockT 4) 0), (1807, .regA (.keyBlockT 4) 1), (1808, .regA (.keyBlockT 4) 2),
   (1809, .regA (.keyBlockT 4) 3), (2021, .decay 3 0), (2022, .decay 3 1), (2023, .decay 4 0),
   (2024, .decay 4 1), (2118, .carry 5 1 1 3), (2119, .carry 5 1 1 2), (2120, .carry 5 1 1 1),
   (2121, .carry 5 1 1 0), (2122, .carry 5 1 0 3), (2123, .carry 5 1 0 2), (2124, .carry 5 1 0 1),
   (2125, .carry 5 1 0 0), (2126, .carry 5 0 1 3), (2127, .carry 5 0 1 2), (2128, .carry 5 0 1 1),
   (2129, .carry 5 0 1 0), (2130, .carry 5 0 0 3), (2131, .carry 5 0 0 2), (2132, .carry 5 0 0 1),
   (2133, .carry 5 0 0 0), (2134, .carry 4 1 1 3), (2135, .carry 4 1 1 2), (2136, .carry 4 1 1 1),
   (2137, .carry 4 1 1 0), (2138, .carry 4 1 0 3), (2139, .carry 4 1 0 2), (2140, .carry 4 1 0 1),
   (2141, .carry 4 1 0 0), (2142, .carry 4 0 1 3), (2143, .carry 4 0 1 2), (2144, .carry 4 0 1 1),
   (2145, .carry 4 0 1 0), (2146, .carry 4 0 0 3), (2147, .carry 4 0 0 2), (2148, .carry 4 0 0 1),
   (2149, .carry 4 0 0 0), (2150, .carry 3 1 1 3), (2151, .carry 3 1 1 2), (2152, .carry 3 1 1 1),
   (2153, .carry 3 1 1 0), (2154, .carry 3 1 0 3), (2155, .carry 3 1 0 2), (2156, .carry 3 1 0 1),
   (2157, .carry 3 1 0 0), (2158, .regC (.nextState 0 1 3) 3), (2159, .regC (.nextState 0 1 3) 2),
   (2160, .regC (.nextState 0 1 3) 1), (2161, .regC (.nextState 0 1 3) 0),
   (2162, .regC (.nextState 0 0 3) 3), (2163, .regC (.nextState 0 0 3) 2),
   (2164, .regC (.nextState 0 0 3) 1), (2165, .regC (.nextState 0 0 3) 0),
   (2166, .regC (.nextState 1 1 2) 3), (2167, .regC (.nextState 1 1 2) 2),
   (2168, .regC (.nextState 1 1 2) 1), (2169, .regC (.nextState 1 1 2) 0),
   (2170, .regC (.nextState 1 0 2) 3), (2171, .regC (.nextState 1 0 2) 2),
   (2172, .regC (.nextState 1 0 2) 1), (2173, .regC (.nextState 1 0 2) 0),
   (2174, .regC (.nextState 0 1 2) 3), (2175, .regC (.nextState 0 1 2) 2),
   (2176, .regC (.nextState 0 1 2) 1), (2177, .regC (.nextState 0 1 2) 0),
   (2178, .regC (.nextState 0 0 2) 3), (2179, .regC (.nextState 0 0 2) 2),
   (2180, .regC (.nextState 0 0 2) 1), (2181, .regC (.nextState 0 0 2) 0),
   (2182, .regC (.nextState 1 1 1) 3), (2183, .regC (.nextState 1 1 1) 2),
   (2184, .regC (.nextState 1 1 1) 1), (2185, .regC (.nextState 1 1 1) 0),
   (2186, .regC (.nextState 1 0 1) 3), (2187, .regC (.nextState 1 0 1) 2),
   (2188, .regC (.nextState 1 0 1) 1), (2189, .regC (.nextState 1 0 1) 0),
   (2190, .regC (.nextState 0 1 1) 3), (2191, .regC (.nextState 0 1 1) 2),
   (2192, .regC (.nextState 0 1 1) 1), (2193, .regC (.nextState 0 1 1) 0),
   (2194, .regC (.nextState 0 0 1) 3), (2195, .regC (.nextState 0 0 1) 2),
   (2196, .regC (.nextState 0 0 1) 1), (2197, .regC (.nextState 0 0 1) 0),
   (2198, .regC (.nextState 1 1 0) 3), (2199, .regC (.nextState 1 1 0) 2),
   (2200, .regC (.nextState 1 1 0) 1), (2201, .regC (.nextState 1 1 0) 0),
   (2202, .regC (.nextState 1 0 0) 3), (2203, .regC (.nextState 1 0 0) 2),
   (2204, .regC (.nextState 1 0 0) 1), (2205, .regC (.nextState 1 0 0) 0),
   (2206, .regC (.nextState 0 1 0) 3), (2207, .regC (.nextState 0 1 0) 2),
   (2208, .regC (.nextState 0 1 0) 1), (2209, .regC (.nextState 0 1 0) 0),
   (2210, .regC (.nextState 0 0 0) 3), (2211, .regC (.nextState 0 0 0) 2),
   (2212, .regC (.nextState 0 0 0) 1), (2213, .regC (.nextState 0 0 0) 0), (2214, .carry 6 0 0 0),
   (2215, .carry 6 0 0 1), (2216, .carry 6 0 0 2), (2217, .carry 6 0 0 3), (2218, .carry 6 0 1 0),
   (2219, .carry 6 0 1 1), (2220, .carry 6 0 1 2), (2221, .carry 6 0 1 3), (2222, .carry 6 1 0 0),
   (2223, .carry 6 1 0 1), (2224, .carry 6 1 0 2), (2225, .carry 6 1 0 3), (2226, .carry 6 1 1 0),
   (2227, .carry 6 1 1 1), (2228, .carry 6 1 1 2), (2229, .carry 6 1 1 3), (2230, .carry 7 0 0 0),
   (2231, .carry 7 0 0 1), (2232, .carry 7 0 0 2), (2233, .carry 7 0 0 3), (2234, .carry 7 0 1 0),
   (2235, .carry 7 0 1 1), (2236, .carry 7 0 1 2), (2237, .carry 7 0 1 3), (2238, .carry 7 1 0 0),
   (2239, .carry 7 1 0 1), (2240, .carry 7 1 0 2), (2241, .carry 7 1 0 3), (2242, .carry 7 1 1 0),
   (2243, .carry 7 1 1 1), (2244, .carry 7 1 1 2), (2245, .carry 7 1 1 3)]

/-- The registers that run `r2694` reads, with their forms before it. -/
@[expose]
def I2694 : Table :=
  [(1784, .regC (.update 1 0 3) 0), (1785, .regC (.update 1 0 3) 1),
   (1786, .regC (.update 1 0 3) 2), (1787, .regC (.update 1 0 3) 3),
   (1788, .regC (.update 1 1 3) 0), (1789, .regC (.update 1 1 3) 1),
   (1790, .regC (.update 1 1 3) 2), (1791, .regC (.update 1 1 3) 3), (2021, .decay 3 0),
   (2022, .decay 3 1), (2150, .carry 3 1 1 3), (2151, .carry 3 1 1 2), (2152, .carry 3 1 1 1),
   (2153, .carry 3 1 1 0), (2154, .carry 3 1 0 3), (2155, .carry 3 1 0 2), (2156, .carry 3 1 0 1),
   (2157, .carry 3 1 0 0)]

/-- The registers that run `r2694` leaves, with their forms. -/
@[expose]
def O2694 : Table :=
  [(1798, .rowPair (.nextState 1 0 3) 0), (1799, .rowPair (.nextState 1 0 3) 1),
   (1800, .rowPair (.nextState 1 1 3) 0), (1801, .rowPair (.nextState 1 1 3) 1),
   (2150, .regC (.nextState 1 1 3) 3), (2151, .regC (.nextState 1 1 3) 2),
   (2152, .regC (.nextState 1 1 3) 1), (2153, .regC (.nextState 1 1 3) 0),
   (2154, .regC (.nextState 1 0 3) 3), (2155, .regC (.nextState 1 0 3) 2),
   (2156, .regC (.nextState 1 0 3) 1), (2157, .regC (.nextState 1 0 3) 0)]

/-- **Run `r2694`** (20 instructions from 2694): on inputs that hold their forms no instruction
faults, and the registers it leaves hold theirs. -/
theorem r2694_spec {x : Inputs} {w l : ℕ} (hl : l < 32) {V : ℕ → Value}
    (h : Table.Holds I2694 x w l V) :
    Run.r2694_cond V ∧ Table.Outs x w l (Run.r2694_facts2 V) O2694 := by
  have s2694 : _ ∧ (Form.regC (.nextState 1 0 3) 0).Holds x w l (Run.r2694_v2694 V) :=
    Fx.fma (m := 3) (bi := 1) (q := 0) (r := 0) (e := 0) rfl
      (h.get (r := 2157) (f := .carry 3 1 0 0) (by decide))
      (h.get (r := 2021) (f := .decay 3 0) (by decide))
      (h.get (r := 1784) (f := .regC (.update 1 0 3) 0) (by decide))
  have s2695 : _ ∧ (Form.narrowC (.nextState 1 0 3) 0).Holds x w l (Run.r2694_v2695 V) :=
    Fx.narrow (M := .nextState 1 0 3) (r := 0) s2694.2
  have s2696 : _ ∧ (Form.regC (.nextState 1 0 3) 1).Holds x w l (Run.r2694_v2696 V) :=
    Fx.fma (m := 3) (bi := 1) (q := 0) (r := 1) (e := 0) rfl
      (h.get (r := 2156) (f := .carry 3 1 0 1) (by decide))
      (h.get (r := 2021) (f := .decay 3 0) (by decide))
      (h.get (r := 1785) (f := .regC (.update 1 0 3) 1) (by decide))
  have s2697 : _ ∧ (Form.narrowC (.nextState 1 0 3) 1).Holds x w l (Run.r2694_v2697 V) :=
    Fx.narrow (M := .nextState 1 0 3) (r := 1) s2696.2
  have s2698 : _ ∧ (Form.rowPair (.nextState 1 0 3) 0).Holds x w l (Run.r2694_v2698 V) :=
    Fx.pack (M := .nextState 1 0 3) (p := 0) s2695.2 s2697.2
  have s2699 : _ ∧ (Form.regC (.nextState 1 0 3) 2).Holds x w l (Run.r2694_v2699 V) :=
    Fx.fma (m := 3) (bi := 1) (q := 0) (r := 2) (e := 1) rfl
      (h.get (r := 2155) (f := .carry 3 1 0 2) (by decide))
      (h.get (r := 2022) (f := .decay 3 1) (by decide))
      (h.get (r := 1786) (f := .regC (.update 1 0 3) 2) (by decide))
  have s2700 : _ ∧ (Form.narrowC (.nextState 1 0 3) 2).Holds x w l (Run.r2694_v2700 V) :=
    Fx.narrow (M := .nextState 1 0 3) (r := 2) s2699.2
  have s2701 : _ ∧ (Form.regC (.nextState 1 0 3) 3).Holds x w l (Run.r2694_v2701 V) :=
    Fx.fma (m := 3) (bi := 1) (q := 0) (r := 3) (e := 1) rfl
      (h.get (r := 2154) (f := .carry 3 1 0 3) (by decide))
      (h.get (r := 2022) (f := .decay 3 1) (by decide))
      (h.get (r := 1787) (f := .regC (.update 1 0 3) 3) (by decide))
  have s2702 : _ ∧ (Form.narrowC (.nextState 1 0 3) 3).Holds x w l (Run.r2694_v2702 V) :=
    Fx.narrow (M := .nextState 1 0 3) (r := 3) s2701.2
  have s2703 : _ ∧ (Form.rowPair (.nextState 1 0 3) 1).Holds x w l (Run.r2694_v2703 V) :=
    Fx.pack (M := .nextState 1 0 3) (p := 1) s2700.2 s2702.2
  have s2704 : _ ∧ (Form.regC (.nextState 1 1 3) 0).Holds x w l (Run.r2694_v2704 V) :=
    Fx.fma (m := 3) (bi := 1) (q := 1) (r := 0) (e := 0) rfl
      (h.get (r := 2153) (f := .carry 3 1 1 0) (by decide))
      (h.get (r := 2021) (f := .decay 3 0) (by decide))
      (h.get (r := 1788) (f := .regC (.update 1 1 3) 0) (by decide))
  have s2705 : _ ∧ (Form.narrowC (.nextState 1 1 3) 0).Holds x w l (Run.r2694_v2705 V) :=
    Fx.narrow (M := .nextState 1 1 3) (r := 0) s2704.2
  have s2706 : _ ∧ (Form.regC (.nextState 1 1 3) 1).Holds x w l (Run.r2694_v2706 V) :=
    Fx.fma (m := 3) (bi := 1) (q := 1) (r := 1) (e := 0) rfl
      (h.get (r := 2152) (f := .carry 3 1 1 1) (by decide))
      (h.get (r := 2021) (f := .decay 3 0) (by decide))
      (h.get (r := 1789) (f := .regC (.update 1 1 3) 1) (by decide))
  have s2707 : _ ∧ (Form.narrowC (.nextState 1 1 3) 1).Holds x w l (Run.r2694_v2707 V) :=
    Fx.narrow (M := .nextState 1 1 3) (r := 1) s2706.2
  have s2708 : _ ∧ (Form.rowPair (.nextState 1 1 3) 0).Holds x w l (Run.r2694_v2708 V) :=
    Fx.pack (M := .nextState 1 1 3) (p := 0) s2705.2 s2707.2
  have s2709 : _ ∧ (Form.regC (.nextState 1 1 3) 2).Holds x w l (Run.r2694_v2709 V) :=
    Fx.fma (m := 3) (bi := 1) (q := 1) (r := 2) (e := 1) rfl
      (h.get (r := 2151) (f := .carry 3 1 1 2) (by decide))
      (h.get (r := 2022) (f := .decay 3 1) (by decide))
      (h.get (r := 1790) (f := .regC (.update 1 1 3) 2) (by decide))
  have s2710 : _ ∧ (Form.narrowC (.nextState 1 1 3) 2).Holds x w l (Run.r2694_v2710 V) :=
    Fx.narrow (M := .nextState 1 1 3) (r := 2) s2709.2
  have s2711 : _ ∧ (Form.regC (.nextState 1 1 3) 3).Holds x w l (Run.r2694_v2711 V) :=
    Fx.fma (m := 3) (bi := 1) (q := 1) (r := 3) (e := 1) rfl
      (h.get (r := 2150) (f := .carry 3 1 1 3) (by decide))
      (h.get (r := 2022) (f := .decay 3 1) (by decide))
      (h.get (r := 1791) (f := .regC (.update 1 1 3) 3) (by decide))
  have s2712 : _ ∧ (Form.narrowC (.nextState 1 1 3) 3).Holds x w l (Run.r2694_v2712 V) :=
    Fx.narrow (M := .nextState 1 1 3) (r := 3) s2711.2
  have s2713 : _ ∧ (Form.rowPair (.nextState 1 1 3) 1).Holds x w l (Run.r2694_v2713 V) :=
    Fx.pack (M := .nextState 1 1 3) (p := 1) s2710.2 s2712.2
  have hc : Run.r2694_cond V := by
    unfold Run.r2694_cond
    repeat' apply And.intro
    any_goals exact True.intro
    exacts [s2694.1, s2695.1, s2696.1, s2697.1, s2698.1, s2699.1, s2700.1, s2701.1, s2702.1,
      s2703.1, s2704.1, s2705.1, s2706.1, s2707.1, s2708.1, s2709.1, s2710.1, s2711.1, s2712.1,
      s2713.1]
  refine ⟨hc, ?_⟩
  exact
    Table.Outs.cons rfl s2698.2 <|
    Table.Outs.cons rfl s2703.2 <|
    Table.Outs.cons rfl s2708.2 <|
    Table.Outs.cons rfl s2713.2 <|
    Table.Outs.cons rfl s2711.2 <|
    Table.Outs.cons rfl s2709.2 <|
    Table.Outs.cons rfl s2706.2 <|
    Table.Outs.cons rfl s2704.2 <|
    Table.Outs.cons rfl s2701.2 <|
    Table.Outs.cons rfl s2699.2 <|
    Table.Outs.cons rfl s2696.2 <|
    Table.Outs.cons rfl s2694.2 <|
    Table.Outs.nil

/-- The data registers before run `r2723`: those live at instruction 2722 and the ones its event
writes. -/
@[expose]
def M2723 : Table :=
  [(1628, .regB (.correction 0 0) 0), (1629, .regB (.correction 0 0) 1),
   (1634, .regB (.correction 0 1) 0), (1635, .regB (.correction 0 1) 1),
   (1652, .regB (.correction 1 0) 0), (1653, .regB (.correction 1 0) 1),
   (1658, .regB (.correction 1 1) 0), (1659, .regB (.correction 1 1) 1),
   (1802, .regC (.update 0 0 4) 0), (1803, .regC (.update 0 0 4) 1),
   (1804, .regC (.update 0 0 4) 2), (1805, .regC (.update 0 0 4) 3),
   (1810, .regC (.update 0 1 4) 0), (1811, .regC (.update 0 1 4) 1),
   (1812, .regC (.update 0 1 4) 2), (1813, .regC (.update 0 1 4) 3),
   (1814, .regC (.update 1 0 4) 0), (1815, .regC (.update 1 0 4) 1),
   (1816, .regC (.update 1 0 4) 2), (1817, .regC (.update 1 0 4) 3),
   (1818, .regC (.update 1 1 4) 0), (1819, .regC (.update 1 1 4) 1),
   (1820, .regC (.update 1 1 4) 2), (1821, .regC (.update 1 1 4) 3), (1836, .regA (.keyBlockT 5) 0),
   (1837, .regA (.keyBlockT 5) 1), (1838, .regA (.keyBlockT 5) 2), (1839, .regA (.keyBlockT 5) 3),
   (2023, .decay 4 0), (2024, .decay 4 1), (2025, .decay 5 0), (2026, .decay 5 1),
   (2118, .carry 5 1 1 3), (2119, .carry 5 1 1 2), (2120, .carry 5 1 1 1), (2121, .carry 5 1 1 0),
   (2122, .carry 5 1 0 3), (2123, .carry 5 1 0 2), (2124, .carry 5 1 0 1), (2125, .carry 5 1 0 0),
   (2126, .carry 5 0 1 3), (2127, .carry 5 0 1 2), (2128, .carry 5 0 1 1), (2129, .carry 5 0 1 0),
   (2130, .carry 5 0 0 3), (2131, .carry 5 0 0 2), (2132, .carry 5 0 0 1), (2133, .carry 5 0 0 0),
   (2134, .carry 4 1 1 3), (2135, .carry 4 1 1 2), (2136, .carry 4 1 1 1), (2137, .carry 4 1 1 0),
   (2138, .carry 4 1 0 3), (2139, .carry 4 1 0 2), (2140, .carry 4 1 0 1), (2141, .carry 4 1 0 0),
   (2142, .carry 4 0 1 3), (2143, .carry 4 0 1 2), (2144, .carry 4 0 1 1), (2145, .carry 4 0 1 0),
   (2146, .carry 4 0 0 3), (2147, .carry 4 0 0 2), (2148, .carry 4 0 0 1), (2149, .carry 4 0 0 0),
   (2150, .regC (.nextState 1 1 3) 3), (2151, .regC (.nextState 1 1 3) 2),
   (2152, .regC (.nextState 1 1 3) 1), (2153, .regC (.nextState 1 1 3) 0),
   (2154, .regC (.nextState 1 0 3) 3), (2155, .regC (.nextState 1 0 3) 2),
   (2156, .regC (.nextState 1 0 3) 1), (2157, .regC (.nextState 1 0 3) 0),
   (2158, .regC (.nextState 0 1 3) 3), (2159, .regC (.nextState 0 1 3) 2),
   (2160, .regC (.nextState 0 1 3) 1), (2161, .regC (.nextState 0 1 3) 0),
   (2162, .regC (.nextState 0 0 3) 3), (2163, .regC (.nextState 0 0 3) 2),
   (2164, .regC (.nextState 0 0 3) 1), (2165, .regC (.nextState 0 0 3) 0),
   (2166, .regC (.nextState 1 1 2) 3), (2167, .regC (.nextState 1 1 2) 2),
   (2168, .regC (.nextState 1 1 2) 1), (2169, .regC (.nextState 1 1 2) 0),
   (2170, .regC (.nextState 1 0 2) 3), (2171, .regC (.nextState 1 0 2) 2),
   (2172, .regC (.nextState 1 0 2) 1), (2173, .regC (.nextState 1 0 2) 0),
   (2174, .regC (.nextState 0 1 2) 3), (2175, .regC (.nextState 0 1 2) 2),
   (2176, .regC (.nextState 0 1 2) 1), (2177, .regC (.nextState 0 1 2) 0),
   (2178, .regC (.nextState 0 0 2) 3), (2179, .regC (.nextState 0 0 2) 2),
   (2180, .regC (.nextState 0 0 2) 1), (2181, .regC (.nextState 0 0 2) 0),
   (2182, .regC (.nextState 1 1 1) 3), (2183, .regC (.nextState 1 1 1) 2),
   (2184, .regC (.nextState 1 1 1) 1), (2185, .regC (.nextState 1 1 1) 0),
   (2186, .regC (.nextState 1 0 1) 3), (2187, .regC (.nextState 1 0 1) 2),
   (2188, .regC (.nextState 1 0 1) 1), (2189, .regC (.nextState 1 0 1) 0),
   (2190, .regC (.nextState 0 1 1) 3), (2191, .regC (.nextState 0 1 1) 2),
   (2192, .regC (.nextState 0 1 1) 1), (2193, .regC (.nextState 0 1 1) 0),
   (2194, .regC (.nextState 0 0 1) 3), (2195, .regC (.nextState 0 0 1) 2),
   (2196, .regC (.nextState 0 0 1) 1), (2197, .regC (.nextState 0 0 1) 0),
   (2198, .regC (.nextState 1 1 0) 3), (2199, .regC (.nextState 1 1 0) 2),
   (2200, .regC (.nextState 1 1 0) 1), (2201, .regC (.nextState 1 1 0) 0),
   (2202, .regC (.nextState 1 0 0) 3), (2203, .regC (.nextState 1 0 0) 2),
   (2204, .regC (.nextState 1 0 0) 1), (2205, .regC (.nextState 1 0 0) 0),
   (2206, .regC (.nextState 0 1 0) 3), (2207, .regC (.nextState 0 1 0) 2),
   (2208, .regC (.nextState 0 1 0) 1), (2209, .regC (.nextState 0 1 0) 0),
   (2210, .regC (.nextState 0 0 0) 3), (2211, .regC (.nextState 0 0 0) 2),
   (2212, .regC (.nextState 0 0 0) 1), (2213, .regC (.nextState 0 0 0) 0), (2214, .carry 6 0 0 0),
   (2215, .carry 6 0 0 1), (2216, .carry 6 0 0 2), (2217, .carry 6 0 0 3), (2218, .carry 6 0 1 0),
   (2219, .carry 6 0 1 1), (2220, .carry 6 0 1 2), (2221, .carry 6 0 1 3), (2222, .carry 6 1 0 0),
   (2223, .carry 6 1 0 1), (2224, .carry 6 1 0 2), (2225, .carry 6 1 0 3), (2226, .carry 6 1 1 0),
   (2227, .carry 6 1 1 1), (2228, .carry 6 1 1 2), (2229, .carry 6 1 1 3), (2230, .carry 7 0 0 0),
   (2231, .carry 7 0 0 1), (2232, .carry 7 0 0 2), (2233, .carry 7 0 0 3), (2234, .carry 7 0 1 0),
   (2235, .carry 7 0 1 1), (2236, .carry 7 0 1 2), (2237, .carry 7 0 1 3), (2238, .carry 7 1 0 0),
   (2239, .carry 7 1 0 1), (2240, .carry 7 1 0 2), (2241, .carry 7 1 0 3), (2242, .carry 7 1 1 0),
   (2243, .carry 7 1 1 1), (2244, .carry 7 1 1 2), (2245, .carry 7 1 1 3)]

/-- The registers that run `r2723` reads, with their forms before it. -/
@[expose]
def I2723 : Table :=
  [(1802, .regC (.update 0 0 4) 0), (1803, .regC (.update 0 0 4) 1),
   (1804, .regC (.update 0 0 4) 2), (1805, .regC (.update 0 0 4) 3),
   (1810, .regC (.update 0 1 4) 0), (1811, .regC (.update 0 1 4) 1),
   (1812, .regC (.update 0 1 4) 2), (1813, .regC (.update 0 1 4) 3), (2023, .decay 4 0),
   (2024, .decay 4 1), (2142, .carry 4 0 1 3), (2143, .carry 4 0 1 2), (2144, .carry 4 0 1 1),
   (2145, .carry 4 0 1 0), (2146, .carry 4 0 0 3), (2147, .carry 4 0 0 2), (2148, .carry 4 0 0 1),
   (2149, .carry 4 0 0 0)]

/-- The registers that run `r2723` leaves, with their forms. -/
@[expose]
def O2723 : Table :=
  [(1823, .rowPair (.nextState 0 0 4) 0), (1824, .rowPair (.nextState 0 0 4) 1),
   (1825, .rowPair (.nextState 0 1 4) 0), (1826, .rowPair (.nextState 0 1 4) 1),
   (2142, .regC (.nextState 0 1 4) 3), (2143, .regC (.nextState 0 1 4) 2),
   (2144, .regC (.nextState 0 1 4) 1), (2145, .regC (.nextState 0 1 4) 0),
   (2146, .regC (.nextState 0 0 4) 3), (2147, .regC (.nextState 0 0 4) 2),
   (2148, .regC (.nextState 0 0 4) 1), (2149, .regC (.nextState 0 0 4) 0)]

/-- **Run `r2723`** (20 instructions from 2723): on inputs that hold their forms no instruction
faults, and the registers it leaves hold theirs. -/
theorem r2723_spec {x : Inputs} {w l : ℕ} (hl : l < 32) {V : ℕ → Value}
    (h : Table.Holds I2723 x w l V) :
    Run.r2723_cond V ∧ Table.Outs x w l (Run.r2723_facts2 V) O2723 := by
  have s2723 : _ ∧ (Form.regC (.nextState 0 0 4) 0).Holds x w l (Run.r2723_v2723 V) :=
    Fx.fma (m := 4) (bi := 0) (q := 0) (r := 0) (e := 0) rfl
      (h.get (r := 2149) (f := .carry 4 0 0 0) (by decide))
      (h.get (r := 2023) (f := .decay 4 0) (by decide))
      (h.get (r := 1802) (f := .regC (.update 0 0 4) 0) (by decide))
  have s2724 : _ ∧ (Form.narrowC (.nextState 0 0 4) 0).Holds x w l (Run.r2723_v2724 V) :=
    Fx.narrow (M := .nextState 0 0 4) (r := 0) s2723.2
  have s2725 : _ ∧ (Form.regC (.nextState 0 0 4) 1).Holds x w l (Run.r2723_v2725 V) :=
    Fx.fma (m := 4) (bi := 0) (q := 0) (r := 1) (e := 0) rfl
      (h.get (r := 2148) (f := .carry 4 0 0 1) (by decide))
      (h.get (r := 2023) (f := .decay 4 0) (by decide))
      (h.get (r := 1803) (f := .regC (.update 0 0 4) 1) (by decide))
  have s2726 : _ ∧ (Form.narrowC (.nextState 0 0 4) 1).Holds x w l (Run.r2723_v2726 V) :=
    Fx.narrow (M := .nextState 0 0 4) (r := 1) s2725.2
  have s2727 : _ ∧ (Form.rowPair (.nextState 0 0 4) 0).Holds x w l (Run.r2723_v2727 V) :=
    Fx.pack (M := .nextState 0 0 4) (p := 0) s2724.2 s2726.2
  have s2728 : _ ∧ (Form.regC (.nextState 0 0 4) 2).Holds x w l (Run.r2723_v2728 V) :=
    Fx.fma (m := 4) (bi := 0) (q := 0) (r := 2) (e := 1) rfl
      (h.get (r := 2147) (f := .carry 4 0 0 2) (by decide))
      (h.get (r := 2024) (f := .decay 4 1) (by decide))
      (h.get (r := 1804) (f := .regC (.update 0 0 4) 2) (by decide))
  have s2729 : _ ∧ (Form.narrowC (.nextState 0 0 4) 2).Holds x w l (Run.r2723_v2729 V) :=
    Fx.narrow (M := .nextState 0 0 4) (r := 2) s2728.2
  have s2730 : _ ∧ (Form.regC (.nextState 0 0 4) 3).Holds x w l (Run.r2723_v2730 V) :=
    Fx.fma (m := 4) (bi := 0) (q := 0) (r := 3) (e := 1) rfl
      (h.get (r := 2146) (f := .carry 4 0 0 3) (by decide))
      (h.get (r := 2024) (f := .decay 4 1) (by decide))
      (h.get (r := 1805) (f := .regC (.update 0 0 4) 3) (by decide))
  have s2731 : _ ∧ (Form.narrowC (.nextState 0 0 4) 3).Holds x w l (Run.r2723_v2731 V) :=
    Fx.narrow (M := .nextState 0 0 4) (r := 3) s2730.2
  have s2732 : _ ∧ (Form.rowPair (.nextState 0 0 4) 1).Holds x w l (Run.r2723_v2732 V) :=
    Fx.pack (M := .nextState 0 0 4) (p := 1) s2729.2 s2731.2
  have s2733 : _ ∧ (Form.regC (.nextState 0 1 4) 0).Holds x w l (Run.r2723_v2733 V) :=
    Fx.fma (m := 4) (bi := 0) (q := 1) (r := 0) (e := 0) rfl
      (h.get (r := 2145) (f := .carry 4 0 1 0) (by decide))
      (h.get (r := 2023) (f := .decay 4 0) (by decide))
      (h.get (r := 1810) (f := .regC (.update 0 1 4) 0) (by decide))
  have s2734 : _ ∧ (Form.narrowC (.nextState 0 1 4) 0).Holds x w l (Run.r2723_v2734 V) :=
    Fx.narrow (M := .nextState 0 1 4) (r := 0) s2733.2
  have s2735 : _ ∧ (Form.regC (.nextState 0 1 4) 1).Holds x w l (Run.r2723_v2735 V) :=
    Fx.fma (m := 4) (bi := 0) (q := 1) (r := 1) (e := 0) rfl
      (h.get (r := 2144) (f := .carry 4 0 1 1) (by decide))
      (h.get (r := 2023) (f := .decay 4 0) (by decide))
      (h.get (r := 1811) (f := .regC (.update 0 1 4) 1) (by decide))
  have s2736 : _ ∧ (Form.narrowC (.nextState 0 1 4) 1).Holds x w l (Run.r2723_v2736 V) :=
    Fx.narrow (M := .nextState 0 1 4) (r := 1) s2735.2
  have s2737 : _ ∧ (Form.rowPair (.nextState 0 1 4) 0).Holds x w l (Run.r2723_v2737 V) :=
    Fx.pack (M := .nextState 0 1 4) (p := 0) s2734.2 s2736.2
  have s2738 : _ ∧ (Form.regC (.nextState 0 1 4) 2).Holds x w l (Run.r2723_v2738 V) :=
    Fx.fma (m := 4) (bi := 0) (q := 1) (r := 2) (e := 1) rfl
      (h.get (r := 2143) (f := .carry 4 0 1 2) (by decide))
      (h.get (r := 2024) (f := .decay 4 1) (by decide))
      (h.get (r := 1812) (f := .regC (.update 0 1 4) 2) (by decide))
  have s2739 : _ ∧ (Form.narrowC (.nextState 0 1 4) 2).Holds x w l (Run.r2723_v2739 V) :=
    Fx.narrow (M := .nextState 0 1 4) (r := 2) s2738.2
  have s2740 : _ ∧ (Form.regC (.nextState 0 1 4) 3).Holds x w l (Run.r2723_v2740 V) :=
    Fx.fma (m := 4) (bi := 0) (q := 1) (r := 3) (e := 1) rfl
      (h.get (r := 2142) (f := .carry 4 0 1 3) (by decide))
      (h.get (r := 2024) (f := .decay 4 1) (by decide))
      (h.get (r := 1813) (f := .regC (.update 0 1 4) 3) (by decide))
  have s2741 : _ ∧ (Form.narrowC (.nextState 0 1 4) 3).Holds x w l (Run.r2723_v2741 V) :=
    Fx.narrow (M := .nextState 0 1 4) (r := 3) s2740.2
  have s2742 : _ ∧ (Form.rowPair (.nextState 0 1 4) 1).Holds x w l (Run.r2723_v2742 V) :=
    Fx.pack (M := .nextState 0 1 4) (p := 1) s2739.2 s2741.2
  have hc : Run.r2723_cond V := by
    unfold Run.r2723_cond
    repeat' apply And.intro
    any_goals exact True.intro
    exacts [s2723.1, s2724.1, s2725.1, s2726.1, s2727.1, s2728.1, s2729.1, s2730.1, s2731.1,
      s2732.1, s2733.1, s2734.1, s2735.1, s2736.1, s2737.1, s2738.1, s2739.1, s2740.1, s2741.1,
      s2742.1]
  refine ⟨hc, ?_⟩
  exact
    Table.Outs.cons rfl s2727.2 <|
    Table.Outs.cons rfl s2732.2 <|
    Table.Outs.cons rfl s2737.2 <|
    Table.Outs.cons rfl s2742.2 <|
    Table.Outs.cons rfl s2740.2 <|
    Table.Outs.cons rfl s2738.2 <|
    Table.Outs.cons rfl s2735.2 <|
    Table.Outs.cons rfl s2733.2 <|
    Table.Outs.cons rfl s2730.2 <|
    Table.Outs.cons rfl s2728.2 <|
    Table.Outs.cons rfl s2725.2 <|
    Table.Outs.cons rfl s2723.2 <|
    Table.Outs.nil

/-- The data registers before run `r2744`: those live at instruction 2743 and the ones its event
writes. -/
@[expose]
def M2744 : Table :=
  [(1628, .regB (.correction 0 0) 0), (1629, .regB (.correction 0 0) 1),
   (1634, .regB (.correction 0 1) 0), (1635, .regB (.correction 0 1) 1),
   (1652, .regB (.correction 1 0) 0), (1653, .regB (.correction 1 0) 1),
   (1658, .regB (.correction 1 1) 0), (1659, .regB (.correction 1 1) 1),
   (1814, .regC (.update 1 0 4) 0), (1815, .regC (.update 1 0 4) 1),
   (1816, .regC (.update 1 0 4) 2), (1817, .regC (.update 1 0 4) 3),
   (1818, .regC (.update 1 1 4) 0), (1819, .regC (.update 1 1 4) 1),
   (1820, .regC (.update 1 1 4) 2), (1821, .regC (.update 1 1 4) 3),
   (1823, .rowPair (.nextState 0 0 4) 0), (1824, .rowPair (.nextState 0 0 4) 1),
   (1825, .rowPair (.nextState 0 1 4) 0), (1826, .rowPair (.nextState 0 1 4) 1),
   (1836, .regA (.keyBlockT 5) 0), (1837, .regA (.keyBlockT 5) 1), (1838, .regA (.keyBlockT 5) 2),
   (1839, .regA (.keyBlockT 5) 3), (2023, .decay 4 0), (2024, .decay 4 1), (2025, .decay 5 0),
   (2026, .decay 5 1), (2118, .carry 5 1 1 3), (2119, .carry 5 1 1 2), (2120, .carry 5 1 1 1),
   (2121, .carry 5 1 1 0), (2122, .carry 5 1 0 3), (2123, .carry 5 1 0 2), (2124, .carry 5 1 0 1),
   (2125, .carry 5 1 0 0), (2126, .carry 5 0 1 3), (2127, .carry 5 0 1 2), (2128, .carry 5 0 1 1),
   (2129, .carry 5 0 1 0), (2130, .carry 5 0 0 3), (2131, .carry 5 0 0 2), (2132, .carry 5 0 0 1),
   (2133, .carry 5 0 0 0), (2134, .carry 4 1 1 3), (2135, .carry 4 1 1 2), (2136, .carry 4 1 1 1),
   (2137, .carry 4 1 1 0), (2138, .carry 4 1 0 3), (2139, .carry 4 1 0 2), (2140, .carry 4 1 0 1),
   (2141, .carry 4 1 0 0), (2142, .regC (.nextState 0 1 4) 3), (2143, .regC (.nextState 0 1 4) 2),
   (2144, .regC (.nextState 0 1 4) 1), (2145, .regC (.nextState 0 1 4) 0),
   (2146, .regC (.nextState 0 0 4) 3), (2147, .regC (.nextState 0 0 4) 2),
   (2148, .regC (.nextState 0 0 4) 1), (2149, .regC (.nextState 0 0 4) 0),
   (2150, .regC (.nextState 1 1 3) 3), (2151, .regC (.nextState 1 1 3) 2),
   (2152, .regC (.nextState 1 1 3) 1), (2153, .regC (.nextState 1 1 3) 0),
   (2154, .regC (.nextState 1 0 3) 3), (2155, .regC (.nextState 1 0 3) 2),
   (2156, .regC (.nextState 1 0 3) 1), (2157, .regC (.nextState 1 0 3) 0),
   (2158, .regC (.nextState 0 1 3) 3), (2159, .regC (.nextState 0 1 3) 2),
   (2160, .regC (.nextState 0 1 3) 1), (2161, .regC (.nextState 0 1 3) 0),
   (2162, .regC (.nextState 0 0 3) 3), (2163, .regC (.nextState 0 0 3) 2),
   (2164, .regC (.nextState 0 0 3) 1), (2165, .regC (.nextState 0 0 3) 0),
   (2166, .regC (.nextState 1 1 2) 3), (2167, .regC (.nextState 1 1 2) 2),
   (2168, .regC (.nextState 1 1 2) 1), (2169, .regC (.nextState 1 1 2) 0),
   (2170, .regC (.nextState 1 0 2) 3), (2171, .regC (.nextState 1 0 2) 2),
   (2172, .regC (.nextState 1 0 2) 1), (2173, .regC (.nextState 1 0 2) 0),
   (2174, .regC (.nextState 0 1 2) 3), (2175, .regC (.nextState 0 1 2) 2),
   (2176, .regC (.nextState 0 1 2) 1), (2177, .regC (.nextState 0 1 2) 0),
   (2178, .regC (.nextState 0 0 2) 3), (2179, .regC (.nextState 0 0 2) 2),
   (2180, .regC (.nextState 0 0 2) 1), (2181, .regC (.nextState 0 0 2) 0),
   (2182, .regC (.nextState 1 1 1) 3), (2183, .regC (.nextState 1 1 1) 2),
   (2184, .regC (.nextState 1 1 1) 1), (2185, .regC (.nextState 1 1 1) 0),
   (2186, .regC (.nextState 1 0 1) 3), (2187, .regC (.nextState 1 0 1) 2),
   (2188, .regC (.nextState 1 0 1) 1), (2189, .regC (.nextState 1 0 1) 0),
   (2190, .regC (.nextState 0 1 1) 3), (2191, .regC (.nextState 0 1 1) 2),
   (2192, .regC (.nextState 0 1 1) 1), (2193, .regC (.nextState 0 1 1) 0),
   (2194, .regC (.nextState 0 0 1) 3), (2195, .regC (.nextState 0 0 1) 2),
   (2196, .regC (.nextState 0 0 1) 1), (2197, .regC (.nextState 0 0 1) 0),
   (2198, .regC (.nextState 1 1 0) 3), (2199, .regC (.nextState 1 1 0) 2),
   (2200, .regC (.nextState 1 1 0) 1), (2201, .regC (.nextState 1 1 0) 0),
   (2202, .regC (.nextState 1 0 0) 3), (2203, .regC (.nextState 1 0 0) 2),
   (2204, .regC (.nextState 1 0 0) 1), (2205, .regC (.nextState 1 0 0) 0),
   (2206, .regC (.nextState 0 1 0) 3), (2207, .regC (.nextState 0 1 0) 2),
   (2208, .regC (.nextState 0 1 0) 1), (2209, .regC (.nextState 0 1 0) 0),
   (2210, .regC (.nextState 0 0 0) 3), (2211, .regC (.nextState 0 0 0) 2),
   (2212, .regC (.nextState 0 0 0) 1), (2213, .regC (.nextState 0 0 0) 0), (2214, .carry 6 0 0 0),
   (2215, .carry 6 0 0 1), (2216, .carry 6 0 0 2), (2217, .carry 6 0 0 3), (2218, .carry 6 0 1 0),
   (2219, .carry 6 0 1 1), (2220, .carry 6 0 1 2), (2221, .carry 6 0 1 3), (2222, .carry 6 1 0 0),
   (2223, .carry 6 1 0 1), (2224, .carry 6 1 0 2), (2225, .carry 6 1 0 3), (2226, .carry 6 1 1 0),
   (2227, .carry 6 1 1 1), (2228, .carry 6 1 1 2), (2229, .carry 6 1 1 3), (2230, .carry 7 0 0 0),
   (2231, .carry 7 0 0 1), (2232, .carry 7 0 0 2), (2233, .carry 7 0 0 3), (2234, .carry 7 0 1 0),
   (2235, .carry 7 0 1 1), (2236, .carry 7 0 1 2), (2237, .carry 7 0 1 3), (2238, .carry 7 1 0 0),
   (2239, .carry 7 1 0 1), (2240, .carry 7 1 0 2), (2241, .carry 7 1 0 3), (2242, .carry 7 1 1 0),
   (2243, .carry 7 1 1 1), (2244, .carry 7 1 1 2), (2245, .carry 7 1 1 3)]

/-- The registers that run `r2744` reads, with their forms before it. -/
@[expose]
def I2744 : Table :=
  [(1814, .regC (.update 1 0 4) 0), (1815, .regC (.update 1 0 4) 1),
   (1816, .regC (.update 1 0 4) 2), (1817, .regC (.update 1 0 4) 3),
   (1818, .regC (.update 1 1 4) 0), (1819, .regC (.update 1 1 4) 1),
   (1820, .regC (.update 1 1 4) 2), (1821, .regC (.update 1 1 4) 3), (2023, .decay 4 0),
   (2024, .decay 4 1), (2134, .carry 4 1 1 3), (2135, .carry 4 1 1 2), (2136, .carry 4 1 1 1),
   (2137, .carry 4 1 1 0), (2138, .carry 4 1 0 3), (2139, .carry 4 1 0 2), (2140, .carry 4 1 0 1),
   (2141, .carry 4 1 0 0)]

/-- The registers that run `r2744` leaves, with their forms. -/
@[expose]
def O2744 : Table :=
  [(1828, .rowPair (.nextState 1 0 4) 0), (1829, .rowPair (.nextState 1 0 4) 1),
   (1830, .rowPair (.nextState 1 1 4) 0), (1831, .rowPair (.nextState 1 1 4) 1),
   (2134, .regC (.nextState 1 1 4) 3), (2135, .regC (.nextState 1 1 4) 2),
   (2136, .regC (.nextState 1 1 4) 1), (2137, .regC (.nextState 1 1 4) 0),
   (2138, .regC (.nextState 1 0 4) 3), (2139, .regC (.nextState 1 0 4) 2),
   (2140, .regC (.nextState 1 0 4) 1), (2141, .regC (.nextState 1 0 4) 0)]

/-- **Run `r2744`** (20 instructions from 2744): on inputs that hold their forms no instruction
faults, and the registers it leaves hold theirs. -/
theorem r2744_spec {x : Inputs} {w l : ℕ} (hl : l < 32) {V : ℕ → Value}
    (h : Table.Holds I2744 x w l V) :
    Run.r2744_cond V ∧ Table.Outs x w l (Run.r2744_facts2 V) O2744 := by
  have s2744 : _ ∧ (Form.regC (.nextState 1 0 4) 0).Holds x w l (Run.r2744_v2744 V) :=
    Fx.fma (m := 4) (bi := 1) (q := 0) (r := 0) (e := 0) rfl
      (h.get (r := 2141) (f := .carry 4 1 0 0) (by decide))
      (h.get (r := 2023) (f := .decay 4 0) (by decide))
      (h.get (r := 1814) (f := .regC (.update 1 0 4) 0) (by decide))
  have s2745 : _ ∧ (Form.narrowC (.nextState 1 0 4) 0).Holds x w l (Run.r2744_v2745 V) :=
    Fx.narrow (M := .nextState 1 0 4) (r := 0) s2744.2
  have s2746 : _ ∧ (Form.regC (.nextState 1 0 4) 1).Holds x w l (Run.r2744_v2746 V) :=
    Fx.fma (m := 4) (bi := 1) (q := 0) (r := 1) (e := 0) rfl
      (h.get (r := 2140) (f := .carry 4 1 0 1) (by decide))
      (h.get (r := 2023) (f := .decay 4 0) (by decide))
      (h.get (r := 1815) (f := .regC (.update 1 0 4) 1) (by decide))
  have s2747 : _ ∧ (Form.narrowC (.nextState 1 0 4) 1).Holds x w l (Run.r2744_v2747 V) :=
    Fx.narrow (M := .nextState 1 0 4) (r := 1) s2746.2
  have s2748 : _ ∧ (Form.rowPair (.nextState 1 0 4) 0).Holds x w l (Run.r2744_v2748 V) :=
    Fx.pack (M := .nextState 1 0 4) (p := 0) s2745.2 s2747.2
  have s2749 : _ ∧ (Form.regC (.nextState 1 0 4) 2).Holds x w l (Run.r2744_v2749 V) :=
    Fx.fma (m := 4) (bi := 1) (q := 0) (r := 2) (e := 1) rfl
      (h.get (r := 2139) (f := .carry 4 1 0 2) (by decide))
      (h.get (r := 2024) (f := .decay 4 1) (by decide))
      (h.get (r := 1816) (f := .regC (.update 1 0 4) 2) (by decide))
  have s2750 : _ ∧ (Form.narrowC (.nextState 1 0 4) 2).Holds x w l (Run.r2744_v2750 V) :=
    Fx.narrow (M := .nextState 1 0 4) (r := 2) s2749.2
  have s2751 : _ ∧ (Form.regC (.nextState 1 0 4) 3).Holds x w l (Run.r2744_v2751 V) :=
    Fx.fma (m := 4) (bi := 1) (q := 0) (r := 3) (e := 1) rfl
      (h.get (r := 2138) (f := .carry 4 1 0 3) (by decide))
      (h.get (r := 2024) (f := .decay 4 1) (by decide))
      (h.get (r := 1817) (f := .regC (.update 1 0 4) 3) (by decide))
  have s2752 : _ ∧ (Form.narrowC (.nextState 1 0 4) 3).Holds x w l (Run.r2744_v2752 V) :=
    Fx.narrow (M := .nextState 1 0 4) (r := 3) s2751.2
  have s2753 : _ ∧ (Form.rowPair (.nextState 1 0 4) 1).Holds x w l (Run.r2744_v2753 V) :=
    Fx.pack (M := .nextState 1 0 4) (p := 1) s2750.2 s2752.2
  have s2754 : _ ∧ (Form.regC (.nextState 1 1 4) 0).Holds x w l (Run.r2744_v2754 V) :=
    Fx.fma (m := 4) (bi := 1) (q := 1) (r := 0) (e := 0) rfl
      (h.get (r := 2137) (f := .carry 4 1 1 0) (by decide))
      (h.get (r := 2023) (f := .decay 4 0) (by decide))
      (h.get (r := 1818) (f := .regC (.update 1 1 4) 0) (by decide))
  have s2755 : _ ∧ (Form.narrowC (.nextState 1 1 4) 0).Holds x w l (Run.r2744_v2755 V) :=
    Fx.narrow (M := .nextState 1 1 4) (r := 0) s2754.2
  have s2756 : _ ∧ (Form.regC (.nextState 1 1 4) 1).Holds x w l (Run.r2744_v2756 V) :=
    Fx.fma (m := 4) (bi := 1) (q := 1) (r := 1) (e := 0) rfl
      (h.get (r := 2136) (f := .carry 4 1 1 1) (by decide))
      (h.get (r := 2023) (f := .decay 4 0) (by decide))
      (h.get (r := 1819) (f := .regC (.update 1 1 4) 1) (by decide))
  have s2757 : _ ∧ (Form.narrowC (.nextState 1 1 4) 1).Holds x w l (Run.r2744_v2757 V) :=
    Fx.narrow (M := .nextState 1 1 4) (r := 1) s2756.2
  have s2758 : _ ∧ (Form.rowPair (.nextState 1 1 4) 0).Holds x w l (Run.r2744_v2758 V) :=
    Fx.pack (M := .nextState 1 1 4) (p := 0) s2755.2 s2757.2
  have s2759 : _ ∧ (Form.regC (.nextState 1 1 4) 2).Holds x w l (Run.r2744_v2759 V) :=
    Fx.fma (m := 4) (bi := 1) (q := 1) (r := 2) (e := 1) rfl
      (h.get (r := 2135) (f := .carry 4 1 1 2) (by decide))
      (h.get (r := 2024) (f := .decay 4 1) (by decide))
      (h.get (r := 1820) (f := .regC (.update 1 1 4) 2) (by decide))
  have s2760 : _ ∧ (Form.narrowC (.nextState 1 1 4) 2).Holds x w l (Run.r2744_v2760 V) :=
    Fx.narrow (M := .nextState 1 1 4) (r := 2) s2759.2
  have s2761 : _ ∧ (Form.regC (.nextState 1 1 4) 3).Holds x w l (Run.r2744_v2761 V) :=
    Fx.fma (m := 4) (bi := 1) (q := 1) (r := 3) (e := 1) rfl
      (h.get (r := 2134) (f := .carry 4 1 1 3) (by decide))
      (h.get (r := 2024) (f := .decay 4 1) (by decide))
      (h.get (r := 1821) (f := .regC (.update 1 1 4) 3) (by decide))
  have s2762 : _ ∧ (Form.narrowC (.nextState 1 1 4) 3).Holds x w l (Run.r2744_v2762 V) :=
    Fx.narrow (M := .nextState 1 1 4) (r := 3) s2761.2
  have s2763 : _ ∧ (Form.rowPair (.nextState 1 1 4) 1).Holds x w l (Run.r2744_v2763 V) :=
    Fx.pack (M := .nextState 1 1 4) (p := 1) s2760.2 s2762.2
  have hc : Run.r2744_cond V := by
    unfold Run.r2744_cond
    repeat' apply And.intro
    any_goals exact True.intro
    exacts [s2744.1, s2745.1, s2746.1, s2747.1, s2748.1, s2749.1, s2750.1, s2751.1, s2752.1,
      s2753.1, s2754.1, s2755.1, s2756.1, s2757.1, s2758.1, s2759.1, s2760.1, s2761.1, s2762.1,
      s2763.1]
  refine ⟨hc, ?_⟩
  exact
    Table.Outs.cons rfl s2748.2 <|
    Table.Outs.cons rfl s2753.2 <|
    Table.Outs.cons rfl s2758.2 <|
    Table.Outs.cons rfl s2763.2 <|
    Table.Outs.cons rfl s2761.2 <|
    Table.Outs.cons rfl s2759.2 <|
    Table.Outs.cons rfl s2756.2 <|
    Table.Outs.cons rfl s2754.2 <|
    Table.Outs.cons rfl s2751.2 <|
    Table.Outs.cons rfl s2749.2 <|
    Table.Outs.cons rfl s2746.2 <|
    Table.Outs.cons rfl s2744.2 <|
    Table.Outs.nil

/-- The data registers before run `r2773`: those live at instruction 2772 and the ones its event
writes. -/
@[expose]
def M2773 : Table :=
  [(1628, .regB (.correction 0 0) 0), (1629, .regB (.correction 0 0) 1),
   (1634, .regB (.correction 0 1) 0), (1635, .regB (.correction 0 1) 1),
   (1652, .regB (.correction 1 0) 0), (1653, .regB (.correction 1 0) 1),
   (1658, .regB (.correction 1 1) 0), (1659, .regB (.correction 1 1) 1),
   (1832, .regC (.update 0 0 5) 0), (1833, .regC (.update 0 0 5) 1),
   (1834, .regC (.update 0 0 5) 2), (1835, .regC (.update 0 0 5) 3),
   (1840, .regC (.update 0 1 5) 0), (1841, .regC (.update 0 1 5) 1),
   (1842, .regC (.update 0 1 5) 2), (1843, .regC (.update 0 1 5) 3),
   (1844, .regC (.update 1 0 5) 0), (1845, .regC (.update 1 0 5) 1),
   (1846, .regC (.update 1 0 5) 2), (1847, .regC (.update 1 0 5) 3),
   (1848, .regC (.update 1 1 5) 0), (1849, .regC (.update 1 1 5) 1),
   (1850, .regC (.update 1 1 5) 2), (1851, .regC (.update 1 1 5) 3), (1866, .regA (.keyBlockT 6) 0),
   (1867, .regA (.keyBlockT 6) 1), (1868, .regA (.keyBlockT 6) 2), (1869, .regA (.keyBlockT 6) 3),
   (2025, .decay 5 0), (2026, .decay 5 1), (2027, .decay 6 0), (2028, .decay 6 1),
   (2118, .carry 5 1 1 3), (2119, .carry 5 1 1 2), (2120, .carry 5 1 1 1), (2121, .carry 5 1 1 0),
   (2122, .carry 5 1 0 3), (2123, .carry 5 1 0 2), (2124, .carry 5 1 0 1), (2125, .carry 5 1 0 0),
   (2126, .carry 5 0 1 3), (2127, .carry 5 0 1 2), (2128, .carry 5 0 1 1), (2129, .carry 5 0 1 0),
   (2130, .carry 5 0 0 3), (2131, .carry 5 0 0 2), (2132, .carry 5 0 0 1), (2133, .carry 5 0 0 0),
   (2134, .regC (.nextState 1 1 4) 3), (2135, .regC (.nextState 1 1 4) 2),
   (2136, .regC (.nextState 1 1 4) 1), (2137, .regC (.nextState 1 1 4) 0),
   (2138, .regC (.nextState 1 0 4) 3), (2139, .regC (.nextState 1 0 4) 2),
   (2140, .regC (.nextState 1 0 4) 1), (2141, .regC (.nextState 1 0 4) 0),
   (2142, .regC (.nextState 0 1 4) 3), (2143, .regC (.nextState 0 1 4) 2),
   (2144, .regC (.nextState 0 1 4) 1), (2145, .regC (.nextState 0 1 4) 0),
   (2146, .regC (.nextState 0 0 4) 3), (2147, .regC (.nextState 0 0 4) 2),
   (2148, .regC (.nextState 0 0 4) 1), (2149, .regC (.nextState 0 0 4) 0),
   (2150, .regC (.nextState 1 1 3) 3), (2151, .regC (.nextState 1 1 3) 2),
   (2152, .regC (.nextState 1 1 3) 1), (2153, .regC (.nextState 1 1 3) 0),
   (2154, .regC (.nextState 1 0 3) 3), (2155, .regC (.nextState 1 0 3) 2),
   (2156, .regC (.nextState 1 0 3) 1), (2157, .regC (.nextState 1 0 3) 0),
   (2158, .regC (.nextState 0 1 3) 3), (2159, .regC (.nextState 0 1 3) 2),
   (2160, .regC (.nextState 0 1 3) 1), (2161, .regC (.nextState 0 1 3) 0),
   (2162, .regC (.nextState 0 0 3) 3), (2163, .regC (.nextState 0 0 3) 2),
   (2164, .regC (.nextState 0 0 3) 1), (2165, .regC (.nextState 0 0 3) 0),
   (2166, .regC (.nextState 1 1 2) 3), (2167, .regC (.nextState 1 1 2) 2),
   (2168, .regC (.nextState 1 1 2) 1), (2169, .regC (.nextState 1 1 2) 0),
   (2170, .regC (.nextState 1 0 2) 3), (2171, .regC (.nextState 1 0 2) 2),
   (2172, .regC (.nextState 1 0 2) 1), (2173, .regC (.nextState 1 0 2) 0),
   (2174, .regC (.nextState 0 1 2) 3), (2175, .regC (.nextState 0 1 2) 2),
   (2176, .regC (.nextState 0 1 2) 1), (2177, .regC (.nextState 0 1 2) 0),
   (2178, .regC (.nextState 0 0 2) 3), (2179, .regC (.nextState 0 0 2) 2),
   (2180, .regC (.nextState 0 0 2) 1), (2181, .regC (.nextState 0 0 2) 0),
   (2182, .regC (.nextState 1 1 1) 3), (2183, .regC (.nextState 1 1 1) 2),
   (2184, .regC (.nextState 1 1 1) 1), (2185, .regC (.nextState 1 1 1) 0),
   (2186, .regC (.nextState 1 0 1) 3), (2187, .regC (.nextState 1 0 1) 2),
   (2188, .regC (.nextState 1 0 1) 1), (2189, .regC (.nextState 1 0 1) 0),
   (2190, .regC (.nextState 0 1 1) 3), (2191, .regC (.nextState 0 1 1) 2),
   (2192, .regC (.nextState 0 1 1) 1), (2193, .regC (.nextState 0 1 1) 0),
   (2194, .regC (.nextState 0 0 1) 3), (2195, .regC (.nextState 0 0 1) 2),
   (2196, .regC (.nextState 0 0 1) 1), (2197, .regC (.nextState 0 0 1) 0),
   (2198, .regC (.nextState 1 1 0) 3), (2199, .regC (.nextState 1 1 0) 2),
   (2200, .regC (.nextState 1 1 0) 1), (2201, .regC (.nextState 1 1 0) 0),
   (2202, .regC (.nextState 1 0 0) 3), (2203, .regC (.nextState 1 0 0) 2),
   (2204, .regC (.nextState 1 0 0) 1), (2205, .regC (.nextState 1 0 0) 0),
   (2206, .regC (.nextState 0 1 0) 3), (2207, .regC (.nextState 0 1 0) 2),
   (2208, .regC (.nextState 0 1 0) 1), (2209, .regC (.nextState 0 1 0) 0),
   (2210, .regC (.nextState 0 0 0) 3), (2211, .regC (.nextState 0 0 0) 2),
   (2212, .regC (.nextState 0 0 0) 1), (2213, .regC (.nextState 0 0 0) 0), (2214, .carry 6 0 0 0),
   (2215, .carry 6 0 0 1), (2216, .carry 6 0 0 2), (2217, .carry 6 0 0 3), (2218, .carry 6 0 1 0),
   (2219, .carry 6 0 1 1), (2220, .carry 6 0 1 2), (2221, .carry 6 0 1 3), (2222, .carry 6 1 0 0),
   (2223, .carry 6 1 0 1), (2224, .carry 6 1 0 2), (2225, .carry 6 1 0 3), (2226, .carry 6 1 1 0),
   (2227, .carry 6 1 1 1), (2228, .carry 6 1 1 2), (2229, .carry 6 1 1 3), (2230, .carry 7 0 0 0),
   (2231, .carry 7 0 0 1), (2232, .carry 7 0 0 2), (2233, .carry 7 0 0 3), (2234, .carry 7 0 1 0),
   (2235, .carry 7 0 1 1), (2236, .carry 7 0 1 2), (2237, .carry 7 0 1 3), (2238, .carry 7 1 0 0),
   (2239, .carry 7 1 0 1), (2240, .carry 7 1 0 2), (2241, .carry 7 1 0 3), (2242, .carry 7 1 1 0),
   (2243, .carry 7 1 1 1), (2244, .carry 7 1 1 2), (2245, .carry 7 1 1 3)]

/-- The registers that run `r2773` reads, with their forms before it. -/
@[expose]
def I2773 : Table :=
  [(1832, .regC (.update 0 0 5) 0), (1833, .regC (.update 0 0 5) 1),
   (1834, .regC (.update 0 0 5) 2), (1835, .regC (.update 0 0 5) 3),
   (1840, .regC (.update 0 1 5) 0), (1841, .regC (.update 0 1 5) 1),
   (1842, .regC (.update 0 1 5) 2), (1843, .regC (.update 0 1 5) 3), (2025, .decay 5 0),
   (2026, .decay 5 1), (2126, .carry 5 0 1 3), (2127, .carry 5 0 1 2), (2128, .carry 5 0 1 1),
   (2129, .carry 5 0 1 0), (2130, .carry 5 0 0 3), (2131, .carry 5 0 0 2), (2132, .carry 5 0 0 1),
   (2133, .carry 5 0 0 0)]

/-- The registers that run `r2773` leaves, with their forms. -/
@[expose]
def O2773 : Table :=
  [(1853, .rowPair (.nextState 0 0 5) 0), (1854, .rowPair (.nextState 0 0 5) 1),
   (1855, .rowPair (.nextState 0 1 5) 0), (1856, .rowPair (.nextState 0 1 5) 1),
   (2126, .regC (.nextState 0 1 5) 3), (2127, .regC (.nextState 0 1 5) 2),
   (2128, .regC (.nextState 0 1 5) 1), (2129, .regC (.nextState 0 1 5) 0),
   (2130, .regC (.nextState 0 0 5) 3), (2131, .regC (.nextState 0 0 5) 2),
   (2132, .regC (.nextState 0 0 5) 1), (2133, .regC (.nextState 0 0 5) 0)]

/-- **Run `r2773`** (20 instructions from 2773): on inputs that hold their forms no instruction
faults, and the registers it leaves hold theirs. -/
theorem r2773_spec {x : Inputs} {w l : ℕ} (hl : l < 32) {V : ℕ → Value}
    (h : Table.Holds I2773 x w l V) :
    Run.r2773_cond V ∧ Table.Outs x w l (Run.r2773_facts2 V) O2773 := by
  have s2773 : _ ∧ (Form.regC (.nextState 0 0 5) 0).Holds x w l (Run.r2773_v2773 V) :=
    Fx.fma (m := 5) (bi := 0) (q := 0) (r := 0) (e := 0) rfl
      (h.get (r := 2133) (f := .carry 5 0 0 0) (by decide))
      (h.get (r := 2025) (f := .decay 5 0) (by decide))
      (h.get (r := 1832) (f := .regC (.update 0 0 5) 0) (by decide))
  have s2774 : _ ∧ (Form.narrowC (.nextState 0 0 5) 0).Holds x w l (Run.r2773_v2774 V) :=
    Fx.narrow (M := .nextState 0 0 5) (r := 0) s2773.2
  have s2775 : _ ∧ (Form.regC (.nextState 0 0 5) 1).Holds x w l (Run.r2773_v2775 V) :=
    Fx.fma (m := 5) (bi := 0) (q := 0) (r := 1) (e := 0) rfl
      (h.get (r := 2132) (f := .carry 5 0 0 1) (by decide))
      (h.get (r := 2025) (f := .decay 5 0) (by decide))
      (h.get (r := 1833) (f := .regC (.update 0 0 5) 1) (by decide))
  have s2776 : _ ∧ (Form.narrowC (.nextState 0 0 5) 1).Holds x w l (Run.r2773_v2776 V) :=
    Fx.narrow (M := .nextState 0 0 5) (r := 1) s2775.2
  have s2777 : _ ∧ (Form.rowPair (.nextState 0 0 5) 0).Holds x w l (Run.r2773_v2777 V) :=
    Fx.pack (M := .nextState 0 0 5) (p := 0) s2774.2 s2776.2
  have s2778 : _ ∧ (Form.regC (.nextState 0 0 5) 2).Holds x w l (Run.r2773_v2778 V) :=
    Fx.fma (m := 5) (bi := 0) (q := 0) (r := 2) (e := 1) rfl
      (h.get (r := 2131) (f := .carry 5 0 0 2) (by decide))
      (h.get (r := 2026) (f := .decay 5 1) (by decide))
      (h.get (r := 1834) (f := .regC (.update 0 0 5) 2) (by decide))
  have s2779 : _ ∧ (Form.narrowC (.nextState 0 0 5) 2).Holds x w l (Run.r2773_v2779 V) :=
    Fx.narrow (M := .nextState 0 0 5) (r := 2) s2778.2
  have s2780 : _ ∧ (Form.regC (.nextState 0 0 5) 3).Holds x w l (Run.r2773_v2780 V) :=
    Fx.fma (m := 5) (bi := 0) (q := 0) (r := 3) (e := 1) rfl
      (h.get (r := 2130) (f := .carry 5 0 0 3) (by decide))
      (h.get (r := 2026) (f := .decay 5 1) (by decide))
      (h.get (r := 1835) (f := .regC (.update 0 0 5) 3) (by decide))
  have s2781 : _ ∧ (Form.narrowC (.nextState 0 0 5) 3).Holds x w l (Run.r2773_v2781 V) :=
    Fx.narrow (M := .nextState 0 0 5) (r := 3) s2780.2
  have s2782 : _ ∧ (Form.rowPair (.nextState 0 0 5) 1).Holds x w l (Run.r2773_v2782 V) :=
    Fx.pack (M := .nextState 0 0 5) (p := 1) s2779.2 s2781.2
  have s2783 : _ ∧ (Form.regC (.nextState 0 1 5) 0).Holds x w l (Run.r2773_v2783 V) :=
    Fx.fma (m := 5) (bi := 0) (q := 1) (r := 0) (e := 0) rfl
      (h.get (r := 2129) (f := .carry 5 0 1 0) (by decide))
      (h.get (r := 2025) (f := .decay 5 0) (by decide))
      (h.get (r := 1840) (f := .regC (.update 0 1 5) 0) (by decide))
  have s2784 : _ ∧ (Form.narrowC (.nextState 0 1 5) 0).Holds x w l (Run.r2773_v2784 V) :=
    Fx.narrow (M := .nextState 0 1 5) (r := 0) s2783.2
  have s2785 : _ ∧ (Form.regC (.nextState 0 1 5) 1).Holds x w l (Run.r2773_v2785 V) :=
    Fx.fma (m := 5) (bi := 0) (q := 1) (r := 1) (e := 0) rfl
      (h.get (r := 2128) (f := .carry 5 0 1 1) (by decide))
      (h.get (r := 2025) (f := .decay 5 0) (by decide))
      (h.get (r := 1841) (f := .regC (.update 0 1 5) 1) (by decide))
  have s2786 : _ ∧ (Form.narrowC (.nextState 0 1 5) 1).Holds x w l (Run.r2773_v2786 V) :=
    Fx.narrow (M := .nextState 0 1 5) (r := 1) s2785.2
  have s2787 : _ ∧ (Form.rowPair (.nextState 0 1 5) 0).Holds x w l (Run.r2773_v2787 V) :=
    Fx.pack (M := .nextState 0 1 5) (p := 0) s2784.2 s2786.2
  have s2788 : _ ∧ (Form.regC (.nextState 0 1 5) 2).Holds x w l (Run.r2773_v2788 V) :=
    Fx.fma (m := 5) (bi := 0) (q := 1) (r := 2) (e := 1) rfl
      (h.get (r := 2127) (f := .carry 5 0 1 2) (by decide))
      (h.get (r := 2026) (f := .decay 5 1) (by decide))
      (h.get (r := 1842) (f := .regC (.update 0 1 5) 2) (by decide))
  have s2789 : _ ∧ (Form.narrowC (.nextState 0 1 5) 2).Holds x w l (Run.r2773_v2789 V) :=
    Fx.narrow (M := .nextState 0 1 5) (r := 2) s2788.2
  have s2790 : _ ∧ (Form.regC (.nextState 0 1 5) 3).Holds x w l (Run.r2773_v2790 V) :=
    Fx.fma (m := 5) (bi := 0) (q := 1) (r := 3) (e := 1) rfl
      (h.get (r := 2126) (f := .carry 5 0 1 3) (by decide))
      (h.get (r := 2026) (f := .decay 5 1) (by decide))
      (h.get (r := 1843) (f := .regC (.update 0 1 5) 3) (by decide))
  have s2791 : _ ∧ (Form.narrowC (.nextState 0 1 5) 3).Holds x w l (Run.r2773_v2791 V) :=
    Fx.narrow (M := .nextState 0 1 5) (r := 3) s2790.2
  have s2792 : _ ∧ (Form.rowPair (.nextState 0 1 5) 1).Holds x w l (Run.r2773_v2792 V) :=
    Fx.pack (M := .nextState 0 1 5) (p := 1) s2789.2 s2791.2
  have hc : Run.r2773_cond V := by
    unfold Run.r2773_cond
    repeat' apply And.intro
    any_goals exact True.intro
    exacts [s2773.1, s2774.1, s2775.1, s2776.1, s2777.1, s2778.1, s2779.1, s2780.1, s2781.1,
      s2782.1, s2783.1, s2784.1, s2785.1, s2786.1, s2787.1, s2788.1, s2789.1, s2790.1, s2791.1,
      s2792.1]
  refine ⟨hc, ?_⟩
  exact
    Table.Outs.cons rfl s2777.2 <|
    Table.Outs.cons rfl s2782.2 <|
    Table.Outs.cons rfl s2787.2 <|
    Table.Outs.cons rfl s2792.2 <|
    Table.Outs.cons rfl s2790.2 <|
    Table.Outs.cons rfl s2788.2 <|
    Table.Outs.cons rfl s2785.2 <|
    Table.Outs.cons rfl s2783.2 <|
    Table.Outs.cons rfl s2780.2 <|
    Table.Outs.cons rfl s2778.2 <|
    Table.Outs.cons rfl s2775.2 <|
    Table.Outs.cons rfl s2773.2 <|
    Table.Outs.nil

/-- The data registers before run `r2794`: those live at instruction 2793 and the ones its event
writes. -/
@[expose]
def M2794 : Table :=
  [(1628, .regB (.correction 0 0) 0), (1629, .regB (.correction 0 0) 1),
   (1634, .regB (.correction 0 1) 0), (1635, .regB (.correction 0 1) 1),
   (1652, .regB (.correction 1 0) 0), (1653, .regB (.correction 1 0) 1),
   (1658, .regB (.correction 1 1) 0), (1659, .regB (.correction 1 1) 1),
   (1844, .regC (.update 1 0 5) 0), (1845, .regC (.update 1 0 5) 1),
   (1846, .regC (.update 1 0 5) 2), (1847, .regC (.update 1 0 5) 3),
   (1848, .regC (.update 1 1 5) 0), (1849, .regC (.update 1 1 5) 1),
   (1850, .regC (.update 1 1 5) 2), (1851, .regC (.update 1 1 5) 3),
   (1853, .rowPair (.nextState 0 0 5) 0), (1854, .rowPair (.nextState 0 0 5) 1),
   (1855, .rowPair (.nextState 0 1 5) 0), (1856, .rowPair (.nextState 0 1 5) 1),
   (1866, .regA (.keyBlockT 6) 0), (1867, .regA (.keyBlockT 6) 1), (1868, .regA (.keyBlockT 6) 2),
   (1869, .regA (.keyBlockT 6) 3), (2025, .decay 5 0), (2026, .decay 5 1), (2027, .decay 6 0),
   (2028, .decay 6 1), (2118, .carry 5 1 1 3), (2119, .carry 5 1 1 2), (2120, .carry 5 1 1 1),
   (2121, .carry 5 1 1 0), (2122, .carry 5 1 0 3), (2123, .carry 5 1 0 2), (2124, .carry 5 1 0 1),
   (2125, .carry 5 1 0 0), (2126, .regC (.nextState 0 1 5) 3), (2127, .regC (.nextState 0 1 5) 2),
   (2128, .regC (.nextState 0 1 5) 1), (2129, .regC (.nextState 0 1 5) 0),
   (2130, .regC (.nextState 0 0 5) 3), (2131, .regC (.nextState 0 0 5) 2),
   (2132, .regC (.nextState 0 0 5) 1), (2133, .regC (.nextState 0 0 5) 0),
   (2134, .regC (.nextState 1 1 4) 3), (2135, .regC (.nextState 1 1 4) 2),
   (2136, .regC (.nextState 1 1 4) 1), (2137, .regC (.nextState 1 1 4) 0),
   (2138, .regC (.nextState 1 0 4) 3), (2139, .regC (.nextState 1 0 4) 2),
   (2140, .regC (.nextState 1 0 4) 1), (2141, .regC (.nextState 1 0 4) 0),
   (2142, .regC (.nextState 0 1 4) 3), (2143, .regC (.nextState 0 1 4) 2),
   (2144, .regC (.nextState 0 1 4) 1), (2145, .regC (.nextState 0 1 4) 0),
   (2146, .regC (.nextState 0 0 4) 3), (2147, .regC (.nextState 0 0 4) 2),
   (2148, .regC (.nextState 0 0 4) 1), (2149, .regC (.nextState 0 0 4) 0),
   (2150, .regC (.nextState 1 1 3) 3), (2151, .regC (.nextState 1 1 3) 2),
   (2152, .regC (.nextState 1 1 3) 1), (2153, .regC (.nextState 1 1 3) 0),
   (2154, .regC (.nextState 1 0 3) 3), (2155, .regC (.nextState 1 0 3) 2),
   (2156, .regC (.nextState 1 0 3) 1), (2157, .regC (.nextState 1 0 3) 0),
   (2158, .regC (.nextState 0 1 3) 3), (2159, .regC (.nextState 0 1 3) 2),
   (2160, .regC (.nextState 0 1 3) 1), (2161, .regC (.nextState 0 1 3) 0),
   (2162, .regC (.nextState 0 0 3) 3), (2163, .regC (.nextState 0 0 3) 2),
   (2164, .regC (.nextState 0 0 3) 1), (2165, .regC (.nextState 0 0 3) 0),
   (2166, .regC (.nextState 1 1 2) 3), (2167, .regC (.nextState 1 1 2) 2),
   (2168, .regC (.nextState 1 1 2) 1), (2169, .regC (.nextState 1 1 2) 0),
   (2170, .regC (.nextState 1 0 2) 3), (2171, .regC (.nextState 1 0 2) 2),
   (2172, .regC (.nextState 1 0 2) 1), (2173, .regC (.nextState 1 0 2) 0),
   (2174, .regC (.nextState 0 1 2) 3), (2175, .regC (.nextState 0 1 2) 2),
   (2176, .regC (.nextState 0 1 2) 1), (2177, .regC (.nextState 0 1 2) 0),
   (2178, .regC (.nextState 0 0 2) 3), (2179, .regC (.nextState 0 0 2) 2),
   (2180, .regC (.nextState 0 0 2) 1), (2181, .regC (.nextState 0 0 2) 0),
   (2182, .regC (.nextState 1 1 1) 3), (2183, .regC (.nextState 1 1 1) 2),
   (2184, .regC (.nextState 1 1 1) 1), (2185, .regC (.nextState 1 1 1) 0),
   (2186, .regC (.nextState 1 0 1) 3), (2187, .regC (.nextState 1 0 1) 2),
   (2188, .regC (.nextState 1 0 1) 1), (2189, .regC (.nextState 1 0 1) 0),
   (2190, .regC (.nextState 0 1 1) 3), (2191, .regC (.nextState 0 1 1) 2),
   (2192, .regC (.nextState 0 1 1) 1), (2193, .regC (.nextState 0 1 1) 0),
   (2194, .regC (.nextState 0 0 1) 3), (2195, .regC (.nextState 0 0 1) 2),
   (2196, .regC (.nextState 0 0 1) 1), (2197, .regC (.nextState 0 0 1) 0),
   (2198, .regC (.nextState 1 1 0) 3), (2199, .regC (.nextState 1 1 0) 2),
   (2200, .regC (.nextState 1 1 0) 1), (2201, .regC (.nextState 1 1 0) 0),
   (2202, .regC (.nextState 1 0 0) 3), (2203, .regC (.nextState 1 0 0) 2),
   (2204, .regC (.nextState 1 0 0) 1), (2205, .regC (.nextState 1 0 0) 0),
   (2206, .regC (.nextState 0 1 0) 3), (2207, .regC (.nextState 0 1 0) 2),
   (2208, .regC (.nextState 0 1 0) 1), (2209, .regC (.nextState 0 1 0) 0),
   (2210, .regC (.nextState 0 0 0) 3), (2211, .regC (.nextState 0 0 0) 2),
   (2212, .regC (.nextState 0 0 0) 1), (2213, .regC (.nextState 0 0 0) 0), (2214, .carry 6 0 0 0),
   (2215, .carry 6 0 0 1), (2216, .carry 6 0 0 2), (2217, .carry 6 0 0 3), (2218, .carry 6 0 1 0),
   (2219, .carry 6 0 1 1), (2220, .carry 6 0 1 2), (2221, .carry 6 0 1 3), (2222, .carry 6 1 0 0),
   (2223, .carry 6 1 0 1), (2224, .carry 6 1 0 2), (2225, .carry 6 1 0 3), (2226, .carry 6 1 1 0),
   (2227, .carry 6 1 1 1), (2228, .carry 6 1 1 2), (2229, .carry 6 1 1 3), (2230, .carry 7 0 0 0),
   (2231, .carry 7 0 0 1), (2232, .carry 7 0 0 2), (2233, .carry 7 0 0 3), (2234, .carry 7 0 1 0),
   (2235, .carry 7 0 1 1), (2236, .carry 7 0 1 2), (2237, .carry 7 0 1 3), (2238, .carry 7 1 0 0),
   (2239, .carry 7 1 0 1), (2240, .carry 7 1 0 2), (2241, .carry 7 1 0 3), (2242, .carry 7 1 1 0),
   (2243, .carry 7 1 1 1), (2244, .carry 7 1 1 2), (2245, .carry 7 1 1 3)]

/-- The registers that run `r2794` reads, with their forms before it. -/
@[expose]
def I2794 : Table :=
  [(1844, .regC (.update 1 0 5) 0), (1845, .regC (.update 1 0 5) 1),
   (1846, .regC (.update 1 0 5) 2), (1847, .regC (.update 1 0 5) 3),
   (1848, .regC (.update 1 1 5) 0), (1849, .regC (.update 1 1 5) 1),
   (1850, .regC (.update 1 1 5) 2), (1851, .regC (.update 1 1 5) 3), (2025, .decay 5 0),
   (2026, .decay 5 1), (2118, .carry 5 1 1 3), (2119, .carry 5 1 1 2), (2120, .carry 5 1 1 1),
   (2121, .carry 5 1 1 0), (2122, .carry 5 1 0 3), (2123, .carry 5 1 0 2), (2124, .carry 5 1 0 1),
   (2125, .carry 5 1 0 0)]

/-- The registers that run `r2794` leaves, with their forms. -/
@[expose]
def O2794 : Table :=
  [(1858, .rowPair (.nextState 1 0 5) 0), (1859, .rowPair (.nextState 1 0 5) 1),
   (1860, .rowPair (.nextState 1 1 5) 0), (1861, .rowPair (.nextState 1 1 5) 1),
   (2118, .regC (.nextState 1 1 5) 3), (2119, .regC (.nextState 1 1 5) 2),
   (2120, .regC (.nextState 1 1 5) 1), (2121, .regC (.nextState 1 1 5) 0),
   (2122, .regC (.nextState 1 0 5) 3), (2123, .regC (.nextState 1 0 5) 2),
   (2124, .regC (.nextState 1 0 5) 1), (2125, .regC (.nextState 1 0 5) 0)]

/-- **Run `r2794`** (20 instructions from 2794): on inputs that hold their forms no instruction
faults, and the registers it leaves hold theirs. -/
theorem r2794_spec {x : Inputs} {w l : ℕ} (hl : l < 32) {V : ℕ → Value}
    (h : Table.Holds I2794 x w l V) :
    Run.r2794_cond V ∧ Table.Outs x w l (Run.r2794_facts2 V) O2794 := by
  have s2794 : _ ∧ (Form.regC (.nextState 1 0 5) 0).Holds x w l (Run.r2794_v2794 V) :=
    Fx.fma (m := 5) (bi := 1) (q := 0) (r := 0) (e := 0) rfl
      (h.get (r := 2125) (f := .carry 5 1 0 0) (by decide))
      (h.get (r := 2025) (f := .decay 5 0) (by decide))
      (h.get (r := 1844) (f := .regC (.update 1 0 5) 0) (by decide))
  have s2795 : _ ∧ (Form.narrowC (.nextState 1 0 5) 0).Holds x w l (Run.r2794_v2795 V) :=
    Fx.narrow (M := .nextState 1 0 5) (r := 0) s2794.2
  have s2796 : _ ∧ (Form.regC (.nextState 1 0 5) 1).Holds x w l (Run.r2794_v2796 V) :=
    Fx.fma (m := 5) (bi := 1) (q := 0) (r := 1) (e := 0) rfl
      (h.get (r := 2124) (f := .carry 5 1 0 1) (by decide))
      (h.get (r := 2025) (f := .decay 5 0) (by decide))
      (h.get (r := 1845) (f := .regC (.update 1 0 5) 1) (by decide))
  have s2797 : _ ∧ (Form.narrowC (.nextState 1 0 5) 1).Holds x w l (Run.r2794_v2797 V) :=
    Fx.narrow (M := .nextState 1 0 5) (r := 1) s2796.2
  have s2798 : _ ∧ (Form.rowPair (.nextState 1 0 5) 0).Holds x w l (Run.r2794_v2798 V) :=
    Fx.pack (M := .nextState 1 0 5) (p := 0) s2795.2 s2797.2
  have s2799 : _ ∧ (Form.regC (.nextState 1 0 5) 2).Holds x w l (Run.r2794_v2799 V) :=
    Fx.fma (m := 5) (bi := 1) (q := 0) (r := 2) (e := 1) rfl
      (h.get (r := 2123) (f := .carry 5 1 0 2) (by decide))
      (h.get (r := 2026) (f := .decay 5 1) (by decide))
      (h.get (r := 1846) (f := .regC (.update 1 0 5) 2) (by decide))
  have s2800 : _ ∧ (Form.narrowC (.nextState 1 0 5) 2).Holds x w l (Run.r2794_v2800 V) :=
    Fx.narrow (M := .nextState 1 0 5) (r := 2) s2799.2
  have s2801 : _ ∧ (Form.regC (.nextState 1 0 5) 3).Holds x w l (Run.r2794_v2801 V) :=
    Fx.fma (m := 5) (bi := 1) (q := 0) (r := 3) (e := 1) rfl
      (h.get (r := 2122) (f := .carry 5 1 0 3) (by decide))
      (h.get (r := 2026) (f := .decay 5 1) (by decide))
      (h.get (r := 1847) (f := .regC (.update 1 0 5) 3) (by decide))
  have s2802 : _ ∧ (Form.narrowC (.nextState 1 0 5) 3).Holds x w l (Run.r2794_v2802 V) :=
    Fx.narrow (M := .nextState 1 0 5) (r := 3) s2801.2
  have s2803 : _ ∧ (Form.rowPair (.nextState 1 0 5) 1).Holds x w l (Run.r2794_v2803 V) :=
    Fx.pack (M := .nextState 1 0 5) (p := 1) s2800.2 s2802.2
  have s2804 : _ ∧ (Form.regC (.nextState 1 1 5) 0).Holds x w l (Run.r2794_v2804 V) :=
    Fx.fma (m := 5) (bi := 1) (q := 1) (r := 0) (e := 0) rfl
      (h.get (r := 2121) (f := .carry 5 1 1 0) (by decide))
      (h.get (r := 2025) (f := .decay 5 0) (by decide))
      (h.get (r := 1848) (f := .regC (.update 1 1 5) 0) (by decide))
  have s2805 : _ ∧ (Form.narrowC (.nextState 1 1 5) 0).Holds x w l (Run.r2794_v2805 V) :=
    Fx.narrow (M := .nextState 1 1 5) (r := 0) s2804.2
  have s2806 : _ ∧ (Form.regC (.nextState 1 1 5) 1).Holds x w l (Run.r2794_v2806 V) :=
    Fx.fma (m := 5) (bi := 1) (q := 1) (r := 1) (e := 0) rfl
      (h.get (r := 2120) (f := .carry 5 1 1 1) (by decide))
      (h.get (r := 2025) (f := .decay 5 0) (by decide))
      (h.get (r := 1849) (f := .regC (.update 1 1 5) 1) (by decide))
  have s2807 : _ ∧ (Form.narrowC (.nextState 1 1 5) 1).Holds x w l (Run.r2794_v2807 V) :=
    Fx.narrow (M := .nextState 1 1 5) (r := 1) s2806.2
  have s2808 : _ ∧ (Form.rowPair (.nextState 1 1 5) 0).Holds x w l (Run.r2794_v2808 V) :=
    Fx.pack (M := .nextState 1 1 5) (p := 0) s2805.2 s2807.2
  have s2809 : _ ∧ (Form.regC (.nextState 1 1 5) 2).Holds x w l (Run.r2794_v2809 V) :=
    Fx.fma (m := 5) (bi := 1) (q := 1) (r := 2) (e := 1) rfl
      (h.get (r := 2119) (f := .carry 5 1 1 2) (by decide))
      (h.get (r := 2026) (f := .decay 5 1) (by decide))
      (h.get (r := 1850) (f := .regC (.update 1 1 5) 2) (by decide))
  have s2810 : _ ∧ (Form.narrowC (.nextState 1 1 5) 2).Holds x w l (Run.r2794_v2810 V) :=
    Fx.narrow (M := .nextState 1 1 5) (r := 2) s2809.2
  have s2811 : _ ∧ (Form.regC (.nextState 1 1 5) 3).Holds x w l (Run.r2794_v2811 V) :=
    Fx.fma (m := 5) (bi := 1) (q := 1) (r := 3) (e := 1) rfl
      (h.get (r := 2118) (f := .carry 5 1 1 3) (by decide))
      (h.get (r := 2026) (f := .decay 5 1) (by decide))
      (h.get (r := 1851) (f := .regC (.update 1 1 5) 3) (by decide))
  have s2812 : _ ∧ (Form.narrowC (.nextState 1 1 5) 3).Holds x w l (Run.r2794_v2812 V) :=
    Fx.narrow (M := .nextState 1 1 5) (r := 3) s2811.2
  have s2813 : _ ∧ (Form.rowPair (.nextState 1 1 5) 1).Holds x w l (Run.r2794_v2813 V) :=
    Fx.pack (M := .nextState 1 1 5) (p := 1) s2810.2 s2812.2
  have hc : Run.r2794_cond V := by
    unfold Run.r2794_cond
    repeat' apply And.intro
    any_goals exact True.intro
    exacts [s2794.1, s2795.1, s2796.1, s2797.1, s2798.1, s2799.1, s2800.1, s2801.1, s2802.1,
      s2803.1, s2804.1, s2805.1, s2806.1, s2807.1, s2808.1, s2809.1, s2810.1, s2811.1, s2812.1,
      s2813.1]
  refine ⟨hc, ?_⟩
  exact
    Table.Outs.cons rfl s2798.2 <|
    Table.Outs.cons rfl s2803.2 <|
    Table.Outs.cons rfl s2808.2 <|
    Table.Outs.cons rfl s2813.2 <|
    Table.Outs.cons rfl s2811.2 <|
    Table.Outs.cons rfl s2809.2 <|
    Table.Outs.cons rfl s2806.2 <|
    Table.Outs.cons rfl s2804.2 <|
    Table.Outs.cons rfl s2801.2 <|
    Table.Outs.cons rfl s2799.2 <|
    Table.Outs.cons rfl s2796.2 <|
    Table.Outs.cons rfl s2794.2 <|
    Table.Outs.nil

/-- The data registers before run `r2823`: those live at instruction 2822 and the ones its event
writes. -/
@[expose]
def M2823 : Table :=
  [(1628, .regB (.correction 0 0) 0), (1629, .regB (.correction 0 0) 1),
   (1634, .regB (.correction 0 1) 0), (1635, .regB (.correction 0 1) 1),
   (1652, .regB (.correction 1 0) 0), (1653, .regB (.correction 1 0) 1),
   (1658, .regB (.correction 1 1) 0), (1659, .regB (.correction 1 1) 1),
   (1862, .regC (.update 0 0 6) 0), (1863, .regC (.update 0 0 6) 1),
   (1864, .regC (.update 0 0 6) 2), (1865, .regC (.update 0 0 6) 3),
   (1870, .regC (.update 0 1 6) 0), (1871, .regC (.update 0 1 6) 1),
   (1872, .regC (.update 0 1 6) 2), (1873, .regC (.update 0 1 6) 3),
   (1874, .regC (.update 1 0 6) 0), (1875, .regC (.update 1 0 6) 1),
   (1876, .regC (.update 1 0 6) 2), (1877, .regC (.update 1 0 6) 3),
   (1878, .regC (.update 1 1 6) 0), (1879, .regC (.update 1 1 6) 1),
   (1880, .regC (.update 1 1 6) 2), (1881, .regC (.update 1 1 6) 3), (1896, .regA (.keyBlockT 7) 0),
   (1897, .regA (.keyBlockT 7) 1), (1898, .regA (.keyBlockT 7) 2), (1899, .regA (.keyBlockT 7) 3),
   (2027, .decay 6 0), (2028, .decay 6 1), (2029, .decay 7 0), (2030, .decay 7 1),
   (2118, .regC (.nextState 1 1 5) 3), (2119, .regC (.nextState 1 1 5) 2),
   (2120, .regC (.nextState 1 1 5) 1), (2121, .regC (.nextState 1 1 5) 0),
   (2122, .regC (.nextState 1 0 5) 3), (2123, .regC (.nextState 1 0 5) 2),
   (2124, .regC (.nextState 1 0 5) 1), (2125, .regC (.nextState 1 0 5) 0),
   (2126, .regC (.nextState 0 1 5) 3), (2127, .regC (.nextState 0 1 5) 2),
   (2128, .regC (.nextState 0 1 5) 1), (2129, .regC (.nextState 0 1 5) 0),
   (2130, .regC (.nextState 0 0 5) 3), (2131, .regC (.nextState 0 0 5) 2),
   (2132, .regC (.nextState 0 0 5) 1), (2133, .regC (.nextState 0 0 5) 0),
   (2134, .regC (.nextState 1 1 4) 3), (2135, .regC (.nextState 1 1 4) 2),
   (2136, .regC (.nextState 1 1 4) 1), (2137, .regC (.nextState 1 1 4) 0),
   (2138, .regC (.nextState 1 0 4) 3), (2139, .regC (.nextState 1 0 4) 2),
   (2140, .regC (.nextState 1 0 4) 1), (2141, .regC (.nextState 1 0 4) 0),
   (2142, .regC (.nextState 0 1 4) 3), (2143, .regC (.nextState 0 1 4) 2),
   (2144, .regC (.nextState 0 1 4) 1), (2145, .regC (.nextState 0 1 4) 0),
   (2146, .regC (.nextState 0 0 4) 3), (2147, .regC (.nextState 0 0 4) 2),
   (2148, .regC (.nextState 0 0 4) 1), (2149, .regC (.nextState 0 0 4) 0),
   (2150, .regC (.nextState 1 1 3) 3), (2151, .regC (.nextState 1 1 3) 2),
   (2152, .regC (.nextState 1 1 3) 1), (2153, .regC (.nextState 1 1 3) 0),
   (2154, .regC (.nextState 1 0 3) 3), (2155, .regC (.nextState 1 0 3) 2),
   (2156, .regC (.nextState 1 0 3) 1), (2157, .regC (.nextState 1 0 3) 0),
   (2158, .regC (.nextState 0 1 3) 3), (2159, .regC (.nextState 0 1 3) 2),
   (2160, .regC (.nextState 0 1 3) 1), (2161, .regC (.nextState 0 1 3) 0),
   (2162, .regC (.nextState 0 0 3) 3), (2163, .regC (.nextState 0 0 3) 2),
   (2164, .regC (.nextState 0 0 3) 1), (2165, .regC (.nextState 0 0 3) 0),
   (2166, .regC (.nextState 1 1 2) 3), (2167, .regC (.nextState 1 1 2) 2),
   (2168, .regC (.nextState 1 1 2) 1), (2169, .regC (.nextState 1 1 2) 0),
   (2170, .regC (.nextState 1 0 2) 3), (2171, .regC (.nextState 1 0 2) 2),
   (2172, .regC (.nextState 1 0 2) 1), (2173, .regC (.nextState 1 0 2) 0),
   (2174, .regC (.nextState 0 1 2) 3), (2175, .regC (.nextState 0 1 2) 2),
   (2176, .regC (.nextState 0 1 2) 1), (2177, .regC (.nextState 0 1 2) 0),
   (2178, .regC (.nextState 0 0 2) 3), (2179, .regC (.nextState 0 0 2) 2),
   (2180, .regC (.nextState 0 0 2) 1), (2181, .regC (.nextState 0 0 2) 0),
   (2182, .regC (.nextState 1 1 1) 3), (2183, .regC (.nextState 1 1 1) 2),
   (2184, .regC (.nextState 1 1 1) 1), (2185, .regC (.nextState 1 1 1) 0),
   (2186, .regC (.nextState 1 0 1) 3), (2187, .regC (.nextState 1 0 1) 2),
   (2188, .regC (.nextState 1 0 1) 1), (2189, .regC (.nextState 1 0 1) 0),
   (2190, .regC (.nextState 0 1 1) 3), (2191, .regC (.nextState 0 1 1) 2),
   (2192, .regC (.nextState 0 1 1) 1), (2193, .regC (.nextState 0 1 1) 0),
   (2194, .regC (.nextState 0 0 1) 3), (2195, .regC (.nextState 0 0 1) 2),
   (2196, .regC (.nextState 0 0 1) 1), (2197, .regC (.nextState 0 0 1) 0),
   (2198, .regC (.nextState 1 1 0) 3), (2199, .regC (.nextState 1 1 0) 2),
   (2200, .regC (.nextState 1 1 0) 1), (2201, .regC (.nextState 1 1 0) 0),
   (2202, .regC (.nextState 1 0 0) 3), (2203, .regC (.nextState 1 0 0) 2),
   (2204, .regC (.nextState 1 0 0) 1), (2205, .regC (.nextState 1 0 0) 0),
   (2206, .regC (.nextState 0 1 0) 3), (2207, .regC (.nextState 0 1 0) 2),
   (2208, .regC (.nextState 0 1 0) 1), (2209, .regC (.nextState 0 1 0) 0),
   (2210, .regC (.nextState 0 0 0) 3), (2211, .regC (.nextState 0 0 0) 2),
   (2212, .regC (.nextState 0 0 0) 1), (2213, .regC (.nextState 0 0 0) 0), (2214, .carry 6 0 0 0),
   (2215, .carry 6 0 0 1), (2216, .carry 6 0 0 2), (2217, .carry 6 0 0 3), (2218, .carry 6 0 1 0),
   (2219, .carry 6 0 1 1), (2220, .carry 6 0 1 2), (2221, .carry 6 0 1 3), (2222, .carry 6 1 0 0),
   (2223, .carry 6 1 0 1), (2224, .carry 6 1 0 2), (2225, .carry 6 1 0 3), (2226, .carry 6 1 1 0),
   (2227, .carry 6 1 1 1), (2228, .carry 6 1 1 2), (2229, .carry 6 1 1 3), (2230, .carry 7 0 0 0),
   (2231, .carry 7 0 0 1), (2232, .carry 7 0 0 2), (2233, .carry 7 0 0 3), (2234, .carry 7 0 1 0),
   (2235, .carry 7 0 1 1), (2236, .carry 7 0 1 2), (2237, .carry 7 0 1 3), (2238, .carry 7 1 0 0),
   (2239, .carry 7 1 0 1), (2240, .carry 7 1 0 2), (2241, .carry 7 1 0 3), (2242, .carry 7 1 1 0),
   (2243, .carry 7 1 1 1), (2244, .carry 7 1 1 2), (2245, .carry 7 1 1 3)]

/-- The registers that run `r2823` reads, with their forms before it. -/
@[expose]
def I2823 : Table :=
  [(1862, .regC (.update 0 0 6) 0), (1863, .regC (.update 0 0 6) 1),
   (1864, .regC (.update 0 0 6) 2), (1865, .regC (.update 0 0 6) 3),
   (1870, .regC (.update 0 1 6) 0), (1871, .regC (.update 0 1 6) 1),
   (1872, .regC (.update 0 1 6) 2), (1873, .regC (.update 0 1 6) 3), (2027, .decay 6 0),
   (2028, .decay 6 1), (2214, .carry 6 0 0 0), (2215, .carry 6 0 0 1), (2216, .carry 6 0 0 2),
   (2217, .carry 6 0 0 3), (2218, .carry 6 0 1 0), (2219, .carry 6 0 1 1), (2220, .carry 6 0 1 2),
   (2221, .carry 6 0 1 3)]

/-- The registers that run `r2823` leaves, with their forms. -/
@[expose]
def O2823 : Table :=
  [(1883, .rowPair (.nextState 0 0 6) 0), (1884, .rowPair (.nextState 0 0 6) 1),
   (1885, .rowPair (.nextState 0 1 6) 0), (1886, .rowPair (.nextState 0 1 6) 1),
   (2214, .regC (.nextState 0 0 6) 0), (2215, .regC (.nextState 0 0 6) 1),
   (2216, .regC (.nextState 0 0 6) 2), (2217, .regC (.nextState 0 0 6) 3),
   (2218, .regC (.nextState 0 1 6) 0), (2219, .regC (.nextState 0 1 6) 1),
   (2220, .regC (.nextState 0 1 6) 2), (2221, .regC (.nextState 0 1 6) 3)]

/-- **Run `r2823`** (20 instructions from 2823): on inputs that hold their forms no instruction
faults, and the registers it leaves hold theirs. -/
theorem r2823_spec {x : Inputs} {w l : ℕ} (hl : l < 32) {V : ℕ → Value}
    (h : Table.Holds I2823 x w l V) :
    Run.r2823_cond V ∧ Table.Outs x w l (Run.r2823_facts2 V) O2823 := by
  have s2823 : _ ∧ (Form.regC (.nextState 0 0 6) 0).Holds x w l (Run.r2823_v2823 V) :=
    Fx.fma (m := 6) (bi := 0) (q := 0) (r := 0) (e := 0) rfl
      (h.get (r := 2214) (f := .carry 6 0 0 0) (by decide))
      (h.get (r := 2027) (f := .decay 6 0) (by decide))
      (h.get (r := 1862) (f := .regC (.update 0 0 6) 0) (by decide))
  have s2824 : _ ∧ (Form.narrowC (.nextState 0 0 6) 0).Holds x w l (Run.r2823_v2824 V) :=
    Fx.narrow (M := .nextState 0 0 6) (r := 0) s2823.2
  have s2825 : _ ∧ (Form.regC (.nextState 0 0 6) 1).Holds x w l (Run.r2823_v2825 V) :=
    Fx.fma (m := 6) (bi := 0) (q := 0) (r := 1) (e := 0) rfl
      (h.get (r := 2215) (f := .carry 6 0 0 1) (by decide))
      (h.get (r := 2027) (f := .decay 6 0) (by decide))
      (h.get (r := 1863) (f := .regC (.update 0 0 6) 1) (by decide))
  have s2826 : _ ∧ (Form.narrowC (.nextState 0 0 6) 1).Holds x w l (Run.r2823_v2826 V) :=
    Fx.narrow (M := .nextState 0 0 6) (r := 1) s2825.2
  have s2827 : _ ∧ (Form.rowPair (.nextState 0 0 6) 0).Holds x w l (Run.r2823_v2827 V) :=
    Fx.pack (M := .nextState 0 0 6) (p := 0) s2824.2 s2826.2
  have s2828 : _ ∧ (Form.regC (.nextState 0 0 6) 2).Holds x w l (Run.r2823_v2828 V) :=
    Fx.fma (m := 6) (bi := 0) (q := 0) (r := 2) (e := 1) rfl
      (h.get (r := 2216) (f := .carry 6 0 0 2) (by decide))
      (h.get (r := 2028) (f := .decay 6 1) (by decide))
      (h.get (r := 1864) (f := .regC (.update 0 0 6) 2) (by decide))
  have s2829 : _ ∧ (Form.narrowC (.nextState 0 0 6) 2).Holds x w l (Run.r2823_v2829 V) :=
    Fx.narrow (M := .nextState 0 0 6) (r := 2) s2828.2
  have s2830 : _ ∧ (Form.regC (.nextState 0 0 6) 3).Holds x w l (Run.r2823_v2830 V) :=
    Fx.fma (m := 6) (bi := 0) (q := 0) (r := 3) (e := 1) rfl
      (h.get (r := 2217) (f := .carry 6 0 0 3) (by decide))
      (h.get (r := 2028) (f := .decay 6 1) (by decide))
      (h.get (r := 1865) (f := .regC (.update 0 0 6) 3) (by decide))
  have s2831 : _ ∧ (Form.narrowC (.nextState 0 0 6) 3).Holds x w l (Run.r2823_v2831 V) :=
    Fx.narrow (M := .nextState 0 0 6) (r := 3) s2830.2
  have s2832 : _ ∧ (Form.rowPair (.nextState 0 0 6) 1).Holds x w l (Run.r2823_v2832 V) :=
    Fx.pack (M := .nextState 0 0 6) (p := 1) s2829.2 s2831.2
  have s2833 : _ ∧ (Form.regC (.nextState 0 1 6) 0).Holds x w l (Run.r2823_v2833 V) :=
    Fx.fma (m := 6) (bi := 0) (q := 1) (r := 0) (e := 0) rfl
      (h.get (r := 2218) (f := .carry 6 0 1 0) (by decide))
      (h.get (r := 2027) (f := .decay 6 0) (by decide))
      (h.get (r := 1870) (f := .regC (.update 0 1 6) 0) (by decide))
  have s2834 : _ ∧ (Form.narrowC (.nextState 0 1 6) 0).Holds x w l (Run.r2823_v2834 V) :=
    Fx.narrow (M := .nextState 0 1 6) (r := 0) s2833.2
  have s2835 : _ ∧ (Form.regC (.nextState 0 1 6) 1).Holds x w l (Run.r2823_v2835 V) :=
    Fx.fma (m := 6) (bi := 0) (q := 1) (r := 1) (e := 0) rfl
      (h.get (r := 2219) (f := .carry 6 0 1 1) (by decide))
      (h.get (r := 2027) (f := .decay 6 0) (by decide))
      (h.get (r := 1871) (f := .regC (.update 0 1 6) 1) (by decide))
  have s2836 : _ ∧ (Form.narrowC (.nextState 0 1 6) 1).Holds x w l (Run.r2823_v2836 V) :=
    Fx.narrow (M := .nextState 0 1 6) (r := 1) s2835.2
  have s2837 : _ ∧ (Form.rowPair (.nextState 0 1 6) 0).Holds x w l (Run.r2823_v2837 V) :=
    Fx.pack (M := .nextState 0 1 6) (p := 0) s2834.2 s2836.2
  have s2838 : _ ∧ (Form.regC (.nextState 0 1 6) 2).Holds x w l (Run.r2823_v2838 V) :=
    Fx.fma (m := 6) (bi := 0) (q := 1) (r := 2) (e := 1) rfl
      (h.get (r := 2220) (f := .carry 6 0 1 2) (by decide))
      (h.get (r := 2028) (f := .decay 6 1) (by decide))
      (h.get (r := 1872) (f := .regC (.update 0 1 6) 2) (by decide))
  have s2839 : _ ∧ (Form.narrowC (.nextState 0 1 6) 2).Holds x w l (Run.r2823_v2839 V) :=
    Fx.narrow (M := .nextState 0 1 6) (r := 2) s2838.2
  have s2840 : _ ∧ (Form.regC (.nextState 0 1 6) 3).Holds x w l (Run.r2823_v2840 V) :=
    Fx.fma (m := 6) (bi := 0) (q := 1) (r := 3) (e := 1) rfl
      (h.get (r := 2221) (f := .carry 6 0 1 3) (by decide))
      (h.get (r := 2028) (f := .decay 6 1) (by decide))
      (h.get (r := 1873) (f := .regC (.update 0 1 6) 3) (by decide))
  have s2841 : _ ∧ (Form.narrowC (.nextState 0 1 6) 3).Holds x w l (Run.r2823_v2841 V) :=
    Fx.narrow (M := .nextState 0 1 6) (r := 3) s2840.2
  have s2842 : _ ∧ (Form.rowPair (.nextState 0 1 6) 1).Holds x w l (Run.r2823_v2842 V) :=
    Fx.pack (M := .nextState 0 1 6) (p := 1) s2839.2 s2841.2
  have hc : Run.r2823_cond V := by
    unfold Run.r2823_cond
    repeat' apply And.intro
    any_goals exact True.intro
    exacts [s2823.1, s2824.1, s2825.1, s2826.1, s2827.1, s2828.1, s2829.1, s2830.1, s2831.1,
      s2832.1, s2833.1, s2834.1, s2835.1, s2836.1, s2837.1, s2838.1, s2839.1, s2840.1, s2841.1,
      s2842.1]
  refine ⟨hc, ?_⟩
  exact
    Table.Outs.cons rfl s2827.2 <|
    Table.Outs.cons rfl s2832.2 <|
    Table.Outs.cons rfl s2837.2 <|
    Table.Outs.cons rfl s2842.2 <|
    Table.Outs.cons rfl s2823.2 <|
    Table.Outs.cons rfl s2825.2 <|
    Table.Outs.cons rfl s2828.2 <|
    Table.Outs.cons rfl s2830.2 <|
    Table.Outs.cons rfl s2833.2 <|
    Table.Outs.cons rfl s2835.2 <|
    Table.Outs.cons rfl s2838.2 <|
    Table.Outs.cons rfl s2840.2 <|
    Table.Outs.nil

/-- The data registers before run `r2844`: those live at instruction 2843 and the ones its event
writes. -/
@[expose]
def M2844 : Table :=
  [(1628, .regB (.correction 0 0) 0), (1629, .regB (.correction 0 0) 1),
   (1634, .regB (.correction 0 1) 0), (1635, .regB (.correction 0 1) 1),
   (1652, .regB (.correction 1 0) 0), (1653, .regB (.correction 1 0) 1),
   (1658, .regB (.correction 1 1) 0), (1659, .regB (.correction 1 1) 1),
   (1874, .regC (.update 1 0 6) 0), (1875, .regC (.update 1 0 6) 1),
   (1876, .regC (.update 1 0 6) 2), (1877, .regC (.update 1 0 6) 3),
   (1878, .regC (.update 1 1 6) 0), (1879, .regC (.update 1 1 6) 1),
   (1880, .regC (.update 1 1 6) 2), (1881, .regC (.update 1 1 6) 3),
   (1883, .rowPair (.nextState 0 0 6) 0), (1884, .rowPair (.nextState 0 0 6) 1),
   (1885, .rowPair (.nextState 0 1 6) 0), (1886, .rowPair (.nextState 0 1 6) 1),
   (1896, .regA (.keyBlockT 7) 0), (1897, .regA (.keyBlockT 7) 1), (1898, .regA (.keyBlockT 7) 2),
   (1899, .regA (.keyBlockT 7) 3), (2027, .decay 6 0), (2028, .decay 6 1), (2029, .decay 7 0),
   (2030, .decay 7 1), (2118, .regC (.nextState 1 1 5) 3), (2119, .regC (.nextState 1 1 5) 2),
   (2120, .regC (.nextState 1 1 5) 1), (2121, .regC (.nextState 1 1 5) 0),
   (2122, .regC (.nextState 1 0 5) 3), (2123, .regC (.nextState 1 0 5) 2),
   (2124, .regC (.nextState 1 0 5) 1), (2125, .regC (.nextState 1 0 5) 0),
   (2126, .regC (.nextState 0 1 5) 3), (2127, .regC (.nextState 0 1 5) 2),
   (2128, .regC (.nextState 0 1 5) 1), (2129, .regC (.nextState 0 1 5) 0),
   (2130, .regC (.nextState 0 0 5) 3), (2131, .regC (.nextState 0 0 5) 2),
   (2132, .regC (.nextState 0 0 5) 1), (2133, .regC (.nextState 0 0 5) 0),
   (2134, .regC (.nextState 1 1 4) 3), (2135, .regC (.nextState 1 1 4) 2),
   (2136, .regC (.nextState 1 1 4) 1), (2137, .regC (.nextState 1 1 4) 0),
   (2138, .regC (.nextState 1 0 4) 3), (2139, .regC (.nextState 1 0 4) 2),
   (2140, .regC (.nextState 1 0 4) 1), (2141, .regC (.nextState 1 0 4) 0),
   (2142, .regC (.nextState 0 1 4) 3), (2143, .regC (.nextState 0 1 4) 2),
   (2144, .regC (.nextState 0 1 4) 1), (2145, .regC (.nextState 0 1 4) 0),
   (2146, .regC (.nextState 0 0 4) 3), (2147, .regC (.nextState 0 0 4) 2),
   (2148, .regC (.nextState 0 0 4) 1), (2149, .regC (.nextState 0 0 4) 0),
   (2150, .regC (.nextState 1 1 3) 3), (2151, .regC (.nextState 1 1 3) 2),
   (2152, .regC (.nextState 1 1 3) 1), (2153, .regC (.nextState 1 1 3) 0),
   (2154, .regC (.nextState 1 0 3) 3), (2155, .regC (.nextState 1 0 3) 2),
   (2156, .regC (.nextState 1 0 3) 1), (2157, .regC (.nextState 1 0 3) 0),
   (2158, .regC (.nextState 0 1 3) 3), (2159, .regC (.nextState 0 1 3) 2),
   (2160, .regC (.nextState 0 1 3) 1), (2161, .regC (.nextState 0 1 3) 0),
   (2162, .regC (.nextState 0 0 3) 3), (2163, .regC (.nextState 0 0 3) 2),
   (2164, .regC (.nextState 0 0 3) 1), (2165, .regC (.nextState 0 0 3) 0),
   (2166, .regC (.nextState 1 1 2) 3), (2167, .regC (.nextState 1 1 2) 2),
   (2168, .regC (.nextState 1 1 2) 1), (2169, .regC (.nextState 1 1 2) 0),
   (2170, .regC (.nextState 1 0 2) 3), (2171, .regC (.nextState 1 0 2) 2),
   (2172, .regC (.nextState 1 0 2) 1), (2173, .regC (.nextState 1 0 2) 0),
   (2174, .regC (.nextState 0 1 2) 3), (2175, .regC (.nextState 0 1 2) 2),
   (2176, .regC (.nextState 0 1 2) 1), (2177, .regC (.nextState 0 1 2) 0),
   (2178, .regC (.nextState 0 0 2) 3), (2179, .regC (.nextState 0 0 2) 2),
   (2180, .regC (.nextState 0 0 2) 1), (2181, .regC (.nextState 0 0 2) 0),
   (2182, .regC (.nextState 1 1 1) 3), (2183, .regC (.nextState 1 1 1) 2),
   (2184, .regC (.nextState 1 1 1) 1), (2185, .regC (.nextState 1 1 1) 0),
   (2186, .regC (.nextState 1 0 1) 3), (2187, .regC (.nextState 1 0 1) 2),
   (2188, .regC (.nextState 1 0 1) 1), (2189, .regC (.nextState 1 0 1) 0),
   (2190, .regC (.nextState 0 1 1) 3), (2191, .regC (.nextState 0 1 1) 2),
   (2192, .regC (.nextState 0 1 1) 1), (2193, .regC (.nextState 0 1 1) 0),
   (2194, .regC (.nextState 0 0 1) 3), (2195, .regC (.nextState 0 0 1) 2),
   (2196, .regC (.nextState 0 0 1) 1), (2197, .regC (.nextState 0 0 1) 0),
   (2198, .regC (.nextState 1 1 0) 3), (2199, .regC (.nextState 1 1 0) 2),
   (2200, .regC (.nextState 1 1 0) 1), (2201, .regC (.nextState 1 1 0) 0),
   (2202, .regC (.nextState 1 0 0) 3), (2203, .regC (.nextState 1 0 0) 2),
   (2204, .regC (.nextState 1 0 0) 1), (2205, .regC (.nextState 1 0 0) 0),
   (2206, .regC (.nextState 0 1 0) 3), (2207, .regC (.nextState 0 1 0) 2),
   (2208, .regC (.nextState 0 1 0) 1), (2209, .regC (.nextState 0 1 0) 0),
   (2210, .regC (.nextState 0 0 0) 3), (2211, .regC (.nextState 0 0 0) 2),
   (2212, .regC (.nextState 0 0 0) 1), (2213, .regC (.nextState 0 0 0) 0),
   (2214, .regC (.nextState 0 0 6) 0), (2215, .regC (.nextState 0 0 6) 1),
   (2216, .regC (.nextState 0 0 6) 2), (2217, .regC (.nextState 0 0 6) 3),
   (2218, .regC (.nextState 0 1 6) 0), (2219, .regC (.nextState 0 1 6) 1),
   (2220, .regC (.nextState 0 1 6) 2), (2221, .regC (.nextState 0 1 6) 3), (2222, .carry 6 1 0 0),
   (2223, .carry 6 1 0 1), (2224, .carry 6 1 0 2), (2225, .carry 6 1 0 3), (2226, .carry 6 1 1 0),
   (2227, .carry 6 1 1 1), (2228, .carry 6 1 1 2), (2229, .carry 6 1 1 3), (2230, .carry 7 0 0 0),
   (2231, .carry 7 0 0 1), (2232, .carry 7 0 0 2), (2233, .carry 7 0 0 3), (2234, .carry 7 0 1 0),
   (2235, .carry 7 0 1 1), (2236, .carry 7 0 1 2), (2237, .carry 7 0 1 3), (2238, .carry 7 1 0 0),
   (2239, .carry 7 1 0 1), (2240, .carry 7 1 0 2), (2241, .carry 7 1 0 3), (2242, .carry 7 1 1 0),
   (2243, .carry 7 1 1 1), (2244, .carry 7 1 1 2), (2245, .carry 7 1 1 3)]

/-- The registers that run `r2844` reads, with their forms before it. -/
@[expose]
def I2844 : Table :=
  [(1874, .regC (.update 1 0 6) 0), (1875, .regC (.update 1 0 6) 1),
   (1876, .regC (.update 1 0 6) 2), (1877, .regC (.update 1 0 6) 3),
   (1878, .regC (.update 1 1 6) 0), (1879, .regC (.update 1 1 6) 1),
   (1880, .regC (.update 1 1 6) 2), (1881, .regC (.update 1 1 6) 3), (2027, .decay 6 0),
   (2028, .decay 6 1), (2222, .carry 6 1 0 0), (2223, .carry 6 1 0 1), (2224, .carry 6 1 0 2),
   (2225, .carry 6 1 0 3), (2226, .carry 6 1 1 0), (2227, .carry 6 1 1 1), (2228, .carry 6 1 1 2),
   (2229, .carry 6 1 1 3)]

/-- The registers that run `r2844` leaves, with their forms. -/
@[expose]
def O2844 : Table :=
  [(1888, .rowPair (.nextState 1 0 6) 0), (1889, .rowPair (.nextState 1 0 6) 1),
   (1890, .rowPair (.nextState 1 1 6) 0), (1891, .rowPair (.nextState 1 1 6) 1),
   (2222, .regC (.nextState 1 0 6) 0), (2223, .regC (.nextState 1 0 6) 1),
   (2224, .regC (.nextState 1 0 6) 2), (2225, .regC (.nextState 1 0 6) 3),
   (2226, .regC (.nextState 1 1 6) 0), (2227, .regC (.nextState 1 1 6) 1),
   (2228, .regC (.nextState 1 1 6) 2), (2229, .regC (.nextState 1 1 6) 3)]

/-- **Run `r2844`** (20 instructions from 2844): on inputs that hold their forms no instruction
faults, and the registers it leaves hold theirs. -/
theorem r2844_spec {x : Inputs} {w l : ℕ} (hl : l < 32) {V : ℕ → Value}
    (h : Table.Holds I2844 x w l V) :
    Run.r2844_cond V ∧ Table.Outs x w l (Run.r2844_facts2 V) O2844 := by
  have s2844 : _ ∧ (Form.regC (.nextState 1 0 6) 0).Holds x w l (Run.r2844_v2844 V) :=
    Fx.fma (m := 6) (bi := 1) (q := 0) (r := 0) (e := 0) rfl
      (h.get (r := 2222) (f := .carry 6 1 0 0) (by decide))
      (h.get (r := 2027) (f := .decay 6 0) (by decide))
      (h.get (r := 1874) (f := .regC (.update 1 0 6) 0) (by decide))
  have s2845 : _ ∧ (Form.narrowC (.nextState 1 0 6) 0).Holds x w l (Run.r2844_v2845 V) :=
    Fx.narrow (M := .nextState 1 0 6) (r := 0) s2844.2
  have s2846 : _ ∧ (Form.regC (.nextState 1 0 6) 1).Holds x w l (Run.r2844_v2846 V) :=
    Fx.fma (m := 6) (bi := 1) (q := 0) (r := 1) (e := 0) rfl
      (h.get (r := 2223) (f := .carry 6 1 0 1) (by decide))
      (h.get (r := 2027) (f := .decay 6 0) (by decide))
      (h.get (r := 1875) (f := .regC (.update 1 0 6) 1) (by decide))
  have s2847 : _ ∧ (Form.narrowC (.nextState 1 0 6) 1).Holds x w l (Run.r2844_v2847 V) :=
    Fx.narrow (M := .nextState 1 0 6) (r := 1) s2846.2
  have s2848 : _ ∧ (Form.rowPair (.nextState 1 0 6) 0).Holds x w l (Run.r2844_v2848 V) :=
    Fx.pack (M := .nextState 1 0 6) (p := 0) s2845.2 s2847.2
  have s2849 : _ ∧ (Form.regC (.nextState 1 0 6) 2).Holds x w l (Run.r2844_v2849 V) :=
    Fx.fma (m := 6) (bi := 1) (q := 0) (r := 2) (e := 1) rfl
      (h.get (r := 2224) (f := .carry 6 1 0 2) (by decide))
      (h.get (r := 2028) (f := .decay 6 1) (by decide))
      (h.get (r := 1876) (f := .regC (.update 1 0 6) 2) (by decide))
  have s2850 : _ ∧ (Form.narrowC (.nextState 1 0 6) 2).Holds x w l (Run.r2844_v2850 V) :=
    Fx.narrow (M := .nextState 1 0 6) (r := 2) s2849.2
  have s2851 : _ ∧ (Form.regC (.nextState 1 0 6) 3).Holds x w l (Run.r2844_v2851 V) :=
    Fx.fma (m := 6) (bi := 1) (q := 0) (r := 3) (e := 1) rfl
      (h.get (r := 2225) (f := .carry 6 1 0 3) (by decide))
      (h.get (r := 2028) (f := .decay 6 1) (by decide))
      (h.get (r := 1877) (f := .regC (.update 1 0 6) 3) (by decide))
  have s2852 : _ ∧ (Form.narrowC (.nextState 1 0 6) 3).Holds x w l (Run.r2844_v2852 V) :=
    Fx.narrow (M := .nextState 1 0 6) (r := 3) s2851.2
  have s2853 : _ ∧ (Form.rowPair (.nextState 1 0 6) 1).Holds x w l (Run.r2844_v2853 V) :=
    Fx.pack (M := .nextState 1 0 6) (p := 1) s2850.2 s2852.2
  have s2854 : _ ∧ (Form.regC (.nextState 1 1 6) 0).Holds x w l (Run.r2844_v2854 V) :=
    Fx.fma (m := 6) (bi := 1) (q := 1) (r := 0) (e := 0) rfl
      (h.get (r := 2226) (f := .carry 6 1 1 0) (by decide))
      (h.get (r := 2027) (f := .decay 6 0) (by decide))
      (h.get (r := 1878) (f := .regC (.update 1 1 6) 0) (by decide))
  have s2855 : _ ∧ (Form.narrowC (.nextState 1 1 6) 0).Holds x w l (Run.r2844_v2855 V) :=
    Fx.narrow (M := .nextState 1 1 6) (r := 0) s2854.2
  have s2856 : _ ∧ (Form.regC (.nextState 1 1 6) 1).Holds x w l (Run.r2844_v2856 V) :=
    Fx.fma (m := 6) (bi := 1) (q := 1) (r := 1) (e := 0) rfl
      (h.get (r := 2227) (f := .carry 6 1 1 1) (by decide))
      (h.get (r := 2027) (f := .decay 6 0) (by decide))
      (h.get (r := 1879) (f := .regC (.update 1 1 6) 1) (by decide))
  have s2857 : _ ∧ (Form.narrowC (.nextState 1 1 6) 1).Holds x w l (Run.r2844_v2857 V) :=
    Fx.narrow (M := .nextState 1 1 6) (r := 1) s2856.2
  have s2858 : _ ∧ (Form.rowPair (.nextState 1 1 6) 0).Holds x w l (Run.r2844_v2858 V) :=
    Fx.pack (M := .nextState 1 1 6) (p := 0) s2855.2 s2857.2
  have s2859 : _ ∧ (Form.regC (.nextState 1 1 6) 2).Holds x w l (Run.r2844_v2859 V) :=
    Fx.fma (m := 6) (bi := 1) (q := 1) (r := 2) (e := 1) rfl
      (h.get (r := 2228) (f := .carry 6 1 1 2) (by decide))
      (h.get (r := 2028) (f := .decay 6 1) (by decide))
      (h.get (r := 1880) (f := .regC (.update 1 1 6) 2) (by decide))
  have s2860 : _ ∧ (Form.narrowC (.nextState 1 1 6) 2).Holds x w l (Run.r2844_v2860 V) :=
    Fx.narrow (M := .nextState 1 1 6) (r := 2) s2859.2
  have s2861 : _ ∧ (Form.regC (.nextState 1 1 6) 3).Holds x w l (Run.r2844_v2861 V) :=
    Fx.fma (m := 6) (bi := 1) (q := 1) (r := 3) (e := 1) rfl
      (h.get (r := 2229) (f := .carry 6 1 1 3) (by decide))
      (h.get (r := 2028) (f := .decay 6 1) (by decide))
      (h.get (r := 1881) (f := .regC (.update 1 1 6) 3) (by decide))
  have s2862 : _ ∧ (Form.narrowC (.nextState 1 1 6) 3).Holds x w l (Run.r2844_v2862 V) :=
    Fx.narrow (M := .nextState 1 1 6) (r := 3) s2861.2
  have s2863 : _ ∧ (Form.rowPair (.nextState 1 1 6) 1).Holds x w l (Run.r2844_v2863 V) :=
    Fx.pack (M := .nextState 1 1 6) (p := 1) s2860.2 s2862.2
  have hc : Run.r2844_cond V := by
    unfold Run.r2844_cond
    repeat' apply And.intro
    any_goals exact True.intro
    exacts [s2844.1, s2845.1, s2846.1, s2847.1, s2848.1, s2849.1, s2850.1, s2851.1, s2852.1,
      s2853.1, s2854.1, s2855.1, s2856.1, s2857.1, s2858.1, s2859.1, s2860.1, s2861.1, s2862.1,
      s2863.1]
  refine ⟨hc, ?_⟩
  exact
    Table.Outs.cons rfl s2848.2 <|
    Table.Outs.cons rfl s2853.2 <|
    Table.Outs.cons rfl s2858.2 <|
    Table.Outs.cons rfl s2863.2 <|
    Table.Outs.cons rfl s2844.2 <|
    Table.Outs.cons rfl s2846.2 <|
    Table.Outs.cons rfl s2849.2 <|
    Table.Outs.cons rfl s2851.2 <|
    Table.Outs.cons rfl s2854.2 <|
    Table.Outs.cons rfl s2856.2 <|
    Table.Outs.cons rfl s2859.2 <|
    Table.Outs.cons rfl s2861.2 <|
    Table.Outs.nil

/-- The data registers before run `r2869`: those live at instruction 2868 and the ones its event
writes. -/
@[expose]
def M2869 : Table :=
  [(1658, .regB (.correction 1 1) 0), (1659, .regB (.correction 1 1) 1),
   (1892, .regC (.update 0 0 7) 0), (1893, .regC (.update 0 0 7) 1),
   (1894, .regC (.update 0 0 7) 2), (1895, .regC (.update 0 0 7) 3), (1896, .regA (.keyBlockT 7) 0),
   (1897, .regA (.keyBlockT 7) 1), (1898, .regA (.keyBlockT 7) 2), (1899, .regA (.keyBlockT 7) 3),
   (1900, .regC (.update 0 1 7) 0), (1901, .regC (.update 0 1 7) 1),
   (1902, .regC (.update 0 1 7) 2), (1903, .regC (.update 0 1 7) 3),
   (1904, .regC (.update 1 0 7) 0), (1905, .regC (.update 1 0 7) 1),
   (1906, .regC (.update 1 0 7) 2), (1907, .regC (.update 1 0 7) 3),
   (1908, .regC (.update 1 1 7) 0), (1909, .regC (.update 1 1 7) 1),
   (1910, .regC (.update 1 1 7) 2), (1911, .regC (.update 1 1 7) 3), (2029, .decay 7 0),
   (2030, .decay 7 1), (2118, .regC (.nextState 1 1 5) 3), (2119, .regC (.nextState 1 1 5) 2),
   (2120, .regC (.nextState 1 1 5) 1), (2121, .regC (.nextState 1 1 5) 0),
   (2122, .regC (.nextState 1 0 5) 3), (2123, .regC (.nextState 1 0 5) 2),
   (2124, .regC (.nextState 1 0 5) 1), (2125, .regC (.nextState 1 0 5) 0),
   (2126, .regC (.nextState 0 1 5) 3), (2127, .regC (.nextState 0 1 5) 2),
   (2128, .regC (.nextState 0 1 5) 1), (2129, .regC (.nextState 0 1 5) 0),
   (2130, .regC (.nextState 0 0 5) 3), (2131, .regC (.nextState 0 0 5) 2),
   (2132, .regC (.nextState 0 0 5) 1), (2133, .regC (.nextState 0 0 5) 0),
   (2134, .regC (.nextState 1 1 4) 3), (2135, .regC (.nextState 1 1 4) 2),
   (2136, .regC (.nextState 1 1 4) 1), (2137, .regC (.nextState 1 1 4) 0),
   (2138, .regC (.nextState 1 0 4) 3), (2139, .regC (.nextState 1 0 4) 2),
   (2140, .regC (.nextState 1 0 4) 1), (2141, .regC (.nextState 1 0 4) 0),
   (2142, .regC (.nextState 0 1 4) 3), (2143, .regC (.nextState 0 1 4) 2),
   (2144, .regC (.nextState 0 1 4) 1), (2145, .regC (.nextState 0 1 4) 0),
   (2146, .regC (.nextState 0 0 4) 3), (2147, .regC (.nextState 0 0 4) 2),
   (2148, .regC (.nextState 0 0 4) 1), (2149, .regC (.nextState 0 0 4) 0),
   (2150, .regC (.nextState 1 1 3) 3), (2151, .regC (.nextState 1 1 3) 2),
   (2152, .regC (.nextState 1 1 3) 1), (2153, .regC (.nextState 1 1 3) 0),
   (2154, .regC (.nextState 1 0 3) 3), (2155, .regC (.nextState 1 0 3) 2),
   (2156, .regC (.nextState 1 0 3) 1), (2157, .regC (.nextState 1 0 3) 0),
   (2158, .regC (.nextState 0 1 3) 3), (2159, .regC (.nextState 0 1 3) 2),
   (2160, .regC (.nextState 0 1 3) 1), (2161, .regC (.nextState 0 1 3) 0),
   (2162, .regC (.nextState 0 0 3) 3), (2163, .regC (.nextState 0 0 3) 2),
   (2164, .regC (.nextState 0 0 3) 1), (2165, .regC (.nextState 0 0 3) 0),
   (2166, .regC (.nextState 1 1 2) 3), (2167, .regC (.nextState 1 1 2) 2),
   (2168, .regC (.nextState 1 1 2) 1), (2169, .regC (.nextState 1 1 2) 0),
   (2170, .regC (.nextState 1 0 2) 3), (2171, .regC (.nextState 1 0 2) 2),
   (2172, .regC (.nextState 1 0 2) 1), (2173, .regC (.nextState 1 0 2) 0),
   (2174, .regC (.nextState 0 1 2) 3), (2175, .regC (.nextState 0 1 2) 2),
   (2176, .regC (.nextState 0 1 2) 1), (2177, .regC (.nextState 0 1 2) 0),
   (2178, .regC (.nextState 0 0 2) 3), (2179, .regC (.nextState 0 0 2) 2),
   (2180, .regC (.nextState 0 0 2) 1), (2181, .regC (.nextState 0 0 2) 0),
   (2182, .regC (.nextState 1 1 1) 3), (2183, .regC (.nextState 1 1 1) 2),
   (2184, .regC (.nextState 1 1 1) 1), (2185, .regC (.nextState 1 1 1) 0),
   (2186, .regC (.nextState 1 0 1) 3), (2187, .regC (.nextState 1 0 1) 2),
   (2188, .regC (.nextState 1 0 1) 1), (2189, .regC (.nextState 1 0 1) 0),
   (2190, .regC (.nextState 0 1 1) 3), (2191, .regC (.nextState 0 1 1) 2),
   (2192, .regC (.nextState 0 1 1) 1), (2193, .regC (.nextState 0 1 1) 0),
   (2194, .regC (.nextState 0 0 1) 3), (2195, .regC (.nextState 0 0 1) 2),
   (2196, .regC (.nextState 0 0 1) 1), (2197, .regC (.nextState 0 0 1) 0),
   (2198, .regC (.nextState 1 1 0) 3), (2199, .regC (.nextState 1 1 0) 2),
   (2200, .regC (.nextState 1 1 0) 1), (2201, .regC (.nextState 1 1 0) 0),
   (2202, .regC (.nextState 1 0 0) 3), (2203, .regC (.nextState 1 0 0) 2),
   (2204, .regC (.nextState 1 0 0) 1), (2205, .regC (.nextState 1 0 0) 0),
   (2206, .regC (.nextState 0 1 0) 3), (2207, .regC (.nextState 0 1 0) 2),
   (2208, .regC (.nextState 0 1 0) 1), (2209, .regC (.nextState 0 1 0) 0),
   (2210, .regC (.nextState 0 0 0) 3), (2211, .regC (.nextState 0 0 0) 2),
   (2212, .regC (.nextState 0 0 0) 1), (2213, .regC (.nextState 0 0 0) 0),
   (2214, .regC (.nextState 0 0 6) 0), (2215, .regC (.nextState 0 0 6) 1),
   (2216, .regC (.nextState 0 0 6) 2), (2217, .regC (.nextState 0 0 6) 3),
   (2218, .regC (.nextState 0 1 6) 0), (2219, .regC (.nextState 0 1 6) 1),
   (2220, .regC (.nextState 0 1 6) 2), (2221, .regC (.nextState 0 1 6) 3),
   (2222, .regC (.nextState 1 0 6) 0), (2223, .regC (.nextState 1 0 6) 1),
   (2224, .regC (.nextState 1 0 6) 2), (2225, .regC (.nextState 1 0 6) 3),
   (2226, .regC (.nextState 1 1 6) 0), (2227, .regC (.nextState 1 1 6) 1),
   (2228, .regC (.nextState 1 1 6) 2), (2229, .regC (.nextState 1 1 6) 3), (2230, .carry 7 0 0 0),
   (2231, .carry 7 0 0 1), (2232, .carry 7 0 0 2), (2233, .carry 7 0 0 3), (2234, .carry 7 0 1 0),
   (2235, .carry 7 0 1 1), (2236, .carry 7 0 1 2), (2237, .carry 7 0 1 3), (2238, .carry 7 1 0 0),
   (2239, .carry 7 1 0 1), (2240, .carry 7 1 0 2), (2241, .carry 7 1 0 3), (2242, .carry 7 1 1 0),
   (2243, .carry 7 1 1 1), (2244, .carry 7 1 1 2), (2245, .carry 7 1 1 3)]

/-- The registers that run `r2869` reads, with their forms before it. -/
@[expose]
def I2869 : Table :=
  [(1892, .regC (.update 0 0 7) 0), (1893, .regC (.update 0 0 7) 1),
   (1894, .regC (.update 0 0 7) 2), (1895, .regC (.update 0 0 7) 3),
   (1900, .regC (.update 0 1 7) 0), (1901, .regC (.update 0 1 7) 1),
   (1902, .regC (.update 0 1 7) 2), (1903, .regC (.update 0 1 7) 3), (2029, .decay 7 0),
   (2030, .decay 7 1), (2230, .carry 7 0 0 0), (2231, .carry 7 0 0 1), (2232, .carry 7 0 0 2),
   (2233, .carry 7 0 0 3), (2234, .carry 7 0 1 0), (2235, .carry 7 0 1 1), (2236, .carry 7 0 1 2),
   (2237, .carry 7 0 1 3)]

/-- The registers that run `r2869` leaves, with their forms. -/
@[expose]
def O2869 : Table :=
  [(1912, .rowPair (.nextState 0 0 7) 0), (1913, .rowPair (.nextState 0 0 7) 1),
   (1914, .rowPair (.nextState 0 1 7) 0), (1915, .rowPair (.nextState 0 1 7) 1),
   (2230, .regC (.nextState 0 0 7) 0), (2231, .regC (.nextState 0 0 7) 1),
   (2232, .regC (.nextState 0 0 7) 2), (2233, .regC (.nextState 0 0 7) 3),
   (2234, .regC (.nextState 0 1 7) 0), (2235, .regC (.nextState 0 1 7) 1),
   (2236, .regC (.nextState 0 1 7) 2), (2237, .regC (.nextState 0 1 7) 3)]

/-- **Run `r2869`** (20 instructions from 2869): on inputs that hold their forms no instruction
faults, and the registers it leaves hold theirs. -/
theorem r2869_spec {x : Inputs} {w l : ℕ} (hl : l < 32) {V : ℕ → Value}
    (h : Table.Holds I2869 x w l V) :
    Run.r2869_cond V ∧ Table.Outs x w l (Run.r2869_facts2 V) O2869 := by
  have s2869 : _ ∧ (Form.regC (.nextState 0 0 7) 0).Holds x w l (Run.r2869_v2869 V) :=
    Fx.fma (m := 7) (bi := 0) (q := 0) (r := 0) (e := 0) rfl
      (h.get (r := 2230) (f := .carry 7 0 0 0) (by decide))
      (h.get (r := 2029) (f := .decay 7 0) (by decide))
      (h.get (r := 1892) (f := .regC (.update 0 0 7) 0) (by decide))
  have s2870 : _ ∧ (Form.narrowC (.nextState 0 0 7) 0).Holds x w l (Run.r2869_v2870 V) :=
    Fx.narrow (M := .nextState 0 0 7) (r := 0) s2869.2
  have s2871 : _ ∧ (Form.regC (.nextState 0 0 7) 1).Holds x w l (Run.r2869_v2871 V) :=
    Fx.fma (m := 7) (bi := 0) (q := 0) (r := 1) (e := 0) rfl
      (h.get (r := 2231) (f := .carry 7 0 0 1) (by decide))
      (h.get (r := 2029) (f := .decay 7 0) (by decide))
      (h.get (r := 1893) (f := .regC (.update 0 0 7) 1) (by decide))
  have s2872 : _ ∧ (Form.narrowC (.nextState 0 0 7) 1).Holds x w l (Run.r2869_v2872 V) :=
    Fx.narrow (M := .nextState 0 0 7) (r := 1) s2871.2
  have s2873 : _ ∧ (Form.rowPair (.nextState 0 0 7) 0).Holds x w l (Run.r2869_v2873 V) :=
    Fx.pack (M := .nextState 0 0 7) (p := 0) s2870.2 s2872.2
  have s2874 : _ ∧ (Form.regC (.nextState 0 0 7) 2).Holds x w l (Run.r2869_v2874 V) :=
    Fx.fma (m := 7) (bi := 0) (q := 0) (r := 2) (e := 1) rfl
      (h.get (r := 2232) (f := .carry 7 0 0 2) (by decide))
      (h.get (r := 2030) (f := .decay 7 1) (by decide))
      (h.get (r := 1894) (f := .regC (.update 0 0 7) 2) (by decide))
  have s2875 : _ ∧ (Form.narrowC (.nextState 0 0 7) 2).Holds x w l (Run.r2869_v2875 V) :=
    Fx.narrow (M := .nextState 0 0 7) (r := 2) s2874.2
  have s2876 : _ ∧ (Form.regC (.nextState 0 0 7) 3).Holds x w l (Run.r2869_v2876 V) :=
    Fx.fma (m := 7) (bi := 0) (q := 0) (r := 3) (e := 1) rfl
      (h.get (r := 2233) (f := .carry 7 0 0 3) (by decide))
      (h.get (r := 2030) (f := .decay 7 1) (by decide))
      (h.get (r := 1895) (f := .regC (.update 0 0 7) 3) (by decide))
  have s2877 : _ ∧ (Form.narrowC (.nextState 0 0 7) 3).Holds x w l (Run.r2869_v2877 V) :=
    Fx.narrow (M := .nextState 0 0 7) (r := 3) s2876.2
  have s2878 : _ ∧ (Form.rowPair (.nextState 0 0 7) 1).Holds x w l (Run.r2869_v2878 V) :=
    Fx.pack (M := .nextState 0 0 7) (p := 1) s2875.2 s2877.2
  have s2879 : _ ∧ (Form.regC (.nextState 0 1 7) 0).Holds x w l (Run.r2869_v2879 V) :=
    Fx.fma (m := 7) (bi := 0) (q := 1) (r := 0) (e := 0) rfl
      (h.get (r := 2234) (f := .carry 7 0 1 0) (by decide))
      (h.get (r := 2029) (f := .decay 7 0) (by decide))
      (h.get (r := 1900) (f := .regC (.update 0 1 7) 0) (by decide))
  have s2880 : _ ∧ (Form.narrowC (.nextState 0 1 7) 0).Holds x w l (Run.r2869_v2880 V) :=
    Fx.narrow (M := .nextState 0 1 7) (r := 0) s2879.2
  have s2881 : _ ∧ (Form.regC (.nextState 0 1 7) 1).Holds x w l (Run.r2869_v2881 V) :=
    Fx.fma (m := 7) (bi := 0) (q := 1) (r := 1) (e := 0) rfl
      (h.get (r := 2235) (f := .carry 7 0 1 1) (by decide))
      (h.get (r := 2029) (f := .decay 7 0) (by decide))
      (h.get (r := 1901) (f := .regC (.update 0 1 7) 1) (by decide))
  have s2882 : _ ∧ (Form.narrowC (.nextState 0 1 7) 1).Holds x w l (Run.r2869_v2882 V) :=
    Fx.narrow (M := .nextState 0 1 7) (r := 1) s2881.2
  have s2883 : _ ∧ (Form.rowPair (.nextState 0 1 7) 0).Holds x w l (Run.r2869_v2883 V) :=
    Fx.pack (M := .nextState 0 1 7) (p := 0) s2880.2 s2882.2
  have s2884 : _ ∧ (Form.regC (.nextState 0 1 7) 2).Holds x w l (Run.r2869_v2884 V) :=
    Fx.fma (m := 7) (bi := 0) (q := 1) (r := 2) (e := 1) rfl
      (h.get (r := 2236) (f := .carry 7 0 1 2) (by decide))
      (h.get (r := 2030) (f := .decay 7 1) (by decide))
      (h.get (r := 1902) (f := .regC (.update 0 1 7) 2) (by decide))
  have s2885 : _ ∧ (Form.narrowC (.nextState 0 1 7) 2).Holds x w l (Run.r2869_v2885 V) :=
    Fx.narrow (M := .nextState 0 1 7) (r := 2) s2884.2
  have s2886 : _ ∧ (Form.regC (.nextState 0 1 7) 3).Holds x w l (Run.r2869_v2886 V) :=
    Fx.fma (m := 7) (bi := 0) (q := 1) (r := 3) (e := 1) rfl
      (h.get (r := 2237) (f := .carry 7 0 1 3) (by decide))
      (h.get (r := 2030) (f := .decay 7 1) (by decide))
      (h.get (r := 1903) (f := .regC (.update 0 1 7) 3) (by decide))
  have s2887 : _ ∧ (Form.narrowC (.nextState 0 1 7) 3).Holds x w l (Run.r2869_v2887 V) :=
    Fx.narrow (M := .nextState 0 1 7) (r := 3) s2886.2
  have s2888 : _ ∧ (Form.rowPair (.nextState 0 1 7) 1).Holds x w l (Run.r2869_v2888 V) :=
    Fx.pack (M := .nextState 0 1 7) (p := 1) s2885.2 s2887.2
  have hc : Run.r2869_cond V := by
    unfold Run.r2869_cond
    repeat' apply And.intro
    any_goals exact True.intro
    exacts [s2869.1, s2870.1, s2871.1, s2872.1, s2873.1, s2874.1, s2875.1, s2876.1, s2877.1,
      s2878.1, s2879.1, s2880.1, s2881.1, s2882.1, s2883.1, s2884.1, s2885.1, s2886.1, s2887.1,
      s2888.1]
  refine ⟨hc, ?_⟩
  exact
    Table.Outs.cons rfl s2873.2 <|
    Table.Outs.cons rfl s2878.2 <|
    Table.Outs.cons rfl s2883.2 <|
    Table.Outs.cons rfl s2888.2 <|
    Table.Outs.cons rfl s2869.2 <|
    Table.Outs.cons rfl s2871.2 <|
    Table.Outs.cons rfl s2874.2 <|
    Table.Outs.cons rfl s2876.2 <|
    Table.Outs.cons rfl s2879.2 <|
    Table.Outs.cons rfl s2881.2 <|
    Table.Outs.cons rfl s2884.2 <|
    Table.Outs.cons rfl s2886.2 <|
    Table.Outs.nil

/-- The data registers before run `r2890`: those live at instruction 2889 and the ones its event
writes. -/
@[expose]
def M2890 : Table :=
  [(1904, .regC (.update 1 0 7) 0), (1905, .regC (.update 1 0 7) 1),
   (1906, .regC (.update 1 0 7) 2), (1907, .regC (.update 1 0 7) 3),
   (1908, .regC (.update 1 1 7) 0), (1909, .regC (.update 1 1 7) 1),
   (1910, .regC (.update 1 1 7) 2), (1911, .regC (.update 1 1 7) 3),
   (1912, .rowPair (.nextState 0 0 7) 0), (1913, .rowPair (.nextState 0 0 7) 1),
   (1914, .rowPair (.nextState 0 1 7) 0), (1915, .rowPair (.nextState 0 1 7) 1), (2029, .decay 7 0),
   (2030, .decay 7 1), (2118, .regC (.nextState 1 1 5) 3), (2119, .regC (.nextState 1 1 5) 2),
   (2120, .regC (.nextState 1 1 5) 1), (2121, .regC (.nextState 1 1 5) 0),
   (2122, .regC (.nextState 1 0 5) 3), (2123, .regC (.nextState 1 0 5) 2),
   (2124, .regC (.nextState 1 0 5) 1), (2125, .regC (.nextState 1 0 5) 0),
   (2126, .regC (.nextState 0 1 5) 3), (2127, .regC (.nextState 0 1 5) 2),
   (2128, .regC (.nextState 0 1 5) 1), (2129, .regC (.nextState 0 1 5) 0),
   (2130, .regC (.nextState 0 0 5) 3), (2131, .regC (.nextState 0 0 5) 2),
   (2132, .regC (.nextState 0 0 5) 1), (2133, .regC (.nextState 0 0 5) 0),
   (2134, .regC (.nextState 1 1 4) 3), (2135, .regC (.nextState 1 1 4) 2),
   (2136, .regC (.nextState 1 1 4) 1), (2137, .regC (.nextState 1 1 4) 0),
   (2138, .regC (.nextState 1 0 4) 3), (2139, .regC (.nextState 1 0 4) 2),
   (2140, .regC (.nextState 1 0 4) 1), (2141, .regC (.nextState 1 0 4) 0),
   (2142, .regC (.nextState 0 1 4) 3), (2143, .regC (.nextState 0 1 4) 2),
   (2144, .regC (.nextState 0 1 4) 1), (2145, .regC (.nextState 0 1 4) 0),
   (2146, .regC (.nextState 0 0 4) 3), (2147, .regC (.nextState 0 0 4) 2),
   (2148, .regC (.nextState 0 0 4) 1), (2149, .regC (.nextState 0 0 4) 0),
   (2150, .regC (.nextState 1 1 3) 3), (2151, .regC (.nextState 1 1 3) 2),
   (2152, .regC (.nextState 1 1 3) 1), (2153, .regC (.nextState 1 1 3) 0),
   (2154, .regC (.nextState 1 0 3) 3), (2155, .regC (.nextState 1 0 3) 2),
   (2156, .regC (.nextState 1 0 3) 1), (2157, .regC (.nextState 1 0 3) 0),
   (2158, .regC (.nextState 0 1 3) 3), (2159, .regC (.nextState 0 1 3) 2),
   (2160, .regC (.nextState 0 1 3) 1), (2161, .regC (.nextState 0 1 3) 0),
   (2162, .regC (.nextState 0 0 3) 3), (2163, .regC (.nextState 0 0 3) 2),
   (2164, .regC (.nextState 0 0 3) 1), (2165, .regC (.nextState 0 0 3) 0),
   (2166, .regC (.nextState 1 1 2) 3), (2167, .regC (.nextState 1 1 2) 2),
   (2168, .regC (.nextState 1 1 2) 1), (2169, .regC (.nextState 1 1 2) 0),
   (2170, .regC (.nextState 1 0 2) 3), (2171, .regC (.nextState 1 0 2) 2),
   (2172, .regC (.nextState 1 0 2) 1), (2173, .regC (.nextState 1 0 2) 0),
   (2174, .regC (.nextState 0 1 2) 3), (2175, .regC (.nextState 0 1 2) 2),
   (2176, .regC (.nextState 0 1 2) 1), (2177, .regC (.nextState 0 1 2) 0),
   (2178, .regC (.nextState 0 0 2) 3), (2179, .regC (.nextState 0 0 2) 2),
   (2180, .regC (.nextState 0 0 2) 1), (2181, .regC (.nextState 0 0 2) 0),
   (2182, .regC (.nextState 1 1 1) 3), (2183, .regC (.nextState 1 1 1) 2),
   (2184, .regC (.nextState 1 1 1) 1), (2185, .regC (.nextState 1 1 1) 0),
   (2186, .regC (.nextState 1 0 1) 3), (2187, .regC (.nextState 1 0 1) 2),
   (2188, .regC (.nextState 1 0 1) 1), (2189, .regC (.nextState 1 0 1) 0),
   (2190, .regC (.nextState 0 1 1) 3), (2191, .regC (.nextState 0 1 1) 2),
   (2192, .regC (.nextState 0 1 1) 1), (2193, .regC (.nextState 0 1 1) 0),
   (2194, .regC (.nextState 0 0 1) 3), (2195, .regC (.nextState 0 0 1) 2),
   (2196, .regC (.nextState 0 0 1) 1), (2197, .regC (.nextState 0 0 1) 0),
   (2198, .regC (.nextState 1 1 0) 3), (2199, .regC (.nextState 1 1 0) 2),
   (2200, .regC (.nextState 1 1 0) 1), (2201, .regC (.nextState 1 1 0) 0),
   (2202, .regC (.nextState 1 0 0) 3), (2203, .regC (.nextState 1 0 0) 2),
   (2204, .regC (.nextState 1 0 0) 1), (2205, .regC (.nextState 1 0 0) 0),
   (2206, .regC (.nextState 0 1 0) 3), (2207, .regC (.nextState 0 1 0) 2),
   (2208, .regC (.nextState 0 1 0) 1), (2209, .regC (.nextState 0 1 0) 0),
   (2210, .regC (.nextState 0 0 0) 3), (2211, .regC (.nextState 0 0 0) 2),
   (2212, .regC (.nextState 0 0 0) 1), (2213, .regC (.nextState 0 0 0) 0),
   (2214, .regC (.nextState 0 0 6) 0), (2215, .regC (.nextState 0 0 6) 1),
   (2216, .regC (.nextState 0 0 6) 2), (2217, .regC (.nextState 0 0 6) 3),
   (2218, .regC (.nextState 0 1 6) 0), (2219, .regC (.nextState 0 1 6) 1),
   (2220, .regC (.nextState 0 1 6) 2), (2221, .regC (.nextState 0 1 6) 3),
   (2222, .regC (.nextState 1 0 6) 0), (2223, .regC (.nextState 1 0 6) 1),
   (2224, .regC (.nextState 1 0 6) 2), (2225, .regC (.nextState 1 0 6) 3),
   (2226, .regC (.nextState 1 1 6) 0), (2227, .regC (.nextState 1 1 6) 1),
   (2228, .regC (.nextState 1 1 6) 2), (2229, .regC (.nextState 1 1 6) 3),
   (2230, .regC (.nextState 0 0 7) 0), (2231, .regC (.nextState 0 0 7) 1),
   (2232, .regC (.nextState 0 0 7) 2), (2233, .regC (.nextState 0 0 7) 3),
   (2234, .regC (.nextState 0 1 7) 0), (2235, .regC (.nextState 0 1 7) 1),
   (2236, .regC (.nextState 0 1 7) 2), (2237, .regC (.nextState 0 1 7) 3), (2238, .carry 7 1 0 0),
   (2239, .carry 7 1 0 1), (2240, .carry 7 1 0 2), (2241, .carry 7 1 0 3), (2242, .carry 7 1 1 0),
   (2243, .carry 7 1 1 1), (2244, .carry 7 1 1 2), (2245, .carry 7 1 1 3)]

/-- The registers that run `r2890` reads, with their forms before it. -/
@[expose]
def I2890 : Table :=
  [(1904, .regC (.update 1 0 7) 0), (1905, .regC (.update 1 0 7) 1),
   (1906, .regC (.update 1 0 7) 2), (1907, .regC (.update 1 0 7) 3),
   (1908, .regC (.update 1 1 7) 0), (1909, .regC (.update 1 1 7) 1),
   (1910, .regC (.update 1 1 7) 2), (1911, .regC (.update 1 1 7) 3), (2029, .decay 7 0),
   (2030, .decay 7 1), (2238, .carry 7 1 0 0), (2239, .carry 7 1 0 1), (2240, .carry 7 1 0 2),
   (2241, .carry 7 1 0 3), (2242, .carry 7 1 1 0), (2243, .carry 7 1 1 1), (2244, .carry 7 1 1 2),
   (2245, .carry 7 1 1 3)]

/-- The registers that run `r2890` leaves, with their forms. -/
@[expose]
def O2890 : Table :=
  [(1917, .rowPair (.nextState 1 0 7) 0), (1918, .rowPair (.nextState 1 0 7) 1),
   (1919, .rowPair (.nextState 1 1 7) 0), (1920, .rowPair (.nextState 1 1 7) 1),
   (2238, .regC (.nextState 1 0 7) 0), (2239, .regC (.nextState 1 0 7) 1),
   (2240, .regC (.nextState 1 0 7) 2), (2241, .regC (.nextState 1 0 7) 3),
   (2242, .regC (.nextState 1 1 7) 0), (2243, .regC (.nextState 1 1 7) 1),
   (2244, .regC (.nextState 1 1 7) 2), (2245, .regC (.nextState 1 1 7) 3)]

/-- **Run `r2890`** (20 instructions from 2890): on inputs that hold their forms no instruction
faults, and the registers it leaves hold theirs. -/
theorem r2890_spec {x : Inputs} {w l : ℕ} (hl : l < 32) {V : ℕ → Value}
    (h : Table.Holds I2890 x w l V) :
    Run.r2890_cond V ∧ Table.Outs x w l (Run.r2890_facts2 V) O2890 := by
  have s2890 : _ ∧ (Form.regC (.nextState 1 0 7) 0).Holds x w l (Run.r2890_v2890 V) :=
    Fx.fma (m := 7) (bi := 1) (q := 0) (r := 0) (e := 0) rfl
      (h.get (r := 2238) (f := .carry 7 1 0 0) (by decide))
      (h.get (r := 2029) (f := .decay 7 0) (by decide))
      (h.get (r := 1904) (f := .regC (.update 1 0 7) 0) (by decide))
  have s2891 : _ ∧ (Form.narrowC (.nextState 1 0 7) 0).Holds x w l (Run.r2890_v2891 V) :=
    Fx.narrow (M := .nextState 1 0 7) (r := 0) s2890.2
  have s2892 : _ ∧ (Form.regC (.nextState 1 0 7) 1).Holds x w l (Run.r2890_v2892 V) :=
    Fx.fma (m := 7) (bi := 1) (q := 0) (r := 1) (e := 0) rfl
      (h.get (r := 2239) (f := .carry 7 1 0 1) (by decide))
      (h.get (r := 2029) (f := .decay 7 0) (by decide))
      (h.get (r := 1905) (f := .regC (.update 1 0 7) 1) (by decide))
  have s2893 : _ ∧ (Form.narrowC (.nextState 1 0 7) 1).Holds x w l (Run.r2890_v2893 V) :=
    Fx.narrow (M := .nextState 1 0 7) (r := 1) s2892.2
  have s2894 : _ ∧ (Form.rowPair (.nextState 1 0 7) 0).Holds x w l (Run.r2890_v2894 V) :=
    Fx.pack (M := .nextState 1 0 7) (p := 0) s2891.2 s2893.2
  have s2895 : _ ∧ (Form.regC (.nextState 1 0 7) 2).Holds x w l (Run.r2890_v2895 V) :=
    Fx.fma (m := 7) (bi := 1) (q := 0) (r := 2) (e := 1) rfl
      (h.get (r := 2240) (f := .carry 7 1 0 2) (by decide))
      (h.get (r := 2030) (f := .decay 7 1) (by decide))
      (h.get (r := 1906) (f := .regC (.update 1 0 7) 2) (by decide))
  have s2896 : _ ∧ (Form.narrowC (.nextState 1 0 7) 2).Holds x w l (Run.r2890_v2896 V) :=
    Fx.narrow (M := .nextState 1 0 7) (r := 2) s2895.2
  have s2897 : _ ∧ (Form.regC (.nextState 1 0 7) 3).Holds x w l (Run.r2890_v2897 V) :=
    Fx.fma (m := 7) (bi := 1) (q := 0) (r := 3) (e := 1) rfl
      (h.get (r := 2241) (f := .carry 7 1 0 3) (by decide))
      (h.get (r := 2030) (f := .decay 7 1) (by decide))
      (h.get (r := 1907) (f := .regC (.update 1 0 7) 3) (by decide))
  have s2898 : _ ∧ (Form.narrowC (.nextState 1 0 7) 3).Holds x w l (Run.r2890_v2898 V) :=
    Fx.narrow (M := .nextState 1 0 7) (r := 3) s2897.2
  have s2899 : _ ∧ (Form.rowPair (.nextState 1 0 7) 1).Holds x w l (Run.r2890_v2899 V) :=
    Fx.pack (M := .nextState 1 0 7) (p := 1) s2896.2 s2898.2
  have s2900 : _ ∧ (Form.regC (.nextState 1 1 7) 0).Holds x w l (Run.r2890_v2900 V) :=
    Fx.fma (m := 7) (bi := 1) (q := 1) (r := 0) (e := 0) rfl
      (h.get (r := 2242) (f := .carry 7 1 1 0) (by decide))
      (h.get (r := 2029) (f := .decay 7 0) (by decide))
      (h.get (r := 1908) (f := .regC (.update 1 1 7) 0) (by decide))
  have s2901 : _ ∧ (Form.narrowC (.nextState 1 1 7) 0).Holds x w l (Run.r2890_v2901 V) :=
    Fx.narrow (M := .nextState 1 1 7) (r := 0) s2900.2
  have s2902 : _ ∧ (Form.regC (.nextState 1 1 7) 1).Holds x w l (Run.r2890_v2902 V) :=
    Fx.fma (m := 7) (bi := 1) (q := 1) (r := 1) (e := 0) rfl
      (h.get (r := 2243) (f := .carry 7 1 1 1) (by decide))
      (h.get (r := 2029) (f := .decay 7 0) (by decide))
      (h.get (r := 1909) (f := .regC (.update 1 1 7) 1) (by decide))
  have s2903 : _ ∧ (Form.narrowC (.nextState 1 1 7) 1).Holds x w l (Run.r2890_v2903 V) :=
    Fx.narrow (M := .nextState 1 1 7) (r := 1) s2902.2
  have s2904 : _ ∧ (Form.rowPair (.nextState 1 1 7) 0).Holds x w l (Run.r2890_v2904 V) :=
    Fx.pack (M := .nextState 1 1 7) (p := 0) s2901.2 s2903.2
  have s2905 : _ ∧ (Form.regC (.nextState 1 1 7) 2).Holds x w l (Run.r2890_v2905 V) :=
    Fx.fma (m := 7) (bi := 1) (q := 1) (r := 2) (e := 1) rfl
      (h.get (r := 2244) (f := .carry 7 1 1 2) (by decide))
      (h.get (r := 2030) (f := .decay 7 1) (by decide))
      (h.get (r := 1910) (f := .regC (.update 1 1 7) 2) (by decide))
  have s2906 : _ ∧ (Form.narrowC (.nextState 1 1 7) 2).Holds x w l (Run.r2890_v2906 V) :=
    Fx.narrow (M := .nextState 1 1 7) (r := 2) s2905.2
  have s2907 : _ ∧ (Form.regC (.nextState 1 1 7) 3).Holds x w l (Run.r2890_v2907 V) :=
    Fx.fma (m := 7) (bi := 1) (q := 1) (r := 3) (e := 1) rfl
      (h.get (r := 2245) (f := .carry 7 1 1 3) (by decide))
      (h.get (r := 2030) (f := .decay 7 1) (by decide))
      (h.get (r := 1911) (f := .regC (.update 1 1 7) 3) (by decide))
  have s2908 : _ ∧ (Form.narrowC (.nextState 1 1 7) 3).Holds x w l (Run.r2890_v2908 V) :=
    Fx.narrow (M := .nextState 1 1 7) (r := 3) s2907.2
  have s2909 : _ ∧ (Form.rowPair (.nextState 1 1 7) 1).Holds x w l (Run.r2890_v2909 V) :=
    Fx.pack (M := .nextState 1 1 7) (p := 1) s2906.2 s2908.2
  have hc : Run.r2890_cond V := by
    unfold Run.r2890_cond
    repeat' apply And.intro
    any_goals exact True.intro
    exacts [s2890.1, s2891.1, s2892.1, s2893.1, s2894.1, s2895.1, s2896.1, s2897.1, s2898.1,
      s2899.1, s2900.1, s2901.1, s2902.1, s2903.1, s2904.1, s2905.1, s2906.1, s2907.1, s2908.1,
      s2909.1]
  refine ⟨hc, ?_⟩
  exact
    Table.Outs.cons rfl s2894.2 <|
    Table.Outs.cons rfl s2899.2 <|
    Table.Outs.cons rfl s2904.2 <|
    Table.Outs.cons rfl s2909.2 <|
    Table.Outs.cons rfl s2890.2 <|
    Table.Outs.cons rfl s2892.2 <|
    Table.Outs.cons rfl s2895.2 <|
    Table.Outs.cons rfl s2897.2 <|
    Table.Outs.cons rfl s2900.2 <|
    Table.Outs.cons rfl s2902.2 <|
    Table.Outs.cons rfl s2905.2 <|
    Table.Outs.cons rfl s2907.2 <|
    Table.Outs.nil

end

end PTX.Kernels.FlashKdaFwd.Proof.Values.Gen

end

section

/-! # The steps of the value induction, ordinal by ordinal (generated)

For each matrix ordinal `n` of a tile (0 to 181): `mstep_n`, the step across the matrix event
(from the invariant of the 32 lanes at the event to the invariant of a lane after it, with the
lane alive), and `lpts_n`, what holds at each program point of a lane that has made `n` matrix
events of its tile (`PtLocal`: the step across its next event when that is no matrix event,
given that a row read returns a row of the tile, and at a matrix point that only its matrix
event occurs). Each is an application of a lemma of
`Proof/Values/Induction.lean` to the site's instruction (`Flow.code_<pc>`), its registers, its
matrices, the machine's transition (`next_<site>`, `after_<site>`) and, where a run of scalar
instructions follows, its specification (`r<pc>_spec` of `Gen/Runs.lean`). `mops_n` is the
statement of `DirectFacts.mmaOperands` for the instances of ordinal `n` (`MmaClaim`: real
operands at an `mma.sync`, no instance at the other matrix instructions). `mstep`, `lpts` and
`mops` dispatch on the ordinal. -/

namespace PTX.Kernels.FlashKdaFwd.Proof.Values.Gen
open PTX PTX.PCC PTX.Kernels.FlashKdaFwd.Frame PTX.WarpMatrix
open PTX.Kernels.FlashKdaFwd.Proof.Thread
open PTX.Kernels.FlashKdaFwd.Math.Fragments

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}

-- Every step has the same signature, whether its proof reads all of it or not; a transition
-- is closed by `rfl` where rewriting has not closed it already.
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-- Ordinal 0 (instruction 2194): A operand: k_decayed[:, keys 0..15]. -/
theorem mstep_0 (F : Followed L mem0 X) (R : ComputeRef P L X) (E : LoopExit P L X)
    {w0 w N : ℕ} (W : Warp L w0) (hw : w < 4) (hN : N % 182 = 0) {xs : ℕ → Inputs}
    (hch : ∀ l < 32, Chain xs (tileCount P L (w0 + l))) (IH : Val (L := L) xs w X w0 N)
    {l k : ℕ} (hl : l < 32) (hk : X.MatrixK (w0 + l, k) N) :
    (∃ d', stateAt (code L) X (w0 + l) (k + 1) = some (some d')) ∧
      ValAt (L := L) xs w X w0 l (k + 1) :=
  load_step F R E W hN (by decide) (j := 0) rfl (cert_code% 2194) rfl rfl rfl
    (T := T2194) (ip := 1) (by decide) rfl
    (ds := [1162, 1163, 1164, 1165]) (by decide) rfl (after := after_matrixLoadMx_0)
    (fun g d row own recv vs hs hv => by
      obtain ⟨s, dw, dp, dx⟩ := d
      cases hs
      rw [next_matrixLoadMx_0]
      simp only [hv])
    (fun _ _ _ => rfl)
    (q' := (.rd 1, T2196)) (pts_mem (ip := 0) rfl)
    (fun _ _ _ _ _ => rfl) (by kernel_rfl) IH hl hk

/-- Ordinal 1 (instruction 2196): A operand: q_decayed[:, keys 0..15]. -/
theorem mstep_1 (F : Followed L mem0 X) (R : ComputeRef P L X) (E : LoopExit P L X)
    {w0 w N : ℕ} (W : Warp L w0) (hw : w < 4) (hN : N % 182 = 1) {xs : ℕ → Inputs}
    (hch : ∀ l < 32, Chain xs (tileCount P L (w0 + l))) (IH : Val (L := L) xs w X w0 N)
    {l k : ℕ} (hl : l < 32) (hk : X.MatrixK (w0 + l, k) N) :
    (∃ d', stateAt (code L) X (w0 + l) (k + 1) = some (some d')) ∧
      ValAt (L := L) xs w X w0 l (k + 1) :=
  load_step F R E W hN (by decide) (j := 1) rfl (cert_code% 2196) rfl rfl rfl
    (T := T2196) (ip := 1) (by decide) rfl
    (ds := [1171, 1172, 1173, 1174]) (by decide) rfl (after := after_matrixLoadMx_1)
    (fun g d row own recv vs hs hv => by
      obtain ⟨s, dw, dp, dx⟩ := d
      cases hs
      rw [next_matrixLoadMx_1]
      simp only [hv])
    (fun _ _ _ => rfl)
    (q' := (.rd 2, T2197)) (pts_mem (ip := 0) rfl)
    (fun _ _ _ _ _ => rfl) (by kernel_rfl) IH hl hk

/-- Ordinal 2 (instruction 2197): B operands: state copy[keys 0..15][block 2w+0, columns 0..7] and
state copy[keys 0..15][block 2w+0, columns 8..15]. -/
theorem mstep_2 (F : Followed L mem0 X) (R : ComputeRef P L X) (E : LoopExit P L X)
    {w0 w N : ℕ} (W : Warp L w0) (hw : w < 4) (hN : N % 182 = 2) {xs : ℕ → Inputs}
    (hch : ∀ l < 32, Chain xs (tileCount P L (w0 + l))) (IH : Val (L := L) xs w X w0 N)
    {l k : ℕ} (hl : l < 32) (hk : X.MatrixK (w0 + l, k) N) :
    (∃ d', stateAt (code L) X (w0 + l) (k + 1) = some (some d')) ∧
      ValAt (L := L) xs w X w0 l (k + 1) :=
  load_step F R E W hN (by decide) (j := 2) rfl (cert_code% 2197) rfl rfl rfl
    (T := T2197) (ip := 1) (by decide) rfl
    (ds := [1166, 1167, 1169, 1170]) (by decide) rfl (after := after_matrixLoadMx_2)
    (fun g d row own recv vs hs hv => by
      obtain ⟨s, dw, dp, dx⟩ := d
      cases hs
      rw [next_matrixLoadMx_2]
      simp only [hv])
    (fun _ _ _ => rfl)
    (q' := (.rd 3, T2198)) (pts_mem (ip := 0) rfl)
    (fun _ _ _ _ _ => rfl) (by kernel_rfl) IH hl hk

/-- Ordinal 3 (instruction 2198): B operands: state copy[keys 0..15][block 2w+1, columns 0..7] and
state copy[keys 0..15][block 2w+1, columns 8..15]. -/
theorem mstep_3 (F : Followed L mem0 X) (R : ComputeRef P L X) (E : LoopExit P L X)
    {w0 w N : ℕ} (W : Warp L w0) (hw : w < 4) (hN : N % 182 = 3) {xs : ℕ → Inputs}
    (hch : ∀ l < 32, Chain xs (tileCount P L (w0 + l))) (IH : Val (L := L) xs w X w0 N)
    {l k : ℕ} (hl : l < 32) (hk : X.MatrixK (w0 + l, k) N) :
    (∃ d', stateAt (code L) X (w0 + l) (k + 1) = some (some d')) ∧
      ValAt (L := L) xs w X w0 l (k + 1) :=
  load_step F R E W hN (by decide) (j := 3) rfl (cert_code% 2198) rfl rfl rfl
    (T := T2198) (ip := 1) (by decide) rfl
    (ds := [1178, 1179, 1180, 1181]) (by decide) rfl (after := after_matrixLoadMx_3)
    (fun g d row own recv vs hs hv => by
      obtain ⟨s, dw, dp, dx⟩ := d
      cases hs
      rw [next_matrixLoadMx_3]
      simp only [hv])
    (fun _ _ _ => rfl)
    (q' := (.mma 0, T2200)) (pts_mem (ip := 0) rfl)
    (fun _ _ _ _ _ => rfl) (by kernel_rfl) IH hl hk

/-- Ordinal 4 (instruction 2200): u_acc[block 2w+0, columns 0..7] after 1 key block := 0 +
k_decayed[:, keys 0..15] @ state copy[keys 0..15][block 2w+0, columns 0..7]. -/
theorem mstep_4 (F : Followed L mem0 X) (R : ComputeRef P L X) (E : LoopExit P L X)
    {w0 w N : ℕ} (W : Warp L w0) (hw : w < 4) (hN : N % 182 = 4) {xs : ℕ → Inputs}
    (hch : ∀ l < 32, Chain xs (tileCount P L (w0 + l))) (IH : Val (L := L) xs w X w0 N)
    {l k : ℕ} (hl : l < 32) (hk : X.MatrixK (w0 + l, k) N) :
    (∃ d', stateAt (code L) X (w0 + l) (k + 1) = some (some d')) ∧
      ValAt (L := L) xs w X w0 l (k + 1) :=
  mma_step F R E W hN (by decide) (jj := 0) rfl rfl (cert_code% 2200) rfl rfl rfl
    (a0 := 1162) (a1 := 1163) (a2 := 1164) (a3 := 1165) (b0 := 1166) (b1 := 1167) (c0 := 1168)
    (c1 := 1168) (c2 := 1168) (c3 := 1168) rfl (by kernel_rfl)
    (T := T2200) (ip := 0) (by decide) rfl
    (A := .keyBlock .kd 0) (B := .stateBlock 0 0 0) (C := none) (Z := .project .kd 0 0 1)
    (by kernel_rfl) (fun _ _ => rfl)
    (ds := [1188, 1189, 1190, 1191]) (by decide) rfl
    (Cd := fun _ _ => True) (after := after_warpMma_0)
    (fun g d own recv vs hs hv => by
      obtain ⟨s, dw, dp, dx⟩ := d
      cases hs
      rw [next_warpMma_0]
      simp only [hv]
      exact (across_pos trivial).symm)
    (M := T2201) (by kernel_rfl)
    (q' := (.mma 1, T2201)) (pts_mem (ip := 0) rfl)
    (fun x l g d vs hl hM => And.intro trivial (And.intro rfl hM))
    IH hl hk

/-- Ordinal 5 (instruction 2201): u_acc[block 2w+0, columns 8..15] after 1 key block := 0 +
k_decayed[:, keys 0..15] @ state copy[keys 0..15][block 2w+0, columns 8..15]. -/
theorem mstep_5 (F : Followed L mem0 X) (R : ComputeRef P L X) (E : LoopExit P L X)
    {w0 w N : ℕ} (W : Warp L w0) (hw : w < 4) (hN : N % 182 = 5) {xs : ℕ → Inputs}
    (hch : ∀ l < 32, Chain xs (tileCount P L (w0 + l))) (IH : Val (L := L) xs w X w0 N)
    {l k : ℕ} (hl : l < 32) (hk : X.MatrixK (w0 + l, k) N) :
    (∃ d', stateAt (code L) X (w0 + l) (k + 1) = some (some d')) ∧
      ValAt (L := L) xs w X w0 l (k + 1) :=
  mma_step F R E W hN (by decide) (jj := 1) rfl rfl (cert_code% 2201) rfl rfl rfl
    (a0 := 1162) (a1 := 1163) (a2 := 1164) (a3 := 1165) (b0 := 1169) (b1 := 1170) (c0 := 1168)
    (c1 := 1168) (c2 := 1168) (c3 := 1168) rfl (by kernel_rfl)
    (T := T2201) (ip := 0) (by decide) rfl
    (A := .keyBlock .kd 0) (B := .stateBlock 0 1 0) (C := none) (Z := .project .kd 0 1 1)
    (by kernel_rfl) (fun _ _ => rfl)
    (ds := [1194, 1195, 1196, 1197]) (by decide) rfl
    (Cd := fun _ _ => True) (after := after_warpMma_1)
    (fun g d own recv vs hs hv => by
      obtain ⟨s, dw, dp, dx⟩ := d
      cases hs
      rw [next_warpMma_1]
      simp only [hv]
      exact (across_pos trivial).symm)
    (M := T2202) (by kernel_rfl)
    (q' := (.mma 2, T2202)) (pts_mem (ip := 0) rfl)
    (fun x l g d vs hl hM => And.intro trivial (And.intro rfl hM))
    IH hl hk

/-- Ordinal 6 (instruction 2202): out_acc[block 2w+0, columns 0..7] after 1 key block := 0 +
q_decayed[:, keys 0..15] @ state copy[keys 0..15][block 2w+0, columns 0..7]. -/
theorem mstep_6 (F : Followed L mem0 X) (R : ComputeRef P L X) (E : LoopExit P L X)
    {w0 w N : ℕ} (W : Warp L w0) (hw : w < 4) (hN : N % 182 = 6) {xs : ℕ → Inputs}
    (hch : ∀ l < 32, Chain xs (tileCount P L (w0 + l))) (IH : Val (L := L) xs w X w0 N)
    {l k : ℕ} (hl : l < 32) (hk : X.MatrixK (w0 + l, k) N) :
    (∃ d', stateAt (code L) X (w0 + l) (k + 1) = some (some d')) ∧
      ValAt (L := L) xs w X w0 l (k + 1) :=
  mma_step F R E W hN (by decide) (jj := 2) rfl rfl (cert_code% 2202) rfl rfl rfl
    (a0 := 1171) (a1 := 1172) (a2 := 1173) (a3 := 1174) (b0 := 1166) (b1 := 1167) (c0 := 1168)
    (c1 := 1168) (c2 := 1168) (c3 := 1168) rfl (by kernel_rfl)
    (T := T2202) (ip := 0) (by decide) rfl
    (A := .keyBlock .qd 0) (B := .stateBlock 0 0 0) (C := none) (Z := .project .qd 0 0 1)
    (by kernel_rfl) (fun _ _ => rfl)
    (ds := [1202, 1203, 1204, 1205]) (by decide) rfl
    (Cd := fun _ _ => True) (after := after_warpMma_2)
    (fun g d own recv vs hs hv => by
      obtain ⟨s, dw, dp, dx⟩ := d
      cases hs
      rw [next_warpMma_2]
      simp only [hv]
      exact (across_pos trivial).symm)
    (M := T2203) (by kernel_rfl)
    (q' := (.mma 3, T2203)) (pts_mem (ip := 0) rfl)
    (fun x l g d vs hl hM => And.intro trivial (And.intro rfl hM))
    IH hl hk

/-- Ordinal 7 (instruction 2203): out_acc[block 2w+0, columns 8..15] after 1 key block := 0 +
q_decayed[:, keys 0..15] @ state copy[keys 0..15][block 2w+0, columns 8..15]. -/
theorem mstep_7 (F : Followed L mem0 X) (R : ComputeRef P L X) (E : LoopExit P L X)
    {w0 w N : ℕ} (W : Warp L w0) (hw : w < 4) (hN : N % 182 = 7) {xs : ℕ → Inputs}
    (hch : ∀ l < 32, Chain xs (tileCount P L (w0 + l))) (IH : Val (L := L) xs w X w0 N)
    {l k : ℕ} (hl : l < 32) (hk : X.MatrixK (w0 + l, k) N) :
    (∃ d', stateAt (code L) X (w0 + l) (k + 1) = some (some d')) ∧
      ValAt (L := L) xs w X w0 l (k + 1) :=
  mma_step F R E W hN (by decide) (jj := 3) rfl rfl (cert_code% 2203) rfl rfl rfl
    (a0 := 1171) (a1 := 1172) (a2 := 1173) (a3 := 1174) (b0 := 1169) (b1 := 1170) (c0 := 1168)
    (c1 := 1168) (c2 := 1168) (c3 := 1168) rfl (by kernel_rfl)
    (T := T2203) (ip := 0) (by decide) rfl
    (A := .keyBlock .qd 0) (B := .stateBlock 0 1 0) (C := none) (Z := .project .qd 0 1 1)
    (by kernel_rfl) (fun _ _ => rfl)
    (ds := [1206, 1207, 1208, 1209]) (by decide) rfl
    (Cd := fun _ _ => True) (after := after_warpMma_3)
    (fun g d own recv vs hs hv => by
      obtain ⟨s, dw, dp, dx⟩ := d
      cases hs
      rw [next_warpMma_3]
      simp only [hv]
      exact (across_pos trivial).symm)
    (M := T2205) (by kernel_rfl)
    (q' := (.rd 4, T2205)) (pts_mem (ip := 0) rfl)
    (fun x l g d vs hl hM => And.intro trivial (And.intro rfl hM))
    IH hl hk

/-- Ordinal 8 (instruction 2205): A operand: k_decayed[:, keys 16..31]. -/
theorem mstep_8 (F : Followed L mem0 X) (R : ComputeRef P L X) (E : LoopExit P L X)
    {w0 w N : ℕ} (W : Warp L w0) (hw : w < 4) (hN : N % 182 = 8) {xs : ℕ → Inputs}
    (hch : ∀ l < 32, Chain xs (tileCount P L (w0 + l))) (IH : Val (L := L) xs w X w0 N)
    {l k : ℕ} (hl : l < 32) (hk : X.MatrixK (w0 + l, k) N) :
    (∃ d', stateAt (code L) X (w0 + l) (k + 1) = some (some d')) ∧
      ValAt (L := L) xs w X w0 l (k + 1) :=
  load_step F R E W hN (by decide) (j := 4) rfl (cert_code% 2205) rfl rfl rfl
    (T := T2205) (ip := 1) (by decide) rfl
    (ds := [1182, 1183, 1184, 1185]) (by decide) rfl (after := after_matrixLoadMx_4)
    (fun g d row own recv vs hs hv => by
      obtain ⟨s, dw, dp, dx⟩ := d
      cases hs
      rw [next_matrixLoadMx_4]
      simp only [hv])
    (fun _ _ _ => rfl)
    (q' := (.rd 5, T2207)) (pts_mem (ip := 0) rfl)
    (fun _ _ _ _ _ => rfl) (by kernel_rfl) IH hl hk

/-- Ordinal 9 (instruction 2207): A operand: q_decayed[:, keys 16..31]. -/
theorem mstep_9 (F : Followed L mem0 X) (R : ComputeRef P L X) (E : LoopExit P L X)
    {w0 w N : ℕ} (W : Warp L w0) (hw : w < 4) (hN : N % 182 = 9) {xs : ℕ → Inputs}
    (hch : ∀ l < 32, Chain xs (tileCount P L (w0 + l))) (IH : Val (L := L) xs w X w0 N)
    {l k : ℕ} (hl : l < 32) (hk : X.MatrixK (w0 + l, k) N) :
    (∃ d', stateAt (code L) X (w0 + l) (k + 1) = some (some d')) ∧
      ValAt (L := L) xs w X w0 l (k + 1) :=
  load_step F R E W hN (by decide) (j := 5) rfl (cert_code% 2207) rfl rfl rfl
    (T := T2207) (ip := 1) (by decide) rfl
    (ds := [1198, 1199, 1200, 1201]) (by decide) rfl (after := after_matrixLoadMx_5)
    (fun g d row own recv vs hs hv => by
      obtain ⟨s, dw, dp, dx⟩ := d
      cases hs
      rw [next_matrixLoadMx_5]
      simp only [hv])
    (fun _ _ _ => rfl)
    (q' := (.rd 6, T2208)) (pts_mem (ip := 0) rfl)
    (fun _ _ _ _ _ => rfl) (by kernel_rfl) IH hl hk

/-- Ordinal 10 (instruction 2208): B operands: state copy[keys 16..31][block 2w+0, columns 0..7] and
state copy[keys 16..31][block 2w+0, columns 8..15]. -/
theorem mstep_10 (F : Followed L mem0 X) (R : ComputeRef P L X) (E : LoopExit P L X)
    {w0 w N : ℕ} (W : Warp L w0) (hw : w < 4) (hN : N % 182 = 10) {xs : ℕ → Inputs}
    (hch : ∀ l < 32, Chain xs (tileCount P L (w0 + l))) (IH : Val (L := L) xs w X w0 N)
    {l k : ℕ} (hl : l < 32) (hk : X.MatrixK (w0 + l, k) N) :
    (∃ d', stateAt (code L) X (w0 + l) (k + 1) = some (some d')) ∧
      ValAt (L := L) xs w X w0 l (k + 1) :=
  load_step F R E W hN (by decide) (j := 6) rfl (cert_code% 2208) rfl rfl rfl
    (T := T2208) (ip := 1) (by decide) rfl
    (ds := [1186, 1187, 1192, 1193]) (by decide) rfl (after := after_matrixLoadMx_6)
    (fun g d row own recv vs hs hv => by
      obtain ⟨s, dw, dp, dx⟩ := d
      cases hs
      rw [next_matrixLoadMx_6]
      simp only [hv])
    (fun _ _ _ => rfl)
    (q' := (.mma 4, T2209)) (pts_mem (ip := 0) rfl)
    (fun _ _ _ _ _ => rfl) (by kernel_rfl) IH hl hk

/-- Ordinal 11 (instruction 2209): u_acc[block 2w+1, columns 0..7] after 1 key block := 0 +
k_decayed[:, keys 0..15] @ state copy[keys 0..15][block 2w+1, columns 0..7]. -/
theorem mstep_11 (F : Followed L mem0 X) (R : ComputeRef P L X) (E : LoopExit P L X)
    {w0 w N : ℕ} (W : Warp L w0) (hw : w < 4) (hN : N % 182 = 11) {xs : ℕ → Inputs}
    (hch : ∀ l < 32, Chain xs (tileCount P L (w0 + l))) (IH : Val (L := L) xs w X w0 N)
    {l k : ℕ} (hl : l < 32) (hk : X.MatrixK (w0 + l, k) N) :
    (∃ d', stateAt (code L) X (w0 + l) (k + 1) = some (some d')) ∧
      ValAt (L := L) xs w X w0 l (k + 1) :=
  mma_step F R E W hN (by decide) (jj := 4) rfl rfl (cert_code% 2209) rfl rfl rfl
    (a0 := 1162) (a1 := 1163) (a2 := 1164) (a3 := 1165) (b0 := 1178) (b1 := 1179) (c0 := 1168)
    (c1 := 1168) (c2 := 1168) (c3 := 1168) rfl (by kernel_rfl)
    (T := T2209) (ip := 0) (by decide) rfl
    (A := .keyBlock .kd 0) (B := .stateBlock 1 0 0) (C := none) (Z := .project .kd 1 0 1)
    (by kernel_rfl) (fun _ _ => rfl)
    (ds := [1215, 1216, 1217, 1218]) (by decide) rfl
    (Cd := fun _ _ => True) (after := after_warpMma_4)
    (fun g d own recv vs hs hv => by
      obtain ⟨s, dw, dp, dx⟩ := d
      cases hs
      rw [next_warpMma_4]
      simp only [hv]
      exact (across_pos trivial).symm)
    (M := T2210) (by kernel_rfl)
    (q' := (.mma 5, T2210)) (pts_mem (ip := 0) rfl)
    (fun x l g d vs hl hM => And.intro trivial (And.intro rfl hM))
    IH hl hk

/-- Ordinal 12 (instruction 2210): u_acc[block 2w+1, columns 8..15] after 1 key block := 0 +
k_decayed[:, keys 0..15] @ state copy[keys 0..15][block 2w+1, columns 8..15]. -/
theorem mstep_12 (F : Followed L mem0 X) (R : ComputeRef P L X) (E : LoopExit P L X)
    {w0 w N : ℕ} (W : Warp L w0) (hw : w < 4) (hN : N % 182 = 12) {xs : ℕ → Inputs}
    (hch : ∀ l < 32, Chain xs (tileCount P L (w0 + l))) (IH : Val (L := L) xs w X w0 N)
    {l k : ℕ} (hl : l < 32) (hk : X.MatrixK (w0 + l, k) N) :
    (∃ d', stateAt (code L) X (w0 + l) (k + 1) = some (some d')) ∧
      ValAt (L := L) xs w X w0 l (k + 1) :=
  mma_step F R E W hN (by decide) (jj := 5) rfl rfl (cert_code% 2210) rfl rfl rfl
    (a0 := 1162) (a1 := 1163) (a2 := 1164) (a3 := 1165) (b0 := 1180) (b1 := 1181) (c0 := 1168)
    (c1 := 1168) (c2 := 1168) (c3 := 1168) rfl (by kernel_rfl)
    (T := T2210) (ip := 0) (by decide) rfl
    (A := .keyBlock .kd 0) (B := .stateBlock 1 1 0) (C := none) (Z := .project .kd 1 1 1)
    (by kernel_rfl) (fun _ _ => rfl)
    (ds := [1221, 1222, 1223, 1224]) (by decide) rfl
    (Cd := fun _ _ => True) (after := after_warpMma_5)
    (fun g d own recv vs hs hv => by
      obtain ⟨s, dw, dp, dx⟩ := d
      cases hs
      rw [next_warpMma_5]
      simp only [hv]
      exact (across_pos trivial).symm)
    (M := T2211) (by kernel_rfl)
    (q' := (.mma 6, T2211)) (pts_mem (ip := 0) rfl)
    (fun x l g d vs hl hM => And.intro trivial (And.intro rfl hM))
    IH hl hk

/-- Ordinal 13 (instruction 2211): out_acc[block 2w+1, columns 0..7] after 1 key block := 0 +
q_decayed[:, keys 0..15] @ state copy[keys 0..15][block 2w+1, columns 0..7]. -/
theorem mstep_13 (F : Followed L mem0 X) (R : ComputeRef P L X) (E : LoopExit P L X)
    {w0 w N : ℕ} (W : Warp L w0) (hw : w < 4) (hN : N % 182 = 13) {xs : ℕ → Inputs}
    (hch : ∀ l < 32, Chain xs (tileCount P L (w0 + l))) (IH : Val (L := L) xs w X w0 N)
    {l k : ℕ} (hl : l < 32) (hk : X.MatrixK (w0 + l, k) N) :
    (∃ d', stateAt (code L) X (w0 + l) (k + 1) = some (some d')) ∧
      ValAt (L := L) xs w X w0 l (k + 1) :=
  mma_step F R E W hN (by decide) (jj := 6) rfl rfl (cert_code% 2211) rfl rfl rfl
    (a0 := 1171) (a1 := 1172) (a2 := 1173) (a3 := 1174) (b0 := 1178) (b1 := 1179) (c0 := 1168)
    (c1 := 1168) (c2 := 1168) (c3 := 1168) rfl (by kernel_rfl)
    (T := T2211) (ip := 0) (by decide) rfl
    (A := .keyBlock .qd 0) (B := .stateBlock 1 0 0) (C := none) (Z := .project .qd 1 0 1)
    (by kernel_rfl) (fun _ _ => rfl)
    (ds := [1225, 1226, 1227, 1228]) (by decide) rfl
    (Cd := fun _ _ => True) (after := after_warpMma_6)
    (fun g d own recv vs hs hv => by
      obtain ⟨s, dw, dp, dx⟩ := d
      cases hs
      rw [next_warpMma_6]
      simp only [hv]
      exact (across_pos trivial).symm)
    (M := T2212) (by kernel_rfl)
    (q' := (.mma 7, T2212)) (pts_mem (ip := 0) rfl)
    (fun x l g d vs hl hM => And.intro trivial (And.intro rfl hM))
    IH hl hk

/-- Ordinal 14 (instruction 2212): out_acc[block 2w+1, columns 8..15] after 1 key block := 0 +
q_decayed[:, keys 0..15] @ state copy[keys 0..15][block 2w+1, columns 8..15]. -/
theorem mstep_14 (F : Followed L mem0 X) (R : ComputeRef P L X) (E : LoopExit P L X)
    {w0 w N : ℕ} (W : Warp L w0) (hw : w < 4) (hN : N % 182 = 14) {xs : ℕ → Inputs}
    (hch : ∀ l < 32, Chain xs (tileCount P L (w0 + l))) (IH : Val (L := L) xs w X w0 N)
    {l k : ℕ} (hl : l < 32) (hk : X.MatrixK (w0 + l, k) N) :
    (∃ d', stateAt (code L) X (w0 + l) (k + 1) = some (some d')) ∧
      ValAt (L := L) xs w X w0 l (k + 1) :=
  mma_step F R E W hN (by decide) (jj := 7) rfl rfl (cert_code% 2212) rfl rfl rfl
    (a0 := 1171) (a1 := 1172) (a2 := 1173) (a3 := 1174) (b0 := 1180) (b1 := 1181) (c0 := 1168)
    (c1 := 1168) (c2 := 1168) (c3 := 1168) rfl (by kernel_rfl)
    (T := T2212) (ip := 0) (by decide) rfl
    (A := .keyBlock .qd 0) (B := .stateBlock 1 1 0) (C := none) (Z := .project .qd 1 1 1)
    (by kernel_rfl) (fun _ _ => rfl)
    (ds := [1229, 1230, 1231, 1232]) (by decide) rfl
    (Cd := fun _ _ => True) (after := after_warpMma_7)
    (fun g d own recv vs hs hv => by
      obtain ⟨s, dw, dp, dx⟩ := d
      cases hs
      rw [next_warpMma_7]
      simp only [hv]
      exact (across_pos trivial).symm)
    (M := T2213) (by kernel_rfl)
    (q' := (.rd 7, T2213)) (pts_mem (ip := 0) rfl)
    (fun x l g d vs hl hM => And.intro trivial (And.intro rfl hM))
    IH hl hk

/-- Ordinal 15 (instruction 2213): B operands: state copy[keys 16..31][block 2w+1, columns 0..7] and
state copy[keys 16..31][block 2w+1, columns 8..15]. -/
theorem mstep_15 (F : Followed L mem0 X) (R : ComputeRef P L X) (E : LoopExit P L X)
    {w0 w N : ℕ} (W : Warp L w0) (hw : w < 4) (hN : N % 182 = 15) {xs : ℕ → Inputs}
    (hch : ∀ l < 32, Chain xs (tileCount P L (w0 + l))) (IH : Val (L := L) xs w X w0 N)
    {l k : ℕ} (hl : l < 32) (hk : X.MatrixK (w0 + l, k) N) :
    (∃ d', stateAt (code L) X (w0 + l) (k + 1) = some (some d')) ∧
      ValAt (L := L) xs w X w0 l (k + 1) :=
  load_step F R E W hN (by decide) (j := 7) rfl (cert_code% 2213) rfl rfl rfl
    (T := T2213) (ip := 1) (by decide) rfl
    (ds := [1213, 1214, 1219, 1220]) (by decide) rfl (after := after_matrixLoadMx_7)
    (fun g d row own recv vs hs hv => by
      obtain ⟨s, dw, dp, dx⟩ := d
      cases hs
      rw [next_matrixLoadMx_7]
      simp only [hv])
    (fun _ _ _ => rfl)
    (q' := (.mma 8, T2214)) (pts_mem (ip := 0) rfl)
    (fun _ _ _ _ _ => rfl) (by kernel_rfl) IH hl hk

/-- Ordinal 16 (instruction 2214): u_acc[block 2w+0, columns 0..7] after 2 key blocks := u_acc[block
2w+0, columns 0..7] after 1 key block + k_decayed[:, keys 16..31] @ state copy[keys 16..31][block
2w+0, columns 0..7]. -/
theorem mstep_16 (F : Followed L mem0 X) (R : ComputeRef P L X) (E : LoopExit P L X)
    {w0 w N : ℕ} (W : Warp L w0) (hw : w < 4) (hN : N % 182 = 16) {xs : ℕ → Inputs}
    (hch : ∀ l < 32, Chain xs (tileCount P L (w0 + l))) (IH : Val (L := L) xs w X w0 N)
    {l k : ℕ} (hl : l < 32) (hk : X.MatrixK (w0 + l, k) N) :
    (∃ d', stateAt (code L) X (w0 + l) (k + 1) = some (some d')) ∧
      ValAt (L := L) xs w X w0 l (k + 1) :=
  mma_step F R E W hN (by decide) (jj := 8) rfl rfl (cert_code% 2214) rfl rfl rfl
    (a0 := 1182) (a1 := 1183) (a2 := 1184) (a3 := 1185) (b0 := 1186) (b1 := 1187) (c0 := 1188)
    (c1 := 1189) (c2 := 1190) (c3 := 1191) rfl (by kernel_rfl)
    (T := T2214) (ip := 0) (by decide) rfl
    (A := .keyBlock .kd 1) (B := .stateBlock 0 0 1) (C := some (.project .kd 0 0 1))
    (Z := .project .kd 0 0 2) (by kernel_rfl) (fun _ _ => rfl)
    (ds := [1239, 1240, 1241, 1242]) (by decide) rfl
    (Cd := fun _ _ => True) (after := after_warpMma_8)
    (fun g d own recv vs hs hv => by
      obtain ⟨s, dw, dp, dx⟩ := d
      cases hs
      rw [next_warpMma_8]
      simp only [hv]
      exact (across_pos trivial).symm)
    (M := T2215) (by kernel_rfl)
    (q' := (.mma 9, T2215)) (pts_mem (ip := 0) rfl)
    (fun x l g d vs hl hM => And.intro trivial (And.intro rfl hM))
    IH hl hk

/-- Ordinal 17 (instruction 2215): u_acc[block 2w+0, columns 8..15] after 2 key blocks :=
u_acc[block 2w+0, columns 8..15] after 1 key block + k_decayed[:, keys 16..31] @ state copy[keys
16..31][block 2w+0, columns 8..15]. -/
theorem mstep_17 (F : Followed L mem0 X) (R : ComputeRef P L X) (E : LoopExit P L X)
    {w0 w N : ℕ} (W : Warp L w0) (hw : w < 4) (hN : N % 182 = 17) {xs : ℕ → Inputs}
    (hch : ∀ l < 32, Chain xs (tileCount P L (w0 + l))) (IH : Val (L := L) xs w X w0 N)
    {l k : ℕ} (hl : l < 32) (hk : X.MatrixK (w0 + l, k) N) :
    (∃ d', stateAt (code L) X (w0 + l) (k + 1) = some (some d')) ∧
      ValAt (L := L) xs w X w0 l (k + 1) :=
  mma_step F R E W hN (by decide) (jj := 9) rfl rfl (cert_code% 2215) rfl rfl rfl
    (a0 := 1182) (a1 := 1183) (a2 := 1184) (a3 := 1185) (b0 := 1192) (b1 := 1193) (c0 := 1194)
    (c1 := 1195) (c2 := 1196) (c3 := 1197) rfl (by kernel_rfl)
    (T := T2215) (ip := 0) (by decide) rfl
    (A := .keyBlock .kd 1) (B := .stateBlock 0 1 1) (C := some (.project .kd 0 1 1))
    (Z := .project .kd 0 1 2) (by kernel_rfl) (fun _ _ => rfl)
    (ds := [1245, 1246, 1247, 1248]) (by decide) rfl
    (Cd := fun _ _ => True) (after := after_warpMma_9)
    (fun g d own recv vs hs hv => by
      obtain ⟨s, dw, dp, dx⟩ := d
      cases hs
      rw [next_warpMma_9]
      simp only [hv]
      exact (across_pos trivial).symm)
    (M := T2216) (by kernel_rfl)
    (q' := (.mma 10, T2216)) (pts_mem (ip := 0) rfl)
    (fun x l g d vs hl hM => And.intro trivial (And.intro rfl hM))
    IH hl hk

/-- Ordinal 18 (instruction 2216): out_acc[block 2w+0, columns 0..7] after 2 key blocks :=
out_acc[block 2w+0, columns 0..7] after 1 key block + q_decayed[:, keys 16..31] @ state copy[keys
16..31][block 2w+0, columns 0..7]. -/
theorem mstep_18 (F : Followed L mem0 X) (R : ComputeRef P L X) (E : LoopExit P L X)
    {w0 w N : ℕ} (W : Warp L w0) (hw : w < 4) (hN : N % 182 = 18) {xs : ℕ → Inputs}
    (hch : ∀ l < 32, Chain xs (tileCount P L (w0 + l))) (IH : Val (L := L) xs w X w0 N)
    {l k : ℕ} (hl : l < 32) (hk : X.MatrixK (w0 + l, k) N) :
    (∃ d', stateAt (code L) X (w0 + l) (k + 1) = some (some d')) ∧
      ValAt (L := L) xs w X w0 l (k + 1) :=
  mma_step F R E W hN (by decide) (jj := 10) rfl rfl (cert_code% 2216) rfl rfl rfl
    (a0 := 1198) (a1 := 1199) (a2 := 1200) (a3 := 1201) (b0 := 1186) (b1 := 1187) (c0 := 1202)
    (c1 := 1203) (c2 := 1204) (c3 := 1205) rfl (by kernel_rfl)
    (T := T2216) (ip := 0) (by decide) rfl
    (A := .keyBlock .qd 1) (B := .stateBlock 0 0 1) (C := some (.project .qd 0 0 1))
    (Z := .project .qd 0 0 2) (by kernel_rfl) (fun _ _ => rfl)
    (ds := [1253, 1254, 1255, 1256]) (by decide) rfl
    (Cd := fun _ _ => True) (after := after_warpMma_10)
    (fun g d own recv vs hs hv => by
      obtain ⟨s, dw, dp, dx⟩ := d
      cases hs
      rw [next_warpMma_10]
      simp only [hv]
      exact (across_pos trivial).symm)
    (M := T2217) (by kernel_rfl)
    (q' := (.mma 11, T2217)) (pts_mem (ip := 0) rfl)
    (fun x l g d vs hl hM => And.intro trivial (And.intro rfl hM))
    IH hl hk

/-- Ordinal 19 (instruction 2217): out_acc[block 2w+0, columns 8..15] after 2 key blocks :=
out_acc[block 2w+0, columns 8..15] after 1 key block + q_decayed[:, keys 16..31] @ state copy[keys
16..31][block 2w+0, columns 8..15]. -/
theorem mstep_19 (F : Followed L mem0 X) (R : ComputeRef P L X) (E : LoopExit P L X)
    {w0 w N : ℕ} (W : Warp L w0) (hw : w < 4) (hN : N % 182 = 19) {xs : ℕ → Inputs}
    (hch : ∀ l < 32, Chain xs (tileCount P L (w0 + l))) (IH : Val (L := L) xs w X w0 N)
    {l k : ℕ} (hl : l < 32) (hk : X.MatrixK (w0 + l, k) N) :
    (∃ d', stateAt (code L) X (w0 + l) (k + 1) = some (some d')) ∧
      ValAt (L := L) xs w X w0 l (k + 1) :=
  mma_step F R E W hN (by decide) (jj := 11) rfl rfl (cert_code% 2217) rfl rfl rfl
    (a0 := 1198) (a1 := 1199) (a2 := 1200) (a3 := 1201) (b0 := 1192) (b1 := 1193) (c0 := 1206)
    (c1 := 1207) (c2 := 1208) (c3 := 1209) rfl (by kernel_rfl)
    (T := T2217) (ip := 0) (by decide) rfl
    (A := .keyBlock .qd 1) (B := .stateBlock 0 1 1) (C := some (.project .qd 0 1 1))
    (Z := .project .qd 0 1 2) (by kernel_rfl) (fun _ _ => rfl)
    (ds := [1257, 1258, 1259, 1260]) (by decide) rfl
    (Cd := fun _ _ => True) (after := after_warpMma_11)
    (fun g d own recv vs hs hv => by
      obtain ⟨s, dw, dp, dx⟩ := d
      cases hs
      rw [next_warpMma_11]
      simp only [hv]
      exact (across_pos trivial).symm)
    (M := T2219) (by kernel_rfl)
    (q' := (.rd 8, T2219)) (pts_mem (ip := 0) rfl)
    (fun x l g d vs hl hM => And.intro trivial (And.intro rfl hM))
    IH hl hk

/-- Ordinal 20 (instruction 2219): A operand: k_decayed[:, keys 32..47]. -/
theorem mstep_20 (F : Followed L mem0 X) (R : ComputeRef P L X) (E : LoopExit P L X)
    {w0 w N : ℕ} (W : Warp L w0) (hw : w < 4) (hN : N % 182 = 20) {xs : ℕ → Inputs}
    (hch : ∀ l < 32, Chain xs (tileCount P L (w0 + l))) (IH : Val (L := L) xs w X w0 N)
    {l k : ℕ} (hl : l < 32) (hk : X.MatrixK (w0 + l, k) N) :
    (∃ d', stateAt (code L) X (w0 + l) (k + 1) = some (some d')) ∧
      ValAt (L := L) xs w X w0 l (k + 1) :=
  load_step F R E W hN (by decide) (j := 8) rfl (cert_code% 2219) rfl rfl rfl
    (T := T2219) (ip := 1) (by decide) rfl
    (ds := [1233, 1234, 1235, 1236]) (by decide) rfl (after := after_matrixLoadMx_8)
    (fun g d row own recv vs hs hv => by
      obtain ⟨s, dw, dp, dx⟩ := d
      cases hs
      rw [next_matrixLoadMx_8]
      simp only [hv])
    (fun _ _ _ => rfl)
    (q' := (.rd 9, T2221)) (pts_mem (ip := 0) rfl)
    (fun _ _ _ _ _ => rfl) (by kernel_rfl) IH hl hk

/-- Ordinal 21 (instruction 2221): A operand: q_decayed[:, keys 32..47]. -/
theorem mstep_21 (F : Followed L mem0 X) (R : ComputeRef P L X) (E : LoopExit P L X)
    {w0 w N : ℕ} (W : Warp L w0) (hw : w < 4) (hN : N % 182 = 21) {xs : ℕ → Inputs}
    (hch : ∀ l < 32, Chain xs (tileCount P L (w0 + l))) (IH : Val (L := L) xs w X w0 N)
    {l k : ℕ} (hl : l < 32) (hk : X.MatrixK (w0 + l, k) N) :
    (∃ d', stateAt (code L) X (w0 + l) (k + 1) = some (some d')) ∧
      ValAt (L := L) xs w X w0 l (k + 1) :=
  load_step F R E W hN (by decide) (j := 9) rfl (cert_code% 2221) rfl rfl rfl
    (T := T2221) (ip := 1) (by decide) rfl
    (ds := [1249, 1250, 1251, 1252]) (by decide) rfl (after := after_matrixLoadMx_9)
    (fun g d row own recv vs hs hv => by
      obtain ⟨s, dw, dp, dx⟩ := d
      cases hs
      rw [next_matrixLoadMx_9]
      simp only [hv])
    (fun _ _ _ => rfl)
    (q' := (.rd 10, T2222)) (pts_mem (ip := 0) rfl)
    (fun _ _ _ _ _ => rfl) (by kernel_rfl) IH hl hk

/-- Ordinal 22 (instruction 2222): B operands: state copy[keys 32..47][block 2w+0, columns 0..7] and
state copy[keys 32..47][block 2w+0, columns 8..15]. -/
theorem mstep_22 (F : Followed L mem0 X) (R : ComputeRef P L X) (E : LoopExit P L X)
    {w0 w N : ℕ} (W : Warp L w0) (hw : w < 4) (hN : N % 182 = 22) {xs : ℕ → Inputs}
    (hch : ∀ l < 32, Chain xs (tileCount P L (w0 + l))) (IH : Val (L := L) xs w X w0 N)
    {l k : ℕ} (hl : l < 32) (hk : X.MatrixK (w0 + l, k) N) :
    (∃ d', stateAt (code L) X (w0 + l) (k + 1) = some (some d')) ∧
      ValAt (L := L) xs w X w0 l (k + 1) :=
  load_step F R E W hN (by decide) (j := 10) rfl (cert_code% 2222) rfl rfl rfl
    (T := T2222) (ip := 1) (by decide) rfl
    (ds := [1237, 1238, 1243, 1244]) (by decide) rfl (after := after_matrixLoadMx_10)
    (fun g d row own recv vs hs hv => by
      obtain ⟨s, dw, dp, dx⟩ := d
      cases hs
      rw [next_matrixLoadMx_10]
      simp only [hv])
    (fun _ _ _ => rfl)
    (q' := (.mma 12, T2223)) (pts_mem (ip := 0) rfl)
    (fun _ _ _ _ _ => rfl) (by kernel_rfl) IH hl hk

/-- Ordinal 23 (instruction 2223): u_acc[block 2w+1, columns 0..7] after 2 key blocks := u_acc[block
2w+1, columns 0..7] after 1 key block + k_decayed[:, keys 16..31] @ state copy[keys 16..31][block
2w+1, columns 0..7]. -/
theorem mstep_23 (F : Followed L mem0 X) (R : ComputeRef P L X) (E : LoopExit P L X)
    {w0 w N : ℕ} (W : Warp L w0) (hw : w < 4) (hN : N % 182 = 23) {xs : ℕ → Inputs}
    (hch : ∀ l < 32, Chain xs (tileCount P L (w0 + l))) (IH : Val (L := L) xs w X w0 N)
    {l k : ℕ} (hl : l < 32) (hk : X.MatrixK (w0 + l, k) N) :
    (∃ d', stateAt (code L) X (w0 + l) (k + 1) = some (some d')) ∧
      ValAt (L := L) xs w X w0 l (k + 1) :=
  mma_step F R E W hN (by decide) (jj := 12) rfl rfl (cert_code% 2223) rfl rfl rfl
    (a0 := 1182) (a1 := 1183) (a2 := 1184) (a3 := 1185) (b0 := 1213) (b1 := 1214) (c0 := 1215)
    (c1 := 1216) (c2 := 1217) (c3 := 1218) rfl (by kernel_rfl)
    (T := T2223) (ip := 0) (by decide) rfl
    (A := .keyBlock .kd 1) (B := .stateBlock 1 0 1) (C := some (.project .kd 1 0 1))
    (Z := .project .kd 1 0 2) (by kernel_rfl) (fun _ _ => rfl)
    (ds := [1266, 1267, 1268, 1269]) (by decide) rfl
    (Cd := fun _ _ => True) (after := after_warpMma_12)
    (fun g d own recv vs hs hv => by
      obtain ⟨s, dw, dp, dx⟩ := d
      cases hs
      rw [next_warpMma_12]
      simp only [hv]
      exact (across_pos trivial).symm)
    (M := T2224) (by kernel_rfl)
    (q' := (.mma 13, T2224)) (pts_mem (ip := 0) rfl)
    (fun x l g d vs hl hM => And.intro trivial (And.intro rfl hM))
    IH hl hk

/-- Ordinal 24 (instruction 2224): u_acc[block 2w+1, columns 8..15] after 2 key blocks :=
u_acc[block 2w+1, columns 8..15] after 1 key block + k_decayed[:, keys 16..31] @ state copy[keys
16..31][block 2w+1, columns 8..15]. -/
theorem mstep_24 (F : Followed L mem0 X) (R : ComputeRef P L X) (E : LoopExit P L X)
    {w0 w N : ℕ} (W : Warp L w0) (hw : w < 4) (hN : N % 182 = 24) {xs : ℕ → Inputs}
    (hch : ∀ l < 32, Chain xs (tileCount P L (w0 + l))) (IH : Val (L := L) xs w X w0 N)
    {l k : ℕ} (hl : l < 32) (hk : X.MatrixK (w0 + l, k) N) :
    (∃ d', stateAt (code L) X (w0 + l) (k + 1) = some (some d')) ∧
      ValAt (L := L) xs w X w0 l (k + 1) :=
  mma_step F R E W hN (by decide) (jj := 13) rfl rfl (cert_code% 2224) rfl rfl rfl
    (a0 := 1182) (a1 := 1183) (a2 := 1184) (a3 := 1185) (b0 := 1219) (b1 := 1220) (c0 := 1221)
    (c1 := 1222) (c2 := 1223) (c3 := 1224) rfl (by kernel_rfl)
    (T := T2224) (ip := 0) (by decide) rfl
    (A := .keyBlock .kd 1) (B := .stateBlock 1 1 1) (C := some (.project .kd 1 1 1))
    (Z := .project .kd 1 1 2) (by kernel_rfl) (fun _ _ => rfl)
    (ds := [1272, 1273, 1274, 1275]) (by decide) rfl
    (Cd := fun _ _ => True) (after := after_warpMma_13)
    (fun g d own recv vs hs hv => by
      obtain ⟨s, dw, dp, dx⟩ := d
      cases hs
      rw [next_warpMma_13]
      simp only [hv]
      exact (across_pos trivial).symm)
    (M := T2225) (by kernel_rfl)
    (q' := (.mma 14, T2225)) (pts_mem (ip := 0) rfl)
    (fun x l g d vs hl hM => And.intro trivial (And.intro rfl hM))
    IH hl hk

/-- Ordinal 25 (instruction 2225): out_acc[block 2w+1, columns 0..7] after 2 key blocks :=
out_acc[block 2w+1, columns 0..7] after 1 key block + q_decayed[:, keys 16..31] @ state copy[keys
16..31][block 2w+1, columns 0..7]. -/
theorem mstep_25 (F : Followed L mem0 X) (R : ComputeRef P L X) (E : LoopExit P L X)
    {w0 w N : ℕ} (W : Warp L w0) (hw : w < 4) (hN : N % 182 = 25) {xs : ℕ → Inputs}
    (hch : ∀ l < 32, Chain xs (tileCount P L (w0 + l))) (IH : Val (L := L) xs w X w0 N)
    {l k : ℕ} (hl : l < 32) (hk : X.MatrixK (w0 + l, k) N) :
    (∃ d', stateAt (code L) X (w0 + l) (k + 1) = some (some d')) ∧
      ValAt (L := L) xs w X w0 l (k + 1) :=
  mma_step F R E W hN (by decide) (jj := 14) rfl rfl (cert_code% 2225) rfl rfl rfl
    (a0 := 1198) (a1 := 1199) (a2 := 1200) (a3 := 1201) (b0 := 1213) (b1 := 1214) (c0 := 1225)
    (c1 := 1226) (c2 := 1227) (c3 := 1228) rfl (by kernel_rfl)
    (T := T2225) (ip := 0) (by decide) rfl
    (A := .keyBlock .qd 1) (B := .stateBlock 1 0 1) (C := some (.project .qd 1 0 1))
    (Z := .project .qd 1 0 2) (by kernel_rfl) (fun _ _ => rfl)
    (ds := [1276, 1277, 1278, 1279]) (by decide) rfl
    (Cd := fun _ _ => True) (after := after_warpMma_14)
    (fun g d own recv vs hs hv => by
      obtain ⟨s, dw, dp, dx⟩ := d
      cases hs
      rw [next_warpMma_14]
      simp only [hv]
      exact (across_pos trivial).symm)
    (M := T2226) (by kernel_rfl)
    (q' := (.mma 15, T2226)) (pts_mem (ip := 0) rfl)
    (fun x l g d vs hl hM => And.intro trivial (And.intro rfl hM))
    IH hl hk

/-- Ordinal 26 (instruction 2226): out_acc[block 2w+1, columns 8..15] after 2 key blocks :=
out_acc[block 2w+1, columns 8..15] after 1 key block + q_decayed[:, keys 16..31] @ state copy[keys
16..31][block 2w+1, columns 8..15]. -/
theorem mstep_26 (F : Followed L mem0 X) (R : ComputeRef P L X) (E : LoopExit P L X)
    {w0 w N : ℕ} (W : Warp L w0) (hw : w < 4) (hN : N % 182 = 26) {xs : ℕ → Inputs}
    (hch : ∀ l < 32, Chain xs (tileCount P L (w0 + l))) (IH : Val (L := L) xs w X w0 N)
    {l k : ℕ} (hl : l < 32) (hk : X.MatrixK (w0 + l, k) N) :
    (∃ d', stateAt (code L) X (w0 + l) (k + 1) = some (some d')) ∧
      ValAt (L := L) xs w X w0 l (k + 1) :=
  mma_step F R E W hN (by decide) (jj := 15) rfl rfl (cert_code% 2226) rfl rfl rfl
    (a0 := 1198) (a1 := 1199) (a2 := 1200) (a3 := 1201) (b0 := 1219) (b1 := 1220) (c0 := 1229)
    (c1 := 1230) (c2 := 1231) (c3 := 1232) rfl (by kernel_rfl)
    (T := T2226) (ip := 0) (by decide) rfl
    (A := .keyBlock .qd 1) (B := .stateBlock 1 1 1) (C := some (.project .qd 1 1 1))
    (Z := .project .qd 1 1 2) (by kernel_rfl) (fun _ _ => rfl)
    (ds := [1280, 1281, 1282, 1283]) (by decide) rfl
    (Cd := fun _ _ => True) (after := after_warpMma_15)
    (fun g d own recv vs hs hv => by
      obtain ⟨s, dw, dp, dx⟩ := d
      cases hs
      rw [next_warpMma_15]
      simp only [hv]
      exact (across_pos trivial).symm)
    (M := T2227) (by kernel_rfl)
    (q' := (.rd 11, T2227)) (pts_mem (ip := 0) rfl)
    (fun x l g d vs hl hM => And.intro trivial (And.intro rfl hM))
    IH hl hk

/-- Ordinal 27 (instruction 2227): B operands: state copy[keys 32..47][block 2w+1, columns 0..7] and
state copy[keys 32..47][block 2w+1, columns 8..15]. -/
theorem mstep_27 (F : Followed L mem0 X) (R : ComputeRef P L X) (E : LoopExit P L X)
    {w0 w N : ℕ} (W : Warp L w0) (hw : w < 4) (hN : N % 182 = 27) {xs : ℕ → Inputs}
    (hch : ∀ l < 32, Chain xs (tileCount P L (w0 + l))) (IH : Val (L := L) xs w X w0 N)
    {l k : ℕ} (hl : l < 32) (hk : X.MatrixK (w0 + l, k) N) :
    (∃ d', stateAt (code L) X (w0 + l) (k + 1) = some (some d')) ∧
      ValAt (L := L) xs w X w0 l (k + 1) :=
  load_step F R E W hN (by decide) (j := 11) rfl (cert_code% 2227) rfl rfl rfl
    (T := T2227) (ip := 1) (by decide) rfl
    (ds := [1264, 1265, 1270, 1271]) (by decide) rfl (after := after_matrixLoadMx_11)
    (fun g d row own recv vs hs hv => by
      obtain ⟨s, dw, dp, dx⟩ := d
      cases hs
      rw [next_matrixLoadMx_11]
      simp only [hv])
    (fun _ _ _ => rfl)
    (q' := (.mma 16, T2228)) (pts_mem (ip := 0) rfl)
    (fun _ _ _ _ _ => rfl) (by kernel_rfl) IH hl hk

/-- Ordinal 28 (instruction 2228): u_acc[block 2w+0, columns 0..7] after 3 key blocks := u_acc[block
2w+0, columns 0..7] after 2 key blocks + k_decayed[:, keys 32..47] @ state copy[keys 32..47][block
2w+0, columns 0..7]. -/
theorem mstep_28 (F : Followed L mem0 X) (R : ComputeRef P L X) (E : LoopExit P L X)
    {w0 w N : ℕ} (W : Warp L w0) (hw : w < 4) (hN : N % 182 = 28) {xs : ℕ → Inputs}
    (hch : ∀ l < 32, Chain xs (tileCount P L (w0 + l))) (IH : Val (L := L) xs w X w0 N)
    {l k : ℕ} (hl : l < 32) (hk : X.MatrixK (w0 + l, k) N) :
    (∃ d', stateAt (code L) X (w0 + l) (k + 1) = some (some d')) ∧
      ValAt (L := L) xs w X w0 l (k + 1) :=
  mma_step F R E W hN (by decide) (jj := 16) rfl rfl (cert_code% 2228) rfl rfl rfl
    (a0 := 1233) (a1 := 1234) (a2 := 1235) (a3 := 1236) (b0 := 1237) (b1 := 1238) (c0 := 1239)
    (c1 := 1240) (c2 := 1241) (c3 := 1242) rfl (by kernel_rfl)
    (T := T2228) (ip := 0) (by decide) rfl
    (A := .keyBlock .kd 2) (B := .stateBlock 0 0 2) (C := some (.project .kd 0 0 2))
    (Z := .project .kd 0 0 3) (by kernel_rfl) (fun _ _ => rfl)
    (ds := [1290, 1291, 1292, 1293]) (by decide) rfl
    (Cd := fun _ _ => True) (after := after_warpMma_16)
    (fun g d own recv vs hs hv => by
      obtain ⟨s, dw, dp, dx⟩ := d
      cases hs
      rw [next_warpMma_16]
      simp only [hv]
      exact (across_pos trivial).symm)
    (M := T2229) (by kernel_rfl)
    (q' := (.mma 17, T2229)) (pts_mem (ip := 0) rfl)
    (fun x l g d vs hl hM => And.intro trivial (And.intro rfl hM))
    IH hl hk

/-- Ordinal 29 (instruction 2229): u_acc[block 2w+0, columns 8..15] after 3 key blocks :=
u_acc[block 2w+0, columns 8..15] after 2 key blocks + k_decayed[:, keys 32..47] @ state copy[keys
32..47][block 2w+0, columns 8..15]. -/
theorem mstep_29 (F : Followed L mem0 X) (R : ComputeRef P L X) (E : LoopExit P L X)
    {w0 w N : ℕ} (W : Warp L w0) (hw : w < 4) (hN : N % 182 = 29) {xs : ℕ → Inputs}
    (hch : ∀ l < 32, Chain xs (tileCount P L (w0 + l))) (IH : Val (L := L) xs w X w0 N)
    {l k : ℕ} (hl : l < 32) (hk : X.MatrixK (w0 + l, k) N) :
    (∃ d', stateAt (code L) X (w0 + l) (k + 1) = some (some d')) ∧
      ValAt (L := L) xs w X w0 l (k + 1) :=
  mma_step F R E W hN (by decide) (jj := 17) rfl rfl (cert_code% 2229) rfl rfl rfl
    (a0 := 1233) (a1 := 1234) (a2 := 1235) (a3 := 1236) (b0 := 1243) (b1 := 1244) (c0 := 1245)
    (c1 := 1246) (c2 := 1247) (c3 := 1248) rfl (by kernel_rfl)
    (T := T2229) (ip := 0) (by decide) rfl
    (A := .keyBlock .kd 2) (B := .stateBlock 0 1 2) (C := some (.project .kd 0 1 2))
    (Z := .project .kd 0 1 3) (by kernel_rfl) (fun _ _ => rfl)
    (ds := [1296, 1297, 1298, 1299]) (by decide) rfl
    (Cd := fun _ _ => True) (after := after_warpMma_17)
    (fun g d own recv vs hs hv => by
      obtain ⟨s, dw, dp, dx⟩ := d
      cases hs
      rw [next_warpMma_17]
      simp only [hv]
      exact (across_pos trivial).symm)
    (M := T2230) (by kernel_rfl)
    (q' := (.mma 18, T2230)) (pts_mem (ip := 0) rfl)
    (fun x l g d vs hl hM => And.intro trivial (And.intro rfl hM))
    IH hl hk

/-- Ordinal 30 (instruction 2230): out_acc[block 2w+0, columns 0..7] after 3 key blocks :=
out_acc[block 2w+0, columns 0..7] after 2 key blocks + q_decayed[:, keys 32..47] @ state copy[keys
32..47][block 2w+0, columns 0..7]. -/
theorem mstep_30 (F : Followed L mem0 X) (R : ComputeRef P L X) (E : LoopExit P L X)
    {w0 w N : ℕ} (W : Warp L w0) (hw : w < 4) (hN : N % 182 = 30) {xs : ℕ → Inputs}
    (hch : ∀ l < 32, Chain xs (tileCount P L (w0 + l))) (IH : Val (L := L) xs w X w0 N)
    {l k : ℕ} (hl : l < 32) (hk : X.MatrixK (w0 + l, k) N) :
    (∃ d', stateAt (code L) X (w0 + l) (k + 1) = some (some d')) ∧
      ValAt (L := L) xs w X w0 l (k + 1) :=
  mma_step F R E W hN (by decide) (jj := 18) rfl rfl (cert_code% 2230) rfl rfl rfl
    (a0 := 1249) (a1 := 1250) (a2 := 1251) (a3 := 1252) (b0 := 1237) (b1 := 1238) (c0 := 1253)
    (c1 := 1254) (c2 := 1255) (c3 := 1256) rfl (by kernel_rfl)
    (T := T2230) (ip := 0) (by decide) rfl
    (A := .keyBlock .qd 2) (B := .stateBlock 0 0 2) (C := some (.project .qd 0 0 2))
    (Z := .project .qd 0 0 3) (by kernel_rfl) (fun _ _ => rfl)
    (ds := [1304, 1305, 1306, 1307]) (by decide) rfl
    (Cd := fun _ _ => True) (after := after_warpMma_18)
    (fun g d own recv vs hs hv => by
      obtain ⟨s, dw, dp, dx⟩ := d
      cases hs
      rw [next_warpMma_18]
      simp only [hv]
      exact (across_pos trivial).symm)
    (M := T2231) (by kernel_rfl)
    (q' := (.mma 19, T2231)) (pts_mem (ip := 0) rfl)
    (fun x l g d vs hl hM => And.intro trivial (And.intro rfl hM))
    IH hl hk

/-- Ordinal 31 (instruction 2231): out_acc[block 2w+0, columns 8..15] after 3 key blocks :=
out_acc[block 2w+0, columns 8..15] after 2 key blocks + q_decayed[:, keys 32..47] @ state copy[keys
32..47][block 2w+0, columns 8..15]. -/
theorem mstep_31 (F : Followed L mem0 X) (R : ComputeRef P L X) (E : LoopExit P L X)
    {w0 w N : ℕ} (W : Warp L w0) (hw : w < 4) (hN : N % 182 = 31) {xs : ℕ → Inputs}
    (hch : ∀ l < 32, Chain xs (tileCount P L (w0 + l))) (IH : Val (L := L) xs w X w0 N)
    {l k : ℕ} (hl : l < 32) (hk : X.MatrixK (w0 + l, k) N) :
    (∃ d', stateAt (code L) X (w0 + l) (k + 1) = some (some d')) ∧
      ValAt (L := L) xs w X w0 l (k + 1) :=
  mma_step F R E W hN (by decide) (jj := 19) rfl rfl (cert_code% 2231) rfl rfl rfl
    (a0 := 1249) (a1 := 1250) (a2 := 1251) (a3 := 1252) (b0 := 1243) (b1 := 1244) (c0 := 1257)
    (c1 := 1258) (c2 := 1259) (c3 := 1260) rfl (by kernel_rfl)
    (T := T2231) (ip := 0) (by decide) rfl
    (A := .keyBlock .qd 2) (B := .stateBlock 0 1 2) (C := some (.project .qd 0 1 2))
    (Z := .project .qd 0 1 3) (by kernel_rfl) (fun _ _ => rfl)
    (ds := [1308, 1309, 1310, 1311]) (by decide) rfl
    (Cd := fun _ _ => True) (after := after_warpMma_19)
    (fun g d own recv vs hs hv => by
      obtain ⟨s, dw, dp, dx⟩ := d
      cases hs
      rw [next_warpMma_19]
      simp only [hv]
      exact (across_pos trivial).symm)
    (M := T2233) (by kernel_rfl)
    (q' := (.rd 12, T2233)) (pts_mem (ip := 0) rfl)
    (fun x l g d vs hl hM => And.intro trivial (And.intro rfl hM))
    IH hl hk

/-- Ordinal 32 (instruction 2233): A operand: k_decayed[:, keys 48..63]. -/
theorem mstep_32 (F : Followed L mem0 X) (R : ComputeRef P L X) (E : LoopExit P L X)
    {w0 w N : ℕ} (W : Warp L w0) (hw : w < 4) (hN : N % 182 = 32) {xs : ℕ → Inputs}
    (hch : ∀ l < 32, Chain xs (tileCount P L (w0 + l))) (IH : Val (L := L) xs w X w0 N)
    {l k : ℕ} (hl : l < 32) (hk : X.MatrixK (w0 + l, k) N) :
    (∃ d', stateAt (code L) X (w0 + l) (k + 1) = some (some d')) ∧
      ValAt (L := L) xs w X w0 l (k + 1) :=
  load_step F R E W hN (by decide) (j := 12) rfl (cert_code% 2233) rfl rfl rfl
    (T := T2233) (ip := 1) (by decide) rfl
    (ds := [1284, 1285, 1286, 1287]) (by decide) rfl (after := after_matrixLoadMx_12)
    (fun g d row own recv vs hs hv => by
      obtain ⟨s, dw, dp, dx⟩ := d
      cases hs
      rw [next_matrixLoadMx_12]
      simp only [hv])
    (fun _ _ _ => rfl)
    (q' := (.rd 13, T2235)) (pts_mem (ip := 0) rfl)
    (fun _ _ _ _ _ => rfl) (by kernel_rfl) IH hl hk

/-- Ordinal 33 (instruction 2235): A operand: q_decayed[:, keys 48..63]. -/
theorem mstep_33 (F : Followed L mem0 X) (R : ComputeRef P L X) (E : LoopExit P L X)
    {w0 w N : ℕ} (W : Warp L w0) (hw : w < 4) (hN : N % 182 = 33) {xs : ℕ → Inputs}
    (hch : ∀ l < 32, Chain xs (tileCount P L (w0 + l))) (IH : Val (L := L) xs w X w0 N)
    {l k : ℕ} (hl : l < 32) (hk : X.MatrixK (w0 + l, k) N) :
    (∃ d', stateAt (code L) X (w0 + l) (k + 1) = some (some d')) ∧
      ValAt (L := L) xs w X w0 l (k + 1) :=
  load_step F R E W hN (by decide) (j := 13) rfl (cert_code% 2235) rfl rfl rfl
    (T := T2235) (ip := 1) (by decide) rfl
    (ds := [1300, 1301, 1302, 1303]) (by decide) rfl (after := after_matrixLoadMx_13)
    (fun g d row own recv vs hs hv => by
      obtain ⟨s, dw, dp, dx⟩ := d
      cases hs
      rw [next_matrixLoadMx_13]
      simp only [hv])
    (fun _ _ _ => rfl)
    (q' := (.rd 14, T2236)) (pts_mem (ip := 0) rfl)
    (fun _ _ _ _ _ => rfl) (by kernel_rfl) IH hl hk

/-- Ordinal 34 (instruction 2236): B operands: state copy[keys 48..63][block 2w+0, columns 0..7] and
state copy[keys 48..63][block 2w+0, columns 8..15]. -/
theorem mstep_34 (F : Followed L mem0 X) (R : ComputeRef P L X) (E : LoopExit P L X)
    {w0 w N : ℕ} (W : Warp L w0) (hw : w < 4) (hN : N % 182 = 34) {xs : ℕ → Inputs}
    (hch : ∀ l < 32, Chain xs (tileCount P L (w0 + l))) (IH : Val (L := L) xs w X w0 N)
    {l k : ℕ} (hl : l < 32) (hk : X.MatrixK (w0 + l, k) N) :
    (∃ d', stateAt (code L) X (w0 + l) (k + 1) = some (some d')) ∧
      ValAt (L := L) xs w X w0 l (k + 1) :=
  load_step F R E W hN (by decide) (j := 14) rfl (cert_code% 2236) rfl rfl rfl
    (T := T2236) (ip := 1) (by decide) rfl
    (ds := [1288, 1289, 1294, 1295]) (by decide) rfl (after := after_matrixLoadMx_14)
    (fun g d row own recv vs hs hv => by
      obtain ⟨s, dw, dp, dx⟩ := d
      cases hs
      rw [next_matrixLoadMx_14]
      simp only [hv])
    (fun _ _ _ => rfl)
    (q' := (.mma 20, T2237)) (pts_mem (ip := 0) rfl)
    (fun _ _ _ _ _ => rfl) (by kernel_rfl) IH hl hk

/-- Ordinal 35 (instruction 2237): u_acc[block 2w+1, columns 0..7] after 3 key blocks := u_acc[block
2w+1, columns 0..7] after 2 key blocks + k_decayed[:, keys 32..47] @ state copy[keys 32..47][block
2w+1, columns 0..7]. -/
theorem mstep_35 (F : Followed L mem0 X) (R : ComputeRef P L X) (E : LoopExit P L X)
    {w0 w N : ℕ} (W : Warp L w0) (hw : w < 4) (hN : N % 182 = 35) {xs : ℕ → Inputs}
    (hch : ∀ l < 32, Chain xs (tileCount P L (w0 + l))) (IH : Val (L := L) xs w X w0 N)
    {l k : ℕ} (hl : l < 32) (hk : X.MatrixK (w0 + l, k) N) :
    (∃ d', stateAt (code L) X (w0 + l) (k + 1) = some (some d')) ∧
      ValAt (L := L) xs w X w0 l (k + 1) :=
  mma_step F R E W hN (by decide) (jj := 20) rfl rfl (cert_code% 2237) rfl rfl rfl
    (a0 := 1233) (a1 := 1234) (a2 := 1235) (a3 := 1236) (b0 := 1264) (b1 := 1265) (c0 := 1266)
    (c1 := 1267) (c2 := 1268) (c3 := 1269) rfl (by kernel_rfl)
    (T := T2237) (ip := 0) (by decide) rfl
    (A := .keyBlock .kd 2) (B := .stateBlock 1 0 2) (C := some (.project .kd 1 0 2))
    (Z := .project .kd 1 0 3) (by kernel_rfl) (fun _ _ => rfl)
    (ds := [1317, 1318, 1319, 1320]) (by decide) rfl
    (Cd := fun _ _ => True) (after := after_warpMma_20)
    (fun g d own recv vs hs hv => by
      obtain ⟨s, dw, dp, dx⟩ := d
      cases hs
      rw [next_warpMma_20]
      simp only [hv]
      exact (across_pos trivial).symm)
    (M := T2238) (by kernel_rfl)
    (q' := (.mma 21, T2238)) (pts_mem (ip := 0) rfl)
    (fun x l g d vs hl hM => And.intro trivial (And.intro rfl hM))
    IH hl hk

/-- Ordinal 36 (instruction 2238): u_acc[block 2w+1, columns 8..15] after 3 key blocks :=
u_acc[block 2w+1, columns 8..15] after 2 key blocks + k_decayed[:, keys 32..47] @ state copy[keys
32..47][block 2w+1, columns 8..15]. -/
theorem mstep_36 (F : Followed L mem0 X) (R : ComputeRef P L X) (E : LoopExit P L X)
    {w0 w N : ℕ} (W : Warp L w0) (hw : w < 4) (hN : N % 182 = 36) {xs : ℕ → Inputs}
    (hch : ∀ l < 32, Chain xs (tileCount P L (w0 + l))) (IH : Val (L := L) xs w X w0 N)
    {l k : ℕ} (hl : l < 32) (hk : X.MatrixK (w0 + l, k) N) :
    (∃ d', stateAt (code L) X (w0 + l) (k + 1) = some (some d')) ∧
      ValAt (L := L) xs w X w0 l (k + 1) :=
  mma_step F R E W hN (by decide) (jj := 21) rfl rfl (cert_code% 2238) rfl rfl rfl
    (a0 := 1233) (a1 := 1234) (a2 := 1235) (a3 := 1236) (b0 := 1270) (b1 := 1271) (c0 := 1272)
    (c1 := 1273) (c2 := 1274) (c3 := 1275) rfl (by kernel_rfl)
    (T := T2238) (ip := 0) (by decide) rfl
    (A := .keyBlock .kd 2) (B := .stateBlock 1 1 2) (C := some (.project .kd 1 1 2))
    (Z := .project .kd 1 1 3) (by kernel_rfl) (fun _ _ => rfl)
    (ds := [1323, 1324, 1325, 1326]) (by decide) rfl
    (Cd := fun _ _ => True) (after := after_warpMma_21)
    (fun g d own recv vs hs hv => by
      obtain ⟨s, dw, dp, dx⟩ := d
      cases hs
      rw [next_warpMma_21]
      simp only [hv]
      exact (across_pos trivial).symm)
    (M := T2239) (by kernel_rfl)
    (q' := (.mma 22, T2239)) (pts_mem (ip := 0) rfl)
    (fun x l g d vs hl hM => And.intro trivial (And.intro rfl hM))
    IH hl hk

/-- Ordinal 37 (instruction 2239): out_acc[block 2w+1, columns 0..7] after 3 key blocks :=
out_acc[block 2w+1, columns 0..7] after 2 key blocks + q_decayed[:, keys 32..47] @ state copy[keys
32..47][block 2w+1, columns 0..7]. -/
theorem mstep_37 (F : Followed L mem0 X) (R : ComputeRef P L X) (E : LoopExit P L X)
    {w0 w N : ℕ} (W : Warp L w0) (hw : w < 4) (hN : N % 182 = 37) {xs : ℕ → Inputs}
    (hch : ∀ l < 32, Chain xs (tileCount P L (w0 + l))) (IH : Val (L := L) xs w X w0 N)
    {l k : ℕ} (hl : l < 32) (hk : X.MatrixK (w0 + l, k) N) :
    (∃ d', stateAt (code L) X (w0 + l) (k + 1) = some (some d')) ∧
      ValAt (L := L) xs w X w0 l (k + 1) :=
  mma_step F R E W hN (by decide) (jj := 22) rfl rfl (cert_code% 2239) rfl rfl rfl
    (a0 := 1249) (a1 := 1250) (a2 := 1251) (a3 := 1252) (b0 := 1264) (b1 := 1265) (c0 := 1276)
    (c1 := 1277) (c2 := 1278) (c3 := 1279) rfl (by kernel_rfl)
    (T := T2239) (ip := 0) (by decide) rfl
    (A := .keyBlock .qd 2) (B := .stateBlock 1 0 2) (C := some (.project .qd 1 0 2))
    (Z := .project .qd 1 0 3) (by kernel_rfl) (fun _ _ => rfl)
    (ds := [1327, 1328, 1329, 1330]) (by decide) rfl
    (Cd := fun _ _ => True) (after := after_warpMma_22)
    (fun g d own recv vs hs hv => by
      obtain ⟨s, dw, dp, dx⟩ := d
      cases hs
      rw [next_warpMma_22]
      simp only [hv]
      exact (across_pos trivial).symm)
    (M := T2240) (by kernel_rfl)
    (q' := (.mma 23, T2240)) (pts_mem (ip := 0) rfl)
    (fun x l g d vs hl hM => And.intro trivial (And.intro rfl hM))
    IH hl hk

/-- Ordinal 38 (instruction 2240): out_acc[block 2w+1, columns 8..15] after 3 key blocks :=
out_acc[block 2w+1, columns 8..15] after 2 key blocks + q_decayed[:, keys 32..47] @ state copy[keys
32..47][block 2w+1, columns 8..15]. -/
theorem mstep_38 (F : Followed L mem0 X) (R : ComputeRef P L X) (E : LoopExit P L X)
    {w0 w N : ℕ} (W : Warp L w0) (hw : w < 4) (hN : N % 182 = 38) {xs : ℕ → Inputs}
    (hch : ∀ l < 32, Chain xs (tileCount P L (w0 + l))) (IH : Val (L := L) xs w X w0 N)
    {l k : ℕ} (hl : l < 32) (hk : X.MatrixK (w0 + l, k) N) :
    (∃ d', stateAt (code L) X (w0 + l) (k + 1) = some (some d')) ∧
      ValAt (L := L) xs w X w0 l (k + 1) :=
  mma_step F R E W hN (by decide) (jj := 23) rfl rfl (cert_code% 2240) rfl rfl rfl
    (a0 := 1249) (a1 := 1250) (a2 := 1251) (a3 := 1252) (b0 := 1270) (b1 := 1271) (c0 := 1280)
    (c1 := 1281) (c2 := 1282) (c3 := 1283) rfl (by kernel_rfl)
    (T := T2240) (ip := 0) (by decide) rfl
    (A := .keyBlock .qd 2) (B := .stateBlock 1 1 2) (C := some (.project .qd 1 1 2))
    (Z := .project .qd 1 1 3) (by kernel_rfl) (fun _ _ => rfl)
    (ds := [1331, 1332, 1333, 1334]) (by decide) rfl
    (Cd := fun _ _ => True) (after := after_warpMma_23)
    (fun g d own recv vs hs hv => by
      obtain ⟨s, dw, dp, dx⟩ := d
      cases hs
      rw [next_warpMma_23]
      simp only [hv]
      exact (across_pos trivial).symm)
    (M := T2241) (by kernel_rfl)
    (q' := (.rd 15, T2241)) (pts_mem (ip := 0) rfl)
    (fun x l g d vs hl hM => And.intro trivial (And.intro rfl hM))
    IH hl hk

/-- Ordinal 39 (instruction 2241): B operands: state copy[keys 48..63][block 2w+1, columns 0..7] and
state copy[keys 48..63][block 2w+1, columns 8..15]. -/
theorem mstep_39 (F : Followed L mem0 X) (R : ComputeRef P L X) (E : LoopExit P L X)
    {w0 w N : ℕ} (W : Warp L w0) (hw : w < 4) (hN : N % 182 = 39) {xs : ℕ → Inputs}
    (hch : ∀ l < 32, Chain xs (tileCount P L (w0 + l))) (IH : Val (L := L) xs w X w0 N)
    {l k : ℕ} (hl : l < 32) (hk : X.MatrixK (w0 + l, k) N) :
    (∃ d', stateAt (code L) X (w0 + l) (k + 1) = some (some d')) ∧
      ValAt (L := L) xs w X w0 l (k + 1) :=
  load_step F R E W hN (by decide) (j := 15) rfl (cert_code% 2241) rfl rfl rfl
    (T := T2241) (ip := 1) (by decide) rfl
    (ds := [1315, 1316, 1321, 1322]) (by decide) rfl (after := after_matrixLoadMx_15)
    (fun g d row own recv vs hs hv => by
      obtain ⟨s, dw, dp, dx⟩ := d
      cases hs
      rw [next_matrixLoadMx_15]
      simp only [hv])
    (fun _ _ _ => rfl)
    (q' := (.mma 24, T2242)) (pts_mem (ip := 0) rfl)
    (fun _ _ _ _ _ => rfl) (by kernel_rfl) IH hl hk

/-- Ordinal 40 (instruction 2242): u_acc[block 2w+0, columns 0..7] after 4 key blocks := u_acc[block
2w+0, columns 0..7] after 3 key blocks + k_decayed[:, keys 48..63] @ state copy[keys 48..63][block
2w+0, columns 0..7]. -/
theorem mstep_40 (F : Followed L mem0 X) (R : ComputeRef P L X) (E : LoopExit P L X)
    {w0 w N : ℕ} (W : Warp L w0) (hw : w < 4) (hN : N % 182 = 40) {xs : ℕ → Inputs}
    (hch : ∀ l < 32, Chain xs (tileCount P L (w0 + l))) (IH : Val (L := L) xs w X w0 N)
    {l k : ℕ} (hl : l < 32) (hk : X.MatrixK (w0 + l, k) N) :
    (∃ d', stateAt (code L) X (w0 + l) (k + 1) = some (some d')) ∧
      ValAt (L := L) xs w X w0 l (k + 1) :=
  mma_step F R E W hN (by decide) (jj := 24) rfl rfl (cert_code% 2242) rfl rfl rfl
    (a0 := 1284) (a1 := 1285) (a2 := 1286) (a3 := 1287) (b0 := 1288) (b1 := 1289) (c0 := 1290)
    (c1 := 1291) (c2 := 1292) (c3 := 1293) rfl (by kernel_rfl)
    (T := T2242) (ip := 0) (by decide) rfl
    (A := .keyBlock .kd 3) (B := .stateBlock 0 0 3) (C := some (.project .kd 0 0 3))
    (Z := .project .kd 0 0 4) (by kernel_rfl) (fun _ _ => rfl)
    (ds := [1341, 1342, 1343, 1344]) (by decide) rfl
    (Cd := fun _ _ => True) (after := after_warpMma_24)
    (fun g d own recv vs hs hv => by
      obtain ⟨s, dw, dp, dx⟩ := d
      cases hs
      rw [next_warpMma_24]
      simp only [hv]
      exact (across_pos trivial).symm)
    (M := T2243) (by kernel_rfl)
    (q' := (.mma 25, T2243)) (pts_mem (ip := 0) rfl)
    (fun x l g d vs hl hM => And.intro trivial (And.intro rfl hM))
    IH hl hk

/-- Ordinal 41 (instruction 2243): u_acc[block 2w+0, columns 8..15] after 4 key blocks :=
u_acc[block 2w+0, columns 8..15] after 3 key blocks + k_decayed[:, keys 48..63] @ state copy[keys
48..63][block 2w+0, columns 8..15]. -/
theorem mstep_41 (F : Followed L mem0 X) (R : ComputeRef P L X) (E : LoopExit P L X)
    {w0 w N : ℕ} (W : Warp L w0) (hw : w < 4) (hN : N % 182 = 41) {xs : ℕ → Inputs}
    (hch : ∀ l < 32, Chain xs (tileCount P L (w0 + l))) (IH : Val (L := L) xs w X w0 N)
    {l k : ℕ} (hl : l < 32) (hk : X.MatrixK (w0 + l, k) N) :
    (∃ d', stateAt (code L) X (w0 + l) (k + 1) = some (some d')) ∧
      ValAt (L := L) xs w X w0 l (k + 1) :=
  mma_step F R E W hN (by decide) (jj := 25) rfl rfl (cert_code% 2243) rfl rfl rfl
    (a0 := 1284) (a1 := 1285) (a2 := 1286) (a3 := 1287) (b0 := 1294) (b1 := 1295) (c0 := 1296)
    (c1 := 1297) (c2 := 1298) (c3 := 1299) rfl (by kernel_rfl)
    (T := T2243) (ip := 0) (by decide) rfl
    (A := .keyBlock .kd 3) (B := .stateBlock 0 1 3) (C := some (.project .kd 0 1 3))
    (Z := .project .kd 0 1 4) (by kernel_rfl) (fun _ _ => rfl)
    (ds := [1347, 1348, 1349, 1350]) (by decide) rfl
    (Cd := fun _ _ => True) (after := after_warpMma_25)
    (fun g d own recv vs hs hv => by
      obtain ⟨s, dw, dp, dx⟩ := d
      cases hs
      rw [next_warpMma_25]
      simp only [hv]
      exact (across_pos trivial).symm)
    (M := T2244) (by kernel_rfl)
    (q' := (.mma 26, T2244)) (pts_mem (ip := 0) rfl)
    (fun x l g d vs hl hM => And.intro trivial (And.intro rfl hM))
    IH hl hk

/-- Ordinal 42 (instruction 2244): out_acc[block 2w+0, columns 0..7] after 4 key blocks :=
out_acc[block 2w+0, columns 0..7] after 3 key blocks + q_decayed[:, keys 48..63] @ state copy[keys
48..63][block 2w+0, columns 0..7]. -/
theorem mstep_42 (F : Followed L mem0 X) (R : ComputeRef P L X) (E : LoopExit P L X)
    {w0 w N : ℕ} (W : Warp L w0) (hw : w < 4) (hN : N % 182 = 42) {xs : ℕ → Inputs}
    (hch : ∀ l < 32, Chain xs (tileCount P L (w0 + l))) (IH : Val (L := L) xs w X w0 N)
    {l k : ℕ} (hl : l < 32) (hk : X.MatrixK (w0 + l, k) N) :
    (∃ d', stateAt (code L) X (w0 + l) (k + 1) = some (some d')) ∧
      ValAt (L := L) xs w X w0 l (k + 1) :=
  mma_step F R E W hN (by decide) (jj := 26) rfl rfl (cert_code% 2244) rfl rfl rfl
    (a0 := 1300) (a1 := 1301) (a2 := 1302) (a3 := 1303) (b0 := 1288) (b1 := 1289) (c0 := 1304)
    (c1 := 1305) (c2 := 1306) (c3 := 1307) rfl (by kernel_rfl)
    (T := T2244) (ip := 0) (by decide) rfl
    (A := .keyBlock .qd 3) (B := .stateBlock 0 0 3) (C := some (.project .qd 0 0 3))
    (Z := .project .qd 0 0 4) (by kernel_rfl) (fun _ _ => rfl)
    (ds := [1355, 1356, 1357, 1358]) (by decide) rfl
    (Cd := fun _ _ => True) (after := after_warpMma_26)
    (fun g d own recv vs hs hv => by
      obtain ⟨s, dw, dp, dx⟩ := d
      cases hs
      rw [next_warpMma_26]
      simp only [hv]
      exact (across_pos trivial).symm)
    (M := T2245) (by kernel_rfl)
    (q' := (.mma 27, T2245)) (pts_mem (ip := 0) rfl)
    (fun x l g d vs hl hM => And.intro trivial (And.intro rfl hM))
    IH hl hk

/-- Ordinal 43 (instruction 2245): out_acc[block 2w+0, columns 8..15] after 4 key blocks :=
out_acc[block 2w+0, columns 8..15] after 3 key blocks + q_decayed[:, keys 48..63] @ state copy[keys
48..63][block 2w+0, columns 8..15]. -/
theorem mstep_43 (F : Followed L mem0 X) (R : ComputeRef P L X) (E : LoopExit P L X)
    {w0 w N : ℕ} (W : Warp L w0) (hw : w < 4) (hN : N % 182 = 43) {xs : ℕ → Inputs}
    (hch : ∀ l < 32, Chain xs (tileCount P L (w0 + l))) (IH : Val (L := L) xs w X w0 N)
    {l k : ℕ} (hl : l < 32) (hk : X.MatrixK (w0 + l, k) N) :
    (∃ d', stateAt (code L) X (w0 + l) (k + 1) = some (some d')) ∧
      ValAt (L := L) xs w X w0 l (k + 1) :=
  mma_step F R E W hN (by decide) (jj := 27) rfl rfl (cert_code% 2245) rfl rfl rfl
    (a0 := 1300) (a1 := 1301) (a2 := 1302) (a3 := 1303) (b0 := 1294) (b1 := 1295) (c0 := 1308)
    (c1 := 1309) (c2 := 1310) (c3 := 1311) rfl (by kernel_rfl)
    (T := T2245) (ip := 0) (by decide) rfl
    (A := .keyBlock .qd 3) (B := .stateBlock 0 1 3) (C := some (.project .qd 0 1 3))
    (Z := .project .qd 0 1 4) (by kernel_rfl) (fun _ _ => rfl)
    (ds := [1359, 1360, 1361, 1362]) (by decide) rfl
    (Cd := fun _ _ => True) (after := after_warpMma_27)
    (fun g d own recv vs hs hv => by
      obtain ⟨s, dw, dp, dx⟩ := d
      cases hs
      rw [next_warpMma_27]
      simp only [hv]
      exact (across_pos trivial).symm)
    (M := T2247) (by kernel_rfl)
    (q' := (.rd 16, T2247)) (pts_mem (ip := 0) rfl)
    (fun x l g d vs hl hM => And.intro trivial (And.intro rfl hM))
    IH hl hk

/-- Ordinal 44 (instruction 2247): A operand: k_decayed[:, keys 64..79]. -/
theorem mstep_44 (F : Followed L mem0 X) (R : ComputeRef P L X) (E : LoopExit P L X)
    {w0 w N : ℕ} (W : Warp L w0) (hw : w < 4) (hN : N % 182 = 44) {xs : ℕ → Inputs}
    (hch : ∀ l < 32, Chain xs (tileCount P L (w0 + l))) (IH : Val (L := L) xs w X w0 N)
    {l k : ℕ} (hl : l < 32) (hk : X.MatrixK (w0 + l, k) N) :
    (∃ d', stateAt (code L) X (w0 + l) (k + 1) = some (some d')) ∧
      ValAt (L := L) xs w X w0 l (k + 1) :=
  load_step F R E W hN (by decide) (j := 16) rfl (cert_code% 2247) rfl rfl rfl
    (T := T2247) (ip := 1) (by decide) rfl
    (ds := [1335, 1336, 1337, 1338]) (by decide) rfl (after := after_matrixLoadMx_16)
    (fun g d row own recv vs hs hv => by
      obtain ⟨s, dw, dp, dx⟩ := d
      cases hs
      rw [next_matrixLoadMx_16]
      simp only [hv])
    (fun _ _ _ => rfl)
    (q' := (.rd 17, T2249)) (pts_mem (ip := 0) rfl)
    (fun _ _ _ _ _ => rfl) (by kernel_rfl) IH hl hk

/-- Ordinal 45 (instruction 2249): A operand: q_decayed[:, keys 64..79]. -/
theorem mstep_45 (F : Followed L mem0 X) (R : ComputeRef P L X) (E : LoopExit P L X)
    {w0 w N : ℕ} (W : Warp L w0) (hw : w < 4) (hN : N % 182 = 45) {xs : ℕ → Inputs}
    (hch : ∀ l < 32, Chain xs (tileCount P L (w0 + l))) (IH : Val (L := L) xs w X w0 N)
    {l k : ℕ} (hl : l < 32) (hk : X.MatrixK (w0 + l, k) N) :
    (∃ d', stateAt (code L) X (w0 + l) (k + 1) = some (some d')) ∧
      ValAt (L := L) xs w X w0 l (k + 1) :=
  load_step F R E W hN (by decide) (j := 17) rfl (cert_code% 2249) rfl rfl rfl
    (T := T2249) (ip := 1) (by decide) rfl
    (ds := [1351, 1352, 1353, 1354]) (by decide) rfl (after := after_matrixLoadMx_17)
    (fun g d row own recv vs hs hv => by
      obtain ⟨s, dw, dp, dx⟩ := d
      cases hs
      rw [next_matrixLoadMx_17]
      simp only [hv])
    (fun _ _ _ => rfl)
    (q' := (.rd 18, T2250)) (pts_mem (ip := 0) rfl)
    (fun _ _ _ _ _ => rfl) (by kernel_rfl) IH hl hk

/-- Ordinal 46 (instruction 2250): B operands: state copy[keys 64..79][block 2w+0, columns 0..7] and
state copy[keys 64..79][block 2w+0, columns 8..15]. -/
theorem mstep_46 (F : Followed L mem0 X) (R : ComputeRef P L X) (E : LoopExit P L X)
    {w0 w N : ℕ} (W : Warp L w0) (hw : w < 4) (hN : N % 182 = 46) {xs : ℕ → Inputs}
    (hch : ∀ l < 32, Chain xs (tileCount P L (w0 + l))) (IH : Val (L := L) xs w X w0 N)
    {l k : ℕ} (hl : l < 32) (hk : X.MatrixK (w0 + l, k) N) :
    (∃ d', stateAt (code L) X (w0 + l) (k + 1) = some (some d')) ∧
      ValAt (L := L) xs w X w0 l (k + 1) :=
  load_step F R E W hN (by decide) (j := 18) rfl (cert_code% 2250) rfl rfl rfl
    (T := T2250) (ip := 1) (by decide) rfl
    (ds := [1339, 1340, 1345, 1346]) (by decide) rfl (after := after_matrixLoadMx_18)
    (fun g d row own recv vs hs hv => by
      obtain ⟨s, dw, dp, dx⟩ := d
      cases hs
      rw [next_matrixLoadMx_18]
      simp only [hv])
    (fun _ _ _ => rfl)
    (q' := (.mma 28, T2251)) (pts_mem (ip := 0) rfl)
    (fun _ _ _ _ _ => rfl) (by kernel_rfl) IH hl hk

/-- Ordinal 47 (instruction 2251): u_acc[block 2w+1, columns 0..7] after 4 key blocks := u_acc[block
2w+1, columns 0..7] after 3 key blocks + k_decayed[:, keys 48..63] @ state copy[keys 48..63][block
2w+1, columns 0..7]. -/
theorem mstep_47 (F : Followed L mem0 X) (R : ComputeRef P L X) (E : LoopExit P L X)
    {w0 w N : ℕ} (W : Warp L w0) (hw : w < 4) (hN : N % 182 = 47) {xs : ℕ → Inputs}
    (hch : ∀ l < 32, Chain xs (tileCount P L (w0 + l))) (IH : Val (L := L) xs w X w0 N)
    {l k : ℕ} (hl : l < 32) (hk : X.MatrixK (w0 + l, k) N) :
    (∃ d', stateAt (code L) X (w0 + l) (k + 1) = some (some d')) ∧
      ValAt (L := L) xs w X w0 l (k + 1) :=
  mma_step F R E W hN (by decide) (jj := 28) rfl rfl (cert_code% 2251) rfl rfl rfl
    (a0 := 1284) (a1 := 1285) (a2 := 1286) (a3 := 1287) (b0 := 1315) (b1 := 1316) (c0 := 1317)
    (c1 := 1318) (c2 := 1319) (c3 := 1320) rfl (by kernel_rfl)
    (T := T2251) (ip := 0) (by decide) rfl
    (A := .keyBlock .kd 3) (B := .stateBlock 1 0 3) (C := some (.project .kd 1 0 3))
    (Z := .project .kd 1 0 4) (by kernel_rfl) (fun _ _ => rfl)
    (ds := [1368, 1369, 1370, 1371]) (by decide) rfl
    (Cd := fun _ _ => True) (after := after_warpMma_28)
    (fun g d own recv vs hs hv => by
      obtain ⟨s, dw, dp, dx⟩ := d
      cases hs
      rw [next_warpMma_28]
      simp only [hv]
      exact (across_pos trivial).symm)
    (M := T2252) (by kernel_rfl)
    (q' := (.mma 29, T2252)) (pts_mem (ip := 0) rfl)
    (fun x l g d vs hl hM => And.intro trivial (And.intro rfl hM))
    IH hl hk

/-- Ordinal 48 (instruction 2252): u_acc[block 2w+1, columns 8..15] after 4 key blocks :=
u_acc[block 2w+1, columns 8..15] after 3 key blocks + k_decayed[:, keys 48..63] @ state copy[keys
48..63][block 2w+1, columns 8..15]. -/
theorem mstep_48 (F : Followed L mem0 X) (R : ComputeRef P L X) (E : LoopExit P L X)
    {w0 w N : ℕ} (W : Warp L w0) (hw : w < 4) (hN : N % 182 = 48) {xs : ℕ → Inputs}
    (hch : ∀ l < 32, Chain xs (tileCount P L (w0 + l))) (IH : Val (L := L) xs w X w0 N)
    {l k : ℕ} (hl : l < 32) (hk : X.MatrixK (w0 + l, k) N) :
    (∃ d', stateAt (code L) X (w0 + l) (k + 1) = some (some d')) ∧
      ValAt (L := L) xs w X w0 l (k + 1) :=
  mma_step F R E W hN (by decide) (jj := 29) rfl rfl (cert_code% 2252) rfl rfl rfl
    (a0 := 1284) (a1 := 1285) (a2 := 1286) (a3 := 1287) (b0 := 1321) (b1 := 1322) (c0 := 1323)
    (c1 := 1324) (c2 := 1325) (c3 := 1326) rfl (by kernel_rfl)
    (T := T2252) (ip := 0) (by decide) rfl
    (A := .keyBlock .kd 3) (B := .stateBlock 1 1 3) (C := some (.project .kd 1 1 3))
    (Z := .project .kd 1 1 4) (by kernel_rfl) (fun _ _ => rfl)
    (ds := [1374, 1375, 1376, 1377]) (by decide) rfl
    (Cd := fun _ _ => True) (after := after_warpMma_29)
    (fun g d own recv vs hs hv => by
      obtain ⟨s, dw, dp, dx⟩ := d
      cases hs
      rw [next_warpMma_29]
      simp only [hv]
      exact (across_pos trivial).symm)
    (M := T2253) (by kernel_rfl)
    (q' := (.mma 30, T2253)) (pts_mem (ip := 0) rfl)
    (fun x l g d vs hl hM => And.intro trivial (And.intro rfl hM))
    IH hl hk

/-- Ordinal 49 (instruction 2253): out_acc[block 2w+1, columns 0..7] after 4 key blocks :=
out_acc[block 2w+1, columns 0..7] after 3 key blocks + q_decayed[:, keys 48..63] @ state copy[keys
48..63][block 2w+1, columns 0..7]. -/
theorem mstep_49 (F : Followed L mem0 X) (R : ComputeRef P L X) (E : LoopExit P L X)
    {w0 w N : ℕ} (W : Warp L w0) (hw : w < 4) (hN : N % 182 = 49) {xs : ℕ → Inputs}
    (hch : ∀ l < 32, Chain xs (tileCount P L (w0 + l))) (IH : Val (L := L) xs w X w0 N)
    {l k : ℕ} (hl : l < 32) (hk : X.MatrixK (w0 + l, k) N) :
    (∃ d', stateAt (code L) X (w0 + l) (k + 1) = some (some d')) ∧
      ValAt (L := L) xs w X w0 l (k + 1) :=
  mma_step F R E W hN (by decide) (jj := 30) rfl rfl (cert_code% 2253) rfl rfl rfl
    (a0 := 1300) (a1 := 1301) (a2 := 1302) (a3 := 1303) (b0 := 1315) (b1 := 1316) (c0 := 1327)
    (c1 := 1328) (c2 := 1329) (c3 := 1330) rfl (by kernel_rfl)
    (T := T2253) (ip := 0) (by decide) rfl
    (A := .keyBlock .qd 3) (B := .stateBlock 1 0 3) (C := some (.project .qd 1 0 3))
    (Z := .project .qd 1 0 4) (by kernel_rfl) (fun _ _ => rfl)
    (ds := [1378, 1379, 1380, 1381]) (by decide) rfl
    (Cd := fun _ _ => True) (after := after_warpMma_30)
    (fun g d own recv vs hs hv => by
      obtain ⟨s, dw, dp, dx⟩ := d
      cases hs
      rw [next_warpMma_30]
      simp only [hv]
      exact (across_pos trivial).symm)
    (M := T2254) (by kernel_rfl)
    (q' := (.mma 31, T2254)) (pts_mem (ip := 0) rfl)
    (fun x l g d vs hl hM => And.intro trivial (And.intro rfl hM))
    IH hl hk

/-- Ordinal 50 (instruction 2254): out_acc[block 2w+1, columns 8..15] after 4 key blocks :=
out_acc[block 2w+1, columns 8..15] after 3 key blocks + q_decayed[:, keys 48..63] @ state copy[keys
48..63][block 2w+1, columns 8..15]. -/
theorem mstep_50 (F : Followed L mem0 X) (R : ComputeRef P L X) (E : LoopExit P L X)
    {w0 w N : ℕ} (W : Warp L w0) (hw : w < 4) (hN : N % 182 = 50) {xs : ℕ → Inputs}
    (hch : ∀ l < 32, Chain xs (tileCount P L (w0 + l))) (IH : Val (L := L) xs w X w0 N)
    {l k : ℕ} (hl : l < 32) (hk : X.MatrixK (w0 + l, k) N) :
    (∃ d', stateAt (code L) X (w0 + l) (k + 1) = some (some d')) ∧
      ValAt (L := L) xs w X w0 l (k + 1) :=
  mma_step F R E W hN (by decide) (jj := 31) rfl rfl (cert_code% 2254) rfl rfl rfl
    (a0 := 1300) (a1 := 1301) (a2 := 1302) (a3 := 1303) (b0 := 1321) (b1 := 1322) (c0 := 1331)
    (c1 := 1332) (c2 := 1333) (c3 := 1334) rfl (by kernel_rfl)
    (T := T2254) (ip := 0) (by decide) rfl
    (A := .keyBlock .qd 3) (B := .stateBlock 1 1 3) (C := some (.project .qd 1 1 3))
    (Z := .project .qd 1 1 4) (by kernel_rfl) (fun _ _ => rfl)
    (ds := [1382, 1383, 1384, 1385]) (by decide) rfl
    (Cd := fun _ _ => True) (after := after_warpMma_31)
    (fun g d own recv vs hs hv => by
      obtain ⟨s, dw, dp, dx⟩ := d
      cases hs
      rw [next_warpMma_31]
      simp only [hv]
      exact (across_pos trivial).symm)
    (M := T2255) (by kernel_rfl)
    (q' := (.rd 19, T2255)) (pts_mem (ip := 0) rfl)
    (fun x l g d vs hl hM => And.intro trivial (And.intro rfl hM))
    IH hl hk

/-- Ordinal 51 (instruction 2255): B operands: state copy[keys 64..79][block 2w+1, columns 0..7] and
state copy[keys 64..79][block 2w+1, columns 8..15]. -/
theorem mstep_51 (F : Followed L mem0 X) (R : ComputeRef P L X) (E : LoopExit P L X)
    {w0 w N : ℕ} (W : Warp L w0) (hw : w < 4) (hN : N % 182 = 51) {xs : ℕ → Inputs}
    (hch : ∀ l < 32, Chain xs (tileCount P L (w0 + l))) (IH : Val (L := L) xs w X w0 N)
    {l k : ℕ} (hl : l < 32) (hk : X.MatrixK (w0 + l, k) N) :
    (∃ d', stateAt (code L) X (w0 + l) (k + 1) = some (some d')) ∧
      ValAt (L := L) xs w X w0 l (k + 1) :=
  load_step F R E W hN (by decide) (j := 19) rfl (cert_code% 2255) rfl rfl rfl
    (T := T2255) (ip := 1) (by decide) rfl
    (ds := [1366, 1367, 1372, 1373]) (by decide) rfl (after := after_matrixLoadMx_19)
    (fun g d row own recv vs hs hv => by
      obtain ⟨s, dw, dp, dx⟩ := d
      cases hs
      rw [next_matrixLoadMx_19]
      simp only [hv])
    (fun _ _ _ => rfl)
    (q' := (.mma 32, T2256)) (pts_mem (ip := 0) rfl)
    (fun _ _ _ _ _ => rfl) (by kernel_rfl) IH hl hk

/-- Ordinal 52 (instruction 2256): u_acc[block 2w+0, columns 0..7] after 5 key blocks := u_acc[block
2w+0, columns 0..7] after 4 key blocks + k_decayed[:, keys 64..79] @ state copy[keys 64..79][block
2w+0, columns 0..7]. -/
theorem mstep_52 (F : Followed L mem0 X) (R : ComputeRef P L X) (E : LoopExit P L X)
    {w0 w N : ℕ} (W : Warp L w0) (hw : w < 4) (hN : N % 182 = 52) {xs : ℕ → Inputs}
    (hch : ∀ l < 32, Chain xs (tileCount P L (w0 + l))) (IH : Val (L := L) xs w X w0 N)
    {l k : ℕ} (hl : l < 32) (hk : X.MatrixK (w0 + l, k) N) :
    (∃ d', stateAt (code L) X (w0 + l) (k + 1) = some (some d')) ∧
      ValAt (L := L) xs w X w0 l (k + 1) :=
  mma_step F R E W hN (by decide) (jj := 32) rfl rfl (cert_code% 2256) rfl rfl rfl
    (a0 := 1335) (a1 := 1336) (a2 := 1337) (a3 := 1338) (b0 := 1339) (b1 := 1340) (c0 := 1341)
    (c1 := 1342) (c2 := 1343) (c3 := 1344) rfl (by kernel_rfl)
    (T := T2256) (ip := 0) (by decide) rfl
    (A := .keyBlock .kd 4) (B := .stateBlock 0 0 4) (C := some (.project .kd 0 0 4))
    (Z := .project .kd 0 0 5) (by kernel_rfl) (fun _ _ => rfl)
    (ds := [1392, 1393, 1394, 1395]) (by decide) rfl
    (Cd := fun _ _ => True) (after := after_warpMma_32)
    (fun g d own recv vs hs hv => by
      obtain ⟨s, dw, dp, dx⟩ := d
      cases hs
      rw [next_warpMma_32]
      simp only [hv]
      exact (across_pos trivial).symm)
    (M := T2257) (by kernel_rfl)
    (q' := (.mma 33, T2257)) (pts_mem (ip := 0) rfl)
    (fun x l g d vs hl hM => And.intro trivial (And.intro rfl hM))
    IH hl hk

/-- Ordinal 53 (instruction 2257): u_acc[block 2w+0, columns 8..15] after 5 key blocks :=
u_acc[block 2w+0, columns 8..15] after 4 key blocks + k_decayed[:, keys 64..79] @ state copy[keys
64..79][block 2w+0, columns 8..15]. -/
theorem mstep_53 (F : Followed L mem0 X) (R : ComputeRef P L X) (E : LoopExit P L X)
    {w0 w N : ℕ} (W : Warp L w0) (hw : w < 4) (hN : N % 182 = 53) {xs : ℕ → Inputs}
    (hch : ∀ l < 32, Chain xs (tileCount P L (w0 + l))) (IH : Val (L := L) xs w X w0 N)
    {l k : ℕ} (hl : l < 32) (hk : X.MatrixK (w0 + l, k) N) :
    (∃ d', stateAt (code L) X (w0 + l) (k + 1) = some (some d')) ∧
      ValAt (L := L) xs w X w0 l (k + 1) :=
  mma_step F R E W hN (by decide) (jj := 33) rfl rfl (cert_code% 2257) rfl rfl rfl
    (a0 := 1335) (a1 := 1336) (a2 := 1337) (a3 := 1338) (b0 := 1345) (b1 := 1346) (c0 := 1347)
    (c1 := 1348) (c2 := 1349) (c3 := 1350) rfl (by kernel_rfl)
    (T := T2257) (ip := 0) (by decide) rfl
    (A := .keyBlock .kd 4) (B := .stateBlock 0 1 4) (C := some (.project .kd 0 1 4))
    (Z := .project .kd 0 1 5) (by kernel_rfl) (fun _ _ => rfl)
    (ds := [1398, 1399, 1400, 1401]) (by decide) rfl
    (Cd := fun _ _ => True) (after := after_warpMma_33)
    (fun g d own recv vs hs hv => by
      obtain ⟨s, dw, dp, dx⟩ := d
      cases hs
      rw [next_warpMma_33]
      simp only [hv]
      exact (across_pos trivial).symm)
    (M := T2258) (by kernel_rfl)
    (q' := (.mma 34, T2258)) (pts_mem (ip := 0) rfl)
    (fun x l g d vs hl hM => And.intro trivial (And.intro rfl hM))
    IH hl hk

/-- Ordinal 54 (instruction 2258): out_acc[block 2w+0, columns 0..7] after 5 key blocks :=
out_acc[block 2w+0, columns 0..7] after 4 key blocks + q_decayed[:, keys 64..79] @ state copy[keys
64..79][block 2w+0, columns 0..7]. -/
theorem mstep_54 (F : Followed L mem0 X) (R : ComputeRef P L X) (E : LoopExit P L X)
    {w0 w N : ℕ} (W : Warp L w0) (hw : w < 4) (hN : N % 182 = 54) {xs : ℕ → Inputs}
    (hch : ∀ l < 32, Chain xs (tileCount P L (w0 + l))) (IH : Val (L := L) xs w X w0 N)
    {l k : ℕ} (hl : l < 32) (hk : X.MatrixK (w0 + l, k) N) :
    (∃ d', stateAt (code L) X (w0 + l) (k + 1) = some (some d')) ∧
      ValAt (L := L) xs w X w0 l (k + 1) :=
  mma_step F R E W hN (by decide) (jj := 34) rfl rfl (cert_code% 2258) rfl rfl rfl
    (a0 := 1351) (a1 := 1352) (a2 := 1353) (a3 := 1354) (b0 := 1339) (b1 := 1340) (c0 := 1355)
    (c1 := 1356) (c2 := 1357) (c3 := 1358) rfl (by kernel_rfl)
    (T := T2258) (ip := 0) (by decide) rfl
    (A := .keyBlock .qd 4) (B := .stateBlock 0 0 4) (C := some (.project .qd 0 0 4))
    (Z := .project .qd 0 0 5) (by kernel_rfl) (fun _ _ => rfl)
    (ds := [1406, 1407, 1408, 1409]) (by decide) rfl
    (Cd := fun _ _ => True) (after := after_warpMma_34)
    (fun g d own recv vs hs hv => by
      obtain ⟨s, dw, dp, dx⟩ := d
      cases hs
      rw [next_warpMma_34]
      simp only [hv]
      exact (across_pos trivial).symm)
    (M := T2259) (by kernel_rfl)
    (q' := (.mma 35, T2259)) (pts_mem (ip := 0) rfl)
    (fun x l g d vs hl hM => And.intro trivial (And.intro rfl hM))
    IH hl hk

/-- Ordinal 55 (instruction 2259): out_acc[block 2w+0, columns 8..15] after 5 key blocks :=
out_acc[block 2w+0, columns 8..15] after 4 key blocks + q_decayed[:, keys 64..79] @ state copy[keys
64..79][block 2w+0, columns 8..15]. -/
theorem mstep_55 (F : Followed L mem0 X) (R : ComputeRef P L X) (E : LoopExit P L X)
    {w0 w N : ℕ} (W : Warp L w0) (hw : w < 4) (hN : N % 182 = 55) {xs : ℕ → Inputs}
    (hch : ∀ l < 32, Chain xs (tileCount P L (w0 + l))) (IH : Val (L := L) xs w X w0 N)
    {l k : ℕ} (hl : l < 32) (hk : X.MatrixK (w0 + l, k) N) :
    (∃ d', stateAt (code L) X (w0 + l) (k + 1) = some (some d')) ∧
      ValAt (L := L) xs w X w0 l (k + 1) :=
  mma_step F R E W hN (by decide) (jj := 35) rfl rfl (cert_code% 2259) rfl rfl rfl
    (a0 := 1351) (a1 := 1352) (a2 := 1353) (a3 := 1354) (b0 := 1345) (b1 := 1346) (c0 := 1359)
    (c1 := 1360) (c2 := 1361) (c3 := 1362) rfl (by kernel_rfl)
    (T := T2259) (ip := 0) (by decide) rfl
    (A := .keyBlock .qd 4) (B := .stateBlock 0 1 4) (C := some (.project .qd 0 1 4))
    (Z := .project .qd 0 1 5) (by kernel_rfl) (fun _ _ => rfl)
    (ds := [1410, 1411, 1412, 1413]) (by decide) rfl
    (Cd := fun _ _ => True) (after := after_warpMma_35)
    (fun g d own recv vs hs hv => by
      obtain ⟨s, dw, dp, dx⟩ := d
      cases hs
      rw [next_warpMma_35]
      simp only [hv]
      exact (across_pos trivial).symm)
    (M := T2261) (by kernel_rfl)
    (q' := (.rd 20, T2261)) (pts_mem (ip := 0) rfl)
    (fun x l g d vs hl hM => And.intro trivial (And.intro rfl hM))
    IH hl hk

/-- Ordinal 56 (instruction 2261): A operand: k_decayed[:, keys 80..95]. -/
theorem mstep_56 (F : Followed L mem0 X) (R : ComputeRef P L X) (E : LoopExit P L X)
    {w0 w N : ℕ} (W : Warp L w0) (hw : w < 4) (hN : N % 182 = 56) {xs : ℕ → Inputs}
    (hch : ∀ l < 32, Chain xs (tileCount P L (w0 + l))) (IH : Val (L := L) xs w X w0 N)
    {l k : ℕ} (hl : l < 32) (hk : X.MatrixK (w0 + l, k) N) :
    (∃ d', stateAt (code L) X (w0 + l) (k + 1) = some (some d')) ∧
      ValAt (L := L) xs w X w0 l (k + 1) :=
  load_step F R E W hN (by decide) (j := 20) rfl (cert_code% 2261) rfl rfl rfl
    (T := T2261) (ip := 1) (by decide) rfl
    (ds := [1386, 1387, 1388, 1389]) (by decide) rfl (after := after_matrixLoadMx_20)
    (fun g d row own recv vs hs hv => by
      obtain ⟨s, dw, dp, dx⟩ := d
      cases hs
      rw [next_matrixLoadMx_20]
      simp only [hv])
    (fun _ _ _ => rfl)
    (q' := (.rd 21, T2263)) (pts_mem (ip := 0) rfl)
    (fun _ _ _ _ _ => rfl) (by kernel_rfl) IH hl hk

/-- Ordinal 57 (instruction 2263): A operand: q_decayed[:, keys 80..95]. -/
theorem mstep_57 (F : Followed L mem0 X) (R : ComputeRef P L X) (E : LoopExit P L X)
    {w0 w N : ℕ} (W : Warp L w0) (hw : w < 4) (hN : N % 182 = 57) {xs : ℕ → Inputs}
    (hch : ∀ l < 32, Chain xs (tileCount P L (w0 + l))) (IH : Val (L := L) xs w X w0 N)
    {l k : ℕ} (hl : l < 32) (hk : X.MatrixK (w0 + l, k) N) :
    (∃ d', stateAt (code L) X (w0 + l) (k + 1) = some (some d')) ∧
      ValAt (L := L) xs w X w0 l (k + 1) :=
  load_step F R E W hN (by decide) (j := 21) rfl (cert_code% 2263) rfl rfl rfl
    (T := T2263) (ip := 1) (by decide) rfl
    (ds := [1402, 1403, 1404, 1405]) (by decide) rfl (after := after_matrixLoadMx_21)
    (fun g d row own recv vs hs hv => by
      obtain ⟨s, dw, dp, dx⟩ := d
      cases hs
      rw [next_matrixLoadMx_21]
      simp only [hv])
    (fun _ _ _ => rfl)
    (q' := (.rd 22, T2264)) (pts_mem (ip := 0) rfl)
    (fun _ _ _ _ _ => rfl) (by kernel_rfl) IH hl hk

/-- Ordinal 58 (instruction 2264): B operands: state copy[keys 80..95][block 2w+0, columns 0..7] and
state copy[keys 80..95][block 2w+0, columns 8..15]. -/
theorem mstep_58 (F : Followed L mem0 X) (R : ComputeRef P L X) (E : LoopExit P L X)
    {w0 w N : ℕ} (W : Warp L w0) (hw : w < 4) (hN : N % 182 = 58) {xs : ℕ → Inputs}
    (hch : ∀ l < 32, Chain xs (tileCount P L (w0 + l))) (IH : Val (L := L) xs w X w0 N)
    {l k : ℕ} (hl : l < 32) (hk : X.MatrixK (w0 + l, k) N) :
    (∃ d', stateAt (code L) X (w0 + l) (k + 1) = some (some d')) ∧
      ValAt (L := L) xs w X w0 l (k + 1) :=
  load_step F R E W hN (by decide) (j := 22) rfl (cert_code% 2264) rfl rfl rfl
    (T := T2264) (ip := 1) (by decide) rfl
    (ds := [1390, 1391, 1396, 1397]) (by decide) rfl (after := after_matrixLoadMx_22)
    (fun g d row own recv vs hs hv => by
      obtain ⟨s, dw, dp, dx⟩ := d
      cases hs
      rw [next_matrixLoadMx_22]
      simp only [hv])
    (fun _ _ _ => rfl)
    (q' := (.mma 36, T2265)) (pts_mem (ip := 0) rfl)
    (fun _ _ _ _ _ => rfl) (by kernel_rfl) IH hl hk

/-- Ordinal 59 (instruction 2265): u_acc[block 2w+1, columns 0..7] after 5 key blocks := u_acc[block
2w+1, columns 0..7] after 4 key blocks + k_decayed[:, keys 64..79] @ state copy[keys 64..79][block
2w+1, columns 0..7]. -/
theorem mstep_59 (F : Followed L mem0 X) (R : ComputeRef P L X) (E : LoopExit P L X)
    {w0 w N : ℕ} (W : Warp L w0) (hw : w < 4) (hN : N % 182 = 59) {xs : ℕ → Inputs}
    (hch : ∀ l < 32, Chain xs (tileCount P L (w0 + l))) (IH : Val (L := L) xs w X w0 N)
    {l k : ℕ} (hl : l < 32) (hk : X.MatrixK (w0 + l, k) N) :
    (∃ d', stateAt (code L) X (w0 + l) (k + 1) = some (some d')) ∧
      ValAt (L := L) xs w X w0 l (k + 1) :=
  mma_step F R E W hN (by decide) (jj := 36) rfl rfl (cert_code% 2265) rfl rfl rfl
    (a0 := 1335) (a1 := 1336) (a2 := 1337) (a3 := 1338) (b0 := 1366) (b1 := 1367) (c0 := 1368)
    (c1 := 1369) (c2 := 1370) (c3 := 1371) rfl (by kernel_rfl)
    (T := T2265) (ip := 0) (by decide) rfl
    (A := .keyBlock .kd 4) (B := .stateBlock 1 0 4) (C := some (.project .kd 1 0 4))
    (Z := .project .kd 1 0 5) (by kernel_rfl) (fun _ _ => rfl)
    (ds := [1419, 1420, 1421, 1422]) (by decide) rfl
    (Cd := fun _ _ => True) (after := after_warpMma_36)
    (fun g d own recv vs hs hv => by
      obtain ⟨s, dw, dp, dx⟩ := d
      cases hs
      rw [next_warpMma_36]
      simp only [hv]
      exact (across_pos trivial).symm)
    (M := T2266) (by kernel_rfl)
    (q' := (.mma 37, T2266)) (pts_mem (ip := 0) rfl)
    (fun x l g d vs hl hM => And.intro trivial (And.intro rfl hM))
    IH hl hk

/-- Ordinal 60 (instruction 2266): u_acc[block 2w+1, columns 8..15] after 5 key blocks :=
u_acc[block 2w+1, columns 8..15] after 4 key blocks + k_decayed[:, keys 64..79] @ state copy[keys
64..79][block 2w+1, columns 8..15]. -/
theorem mstep_60 (F : Followed L mem0 X) (R : ComputeRef P L X) (E : LoopExit P L X)
    {w0 w N : ℕ} (W : Warp L w0) (hw : w < 4) (hN : N % 182 = 60) {xs : ℕ → Inputs}
    (hch : ∀ l < 32, Chain xs (tileCount P L (w0 + l))) (IH : Val (L := L) xs w X w0 N)
    {l k : ℕ} (hl : l < 32) (hk : X.MatrixK (w0 + l, k) N) :
    (∃ d', stateAt (code L) X (w0 + l) (k + 1) = some (some d')) ∧
      ValAt (L := L) xs w X w0 l (k + 1) :=
  mma_step F R E W hN (by decide) (jj := 37) rfl rfl (cert_code% 2266) rfl rfl rfl
    (a0 := 1335) (a1 := 1336) (a2 := 1337) (a3 := 1338) (b0 := 1372) (b1 := 1373) (c0 := 1374)
    (c1 := 1375) (c2 := 1376) (c3 := 1377) rfl (by kernel_rfl)
    (T := T2266) (ip := 0) (by decide) rfl
    (A := .keyBlock .kd 4) (B := .stateBlock 1 1 4) (C := some (.project .kd 1 1 4))
    (Z := .project .kd 1 1 5) (by kernel_rfl) (fun _ _ => rfl)
    (ds := [1425, 1426, 1427, 1428]) (by decide) rfl
    (Cd := fun _ _ => True) (after := after_warpMma_37)
    (fun g d own recv vs hs hv => by
      obtain ⟨s, dw, dp, dx⟩ := d
      cases hs
      rw [next_warpMma_37]
      simp only [hv]
      exact (across_pos trivial).symm)
    (M := T2267) (by kernel_rfl)
    (q' := (.mma 38, T2267)) (pts_mem (ip := 0) rfl)
    (fun x l g d vs hl hM => And.intro trivial (And.intro rfl hM))
    IH hl hk

/-- Ordinal 61 (instruction 2267): out_acc[block 2w+1, columns 0..7] after 5 key blocks :=
out_acc[block 2w+1, columns 0..7] after 4 key blocks + q_decayed[:, keys 64..79] @ state copy[keys
64..79][block 2w+1, columns 0..7]. -/
theorem mstep_61 (F : Followed L mem0 X) (R : ComputeRef P L X) (E : LoopExit P L X)
    {w0 w N : ℕ} (W : Warp L w0) (hw : w < 4) (hN : N % 182 = 61) {xs : ℕ → Inputs}
    (hch : ∀ l < 32, Chain xs (tileCount P L (w0 + l))) (IH : Val (L := L) xs w X w0 N)
    {l k : ℕ} (hl : l < 32) (hk : X.MatrixK (w0 + l, k) N) :
    (∃ d', stateAt (code L) X (w0 + l) (k + 1) = some (some d')) ∧
      ValAt (L := L) xs w X w0 l (k + 1) :=
  mma_step F R E W hN (by decide) (jj := 38) rfl rfl (cert_code% 2267) rfl rfl rfl
    (a0 := 1351) (a1 := 1352) (a2 := 1353) (a3 := 1354) (b0 := 1366) (b1 := 1367) (c0 := 1378)
    (c1 := 1379) (c2 := 1380) (c3 := 1381) rfl (by kernel_rfl)
    (T := T2267) (ip := 0) (by decide) rfl
    (A := .keyBlock .qd 4) (B := .stateBlock 1 0 4) (C := some (.project .qd 1 0 4))
    (Z := .project .qd 1 0 5) (by kernel_rfl) (fun _ _ => rfl)
    (ds := [1429, 1430, 1431, 1432]) (by decide) rfl
    (Cd := fun _ _ => True) (after := after_warpMma_38)
    (fun g d own recv vs hs hv => by
      obtain ⟨s, dw, dp, dx⟩ := d
      cases hs
      rw [next_warpMma_38]
      simp only [hv]
      exact (across_pos trivial).symm)
    (M := T2268) (by kernel_rfl)
    (q' := (.mma 39, T2268)) (pts_mem (ip := 0) rfl)
    (fun x l g d vs hl hM => And.intro trivial (And.intro rfl hM))
    IH hl hk

/-- Ordinal 62 (instruction 2268): out_acc[block 2w+1, columns 8..15] after 5 key blocks :=
out_acc[block 2w+1, columns 8..15] after 4 key blocks + q_decayed[:, keys 64..79] @ state copy[keys
64..79][block 2w+1, columns 8..15]. -/
theorem mstep_62 (F : Followed L mem0 X) (R : ComputeRef P L X) (E : LoopExit P L X)
    {w0 w N : ℕ} (W : Warp L w0) (hw : w < 4) (hN : N % 182 = 62) {xs : ℕ → Inputs}
    (hch : ∀ l < 32, Chain xs (tileCount P L (w0 + l))) (IH : Val (L := L) xs w X w0 N)
    {l k : ℕ} (hl : l < 32) (hk : X.MatrixK (w0 + l, k) N) :
    (∃ d', stateAt (code L) X (w0 + l) (k + 1) = some (some d')) ∧
      ValAt (L := L) xs w X w0 l (k + 1) :=
  mma_step F R E W hN (by decide) (jj := 39) rfl rfl (cert_code% 2268) rfl rfl rfl
    (a0 := 1351) (a1 := 1352) (a2 := 1353) (a3 := 1354) (b0 := 1372) (b1 := 1373) (c0 := 1382)
    (c1 := 1383) (c2 := 1384) (c3 := 1385) rfl (by kernel_rfl)
    (T := T2268) (ip := 0) (by decide) rfl
    (A := .keyBlock .qd 4) (B := .stateBlock 1 1 4) (C := some (.project .qd 1 1 4))
    (Z := .project .qd 1 1 5) (by kernel_rfl) (fun _ _ => rfl)
    (ds := [1433, 1434, 1435, 1436]) (by decide) rfl
    (Cd := fun _ _ => True) (after := after_warpMma_39)
    (fun g d own recv vs hs hv => by
      obtain ⟨s, dw, dp, dx⟩ := d
      cases hs
      rw [next_warpMma_39]
      simp only [hv]
      exact (across_pos trivial).symm)
    (M := T2269) (by kernel_rfl)
    (q' := (.rd 23, T2269)) (pts_mem (ip := 0) rfl)
    (fun x l g d vs hl hM => And.intro trivial (And.intro rfl hM))
    IH hl hk

/-- Ordinal 63 (instruction 2269): B operands: state copy[keys 80..95][block 2w+1, columns 0..7] and
state copy[keys 80..95][block 2w+1, columns 8..15]. -/
theorem mstep_63 (F : Followed L mem0 X) (R : ComputeRef P L X) (E : LoopExit P L X)
    {w0 w N : ℕ} (W : Warp L w0) (hw : w < 4) (hN : N % 182 = 63) {xs : ℕ → Inputs}
    (hch : ∀ l < 32, Chain xs (tileCount P L (w0 + l))) (IH : Val (L := L) xs w X w0 N)
    {l k : ℕ} (hl : l < 32) (hk : X.MatrixK (w0 + l, k) N) :
    (∃ d', stateAt (code L) X (w0 + l) (k + 1) = some (some d')) ∧
      ValAt (L := L) xs w X w0 l (k + 1) :=
  load_step F R E W hN (by decide) (j := 23) rfl (cert_code% 2269) rfl rfl rfl
    (T := T2269) (ip := 1) (by decide) rfl
    (ds := [1417, 1418, 1423, 1424]) (by decide) rfl (after := after_matrixLoadMx_23)
    (fun g d row own recv vs hs hv => by
      obtain ⟨s, dw, dp, dx⟩ := d
      cases hs
      rw [next_matrixLoadMx_23]
      simp only [hv])
    (fun _ _ _ => rfl)
    (q' := (.mma 40, T2270)) (pts_mem (ip := 0) rfl)
    (fun _ _ _ _ _ => rfl) (by kernel_rfl) IH hl hk

/-- Ordinal 64 (instruction 2270): u_acc[block 2w+0, columns 0..7] after 6 key blocks := u_acc[block
2w+0, columns 0..7] after 5 key blocks + k_decayed[:, keys 80..95] @ state copy[keys 80..95][block
2w+0, columns 0..7]. -/
theorem mstep_64 (F : Followed L mem0 X) (R : ComputeRef P L X) (E : LoopExit P L X)
    {w0 w N : ℕ} (W : Warp L w0) (hw : w < 4) (hN : N % 182 = 64) {xs : ℕ → Inputs}
    (hch : ∀ l < 32, Chain xs (tileCount P L (w0 + l))) (IH : Val (L := L) xs w X w0 N)
    {l k : ℕ} (hl : l < 32) (hk : X.MatrixK (w0 + l, k) N) :
    (∃ d', stateAt (code L) X (w0 + l) (k + 1) = some (some d')) ∧
      ValAt (L := L) xs w X w0 l (k + 1) :=
  mma_step F R E W hN (by decide) (jj := 40) rfl rfl (cert_code% 2270) rfl rfl rfl
    (a0 := 1386) (a1 := 1387) (a2 := 1388) (a3 := 1389) (b0 := 1390) (b1 := 1391) (c0 := 1392)
    (c1 := 1393) (c2 := 1394) (c3 := 1395) rfl (by kernel_rfl)
    (T := T2270) (ip := 0) (by decide) rfl
    (A := .keyBlock .kd 5) (B := .stateBlock 0 0 5) (C := some (.project .kd 0 0 5))
    (Z := .project .kd 0 0 6) (by kernel_rfl) (fun _ _ => rfl)
    (ds := [1443, 1444, 1445, 1446]) (by decide) rfl
    (Cd := fun _ _ => True) (after := after_warpMma_40)
    (fun g d own recv vs hs hv => by
      obtain ⟨s, dw, dp, dx⟩ := d
      cases hs
      rw [next_warpMma_40]
      simp only [hv]
      exact (across_pos trivial).symm)
    (M := T2271) (by kernel_rfl)
    (q' := (.mma 41, T2271)) (pts_mem (ip := 0) rfl)
    (fun x l g d vs hl hM => And.intro trivial (And.intro rfl hM))
    IH hl hk

/-- Ordinal 65 (instruction 2271): u_acc[block 2w+0, columns 8..15] after 6 key blocks :=
u_acc[block 2w+0, columns 8..15] after 5 key blocks + k_decayed[:, keys 80..95] @ state copy[keys
80..95][block 2w+0, columns 8..15]. -/
theorem mstep_65 (F : Followed L mem0 X) (R : ComputeRef P L X) (E : LoopExit P L X)
    {w0 w N : ℕ} (W : Warp L w0) (hw : w < 4) (hN : N % 182 = 65) {xs : ℕ → Inputs}
    (hch : ∀ l < 32, Chain xs (tileCount P L (w0 + l))) (IH : Val (L := L) xs w X w0 N)
    {l k : ℕ} (hl : l < 32) (hk : X.MatrixK (w0 + l, k) N) :
    (∃ d', stateAt (code L) X (w0 + l) (k + 1) = some (some d')) ∧
      ValAt (L := L) xs w X w0 l (k + 1) :=
  mma_step F R E W hN (by decide) (jj := 41) rfl rfl (cert_code% 2271) rfl rfl rfl
    (a0 := 1386) (a1 := 1387) (a2 := 1388) (a3 := 1389) (b0 := 1396) (b1 := 1397) (c0 := 1398)
    (c1 := 1399) (c2 := 1400) (c3 := 1401) rfl (by kernel_rfl)
    (T := T2271) (ip := 0) (by decide) rfl
    (A := .keyBlock .kd 5) (B := .stateBlock 0 1 5) (C := some (.project .kd 0 1 5))
    (Z := .project .kd 0 1 6) (by kernel_rfl) (fun _ _ => rfl)
    (ds := [1449, 1450, 1451, 1452]) (by decide) rfl
    (Cd := fun _ _ => True) (after := after_warpMma_41)
    (fun g d own recv vs hs hv => by
      obtain ⟨s, dw, dp, dx⟩ := d
      cases hs
      rw [next_warpMma_41]
      simp only [hv]
      exact (across_pos trivial).symm)
    (M := T2272) (by kernel_rfl)
    (q' := (.mma 42, T2272)) (pts_mem (ip := 0) rfl)
    (fun x l g d vs hl hM => And.intro trivial (And.intro rfl hM))
    IH hl hk

/-- Ordinal 66 (instruction 2272): out_acc[block 2w+0, columns 0..7] after 6 key blocks :=
out_acc[block 2w+0, columns 0..7] after 5 key blocks + q_decayed[:, keys 80..95] @ state copy[keys
80..95][block 2w+0, columns 0..7]. -/
theorem mstep_66 (F : Followed L mem0 X) (R : ComputeRef P L X) (E : LoopExit P L X)
    {w0 w N : ℕ} (W : Warp L w0) (hw : w < 4) (hN : N % 182 = 66) {xs : ℕ → Inputs}
    (hch : ∀ l < 32, Chain xs (tileCount P L (w0 + l))) (IH : Val (L := L) xs w X w0 N)
    {l k : ℕ} (hl : l < 32) (hk : X.MatrixK (w0 + l, k) N) :
    (∃ d', stateAt (code L) X (w0 + l) (k + 1) = some (some d')) ∧
      ValAt (L := L) xs w X w0 l (k + 1) :=
  mma_step F R E W hN (by decide) (jj := 42) rfl rfl (cert_code% 2272) rfl rfl rfl
    (a0 := 1402) (a1 := 1403) (a2 := 1404) (a3 := 1405) (b0 := 1390) (b1 := 1391) (c0 := 1406)
    (c1 := 1407) (c2 := 1408) (c3 := 1409) rfl (by kernel_rfl)
    (T := T2272) (ip := 0) (by decide) rfl
    (A := .keyBlock .qd 5) (B := .stateBlock 0 0 5) (C := some (.project .qd 0 0 5))
    (Z := .project .qd 0 0 6) (by kernel_rfl) (fun _ _ => rfl)
    (ds := [1457, 1458, 1459, 1460]) (by decide) rfl
    (Cd := fun _ _ => True) (after := after_warpMma_42)
    (fun g d own recv vs hs hv => by
      obtain ⟨s, dw, dp, dx⟩ := d
      cases hs
      rw [next_warpMma_42]
      simp only [hv]
      exact (across_pos trivial).symm)
    (M := T2273) (by kernel_rfl)
    (q' := (.mma 43, T2273)) (pts_mem (ip := 0) rfl)
    (fun x l g d vs hl hM => And.intro trivial (And.intro rfl hM))
    IH hl hk

/-- Ordinal 67 (instruction 2273): out_acc[block 2w+0, columns 8..15] after 6 key blocks :=
out_acc[block 2w+0, columns 8..15] after 5 key blocks + q_decayed[:, keys 80..95] @ state copy[keys
80..95][block 2w+0, columns 8..15]. -/
theorem mstep_67 (F : Followed L mem0 X) (R : ComputeRef P L X) (E : LoopExit P L X)
    {w0 w N : ℕ} (W : Warp L w0) (hw : w < 4) (hN : N % 182 = 67) {xs : ℕ → Inputs}
    (hch : ∀ l < 32, Chain xs (tileCount P L (w0 + l))) (IH : Val (L := L) xs w X w0 N)
    {l k : ℕ} (hl : l < 32) (hk : X.MatrixK (w0 + l, k) N) :
    (∃ d', stateAt (code L) X (w0 + l) (k + 1) = some (some d')) ∧
      ValAt (L := L) xs w X w0 l (k + 1) :=
  mma_step F R E W hN (by decide) (jj := 43) rfl rfl (cert_code% 2273) rfl rfl rfl
    (a0 := 1402) (a1 := 1403) (a2 := 1404) (a3 := 1405) (b0 := 1396) (b1 := 1397) (c0 := 1410)
    (c1 := 1411) (c2 := 1412) (c3 := 1413) rfl (by kernel_rfl)
    (T := T2273) (ip := 0) (by decide) rfl
    (A := .keyBlock .qd 5) (B := .stateBlock 0 1 5) (C := some (.project .qd 0 1 5))
    (Z := .project .qd 0 1 6) (by kernel_rfl) (fun _ _ => rfl)
    (ds := [1461, 1462, 1463, 1464]) (by decide) rfl
    (Cd := fun _ _ => True) (after := after_warpMma_43)
    (fun g d own recv vs hs hv => by
      obtain ⟨s, dw, dp, dx⟩ := d
      cases hs
      rw [next_warpMma_43]
      simp only [hv]
      exact (across_pos trivial).symm)
    (M := T2275) (by kernel_rfl)
    (q' := (.rd 24, T2275)) (pts_mem (ip := 0) rfl)
    (fun x l g d vs hl hM => And.intro trivial (And.intro rfl hM))
    IH hl hk

/-- Ordinal 68 (instruction 2275): A operand: k_decayed[:, keys 96..111]. -/
theorem mstep_68 (F : Followed L mem0 X) (R : ComputeRef P L X) (E : LoopExit P L X)
    {w0 w N : ℕ} (W : Warp L w0) (hw : w < 4) (hN : N % 182 = 68) {xs : ℕ → Inputs}
    (hch : ∀ l < 32, Chain xs (tileCount P L (w0 + l))) (IH : Val (L := L) xs w X w0 N)
    {l k : ℕ} (hl : l < 32) (hk : X.MatrixK (w0 + l, k) N) :
    (∃ d', stateAt (code L) X (w0 + l) (k + 1) = some (some d')) ∧
      ValAt (L := L) xs w X w0 l (k + 1) :=
  load_step F R E W hN (by decide) (j := 24) rfl (cert_code% 2275) rfl rfl rfl
    (T := T2275) (ip := 1) (by decide) rfl
    (ds := [1437, 1438, 1439, 1440]) (by decide) rfl (after := after_matrixLoadMx_24)
    (fun g d row own recv vs hs hv => by
      obtain ⟨s, dw, dp, dx⟩ := d
      cases hs
      rw [next_matrixLoadMx_24]
      simp only [hv])
    (fun _ _ _ => rfl)
    (q' := (.rd 25, T2277)) (pts_mem (ip := 0) rfl)
    (fun _ _ _ _ _ => rfl) (by kernel_rfl) IH hl hk

/-- Ordinal 69 (instruction 2277): A operand: q_decayed[:, keys 96..111]. -/
theorem mstep_69 (F : Followed L mem0 X) (R : ComputeRef P L X) (E : LoopExit P L X)
    {w0 w N : ℕ} (W : Warp L w0) (hw : w < 4) (hN : N % 182 = 69) {xs : ℕ → Inputs}
    (hch : ∀ l < 32, Chain xs (tileCount P L (w0 + l))) (IH : Val (L := L) xs w X w0 N)
    {l k : ℕ} (hl : l < 32) (hk : X.MatrixK (w0 + l, k) N) :
    (∃ d', stateAt (code L) X (w0 + l) (k + 1) = some (some d')) ∧
      ValAt (L := L) xs w X w0 l (k + 1) :=
  load_step F R E W hN (by decide) (j := 25) rfl (cert_code% 2277) rfl rfl rfl
    (T := T2277) (ip := 1) (by decide) rfl
    (ds := [1453, 1454, 1455, 1456]) (by decide) rfl (after := after_matrixLoadMx_25)
    (fun g d row own recv vs hs hv => by
      obtain ⟨s, dw, dp, dx⟩ := d
      cases hs
      rw [next_matrixLoadMx_25]
      simp only [hv])
    (fun _ _ _ => rfl)
    (q' := (.rd 26, T2278)) (pts_mem (ip := 0) rfl)
    (fun _ _ _ _ _ => rfl) (by kernel_rfl) IH hl hk

/-- Ordinal 70 (instruction 2278): B operands: state copy[keys 96..111][block 2w+0, columns 0..7]
and state copy[keys 96..111][block 2w+0, columns 8..15]. -/
theorem mstep_70 (F : Followed L mem0 X) (R : ComputeRef P L X) (E : LoopExit P L X)
    {w0 w N : ℕ} (W : Warp L w0) (hw : w < 4) (hN : N % 182 = 70) {xs : ℕ → Inputs}
    (hch : ∀ l < 32, Chain xs (tileCount P L (w0 + l))) (IH : Val (L := L) xs w X w0 N)
    {l k : ℕ} (hl : l < 32) (hk : X.MatrixK (w0 + l, k) N) :
    (∃ d', stateAt (code L) X (w0 + l) (k + 1) = some (some d')) ∧
      ValAt (L := L) xs w X w0 l (k + 1) :=
  load_step F R E W hN (by decide) (j := 26) rfl (cert_code% 2278) rfl rfl rfl
    (T := T2278) (ip := 1) (by decide) rfl
    (ds := [1441, 1442, 1447, 1448]) (by decide) rfl (after := after_matrixLoadMx_26)
    (fun g d row own recv vs hs hv => by
      obtain ⟨s, dw, dp, dx⟩ := d
      cases hs
      rw [next_matrixLoadMx_26]
      simp only [hv])
    (fun _ _ _ => rfl)
    (q' := (.mma 44, T2279)) (pts_mem (ip := 0) rfl)
    (fun _ _ _ _ _ => rfl) (by kernel_rfl) IH hl hk

/-- Ordinal 71 (instruction 2279): u_acc[block 2w+1, columns 0..7] after 6 key blocks := u_acc[block
2w+1, columns 0..7] after 5 key blocks + k_decayed[:, keys 80..95] @ state copy[keys 80..95][block
2w+1, columns 0..7]. -/
theorem mstep_71 (F : Followed L mem0 X) (R : ComputeRef P L X) (E : LoopExit P L X)
    {w0 w N : ℕ} (W : Warp L w0) (hw : w < 4) (hN : N % 182 = 71) {xs : ℕ → Inputs}
    (hch : ∀ l < 32, Chain xs (tileCount P L (w0 + l))) (IH : Val (L := L) xs w X w0 N)
    {l k : ℕ} (hl : l < 32) (hk : X.MatrixK (w0 + l, k) N) :
    (∃ d', stateAt (code L) X (w0 + l) (k + 1) = some (some d')) ∧
      ValAt (L := L) xs w X w0 l (k + 1) :=
  mma_step F R E W hN (by decide) (jj := 44) rfl rfl (cert_code% 2279) rfl rfl rfl
    (a0 := 1386) (a1 := 1387) (a2 := 1388) (a3 := 1389) (b0 := 1417) (b1 := 1418) (c0 := 1419)
    (c1 := 1420) (c2 := 1421) (c3 := 1422) rfl (by kernel_rfl)
    (T := T2279) (ip := 0) (by decide) rfl
    (A := .keyBlock .kd 5) (B := .stateBlock 1 0 5) (C := some (.project .kd 1 0 5))
    (Z := .project .kd 1 0 6) (by kernel_rfl) (fun _ _ => rfl)
    (ds := [1470, 1471, 1472, 1473]) (by decide) rfl
    (Cd := fun _ _ => True) (after := after_warpMma_44)
    (fun g d own recv vs hs hv => by
      obtain ⟨s, dw, dp, dx⟩ := d
      cases hs
      rw [next_warpMma_44]
      simp only [hv]
      exact (across_pos trivial).symm)
    (M := T2280) (by kernel_rfl)
    (q' := (.mma 45, T2280)) (pts_mem (ip := 0) rfl)
    (fun x l g d vs hl hM => And.intro trivial (And.intro rfl hM))
    IH hl hk

/-- Ordinal 72 (instruction 2280): u_acc[block 2w+1, columns 8..15] after 6 key blocks :=
u_acc[block 2w+1, columns 8..15] after 5 key blocks + k_decayed[:, keys 80..95] @ state copy[keys
80..95][block 2w+1, columns 8..15]. -/
theorem mstep_72 (F : Followed L mem0 X) (R : ComputeRef P L X) (E : LoopExit P L X)
    {w0 w N : ℕ} (W : Warp L w0) (hw : w < 4) (hN : N % 182 = 72) {xs : ℕ → Inputs}
    (hch : ∀ l < 32, Chain xs (tileCount P L (w0 + l))) (IH : Val (L := L) xs w X w0 N)
    {l k : ℕ} (hl : l < 32) (hk : X.MatrixK (w0 + l, k) N) :
    (∃ d', stateAt (code L) X (w0 + l) (k + 1) = some (some d')) ∧
      ValAt (L := L) xs w X w0 l (k + 1) :=
  mma_step F R E W hN (by decide) (jj := 45) rfl rfl (cert_code% 2280) rfl rfl rfl
    (a0 := 1386) (a1 := 1387) (a2 := 1388) (a3 := 1389) (b0 := 1423) (b1 := 1424) (c0 := 1425)
    (c1 := 1426) (c2 := 1427) (c3 := 1428) rfl (by kernel_rfl)
    (T := T2280) (ip := 0) (by decide) rfl
    (A := .keyBlock .kd 5) (B := .stateBlock 1 1 5) (C := some (.project .kd 1 1 5))
    (Z := .project .kd 1 1 6) (by kernel_rfl) (fun _ _ => rfl)
    (ds := [1476, 1477, 1478, 1479]) (by decide) rfl
    (Cd := fun _ _ => True) (after := after_warpMma_45)
    (fun g d own recv vs hs hv => by
      obtain ⟨s, dw, dp, dx⟩ := d
      cases hs
      rw [next_warpMma_45]
      simp only [hv]
      exact (across_pos trivial).symm)
    (M := T2281) (by kernel_rfl)
    (q' := (.mma 46, T2281)) (pts_mem (ip := 0) rfl)
    (fun x l g d vs hl hM => And.intro trivial (And.intro rfl hM))
    IH hl hk

/-- Ordinal 73 (instruction 2281): out_acc[block 2w+1, columns 0..7] after 6 key blocks :=
out_acc[block 2w+1, columns 0..7] after 5 key blocks + q_decayed[:, keys 80..95] @ state copy[keys
80..95][block 2w+1, columns 0..7]. -/
theorem mstep_73 (F : Followed L mem0 X) (R : ComputeRef P L X) (E : LoopExit P L X)
    {w0 w N : ℕ} (W : Warp L w0) (hw : w < 4) (hN : N % 182 = 73) {xs : ℕ → Inputs}
    (hch : ∀ l < 32, Chain xs (tileCount P L (w0 + l))) (IH : Val (L := L) xs w X w0 N)
    {l k : ℕ} (hl : l < 32) (hk : X.MatrixK (w0 + l, k) N) :
    (∃ d', stateAt (code L) X (w0 + l) (k + 1) = some (some d')) ∧
      ValAt (L := L) xs w X w0 l (k + 1) :=
  mma_step F R E W hN (by decide) (jj := 46) rfl rfl (cert_code% 2281) rfl rfl rfl
    (a0 := 1402) (a1 := 1403) (a2 := 1404) (a3 := 1405) (b0 := 1417) (b1 := 1418) (c0 := 1429)
    (c1 := 1430) (c2 := 1431) (c3 := 1432) rfl (by kernel_rfl)
    (T := T2281) (ip := 0) (by decide) rfl
    (A := .keyBlock .qd 5) (B := .stateBlock 1 0 5) (C := some (.project .qd 1 0 5))
    (Z := .project .qd 1 0 6) (by kernel_rfl) (fun _ _ => rfl)
    (ds := [1480, 1481, 1482, 1483]) (by decide) rfl
    (Cd := fun _ _ => True) (after := after_warpMma_46)
    (fun g d own recv vs hs hv => by
      obtain ⟨s, dw, dp, dx⟩ := d
      cases hs
      rw [next_warpMma_46]
      simp only [hv]
      exact (across_pos trivial).symm)
    (M := T2282) (by kernel_rfl)
    (q' := (.mma 47, T2282)) (pts_mem (ip := 0) rfl)
    (fun x l g d vs hl hM => And.intro trivial (And.intro rfl hM))
    IH hl hk

/-- Ordinal 74 (instruction 2282): out_acc[block 2w+1, columns 8..15] after 6 key blocks :=
out_acc[block 2w+1, columns 8..15] after 5 key blocks + q_decayed[:, keys 80..95] @ state copy[keys
80..95][block 2w+1, columns 8..15]. -/
theorem mstep_74 (F : Followed L mem0 X) (R : ComputeRef P L X) (E : LoopExit P L X)
    {w0 w N : ℕ} (W : Warp L w0) (hw : w < 4) (hN : N % 182 = 74) {xs : ℕ → Inputs}
    (hch : ∀ l < 32, Chain xs (tileCount P L (w0 + l))) (IH : Val (L := L) xs w X w0 N)
    {l k : ℕ} (hl : l < 32) (hk : X.MatrixK (w0 + l, k) N) :
    (∃ d', stateAt (code L) X (w0 + l) (k + 1) = some (some d')) ∧
      ValAt (L := L) xs w X w0 l (k + 1) :=
  mma_step F R E W hN (by decide) (jj := 47) rfl rfl (cert_code% 2282) rfl rfl rfl
    (a0 := 1402) (a1 := 1403) (a2 := 1404) (a3 := 1405) (b0 := 1423) (b1 := 1424) (c0 := 1433)
    (c1 := 1434) (c2 := 1435) (c3 := 1436) rfl (by kernel_rfl)
    (T := T2282) (ip := 0) (by decide) rfl
    (A := .keyBlock .qd 5) (B := .stateBlock 1 1 5) (C := some (.project .qd 1 1 5))
    (Z := .project .qd 1 1 6) (by kernel_rfl) (fun _ _ => rfl)
    (ds := [1484, 1485, 1486, 1487]) (by decide) rfl
    (Cd := fun _ _ => True) (after := after_warpMma_47)
    (fun g d own recv vs hs hv => by
      obtain ⟨s, dw, dp, dx⟩ := d
      cases hs
      rw [next_warpMma_47]
      simp only [hv]
      exact (across_pos trivial).symm)
    (M := T2283) (by kernel_rfl)
    (q' := (.rd 27, T2283)) (pts_mem (ip := 0) rfl)
    (fun x l g d vs hl hM => And.intro trivial (And.intro rfl hM))
    IH hl hk

/-- Ordinal 75 (instruction 2283): B operands: state copy[keys 96..111][block 2w+1, columns 0..7]
and state copy[keys 96..111][block 2w+1, columns 8..15]. -/
theorem mstep_75 (F : Followed L mem0 X) (R : ComputeRef P L X) (E : LoopExit P L X)
    {w0 w N : ℕ} (W : Warp L w0) (hw : w < 4) (hN : N % 182 = 75) {xs : ℕ → Inputs}
    (hch : ∀ l < 32, Chain xs (tileCount P L (w0 + l))) (IH : Val (L := L) xs w X w0 N)
    {l k : ℕ} (hl : l < 32) (hk : X.MatrixK (w0 + l, k) N) :
    (∃ d', stateAt (code L) X (w0 + l) (k + 1) = some (some d')) ∧
      ValAt (L := L) xs w X w0 l (k + 1) :=
  load_step F R E W hN (by decide) (j := 27) rfl (cert_code% 2283) rfl rfl rfl
    (T := T2283) (ip := 1) (by decide) rfl
    (ds := [1468, 1469, 1474, 1475]) (by decide) rfl (after := after_matrixLoadMx_27)
    (fun g d row own recv vs hs hv => by
      obtain ⟨s, dw, dp, dx⟩ := d
      cases hs
      rw [next_matrixLoadMx_27]
      simp only [hv])
    (fun _ _ _ => rfl)
    (q' := (.mma 48, T2284)) (pts_mem (ip := 0) rfl)
    (fun _ _ _ _ _ => rfl) (by kernel_rfl) IH hl hk

/-- Ordinal 76 (instruction 2284): u_acc[block 2w+0, columns 0..7] after 7 key blocks := u_acc[block
2w+0, columns 0..7] after 6 key blocks + k_decayed[:, keys 96..111] @ state copy[keys 96..111][block
2w+0, columns 0..7]. -/
theorem mstep_76 (F : Followed L mem0 X) (R : ComputeRef P L X) (E : LoopExit P L X)
    {w0 w N : ℕ} (W : Warp L w0) (hw : w < 4) (hN : N % 182 = 76) {xs : ℕ → Inputs}
    (hch : ∀ l < 32, Chain xs (tileCount P L (w0 + l))) (IH : Val (L := L) xs w X w0 N)
    {l k : ℕ} (hl : l < 32) (hk : X.MatrixK (w0 + l, k) N) :
    (∃ d', stateAt (code L) X (w0 + l) (k + 1) = some (some d')) ∧
      ValAt (L := L) xs w X w0 l (k + 1) :=
  mma_step F R E W hN (by decide) (jj := 48) rfl rfl (cert_code% 2284) rfl rfl rfl
    (a0 := 1437) (a1 := 1438) (a2 := 1439) (a3 := 1440) (b0 := 1441) (b1 := 1442) (c0 := 1443)
    (c1 := 1444) (c2 := 1445) (c3 := 1446) rfl (by kernel_rfl)
    (T := T2284) (ip := 0) (by decide) rfl
    (A := .keyBlock .kd 6) (B := .stateBlock 0 0 6) (C := some (.project .kd 0 0 6))
    (Z := .project .kd 0 0 7) (by kernel_rfl) (fun _ _ => rfl)
    (ds := [1498, 1499, 1500, 1501]) (by decide) rfl
    (Cd := fun _ _ => True) (after := after_warpMma_48)
    (fun g d own recv vs hs hv => by
      obtain ⟨s, dw, dp, dx⟩ := d
      cases hs
      rw [next_warpMma_48]
      simp only [hv]
      exact (across_pos trivial).symm)
    (M := T2285) (by kernel_rfl)
    (q' := (.mma 49, T2285)) (pts_mem (ip := 0) rfl)
    (fun x l g d vs hl hM => And.intro trivial (And.intro rfl hM))
    IH hl hk

/-- Ordinal 77 (instruction 2285): u_acc[block 2w+0, columns 8..15] after 7 key blocks :=
u_acc[block 2w+0, columns 8..15] after 6 key blocks + k_decayed[:, keys 96..111] @ state copy[keys
96..111][block 2w+0, columns 8..15]. -/
theorem mstep_77 (F : Followed L mem0 X) (R : ComputeRef P L X) (E : LoopExit P L X)
    {w0 w N : ℕ} (W : Warp L w0) (hw : w < 4) (hN : N % 182 = 77) {xs : ℕ → Inputs}
    (hch : ∀ l < 32, Chain xs (tileCount P L (w0 + l))) (IH : Val (L := L) xs w X w0 N)
    {l k : ℕ} (hl : l < 32) (hk : X.MatrixK (w0 + l, k) N) :
    (∃ d', stateAt (code L) X (w0 + l) (k + 1) = some (some d')) ∧
      ValAt (L := L) xs w X w0 l (k + 1) :=
  mma_step F R E W hN (by decide) (jj := 49) rfl rfl (cert_code% 2285) rfl rfl rfl
    (a0 := 1437) (a1 := 1438) (a2 := 1439) (a3 := 1440) (b0 := 1447) (b1 := 1448) (c0 := 1449)
    (c1 := 1450) (c2 := 1451) (c3 := 1452) rfl (by kernel_rfl)
    (T := T2285) (ip := 0) (by decide) rfl
    (A := .keyBlock .kd 6) (B := .stateBlock 0 1 6) (C := some (.project .kd 0 1 6))
    (Z := .project .kd 0 1 7) (by kernel_rfl) (fun _ _ => rfl)
    (ds := [1508, 1509, 1510, 1511]) (by decide) rfl
    (Cd := fun _ _ => True) (after := after_warpMma_49)
    (fun g d own recv vs hs hv => by
      obtain ⟨s, dw, dp, dx⟩ := d
      cases hs
      rw [next_warpMma_49]
      simp only [hv]
      exact (across_pos trivial).symm)
    (M := T2286) (by kernel_rfl)
    (q' := (.mma 50, T2286)) (pts_mem (ip := 0) rfl)
    (fun x l g d vs hl hM => And.intro trivial (And.intro rfl hM))
    IH hl hk

/-- Ordinal 78 (instruction 2286): out_acc[block 2w+0, columns 0..7] after 7 key blocks :=
out_acc[block 2w+0, columns 0..7] after 6 key blocks + q_decayed[:, keys 96..111] @ state copy[keys
96..111][block 2w+0, columns 0..7]. -/
theorem mstep_78 (F : Followed L mem0 X) (R : ComputeRef P L X) (E : LoopExit P L X)
    {w0 w N : ℕ} (W : Warp L w0) (hw : w < 4) (hN : N % 182 = 78) {xs : ℕ → Inputs}
    (hch : ∀ l < 32, Chain xs (tileCount P L (w0 + l))) (IH : Val (L := L) xs w X w0 N)
    {l k : ℕ} (hl : l < 32) (hk : X.MatrixK (w0 + l, k) N) :
    (∃ d', stateAt (code L) X (w0 + l) (k + 1) = some (some d')) ∧
      ValAt (L := L) xs w X w0 l (k + 1) :=
  mma_step F R E W hN (by decide) (jj := 50) rfl rfl (cert_code% 2286) rfl rfl rfl
    (a0 := 1453) (a1 := 1454) (a2 := 1455) (a3 := 1456) (b0 := 1441) (b1 := 1442) (c0 := 1457)
    (c1 := 1458) (c2 := 1459) (c3 := 1460) rfl (by kernel_rfl)
    (T := T2286) (ip := 0) (by decide) rfl
    (A := .keyBlock .qd 6) (B := .stateBlock 0 0 6) (C := some (.project .qd 0 0 6))
    (Z := .project .qd 0 0 7) (by kernel_rfl) (fun _ _ => rfl)
    (ds := [1516, 1517, 1518, 1519]) (by decide) rfl
    (Cd := fun _ _ => True) (after := after_warpMma_50)
    (fun g d own recv vs hs hv => by
      obtain ⟨s, dw, dp, dx⟩ := d
      cases hs
      rw [next_warpMma_50]
      simp only [hv]
      exact (across_pos trivial).symm)
    (M := T2287) (by kernel_rfl)
    (q' := (.mma 51, T2287)) (pts_mem (ip := 0) rfl)
    (fun x l g d vs hl hM => And.intro trivial (And.intro rfl hM))
    IH hl hk

/-- Ordinal 79 (instruction 2287): out_acc[block 2w+0, columns 8..15] after 7 key blocks :=
out_acc[block 2w+0, columns 8..15] after 6 key blocks + q_decayed[:, keys 96..111] @ state copy[keys
96..111][block 2w+0, columns 8..15]. -/
theorem mstep_79 (F : Followed L mem0 X) (R : ComputeRef P L X) (E : LoopExit P L X)
    {w0 w N : ℕ} (W : Warp L w0) (hw : w < 4) (hN : N % 182 = 79) {xs : ℕ → Inputs}
    (hch : ∀ l < 32, Chain xs (tileCount P L (w0 + l))) (IH : Val (L := L) xs w X w0 N)
    {l k : ℕ} (hl : l < 32) (hk : X.MatrixK (w0 + l, k) N) :
    (∃ d', stateAt (code L) X (w0 + l) (k + 1) = some (some d')) ∧
      ValAt (L := L) xs w X w0 l (k + 1) :=
  mma_step F R E W hN (by decide) (jj := 51) rfl rfl (cert_code% 2287) rfl rfl rfl
    (a0 := 1453) (a1 := 1454) (a2 := 1455) (a3 := 1456) (b0 := 1447) (b1 := 1448) (c0 := 1461)
    (c1 := 1462) (c2 := 1463) (c3 := 1464) rfl (by kernel_rfl)
    (T := T2287) (ip := 0) (by decide) rfl
    (A := .keyBlock .qd 6) (B := .stateBlock 0 1 6) (C := some (.project .qd 0 1 6))
    (Z := .project .qd 0 1 7) (by kernel_rfl) (fun _ _ => rfl)
    (ds := [1520, 1521, 1522, 1523]) (by decide) rfl
    (Cd := fun _ _ => True) (after := after_warpMma_51)
    (fun g d own recv vs hs hv => by
      obtain ⟨s, dw, dp, dx⟩ := d
      cases hs
      rw [next_warpMma_51]
      simp only [hv]
      exact (across_pos trivial).symm)
    (M := T2289) (by kernel_rfl)
    (q' := (.rd 28, T2289)) (pts_mem (ip := 0) rfl)
    (fun x l g d vs hl hM => And.intro trivial (And.intro rfl hM))
    IH hl hk

/-- Ordinal 80 (instruction 2289): A operand: k_decayed[:, keys 112..127]. -/
theorem mstep_80 (F : Followed L mem0 X) (R : ComputeRef P L X) (E : LoopExit P L X)
    {w0 w N : ℕ} (W : Warp L w0) (hw : w < 4) (hN : N % 182 = 80) {xs : ℕ → Inputs}
    (hch : ∀ l < 32, Chain xs (tileCount P L (w0 + l))) (IH : Val (L := L) xs w X w0 N)
    {l k : ℕ} (hl : l < 32) (hk : X.MatrixK (w0 + l, k) N) :
    (∃ d', stateAt (code L) X (w0 + l) (k + 1) = some (some d')) ∧
      ValAt (L := L) xs w X w0 l (k + 1) :=
  load_step F R E W hN (by decide) (j := 28) rfl (cert_code% 2289) rfl rfl rfl
    (T := T2289) (ip := 1) (by decide) rfl
    (ds := [1492, 1493, 1494, 1495]) (by decide) rfl (after := after_matrixLoadMx_28)
    (fun g d row own recv vs hs hv => by
      obtain ⟨s, dw, dp, dx⟩ := d
      cases hs
      rw [next_matrixLoadMx_28]
      simp only [hv])
    (fun _ _ _ => rfl)
    (q' := (.rd 29, T2291)) (pts_mem (ip := 0) rfl)
    (fun _ _ _ _ _ => rfl) (by kernel_rfl) IH hl hk

/-- Ordinal 81 (instruction 2291): A operand: q_decayed[:, keys 112..127]. -/
theorem mstep_81 (F : Followed L mem0 X) (R : ComputeRef P L X) (E : LoopExit P L X)
    {w0 w N : ℕ} (W : Warp L w0) (hw : w < 4) (hN : N % 182 = 81) {xs : ℕ → Inputs}
    (hch : ∀ l < 32, Chain xs (tileCount P L (w0 + l))) (IH : Val (L := L) xs w X w0 N)
    {l k : ℕ} (hl : l < 32) (hk : X.MatrixK (w0 + l, k) N) :
    (∃ d', stateAt (code L) X (w0 + l) (k + 1) = some (some d')) ∧
      ValAt (L := L) xs w X w0 l (k + 1) :=
  load_step F R E W hN (by decide) (j := 29) rfl (cert_code% 2291) rfl rfl rfl
    (T := T2291) (ip := 1) (by decide) rfl
    (ds := [1512, 1513, 1514, 1515]) (by decide) rfl (after := after_matrixLoadMx_29)
    (fun g d row own recv vs hs hv => by
      obtain ⟨s, dw, dp, dx⟩ := d
      cases hs
      rw [next_matrixLoadMx_29]
      simp only [hv])
    (fun _ _ _ => rfl)
    (q' := (.rd 30, T2292)) (pts_mem (ip := 0) rfl)
    (fun _ _ _ _ _ => rfl) (by kernel_rfl) IH hl hk

/-- Ordinal 82 (instruction 2292): B operands: state copy[keys 112..127][block 2w+0, columns 0..7]
and state copy[keys 112..127][block 2w+0, columns 8..15]. -/
theorem mstep_82 (F : Followed L mem0 X) (R : ComputeRef P L X) (E : LoopExit P L X)
    {w0 w N : ℕ} (W : Warp L w0) (hw : w < 4) (hN : N % 182 = 82) {xs : ℕ → Inputs}
    (hch : ∀ l < 32, Chain xs (tileCount P L (w0 + l))) (IH : Val (L := L) xs w X w0 N)
    {l k : ℕ} (hl : l < 32) (hk : X.MatrixK (w0 + l, k) N) :
    (∃ d', stateAt (code L) X (w0 + l) (k + 1) = some (some d')) ∧
      ValAt (L := L) xs w X w0 l (k + 1) :=
  load_step F R E W hN (by decide) (j := 30) rfl (cert_code% 2292) rfl rfl rfl
    (T := T2292) (ip := 1) (by decide) rfl
    (ds := [1496, 1497, 1506, 1507]) (by decide) rfl (after := after_matrixLoadMx_30)
    (fun g d row own recv vs hs hv => by
      obtain ⟨s, dw, dp, dx⟩ := d
      cases hs
      rw [next_matrixLoadMx_30]
      simp only [hv])
    (fun _ _ _ => rfl)
    (q' := (.mma 52, T2293)) (pts_mem (ip := 0) rfl)
    (fun _ _ _ _ _ => rfl) (by kernel_rfl) IH hl hk

/-- Ordinal 83 (instruction 2293): u_acc[block 2w+1, columns 0..7] after 7 key blocks := u_acc[block
2w+1, columns 0..7] after 6 key blocks + k_decayed[:, keys 96..111] @ state copy[keys 96..111][block
2w+1, columns 0..7]. -/
theorem mstep_83 (F : Followed L mem0 X) (R : ComputeRef P L X) (E : LoopExit P L X)
    {w0 w N : ℕ} (W : Warp L w0) (hw : w < 4) (hN : N % 182 = 83) {xs : ℕ → Inputs}
    (hch : ∀ l < 32, Chain xs (tileCount P L (w0 + l))) (IH : Val (L := L) xs w X w0 N)
    {l k : ℕ} (hl : l < 32) (hk : X.MatrixK (w0 + l, k) N) :
    (∃ d', stateAt (code L) X (w0 + l) (k + 1) = some (some d')) ∧
      ValAt (L := L) xs w X w0 l (k + 1) :=
  mma_step F R E W hN (by decide) (jj := 52) rfl rfl (cert_code% 2293) rfl rfl rfl
    (a0 := 1437) (a1 := 1438) (a2 := 1439) (a3 := 1440) (b0 := 1468) (b1 := 1469) (c0 := 1470)
    (c1 := 1471) (c2 := 1472) (c3 := 1473) rfl (by kernel_rfl)
    (T := T2293) (ip := 0) (by decide) rfl
    (A := .keyBlock .kd 6) (B := .stateBlock 1 0 6) (C := some (.project .kd 1 0 6))
    (Z := .project .kd 1 0 7) (by kernel_rfl) (fun _ _ => rfl)
    (ds := [1530, 1531, 1532, 1533]) (by decide) rfl
    (Cd := fun _ _ => True) (after := after_warpMma_52)
    (fun g d own recv vs hs hv => by
      obtain ⟨s, dw, dp, dx⟩ := d
      cases hs
      rw [next_warpMma_52]
      simp only [hv]
      exact (across_pos trivial).symm)
    (M := T2294) (by kernel_rfl)
    (q' := (.mma 53, T2294)) (pts_mem (ip := 0) rfl)
    (fun x l g d vs hl hM => And.intro trivial (And.intro rfl hM))
    IH hl hk

/-- Ordinal 84 (instruction 2294): u_acc[block 2w+1, columns 8..15] after 7 key blocks :=
u_acc[block 2w+1, columns 8..15] after 6 key blocks + k_decayed[:, keys 96..111] @ state copy[keys
96..111][block 2w+1, columns 8..15]. -/
theorem mstep_84 (F : Followed L mem0 X) (R : ComputeRef P L X) (E : LoopExit P L X)
    {w0 w N : ℕ} (W : Warp L w0) (hw : w < 4) (hN : N % 182 = 84) {xs : ℕ → Inputs}
    (hch : ∀ l < 32, Chain xs (tileCount P L (w0 + l))) (IH : Val (L := L) xs w X w0 N)
    {l k : ℕ} (hl : l < 32) (hk : X.MatrixK (w0 + l, k) N) :
    (∃ d', stateAt (code L) X (w0 + l) (k + 1) = some (some d')) ∧
      ValAt (L := L) xs w X w0 l (k + 1) :=
  mma_step F R E W hN (by decide) (jj := 53) rfl rfl (cert_code% 2294) rfl rfl rfl
    (a0 := 1437) (a1 := 1438) (a2 := 1439) (a3 := 1440) (b0 := 1474) (b1 := 1475) (c0 := 1476)
    (c1 := 1477) (c2 := 1478) (c3 := 1479) rfl (by kernel_rfl)
    (T := T2294) (ip := 0) (by decide) rfl
    (A := .keyBlock .kd 6) (B := .stateBlock 1 1 6) (C := some (.project .kd 1 1 6))
    (Z := .project .kd 1 1 7) (by kernel_rfl) (fun _ _ => rfl)
    (ds := [1540, 1541, 1542, 1543]) (by decide) rfl
    (Cd := fun _ _ => True) (after := after_warpMma_53)
    (fun g d own recv vs hs hv => by
      obtain ⟨s, dw, dp, dx⟩ := d
      cases hs
      rw [next_warpMma_53]
      simp only [hv]
      exact (across_pos trivial).symm)
    (M := T2295) (by kernel_rfl)
    (q' := (.mma 54, T2295)) (pts_mem (ip := 0) rfl)
    (fun x l g d vs hl hM => And.intro trivial (And.intro rfl hM))
    IH hl hk

/-- Ordinal 85 (instruction 2295): out_acc[block 2w+1, columns 0..7] after 7 key blocks :=
out_acc[block 2w+1, columns 0..7] after 6 key blocks + q_decayed[:, keys 96..111] @ state copy[keys
96..111][block 2w+1, columns 0..7]. -/
theorem mstep_85 (F : Followed L mem0 X) (R : ComputeRef P L X) (E : LoopExit P L X)
    {w0 w N : ℕ} (W : Warp L w0) (hw : w < 4) (hN : N % 182 = 85) {xs : ℕ → Inputs}
    (hch : ∀ l < 32, Chain xs (tileCount P L (w0 + l))) (IH : Val (L := L) xs w X w0 N)
    {l k : ℕ} (hl : l < 32) (hk : X.MatrixK (w0 + l, k) N) :
    (∃ d', stateAt (code L) X (w0 + l) (k + 1) = some (some d')) ∧
      ValAt (L := L) xs w X w0 l (k + 1) :=
  mma_step F R E W hN (by decide) (jj := 54) rfl rfl (cert_code% 2295) rfl rfl rfl
    (a0 := 1453) (a1 := 1454) (a2 := 1455) (a3 := 1456) (b0 := 1468) (b1 := 1469) (c0 := 1480)
    (c1 := 1481) (c2 := 1482) (c3 := 1483) rfl (by kernel_rfl)
    (T := T2295) (ip := 0) (by decide) rfl
    (A := .keyBlock .qd 6) (B := .stateBlock 1 0 6) (C := some (.project .qd 1 0 6))
    (Z := .project .qd 1 0 7) (by kernel_rfl) (fun _ _ => rfl)
    (ds := [1544, 1545, 1546, 1547]) (by decide) rfl
    (Cd := fun _ _ => True) (after := after_warpMma_54)
    (fun g d own recv vs hs hv => by
      obtain ⟨s, dw, dp, dx⟩ := d
      cases hs
      rw [next_warpMma_54]
      simp only [hv]
      exact (across_pos trivial).symm)
    (M := T2296) (by kernel_rfl)
    (q' := (.mma 55, T2296)) (pts_mem (ip := 0) rfl)
    (fun x l g d vs hl hM => And.intro trivial (And.intro rfl hM))
    IH hl hk

/-- Ordinal 86 (instruction 2296): out_acc[block 2w+1, columns 8..15] after 7 key blocks :=
out_acc[block 2w+1, columns 8..15] after 6 key blocks + q_decayed[:, keys 96..111] @ state copy[keys
96..111][block 2w+1, columns 8..15]. -/
theorem mstep_86 (F : Followed L mem0 X) (R : ComputeRef P L X) (E : LoopExit P L X)
    {w0 w N : ℕ} (W : Warp L w0) (hw : w < 4) (hN : N % 182 = 86) {xs : ℕ → Inputs}
    (hch : ∀ l < 32, Chain xs (tileCount P L (w0 + l))) (IH : Val (L := L) xs w X w0 N)
    {l k : ℕ} (hl : l < 32) (hk : X.MatrixK (w0 + l, k) N) :
    (∃ d', stateAt (code L) X (w0 + l) (k + 1) = some (some d')) ∧
      ValAt (L := L) xs w X w0 l (k + 1) :=
  mma_step F R E W hN (by decide) (jj := 55) rfl rfl (cert_code% 2296) rfl rfl rfl
    (a0 := 1453) (a1 := 1454) (a2 := 1455) (a3 := 1456) (b0 := 1474) (b1 := 1475) (c0 := 1484)
    (c1 := 1485) (c2 := 1486) (c3 := 1487) rfl (by kernel_rfl)
    (T := T2296) (ip := 0) (by decide) rfl
    (A := .keyBlock .qd 6) (B := .stateBlock 1 1 6) (C := some (.project .qd 1 1 6))
    (Z := .project .qd 1 1 7) (by kernel_rfl) (fun _ _ => rfl)
    (ds := [1548, 1549, 1550, 1551]) (by decide) rfl
    (Cd := fun _ _ => True) (after := after_warpMma_55)
    (fun g d own recv vs hs hv => by
      obtain ⟨s, dw, dp, dx⟩ := d
      cases hs
      rw [next_warpMma_55]
      simp only [hv]
      exact (across_pos trivial).symm)
    (M := T2297) (by kernel_rfl)
    (q' := (.rd 31, T2297)) (pts_mem (ip := 0) rfl)
    (fun x l g d vs hl hM => And.intro trivial (And.intro rfl hM))
    IH hl hk

/-- Ordinal 87 (instruction 2297): B operands: state copy[keys 112..127][block 2w+1, columns 0..7]
and state copy[keys 112..127][block 2w+1, columns 8..15]. -/
theorem mstep_87 (F : Followed L mem0 X) (R : ComputeRef P L X) (E : LoopExit P L X)
    {w0 w N : ℕ} (W : Warp L w0) (hw : w < 4) (hN : N % 182 = 87) {xs : ℕ → Inputs}
    (hch : ∀ l < 32, Chain xs (tileCount P L (w0 + l))) (IH : Val (L := L) xs w X w0 N)
    {l k : ℕ} (hl : l < 32) (hk : X.MatrixK (w0 + l, k) N) :
    (∃ d', stateAt (code L) X (w0 + l) (k + 1) = some (some d')) ∧
      ValAt (L := L) xs w X w0 l (k + 1) :=
  load_step F R E W hN (by decide) (j := 31) rfl (cert_code% 2297) rfl rfl rfl
    (T := T2297) (ip := 1) (by decide) rfl
    (ds := [1528, 1529, 1538, 1539]) (by decide) rfl (after := after_matrixLoadMx_31)
    (fun g d row own recv vs hs hv => by
      obtain ⟨s, dw, dp, dx⟩ := d
      cases hs
      rw [next_matrixLoadMx_31]
      simp only [hv])
    (fun _ _ _ => rfl)
    (q' := (.mma 56, T2298)) (pts_mem (ip := 0) rfl)
    (fun _ _ _ _ _ => rfl) (by kernel_rfl) IH hl hk

/-- Ordinal 88 (instruction 2298): u_acc[block 2w+0, columns 0..7] after 8 key blocks := u_acc[block
2w+0, columns 0..7] after 7 key blocks + k_decayed[:, keys 112..127] @ state copy[keys
112..127][block 2w+0, columns 0..7]. -/
theorem mstep_88 (F : Followed L mem0 X) (R : ComputeRef P L X) (E : LoopExit P L X)
    {w0 w N : ℕ} (W : Warp L w0) (hw : w < 4) (hN : N % 182 = 88) {xs : ℕ → Inputs}
    (hch : ∀ l < 32, Chain xs (tileCount P L (w0 + l))) (IH : Val (L := L) xs w X w0 N)
    {l k : ℕ} (hl : l < 32) (hk : X.MatrixK (w0 + l, k) N) :
    (∃ d', stateAt (code L) X (w0 + l) (k + 1) = some (some d')) ∧
      ValAt (L := L) xs w X w0 l (k + 1) :=
  mma_step F R E W hN (by decide) (jj := 56) rfl rfl (cert_code% 2298) rfl rfl rfl
    (a0 := 1492) (a1 := 1493) (a2 := 1494) (a3 := 1495) (b0 := 1496) (b1 := 1497) (c0 := 1498)
    (c1 := 1499) (c2 := 1500) (c3 := 1501) rfl (by kernel_rfl)
    (T := T2298) (ip := 0) (by decide) rfl
    (A := .keyBlock .kd 7) (B := .stateBlock 0 0 7) (C := some (.project .kd 0 0 7))
    (Z := .project .kd 0 0 8) (by kernel_rfl) (fun _ _ => rfl)
    (ds := [1488, 1489, 1490, 1491]) (by decide) rfl
    (Cd := fun _ _ => True) (after := after_warpMma_56)
    (fun g d own recv vs hs hv => by
      obtain ⟨s, dw, dp, dx⟩ := d
      cases hs
      rw [next_warpMma_56]
      simp only [hv]
      exact (across_pos trivial).symm)
    (M := T2299) (by kernel_rfl)
    (q' := (.mma 57, T2299)) (pts_mem (ip := 0) rfl)
    (fun x l g d vs hl hM => And.intro trivial (And.intro rfl hM))
    IH hl hk

/-- Ordinal 89 (instruction 2299): u_acc[block 2w+0, columns 8..15] after 8 key blocks :=
u_acc[block 2w+0, columns 8..15] after 7 key blocks + k_decayed[:, keys 112..127] @ state copy[keys
112..127][block 2w+0, columns 8..15]. -/
theorem mstep_89 (F : Followed L mem0 X) (R : ComputeRef P L X) (E : LoopExit P L X)
    {w0 w N : ℕ} (W : Warp L w0) (hw : w < 4) (hN : N % 182 = 89) {xs : ℕ → Inputs}
    (hch : ∀ l < 32, Chain xs (tileCount P L (w0 + l))) (IH : Val (L := L) xs w X w0 N)
    {l k : ℕ} (hl : l < 32) (hk : X.MatrixK (w0 + l, k) N) :
    (∃ d', stateAt (code L) X (w0 + l) (k + 1) = some (some d')) ∧
      ValAt (L := L) xs w X w0 l (k + 1) :=
  mma_step F R E W hN (by decide) (jj := 57) rfl rfl (cert_code% 2299) rfl rfl rfl
    (a0 := 1492) (a1 := 1493) (a2 := 1494) (a3 := 1495) (b0 := 1506) (b1 := 1507) (c0 := 1508)
    (c1 := 1509) (c2 := 1510) (c3 := 1511) rfl (by kernel_rfl)
    (T := T2299) (ip := 0) (by decide) rfl
    (A := .keyBlock .kd 7) (B := .stateBlock 0 1 7) (C := some (.project .kd 0 1 7))
    (Z := .project .kd 0 1 8) (by kernel_rfl) (fun _ _ => rfl)
    (ds := [1502, 1503, 1504, 1505]) (by decide) rfl
    (Cd := fun _ _ => True) (after := after_warpMma_57)
    (fun g d own recv vs hs hv => by
      obtain ⟨s, dw, dp, dx⟩ := d
      cases hs
      rw [next_warpMma_57]
      simp only [hv]
      exact (across_pos trivial).symm)
    (M := T2300) (by kernel_rfl)
    (q' := (.mma 58, T2300)) (pts_mem (ip := 0) rfl)
    (fun x l g d vs hl hM => And.intro trivial (And.intro rfl hM))
    IH hl hk

/-- Ordinal 90 (instruction 2300): out_acc[block 2w+0, columns 0..7] after 8 key blocks :=
out_acc[block 2w+0, columns 0..7] after 7 key blocks + q_decayed[:, keys 112..127] @ state copy[keys
112..127][block 2w+0, columns 0..7]. -/
theorem mstep_90 (F : Followed L mem0 X) (R : ComputeRef P L X) (E : LoopExit P L X)
    {w0 w N : ℕ} (W : Warp L w0) (hw : w < 4) (hN : N % 182 = 90) {xs : ℕ → Inputs}
    (hch : ∀ l < 32, Chain xs (tileCount P L (w0 + l))) (IH : Val (L := L) xs w X w0 N)
    {l k : ℕ} (hl : l < 32) (hk : X.MatrixK (w0 + l, k) N) :
    (∃ d', stateAt (code L) X (w0 + l) (k + 1) = some (some d')) ∧
      ValAt (L := L) xs w X w0 l (k + 1) :=
  mma_step F R E W hN (by decide) (jj := 58) rfl rfl (cert_code% 2300) rfl rfl rfl
    (a0 := 1512) (a1 := 1513) (a2 := 1514) (a3 := 1515) (b0 := 1496) (b1 := 1497) (c0 := 1516)
    (c1 := 1517) (c2 := 1518) (c3 := 1519) rfl (by kernel_rfl)
    (T := T2300) (ip := 0) (by decide) rfl
    (A := .keyBlock .qd 7) (B := .stateBlock 0 0 7) (C := some (.project .qd 0 0 7))
    (Z := .project .qd 0 0 8) (by kernel_rfl) (fun _ _ => rfl)
    (ds := [1630, 1631, 1632, 1633]) (by decide) rfl
    (Cd := fun _ _ => True) (after := after_warpMma_58)
    (fun g d own recv vs hs hv => by
      obtain ⟨s, dw, dp, dx⟩ := d
      cases hs
      rw [next_warpMma_58]
      simp only [hv]
      exact (across_pos trivial).symm)
    (M := T2301) (by kernel_rfl)
    (q' := (.mma 59, T2301)) (pts_mem (ip := 0) rfl)
    (fun x l g d vs hl hM => And.intro trivial (And.intro rfl hM))
    IH hl hk

/-- Ordinal 91 (instruction 2301): out_acc[block 2w+0, columns 8..15] after 8 key blocks :=
out_acc[block 2w+0, columns 8..15] after 7 key blocks + q_decayed[:, keys 112..127] @ state
copy[keys 112..127][block 2w+0, columns 8..15]. -/
theorem mstep_91 (F : Followed L mem0 X) (R : ComputeRef P L X) (E : LoopExit P L X)
    {w0 w N : ℕ} (W : Warp L w0) (hw : w < 4) (hN : N % 182 = 91) {xs : ℕ → Inputs}
    (hch : ∀ l < 32, Chain xs (tileCount P L (w0 + l))) (IH : Val (L := L) xs w X w0 N)
    {l k : ℕ} (hl : l < 32) (hk : X.MatrixK (w0 + l, k) N) :
    (∃ d', stateAt (code L) X (w0 + l) (k + 1) = some (some d')) ∧
      ValAt (L := L) xs w X w0 l (k + 1) :=
  mma_step F R E W hN (by decide) (jj := 59) rfl rfl (cert_code% 2301) rfl rfl rfl
    (a0 := 1512) (a1 := 1513) (a2 := 1514) (a3 := 1515) (b0 := 1506) (b1 := 1507) (c0 := 1520)
    (c1 := 1521) (c2 := 1522) (c3 := 1523) rfl (by kernel_rfl)
    (T := T2301) (ip := 0) (by decide) rfl
    (A := .keyBlock .qd 7) (B := .stateBlock 0 1 7) (C := some (.project .qd 0 1 7))
    (Z := .project .qd 0 1 8) (by kernel_rfl) (fun _ _ => rfl)
    (ds := [1636, 1637, 1638, 1639]) (by decide) rfl
    (Cd := fun _ _ => True) (after := after_warpMma_59)
    (fun g d own recv vs hs hv => by
      obtain ⟨s, dw, dp, dx⟩ := d
      cases hs
      rw [next_warpMma_59]
      simp only [hv]
      exact (across_pos trivial).symm)
    (M := T2302) (by kernel_rfl)
    (q' := (.mma 60, T2302)) (pts_mem (ip := 0) rfl)
    (fun x l g d vs hl hM => And.intro trivial (And.intro rfl hM))
    IH hl hk

/-- Ordinal 92 (instruction 2302): u_acc[block 2w+1, columns 0..7] after 8 key blocks := u_acc[block
2w+1, columns 0..7] after 7 key blocks + k_decayed[:, keys 112..127] @ state copy[keys
112..127][block 2w+1, columns 0..7]. -/
theorem mstep_92 (F : Followed L mem0 X) (R : ComputeRef P L X) (E : LoopExit P L X)
    {w0 w N : ℕ} (W : Warp L w0) (hw : w < 4) (hN : N % 182 = 92) {xs : ℕ → Inputs}
    (hch : ∀ l < 32, Chain xs (tileCount P L (w0 + l))) (IH : Val (L := L) xs w X w0 N)
    {l k : ℕ} (hl : l < 32) (hk : X.MatrixK (w0 + l, k) N) :
    (∃ d', stateAt (code L) X (w0 + l) (k + 1) = some (some d')) ∧
      ValAt (L := L) xs w X w0 l (k + 1) :=
  mma_step F R E W hN (by decide) (jj := 60) rfl rfl (cert_code% 2302) rfl rfl rfl
    (a0 := 1492) (a1 := 1493) (a2 := 1494) (a3 := 1495) (b0 := 1528) (b1 := 1529) (c0 := 1530)
    (c1 := 1531) (c2 := 1532) (c3 := 1533) rfl (by kernel_rfl)
    (T := T2302) (ip := 0) (by decide) rfl
    (A := .keyBlock .kd 7) (B := .stateBlock 1 0 7) (C := some (.project .kd 1 0 7))
    (Z := .project .kd 1 0 8) (by kernel_rfl) (fun _ _ => rfl)
    (ds := [1524, 1525, 1526, 1527]) (by decide) rfl
    (Cd := fun _ _ => True) (after := after_warpMma_60)
    (fun g d own recv vs hs hv => by
      obtain ⟨s, dw, dp, dx⟩ := d
      cases hs
      rw [next_warpMma_60]
      simp only [hv]
      exact (across_pos trivial).symm)
    (M := T2303) (by kernel_rfl)
    (q' := (.mma 61, T2303)) (pts_mem (ip := 0) rfl)
    (fun x l g d vs hl hM => And.intro trivial (And.intro rfl hM))
    IH hl hk

/-- Ordinal 93 (instruction 2303): u_acc[block 2w+1, columns 8..15] after 8 key blocks :=
u_acc[block 2w+1, columns 8..15] after 7 key blocks + k_decayed[:, keys 112..127] @ state copy[keys
112..127][block 2w+1, columns 8..15]. -/
theorem mstep_93 (F : Followed L mem0 X) (R : ComputeRef P L X) (E : LoopExit P L X)
    {w0 w N : ℕ} (W : Warp L w0) (hw : w < 4) (hN : N % 182 = 93) {xs : ℕ → Inputs}
    (hch : ∀ l < 32, Chain xs (tileCount P L (w0 + l))) (IH : Val (L := L) xs w X w0 N)
    {l k : ℕ} (hl : l < 32) (hk : X.MatrixK (w0 + l, k) N) :
    (∃ d', stateAt (code L) X (w0 + l) (k + 1) = some (some d')) ∧
      ValAt (L := L) xs w X w0 l (k + 1) :=
  mma_step F R E W hN (by decide) (jj := 61) rfl rfl (cert_code% 2303) rfl rfl rfl
    (a0 := 1492) (a1 := 1493) (a2 := 1494) (a3 := 1495) (b0 := 1538) (b1 := 1539) (c0 := 1540)
    (c1 := 1541) (c2 := 1542) (c3 := 1543) rfl (by kernel_rfl)
    (T := T2303) (ip := 0) (by decide) rfl
    (A := .keyBlock .kd 7) (B := .stateBlock 1 1 7) (C := some (.project .kd 1 1 7))
    (Z := .project .kd 1 1 8) (by kernel_rfl) (fun _ _ => rfl)
    (ds := [1534, 1535, 1536, 1537]) (by decide) rfl
    (Cd := fun _ _ => True) (after := after_warpMma_61)
    (fun g d own recv vs hs hv => by
      obtain ⟨s, dw, dp, dx⟩ := d
      cases hs
      rw [next_warpMma_61]
      simp only [hv]
      exact (across_pos trivial).symm)
    (M := T2304) (by kernel_rfl)
    (q' := (.mma 62, T2304)) (pts_mem (ip := 0) rfl)
    (fun x l g d vs hl hM => And.intro trivial (And.intro rfl hM))
    IH hl hk

/-- Ordinal 94 (instruction 2304): out_acc[block 2w+1, columns 0..7] after 8 key blocks :=
out_acc[block 2w+1, columns 0..7] after 7 key blocks + q_decayed[:, keys 112..127] @ state copy[keys
112..127][block 2w+1, columns 0..7]. -/
theorem mstep_94 (F : Followed L mem0 X) (R : ComputeRef P L X) (E : LoopExit P L X)
    {w0 w N : ℕ} (W : Warp L w0) (hw : w < 4) (hN : N % 182 = 94) {xs : ℕ → Inputs}
    (hch : ∀ l < 32, Chain xs (tileCount P L (w0 + l))) (IH : Val (L := L) xs w X w0 N)
    {l k : ℕ} (hl : l < 32) (hk : X.MatrixK (w0 + l, k) N) :
    (∃ d', stateAt (code L) X (w0 + l) (k + 1) = some (some d')) ∧
      ValAt (L := L) xs w X w0 l (k + 1) :=
  mma_step F R E W hN (by decide) (jj := 62) rfl rfl (cert_code% 2304) rfl rfl rfl
    (a0 := 1512) (a1 := 1513) (a2 := 1514) (a3 := 1515) (b0 := 1528) (b1 := 1529) (c0 := 1544)
    (c1 := 1545) (c2 := 1546) (c3 := 1547) rfl (by kernel_rfl)
    (T := T2304) (ip := 0) (by decide) rfl
    (A := .keyBlock .qd 7) (B := .stateBlock 1 0 7) (C := some (.project .qd 1 0 7))
    (Z := .project .qd 1 0 8) (by kernel_rfl) (fun _ _ => rfl)
    (ds := [1654, 1655, 1656, 1657]) (by decide) rfl
    (Cd := fun _ _ => True) (after := after_warpMma_62)
    (fun g d own recv vs hs hv => by
      obtain ⟨s, dw, dp, dx⟩ := d
      cases hs
      rw [next_warpMma_62]
      simp only [hv]
      exact (across_pos trivial).symm)
    (M := T2305) (by kernel_rfl)
    (q' := (.mma 63, T2305)) (pts_mem (ip := 0) rfl)
    (fun x l g d vs hl hM => And.intro trivial (And.intro rfl hM))
    IH hl hk

/-- Ordinal 95 (instruction 2305): out_acc[block 2w+1, columns 8..15] after 8 key blocks :=
out_acc[block 2w+1, columns 8..15] after 7 key blocks + q_decayed[:, keys 112..127] @ state
copy[keys 112..127][block 2w+1, columns 8..15]. -/
theorem mstep_95 (F : Followed L mem0 X) (R : ComputeRef P L X) (E : LoopExit P L X)
    {w0 w N : ℕ} (W : Warp L w0) (hw : w < 4) (hN : N % 182 = 95) {xs : ℕ → Inputs}
    (hch : ∀ l < 32, Chain xs (tileCount P L (w0 + l))) (IH : Val (L := L) xs w X w0 N)
    {l k : ℕ} (hl : l < 32) (hk : X.MatrixK (w0 + l, k) N) :
    (∃ d', stateAt (code L) X (w0 + l) (k + 1) = some (some d')) ∧
      ValAt (L := L) xs w X w0 l (k + 1) :=
  mma_step F R E W hN (by decide) (jj := 63) rfl rfl (cert_code% 2305) rfl rfl rfl
    (a0 := 1512) (a1 := 1513) (a2 := 1514) (a3 := 1515) (b0 := 1538) (b1 := 1539) (c0 := 1548)
    (c1 := 1549) (c2 := 1550) (c3 := 1551) rfl (by kernel_rfl)
    (T := T2305) (ip := 0) (by decide) rfl
    (A := .keyBlock .qd 7) (B := .stateBlock 1 1 7) (C := some (.project .qd 1 1 7))
    (Z := .project .qd 1 1 8) (by kernel_rfl) (fun _ _ => rfl)
    (ds := [1660, 1661, 1662, 1663]) (by decide) rfl
    (Cd := fun _ _ => True) (after := after_warpMma_63)
    (fun g d own recv vs hs hv => by
      obtain ⟨s, dw, dp, dx⟩ := d
      cases hs
      rw [next_warpMma_63]
      simp only [hv]
      exact (across_pos trivial).symm)
    (M := T2309) (by kernel_rfl)
    (q' := (.rd 32, T2309)) (pts_mem (ip := 0) rfl)
    (fun x l g d vs hl hM => And.intro trivial (And.intro rfl hM))
    IH hl hk

/-- Ordinal 96 (instruction 2309): v[:, block 2w+0] (bf16 bit patterns) in the layout of an A
operand. -/
theorem mstep_96 (F : Followed L mem0 X) (R : ComputeRef P L X) (E : LoopExit P L X)
    {w0 w N : ℕ} (W : Warp L w0) (hw : w < 4) (hN : N % 182 = 96) {xs : ℕ → Inputs}
    (hch : ∀ l < 32, Chain xs (tileCount P L (w0 + l))) (IH : Val (L := L) xs w X w0 N)
    {l k : ℕ} (hl : l < 32) (hk : X.MatrixK (w0 + l, k) N) :
    (∃ d', stateAt (code L) X (w0 + l) (k + 1) = some (some d')) ∧
      ValAt (L := L) xs w X w0 l (k + 1) :=
  load_step F R E W hN (by decide) (j := 32) rfl (cert_code% 2309) rfl rfl rfl
    (T := T2309) (ip := 1) (by decide) rfl
    (ds := [1552, 1553, 1554, 1555]) (by decide) rfl (after := after_matrixLoadMx_32)
    (fun g d row own recv vs hs hv => by
      obtain ⟨s, dw, dp, dx⟩ := d
      cases hs
      rw [next_matrixLoadMx_32]
      simp only [hv])
    (fun _ _ _ => rfl)
    (q' := (.rd 33, T2311)) (pts_mem (ip := 0) rfl)
    (fun _ _ _ _ _ => rfl) (by kernel_rfl) IH hl hk

/-- Ordinal 97 (instruction 2311): v[:, block 2w+1] (bf16 bit patterns) in the layout of an A
operand. -/
theorem mstep_97 (F : Followed L mem0 X) (R : ComputeRef P L X) (E : LoopExit P L X)
    {w0 w N : ℕ} (W : Warp L w0) (hw : w < 4) (hN : N % 182 = 97) {xs : ℕ → Inputs}
    (hch : ∀ l < 32, Chain xs (tileCount P L (w0 + l))) (IH : Val (L := L) xs w X w0 N)
    {l k : ℕ} (hl : l < 32) (hk : X.MatrixK (w0 + l, k) N) :
    (∃ d', stateAt (code L) X (w0 + l) (k + 1) = some (some d')) ∧
      ValAt (L := L) xs w X w0 l (k + 1) :=
  load_step F R E W hN (by decide) (j := 33) rfl (cert_code% 2311) rfl rfl rfl
    (T := T2311) (ip := 1) (by decide) rfl
    (ds := [1557, 1558, 1559, 1560]) (by decide) rfl (after := after_matrixLoadMx_33)
    (fun g d row own recv vs hs hv => by
      obtain ⟨s, dw, dp, dx⟩ := d
      cases hs
      rw [next_matrixLoadMx_33]
      simp only [hv])
    (fun _ _ _ => rfl)
    (q' := (.rd 34, T2313)) (pts_mem (ip := 0) rfl)
    (fun _ _ _ _ _ => rfl) (by kernel_rfl) IH hl hk

/-- Ordinal 98 (instruction 2313): A operand: INV. -/
theorem mstep_98 (F : Followed L mem0 X) (R : ComputeRef P L X) (E : LoopExit P L X)
    {w0 w N : ℕ} (W : Warp L w0) (hw : w < 4) (hN : N % 182 = 98) {xs : ℕ → Inputs}
    (hch : ∀ l < 32, Chain xs (tileCount P L (w0 + l))) (IH : Val (L := L) xs w X w0 N)
    {l k : ℕ} (hl : l < 32) (hk : X.MatrixK (w0 + l, k) N) :
    (∃ d', stateAt (code L) X (w0 + l) (k + 1) = some (some d')) ∧
      ValAt (L := L) xs w X w0 l (k + 1) :=
  load_step F R E W hN (by decide) (j := 34) rfl (cert_code% 2313) rfl rfl rfl
    (T := T2313) (ip := 1) (by decide) rfl
    (ds := [1579, 1580, 1581, 1582]) (by decide) rfl (after := after_matrixLoadMx_34)
    (fun g d row own recv vs hs hv => by
      obtain ⟨s, dw, dp, dx⟩ := d
      cases hs
      rw [next_matrixLoadMx_34]
      simp only [hv])
    (fun _ _ _ => rfl)
    (q' := (.ld 159, T2315)) (pts_mem (ip := 0) rfl)
    (fun _ _ _ _ _ => rfl) (by kernel_rfl) IH hl hk

/-- Ordinal 99 (instruction 2375): B register 0 of residual[block 2w+0, columns 0..7], from the
packed C fragment of its rows 0..7. -/
theorem mstep_99 (F : Followed L mem0 X) (R : ComputeRef P L X) (E : LoopExit P L X)
    {w0 w N : ℕ} (W : Warp L w0) (hw : w < 4) (hN : N % 182 = 99) {xs : ℕ → Inputs}
    (hch : ∀ l < 32, Chain xs (tileCount P L (w0 + l))) (IH : Val (L := L) xs w X w0 N)
    {l k : ℕ} (hl : l < 32) (hk : X.MatrixK (w0 + l, k) N) :
    (∃ d', stateAt (code L) X (w0 + l) (k + 1) = some (some d')) ∧
      ValAt (L := L) xs w X w0 l (k + 1) :=
  move_step F R E W hN (by decide) (j := 0) rfl rfl (cert_code% 2375) rfl rfl
    (dst := 1583) (src := 1575) rfl rfl (by kernel_rfl)
    (T := T2375) (ip := 2) (by decide) rfl
    (M := .residual 0 0) (p := 0) (by kernel_rfl) (after := after_matrixMove_0)
    (fun g d own recv vs hs hv => by
      obtain ⟨s, dw, dp, dx⟩ := d
      cases hs
      rw [next_matrixMove_0]
      simp only [hv])
    (fun _ _ _ => rfl)
    (q' := (.mov 1, T2376)) (pts_mem (ip := 0) rfl)
    (fun _ _ _ _ _ => rfl) (by kernel_rfl) IH hl hk

/-- Ordinal 100 (instruction 2376): B register 1 of residual[block 2w+0, columns 0..7], from the
packed C fragment of its rows 8..15. -/
theorem mstep_100 (F : Followed L mem0 X) (R : ComputeRef P L X) (E : LoopExit P L X)
    {w0 w N : ℕ} (W : Warp L w0) (hw : w < 4) (hN : N % 182 = 100) {xs : ℕ → Inputs}
    (hch : ∀ l < 32, Chain xs (tileCount P L (w0 + l))) (IH : Val (L := L) xs w X w0 N)
    {l k : ℕ} (hl : l < 32) (hk : X.MatrixK (w0 + l, k) N) :
    (∃ d', stateAt (code L) X (w0 + l) (k + 1) = some (some d')) ∧
      ValAt (L := L) xs w X w0 l (k + 1) :=
  move_step F R E W hN (by decide) (j := 1) rfl rfl (cert_code% 2376) rfl rfl
    (dst := 1584) (src := 1576) rfl rfl (by kernel_rfl)
    (T := T2376) (ip := 0) (by decide) rfl
    (M := .residual 0 0) (p := 1) (by kernel_rfl) (after := after_matrixMove_1)
    (fun g d own recv vs hs hv => by
      obtain ⟨s, dw, dp, dx⟩ := d
      cases hs
      rw [next_matrixMove_1]
      simp only [hv])
    (fun _ _ _ => rfl)
    (q' := (.mov 2, T2377)) (pts_mem (ip := 0) rfl)
    (fun _ _ _ _ _ => rfl) (by kernel_rfl) IH hl hk

/-- Ordinal 101 (instruction 2377): B register 0 of residual[block 2w+0, columns 8..15], from the
packed C fragment of its rows 0..7. -/
theorem mstep_101 (F : Followed L mem0 X) (R : ComputeRef P L X) (E : LoopExit P L X)
    {w0 w N : ℕ} (W : Warp L w0) (hw : w < 4) (hN : N % 182 = 101) {xs : ℕ → Inputs}
    (hch : ∀ l < 32, Chain xs (tileCount P L (w0 + l))) (IH : Val (L := L) xs w X w0 N)
    {l k : ℕ} (hl : l < 32) (hk : X.MatrixK (w0 + l, k) N) :
    (∃ d', stateAt (code L) X (w0 + l) (k + 1) = some (some d')) ∧
      ValAt (L := L) xs w X w0 l (k + 1) :=
  move_step F R E W hN (by decide) (j := 2) rfl rfl (cert_code% 2377) rfl rfl
    (dst := 1585) (src := 1577) rfl rfl (by kernel_rfl)
    (T := T2377) (ip := 0) (by decide) rfl
    (M := .residual 0 1) (p := 0) (by kernel_rfl) (after := after_matrixMove_2)
    (fun g d own recv vs hs hv => by
      obtain ⟨s, dw, dp, dx⟩ := d
      cases hs
      rw [next_matrixMove_2]
      simp only [hv])
    (fun _ _ _ => rfl)
    (q' := (.mov 3, T2378)) (pts_mem (ip := 0) rfl)
    (fun _ _ _ _ _ => rfl) (by kernel_rfl) IH hl hk

/-- Ordinal 102 (instruction 2378): B register 1 of residual[block 2w+0, columns 8..15], from the
packed C fragment of its rows 8..15. -/
theorem mstep_102 (F : Followed L mem0 X) (R : ComputeRef P L X) (E : LoopExit P L X)
    {w0 w N : ℕ} (W : Warp L w0) (hw : w < 4) (hN : N % 182 = 102) {xs : ℕ → Inputs}
    (hch : ∀ l < 32, Chain xs (tileCount P L (w0 + l))) (IH : Val (L := L) xs w X w0 N)
    {l k : ℕ} (hl : l < 32) (hk : X.MatrixK (w0 + l, k) N) :
    (∃ d', stateAt (code L) X (w0 + l) (k + 1) = some (some d')) ∧
      ValAt (L := L) xs w X w0 l (k + 1) :=
  move_step F R E W hN (by decide) (j := 3) rfl rfl (cert_code% 2378) rfl rfl
    (dst := 1586) (src := 1578) rfl rfl (by kernel_rfl)
    (T := T2378) (ip := 0) (by decide) rfl
    (M := .residual 0 1) (p := 1) (by kernel_rfl) (after := after_matrixMove_3)
    (fun g d own recv vs hs hv => by
      obtain ⟨s, dw, dp, dx⟩ := d
      cases hs
      rw [next_matrixMove_3]
      simp only [hv])
    (fun _ _ _ => rfl)
    (q' := (.mma 64, T2379)) (pts_mem (ip := 0) rfl)
    (fun _ _ _ _ _ => rfl) (by kernel_rfl) IH hl hk

/-- Ordinal 103 (instruction 2379): U[block 2w+0, columns 0..7] := 0 + INV @ residual[block 2w+0,
columns 0..7]. -/
theorem mstep_103 (F : Followed L mem0 X) (R : ComputeRef P L X) (E : LoopExit P L X)
    {w0 w N : ℕ} (W : Warp L w0) (hw : w < 4) (hN : N % 182 = 103) {xs : ℕ → Inputs}
    (hch : ∀ l < 32, Chain xs (tileCount P L (w0 + l))) (IH : Val (L := L) xs w X w0 N)
    {l k : ℕ} (hl : l < 32) (hk : X.MatrixK (w0 + l, k) N) :
    (∃ d', stateAt (code L) X (w0 + l) (k + 1) = some (some d')) ∧
      ValAt (L := L) xs w X w0 l (k + 1) :=
  mma_step F R E W hN (by decide) (jj := 64) rfl rfl (cert_code% 2379) rfl rfl rfl
    (a0 := 1579) (a1 := 1580) (a2 := 1581) (a3 := 1582) (b0 := 1583) (b1 := 1584) (c0 := 1168)
    (c1 := 1168) (c2 := 1168) (c3 := 1168) rfl (by kernel_rfl)
    (T := T2379) (ip := 0) (by decide) rfl
    (A := .inv) (B := .residual 0 0) (C := none) (Z := .correction 0 0) (by kernel_rfl)
    (fun _ _ => rfl)
    (ds := [1587, 1588, 1589, 1590]) (by decide) rfl
    (Cd := fun _ _ => True) (after := after_warpMma_64)
    (fun g d own recv vs hs hv => by
      obtain ⟨s, dw, dp, dx⟩ := d
      cases hs
      rw [next_warpMma_64]
      simp only [hv]
      exact (across_pos trivial).symm)
    (M := T2380) (by kernel_rfl)
    (q' := (.mma 65, T2380)) (pts_mem (ip := 0) rfl)
    (fun x l g d vs hl hM => And.intro trivial (And.intro rfl hM))
    IH hl hk

/-- Ordinal 104 (instruction 2380): U[block 2w+0, columns 8..15] := 0 + INV @ residual[block 2w+0,
columns 8..15]. -/
theorem mstep_104 (F : Followed L mem0 X) (R : ComputeRef P L X) (E : LoopExit P L X)
    {w0 w N : ℕ} (W : Warp L w0) (hw : w < 4) (hN : N % 182 = 104) {xs : ℕ → Inputs}
    (hch : ∀ l < 32, Chain xs (tileCount P L (w0 + l))) (IH : Val (L := L) xs w X w0 N)
    {l k : ℕ} (hl : l < 32) (hk : X.MatrixK (w0 + l, k) N) :
    (∃ d', stateAt (code L) X (w0 + l) (k + 1) = some (some d')) ∧
      ValAt (L := L) xs w X w0 l (k + 1) :=
  mma_step F R E W hN (by decide) (jj := 65) rfl rfl (cert_code% 2380) rfl rfl rfl
    (a0 := 1579) (a1 := 1580) (a2 := 1581) (a3 := 1582) (b0 := 1585) (b1 := 1586) (c0 := 1168)
    (c1 := 1168) (c2 := 1168) (c3 := 1168) rfl (by kernel_rfl)
    (T := T2380) (ip := 0) (by decide) rfl
    (A := .inv) (B := .residual 0 1) (C := none) (Z := .correction 0 1) (by kernel_rfl)
    (fun _ _ => rfl)
    (ds := [1591, 1592, 1593, 1594]) (by decide) rfl
    (Cd := fun d vs => Run.r2381_cond (valueOf
      ⟨d.site, d.w, d.p, valueEx d.x ([1591, 1592, 1593, 1594].zip vs)⟩))
    (after := after_warpMma_65)
    (fun g d own recv vs hs hv => by
      obtain ⟨s, dw, dp, dx⟩ := d
      cases hs
      rw [next_warpMma_65]
      simp only [hv])
    (M := M2381) (by kernel_rfl)
    (q' := (.mov 4, T2441)) (pts_mem (ip := 0) rfl)
    (fun x l g d vs hl hM => by
      obtain ⟨hc, ho⟩ := r2381_spec hl
        (Table.holds_valueOf
          (d := ⟨d.site, d.w, d.p, valueEx d.x ([1591, 1592, 1593, 1594].zip vs)⟩)
          hM (by kernel_rfl))
      exact And.intro hc (And.intro rfl
        (Table.run_step hM ho
          (ks := [1603, 1604, 1605, 1606, 1620, 1621, 1622, 1623]) rfl
          (by kernel_rfl) (by kernel_rfl))))
    IH hl hk

/-- Ordinal 105 (instruction 2441): B register 0 of residual[block 2w+1, columns 0..7], from the
packed C fragment of its rows 0..7. -/
theorem mstep_105 (F : Followed L mem0 X) (R : ComputeRef P L X) (E : LoopExit P L X)
    {w0 w N : ℕ} (W : Warp L w0) (hw : w < 4) (hN : N % 182 = 105) {xs : ℕ → Inputs}
    (hch : ∀ l < 32, Chain xs (tileCount P L (w0 + l))) (IH : Val (L := L) xs w X w0 N)
    {l k : ℕ} (hl : l < 32) (hk : X.MatrixK (w0 + l, k) N) :
    (∃ d', stateAt (code L) X (w0 + l) (k + 1) = some (some d')) ∧
      ValAt (L := L) xs w X w0 l (k + 1) :=
  move_step F R E W hN (by decide) (j := 4) rfl rfl (cert_code% 2441) rfl rfl
    (dst := 1607) (src := 1603) rfl rfl (by kernel_rfl)
    (T := T2441) (ip := 0) (by decide) rfl
    (M := .residual 1 0) (p := 0) (by kernel_rfl) (after := after_matrixMove_4)
    (fun g d own recv vs hs hv => by
      obtain ⟨s, dw, dp, dx⟩ := d
      cases hs
      rw [next_matrixMove_4]
      simp only [hv])
    (fun _ _ _ => rfl)
    (q' := (.mov 5, T2442)) (pts_mem (ip := 0) rfl)
    (fun _ _ _ _ _ => rfl) (by kernel_rfl) IH hl hk

/-- Ordinal 106 (instruction 2442): B register 1 of residual[block 2w+1, columns 0..7], from the
packed C fragment of its rows 8..15. -/
theorem mstep_106 (F : Followed L mem0 X) (R : ComputeRef P L X) (E : LoopExit P L X)
    {w0 w N : ℕ} (W : Warp L w0) (hw : w < 4) (hN : N % 182 = 106) {xs : ℕ → Inputs}
    (hch : ∀ l < 32, Chain xs (tileCount P L (w0 + l))) (IH : Val (L := L) xs w X w0 N)
    {l k : ℕ} (hl : l < 32) (hk : X.MatrixK (w0 + l, k) N) :
    (∃ d', stateAt (code L) X (w0 + l) (k + 1) = some (some d')) ∧
      ValAt (L := L) xs w X w0 l (k + 1) :=
  move_step F R E W hN (by decide) (j := 5) rfl rfl (cert_code% 2442) rfl rfl
    (dst := 1608) (src := 1604) rfl rfl (by kernel_rfl)
    (T := T2442) (ip := 0) (by decide) rfl
    (M := .residual 1 0) (p := 1) (by kernel_rfl) (after := after_matrixMove_5)
    (fun g d own recv vs hs hv => by
      obtain ⟨s, dw, dp, dx⟩ := d
      cases hs
      rw [next_matrixMove_5]
      simp only [hv])
    (fun _ _ _ => rfl)
    (q' := (.mov 6, T2443)) (pts_mem (ip := 0) rfl)
    (fun _ _ _ _ _ => rfl) (by kernel_rfl) IH hl hk

/-- Ordinal 107 (instruction 2443): B register 0 of residual[block 2w+1, columns 8..15], from the
packed C fragment of its rows 0..7. -/
theorem mstep_107 (F : Followed L mem0 X) (R : ComputeRef P L X) (E : LoopExit P L X)
    {w0 w N : ℕ} (W : Warp L w0) (hw : w < 4) (hN : N % 182 = 107) {xs : ℕ → Inputs}
    (hch : ∀ l < 32, Chain xs (tileCount P L (w0 + l))) (IH : Val (L := L) xs w X w0 N)
    {l k : ℕ} (hl : l < 32) (hk : X.MatrixK (w0 + l, k) N) :
    (∃ d', stateAt (code L) X (w0 + l) (k + 1) = some (some d')) ∧
      ValAt (L := L) xs w X w0 l (k + 1) :=
  move_step F R E W hN (by decide) (j := 6) rfl rfl (cert_code% 2443) rfl rfl
    (dst := 1609) (src := 1605) rfl rfl (by kernel_rfl)
    (T := T2443) (ip := 0) (by decide) rfl
    (M := .residual 1 1) (p := 0) (by kernel_rfl) (after := after_matrixMove_6)
    (fun g d own recv vs hs hv => by
      obtain ⟨s, dw, dp, dx⟩ := d
      cases hs
      rw [next_matrixMove_6]
      simp only [hv])
    (fun _ _ _ => rfl)
    (q' := (.mov 7, T2444)) (pts_mem (ip := 0) rfl)
    (fun _ _ _ _ _ => rfl) (by kernel_rfl) IH hl hk

/-- Ordinal 108 (instruction 2444): B register 1 of residual[block 2w+1, columns 8..15], from the
packed C fragment of its rows 8..15. -/
theorem mstep_108 (F : Followed L mem0 X) (R : ComputeRef P L X) (E : LoopExit P L X)
    {w0 w N : ℕ} (W : Warp L w0) (hw : w < 4) (hN : N % 182 = 108) {xs : ℕ → Inputs}
    (hch : ∀ l < 32, Chain xs (tileCount P L (w0 + l))) (IH : Val (L := L) xs w X w0 N)
    {l k : ℕ} (hl : l < 32) (hk : X.MatrixK (w0 + l, k) N) :
    (∃ d', stateAt (code L) X (w0 + l) (k + 1) = some (some d')) ∧
      ValAt (L := L) xs w X w0 l (k + 1) :=
  move_step F R E W hN (by decide) (j := 7) rfl rfl (cert_code% 2444) rfl rfl
    (dst := 1610) (src := 1606) rfl rfl (by kernel_rfl)
    (T := T2444) (ip := 0) (by decide) rfl
    (M := .residual 1 1) (p := 1) (by kernel_rfl) (after := after_matrixMove_7)
    (fun g d own recv vs hs hv => by
      obtain ⟨s, dw, dp, dx⟩ := d
      cases hs
      rw [next_matrixMove_7]
      simp only [hv])
    (fun _ _ _ => rfl)
    (q' := (.mma 66, T2445)) (pts_mem (ip := 0) rfl)
    (fun _ _ _ _ _ => rfl) (by kernel_rfl) IH hl hk

/-- Ordinal 109 (instruction 2445): U[block 2w+1, columns 0..7] := 0 + INV @ residual[block 2w+1,
columns 0..7]. -/
theorem mstep_109 (F : Followed L mem0 X) (R : ComputeRef P L X) (E : LoopExit P L X)
    {w0 w N : ℕ} (W : Warp L w0) (hw : w < 4) (hN : N % 182 = 109) {xs : ℕ → Inputs}
    (hch : ∀ l < 32, Chain xs (tileCount P L (w0 + l))) (IH : Val (L := L) xs w X w0 N)
    {l k : ℕ} (hl : l < 32) (hk : X.MatrixK (w0 + l, k) N) :
    (∃ d', stateAt (code L) X (w0 + l) (k + 1) = some (some d')) ∧
      ValAt (L := L) xs w X w0 l (k + 1) :=
  mma_step F R E W hN (by decide) (jj := 66) rfl rfl (cert_code% 2445) rfl rfl rfl
    (a0 := 1579) (a1 := 1580) (a2 := 1581) (a3 := 1582) (b0 := 1607) (b1 := 1608) (c0 := 1168)
    (c1 := 1168) (c2 := 1168) (c3 := 1168) rfl (by kernel_rfl)
    (T := T2445) (ip := 0) (by decide) rfl
    (A := .inv) (B := .residual 1 0) (C := none) (Z := .correction 1 0) (by kernel_rfl)
    (fun _ _ => rfl)
    (ds := [1611, 1612, 1613, 1614]) (by decide) rfl
    (Cd := fun _ _ => True) (after := after_warpMma_66)
    (fun g d own recv vs hs hv => by
      obtain ⟨s, dw, dp, dx⟩ := d
      cases hs
      rw [next_warpMma_66]
      simp only [hv]
      exact (across_pos trivial).symm)
    (M := T2446) (by kernel_rfl)
    (q' := (.mma 67, T2446)) (pts_mem (ip := 0) rfl)
    (fun x l g d vs hl hM => And.intro trivial (And.intro rfl hM))
    IH hl hk

/-- Ordinal 110 (instruction 2446): U[block 2w+1, columns 8..15] := 0 + INV @ residual[block 2w+1,
columns 8..15]. -/
theorem mstep_110 (F : Followed L mem0 X) (R : ComputeRef P L X) (E : LoopExit P L X)
    {w0 w N : ℕ} (W : Warp L w0) (hw : w < 4) (hN : N % 182 = 110) {xs : ℕ → Inputs}
    (hch : ∀ l < 32, Chain xs (tileCount P L (w0 + l))) (IH : Val (L := L) xs w X w0 N)
    {l k : ℕ} (hl : l < 32) (hk : X.MatrixK (w0 + l, k) N) :
    (∃ d', stateAt (code L) X (w0 + l) (k + 1) = some (some d')) ∧
      ValAt (L := L) xs w X w0 l (k + 1) :=
  mma_step F R E W hN (by decide) (jj := 67) rfl rfl (cert_code% 2446) rfl rfl rfl
    (a0 := 1579) (a1 := 1580) (a2 := 1581) (a3 := 1582) (b0 := 1609) (b1 := 1610) (c0 := 1168)
    (c1 := 1168) (c2 := 1168) (c3 := 1168) rfl (by kernel_rfl)
    (T := T2446) (ip := 0) (by decide) rfl
    (A := .inv) (B := .residual 1 1) (C := none) (Z := .correction 1 1) (by kernel_rfl)
    (fun _ _ => rfl)
    (ds := [1615, 1616, 1617, 1618]) (by decide) rfl
    (Cd := fun d vs => Run.r2447_cond (valueOf
      ⟨d.site, d.w, d.p, valueEx d.x ([1615, 1616, 1617, 1618].zip vs)⟩))
    (after := after_warpMma_67)
    (fun g d own recv vs hs hv => by
      obtain ⟨s, dw, dp, dx⟩ := d
      cases hs
      rw [next_warpMma_67]
      simp only [hv])
    (M := M2447) (by kernel_rfl)
    (q' := (.rd 35, T2460)) (pts_mem (ip := 0) rfl)
    (fun x l g d vs hl hM => by
      obtain ⟨hc, ho⟩ := r2447_spec hl
        (Table.holds_valueOf
          (d := ⟨d.site, d.w, d.p, valueEx d.x ([1615, 1616, 1617, 1618].zip vs)⟩)
          hM (by kernel_rfl))
      exact And.intro hc (And.intro rfl
        (Table.run_step hM ho
          (ks := [1648, 1649, 1650, 1651]) rfl
          (by kernel_rfl) (by kernel_rfl))))
    IH hl hk

/-- Ordinal 111 (instruction 2460): A operand: Mqk. -/
theorem mstep_111 (F : Followed L mem0 X) (R : ComputeRef P L X) (E : LoopExit P L X)
    {w0 w N : ℕ} (W : Warp L w0) (hw : w < 4) (hN : N % 182 = 111) {xs : ℕ → Inputs}
    (hch : ∀ l < 32, Chain xs (tileCount P L (w0 + l))) (IH : Val (L := L) xs w X w0 N)
    {l k : ℕ} (hl : l < 32) (hk : X.MatrixK (w0 + l, k) N) :
    (∃ d', stateAt (code L) X (w0 + l) (k + 1) = some (some d')) ∧
      ValAt (L := L) xs w X w0 l (k + 1) :=
  load_step F R E W hN (by decide) (j := 35) rfl (cert_code% 2460) rfl rfl rfl
    (T := T2460) (ip := 1) (by decide) rfl
    (ds := [1624, 1625, 1626, 1627]) (by decide) rfl (after := after_matrixLoadMx_35)
    (fun g d row own recv vs hs hv => by
      obtain ⟨s, dw, dp, dx⟩ := d
      cases hs
      rw [next_matrixLoadMx_35]
      simp only [hv])
    (fun _ _ _ => rfl)
    (q' := (.mov 8, T2461)) (pts_mem (ip := 0) rfl)
    (fun _ _ _ _ _ => rfl) (by kernel_rfl) IH hl hk

/-- Ordinal 112 (instruction 2461): B register 0 of U[block 2w+0, columns 0..7], from the packed C
fragment of its rows 0..7. -/
theorem mstep_112 (F : Followed L mem0 X) (R : ComputeRef P L X) (E : LoopExit P L X)
    {w0 w N : ℕ} (W : Warp L w0) (hw : w < 4) (hN : N % 182 = 112) {xs : ℕ → Inputs}
    (hch : ∀ l < 32, Chain xs (tileCount P L (w0 + l))) (IH : Val (L := L) xs w X w0 N)
    {l k : ℕ} (hl : l < 32) (hk : X.MatrixK (w0 + l, k) N) :
    (∃ d', stateAt (code L) X (w0 + l) (k + 1) = some (some d')) ∧
      ValAt (L := L) xs w X w0 l (k + 1) :=
  move_step F R E W hN (by decide) (j := 8) rfl rfl (cert_code% 2461) rfl rfl
    (dst := 1628) (src := 1620) rfl rfl (by kernel_rfl)
    (T := T2461) (ip := 0) (by decide) rfl
    (M := .correction 0 0) (p := 0) (by kernel_rfl) (after := after_matrixMove_8)
    (fun g d own recv vs hs hv => by
      obtain ⟨s, dw, dp, dx⟩ := d
      cases hs
      rw [next_matrixMove_8]
      simp only [hv])
    (fun _ _ _ => rfl)
    (q' := (.mov 9, T2462)) (pts_mem (ip := 0) rfl)
    (fun _ _ _ _ _ => rfl) (by kernel_rfl) IH hl hk

/-- Ordinal 113 (instruction 2462): B register 1 of U[block 2w+0, columns 0..7], from the packed C
fragment of its rows 8..15. -/
theorem mstep_113 (F : Followed L mem0 X) (R : ComputeRef P L X) (E : LoopExit P L X)
    {w0 w N : ℕ} (W : Warp L w0) (hw : w < 4) (hN : N % 182 = 113) {xs : ℕ → Inputs}
    (hch : ∀ l < 32, Chain xs (tileCount P L (w0 + l))) (IH : Val (L := L) xs w X w0 N)
    {l k : ℕ} (hl : l < 32) (hk : X.MatrixK (w0 + l, k) N) :
    (∃ d', stateAt (code L) X (w0 + l) (k + 1) = some (some d')) ∧
      ValAt (L := L) xs w X w0 l (k + 1) :=
  move_step F R E W hN (by decide) (j := 9) rfl rfl (cert_code% 2462) rfl rfl
    (dst := 1629) (src := 1621) rfl rfl (by kernel_rfl)
    (T := T2462) (ip := 0) (by decide) rfl
    (M := .correction 0 0) (p := 1) (by kernel_rfl) (after := after_matrixMove_9)
    (fun g d own recv vs hs hv => by
      obtain ⟨s, dw, dp, dx⟩ := d
      cases hs
      rw [next_matrixMove_9]
      simp only [hv])
    (fun _ _ _ => rfl)
    (q' := (.mov 10, T2463)) (pts_mem (ip := 0) rfl)
    (fun _ _ _ _ _ => rfl) (by kernel_rfl) IH hl hk

/-- Ordinal 114 (instruction 2463): B register 0 of U[block 2w+0, columns 8..15], from the packed C
fragment of its rows 0..7. -/
theorem mstep_114 (F : Followed L mem0 X) (R : ComputeRef P L X) (E : LoopExit P L X)
    {w0 w N : ℕ} (W : Warp L w0) (hw : w < 4) (hN : N % 182 = 114) {xs : ℕ → Inputs}
    (hch : ∀ l < 32, Chain xs (tileCount P L (w0 + l))) (IH : Val (L := L) xs w X w0 N)
    {l k : ℕ} (hl : l < 32) (hk : X.MatrixK (w0 + l, k) N) :
    (∃ d', stateAt (code L) X (w0 + l) (k + 1) = some (some d')) ∧
      ValAt (L := L) xs w X w0 l (k + 1) :=
  move_step F R E W hN (by decide) (j := 10) rfl rfl (cert_code% 2463) rfl rfl
    (dst := 1634) (src := 1622) rfl rfl (by kernel_rfl)
    (T := T2463) (ip := 0) (by decide) rfl
    (M := .correction 0 1) (p := 0) (by kernel_rfl) (after := after_matrixMove_10)
    (fun g d own recv vs hs hv => by
      obtain ⟨s, dw, dp, dx⟩ := d
      cases hs
      rw [next_matrixMove_10]
      simp only [hv])
    (fun _ _ _ => rfl)
    (q' := (.mov 11, T2464)) (pts_mem (ip := 0) rfl)
    (fun _ _ _ _ _ => rfl) (by kernel_rfl) IH hl hk

/-- Ordinal 115 (instruction 2464): B register 1 of U[block 2w+0, columns 8..15], from the packed C
fragment of its rows 8..15. -/
theorem mstep_115 (F : Followed L mem0 X) (R : ComputeRef P L X) (E : LoopExit P L X)
    {w0 w N : ℕ} (W : Warp L w0) (hw : w < 4) (hN : N % 182 = 115) {xs : ℕ → Inputs}
    (hch : ∀ l < 32, Chain xs (tileCount P L (w0 + l))) (IH : Val (L := L) xs w X w0 N)
    {l k : ℕ} (hl : l < 32) (hk : X.MatrixK (w0 + l, k) N) :
    (∃ d', stateAt (code L) X (w0 + l) (k + 1) = some (some d')) ∧
      ValAt (L := L) xs w X w0 l (k + 1) :=
  move_step F R E W hN (by decide) (j := 11) rfl rfl (cert_code% 2464) rfl rfl
    (dst := 1635) (src := 1623) rfl rfl (by kernel_rfl)
    (T := T2464) (ip := 0) (by decide) rfl
    (M := .correction 0 1) (p := 1) (by kernel_rfl) (after := after_matrixMove_11)
    (fun g d own recv vs hs hv => by
      obtain ⟨s, dw, dp, dx⟩ := d
      cases hs
      rw [next_matrixMove_11]
      simp only [hv])
    (fun _ _ _ => rfl)
    (q' := (.mma 68, T2465)) (pts_mem (ip := 0) rfl)
    (fun _ _ _ _ _ => rfl) (by kernel_rfl) IH hl hk

/-- Ordinal 116 (instruction 2465): out[block 2w+0, columns 0..7] := out_acc[block 2w+0, columns
0..7] after 8 key blocks + Mqk @ U[block 2w+0, columns 0..7]. -/
theorem mstep_116 (F : Followed L mem0 X) (R : ComputeRef P L X) (E : LoopExit P L X)
    {w0 w N : ℕ} (W : Warp L w0) (hw : w < 4) (hN : N % 182 = 116) {xs : ℕ → Inputs}
    (hch : ∀ l < 32, Chain xs (tileCount P L (w0 + l))) (IH : Val (L := L) xs w X w0 N)
    {l k : ℕ} (hl : l < 32) (hk : X.MatrixK (w0 + l, k) N) :
    (∃ d', stateAt (code L) X (w0 + l) (k + 1) = some (some d')) ∧
      ValAt (L := L) xs w X w0 l (k + 1) :=
  mma_step F R E W hN (by decide) (jj := 68) rfl rfl (cert_code% 2465) rfl rfl rfl
    (a0 := 1624) (a1 := 1625) (a2 := 1626) (a3 := 1627) (b0 := 1628) (b1 := 1629) (c0 := 1630)
    (c1 := 1631) (c2 := 1632) (c3 := 1633) rfl (by kernel_rfl)
    (T := T2465) (ip := 0) (by decide) rfl
    (A := .mqk) (B := .correction 0 0) (C := some (.project .qd 0 0 8)) (Z := .output 0 0)
    (by kernel_rfl) (fun _ _ => rfl)
    (ds := [1640, 1641, 1642, 1643]) (by decide) rfl
    (Cd := fun _ _ => True) (after := after_warpMma_68)
    (fun g d own recv vs hs hv => by
      obtain ⟨s, dw, dp, dx⟩ := d
      cases hs
      rw [next_warpMma_68]
      simp only [hv]
      exact (across_pos trivial).symm)
    (M := T2466) (by kernel_rfl)
    (q' := (.mma 69, T2466)) (pts_mem (ip := 0) rfl)
    (fun x l g d vs hl hM => And.intro trivial (And.intro rfl hM))
    IH hl hk

/-- Ordinal 117 (instruction 2466): out[block 2w+0, columns 8..15] := out_acc[block 2w+0, columns
8..15] after 8 key blocks + Mqk @ U[block 2w+0, columns 8..15]. -/
theorem mstep_117 (F : Followed L mem0 X) (R : ComputeRef P L X) (E : LoopExit P L X)
    {w0 w N : ℕ} (W : Warp L w0) (hw : w < 4) (hN : N % 182 = 117) {xs : ℕ → Inputs}
    (hch : ∀ l < 32, Chain xs (tileCount P L (w0 + l))) (IH : Val (L := L) xs w X w0 N)
    {l k : ℕ} (hl : l < 32) (hk : X.MatrixK (w0 + l, k) N) :
    (∃ d', stateAt (code L) X (w0 + l) (k + 1) = some (some d')) ∧
      ValAt (L := L) xs w X w0 l (k + 1) :=
  mma_step F R E W hN (by decide) (jj := 69) rfl rfl (cert_code% 2466) rfl rfl rfl
    (a0 := 1624) (a1 := 1625) (a2 := 1626) (a3 := 1627) (b0 := 1634) (b1 := 1635) (c0 := 1636)
    (c1 := 1637) (c2 := 1638) (c3 := 1639) rfl (by kernel_rfl)
    (T := T2466) (ip := 0) (by decide) rfl
    (A := .mqk) (B := .correction 0 1) (C := some (.project .qd 0 1 8)) (Z := .output 0 1)
    (by kernel_rfl) (fun _ _ => rfl)
    (ds := [1644, 1645, 1646, 1647]) (by decide) rfl
    (Cd := fun d vs => Run.r2467_cond (valueOf
      ⟨d.site, d.w, d.p, valueEx d.x ([1644, 1645, 1646, 1647].zip vs)⟩))
    (after := after_warpMma_69)
    (fun g d own recv vs hs hv => by
      obtain ⟨s, dw, dp, dx⟩ := d
      cases hs
      rw [next_warpMma_69]
      simp only [hv])
    (M := M2467) (by kernel_rfl)
    (q' := (.mov 12, T2479)) (pts_mem (ip := 0) rfl)
    (fun x l g d vs hl hM => by
      obtain ⟨hc, ho⟩ := r2467_spec hl
        (Table.holds_valueOf
          (d := ⟨d.site, d.w, d.p, valueEx d.x ([1644, 1645, 1646, 1647].zip vs)⟩)
          hM (by kernel_rfl))
      exact And.intro hc (And.intro rfl
        (Table.run_step hM ho
          (ks := [1673, 1674, 1675, 1676]) rfl
          (by kernel_rfl) (by kernel_rfl))))
    IH hl hk

/-- Ordinal 118 (instruction 2479): B register 0 of U[block 2w+1, columns 0..7], from the packed C
fragment of its rows 0..7. -/
theorem mstep_118 (F : Followed L mem0 X) (R : ComputeRef P L X) (E : LoopExit P L X)
    {w0 w N : ℕ} (W : Warp L w0) (hw : w < 4) (hN : N % 182 = 118) {xs : ℕ → Inputs}
    (hch : ∀ l < 32, Chain xs (tileCount P L (w0 + l))) (IH : Val (L := L) xs w X w0 N)
    {l k : ℕ} (hl : l < 32) (hk : X.MatrixK (w0 + l, k) N) :
    (∃ d', stateAt (code L) X (w0 + l) (k + 1) = some (some d')) ∧
      ValAt (L := L) xs w X w0 l (k + 1) :=
  move_step F R E W hN (by decide) (j := 12) rfl rfl (cert_code% 2479) rfl rfl
    (dst := 1652) (src := 1648) rfl rfl (by kernel_rfl)
    (T := T2479) (ip := 0) (by decide) rfl
    (M := .correction 1 0) (p := 0) (by kernel_rfl) (after := after_matrixMove_12)
    (fun g d own recv vs hs hv => by
      obtain ⟨s, dw, dp, dx⟩ := d
      cases hs
      rw [next_matrixMove_12]
      simp only [hv])
    (fun _ _ _ => rfl)
    (q' := (.mov 13, T2480)) (pts_mem (ip := 0) rfl)
    (fun _ _ _ _ _ => rfl) (by kernel_rfl) IH hl hk

/-- Ordinal 119 (instruction 2480): B register 1 of U[block 2w+1, columns 0..7], from the packed C
fragment of its rows 8..15. -/
theorem mstep_119 (F : Followed L mem0 X) (R : ComputeRef P L X) (E : LoopExit P L X)
    {w0 w N : ℕ} (W : Warp L w0) (hw : w < 4) (hN : N % 182 = 119) {xs : ℕ → Inputs}
    (hch : ∀ l < 32, Chain xs (tileCount P L (w0 + l))) (IH : Val (L := L) xs w X w0 N)
    {l k : ℕ} (hl : l < 32) (hk : X.MatrixK (w0 + l, k) N) :
    (∃ d', stateAt (code L) X (w0 + l) (k + 1) = some (some d')) ∧
      ValAt (L := L) xs w X w0 l (k + 1) :=
  move_step F R E W hN (by decide) (j := 13) rfl rfl (cert_code% 2480) rfl rfl
    (dst := 1653) (src := 1649) rfl rfl (by kernel_rfl)
    (T := T2480) (ip := 0) (by decide) rfl
    (M := .correction 1 0) (p := 1) (by kernel_rfl) (after := after_matrixMove_13)
    (fun g d own recv vs hs hv => by
      obtain ⟨s, dw, dp, dx⟩ := d
      cases hs
      rw [next_matrixMove_13]
      simp only [hv])
    (fun _ _ _ => rfl)
    (q' := (.mov 14, T2481)) (pts_mem (ip := 0) rfl)
    (fun _ _ _ _ _ => rfl) (by kernel_rfl) IH hl hk

/-- Ordinal 120 (instruction 2481): B register 0 of U[block 2w+1, columns 8..15], from the packed C
fragment of its rows 0..7. -/
theorem mstep_120 (F : Followed L mem0 X) (R : ComputeRef P L X) (E : LoopExit P L X)
    {w0 w N : ℕ} (W : Warp L w0) (hw : w < 4) (hN : N % 182 = 120) {xs : ℕ → Inputs}
    (hch : ∀ l < 32, Chain xs (tileCount P L (w0 + l))) (IH : Val (L := L) xs w X w0 N)
    {l k : ℕ} (hl : l < 32) (hk : X.MatrixK (w0 + l, k) N) :
    (∃ d', stateAt (code L) X (w0 + l) (k + 1) = some (some d')) ∧
      ValAt (L := L) xs w X w0 l (k + 1) :=
  move_step F R E W hN (by decide) (j := 14) rfl rfl (cert_code% 2481) rfl rfl
    (dst := 1658) (src := 1650) rfl rfl (by kernel_rfl)
    (T := T2481) (ip := 0) (by decide) rfl
    (M := .correction 1 1) (p := 0) (by kernel_rfl) (after := after_matrixMove_14)
    (fun g d own recv vs hs hv => by
      obtain ⟨s, dw, dp, dx⟩ := d
      cases hs
      rw [next_matrixMove_14]
      simp only [hv])
    (fun _ _ _ => rfl)
    (q' := (.mov 15, T2482)) (pts_mem (ip := 0) rfl)
    (fun _ _ _ _ _ => rfl) (by kernel_rfl) IH hl hk

/-- Ordinal 121 (instruction 2482): B register 1 of U[block 2w+1, columns 8..15], from the packed C
fragment of its rows 8..15. -/
theorem mstep_121 (F : Followed L mem0 X) (R : ComputeRef P L X) (E : LoopExit P L X)
    {w0 w N : ℕ} (W : Warp L w0) (hw : w < 4) (hN : N % 182 = 121) {xs : ℕ → Inputs}
    (hch : ∀ l < 32, Chain xs (tileCount P L (w0 + l))) (IH : Val (L := L) xs w X w0 N)
    {l k : ℕ} (hl : l < 32) (hk : X.MatrixK (w0 + l, k) N) :
    (∃ d', stateAt (code L) X (w0 + l) (k + 1) = some (some d')) ∧
      ValAt (L := L) xs w X w0 l (k + 1) :=
  move_step F R E W hN (by decide) (j := 15) rfl rfl (cert_code% 2482) rfl rfl
    (dst := 1659) (src := 1651) rfl rfl (by kernel_rfl)
    (T := T2482) (ip := 0) (by decide) rfl
    (M := .correction 1 1) (p := 1) (by kernel_rfl) (after := after_matrixMove_15)
    (fun g d own recv vs hs hv => by
      obtain ⟨s, dw, dp, dx⟩ := d
      cases hs
      rw [next_matrixMove_15]
      simp only [hv])
    (fun _ _ _ => rfl)
    (q' := (.mma 70, T2483)) (pts_mem (ip := 0) rfl)
    (fun _ _ _ _ _ => rfl) (by kernel_rfl) IH hl hk

/-- Ordinal 122 (instruction 2483): out[block 2w+1, columns 0..7] := out_acc[block 2w+1, columns
0..7] after 8 key blocks + Mqk @ U[block 2w+1, columns 0..7]. -/
theorem mstep_122 (F : Followed L mem0 X) (R : ComputeRef P L X) (E : LoopExit P L X)
    {w0 w N : ℕ} (W : Warp L w0) (hw : w < 4) (hN : N % 182 = 122) {xs : ℕ → Inputs}
    (hch : ∀ l < 32, Chain xs (tileCount P L (w0 + l))) (IH : Val (L := L) xs w X w0 N)
    {l k : ℕ} (hl : l < 32) (hk : X.MatrixK (w0 + l, k) N) :
    (∃ d', stateAt (code L) X (w0 + l) (k + 1) = some (some d')) ∧
      ValAt (L := L) xs w X w0 l (k + 1) :=
  mma_step F R E W hN (by decide) (jj := 70) rfl rfl (cert_code% 2483) rfl rfl rfl
    (a0 := 1624) (a1 := 1625) (a2 := 1626) (a3 := 1627) (b0 := 1652) (b1 := 1653) (c0 := 1654)
    (c1 := 1655) (c2 := 1656) (c3 := 1657) rfl (by kernel_rfl)
    (T := T2483) (ip := 0) (by decide) rfl
    (A := .mqk) (B := .correction 1 0) (C := some (.project .qd 1 0 8)) (Z := .output 1 0)
    (by kernel_rfl) (fun _ _ => rfl)
    (ds := [1664, 1665, 1666, 1667]) (by decide) rfl
    (Cd := fun _ _ => True) (after := after_warpMma_70)
    (fun g d own recv vs hs hv => by
      obtain ⟨s, dw, dp, dx⟩ := d
      cases hs
      rw [next_warpMma_70]
      simp only [hv]
      exact (across_pos trivial).symm)
    (M := T2484) (by kernel_rfl)
    (q' := (.mma 71, T2484)) (pts_mem (ip := 0) rfl)
    (fun x l g d vs hl hM => And.intro trivial (And.intro rfl hM))
    IH hl hk

/-- Ordinal 123 (instruction 2484): out[block 2w+1, columns 8..15] := out_acc[block 2w+1, columns
8..15] after 8 key blocks + Mqk @ U[block 2w+1, columns 8..15]. -/
theorem mstep_123 (F : Followed L mem0 X) (R : ComputeRef P L X) (E : LoopExit P L X)
    {w0 w N : ℕ} (W : Warp L w0) (hw : w < 4) (hN : N % 182 = 123) {xs : ℕ → Inputs}
    (hch : ∀ l < 32, Chain xs (tileCount P L (w0 + l))) (IH : Val (L := L) xs w X w0 N)
    {l k : ℕ} (hl : l < 32) (hk : X.MatrixK (w0 + l, k) N) :
    (∃ d', stateAt (code L) X (w0 + l) (k + 1) = some (some d')) ∧
      ValAt (L := L) xs w X w0 l (k + 1) :=
  mma_step F R E W hN (by decide) (jj := 71) rfl rfl (cert_code% 2484) rfl rfl rfl
    (a0 := 1624) (a1 := 1625) (a2 := 1626) (a3 := 1627) (b0 := 1658) (b1 := 1659) (c0 := 1660)
    (c1 := 1661) (c2 := 1662) (c3 := 1663) rfl (by kernel_rfl)
    (T := T2484) (ip := 0) (by decide) rfl
    (A := .mqk) (B := .correction 1 1) (C := some (.project .qd 1 1 8)) (Z := .output 1 1)
    (by kernel_rfl) (fun _ _ => rfl)
    (ds := [1668, 1669, 1670, 1671]) (by decide) rfl
    (Cd := fun d vs => Run.r2485_cond (valueOf
      ⟨d.site, d.w, d.p, valueEx d.x ([1668, 1669, 1670, 1671].zip vs)⟩))
    (after := after_warpMma_71)
    (fun g d own recv vs hs hv => by
      obtain ⟨s, dw, dp, dx⟩ := d
      cases hs
      rw [next_warpMma_71]
      simp only [hv])
    (M := M2485) (by kernel_rfl)
    (q' := (.st 0, T2503)) (pts_mem (ip := 0) rfl)
    (fun x l g d vs hl hM => by
      obtain ⟨hc, ho⟩ := r2485_spec hl
        (Table.holds_valueOf
          (d := ⟨d.site, d.w, d.p, valueEx d.x ([1668, 1669, 1670, 1671].zip vs)⟩)
          hM (by kernel_rfl))
      exact And.intro hc (And.intro rfl
        (Table.run_step hM ho
          (ks := [1678, 1679, 1680, 1681]) rfl
          (by kernel_rfl) (by kernel_rfl))))
    IH hl hk

/-- Ordinal 124 (instruction 2503): store out[block 2w+0, columns 0..7] and out[block 2w+0, columns
8..15] into the output stage. -/
theorem mstep_124 (F : Followed L mem0 X) (R : ComputeRef P L X) (E : LoopExit P L X)
    {w0 w N : ℕ} (W : Warp L w0) (hw : w < 4) (hN : N % 182 = 124) {xs : ℕ → Inputs}
    (hch : ∀ l < 32, Chain xs (tileCount P L (w0 + l))) (IH : Val (L := L) xs w X w0 N)
    {l k : ℕ} (hl : l < 32) (hk : X.MatrixK (w0 + l, k) N) :
    (∃ d', stateAt (code L) X (w0 + l) (k + 1) = some (some d')) ∧
      ValAt (L := L) xs w X w0 l (k + 1) :=
  store_step F R E W hN (by decide) (j := 0) rfl rfl (cert_code% 2503) rfl rfl rfl
    (r0 := 1673) (r1 := 1674) (r2 := 1675) (r3 := 1676) rfl (by kernel_rfl)
    (T := T2503) (ip := 0) (by decide) rfl (by kernel_rfl)
    (fun g d own recv hs => by
      obtain ⟨s, dw, dp, dx⟩ := d
      cases hs
      rw [next_matrixStore_0])
    (pts_mem (ip := 0) rfl) IH hl hk

/-- Ordinal 125 (instruction 2505): store out[block 2w+1, columns 0..7] and out[block 2w+1, columns
8..15] into the output stage. -/
theorem mstep_125 (F : Followed L mem0 X) (R : ComputeRef P L X) (E : LoopExit P L X)
    {w0 w N : ℕ} (W : Warp L w0) (hw : w < 4) (hN : N % 182 = 125) {xs : ℕ → Inputs}
    (hch : ∀ l < 32, Chain xs (tileCount P L (w0 + l))) (IH : Val (L := L) xs w X w0 N)
    {l k : ℕ} (hl : l < 32) (hk : X.MatrixK (w0 + l, k) N) :
    (∃ d', stateAt (code L) X (w0 + l) (k + 1) = some (some d')) ∧
      ValAt (L := L) xs w X w0 l (k + 1) :=
  store_step F R E W hN (by decide) (j := 1) rfl rfl (cert_code% 2505) rfl rfl rfl
    (r0 := 1678) (r1 := 1679) (r2 := 1680) (r3 := 1681) rfl (by kernel_rfl)
    (T := T2505) (ip := 1) (by decide) rfl (by kernel_rfl)
    (fun g d own recv hs => by
      obtain ⟨s, dw, dp, dx⟩ := d
      cases hs
      rw [next_matrixStore_1])
    (pts_mem (ip := 0) rfl) IH hl hk

/-- Ordinal 126 (instruction 2510): A operand: k_restored[:, keys 0..15]^T. -/
theorem mstep_126 (F : Followed L mem0 X) (R : ComputeRef P L X) (E : LoopExit P L X)
    {w0 w N : ℕ} (W : Warp L w0) (hw : w < 4) (hN : N % 182 = 126) {xs : ℕ → Inputs}
    (hch : ∀ l < 32, Chain xs (tileCount P L (w0 + l))) (IH : Val (L := L) xs w X w0 N)
    {l k : ℕ} (hl : l < 32) (hk : X.MatrixK (w0 + l, k) N) :
    (∃ d', stateAt (code L) X (w0 + l) (k + 1) = some (some d')) ∧
      ValAt (L := L) xs w X w0 l (k + 1) :=
  load_step F R E W hN (by decide) (j := 36) rfl (cert_code% 2510) rfl rfl rfl
    (T := T2510) (ip := 2) (by decide) rfl
    (ds := [1687, 1688, 1689, 1690]) (by decide) rfl (after := after_matrixLoadMx_36)
    (fun g d row own recv vs hs hv => by
      obtain ⟨s, dw, dp, dx⟩ := d
      cases hs
      rw [next_matrixLoadMx_36]
      simp only [hv])
    (fun _ _ _ => rfl)
    (q' := (.ld 161, T2513)) (pts_mem (ip := 0) rfl)
    (fun _ _ _ _ _ => rfl) (by kernel_rfl) IH hl hk

/-- Ordinal 127 (instruction 2515): acc[block 2w+0, columns 0..7] of key block 0 := 0 +
k_restored[:, keys 0..15]^T @ U[block 2w+0, columns 0..7]. -/
theorem mstep_127 (F : Followed L mem0 X) (R : ComputeRef P L X) (E : LoopExit P L X)
    {w0 w N : ℕ} (W : Warp L w0) (hw : w < 4) (hN : N % 182 = 127) {xs : ℕ → Inputs}
    (hch : ∀ l < 32, Chain xs (tileCount P L (w0 + l))) (IH : Val (L := L) xs w X w0 N)
    {l k : ℕ} (hl : l < 32) (hk : X.MatrixK (w0 + l, k) N) :
    (∃ d', stateAt (code L) X (w0 + l) (k + 1) = some (some d')) ∧
      ValAt (L := L) xs w X w0 l (k + 1) :=
  mma_step F R E W hN (by decide) (jj := 72) rfl rfl (cert_code% 2515) rfl rfl rfl
    (a0 := 1687) (a1 := 1688) (a2 := 1689) (a3 := 1690) (b0 := 1628) (b1 := 1629) (c0 := 1168)
    (c1 := 1168) (c2 := 1168) (c3 := 1168) rfl (by kernel_rfl)
    (T := T2515) (ip := 2) (by decide) rfl
    (A := .keyBlockT 0) (B := .correction 0 0) (C := none) (Z := .update 0 0 0) (by kernel_rfl)
    (fun _ _ => rfl)
    (ds := [1683, 1684, 1685, 1686]) (by decide) rfl
    (Cd := fun _ _ => True) (after := after_warpMma_72)
    (fun g d own recv vs hs hv => by
      obtain ⟨s, dw, dp, dx⟩ := d
      cases hs
      rw [next_warpMma_72]
      simp only [hv]
      exact (across_pos trivial).symm)
    (M := T2516) (by kernel_rfl)
    (q' := (.mma 73, T2516)) (pts_mem (ip := 0) rfl)
    (fun x l g d vs hl hM => And.intro trivial (And.intro rfl hM))
    IH hl hk

/-- Ordinal 128 (instruction 2516): acc[block 2w+0, columns 8..15] of key block 0 := 0 +
k_restored[:, keys 0..15]^T @ U[block 2w+0, columns 8..15]. -/
theorem mstep_128 (F : Followed L mem0 X) (R : ComputeRef P L X) (E : LoopExit P L X)
    {w0 w N : ℕ} (W : Warp L w0) (hw : w < 4) (hN : N % 182 = 128) {xs : ℕ → Inputs}
    (hch : ∀ l < 32, Chain xs (tileCount P L (w0 + l))) (IH : Val (L := L) xs w X w0 N)
    {l k : ℕ} (hl : l < 32) (hk : X.MatrixK (w0 + l, k) N) :
    (∃ d', stateAt (code L) X (w0 + l) (k + 1) = some (some d')) ∧
      ValAt (L := L) xs w X w0 l (k + 1) :=
  mma_step F R E W hN (by decide) (jj := 73) rfl rfl (cert_code% 2516) rfl rfl rfl
    (a0 := 1687) (a1 := 1688) (a2 := 1689) (a3 := 1690) (b0 := 1634) (b1 := 1635) (c0 := 1168)
    (c1 := 1168) (c2 := 1168) (c3 := 1168) rfl (by kernel_rfl)
    (T := T2516) (ip := 0) (by decide) rfl
    (A := .keyBlockT 0) (B := .correction 0 1) (C := none) (Z := .update 0 1 0) (by kernel_rfl)
    (fun _ _ => rfl)
    (ds := [1691, 1692, 1693, 1694]) (by decide) rfl
    (Cd := fun _ _ => True) (after := after_warpMma_73)
    (fun g d own recv vs hs hv => by
      obtain ⟨s, dw, dp, dx⟩ := d
      cases hs
      rw [next_warpMma_73]
      simp only [hv]
      exact (across_pos trivial).symm)
    (M := T2517) (by kernel_rfl)
    (q' := (.mma 74, T2517)) (pts_mem (ip := 0) rfl)
    (fun x l g d vs hl hM => And.intro trivial (And.intro rfl hM))
    IH hl hk

/-- Ordinal 129 (instruction 2517): acc[block 2w+1, columns 0..7] of key block 0 := 0 +
k_restored[:, keys 0..15]^T @ U[block 2w+1, columns 0..7]. -/
theorem mstep_129 (F : Followed L mem0 X) (R : ComputeRef P L X) (E : LoopExit P L X)
    {w0 w N : ℕ} (W : Warp L w0) (hw : w < 4) (hN : N % 182 = 129) {xs : ℕ → Inputs}
    (hch : ∀ l < 32, Chain xs (tileCount P L (w0 + l))) (IH : Val (L := L) xs w X w0 N)
    {l k : ℕ} (hl : l < 32) (hk : X.MatrixK (w0 + l, k) N) :
    (∃ d', stateAt (code L) X (w0 + l) (k + 1) = some (some d')) ∧
      ValAt (L := L) xs w X w0 l (k + 1) :=
  mma_step F R E W hN (by decide) (jj := 74) rfl rfl (cert_code% 2517) rfl rfl rfl
    (a0 := 1687) (a1 := 1688) (a2 := 1689) (a3 := 1690) (b0 := 1652) (b1 := 1653) (c0 := 1168)
    (c1 := 1168) (c2 := 1168) (c3 := 1168) rfl (by kernel_rfl)
    (T := T2517) (ip := 0) (by decide) rfl
    (A := .keyBlockT 0) (B := .correction 1 0) (C := none) (Z := .update 1 0 0) (by kernel_rfl)
    (fun _ _ => rfl)
    (ds := [1695, 1696, 1697, 1698]) (by decide) rfl
    (Cd := fun _ _ => True) (after := after_warpMma_74)
    (fun g d own recv vs hs hv => by
      obtain ⟨s, dw, dp, dx⟩ := d
      cases hs
      rw [next_warpMma_74]
      simp only [hv]
      exact (across_pos trivial).symm)
    (M := T2518) (by kernel_rfl)
    (q' := (.mma 75, T2518)) (pts_mem (ip := 0) rfl)
    (fun x l g d vs hl hM => And.intro trivial (And.intro rfl hM))
    IH hl hk

/-- Ordinal 130 (instruction 2518): acc[block 2w+1, columns 8..15] of key block 0 := 0 +
k_restored[:, keys 0..15]^T @ U[block 2w+1, columns 8..15]. -/
theorem mstep_130 (F : Followed L mem0 X) (R : ComputeRef P L X) (E : LoopExit P L X)
    {w0 w N : ℕ} (W : Warp L w0) (hw : w < 4) (hN : N % 182 = 130) {xs : ℕ → Inputs}
    (hch : ∀ l < 32, Chain xs (tileCount P L (w0 + l))) (IH : Val (L := L) xs w X w0 N)
    {l k : ℕ} (hl : l < 32) (hk : X.MatrixK (w0 + l, k) N) :
    (∃ d', stateAt (code L) X (w0 + l) (k + 1) = some (some d')) ∧
      ValAt (L := L) xs w X w0 l (k + 1) :=
  mma_step F R E W hN (by decide) (jj := 75) rfl rfl (cert_code% 2518) rfl rfl rfl
    (a0 := 1687) (a1 := 1688) (a2 := 1689) (a3 := 1690) (b0 := 1658) (b1 := 1659) (c0 := 1168)
    (c1 := 1168) (c2 := 1168) (c3 := 1168) rfl (by kernel_rfl)
    (T := T2518) (ip := 0) (by decide) rfl
    (A := .keyBlockT 0) (B := .correction 1 1) (C := none) (Z := .update 1 1 0) (by kernel_rfl)
    (fun _ _ => rfl)
    (ds := [1699, 1700, 1701, 1702]) (by decide) rfl
    (Cd := fun _ _ => True) (after := after_warpMma_75)
    (fun g d own recv vs hs hv => by
      obtain ⟨s, dw, dp, dx⟩ := d
      cases hs
      rw [next_warpMma_75]
      simp only [hv]
      exact (across_pos trivial).symm)
    (M := T2520) (by kernel_rfl)
    (q' := (.rd 37, T2520)) (pts_mem (ip := 0) rfl)
    (fun x l g d vs hl hM => And.intro trivial (And.intro rfl hM))
    IH hl hk

/-- Ordinal 131 (instruction 2520): A operand: k_restored[:, keys 16..31]^T. -/
theorem mstep_131 (F : Followed L mem0 X) (R : ComputeRef P L X) (E : LoopExit P L X)
    {w0 w N : ℕ} (W : Warp L w0) (hw : w < 4) (hN : N % 182 = 131) {xs : ℕ → Inputs}
    (hch : ∀ l < 32, Chain xs (tileCount P L (w0 + l))) (IH : Val (L := L) xs w X w0 N)
    {l k : ℕ} (hl : l < 32) (hk : X.MatrixK (w0 + l, k) N) :
    (∃ d', stateAt (code L) X (w0 + l) (k + 1) = some (some d')) ∧
      ValAt (L := L) xs w X w0 l (k + 1) :=
  load_step F R E W hN (by decide) (j := 37) rfl (cert_code% 2520) rfl rfl rfl
    (T := T2520) (ip := 1) (by decide) rfl
    (ds := [1716, 1717, 1718, 1719]) (by decide) rfl (after := after_matrixLoadMx_37)
    (fun g d row own recv vs hs hv => by
      obtain ⟨s, dw, dp, dx⟩ := d
      cases hs
      rw [next_matrixLoadMx_37]
      simp only [hv])
    (fun _ _ _ => rfl)
    (q' := (.ld 163, T2521)) (pts_mem (ip := 0) rfl)
    (fun _ _ _ _ _ => rfl) (by kernel_rfl) IH hl hk

/-- Ordinal 132 (instruction 2543): store new state[block 2w+0, columns 0..7] of key block 0 and new
state[block 2w+0, columns 8..15] of key block 0 transposed into state_acc. -/
theorem mstep_132 (F : Followed L mem0 X) (R : ComputeRef P L X) (E : LoopExit P L X)
    {w0 w N : ℕ} (W : Warp L w0) (hw : w < 4) (hN : N % 182 = 132) {xs : ℕ → Inputs}
    (hch : ∀ l < 32, Chain xs (tileCount P L (w0 + l))) (IH : Val (L := L) xs w X w0 N)
    {l k : ℕ} (hl : l < 32) (hk : X.MatrixK (w0 + l, k) N) :
    (∃ d', stateAt (code L) X (w0 + l) (k + 1) = some (some d')) ∧
      ValAt (L := L) xs w X w0 l (k + 1) :=
  store_step F R E W hN (by decide) (j := 2) rfl rfl (cert_code% 2543) rfl rfl rfl
    (r0 := 1704) (r1 := 1705) (r2 := 1706) (r3 := 1707) rfl (by kernel_rfl)
    (T := T2543) (ip := 2) (by decide) rfl (by kernel_rfl)
    (fun g d own recv hs => by
      obtain ⟨s, dw, dp, dx⟩ := d
      cases hs
      rw [next_matrixStore_2])
    (pts_mem (ip := 0) rfl) IH hl hk

/-- Ordinal 133 (instruction 2564): store new state[block 2w+1, columns 0..7] of key block 0 and new
state[block 2w+1, columns 8..15] of key block 0 transposed into state_acc. -/
theorem mstep_133 (F : Followed L mem0 X) (R : ComputeRef P L X) (E : LoopExit P L X)
    {w0 w N : ℕ} (W : Warp L w0) (hw : w < 4) (hN : N % 182 = 133) {xs : ℕ → Inputs}
    (hch : ∀ l < 32, Chain xs (tileCount P L (w0 + l))) (IH : Val (L := L) xs w X w0 N)
    {l k : ℕ} (hl : l < 32) (hk : X.MatrixK (w0 + l, k) N) :
    (∃ d', stateAt (code L) X (w0 + l) (k + 1) = some (some d')) ∧
      ValAt (L := L) xs w X w0 l (k + 1) :=
  store_step F R E W hN (by decide) (j := 3) rfl rfl (cert_code% 2564) rfl rfl rfl
    (r0 := 1708) (r1 := 1709) (r2 := 1710) (r3 := 1711) rfl (by kernel_rfl)
    (T := T2564) (ip := 1) (by decide) rfl (by kernel_rfl)
    (fun g d own recv hs => by
      obtain ⟨s, dw, dp, dx⟩ := d
      cases hs
      rw [next_matrixStore_3])
    (pts_mem (ip := 0) rfl) IH hl hk

/-- Ordinal 134 (instruction 2565): acc[block 2w+0, columns 0..7] of key block 1 := 0 +
k_restored[:, keys 16..31]^T @ U[block 2w+0, columns 0..7]. -/
theorem mstep_134 (F : Followed L mem0 X) (R : ComputeRef P L X) (E : LoopExit P L X)
    {w0 w N : ℕ} (W : Warp L w0) (hw : w < 4) (hN : N % 182 = 134) {xs : ℕ → Inputs}
    (hch : ∀ l < 32, Chain xs (tileCount P L (w0 + l))) (IH : Val (L := L) xs w X w0 N)
    {l k : ℕ} (hl : l < 32) (hk : X.MatrixK (w0 + l, k) N) :
    (∃ d', stateAt (code L) X (w0 + l) (k + 1) = some (some d')) ∧
      ValAt (L := L) xs w X w0 l (k + 1) :=
  mma_step F R E W hN (by decide) (jj := 76) rfl rfl (cert_code% 2565) rfl rfl rfl
    (a0 := 1716) (a1 := 1717) (a2 := 1718) (a3 := 1719) (b0 := 1628) (b1 := 1629) (c0 := 1168)
    (c1 := 1168) (c2 := 1168) (c3 := 1168) rfl (by kernel_rfl)
    (T := T2565) (ip := 1) (by decide) rfl
    (A := .keyBlockT 1) (B := .correction 0 0) (C := none) (Z := .update 0 0 1) (by kernel_rfl)
    (fun _ _ => rfl)
    (ds := [1712, 1713, 1714, 1715]) (by decide) rfl
    (Cd := fun _ _ => True) (after := after_warpMma_76)
    (fun g d own recv vs hs hv => by
      obtain ⟨s, dw, dp, dx⟩ := d
      cases hs
      rw [next_warpMma_76]
      simp only [hv]
      exact (across_pos trivial).symm)
    (M := T2566) (by kernel_rfl)
    (q' := (.mma 77, T2566)) (pts_mem (ip := 0) rfl)
    (fun x l g d vs hl hM => And.intro trivial (And.intro rfl hM))
    IH hl hk

/-- Ordinal 135 (instruction 2566): acc[block 2w+0, columns 8..15] of key block 1 := 0 +
k_restored[:, keys 16..31]^T @ U[block 2w+0, columns 8..15]. -/
theorem mstep_135 (F : Followed L mem0 X) (R : ComputeRef P L X) (E : LoopExit P L X)
    {w0 w N : ℕ} (W : Warp L w0) (hw : w < 4) (hN : N % 182 = 135) {xs : ℕ → Inputs}
    (hch : ∀ l < 32, Chain xs (tileCount P L (w0 + l))) (IH : Val (L := L) xs w X w0 N)
    {l k : ℕ} (hl : l < 32) (hk : X.MatrixK (w0 + l, k) N) :
    (∃ d', stateAt (code L) X (w0 + l) (k + 1) = some (some d')) ∧
      ValAt (L := L) xs w X w0 l (k + 1) :=
  mma_step F R E W hN (by decide) (jj := 77) rfl rfl (cert_code% 2566) rfl rfl rfl
    (a0 := 1716) (a1 := 1717) (a2 := 1718) (a3 := 1719) (b0 := 1634) (b1 := 1635) (c0 := 1168)
    (c1 := 1168) (c2 := 1168) (c3 := 1168) rfl (by kernel_rfl)
    (T := T2566) (ip := 0) (by decide) rfl
    (A := .keyBlockT 1) (B := .correction 0 1) (C := none) (Z := .update 0 1 1) (by kernel_rfl)
    (fun _ _ => rfl)
    (ds := [1720, 1721, 1722, 1723]) (by decide) rfl
    (Cd := fun _ _ => True) (after := after_warpMma_77)
    (fun g d own recv vs hs hv => by
      obtain ⟨s, dw, dp, dx⟩ := d
      cases hs
      rw [next_warpMma_77]
      simp only [hv]
      exact (across_pos trivial).symm)
    (M := T2567) (by kernel_rfl)
    (q' := (.mma 78, T2567)) (pts_mem (ip := 0) rfl)
    (fun x l g d vs hl hM => And.intro trivial (And.intro rfl hM))
    IH hl hk

/-- Ordinal 136 (instruction 2567): acc[block 2w+1, columns 0..7] of key block 1 := 0 +
k_restored[:, keys 16..31]^T @ U[block 2w+1, columns 0..7]. -/
theorem mstep_136 (F : Followed L mem0 X) (R : ComputeRef P L X) (E : LoopExit P L X)
    {w0 w N : ℕ} (W : Warp L w0) (hw : w < 4) (hN : N % 182 = 136) {xs : ℕ → Inputs}
    (hch : ∀ l < 32, Chain xs (tileCount P L (w0 + l))) (IH : Val (L := L) xs w X w0 N)
    {l k : ℕ} (hl : l < 32) (hk : X.MatrixK (w0 + l, k) N) :
    (∃ d', stateAt (code L) X (w0 + l) (k + 1) = some (some d')) ∧
      ValAt (L := L) xs w X w0 l (k + 1) :=
  mma_step F R E W hN (by decide) (jj := 78) rfl rfl (cert_code% 2567) rfl rfl rfl
    (a0 := 1716) (a1 := 1717) (a2 := 1718) (a3 := 1719) (b0 := 1652) (b1 := 1653) (c0 := 1168)
    (c1 := 1168) (c2 := 1168) (c3 := 1168) rfl (by kernel_rfl)
    (T := T2567) (ip := 0) (by decide) rfl
    (A := .keyBlockT 1) (B := .correction 1 0) (C := none) (Z := .update 1 0 1) (by kernel_rfl)
    (fun _ _ => rfl)
    (ds := [1724, 1725, 1726, 1727]) (by decide) rfl
    (Cd := fun _ _ => True) (after := after_warpMma_78)
    (fun g d own recv vs hs hv => by
      obtain ⟨s, dw, dp, dx⟩ := d
      cases hs
      rw [next_warpMma_78]
      simp only [hv]
      exact (across_pos trivial).symm)
    (M := T2568) (by kernel_rfl)
    (q' := (.mma 79, T2568)) (pts_mem (ip := 0) rfl)
    (fun x l g d vs hl hM => And.intro trivial (And.intro rfl hM))
    IH hl hk

/-- Ordinal 137 (instruction 2568): acc[block 2w+1, columns 8..15] of key block 1 := 0 +
k_restored[:, keys 16..31]^T @ U[block 2w+1, columns 8..15]. -/
theorem mstep_137 (F : Followed L mem0 X) (R : ComputeRef P L X) (E : LoopExit P L X)
    {w0 w N : ℕ} (W : Warp L w0) (hw : w < 4) (hN : N % 182 = 137) {xs : ℕ → Inputs}
    (hch : ∀ l < 32, Chain xs (tileCount P L (w0 + l))) (IH : Val (L := L) xs w X w0 N)
    {l k : ℕ} (hl : l < 32) (hk : X.MatrixK (w0 + l, k) N) :
    (∃ d', stateAt (code L) X (w0 + l) (k + 1) = some (some d')) ∧
      ValAt (L := L) xs w X w0 l (k + 1) :=
  mma_step F R E W hN (by decide) (jj := 79) rfl rfl (cert_code% 2568) rfl rfl rfl
    (a0 := 1716) (a1 := 1717) (a2 := 1718) (a3 := 1719) (b0 := 1658) (b1 := 1659) (c0 := 1168)
    (c1 := 1168) (c2 := 1168) (c3 := 1168) rfl (by kernel_rfl)
    (T := T2568) (ip := 0) (by decide) rfl
    (A := .keyBlockT 1) (B := .correction 1 1) (C := none) (Z := .update 1 1 1) (by kernel_rfl)
    (fun _ _ => rfl)
    (ds := [1728, 1729, 1730, 1731]) (by decide) rfl
    (Cd := fun _ _ => True) (after := after_warpMma_79)
    (fun g d own recv vs hs hv => by
      obtain ⟨s, dw, dp, dx⟩ := d
      cases hs
      rw [next_warpMma_79]
      simp only [hv]
      exact (across_pos trivial).symm)
    (M := T2570) (by kernel_rfl)
    (q' := (.rd 38, T2570)) (pts_mem (ip := 0) rfl)
    (fun x l g d vs hl hM => And.intro trivial (And.intro rfl hM))
    IH hl hk

/-- Ordinal 138 (instruction 2570): A operand: k_restored[:, keys 32..47]^T. -/
theorem mstep_138 (F : Followed L mem0 X) (R : ComputeRef P L X) (E : LoopExit P L X)
    {w0 w N : ℕ} (W : Warp L w0) (hw : w < 4) (hN : N % 182 = 138) {xs : ℕ → Inputs}
    (hch : ∀ l < 32, Chain xs (tileCount P L (w0 + l))) (IH : Val (L := L) xs w X w0 N)
    {l k : ℕ} (hl : l < 32) (hk : X.MatrixK (w0 + l, k) N) :
    (∃ d', stateAt (code L) X (w0 + l) (k + 1) = some (some d')) ∧
      ValAt (L := L) xs w X w0 l (k + 1) :=
  load_step F R E W hN (by decide) (j := 38) rfl (cert_code% 2570) rfl rfl rfl
    (T := T2570) (ip := 1) (by decide) rfl
    (ds := [1746, 1747, 1748, 1749]) (by decide) rfl (after := after_matrixLoadMx_38)
    (fun g d row own recv vs hs hv => by
      obtain ⟨s, dw, dp, dx⟩ := d
      cases hs
      rw [next_matrixLoadMx_38]
      simp only [hv])
    (fun _ _ _ => rfl)
    (q' := (.ld 165, T2571)) (pts_mem (ip := 0) rfl)
    (fun _ _ _ _ _ => rfl) (by kernel_rfl) IH hl hk

/-- Ordinal 139 (instruction 2593): store new state[block 2w+0, columns 0..7] of key block 1 and new
state[block 2w+0, columns 8..15] of key block 1 transposed into state_acc. -/
theorem mstep_139 (F : Followed L mem0 X) (R : ComputeRef P L X) (E : LoopExit P L X)
    {w0 w N : ℕ} (W : Warp L w0) (hw : w < 4) (hN : N % 182 = 139) {xs : ℕ → Inputs}
    (hch : ∀ l < 32, Chain xs (tileCount P L (w0 + l))) (IH : Val (L := L) xs w X w0 N)
    {l k : ℕ} (hl : l < 32) (hk : X.MatrixK (w0 + l, k) N) :
    (∃ d', stateAt (code L) X (w0 + l) (k + 1) = some (some d')) ∧
      ValAt (L := L) xs w X w0 l (k + 1) :=
  store_step F R E W hN (by decide) (j := 4) rfl rfl (cert_code% 2593) rfl rfl rfl
    (r0 := 1733) (r1 := 1734) (r2 := 1735) (r3 := 1736) rfl (by kernel_rfl)
    (T := T2593) (ip := 2) (by decide) rfl (by kernel_rfl)
    (fun g d own recv hs => by
      obtain ⟨s, dw, dp, dx⟩ := d
      cases hs
      rw [next_matrixStore_4])
    (pts_mem (ip := 0) rfl) IH hl hk

/-- Ordinal 140 (instruction 2614): store new state[block 2w+1, columns 0..7] of key block 1 and new
state[block 2w+1, columns 8..15] of key block 1 transposed into state_acc. -/
theorem mstep_140 (F : Followed L mem0 X) (R : ComputeRef P L X) (E : LoopExit P L X)
    {w0 w N : ℕ} (W : Warp L w0) (hw : w < 4) (hN : N % 182 = 140) {xs : ℕ → Inputs}
    (hch : ∀ l < 32, Chain xs (tileCount P L (w0 + l))) (IH : Val (L := L) xs w X w0 N)
    {l k : ℕ} (hl : l < 32) (hk : X.MatrixK (w0 + l, k) N) :
    (∃ d', stateAt (code L) X (w0 + l) (k + 1) = some (some d')) ∧
      ValAt (L := L) xs w X w0 l (k + 1) :=
  store_step F R E W hN (by decide) (j := 5) rfl rfl (cert_code% 2614) rfl rfl rfl
    (r0 := 1738) (r1 := 1739) (r2 := 1740) (r3 := 1741) rfl (by kernel_rfl)
    (T := T2614) (ip := 1) (by decide) rfl (by kernel_rfl)
    (fun g d own recv hs => by
      obtain ⟨s, dw, dp, dx⟩ := d
      cases hs
      rw [next_matrixStore_5])
    (pts_mem (ip := 0) rfl) IH hl hk

/-- Ordinal 141 (instruction 2615): acc[block 2w+0, columns 0..7] of key block 2 := 0 +
k_restored[:, keys 32..47]^T @ U[block 2w+0, columns 0..7]. -/
theorem mstep_141 (F : Followed L mem0 X) (R : ComputeRef P L X) (E : LoopExit P L X)
    {w0 w N : ℕ} (W : Warp L w0) (hw : w < 4) (hN : N % 182 = 141) {xs : ℕ → Inputs}
    (hch : ∀ l < 32, Chain xs (tileCount P L (w0 + l))) (IH : Val (L := L) xs w X w0 N)
    {l k : ℕ} (hl : l < 32) (hk : X.MatrixK (w0 + l, k) N) :
    (∃ d', stateAt (code L) X (w0 + l) (k + 1) = some (some d')) ∧
      ValAt (L := L) xs w X w0 l (k + 1) :=
  mma_step F R E W hN (by decide) (jj := 80) rfl rfl (cert_code% 2615) rfl rfl rfl
    (a0 := 1746) (a1 := 1747) (a2 := 1748) (a3 := 1749) (b0 := 1628) (b1 := 1629) (c0 := 1168)
    (c1 := 1168) (c2 := 1168) (c3 := 1168) rfl (by kernel_rfl)
    (T := T2615) (ip := 1) (by decide) rfl
    (A := .keyBlockT 2) (B := .correction 0 0) (C := none) (Z := .update 0 0 2) (by kernel_rfl)
    (fun _ _ => rfl)
    (ds := [1742, 1743, 1744, 1745]) (by decide) rfl
    (Cd := fun _ _ => True) (after := after_warpMma_80)
    (fun g d own recv vs hs hv => by
      obtain ⟨s, dw, dp, dx⟩ := d
      cases hs
      rw [next_warpMma_80]
      simp only [hv]
      exact (across_pos trivial).symm)
    (M := T2616) (by kernel_rfl)
    (q' := (.mma 81, T2616)) (pts_mem (ip := 0) rfl)
    (fun x l g d vs hl hM => And.intro trivial (And.intro rfl hM))
    IH hl hk

/-- Ordinal 142 (instruction 2616): acc[block 2w+0, columns 8..15] of key block 2 := 0 +
k_restored[:, keys 32..47]^T @ U[block 2w+0, columns 8..15]. -/
theorem mstep_142 (F : Followed L mem0 X) (R : ComputeRef P L X) (E : LoopExit P L X)
    {w0 w N : ℕ} (W : Warp L w0) (hw : w < 4) (hN : N % 182 = 142) {xs : ℕ → Inputs}
    (hch : ∀ l < 32, Chain xs (tileCount P L (w0 + l))) (IH : Val (L := L) xs w X w0 N)
    {l k : ℕ} (hl : l < 32) (hk : X.MatrixK (w0 + l, k) N) :
    (∃ d', stateAt (code L) X (w0 + l) (k + 1) = some (some d')) ∧
      ValAt (L := L) xs w X w0 l (k + 1) :=
  mma_step F R E W hN (by decide) (jj := 81) rfl rfl (cert_code% 2616) rfl rfl rfl
    (a0 := 1746) (a1 := 1747) (a2 := 1748) (a3 := 1749) (b0 := 1634) (b1 := 1635) (c0 := 1168)
    (c1 := 1168) (c2 := 1168) (c3 := 1168) rfl (by kernel_rfl)
    (T := T2616) (ip := 0) (by decide) rfl
    (A := .keyBlockT 2) (B := .correction 0 1) (C := none) (Z := .update 0 1 2) (by kernel_rfl)
    (fun _ _ => rfl)
    (ds := [1750, 1751, 1752, 1753]) (by decide) rfl
    (Cd := fun _ _ => True) (after := after_warpMma_81)
    (fun g d own recv vs hs hv => by
      obtain ⟨s, dw, dp, dx⟩ := d
      cases hs
      rw [next_warpMma_81]
      simp only [hv]
      exact (across_pos trivial).symm)
    (M := T2617) (by kernel_rfl)
    (q' := (.mma 82, T2617)) (pts_mem (ip := 0) rfl)
    (fun x l g d vs hl hM => And.intro trivial (And.intro rfl hM))
    IH hl hk

/-- Ordinal 143 (instruction 2617): acc[block 2w+1, columns 0..7] of key block 2 := 0 +
k_restored[:, keys 32..47]^T @ U[block 2w+1, columns 0..7]. -/
theorem mstep_143 (F : Followed L mem0 X) (R : ComputeRef P L X) (E : LoopExit P L X)
    {w0 w N : ℕ} (W : Warp L w0) (hw : w < 4) (hN : N % 182 = 143) {xs : ℕ → Inputs}
    (hch : ∀ l < 32, Chain xs (tileCount P L (w0 + l))) (IH : Val (L := L) xs w X w0 N)
    {l k : ℕ} (hl : l < 32) (hk : X.MatrixK (w0 + l, k) N) :
    (∃ d', stateAt (code L) X (w0 + l) (k + 1) = some (some d')) ∧
      ValAt (L := L) xs w X w0 l (k + 1) :=
  mma_step F R E W hN (by decide) (jj := 82) rfl rfl (cert_code% 2617) rfl rfl rfl
    (a0 := 1746) (a1 := 1747) (a2 := 1748) (a3 := 1749) (b0 := 1652) (b1 := 1653) (c0 := 1168)
    (c1 := 1168) (c2 := 1168) (c3 := 1168) rfl (by kernel_rfl)
    (T := T2617) (ip := 0) (by decide) rfl
    (A := .keyBlockT 2) (B := .correction 1 0) (C := none) (Z := .update 1 0 2) (by kernel_rfl)
    (fun _ _ => rfl)
    (ds := [1754, 1755, 1756, 1757]) (by decide) rfl
    (Cd := fun _ _ => True) (after := after_warpMma_82)
    (fun g d own recv vs hs hv => by
      obtain ⟨s, dw, dp, dx⟩ := d
      cases hs
      rw [next_warpMma_82]
      simp only [hv]
      exact (across_pos trivial).symm)
    (M := T2618) (by kernel_rfl)
    (q' := (.mma 83, T2618)) (pts_mem (ip := 0) rfl)
    (fun x l g d vs hl hM => And.intro trivial (And.intro rfl hM))
    IH hl hk

/-- Ordinal 144 (instruction 2618): acc[block 2w+1, columns 8..15] of key block 2 := 0 +
k_restored[:, keys 32..47]^T @ U[block 2w+1, columns 8..15]. -/
theorem mstep_144 (F : Followed L mem0 X) (R : ComputeRef P L X) (E : LoopExit P L X)
    {w0 w N : ℕ} (W : Warp L w0) (hw : w < 4) (hN : N % 182 = 144) {xs : ℕ → Inputs}
    (hch : ∀ l < 32, Chain xs (tileCount P L (w0 + l))) (IH : Val (L := L) xs w X w0 N)
    {l k : ℕ} (hl : l < 32) (hk : X.MatrixK (w0 + l, k) N) :
    (∃ d', stateAt (code L) X (w0 + l) (k + 1) = some (some d')) ∧
      ValAt (L := L) xs w X w0 l (k + 1) :=
  mma_step F R E W hN (by decide) (jj := 83) rfl rfl (cert_code% 2618) rfl rfl rfl
    (a0 := 1746) (a1 := 1747) (a2 := 1748) (a3 := 1749) (b0 := 1658) (b1 := 1659) (c0 := 1168)
    (c1 := 1168) (c2 := 1168) (c3 := 1168) rfl (by kernel_rfl)
    (T := T2618) (ip := 0) (by decide) rfl
    (A := .keyBlockT 2) (B := .correction 1 1) (C := none) (Z := .update 1 1 2) (by kernel_rfl)
    (fun _ _ => rfl)
    (ds := [1758, 1759, 1760, 1761]) (by decide) rfl
    (Cd := fun _ _ => True) (after := after_warpMma_83)
    (fun g d own recv vs hs hv => by
      obtain ⟨s, dw, dp, dx⟩ := d
      cases hs
      rw [next_warpMma_83]
      simp only [hv]
      exact (across_pos trivial).symm)
    (M := T2620) (by kernel_rfl)
    (q' := (.rd 39, T2620)) (pts_mem (ip := 0) rfl)
    (fun x l g d vs hl hM => And.intro trivial (And.intro rfl hM))
    IH hl hk

/-- Ordinal 145 (instruction 2620): A operand: k_restored[:, keys 48..63]^T. -/
theorem mstep_145 (F : Followed L mem0 X) (R : ComputeRef P L X) (E : LoopExit P L X)
    {w0 w N : ℕ} (W : Warp L w0) (hw : w < 4) (hN : N % 182 = 145) {xs : ℕ → Inputs}
    (hch : ∀ l < 32, Chain xs (tileCount P L (w0 + l))) (IH : Val (L := L) xs w X w0 N)
    {l k : ℕ} (hl : l < 32) (hk : X.MatrixK (w0 + l, k) N) :
    (∃ d', stateAt (code L) X (w0 + l) (k + 1) = some (some d')) ∧
      ValAt (L := L) xs w X w0 l (k + 1) :=
  load_step F R E W hN (by decide) (j := 39) rfl (cert_code% 2620) rfl rfl rfl
    (T := T2620) (ip := 1) (by decide) rfl
    (ds := [1776, 1777, 1778, 1779]) (by decide) rfl (after := after_matrixLoadMx_39)
    (fun g d row own recv vs hs hv => by
      obtain ⟨s, dw, dp, dx⟩ := d
      cases hs
      rw [next_matrixLoadMx_39]
      simp only [hv])
    (fun _ _ _ => rfl)
    (q' := (.ld 167, T2621)) (pts_mem (ip := 0) rfl)
    (fun _ _ _ _ _ => rfl) (by kernel_rfl) IH hl hk

/-- Ordinal 146 (instruction 2643): store new state[block 2w+0, columns 0..7] of key block 2 and new
state[block 2w+0, columns 8..15] of key block 2 transposed into state_acc. -/
theorem mstep_146 (F : Followed L mem0 X) (R : ComputeRef P L X) (E : LoopExit P L X)
    {w0 w N : ℕ} (W : Warp L w0) (hw : w < 4) (hN : N % 182 = 146) {xs : ℕ → Inputs}
    (hch : ∀ l < 32, Chain xs (tileCount P L (w0 + l))) (IH : Val (L := L) xs w X w0 N)
    {l k : ℕ} (hl : l < 32) (hk : X.MatrixK (w0 + l, k) N) :
    (∃ d', stateAt (code L) X (w0 + l) (k + 1) = some (some d')) ∧
      ValAt (L := L) xs w X w0 l (k + 1) :=
  store_step F R E W hN (by decide) (j := 6) rfl rfl (cert_code% 2643) rfl rfl rfl
    (r0 := 1763) (r1 := 1764) (r2 := 1765) (r3 := 1766) rfl (by kernel_rfl)
    (T := T2643) (ip := 2) (by decide) rfl (by kernel_rfl)
    (fun g d own recv hs => by
      obtain ⟨s, dw, dp, dx⟩ := d
      cases hs
      rw [next_matrixStore_6])
    (pts_mem (ip := 0) rfl) IH hl hk

/-- Ordinal 147 (instruction 2664): store new state[block 2w+1, columns 0..7] of key block 2 and new
state[block 2w+1, columns 8..15] of key block 2 transposed into state_acc. -/
theorem mstep_147 (F : Followed L mem0 X) (R : ComputeRef P L X) (E : LoopExit P L X)
    {w0 w N : ℕ} (W : Warp L w0) (hw : w < 4) (hN : N % 182 = 147) {xs : ℕ → Inputs}
    (hch : ∀ l < 32, Chain xs (tileCount P L (w0 + l))) (IH : Val (L := L) xs w X w0 N)
    {l k : ℕ} (hl : l < 32) (hk : X.MatrixK (w0 + l, k) N) :
    (∃ d', stateAt (code L) X (w0 + l) (k + 1) = some (some d')) ∧
      ValAt (L := L) xs w X w0 l (k + 1) :=
  store_step F R E W hN (by decide) (j := 7) rfl rfl (cert_code% 2664) rfl rfl rfl
    (r0 := 1768) (r1 := 1769) (r2 := 1770) (r3 := 1771) rfl (by kernel_rfl)
    (T := T2664) (ip := 1) (by decide) rfl (by kernel_rfl)
    (fun g d own recv hs => by
      obtain ⟨s, dw, dp, dx⟩ := d
      cases hs
      rw [next_matrixStore_7])
    (pts_mem (ip := 0) rfl) IH hl hk

/-- Ordinal 148 (instruction 2665): acc[block 2w+0, columns 0..7] of key block 3 := 0 +
k_restored[:, keys 48..63]^T @ U[block 2w+0, columns 0..7]. -/
theorem mstep_148 (F : Followed L mem0 X) (R : ComputeRef P L X) (E : LoopExit P L X)
    {w0 w N : ℕ} (W : Warp L w0) (hw : w < 4) (hN : N % 182 = 148) {xs : ℕ → Inputs}
    (hch : ∀ l < 32, Chain xs (tileCount P L (w0 + l))) (IH : Val (L := L) xs w X w0 N)
    {l k : ℕ} (hl : l < 32) (hk : X.MatrixK (w0 + l, k) N) :
    (∃ d', stateAt (code L) X (w0 + l) (k + 1) = some (some d')) ∧
      ValAt (L := L) xs w X w0 l (k + 1) :=
  mma_step F R E W hN (by decide) (jj := 84) rfl rfl (cert_code% 2665) rfl rfl rfl
    (a0 := 1776) (a1 := 1777) (a2 := 1778) (a3 := 1779) (b0 := 1628) (b1 := 1629) (c0 := 1168)
    (c1 := 1168) (c2 := 1168) (c3 := 1168) rfl (by kernel_rfl)
    (T := T2665) (ip := 1) (by decide) rfl
    (A := .keyBlockT 3) (B := .correction 0 0) (C := none) (Z := .update 0 0 3) (by kernel_rfl)
    (fun _ _ => rfl)
    (ds := [1772, 1773, 1774, 1775]) (by decide) rfl
    (Cd := fun _ _ => True) (after := after_warpMma_84)
    (fun g d own recv vs hs hv => by
      obtain ⟨s, dw, dp, dx⟩ := d
      cases hs
      rw [next_warpMma_84]
      simp only [hv]
      exact (across_pos trivial).symm)
    (M := T2666) (by kernel_rfl)
    (q' := (.mma 85, T2666)) (pts_mem (ip := 0) rfl)
    (fun x l g d vs hl hM => And.intro trivial (And.intro rfl hM))
    IH hl hk

/-- Ordinal 149 (instruction 2666): acc[block 2w+0, columns 8..15] of key block 3 := 0 +
k_restored[:, keys 48..63]^T @ U[block 2w+0, columns 8..15]. -/
theorem mstep_149 (F : Followed L mem0 X) (R : ComputeRef P L X) (E : LoopExit P L X)
    {w0 w N : ℕ} (W : Warp L w0) (hw : w < 4) (hN : N % 182 = 149) {xs : ℕ → Inputs}
    (hch : ∀ l < 32, Chain xs (tileCount P L (w0 + l))) (IH : Val (L := L) xs w X w0 N)
    {l k : ℕ} (hl : l < 32) (hk : X.MatrixK (w0 + l, k) N) :
    (∃ d', stateAt (code L) X (w0 + l) (k + 1) = some (some d')) ∧
      ValAt (L := L) xs w X w0 l (k + 1) :=
  mma_step F R E W hN (by decide) (jj := 85) rfl rfl (cert_code% 2666) rfl rfl rfl
    (a0 := 1776) (a1 := 1777) (a2 := 1778) (a3 := 1779) (b0 := 1634) (b1 := 1635) (c0 := 1168)
    (c1 := 1168) (c2 := 1168) (c3 := 1168) rfl (by kernel_rfl)
    (T := T2666) (ip := 0) (by decide) rfl
    (A := .keyBlockT 3) (B := .correction 0 1) (C := none) (Z := .update 0 1 3) (by kernel_rfl)
    (fun _ _ => rfl)
    (ds := [1780, 1781, 1782, 1783]) (by decide) rfl
    (Cd := fun _ _ => True) (after := after_warpMma_85)
    (fun g d own recv vs hs hv => by
      obtain ⟨s, dw, dp, dx⟩ := d
      cases hs
      rw [next_warpMma_85]
      simp only [hv]
      exact (across_pos trivial).symm)
    (M := T2667) (by kernel_rfl)
    (q' := (.mma 86, T2667)) (pts_mem (ip := 0) rfl)
    (fun x l g d vs hl hM => And.intro trivial (And.intro rfl hM))
    IH hl hk

/-- Ordinal 150 (instruction 2667): acc[block 2w+1, columns 0..7] of key block 3 := 0 +
k_restored[:, keys 48..63]^T @ U[block 2w+1, columns 0..7]. -/
theorem mstep_150 (F : Followed L mem0 X) (R : ComputeRef P L X) (E : LoopExit P L X)
    {w0 w N : ℕ} (W : Warp L w0) (hw : w < 4) (hN : N % 182 = 150) {xs : ℕ → Inputs}
    (hch : ∀ l < 32, Chain xs (tileCount P L (w0 + l))) (IH : Val (L := L) xs w X w0 N)
    {l k : ℕ} (hl : l < 32) (hk : X.MatrixK (w0 + l, k) N) :
    (∃ d', stateAt (code L) X (w0 + l) (k + 1) = some (some d')) ∧
      ValAt (L := L) xs w X w0 l (k + 1) :=
  mma_step F R E W hN (by decide) (jj := 86) rfl rfl (cert_code% 2667) rfl rfl rfl
    (a0 := 1776) (a1 := 1777) (a2 := 1778) (a3 := 1779) (b0 := 1652) (b1 := 1653) (c0 := 1168)
    (c1 := 1168) (c2 := 1168) (c3 := 1168) rfl (by kernel_rfl)
    (T := T2667) (ip := 0) (by decide) rfl
    (A := .keyBlockT 3) (B := .correction 1 0) (C := none) (Z := .update 1 0 3) (by kernel_rfl)
    (fun _ _ => rfl)
    (ds := [1784, 1785, 1786, 1787]) (by decide) rfl
    (Cd := fun _ _ => True) (after := after_warpMma_86)
    (fun g d own recv vs hs hv => by
      obtain ⟨s, dw, dp, dx⟩ := d
      cases hs
      rw [next_warpMma_86]
      simp only [hv]
      exact (across_pos trivial).symm)
    (M := T2668) (by kernel_rfl)
    (q' := (.mma 87, T2668)) (pts_mem (ip := 0) rfl)
    (fun x l g d vs hl hM => And.intro trivial (And.intro rfl hM))
    IH hl hk

/-- Ordinal 151 (instruction 2668): acc[block 2w+1, columns 8..15] of key block 3 := 0 +
k_restored[:, keys 48..63]^T @ U[block 2w+1, columns 8..15]. -/
theorem mstep_151 (F : Followed L mem0 X) (R : ComputeRef P L X) (E : LoopExit P L X)
    {w0 w N : ℕ} (W : Warp L w0) (hw : w < 4) (hN : N % 182 = 151) {xs : ℕ → Inputs}
    (hch : ∀ l < 32, Chain xs (tileCount P L (w0 + l))) (IH : Val (L := L) xs w X w0 N)
    {l k : ℕ} (hl : l < 32) (hk : X.MatrixK (w0 + l, k) N) :
    (∃ d', stateAt (code L) X (w0 + l) (k + 1) = some (some d')) ∧
      ValAt (L := L) xs w X w0 l (k + 1) :=
  mma_step F R E W hN (by decide) (jj := 87) rfl rfl (cert_code% 2668) rfl rfl rfl
    (a0 := 1776) (a1 := 1777) (a2 := 1778) (a3 := 1779) (b0 := 1658) (b1 := 1659) (c0 := 1168)
    (c1 := 1168) (c2 := 1168) (c3 := 1168) rfl (by kernel_rfl)
    (T := T2668) (ip := 0) (by decide) rfl
    (A := .keyBlockT 3) (B := .correction 1 1) (C := none) (Z := .update 1 1 3) (by kernel_rfl)
    (fun _ _ => rfl)
    (ds := [1788, 1789, 1790, 1791]) (by decide) rfl
    (Cd := fun _ _ => True) (after := after_warpMma_87)
    (fun g d own recv vs hs hv => by
      obtain ⟨s, dw, dp, dx⟩ := d
      cases hs
      rw [next_warpMma_87]
      simp only [hv]
      exact (across_pos trivial).symm)
    (M := T2670) (by kernel_rfl)
    (q' := (.rd 40, T2670)) (pts_mem (ip := 0) rfl)
    (fun x l g d vs hl hM => And.intro trivial (And.intro rfl hM))
    IH hl hk

/-- Ordinal 152 (instruction 2670): A operand: k_restored[:, keys 64..79]^T. -/
theorem mstep_152 (F : Followed L mem0 X) (R : ComputeRef P L X) (E : LoopExit P L X)
    {w0 w N : ℕ} (W : Warp L w0) (hw : w < 4) (hN : N % 182 = 152) {xs : ℕ → Inputs}
    (hch : ∀ l < 32, Chain xs (tileCount P L (w0 + l))) (IH : Val (L := L) xs w X w0 N)
    {l k : ℕ} (hl : l < 32) (hk : X.MatrixK (w0 + l, k) N) :
    (∃ d', stateAt (code L) X (w0 + l) (k + 1) = some (some d')) ∧
      ValAt (L := L) xs w X w0 l (k + 1) :=
  load_step F R E W hN (by decide) (j := 40) rfl (cert_code% 2670) rfl rfl rfl
    (T := T2670) (ip := 1) (by decide) rfl
    (ds := [1806, 1807, 1808, 1809]) (by decide) rfl (after := after_matrixLoadMx_40)
    (fun g d row own recv vs hs hv => by
      obtain ⟨s, dw, dp, dx⟩ := d
      cases hs
      rw [next_matrixLoadMx_40]
      simp only [hv])
    (fun _ _ _ => rfl)
    (q' := (.ld 169, T2671)) (pts_mem (ip := 0) rfl)
    (fun _ _ _ _ _ => rfl) (by kernel_rfl) IH hl hk

/-- Ordinal 153 (instruction 2693): store new state[block 2w+0, columns 0..7] of key block 3 and new
state[block 2w+0, columns 8..15] of key block 3 transposed into state_acc. -/
theorem mstep_153 (F : Followed L mem0 X) (R : ComputeRef P L X) (E : LoopExit P L X)
    {w0 w N : ℕ} (W : Warp L w0) (hw : w < 4) (hN : N % 182 = 153) {xs : ℕ → Inputs}
    (hch : ∀ l < 32, Chain xs (tileCount P L (w0 + l))) (IH : Val (L := L) xs w X w0 N)
    {l k : ℕ} (hl : l < 32) (hk : X.MatrixK (w0 + l, k) N) :
    (∃ d', stateAt (code L) X (w0 + l) (k + 1) = some (some d')) ∧
      ValAt (L := L) xs w X w0 l (k + 1) :=
  store_step F R E W hN (by decide) (j := 8) rfl rfl (cert_code% 2693) rfl rfl rfl
    (r0 := 1793) (r1 := 1794) (r2 := 1795) (r3 := 1796) rfl (by kernel_rfl)
    (T := T2693) (ip := 2) (by decide) rfl (by kernel_rfl)
    (fun g d own recv hs => by
      obtain ⟨s, dw, dp, dx⟩ := d
      cases hs
      rw [next_matrixStore_8])
    (pts_mem (ip := 0) rfl) IH hl hk

/-- Ordinal 154 (instruction 2714): store new state[block 2w+1, columns 0..7] of key block 3 and new
state[block 2w+1, columns 8..15] of key block 3 transposed into state_acc. -/
theorem mstep_154 (F : Followed L mem0 X) (R : ComputeRef P L X) (E : LoopExit P L X)
    {w0 w N : ℕ} (W : Warp L w0) (hw : w < 4) (hN : N % 182 = 154) {xs : ℕ → Inputs}
    (hch : ∀ l < 32, Chain xs (tileCount P L (w0 + l))) (IH : Val (L := L) xs w X w0 N)
    {l k : ℕ} (hl : l < 32) (hk : X.MatrixK (w0 + l, k) N) :
    (∃ d', stateAt (code L) X (w0 + l) (k + 1) = some (some d')) ∧
      ValAt (L := L) xs w X w0 l (k + 1) :=
  store_step F R E W hN (by decide) (j := 9) rfl rfl (cert_code% 2714) rfl rfl rfl
    (r0 := 1798) (r1 := 1799) (r2 := 1800) (r3 := 1801) rfl (by kernel_rfl)
    (T := T2714) (ip := 1) (by decide) rfl (by kernel_rfl)
    (fun g d own recv hs => by
      obtain ⟨s, dw, dp, dx⟩ := d
      cases hs
      rw [next_matrixStore_9])
    (pts_mem (ip := 0) rfl) IH hl hk

/-- Ordinal 155 (instruction 2715): acc[block 2w+0, columns 0..7] of key block 4 := 0 +
k_restored[:, keys 64..79]^T @ U[block 2w+0, columns 0..7]. -/
theorem mstep_155 (F : Followed L mem0 X) (R : ComputeRef P L X) (E : LoopExit P L X)
    {w0 w N : ℕ} (W : Warp L w0) (hw : w < 4) (hN : N % 182 = 155) {xs : ℕ → Inputs}
    (hch : ∀ l < 32, Chain xs (tileCount P L (w0 + l))) (IH : Val (L := L) xs w X w0 N)
    {l k : ℕ} (hl : l < 32) (hk : X.MatrixK (w0 + l, k) N) :
    (∃ d', stateAt (code L) X (w0 + l) (k + 1) = some (some d')) ∧
      ValAt (L := L) xs w X w0 l (k + 1) :=
  mma_step F R E W hN (by decide) (jj := 88) rfl rfl (cert_code% 2715) rfl rfl rfl
    (a0 := 1806) (a1 := 1807) (a2 := 1808) (a3 := 1809) (b0 := 1628) (b1 := 1629) (c0 := 1168)
    (c1 := 1168) (c2 := 1168) (c3 := 1168) rfl (by kernel_rfl)
    (T := T2715) (ip := 1) (by decide) rfl
    (A := .keyBlockT 4) (B := .correction 0 0) (C := none) (Z := .update 0 0 4) (by kernel_rfl)
    (fun _ _ => rfl)
    (ds := [1802, 1803, 1804, 1805]) (by decide) rfl
    (Cd := fun _ _ => True) (after := after_warpMma_88)
    (fun g d own recv vs hs hv => by
      obtain ⟨s, dw, dp, dx⟩ := d
      cases hs
      rw [next_warpMma_88]
      simp only [hv]
      exact (across_pos trivial).symm)
    (M := T2716) (by kernel_rfl)
    (q' := (.mma 89, T2716)) (pts_mem (ip := 0) rfl)
    (fun x l g d vs hl hM => And.intro trivial (And.intro rfl hM))
    IH hl hk

/-- Ordinal 156 (instruction 2716): acc[block 2w+0, columns 8..15] of key block 4 := 0 +
k_restored[:, keys 64..79]^T @ U[block 2w+0, columns 8..15]. -/
theorem mstep_156 (F : Followed L mem0 X) (R : ComputeRef P L X) (E : LoopExit P L X)
    {w0 w N : ℕ} (W : Warp L w0) (hw : w < 4) (hN : N % 182 = 156) {xs : ℕ → Inputs}
    (hch : ∀ l < 32, Chain xs (tileCount P L (w0 + l))) (IH : Val (L := L) xs w X w0 N)
    {l k : ℕ} (hl : l < 32) (hk : X.MatrixK (w0 + l, k) N) :
    (∃ d', stateAt (code L) X (w0 + l) (k + 1) = some (some d')) ∧
      ValAt (L := L) xs w X w0 l (k + 1) :=
  mma_step F R E W hN (by decide) (jj := 89) rfl rfl (cert_code% 2716) rfl rfl rfl
    (a0 := 1806) (a1 := 1807) (a2 := 1808) (a3 := 1809) (b0 := 1634) (b1 := 1635) (c0 := 1168)
    (c1 := 1168) (c2 := 1168) (c3 := 1168) rfl (by kernel_rfl)
    (T := T2716) (ip := 0) (by decide) rfl
    (A := .keyBlockT 4) (B := .correction 0 1) (C := none) (Z := .update 0 1 4) (by kernel_rfl)
    (fun _ _ => rfl)
    (ds := [1810, 1811, 1812, 1813]) (by decide) rfl
    (Cd := fun _ _ => True) (after := after_warpMma_89)
    (fun g d own recv vs hs hv => by
      obtain ⟨s, dw, dp, dx⟩ := d
      cases hs
      rw [next_warpMma_89]
      simp only [hv]
      exact (across_pos trivial).symm)
    (M := T2717) (by kernel_rfl)
    (q' := (.mma 90, T2717)) (pts_mem (ip := 0) rfl)
    (fun x l g d vs hl hM => And.intro trivial (And.intro rfl hM))
    IH hl hk

/-- Ordinal 157 (instruction 2717): acc[block 2w+1, columns 0..7] of key block 4 := 0 +
k_restored[:, keys 64..79]^T @ U[block 2w+1, columns 0..7]. -/
theorem mstep_157 (F : Followed L mem0 X) (R : ComputeRef P L X) (E : LoopExit P L X)
    {w0 w N : ℕ} (W : Warp L w0) (hw : w < 4) (hN : N % 182 = 157) {xs : ℕ → Inputs}
    (hch : ∀ l < 32, Chain xs (tileCount P L (w0 + l))) (IH : Val (L := L) xs w X w0 N)
    {l k : ℕ} (hl : l < 32) (hk : X.MatrixK (w0 + l, k) N) :
    (∃ d', stateAt (code L) X (w0 + l) (k + 1) = some (some d')) ∧
      ValAt (L := L) xs w X w0 l (k + 1) :=
  mma_step F R E W hN (by decide) (jj := 90) rfl rfl (cert_code% 2717) rfl rfl rfl
    (a0 := 1806) (a1 := 1807) (a2 := 1808) (a3 := 1809) (b0 := 1652) (b1 := 1653) (c0 := 1168)
    (c1 := 1168) (c2 := 1168) (c3 := 1168) rfl (by kernel_rfl)
    (T := T2717) (ip := 0) (by decide) rfl
    (A := .keyBlockT 4) (B := .correction 1 0) (C := none) (Z := .update 1 0 4) (by kernel_rfl)
    (fun _ _ => rfl)
    (ds := [1814, 1815, 1816, 1817]) (by decide) rfl
    (Cd := fun _ _ => True) (after := after_warpMma_90)
    (fun g d own recv vs hs hv => by
      obtain ⟨s, dw, dp, dx⟩ := d
      cases hs
      rw [next_warpMma_90]
      simp only [hv]
      exact (across_pos trivial).symm)
    (M := T2718) (by kernel_rfl)
    (q' := (.mma 91, T2718)) (pts_mem (ip := 0) rfl)
    (fun x l g d vs hl hM => And.intro trivial (And.intro rfl hM))
    IH hl hk

/-- Ordinal 158 (instruction 2718): acc[block 2w+1, columns 8..15] of key block 4 := 0 +
k_restored[:, keys 64..79]^T @ U[block 2w+1, columns 8..15]. -/
theorem mstep_158 (F : Followed L mem0 X) (R : ComputeRef P L X) (E : LoopExit P L X)
    {w0 w N : ℕ} (W : Warp L w0) (hw : w < 4) (hN : N % 182 = 158) {xs : ℕ → Inputs}
    (hch : ∀ l < 32, Chain xs (tileCount P L (w0 + l))) (IH : Val (L := L) xs w X w0 N)
    {l k : ℕ} (hl : l < 32) (hk : X.MatrixK (w0 + l, k) N) :
    (∃ d', stateAt (code L) X (w0 + l) (k + 1) = some (some d')) ∧
      ValAt (L := L) xs w X w0 l (k + 1) :=
  mma_step F R E W hN (by decide) (jj := 91) rfl rfl (cert_code% 2718) rfl rfl rfl
    (a0 := 1806) (a1 := 1807) (a2 := 1808) (a3 := 1809) (b0 := 1658) (b1 := 1659) (c0 := 1168)
    (c1 := 1168) (c2 := 1168) (c3 := 1168) rfl (by kernel_rfl)
    (T := T2718) (ip := 0) (by decide) rfl
    (A := .keyBlockT 4) (B := .correction 1 1) (C := none) (Z := .update 1 1 4) (by kernel_rfl)
    (fun _ _ => rfl)
    (ds := [1818, 1819, 1820, 1821]) (by decide) rfl
    (Cd := fun _ _ => True) (after := after_warpMma_91)
    (fun g d own recv vs hs hv => by
      obtain ⟨s, dw, dp, dx⟩ := d
      cases hs
      rw [next_warpMma_91]
      simp only [hv]
      exact (across_pos trivial).symm)
    (M := T2720) (by kernel_rfl)
    (q' := (.rd 41, T2720)) (pts_mem (ip := 0) rfl)
    (fun x l g d vs hl hM => And.intro trivial (And.intro rfl hM))
    IH hl hk

/-- Ordinal 159 (instruction 2720): A operand: k_restored[:, keys 80..95]^T. -/
theorem mstep_159 (F : Followed L mem0 X) (R : ComputeRef P L X) (E : LoopExit P L X)
    {w0 w N : ℕ} (W : Warp L w0) (hw : w < 4) (hN : N % 182 = 159) {xs : ℕ → Inputs}
    (hch : ∀ l < 32, Chain xs (tileCount P L (w0 + l))) (IH : Val (L := L) xs w X w0 N)
    {l k : ℕ} (hl : l < 32) (hk : X.MatrixK (w0 + l, k) N) :
    (∃ d', stateAt (code L) X (w0 + l) (k + 1) = some (some d')) ∧
      ValAt (L := L) xs w X w0 l (k + 1) :=
  load_step F R E W hN (by decide) (j := 41) rfl (cert_code% 2720) rfl rfl rfl
    (T := T2720) (ip := 1) (by decide) rfl
    (ds := [1836, 1837, 1838, 1839]) (by decide) rfl (after := after_matrixLoadMx_41)
    (fun g d row own recv vs hs hv => by
      obtain ⟨s, dw, dp, dx⟩ := d
      cases hs
      rw [next_matrixLoadMx_41]
      simp only [hv])
    (fun _ _ _ => rfl)
    (q' := (.ld 171, T2721)) (pts_mem (ip := 0) rfl)
    (fun _ _ _ _ _ => rfl) (by kernel_rfl) IH hl hk

/-- Ordinal 160 (instruction 2743): store new state[block 2w+0, columns 0..7] of key block 4 and new
state[block 2w+0, columns 8..15] of key block 4 transposed into state_acc. -/
theorem mstep_160 (F : Followed L mem0 X) (R : ComputeRef P L X) (E : LoopExit P L X)
    {w0 w N : ℕ} (W : Warp L w0) (hw : w < 4) (hN : N % 182 = 160) {xs : ℕ → Inputs}
    (hch : ∀ l < 32, Chain xs (tileCount P L (w0 + l))) (IH : Val (L := L) xs w X w0 N)
    {l k : ℕ} (hl : l < 32) (hk : X.MatrixK (w0 + l, k) N) :
    (∃ d', stateAt (code L) X (w0 + l) (k + 1) = some (some d')) ∧
      ValAt (L := L) xs w X w0 l (k + 1) :=
  store_step F R E W hN (by decide) (j := 10) rfl rfl (cert_code% 2743) rfl rfl rfl
    (r0 := 1823) (r1 := 1824) (r2 := 1825) (r3 := 1826) rfl (by kernel_rfl)
    (T := T2743) (ip := 2) (by decide) rfl (by kernel_rfl)
    (fun g d own recv hs => by
      obtain ⟨s, dw, dp, dx⟩ := d
      cases hs
      rw [next_matrixStore_10])
    (pts_mem (ip := 0) rfl) IH hl hk

/-- Ordinal 161 (instruction 2764): store new state[block 2w+1, columns 0..7] of key block 4 and new
state[block 2w+1, columns 8..15] of key block 4 transposed into state_acc. -/
theorem mstep_161 (F : Followed L mem0 X) (R : ComputeRef P L X) (E : LoopExit P L X)
    {w0 w N : ℕ} (W : Warp L w0) (hw : w < 4) (hN : N % 182 = 161) {xs : ℕ → Inputs}
    (hch : ∀ l < 32, Chain xs (tileCount P L (w0 + l))) (IH : Val (L := L) xs w X w0 N)
    {l k : ℕ} (hl : l < 32) (hk : X.MatrixK (w0 + l, k) N) :
    (∃ d', stateAt (code L) X (w0 + l) (k + 1) = some (some d')) ∧
      ValAt (L := L) xs w X w0 l (k + 1) :=
  store_step F R E W hN (by decide) (j := 11) rfl rfl (cert_code% 2764) rfl rfl rfl
    (r0 := 1828) (r1 := 1829) (r2 := 1830) (r3 := 1831) rfl (by kernel_rfl)
    (T := T2764) (ip := 1) (by decide) rfl (by kernel_rfl)
    (fun g d own recv hs => by
      obtain ⟨s, dw, dp, dx⟩ := d
      cases hs
      rw [next_matrixStore_11])
    (pts_mem (ip := 0) rfl) IH hl hk

/-- Ordinal 162 (instruction 2765): acc[block 2w+0, columns 0..7] of key block 5 := 0 +
k_restored[:, keys 80..95]^T @ U[block 2w+0, columns 0..7]. -/
theorem mstep_162 (F : Followed L mem0 X) (R : ComputeRef P L X) (E : LoopExit P L X)
    {w0 w N : ℕ} (W : Warp L w0) (hw : w < 4) (hN : N % 182 = 162) {xs : ℕ → Inputs}
    (hch : ∀ l < 32, Chain xs (tileCount P L (w0 + l))) (IH : Val (L := L) xs w X w0 N)
    {l k : ℕ} (hl : l < 32) (hk : X.MatrixK (w0 + l, k) N) :
    (∃ d', stateAt (code L) X (w0 + l) (k + 1) = some (some d')) ∧
      ValAt (L := L) xs w X w0 l (k + 1) :=
  mma_step F R E W hN (by decide) (jj := 92) rfl rfl (cert_code% 2765) rfl rfl rfl
    (a0 := 1836) (a1 := 1837) (a2 := 1838) (a3 := 1839) (b0 := 1628) (b1 := 1629) (c0 := 1168)
    (c1 := 1168) (c2 := 1168) (c3 := 1168) rfl (by kernel_rfl)
    (T := T2765) (ip := 1) (by decide) rfl
    (A := .keyBlockT 5) (B := .correction 0 0) (C := none) (Z := .update 0 0 5) (by kernel_rfl)
    (fun _ _ => rfl)
    (ds := [1832, 1833, 1834, 1835]) (by decide) rfl
    (Cd := fun _ _ => True) (after := after_warpMma_92)
    (fun g d own recv vs hs hv => by
      obtain ⟨s, dw, dp, dx⟩ := d
      cases hs
      rw [next_warpMma_92]
      simp only [hv]
      exact (across_pos trivial).symm)
    (M := T2766) (by kernel_rfl)
    (q' := (.mma 93, T2766)) (pts_mem (ip := 0) rfl)
    (fun x l g d vs hl hM => And.intro trivial (And.intro rfl hM))
    IH hl hk

/-- Ordinal 163 (instruction 2766): acc[block 2w+0, columns 8..15] of key block 5 := 0 +
k_restored[:, keys 80..95]^T @ U[block 2w+0, columns 8..15]. -/
theorem mstep_163 (F : Followed L mem0 X) (R : ComputeRef P L X) (E : LoopExit P L X)
    {w0 w N : ℕ} (W : Warp L w0) (hw : w < 4) (hN : N % 182 = 163) {xs : ℕ → Inputs}
    (hch : ∀ l < 32, Chain xs (tileCount P L (w0 + l))) (IH : Val (L := L) xs w X w0 N)
    {l k : ℕ} (hl : l < 32) (hk : X.MatrixK (w0 + l, k) N) :
    (∃ d', stateAt (code L) X (w0 + l) (k + 1) = some (some d')) ∧
      ValAt (L := L) xs w X w0 l (k + 1) :=
  mma_step F R E W hN (by decide) (jj := 93) rfl rfl (cert_code% 2766) rfl rfl rfl
    (a0 := 1836) (a1 := 1837) (a2 := 1838) (a3 := 1839) (b0 := 1634) (b1 := 1635) (c0 := 1168)
    (c1 := 1168) (c2 := 1168) (c3 := 1168) rfl (by kernel_rfl)
    (T := T2766) (ip := 0) (by decide) rfl
    (A := .keyBlockT 5) (B := .correction 0 1) (C := none) (Z := .update 0 1 5) (by kernel_rfl)
    (fun _ _ => rfl)
    (ds := [1840, 1841, 1842, 1843]) (by decide) rfl
    (Cd := fun _ _ => True) (after := after_warpMma_93)
    (fun g d own recv vs hs hv => by
      obtain ⟨s, dw, dp, dx⟩ := d
      cases hs
      rw [next_warpMma_93]
      simp only [hv]
      exact (across_pos trivial).symm)
    (M := T2767) (by kernel_rfl)
    (q' := (.mma 94, T2767)) (pts_mem (ip := 0) rfl)
    (fun x l g d vs hl hM => And.intro trivial (And.intro rfl hM))
    IH hl hk

/-- Ordinal 164 (instruction 2767): acc[block 2w+1, columns 0..7] of key block 5 := 0 +
k_restored[:, keys 80..95]^T @ U[block 2w+1, columns 0..7]. -/
theorem mstep_164 (F : Followed L mem0 X) (R : ComputeRef P L X) (E : LoopExit P L X)
    {w0 w N : ℕ} (W : Warp L w0) (hw : w < 4) (hN : N % 182 = 164) {xs : ℕ → Inputs}
    (hch : ∀ l < 32, Chain xs (tileCount P L (w0 + l))) (IH : Val (L := L) xs w X w0 N)
    {l k : ℕ} (hl : l < 32) (hk : X.MatrixK (w0 + l, k) N) :
    (∃ d', stateAt (code L) X (w0 + l) (k + 1) = some (some d')) ∧
      ValAt (L := L) xs w X w0 l (k + 1) :=
  mma_step F R E W hN (by decide) (jj := 94) rfl rfl (cert_code% 2767) rfl rfl rfl
    (a0 := 1836) (a1 := 1837) (a2 := 1838) (a3 := 1839) (b0 := 1652) (b1 := 1653) (c0 := 1168)
    (c1 := 1168) (c2 := 1168) (c3 := 1168) rfl (by kernel_rfl)
    (T := T2767) (ip := 0) (by decide) rfl
    (A := .keyBlockT 5) (B := .correction 1 0) (C := none) (Z := .update 1 0 5) (by kernel_rfl)
    (fun _ _ => rfl)
    (ds := [1844, 1845, 1846, 1847]) (by decide) rfl
    (Cd := fun _ _ => True) (after := after_warpMma_94)
    (fun g d own recv vs hs hv => by
      obtain ⟨s, dw, dp, dx⟩ := d
      cases hs
      rw [next_warpMma_94]
      simp only [hv]
      exact (across_pos trivial).symm)
    (M := T2768) (by kernel_rfl)
    (q' := (.mma 95, T2768)) (pts_mem (ip := 0) rfl)
    (fun x l g d vs hl hM => And.intro trivial (And.intro rfl hM))
    IH hl hk

/-- Ordinal 165 (instruction 2768): acc[block 2w+1, columns 8..15] of key block 5 := 0 +
k_restored[:, keys 80..95]^T @ U[block 2w+1, columns 8..15]. -/
theorem mstep_165 (F : Followed L mem0 X) (R : ComputeRef P L X) (E : LoopExit P L X)
    {w0 w N : ℕ} (W : Warp L w0) (hw : w < 4) (hN : N % 182 = 165) {xs : ℕ → Inputs}
    (hch : ∀ l < 32, Chain xs (tileCount P L (w0 + l))) (IH : Val (L := L) xs w X w0 N)
    {l k : ℕ} (hl : l < 32) (hk : X.MatrixK (w0 + l, k) N) :
    (∃ d', stateAt (code L) X (w0 + l) (k + 1) = some (some d')) ∧
      ValAt (L := L) xs w X w0 l (k + 1) :=
  mma_step F R E W hN (by decide) (jj := 95) rfl rfl (cert_code% 2768) rfl rfl rfl
    (a0 := 1836) (a1 := 1837) (a2 := 1838) (a3 := 1839) (b0 := 1658) (b1 := 1659) (c0 := 1168)
    (c1 := 1168) (c2 := 1168) (c3 := 1168) rfl (by kernel_rfl)
    (T := T2768) (ip := 0) (by decide) rfl
    (A := .keyBlockT 5) (B := .correction 1 1) (C := none) (Z := .update 1 1 5) (by kernel_rfl)
    (fun _ _ => rfl)
    (ds := [1848, 1849, 1850, 1851]) (by decide) rfl
    (Cd := fun _ _ => True) (after := after_warpMma_95)
    (fun g d own recv vs hs hv => by
      obtain ⟨s, dw, dp, dx⟩ := d
      cases hs
      rw [next_warpMma_95]
      simp only [hv]
      exact (across_pos trivial).symm)
    (M := T2770) (by kernel_rfl)
    (q' := (.rd 42, T2770)) (pts_mem (ip := 0) rfl)
    (fun x l g d vs hl hM => And.intro trivial (And.intro rfl hM))
    IH hl hk

/-- Ordinal 166 (instruction 2770): A operand: k_restored[:, keys 96..111]^T. -/
theorem mstep_166 (F : Followed L mem0 X) (R : ComputeRef P L X) (E : LoopExit P L X)
    {w0 w N : ℕ} (W : Warp L w0) (hw : w < 4) (hN : N % 182 = 166) {xs : ℕ → Inputs}
    (hch : ∀ l < 32, Chain xs (tileCount P L (w0 + l))) (IH : Val (L := L) xs w X w0 N)
    {l k : ℕ} (hl : l < 32) (hk : X.MatrixK (w0 + l, k) N) :
    (∃ d', stateAt (code L) X (w0 + l) (k + 1) = some (some d')) ∧
      ValAt (L := L) xs w X w0 l (k + 1) :=
  load_step F R E W hN (by decide) (j := 42) rfl (cert_code% 2770) rfl rfl rfl
    (T := T2770) (ip := 1) (by decide) rfl
    (ds := [1866, 1867, 1868, 1869]) (by decide) rfl (after := after_matrixLoadMx_42)
    (fun g d row own recv vs hs hv => by
      obtain ⟨s, dw, dp, dx⟩ := d
      cases hs
      rw [next_matrixLoadMx_42]
      simp only [hv])
    (fun _ _ _ => rfl)
    (q' := (.ld 173, T2771)) (pts_mem (ip := 0) rfl)
    (fun _ _ _ _ _ => rfl) (by kernel_rfl) IH hl hk

/-- Ordinal 167 (instruction 2793): store new state[block 2w+0, columns 0..7] of key block 5 and new
state[block 2w+0, columns 8..15] of key block 5 transposed into state_acc. -/
theorem mstep_167 (F : Followed L mem0 X) (R : ComputeRef P L X) (E : LoopExit P L X)
    {w0 w N : ℕ} (W : Warp L w0) (hw : w < 4) (hN : N % 182 = 167) {xs : ℕ → Inputs}
    (hch : ∀ l < 32, Chain xs (tileCount P L (w0 + l))) (IH : Val (L := L) xs w X w0 N)
    {l k : ℕ} (hl : l < 32) (hk : X.MatrixK (w0 + l, k) N) :
    (∃ d', stateAt (code L) X (w0 + l) (k + 1) = some (some d')) ∧
      ValAt (L := L) xs w X w0 l (k + 1) :=
  store_step F R E W hN (by decide) (j := 12) rfl rfl (cert_code% 2793) rfl rfl rfl
    (r0 := 1853) (r1 := 1854) (r2 := 1855) (r3 := 1856) rfl (by kernel_rfl)
    (T := T2793) (ip := 2) (by decide) rfl (by kernel_rfl)
    (fun g d own recv hs => by
      obtain ⟨s, dw, dp, dx⟩ := d
      cases hs
      rw [next_matrixStore_12])
    (pts_mem (ip := 0) rfl) IH hl hk

/-- Ordinal 168 (instruction 2814): store new state[block 2w+1, columns 0..7] of key block 5 and new
state[block 2w+1, columns 8..15] of key block 5 transposed into state_acc. -/
theorem mstep_168 (F : Followed L mem0 X) (R : ComputeRef P L X) (E : LoopExit P L X)
    {w0 w N : ℕ} (W : Warp L w0) (hw : w < 4) (hN : N % 182 = 168) {xs : ℕ → Inputs}
    (hch : ∀ l < 32, Chain xs (tileCount P L (w0 + l))) (IH : Val (L := L) xs w X w0 N)
    {l k : ℕ} (hl : l < 32) (hk : X.MatrixK (w0 + l, k) N) :
    (∃ d', stateAt (code L) X (w0 + l) (k + 1) = some (some d')) ∧
      ValAt (L := L) xs w X w0 l (k + 1) :=
  store_step F R E W hN (by decide) (j := 13) rfl rfl (cert_code% 2814) rfl rfl rfl
    (r0 := 1858) (r1 := 1859) (r2 := 1860) (r3 := 1861) rfl (by kernel_rfl)
    (T := T2814) (ip := 1) (by decide) rfl (by kernel_rfl)
    (fun g d own recv hs => by
      obtain ⟨s, dw, dp, dx⟩ := d
      cases hs
      rw [next_matrixStore_13])
    (pts_mem (ip := 0) rfl) IH hl hk

/-- Ordinal 169 (instruction 2815): acc[block 2w+0, columns 0..7] of key block 6 := 0 +
k_restored[:, keys 96..111]^T @ U[block 2w+0, columns 0..7]. -/
theorem mstep_169 (F : Followed L mem0 X) (R : ComputeRef P L X) (E : LoopExit P L X)
    {w0 w N : ℕ} (W : Warp L w0) (hw : w < 4) (hN : N % 182 = 169) {xs : ℕ → Inputs}
    (hch : ∀ l < 32, Chain xs (tileCount P L (w0 + l))) (IH : Val (L := L) xs w X w0 N)
    {l k : ℕ} (hl : l < 32) (hk : X.MatrixK (w0 + l, k) N) :
    (∃ d', stateAt (code L) X (w0 + l) (k + 1) = some (some d')) ∧
      ValAt (L := L) xs w X w0 l (k + 1) :=
  mma_step F R E W hN (by decide) (jj := 96) rfl rfl (cert_code% 2815) rfl rfl rfl
    (a0 := 1866) (a1 := 1867) (a2 := 1868) (a3 := 1869) (b0 := 1628) (b1 := 1629) (c0 := 1168)
    (c1 := 1168) (c2 := 1168) (c3 := 1168) rfl (by kernel_rfl)
    (T := T2815) (ip := 1) (by decide) rfl
    (A := .keyBlockT 6) (B := .correction 0 0) (C := none) (Z := .update 0 0 6) (by kernel_rfl)
    (fun _ _ => rfl)
    (ds := [1862, 1863, 1864, 1865]) (by decide) rfl
    (Cd := fun _ _ => True) (after := after_warpMma_96)
    (fun g d own recv vs hs hv => by
      obtain ⟨s, dw, dp, dx⟩ := d
      cases hs
      rw [next_warpMma_96]
      simp only [hv]
      exact (across_pos trivial).symm)
    (M := T2816) (by kernel_rfl)
    (q' := (.mma 97, T2816)) (pts_mem (ip := 0) rfl)
    (fun x l g d vs hl hM => And.intro trivial (And.intro rfl hM))
    IH hl hk

/-- Ordinal 170 (instruction 2816): acc[block 2w+0, columns 8..15] of key block 6 := 0 +
k_restored[:, keys 96..111]^T @ U[block 2w+0, columns 8..15]. -/
theorem mstep_170 (F : Followed L mem0 X) (R : ComputeRef P L X) (E : LoopExit P L X)
    {w0 w N : ℕ} (W : Warp L w0) (hw : w < 4) (hN : N % 182 = 170) {xs : ℕ → Inputs}
    (hch : ∀ l < 32, Chain xs (tileCount P L (w0 + l))) (IH : Val (L := L) xs w X w0 N)
    {l k : ℕ} (hl : l < 32) (hk : X.MatrixK (w0 + l, k) N) :
    (∃ d', stateAt (code L) X (w0 + l) (k + 1) = some (some d')) ∧
      ValAt (L := L) xs w X w0 l (k + 1) :=
  mma_step F R E W hN (by decide) (jj := 97) rfl rfl (cert_code% 2816) rfl rfl rfl
    (a0 := 1866) (a1 := 1867) (a2 := 1868) (a3 := 1869) (b0 := 1634) (b1 := 1635) (c0 := 1168)
    (c1 := 1168) (c2 := 1168) (c3 := 1168) rfl (by kernel_rfl)
    (T := T2816) (ip := 0) (by decide) rfl
    (A := .keyBlockT 6) (B := .correction 0 1) (C := none) (Z := .update 0 1 6) (by kernel_rfl)
    (fun _ _ => rfl)
    (ds := [1870, 1871, 1872, 1873]) (by decide) rfl
    (Cd := fun _ _ => True) (after := after_warpMma_97)
    (fun g d own recv vs hs hv => by
      obtain ⟨s, dw, dp, dx⟩ := d
      cases hs
      rw [next_warpMma_97]
      simp only [hv]
      exact (across_pos trivial).symm)
    (M := T2817) (by kernel_rfl)
    (q' := (.mma 98, T2817)) (pts_mem (ip := 0) rfl)
    (fun x l g d vs hl hM => And.intro trivial (And.intro rfl hM))
    IH hl hk

/-- Ordinal 171 (instruction 2817): acc[block 2w+1, columns 0..7] of key block 6 := 0 +
k_restored[:, keys 96..111]^T @ U[block 2w+1, columns 0..7]. -/
theorem mstep_171 (F : Followed L mem0 X) (R : ComputeRef P L X) (E : LoopExit P L X)
    {w0 w N : ℕ} (W : Warp L w0) (hw : w < 4) (hN : N % 182 = 171) {xs : ℕ → Inputs}
    (hch : ∀ l < 32, Chain xs (tileCount P L (w0 + l))) (IH : Val (L := L) xs w X w0 N)
    {l k : ℕ} (hl : l < 32) (hk : X.MatrixK (w0 + l, k) N) :
    (∃ d', stateAt (code L) X (w0 + l) (k + 1) = some (some d')) ∧
      ValAt (L := L) xs w X w0 l (k + 1) :=
  mma_step F R E W hN (by decide) (jj := 98) rfl rfl (cert_code% 2817) rfl rfl rfl
    (a0 := 1866) (a1 := 1867) (a2 := 1868) (a3 := 1869) (b0 := 1652) (b1 := 1653) (c0 := 1168)
    (c1 := 1168) (c2 := 1168) (c3 := 1168) rfl (by kernel_rfl)
    (T := T2817) (ip := 0) (by decide) rfl
    (A := .keyBlockT 6) (B := .correction 1 0) (C := none) (Z := .update 1 0 6) (by kernel_rfl)
    (fun _ _ => rfl)
    (ds := [1874, 1875, 1876, 1877]) (by decide) rfl
    (Cd := fun _ _ => True) (after := after_warpMma_98)
    (fun g d own recv vs hs hv => by
      obtain ⟨s, dw, dp, dx⟩ := d
      cases hs
      rw [next_warpMma_98]
      simp only [hv]
      exact (across_pos trivial).symm)
    (M := T2818) (by kernel_rfl)
    (q' := (.mma 99, T2818)) (pts_mem (ip := 0) rfl)
    (fun x l g d vs hl hM => And.intro trivial (And.intro rfl hM))
    IH hl hk

/-- Ordinal 172 (instruction 2818): acc[block 2w+1, columns 8..15] of key block 6 := 0 +
k_restored[:, keys 96..111]^T @ U[block 2w+1, columns 8..15]. -/
theorem mstep_172 (F : Followed L mem0 X) (R : ComputeRef P L X) (E : LoopExit P L X)
    {w0 w N : ℕ} (W : Warp L w0) (hw : w < 4) (hN : N % 182 = 172) {xs : ℕ → Inputs}
    (hch : ∀ l < 32, Chain xs (tileCount P L (w0 + l))) (IH : Val (L := L) xs w X w0 N)
    {l k : ℕ} (hl : l < 32) (hk : X.MatrixK (w0 + l, k) N) :
    (∃ d', stateAt (code L) X (w0 + l) (k + 1) = some (some d')) ∧
      ValAt (L := L) xs w X w0 l (k + 1) :=
  mma_step F R E W hN (by decide) (jj := 99) rfl rfl (cert_code% 2818) rfl rfl rfl
    (a0 := 1866) (a1 := 1867) (a2 := 1868) (a3 := 1869) (b0 := 1658) (b1 := 1659) (c0 := 1168)
    (c1 := 1168) (c2 := 1168) (c3 := 1168) rfl (by kernel_rfl)
    (T := T2818) (ip := 0) (by decide) rfl
    (A := .keyBlockT 6) (B := .correction 1 1) (C := none) (Z := .update 1 1 6) (by kernel_rfl)
    (fun _ _ => rfl)
    (ds := [1878, 1879, 1880, 1881]) (by decide) rfl
    (Cd := fun _ _ => True) (after := after_warpMma_99)
    (fun g d own recv vs hs hv => by
      obtain ⟨s, dw, dp, dx⟩ := d
      cases hs
      rw [next_warpMma_99]
      simp only [hv]
      exact (across_pos trivial).symm)
    (M := T2820) (by kernel_rfl)
    (q' := (.rd 43, T2820)) (pts_mem (ip := 0) rfl)
    (fun x l g d vs hl hM => And.intro trivial (And.intro rfl hM))
    IH hl hk

/-- Ordinal 173 (instruction 2820): A operand: k_restored[:, keys 112..127]^T. -/
theorem mstep_173 (F : Followed L mem0 X) (R : ComputeRef P L X) (E : LoopExit P L X)
    {w0 w N : ℕ} (W : Warp L w0) (hw : w < 4) (hN : N % 182 = 173) {xs : ℕ → Inputs}
    (hch : ∀ l < 32, Chain xs (tileCount P L (w0 + l))) (IH : Val (L := L) xs w X w0 N)
    {l k : ℕ} (hl : l < 32) (hk : X.MatrixK (w0 + l, k) N) :
    (∃ d', stateAt (code L) X (w0 + l) (k + 1) = some (some d')) ∧
      ValAt (L := L) xs w X w0 l (k + 1) :=
  load_step F R E W hN (by decide) (j := 43) rfl (cert_code% 2820) rfl rfl rfl
    (T := T2820) (ip := 1) (by decide) rfl
    (ds := [1896, 1897, 1898, 1899]) (by decide) rfl (after := after_matrixLoadMx_43)
    (fun g d row own recv vs hs hv => by
      obtain ⟨s, dw, dp, dx⟩ := d
      cases hs
      rw [next_matrixLoadMx_43]
      simp only [hv])
    (fun _ _ _ => rfl)
    (q' := (.ld 175, T2821)) (pts_mem (ip := 0) rfl)
    (fun _ _ _ _ _ => rfl) (by kernel_rfl) IH hl hk

/-- Ordinal 174 (instruction 2843): store new state[block 2w+0, columns 0..7] of key block 6 and new
state[block 2w+0, columns 8..15] of key block 6 transposed into state_acc. -/
theorem mstep_174 (F : Followed L mem0 X) (R : ComputeRef P L X) (E : LoopExit P L X)
    {w0 w N : ℕ} (W : Warp L w0) (hw : w < 4) (hN : N % 182 = 174) {xs : ℕ → Inputs}
    (hch : ∀ l < 32, Chain xs (tileCount P L (w0 + l))) (IH : Val (L := L) xs w X w0 N)
    {l k : ℕ} (hl : l < 32) (hk : X.MatrixK (w0 + l, k) N) :
    (∃ d', stateAt (code L) X (w0 + l) (k + 1) = some (some d')) ∧
      ValAt (L := L) xs w X w0 l (k + 1) :=
  store_step F R E W hN (by decide) (j := 14) rfl rfl (cert_code% 2843) rfl rfl rfl
    (r0 := 1883) (r1 := 1884) (r2 := 1885) (r3 := 1886) rfl (by kernel_rfl)
    (T := T2843) (ip := 2) (by decide) rfl (by kernel_rfl)
    (fun g d own recv hs => by
      obtain ⟨s, dw, dp, dx⟩ := d
      cases hs
      rw [next_matrixStore_14])
    (pts_mem (ip := 0) rfl) IH hl hk

/-- Ordinal 175 (instruction 2864): store new state[block 2w+1, columns 0..7] of key block 6 and new
state[block 2w+1, columns 8..15] of key block 6 transposed into state_acc. -/
theorem mstep_175 (F : Followed L mem0 X) (R : ComputeRef P L X) (E : LoopExit P L X)
    {w0 w N : ℕ} (W : Warp L w0) (hw : w < 4) (hN : N % 182 = 175) {xs : ℕ → Inputs}
    (hch : ∀ l < 32, Chain xs (tileCount P L (w0 + l))) (IH : Val (L := L) xs w X w0 N)
    {l k : ℕ} (hl : l < 32) (hk : X.MatrixK (w0 + l, k) N) :
    (∃ d', stateAt (code L) X (w0 + l) (k + 1) = some (some d')) ∧
      ValAt (L := L) xs w X w0 l (k + 1) :=
  store_step F R E W hN (by decide) (j := 15) rfl rfl (cert_code% 2864) rfl rfl rfl
    (r0 := 1888) (r1 := 1889) (r2 := 1890) (r3 := 1891) rfl (by kernel_rfl)
    (T := T2864) (ip := 1) (by decide) rfl (by kernel_rfl)
    (fun g d own recv hs => by
      obtain ⟨s, dw, dp, dx⟩ := d
      cases hs
      rw [next_matrixStore_15])
    (pts_mem (ip := 0) rfl) IH hl hk

/-- Ordinal 176 (instruction 2865): acc[block 2w+0, columns 0..7] of key block 7 := 0 +
k_restored[:, keys 112..127]^T @ U[block 2w+0, columns 0..7]. -/
theorem mstep_176 (F : Followed L mem0 X) (R : ComputeRef P L X) (E : LoopExit P L X)
    {w0 w N : ℕ} (W : Warp L w0) (hw : w < 4) (hN : N % 182 = 176) {xs : ℕ → Inputs}
    (hch : ∀ l < 32, Chain xs (tileCount P L (w0 + l))) (IH : Val (L := L) xs w X w0 N)
    {l k : ℕ} (hl : l < 32) (hk : X.MatrixK (w0 + l, k) N) :
    (∃ d', stateAt (code L) X (w0 + l) (k + 1) = some (some d')) ∧
      ValAt (L := L) xs w X w0 l (k + 1) :=
  mma_step F R E W hN (by decide) (jj := 100) rfl rfl (cert_code% 2865) rfl rfl rfl
    (a0 := 1896) (a1 := 1897) (a2 := 1898) (a3 := 1899) (b0 := 1628) (b1 := 1629) (c0 := 1168)
    (c1 := 1168) (c2 := 1168) (c3 := 1168) rfl (by kernel_rfl)
    (T := T2865) (ip := 1) (by decide) rfl
    (A := .keyBlockT 7) (B := .correction 0 0) (C := none) (Z := .update 0 0 7) (by kernel_rfl)
    (fun _ _ => rfl)
    (ds := [1892, 1893, 1894, 1895]) (by decide) rfl
    (Cd := fun _ _ => True) (after := after_warpMma_100)
    (fun g d own recv vs hs hv => by
      obtain ⟨s, dw, dp, dx⟩ := d
      cases hs
      rw [next_warpMma_100]
      simp only [hv]
      exact (across_pos trivial).symm)
    (M := T2866) (by kernel_rfl)
    (q' := (.mma 101, T2866)) (pts_mem (ip := 0) rfl)
    (fun x l g d vs hl hM => And.intro trivial (And.intro rfl hM))
    IH hl hk

/-- Ordinal 177 (instruction 2866): acc[block 2w+0, columns 8..15] of key block 7 := 0 +
k_restored[:, keys 112..127]^T @ U[block 2w+0, columns 8..15]. -/
theorem mstep_177 (F : Followed L mem0 X) (R : ComputeRef P L X) (E : LoopExit P L X)
    {w0 w N : ℕ} (W : Warp L w0) (hw : w < 4) (hN : N % 182 = 177) {xs : ℕ → Inputs}
    (hch : ∀ l < 32, Chain xs (tileCount P L (w0 + l))) (IH : Val (L := L) xs w X w0 N)
    {l k : ℕ} (hl : l < 32) (hk : X.MatrixK (w0 + l, k) N) :
    (∃ d', stateAt (code L) X (w0 + l) (k + 1) = some (some d')) ∧
      ValAt (L := L) xs w X w0 l (k + 1) :=
  mma_step F R E W hN (by decide) (jj := 101) rfl rfl (cert_code% 2866) rfl rfl rfl
    (a0 := 1896) (a1 := 1897) (a2 := 1898) (a3 := 1899) (b0 := 1634) (b1 := 1635) (c0 := 1168)
    (c1 := 1168) (c2 := 1168) (c3 := 1168) rfl (by kernel_rfl)
    (T := T2866) (ip := 0) (by decide) rfl
    (A := .keyBlockT 7) (B := .correction 0 1) (C := none) (Z := .update 0 1 7) (by kernel_rfl)
    (fun _ _ => rfl)
    (ds := [1900, 1901, 1902, 1903]) (by decide) rfl
    (Cd := fun _ _ => True) (after := after_warpMma_101)
    (fun g d own recv vs hs hv => by
      obtain ⟨s, dw, dp, dx⟩ := d
      cases hs
      rw [next_warpMma_101]
      simp only [hv]
      exact (across_pos trivial).symm)
    (M := T2867) (by kernel_rfl)
    (q' := (.mma 102, T2867)) (pts_mem (ip := 0) rfl)
    (fun x l g d vs hl hM => And.intro trivial (And.intro rfl hM))
    IH hl hk

/-- Ordinal 178 (instruction 2867): acc[block 2w+1, columns 0..7] of key block 7 := 0 +
k_restored[:, keys 112..127]^T @ U[block 2w+1, columns 0..7]. -/
theorem mstep_178 (F : Followed L mem0 X) (R : ComputeRef P L X) (E : LoopExit P L X)
    {w0 w N : ℕ} (W : Warp L w0) (hw : w < 4) (hN : N % 182 = 178) {xs : ℕ → Inputs}
    (hch : ∀ l < 32, Chain xs (tileCount P L (w0 + l))) (IH : Val (L := L) xs w X w0 N)
    {l k : ℕ} (hl : l < 32) (hk : X.MatrixK (w0 + l, k) N) :
    (∃ d', stateAt (code L) X (w0 + l) (k + 1) = some (some d')) ∧
      ValAt (L := L) xs w X w0 l (k + 1) :=
  mma_step F R E W hN (by decide) (jj := 102) rfl rfl (cert_code% 2867) rfl rfl rfl
    (a0 := 1896) (a1 := 1897) (a2 := 1898) (a3 := 1899) (b0 := 1652) (b1 := 1653) (c0 := 1168)
    (c1 := 1168) (c2 := 1168) (c3 := 1168) rfl (by kernel_rfl)
    (T := T2867) (ip := 0) (by decide) rfl
    (A := .keyBlockT 7) (B := .correction 1 0) (C := none) (Z := .update 1 0 7) (by kernel_rfl)
    (fun _ _ => rfl)
    (ds := [1904, 1905, 1906, 1907]) (by decide) rfl
    (Cd := fun _ _ => True) (after := after_warpMma_102)
    (fun g d own recv vs hs hv => by
      obtain ⟨s, dw, dp, dx⟩ := d
      cases hs
      rw [next_warpMma_102]
      simp only [hv]
      exact (across_pos trivial).symm)
    (M := T2868) (by kernel_rfl)
    (q' := (.mma 103, T2868)) (pts_mem (ip := 0) rfl)
    (fun x l g d vs hl hM => And.intro trivial (And.intro rfl hM))
    IH hl hk

/-- Ordinal 179 (instruction 2868): acc[block 2w+1, columns 8..15] of key block 7 := 0 +
k_restored[:, keys 112..127]^T @ U[block 2w+1, columns 8..15]. -/
theorem mstep_179 (F : Followed L mem0 X) (R : ComputeRef P L X) (E : LoopExit P L X)
    {w0 w N : ℕ} (W : Warp L w0) (hw : w < 4) (hN : N % 182 = 179) {xs : ℕ → Inputs}
    (hch : ∀ l < 32, Chain xs (tileCount P L (w0 + l))) (IH : Val (L := L) xs w X w0 N)
    {l k : ℕ} (hl : l < 32) (hk : X.MatrixK (w0 + l, k) N) :
    (∃ d', stateAt (code L) X (w0 + l) (k + 1) = some (some d')) ∧
      ValAt (L := L) xs w X w0 l (k + 1) :=
  mma_step F R E W hN (by decide) (jj := 103) rfl rfl (cert_code% 2868) rfl rfl rfl
    (a0 := 1896) (a1 := 1897) (a2 := 1898) (a3 := 1899) (b0 := 1658) (b1 := 1659) (c0 := 1168)
    (c1 := 1168) (c2 := 1168) (c3 := 1168) rfl (by kernel_rfl)
    (T := T2868) (ip := 0) (by decide) rfl
    (A := .keyBlockT 7) (B := .correction 1 1) (C := none) (Z := .update 1 1 7) (by kernel_rfl)
    (fun _ _ => rfl)
    (ds := [1908, 1909, 1910, 1911]) (by decide) rfl
    (Cd := fun d vs => Run.r2869_cond (valueOf
      ⟨d.site, d.w, d.p, valueEx d.x ([1908, 1909, 1910, 1911].zip vs)⟩))
    (after := after_warpMma_103)
    (fun g d own recv vs hs hv => by
      obtain ⟨s, dw, dp, dx⟩ := d
      cases hs
      rw [next_warpMma_103]
      simp only [hv])
    (M := M2869) (by kernel_rfl)
    (q' := (.st 16, T2889)) (pts_mem (ip := 0) rfl)
    (fun x l g d vs hl hM => by
      obtain ⟨hc, ho⟩ := r2869_spec hl
        (Table.holds_valueOf
          (d := ⟨d.site, d.w, d.p, valueEx d.x ([1908, 1909, 1910, 1911].zip vs)⟩)
          hM (by kernel_rfl))
      exact And.intro hc (And.intro rfl
        (Table.run_step hM ho
          (ks := [1912, 1913, 1914, 1915, 2230, 2231, 2232, 2233, 2234, 2235, 2236, 2237]) rfl
          (by kernel_rfl) (by kernel_rfl))))
    IH hl hk

/-- Ordinal 180 (instruction 2889): store new state[block 2w+0, columns 0..7] of key block 7 and new
state[block 2w+0, columns 8..15] of key block 7 transposed into state_acc. -/
theorem mstep_180 (F : Followed L mem0 X) (R : ComputeRef P L X) (E : LoopExit P L X)
    {w0 w N : ℕ} (W : Warp L w0) (hw : w < 4) (hN : N % 182 = 180) {xs : ℕ → Inputs}
    (hch : ∀ l < 32, Chain xs (tileCount P L (w0 + l))) (IH : Val (L := L) xs w X w0 N)
    {l k : ℕ} (hl : l < 32) (hk : X.MatrixK (w0 + l, k) N) :
    (∃ d', stateAt (code L) X (w0 + l) (k + 1) = some (some d')) ∧
      ValAt (L := L) xs w X w0 l (k + 1) :=
  store_step F R E W hN (by decide) (j := 16) rfl rfl (cert_code% 2889) rfl rfl rfl
    (r0 := 1912) (r1 := 1913) (r2 := 1914) (r3 := 1915) rfl (by kernel_rfl)
    (T := T2889) (ip := 0) (by decide) rfl (by kernel_rfl)
    (fun g d own recv hs => by
      obtain ⟨s, dw, dp, dx⟩ := d
      cases hs
      rw [next_matrixStore_16])
    (pts_mem (ip := 0) rfl) IH hl hk

/-- Ordinal 181 (instruction 2910): store new state[block 2w+1, columns 0..7] of key block 7 and new
state[block 2w+1, columns 8..15] of key block 7 transposed into state_acc. -/
theorem mstep_181 (F : Followed L mem0 X) (R : ComputeRef P L X) (E : LoopExit P L X)
    {w0 w N : ℕ} (W : Warp L w0) (hw : w < 4) (hN : N % 182 = 181) {xs : ℕ → Inputs}
    (hch : ∀ l < 32, Chain xs (tileCount P L (w0 + l))) (IH : Val (L := L) xs w X w0 N)
    {l k : ℕ} (hl : l < 32) (hk : X.MatrixK (w0 + l, k) N) :
    (∃ d', stateAt (code L) X (w0 + l) (k + 1) = some (some d')) ∧
      ValAt (L := L) xs w X w0 l (k + 1) :=
  store_last F R E W hN rfl rfl (cert_code% 2910) rfl rfl rfl
    (r0 := 1917) (r1 := 1918) (r2 := 1919) (r3 := 1920) rfl (by kernel_rfl)
    (T := T2910) (ip := 1) (by decide) rfl (by kernel_rfl)
    (fun g d own recv hs => by
      obtain ⟨s, dw, dp, dx⟩ := d
      cases hs
      rw [next_matrixStore_17])
    (by kernel_rfl) hw hch IH hl hk

/-- The points of a lane that has made 0 matrix events of its tile. -/
theorem lpts_0 (F : Followed L mem0 X) (R : ComputeRef P L X) {w0 w : ℕ} (W : Warp L w0)
    {xs : ℕ → Inputs} (hsc : ScalarsRead (L := L) xs X w0) {l k N : ℕ} (hl : l < 32) :
    AllOf (PtLocal (L := L) xs w X w0 l k N 0) (pointsAt 0) :=
  And.intro (PtLocal.of_step rfl (rd_local
      (fun g d pc a bs hs => by
        obtain ⟨s, dw, dp, dx⟩ := d
        cases hs
        rw [next_matrixLoad_0])
      (pts_mem (ip := 1) rfl))) <|
  And.intro (PtLocal.of_move (fun d e hσ he hok =>
      mx_event F (j := 0) (cert_code% 2194) rfl rfl rfl rfl rfl hσ he hok)) <|
  True.intro

/-- The points of a lane that has made 1 matrix events of its tile. -/
theorem lpts_1 (F : Followed L mem0 X) (R : ComputeRef P L X) {w0 w : ℕ} (W : Warp L w0)
    {xs : ℕ → Inputs} (hsc : ScalarsRead (L := L) xs X w0) {l k N : ℕ} (hl : l < 32) :
    AllOf (PtLocal (L := L) xs w X w0 l k N 1) (pointsAt 1) :=
  And.intro (PtLocal.of_step rfl (rd_local
      (fun g d pc a bs hs => by
        obtain ⟨s, dw, dp, dx⟩ := d
        cases hs
        rw [next_matrixLoad_1])
      (pts_mem (ip := 1) rfl))) <|
  And.intro (PtLocal.of_move (fun d e hσ he hok =>
      mx_event F (j := 1) (cert_code% 2196) rfl rfl rfl rfl rfl hσ he hok)) <|
  True.intro

/-- The points of a lane that has made 2 matrix events of its tile. -/
theorem lpts_2 (F : Followed L mem0 X) (R : ComputeRef P L X) {w0 w : ℕ} (W : Warp L w0)
    {xs : ℕ → Inputs} (hsc : ScalarsRead (L := L) xs X w0) {l k N : ℕ} (hl : l < 32) :
    AllOf (PtLocal (L := L) xs w X w0 l k N 2) (pointsAt 2) :=
  And.intro (PtLocal.of_step rfl (rd_local
      (fun g d pc a bs hs => by
        obtain ⟨s, dw, dp, dx⟩ := d
        cases hs
        rw [next_matrixLoad_2])
      (pts_mem (ip := 1) rfl))) <|
  And.intro (PtLocal.of_move (fun d e hσ he hok =>
      mx_event F (j := 2) (cert_code% 2197) rfl rfl rfl rfl rfl hσ he hok)) <|
  True.intro

/-- The points of a lane that has made 3 matrix events of its tile. -/
theorem lpts_3 (F : Followed L mem0 X) (R : ComputeRef P L X) {w0 w : ℕ} (W : Warp L w0)
    {xs : ℕ → Inputs} (hsc : ScalarsRead (L := L) xs X w0) {l k N : ℕ} (hl : l < 32) :
    AllOf (PtLocal (L := L) xs w X w0 l k N 3) (pointsAt 3) :=
  And.intro (PtLocal.of_step rfl (rd_local
      (fun g d pc a bs hs => by
        obtain ⟨s, dw, dp, dx⟩ := d
        cases hs
        rw [next_matrixLoad_3])
      (pts_mem (ip := 1) rfl))) <|
  And.intro (PtLocal.of_move (fun d e hσ he hok =>
      mx_event F (j := 3) (cert_code% 2198) rfl rfl rfl rfl rfl hσ he hok)) <|
  True.intro

/-- The points of a lane that has made 4 matrix events of its tile. -/
theorem lpts_4 (F : Followed L mem0 X) (R : ComputeRef P L X) {w0 w : ℕ} (W : Warp L w0)
    {xs : ℕ → Inputs} (hsc : ScalarsRead (L := L) xs X w0) {l k N : ℕ} (hl : l < 32) :
    AllOf (PtLocal (L := L) xs w X w0 l k N 4) (pointsAt 4) :=
  And.intro (PtLocal.of_mma (fun d e hσ he hok =>
      mma_local F R W (jj := 0) rfl (cert_code% 2200) rfl rfl rfl
        (a0 := 1162) (a1 := 1163) (a2 := 1164) (a3 := 1165) (b0 := 1166) (b1 := 1167) (c0 := 1168)
        (c1 := 1168) (c2 := 1168) (c3 := 1168) rfl (by kernel_rfl)
        (A := .keyBlock .kd 0) (B := .stateBlock 0 0 0) (C := none) (by kernel_rfl) hl hσ he
        hok)) <|
  True.intro

/-- The points of a lane that has made 5 matrix events of its tile. -/
theorem lpts_5 (F : Followed L mem0 X) (R : ComputeRef P L X) {w0 w : ℕ} (W : Warp L w0)
    {xs : ℕ → Inputs} (hsc : ScalarsRead (L := L) xs X w0) {l k N : ℕ} (hl : l < 32) :
    AllOf (PtLocal (L := L) xs w X w0 l k N 5) (pointsAt 5) :=
  And.intro (PtLocal.of_mma (fun d e hσ he hok =>
      mma_local F R W (jj := 1) rfl (cert_code% 2201) rfl rfl rfl
        (a0 := 1162) (a1 := 1163) (a2 := 1164) (a3 := 1165) (b0 := 1169) (b1 := 1170) (c0 := 1168)
        (c1 := 1168) (c2 := 1168) (c3 := 1168) rfl (by kernel_rfl)
        (A := .keyBlock .kd 0) (B := .stateBlock 0 1 0) (C := none) (by kernel_rfl) hl hσ he
        hok)) <|
  True.intro

/-- The points of a lane that has made 6 matrix events of its tile. -/
theorem lpts_6 (F : Followed L mem0 X) (R : ComputeRef P L X) {w0 w : ℕ} (W : Warp L w0)
    {xs : ℕ → Inputs} (hsc : ScalarsRead (L := L) xs X w0) {l k N : ℕ} (hl : l < 32) :
    AllOf (PtLocal (L := L) xs w X w0 l k N 6) (pointsAt 6) :=
  And.intro (PtLocal.of_mma (fun d e hσ he hok =>
      mma_local F R W (jj := 2) rfl (cert_code% 2202) rfl rfl rfl
        (a0 := 1171) (a1 := 1172) (a2 := 1173) (a3 := 1174) (b0 := 1166) (b1 := 1167) (c0 := 1168)
        (c1 := 1168) (c2 := 1168) (c3 := 1168) rfl (by kernel_rfl)
        (A := .keyBlock .qd 0) (B := .stateBlock 0 0 0) (C := none) (by kernel_rfl) hl hσ he
        hok)) <|
  True.intro

/-- The points of a lane that has made 7 matrix events of its tile. -/
theorem lpts_7 (F : Followed L mem0 X) (R : ComputeRef P L X) {w0 w : ℕ} (W : Warp L w0)
    {xs : ℕ → Inputs} (hsc : ScalarsRead (L := L) xs X w0) {l k N : ℕ} (hl : l < 32) :
    AllOf (PtLocal (L := L) xs w X w0 l k N 7) (pointsAt 7) :=
  And.intro (PtLocal.of_mma (fun d e hσ he hok =>
      mma_local F R W (jj := 3) rfl (cert_code% 2203) rfl rfl rfl
        (a0 := 1171) (a1 := 1172) (a2 := 1173) (a3 := 1174) (b0 := 1169) (b1 := 1170) (c0 := 1168)
        (c1 := 1168) (c2 := 1168) (c3 := 1168) rfl (by kernel_rfl)
        (A := .keyBlock .qd 0) (B := .stateBlock 0 1 0) (C := none) (by kernel_rfl) hl hσ he
        hok)) <|
  True.intro

/-- The points of a lane that has made 8 matrix events of its tile. -/
theorem lpts_8 (F : Followed L mem0 X) (R : ComputeRef P L X) {w0 w : ℕ} (W : Warp L w0)
    {xs : ℕ → Inputs} (hsc : ScalarsRead (L := L) xs X w0) {l k N : ℕ} (hl : l < 32) :
    AllOf (PtLocal (L := L) xs w X w0 l k N 8) (pointsAt 8) :=
  And.intro (PtLocal.of_step rfl (rd_local
      (fun g d pc a bs hs => by
        obtain ⟨s, dw, dp, dx⟩ := d
        cases hs
        rw [next_matrixLoad_4])
      (pts_mem (ip := 1) rfl))) <|
  And.intro (PtLocal.of_move (fun d e hσ he hok =>
      mx_event F (j := 4) (cert_code% 2205) rfl rfl rfl rfl rfl hσ he hok)) <|
  True.intro

/-- The points of a lane that has made 9 matrix events of its tile. -/
theorem lpts_9 (F : Followed L mem0 X) (R : ComputeRef P L X) {w0 w : ℕ} (W : Warp L w0)
    {xs : ℕ → Inputs} (hsc : ScalarsRead (L := L) xs X w0) {l k N : ℕ} (hl : l < 32) :
    AllOf (PtLocal (L := L) xs w X w0 l k N 9) (pointsAt 9) :=
  And.intro (PtLocal.of_step rfl (rd_local
      (fun g d pc a bs hs => by
        obtain ⟨s, dw, dp, dx⟩ := d
        cases hs
        rw [next_matrixLoad_5])
      (pts_mem (ip := 1) rfl))) <|
  And.intro (PtLocal.of_move (fun d e hσ he hok =>
      mx_event F (j := 5) (cert_code% 2207) rfl rfl rfl rfl rfl hσ he hok)) <|
  True.intro

/-- The points of a lane that has made 10 matrix events of its tile. -/
theorem lpts_10 (F : Followed L mem0 X) (R : ComputeRef P L X) {w0 w : ℕ} (W : Warp L w0)
    {xs : ℕ → Inputs} (hsc : ScalarsRead (L := L) xs X w0) {l k N : ℕ} (hl : l < 32) :
    AllOf (PtLocal (L := L) xs w X w0 l k N 10) (pointsAt 10) :=
  And.intro (PtLocal.of_step rfl (rd_local
      (fun g d pc a bs hs => by
        obtain ⟨s, dw, dp, dx⟩ := d
        cases hs
        rw [next_matrixLoad_6])
      (pts_mem (ip := 1) rfl))) <|
  And.intro (PtLocal.of_move (fun d e hσ he hok =>
      mx_event F (j := 6) (cert_code% 2208) rfl rfl rfl rfl rfl hσ he hok)) <|
  True.intro

/-- The points of a lane that has made 11 matrix events of its tile. -/
theorem lpts_11 (F : Followed L mem0 X) (R : ComputeRef P L X) {w0 w : ℕ} (W : Warp L w0)
    {xs : ℕ → Inputs} (hsc : ScalarsRead (L := L) xs X w0) {l k N : ℕ} (hl : l < 32) :
    AllOf (PtLocal (L := L) xs w X w0 l k N 11) (pointsAt 11) :=
  And.intro (PtLocal.of_mma (fun d e hσ he hok =>
      mma_local F R W (jj := 4) rfl (cert_code% 2209) rfl rfl rfl
        (a0 := 1162) (a1 := 1163) (a2 := 1164) (a3 := 1165) (b0 := 1178) (b1 := 1179) (c0 := 1168)
        (c1 := 1168) (c2 := 1168) (c3 := 1168) rfl (by kernel_rfl)
        (A := .keyBlock .kd 0) (B := .stateBlock 1 0 0) (C := none) (by kernel_rfl) hl hσ he
        hok)) <|
  True.intro

/-- The points of a lane that has made 12 matrix events of its tile. -/
theorem lpts_12 (F : Followed L mem0 X) (R : ComputeRef P L X) {w0 w : ℕ} (W : Warp L w0)
    {xs : ℕ → Inputs} (hsc : ScalarsRead (L := L) xs X w0) {l k N : ℕ} (hl : l < 32) :
    AllOf (PtLocal (L := L) xs w X w0 l k N 12) (pointsAt 12) :=
  And.intro (PtLocal.of_mma (fun d e hσ he hok =>
      mma_local F R W (jj := 5) rfl (cert_code% 2210) rfl rfl rfl
        (a0 := 1162) (a1 := 1163) (a2 := 1164) (a3 := 1165) (b0 := 1180) (b1 := 1181) (c0 := 1168)
        (c1 := 1168) (c2 := 1168) (c3 := 1168) rfl (by kernel_rfl)
        (A := .keyBlock .kd 0) (B := .stateBlock 1 1 0) (C := none) (by kernel_rfl) hl hσ he
        hok)) <|
  True.intro

/-- The points of a lane that has made 13 matrix events of its tile. -/
theorem lpts_13 (F : Followed L mem0 X) (R : ComputeRef P L X) {w0 w : ℕ} (W : Warp L w0)
    {xs : ℕ → Inputs} (hsc : ScalarsRead (L := L) xs X w0) {l k N : ℕ} (hl : l < 32) :
    AllOf (PtLocal (L := L) xs w X w0 l k N 13) (pointsAt 13) :=
  And.intro (PtLocal.of_mma (fun d e hσ he hok =>
      mma_local F R W (jj := 6) rfl (cert_code% 2211) rfl rfl rfl
        (a0 := 1171) (a1 := 1172) (a2 := 1173) (a3 := 1174) (b0 := 1178) (b1 := 1179) (c0 := 1168)
        (c1 := 1168) (c2 := 1168) (c3 := 1168) rfl (by kernel_rfl)
        (A := .keyBlock .qd 0) (B := .stateBlock 1 0 0) (C := none) (by kernel_rfl) hl hσ he
        hok)) <|
  True.intro

/-- The points of a lane that has made 14 matrix events of its tile. -/
theorem lpts_14 (F : Followed L mem0 X) (R : ComputeRef P L X) {w0 w : ℕ} (W : Warp L w0)
    {xs : ℕ → Inputs} (hsc : ScalarsRead (L := L) xs X w0) {l k N : ℕ} (hl : l < 32) :
    AllOf (PtLocal (L := L) xs w X w0 l k N 14) (pointsAt 14) :=
  And.intro (PtLocal.of_mma (fun d e hσ he hok =>
      mma_local F R W (jj := 7) rfl (cert_code% 2212) rfl rfl rfl
        (a0 := 1171) (a1 := 1172) (a2 := 1173) (a3 := 1174) (b0 := 1180) (b1 := 1181) (c0 := 1168)
        (c1 := 1168) (c2 := 1168) (c3 := 1168) rfl (by kernel_rfl)
        (A := .keyBlock .qd 0) (B := .stateBlock 1 1 0) (C := none) (by kernel_rfl) hl hσ he
        hok)) <|
  True.intro

/-- The points of a lane that has made 15 matrix events of its tile. -/
theorem lpts_15 (F : Followed L mem0 X) (R : ComputeRef P L X) {w0 w : ℕ} (W : Warp L w0)
    {xs : ℕ → Inputs} (hsc : ScalarsRead (L := L) xs X w0) {l k N : ℕ} (hl : l < 32) :
    AllOf (PtLocal (L := L) xs w X w0 l k N 15) (pointsAt 15) :=
  And.intro (PtLocal.of_step rfl (rd_local
      (fun g d pc a bs hs => by
        obtain ⟨s, dw, dp, dx⟩ := d
        cases hs
        rw [next_matrixLoad_7])
      (pts_mem (ip := 1) rfl))) <|
  And.intro (PtLocal.of_move (fun d e hσ he hok =>
      mx_event F (j := 7) (cert_code% 2213) rfl rfl rfl rfl rfl hσ he hok)) <|
  True.intro

/-- The points of a lane that has made 16 matrix events of its tile. -/
theorem lpts_16 (F : Followed L mem0 X) (R : ComputeRef P L X) {w0 w : ℕ} (W : Warp L w0)
    {xs : ℕ → Inputs} (hsc : ScalarsRead (L := L) xs X w0) {l k N : ℕ} (hl : l < 32) :
    AllOf (PtLocal (L := L) xs w X w0 l k N 16) (pointsAt 16) :=
  And.intro (PtLocal.of_mma (fun d e hσ he hok =>
      mma_local F R W (jj := 8) rfl (cert_code% 2214) rfl rfl rfl
        (a0 := 1182) (a1 := 1183) (a2 := 1184) (a3 := 1185) (b0 := 1186) (b1 := 1187) (c0 := 1188)
        (c1 := 1189) (c2 := 1190) (c3 := 1191) rfl (by kernel_rfl)
        (A := .keyBlock .kd 1) (B := .stateBlock 0 0 1) (C := some (.project .kd 0 0 1))
        (by kernel_rfl) hl hσ he hok)) <|
  True.intro

/-- The points of a lane that has made 17 matrix events of its tile. -/
theorem lpts_17 (F : Followed L mem0 X) (R : ComputeRef P L X) {w0 w : ℕ} (W : Warp L w0)
    {xs : ℕ → Inputs} (hsc : ScalarsRead (L := L) xs X w0) {l k N : ℕ} (hl : l < 32) :
    AllOf (PtLocal (L := L) xs w X w0 l k N 17) (pointsAt 17) :=
  And.intro (PtLocal.of_mma (fun d e hσ he hok =>
      mma_local F R W (jj := 9) rfl (cert_code% 2215) rfl rfl rfl
        (a0 := 1182) (a1 := 1183) (a2 := 1184) (a3 := 1185) (b0 := 1192) (b1 := 1193) (c0 := 1194)
        (c1 := 1195) (c2 := 1196) (c3 := 1197) rfl (by kernel_rfl)
        (A := .keyBlock .kd 1) (B := .stateBlock 0 1 1) (C := some (.project .kd 0 1 1))
        (by kernel_rfl) hl hσ he hok)) <|
  True.intro

/-- The points of a lane that has made 18 matrix events of its tile. -/
theorem lpts_18 (F : Followed L mem0 X) (R : ComputeRef P L X) {w0 w : ℕ} (W : Warp L w0)
    {xs : ℕ → Inputs} (hsc : ScalarsRead (L := L) xs X w0) {l k N : ℕ} (hl : l < 32) :
    AllOf (PtLocal (L := L) xs w X w0 l k N 18) (pointsAt 18) :=
  And.intro (PtLocal.of_mma (fun d e hσ he hok =>
      mma_local F R W (jj := 10) rfl (cert_code% 2216) rfl rfl rfl
        (a0 := 1198) (a1 := 1199) (a2 := 1200) (a3 := 1201) (b0 := 1186) (b1 := 1187) (c0 := 1202)
        (c1 := 1203) (c2 := 1204) (c3 := 1205) rfl (by kernel_rfl)
        (A := .keyBlock .qd 1) (B := .stateBlock 0 0 1) (C := some (.project .qd 0 0 1))
        (by kernel_rfl) hl hσ he hok)) <|
  True.intro

/-- The points of a lane that has made 19 matrix events of its tile. -/
theorem lpts_19 (F : Followed L mem0 X) (R : ComputeRef P L X) {w0 w : ℕ} (W : Warp L w0)
    {xs : ℕ → Inputs} (hsc : ScalarsRead (L := L) xs X w0) {l k N : ℕ} (hl : l < 32) :
    AllOf (PtLocal (L := L) xs w X w0 l k N 19) (pointsAt 19) :=
  And.intro (PtLocal.of_mma (fun d e hσ he hok =>
      mma_local F R W (jj := 11) rfl (cert_code% 2217) rfl rfl rfl
        (a0 := 1198) (a1 := 1199) (a2 := 1200) (a3 := 1201) (b0 := 1192) (b1 := 1193) (c0 := 1206)
        (c1 := 1207) (c2 := 1208) (c3 := 1209) rfl (by kernel_rfl)
        (A := .keyBlock .qd 1) (B := .stateBlock 0 1 1) (C := some (.project .qd 0 1 1))
        (by kernel_rfl) hl hσ he hok)) <|
  True.intro

/-- The points of a lane that has made 20 matrix events of its tile. -/
theorem lpts_20 (F : Followed L mem0 X) (R : ComputeRef P L X) {w0 w : ℕ} (W : Warp L w0)
    {xs : ℕ → Inputs} (hsc : ScalarsRead (L := L) xs X w0) {l k N : ℕ} (hl : l < 32) :
    AllOf (PtLocal (L := L) xs w X w0 l k N 20) (pointsAt 20) :=
  And.intro (PtLocal.of_step rfl (rd_local
      (fun g d pc a bs hs => by
        obtain ⟨s, dw, dp, dx⟩ := d
        cases hs
        rw [next_matrixLoad_8])
      (pts_mem (ip := 1) rfl))) <|
  And.intro (PtLocal.of_move (fun d e hσ he hok =>
      mx_event F (j := 8) (cert_code% 2219) rfl rfl rfl rfl rfl hσ he hok)) <|
  True.intro

/-- The points of a lane that has made 21 matrix events of its tile. -/
theorem lpts_21 (F : Followed L mem0 X) (R : ComputeRef P L X) {w0 w : ℕ} (W : Warp L w0)
    {xs : ℕ → Inputs} (hsc : ScalarsRead (L := L) xs X w0) {l k N : ℕ} (hl : l < 32) :
    AllOf (PtLocal (L := L) xs w X w0 l k N 21) (pointsAt 21) :=
  And.intro (PtLocal.of_step rfl (rd_local
      (fun g d pc a bs hs => by
        obtain ⟨s, dw, dp, dx⟩ := d
        cases hs
        rw [next_matrixLoad_9])
      (pts_mem (ip := 1) rfl))) <|
  And.intro (PtLocal.of_move (fun d e hσ he hok =>
      mx_event F (j := 9) (cert_code% 2221) rfl rfl rfl rfl rfl hσ he hok)) <|
  True.intro

/-- The points of a lane that has made 22 matrix events of its tile. -/
theorem lpts_22 (F : Followed L mem0 X) (R : ComputeRef P L X) {w0 w : ℕ} (W : Warp L w0)
    {xs : ℕ → Inputs} (hsc : ScalarsRead (L := L) xs X w0) {l k N : ℕ} (hl : l < 32) :
    AllOf (PtLocal (L := L) xs w X w0 l k N 22) (pointsAt 22) :=
  And.intro (PtLocal.of_step rfl (rd_local
      (fun g d pc a bs hs => by
        obtain ⟨s, dw, dp, dx⟩ := d
        cases hs
        rw [next_matrixLoad_10])
      (pts_mem (ip := 1) rfl))) <|
  And.intro (PtLocal.of_move (fun d e hσ he hok =>
      mx_event F (j := 10) (cert_code% 2222) rfl rfl rfl rfl rfl hσ he hok)) <|
  True.intro

/-- The points of a lane that has made 23 matrix events of its tile. -/
theorem lpts_23 (F : Followed L mem0 X) (R : ComputeRef P L X) {w0 w : ℕ} (W : Warp L w0)
    {xs : ℕ → Inputs} (hsc : ScalarsRead (L := L) xs X w0) {l k N : ℕ} (hl : l < 32) :
    AllOf (PtLocal (L := L) xs w X w0 l k N 23) (pointsAt 23) :=
  And.intro (PtLocal.of_mma (fun d e hσ he hok =>
      mma_local F R W (jj := 12) rfl (cert_code% 2223) rfl rfl rfl
        (a0 := 1182) (a1 := 1183) (a2 := 1184) (a3 := 1185) (b0 := 1213) (b1 := 1214) (c0 := 1215)
        (c1 := 1216) (c2 := 1217) (c3 := 1218) rfl (by kernel_rfl)
        (A := .keyBlock .kd 1) (B := .stateBlock 1 0 1) (C := some (.project .kd 1 0 1))
        (by kernel_rfl) hl hσ he hok)) <|
  True.intro

/-- The points of a lane that has made 24 matrix events of its tile. -/
theorem lpts_24 (F : Followed L mem0 X) (R : ComputeRef P L X) {w0 w : ℕ} (W : Warp L w0)
    {xs : ℕ → Inputs} (hsc : ScalarsRead (L := L) xs X w0) {l k N : ℕ} (hl : l < 32) :
    AllOf (PtLocal (L := L) xs w X w0 l k N 24) (pointsAt 24) :=
  And.intro (PtLocal.of_mma (fun d e hσ he hok =>
      mma_local F R W (jj := 13) rfl (cert_code% 2224) rfl rfl rfl
        (a0 := 1182) (a1 := 1183) (a2 := 1184) (a3 := 1185) (b0 := 1219) (b1 := 1220) (c0 := 1221)
        (c1 := 1222) (c2 := 1223) (c3 := 1224) rfl (by kernel_rfl)
        (A := .keyBlock .kd 1) (B := .stateBlock 1 1 1) (C := some (.project .kd 1 1 1))
        (by kernel_rfl) hl hσ he hok)) <|
  True.intro

/-- The points of a lane that has made 25 matrix events of its tile. -/
theorem lpts_25 (F : Followed L mem0 X) (R : ComputeRef P L X) {w0 w : ℕ} (W : Warp L w0)
    {xs : ℕ → Inputs} (hsc : ScalarsRead (L := L) xs X w0) {l k N : ℕ} (hl : l < 32) :
    AllOf (PtLocal (L := L) xs w X w0 l k N 25) (pointsAt 25) :=
  And.intro (PtLocal.of_mma (fun d e hσ he hok =>
      mma_local F R W (jj := 14) rfl (cert_code% 2225) rfl rfl rfl
        (a0 := 1198) (a1 := 1199) (a2 := 1200) (a3 := 1201) (b0 := 1213) (b1 := 1214) (c0 := 1225)
        (c1 := 1226) (c2 := 1227) (c3 := 1228) rfl (by kernel_rfl)
        (A := .keyBlock .qd 1) (B := .stateBlock 1 0 1) (C := some (.project .qd 1 0 1))
        (by kernel_rfl) hl hσ he hok)) <|
  True.intro

/-- The points of a lane that has made 26 matrix events of its tile. -/
theorem lpts_26 (F : Followed L mem0 X) (R : ComputeRef P L X) {w0 w : ℕ} (W : Warp L w0)
    {xs : ℕ → Inputs} (hsc : ScalarsRead (L := L) xs X w0) {l k N : ℕ} (hl : l < 32) :
    AllOf (PtLocal (L := L) xs w X w0 l k N 26) (pointsAt 26) :=
  And.intro (PtLocal.of_mma (fun d e hσ he hok =>
      mma_local F R W (jj := 15) rfl (cert_code% 2226) rfl rfl rfl
        (a0 := 1198) (a1 := 1199) (a2 := 1200) (a3 := 1201) (b0 := 1219) (b1 := 1220) (c0 := 1229)
        (c1 := 1230) (c2 := 1231) (c3 := 1232) rfl (by kernel_rfl)
        (A := .keyBlock .qd 1) (B := .stateBlock 1 1 1) (C := some (.project .qd 1 1 1))
        (by kernel_rfl) hl hσ he hok)) <|
  True.intro

/-- The points of a lane that has made 27 matrix events of its tile. -/
theorem lpts_27 (F : Followed L mem0 X) (R : ComputeRef P L X) {w0 w : ℕ} (W : Warp L w0)
    {xs : ℕ → Inputs} (hsc : ScalarsRead (L := L) xs X w0) {l k N : ℕ} (hl : l < 32) :
    AllOf (PtLocal (L := L) xs w X w0 l k N 27) (pointsAt 27) :=
  And.intro (PtLocal.of_step rfl (rd_local
      (fun g d pc a bs hs => by
        obtain ⟨s, dw, dp, dx⟩ := d
        cases hs
        rw [next_matrixLoad_11])
      (pts_mem (ip := 1) rfl))) <|
  And.intro (PtLocal.of_move (fun d e hσ he hok =>
      mx_event F (j := 11) (cert_code% 2227) rfl rfl rfl rfl rfl hσ he hok)) <|
  True.intro

/-- The points of a lane that has made 28 matrix events of its tile. -/
theorem lpts_28 (F : Followed L mem0 X) (R : ComputeRef P L X) {w0 w : ℕ} (W : Warp L w0)
    {xs : ℕ → Inputs} (hsc : ScalarsRead (L := L) xs X w0) {l k N : ℕ} (hl : l < 32) :
    AllOf (PtLocal (L := L) xs w X w0 l k N 28) (pointsAt 28) :=
  And.intro (PtLocal.of_mma (fun d e hσ he hok =>
      mma_local F R W (jj := 16) rfl (cert_code% 2228) rfl rfl rfl
        (a0 := 1233) (a1 := 1234) (a2 := 1235) (a3 := 1236) (b0 := 1237) (b1 := 1238) (c0 := 1239)
        (c1 := 1240) (c2 := 1241) (c3 := 1242) rfl (by kernel_rfl)
        (A := .keyBlock .kd 2) (B := .stateBlock 0 0 2) (C := some (.project .kd 0 0 2))
        (by kernel_rfl) hl hσ he hok)) <|
  True.intro

/-- The points of a lane that has made 29 matrix events of its tile. -/
theorem lpts_29 (F : Followed L mem0 X) (R : ComputeRef P L X) {w0 w : ℕ} (W : Warp L w0)
    {xs : ℕ → Inputs} (hsc : ScalarsRead (L := L) xs X w0) {l k N : ℕ} (hl : l < 32) :
    AllOf (PtLocal (L := L) xs w X w0 l k N 29) (pointsAt 29) :=
  And.intro (PtLocal.of_mma (fun d e hσ he hok =>
      mma_local F R W (jj := 17) rfl (cert_code% 2229) rfl rfl rfl
        (a0 := 1233) (a1 := 1234) (a2 := 1235) (a3 := 1236) (b0 := 1243) (b1 := 1244) (c0 := 1245)
        (c1 := 1246) (c2 := 1247) (c3 := 1248) rfl (by kernel_rfl)
        (A := .keyBlock .kd 2) (B := .stateBlock 0 1 2) (C := some (.project .kd 0 1 2))
        (by kernel_rfl) hl hσ he hok)) <|
  True.intro

/-- The points of a lane that has made 30 matrix events of its tile. -/
theorem lpts_30 (F : Followed L mem0 X) (R : ComputeRef P L X) {w0 w : ℕ} (W : Warp L w0)
    {xs : ℕ → Inputs} (hsc : ScalarsRead (L := L) xs X w0) {l k N : ℕ} (hl : l < 32) :
    AllOf (PtLocal (L := L) xs w X w0 l k N 30) (pointsAt 30) :=
  And.intro (PtLocal.of_mma (fun d e hσ he hok =>
      mma_local F R W (jj := 18) rfl (cert_code% 2230) rfl rfl rfl
        (a0 := 1249) (a1 := 1250) (a2 := 1251) (a3 := 1252) (b0 := 1237) (b1 := 1238) (c0 := 1253)
        (c1 := 1254) (c2 := 1255) (c3 := 1256) rfl (by kernel_rfl)
        (A := .keyBlock .qd 2) (B := .stateBlock 0 0 2) (C := some (.project .qd 0 0 2))
        (by kernel_rfl) hl hσ he hok)) <|
  True.intro

/-- The points of a lane that has made 31 matrix events of its tile. -/
theorem lpts_31 (F : Followed L mem0 X) (R : ComputeRef P L X) {w0 w : ℕ} (W : Warp L w0)
    {xs : ℕ → Inputs} (hsc : ScalarsRead (L := L) xs X w0) {l k N : ℕ} (hl : l < 32) :
    AllOf (PtLocal (L := L) xs w X w0 l k N 31) (pointsAt 31) :=
  And.intro (PtLocal.of_mma (fun d e hσ he hok =>
      mma_local F R W (jj := 19) rfl (cert_code% 2231) rfl rfl rfl
        (a0 := 1249) (a1 := 1250) (a2 := 1251) (a3 := 1252) (b0 := 1243) (b1 := 1244) (c0 := 1257)
        (c1 := 1258) (c2 := 1259) (c3 := 1260) rfl (by kernel_rfl)
        (A := .keyBlock .qd 2) (B := .stateBlock 0 1 2) (C := some (.project .qd 0 1 2))
        (by kernel_rfl) hl hσ he hok)) <|
  True.intro

/-- The points of a lane that has made 32 matrix events of its tile. -/
theorem lpts_32 (F : Followed L mem0 X) (R : ComputeRef P L X) {w0 w : ℕ} (W : Warp L w0)
    {xs : ℕ → Inputs} (hsc : ScalarsRead (L := L) xs X w0) {l k N : ℕ} (hl : l < 32) :
    AllOf (PtLocal (L := L) xs w X w0 l k N 32) (pointsAt 32) :=
  And.intro (PtLocal.of_step rfl (rd_local
      (fun g d pc a bs hs => by
        obtain ⟨s, dw, dp, dx⟩ := d
        cases hs
        rw [next_matrixLoad_12])
      (pts_mem (ip := 1) rfl))) <|
  And.intro (PtLocal.of_move (fun d e hσ he hok =>
      mx_event F (j := 12) (cert_code% 2233) rfl rfl rfl rfl rfl hσ he hok)) <|
  True.intro

/-- The points of a lane that has made 33 matrix events of its tile. -/
theorem lpts_33 (F : Followed L mem0 X) (R : ComputeRef P L X) {w0 w : ℕ} (W : Warp L w0)
    {xs : ℕ → Inputs} (hsc : ScalarsRead (L := L) xs X w0) {l k N : ℕ} (hl : l < 32) :
    AllOf (PtLocal (L := L) xs w X w0 l k N 33) (pointsAt 33) :=
  And.intro (PtLocal.of_step rfl (rd_local
      (fun g d pc a bs hs => by
        obtain ⟨s, dw, dp, dx⟩ := d
        cases hs
        rw [next_matrixLoad_13])
      (pts_mem (ip := 1) rfl))) <|
  And.intro (PtLocal.of_move (fun d e hσ he hok =>
      mx_event F (j := 13) (cert_code% 2235) rfl rfl rfl rfl rfl hσ he hok)) <|
  True.intro

/-- The points of a lane that has made 34 matrix events of its tile. -/
theorem lpts_34 (F : Followed L mem0 X) (R : ComputeRef P L X) {w0 w : ℕ} (W : Warp L w0)
    {xs : ℕ → Inputs} (hsc : ScalarsRead (L := L) xs X w0) {l k N : ℕ} (hl : l < 32) :
    AllOf (PtLocal (L := L) xs w X w0 l k N 34) (pointsAt 34) :=
  And.intro (PtLocal.of_step rfl (rd_local
      (fun g d pc a bs hs => by
        obtain ⟨s, dw, dp, dx⟩ := d
        cases hs
        rw [next_matrixLoad_14])
      (pts_mem (ip := 1) rfl))) <|
  And.intro (PtLocal.of_move (fun d e hσ he hok =>
      mx_event F (j := 14) (cert_code% 2236) rfl rfl rfl rfl rfl hσ he hok)) <|
  True.intro

/-- The points of a lane that has made 35 matrix events of its tile. -/
theorem lpts_35 (F : Followed L mem0 X) (R : ComputeRef P L X) {w0 w : ℕ} (W : Warp L w0)
    {xs : ℕ → Inputs} (hsc : ScalarsRead (L := L) xs X w0) {l k N : ℕ} (hl : l < 32) :
    AllOf (PtLocal (L := L) xs w X w0 l k N 35) (pointsAt 35) :=
  And.intro (PtLocal.of_mma (fun d e hσ he hok =>
      mma_local F R W (jj := 20) rfl (cert_code% 2237) rfl rfl rfl
        (a0 := 1233) (a1 := 1234) (a2 := 1235) (a3 := 1236) (b0 := 1264) (b1 := 1265) (c0 := 1266)
        (c1 := 1267) (c2 := 1268) (c3 := 1269) rfl (by kernel_rfl)
        (A := .keyBlock .kd 2) (B := .stateBlock 1 0 2) (C := some (.project .kd 1 0 2))
        (by kernel_rfl) hl hσ he hok)) <|
  True.intro

/-- The points of a lane that has made 36 matrix events of its tile. -/
theorem lpts_36 (F : Followed L mem0 X) (R : ComputeRef P L X) {w0 w : ℕ} (W : Warp L w0)
    {xs : ℕ → Inputs} (hsc : ScalarsRead (L := L) xs X w0) {l k N : ℕ} (hl : l < 32) :
    AllOf (PtLocal (L := L) xs w X w0 l k N 36) (pointsAt 36) :=
  And.intro (PtLocal.of_mma (fun d e hσ he hok =>
      mma_local F R W (jj := 21) rfl (cert_code% 2238) rfl rfl rfl
        (a0 := 1233) (a1 := 1234) (a2 := 1235) (a3 := 1236) (b0 := 1270) (b1 := 1271) (c0 := 1272)
        (c1 := 1273) (c2 := 1274) (c3 := 1275) rfl (by kernel_rfl)
        (A := .keyBlock .kd 2) (B := .stateBlock 1 1 2) (C := some (.project .kd 1 1 2))
        (by kernel_rfl) hl hσ he hok)) <|
  True.intro

/-- The points of a lane that has made 37 matrix events of its tile. -/
theorem lpts_37 (F : Followed L mem0 X) (R : ComputeRef P L X) {w0 w : ℕ} (W : Warp L w0)
    {xs : ℕ → Inputs} (hsc : ScalarsRead (L := L) xs X w0) {l k N : ℕ} (hl : l < 32) :
    AllOf (PtLocal (L := L) xs w X w0 l k N 37) (pointsAt 37) :=
  And.intro (PtLocal.of_mma (fun d e hσ he hok =>
      mma_local F R W (jj := 22) rfl (cert_code% 2239) rfl rfl rfl
        (a0 := 1249) (a1 := 1250) (a2 := 1251) (a3 := 1252) (b0 := 1264) (b1 := 1265) (c0 := 1276)
        (c1 := 1277) (c2 := 1278) (c3 := 1279) rfl (by kernel_rfl)
        (A := .keyBlock .qd 2) (B := .stateBlock 1 0 2) (C := some (.project .qd 1 0 2))
        (by kernel_rfl) hl hσ he hok)) <|
  True.intro

/-- The points of a lane that has made 38 matrix events of its tile. -/
theorem lpts_38 (F : Followed L mem0 X) (R : ComputeRef P L X) {w0 w : ℕ} (W : Warp L w0)
    {xs : ℕ → Inputs} (hsc : ScalarsRead (L := L) xs X w0) {l k N : ℕ} (hl : l < 32) :
    AllOf (PtLocal (L := L) xs w X w0 l k N 38) (pointsAt 38) :=
  And.intro (PtLocal.of_mma (fun d e hσ he hok =>
      mma_local F R W (jj := 23) rfl (cert_code% 2240) rfl rfl rfl
        (a0 := 1249) (a1 := 1250) (a2 := 1251) (a3 := 1252) (b0 := 1270) (b1 := 1271) (c0 := 1280)
        (c1 := 1281) (c2 := 1282) (c3 := 1283) rfl (by kernel_rfl)
        (A := .keyBlock .qd 2) (B := .stateBlock 1 1 2) (C := some (.project .qd 1 1 2))
        (by kernel_rfl) hl hσ he hok)) <|
  True.intro

/-- The points of a lane that has made 39 matrix events of its tile. -/
theorem lpts_39 (F : Followed L mem0 X) (R : ComputeRef P L X) {w0 w : ℕ} (W : Warp L w0)
    {xs : ℕ → Inputs} (hsc : ScalarsRead (L := L) xs X w0) {l k N : ℕ} (hl : l < 32) :
    AllOf (PtLocal (L := L) xs w X w0 l k N 39) (pointsAt 39) :=
  And.intro (PtLocal.of_step rfl (rd_local
      (fun g d pc a bs hs => by
        obtain ⟨s, dw, dp, dx⟩ := d
        cases hs
        rw [next_matrixLoad_15])
      (pts_mem (ip := 1) rfl))) <|
  And.intro (PtLocal.of_move (fun d e hσ he hok =>
      mx_event F (j := 15) (cert_code% 2241) rfl rfl rfl rfl rfl hσ he hok)) <|
  True.intro

/-- The points of a lane that has made 40 matrix events of its tile. -/
theorem lpts_40 (F : Followed L mem0 X) (R : ComputeRef P L X) {w0 w : ℕ} (W : Warp L w0)
    {xs : ℕ → Inputs} (hsc : ScalarsRead (L := L) xs X w0) {l k N : ℕ} (hl : l < 32) :
    AllOf (PtLocal (L := L) xs w X w0 l k N 40) (pointsAt 40) :=
  And.intro (PtLocal.of_mma (fun d e hσ he hok =>
      mma_local F R W (jj := 24) rfl (cert_code% 2242) rfl rfl rfl
        (a0 := 1284) (a1 := 1285) (a2 := 1286) (a3 := 1287) (b0 := 1288) (b1 := 1289) (c0 := 1290)
        (c1 := 1291) (c2 := 1292) (c3 := 1293) rfl (by kernel_rfl)
        (A := .keyBlock .kd 3) (B := .stateBlock 0 0 3) (C := some (.project .kd 0 0 3))
        (by kernel_rfl) hl hσ he hok)) <|
  True.intro

/-- The points of a lane that has made 41 matrix events of its tile. -/
theorem lpts_41 (F : Followed L mem0 X) (R : ComputeRef P L X) {w0 w : ℕ} (W : Warp L w0)
    {xs : ℕ → Inputs} (hsc : ScalarsRead (L := L) xs X w0) {l k N : ℕ} (hl : l < 32) :
    AllOf (PtLocal (L := L) xs w X w0 l k N 41) (pointsAt 41) :=
  And.intro (PtLocal.of_mma (fun d e hσ he hok =>
      mma_local F R W (jj := 25) rfl (cert_code% 2243) rfl rfl rfl
        (a0 := 1284) (a1 := 1285) (a2 := 1286) (a3 := 1287) (b0 := 1294) (b1 := 1295) (c0 := 1296)
        (c1 := 1297) (c2 := 1298) (c3 := 1299) rfl (by kernel_rfl)
        (A := .keyBlock .kd 3) (B := .stateBlock 0 1 3) (C := some (.project .kd 0 1 3))
        (by kernel_rfl) hl hσ he hok)) <|
  True.intro

/-- The points of a lane that has made 42 matrix events of its tile. -/
theorem lpts_42 (F : Followed L mem0 X) (R : ComputeRef P L X) {w0 w : ℕ} (W : Warp L w0)
    {xs : ℕ → Inputs} (hsc : ScalarsRead (L := L) xs X w0) {l k N : ℕ} (hl : l < 32) :
    AllOf (PtLocal (L := L) xs w X w0 l k N 42) (pointsAt 42) :=
  And.intro (PtLocal.of_mma (fun d e hσ he hok =>
      mma_local F R W (jj := 26) rfl (cert_code% 2244) rfl rfl rfl
        (a0 := 1300) (a1 := 1301) (a2 := 1302) (a3 := 1303) (b0 := 1288) (b1 := 1289) (c0 := 1304)
        (c1 := 1305) (c2 := 1306) (c3 := 1307) rfl (by kernel_rfl)
        (A := .keyBlock .qd 3) (B := .stateBlock 0 0 3) (C := some (.project .qd 0 0 3))
        (by kernel_rfl) hl hσ he hok)) <|
  True.intro

/-- The points of a lane that has made 43 matrix events of its tile. -/
theorem lpts_43 (F : Followed L mem0 X) (R : ComputeRef P L X) {w0 w : ℕ} (W : Warp L w0)
    {xs : ℕ → Inputs} (hsc : ScalarsRead (L := L) xs X w0) {l k N : ℕ} (hl : l < 32) :
    AllOf (PtLocal (L := L) xs w X w0 l k N 43) (pointsAt 43) :=
  And.intro (PtLocal.of_mma (fun d e hσ he hok =>
      mma_local F R W (jj := 27) rfl (cert_code% 2245) rfl rfl rfl
        (a0 := 1300) (a1 := 1301) (a2 := 1302) (a3 := 1303) (b0 := 1294) (b1 := 1295) (c0 := 1308)
        (c1 := 1309) (c2 := 1310) (c3 := 1311) rfl (by kernel_rfl)
        (A := .keyBlock .qd 3) (B := .stateBlock 0 1 3) (C := some (.project .qd 0 1 3))
        (by kernel_rfl) hl hσ he hok)) <|
  True.intro

/-- The points of a lane that has made 44 matrix events of its tile. -/
theorem lpts_44 (F : Followed L mem0 X) (R : ComputeRef P L X) {w0 w : ℕ} (W : Warp L w0)
    {xs : ℕ → Inputs} (hsc : ScalarsRead (L := L) xs X w0) {l k N : ℕ} (hl : l < 32) :
    AllOf (PtLocal (L := L) xs w X w0 l k N 44) (pointsAt 44) :=
  And.intro (PtLocal.of_step rfl (rd_local
      (fun g d pc a bs hs => by
        obtain ⟨s, dw, dp, dx⟩ := d
        cases hs
        rw [next_matrixLoad_16])
      (pts_mem (ip := 1) rfl))) <|
  And.intro (PtLocal.of_move (fun d e hσ he hok =>
      mx_event F (j := 16) (cert_code% 2247) rfl rfl rfl rfl rfl hσ he hok)) <|
  True.intro

/-- The points of a lane that has made 45 matrix events of its tile. -/
theorem lpts_45 (F : Followed L mem0 X) (R : ComputeRef P L X) {w0 w : ℕ} (W : Warp L w0)
    {xs : ℕ → Inputs} (hsc : ScalarsRead (L := L) xs X w0) {l k N : ℕ} (hl : l < 32) :
    AllOf (PtLocal (L := L) xs w X w0 l k N 45) (pointsAt 45) :=
  And.intro (PtLocal.of_step rfl (rd_local
      (fun g d pc a bs hs => by
        obtain ⟨s, dw, dp, dx⟩ := d
        cases hs
        rw [next_matrixLoad_17])
      (pts_mem (ip := 1) rfl))) <|
  And.intro (PtLocal.of_move (fun d e hσ he hok =>
      mx_event F (j := 17) (cert_code% 2249) rfl rfl rfl rfl rfl hσ he hok)) <|
  True.intro

/-- The points of a lane that has made 46 matrix events of its tile. -/
theorem lpts_46 (F : Followed L mem0 X) (R : ComputeRef P L X) {w0 w : ℕ} (W : Warp L w0)
    {xs : ℕ → Inputs} (hsc : ScalarsRead (L := L) xs X w0) {l k N : ℕ} (hl : l < 32) :
    AllOf (PtLocal (L := L) xs w X w0 l k N 46) (pointsAt 46) :=
  And.intro (PtLocal.of_step rfl (rd_local
      (fun g d pc a bs hs => by
        obtain ⟨s, dw, dp, dx⟩ := d
        cases hs
        rw [next_matrixLoad_18])
      (pts_mem (ip := 1) rfl))) <|
  And.intro (PtLocal.of_move (fun d e hσ he hok =>
      mx_event F (j := 18) (cert_code% 2250) rfl rfl rfl rfl rfl hσ he hok)) <|
  True.intro

/-- The points of a lane that has made 47 matrix events of its tile. -/
theorem lpts_47 (F : Followed L mem0 X) (R : ComputeRef P L X) {w0 w : ℕ} (W : Warp L w0)
    {xs : ℕ → Inputs} (hsc : ScalarsRead (L := L) xs X w0) {l k N : ℕ} (hl : l < 32) :
    AllOf (PtLocal (L := L) xs w X w0 l k N 47) (pointsAt 47) :=
  And.intro (PtLocal.of_mma (fun d e hσ he hok =>
      mma_local F R W (jj := 28) rfl (cert_code% 2251) rfl rfl rfl
        (a0 := 1284) (a1 := 1285) (a2 := 1286) (a3 := 1287) (b0 := 1315) (b1 := 1316) (c0 := 1317)
        (c1 := 1318) (c2 := 1319) (c3 := 1320) rfl (by kernel_rfl)
        (A := .keyBlock .kd 3) (B := .stateBlock 1 0 3) (C := some (.project .kd 1 0 3))
        (by kernel_rfl) hl hσ he hok)) <|
  True.intro

/-- The points of a lane that has made 48 matrix events of its tile. -/
theorem lpts_48 (F : Followed L mem0 X) (R : ComputeRef P L X) {w0 w : ℕ} (W : Warp L w0)
    {xs : ℕ → Inputs} (hsc : ScalarsRead (L := L) xs X w0) {l k N : ℕ} (hl : l < 32) :
    AllOf (PtLocal (L := L) xs w X w0 l k N 48) (pointsAt 48) :=
  And.intro (PtLocal.of_mma (fun d e hσ he hok =>
      mma_local F R W (jj := 29) rfl (cert_code% 2252) rfl rfl rfl
        (a0 := 1284) (a1 := 1285) (a2 := 1286) (a3 := 1287) (b0 := 1321) (b1 := 1322) (c0 := 1323)
        (c1 := 1324) (c2 := 1325) (c3 := 1326) rfl (by kernel_rfl)
        (A := .keyBlock .kd 3) (B := .stateBlock 1 1 3) (C := some (.project .kd 1 1 3))
        (by kernel_rfl) hl hσ he hok)) <|
  True.intro

/-- The points of a lane that has made 49 matrix events of its tile. -/
theorem lpts_49 (F : Followed L mem0 X) (R : ComputeRef P L X) {w0 w : ℕ} (W : Warp L w0)
    {xs : ℕ → Inputs} (hsc : ScalarsRead (L := L) xs X w0) {l k N : ℕ} (hl : l < 32) :
    AllOf (PtLocal (L := L) xs w X w0 l k N 49) (pointsAt 49) :=
  And.intro (PtLocal.of_mma (fun d e hσ he hok =>
      mma_local F R W (jj := 30) rfl (cert_code% 2253) rfl rfl rfl
        (a0 := 1300) (a1 := 1301) (a2 := 1302) (a3 := 1303) (b0 := 1315) (b1 := 1316) (c0 := 1327)
        (c1 := 1328) (c2 := 1329) (c3 := 1330) rfl (by kernel_rfl)
        (A := .keyBlock .qd 3) (B := .stateBlock 1 0 3) (C := some (.project .qd 1 0 3))
        (by kernel_rfl) hl hσ he hok)) <|
  True.intro

/-- The points of a lane that has made 50 matrix events of its tile. -/
theorem lpts_50 (F : Followed L mem0 X) (R : ComputeRef P L X) {w0 w : ℕ} (W : Warp L w0)
    {xs : ℕ → Inputs} (hsc : ScalarsRead (L := L) xs X w0) {l k N : ℕ} (hl : l < 32) :
    AllOf (PtLocal (L := L) xs w X w0 l k N 50) (pointsAt 50) :=
  And.intro (PtLocal.of_mma (fun d e hσ he hok =>
      mma_local F R W (jj := 31) rfl (cert_code% 2254) rfl rfl rfl
        (a0 := 1300) (a1 := 1301) (a2 := 1302) (a3 := 1303) (b0 := 1321) (b1 := 1322) (c0 := 1331)
        (c1 := 1332) (c2 := 1333) (c3 := 1334) rfl (by kernel_rfl)
        (A := .keyBlock .qd 3) (B := .stateBlock 1 1 3) (C := some (.project .qd 1 1 3))
        (by kernel_rfl) hl hσ he hok)) <|
  True.intro

/-- The points of a lane that has made 51 matrix events of its tile. -/
theorem lpts_51 (F : Followed L mem0 X) (R : ComputeRef P L X) {w0 w : ℕ} (W : Warp L w0)
    {xs : ℕ → Inputs} (hsc : ScalarsRead (L := L) xs X w0) {l k N : ℕ} (hl : l < 32) :
    AllOf (PtLocal (L := L) xs w X w0 l k N 51) (pointsAt 51) :=
  And.intro (PtLocal.of_step rfl (rd_local
      (fun g d pc a bs hs => by
        obtain ⟨s, dw, dp, dx⟩ := d
        cases hs
        rw [next_matrixLoad_19])
      (pts_mem (ip := 1) rfl))) <|
  And.intro (PtLocal.of_move (fun d e hσ he hok =>
      mx_event F (j := 19) (cert_code% 2255) rfl rfl rfl rfl rfl hσ he hok)) <|
  True.intro

/-- The points of a lane that has made 52 matrix events of its tile. -/
theorem lpts_52 (F : Followed L mem0 X) (R : ComputeRef P L X) {w0 w : ℕ} (W : Warp L w0)
    {xs : ℕ → Inputs} (hsc : ScalarsRead (L := L) xs X w0) {l k N : ℕ} (hl : l < 32) :
    AllOf (PtLocal (L := L) xs w X w0 l k N 52) (pointsAt 52) :=
  And.intro (PtLocal.of_mma (fun d e hσ he hok =>
      mma_local F R W (jj := 32) rfl (cert_code% 2256) rfl rfl rfl
        (a0 := 1335) (a1 := 1336) (a2 := 1337) (a3 := 1338) (b0 := 1339) (b1 := 1340) (c0 := 1341)
        (c1 := 1342) (c2 := 1343) (c3 := 1344) rfl (by kernel_rfl)
        (A := .keyBlock .kd 4) (B := .stateBlock 0 0 4) (C := some (.project .kd 0 0 4))
        (by kernel_rfl) hl hσ he hok)) <|
  True.intro

/-- The points of a lane that has made 53 matrix events of its tile. -/
theorem lpts_53 (F : Followed L mem0 X) (R : ComputeRef P L X) {w0 w : ℕ} (W : Warp L w0)
    {xs : ℕ → Inputs} (hsc : ScalarsRead (L := L) xs X w0) {l k N : ℕ} (hl : l < 32) :
    AllOf (PtLocal (L := L) xs w X w0 l k N 53) (pointsAt 53) :=
  And.intro (PtLocal.of_mma (fun d e hσ he hok =>
      mma_local F R W (jj := 33) rfl (cert_code% 2257) rfl rfl rfl
        (a0 := 1335) (a1 := 1336) (a2 := 1337) (a3 := 1338) (b0 := 1345) (b1 := 1346) (c0 := 1347)
        (c1 := 1348) (c2 := 1349) (c3 := 1350) rfl (by kernel_rfl)
        (A := .keyBlock .kd 4) (B := .stateBlock 0 1 4) (C := some (.project .kd 0 1 4))
        (by kernel_rfl) hl hσ he hok)) <|
  True.intro

/-- The points of a lane that has made 54 matrix events of its tile. -/
theorem lpts_54 (F : Followed L mem0 X) (R : ComputeRef P L X) {w0 w : ℕ} (W : Warp L w0)
    {xs : ℕ → Inputs} (hsc : ScalarsRead (L := L) xs X w0) {l k N : ℕ} (hl : l < 32) :
    AllOf (PtLocal (L := L) xs w X w0 l k N 54) (pointsAt 54) :=
  And.intro (PtLocal.of_mma (fun d e hσ he hok =>
      mma_local F R W (jj := 34) rfl (cert_code% 2258) rfl rfl rfl
        (a0 := 1351) (a1 := 1352) (a2 := 1353) (a3 := 1354) (b0 := 1339) (b1 := 1340) (c0 := 1355)
        (c1 := 1356) (c2 := 1357) (c3 := 1358) rfl (by kernel_rfl)
        (A := .keyBlock .qd 4) (B := .stateBlock 0 0 4) (C := some (.project .qd 0 0 4))
        (by kernel_rfl) hl hσ he hok)) <|
  True.intro

/-- The points of a lane that has made 55 matrix events of its tile. -/
theorem lpts_55 (F : Followed L mem0 X) (R : ComputeRef P L X) {w0 w : ℕ} (W : Warp L w0)
    {xs : ℕ → Inputs} (hsc : ScalarsRead (L := L) xs X w0) {l k N : ℕ} (hl : l < 32) :
    AllOf (PtLocal (L := L) xs w X w0 l k N 55) (pointsAt 55) :=
  And.intro (PtLocal.of_mma (fun d e hσ he hok =>
      mma_local F R W (jj := 35) rfl (cert_code% 2259) rfl rfl rfl
        (a0 := 1351) (a1 := 1352) (a2 := 1353) (a3 := 1354) (b0 := 1345) (b1 := 1346) (c0 := 1359)
        (c1 := 1360) (c2 := 1361) (c3 := 1362) rfl (by kernel_rfl)
        (A := .keyBlock .qd 4) (B := .stateBlock 0 1 4) (C := some (.project .qd 0 1 4))
        (by kernel_rfl) hl hσ he hok)) <|
  True.intro

/-- The points of a lane that has made 56 matrix events of its tile. -/
theorem lpts_56 (F : Followed L mem0 X) (R : ComputeRef P L X) {w0 w : ℕ} (W : Warp L w0)
    {xs : ℕ → Inputs} (hsc : ScalarsRead (L := L) xs X w0) {l k N : ℕ} (hl : l < 32) :
    AllOf (PtLocal (L := L) xs w X w0 l k N 56) (pointsAt 56) :=
  And.intro (PtLocal.of_step rfl (rd_local
      (fun g d pc a bs hs => by
        obtain ⟨s, dw, dp, dx⟩ := d
        cases hs
        rw [next_matrixLoad_20])
      (pts_mem (ip := 1) rfl))) <|
  And.intro (PtLocal.of_move (fun d e hσ he hok =>
      mx_event F (j := 20) (cert_code% 2261) rfl rfl rfl rfl rfl hσ he hok)) <|
  True.intro

/-- The points of a lane that has made 57 matrix events of its tile. -/
theorem lpts_57 (F : Followed L mem0 X) (R : ComputeRef P L X) {w0 w : ℕ} (W : Warp L w0)
    {xs : ℕ → Inputs} (hsc : ScalarsRead (L := L) xs X w0) {l k N : ℕ} (hl : l < 32) :
    AllOf (PtLocal (L := L) xs w X w0 l k N 57) (pointsAt 57) :=
  And.intro (PtLocal.of_step rfl (rd_local
      (fun g d pc a bs hs => by
        obtain ⟨s, dw, dp, dx⟩ := d
        cases hs
        rw [next_matrixLoad_21])
      (pts_mem (ip := 1) rfl))) <|
  And.intro (PtLocal.of_move (fun d e hσ he hok =>
      mx_event F (j := 21) (cert_code% 2263) rfl rfl rfl rfl rfl hσ he hok)) <|
  True.intro

/-- The points of a lane that has made 58 matrix events of its tile. -/
theorem lpts_58 (F : Followed L mem0 X) (R : ComputeRef P L X) {w0 w : ℕ} (W : Warp L w0)
    {xs : ℕ → Inputs} (hsc : ScalarsRead (L := L) xs X w0) {l k N : ℕ} (hl : l < 32) :
    AllOf (PtLocal (L := L) xs w X w0 l k N 58) (pointsAt 58) :=
  And.intro (PtLocal.of_step rfl (rd_local
      (fun g d pc a bs hs => by
        obtain ⟨s, dw, dp, dx⟩ := d
        cases hs
        rw [next_matrixLoad_22])
      (pts_mem (ip := 1) rfl))) <|
  And.intro (PtLocal.of_move (fun d e hσ he hok =>
      mx_event F (j := 22) (cert_code% 2264) rfl rfl rfl rfl rfl hσ he hok)) <|
  True.intro

/-- The points of a lane that has made 59 matrix events of its tile. -/
theorem lpts_59 (F : Followed L mem0 X) (R : ComputeRef P L X) {w0 w : ℕ} (W : Warp L w0)
    {xs : ℕ → Inputs} (hsc : ScalarsRead (L := L) xs X w0) {l k N : ℕ} (hl : l < 32) :
    AllOf (PtLocal (L := L) xs w X w0 l k N 59) (pointsAt 59) :=
  And.intro (PtLocal.of_mma (fun d e hσ he hok =>
      mma_local F R W (jj := 36) rfl (cert_code% 2265) rfl rfl rfl
        (a0 := 1335) (a1 := 1336) (a2 := 1337) (a3 := 1338) (b0 := 1366) (b1 := 1367) (c0 := 1368)
        (c1 := 1369) (c2 := 1370) (c3 := 1371) rfl (by kernel_rfl)
        (A := .keyBlock .kd 4) (B := .stateBlock 1 0 4) (C := some (.project .kd 1 0 4))
        (by kernel_rfl) hl hσ he hok)) <|
  True.intro

/-- The points of a lane that has made 60 matrix events of its tile. -/
theorem lpts_60 (F : Followed L mem0 X) (R : ComputeRef P L X) {w0 w : ℕ} (W : Warp L w0)
    {xs : ℕ → Inputs} (hsc : ScalarsRead (L := L) xs X w0) {l k N : ℕ} (hl : l < 32) :
    AllOf (PtLocal (L := L) xs w X w0 l k N 60) (pointsAt 60) :=
  And.intro (PtLocal.of_mma (fun d e hσ he hok =>
      mma_local F R W (jj := 37) rfl (cert_code% 2266) rfl rfl rfl
        (a0 := 1335) (a1 := 1336) (a2 := 1337) (a3 := 1338) (b0 := 1372) (b1 := 1373) (c0 := 1374)
        (c1 := 1375) (c2 := 1376) (c3 := 1377) rfl (by kernel_rfl)
        (A := .keyBlock .kd 4) (B := .stateBlock 1 1 4) (C := some (.project .kd 1 1 4))
        (by kernel_rfl) hl hσ he hok)) <|
  True.intro

/-- The points of a lane that has made 61 matrix events of its tile. -/
theorem lpts_61 (F : Followed L mem0 X) (R : ComputeRef P L X) {w0 w : ℕ} (W : Warp L w0)
    {xs : ℕ → Inputs} (hsc : ScalarsRead (L := L) xs X w0) {l k N : ℕ} (hl : l < 32) :
    AllOf (PtLocal (L := L) xs w X w0 l k N 61) (pointsAt 61) :=
  And.intro (PtLocal.of_mma (fun d e hσ he hok =>
      mma_local F R W (jj := 38) rfl (cert_code% 2267) rfl rfl rfl
        (a0 := 1351) (a1 := 1352) (a2 := 1353) (a3 := 1354) (b0 := 1366) (b1 := 1367) (c0 := 1378)
        (c1 := 1379) (c2 := 1380) (c3 := 1381) rfl (by kernel_rfl)
        (A := .keyBlock .qd 4) (B := .stateBlock 1 0 4) (C := some (.project .qd 1 0 4))
        (by kernel_rfl) hl hσ he hok)) <|
  True.intro

/-- The points of a lane that has made 62 matrix events of its tile. -/
theorem lpts_62 (F : Followed L mem0 X) (R : ComputeRef P L X) {w0 w : ℕ} (W : Warp L w0)
    {xs : ℕ → Inputs} (hsc : ScalarsRead (L := L) xs X w0) {l k N : ℕ} (hl : l < 32) :
    AllOf (PtLocal (L := L) xs w X w0 l k N 62) (pointsAt 62) :=
  And.intro (PtLocal.of_mma (fun d e hσ he hok =>
      mma_local F R W (jj := 39) rfl (cert_code% 2268) rfl rfl rfl
        (a0 := 1351) (a1 := 1352) (a2 := 1353) (a3 := 1354) (b0 := 1372) (b1 := 1373) (c0 := 1382)
        (c1 := 1383) (c2 := 1384) (c3 := 1385) rfl (by kernel_rfl)
        (A := .keyBlock .qd 4) (B := .stateBlock 1 1 4) (C := some (.project .qd 1 1 4))
        (by kernel_rfl) hl hσ he hok)) <|
  True.intro

/-- The points of a lane that has made 63 matrix events of its tile. -/
theorem lpts_63 (F : Followed L mem0 X) (R : ComputeRef P L X) {w0 w : ℕ} (W : Warp L w0)
    {xs : ℕ → Inputs} (hsc : ScalarsRead (L := L) xs X w0) {l k N : ℕ} (hl : l < 32) :
    AllOf (PtLocal (L := L) xs w X w0 l k N 63) (pointsAt 63) :=
  And.intro (PtLocal.of_step rfl (rd_local
      (fun g d pc a bs hs => by
        obtain ⟨s, dw, dp, dx⟩ := d
        cases hs
        rw [next_matrixLoad_23])
      (pts_mem (ip := 1) rfl))) <|
  And.intro (PtLocal.of_move (fun d e hσ he hok =>
      mx_event F (j := 23) (cert_code% 2269) rfl rfl rfl rfl rfl hσ he hok)) <|
  True.intro

/-- The points of a lane that has made 64 matrix events of its tile. -/
theorem lpts_64 (F : Followed L mem0 X) (R : ComputeRef P L X) {w0 w : ℕ} (W : Warp L w0)
    {xs : ℕ → Inputs} (hsc : ScalarsRead (L := L) xs X w0) {l k N : ℕ} (hl : l < 32) :
    AllOf (PtLocal (L := L) xs w X w0 l k N 64) (pointsAt 64) :=
  And.intro (PtLocal.of_mma (fun d e hσ he hok =>
      mma_local F R W (jj := 40) rfl (cert_code% 2270) rfl rfl rfl
        (a0 := 1386) (a1 := 1387) (a2 := 1388) (a3 := 1389) (b0 := 1390) (b1 := 1391) (c0 := 1392)
        (c1 := 1393) (c2 := 1394) (c3 := 1395) rfl (by kernel_rfl)
        (A := .keyBlock .kd 5) (B := .stateBlock 0 0 5) (C := some (.project .kd 0 0 5))
        (by kernel_rfl) hl hσ he hok)) <|
  True.intro

/-- The points of a lane that has made 65 matrix events of its tile. -/
theorem lpts_65 (F : Followed L mem0 X) (R : ComputeRef P L X) {w0 w : ℕ} (W : Warp L w0)
    {xs : ℕ → Inputs} (hsc : ScalarsRead (L := L) xs X w0) {l k N : ℕ} (hl : l < 32) :
    AllOf (PtLocal (L := L) xs w X w0 l k N 65) (pointsAt 65) :=
  And.intro (PtLocal.of_mma (fun d e hσ he hok =>
      mma_local F R W (jj := 41) rfl (cert_code% 2271) rfl rfl rfl
        (a0 := 1386) (a1 := 1387) (a2 := 1388) (a3 := 1389) (b0 := 1396) (b1 := 1397) (c0 := 1398)
        (c1 := 1399) (c2 := 1400) (c3 := 1401) rfl (by kernel_rfl)
        (A := .keyBlock .kd 5) (B := .stateBlock 0 1 5) (C := some (.project .kd 0 1 5))
        (by kernel_rfl) hl hσ he hok)) <|
  True.intro

/-- The points of a lane that has made 66 matrix events of its tile. -/
theorem lpts_66 (F : Followed L mem0 X) (R : ComputeRef P L X) {w0 w : ℕ} (W : Warp L w0)
    {xs : ℕ → Inputs} (hsc : ScalarsRead (L := L) xs X w0) {l k N : ℕ} (hl : l < 32) :
    AllOf (PtLocal (L := L) xs w X w0 l k N 66) (pointsAt 66) :=
  And.intro (PtLocal.of_mma (fun d e hσ he hok =>
      mma_local F R W (jj := 42) rfl (cert_code% 2272) rfl rfl rfl
        (a0 := 1402) (a1 := 1403) (a2 := 1404) (a3 := 1405) (b0 := 1390) (b1 := 1391) (c0 := 1406)
        (c1 := 1407) (c2 := 1408) (c3 := 1409) rfl (by kernel_rfl)
        (A := .keyBlock .qd 5) (B := .stateBlock 0 0 5) (C := some (.project .qd 0 0 5))
        (by kernel_rfl) hl hσ he hok)) <|
  True.intro

/-- The points of a lane that has made 67 matrix events of its tile. -/
theorem lpts_67 (F : Followed L mem0 X) (R : ComputeRef P L X) {w0 w : ℕ} (W : Warp L w0)
    {xs : ℕ → Inputs} (hsc : ScalarsRead (L := L) xs X w0) {l k N : ℕ} (hl : l < 32) :
    AllOf (PtLocal (L := L) xs w X w0 l k N 67) (pointsAt 67) :=
  And.intro (PtLocal.of_mma (fun d e hσ he hok =>
      mma_local F R W (jj := 43) rfl (cert_code% 2273) rfl rfl rfl
        (a0 := 1402) (a1 := 1403) (a2 := 1404) (a3 := 1405) (b0 := 1396) (b1 := 1397) (c0 := 1410)
        (c1 := 1411) (c2 := 1412) (c3 := 1413) rfl (by kernel_rfl)
        (A := .keyBlock .qd 5) (B := .stateBlock 0 1 5) (C := some (.project .qd 0 1 5))
        (by kernel_rfl) hl hσ he hok)) <|
  True.intro

/-- The points of a lane that has made 68 matrix events of its tile. -/
theorem lpts_68 (F : Followed L mem0 X) (R : ComputeRef P L X) {w0 w : ℕ} (W : Warp L w0)
    {xs : ℕ → Inputs} (hsc : ScalarsRead (L := L) xs X w0) {l k N : ℕ} (hl : l < 32) :
    AllOf (PtLocal (L := L) xs w X w0 l k N 68) (pointsAt 68) :=
  And.intro (PtLocal.of_step rfl (rd_local
      (fun g d pc a bs hs => by
        obtain ⟨s, dw, dp, dx⟩ := d
        cases hs
        rw [next_matrixLoad_24])
      (pts_mem (ip := 1) rfl))) <|
  And.intro (PtLocal.of_move (fun d e hσ he hok =>
      mx_event F (j := 24) (cert_code% 2275) rfl rfl rfl rfl rfl hσ he hok)) <|
  True.intro

/-- The points of a lane that has made 69 matrix events of its tile. -/
theorem lpts_69 (F : Followed L mem0 X) (R : ComputeRef P L X) {w0 w : ℕ} (W : Warp L w0)
    {xs : ℕ → Inputs} (hsc : ScalarsRead (L := L) xs X w0) {l k N : ℕ} (hl : l < 32) :
    AllOf (PtLocal (L := L) xs w X w0 l k N 69) (pointsAt 69) :=
  And.intro (PtLocal.of_step rfl (rd_local
      (fun g d pc a bs hs => by
        obtain ⟨s, dw, dp, dx⟩ := d
        cases hs
        rw [next_matrixLoad_25])
      (pts_mem (ip := 1) rfl))) <|
  And.intro (PtLocal.of_move (fun d e hσ he hok =>
      mx_event F (j := 25) (cert_code% 2277) rfl rfl rfl rfl rfl hσ he hok)) <|
  True.intro

/-- The points of a lane that has made 70 matrix events of its tile. -/
theorem lpts_70 (F : Followed L mem0 X) (R : ComputeRef P L X) {w0 w : ℕ} (W : Warp L w0)
    {xs : ℕ → Inputs} (hsc : ScalarsRead (L := L) xs X w0) {l k N : ℕ} (hl : l < 32) :
    AllOf (PtLocal (L := L) xs w X w0 l k N 70) (pointsAt 70) :=
  And.intro (PtLocal.of_step rfl (rd_local
      (fun g d pc a bs hs => by
        obtain ⟨s, dw, dp, dx⟩ := d
        cases hs
        rw [next_matrixLoad_26])
      (pts_mem (ip := 1) rfl))) <|
  And.intro (PtLocal.of_move (fun d e hσ he hok =>
      mx_event F (j := 26) (cert_code% 2278) rfl rfl rfl rfl rfl hσ he hok)) <|
  True.intro

/-- The points of a lane that has made 71 matrix events of its tile. -/
theorem lpts_71 (F : Followed L mem0 X) (R : ComputeRef P L X) {w0 w : ℕ} (W : Warp L w0)
    {xs : ℕ → Inputs} (hsc : ScalarsRead (L := L) xs X w0) {l k N : ℕ} (hl : l < 32) :
    AllOf (PtLocal (L := L) xs w X w0 l k N 71) (pointsAt 71) :=
  And.intro (PtLocal.of_mma (fun d e hσ he hok =>
      mma_local F R W (jj := 44) rfl (cert_code% 2279) rfl rfl rfl
        (a0 := 1386) (a1 := 1387) (a2 := 1388) (a3 := 1389) (b0 := 1417) (b1 := 1418) (c0 := 1419)
        (c1 := 1420) (c2 := 1421) (c3 := 1422) rfl (by kernel_rfl)
        (A := .keyBlock .kd 5) (B := .stateBlock 1 0 5) (C := some (.project .kd 1 0 5))
        (by kernel_rfl) hl hσ he hok)) <|
  True.intro

/-- The points of a lane that has made 72 matrix events of its tile. -/
theorem lpts_72 (F : Followed L mem0 X) (R : ComputeRef P L X) {w0 w : ℕ} (W : Warp L w0)
    {xs : ℕ → Inputs} (hsc : ScalarsRead (L := L) xs X w0) {l k N : ℕ} (hl : l < 32) :
    AllOf (PtLocal (L := L) xs w X w0 l k N 72) (pointsAt 72) :=
  And.intro (PtLocal.of_mma (fun d e hσ he hok =>
      mma_local F R W (jj := 45) rfl (cert_code% 2280) rfl rfl rfl
        (a0 := 1386) (a1 := 1387) (a2 := 1388) (a3 := 1389) (b0 := 1423) (b1 := 1424) (c0 := 1425)
        (c1 := 1426) (c2 := 1427) (c3 := 1428) rfl (by kernel_rfl)
        (A := .keyBlock .kd 5) (B := .stateBlock 1 1 5) (C := some (.project .kd 1 1 5))
        (by kernel_rfl) hl hσ he hok)) <|
  True.intro

/-- The points of a lane that has made 73 matrix events of its tile. -/
theorem lpts_73 (F : Followed L mem0 X) (R : ComputeRef P L X) {w0 w : ℕ} (W : Warp L w0)
    {xs : ℕ → Inputs} (hsc : ScalarsRead (L := L) xs X w0) {l k N : ℕ} (hl : l < 32) :
    AllOf (PtLocal (L := L) xs w X w0 l k N 73) (pointsAt 73) :=
  And.intro (PtLocal.of_mma (fun d e hσ he hok =>
      mma_local F R W (jj := 46) rfl (cert_code% 2281) rfl rfl rfl
        (a0 := 1402) (a1 := 1403) (a2 := 1404) (a3 := 1405) (b0 := 1417) (b1 := 1418) (c0 := 1429)
        (c1 := 1430) (c2 := 1431) (c3 := 1432) rfl (by kernel_rfl)
        (A := .keyBlock .qd 5) (B := .stateBlock 1 0 5) (C := some (.project .qd 1 0 5))
        (by kernel_rfl) hl hσ he hok)) <|
  True.intro

/-- The points of a lane that has made 74 matrix events of its tile. -/
theorem lpts_74 (F : Followed L mem0 X) (R : ComputeRef P L X) {w0 w : ℕ} (W : Warp L w0)
    {xs : ℕ → Inputs} (hsc : ScalarsRead (L := L) xs X w0) {l k N : ℕ} (hl : l < 32) :
    AllOf (PtLocal (L := L) xs w X w0 l k N 74) (pointsAt 74) :=
  And.intro (PtLocal.of_mma (fun d e hσ he hok =>
      mma_local F R W (jj := 47) rfl (cert_code% 2282) rfl rfl rfl
        (a0 := 1402) (a1 := 1403) (a2 := 1404) (a3 := 1405) (b0 := 1423) (b1 := 1424) (c0 := 1433)
        (c1 := 1434) (c2 := 1435) (c3 := 1436) rfl (by kernel_rfl)
        (A := .keyBlock .qd 5) (B := .stateBlock 1 1 5) (C := some (.project .qd 1 1 5))
        (by kernel_rfl) hl hσ he hok)) <|
  True.intro

/-- The points of a lane that has made 75 matrix events of its tile. -/
theorem lpts_75 (F : Followed L mem0 X) (R : ComputeRef P L X) {w0 w : ℕ} (W : Warp L w0)
    {xs : ℕ → Inputs} (hsc : ScalarsRead (L := L) xs X w0) {l k N : ℕ} (hl : l < 32) :
    AllOf (PtLocal (L := L) xs w X w0 l k N 75) (pointsAt 75) :=
  And.intro (PtLocal.of_step rfl (rd_local
      (fun g d pc a bs hs => by
        obtain ⟨s, dw, dp, dx⟩ := d
        cases hs
        rw [next_matrixLoad_27])
      (pts_mem (ip := 1) rfl))) <|
  And.intro (PtLocal.of_move (fun d e hσ he hok =>
      mx_event F (j := 27) (cert_code% 2283) rfl rfl rfl rfl rfl hσ he hok)) <|
  True.intro

/-- The points of a lane that has made 76 matrix events of its tile. -/
theorem lpts_76 (F : Followed L mem0 X) (R : ComputeRef P L X) {w0 w : ℕ} (W : Warp L w0)
    {xs : ℕ → Inputs} (hsc : ScalarsRead (L := L) xs X w0) {l k N : ℕ} (hl : l < 32) :
    AllOf (PtLocal (L := L) xs w X w0 l k N 76) (pointsAt 76) :=
  And.intro (PtLocal.of_mma (fun d e hσ he hok =>
      mma_local F R W (jj := 48) rfl (cert_code% 2284) rfl rfl rfl
        (a0 := 1437) (a1 := 1438) (a2 := 1439) (a3 := 1440) (b0 := 1441) (b1 := 1442) (c0 := 1443)
        (c1 := 1444) (c2 := 1445) (c3 := 1446) rfl (by kernel_rfl)
        (A := .keyBlock .kd 6) (B := .stateBlock 0 0 6) (C := some (.project .kd 0 0 6))
        (by kernel_rfl) hl hσ he hok)) <|
  True.intro

/-- The points of a lane that has made 77 matrix events of its tile. -/
theorem lpts_77 (F : Followed L mem0 X) (R : ComputeRef P L X) {w0 w : ℕ} (W : Warp L w0)
    {xs : ℕ → Inputs} (hsc : ScalarsRead (L := L) xs X w0) {l k N : ℕ} (hl : l < 32) :
    AllOf (PtLocal (L := L) xs w X w0 l k N 77) (pointsAt 77) :=
  And.intro (PtLocal.of_mma (fun d e hσ he hok =>
      mma_local F R W (jj := 49) rfl (cert_code% 2285) rfl rfl rfl
        (a0 := 1437) (a1 := 1438) (a2 := 1439) (a3 := 1440) (b0 := 1447) (b1 := 1448) (c0 := 1449)
        (c1 := 1450) (c2 := 1451) (c3 := 1452) rfl (by kernel_rfl)
        (A := .keyBlock .kd 6) (B := .stateBlock 0 1 6) (C := some (.project .kd 0 1 6))
        (by kernel_rfl) hl hσ he hok)) <|
  True.intro

/-- The points of a lane that has made 78 matrix events of its tile. -/
theorem lpts_78 (F : Followed L mem0 X) (R : ComputeRef P L X) {w0 w : ℕ} (W : Warp L w0)
    {xs : ℕ → Inputs} (hsc : ScalarsRead (L := L) xs X w0) {l k N : ℕ} (hl : l < 32) :
    AllOf (PtLocal (L := L) xs w X w0 l k N 78) (pointsAt 78) :=
  And.intro (PtLocal.of_mma (fun d e hσ he hok =>
      mma_local F R W (jj := 50) rfl (cert_code% 2286) rfl rfl rfl
        (a0 := 1453) (a1 := 1454) (a2 := 1455) (a3 := 1456) (b0 := 1441) (b1 := 1442) (c0 := 1457)
        (c1 := 1458) (c2 := 1459) (c3 := 1460) rfl (by kernel_rfl)
        (A := .keyBlock .qd 6) (B := .stateBlock 0 0 6) (C := some (.project .qd 0 0 6))
        (by kernel_rfl) hl hσ he hok)) <|
  True.intro

/-- The points of a lane that has made 79 matrix events of its tile. -/
theorem lpts_79 (F : Followed L mem0 X) (R : ComputeRef P L X) {w0 w : ℕ} (W : Warp L w0)
    {xs : ℕ → Inputs} (hsc : ScalarsRead (L := L) xs X w0) {l k N : ℕ} (hl : l < 32) :
    AllOf (PtLocal (L := L) xs w X w0 l k N 79) (pointsAt 79) :=
  And.intro (PtLocal.of_mma (fun d e hσ he hok =>
      mma_local F R W (jj := 51) rfl (cert_code% 2287) rfl rfl rfl
        (a0 := 1453) (a1 := 1454) (a2 := 1455) (a3 := 1456) (b0 := 1447) (b1 := 1448) (c0 := 1461)
        (c1 := 1462) (c2 := 1463) (c3 := 1464) rfl (by kernel_rfl)
        (A := .keyBlock .qd 6) (B := .stateBlock 0 1 6) (C := some (.project .qd 0 1 6))
        (by kernel_rfl) hl hσ he hok)) <|
  True.intro

/-- The points of a lane that has made 80 matrix events of its tile. -/
theorem lpts_80 (F : Followed L mem0 X) (R : ComputeRef P L X) {w0 w : ℕ} (W : Warp L w0)
    {xs : ℕ → Inputs} (hsc : ScalarsRead (L := L) xs X w0) {l k N : ℕ} (hl : l < 32) :
    AllOf (PtLocal (L := L) xs w X w0 l k N 80) (pointsAt 80) :=
  And.intro (PtLocal.of_step rfl (rd_local
      (fun g d pc a bs hs => by
        obtain ⟨s, dw, dp, dx⟩ := d
        cases hs
        rw [next_matrixLoad_28])
      (pts_mem (ip := 1) rfl))) <|
  And.intro (PtLocal.of_move (fun d e hσ he hok =>
      mx_event F (j := 28) (cert_code% 2289) rfl rfl rfl rfl rfl hσ he hok)) <|
  True.intro

/-- The points of a lane that has made 81 matrix events of its tile. -/
theorem lpts_81 (F : Followed L mem0 X) (R : ComputeRef P L X) {w0 w : ℕ} (W : Warp L w0)
    {xs : ℕ → Inputs} (hsc : ScalarsRead (L := L) xs X w0) {l k N : ℕ} (hl : l < 32) :
    AllOf (PtLocal (L := L) xs w X w0 l k N 81) (pointsAt 81) :=
  And.intro (PtLocal.of_step rfl (rd_local
      (fun g d pc a bs hs => by
        obtain ⟨s, dw, dp, dx⟩ := d
        cases hs
        rw [next_matrixLoad_29])
      (pts_mem (ip := 1) rfl))) <|
  And.intro (PtLocal.of_move (fun d e hσ he hok =>
      mx_event F (j := 29) (cert_code% 2291) rfl rfl rfl rfl rfl hσ he hok)) <|
  True.intro

/-- The points of a lane that has made 82 matrix events of its tile. -/
theorem lpts_82 (F : Followed L mem0 X) (R : ComputeRef P L X) {w0 w : ℕ} (W : Warp L w0)
    {xs : ℕ → Inputs} (hsc : ScalarsRead (L := L) xs X w0) {l k N : ℕ} (hl : l < 32) :
    AllOf (PtLocal (L := L) xs w X w0 l k N 82) (pointsAt 82) :=
  And.intro (PtLocal.of_step rfl (rd_local
      (fun g d pc a bs hs => by
        obtain ⟨s, dw, dp, dx⟩ := d
        cases hs
        rw [next_matrixLoad_30])
      (pts_mem (ip := 1) rfl))) <|
  And.intro (PtLocal.of_move (fun d e hσ he hok =>
      mx_event F (j := 30) (cert_code% 2292) rfl rfl rfl rfl rfl hσ he hok)) <|
  True.intro

/-- The points of a lane that has made 83 matrix events of its tile. -/
theorem lpts_83 (F : Followed L mem0 X) (R : ComputeRef P L X) {w0 w : ℕ} (W : Warp L w0)
    {xs : ℕ → Inputs} (hsc : ScalarsRead (L := L) xs X w0) {l k N : ℕ} (hl : l < 32) :
    AllOf (PtLocal (L := L) xs w X w0 l k N 83) (pointsAt 83) :=
  And.intro (PtLocal.of_mma (fun d e hσ he hok =>
      mma_local F R W (jj := 52) rfl (cert_code% 2293) rfl rfl rfl
        (a0 := 1437) (a1 := 1438) (a2 := 1439) (a3 := 1440) (b0 := 1468) (b1 := 1469) (c0 := 1470)
        (c1 := 1471) (c2 := 1472) (c3 := 1473) rfl (by kernel_rfl)
        (A := .keyBlock .kd 6) (B := .stateBlock 1 0 6) (C := some (.project .kd 1 0 6))
        (by kernel_rfl) hl hσ he hok)) <|
  True.intro

/-- The points of a lane that has made 84 matrix events of its tile. -/
theorem lpts_84 (F : Followed L mem0 X) (R : ComputeRef P L X) {w0 w : ℕ} (W : Warp L w0)
    {xs : ℕ → Inputs} (hsc : ScalarsRead (L := L) xs X w0) {l k N : ℕ} (hl : l < 32) :
    AllOf (PtLocal (L := L) xs w X w0 l k N 84) (pointsAt 84) :=
  And.intro (PtLocal.of_mma (fun d e hσ he hok =>
      mma_local F R W (jj := 53) rfl (cert_code% 2294) rfl rfl rfl
        (a0 := 1437) (a1 := 1438) (a2 := 1439) (a3 := 1440) (b0 := 1474) (b1 := 1475) (c0 := 1476)
        (c1 := 1477) (c2 := 1478) (c3 := 1479) rfl (by kernel_rfl)
        (A := .keyBlock .kd 6) (B := .stateBlock 1 1 6) (C := some (.project .kd 1 1 6))
        (by kernel_rfl) hl hσ he hok)) <|
  True.intro

/-- The points of a lane that has made 85 matrix events of its tile. -/
theorem lpts_85 (F : Followed L mem0 X) (R : ComputeRef P L X) {w0 w : ℕ} (W : Warp L w0)
    {xs : ℕ → Inputs} (hsc : ScalarsRead (L := L) xs X w0) {l k N : ℕ} (hl : l < 32) :
    AllOf (PtLocal (L := L) xs w X w0 l k N 85) (pointsAt 85) :=
  And.intro (PtLocal.of_mma (fun d e hσ he hok =>
      mma_local F R W (jj := 54) rfl (cert_code% 2295) rfl rfl rfl
        (a0 := 1453) (a1 := 1454) (a2 := 1455) (a3 := 1456) (b0 := 1468) (b1 := 1469) (c0 := 1480)
        (c1 := 1481) (c2 := 1482) (c3 := 1483) rfl (by kernel_rfl)
        (A := .keyBlock .qd 6) (B := .stateBlock 1 0 6) (C := some (.project .qd 1 0 6))
        (by kernel_rfl) hl hσ he hok)) <|
  True.intro

/-- The points of a lane that has made 86 matrix events of its tile. -/
theorem lpts_86 (F : Followed L mem0 X) (R : ComputeRef P L X) {w0 w : ℕ} (W : Warp L w0)
    {xs : ℕ → Inputs} (hsc : ScalarsRead (L := L) xs X w0) {l k N : ℕ} (hl : l < 32) :
    AllOf (PtLocal (L := L) xs w X w0 l k N 86) (pointsAt 86) :=
  And.intro (PtLocal.of_mma (fun d e hσ he hok =>
      mma_local F R W (jj := 55) rfl (cert_code% 2296) rfl rfl rfl
        (a0 := 1453) (a1 := 1454) (a2 := 1455) (a3 := 1456) (b0 := 1474) (b1 := 1475) (c0 := 1484)
        (c1 := 1485) (c2 := 1486) (c3 := 1487) rfl (by kernel_rfl)
        (A := .keyBlock .qd 6) (B := .stateBlock 1 1 6) (C := some (.project .qd 1 1 6))
        (by kernel_rfl) hl hσ he hok)) <|
  True.intro

/-- The points of a lane that has made 87 matrix events of its tile. -/
theorem lpts_87 (F : Followed L mem0 X) (R : ComputeRef P L X) {w0 w : ℕ} (W : Warp L w0)
    {xs : ℕ → Inputs} (hsc : ScalarsRead (L := L) xs X w0) {l k N : ℕ} (hl : l < 32) :
    AllOf (PtLocal (L := L) xs w X w0 l k N 87) (pointsAt 87) :=
  And.intro (PtLocal.of_step rfl (rd_local
      (fun g d pc a bs hs => by
        obtain ⟨s, dw, dp, dx⟩ := d
        cases hs
        rw [next_matrixLoad_31])
      (pts_mem (ip := 1) rfl))) <|
  And.intro (PtLocal.of_move (fun d e hσ he hok =>
      mx_event F (j := 31) (cert_code% 2297) rfl rfl rfl rfl rfl hσ he hok)) <|
  True.intro

/-- The points of a lane that has made 88 matrix events of its tile. -/
theorem lpts_88 (F : Followed L mem0 X) (R : ComputeRef P L X) {w0 w : ℕ} (W : Warp L w0)
    {xs : ℕ → Inputs} (hsc : ScalarsRead (L := L) xs X w0) {l k N : ℕ} (hl : l < 32) :
    AllOf (PtLocal (L := L) xs w X w0 l k N 88) (pointsAt 88) :=
  And.intro (PtLocal.of_mma (fun d e hσ he hok =>
      mma_local F R W (jj := 56) rfl (cert_code% 2298) rfl rfl rfl
        (a0 := 1492) (a1 := 1493) (a2 := 1494) (a3 := 1495) (b0 := 1496) (b1 := 1497) (c0 := 1498)
        (c1 := 1499) (c2 := 1500) (c3 := 1501) rfl (by kernel_rfl)
        (A := .keyBlock .kd 7) (B := .stateBlock 0 0 7) (C := some (.project .kd 0 0 7))
        (by kernel_rfl) hl hσ he hok)) <|
  True.intro

/-- The points of a lane that has made 89 matrix events of its tile. -/
theorem lpts_89 (F : Followed L mem0 X) (R : ComputeRef P L X) {w0 w : ℕ} (W : Warp L w0)
    {xs : ℕ → Inputs} (hsc : ScalarsRead (L := L) xs X w0) {l k N : ℕ} (hl : l < 32) :
    AllOf (PtLocal (L := L) xs w X w0 l k N 89) (pointsAt 89) :=
  And.intro (PtLocal.of_mma (fun d e hσ he hok =>
      mma_local F R W (jj := 57) rfl (cert_code% 2299) rfl rfl rfl
        (a0 := 1492) (a1 := 1493) (a2 := 1494) (a3 := 1495) (b0 := 1506) (b1 := 1507) (c0 := 1508)
        (c1 := 1509) (c2 := 1510) (c3 := 1511) rfl (by kernel_rfl)
        (A := .keyBlock .kd 7) (B := .stateBlock 0 1 7) (C := some (.project .kd 0 1 7))
        (by kernel_rfl) hl hσ he hok)) <|
  True.intro

/-- The points of a lane that has made 90 matrix events of its tile. -/
theorem lpts_90 (F : Followed L mem0 X) (R : ComputeRef P L X) {w0 w : ℕ} (W : Warp L w0)
    {xs : ℕ → Inputs} (hsc : ScalarsRead (L := L) xs X w0) {l k N : ℕ} (hl : l < 32) :
    AllOf (PtLocal (L := L) xs w X w0 l k N 90) (pointsAt 90) :=
  And.intro (PtLocal.of_mma (fun d e hσ he hok =>
      mma_local F R W (jj := 58) rfl (cert_code% 2300) rfl rfl rfl
        (a0 := 1512) (a1 := 1513) (a2 := 1514) (a3 := 1515) (b0 := 1496) (b1 := 1497) (c0 := 1516)
        (c1 := 1517) (c2 := 1518) (c3 := 1519) rfl (by kernel_rfl)
        (A := .keyBlock .qd 7) (B := .stateBlock 0 0 7) (C := some (.project .qd 0 0 7))
        (by kernel_rfl) hl hσ he hok)) <|
  True.intro

/-- The points of a lane that has made 91 matrix events of its tile. -/
theorem lpts_91 (F : Followed L mem0 X) (R : ComputeRef P L X) {w0 w : ℕ} (W : Warp L w0)
    {xs : ℕ → Inputs} (hsc : ScalarsRead (L := L) xs X w0) {l k N : ℕ} (hl : l < 32) :
    AllOf (PtLocal (L := L) xs w X w0 l k N 91) (pointsAt 91) :=
  And.intro (PtLocal.of_mma (fun d e hσ he hok =>
      mma_local F R W (jj := 59) rfl (cert_code% 2301) rfl rfl rfl
        (a0 := 1512) (a1 := 1513) (a2 := 1514) (a3 := 1515) (b0 := 1506) (b1 := 1507) (c0 := 1520)
        (c1 := 1521) (c2 := 1522) (c3 := 1523) rfl (by kernel_rfl)
        (A := .keyBlock .qd 7) (B := .stateBlock 0 1 7) (C := some (.project .qd 0 1 7))
        (by kernel_rfl) hl hσ he hok)) <|
  True.intro

/-- The points of a lane that has made 92 matrix events of its tile. -/
theorem lpts_92 (F : Followed L mem0 X) (R : ComputeRef P L X) {w0 w : ℕ} (W : Warp L w0)
    {xs : ℕ → Inputs} (hsc : ScalarsRead (L := L) xs X w0) {l k N : ℕ} (hl : l < 32) :
    AllOf (PtLocal (L := L) xs w X w0 l k N 92) (pointsAt 92) :=
  And.intro (PtLocal.of_mma (fun d e hσ he hok =>
      mma_local F R W (jj := 60) rfl (cert_code% 2302) rfl rfl rfl
        (a0 := 1492) (a1 := 1493) (a2 := 1494) (a3 := 1495) (b0 := 1528) (b1 := 1529) (c0 := 1530)
        (c1 := 1531) (c2 := 1532) (c3 := 1533) rfl (by kernel_rfl)
        (A := .keyBlock .kd 7) (B := .stateBlock 1 0 7) (C := some (.project .kd 1 0 7))
        (by kernel_rfl) hl hσ he hok)) <|
  True.intro

/-- The points of a lane that has made 93 matrix events of its tile. -/
theorem lpts_93 (F : Followed L mem0 X) (R : ComputeRef P L X) {w0 w : ℕ} (W : Warp L w0)
    {xs : ℕ → Inputs} (hsc : ScalarsRead (L := L) xs X w0) {l k N : ℕ} (hl : l < 32) :
    AllOf (PtLocal (L := L) xs w X w0 l k N 93) (pointsAt 93) :=
  And.intro (PtLocal.of_mma (fun d e hσ he hok =>
      mma_local F R W (jj := 61) rfl (cert_code% 2303) rfl rfl rfl
        (a0 := 1492) (a1 := 1493) (a2 := 1494) (a3 := 1495) (b0 := 1538) (b1 := 1539) (c0 := 1540)
        (c1 := 1541) (c2 := 1542) (c3 := 1543) rfl (by kernel_rfl)
        (A := .keyBlock .kd 7) (B := .stateBlock 1 1 7) (C := some (.project .kd 1 1 7))
        (by kernel_rfl) hl hσ he hok)) <|
  True.intro

/-- The points of a lane that has made 94 matrix events of its tile. -/
theorem lpts_94 (F : Followed L mem0 X) (R : ComputeRef P L X) {w0 w : ℕ} (W : Warp L w0)
    {xs : ℕ → Inputs} (hsc : ScalarsRead (L := L) xs X w0) {l k N : ℕ} (hl : l < 32) :
    AllOf (PtLocal (L := L) xs w X w0 l k N 94) (pointsAt 94) :=
  And.intro (PtLocal.of_mma (fun d e hσ he hok =>
      mma_local F R W (jj := 62) rfl (cert_code% 2304) rfl rfl rfl
        (a0 := 1512) (a1 := 1513) (a2 := 1514) (a3 := 1515) (b0 := 1528) (b1 := 1529) (c0 := 1544)
        (c1 := 1545) (c2 := 1546) (c3 := 1547) rfl (by kernel_rfl)
        (A := .keyBlock .qd 7) (B := .stateBlock 1 0 7) (C := some (.project .qd 1 0 7))
        (by kernel_rfl) hl hσ he hok)) <|
  True.intro

/-- The points of a lane that has made 95 matrix events of its tile. -/
theorem lpts_95 (F : Followed L mem0 X) (R : ComputeRef P L X) {w0 w : ℕ} (W : Warp L w0)
    {xs : ℕ → Inputs} (hsc : ScalarsRead (L := L) xs X w0) {l k N : ℕ} (hl : l < 32) :
    AllOf (PtLocal (L := L) xs w X w0 l k N 95) (pointsAt 95) :=
  And.intro (PtLocal.of_mma (fun d e hσ he hok =>
      mma_local F R W (jj := 63) rfl (cert_code% 2305) rfl rfl rfl
        (a0 := 1512) (a1 := 1513) (a2 := 1514) (a3 := 1515) (b0 := 1538) (b1 := 1539) (c0 := 1548)
        (c1 := 1549) (c2 := 1550) (c3 := 1551) rfl (by kernel_rfl)
        (A := .keyBlock .qd 7) (B := .stateBlock 1 1 7) (C := some (.project .qd 1 1 7))
        (by kernel_rfl) hl hσ he hok)) <|
  True.intro

/-- The points of a lane that has made 96 matrix events of its tile. -/
theorem lpts_96 (F : Followed L mem0 X) (R : ComputeRef P L X) {w0 w : ℕ} (W : Warp L w0)
    {xs : ℕ → Inputs} (hsc : ScalarsRead (L := L) xs X w0) {l k N : ℕ} (hl : l < 32) :
    AllOf (PtLocal (L := L) xs w X w0 l k N 96) (pointsAt 96) :=
  And.intro (PtLocal.of_step rfl (rd_local
      (fun g d pc a bs hs => by
        obtain ⟨s, dw, dp, dx⟩ := d
        cases hs
        rw [next_matrixLoad_32])
      (pts_mem (ip := 1) rfl))) <|
  And.intro (PtLocal.of_move (fun d e hσ he hok =>
      mx_event F (j := 32) (cert_code% 2309) rfl rfl rfl rfl rfl hσ he hok)) <|
  True.intro

/-- The points of a lane that has made 97 matrix events of its tile. -/
theorem lpts_97 (F : Followed L mem0 X) (R : ComputeRef P L X) {w0 w : ℕ} (W : Warp L w0)
    {xs : ℕ → Inputs} (hsc : ScalarsRead (L := L) xs X w0) {l k N : ℕ} (hl : l < 32) :
    AllOf (PtLocal (L := L) xs w X w0 l k N 97) (pointsAt 97) :=
  And.intro (PtLocal.of_step rfl (rd_local
      (fun g d pc a bs hs => by
        obtain ⟨s, dw, dp, dx⟩ := d
        cases hs
        rw [next_matrixLoad_33])
      (pts_mem (ip := 1) rfl))) <|
  And.intro (PtLocal.of_move (fun d e hσ he hok =>
      mx_event F (j := 33) (cert_code% 2311) rfl rfl rfl rfl rfl hσ he hok)) <|
  True.intro

/-- The points of a lane that has made 98 matrix events of its tile. -/
theorem lpts_98 (F : Followed L mem0 X) (R : ComputeRef P L X) {w0 w : ℕ} (W : Warp L w0)
    {xs : ℕ → Inputs} (hsc : ScalarsRead (L := L) xs X w0) {l k N : ℕ} (hl : l < 32) :
    AllOf (PtLocal (L := L) xs w X w0 l k N 98) (pointsAt 98) :=
  And.intro (PtLocal.of_step rfl (rd_local
      (fun g d pc a bs hs => by
        obtain ⟨s, dw, dp, dx⟩ := d
        cases hs
        rw [next_matrixLoad_34])
      (pts_mem (ip := 1) rfl))) <|
  And.intro (PtLocal.of_move (fun d e hσ he hok =>
      mx_event F (j := 34) (cert_code% 2313) rfl rfl rfl rfl rfl hσ he hok)) <|
  True.intro

/-- The points of a lane that has made 99 matrix events of its tile. -/
theorem lpts_99 (F : Followed L mem0 X) (R : ComputeRef P L X) {w0 w : ℕ} (W : Warp L w0)
    {xs : ℕ → Inputs} (hsc : ScalarsRead (L := L) xs X w0) {l k N : ℕ} (hl : l < 32) :
    AllOf (PtLocal (L := L) xs w X w0 l k N 99) (pointsAt 99) :=
  And.intro (PtLocal.of_step rfl (ld_local (i := 159) (by decide) (by decide) (T := T2315)
      (r := 1949) (f := .logitZ 0) (ldf := Thread.ldVal (.zero 32) 16) (s := .logit 0)
      (by kernel_rfl)
      (fun x l bs h => ScalarSrc.logit_val w h)
      (Cd := fun d v => Run.r2316_cond (valueOf
        ⟨d.site, d.w, d.p, valueEx d.x [(1949, v)]⟩))
      (after := after_load_159)
      (fun g d pc a bs v hs hv => by
        obtain ⟨s, dw, dp, dx⟩ := d
        cases hs
        rw [next_load_159]
        simp only [hv]
        first | done | rfl)
      (M := M2316) (by kernel_rfl)
      (q' := (.ld 160, T2321)) (pts_mem (ip := 1) rfl)
      (fun x l g d v hl hM => by
        obtain ⟨hc, ho⟩ := r2316_spec hl
          (Table.holds_valueOf
            (d := ⟨d.site, d.w, d.p, valueEx d.x [(1949, v)]⟩)
            hM (by kernel_rfl))
        exact And.intro hc (And.intro rfl
          (Table.run_step hM ho
            (ks := [1952]) rfl
            (by kernel_rfl) (by kernel_rfl))))
      hsc hl)) <|
  And.intro (PtLocal.of_step rfl (ld_local (i := 160) (by decide) (by decide) (T := T2321)
      (r := 1953) (f := .logitZ 1) (ldf := Thread.ldVal (.zero 32) 16) (s := .logit 1)
      (by kernel_rfl)
      (fun x l bs h => ScalarSrc.logit_val w h)
      (Cd := fun d v => Run.r2322_cond (valueOf
        ⟨d.site, d.w, d.p, valueEx d.x [(1953, v)]⟩))
      (after := after_load_160)
      (fun g d pc a bs v hs hv => by
        obtain ⟨s, dw, dp, dx⟩ := d
        cases hs
        rw [next_load_160]
        simp only [hv]
        first | done | rfl)
      (M := M2322) (by kernel_rfl)
      (q' := (.mov 0, T2375)) (pts_mem (ip := 2) rfl)
      (fun x l g d v hl hM => by
        obtain ⟨hc, ho⟩ := r2322_spec hl
          (Table.holds_valueOf
            (d := ⟨d.site, d.w, d.p, valueEx d.x [(1953, v)]⟩)
            hM (by kernel_rfl))
        exact And.intro hc (And.intro rfl
          (Table.run_step hM ho
            (ks := [1575, 1576, 1577, 1578, 1956]) rfl
            (by kernel_rfl) (by kernel_rfl))))
      hsc hl)) <|
  And.intro (PtLocal.of_move (fun d e hσ he hok =>
      mov_event F (j := 0) rfl (cert_code% 2375) rfl rfl (dst := 1583)
        (src := 1575) rfl rfl (by kernel_rfl)
        (M := .residual 0 0) (p := 0) (by kernel_rfl) hσ he hok)) <|
  True.intro

/-- The points of a lane that has made 100 matrix events of its tile. -/
theorem lpts_100 (F : Followed L mem0 X) (R : ComputeRef P L X) {w0 w : ℕ} (W : Warp L w0)
    {xs : ℕ → Inputs} (hsc : ScalarsRead (L := L) xs X w0) {l k N : ℕ} (hl : l < 32) :
    AllOf (PtLocal (L := L) xs w X w0 l k N 100) (pointsAt 100) :=
  And.intro (PtLocal.of_move (fun d e hσ he hok =>
      mov_event F (j := 1) rfl (cert_code% 2376) rfl rfl (dst := 1584)
        (src := 1576) rfl rfl (by kernel_rfl)
        (M := .residual 0 0) (p := 1) (by kernel_rfl) hσ he hok)) <|
  True.intro

/-- The points of a lane that has made 101 matrix events of its tile. -/
theorem lpts_101 (F : Followed L mem0 X) (R : ComputeRef P L X) {w0 w : ℕ} (W : Warp L w0)
    {xs : ℕ → Inputs} (hsc : ScalarsRead (L := L) xs X w0) {l k N : ℕ} (hl : l < 32) :
    AllOf (PtLocal (L := L) xs w X w0 l k N 101) (pointsAt 101) :=
  And.intro (PtLocal.of_move (fun d e hσ he hok =>
      mov_event F (j := 2) rfl (cert_code% 2377) rfl rfl (dst := 1585)
        (src := 1577) rfl rfl (by kernel_rfl)
        (M := .residual 0 1) (p := 0) (by kernel_rfl) hσ he hok)) <|
  True.intro

/-- The points of a lane that has made 102 matrix events of its tile. -/
theorem lpts_102 (F : Followed L mem0 X) (R : ComputeRef P L X) {w0 w : ℕ} (W : Warp L w0)
    {xs : ℕ → Inputs} (hsc : ScalarsRead (L := L) xs X w0) {l k N : ℕ} (hl : l < 32) :
    AllOf (PtLocal (L := L) xs w X w0 l k N 102) (pointsAt 102) :=
  And.intro (PtLocal.of_move (fun d e hσ he hok =>
      mov_event F (j := 3) rfl (cert_code% 2378) rfl rfl (dst := 1586)
        (src := 1578) rfl rfl (by kernel_rfl)
        (M := .residual 0 1) (p := 1) (by kernel_rfl) hσ he hok)) <|
  True.intro

/-- The points of a lane that has made 103 matrix events of its tile. -/
theorem lpts_103 (F : Followed L mem0 X) (R : ComputeRef P L X) {w0 w : ℕ} (W : Warp L w0)
    {xs : ℕ → Inputs} (hsc : ScalarsRead (L := L) xs X w0) {l k N : ℕ} (hl : l < 32) :
    AllOf (PtLocal (L := L) xs w X w0 l k N 103) (pointsAt 103) :=
  And.intro (PtLocal.of_mma (fun d e hσ he hok =>
      mma_local F R W (jj := 64) rfl (cert_code% 2379) rfl rfl rfl
        (a0 := 1579) (a1 := 1580) (a2 := 1581) (a3 := 1582) (b0 := 1583) (b1 := 1584) (c0 := 1168)
        (c1 := 1168) (c2 := 1168) (c3 := 1168) rfl (by kernel_rfl)
        (A := .inv) (B := .residual 0 0) (C := none) (by kernel_rfl) hl hσ he hok)) <|
  True.intro

/-- The points of a lane that has made 104 matrix events of its tile. -/
theorem lpts_104 (F : Followed L mem0 X) (R : ComputeRef P L X) {w0 w : ℕ} (W : Warp L w0)
    {xs : ℕ → Inputs} (hsc : ScalarsRead (L := L) xs X w0) {l k N : ℕ} (hl : l < 32) :
    AllOf (PtLocal (L := L) xs w X w0 l k N 104) (pointsAt 104) :=
  And.intro (PtLocal.of_mma (fun d e hσ he hok =>
      mma_local F R W (jj := 65) rfl (cert_code% 2380) rfl rfl rfl
        (a0 := 1579) (a1 := 1580) (a2 := 1581) (a3 := 1582) (b0 := 1585) (b1 := 1586) (c0 := 1168)
        (c1 := 1168) (c2 := 1168) (c3 := 1168) rfl (by kernel_rfl)
        (A := .inv) (B := .residual 0 1) (C := none) (by kernel_rfl) hl hσ he hok)) <|
  True.intro

/-- The points of a lane that has made 105 matrix events of its tile. -/
theorem lpts_105 (F : Followed L mem0 X) (R : ComputeRef P L X) {w0 w : ℕ} (W : Warp L w0)
    {xs : ℕ → Inputs} (hsc : ScalarsRead (L := L) xs X w0) {l k N : ℕ} (hl : l < 32) :
    AllOf (PtLocal (L := L) xs w X w0 l k N 105) (pointsAt 105) :=
  And.intro (PtLocal.of_move (fun d e hσ he hok =>
      mov_event F (j := 4) rfl (cert_code% 2441) rfl rfl (dst := 1607)
        (src := 1603) rfl rfl (by kernel_rfl)
        (M := .residual 1 0) (p := 0) (by kernel_rfl) hσ he hok)) <|
  True.intro

/-- The points of a lane that has made 106 matrix events of its tile. -/
theorem lpts_106 (F : Followed L mem0 X) (R : ComputeRef P L X) {w0 w : ℕ} (W : Warp L w0)
    {xs : ℕ → Inputs} (hsc : ScalarsRead (L := L) xs X w0) {l k N : ℕ} (hl : l < 32) :
    AllOf (PtLocal (L := L) xs w X w0 l k N 106) (pointsAt 106) :=
  And.intro (PtLocal.of_move (fun d e hσ he hok =>
      mov_event F (j := 5) rfl (cert_code% 2442) rfl rfl (dst := 1608)
        (src := 1604) rfl rfl (by kernel_rfl)
        (M := .residual 1 0) (p := 1) (by kernel_rfl) hσ he hok)) <|
  True.intro

/-- The points of a lane that has made 107 matrix events of its tile. -/
theorem lpts_107 (F : Followed L mem0 X) (R : ComputeRef P L X) {w0 w : ℕ} (W : Warp L w0)
    {xs : ℕ → Inputs} (hsc : ScalarsRead (L := L) xs X w0) {l k N : ℕ} (hl : l < 32) :
    AllOf (PtLocal (L := L) xs w X w0 l k N 107) (pointsAt 107) :=
  And.intro (PtLocal.of_move (fun d e hσ he hok =>
      mov_event F (j := 6) rfl (cert_code% 2443) rfl rfl (dst := 1609)
        (src := 1605) rfl rfl (by kernel_rfl)
        (M := .residual 1 1) (p := 0) (by kernel_rfl) hσ he hok)) <|
  True.intro

/-- The points of a lane that has made 108 matrix events of its tile. -/
theorem lpts_108 (F : Followed L mem0 X) (R : ComputeRef P L X) {w0 w : ℕ} (W : Warp L w0)
    {xs : ℕ → Inputs} (hsc : ScalarsRead (L := L) xs X w0) {l k N : ℕ} (hl : l < 32) :
    AllOf (PtLocal (L := L) xs w X w0 l k N 108) (pointsAt 108) :=
  And.intro (PtLocal.of_move (fun d e hσ he hok =>
      mov_event F (j := 7) rfl (cert_code% 2444) rfl rfl (dst := 1610)
        (src := 1606) rfl rfl (by kernel_rfl)
        (M := .residual 1 1) (p := 1) (by kernel_rfl) hσ he hok)) <|
  True.intro

/-- The points of a lane that has made 109 matrix events of its tile. -/
theorem lpts_109 (F : Followed L mem0 X) (R : ComputeRef P L X) {w0 w : ℕ} (W : Warp L w0)
    {xs : ℕ → Inputs} (hsc : ScalarsRead (L := L) xs X w0) {l k N : ℕ} (hl : l < 32) :
    AllOf (PtLocal (L := L) xs w X w0 l k N 109) (pointsAt 109) :=
  And.intro (PtLocal.of_mma (fun d e hσ he hok =>
      mma_local F R W (jj := 66) rfl (cert_code% 2445) rfl rfl rfl
        (a0 := 1579) (a1 := 1580) (a2 := 1581) (a3 := 1582) (b0 := 1607) (b1 := 1608) (c0 := 1168)
        (c1 := 1168) (c2 := 1168) (c3 := 1168) rfl (by kernel_rfl)
        (A := .inv) (B := .residual 1 0) (C := none) (by kernel_rfl) hl hσ he hok)) <|
  True.intro

/-- The points of a lane that has made 110 matrix events of its tile. -/
theorem lpts_110 (F : Followed L mem0 X) (R : ComputeRef P L X) {w0 w : ℕ} (W : Warp L w0)
    {xs : ℕ → Inputs} (hsc : ScalarsRead (L := L) xs X w0) {l k N : ℕ} (hl : l < 32) :
    AllOf (PtLocal (L := L) xs w X w0 l k N 110) (pointsAt 110) :=
  And.intro (PtLocal.of_mma (fun d e hσ he hok =>
      mma_local F R W (jj := 67) rfl (cert_code% 2446) rfl rfl rfl
        (a0 := 1579) (a1 := 1580) (a2 := 1581) (a3 := 1582) (b0 := 1609) (b1 := 1610) (c0 := 1168)
        (c1 := 1168) (c2 := 1168) (c3 := 1168) rfl (by kernel_rfl)
        (A := .inv) (B := .residual 1 1) (C := none) (by kernel_rfl) hl hσ he hok)) <|
  True.intro

/-- The points of a lane that has made 111 matrix events of its tile. -/
theorem lpts_111 (F : Followed L mem0 X) (R : ComputeRef P L X) {w0 w : ℕ} (W : Warp L w0)
    {xs : ℕ → Inputs} (hsc : ScalarsRead (L := L) xs X w0) {l k N : ℕ} (hl : l < 32) :
    AllOf (PtLocal (L := L) xs w X w0 l k N 111) (pointsAt 111) :=
  And.intro (PtLocal.of_step rfl (rd_local
      (fun g d pc a bs hs => by
        obtain ⟨s, dw, dp, dx⟩ := d
        cases hs
        rw [next_matrixLoad_35])
      (pts_mem (ip := 1) rfl))) <|
  And.intro (PtLocal.of_move (fun d e hσ he hok =>
      mx_event F (j := 35) (cert_code% 2460) rfl rfl rfl rfl rfl hσ he hok)) <|
  True.intro

/-- The points of a lane that has made 112 matrix events of its tile. -/
theorem lpts_112 (F : Followed L mem0 X) (R : ComputeRef P L X) {w0 w : ℕ} (W : Warp L w0)
    {xs : ℕ → Inputs} (hsc : ScalarsRead (L := L) xs X w0) {l k N : ℕ} (hl : l < 32) :
    AllOf (PtLocal (L := L) xs w X w0 l k N 112) (pointsAt 112) :=
  And.intro (PtLocal.of_move (fun d e hσ he hok =>
      mov_event F (j := 8) rfl (cert_code% 2461) rfl rfl (dst := 1628)
        (src := 1620) rfl rfl (by kernel_rfl)
        (M := .correction 0 0) (p := 0) (by kernel_rfl) hσ he hok)) <|
  True.intro

/-- The points of a lane that has made 113 matrix events of its tile. -/
theorem lpts_113 (F : Followed L mem0 X) (R : ComputeRef P L X) {w0 w : ℕ} (W : Warp L w0)
    {xs : ℕ → Inputs} (hsc : ScalarsRead (L := L) xs X w0) {l k N : ℕ} (hl : l < 32) :
    AllOf (PtLocal (L := L) xs w X w0 l k N 113) (pointsAt 113) :=
  And.intro (PtLocal.of_move (fun d e hσ he hok =>
      mov_event F (j := 9) rfl (cert_code% 2462) rfl rfl (dst := 1629)
        (src := 1621) rfl rfl (by kernel_rfl)
        (M := .correction 0 0) (p := 1) (by kernel_rfl) hσ he hok)) <|
  True.intro

/-- The points of a lane that has made 114 matrix events of its tile. -/
theorem lpts_114 (F : Followed L mem0 X) (R : ComputeRef P L X) {w0 w : ℕ} (W : Warp L w0)
    {xs : ℕ → Inputs} (hsc : ScalarsRead (L := L) xs X w0) {l k N : ℕ} (hl : l < 32) :
    AllOf (PtLocal (L := L) xs w X w0 l k N 114) (pointsAt 114) :=
  And.intro (PtLocal.of_move (fun d e hσ he hok =>
      mov_event F (j := 10) rfl (cert_code% 2463) rfl rfl (dst := 1634)
        (src := 1622) rfl rfl (by kernel_rfl)
        (M := .correction 0 1) (p := 0) (by kernel_rfl) hσ he hok)) <|
  True.intro

/-- The points of a lane that has made 115 matrix events of its tile. -/
theorem lpts_115 (F : Followed L mem0 X) (R : ComputeRef P L X) {w0 w : ℕ} (W : Warp L w0)
    {xs : ℕ → Inputs} (hsc : ScalarsRead (L := L) xs X w0) {l k N : ℕ} (hl : l < 32) :
    AllOf (PtLocal (L := L) xs w X w0 l k N 115) (pointsAt 115) :=
  And.intro (PtLocal.of_move (fun d e hσ he hok =>
      mov_event F (j := 11) rfl (cert_code% 2464) rfl rfl (dst := 1635)
        (src := 1623) rfl rfl (by kernel_rfl)
        (M := .correction 0 1) (p := 1) (by kernel_rfl) hσ he hok)) <|
  True.intro

/-- The points of a lane that has made 116 matrix events of its tile. -/
theorem lpts_116 (F : Followed L mem0 X) (R : ComputeRef P L X) {w0 w : ℕ} (W : Warp L w0)
    {xs : ℕ → Inputs} (hsc : ScalarsRead (L := L) xs X w0) {l k N : ℕ} (hl : l < 32) :
    AllOf (PtLocal (L := L) xs w X w0 l k N 116) (pointsAt 116) :=
  And.intro (PtLocal.of_mma (fun d e hσ he hok =>
      mma_local F R W (jj := 68) rfl (cert_code% 2465) rfl rfl rfl
        (a0 := 1624) (a1 := 1625) (a2 := 1626) (a3 := 1627) (b0 := 1628) (b1 := 1629) (c0 := 1630)
        (c1 := 1631) (c2 := 1632) (c3 := 1633) rfl (by kernel_rfl)
        (A := .mqk) (B := .correction 0 0) (C := some (.project .qd 0 0 8)) (by kernel_rfl) hl hσ
        he hok)) <|
  True.intro

/-- The points of a lane that has made 117 matrix events of its tile. -/
theorem lpts_117 (F : Followed L mem0 X) (R : ComputeRef P L X) {w0 w : ℕ} (W : Warp L w0)
    {xs : ℕ → Inputs} (hsc : ScalarsRead (L := L) xs X w0) {l k N : ℕ} (hl : l < 32) :
    AllOf (PtLocal (L := L) xs w X w0 l k N 117) (pointsAt 117) :=
  And.intro (PtLocal.of_mma (fun d e hσ he hok =>
      mma_local F R W (jj := 69) rfl (cert_code% 2466) rfl rfl rfl
        (a0 := 1624) (a1 := 1625) (a2 := 1626) (a3 := 1627) (b0 := 1634) (b1 := 1635) (c0 := 1636)
        (c1 := 1637) (c2 := 1638) (c3 := 1639) rfl (by kernel_rfl)
        (A := .mqk) (B := .correction 0 1) (C := some (.project .qd 0 1 8)) (by kernel_rfl) hl hσ
        he hok)) <|
  True.intro

/-- The points of a lane that has made 118 matrix events of its tile. -/
theorem lpts_118 (F : Followed L mem0 X) (R : ComputeRef P L X) {w0 w : ℕ} (W : Warp L w0)
    {xs : ℕ → Inputs} (hsc : ScalarsRead (L := L) xs X w0) {l k N : ℕ} (hl : l < 32) :
    AllOf (PtLocal (L := L) xs w X w0 l k N 118) (pointsAt 118) :=
  And.intro (PtLocal.of_move (fun d e hσ he hok =>
      mov_event F (j := 12) rfl (cert_code% 2479) rfl rfl (dst := 1652)
        (src := 1648) rfl rfl (by kernel_rfl)
        (M := .correction 1 0) (p := 0) (by kernel_rfl) hσ he hok)) <|
  True.intro

/-- The points of a lane that has made 119 matrix events of its tile. -/
theorem lpts_119 (F : Followed L mem0 X) (R : ComputeRef P L X) {w0 w : ℕ} (W : Warp L w0)
    {xs : ℕ → Inputs} (hsc : ScalarsRead (L := L) xs X w0) {l k N : ℕ} (hl : l < 32) :
    AllOf (PtLocal (L := L) xs w X w0 l k N 119) (pointsAt 119) :=
  And.intro (PtLocal.of_move (fun d e hσ he hok =>
      mov_event F (j := 13) rfl (cert_code% 2480) rfl rfl (dst := 1653)
        (src := 1649) rfl rfl (by kernel_rfl)
        (M := .correction 1 0) (p := 1) (by kernel_rfl) hσ he hok)) <|
  True.intro

/-- The points of a lane that has made 120 matrix events of its tile. -/
theorem lpts_120 (F : Followed L mem0 X) (R : ComputeRef P L X) {w0 w : ℕ} (W : Warp L w0)
    {xs : ℕ → Inputs} (hsc : ScalarsRead (L := L) xs X w0) {l k N : ℕ} (hl : l < 32) :
    AllOf (PtLocal (L := L) xs w X w0 l k N 120) (pointsAt 120) :=
  And.intro (PtLocal.of_move (fun d e hσ he hok =>
      mov_event F (j := 14) rfl (cert_code% 2481) rfl rfl (dst := 1658)
        (src := 1650) rfl rfl (by kernel_rfl)
        (M := .correction 1 1) (p := 0) (by kernel_rfl) hσ he hok)) <|
  True.intro

/-- The points of a lane that has made 121 matrix events of its tile. -/
theorem lpts_121 (F : Followed L mem0 X) (R : ComputeRef P L X) {w0 w : ℕ} (W : Warp L w0)
    {xs : ℕ → Inputs} (hsc : ScalarsRead (L := L) xs X w0) {l k N : ℕ} (hl : l < 32) :
    AllOf (PtLocal (L := L) xs w X w0 l k N 121) (pointsAt 121) :=
  And.intro (PtLocal.of_move (fun d e hσ he hok =>
      mov_event F (j := 15) rfl (cert_code% 2482) rfl rfl (dst := 1659)
        (src := 1651) rfl rfl (by kernel_rfl)
        (M := .correction 1 1) (p := 1) (by kernel_rfl) hσ he hok)) <|
  True.intro

/-- The points of a lane that has made 122 matrix events of its tile. -/
theorem lpts_122 (F : Followed L mem0 X) (R : ComputeRef P L X) {w0 w : ℕ} (W : Warp L w0)
    {xs : ℕ → Inputs} (hsc : ScalarsRead (L := L) xs X w0) {l k N : ℕ} (hl : l < 32) :
    AllOf (PtLocal (L := L) xs w X w0 l k N 122) (pointsAt 122) :=
  And.intro (PtLocal.of_mma (fun d e hσ he hok =>
      mma_local F R W (jj := 70) rfl (cert_code% 2483) rfl rfl rfl
        (a0 := 1624) (a1 := 1625) (a2 := 1626) (a3 := 1627) (b0 := 1652) (b1 := 1653) (c0 := 1654)
        (c1 := 1655) (c2 := 1656) (c3 := 1657) rfl (by kernel_rfl)
        (A := .mqk) (B := .correction 1 0) (C := some (.project .qd 1 0 8)) (by kernel_rfl) hl hσ
        he hok)) <|
  True.intro

/-- The points of a lane that has made 123 matrix events of its tile. -/
theorem lpts_123 (F : Followed L mem0 X) (R : ComputeRef P L X) {w0 w : ℕ} (W : Warp L w0)
    {xs : ℕ → Inputs} (hsc : ScalarsRead (L := L) xs X w0) {l k N : ℕ} (hl : l < 32) :
    AllOf (PtLocal (L := L) xs w X w0 l k N 123) (pointsAt 123) :=
  And.intro (PtLocal.of_mma (fun d e hσ he hok =>
      mma_local F R W (jj := 71) rfl (cert_code% 2484) rfl rfl rfl
        (a0 := 1624) (a1 := 1625) (a2 := 1626) (a3 := 1627) (b0 := 1658) (b1 := 1659) (c0 := 1660)
        (c1 := 1661) (c2 := 1662) (c3 := 1663) rfl (by kernel_rfl)
        (A := .mqk) (B := .correction 1 1) (C := some (.project .qd 1 1 8)) (by kernel_rfl) hl hσ
        he hok)) <|
  True.intro

/-- The points of a lane that has made 124 matrix events of its tile. -/
theorem lpts_124 (F : Followed L mem0 X) (R : ComputeRef P L X) {w0 w : ℕ} (W : Warp L w0)
    {xs : ℕ → Inputs} (hsc : ScalarsRead (L := L) xs X w0) {l k N : ℕ} (hl : l < 32) :
    AllOf (PtLocal (L := L) xs w X w0 l k N 124) (pointsAt 124) :=
  And.intro (PtLocal.of_move (fun d e hσ he hok =>
      st_event F (j := 0) rfl (cert_code% 2503) rfl (tr := false) rfl rfl
        (r0 := 1673) (r1 := 1674) (r2 := 1675) (r3 := 1676) rfl (by kernel_rfl)
        (s := .out 0) (by kernel_rfl) hσ he hok)) <|
  True.intro

/-- The points of a lane that has made 125 matrix events of its tile. -/
theorem lpts_125 (F : Followed L mem0 X) (R : ComputeRef P L X) {w0 w : ℕ} (W : Warp L w0)
    {xs : ℕ → Inputs} (hsc : ScalarsRead (L := L) xs X w0) {l k N : ℕ} (hl : l < 32) :
    AllOf (PtLocal (L := L) xs w X w0 l k N 125) (pointsAt 125) :=
  And.intro (PtLocal.of_step rfl (wr_local R W (j := 0) (T := T2503)
      (Cd := fun _ => True) (after := after_matrixStoreWr_0)
      (fun g d row pc a bs hs => by
        obtain ⟨s, dw, dp, dx⟩ := d
        cases hs
        rw [next_matrixStoreWr_0]
        first | done | exact (across_pos trivial).symm)
      (q' := (.st 1, T2505)) (pts_mem (ip := 1) rfl)
      (fun x l g d hl hT => And.intro trivial (And.intro rfl (Table.weaken hT (by kernel_rfl))))
      hl)) <|
  And.intro (PtLocal.of_move (fun d e hσ he hok =>
      st_event F (j := 1) rfl (cert_code% 2505) rfl (tr := false) rfl rfl
        (r0 := 1678) (r1 := 1679) (r2 := 1680) (r3 := 1681) rfl (by kernel_rfl)
        (s := .out 1) (by kernel_rfl) hσ he hok)) <|
  True.intro

/-- The points of a lane that has made 126 matrix events of its tile. -/
theorem lpts_126 (F : Followed L mem0 X) (R : ComputeRef P L X) {w0 w : ℕ} (W : Warp L w0)
    {xs : ℕ → Inputs} (hsc : ScalarsRead (L := L) xs X w0) {l k N : ℕ} (hl : l < 32) :
    AllOf (PtLocal (L := L) xs w X w0 l k N 126) (pointsAt 126) :=
  And.intro (PtLocal.of_step rfl (wr_local R W (j := 1) (T := T2505)
      (Cd := fun _ => True) (after := after_matrixStoreWr_1)
      (fun g d row pc a bs hs => by
        obtain ⟨s, dw, dp, dx⟩ := d
        cases hs
        rw [next_matrixStoreWr_1]
        first | done | exact (across_pos trivial).symm)
      (q' := (.rd 36, T2510)) (pts_mem (ip := 1) rfl)
      (fun x l g d hl hT => And.intro trivial (And.intro rfl (Table.weaken hT (by kernel_rfl))))
      hl)) <|
  And.intro (PtLocal.of_step rfl (rd_local
      (fun g d pc a bs hs => by
        obtain ⟨s, dw, dp, dx⟩ := d
        cases hs
        rw [next_matrixLoad_36])
      (pts_mem (ip := 2) rfl))) <|
  And.intro (PtLocal.of_move (fun d e hσ he hok =>
      mx_event F (j := 36) (cert_code% 2510) rfl rfl rfl rfl rfl hσ he hok)) <|
  True.intro

/-- The points of a lane that has made 127 matrix events of its tile. -/
theorem lpts_127 (F : Followed L mem0 X) (R : ComputeRef P L X) {w0 w : ℕ} (W : Warp L w0)
    {xs : ℕ → Inputs} (hsc : ScalarsRead (L := L) xs X w0) {l k N : ℕ} (hl : l < 32) :
    AllOf (PtLocal (L := L) xs w X w0 l k N 127) (pointsAt 127) :=
  And.intro (PtLocal.of_step rfl (ld_local (i := 161) (by decide) (by decide) (T := T2513)
      (r := 2015) (f := .decay 0 0) (ldf := rebuild 3) (s := .decay 0 0)
      (by kernel_rfl)
      (fun x l bs h => ScalarSrc.decay_val w h)
      (Cd := fun _ _ => True) (after := after_load_161)
      (fun g d pc a bs v hs hv => by
        obtain ⟨s, dw, dp, dx⟩ := d
        cases hs
        rw [next_load_161]
        simp only [hv]
        exact (across_pos trivial).symm)
      (M := T2514) (by kernel_rfl)
      (q' := (.ld 162, T2514)) (pts_mem (ip := 1) rfl)
      (fun x l g d v hl hM => And.intro trivial (And.intro rfl hM))
      hsc hl)) <|
  And.intro (PtLocal.of_step rfl (ld_local (i := 162) (by decide) (by decide) (T := T2514)
      (r := 2016) (f := .decay 0 1) (ldf := rebuild 3) (s := .decay 0 1)
      (by kernel_rfl)
      (fun x l bs h => ScalarSrc.decay_val w h)
      (Cd := fun _ _ => True) (after := after_load_162)
      (fun g d pc a bs v hs hv => by
        obtain ⟨s, dw, dp, dx⟩ := d
        cases hs
        rw [next_load_162]
        simp only [hv]
        exact (across_pos trivial).symm)
      (M := T2515) (by kernel_rfl)
      (q' := (.mma 72, T2515)) (pts_mem (ip := 2) rfl)
      (fun x l g d v hl hM => And.intro trivial (And.intro rfl hM))
      hsc hl)) <|
  And.intro (PtLocal.of_mma (fun d e hσ he hok =>
      mma_local F R W (jj := 72) rfl (cert_code% 2515) rfl rfl rfl
        (a0 := 1687) (a1 := 1688) (a2 := 1689) (a3 := 1690) (b0 := 1628) (b1 := 1629) (c0 := 1168)
        (c1 := 1168) (c2 := 1168) (c3 := 1168) rfl (by kernel_rfl)
        (A := .keyBlockT 0) (B := .correction 0 0) (C := none) (by kernel_rfl) hl hσ he hok)) <|
  True.intro

/-- The points of a lane that has made 128 matrix events of its tile. -/
theorem lpts_128 (F : Followed L mem0 X) (R : ComputeRef P L X) {w0 w : ℕ} (W : Warp L w0)
    {xs : ℕ → Inputs} (hsc : ScalarsRead (L := L) xs X w0) {l k N : ℕ} (hl : l < 32) :
    AllOf (PtLocal (L := L) xs w X w0 l k N 128) (pointsAt 128) :=
  And.intro (PtLocal.of_mma (fun d e hσ he hok =>
      mma_local F R W (jj := 73) rfl (cert_code% 2516) rfl rfl rfl
        (a0 := 1687) (a1 := 1688) (a2 := 1689) (a3 := 1690) (b0 := 1634) (b1 := 1635) (c0 := 1168)
        (c1 := 1168) (c2 := 1168) (c3 := 1168) rfl (by kernel_rfl)
        (A := .keyBlockT 0) (B := .correction 0 1) (C := none) (by kernel_rfl) hl hσ he hok)) <|
  True.intro

/-- The points of a lane that has made 129 matrix events of its tile. -/
theorem lpts_129 (F : Followed L mem0 X) (R : ComputeRef P L X) {w0 w : ℕ} (W : Warp L w0)
    {xs : ℕ → Inputs} (hsc : ScalarsRead (L := L) xs X w0) {l k N : ℕ} (hl : l < 32) :
    AllOf (PtLocal (L := L) xs w X w0 l k N 129) (pointsAt 129) :=
  And.intro (PtLocal.of_mma (fun d e hσ he hok =>
      mma_local F R W (jj := 74) rfl (cert_code% 2517) rfl rfl rfl
        (a0 := 1687) (a1 := 1688) (a2 := 1689) (a3 := 1690) (b0 := 1652) (b1 := 1653) (c0 := 1168)
        (c1 := 1168) (c2 := 1168) (c3 := 1168) rfl (by kernel_rfl)
        (A := .keyBlockT 0) (B := .correction 1 0) (C := none) (by kernel_rfl) hl hσ he hok)) <|
  True.intro

/-- The points of a lane that has made 130 matrix events of its tile. -/
theorem lpts_130 (F : Followed L mem0 X) (R : ComputeRef P L X) {w0 w : ℕ} (W : Warp L w0)
    {xs : ℕ → Inputs} (hsc : ScalarsRead (L := L) xs X w0) {l k N : ℕ} (hl : l < 32) :
    AllOf (PtLocal (L := L) xs w X w0 l k N 130) (pointsAt 130) :=
  And.intro (PtLocal.of_mma (fun d e hσ he hok =>
      mma_local F R W (jj := 75) rfl (cert_code% 2518) rfl rfl rfl
        (a0 := 1687) (a1 := 1688) (a2 := 1689) (a3 := 1690) (b0 := 1658) (b1 := 1659) (c0 := 1168)
        (c1 := 1168) (c2 := 1168) (c3 := 1168) rfl (by kernel_rfl)
        (A := .keyBlockT 0) (B := .correction 1 1) (C := none) (by kernel_rfl) hl hσ he hok)) <|
  True.intro

/-- The points of a lane that has made 131 matrix events of its tile. -/
theorem lpts_131 (F : Followed L mem0 X) (R : ComputeRef P L X) {w0 w : ℕ} (W : Warp L w0)
    {xs : ℕ → Inputs} (hsc : ScalarsRead (L := L) xs X w0) {l k N : ℕ} (hl : l < 32) :
    AllOf (PtLocal (L := L) xs w X w0 l k N 131) (pointsAt 131) :=
  And.intro (PtLocal.of_step rfl (rd_local
      (fun g d pc a bs hs => by
        obtain ⟨s, dw, dp, dx⟩ := d
        cases hs
        rw [next_matrixLoad_37])
      (pts_mem (ip := 1) rfl))) <|
  And.intro (PtLocal.of_move (fun d e hσ he hok =>
      mx_event F (j := 37) (cert_code% 2520) rfl rfl rfl rfl rfl hσ he hok)) <|
  True.intro

set_option maxRecDepth 4096 in
/-- The points of a lane that has made 132 matrix events of its tile. -/
theorem lpts_132 (F : Followed L mem0 X) (R : ComputeRef P L X) {w0 w : ℕ} (W : Warp L w0)
    {xs : ℕ → Inputs} (hsc : ScalarsRead (L := L) xs X w0) {l k N : ℕ} (hl : l < 32) :
    AllOf (PtLocal (L := L) xs w X w0 l k N 132) (pointsAt 132) :=
  And.intro (PtLocal.of_step rfl (ld_local (i := 163) (by decide) (by decide) (T := T2521)
      (r := 2017) (f := .decay 1 0) (ldf := rebuild 3) (s := .decay 1 0)
      (by kernel_rfl)
      (fun x l bs h => ScalarSrc.decay_val w h)
      (Cd := fun _ _ => True) (after := after_load_163)
      (fun g d pc a bs v hs hv => by
        obtain ⟨s, dw, dp, dx⟩ := d
        cases hs
        rw [next_load_163]
        simp only [hv]
        exact (across_pos trivial).symm)
      (M := T2522) (by kernel_rfl)
      (q' := (.ld 164, T2522)) (pts_mem (ip := 1) rfl)
      (fun x l g d v hl hM => And.intro trivial (And.intro rfl hM))
      hsc hl)) <|
  And.intro (PtLocal.of_step rfl (ld_local (i := 164) (by decide) (by decide) (T := T2522)
      (r := 2018) (f := .decay 1 1) (ldf := Thread.ldVal .same 32) (s := .decay 1 1)
      (by kernel_rfl)
      (fun x l bs h => ScalarSrc.decay_val' w h)
      (Cd := fun d v => Run.r2523_cond (valueOf
        ⟨d.site, d.w, d.p, valueEx d.x [(2018, v)]⟩))
      (after := after_load_164)
      (fun g d pc a bs v hs hv => by
        obtain ⟨s, dw, dp, dx⟩ := d
        cases hs
        rw [next_load_164]
        simp only [hv]
        first | done | rfl)
      (M := M2523) (by kernel_rfl)
      (q' := (.st 2, T2543)) (pts_mem (ip := 2) rfl)
      (fun x l g d v hl hM => by
        obtain ⟨hc, ho⟩ := r2523_spec hl
          (Table.holds_valueOf
            (d := ⟨d.site, d.w, d.p, valueEx d.x [(2018, v)]⟩)
            hM (by kernel_rfl))
        exact And.intro hc (And.intro rfl
          (Table.run_step hM ho
            (ks := [1704, 1705, 1706, 1707, 2206, 2207, 2208, 2209, 2210, 2211, 2212, 2213]) rfl
            (by kernel_rfl) (by kernel_rfl))))
      hsc hl)) <|
  And.intro (PtLocal.of_move (fun d e hσ he hok =>
      st_event F (j := 2) rfl (cert_code% 2543) rfl (tr := true) rfl rfl
        (r0 := 1704) (r1 := 1705) (r2 := 1706) (r3 := 1707) rfl (by kernel_rfl)
        (s := .state 0 0) (by kernel_rfl) hσ he hok)) <|
  True.intro

/-- The points of a lane that has made 133 matrix events of its tile. -/
theorem lpts_133 (F : Followed L mem0 X) (R : ComputeRef P L X) {w0 w : ℕ} (W : Warp L w0)
    {xs : ℕ → Inputs} (hsc : ScalarsRead (L := L) xs X w0) {l k N : ℕ} (hl : l < 32) :
    AllOf (PtLocal (L := L) xs w X w0 l k N 133) (pointsAt 133) :=
  And.intro (PtLocal.of_step rfl (wr_local R W (j := 2) (T := T2543)
      (Cd := fun d => Run.r2544_cond (valueOf
        ⟨d.site, d.w, d.p, d.x⟩))
      (after := after_matrixStoreWr_2)
      (fun g d row pc a bs hs => by
        obtain ⟨s, dw, dp, dx⟩ := d
        cases hs
        rw [next_matrixStoreWr_2]
        first | done | rfl)
      (q' := (.st 3, T2564)) (pts_mem (ip := 1) rfl)
      (fun x l g d hl hT => by
        obtain ⟨hc, ho⟩ := r2544_spec hl
          (Table.holds_valueOf
            (d := ⟨d.site, d.w, d.p, d.x⟩)
            hT (by kernel_rfl))
        exact And.intro hc (And.intro rfl
          (Table.run_step hT ho
            (ks := [1708, 1709, 1710, 1711, 2198, 2199, 2200, 2201, 2202, 2203, 2204, 2205]) rfl
            (by kernel_rfl) (by kernel_rfl))))
      hl)) <|
  And.intro (PtLocal.of_move (fun d e hσ he hok =>
      st_event F (j := 3) rfl (cert_code% 2564) rfl (tr := true) rfl rfl
        (r0 := 1708) (r1 := 1709) (r2 := 1710) (r3 := 1711) rfl (by kernel_rfl)
        (s := .state 1 0) (by kernel_rfl) hσ he hok)) <|
  True.intro

/-- The points of a lane that has made 134 matrix events of its tile. -/
theorem lpts_134 (F : Followed L mem0 X) (R : ComputeRef P L X) {w0 w : ℕ} (W : Warp L w0)
    {xs : ℕ → Inputs} (hsc : ScalarsRead (L := L) xs X w0) {l k N : ℕ} (hl : l < 32) :
    AllOf (PtLocal (L := L) xs w X w0 l k N 134) (pointsAt 134) :=
  And.intro (PtLocal.of_step rfl (wr_local R W (j := 3) (T := T2564)
      (Cd := fun _ => True) (after := after_matrixStoreWr_3)
      (fun g d row pc a bs hs => by
        obtain ⟨s, dw, dp, dx⟩ := d
        cases hs
        rw [next_matrixStoreWr_3]
        first | done | exact (across_pos trivial).symm)
      (q' := (.mma 76, T2565)) (pts_mem (ip := 1) rfl)
      (fun x l g d hl hT => And.intro trivial (And.intro rfl (Table.weaken hT (by kernel_rfl))))
      hl)) <|
  And.intro (PtLocal.of_mma (fun d e hσ he hok =>
      mma_local F R W (jj := 76) rfl (cert_code% 2565) rfl rfl rfl
        (a0 := 1716) (a1 := 1717) (a2 := 1718) (a3 := 1719) (b0 := 1628) (b1 := 1629) (c0 := 1168)
        (c1 := 1168) (c2 := 1168) (c3 := 1168) rfl (by kernel_rfl)
        (A := .keyBlockT 1) (B := .correction 0 0) (C := none) (by kernel_rfl) hl hσ he hok)) <|
  True.intro

/-- The points of a lane that has made 135 matrix events of its tile. -/
theorem lpts_135 (F : Followed L mem0 X) (R : ComputeRef P L X) {w0 w : ℕ} (W : Warp L w0)
    {xs : ℕ → Inputs} (hsc : ScalarsRead (L := L) xs X w0) {l k N : ℕ} (hl : l < 32) :
    AllOf (PtLocal (L := L) xs w X w0 l k N 135) (pointsAt 135) :=
  And.intro (PtLocal.of_mma (fun d e hσ he hok =>
      mma_local F R W (jj := 77) rfl (cert_code% 2566) rfl rfl rfl
        (a0 := 1716) (a1 := 1717) (a2 := 1718) (a3 := 1719) (b0 := 1634) (b1 := 1635) (c0 := 1168)
        (c1 := 1168) (c2 := 1168) (c3 := 1168) rfl (by kernel_rfl)
        (A := .keyBlockT 1) (B := .correction 0 1) (C := none) (by kernel_rfl) hl hσ he hok)) <|
  True.intro

/-- The points of a lane that has made 136 matrix events of its tile. -/
theorem lpts_136 (F : Followed L mem0 X) (R : ComputeRef P L X) {w0 w : ℕ} (W : Warp L w0)
    {xs : ℕ → Inputs} (hsc : ScalarsRead (L := L) xs X w0) {l k N : ℕ} (hl : l < 32) :
    AllOf (PtLocal (L := L) xs w X w0 l k N 136) (pointsAt 136) :=
  And.intro (PtLocal.of_mma (fun d e hσ he hok =>
      mma_local F R W (jj := 78) rfl (cert_code% 2567) rfl rfl rfl
        (a0 := 1716) (a1 := 1717) (a2 := 1718) (a3 := 1719) (b0 := 1652) (b1 := 1653) (c0 := 1168)
        (c1 := 1168) (c2 := 1168) (c3 := 1168) rfl (by kernel_rfl)
        (A := .keyBlockT 1) (B := .correction 1 0) (C := none) (by kernel_rfl) hl hσ he hok)) <|
  True.intro

/-- The points of a lane that has made 137 matrix events of its tile. -/
theorem lpts_137 (F : Followed L mem0 X) (R : ComputeRef P L X) {w0 w : ℕ} (W : Warp L w0)
    {xs : ℕ → Inputs} (hsc : ScalarsRead (L := L) xs X w0) {l k N : ℕ} (hl : l < 32) :
    AllOf (PtLocal (L := L) xs w X w0 l k N 137) (pointsAt 137) :=
  And.intro (PtLocal.of_mma (fun d e hσ he hok =>
      mma_local F R W (jj := 79) rfl (cert_code% 2568) rfl rfl rfl
        (a0 := 1716) (a1 := 1717) (a2 := 1718) (a3 := 1719) (b0 := 1658) (b1 := 1659) (c0 := 1168)
        (c1 := 1168) (c2 := 1168) (c3 := 1168) rfl (by kernel_rfl)
        (A := .keyBlockT 1) (B := .correction 1 1) (C := none) (by kernel_rfl) hl hσ he hok)) <|
  True.intro

/-- The points of a lane that has made 138 matrix events of its tile. -/
theorem lpts_138 (F : Followed L mem0 X) (R : ComputeRef P L X) {w0 w : ℕ} (W : Warp L w0)
    {xs : ℕ → Inputs} (hsc : ScalarsRead (L := L) xs X w0) {l k N : ℕ} (hl : l < 32) :
    AllOf (PtLocal (L := L) xs w X w0 l k N 138) (pointsAt 138) :=
  And.intro (PtLocal.of_step rfl (rd_local
      (fun g d pc a bs hs => by
        obtain ⟨s, dw, dp, dx⟩ := d
        cases hs
        rw [next_matrixLoad_38])
      (pts_mem (ip := 1) rfl))) <|
  And.intro (PtLocal.of_move (fun d e hσ he hok =>
      mx_event F (j := 38) (cert_code% 2570) rfl rfl rfl rfl rfl hσ he hok)) <|
  True.intro

/-- The points of a lane that has made 139 matrix events of its tile. -/
theorem lpts_139 (F : Followed L mem0 X) (R : ComputeRef P L X) {w0 w : ℕ} (W : Warp L w0)
    {xs : ℕ → Inputs} (hsc : ScalarsRead (L := L) xs X w0) {l k N : ℕ} (hl : l < 32) :
    AllOf (PtLocal (L := L) xs w X w0 l k N 139) (pointsAt 139) :=
  And.intro (PtLocal.of_step rfl (ld_local (i := 165) (by decide) (by decide) (T := T2571)
      (r := 2019) (f := .decay 2 0) (ldf := rebuild 3) (s := .decay 2 0)
      (by kernel_rfl)
      (fun x l bs h => ScalarSrc.decay_val w h)
      (Cd := fun _ _ => True) (after := after_load_165)
      (fun g d pc a bs v hs hv => by
        obtain ⟨s, dw, dp, dx⟩ := d
        cases hs
        rw [next_load_165]
        simp only [hv]
        exact (across_pos trivial).symm)
      (M := T2572) (by kernel_rfl)
      (q' := (.ld 166, T2572)) (pts_mem (ip := 1) rfl)
      (fun x l g d v hl hM => And.intro trivial (And.intro rfl hM))
      hsc hl)) <|
  And.intro (PtLocal.of_step rfl (ld_local (i := 166) (by decide) (by decide) (T := T2572)
      (r := 2020) (f := .decay 2 1) (ldf := Thread.ldVal .same 32) (s := .decay 2 1)
      (by kernel_rfl)
      (fun x l bs h => ScalarSrc.decay_val' w h)
      (Cd := fun d v => Run.r2573_cond (valueOf
        ⟨d.site, d.w, d.p, valueEx d.x [(2020, v)]⟩))
      (after := after_load_166)
      (fun g d pc a bs v hs hv => by
        obtain ⟨s, dw, dp, dx⟩ := d
        cases hs
        rw [next_load_166]
        simp only [hv]
        first | done | rfl)
      (M := M2573) (by kernel_rfl)
      (q' := (.st 4, T2593)) (pts_mem (ip := 2) rfl)
      (fun x l g d v hl hM => by
        obtain ⟨hc, ho⟩ := r2573_spec hl
          (Table.holds_valueOf
            (d := ⟨d.site, d.w, d.p, valueEx d.x [(2020, v)]⟩)
            hM (by kernel_rfl))
        exact And.intro hc (And.intro rfl
          (Table.run_step hM ho
            (ks := [1733, 1734, 1735, 1736, 2190, 2191, 2192, 2193, 2194, 2195, 2196, 2197]) rfl
            (by kernel_rfl) (by kernel_rfl))))
      hsc hl)) <|
  And.intro (PtLocal.of_move (fun d e hσ he hok =>
      st_event F (j := 4) rfl (cert_code% 2593) rfl (tr := true) rfl rfl
        (r0 := 1733) (r1 := 1734) (r2 := 1735) (r3 := 1736) rfl (by kernel_rfl)
        (s := .state 0 1) (by kernel_rfl) hσ he hok)) <|
  True.intro

/-- The points of a lane that has made 140 matrix events of its tile. -/
theorem lpts_140 (F : Followed L mem0 X) (R : ComputeRef P L X) {w0 w : ℕ} (W : Warp L w0)
    {xs : ℕ → Inputs} (hsc : ScalarsRead (L := L) xs X w0) {l k N : ℕ} (hl : l < 32) :
    AllOf (PtLocal (L := L) xs w X w0 l k N 140) (pointsAt 140) :=
  And.intro (PtLocal.of_step rfl (wr_local R W (j := 4) (T := T2593)
      (Cd := fun d => Run.r2594_cond (valueOf
        ⟨d.site, d.w, d.p, d.x⟩))
      (after := after_matrixStoreWr_4)
      (fun g d row pc a bs hs => by
        obtain ⟨s, dw, dp, dx⟩ := d
        cases hs
        rw [next_matrixStoreWr_4]
        first | done | rfl)
      (q' := (.st 5, T2614)) (pts_mem (ip := 1) rfl)
      (fun x l g d hl hT => by
        obtain ⟨hc, ho⟩ := r2594_spec hl
          (Table.holds_valueOf
            (d := ⟨d.site, d.w, d.p, d.x⟩)
            hT (by kernel_rfl))
        exact And.intro hc (And.intro rfl
          (Table.run_step hT ho
            (ks := [1738, 1739, 1740, 1741, 2182, 2183, 2184, 2185, 2186, 2187, 2188, 2189]) rfl
            (by kernel_rfl) (by kernel_rfl))))
      hl)) <|
  And.intro (PtLocal.of_move (fun d e hσ he hok =>
      st_event F (j := 5) rfl (cert_code% 2614) rfl (tr := true) rfl rfl
        (r0 := 1738) (r1 := 1739) (r2 := 1740) (r3 := 1741) rfl (by kernel_rfl)
        (s := .state 1 1) (by kernel_rfl) hσ he hok)) <|
  True.intro

/-- The points of a lane that has made 141 matrix events of its tile. -/
theorem lpts_141 (F : Followed L mem0 X) (R : ComputeRef P L X) {w0 w : ℕ} (W : Warp L w0)
    {xs : ℕ → Inputs} (hsc : ScalarsRead (L := L) xs X w0) {l k N : ℕ} (hl : l < 32) :
    AllOf (PtLocal (L := L) xs w X w0 l k N 141) (pointsAt 141) :=
  And.intro (PtLocal.of_step rfl (wr_local R W (j := 5) (T := T2614)
      (Cd := fun _ => True) (after := after_matrixStoreWr_5)
      (fun g d row pc a bs hs => by
        obtain ⟨s, dw, dp, dx⟩ := d
        cases hs
        rw [next_matrixStoreWr_5]
        first | done | exact (across_pos trivial).symm)
      (q' := (.mma 80, T2615)) (pts_mem (ip := 1) rfl)
      (fun x l g d hl hT => And.intro trivial (And.intro rfl (Table.weaken hT (by kernel_rfl))))
      hl)) <|
  And.intro (PtLocal.of_mma (fun d e hσ he hok =>
      mma_local F R W (jj := 80) rfl (cert_code% 2615) rfl rfl rfl
        (a0 := 1746) (a1 := 1747) (a2 := 1748) (a3 := 1749) (b0 := 1628) (b1 := 1629) (c0 := 1168)
        (c1 := 1168) (c2 := 1168) (c3 := 1168) rfl (by kernel_rfl)
        (A := .keyBlockT 2) (B := .correction 0 0) (C := none) (by kernel_rfl) hl hσ he hok)) <|
  True.intro

/-- The points of a lane that has made 142 matrix events of its tile. -/
theorem lpts_142 (F : Followed L mem0 X) (R : ComputeRef P L X) {w0 w : ℕ} (W : Warp L w0)
    {xs : ℕ → Inputs} (hsc : ScalarsRead (L := L) xs X w0) {l k N : ℕ} (hl : l < 32) :
    AllOf (PtLocal (L := L) xs w X w0 l k N 142) (pointsAt 142) :=
  And.intro (PtLocal.of_mma (fun d e hσ he hok =>
      mma_local F R W (jj := 81) rfl (cert_code% 2616) rfl rfl rfl
        (a0 := 1746) (a1 := 1747) (a2 := 1748) (a3 := 1749) (b0 := 1634) (b1 := 1635) (c0 := 1168)
        (c1 := 1168) (c2 := 1168) (c3 := 1168) rfl (by kernel_rfl)
        (A := .keyBlockT 2) (B := .correction 0 1) (C := none) (by kernel_rfl) hl hσ he hok)) <|
  True.intro

/-- The points of a lane that has made 143 matrix events of its tile. -/
theorem lpts_143 (F : Followed L mem0 X) (R : ComputeRef P L X) {w0 w : ℕ} (W : Warp L w0)
    {xs : ℕ → Inputs} (hsc : ScalarsRead (L := L) xs X w0) {l k N : ℕ} (hl : l < 32) :
    AllOf (PtLocal (L := L) xs w X w0 l k N 143) (pointsAt 143) :=
  And.intro (PtLocal.of_mma (fun d e hσ he hok =>
      mma_local F R W (jj := 82) rfl (cert_code% 2617) rfl rfl rfl
        (a0 := 1746) (a1 := 1747) (a2 := 1748) (a3 := 1749) (b0 := 1652) (b1 := 1653) (c0 := 1168)
        (c1 := 1168) (c2 := 1168) (c3 := 1168) rfl (by kernel_rfl)
        (A := .keyBlockT 2) (B := .correction 1 0) (C := none) (by kernel_rfl) hl hσ he hok)) <|
  True.intro

/-- The points of a lane that has made 144 matrix events of its tile. -/
theorem lpts_144 (F : Followed L mem0 X) (R : ComputeRef P L X) {w0 w : ℕ} (W : Warp L w0)
    {xs : ℕ → Inputs} (hsc : ScalarsRead (L := L) xs X w0) {l k N : ℕ} (hl : l < 32) :
    AllOf (PtLocal (L := L) xs w X w0 l k N 144) (pointsAt 144) :=
  And.intro (PtLocal.of_mma (fun d e hσ he hok =>
      mma_local F R W (jj := 83) rfl (cert_code% 2618) rfl rfl rfl
        (a0 := 1746) (a1 := 1747) (a2 := 1748) (a3 := 1749) (b0 := 1658) (b1 := 1659) (c0 := 1168)
        (c1 := 1168) (c2 := 1168) (c3 := 1168) rfl (by kernel_rfl)
        (A := .keyBlockT 2) (B := .correction 1 1) (C := none) (by kernel_rfl) hl hσ he hok)) <|
  True.intro

/-- The points of a lane that has made 145 matrix events of its tile. -/
theorem lpts_145 (F : Followed L mem0 X) (R : ComputeRef P L X) {w0 w : ℕ} (W : Warp L w0)
    {xs : ℕ → Inputs} (hsc : ScalarsRead (L := L) xs X w0) {l k N : ℕ} (hl : l < 32) :
    AllOf (PtLocal (L := L) xs w X w0 l k N 145) (pointsAt 145) :=
  And.intro (PtLocal.of_step rfl (rd_local
      (fun g d pc a bs hs => by
        obtain ⟨s, dw, dp, dx⟩ := d
        cases hs
        rw [next_matrixLoad_39])
      (pts_mem (ip := 1) rfl))) <|
  And.intro (PtLocal.of_move (fun d e hσ he hok =>
      mx_event F (j := 39) (cert_code% 2620) rfl rfl rfl rfl rfl hσ he hok)) <|
  True.intro

/-- The points of a lane that has made 146 matrix events of its tile. -/
theorem lpts_146 (F : Followed L mem0 X) (R : ComputeRef P L X) {w0 w : ℕ} (W : Warp L w0)
    {xs : ℕ → Inputs} (hsc : ScalarsRead (L := L) xs X w0) {l k N : ℕ} (hl : l < 32) :
    AllOf (PtLocal (L := L) xs w X w0 l k N 146) (pointsAt 146) :=
  And.intro (PtLocal.of_step rfl (ld_local (i := 167) (by decide) (by decide) (T := T2621)
      (r := 2021) (f := .decay 3 0) (ldf := rebuild 3) (s := .decay 3 0)
      (by kernel_rfl)
      (fun x l bs h => ScalarSrc.decay_val w h)
      (Cd := fun _ _ => True) (after := after_load_167)
      (fun g d pc a bs v hs hv => by
        obtain ⟨s, dw, dp, dx⟩ := d
        cases hs
        rw [next_load_167]
        simp only [hv]
        exact (across_pos trivial).symm)
      (M := T2622) (by kernel_rfl)
      (q' := (.ld 168, T2622)) (pts_mem (ip := 1) rfl)
      (fun x l g d v hl hM => And.intro trivial (And.intro rfl hM))
      hsc hl)) <|
  And.intro (PtLocal.of_step rfl (ld_local (i := 168) (by decide) (by decide) (T := T2622)
      (r := 2022) (f := .decay 3 1) (ldf := Thread.ldVal .same 32) (s := .decay 3 1)
      (by kernel_rfl)
      (fun x l bs h => ScalarSrc.decay_val' w h)
      (Cd := fun d v => Run.r2623_cond (valueOf
        ⟨d.site, d.w, d.p, valueEx d.x [(2022, v)]⟩))
      (after := after_load_168)
      (fun g d pc a bs v hs hv => by
        obtain ⟨s, dw, dp, dx⟩ := d
        cases hs
        rw [next_load_168]
        simp only [hv]
        first | done | rfl)
      (M := M2623) (by kernel_rfl)
      (q' := (.st 6, T2643)) (pts_mem (ip := 2) rfl)
      (fun x l g d v hl hM => by
        obtain ⟨hc, ho⟩ := r2623_spec hl
          (Table.holds_valueOf
            (d := ⟨d.site, d.w, d.p, valueEx d.x [(2022, v)]⟩)
            hM (by kernel_rfl))
        exact And.intro hc (And.intro rfl
          (Table.run_step hM ho
            (ks := [1763, 1764, 1765, 1766, 2174, 2175, 2176, 2177, 2178, 2179, 2180, 2181]) rfl
            (by kernel_rfl) (by kernel_rfl))))
      hsc hl)) <|
  And.intro (PtLocal.of_move (fun d e hσ he hok =>
      st_event F (j := 6) rfl (cert_code% 2643) rfl (tr := true) rfl rfl
        (r0 := 1763) (r1 := 1764) (r2 := 1765) (r3 := 1766) rfl (by kernel_rfl)
        (s := .state 0 2) (by kernel_rfl) hσ he hok)) <|
  True.intro

/-- The points of a lane that has made 147 matrix events of its tile. -/
theorem lpts_147 (F : Followed L mem0 X) (R : ComputeRef P L X) {w0 w : ℕ} (W : Warp L w0)
    {xs : ℕ → Inputs} (hsc : ScalarsRead (L := L) xs X w0) {l k N : ℕ} (hl : l < 32) :
    AllOf (PtLocal (L := L) xs w X w0 l k N 147) (pointsAt 147) :=
  And.intro (PtLocal.of_step rfl (wr_local R W (j := 6) (T := T2643)
      (Cd := fun d => Run.r2644_cond (valueOf
        ⟨d.site, d.w, d.p, d.x⟩))
      (after := after_matrixStoreWr_6)
      (fun g d row pc a bs hs => by
        obtain ⟨s, dw, dp, dx⟩ := d
        cases hs
        rw [next_matrixStoreWr_6]
        first | done | rfl)
      (q' := (.st 7, T2664)) (pts_mem (ip := 1) rfl)
      (fun x l g d hl hT => by
        obtain ⟨hc, ho⟩ := r2644_spec hl
          (Table.holds_valueOf
            (d := ⟨d.site, d.w, d.p, d.x⟩)
            hT (by kernel_rfl))
        exact And.intro hc (And.intro rfl
          (Table.run_step hT ho
            (ks := [1768, 1769, 1770, 1771, 2166, 2167, 2168, 2169, 2170, 2171, 2172, 2173]) rfl
            (by kernel_rfl) (by kernel_rfl))))
      hl)) <|
  And.intro (PtLocal.of_move (fun d e hσ he hok =>
      st_event F (j := 7) rfl (cert_code% 2664) rfl (tr := true) rfl rfl
        (r0 := 1768) (r1 := 1769) (r2 := 1770) (r3 := 1771) rfl (by kernel_rfl)
        (s := .state 1 2) (by kernel_rfl) hσ he hok)) <|
  True.intro

/-- The points of a lane that has made 148 matrix events of its tile. -/
theorem lpts_148 (F : Followed L mem0 X) (R : ComputeRef P L X) {w0 w : ℕ} (W : Warp L w0)
    {xs : ℕ → Inputs} (hsc : ScalarsRead (L := L) xs X w0) {l k N : ℕ} (hl : l < 32) :
    AllOf (PtLocal (L := L) xs w X w0 l k N 148) (pointsAt 148) :=
  And.intro (PtLocal.of_step rfl (wr_local R W (j := 7) (T := T2664)
      (Cd := fun _ => True) (after := after_matrixStoreWr_7)
      (fun g d row pc a bs hs => by
        obtain ⟨s, dw, dp, dx⟩ := d
        cases hs
        rw [next_matrixStoreWr_7]
        first | done | exact (across_pos trivial).symm)
      (q' := (.mma 84, T2665)) (pts_mem (ip := 1) rfl)
      (fun x l g d hl hT => And.intro trivial (And.intro rfl (Table.weaken hT (by kernel_rfl))))
      hl)) <|
  And.intro (PtLocal.of_mma (fun d e hσ he hok =>
      mma_local F R W (jj := 84) rfl (cert_code% 2665) rfl rfl rfl
        (a0 := 1776) (a1 := 1777) (a2 := 1778) (a3 := 1779) (b0 := 1628) (b1 := 1629) (c0 := 1168)
        (c1 := 1168) (c2 := 1168) (c3 := 1168) rfl (by kernel_rfl)
        (A := .keyBlockT 3) (B := .correction 0 0) (C := none) (by kernel_rfl) hl hσ he hok)) <|
  True.intro

/-- The points of a lane that has made 149 matrix events of its tile. -/
theorem lpts_149 (F : Followed L mem0 X) (R : ComputeRef P L X) {w0 w : ℕ} (W : Warp L w0)
    {xs : ℕ → Inputs} (hsc : ScalarsRead (L := L) xs X w0) {l k N : ℕ} (hl : l < 32) :
    AllOf (PtLocal (L := L) xs w X w0 l k N 149) (pointsAt 149) :=
  And.intro (PtLocal.of_mma (fun d e hσ he hok =>
      mma_local F R W (jj := 85) rfl (cert_code% 2666) rfl rfl rfl
        (a0 := 1776) (a1 := 1777) (a2 := 1778) (a3 := 1779) (b0 := 1634) (b1 := 1635) (c0 := 1168)
        (c1 := 1168) (c2 := 1168) (c3 := 1168) rfl (by kernel_rfl)
        (A := .keyBlockT 3) (B := .correction 0 1) (C := none) (by kernel_rfl) hl hσ he hok)) <|
  True.intro

/-- The points of a lane that has made 150 matrix events of its tile. -/
theorem lpts_150 (F : Followed L mem0 X) (R : ComputeRef P L X) {w0 w : ℕ} (W : Warp L w0)
    {xs : ℕ → Inputs} (hsc : ScalarsRead (L := L) xs X w0) {l k N : ℕ} (hl : l < 32) :
    AllOf (PtLocal (L := L) xs w X w0 l k N 150) (pointsAt 150) :=
  And.intro (PtLocal.of_mma (fun d e hσ he hok =>
      mma_local F R W (jj := 86) rfl (cert_code% 2667) rfl rfl rfl
        (a0 := 1776) (a1 := 1777) (a2 := 1778) (a3 := 1779) (b0 := 1652) (b1 := 1653) (c0 := 1168)
        (c1 := 1168) (c2 := 1168) (c3 := 1168) rfl (by kernel_rfl)
        (A := .keyBlockT 3) (B := .correction 1 0) (C := none) (by kernel_rfl) hl hσ he hok)) <|
  True.intro

/-- The points of a lane that has made 151 matrix events of its tile. -/
theorem lpts_151 (F : Followed L mem0 X) (R : ComputeRef P L X) {w0 w : ℕ} (W : Warp L w0)
    {xs : ℕ → Inputs} (hsc : ScalarsRead (L := L) xs X w0) {l k N : ℕ} (hl : l < 32) :
    AllOf (PtLocal (L := L) xs w X w0 l k N 151) (pointsAt 151) :=
  And.intro (PtLocal.of_mma (fun d e hσ he hok =>
      mma_local F R W (jj := 87) rfl (cert_code% 2668) rfl rfl rfl
        (a0 := 1776) (a1 := 1777) (a2 := 1778) (a3 := 1779) (b0 := 1658) (b1 := 1659) (c0 := 1168)
        (c1 := 1168) (c2 := 1168) (c3 := 1168) rfl (by kernel_rfl)
        (A := .keyBlockT 3) (B := .correction 1 1) (C := none) (by kernel_rfl) hl hσ he hok)) <|
  True.intro

/-- The points of a lane that has made 152 matrix events of its tile. -/
theorem lpts_152 (F : Followed L mem0 X) (R : ComputeRef P L X) {w0 w : ℕ} (W : Warp L w0)
    {xs : ℕ → Inputs} (hsc : ScalarsRead (L := L) xs X w0) {l k N : ℕ} (hl : l < 32) :
    AllOf (PtLocal (L := L) xs w X w0 l k N 152) (pointsAt 152) :=
  And.intro (PtLocal.of_step rfl (rd_local
      (fun g d pc a bs hs => by
        obtain ⟨s, dw, dp, dx⟩ := d
        cases hs
        rw [next_matrixLoad_40])
      (pts_mem (ip := 1) rfl))) <|
  And.intro (PtLocal.of_move (fun d e hσ he hok =>
      mx_event F (j := 40) (cert_code% 2670) rfl rfl rfl rfl rfl hσ he hok)) <|
  True.intro

/-- The points of a lane that has made 153 matrix events of its tile. -/
theorem lpts_153 (F : Followed L mem0 X) (R : ComputeRef P L X) {w0 w : ℕ} (W : Warp L w0)
    {xs : ℕ → Inputs} (hsc : ScalarsRead (L := L) xs X w0) {l k N : ℕ} (hl : l < 32) :
    AllOf (PtLocal (L := L) xs w X w0 l k N 153) (pointsAt 153) :=
  And.intro (PtLocal.of_step rfl (ld_local (i := 169) (by decide) (by decide) (T := T2671)
      (r := 2023) (f := .decay 4 0) (ldf := rebuild 3) (s := .decay 4 0)
      (by kernel_rfl)
      (fun x l bs h => ScalarSrc.decay_val w h)
      (Cd := fun _ _ => True) (after := after_load_169)
      (fun g d pc a bs v hs hv => by
        obtain ⟨s, dw, dp, dx⟩ := d
        cases hs
        rw [next_load_169]
        simp only [hv]
        exact (across_pos trivial).symm)
      (M := T2672) (by kernel_rfl)
      (q' := (.ld 170, T2672)) (pts_mem (ip := 1) rfl)
      (fun x l g d v hl hM => And.intro trivial (And.intro rfl hM))
      hsc hl)) <|
  And.intro (PtLocal.of_step rfl (ld_local (i := 170) (by decide) (by decide) (T := T2672)
      (r := 2024) (f := .decay 4 1) (ldf := Thread.ldVal .same 32) (s := .decay 4 1)
      (by kernel_rfl)
      (fun x l bs h => ScalarSrc.decay_val' w h)
      (Cd := fun d v => Run.r2673_cond (valueOf
        ⟨d.site, d.w, d.p, valueEx d.x [(2024, v)]⟩))
      (after := after_load_170)
      (fun g d pc a bs v hs hv => by
        obtain ⟨s, dw, dp, dx⟩ := d
        cases hs
        rw [next_load_170]
        simp only [hv]
        first | done | rfl)
      (M := M2673) (by kernel_rfl)
      (q' := (.st 8, T2693)) (pts_mem (ip := 2) rfl)
      (fun x l g d v hl hM => by
        obtain ⟨hc, ho⟩ := r2673_spec hl
          (Table.holds_valueOf
            (d := ⟨d.site, d.w, d.p, valueEx d.x [(2024, v)]⟩)
            hM (by kernel_rfl))
        exact And.intro hc (And.intro rfl
          (Table.run_step hM ho
            (ks := [1793, 1794, 1795, 1796, 2158, 2159, 2160, 2161, 2162, 2163, 2164, 2165]) rfl
            (by kernel_rfl) (by kernel_rfl))))
      hsc hl)) <|
  And.intro (PtLocal.of_move (fun d e hσ he hok =>
      st_event F (j := 8) rfl (cert_code% 2693) rfl (tr := true) rfl rfl
        (r0 := 1793) (r1 := 1794) (r2 := 1795) (r3 := 1796) rfl (by kernel_rfl)
        (s := .state 0 3) (by kernel_rfl) hσ he hok)) <|
  True.intro

/-- The points of a lane that has made 154 matrix events of its tile. -/
theorem lpts_154 (F : Followed L mem0 X) (R : ComputeRef P L X) {w0 w : ℕ} (W : Warp L w0)
    {xs : ℕ → Inputs} (hsc : ScalarsRead (L := L) xs X w0) {l k N : ℕ} (hl : l < 32) :
    AllOf (PtLocal (L := L) xs w X w0 l k N 154) (pointsAt 154) :=
  And.intro (PtLocal.of_step rfl (wr_local R W (j := 8) (T := T2693)
      (Cd := fun d => Run.r2694_cond (valueOf
        ⟨d.site, d.w, d.p, d.x⟩))
      (after := after_matrixStoreWr_8)
      (fun g d row pc a bs hs => by
        obtain ⟨s, dw, dp, dx⟩ := d
        cases hs
        rw [next_matrixStoreWr_8]
        first | done | rfl)
      (q' := (.st 9, T2714)) (pts_mem (ip := 1) rfl)
      (fun x l g d hl hT => by
        obtain ⟨hc, ho⟩ := r2694_spec hl
          (Table.holds_valueOf
            (d := ⟨d.site, d.w, d.p, d.x⟩)
            hT (by kernel_rfl))
        exact And.intro hc (And.intro rfl
          (Table.run_step hT ho
            (ks := [1798, 1799, 1800, 1801, 2150, 2151, 2152, 2153, 2154, 2155, 2156, 2157]) rfl
            (by kernel_rfl) (by kernel_rfl))))
      hl)) <|
  And.intro (PtLocal.of_move (fun d e hσ he hok =>
      st_event F (j := 9) rfl (cert_code% 2714) rfl (tr := true) rfl rfl
        (r0 := 1798) (r1 := 1799) (r2 := 1800) (r3 := 1801) rfl (by kernel_rfl)
        (s := .state 1 3) (by kernel_rfl) hσ he hok)) <|
  True.intro

/-- The points of a lane that has made 155 matrix events of its tile. -/
theorem lpts_155 (F : Followed L mem0 X) (R : ComputeRef P L X) {w0 w : ℕ} (W : Warp L w0)
    {xs : ℕ → Inputs} (hsc : ScalarsRead (L := L) xs X w0) {l k N : ℕ} (hl : l < 32) :
    AllOf (PtLocal (L := L) xs w X w0 l k N 155) (pointsAt 155) :=
  And.intro (PtLocal.of_step rfl (wr_local R W (j := 9) (T := T2714)
      (Cd := fun _ => True) (after := after_matrixStoreWr_9)
      (fun g d row pc a bs hs => by
        obtain ⟨s, dw, dp, dx⟩ := d
        cases hs
        rw [next_matrixStoreWr_9]
        first | done | exact (across_pos trivial).symm)
      (q' := (.mma 88, T2715)) (pts_mem (ip := 1) rfl)
      (fun x l g d hl hT => And.intro trivial (And.intro rfl (Table.weaken hT (by kernel_rfl))))
      hl)) <|
  And.intro (PtLocal.of_mma (fun d e hσ he hok =>
      mma_local F R W (jj := 88) rfl (cert_code% 2715) rfl rfl rfl
        (a0 := 1806) (a1 := 1807) (a2 := 1808) (a3 := 1809) (b0 := 1628) (b1 := 1629) (c0 := 1168)
        (c1 := 1168) (c2 := 1168) (c3 := 1168) rfl (by kernel_rfl)
        (A := .keyBlockT 4) (B := .correction 0 0) (C := none) (by kernel_rfl) hl hσ he hok)) <|
  True.intro

/-- The points of a lane that has made 156 matrix events of its tile. -/
theorem lpts_156 (F : Followed L mem0 X) (R : ComputeRef P L X) {w0 w : ℕ} (W : Warp L w0)
    {xs : ℕ → Inputs} (hsc : ScalarsRead (L := L) xs X w0) {l k N : ℕ} (hl : l < 32) :
    AllOf (PtLocal (L := L) xs w X w0 l k N 156) (pointsAt 156) :=
  And.intro (PtLocal.of_mma (fun d e hσ he hok =>
      mma_local F R W (jj := 89) rfl (cert_code% 2716) rfl rfl rfl
        (a0 := 1806) (a1 := 1807) (a2 := 1808) (a3 := 1809) (b0 := 1634) (b1 := 1635) (c0 := 1168)
        (c1 := 1168) (c2 := 1168) (c3 := 1168) rfl (by kernel_rfl)
        (A := .keyBlockT 4) (B := .correction 0 1) (C := none) (by kernel_rfl) hl hσ he hok)) <|
  True.intro

/-- The points of a lane that has made 157 matrix events of its tile. -/
theorem lpts_157 (F : Followed L mem0 X) (R : ComputeRef P L X) {w0 w : ℕ} (W : Warp L w0)
    {xs : ℕ → Inputs} (hsc : ScalarsRead (L := L) xs X w0) {l k N : ℕ} (hl : l < 32) :
    AllOf (PtLocal (L := L) xs w X w0 l k N 157) (pointsAt 157) :=
  And.intro (PtLocal.of_mma (fun d e hσ he hok =>
      mma_local F R W (jj := 90) rfl (cert_code% 2717) rfl rfl rfl
        (a0 := 1806) (a1 := 1807) (a2 := 1808) (a3 := 1809) (b0 := 1652) (b1 := 1653) (c0 := 1168)
        (c1 := 1168) (c2 := 1168) (c3 := 1168) rfl (by kernel_rfl)
        (A := .keyBlockT 4) (B := .correction 1 0) (C := none) (by kernel_rfl) hl hσ he hok)) <|
  True.intro

/-- The points of a lane that has made 158 matrix events of its tile. -/
theorem lpts_158 (F : Followed L mem0 X) (R : ComputeRef P L X) {w0 w : ℕ} (W : Warp L w0)
    {xs : ℕ → Inputs} (hsc : ScalarsRead (L := L) xs X w0) {l k N : ℕ} (hl : l < 32) :
    AllOf (PtLocal (L := L) xs w X w0 l k N 158) (pointsAt 158) :=
  And.intro (PtLocal.of_mma (fun d e hσ he hok =>
      mma_local F R W (jj := 91) rfl (cert_code% 2718) rfl rfl rfl
        (a0 := 1806) (a1 := 1807) (a2 := 1808) (a3 := 1809) (b0 := 1658) (b1 := 1659) (c0 := 1168)
        (c1 := 1168) (c2 := 1168) (c3 := 1168) rfl (by kernel_rfl)
        (A := .keyBlockT 4) (B := .correction 1 1) (C := none) (by kernel_rfl) hl hσ he hok)) <|
  True.intro

/-- The points of a lane that has made 159 matrix events of its tile. -/
theorem lpts_159 (F : Followed L mem0 X) (R : ComputeRef P L X) {w0 w : ℕ} (W : Warp L w0)
    {xs : ℕ → Inputs} (hsc : ScalarsRead (L := L) xs X w0) {l k N : ℕ} (hl : l < 32) :
    AllOf (PtLocal (L := L) xs w X w0 l k N 159) (pointsAt 159) :=
  And.intro (PtLocal.of_step rfl (rd_local
      (fun g d pc a bs hs => by
        obtain ⟨s, dw, dp, dx⟩ := d
        cases hs
        rw [next_matrixLoad_41])
      (pts_mem (ip := 1) rfl))) <|
  And.intro (PtLocal.of_move (fun d e hσ he hok =>
      mx_event F (j := 41) (cert_code% 2720) rfl rfl rfl rfl rfl hσ he hok)) <|
  True.intro

/-- The points of a lane that has made 160 matrix events of its tile. -/
theorem lpts_160 (F : Followed L mem0 X) (R : ComputeRef P L X) {w0 w : ℕ} (W : Warp L w0)
    {xs : ℕ → Inputs} (hsc : ScalarsRead (L := L) xs X w0) {l k N : ℕ} (hl : l < 32) :
    AllOf (PtLocal (L := L) xs w X w0 l k N 160) (pointsAt 160) :=
  And.intro (PtLocal.of_step rfl (ld_local (i := 171) (by decide) (by decide) (T := T2721)
      (r := 2025) (f := .decay 5 0) (ldf := rebuild 3) (s := .decay 5 0)
      (by kernel_rfl)
      (fun x l bs h => ScalarSrc.decay_val w h)
      (Cd := fun _ _ => True) (after := after_load_171)
      (fun g d pc a bs v hs hv => by
        obtain ⟨s, dw, dp, dx⟩ := d
        cases hs
        rw [next_load_171]
        simp only [hv]
        exact (across_pos trivial).symm)
      (M := T2722) (by kernel_rfl)
      (q' := (.ld 172, T2722)) (pts_mem (ip := 1) rfl)
      (fun x l g d v hl hM => And.intro trivial (And.intro rfl hM))
      hsc hl)) <|
  And.intro (PtLocal.of_step rfl (ld_local (i := 172) (by decide) (by decide) (T := T2722)
      (r := 2026) (f := .decay 5 1) (ldf := Thread.ldVal .same 32) (s := .decay 5 1)
      (by kernel_rfl)
      (fun x l bs h => ScalarSrc.decay_val' w h)
      (Cd := fun d v => Run.r2723_cond (valueOf
        ⟨d.site, d.w, d.p, valueEx d.x [(2026, v)]⟩))
      (after := after_load_172)
      (fun g d pc a bs v hs hv => by
        obtain ⟨s, dw, dp, dx⟩ := d
        cases hs
        rw [next_load_172]
        simp only [hv]
        first | done | rfl)
      (M := M2723) (by kernel_rfl)
      (q' := (.st 10, T2743)) (pts_mem (ip := 2) rfl)
      (fun x l g d v hl hM => by
        obtain ⟨hc, ho⟩ := r2723_spec hl
          (Table.holds_valueOf
            (d := ⟨d.site, d.w, d.p, valueEx d.x [(2026, v)]⟩)
            hM (by kernel_rfl))
        exact And.intro hc (And.intro rfl
          (Table.run_step hM ho
            (ks := [1823, 1824, 1825, 1826, 2142, 2143, 2144, 2145, 2146, 2147, 2148, 2149]) rfl
            (by kernel_rfl) (by kernel_rfl))))
      hsc hl)) <|
  And.intro (PtLocal.of_move (fun d e hσ he hok =>
      st_event F (j := 10) rfl (cert_code% 2743) rfl (tr := true) rfl rfl
        (r0 := 1823) (r1 := 1824) (r2 := 1825) (r3 := 1826) rfl (by kernel_rfl)
        (s := .state 0 4) (by kernel_rfl) hσ he hok)) <|
  True.intro

/-- The points of a lane that has made 161 matrix events of its tile. -/
theorem lpts_161 (F : Followed L mem0 X) (R : ComputeRef P L X) {w0 w : ℕ} (W : Warp L w0)
    {xs : ℕ → Inputs} (hsc : ScalarsRead (L := L) xs X w0) {l k N : ℕ} (hl : l < 32) :
    AllOf (PtLocal (L := L) xs w X w0 l k N 161) (pointsAt 161) :=
  And.intro (PtLocal.of_step rfl (wr_local R W (j := 10) (T := T2743)
      (Cd := fun d => Run.r2744_cond (valueOf
        ⟨d.site, d.w, d.p, d.x⟩))
      (after := after_matrixStoreWr_10)
      (fun g d row pc a bs hs => by
        obtain ⟨s, dw, dp, dx⟩ := d
        cases hs
        rw [next_matrixStoreWr_10]
        first | done | rfl)
      (q' := (.st 11, T2764)) (pts_mem (ip := 1) rfl)
      (fun x l g d hl hT => by
        obtain ⟨hc, ho⟩ := r2744_spec hl
          (Table.holds_valueOf
            (d := ⟨d.site, d.w, d.p, d.x⟩)
            hT (by kernel_rfl))
        exact And.intro hc (And.intro rfl
          (Table.run_step hT ho
            (ks := [1828, 1829, 1830, 1831, 2134, 2135, 2136, 2137, 2138, 2139, 2140, 2141]) rfl
            (by kernel_rfl) (by kernel_rfl))))
      hl)) <|
  And.intro (PtLocal.of_move (fun d e hσ he hok =>
      st_event F (j := 11) rfl (cert_code% 2764) rfl (tr := true) rfl rfl
        (r0 := 1828) (r1 := 1829) (r2 := 1830) (r3 := 1831) rfl (by kernel_rfl)
        (s := .state 1 4) (by kernel_rfl) hσ he hok)) <|
  True.intro

/-- The points of a lane that has made 162 matrix events of its tile. -/
theorem lpts_162 (F : Followed L mem0 X) (R : ComputeRef P L X) {w0 w : ℕ} (W : Warp L w0)
    {xs : ℕ → Inputs} (hsc : ScalarsRead (L := L) xs X w0) {l k N : ℕ} (hl : l < 32) :
    AllOf (PtLocal (L := L) xs w X w0 l k N 162) (pointsAt 162) :=
  And.intro (PtLocal.of_step rfl (wr_local R W (j := 11) (T := T2764)
      (Cd := fun _ => True) (after := after_matrixStoreWr_11)
      (fun g d row pc a bs hs => by
        obtain ⟨s, dw, dp, dx⟩ := d
        cases hs
        rw [next_matrixStoreWr_11]
        first | done | exact (across_pos trivial).symm)
      (q' := (.mma 92, T2765)) (pts_mem (ip := 1) rfl)
      (fun x l g d hl hT => And.intro trivial (And.intro rfl (Table.weaken hT (by kernel_rfl))))
      hl)) <|
  And.intro (PtLocal.of_mma (fun d e hσ he hok =>
      mma_local F R W (jj := 92) rfl (cert_code% 2765) rfl rfl rfl
        (a0 := 1836) (a1 := 1837) (a2 := 1838) (a3 := 1839) (b0 := 1628) (b1 := 1629) (c0 := 1168)
        (c1 := 1168) (c2 := 1168) (c3 := 1168) rfl (by kernel_rfl)
        (A := .keyBlockT 5) (B := .correction 0 0) (C := none) (by kernel_rfl) hl hσ he hok)) <|
  True.intro

/-- The points of a lane that has made 163 matrix events of its tile. -/
theorem lpts_163 (F : Followed L mem0 X) (R : ComputeRef P L X) {w0 w : ℕ} (W : Warp L w0)
    {xs : ℕ → Inputs} (hsc : ScalarsRead (L := L) xs X w0) {l k N : ℕ} (hl : l < 32) :
    AllOf (PtLocal (L := L) xs w X w0 l k N 163) (pointsAt 163) :=
  And.intro (PtLocal.of_mma (fun d e hσ he hok =>
      mma_local F R W (jj := 93) rfl (cert_code% 2766) rfl rfl rfl
        (a0 := 1836) (a1 := 1837) (a2 := 1838) (a3 := 1839) (b0 := 1634) (b1 := 1635) (c0 := 1168)
        (c1 := 1168) (c2 := 1168) (c3 := 1168) rfl (by kernel_rfl)
        (A := .keyBlockT 5) (B := .correction 0 1) (C := none) (by kernel_rfl) hl hσ he hok)) <|
  True.intro

/-- The points of a lane that has made 164 matrix events of its tile. -/
theorem lpts_164 (F : Followed L mem0 X) (R : ComputeRef P L X) {w0 w : ℕ} (W : Warp L w0)
    {xs : ℕ → Inputs} (hsc : ScalarsRead (L := L) xs X w0) {l k N : ℕ} (hl : l < 32) :
    AllOf (PtLocal (L := L) xs w X w0 l k N 164) (pointsAt 164) :=
  And.intro (PtLocal.of_mma (fun d e hσ he hok =>
      mma_local F R W (jj := 94) rfl (cert_code% 2767) rfl rfl rfl
        (a0 := 1836) (a1 := 1837) (a2 := 1838) (a3 := 1839) (b0 := 1652) (b1 := 1653) (c0 := 1168)
        (c1 := 1168) (c2 := 1168) (c3 := 1168) rfl (by kernel_rfl)
        (A := .keyBlockT 5) (B := .correction 1 0) (C := none) (by kernel_rfl) hl hσ he hok)) <|
  True.intro

/-- The points of a lane that has made 165 matrix events of its tile. -/
theorem lpts_165 (F : Followed L mem0 X) (R : ComputeRef P L X) {w0 w : ℕ} (W : Warp L w0)
    {xs : ℕ → Inputs} (hsc : ScalarsRead (L := L) xs X w0) {l k N : ℕ} (hl : l < 32) :
    AllOf (PtLocal (L := L) xs w X w0 l k N 165) (pointsAt 165) :=
  And.intro (PtLocal.of_mma (fun d e hσ he hok =>
      mma_local F R W (jj := 95) rfl (cert_code% 2768) rfl rfl rfl
        (a0 := 1836) (a1 := 1837) (a2 := 1838) (a3 := 1839) (b0 := 1658) (b1 := 1659) (c0 := 1168)
        (c1 := 1168) (c2 := 1168) (c3 := 1168) rfl (by kernel_rfl)
        (A := .keyBlockT 5) (B := .correction 1 1) (C := none) (by kernel_rfl) hl hσ he hok)) <|
  True.intro

/-- The points of a lane that has made 166 matrix events of its tile. -/
theorem lpts_166 (F : Followed L mem0 X) (R : ComputeRef P L X) {w0 w : ℕ} (W : Warp L w0)
    {xs : ℕ → Inputs} (hsc : ScalarsRead (L := L) xs X w0) {l k N : ℕ} (hl : l < 32) :
    AllOf (PtLocal (L := L) xs w X w0 l k N 166) (pointsAt 166) :=
  And.intro (PtLocal.of_step rfl (rd_local
      (fun g d pc a bs hs => by
        obtain ⟨s, dw, dp, dx⟩ := d
        cases hs
        rw [next_matrixLoad_42])
      (pts_mem (ip := 1) rfl))) <|
  And.intro (PtLocal.of_move (fun d e hσ he hok =>
      mx_event F (j := 42) (cert_code% 2770) rfl rfl rfl rfl rfl hσ he hok)) <|
  True.intro

/-- The points of a lane that has made 167 matrix events of its tile. -/
theorem lpts_167 (F : Followed L mem0 X) (R : ComputeRef P L X) {w0 w : ℕ} (W : Warp L w0)
    {xs : ℕ → Inputs} (hsc : ScalarsRead (L := L) xs X w0) {l k N : ℕ} (hl : l < 32) :
    AllOf (PtLocal (L := L) xs w X w0 l k N 167) (pointsAt 167) :=
  And.intro (PtLocal.of_step rfl (ld_local (i := 173) (by decide) (by decide) (T := T2771)
      (r := 2027) (f := .decay 6 0) (ldf := rebuild 3) (s := .decay 6 0)
      (by kernel_rfl)
      (fun x l bs h => ScalarSrc.decay_val w h)
      (Cd := fun _ _ => True) (after := after_load_173)
      (fun g d pc a bs v hs hv => by
        obtain ⟨s, dw, dp, dx⟩ := d
        cases hs
        rw [next_load_173]
        simp only [hv]
        exact (across_pos trivial).symm)
      (M := T2772) (by kernel_rfl)
      (q' := (.ld 174, T2772)) (pts_mem (ip := 1) rfl)
      (fun x l g d v hl hM => And.intro trivial (And.intro rfl hM))
      hsc hl)) <|
  And.intro (PtLocal.of_step rfl (ld_local (i := 174) (by decide) (by decide) (T := T2772)
      (r := 2028) (f := .decay 6 1) (ldf := Thread.ldVal .same 32) (s := .decay 6 1)
      (by kernel_rfl)
      (fun x l bs h => ScalarSrc.decay_val' w h)
      (Cd := fun d v => Run.r2773_cond (valueOf
        ⟨d.site, d.w, d.p, valueEx d.x [(2028, v)]⟩))
      (after := after_load_174)
      (fun g d pc a bs v hs hv => by
        obtain ⟨s, dw, dp, dx⟩ := d
        cases hs
        rw [next_load_174]
        simp only [hv]
        first | done | rfl)
      (M := M2773) (by kernel_rfl)
      (q' := (.st 12, T2793)) (pts_mem (ip := 2) rfl)
      (fun x l g d v hl hM => by
        obtain ⟨hc, ho⟩ := r2773_spec hl
          (Table.holds_valueOf
            (d := ⟨d.site, d.w, d.p, valueEx d.x [(2028, v)]⟩)
            hM (by kernel_rfl))
        exact And.intro hc (And.intro rfl
          (Table.run_step hM ho
            (ks := [1853, 1854, 1855, 1856, 2126, 2127, 2128, 2129, 2130, 2131, 2132, 2133]) rfl
            (by kernel_rfl) (by kernel_rfl))))
      hsc hl)) <|
  And.intro (PtLocal.of_move (fun d e hσ he hok =>
      st_event F (j := 12) rfl (cert_code% 2793) rfl (tr := true) rfl rfl
        (r0 := 1853) (r1 := 1854) (r2 := 1855) (r3 := 1856) rfl (by kernel_rfl)
        (s := .state 0 5) (by kernel_rfl) hσ he hok)) <|
  True.intro

/-- The points of a lane that has made 168 matrix events of its tile. -/
theorem lpts_168 (F : Followed L mem0 X) (R : ComputeRef P L X) {w0 w : ℕ} (W : Warp L w0)
    {xs : ℕ → Inputs} (hsc : ScalarsRead (L := L) xs X w0) {l k N : ℕ} (hl : l < 32) :
    AllOf (PtLocal (L := L) xs w X w0 l k N 168) (pointsAt 168) :=
  And.intro (PtLocal.of_step rfl (wr_local R W (j := 12) (T := T2793)
      (Cd := fun d => Run.r2794_cond (valueOf
        ⟨d.site, d.w, d.p, d.x⟩))
      (after := after_matrixStoreWr_12)
      (fun g d row pc a bs hs => by
        obtain ⟨s, dw, dp, dx⟩ := d
        cases hs
        rw [next_matrixStoreWr_12]
        first | done | rfl)
      (q' := (.st 13, T2814)) (pts_mem (ip := 1) rfl)
      (fun x l g d hl hT => by
        obtain ⟨hc, ho⟩ := r2794_spec hl
          (Table.holds_valueOf
            (d := ⟨d.site, d.w, d.p, d.x⟩)
            hT (by kernel_rfl))
        exact And.intro hc (And.intro rfl
          (Table.run_step hT ho
            (ks := [1858, 1859, 1860, 1861, 2118, 2119, 2120, 2121, 2122, 2123, 2124, 2125]) rfl
            (by kernel_rfl) (by kernel_rfl))))
      hl)) <|
  And.intro (PtLocal.of_move (fun d e hσ he hok =>
      st_event F (j := 13) rfl (cert_code% 2814) rfl (tr := true) rfl rfl
        (r0 := 1858) (r1 := 1859) (r2 := 1860) (r3 := 1861) rfl (by kernel_rfl)
        (s := .state 1 5) (by kernel_rfl) hσ he hok)) <|
  True.intro

/-- The points of a lane that has made 169 matrix events of its tile. -/
theorem lpts_169 (F : Followed L mem0 X) (R : ComputeRef P L X) {w0 w : ℕ} (W : Warp L w0)
    {xs : ℕ → Inputs} (hsc : ScalarsRead (L := L) xs X w0) {l k N : ℕ} (hl : l < 32) :
    AllOf (PtLocal (L := L) xs w X w0 l k N 169) (pointsAt 169) :=
  And.intro (PtLocal.of_step rfl (wr_local R W (j := 13) (T := T2814)
      (Cd := fun _ => True) (after := after_matrixStoreWr_13)
      (fun g d row pc a bs hs => by
        obtain ⟨s, dw, dp, dx⟩ := d
        cases hs
        rw [next_matrixStoreWr_13]
        first | done | exact (across_pos trivial).symm)
      (q' := (.mma 96, T2815)) (pts_mem (ip := 1) rfl)
      (fun x l g d hl hT => And.intro trivial (And.intro rfl (Table.weaken hT (by kernel_rfl))))
      hl)) <|
  And.intro (PtLocal.of_mma (fun d e hσ he hok =>
      mma_local F R W (jj := 96) rfl (cert_code% 2815) rfl rfl rfl
        (a0 := 1866) (a1 := 1867) (a2 := 1868) (a3 := 1869) (b0 := 1628) (b1 := 1629) (c0 := 1168)
        (c1 := 1168) (c2 := 1168) (c3 := 1168) rfl (by kernel_rfl)
        (A := .keyBlockT 6) (B := .correction 0 0) (C := none) (by kernel_rfl) hl hσ he hok)) <|
  True.intro

/-- The points of a lane that has made 170 matrix events of its tile. -/
theorem lpts_170 (F : Followed L mem0 X) (R : ComputeRef P L X) {w0 w : ℕ} (W : Warp L w0)
    {xs : ℕ → Inputs} (hsc : ScalarsRead (L := L) xs X w0) {l k N : ℕ} (hl : l < 32) :
    AllOf (PtLocal (L := L) xs w X w0 l k N 170) (pointsAt 170) :=
  And.intro (PtLocal.of_mma (fun d e hσ he hok =>
      mma_local F R W (jj := 97) rfl (cert_code% 2816) rfl rfl rfl
        (a0 := 1866) (a1 := 1867) (a2 := 1868) (a3 := 1869) (b0 := 1634) (b1 := 1635) (c0 := 1168)
        (c1 := 1168) (c2 := 1168) (c3 := 1168) rfl (by kernel_rfl)
        (A := .keyBlockT 6) (B := .correction 0 1) (C := none) (by kernel_rfl) hl hσ he hok)) <|
  True.intro

/-- The points of a lane that has made 171 matrix events of its tile. -/
theorem lpts_171 (F : Followed L mem0 X) (R : ComputeRef P L X) {w0 w : ℕ} (W : Warp L w0)
    {xs : ℕ → Inputs} (hsc : ScalarsRead (L := L) xs X w0) {l k N : ℕ} (hl : l < 32) :
    AllOf (PtLocal (L := L) xs w X w0 l k N 171) (pointsAt 171) :=
  And.intro (PtLocal.of_mma (fun d e hσ he hok =>
      mma_local F R W (jj := 98) rfl (cert_code% 2817) rfl rfl rfl
        (a0 := 1866) (a1 := 1867) (a2 := 1868) (a3 := 1869) (b0 := 1652) (b1 := 1653) (c0 := 1168)
        (c1 := 1168) (c2 := 1168) (c3 := 1168) rfl (by kernel_rfl)
        (A := .keyBlockT 6) (B := .correction 1 0) (C := none) (by kernel_rfl) hl hσ he hok)) <|
  True.intro

/-- The points of a lane that has made 172 matrix events of its tile. -/
theorem lpts_172 (F : Followed L mem0 X) (R : ComputeRef P L X) {w0 w : ℕ} (W : Warp L w0)
    {xs : ℕ → Inputs} (hsc : ScalarsRead (L := L) xs X w0) {l k N : ℕ} (hl : l < 32) :
    AllOf (PtLocal (L := L) xs w X w0 l k N 172) (pointsAt 172) :=
  And.intro (PtLocal.of_mma (fun d e hσ he hok =>
      mma_local F R W (jj := 99) rfl (cert_code% 2818) rfl rfl rfl
        (a0 := 1866) (a1 := 1867) (a2 := 1868) (a3 := 1869) (b0 := 1658) (b1 := 1659) (c0 := 1168)
        (c1 := 1168) (c2 := 1168) (c3 := 1168) rfl (by kernel_rfl)
        (A := .keyBlockT 6) (B := .correction 1 1) (C := none) (by kernel_rfl) hl hσ he hok)) <|
  True.intro

/-- The points of a lane that has made 173 matrix events of its tile. -/
theorem lpts_173 (F : Followed L mem0 X) (R : ComputeRef P L X) {w0 w : ℕ} (W : Warp L w0)
    {xs : ℕ → Inputs} (hsc : ScalarsRead (L := L) xs X w0) {l k N : ℕ} (hl : l < 32) :
    AllOf (PtLocal (L := L) xs w X w0 l k N 173) (pointsAt 173) :=
  And.intro (PtLocal.of_step rfl (rd_local
      (fun g d pc a bs hs => by
        obtain ⟨s, dw, dp, dx⟩ := d
        cases hs
        rw [next_matrixLoad_43])
      (pts_mem (ip := 1) rfl))) <|
  And.intro (PtLocal.of_move (fun d e hσ he hok =>
      mx_event F (j := 43) (cert_code% 2820) rfl rfl rfl rfl rfl hσ he hok)) <|
  True.intro

/-- The points of a lane that has made 174 matrix events of its tile. -/
theorem lpts_174 (F : Followed L mem0 X) (R : ComputeRef P L X) {w0 w : ℕ} (W : Warp L w0)
    {xs : ℕ → Inputs} (hsc : ScalarsRead (L := L) xs X w0) {l k N : ℕ} (hl : l < 32) :
    AllOf (PtLocal (L := L) xs w X w0 l k N 174) (pointsAt 174) :=
  And.intro (PtLocal.of_step rfl (ld_local (i := 175) (by decide) (by decide) (T := T2821)
      (r := 2029) (f := .decay 7 0) (ldf := rebuild 3) (s := .decay 7 0)
      (by kernel_rfl)
      (fun x l bs h => ScalarSrc.decay_val w h)
      (Cd := fun _ _ => True) (after := after_load_175)
      (fun g d pc a bs v hs hv => by
        obtain ⟨s, dw, dp, dx⟩ := d
        cases hs
        rw [next_load_175]
        simp only [hv]
        exact (across_pos trivial).symm)
      (M := T2822) (by kernel_rfl)
      (q' := (.ld 176, T2822)) (pts_mem (ip := 1) rfl)
      (fun x l g d v hl hM => And.intro trivial (And.intro rfl hM))
      hsc hl)) <|
  And.intro (PtLocal.of_step rfl (ld_local (i := 176) (by decide) (by decide) (T := T2822)
      (r := 2030) (f := .decay 7 1) (ldf := Thread.ldVal .same 32) (s := .decay 7 1)
      (by kernel_rfl)
      (fun x l bs h => ScalarSrc.decay_val' w h)
      (Cd := fun d v => Run.r2823_cond (valueOf
        ⟨d.site, d.w, d.p, valueEx d.x [(2030, v)]⟩))
      (after := after_load_176)
      (fun g d pc a bs v hs hv => by
        obtain ⟨s, dw, dp, dx⟩ := d
        cases hs
        rw [next_load_176]
        simp only [hv]
        first | done | rfl)
      (M := M2823) (by kernel_rfl)
      (q' := (.st 14, T2843)) (pts_mem (ip := 2) rfl)
      (fun x l g d v hl hM => by
        obtain ⟨hc, ho⟩ := r2823_spec hl
          (Table.holds_valueOf
            (d := ⟨d.site, d.w, d.p, valueEx d.x [(2030, v)]⟩)
            hM (by kernel_rfl))
        exact And.intro hc (And.intro rfl
          (Table.run_step hM ho
            (ks := [1883, 1884, 1885, 1886, 2214, 2215, 2216, 2217, 2218, 2219, 2220, 2221]) rfl
            (by kernel_rfl) (by kernel_rfl))))
      hsc hl)) <|
  And.intro (PtLocal.of_move (fun d e hσ he hok =>
      st_event F (j := 14) rfl (cert_code% 2843) rfl (tr := true) rfl rfl
        (r0 := 1883) (r1 := 1884) (r2 := 1885) (r3 := 1886) rfl (by kernel_rfl)
        (s := .state 0 6) (by kernel_rfl) hσ he hok)) <|
  True.intro

/-- The points of a lane that has made 175 matrix events of its tile. -/
theorem lpts_175 (F : Followed L mem0 X) (R : ComputeRef P L X) {w0 w : ℕ} (W : Warp L w0)
    {xs : ℕ → Inputs} (hsc : ScalarsRead (L := L) xs X w0) {l k N : ℕ} (hl : l < 32) :
    AllOf (PtLocal (L := L) xs w X w0 l k N 175) (pointsAt 175) :=
  And.intro (PtLocal.of_step rfl (wr_local R W (j := 14) (T := T2843)
      (Cd := fun d => Run.r2844_cond (valueOf
        ⟨d.site, d.w, d.p, d.x⟩))
      (after := after_matrixStoreWr_14)
      (fun g d row pc a bs hs => by
        obtain ⟨s, dw, dp, dx⟩ := d
        cases hs
        rw [next_matrixStoreWr_14]
        first | done | rfl)
      (q' := (.st 15, T2864)) (pts_mem (ip := 1) rfl)
      (fun x l g d hl hT => by
        obtain ⟨hc, ho⟩ := r2844_spec hl
          (Table.holds_valueOf
            (d := ⟨d.site, d.w, d.p, d.x⟩)
            hT (by kernel_rfl))
        exact And.intro hc (And.intro rfl
          (Table.run_step hT ho
            (ks := [1888, 1889, 1890, 1891, 2222, 2223, 2224, 2225, 2226, 2227, 2228, 2229]) rfl
            (by kernel_rfl) (by kernel_rfl))))
      hl)) <|
  And.intro (PtLocal.of_move (fun d e hσ he hok =>
      st_event F (j := 15) rfl (cert_code% 2864) rfl (tr := true) rfl rfl
        (r0 := 1888) (r1 := 1889) (r2 := 1890) (r3 := 1891) rfl (by kernel_rfl)
        (s := .state 1 6) (by kernel_rfl) hσ he hok)) <|
  True.intro

/-- The points of a lane that has made 176 matrix events of its tile. -/
theorem lpts_176 (F : Followed L mem0 X) (R : ComputeRef P L X) {w0 w : ℕ} (W : Warp L w0)
    {xs : ℕ → Inputs} (hsc : ScalarsRead (L := L) xs X w0) {l k N : ℕ} (hl : l < 32) :
    AllOf (PtLocal (L := L) xs w X w0 l k N 176) (pointsAt 176) :=
  And.intro (PtLocal.of_step rfl (wr_local R W (j := 15) (T := T2864)
      (Cd := fun _ => True) (after := after_matrixStoreWr_15)
      (fun g d row pc a bs hs => by
        obtain ⟨s, dw, dp, dx⟩ := d
        cases hs
        rw [next_matrixStoreWr_15]
        first | done | exact (across_pos trivial).symm)
      (q' := (.mma 100, T2865)) (pts_mem (ip := 1) rfl)
      (fun x l g d hl hT => And.intro trivial (And.intro rfl (Table.weaken hT (by kernel_rfl))))
      hl)) <|
  And.intro (PtLocal.of_mma (fun d e hσ he hok =>
      mma_local F R W (jj := 100) rfl (cert_code% 2865) rfl rfl rfl
        (a0 := 1896) (a1 := 1897) (a2 := 1898) (a3 := 1899) (b0 := 1628) (b1 := 1629) (c0 := 1168)
        (c1 := 1168) (c2 := 1168) (c3 := 1168) rfl (by kernel_rfl)
        (A := .keyBlockT 7) (B := .correction 0 0) (C := none) (by kernel_rfl) hl hσ he hok)) <|
  True.intro

/-- The points of a lane that has made 177 matrix events of its tile. -/
theorem lpts_177 (F : Followed L mem0 X) (R : ComputeRef P L X) {w0 w : ℕ} (W : Warp L w0)
    {xs : ℕ → Inputs} (hsc : ScalarsRead (L := L) xs X w0) {l k N : ℕ} (hl : l < 32) :
    AllOf (PtLocal (L := L) xs w X w0 l k N 177) (pointsAt 177) :=
  And.intro (PtLocal.of_mma (fun d e hσ he hok =>
      mma_local F R W (jj := 101) rfl (cert_code% 2866) rfl rfl rfl
        (a0 := 1896) (a1 := 1897) (a2 := 1898) (a3 := 1899) (b0 := 1634) (b1 := 1635) (c0 := 1168)
        (c1 := 1168) (c2 := 1168) (c3 := 1168) rfl (by kernel_rfl)
        (A := .keyBlockT 7) (B := .correction 0 1) (C := none) (by kernel_rfl) hl hσ he hok)) <|
  True.intro

/-- The points of a lane that has made 178 matrix events of its tile. -/
theorem lpts_178 (F : Followed L mem0 X) (R : ComputeRef P L X) {w0 w : ℕ} (W : Warp L w0)
    {xs : ℕ → Inputs} (hsc : ScalarsRead (L := L) xs X w0) {l k N : ℕ} (hl : l < 32) :
    AllOf (PtLocal (L := L) xs w X w0 l k N 178) (pointsAt 178) :=
  And.intro (PtLocal.of_mma (fun d e hσ he hok =>
      mma_local F R W (jj := 102) rfl (cert_code% 2867) rfl rfl rfl
        (a0 := 1896) (a1 := 1897) (a2 := 1898) (a3 := 1899) (b0 := 1652) (b1 := 1653) (c0 := 1168)
        (c1 := 1168) (c2 := 1168) (c3 := 1168) rfl (by kernel_rfl)
        (A := .keyBlockT 7) (B := .correction 1 0) (C := none) (by kernel_rfl) hl hσ he hok)) <|
  True.intro

/-- The points of a lane that has made 179 matrix events of its tile. -/
theorem lpts_179 (F : Followed L mem0 X) (R : ComputeRef P L X) {w0 w : ℕ} (W : Warp L w0)
    {xs : ℕ → Inputs} (hsc : ScalarsRead (L := L) xs X w0) {l k N : ℕ} (hl : l < 32) :
    AllOf (PtLocal (L := L) xs w X w0 l k N 179) (pointsAt 179) :=
  And.intro (PtLocal.of_mma (fun d e hσ he hok =>
      mma_local F R W (jj := 103) rfl (cert_code% 2868) rfl rfl rfl
        (a0 := 1896) (a1 := 1897) (a2 := 1898) (a3 := 1899) (b0 := 1658) (b1 := 1659) (c0 := 1168)
        (c1 := 1168) (c2 := 1168) (c3 := 1168) rfl (by kernel_rfl)
        (A := .keyBlockT 7) (B := .correction 1 1) (C := none) (by kernel_rfl) hl hσ he hok)) <|
  True.intro

/-- The points of a lane that has made 180 matrix events of its tile. -/
theorem lpts_180 (F : Followed L mem0 X) (R : ComputeRef P L X) {w0 w : ℕ} (W : Warp L w0)
    {xs : ℕ → Inputs} (hsc : ScalarsRead (L := L) xs X w0) {l k N : ℕ} (hl : l < 32) :
    AllOf (PtLocal (L := L) xs w X w0 l k N 180) (pointsAt 180) :=
  And.intro (PtLocal.of_move (fun d e hσ he hok =>
      st_event F (j := 16) rfl (cert_code% 2889) rfl (tr := true) rfl rfl
        (r0 := 1912) (r1 := 1913) (r2 := 1914) (r3 := 1915) rfl (by kernel_rfl)
        (s := .state 0 7) (by kernel_rfl) hσ he hok)) <|
  True.intro

/-- The points of a lane that has made 181 matrix events of its tile. -/
theorem lpts_181 (F : Followed L mem0 X) (R : ComputeRef P L X) {w0 w : ℕ} (W : Warp L w0)
    {xs : ℕ → Inputs} (hsc : ScalarsRead (L := L) xs X w0) {l k N : ℕ} (hl : l < 32) :
    AllOf (PtLocal (L := L) xs w X w0 l k N 181) (pointsAt 181) :=
  And.intro (PtLocal.of_step rfl (wr_local R W (j := 16) (T := T2889)
      (Cd := fun d => Run.r2890_cond (valueOf
        ⟨d.site, d.w, d.p, d.x⟩))
      (after := after_matrixStoreWr_16)
      (fun g d row pc a bs hs => by
        obtain ⟨s, dw, dp, dx⟩ := d
        cases hs
        rw [next_matrixStoreWr_16]
        first | done | rfl)
      (q' := (.st 17, T2910)) (pts_mem (ip := 1) rfl)
      (fun x l g d hl hT => by
        obtain ⟨hc, ho⟩ := r2890_spec hl
          (Table.holds_valueOf
            (d := ⟨d.site, d.w, d.p, d.x⟩)
            hT (by kernel_rfl))
        exact And.intro hc (And.intro rfl
          (Table.run_step hT ho
            (ks := [1917, 1918, 1919, 1920, 2238, 2239, 2240, 2241, 2242, 2243, 2244, 2245]) rfl
            (by kernel_rfl) (by kernel_rfl))))
      hl)) <|
  And.intro (PtLocal.of_move (fun d e hσ he hok =>
      st_event F (j := 17) rfl (cert_code% 2910) rfl (tr := true) rfl rfl
        (r0 := 1917) (r1 := 1918) (r2 := 1919) (r3 := 1920) rfl (by kernel_rfl)
        (s := .state 1 7) (by kernel_rfl) hσ he hok)) <|
  True.intro

/-- The operands of a multiply-accumulate instance of ordinal 0 (instruction 2194: ldmatrix). -/
theorem mops_0 (F : Followed L mem0 X) (R : ComputeRef P L X) (E : LoopExit P L X)
    {w0 w N : ℕ} (W : Warp L w0) (hN : N % 182 = 0) {xs : ℕ → Inputs}
    (IH : Val (L := L) xs w X w0 N) : MmaClaim X w0 N :=
  move_claim F R E W hN (pt := .mx 0) rfl (T := T2194) (ip := 1) (by decide) rfl
    (fun k d e hσ he hok =>
      mx_event F (j := 0) (cert_code% 2194) rfl rfl rfl rfl rfl hσ he hok)
    IH

/-- The operands of a multiply-accumulate instance of ordinal 1 (instruction 2196: ldmatrix). -/
theorem mops_1 (F : Followed L mem0 X) (R : ComputeRef P L X) (E : LoopExit P L X)
    {w0 w N : ℕ} (W : Warp L w0) (hN : N % 182 = 1) {xs : ℕ → Inputs}
    (IH : Val (L := L) xs w X w0 N) : MmaClaim X w0 N :=
  move_claim F R E W hN (pt := .mx 1) rfl (T := T2196) (ip := 1) (by decide) rfl
    (fun k d e hσ he hok =>
      mx_event F (j := 1) (cert_code% 2196) rfl rfl rfl rfl rfl hσ he hok)
    IH

/-- The operands of a multiply-accumulate instance of ordinal 2 (instruction 2197: ldmatrix). -/
theorem mops_2 (F : Followed L mem0 X) (R : ComputeRef P L X) (E : LoopExit P L X)
    {w0 w N : ℕ} (W : Warp L w0) (hN : N % 182 = 2) {xs : ℕ → Inputs}
    (IH : Val (L := L) xs w X w0 N) : MmaClaim X w0 N :=
  move_claim F R E W hN (pt := .mx 2) rfl (T := T2197) (ip := 1) (by decide) rfl
    (fun k d e hσ he hok =>
      mx_event F (j := 2) (cert_code% 2197) rfl rfl rfl rfl rfl hσ he hok)
    IH

/-- The operands of a multiply-accumulate instance of ordinal 3 (instruction 2198: ldmatrix). -/
theorem mops_3 (F : Followed L mem0 X) (R : ComputeRef P L X) (E : LoopExit P L X)
    {w0 w N : ℕ} (W : Warp L w0) (hN : N % 182 = 3) {xs : ℕ → Inputs}
    (IH : Val (L := L) xs w X w0 N) : MmaClaim X w0 N :=
  move_claim F R E W hN (pt := .mx 3) rfl (T := T2198) (ip := 1) (by decide) rfl
    (fun k d e hσ he hok =>
      mx_event F (j := 3) (cert_code% 2198) rfl rfl rfl rfl rfl hσ he hok)
    IH

/-- The operands of a multiply-accumulate instance of ordinal 4 (instruction 2200: mma). -/
theorem mops_4 (F : Followed L mem0 X) (R : ComputeRef P L X) (E : LoopExit P L X)
    {w0 w N : ℕ} (W : Warp L w0) (hN : N % 182 = 4) {xs : ℕ → Inputs}
    (IH : Val (L := L) xs w X w0 N) : MmaClaim X w0 N :=
  mma_claim F R E W hN (jj := 0) rfl rfl (cert_code% 2200) rfl rfl rfl
    (a0 := 1162) (a1 := 1163) (a2 := 1164) (a3 := 1165) (b0 := 1166) (b1 := 1167) (c0 := 1168)
    (c1 := 1168) (c2 := 1168) (c3 := 1168) rfl (by kernel_rfl)
    (T := T2200) (ip := 0) (by decide) rfl
    (A := .keyBlock .kd 0) (B := .stateBlock 0 0 0) (C := none) (by kernel_rfl) IH

/-- The operands of a multiply-accumulate instance of ordinal 5 (instruction 2201: mma). -/
theorem mops_5 (F : Followed L mem0 X) (R : ComputeRef P L X) (E : LoopExit P L X)
    {w0 w N : ℕ} (W : Warp L w0) (hN : N % 182 = 5) {xs : ℕ → Inputs}
    (IH : Val (L := L) xs w X w0 N) : MmaClaim X w0 N :=
  mma_claim F R E W hN (jj := 1) rfl rfl (cert_code% 2201) rfl rfl rfl
    (a0 := 1162) (a1 := 1163) (a2 := 1164) (a3 := 1165) (b0 := 1169) (b1 := 1170) (c0 := 1168)
    (c1 := 1168) (c2 := 1168) (c3 := 1168) rfl (by kernel_rfl)
    (T := T2201) (ip := 0) (by decide) rfl
    (A := .keyBlock .kd 0) (B := .stateBlock 0 1 0) (C := none) (by kernel_rfl) IH

/-- The operands of a multiply-accumulate instance of ordinal 6 (instruction 2202: mma). -/
theorem mops_6 (F : Followed L mem0 X) (R : ComputeRef P L X) (E : LoopExit P L X)
    {w0 w N : ℕ} (W : Warp L w0) (hN : N % 182 = 6) {xs : ℕ → Inputs}
    (IH : Val (L := L) xs w X w0 N) : MmaClaim X w0 N :=
  mma_claim F R E W hN (jj := 2) rfl rfl (cert_code% 2202) rfl rfl rfl
    (a0 := 1171) (a1 := 1172) (a2 := 1173) (a3 := 1174) (b0 := 1166) (b1 := 1167) (c0 := 1168)
    (c1 := 1168) (c2 := 1168) (c3 := 1168) rfl (by kernel_rfl)
    (T := T2202) (ip := 0) (by decide) rfl
    (A := .keyBlock .qd 0) (B := .stateBlock 0 0 0) (C := none) (by kernel_rfl) IH

/-- The operands of a multiply-accumulate instance of ordinal 7 (instruction 2203: mma). -/
theorem mops_7 (F : Followed L mem0 X) (R : ComputeRef P L X) (E : LoopExit P L X)
    {w0 w N : ℕ} (W : Warp L w0) (hN : N % 182 = 7) {xs : ℕ → Inputs}
    (IH : Val (L := L) xs w X w0 N) : MmaClaim X w0 N :=
  mma_claim F R E W hN (jj := 3) rfl rfl (cert_code% 2203) rfl rfl rfl
    (a0 := 1171) (a1 := 1172) (a2 := 1173) (a3 := 1174) (b0 := 1169) (b1 := 1170) (c0 := 1168)
    (c1 := 1168) (c2 := 1168) (c3 := 1168) rfl (by kernel_rfl)
    (T := T2203) (ip := 0) (by decide) rfl
    (A := .keyBlock .qd 0) (B := .stateBlock 0 1 0) (C := none) (by kernel_rfl) IH

/-- The operands of a multiply-accumulate instance of ordinal 8 (instruction 2205: ldmatrix). -/
theorem mops_8 (F : Followed L mem0 X) (R : ComputeRef P L X) (E : LoopExit P L X)
    {w0 w N : ℕ} (W : Warp L w0) (hN : N % 182 = 8) {xs : ℕ → Inputs}
    (IH : Val (L := L) xs w X w0 N) : MmaClaim X w0 N :=
  move_claim F R E W hN (pt := .mx 4) rfl (T := T2205) (ip := 1) (by decide) rfl
    (fun k d e hσ he hok =>
      mx_event F (j := 4) (cert_code% 2205) rfl rfl rfl rfl rfl hσ he hok)
    IH

/-- The operands of a multiply-accumulate instance of ordinal 9 (instruction 2207: ldmatrix). -/
theorem mops_9 (F : Followed L mem0 X) (R : ComputeRef P L X) (E : LoopExit P L X)
    {w0 w N : ℕ} (W : Warp L w0) (hN : N % 182 = 9) {xs : ℕ → Inputs}
    (IH : Val (L := L) xs w X w0 N) : MmaClaim X w0 N :=
  move_claim F R E W hN (pt := .mx 5) rfl (T := T2207) (ip := 1) (by decide) rfl
    (fun k d e hσ he hok =>
      mx_event F (j := 5) (cert_code% 2207) rfl rfl rfl rfl rfl hσ he hok)
    IH

/-- The operands of a multiply-accumulate instance of ordinal 10 (instruction 2208: ldmatrix). -/
theorem mops_10 (F : Followed L mem0 X) (R : ComputeRef P L X) (E : LoopExit P L X)
    {w0 w N : ℕ} (W : Warp L w0) (hN : N % 182 = 10) {xs : ℕ → Inputs}
    (IH : Val (L := L) xs w X w0 N) : MmaClaim X w0 N :=
  move_claim F R E W hN (pt := .mx 6) rfl (T := T2208) (ip := 1) (by decide) rfl
    (fun k d e hσ he hok =>
      mx_event F (j := 6) (cert_code% 2208) rfl rfl rfl rfl rfl hσ he hok)
    IH

/-- The operands of a multiply-accumulate instance of ordinal 11 (instruction 2209: mma). -/
theorem mops_11 (F : Followed L mem0 X) (R : ComputeRef P L X) (E : LoopExit P L X)
    {w0 w N : ℕ} (W : Warp L w0) (hN : N % 182 = 11) {xs : ℕ → Inputs}
    (IH : Val (L := L) xs w X w0 N) : MmaClaim X w0 N :=
  mma_claim F R E W hN (jj := 4) rfl rfl (cert_code% 2209) rfl rfl rfl
    (a0 := 1162) (a1 := 1163) (a2 := 1164) (a3 := 1165) (b0 := 1178) (b1 := 1179) (c0 := 1168)
    (c1 := 1168) (c2 := 1168) (c3 := 1168) rfl (by kernel_rfl)
    (T := T2209) (ip := 0) (by decide) rfl
    (A := .keyBlock .kd 0) (B := .stateBlock 1 0 0) (C := none) (by kernel_rfl) IH

/-- The operands of a multiply-accumulate instance of ordinal 12 (instruction 2210: mma). -/
theorem mops_12 (F : Followed L mem0 X) (R : ComputeRef P L X) (E : LoopExit P L X)
    {w0 w N : ℕ} (W : Warp L w0) (hN : N % 182 = 12) {xs : ℕ → Inputs}
    (IH : Val (L := L) xs w X w0 N) : MmaClaim X w0 N :=
  mma_claim F R E W hN (jj := 5) rfl rfl (cert_code% 2210) rfl rfl rfl
    (a0 := 1162) (a1 := 1163) (a2 := 1164) (a3 := 1165) (b0 := 1180) (b1 := 1181) (c0 := 1168)
    (c1 := 1168) (c2 := 1168) (c3 := 1168) rfl (by kernel_rfl)
    (T := T2210) (ip := 0) (by decide) rfl
    (A := .keyBlock .kd 0) (B := .stateBlock 1 1 0) (C := none) (by kernel_rfl) IH

/-- The operands of a multiply-accumulate instance of ordinal 13 (instruction 2211: mma). -/
theorem mops_13 (F : Followed L mem0 X) (R : ComputeRef P L X) (E : LoopExit P L X)
    {w0 w N : ℕ} (W : Warp L w0) (hN : N % 182 = 13) {xs : ℕ → Inputs}
    (IH : Val (L := L) xs w X w0 N) : MmaClaim X w0 N :=
  mma_claim F R E W hN (jj := 6) rfl rfl (cert_code% 2211) rfl rfl rfl
    (a0 := 1171) (a1 := 1172) (a2 := 1173) (a3 := 1174) (b0 := 1178) (b1 := 1179) (c0 := 1168)
    (c1 := 1168) (c2 := 1168) (c3 := 1168) rfl (by kernel_rfl)
    (T := T2211) (ip := 0) (by decide) rfl
    (A := .keyBlock .qd 0) (B := .stateBlock 1 0 0) (C := none) (by kernel_rfl) IH

/-- The operands of a multiply-accumulate instance of ordinal 14 (instruction 2212: mma). -/
theorem mops_14 (F : Followed L mem0 X) (R : ComputeRef P L X) (E : LoopExit P L X)
    {w0 w N : ℕ} (W : Warp L w0) (hN : N % 182 = 14) {xs : ℕ → Inputs}
    (IH : Val (L := L) xs w X w0 N) : MmaClaim X w0 N :=
  mma_claim F R E W hN (jj := 7) rfl rfl (cert_code% 2212) rfl rfl rfl
    (a0 := 1171) (a1 := 1172) (a2 := 1173) (a3 := 1174) (b0 := 1180) (b1 := 1181) (c0 := 1168)
    (c1 := 1168) (c2 := 1168) (c3 := 1168) rfl (by kernel_rfl)
    (T := T2212) (ip := 0) (by decide) rfl
    (A := .keyBlock .qd 0) (B := .stateBlock 1 1 0) (C := none) (by kernel_rfl) IH

/-- The operands of a multiply-accumulate instance of ordinal 15 (instruction 2213: ldmatrix). -/
theorem mops_15 (F : Followed L mem0 X) (R : ComputeRef P L X) (E : LoopExit P L X)
    {w0 w N : ℕ} (W : Warp L w0) (hN : N % 182 = 15) {xs : ℕ → Inputs}
    (IH : Val (L := L) xs w X w0 N) : MmaClaim X w0 N :=
  move_claim F R E W hN (pt := .mx 7) rfl (T := T2213) (ip := 1) (by decide) rfl
    (fun k d e hσ he hok =>
      mx_event F (j := 7) (cert_code% 2213) rfl rfl rfl rfl rfl hσ he hok)
    IH

/-- The operands of a multiply-accumulate instance of ordinal 16 (instruction 2214: mma). -/
theorem mops_16 (F : Followed L mem0 X) (R : ComputeRef P L X) (E : LoopExit P L X)
    {w0 w N : ℕ} (W : Warp L w0) (hN : N % 182 = 16) {xs : ℕ → Inputs}
    (IH : Val (L := L) xs w X w0 N) : MmaClaim X w0 N :=
  mma_claim F R E W hN (jj := 8) rfl rfl (cert_code% 2214) rfl rfl rfl
    (a0 := 1182) (a1 := 1183) (a2 := 1184) (a3 := 1185) (b0 := 1186) (b1 := 1187) (c0 := 1188)
    (c1 := 1189) (c2 := 1190) (c3 := 1191) rfl (by kernel_rfl)
    (T := T2214) (ip := 0) (by decide) rfl
    (A := .keyBlock .kd 1) (B := .stateBlock 0 0 1) (C := some (.project .kd 0 0 1)) (by kernel_rfl)
    IH

/-- The operands of a multiply-accumulate instance of ordinal 17 (instruction 2215: mma). -/
theorem mops_17 (F : Followed L mem0 X) (R : ComputeRef P L X) (E : LoopExit P L X)
    {w0 w N : ℕ} (W : Warp L w0) (hN : N % 182 = 17) {xs : ℕ → Inputs}
    (IH : Val (L := L) xs w X w0 N) : MmaClaim X w0 N :=
  mma_claim F R E W hN (jj := 9) rfl rfl (cert_code% 2215) rfl rfl rfl
    (a0 := 1182) (a1 := 1183) (a2 := 1184) (a3 := 1185) (b0 := 1192) (b1 := 1193) (c0 := 1194)
    (c1 := 1195) (c2 := 1196) (c3 := 1197) rfl (by kernel_rfl)
    (T := T2215) (ip := 0) (by decide) rfl
    (A := .keyBlock .kd 1) (B := .stateBlock 0 1 1) (C := some (.project .kd 0 1 1)) (by kernel_rfl)
    IH

/-- The operands of a multiply-accumulate instance of ordinal 18 (instruction 2216: mma). -/
theorem mops_18 (F : Followed L mem0 X) (R : ComputeRef P L X) (E : LoopExit P L X)
    {w0 w N : ℕ} (W : Warp L w0) (hN : N % 182 = 18) {xs : ℕ → Inputs}
    (IH : Val (L := L) xs w X w0 N) : MmaClaim X w0 N :=
  mma_claim F R E W hN (jj := 10) rfl rfl (cert_code% 2216) rfl rfl rfl
    (a0 := 1198) (a1 := 1199) (a2 := 1200) (a3 := 1201) (b0 := 1186) (b1 := 1187) (c0 := 1202)
    (c1 := 1203) (c2 := 1204) (c3 := 1205) rfl (by kernel_rfl)
    (T := T2216) (ip := 0) (by decide) rfl
    (A := .keyBlock .qd 1) (B := .stateBlock 0 0 1) (C := some (.project .qd 0 0 1)) (by kernel_rfl)
    IH

/-- The operands of a multiply-accumulate instance of ordinal 19 (instruction 2217: mma). -/
theorem mops_19 (F : Followed L mem0 X) (R : ComputeRef P L X) (E : LoopExit P L X)
    {w0 w N : ℕ} (W : Warp L w0) (hN : N % 182 = 19) {xs : ℕ → Inputs}
    (IH : Val (L := L) xs w X w0 N) : MmaClaim X w0 N :=
  mma_claim F R E W hN (jj := 11) rfl rfl (cert_code% 2217) rfl rfl rfl
    (a0 := 1198) (a1 := 1199) (a2 := 1200) (a3 := 1201) (b0 := 1192) (b1 := 1193) (c0 := 1206)
    (c1 := 1207) (c2 := 1208) (c3 := 1209) rfl (by kernel_rfl)
    (T := T2217) (ip := 0) (by decide) rfl
    (A := .keyBlock .qd 1) (B := .stateBlock 0 1 1) (C := some (.project .qd 0 1 1)) (by kernel_rfl)
    IH

/-- The operands of a multiply-accumulate instance of ordinal 20 (instruction 2219: ldmatrix). -/
theorem mops_20 (F : Followed L mem0 X) (R : ComputeRef P L X) (E : LoopExit P L X)
    {w0 w N : ℕ} (W : Warp L w0) (hN : N % 182 = 20) {xs : ℕ → Inputs}
    (IH : Val (L := L) xs w X w0 N) : MmaClaim X w0 N :=
  move_claim F R E W hN (pt := .mx 8) rfl (T := T2219) (ip := 1) (by decide) rfl
    (fun k d e hσ he hok =>
      mx_event F (j := 8) (cert_code% 2219) rfl rfl rfl rfl rfl hσ he hok)
    IH

/-- The operands of a multiply-accumulate instance of ordinal 21 (instruction 2221: ldmatrix). -/
theorem mops_21 (F : Followed L mem0 X) (R : ComputeRef P L X) (E : LoopExit P L X)
    {w0 w N : ℕ} (W : Warp L w0) (hN : N % 182 = 21) {xs : ℕ → Inputs}
    (IH : Val (L := L) xs w X w0 N) : MmaClaim X w0 N :=
  move_claim F R E W hN (pt := .mx 9) rfl (T := T2221) (ip := 1) (by decide) rfl
    (fun k d e hσ he hok =>
      mx_event F (j := 9) (cert_code% 2221) rfl rfl rfl rfl rfl hσ he hok)
    IH

/-- The operands of a multiply-accumulate instance of ordinal 22 (instruction 2222: ldmatrix). -/
theorem mops_22 (F : Followed L mem0 X) (R : ComputeRef P L X) (E : LoopExit P L X)
    {w0 w N : ℕ} (W : Warp L w0) (hN : N % 182 = 22) {xs : ℕ → Inputs}
    (IH : Val (L := L) xs w X w0 N) : MmaClaim X w0 N :=
  move_claim F R E W hN (pt := .mx 10) rfl (T := T2222) (ip := 1) (by decide) rfl
    (fun k d e hσ he hok =>
      mx_event F (j := 10) (cert_code% 2222) rfl rfl rfl rfl rfl hσ he hok)
    IH

/-- The operands of a multiply-accumulate instance of ordinal 23 (instruction 2223: mma). -/
theorem mops_23 (F : Followed L mem0 X) (R : ComputeRef P L X) (E : LoopExit P L X)
    {w0 w N : ℕ} (W : Warp L w0) (hN : N % 182 = 23) {xs : ℕ → Inputs}
    (IH : Val (L := L) xs w X w0 N) : MmaClaim X w0 N :=
  mma_claim F R E W hN (jj := 12) rfl rfl (cert_code% 2223) rfl rfl rfl
    (a0 := 1182) (a1 := 1183) (a2 := 1184) (a3 := 1185) (b0 := 1213) (b1 := 1214) (c0 := 1215)
    (c1 := 1216) (c2 := 1217) (c3 := 1218) rfl (by kernel_rfl)
    (T := T2223) (ip := 0) (by decide) rfl
    (A := .keyBlock .kd 1) (B := .stateBlock 1 0 1) (C := some (.project .kd 1 0 1)) (by kernel_rfl)
    IH

/-- The operands of a multiply-accumulate instance of ordinal 24 (instruction 2224: mma). -/
theorem mops_24 (F : Followed L mem0 X) (R : ComputeRef P L X) (E : LoopExit P L X)
    {w0 w N : ℕ} (W : Warp L w0) (hN : N % 182 = 24) {xs : ℕ → Inputs}
    (IH : Val (L := L) xs w X w0 N) : MmaClaim X w0 N :=
  mma_claim F R E W hN (jj := 13) rfl rfl (cert_code% 2224) rfl rfl rfl
    (a0 := 1182) (a1 := 1183) (a2 := 1184) (a3 := 1185) (b0 := 1219) (b1 := 1220) (c0 := 1221)
    (c1 := 1222) (c2 := 1223) (c3 := 1224) rfl (by kernel_rfl)
    (T := T2224) (ip := 0) (by decide) rfl
    (A := .keyBlock .kd 1) (B := .stateBlock 1 1 1) (C := some (.project .kd 1 1 1)) (by kernel_rfl)
    IH

/-- The operands of a multiply-accumulate instance of ordinal 25 (instruction 2225: mma). -/
theorem mops_25 (F : Followed L mem0 X) (R : ComputeRef P L X) (E : LoopExit P L X)
    {w0 w N : ℕ} (W : Warp L w0) (hN : N % 182 = 25) {xs : ℕ → Inputs}
    (IH : Val (L := L) xs w X w0 N) : MmaClaim X w0 N :=
  mma_claim F R E W hN (jj := 14) rfl rfl (cert_code% 2225) rfl rfl rfl
    (a0 := 1198) (a1 := 1199) (a2 := 1200) (a3 := 1201) (b0 := 1213) (b1 := 1214) (c0 := 1225)
    (c1 := 1226) (c2 := 1227) (c3 := 1228) rfl (by kernel_rfl)
    (T := T2225) (ip := 0) (by decide) rfl
    (A := .keyBlock .qd 1) (B := .stateBlock 1 0 1) (C := some (.project .qd 1 0 1)) (by kernel_rfl)
    IH

/-- The operands of a multiply-accumulate instance of ordinal 26 (instruction 2226: mma). -/
theorem mops_26 (F : Followed L mem0 X) (R : ComputeRef P L X) (E : LoopExit P L X)
    {w0 w N : ℕ} (W : Warp L w0) (hN : N % 182 = 26) {xs : ℕ → Inputs}
    (IH : Val (L := L) xs w X w0 N) : MmaClaim X w0 N :=
  mma_claim F R E W hN (jj := 15) rfl rfl (cert_code% 2226) rfl rfl rfl
    (a0 := 1198) (a1 := 1199) (a2 := 1200) (a3 := 1201) (b0 := 1219) (b1 := 1220) (c0 := 1229)
    (c1 := 1230) (c2 := 1231) (c3 := 1232) rfl (by kernel_rfl)
    (T := T2226) (ip := 0) (by decide) rfl
    (A := .keyBlock .qd 1) (B := .stateBlock 1 1 1) (C := some (.project .qd 1 1 1)) (by kernel_rfl)
    IH

/-- The operands of a multiply-accumulate instance of ordinal 27 (instruction 2227: ldmatrix). -/
theorem mops_27 (F : Followed L mem0 X) (R : ComputeRef P L X) (E : LoopExit P L X)
    {w0 w N : ℕ} (W : Warp L w0) (hN : N % 182 = 27) {xs : ℕ → Inputs}
    (IH : Val (L := L) xs w X w0 N) : MmaClaim X w0 N :=
  move_claim F R E W hN (pt := .mx 11) rfl (T := T2227) (ip := 1) (by decide) rfl
    (fun k d e hσ he hok =>
      mx_event F (j := 11) (cert_code% 2227) rfl rfl rfl rfl rfl hσ he hok)
    IH

/-- The operands of a multiply-accumulate instance of ordinal 28 (instruction 2228: mma). -/
theorem mops_28 (F : Followed L mem0 X) (R : ComputeRef P L X) (E : LoopExit P L X)
    {w0 w N : ℕ} (W : Warp L w0) (hN : N % 182 = 28) {xs : ℕ → Inputs}
    (IH : Val (L := L) xs w X w0 N) : MmaClaim X w0 N :=
  mma_claim F R E W hN (jj := 16) rfl rfl (cert_code% 2228) rfl rfl rfl
    (a0 := 1233) (a1 := 1234) (a2 := 1235) (a3 := 1236) (b0 := 1237) (b1 := 1238) (c0 := 1239)
    (c1 := 1240) (c2 := 1241) (c3 := 1242) rfl (by kernel_rfl)
    (T := T2228) (ip := 0) (by decide) rfl
    (A := .keyBlock .kd 2) (B := .stateBlock 0 0 2) (C := some (.project .kd 0 0 2)) (by kernel_rfl)
    IH

/-- The operands of a multiply-accumulate instance of ordinal 29 (instruction 2229: mma). -/
theorem mops_29 (F : Followed L mem0 X) (R : ComputeRef P L X) (E : LoopExit P L X)
    {w0 w N : ℕ} (W : Warp L w0) (hN : N % 182 = 29) {xs : ℕ → Inputs}
    (IH : Val (L := L) xs w X w0 N) : MmaClaim X w0 N :=
  mma_claim F R E W hN (jj := 17) rfl rfl (cert_code% 2229) rfl rfl rfl
    (a0 := 1233) (a1 := 1234) (a2 := 1235) (a3 := 1236) (b0 := 1243) (b1 := 1244) (c0 := 1245)
    (c1 := 1246) (c2 := 1247) (c3 := 1248) rfl (by kernel_rfl)
    (T := T2229) (ip := 0) (by decide) rfl
    (A := .keyBlock .kd 2) (B := .stateBlock 0 1 2) (C := some (.project .kd 0 1 2)) (by kernel_rfl)
    IH

/-- The operands of a multiply-accumulate instance of ordinal 30 (instruction 2230: mma). -/
theorem mops_30 (F : Followed L mem0 X) (R : ComputeRef P L X) (E : LoopExit P L X)
    {w0 w N : ℕ} (W : Warp L w0) (hN : N % 182 = 30) {xs : ℕ → Inputs}
    (IH : Val (L := L) xs w X w0 N) : MmaClaim X w0 N :=
  mma_claim F R E W hN (jj := 18) rfl rfl (cert_code% 2230) rfl rfl rfl
    (a0 := 1249) (a1 := 1250) (a2 := 1251) (a3 := 1252) (b0 := 1237) (b1 := 1238) (c0 := 1253)
    (c1 := 1254) (c2 := 1255) (c3 := 1256) rfl (by kernel_rfl)
    (T := T2230) (ip := 0) (by decide) rfl
    (A := .keyBlock .qd 2) (B := .stateBlock 0 0 2) (C := some (.project .qd 0 0 2)) (by kernel_rfl)
    IH

/-- The operands of a multiply-accumulate instance of ordinal 31 (instruction 2231: mma). -/
theorem mops_31 (F : Followed L mem0 X) (R : ComputeRef P L X) (E : LoopExit P L X)
    {w0 w N : ℕ} (W : Warp L w0) (hN : N % 182 = 31) {xs : ℕ → Inputs}
    (IH : Val (L := L) xs w X w0 N) : MmaClaim X w0 N :=
  mma_claim F R E W hN (jj := 19) rfl rfl (cert_code% 2231) rfl rfl rfl
    (a0 := 1249) (a1 := 1250) (a2 := 1251) (a3 := 1252) (b0 := 1243) (b1 := 1244) (c0 := 1257)
    (c1 := 1258) (c2 := 1259) (c3 := 1260) rfl (by kernel_rfl)
    (T := T2231) (ip := 0) (by decide) rfl
    (A := .keyBlock .qd 2) (B := .stateBlock 0 1 2) (C := some (.project .qd 0 1 2)) (by kernel_rfl)
    IH

/-- The operands of a multiply-accumulate instance of ordinal 32 (instruction 2233: ldmatrix). -/
theorem mops_32 (F : Followed L mem0 X) (R : ComputeRef P L X) (E : LoopExit P L X)
    {w0 w N : ℕ} (W : Warp L w0) (hN : N % 182 = 32) {xs : ℕ → Inputs}
    (IH : Val (L := L) xs w X w0 N) : MmaClaim X w0 N :=
  move_claim F R E W hN (pt := .mx 12) rfl (T := T2233) (ip := 1) (by decide) rfl
    (fun k d e hσ he hok =>
      mx_event F (j := 12) (cert_code% 2233) rfl rfl rfl rfl rfl hσ he hok)
    IH

/-- The operands of a multiply-accumulate instance of ordinal 33 (instruction 2235: ldmatrix). -/
theorem mops_33 (F : Followed L mem0 X) (R : ComputeRef P L X) (E : LoopExit P L X)
    {w0 w N : ℕ} (W : Warp L w0) (hN : N % 182 = 33) {xs : ℕ → Inputs}
    (IH : Val (L := L) xs w X w0 N) : MmaClaim X w0 N :=
  move_claim F R E W hN (pt := .mx 13) rfl (T := T2235) (ip := 1) (by decide) rfl
    (fun k d e hσ he hok =>
      mx_event F (j := 13) (cert_code% 2235) rfl rfl rfl rfl rfl hσ he hok)
    IH

/-- The operands of a multiply-accumulate instance of ordinal 34 (instruction 2236: ldmatrix). -/
theorem mops_34 (F : Followed L mem0 X) (R : ComputeRef P L X) (E : LoopExit P L X)
    {w0 w N : ℕ} (W : Warp L w0) (hN : N % 182 = 34) {xs : ℕ → Inputs}
    (IH : Val (L := L) xs w X w0 N) : MmaClaim X w0 N :=
  move_claim F R E W hN (pt := .mx 14) rfl (T := T2236) (ip := 1) (by decide) rfl
    (fun k d e hσ he hok =>
      mx_event F (j := 14) (cert_code% 2236) rfl rfl rfl rfl rfl hσ he hok)
    IH

/-- The operands of a multiply-accumulate instance of ordinal 35 (instruction 2237: mma). -/
theorem mops_35 (F : Followed L mem0 X) (R : ComputeRef P L X) (E : LoopExit P L X)
    {w0 w N : ℕ} (W : Warp L w0) (hN : N % 182 = 35) {xs : ℕ → Inputs}
    (IH : Val (L := L) xs w X w0 N) : MmaClaim X w0 N :=
  mma_claim F R E W hN (jj := 20) rfl rfl (cert_code% 2237) rfl rfl rfl
    (a0 := 1233) (a1 := 1234) (a2 := 1235) (a3 := 1236) (b0 := 1264) (b1 := 1265) (c0 := 1266)
    (c1 := 1267) (c2 := 1268) (c3 := 1269) rfl (by kernel_rfl)
    (T := T2237) (ip := 0) (by decide) rfl
    (A := .keyBlock .kd 2) (B := .stateBlock 1 0 2) (C := some (.project .kd 1 0 2)) (by kernel_rfl)
    IH

/-- The operands of a multiply-accumulate instance of ordinal 36 (instruction 2238: mma). -/
theorem mops_36 (F : Followed L mem0 X) (R : ComputeRef P L X) (E : LoopExit P L X)
    {w0 w N : ℕ} (W : Warp L w0) (hN : N % 182 = 36) {xs : ℕ → Inputs}
    (IH : Val (L := L) xs w X w0 N) : MmaClaim X w0 N :=
  mma_claim F R E W hN (jj := 21) rfl rfl (cert_code% 2238) rfl rfl rfl
    (a0 := 1233) (a1 := 1234) (a2 := 1235) (a3 := 1236) (b0 := 1270) (b1 := 1271) (c0 := 1272)
    (c1 := 1273) (c2 := 1274) (c3 := 1275) rfl (by kernel_rfl)
    (T := T2238) (ip := 0) (by decide) rfl
    (A := .keyBlock .kd 2) (B := .stateBlock 1 1 2) (C := some (.project .kd 1 1 2)) (by kernel_rfl)
    IH

/-- The operands of a multiply-accumulate instance of ordinal 37 (instruction 2239: mma). -/
theorem mops_37 (F : Followed L mem0 X) (R : ComputeRef P L X) (E : LoopExit P L X)
    {w0 w N : ℕ} (W : Warp L w0) (hN : N % 182 = 37) {xs : ℕ → Inputs}
    (IH : Val (L := L) xs w X w0 N) : MmaClaim X w0 N :=
  mma_claim F R E W hN (jj := 22) rfl rfl (cert_code% 2239) rfl rfl rfl
    (a0 := 1249) (a1 := 1250) (a2 := 1251) (a3 := 1252) (b0 := 1264) (b1 := 1265) (c0 := 1276)
    (c1 := 1277) (c2 := 1278) (c3 := 1279) rfl (by kernel_rfl)
    (T := T2239) (ip := 0) (by decide) rfl
    (A := .keyBlock .qd 2) (B := .stateBlock 1 0 2) (C := some (.project .qd 1 0 2)) (by kernel_rfl)
    IH

/-- The operands of a multiply-accumulate instance of ordinal 38 (instruction 2240: mma). -/
theorem mops_38 (F : Followed L mem0 X) (R : ComputeRef P L X) (E : LoopExit P L X)
    {w0 w N : ℕ} (W : Warp L w0) (hN : N % 182 = 38) {xs : ℕ → Inputs}
    (IH : Val (L := L) xs w X w0 N) : MmaClaim X w0 N :=
  mma_claim F R E W hN (jj := 23) rfl rfl (cert_code% 2240) rfl rfl rfl
    (a0 := 1249) (a1 := 1250) (a2 := 1251) (a3 := 1252) (b0 := 1270) (b1 := 1271) (c0 := 1280)
    (c1 := 1281) (c2 := 1282) (c3 := 1283) rfl (by kernel_rfl)
    (T := T2240) (ip := 0) (by decide) rfl
    (A := .keyBlock .qd 2) (B := .stateBlock 1 1 2) (C := some (.project .qd 1 1 2)) (by kernel_rfl)
    IH

/-- The operands of a multiply-accumulate instance of ordinal 39 (instruction 2241: ldmatrix). -/
theorem mops_39 (F : Followed L mem0 X) (R : ComputeRef P L X) (E : LoopExit P L X)
    {w0 w N : ℕ} (W : Warp L w0) (hN : N % 182 = 39) {xs : ℕ → Inputs}
    (IH : Val (L := L) xs w X w0 N) : MmaClaim X w0 N :=
  move_claim F R E W hN (pt := .mx 15) rfl (T := T2241) (ip := 1) (by decide) rfl
    (fun k d e hσ he hok =>
      mx_event F (j := 15) (cert_code% 2241) rfl rfl rfl rfl rfl hσ he hok)
    IH

/-- The operands of a multiply-accumulate instance of ordinal 40 (instruction 2242: mma). -/
theorem mops_40 (F : Followed L mem0 X) (R : ComputeRef P L X) (E : LoopExit P L X)
    {w0 w N : ℕ} (W : Warp L w0) (hN : N % 182 = 40) {xs : ℕ → Inputs}
    (IH : Val (L := L) xs w X w0 N) : MmaClaim X w0 N :=
  mma_claim F R E W hN (jj := 24) rfl rfl (cert_code% 2242) rfl rfl rfl
    (a0 := 1284) (a1 := 1285) (a2 := 1286) (a3 := 1287) (b0 := 1288) (b1 := 1289) (c0 := 1290)
    (c1 := 1291) (c2 := 1292) (c3 := 1293) rfl (by kernel_rfl)
    (T := T2242) (ip := 0) (by decide) rfl
    (A := .keyBlock .kd 3) (B := .stateBlock 0 0 3) (C := some (.project .kd 0 0 3)) (by kernel_rfl)
    IH

/-- The operands of a multiply-accumulate instance of ordinal 41 (instruction 2243: mma). -/
theorem mops_41 (F : Followed L mem0 X) (R : ComputeRef P L X) (E : LoopExit P L X)
    {w0 w N : ℕ} (W : Warp L w0) (hN : N % 182 = 41) {xs : ℕ → Inputs}
    (IH : Val (L := L) xs w X w0 N) : MmaClaim X w0 N :=
  mma_claim F R E W hN (jj := 25) rfl rfl (cert_code% 2243) rfl rfl rfl
    (a0 := 1284) (a1 := 1285) (a2 := 1286) (a3 := 1287) (b0 := 1294) (b1 := 1295) (c0 := 1296)
    (c1 := 1297) (c2 := 1298) (c3 := 1299) rfl (by kernel_rfl)
    (T := T2243) (ip := 0) (by decide) rfl
    (A := .keyBlock .kd 3) (B := .stateBlock 0 1 3) (C := some (.project .kd 0 1 3)) (by kernel_rfl)
    IH

/-- The operands of a multiply-accumulate instance of ordinal 42 (instruction 2244: mma). -/
theorem mops_42 (F : Followed L mem0 X) (R : ComputeRef P L X) (E : LoopExit P L X)
    {w0 w N : ℕ} (W : Warp L w0) (hN : N % 182 = 42) {xs : ℕ → Inputs}
    (IH : Val (L := L) xs w X w0 N) : MmaClaim X w0 N :=
  mma_claim F R E W hN (jj := 26) rfl rfl (cert_code% 2244) rfl rfl rfl
    (a0 := 1300) (a1 := 1301) (a2 := 1302) (a3 := 1303) (b0 := 1288) (b1 := 1289) (c0 := 1304)
    (c1 := 1305) (c2 := 1306) (c3 := 1307) rfl (by kernel_rfl)
    (T := T2244) (ip := 0) (by decide) rfl
    (A := .keyBlock .qd 3) (B := .stateBlock 0 0 3) (C := some (.project .qd 0 0 3)) (by kernel_rfl)
    IH

/-- The operands of a multiply-accumulate instance of ordinal 43 (instruction 2245: mma). -/
theorem mops_43 (F : Followed L mem0 X) (R : ComputeRef P L X) (E : LoopExit P L X)
    {w0 w N : ℕ} (W : Warp L w0) (hN : N % 182 = 43) {xs : ℕ → Inputs}
    (IH : Val (L := L) xs w X w0 N) : MmaClaim X w0 N :=
  mma_claim F R E W hN (jj := 27) rfl rfl (cert_code% 2245) rfl rfl rfl
    (a0 := 1300) (a1 := 1301) (a2 := 1302) (a3 := 1303) (b0 := 1294) (b1 := 1295) (c0 := 1308)
    (c1 := 1309) (c2 := 1310) (c3 := 1311) rfl (by kernel_rfl)
    (T := T2245) (ip := 0) (by decide) rfl
    (A := .keyBlock .qd 3) (B := .stateBlock 0 1 3) (C := some (.project .qd 0 1 3)) (by kernel_rfl)
    IH

/-- The operands of a multiply-accumulate instance of ordinal 44 (instruction 2247: ldmatrix). -/
theorem mops_44 (F : Followed L mem0 X) (R : ComputeRef P L X) (E : LoopExit P L X)
    {w0 w N : ℕ} (W : Warp L w0) (hN : N % 182 = 44) {xs : ℕ → Inputs}
    (IH : Val (L := L) xs w X w0 N) : MmaClaim X w0 N :=
  move_claim F R E W hN (pt := .mx 16) rfl (T := T2247) (ip := 1) (by decide) rfl
    (fun k d e hσ he hok =>
      mx_event F (j := 16) (cert_code% 2247) rfl rfl rfl rfl rfl hσ he hok)
    IH

/-- The operands of a multiply-accumulate instance of ordinal 45 (instruction 2249: ldmatrix). -/
theorem mops_45 (F : Followed L mem0 X) (R : ComputeRef P L X) (E : LoopExit P L X)
    {w0 w N : ℕ} (W : Warp L w0) (hN : N % 182 = 45) {xs : ℕ → Inputs}
    (IH : Val (L := L) xs w X w0 N) : MmaClaim X w0 N :=
  move_claim F R E W hN (pt := .mx 17) rfl (T := T2249) (ip := 1) (by decide) rfl
    (fun k d e hσ he hok =>
      mx_event F (j := 17) (cert_code% 2249) rfl rfl rfl rfl rfl hσ he hok)
    IH

/-- The operands of a multiply-accumulate instance of ordinal 46 (instruction 2250: ldmatrix). -/
theorem mops_46 (F : Followed L mem0 X) (R : ComputeRef P L X) (E : LoopExit P L X)
    {w0 w N : ℕ} (W : Warp L w0) (hN : N % 182 = 46) {xs : ℕ → Inputs}
    (IH : Val (L := L) xs w X w0 N) : MmaClaim X w0 N :=
  move_claim F R E W hN (pt := .mx 18) rfl (T := T2250) (ip := 1) (by decide) rfl
    (fun k d e hσ he hok =>
      mx_event F (j := 18) (cert_code% 2250) rfl rfl rfl rfl rfl hσ he hok)
    IH

/-- The operands of a multiply-accumulate instance of ordinal 47 (instruction 2251: mma). -/
theorem mops_47 (F : Followed L mem0 X) (R : ComputeRef P L X) (E : LoopExit P L X)
    {w0 w N : ℕ} (W : Warp L w0) (hN : N % 182 = 47) {xs : ℕ → Inputs}
    (IH : Val (L := L) xs w X w0 N) : MmaClaim X w0 N :=
  mma_claim F R E W hN (jj := 28) rfl rfl (cert_code% 2251) rfl rfl rfl
    (a0 := 1284) (a1 := 1285) (a2 := 1286) (a3 := 1287) (b0 := 1315) (b1 := 1316) (c0 := 1317)
    (c1 := 1318) (c2 := 1319) (c3 := 1320) rfl (by kernel_rfl)
    (T := T2251) (ip := 0) (by decide) rfl
    (A := .keyBlock .kd 3) (B := .stateBlock 1 0 3) (C := some (.project .kd 1 0 3)) (by kernel_rfl)
    IH

/-- The operands of a multiply-accumulate instance of ordinal 48 (instruction 2252: mma). -/
theorem mops_48 (F : Followed L mem0 X) (R : ComputeRef P L X) (E : LoopExit P L X)
    {w0 w N : ℕ} (W : Warp L w0) (hN : N % 182 = 48) {xs : ℕ → Inputs}
    (IH : Val (L := L) xs w X w0 N) : MmaClaim X w0 N :=
  mma_claim F R E W hN (jj := 29) rfl rfl (cert_code% 2252) rfl rfl rfl
    (a0 := 1284) (a1 := 1285) (a2 := 1286) (a3 := 1287) (b0 := 1321) (b1 := 1322) (c0 := 1323)
    (c1 := 1324) (c2 := 1325) (c3 := 1326) rfl (by kernel_rfl)
    (T := T2252) (ip := 0) (by decide) rfl
    (A := .keyBlock .kd 3) (B := .stateBlock 1 1 3) (C := some (.project .kd 1 1 3)) (by kernel_rfl)
    IH

/-- The operands of a multiply-accumulate instance of ordinal 49 (instruction 2253: mma). -/
theorem mops_49 (F : Followed L mem0 X) (R : ComputeRef P L X) (E : LoopExit P L X)
    {w0 w N : ℕ} (W : Warp L w0) (hN : N % 182 = 49) {xs : ℕ → Inputs}
    (IH : Val (L := L) xs w X w0 N) : MmaClaim X w0 N :=
  mma_claim F R E W hN (jj := 30) rfl rfl (cert_code% 2253) rfl rfl rfl
    (a0 := 1300) (a1 := 1301) (a2 := 1302) (a3 := 1303) (b0 := 1315) (b1 := 1316) (c0 := 1327)
    (c1 := 1328) (c2 := 1329) (c3 := 1330) rfl (by kernel_rfl)
    (T := T2253) (ip := 0) (by decide) rfl
    (A := .keyBlock .qd 3) (B := .stateBlock 1 0 3) (C := some (.project .qd 1 0 3)) (by kernel_rfl)
    IH

/-- The operands of a multiply-accumulate instance of ordinal 50 (instruction 2254: mma). -/
theorem mops_50 (F : Followed L mem0 X) (R : ComputeRef P L X) (E : LoopExit P L X)
    {w0 w N : ℕ} (W : Warp L w0) (hN : N % 182 = 50) {xs : ℕ → Inputs}
    (IH : Val (L := L) xs w X w0 N) : MmaClaim X w0 N :=
  mma_claim F R E W hN (jj := 31) rfl rfl (cert_code% 2254) rfl rfl rfl
    (a0 := 1300) (a1 := 1301) (a2 := 1302) (a3 := 1303) (b0 := 1321) (b1 := 1322) (c0 := 1331)
    (c1 := 1332) (c2 := 1333) (c3 := 1334) rfl (by kernel_rfl)
    (T := T2254) (ip := 0) (by decide) rfl
    (A := .keyBlock .qd 3) (B := .stateBlock 1 1 3) (C := some (.project .qd 1 1 3)) (by kernel_rfl)
    IH

/-- The operands of a multiply-accumulate instance of ordinal 51 (instruction 2255: ldmatrix). -/
theorem mops_51 (F : Followed L mem0 X) (R : ComputeRef P L X) (E : LoopExit P L X)
    {w0 w N : ℕ} (W : Warp L w0) (hN : N % 182 = 51) {xs : ℕ → Inputs}
    (IH : Val (L := L) xs w X w0 N) : MmaClaim X w0 N :=
  move_claim F R E W hN (pt := .mx 19) rfl (T := T2255) (ip := 1) (by decide) rfl
    (fun k d e hσ he hok =>
      mx_event F (j := 19) (cert_code% 2255) rfl rfl rfl rfl rfl hσ he hok)
    IH

/-- The operands of a multiply-accumulate instance of ordinal 52 (instruction 2256: mma). -/
theorem mops_52 (F : Followed L mem0 X) (R : ComputeRef P L X) (E : LoopExit P L X)
    {w0 w N : ℕ} (W : Warp L w0) (hN : N % 182 = 52) {xs : ℕ → Inputs}
    (IH : Val (L := L) xs w X w0 N) : MmaClaim X w0 N :=
  mma_claim F R E W hN (jj := 32) rfl rfl (cert_code% 2256) rfl rfl rfl
    (a0 := 1335) (a1 := 1336) (a2 := 1337) (a3 := 1338) (b0 := 1339) (b1 := 1340) (c0 := 1341)
    (c1 := 1342) (c2 := 1343) (c3 := 1344) rfl (by kernel_rfl)
    (T := T2256) (ip := 0) (by decide) rfl
    (A := .keyBlock .kd 4) (B := .stateBlock 0 0 4) (C := some (.project .kd 0 0 4)) (by kernel_rfl)
    IH

/-- The operands of a multiply-accumulate instance of ordinal 53 (instruction 2257: mma). -/
theorem mops_53 (F : Followed L mem0 X) (R : ComputeRef P L X) (E : LoopExit P L X)
    {w0 w N : ℕ} (W : Warp L w0) (hN : N % 182 = 53) {xs : ℕ → Inputs}
    (IH : Val (L := L) xs w X w0 N) : MmaClaim X w0 N :=
  mma_claim F R E W hN (jj := 33) rfl rfl (cert_code% 2257) rfl rfl rfl
    (a0 := 1335) (a1 := 1336) (a2 := 1337) (a3 := 1338) (b0 := 1345) (b1 := 1346) (c0 := 1347)
    (c1 := 1348) (c2 := 1349) (c3 := 1350) rfl (by kernel_rfl)
    (T := T2257) (ip := 0) (by decide) rfl
    (A := .keyBlock .kd 4) (B := .stateBlock 0 1 4) (C := some (.project .kd 0 1 4)) (by kernel_rfl)
    IH

/-- The operands of a multiply-accumulate instance of ordinal 54 (instruction 2258: mma). -/
theorem mops_54 (F : Followed L mem0 X) (R : ComputeRef P L X) (E : LoopExit P L X)
    {w0 w N : ℕ} (W : Warp L w0) (hN : N % 182 = 54) {xs : ℕ → Inputs}
    (IH : Val (L := L) xs w X w0 N) : MmaClaim X w0 N :=
  mma_claim F R E W hN (jj := 34) rfl rfl (cert_code% 2258) rfl rfl rfl
    (a0 := 1351) (a1 := 1352) (a2 := 1353) (a3 := 1354) (b0 := 1339) (b1 := 1340) (c0 := 1355)
    (c1 := 1356) (c2 := 1357) (c3 := 1358) rfl (by kernel_rfl)
    (T := T2258) (ip := 0) (by decide) rfl
    (A := .keyBlock .qd 4) (B := .stateBlock 0 0 4) (C := some (.project .qd 0 0 4)) (by kernel_rfl)
    IH

/-- The operands of a multiply-accumulate instance of ordinal 55 (instruction 2259: mma). -/
theorem mops_55 (F : Followed L mem0 X) (R : ComputeRef P L X) (E : LoopExit P L X)
    {w0 w N : ℕ} (W : Warp L w0) (hN : N % 182 = 55) {xs : ℕ → Inputs}
    (IH : Val (L := L) xs w X w0 N) : MmaClaim X w0 N :=
  mma_claim F R E W hN (jj := 35) rfl rfl (cert_code% 2259) rfl rfl rfl
    (a0 := 1351) (a1 := 1352) (a2 := 1353) (a3 := 1354) (b0 := 1345) (b1 := 1346) (c0 := 1359)
    (c1 := 1360) (c2 := 1361) (c3 := 1362) rfl (by kernel_rfl)
    (T := T2259) (ip := 0) (by decide) rfl
    (A := .keyBlock .qd 4) (B := .stateBlock 0 1 4) (C := some (.project .qd 0 1 4)) (by kernel_rfl)
    IH

/-- The operands of a multiply-accumulate instance of ordinal 56 (instruction 2261: ldmatrix). -/
theorem mops_56 (F : Followed L mem0 X) (R : ComputeRef P L X) (E : LoopExit P L X)
    {w0 w N : ℕ} (W : Warp L w0) (hN : N % 182 = 56) {xs : ℕ → Inputs}
    (IH : Val (L := L) xs w X w0 N) : MmaClaim X w0 N :=
  move_claim F R E W hN (pt := .mx 20) rfl (T := T2261) (ip := 1) (by decide) rfl
    (fun k d e hσ he hok =>
      mx_event F (j := 20) (cert_code% 2261) rfl rfl rfl rfl rfl hσ he hok)
    IH

/-- The operands of a multiply-accumulate instance of ordinal 57 (instruction 2263: ldmatrix). -/
theorem mops_57 (F : Followed L mem0 X) (R : ComputeRef P L X) (E : LoopExit P L X)
    {w0 w N : ℕ} (W : Warp L w0) (hN : N % 182 = 57) {xs : ℕ → Inputs}
    (IH : Val (L := L) xs w X w0 N) : MmaClaim X w0 N :=
  move_claim F R E W hN (pt := .mx 21) rfl (T := T2263) (ip := 1) (by decide) rfl
    (fun k d e hσ he hok =>
      mx_event F (j := 21) (cert_code% 2263) rfl rfl rfl rfl rfl hσ he hok)
    IH

/-- The operands of a multiply-accumulate instance of ordinal 58 (instruction 2264: ldmatrix). -/
theorem mops_58 (F : Followed L mem0 X) (R : ComputeRef P L X) (E : LoopExit P L X)
    {w0 w N : ℕ} (W : Warp L w0) (hN : N % 182 = 58) {xs : ℕ → Inputs}
    (IH : Val (L := L) xs w X w0 N) : MmaClaim X w0 N :=
  move_claim F R E W hN (pt := .mx 22) rfl (T := T2264) (ip := 1) (by decide) rfl
    (fun k d e hσ he hok =>
      mx_event F (j := 22) (cert_code% 2264) rfl rfl rfl rfl rfl hσ he hok)
    IH

/-- The operands of a multiply-accumulate instance of ordinal 59 (instruction 2265: mma). -/
theorem mops_59 (F : Followed L mem0 X) (R : ComputeRef P L X) (E : LoopExit P L X)
    {w0 w N : ℕ} (W : Warp L w0) (hN : N % 182 = 59) {xs : ℕ → Inputs}
    (IH : Val (L := L) xs w X w0 N) : MmaClaim X w0 N :=
  mma_claim F R E W hN (jj := 36) rfl rfl (cert_code% 2265) rfl rfl rfl
    (a0 := 1335) (a1 := 1336) (a2 := 1337) (a3 := 1338) (b0 := 1366) (b1 := 1367) (c0 := 1368)
    (c1 := 1369) (c2 := 1370) (c3 := 1371) rfl (by kernel_rfl)
    (T := T2265) (ip := 0) (by decide) rfl
    (A := .keyBlock .kd 4) (B := .stateBlock 1 0 4) (C := some (.project .kd 1 0 4)) (by kernel_rfl)
    IH

/-- The operands of a multiply-accumulate instance of ordinal 60 (instruction 2266: mma). -/
theorem mops_60 (F : Followed L mem0 X) (R : ComputeRef P L X) (E : LoopExit P L X)
    {w0 w N : ℕ} (W : Warp L w0) (hN : N % 182 = 60) {xs : ℕ → Inputs}
    (IH : Val (L := L) xs w X w0 N) : MmaClaim X w0 N :=
  mma_claim F R E W hN (jj := 37) rfl rfl (cert_code% 2266) rfl rfl rfl
    (a0 := 1335) (a1 := 1336) (a2 := 1337) (a3 := 1338) (b0 := 1372) (b1 := 1373) (c0 := 1374)
    (c1 := 1375) (c2 := 1376) (c3 := 1377) rfl (by kernel_rfl)
    (T := T2266) (ip := 0) (by decide) rfl
    (A := .keyBlock .kd 4) (B := .stateBlock 1 1 4) (C := some (.project .kd 1 1 4)) (by kernel_rfl)
    IH

/-- The operands of a multiply-accumulate instance of ordinal 61 (instruction 2267: mma). -/
theorem mops_61 (F : Followed L mem0 X) (R : ComputeRef P L X) (E : LoopExit P L X)
    {w0 w N : ℕ} (W : Warp L w0) (hN : N % 182 = 61) {xs : ℕ → Inputs}
    (IH : Val (L := L) xs w X w0 N) : MmaClaim X w0 N :=
  mma_claim F R E W hN (jj := 38) rfl rfl (cert_code% 2267) rfl rfl rfl
    (a0 := 1351) (a1 := 1352) (a2 := 1353) (a3 := 1354) (b0 := 1366) (b1 := 1367) (c0 := 1378)
    (c1 := 1379) (c2 := 1380) (c3 := 1381) rfl (by kernel_rfl)
    (T := T2267) (ip := 0) (by decide) rfl
    (A := .keyBlock .qd 4) (B := .stateBlock 1 0 4) (C := some (.project .qd 1 0 4)) (by kernel_rfl)
    IH

/-- The operands of a multiply-accumulate instance of ordinal 62 (instruction 2268: mma). -/
theorem mops_62 (F : Followed L mem0 X) (R : ComputeRef P L X) (E : LoopExit P L X)
    {w0 w N : ℕ} (W : Warp L w0) (hN : N % 182 = 62) {xs : ℕ → Inputs}
    (IH : Val (L := L) xs w X w0 N) : MmaClaim X w0 N :=
  mma_claim F R E W hN (jj := 39) rfl rfl (cert_code% 2268) rfl rfl rfl
    (a0 := 1351) (a1 := 1352) (a2 := 1353) (a3 := 1354) (b0 := 1372) (b1 := 1373) (c0 := 1382)
    (c1 := 1383) (c2 := 1384) (c3 := 1385) rfl (by kernel_rfl)
    (T := T2268) (ip := 0) (by decide) rfl
    (A := .keyBlock .qd 4) (B := .stateBlock 1 1 4) (C := some (.project .qd 1 1 4)) (by kernel_rfl)
    IH

/-- The operands of a multiply-accumulate instance of ordinal 63 (instruction 2269: ldmatrix). -/
theorem mops_63 (F : Followed L mem0 X) (R : ComputeRef P L X) (E : LoopExit P L X)
    {w0 w N : ℕ} (W : Warp L w0) (hN : N % 182 = 63) {xs : ℕ → Inputs}
    (IH : Val (L := L) xs w X w0 N) : MmaClaim X w0 N :=
  move_claim F R E W hN (pt := .mx 23) rfl (T := T2269) (ip := 1) (by decide) rfl
    (fun k d e hσ he hok =>
      mx_event F (j := 23) (cert_code% 2269) rfl rfl rfl rfl rfl hσ he hok)
    IH

/-- The operands of a multiply-accumulate instance of ordinal 64 (instruction 2270: mma). -/
theorem mops_64 (F : Followed L mem0 X) (R : ComputeRef P L X) (E : LoopExit P L X)
    {w0 w N : ℕ} (W : Warp L w0) (hN : N % 182 = 64) {xs : ℕ → Inputs}
    (IH : Val (L := L) xs w X w0 N) : MmaClaim X w0 N :=
  mma_claim F R E W hN (jj := 40) rfl rfl (cert_code% 2270) rfl rfl rfl
    (a0 := 1386) (a1 := 1387) (a2 := 1388) (a3 := 1389) (b0 := 1390) (b1 := 1391) (c0 := 1392)
    (c1 := 1393) (c2 := 1394) (c3 := 1395) rfl (by kernel_rfl)
    (T := T2270) (ip := 0) (by decide) rfl
    (A := .keyBlock .kd 5) (B := .stateBlock 0 0 5) (C := some (.project .kd 0 0 5)) (by kernel_rfl)
    IH

/-- The operands of a multiply-accumulate instance of ordinal 65 (instruction 2271: mma). -/
theorem mops_65 (F : Followed L mem0 X) (R : ComputeRef P L X) (E : LoopExit P L X)
    {w0 w N : ℕ} (W : Warp L w0) (hN : N % 182 = 65) {xs : ℕ → Inputs}
    (IH : Val (L := L) xs w X w0 N) : MmaClaim X w0 N :=
  mma_claim F R E W hN (jj := 41) rfl rfl (cert_code% 2271) rfl rfl rfl
    (a0 := 1386) (a1 := 1387) (a2 := 1388) (a3 := 1389) (b0 := 1396) (b1 := 1397) (c0 := 1398)
    (c1 := 1399) (c2 := 1400) (c3 := 1401) rfl (by kernel_rfl)
    (T := T2271) (ip := 0) (by decide) rfl
    (A := .keyBlock .kd 5) (B := .stateBlock 0 1 5) (C := some (.project .kd 0 1 5)) (by kernel_rfl)
    IH

/-- The operands of a multiply-accumulate instance of ordinal 66 (instruction 2272: mma). -/
theorem mops_66 (F : Followed L mem0 X) (R : ComputeRef P L X) (E : LoopExit P L X)
    {w0 w N : ℕ} (W : Warp L w0) (hN : N % 182 = 66) {xs : ℕ → Inputs}
    (IH : Val (L := L) xs w X w0 N) : MmaClaim X w0 N :=
  mma_claim F R E W hN (jj := 42) rfl rfl (cert_code% 2272) rfl rfl rfl
    (a0 := 1402) (a1 := 1403) (a2 := 1404) (a3 := 1405) (b0 := 1390) (b1 := 1391) (c0 := 1406)
    (c1 := 1407) (c2 := 1408) (c3 := 1409) rfl (by kernel_rfl)
    (T := T2272) (ip := 0) (by decide) rfl
    (A := .keyBlock .qd 5) (B := .stateBlock 0 0 5) (C := some (.project .qd 0 0 5)) (by kernel_rfl)
    IH

/-- The operands of a multiply-accumulate instance of ordinal 67 (instruction 2273: mma). -/
theorem mops_67 (F : Followed L mem0 X) (R : ComputeRef P L X) (E : LoopExit P L X)
    {w0 w N : ℕ} (W : Warp L w0) (hN : N % 182 = 67) {xs : ℕ → Inputs}
    (IH : Val (L := L) xs w X w0 N) : MmaClaim X w0 N :=
  mma_claim F R E W hN (jj := 43) rfl rfl (cert_code% 2273) rfl rfl rfl
    (a0 := 1402) (a1 := 1403) (a2 := 1404) (a3 := 1405) (b0 := 1396) (b1 := 1397) (c0 := 1410)
    (c1 := 1411) (c2 := 1412) (c3 := 1413) rfl (by kernel_rfl)
    (T := T2273) (ip := 0) (by decide) rfl
    (A := .keyBlock .qd 5) (B := .stateBlock 0 1 5) (C := some (.project .qd 0 1 5)) (by kernel_rfl)
    IH

/-- The operands of a multiply-accumulate instance of ordinal 68 (instruction 2275: ldmatrix). -/
theorem mops_68 (F : Followed L mem0 X) (R : ComputeRef P L X) (E : LoopExit P L X)
    {w0 w N : ℕ} (W : Warp L w0) (hN : N % 182 = 68) {xs : ℕ → Inputs}
    (IH : Val (L := L) xs w X w0 N) : MmaClaim X w0 N :=
  move_claim F R E W hN (pt := .mx 24) rfl (T := T2275) (ip := 1) (by decide) rfl
    (fun k d e hσ he hok =>
      mx_event F (j := 24) (cert_code% 2275) rfl rfl rfl rfl rfl hσ he hok)
    IH

/-- The operands of a multiply-accumulate instance of ordinal 69 (instruction 2277: ldmatrix). -/
theorem mops_69 (F : Followed L mem0 X) (R : ComputeRef P L X) (E : LoopExit P L X)
    {w0 w N : ℕ} (W : Warp L w0) (hN : N % 182 = 69) {xs : ℕ → Inputs}
    (IH : Val (L := L) xs w X w0 N) : MmaClaim X w0 N :=
  move_claim F R E W hN (pt := .mx 25) rfl (T := T2277) (ip := 1) (by decide) rfl
    (fun k d e hσ he hok =>
      mx_event F (j := 25) (cert_code% 2277) rfl rfl rfl rfl rfl hσ he hok)
    IH

/-- The operands of a multiply-accumulate instance of ordinal 70 (instruction 2278: ldmatrix). -/
theorem mops_70 (F : Followed L mem0 X) (R : ComputeRef P L X) (E : LoopExit P L X)
    {w0 w N : ℕ} (W : Warp L w0) (hN : N % 182 = 70) {xs : ℕ → Inputs}
    (IH : Val (L := L) xs w X w0 N) : MmaClaim X w0 N :=
  move_claim F R E W hN (pt := .mx 26) rfl (T := T2278) (ip := 1) (by decide) rfl
    (fun k d e hσ he hok =>
      mx_event F (j := 26) (cert_code% 2278) rfl rfl rfl rfl rfl hσ he hok)
    IH

/-- The operands of a multiply-accumulate instance of ordinal 71 (instruction 2279: mma). -/
theorem mops_71 (F : Followed L mem0 X) (R : ComputeRef P L X) (E : LoopExit P L X)
    {w0 w N : ℕ} (W : Warp L w0) (hN : N % 182 = 71) {xs : ℕ → Inputs}
    (IH : Val (L := L) xs w X w0 N) : MmaClaim X w0 N :=
  mma_claim F R E W hN (jj := 44) rfl rfl (cert_code% 2279) rfl rfl rfl
    (a0 := 1386) (a1 := 1387) (a2 := 1388) (a3 := 1389) (b0 := 1417) (b1 := 1418) (c0 := 1419)
    (c1 := 1420) (c2 := 1421) (c3 := 1422) rfl (by kernel_rfl)
    (T := T2279) (ip := 0) (by decide) rfl
    (A := .keyBlock .kd 5) (B := .stateBlock 1 0 5) (C := some (.project .kd 1 0 5)) (by kernel_rfl)
    IH

/-- The operands of a multiply-accumulate instance of ordinal 72 (instruction 2280: mma). -/
theorem mops_72 (F : Followed L mem0 X) (R : ComputeRef P L X) (E : LoopExit P L X)
    {w0 w N : ℕ} (W : Warp L w0) (hN : N % 182 = 72) {xs : ℕ → Inputs}
    (IH : Val (L := L) xs w X w0 N) : MmaClaim X w0 N :=
  mma_claim F R E W hN (jj := 45) rfl rfl (cert_code% 2280) rfl rfl rfl
    (a0 := 1386) (a1 := 1387) (a2 := 1388) (a3 := 1389) (b0 := 1423) (b1 := 1424) (c0 := 1425)
    (c1 := 1426) (c2 := 1427) (c3 := 1428) rfl (by kernel_rfl)
    (T := T2280) (ip := 0) (by decide) rfl
    (A := .keyBlock .kd 5) (B := .stateBlock 1 1 5) (C := some (.project .kd 1 1 5)) (by kernel_rfl)
    IH

/-- The operands of a multiply-accumulate instance of ordinal 73 (instruction 2281: mma). -/
theorem mops_73 (F : Followed L mem0 X) (R : ComputeRef P L X) (E : LoopExit P L X)
    {w0 w N : ℕ} (W : Warp L w0) (hN : N % 182 = 73) {xs : ℕ → Inputs}
    (IH : Val (L := L) xs w X w0 N) : MmaClaim X w0 N :=
  mma_claim F R E W hN (jj := 46) rfl rfl (cert_code% 2281) rfl rfl rfl
    (a0 := 1402) (a1 := 1403) (a2 := 1404) (a3 := 1405) (b0 := 1417) (b1 := 1418) (c0 := 1429)
    (c1 := 1430) (c2 := 1431) (c3 := 1432) rfl (by kernel_rfl)
    (T := T2281) (ip := 0) (by decide) rfl
    (A := .keyBlock .qd 5) (B := .stateBlock 1 0 5) (C := some (.project .qd 1 0 5)) (by kernel_rfl)
    IH

/-- The operands of a multiply-accumulate instance of ordinal 74 (instruction 2282: mma). -/
theorem mops_74 (F : Followed L mem0 X) (R : ComputeRef P L X) (E : LoopExit P L X)
    {w0 w N : ℕ} (W : Warp L w0) (hN : N % 182 = 74) {xs : ℕ → Inputs}
    (IH : Val (L := L) xs w X w0 N) : MmaClaim X w0 N :=
  mma_claim F R E W hN (jj := 47) rfl rfl (cert_code% 2282) rfl rfl rfl
    (a0 := 1402) (a1 := 1403) (a2 := 1404) (a3 := 1405) (b0 := 1423) (b1 := 1424) (c0 := 1433)
    (c1 := 1434) (c2 := 1435) (c3 := 1436) rfl (by kernel_rfl)
    (T := T2282) (ip := 0) (by decide) rfl
    (A := .keyBlock .qd 5) (B := .stateBlock 1 1 5) (C := some (.project .qd 1 1 5)) (by kernel_rfl)
    IH

/-- The operands of a multiply-accumulate instance of ordinal 75 (instruction 2283: ldmatrix). -/
theorem mops_75 (F : Followed L mem0 X) (R : ComputeRef P L X) (E : LoopExit P L X)
    {w0 w N : ℕ} (W : Warp L w0) (hN : N % 182 = 75) {xs : ℕ → Inputs}
    (IH : Val (L := L) xs w X w0 N) : MmaClaim X w0 N :=
  move_claim F R E W hN (pt := .mx 27) rfl (T := T2283) (ip := 1) (by decide) rfl
    (fun k d e hσ he hok =>
      mx_event F (j := 27) (cert_code% 2283) rfl rfl rfl rfl rfl hσ he hok)
    IH

/-- The operands of a multiply-accumulate instance of ordinal 76 (instruction 2284: mma). -/
theorem mops_76 (F : Followed L mem0 X) (R : ComputeRef P L X) (E : LoopExit P L X)
    {w0 w N : ℕ} (W : Warp L w0) (hN : N % 182 = 76) {xs : ℕ → Inputs}
    (IH : Val (L := L) xs w X w0 N) : MmaClaim X w0 N :=
  mma_claim F R E W hN (jj := 48) rfl rfl (cert_code% 2284) rfl rfl rfl
    (a0 := 1437) (a1 := 1438) (a2 := 1439) (a3 := 1440) (b0 := 1441) (b1 := 1442) (c0 := 1443)
    (c1 := 1444) (c2 := 1445) (c3 := 1446) rfl (by kernel_rfl)
    (T := T2284) (ip := 0) (by decide) rfl
    (A := .keyBlock .kd 6) (B := .stateBlock 0 0 6) (C := some (.project .kd 0 0 6)) (by kernel_rfl)
    IH

/-- The operands of a multiply-accumulate instance of ordinal 77 (instruction 2285: mma). -/
theorem mops_77 (F : Followed L mem0 X) (R : ComputeRef P L X) (E : LoopExit P L X)
    {w0 w N : ℕ} (W : Warp L w0) (hN : N % 182 = 77) {xs : ℕ → Inputs}
    (IH : Val (L := L) xs w X w0 N) : MmaClaim X w0 N :=
  mma_claim F R E W hN (jj := 49) rfl rfl (cert_code% 2285) rfl rfl rfl
    (a0 := 1437) (a1 := 1438) (a2 := 1439) (a3 := 1440) (b0 := 1447) (b1 := 1448) (c0 := 1449)
    (c1 := 1450) (c2 := 1451) (c3 := 1452) rfl (by kernel_rfl)
    (T := T2285) (ip := 0) (by decide) rfl
    (A := .keyBlock .kd 6) (B := .stateBlock 0 1 6) (C := some (.project .kd 0 1 6)) (by kernel_rfl)
    IH

/-- The operands of a multiply-accumulate instance of ordinal 78 (instruction 2286: mma). -/
theorem mops_78 (F : Followed L mem0 X) (R : ComputeRef P L X) (E : LoopExit P L X)
    {w0 w N : ℕ} (W : Warp L w0) (hN : N % 182 = 78) {xs : ℕ → Inputs}
    (IH : Val (L := L) xs w X w0 N) : MmaClaim X w0 N :=
  mma_claim F R E W hN (jj := 50) rfl rfl (cert_code% 2286) rfl rfl rfl
    (a0 := 1453) (a1 := 1454) (a2 := 1455) (a3 := 1456) (b0 := 1441) (b1 := 1442) (c0 := 1457)
    (c1 := 1458) (c2 := 1459) (c3 := 1460) rfl (by kernel_rfl)
    (T := T2286) (ip := 0) (by decide) rfl
    (A := .keyBlock .qd 6) (B := .stateBlock 0 0 6) (C := some (.project .qd 0 0 6)) (by kernel_rfl)
    IH

/-- The operands of a multiply-accumulate instance of ordinal 79 (instruction 2287: mma). -/
theorem mops_79 (F : Followed L mem0 X) (R : ComputeRef P L X) (E : LoopExit P L X)
    {w0 w N : ℕ} (W : Warp L w0) (hN : N % 182 = 79) {xs : ℕ → Inputs}
    (IH : Val (L := L) xs w X w0 N) : MmaClaim X w0 N :=
  mma_claim F R E W hN (jj := 51) rfl rfl (cert_code% 2287) rfl rfl rfl
    (a0 := 1453) (a1 := 1454) (a2 := 1455) (a3 := 1456) (b0 := 1447) (b1 := 1448) (c0 := 1461)
    (c1 := 1462) (c2 := 1463) (c3 := 1464) rfl (by kernel_rfl)
    (T := T2287) (ip := 0) (by decide) rfl
    (A := .keyBlock .qd 6) (B := .stateBlock 0 1 6) (C := some (.project .qd 0 1 6)) (by kernel_rfl)
    IH

/-- The operands of a multiply-accumulate instance of ordinal 80 (instruction 2289: ldmatrix). -/
theorem mops_80 (F : Followed L mem0 X) (R : ComputeRef P L X) (E : LoopExit P L X)
    {w0 w N : ℕ} (W : Warp L w0) (hN : N % 182 = 80) {xs : ℕ → Inputs}
    (IH : Val (L := L) xs w X w0 N) : MmaClaim X w0 N :=
  move_claim F R E W hN (pt := .mx 28) rfl (T := T2289) (ip := 1) (by decide) rfl
    (fun k d e hσ he hok =>
      mx_event F (j := 28) (cert_code% 2289) rfl rfl rfl rfl rfl hσ he hok)
    IH

/-- The operands of a multiply-accumulate instance of ordinal 81 (instruction 2291: ldmatrix). -/
theorem mops_81 (F : Followed L mem0 X) (R : ComputeRef P L X) (E : LoopExit P L X)
    {w0 w N : ℕ} (W : Warp L w0) (hN : N % 182 = 81) {xs : ℕ → Inputs}
    (IH : Val (L := L) xs w X w0 N) : MmaClaim X w0 N :=
  move_claim F R E W hN (pt := .mx 29) rfl (T := T2291) (ip := 1) (by decide) rfl
    (fun k d e hσ he hok =>
      mx_event F (j := 29) (cert_code% 2291) rfl rfl rfl rfl rfl hσ he hok)
    IH

/-- The operands of a multiply-accumulate instance of ordinal 82 (instruction 2292: ldmatrix). -/
theorem mops_82 (F : Followed L mem0 X) (R : ComputeRef P L X) (E : LoopExit P L X)
    {w0 w N : ℕ} (W : Warp L w0) (hN : N % 182 = 82) {xs : ℕ → Inputs}
    (IH : Val (L := L) xs w X w0 N) : MmaClaim X w0 N :=
  move_claim F R E W hN (pt := .mx 30) rfl (T := T2292) (ip := 1) (by decide) rfl
    (fun k d e hσ he hok =>
      mx_event F (j := 30) (cert_code% 2292) rfl rfl rfl rfl rfl hσ he hok)
    IH

/-- The operands of a multiply-accumulate instance of ordinal 83 (instruction 2293: mma). -/
theorem mops_83 (F : Followed L mem0 X) (R : ComputeRef P L X) (E : LoopExit P L X)
    {w0 w N : ℕ} (W : Warp L w0) (hN : N % 182 = 83) {xs : ℕ → Inputs}
    (IH : Val (L := L) xs w X w0 N) : MmaClaim X w0 N :=
  mma_claim F R E W hN (jj := 52) rfl rfl (cert_code% 2293) rfl rfl rfl
    (a0 := 1437) (a1 := 1438) (a2 := 1439) (a3 := 1440) (b0 := 1468) (b1 := 1469) (c0 := 1470)
    (c1 := 1471) (c2 := 1472) (c3 := 1473) rfl (by kernel_rfl)
    (T := T2293) (ip := 0) (by decide) rfl
    (A := .keyBlock .kd 6) (B := .stateBlock 1 0 6) (C := some (.project .kd 1 0 6)) (by kernel_rfl)
    IH

/-- The operands of a multiply-accumulate instance of ordinal 84 (instruction 2294: mma). -/
theorem mops_84 (F : Followed L mem0 X) (R : ComputeRef P L X) (E : LoopExit P L X)
    {w0 w N : ℕ} (W : Warp L w0) (hN : N % 182 = 84) {xs : ℕ → Inputs}
    (IH : Val (L := L) xs w X w0 N) : MmaClaim X w0 N :=
  mma_claim F R E W hN (jj := 53) rfl rfl (cert_code% 2294) rfl rfl rfl
    (a0 := 1437) (a1 := 1438) (a2 := 1439) (a3 := 1440) (b0 := 1474) (b1 := 1475) (c0 := 1476)
    (c1 := 1477) (c2 := 1478) (c3 := 1479) rfl (by kernel_rfl)
    (T := T2294) (ip := 0) (by decide) rfl
    (A := .keyBlock .kd 6) (B := .stateBlock 1 1 6) (C := some (.project .kd 1 1 6)) (by kernel_rfl)
    IH

/-- The operands of a multiply-accumulate instance of ordinal 85 (instruction 2295: mma). -/
theorem mops_85 (F : Followed L mem0 X) (R : ComputeRef P L X) (E : LoopExit P L X)
    {w0 w N : ℕ} (W : Warp L w0) (hN : N % 182 = 85) {xs : ℕ → Inputs}
    (IH : Val (L := L) xs w X w0 N) : MmaClaim X w0 N :=
  mma_claim F R E W hN (jj := 54) rfl rfl (cert_code% 2295) rfl rfl rfl
    (a0 := 1453) (a1 := 1454) (a2 := 1455) (a3 := 1456) (b0 := 1468) (b1 := 1469) (c0 := 1480)
    (c1 := 1481) (c2 := 1482) (c3 := 1483) rfl (by kernel_rfl)
    (T := T2295) (ip := 0) (by decide) rfl
    (A := .keyBlock .qd 6) (B := .stateBlock 1 0 6) (C := some (.project .qd 1 0 6)) (by kernel_rfl)
    IH

/-- The operands of a multiply-accumulate instance of ordinal 86 (instruction 2296: mma). -/
theorem mops_86 (F : Followed L mem0 X) (R : ComputeRef P L X) (E : LoopExit P L X)
    {w0 w N : ℕ} (W : Warp L w0) (hN : N % 182 = 86) {xs : ℕ → Inputs}
    (IH : Val (L := L) xs w X w0 N) : MmaClaim X w0 N :=
  mma_claim F R E W hN (jj := 55) rfl rfl (cert_code% 2296) rfl rfl rfl
    (a0 := 1453) (a1 := 1454) (a2 := 1455) (a3 := 1456) (b0 := 1474) (b1 := 1475) (c0 := 1484)
    (c1 := 1485) (c2 := 1486) (c3 := 1487) rfl (by kernel_rfl)
    (T := T2296) (ip := 0) (by decide) rfl
    (A := .keyBlock .qd 6) (B := .stateBlock 1 1 6) (C := some (.project .qd 1 1 6)) (by kernel_rfl)
    IH

/-- The operands of a multiply-accumulate instance of ordinal 87 (instruction 2297: ldmatrix). -/
theorem mops_87 (F : Followed L mem0 X) (R : ComputeRef P L X) (E : LoopExit P L X)
    {w0 w N : ℕ} (W : Warp L w0) (hN : N % 182 = 87) {xs : ℕ → Inputs}
    (IH : Val (L := L) xs w X w0 N) : MmaClaim X w0 N :=
  move_claim F R E W hN (pt := .mx 31) rfl (T := T2297) (ip := 1) (by decide) rfl
    (fun k d e hσ he hok =>
      mx_event F (j := 31) (cert_code% 2297) rfl rfl rfl rfl rfl hσ he hok)
    IH

/-- The operands of a multiply-accumulate instance of ordinal 88 (instruction 2298: mma). -/
theorem mops_88 (F : Followed L mem0 X) (R : ComputeRef P L X) (E : LoopExit P L X)
    {w0 w N : ℕ} (W : Warp L w0) (hN : N % 182 = 88) {xs : ℕ → Inputs}
    (IH : Val (L := L) xs w X w0 N) : MmaClaim X w0 N :=
  mma_claim F R E W hN (jj := 56) rfl rfl (cert_code% 2298) rfl rfl rfl
    (a0 := 1492) (a1 := 1493) (a2 := 1494) (a3 := 1495) (b0 := 1496) (b1 := 1497) (c0 := 1498)
    (c1 := 1499) (c2 := 1500) (c3 := 1501) rfl (by kernel_rfl)
    (T := T2298) (ip := 0) (by decide) rfl
    (A := .keyBlock .kd 7) (B := .stateBlock 0 0 7) (C := some (.project .kd 0 0 7)) (by kernel_rfl)
    IH

/-- The operands of a multiply-accumulate instance of ordinal 89 (instruction 2299: mma). -/
theorem mops_89 (F : Followed L mem0 X) (R : ComputeRef P L X) (E : LoopExit P L X)
    {w0 w N : ℕ} (W : Warp L w0) (hN : N % 182 = 89) {xs : ℕ → Inputs}
    (IH : Val (L := L) xs w X w0 N) : MmaClaim X w0 N :=
  mma_claim F R E W hN (jj := 57) rfl rfl (cert_code% 2299) rfl rfl rfl
    (a0 := 1492) (a1 := 1493) (a2 := 1494) (a3 := 1495) (b0 := 1506) (b1 := 1507) (c0 := 1508)
    (c1 := 1509) (c2 := 1510) (c3 := 1511) rfl (by kernel_rfl)
    (T := T2299) (ip := 0) (by decide) rfl
    (A := .keyBlock .kd 7) (B := .stateBlock 0 1 7) (C := some (.project .kd 0 1 7)) (by kernel_rfl)
    IH

/-- The operands of a multiply-accumulate instance of ordinal 90 (instruction 2300: mma). -/
theorem mops_90 (F : Followed L mem0 X) (R : ComputeRef P L X) (E : LoopExit P L X)
    {w0 w N : ℕ} (W : Warp L w0) (hN : N % 182 = 90) {xs : ℕ → Inputs}
    (IH : Val (L := L) xs w X w0 N) : MmaClaim X w0 N :=
  mma_claim F R E W hN (jj := 58) rfl rfl (cert_code% 2300) rfl rfl rfl
    (a0 := 1512) (a1 := 1513) (a2 := 1514) (a3 := 1515) (b0 := 1496) (b1 := 1497) (c0 := 1516)
    (c1 := 1517) (c2 := 1518) (c3 := 1519) rfl (by kernel_rfl)
    (T := T2300) (ip := 0) (by decide) rfl
    (A := .keyBlock .qd 7) (B := .stateBlock 0 0 7) (C := some (.project .qd 0 0 7)) (by kernel_rfl)
    IH

/-- The operands of a multiply-accumulate instance of ordinal 91 (instruction 2301: mma). -/
theorem mops_91 (F : Followed L mem0 X) (R : ComputeRef P L X) (E : LoopExit P L X)
    {w0 w N : ℕ} (W : Warp L w0) (hN : N % 182 = 91) {xs : ℕ → Inputs}
    (IH : Val (L := L) xs w X w0 N) : MmaClaim X w0 N :=
  mma_claim F R E W hN (jj := 59) rfl rfl (cert_code% 2301) rfl rfl rfl
    (a0 := 1512) (a1 := 1513) (a2 := 1514) (a3 := 1515) (b0 := 1506) (b1 := 1507) (c0 := 1520)
    (c1 := 1521) (c2 := 1522) (c3 := 1523) rfl (by kernel_rfl)
    (T := T2301) (ip := 0) (by decide) rfl
    (A := .keyBlock .qd 7) (B := .stateBlock 0 1 7) (C := some (.project .qd 0 1 7)) (by kernel_rfl)
    IH

/-- The operands of a multiply-accumulate instance of ordinal 92 (instruction 2302: mma). -/
theorem mops_92 (F : Followed L mem0 X) (R : ComputeRef P L X) (E : LoopExit P L X)
    {w0 w N : ℕ} (W : Warp L w0) (hN : N % 182 = 92) {xs : ℕ → Inputs}
    (IH : Val (L := L) xs w X w0 N) : MmaClaim X w0 N :=
  mma_claim F R E W hN (jj := 60) rfl rfl (cert_code% 2302) rfl rfl rfl
    (a0 := 1492) (a1 := 1493) (a2 := 1494) (a3 := 1495) (b0 := 1528) (b1 := 1529) (c0 := 1530)
    (c1 := 1531) (c2 := 1532) (c3 := 1533) rfl (by kernel_rfl)
    (T := T2302) (ip := 0) (by decide) rfl
    (A := .keyBlock .kd 7) (B := .stateBlock 1 0 7) (C := some (.project .kd 1 0 7)) (by kernel_rfl)
    IH

/-- The operands of a multiply-accumulate instance of ordinal 93 (instruction 2303: mma). -/
theorem mops_93 (F : Followed L mem0 X) (R : ComputeRef P L X) (E : LoopExit P L X)
    {w0 w N : ℕ} (W : Warp L w0) (hN : N % 182 = 93) {xs : ℕ → Inputs}
    (IH : Val (L := L) xs w X w0 N) : MmaClaim X w0 N :=
  mma_claim F R E W hN (jj := 61) rfl rfl (cert_code% 2303) rfl rfl rfl
    (a0 := 1492) (a1 := 1493) (a2 := 1494) (a3 := 1495) (b0 := 1538) (b1 := 1539) (c0 := 1540)
    (c1 := 1541) (c2 := 1542) (c3 := 1543) rfl (by kernel_rfl)
    (T := T2303) (ip := 0) (by decide) rfl
    (A := .keyBlock .kd 7) (B := .stateBlock 1 1 7) (C := some (.project .kd 1 1 7)) (by kernel_rfl)
    IH

/-- The operands of a multiply-accumulate instance of ordinal 94 (instruction 2304: mma). -/
theorem mops_94 (F : Followed L mem0 X) (R : ComputeRef P L X) (E : LoopExit P L X)
    {w0 w N : ℕ} (W : Warp L w0) (hN : N % 182 = 94) {xs : ℕ → Inputs}
    (IH : Val (L := L) xs w X w0 N) : MmaClaim X w0 N :=
  mma_claim F R E W hN (jj := 62) rfl rfl (cert_code% 2304) rfl rfl rfl
    (a0 := 1512) (a1 := 1513) (a2 := 1514) (a3 := 1515) (b0 := 1528) (b1 := 1529) (c0 := 1544)
    (c1 := 1545) (c2 := 1546) (c3 := 1547) rfl (by kernel_rfl)
    (T := T2304) (ip := 0) (by decide) rfl
    (A := .keyBlock .qd 7) (B := .stateBlock 1 0 7) (C := some (.project .qd 1 0 7)) (by kernel_rfl)
    IH

/-- The operands of a multiply-accumulate instance of ordinal 95 (instruction 2305: mma). -/
theorem mops_95 (F : Followed L mem0 X) (R : ComputeRef P L X) (E : LoopExit P L X)
    {w0 w N : ℕ} (W : Warp L w0) (hN : N % 182 = 95) {xs : ℕ → Inputs}
    (IH : Val (L := L) xs w X w0 N) : MmaClaim X w0 N :=
  mma_claim F R E W hN (jj := 63) rfl rfl (cert_code% 2305) rfl rfl rfl
    (a0 := 1512) (a1 := 1513) (a2 := 1514) (a3 := 1515) (b0 := 1538) (b1 := 1539) (c0 := 1548)
    (c1 := 1549) (c2 := 1550) (c3 := 1551) rfl (by kernel_rfl)
    (T := T2305) (ip := 0) (by decide) rfl
    (A := .keyBlock .qd 7) (B := .stateBlock 1 1 7) (C := some (.project .qd 1 1 7)) (by kernel_rfl)
    IH

/-- The operands of a multiply-accumulate instance of ordinal 96 (instruction 2309: ldmatrix). -/
theorem mops_96 (F : Followed L mem0 X) (R : ComputeRef P L X) (E : LoopExit P L X)
    {w0 w N : ℕ} (W : Warp L w0) (hN : N % 182 = 96) {xs : ℕ → Inputs}
    (IH : Val (L := L) xs w X w0 N) : MmaClaim X w0 N :=
  move_claim F R E W hN (pt := .mx 32) rfl (T := T2309) (ip := 1) (by decide) rfl
    (fun k d e hσ he hok =>
      mx_event F (j := 32) (cert_code% 2309) rfl rfl rfl rfl rfl hσ he hok)
    IH

/-- The operands of a multiply-accumulate instance of ordinal 97 (instruction 2311: ldmatrix). -/
theorem mops_97 (F : Followed L mem0 X) (R : ComputeRef P L X) (E : LoopExit P L X)
    {w0 w N : ℕ} (W : Warp L w0) (hN : N % 182 = 97) {xs : ℕ → Inputs}
    (IH : Val (L := L) xs w X w0 N) : MmaClaim X w0 N :=
  move_claim F R E W hN (pt := .mx 33) rfl (T := T2311) (ip := 1) (by decide) rfl
    (fun k d e hσ he hok =>
      mx_event F (j := 33) (cert_code% 2311) rfl rfl rfl rfl rfl hσ he hok)
    IH

/-- The operands of a multiply-accumulate instance of ordinal 98 (instruction 2313: ldmatrix). -/
theorem mops_98 (F : Followed L mem0 X) (R : ComputeRef P L X) (E : LoopExit P L X)
    {w0 w N : ℕ} (W : Warp L w0) (hN : N % 182 = 98) {xs : ℕ → Inputs}
    (IH : Val (L := L) xs w X w0 N) : MmaClaim X w0 N :=
  move_claim F R E W hN (pt := .mx 34) rfl (T := T2313) (ip := 1) (by decide) rfl
    (fun k d e hσ he hok =>
      mx_event F (j := 34) (cert_code% 2313) rfl rfl rfl rfl rfl hσ he hok)
    IH

/-- The operands of a multiply-accumulate instance of ordinal 99 (instruction 2375: movmatrix). -/
theorem mops_99 (F : Followed L mem0 X) (R : ComputeRef P L X) (E : LoopExit P L X)
    {w0 w N : ℕ} (W : Warp L w0) (hN : N % 182 = 99) {xs : ℕ → Inputs}
    (IH : Val (L := L) xs w X w0 N) : MmaClaim X w0 N :=
  move_claim F R E W hN (pt := .mov 0) rfl (T := T2375) (ip := 2) (by decide) rfl
    (fun k d e hσ he hok =>
      mov_event F (j := 0) rfl (cert_code% 2375) rfl rfl (dst := 1583)
        (src := 1575) rfl rfl (by kernel_rfl)
        (M := .residual 0 0) (p := 0) (by kernel_rfl) hσ he hok)
    IH

/-- The operands of a multiply-accumulate instance of ordinal 100 (instruction 2376: movmatrix). -/
theorem mops_100 (F : Followed L mem0 X) (R : ComputeRef P L X) (E : LoopExit P L X)
    {w0 w N : ℕ} (W : Warp L w0) (hN : N % 182 = 100) {xs : ℕ → Inputs}
    (IH : Val (L := L) xs w X w0 N) : MmaClaim X w0 N :=
  move_claim F R E W hN (pt := .mov 1) rfl (T := T2376) (ip := 0) (by decide) rfl
    (fun k d e hσ he hok =>
      mov_event F (j := 1) rfl (cert_code% 2376) rfl rfl (dst := 1584)
        (src := 1576) rfl rfl (by kernel_rfl)
        (M := .residual 0 0) (p := 1) (by kernel_rfl) hσ he hok)
    IH

/-- The operands of a multiply-accumulate instance of ordinal 101 (instruction 2377: movmatrix). -/
theorem mops_101 (F : Followed L mem0 X) (R : ComputeRef P L X) (E : LoopExit P L X)
    {w0 w N : ℕ} (W : Warp L w0) (hN : N % 182 = 101) {xs : ℕ → Inputs}
    (IH : Val (L := L) xs w X w0 N) : MmaClaim X w0 N :=
  move_claim F R E W hN (pt := .mov 2) rfl (T := T2377) (ip := 0) (by decide) rfl
    (fun k d e hσ he hok =>
      mov_event F (j := 2) rfl (cert_code% 2377) rfl rfl (dst := 1585)
        (src := 1577) rfl rfl (by kernel_rfl)
        (M := .residual 0 1) (p := 0) (by kernel_rfl) hσ he hok)
    IH

/-- The operands of a multiply-accumulate instance of ordinal 102 (instruction 2378: movmatrix). -/
theorem mops_102 (F : Followed L mem0 X) (R : ComputeRef P L X) (E : LoopExit P L X)
    {w0 w N : ℕ} (W : Warp L w0) (hN : N % 182 = 102) {xs : ℕ → Inputs}
    (IH : Val (L := L) xs w X w0 N) : MmaClaim X w0 N :=
  move_claim F R E W hN (pt := .mov 3) rfl (T := T2378) (ip := 0) (by decide) rfl
    (fun k d e hσ he hok =>
      mov_event F (j := 3) rfl (cert_code% 2378) rfl rfl (dst := 1586)
        (src := 1578) rfl rfl (by kernel_rfl)
        (M := .residual 0 1) (p := 1) (by kernel_rfl) hσ he hok)
    IH

/-- The operands of a multiply-accumulate instance of ordinal 103 (instruction 2379: mma). -/
theorem mops_103 (F : Followed L mem0 X) (R : ComputeRef P L X) (E : LoopExit P L X)
    {w0 w N : ℕ} (W : Warp L w0) (hN : N % 182 = 103) {xs : ℕ → Inputs}
    (IH : Val (L := L) xs w X w0 N) : MmaClaim X w0 N :=
  mma_claim F R E W hN (jj := 64) rfl rfl (cert_code% 2379) rfl rfl rfl
    (a0 := 1579) (a1 := 1580) (a2 := 1581) (a3 := 1582) (b0 := 1583) (b1 := 1584) (c0 := 1168)
    (c1 := 1168) (c2 := 1168) (c3 := 1168) rfl (by kernel_rfl)
    (T := T2379) (ip := 0) (by decide) rfl
    (A := .inv) (B := .residual 0 0) (C := none) (by kernel_rfl) IH

/-- The operands of a multiply-accumulate instance of ordinal 104 (instruction 2380: mma). -/
theorem mops_104 (F : Followed L mem0 X) (R : ComputeRef P L X) (E : LoopExit P L X)
    {w0 w N : ℕ} (W : Warp L w0) (hN : N % 182 = 104) {xs : ℕ → Inputs}
    (IH : Val (L := L) xs w X w0 N) : MmaClaim X w0 N :=
  mma_claim F R E W hN (jj := 65) rfl rfl (cert_code% 2380) rfl rfl rfl
    (a0 := 1579) (a1 := 1580) (a2 := 1581) (a3 := 1582) (b0 := 1585) (b1 := 1586) (c0 := 1168)
    (c1 := 1168) (c2 := 1168) (c3 := 1168) rfl (by kernel_rfl)
    (T := T2380) (ip := 0) (by decide) rfl
    (A := .inv) (B := .residual 0 1) (C := none) (by kernel_rfl) IH

/-- The operands of a multiply-accumulate instance of ordinal 105 (instruction 2441: movmatrix). -/
theorem mops_105 (F : Followed L mem0 X) (R : ComputeRef P L X) (E : LoopExit P L X)
    {w0 w N : ℕ} (W : Warp L w0) (hN : N % 182 = 105) {xs : ℕ → Inputs}
    (IH : Val (L := L) xs w X w0 N) : MmaClaim X w0 N :=
  move_claim F R E W hN (pt := .mov 4) rfl (T := T2441) (ip := 0) (by decide) rfl
    (fun k d e hσ he hok =>
      mov_event F (j := 4) rfl (cert_code% 2441) rfl rfl (dst := 1607)
        (src := 1603) rfl rfl (by kernel_rfl)
        (M := .residual 1 0) (p := 0) (by kernel_rfl) hσ he hok)
    IH

/-- The operands of a multiply-accumulate instance of ordinal 106 (instruction 2442: movmatrix). -/
theorem mops_106 (F : Followed L mem0 X) (R : ComputeRef P L X) (E : LoopExit P L X)
    {w0 w N : ℕ} (W : Warp L w0) (hN : N % 182 = 106) {xs : ℕ → Inputs}
    (IH : Val (L := L) xs w X w0 N) : MmaClaim X w0 N :=
  move_claim F R E W hN (pt := .mov 5) rfl (T := T2442) (ip := 0) (by decide) rfl
    (fun k d e hσ he hok =>
      mov_event F (j := 5) rfl (cert_code% 2442) rfl rfl (dst := 1608)
        (src := 1604) rfl rfl (by kernel_rfl)
        (M := .residual 1 0) (p := 1) (by kernel_rfl) hσ he hok)
    IH

/-- The operands of a multiply-accumulate instance of ordinal 107 (instruction 2443: movmatrix). -/
theorem mops_107 (F : Followed L mem0 X) (R : ComputeRef P L X) (E : LoopExit P L X)
    {w0 w N : ℕ} (W : Warp L w0) (hN : N % 182 = 107) {xs : ℕ → Inputs}
    (IH : Val (L := L) xs w X w0 N) : MmaClaim X w0 N :=
  move_claim F R E W hN (pt := .mov 6) rfl (T := T2443) (ip := 0) (by decide) rfl
    (fun k d e hσ he hok =>
      mov_event F (j := 6) rfl (cert_code% 2443) rfl rfl (dst := 1609)
        (src := 1605) rfl rfl (by kernel_rfl)
        (M := .residual 1 1) (p := 0) (by kernel_rfl) hσ he hok)
    IH

/-- The operands of a multiply-accumulate instance of ordinal 108 (instruction 2444: movmatrix). -/
theorem mops_108 (F : Followed L mem0 X) (R : ComputeRef P L X) (E : LoopExit P L X)
    {w0 w N : ℕ} (W : Warp L w0) (hN : N % 182 = 108) {xs : ℕ → Inputs}
    (IH : Val (L := L) xs w X w0 N) : MmaClaim X w0 N :=
  move_claim F R E W hN (pt := .mov 7) rfl (T := T2444) (ip := 0) (by decide) rfl
    (fun k d e hσ he hok =>
      mov_event F (j := 7) rfl (cert_code% 2444) rfl rfl (dst := 1610)
        (src := 1606) rfl rfl (by kernel_rfl)
        (M := .residual 1 1) (p := 1) (by kernel_rfl) hσ he hok)
    IH

/-- The operands of a multiply-accumulate instance of ordinal 109 (instruction 2445: mma). -/
theorem mops_109 (F : Followed L mem0 X) (R : ComputeRef P L X) (E : LoopExit P L X)
    {w0 w N : ℕ} (W : Warp L w0) (hN : N % 182 = 109) {xs : ℕ → Inputs}
    (IH : Val (L := L) xs w X w0 N) : MmaClaim X w0 N :=
  mma_claim F R E W hN (jj := 66) rfl rfl (cert_code% 2445) rfl rfl rfl
    (a0 := 1579) (a1 := 1580) (a2 := 1581) (a3 := 1582) (b0 := 1607) (b1 := 1608) (c0 := 1168)
    (c1 := 1168) (c2 := 1168) (c3 := 1168) rfl (by kernel_rfl)
    (T := T2445) (ip := 0) (by decide) rfl
    (A := .inv) (B := .residual 1 0) (C := none) (by kernel_rfl) IH

/-- The operands of a multiply-accumulate instance of ordinal 110 (instruction 2446: mma). -/
theorem mops_110 (F : Followed L mem0 X) (R : ComputeRef P L X) (E : LoopExit P L X)
    {w0 w N : ℕ} (W : Warp L w0) (hN : N % 182 = 110) {xs : ℕ → Inputs}
    (IH : Val (L := L) xs w X w0 N) : MmaClaim X w0 N :=
  mma_claim F R E W hN (jj := 67) rfl rfl (cert_code% 2446) rfl rfl rfl
    (a0 := 1579) (a1 := 1580) (a2 := 1581) (a3 := 1582) (b0 := 1609) (b1 := 1610) (c0 := 1168)
    (c1 := 1168) (c2 := 1168) (c3 := 1168) rfl (by kernel_rfl)
    (T := T2446) (ip := 0) (by decide) rfl
    (A := .inv) (B := .residual 1 1) (C := none) (by kernel_rfl) IH

/-- The operands of a multiply-accumulate instance of ordinal 111 (instruction 2460: ldmatrix). -/
theorem mops_111 (F : Followed L mem0 X) (R : ComputeRef P L X) (E : LoopExit P L X)
    {w0 w N : ℕ} (W : Warp L w0) (hN : N % 182 = 111) {xs : ℕ → Inputs}
    (IH : Val (L := L) xs w X w0 N) : MmaClaim X w0 N :=
  move_claim F R E W hN (pt := .mx 35) rfl (T := T2460) (ip := 1) (by decide) rfl
    (fun k d e hσ he hok =>
      mx_event F (j := 35) (cert_code% 2460) rfl rfl rfl rfl rfl hσ he hok)
    IH

/-- The operands of a multiply-accumulate instance of ordinal 112 (instruction 2461: movmatrix). -/
theorem mops_112 (F : Followed L mem0 X) (R : ComputeRef P L X) (E : LoopExit P L X)
    {w0 w N : ℕ} (W : Warp L w0) (hN : N % 182 = 112) {xs : ℕ → Inputs}
    (IH : Val (L := L) xs w X w0 N) : MmaClaim X w0 N :=
  move_claim F R E W hN (pt := .mov 8) rfl (T := T2461) (ip := 0) (by decide) rfl
    (fun k d e hσ he hok =>
      mov_event F (j := 8) rfl (cert_code% 2461) rfl rfl (dst := 1628)
        (src := 1620) rfl rfl (by kernel_rfl)
        (M := .correction 0 0) (p := 0) (by kernel_rfl) hσ he hok)
    IH

/-- The operands of a multiply-accumulate instance of ordinal 113 (instruction 2462: movmatrix). -/
theorem mops_113 (F : Followed L mem0 X) (R : ComputeRef P L X) (E : LoopExit P L X)
    {w0 w N : ℕ} (W : Warp L w0) (hN : N % 182 = 113) {xs : ℕ → Inputs}
    (IH : Val (L := L) xs w X w0 N) : MmaClaim X w0 N :=
  move_claim F R E W hN (pt := .mov 9) rfl (T := T2462) (ip := 0) (by decide) rfl
    (fun k d e hσ he hok =>
      mov_event F (j := 9) rfl (cert_code% 2462) rfl rfl (dst := 1629)
        (src := 1621) rfl rfl (by kernel_rfl)
        (M := .correction 0 0) (p := 1) (by kernel_rfl) hσ he hok)
    IH

/-- The operands of a multiply-accumulate instance of ordinal 114 (instruction 2463: movmatrix). -/
theorem mops_114 (F : Followed L mem0 X) (R : ComputeRef P L X) (E : LoopExit P L X)
    {w0 w N : ℕ} (W : Warp L w0) (hN : N % 182 = 114) {xs : ℕ → Inputs}
    (IH : Val (L := L) xs w X w0 N) : MmaClaim X w0 N :=
  move_claim F R E W hN (pt := .mov 10) rfl (T := T2463) (ip := 0) (by decide) rfl
    (fun k d e hσ he hok =>
      mov_event F (j := 10) rfl (cert_code% 2463) rfl rfl (dst := 1634)
        (src := 1622) rfl rfl (by kernel_rfl)
        (M := .correction 0 1) (p := 0) (by kernel_rfl) hσ he hok)
    IH

/-- The operands of a multiply-accumulate instance of ordinal 115 (instruction 2464: movmatrix). -/
theorem mops_115 (F : Followed L mem0 X) (R : ComputeRef P L X) (E : LoopExit P L X)
    {w0 w N : ℕ} (W : Warp L w0) (hN : N % 182 = 115) {xs : ℕ → Inputs}
    (IH : Val (L := L) xs w X w0 N) : MmaClaim X w0 N :=
  move_claim F R E W hN (pt := .mov 11) rfl (T := T2464) (ip := 0) (by decide) rfl
    (fun k d e hσ he hok =>
      mov_event F (j := 11) rfl (cert_code% 2464) rfl rfl (dst := 1635)
        (src := 1623) rfl rfl (by kernel_rfl)
        (M := .correction 0 1) (p := 1) (by kernel_rfl) hσ he hok)
    IH

/-- The operands of a multiply-accumulate instance of ordinal 116 (instruction 2465: mma). -/
theorem mops_116 (F : Followed L mem0 X) (R : ComputeRef P L X) (E : LoopExit P L X)
    {w0 w N : ℕ} (W : Warp L w0) (hN : N % 182 = 116) {xs : ℕ → Inputs}
    (IH : Val (L := L) xs w X w0 N) : MmaClaim X w0 N :=
  mma_claim F R E W hN (jj := 68) rfl rfl (cert_code% 2465) rfl rfl rfl
    (a0 := 1624) (a1 := 1625) (a2 := 1626) (a3 := 1627) (b0 := 1628) (b1 := 1629) (c0 := 1630)
    (c1 := 1631) (c2 := 1632) (c3 := 1633) rfl (by kernel_rfl)
    (T := T2465) (ip := 0) (by decide) rfl
    (A := .mqk) (B := .correction 0 0) (C := some (.project .qd 0 0 8)) (by kernel_rfl) IH

/-- The operands of a multiply-accumulate instance of ordinal 117 (instruction 2466: mma). -/
theorem mops_117 (F : Followed L mem0 X) (R : ComputeRef P L X) (E : LoopExit P L X)
    {w0 w N : ℕ} (W : Warp L w0) (hN : N % 182 = 117) {xs : ℕ → Inputs}
    (IH : Val (L := L) xs w X w0 N) : MmaClaim X w0 N :=
  mma_claim F R E W hN (jj := 69) rfl rfl (cert_code% 2466) rfl rfl rfl
    (a0 := 1624) (a1 := 1625) (a2 := 1626) (a3 := 1627) (b0 := 1634) (b1 := 1635) (c0 := 1636)
    (c1 := 1637) (c2 := 1638) (c3 := 1639) rfl (by kernel_rfl)
    (T := T2466) (ip := 0) (by decide) rfl
    (A := .mqk) (B := .correction 0 1) (C := some (.project .qd 0 1 8)) (by kernel_rfl) IH

/-- The operands of a multiply-accumulate instance of ordinal 118 (instruction 2479: movmatrix). -/
theorem mops_118 (F : Followed L mem0 X) (R : ComputeRef P L X) (E : LoopExit P L X)
    {w0 w N : ℕ} (W : Warp L w0) (hN : N % 182 = 118) {xs : ℕ → Inputs}
    (IH : Val (L := L) xs w X w0 N) : MmaClaim X w0 N :=
  move_claim F R E W hN (pt := .mov 12) rfl (T := T2479) (ip := 0) (by decide) rfl
    (fun k d e hσ he hok =>
      mov_event F (j := 12) rfl (cert_code% 2479) rfl rfl (dst := 1652)
        (src := 1648) rfl rfl (by kernel_rfl)
        (M := .correction 1 0) (p := 0) (by kernel_rfl) hσ he hok)
    IH

/-- The operands of a multiply-accumulate instance of ordinal 119 (instruction 2480: movmatrix). -/
theorem mops_119 (F : Followed L mem0 X) (R : ComputeRef P L X) (E : LoopExit P L X)
    {w0 w N : ℕ} (W : Warp L w0) (hN : N % 182 = 119) {xs : ℕ → Inputs}
    (IH : Val (L := L) xs w X w0 N) : MmaClaim X w0 N :=
  move_claim F R E W hN (pt := .mov 13) rfl (T := T2480) (ip := 0) (by decide) rfl
    (fun k d e hσ he hok =>
      mov_event F (j := 13) rfl (cert_code% 2480) rfl rfl (dst := 1653)
        (src := 1649) rfl rfl (by kernel_rfl)
        (M := .correction 1 0) (p := 1) (by kernel_rfl) hσ he hok)
    IH

/-- The operands of a multiply-accumulate instance of ordinal 120 (instruction 2481: movmatrix). -/
theorem mops_120 (F : Followed L mem0 X) (R : ComputeRef P L X) (E : LoopExit P L X)
    {w0 w N : ℕ} (W : Warp L w0) (hN : N % 182 = 120) {xs : ℕ → Inputs}
    (IH : Val (L := L) xs w X w0 N) : MmaClaim X w0 N :=
  move_claim F R E W hN (pt := .mov 14) rfl (T := T2481) (ip := 0) (by decide) rfl
    (fun k d e hσ he hok =>
      mov_event F (j := 14) rfl (cert_code% 2481) rfl rfl (dst := 1658)
        (src := 1650) rfl rfl (by kernel_rfl)
        (M := .correction 1 1) (p := 0) (by kernel_rfl) hσ he hok)
    IH

/-- The operands of a multiply-accumulate instance of ordinal 121 (instruction 2482: movmatrix). -/
theorem mops_121 (F : Followed L mem0 X) (R : ComputeRef P L X) (E : LoopExit P L X)
    {w0 w N : ℕ} (W : Warp L w0) (hN : N % 182 = 121) {xs : ℕ → Inputs}
    (IH : Val (L := L) xs w X w0 N) : MmaClaim X w0 N :=
  move_claim F R E W hN (pt := .mov 15) rfl (T := T2482) (ip := 0) (by decide) rfl
    (fun k d e hσ he hok =>
      mov_event F (j := 15) rfl (cert_code% 2482) rfl rfl (dst := 1659)
        (src := 1651) rfl rfl (by kernel_rfl)
        (M := .correction 1 1) (p := 1) (by kernel_rfl) hσ he hok)
    IH

/-- The operands of a multiply-accumulate instance of ordinal 122 (instruction 2483: mma). -/
theorem mops_122 (F : Followed L mem0 X) (R : ComputeRef P L X) (E : LoopExit P L X)
    {w0 w N : ℕ} (W : Warp L w0) (hN : N % 182 = 122) {xs : ℕ → Inputs}
    (IH : Val (L := L) xs w X w0 N) : MmaClaim X w0 N :=
  mma_claim F R E W hN (jj := 70) rfl rfl (cert_code% 2483) rfl rfl rfl
    (a0 := 1624) (a1 := 1625) (a2 := 1626) (a3 := 1627) (b0 := 1652) (b1 := 1653) (c0 := 1654)
    (c1 := 1655) (c2 := 1656) (c3 := 1657) rfl (by kernel_rfl)
    (T := T2483) (ip := 0) (by decide) rfl
    (A := .mqk) (B := .correction 1 0) (C := some (.project .qd 1 0 8)) (by kernel_rfl) IH

/-- The operands of a multiply-accumulate instance of ordinal 123 (instruction 2484: mma). -/
theorem mops_123 (F : Followed L mem0 X) (R : ComputeRef P L X) (E : LoopExit P L X)
    {w0 w N : ℕ} (W : Warp L w0) (hN : N % 182 = 123) {xs : ℕ → Inputs}
    (IH : Val (L := L) xs w X w0 N) : MmaClaim X w0 N :=
  mma_claim F R E W hN (jj := 71) rfl rfl (cert_code% 2484) rfl rfl rfl
    (a0 := 1624) (a1 := 1625) (a2 := 1626) (a3 := 1627) (b0 := 1658) (b1 := 1659) (c0 := 1660)
    (c1 := 1661) (c2 := 1662) (c3 := 1663) rfl (by kernel_rfl)
    (T := T2484) (ip := 0) (by decide) rfl
    (A := .mqk) (B := .correction 1 1) (C := some (.project .qd 1 1 8)) (by kernel_rfl) IH

/-- The operands of a multiply-accumulate instance of ordinal 124 (instruction 2503: stmatrix). -/
theorem mops_124 (F : Followed L mem0 X) (R : ComputeRef P L X) (E : LoopExit P L X)
    {w0 w N : ℕ} (W : Warp L w0) (hN : N % 182 = 124) {xs : ℕ → Inputs}
    (IH : Val (L := L) xs w X w0 N) : MmaClaim X w0 N :=
  move_claim F R E W hN (pt := .st 0) rfl (T := T2503) (ip := 0) (by decide) rfl
    (fun k d e hσ he hok =>
      st_event F (j := 0) rfl (cert_code% 2503) rfl (tr := false) rfl rfl
        (r0 := 1673) (r1 := 1674) (r2 := 1675) (r3 := 1676) rfl (by kernel_rfl)
        (s := .out 0) (by kernel_rfl) hσ he hok)
    IH

/-- The operands of a multiply-accumulate instance of ordinal 125 (instruction 2505: stmatrix). -/
theorem mops_125 (F : Followed L mem0 X) (R : ComputeRef P L X) (E : LoopExit P L X)
    {w0 w N : ℕ} (W : Warp L w0) (hN : N % 182 = 125) {xs : ℕ → Inputs}
    (IH : Val (L := L) xs w X w0 N) : MmaClaim X w0 N :=
  move_claim F R E W hN (pt := .st 1) rfl (T := T2505) (ip := 1) (by decide) rfl
    (fun k d e hσ he hok =>
      st_event F (j := 1) rfl (cert_code% 2505) rfl (tr := false) rfl rfl
        (r0 := 1678) (r1 := 1679) (r2 := 1680) (r3 := 1681) rfl (by kernel_rfl)
        (s := .out 1) (by kernel_rfl) hσ he hok)
    IH

/-- The operands of a multiply-accumulate instance of ordinal 126 (instruction 2510: ldmatrix). -/
theorem mops_126 (F : Followed L mem0 X) (R : ComputeRef P L X) (E : LoopExit P L X)
    {w0 w N : ℕ} (W : Warp L w0) (hN : N % 182 = 126) {xs : ℕ → Inputs}
    (IH : Val (L := L) xs w X w0 N) : MmaClaim X w0 N :=
  move_claim F R E W hN (pt := .mx 36) rfl (T := T2510) (ip := 2) (by decide) rfl
    (fun k d e hσ he hok =>
      mx_event F (j := 36) (cert_code% 2510) rfl rfl rfl rfl rfl hσ he hok)
    IH

/-- The operands of a multiply-accumulate instance of ordinal 127 (instruction 2515: mma). -/
theorem mops_127 (F : Followed L mem0 X) (R : ComputeRef P L X) (E : LoopExit P L X)
    {w0 w N : ℕ} (W : Warp L w0) (hN : N % 182 = 127) {xs : ℕ → Inputs}
    (IH : Val (L := L) xs w X w0 N) : MmaClaim X w0 N :=
  mma_claim F R E W hN (jj := 72) rfl rfl (cert_code% 2515) rfl rfl rfl
    (a0 := 1687) (a1 := 1688) (a2 := 1689) (a3 := 1690) (b0 := 1628) (b1 := 1629) (c0 := 1168)
    (c1 := 1168) (c2 := 1168) (c3 := 1168) rfl (by kernel_rfl)
    (T := T2515) (ip := 2) (by decide) rfl
    (A := .keyBlockT 0) (B := .correction 0 0) (C := none) (by kernel_rfl) IH

/-- The operands of a multiply-accumulate instance of ordinal 128 (instruction 2516: mma). -/
theorem mops_128 (F : Followed L mem0 X) (R : ComputeRef P L X) (E : LoopExit P L X)
    {w0 w N : ℕ} (W : Warp L w0) (hN : N % 182 = 128) {xs : ℕ → Inputs}
    (IH : Val (L := L) xs w X w0 N) : MmaClaim X w0 N :=
  mma_claim F R E W hN (jj := 73) rfl rfl (cert_code% 2516) rfl rfl rfl
    (a0 := 1687) (a1 := 1688) (a2 := 1689) (a3 := 1690) (b0 := 1634) (b1 := 1635) (c0 := 1168)
    (c1 := 1168) (c2 := 1168) (c3 := 1168) rfl (by kernel_rfl)
    (T := T2516) (ip := 0) (by decide) rfl
    (A := .keyBlockT 0) (B := .correction 0 1) (C := none) (by kernel_rfl) IH

/-- The operands of a multiply-accumulate instance of ordinal 129 (instruction 2517: mma). -/
theorem mops_129 (F : Followed L mem0 X) (R : ComputeRef P L X) (E : LoopExit P L X)
    {w0 w N : ℕ} (W : Warp L w0) (hN : N % 182 = 129) {xs : ℕ → Inputs}
    (IH : Val (L := L) xs w X w0 N) : MmaClaim X w0 N :=
  mma_claim F R E W hN (jj := 74) rfl rfl (cert_code% 2517) rfl rfl rfl
    (a0 := 1687) (a1 := 1688) (a2 := 1689) (a3 := 1690) (b0 := 1652) (b1 := 1653) (c0 := 1168)
    (c1 := 1168) (c2 := 1168) (c3 := 1168) rfl (by kernel_rfl)
    (T := T2517) (ip := 0) (by decide) rfl
    (A := .keyBlockT 0) (B := .correction 1 0) (C := none) (by kernel_rfl) IH

/-- The operands of a multiply-accumulate instance of ordinal 130 (instruction 2518: mma). -/
theorem mops_130 (F : Followed L mem0 X) (R : ComputeRef P L X) (E : LoopExit P L X)
    {w0 w N : ℕ} (W : Warp L w0) (hN : N % 182 = 130) {xs : ℕ → Inputs}
    (IH : Val (L := L) xs w X w0 N) : MmaClaim X w0 N :=
  mma_claim F R E W hN (jj := 75) rfl rfl (cert_code% 2518) rfl rfl rfl
    (a0 := 1687) (a1 := 1688) (a2 := 1689) (a3 := 1690) (b0 := 1658) (b1 := 1659) (c0 := 1168)
    (c1 := 1168) (c2 := 1168) (c3 := 1168) rfl (by kernel_rfl)
    (T := T2518) (ip := 0) (by decide) rfl
    (A := .keyBlockT 0) (B := .correction 1 1) (C := none) (by kernel_rfl) IH

/-- The operands of a multiply-accumulate instance of ordinal 131 (instruction 2520: ldmatrix). -/
theorem mops_131 (F : Followed L mem0 X) (R : ComputeRef P L X) (E : LoopExit P L X)
    {w0 w N : ℕ} (W : Warp L w0) (hN : N % 182 = 131) {xs : ℕ → Inputs}
    (IH : Val (L := L) xs w X w0 N) : MmaClaim X w0 N :=
  move_claim F R E W hN (pt := .mx 37) rfl (T := T2520) (ip := 1) (by decide) rfl
    (fun k d e hσ he hok =>
      mx_event F (j := 37) (cert_code% 2520) rfl rfl rfl rfl rfl hσ he hok)
    IH

/-- The operands of a multiply-accumulate instance of ordinal 132 (instruction 2543: stmatrix). -/
theorem mops_132 (F : Followed L mem0 X) (R : ComputeRef P L X) (E : LoopExit P L X)
    {w0 w N : ℕ} (W : Warp L w0) (hN : N % 182 = 132) {xs : ℕ → Inputs}
    (IH : Val (L := L) xs w X w0 N) : MmaClaim X w0 N :=
  move_claim F R E W hN (pt := .st 2) rfl (T := T2543) (ip := 2) (by decide) rfl
    (fun k d e hσ he hok =>
      st_event F (j := 2) rfl (cert_code% 2543) rfl (tr := true) rfl rfl
        (r0 := 1704) (r1 := 1705) (r2 := 1706) (r3 := 1707) rfl (by kernel_rfl)
        (s := .state 0 0) (by kernel_rfl) hσ he hok)
    IH

/-- The operands of a multiply-accumulate instance of ordinal 133 (instruction 2564: stmatrix). -/
theorem mops_133 (F : Followed L mem0 X) (R : ComputeRef P L X) (E : LoopExit P L X)
    {w0 w N : ℕ} (W : Warp L w0) (hN : N % 182 = 133) {xs : ℕ → Inputs}
    (IH : Val (L := L) xs w X w0 N) : MmaClaim X w0 N :=
  move_claim F R E W hN (pt := .st 3) rfl (T := T2564) (ip := 1) (by decide) rfl
    (fun k d e hσ he hok =>
      st_event F (j := 3) rfl (cert_code% 2564) rfl (tr := true) rfl rfl
        (r0 := 1708) (r1 := 1709) (r2 := 1710) (r3 := 1711) rfl (by kernel_rfl)
        (s := .state 1 0) (by kernel_rfl) hσ he hok)
    IH

/-- The operands of a multiply-accumulate instance of ordinal 134 (instruction 2565: mma). -/
theorem mops_134 (F : Followed L mem0 X) (R : ComputeRef P L X) (E : LoopExit P L X)
    {w0 w N : ℕ} (W : Warp L w0) (hN : N % 182 = 134) {xs : ℕ → Inputs}
    (IH : Val (L := L) xs w X w0 N) : MmaClaim X w0 N :=
  mma_claim F R E W hN (jj := 76) rfl rfl (cert_code% 2565) rfl rfl rfl
    (a0 := 1716) (a1 := 1717) (a2 := 1718) (a3 := 1719) (b0 := 1628) (b1 := 1629) (c0 := 1168)
    (c1 := 1168) (c2 := 1168) (c3 := 1168) rfl (by kernel_rfl)
    (T := T2565) (ip := 1) (by decide) rfl
    (A := .keyBlockT 1) (B := .correction 0 0) (C := none) (by kernel_rfl) IH

/-- The operands of a multiply-accumulate instance of ordinal 135 (instruction 2566: mma). -/
theorem mops_135 (F : Followed L mem0 X) (R : ComputeRef P L X) (E : LoopExit P L X)
    {w0 w N : ℕ} (W : Warp L w0) (hN : N % 182 = 135) {xs : ℕ → Inputs}
    (IH : Val (L := L) xs w X w0 N) : MmaClaim X w0 N :=
  mma_claim F R E W hN (jj := 77) rfl rfl (cert_code% 2566) rfl rfl rfl
    (a0 := 1716) (a1 := 1717) (a2 := 1718) (a3 := 1719) (b0 := 1634) (b1 := 1635) (c0 := 1168)
    (c1 := 1168) (c2 := 1168) (c3 := 1168) rfl (by kernel_rfl)
    (T := T2566) (ip := 0) (by decide) rfl
    (A := .keyBlockT 1) (B := .correction 0 1) (C := none) (by kernel_rfl) IH

/-- The operands of a multiply-accumulate instance of ordinal 136 (instruction 2567: mma). -/
theorem mops_136 (F : Followed L mem0 X) (R : ComputeRef P L X) (E : LoopExit P L X)
    {w0 w N : ℕ} (W : Warp L w0) (hN : N % 182 = 136) {xs : ℕ → Inputs}
    (IH : Val (L := L) xs w X w0 N) : MmaClaim X w0 N :=
  mma_claim F R E W hN (jj := 78) rfl rfl (cert_code% 2567) rfl rfl rfl
    (a0 := 1716) (a1 := 1717) (a2 := 1718) (a3 := 1719) (b0 := 1652) (b1 := 1653) (c0 := 1168)
    (c1 := 1168) (c2 := 1168) (c3 := 1168) rfl (by kernel_rfl)
    (T := T2567) (ip := 0) (by decide) rfl
    (A := .keyBlockT 1) (B := .correction 1 0) (C := none) (by kernel_rfl) IH

/-- The operands of a multiply-accumulate instance of ordinal 137 (instruction 2568: mma). -/
theorem mops_137 (F : Followed L mem0 X) (R : ComputeRef P L X) (E : LoopExit P L X)
    {w0 w N : ℕ} (W : Warp L w0) (hN : N % 182 = 137) {xs : ℕ → Inputs}
    (IH : Val (L := L) xs w X w0 N) : MmaClaim X w0 N :=
  mma_claim F R E W hN (jj := 79) rfl rfl (cert_code% 2568) rfl rfl rfl
    (a0 := 1716) (a1 := 1717) (a2 := 1718) (a3 := 1719) (b0 := 1658) (b1 := 1659) (c0 := 1168)
    (c1 := 1168) (c2 := 1168) (c3 := 1168) rfl (by kernel_rfl)
    (T := T2568) (ip := 0) (by decide) rfl
    (A := .keyBlockT 1) (B := .correction 1 1) (C := none) (by kernel_rfl) IH

/-- The operands of a multiply-accumulate instance of ordinal 138 (instruction 2570: ldmatrix). -/
theorem mops_138 (F : Followed L mem0 X) (R : ComputeRef P L X) (E : LoopExit P L X)
    {w0 w N : ℕ} (W : Warp L w0) (hN : N % 182 = 138) {xs : ℕ → Inputs}
    (IH : Val (L := L) xs w X w0 N) : MmaClaim X w0 N :=
  move_claim F R E W hN (pt := .mx 38) rfl (T := T2570) (ip := 1) (by decide) rfl
    (fun k d e hσ he hok =>
      mx_event F (j := 38) (cert_code% 2570) rfl rfl rfl rfl rfl hσ he hok)
    IH

/-- The operands of a multiply-accumulate instance of ordinal 139 (instruction 2593: stmatrix). -/
theorem mops_139 (F : Followed L mem0 X) (R : ComputeRef P L X) (E : LoopExit P L X)
    {w0 w N : ℕ} (W : Warp L w0) (hN : N % 182 = 139) {xs : ℕ → Inputs}
    (IH : Val (L := L) xs w X w0 N) : MmaClaim X w0 N :=
  move_claim F R E W hN (pt := .st 4) rfl (T := T2593) (ip := 2) (by decide) rfl
    (fun k d e hσ he hok =>
      st_event F (j := 4) rfl (cert_code% 2593) rfl (tr := true) rfl rfl
        (r0 := 1733) (r1 := 1734) (r2 := 1735) (r3 := 1736) rfl (by kernel_rfl)
        (s := .state 0 1) (by kernel_rfl) hσ he hok)
    IH

/-- The operands of a multiply-accumulate instance of ordinal 140 (instruction 2614: stmatrix). -/
theorem mops_140 (F : Followed L mem0 X) (R : ComputeRef P L X) (E : LoopExit P L X)
    {w0 w N : ℕ} (W : Warp L w0) (hN : N % 182 = 140) {xs : ℕ → Inputs}
    (IH : Val (L := L) xs w X w0 N) : MmaClaim X w0 N :=
  move_claim F R E W hN (pt := .st 5) rfl (T := T2614) (ip := 1) (by decide) rfl
    (fun k d e hσ he hok =>
      st_event F (j := 5) rfl (cert_code% 2614) rfl (tr := true) rfl rfl
        (r0 := 1738) (r1 := 1739) (r2 := 1740) (r3 := 1741) rfl (by kernel_rfl)
        (s := .state 1 1) (by kernel_rfl) hσ he hok)
    IH

/-- The operands of a multiply-accumulate instance of ordinal 141 (instruction 2615: mma). -/
theorem mops_141 (F : Followed L mem0 X) (R : ComputeRef P L X) (E : LoopExit P L X)
    {w0 w N : ℕ} (W : Warp L w0) (hN : N % 182 = 141) {xs : ℕ → Inputs}
    (IH : Val (L := L) xs w X w0 N) : MmaClaim X w0 N :=
  mma_claim F R E W hN (jj := 80) rfl rfl (cert_code% 2615) rfl rfl rfl
    (a0 := 1746) (a1 := 1747) (a2 := 1748) (a3 := 1749) (b0 := 1628) (b1 := 1629) (c0 := 1168)
    (c1 := 1168) (c2 := 1168) (c3 := 1168) rfl (by kernel_rfl)
    (T := T2615) (ip := 1) (by decide) rfl
    (A := .keyBlockT 2) (B := .correction 0 0) (C := none) (by kernel_rfl) IH

/-- The operands of a multiply-accumulate instance of ordinal 142 (instruction 2616: mma). -/
theorem mops_142 (F : Followed L mem0 X) (R : ComputeRef P L X) (E : LoopExit P L X)
    {w0 w N : ℕ} (W : Warp L w0) (hN : N % 182 = 142) {xs : ℕ → Inputs}
    (IH : Val (L := L) xs w X w0 N) : MmaClaim X w0 N :=
  mma_claim F R E W hN (jj := 81) rfl rfl (cert_code% 2616) rfl rfl rfl
    (a0 := 1746) (a1 := 1747) (a2 := 1748) (a3 := 1749) (b0 := 1634) (b1 := 1635) (c0 := 1168)
    (c1 := 1168) (c2 := 1168) (c3 := 1168) rfl (by kernel_rfl)
    (T := T2616) (ip := 0) (by decide) rfl
    (A := .keyBlockT 2) (B := .correction 0 1) (C := none) (by kernel_rfl) IH

/-- The operands of a multiply-accumulate instance of ordinal 143 (instruction 2617: mma). -/
theorem mops_143 (F : Followed L mem0 X) (R : ComputeRef P L X) (E : LoopExit P L X)
    {w0 w N : ℕ} (W : Warp L w0) (hN : N % 182 = 143) {xs : ℕ → Inputs}
    (IH : Val (L := L) xs w X w0 N) : MmaClaim X w0 N :=
  mma_claim F R E W hN (jj := 82) rfl rfl (cert_code% 2617) rfl rfl rfl
    (a0 := 1746) (a1 := 1747) (a2 := 1748) (a3 := 1749) (b0 := 1652) (b1 := 1653) (c0 := 1168)
    (c1 := 1168) (c2 := 1168) (c3 := 1168) rfl (by kernel_rfl)
    (T := T2617) (ip := 0) (by decide) rfl
    (A := .keyBlockT 2) (B := .correction 1 0) (C := none) (by kernel_rfl) IH

/-- The operands of a multiply-accumulate instance of ordinal 144 (instruction 2618: mma). -/
theorem mops_144 (F : Followed L mem0 X) (R : ComputeRef P L X) (E : LoopExit P L X)
    {w0 w N : ℕ} (W : Warp L w0) (hN : N % 182 = 144) {xs : ℕ → Inputs}
    (IH : Val (L := L) xs w X w0 N) : MmaClaim X w0 N :=
  mma_claim F R E W hN (jj := 83) rfl rfl (cert_code% 2618) rfl rfl rfl
    (a0 := 1746) (a1 := 1747) (a2 := 1748) (a3 := 1749) (b0 := 1658) (b1 := 1659) (c0 := 1168)
    (c1 := 1168) (c2 := 1168) (c3 := 1168) rfl (by kernel_rfl)
    (T := T2618) (ip := 0) (by decide) rfl
    (A := .keyBlockT 2) (B := .correction 1 1) (C := none) (by kernel_rfl) IH

/-- The operands of a multiply-accumulate instance of ordinal 145 (instruction 2620: ldmatrix). -/
theorem mops_145 (F : Followed L mem0 X) (R : ComputeRef P L X) (E : LoopExit P L X)
    {w0 w N : ℕ} (W : Warp L w0) (hN : N % 182 = 145) {xs : ℕ → Inputs}
    (IH : Val (L := L) xs w X w0 N) : MmaClaim X w0 N :=
  move_claim F R E W hN (pt := .mx 39) rfl (T := T2620) (ip := 1) (by decide) rfl
    (fun k d e hσ he hok =>
      mx_event F (j := 39) (cert_code% 2620) rfl rfl rfl rfl rfl hσ he hok)
    IH

/-- The operands of a multiply-accumulate instance of ordinal 146 (instruction 2643: stmatrix). -/
theorem mops_146 (F : Followed L mem0 X) (R : ComputeRef P L X) (E : LoopExit P L X)
    {w0 w N : ℕ} (W : Warp L w0) (hN : N % 182 = 146) {xs : ℕ → Inputs}
    (IH : Val (L := L) xs w X w0 N) : MmaClaim X w0 N :=
  move_claim F R E W hN (pt := .st 6) rfl (T := T2643) (ip := 2) (by decide) rfl
    (fun k d e hσ he hok =>
      st_event F (j := 6) rfl (cert_code% 2643) rfl (tr := true) rfl rfl
        (r0 := 1763) (r1 := 1764) (r2 := 1765) (r3 := 1766) rfl (by kernel_rfl)
        (s := .state 0 2) (by kernel_rfl) hσ he hok)
    IH

/-- The operands of a multiply-accumulate instance of ordinal 147 (instruction 2664: stmatrix). -/
theorem mops_147 (F : Followed L mem0 X) (R : ComputeRef P L X) (E : LoopExit P L X)
    {w0 w N : ℕ} (W : Warp L w0) (hN : N % 182 = 147) {xs : ℕ → Inputs}
    (IH : Val (L := L) xs w X w0 N) : MmaClaim X w0 N :=
  move_claim F R E W hN (pt := .st 7) rfl (T := T2664) (ip := 1) (by decide) rfl
    (fun k d e hσ he hok =>
      st_event F (j := 7) rfl (cert_code% 2664) rfl (tr := true) rfl rfl
        (r0 := 1768) (r1 := 1769) (r2 := 1770) (r3 := 1771) rfl (by kernel_rfl)
        (s := .state 1 2) (by kernel_rfl) hσ he hok)
    IH

/-- The operands of a multiply-accumulate instance of ordinal 148 (instruction 2665: mma). -/
theorem mops_148 (F : Followed L mem0 X) (R : ComputeRef P L X) (E : LoopExit P L X)
    {w0 w N : ℕ} (W : Warp L w0) (hN : N % 182 = 148) {xs : ℕ → Inputs}
    (IH : Val (L := L) xs w X w0 N) : MmaClaim X w0 N :=
  mma_claim F R E W hN (jj := 84) rfl rfl (cert_code% 2665) rfl rfl rfl
    (a0 := 1776) (a1 := 1777) (a2 := 1778) (a3 := 1779) (b0 := 1628) (b1 := 1629) (c0 := 1168)
    (c1 := 1168) (c2 := 1168) (c3 := 1168) rfl (by kernel_rfl)
    (T := T2665) (ip := 1) (by decide) rfl
    (A := .keyBlockT 3) (B := .correction 0 0) (C := none) (by kernel_rfl) IH

/-- The operands of a multiply-accumulate instance of ordinal 149 (instruction 2666: mma). -/
theorem mops_149 (F : Followed L mem0 X) (R : ComputeRef P L X) (E : LoopExit P L X)
    {w0 w N : ℕ} (W : Warp L w0) (hN : N % 182 = 149) {xs : ℕ → Inputs}
    (IH : Val (L := L) xs w X w0 N) : MmaClaim X w0 N :=
  mma_claim F R E W hN (jj := 85) rfl rfl (cert_code% 2666) rfl rfl rfl
    (a0 := 1776) (a1 := 1777) (a2 := 1778) (a3 := 1779) (b0 := 1634) (b1 := 1635) (c0 := 1168)
    (c1 := 1168) (c2 := 1168) (c3 := 1168) rfl (by kernel_rfl)
    (T := T2666) (ip := 0) (by decide) rfl
    (A := .keyBlockT 3) (B := .correction 0 1) (C := none) (by kernel_rfl) IH

/-- The operands of a multiply-accumulate instance of ordinal 150 (instruction 2667: mma). -/
theorem mops_150 (F : Followed L mem0 X) (R : ComputeRef P L X) (E : LoopExit P L X)
    {w0 w N : ℕ} (W : Warp L w0) (hN : N % 182 = 150) {xs : ℕ → Inputs}
    (IH : Val (L := L) xs w X w0 N) : MmaClaim X w0 N :=
  mma_claim F R E W hN (jj := 86) rfl rfl (cert_code% 2667) rfl rfl rfl
    (a0 := 1776) (a1 := 1777) (a2 := 1778) (a3 := 1779) (b0 := 1652) (b1 := 1653) (c0 := 1168)
    (c1 := 1168) (c2 := 1168) (c3 := 1168) rfl (by kernel_rfl)
    (T := T2667) (ip := 0) (by decide) rfl
    (A := .keyBlockT 3) (B := .correction 1 0) (C := none) (by kernel_rfl) IH

/-- The operands of a multiply-accumulate instance of ordinal 151 (instruction 2668: mma). -/
theorem mops_151 (F : Followed L mem0 X) (R : ComputeRef P L X) (E : LoopExit P L X)
    {w0 w N : ℕ} (W : Warp L w0) (hN : N % 182 = 151) {xs : ℕ → Inputs}
    (IH : Val (L := L) xs w X w0 N) : MmaClaim X w0 N :=
  mma_claim F R E W hN (jj := 87) rfl rfl (cert_code% 2668) rfl rfl rfl
    (a0 := 1776) (a1 := 1777) (a2 := 1778) (a3 := 1779) (b0 := 1658) (b1 := 1659) (c0 := 1168)
    (c1 := 1168) (c2 := 1168) (c3 := 1168) rfl (by kernel_rfl)
    (T := T2668) (ip := 0) (by decide) rfl
    (A := .keyBlockT 3) (B := .correction 1 1) (C := none) (by kernel_rfl) IH

/-- The operands of a multiply-accumulate instance of ordinal 152 (instruction 2670: ldmatrix). -/
theorem mops_152 (F : Followed L mem0 X) (R : ComputeRef P L X) (E : LoopExit P L X)
    {w0 w N : ℕ} (W : Warp L w0) (hN : N % 182 = 152) {xs : ℕ → Inputs}
    (IH : Val (L := L) xs w X w0 N) : MmaClaim X w0 N :=
  move_claim F R E W hN (pt := .mx 40) rfl (T := T2670) (ip := 1) (by decide) rfl
    (fun k d e hσ he hok =>
      mx_event F (j := 40) (cert_code% 2670) rfl rfl rfl rfl rfl hσ he hok)
    IH

/-- The operands of a multiply-accumulate instance of ordinal 153 (instruction 2693: stmatrix). -/
theorem mops_153 (F : Followed L mem0 X) (R : ComputeRef P L X) (E : LoopExit P L X)
    {w0 w N : ℕ} (W : Warp L w0) (hN : N % 182 = 153) {xs : ℕ → Inputs}
    (IH : Val (L := L) xs w X w0 N) : MmaClaim X w0 N :=
  move_claim F R E W hN (pt := .st 8) rfl (T := T2693) (ip := 2) (by decide) rfl
    (fun k d e hσ he hok =>
      st_event F (j := 8) rfl (cert_code% 2693) rfl (tr := true) rfl rfl
        (r0 := 1793) (r1 := 1794) (r2 := 1795) (r3 := 1796) rfl (by kernel_rfl)
        (s := .state 0 3) (by kernel_rfl) hσ he hok)
    IH

/-- The operands of a multiply-accumulate instance of ordinal 154 (instruction 2714: stmatrix). -/
theorem mops_154 (F : Followed L mem0 X) (R : ComputeRef P L X) (E : LoopExit P L X)
    {w0 w N : ℕ} (W : Warp L w0) (hN : N % 182 = 154) {xs : ℕ → Inputs}
    (IH : Val (L := L) xs w X w0 N) : MmaClaim X w0 N :=
  move_claim F R E W hN (pt := .st 9) rfl (T := T2714) (ip := 1) (by decide) rfl
    (fun k d e hσ he hok =>
      st_event F (j := 9) rfl (cert_code% 2714) rfl (tr := true) rfl rfl
        (r0 := 1798) (r1 := 1799) (r2 := 1800) (r3 := 1801) rfl (by kernel_rfl)
        (s := .state 1 3) (by kernel_rfl) hσ he hok)
    IH

/-- The operands of a multiply-accumulate instance of ordinal 155 (instruction 2715: mma). -/
theorem mops_155 (F : Followed L mem0 X) (R : ComputeRef P L X) (E : LoopExit P L X)
    {w0 w N : ℕ} (W : Warp L w0) (hN : N % 182 = 155) {xs : ℕ → Inputs}
    (IH : Val (L := L) xs w X w0 N) : MmaClaim X w0 N :=
  mma_claim F R E W hN (jj := 88) rfl rfl (cert_code% 2715) rfl rfl rfl
    (a0 := 1806) (a1 := 1807) (a2 := 1808) (a3 := 1809) (b0 := 1628) (b1 := 1629) (c0 := 1168)
    (c1 := 1168) (c2 := 1168) (c3 := 1168) rfl (by kernel_rfl)
    (T := T2715) (ip := 1) (by decide) rfl
    (A := .keyBlockT 4) (B := .correction 0 0) (C := none) (by kernel_rfl) IH

/-- The operands of a multiply-accumulate instance of ordinal 156 (instruction 2716: mma). -/
theorem mops_156 (F : Followed L mem0 X) (R : ComputeRef P L X) (E : LoopExit P L X)
    {w0 w N : ℕ} (W : Warp L w0) (hN : N % 182 = 156) {xs : ℕ → Inputs}
    (IH : Val (L := L) xs w X w0 N) : MmaClaim X w0 N :=
  mma_claim F R E W hN (jj := 89) rfl rfl (cert_code% 2716) rfl rfl rfl
    (a0 := 1806) (a1 := 1807) (a2 := 1808) (a3 := 1809) (b0 := 1634) (b1 := 1635) (c0 := 1168)
    (c1 := 1168) (c2 := 1168) (c3 := 1168) rfl (by kernel_rfl)
    (T := T2716) (ip := 0) (by decide) rfl
    (A := .keyBlockT 4) (B := .correction 0 1) (C := none) (by kernel_rfl) IH

/-- The operands of a multiply-accumulate instance of ordinal 157 (instruction 2717: mma). -/
theorem mops_157 (F : Followed L mem0 X) (R : ComputeRef P L X) (E : LoopExit P L X)
    {w0 w N : ℕ} (W : Warp L w0) (hN : N % 182 = 157) {xs : ℕ → Inputs}
    (IH : Val (L := L) xs w X w0 N) : MmaClaim X w0 N :=
  mma_claim F R E W hN (jj := 90) rfl rfl (cert_code% 2717) rfl rfl rfl
    (a0 := 1806) (a1 := 1807) (a2 := 1808) (a3 := 1809) (b0 := 1652) (b1 := 1653) (c0 := 1168)
    (c1 := 1168) (c2 := 1168) (c3 := 1168) rfl (by kernel_rfl)
    (T := T2717) (ip := 0) (by decide) rfl
    (A := .keyBlockT 4) (B := .correction 1 0) (C := none) (by kernel_rfl) IH

/-- The operands of a multiply-accumulate instance of ordinal 158 (instruction 2718: mma). -/
theorem mops_158 (F : Followed L mem0 X) (R : ComputeRef P L X) (E : LoopExit P L X)
    {w0 w N : ℕ} (W : Warp L w0) (hN : N % 182 = 158) {xs : ℕ → Inputs}
    (IH : Val (L := L) xs w X w0 N) : MmaClaim X w0 N :=
  mma_claim F R E W hN (jj := 91) rfl rfl (cert_code% 2718) rfl rfl rfl
    (a0 := 1806) (a1 := 1807) (a2 := 1808) (a3 := 1809) (b0 := 1658) (b1 := 1659) (c0 := 1168)
    (c1 := 1168) (c2 := 1168) (c3 := 1168) rfl (by kernel_rfl)
    (T := T2718) (ip := 0) (by decide) rfl
    (A := .keyBlockT 4) (B := .correction 1 1) (C := none) (by kernel_rfl) IH

/-- The operands of a multiply-accumulate instance of ordinal 159 (instruction 2720: ldmatrix). -/
theorem mops_159 (F : Followed L mem0 X) (R : ComputeRef P L X) (E : LoopExit P L X)
    {w0 w N : ℕ} (W : Warp L w0) (hN : N % 182 = 159) {xs : ℕ → Inputs}
    (IH : Val (L := L) xs w X w0 N) : MmaClaim X w0 N :=
  move_claim F R E W hN (pt := .mx 41) rfl (T := T2720) (ip := 1) (by decide) rfl
    (fun k d e hσ he hok =>
      mx_event F (j := 41) (cert_code% 2720) rfl rfl rfl rfl rfl hσ he hok)
    IH

/-- The operands of a multiply-accumulate instance of ordinal 160 (instruction 2743: stmatrix). -/
theorem mops_160 (F : Followed L mem0 X) (R : ComputeRef P L X) (E : LoopExit P L X)
    {w0 w N : ℕ} (W : Warp L w0) (hN : N % 182 = 160) {xs : ℕ → Inputs}
    (IH : Val (L := L) xs w X w0 N) : MmaClaim X w0 N :=
  move_claim F R E W hN (pt := .st 10) rfl (T := T2743) (ip := 2) (by decide) rfl
    (fun k d e hσ he hok =>
      st_event F (j := 10) rfl (cert_code% 2743) rfl (tr := true) rfl rfl
        (r0 := 1823) (r1 := 1824) (r2 := 1825) (r3 := 1826) rfl (by kernel_rfl)
        (s := .state 0 4) (by kernel_rfl) hσ he hok)
    IH

/-- The operands of a multiply-accumulate instance of ordinal 161 (instruction 2764: stmatrix). -/
theorem mops_161 (F : Followed L mem0 X) (R : ComputeRef P L X) (E : LoopExit P L X)
    {w0 w N : ℕ} (W : Warp L w0) (hN : N % 182 = 161) {xs : ℕ → Inputs}
    (IH : Val (L := L) xs w X w0 N) : MmaClaim X w0 N :=
  move_claim F R E W hN (pt := .st 11) rfl (T := T2764) (ip := 1) (by decide) rfl
    (fun k d e hσ he hok =>
      st_event F (j := 11) rfl (cert_code% 2764) rfl (tr := true) rfl rfl
        (r0 := 1828) (r1 := 1829) (r2 := 1830) (r3 := 1831) rfl (by kernel_rfl)
        (s := .state 1 4) (by kernel_rfl) hσ he hok)
    IH

/-- The operands of a multiply-accumulate instance of ordinal 162 (instruction 2765: mma). -/
theorem mops_162 (F : Followed L mem0 X) (R : ComputeRef P L X) (E : LoopExit P L X)
    {w0 w N : ℕ} (W : Warp L w0) (hN : N % 182 = 162) {xs : ℕ → Inputs}
    (IH : Val (L := L) xs w X w0 N) : MmaClaim X w0 N :=
  mma_claim F R E W hN (jj := 92) rfl rfl (cert_code% 2765) rfl rfl rfl
    (a0 := 1836) (a1 := 1837) (a2 := 1838) (a3 := 1839) (b0 := 1628) (b1 := 1629) (c0 := 1168)
    (c1 := 1168) (c2 := 1168) (c3 := 1168) rfl (by kernel_rfl)
    (T := T2765) (ip := 1) (by decide) rfl
    (A := .keyBlockT 5) (B := .correction 0 0) (C := none) (by kernel_rfl) IH

/-- The operands of a multiply-accumulate instance of ordinal 163 (instruction 2766: mma). -/
theorem mops_163 (F : Followed L mem0 X) (R : ComputeRef P L X) (E : LoopExit P L X)
    {w0 w N : ℕ} (W : Warp L w0) (hN : N % 182 = 163) {xs : ℕ → Inputs}
    (IH : Val (L := L) xs w X w0 N) : MmaClaim X w0 N :=
  mma_claim F R E W hN (jj := 93) rfl rfl (cert_code% 2766) rfl rfl rfl
    (a0 := 1836) (a1 := 1837) (a2 := 1838) (a3 := 1839) (b0 := 1634) (b1 := 1635) (c0 := 1168)
    (c1 := 1168) (c2 := 1168) (c3 := 1168) rfl (by kernel_rfl)
    (T := T2766) (ip := 0) (by decide) rfl
    (A := .keyBlockT 5) (B := .correction 0 1) (C := none) (by kernel_rfl) IH

/-- The operands of a multiply-accumulate instance of ordinal 164 (instruction 2767: mma). -/
theorem mops_164 (F : Followed L mem0 X) (R : ComputeRef P L X) (E : LoopExit P L X)
    {w0 w N : ℕ} (W : Warp L w0) (hN : N % 182 = 164) {xs : ℕ → Inputs}
    (IH : Val (L := L) xs w X w0 N) : MmaClaim X w0 N :=
  mma_claim F R E W hN (jj := 94) rfl rfl (cert_code% 2767) rfl rfl rfl
    (a0 := 1836) (a1 := 1837) (a2 := 1838) (a3 := 1839) (b0 := 1652) (b1 := 1653) (c0 := 1168)
    (c1 := 1168) (c2 := 1168) (c3 := 1168) rfl (by kernel_rfl)
    (T := T2767) (ip := 0) (by decide) rfl
    (A := .keyBlockT 5) (B := .correction 1 0) (C := none) (by kernel_rfl) IH

/-- The operands of a multiply-accumulate instance of ordinal 165 (instruction 2768: mma). -/
theorem mops_165 (F : Followed L mem0 X) (R : ComputeRef P L X) (E : LoopExit P L X)
    {w0 w N : ℕ} (W : Warp L w0) (hN : N % 182 = 165) {xs : ℕ → Inputs}
    (IH : Val (L := L) xs w X w0 N) : MmaClaim X w0 N :=
  mma_claim F R E W hN (jj := 95) rfl rfl (cert_code% 2768) rfl rfl rfl
    (a0 := 1836) (a1 := 1837) (a2 := 1838) (a3 := 1839) (b0 := 1658) (b1 := 1659) (c0 := 1168)
    (c1 := 1168) (c2 := 1168) (c3 := 1168) rfl (by kernel_rfl)
    (T := T2768) (ip := 0) (by decide) rfl
    (A := .keyBlockT 5) (B := .correction 1 1) (C := none) (by kernel_rfl) IH

/-- The operands of a multiply-accumulate instance of ordinal 166 (instruction 2770: ldmatrix). -/
theorem mops_166 (F : Followed L mem0 X) (R : ComputeRef P L X) (E : LoopExit P L X)
    {w0 w N : ℕ} (W : Warp L w0) (hN : N % 182 = 166) {xs : ℕ → Inputs}
    (IH : Val (L := L) xs w X w0 N) : MmaClaim X w0 N :=
  move_claim F R E W hN (pt := .mx 42) rfl (T := T2770) (ip := 1) (by decide) rfl
    (fun k d e hσ he hok =>
      mx_event F (j := 42) (cert_code% 2770) rfl rfl rfl rfl rfl hσ he hok)
    IH

/-- The operands of a multiply-accumulate instance of ordinal 167 (instruction 2793: stmatrix). -/
theorem mops_167 (F : Followed L mem0 X) (R : ComputeRef P L X) (E : LoopExit P L X)
    {w0 w N : ℕ} (W : Warp L w0) (hN : N % 182 = 167) {xs : ℕ → Inputs}
    (IH : Val (L := L) xs w X w0 N) : MmaClaim X w0 N :=
  move_claim F R E W hN (pt := .st 12) rfl (T := T2793) (ip := 2) (by decide) rfl
    (fun k d e hσ he hok =>
      st_event F (j := 12) rfl (cert_code% 2793) rfl (tr := true) rfl rfl
        (r0 := 1853) (r1 := 1854) (r2 := 1855) (r3 := 1856) rfl (by kernel_rfl)
        (s := .state 0 5) (by kernel_rfl) hσ he hok)
    IH

/-- The operands of a multiply-accumulate instance of ordinal 168 (instruction 2814: stmatrix). -/
theorem mops_168 (F : Followed L mem0 X) (R : ComputeRef P L X) (E : LoopExit P L X)
    {w0 w N : ℕ} (W : Warp L w0) (hN : N % 182 = 168) {xs : ℕ → Inputs}
    (IH : Val (L := L) xs w X w0 N) : MmaClaim X w0 N :=
  move_claim F R E W hN (pt := .st 13) rfl (T := T2814) (ip := 1) (by decide) rfl
    (fun k d e hσ he hok =>
      st_event F (j := 13) rfl (cert_code% 2814) rfl (tr := true) rfl rfl
        (r0 := 1858) (r1 := 1859) (r2 := 1860) (r3 := 1861) rfl (by kernel_rfl)
        (s := .state 1 5) (by kernel_rfl) hσ he hok)
    IH

/-- The operands of a multiply-accumulate instance of ordinal 169 (instruction 2815: mma). -/
theorem mops_169 (F : Followed L mem0 X) (R : ComputeRef P L X) (E : LoopExit P L X)
    {w0 w N : ℕ} (W : Warp L w0) (hN : N % 182 = 169) {xs : ℕ → Inputs}
    (IH : Val (L := L) xs w X w0 N) : MmaClaim X w0 N :=
  mma_claim F R E W hN (jj := 96) rfl rfl (cert_code% 2815) rfl rfl rfl
    (a0 := 1866) (a1 := 1867) (a2 := 1868) (a3 := 1869) (b0 := 1628) (b1 := 1629) (c0 := 1168)
    (c1 := 1168) (c2 := 1168) (c3 := 1168) rfl (by kernel_rfl)
    (T := T2815) (ip := 1) (by decide) rfl
    (A := .keyBlockT 6) (B := .correction 0 0) (C := none) (by kernel_rfl) IH

/-- The operands of a multiply-accumulate instance of ordinal 170 (instruction 2816: mma). -/
theorem mops_170 (F : Followed L mem0 X) (R : ComputeRef P L X) (E : LoopExit P L X)
    {w0 w N : ℕ} (W : Warp L w0) (hN : N % 182 = 170) {xs : ℕ → Inputs}
    (IH : Val (L := L) xs w X w0 N) : MmaClaim X w0 N :=
  mma_claim F R E W hN (jj := 97) rfl rfl (cert_code% 2816) rfl rfl rfl
    (a0 := 1866) (a1 := 1867) (a2 := 1868) (a3 := 1869) (b0 := 1634) (b1 := 1635) (c0 := 1168)
    (c1 := 1168) (c2 := 1168) (c3 := 1168) rfl (by kernel_rfl)
    (T := T2816) (ip := 0) (by decide) rfl
    (A := .keyBlockT 6) (B := .correction 0 1) (C := none) (by kernel_rfl) IH

/-- The operands of a multiply-accumulate instance of ordinal 171 (instruction 2817: mma). -/
theorem mops_171 (F : Followed L mem0 X) (R : ComputeRef P L X) (E : LoopExit P L X)
    {w0 w N : ℕ} (W : Warp L w0) (hN : N % 182 = 171) {xs : ℕ → Inputs}
    (IH : Val (L := L) xs w X w0 N) : MmaClaim X w0 N :=
  mma_claim F R E W hN (jj := 98) rfl rfl (cert_code% 2817) rfl rfl rfl
    (a0 := 1866) (a1 := 1867) (a2 := 1868) (a3 := 1869) (b0 := 1652) (b1 := 1653) (c0 := 1168)
    (c1 := 1168) (c2 := 1168) (c3 := 1168) rfl (by kernel_rfl)
    (T := T2817) (ip := 0) (by decide) rfl
    (A := .keyBlockT 6) (B := .correction 1 0) (C := none) (by kernel_rfl) IH

/-- The operands of a multiply-accumulate instance of ordinal 172 (instruction 2818: mma). -/
theorem mops_172 (F : Followed L mem0 X) (R : ComputeRef P L X) (E : LoopExit P L X)
    {w0 w N : ℕ} (W : Warp L w0) (hN : N % 182 = 172) {xs : ℕ → Inputs}
    (IH : Val (L := L) xs w X w0 N) : MmaClaim X w0 N :=
  mma_claim F R E W hN (jj := 99) rfl rfl (cert_code% 2818) rfl rfl rfl
    (a0 := 1866) (a1 := 1867) (a2 := 1868) (a3 := 1869) (b0 := 1658) (b1 := 1659) (c0 := 1168)
    (c1 := 1168) (c2 := 1168) (c3 := 1168) rfl (by kernel_rfl)
    (T := T2818) (ip := 0) (by decide) rfl
    (A := .keyBlockT 6) (B := .correction 1 1) (C := none) (by kernel_rfl) IH

/-- The operands of a multiply-accumulate instance of ordinal 173 (instruction 2820: ldmatrix). -/
theorem mops_173 (F : Followed L mem0 X) (R : ComputeRef P L X) (E : LoopExit P L X)
    {w0 w N : ℕ} (W : Warp L w0) (hN : N % 182 = 173) {xs : ℕ → Inputs}
    (IH : Val (L := L) xs w X w0 N) : MmaClaim X w0 N :=
  move_claim F R E W hN (pt := .mx 43) rfl (T := T2820) (ip := 1) (by decide) rfl
    (fun k d e hσ he hok =>
      mx_event F (j := 43) (cert_code% 2820) rfl rfl rfl rfl rfl hσ he hok)
    IH

/-- The operands of a multiply-accumulate instance of ordinal 174 (instruction 2843: stmatrix). -/
theorem mops_174 (F : Followed L mem0 X) (R : ComputeRef P L X) (E : LoopExit P L X)
    {w0 w N : ℕ} (W : Warp L w0) (hN : N % 182 = 174) {xs : ℕ → Inputs}
    (IH : Val (L := L) xs w X w0 N) : MmaClaim X w0 N :=
  move_claim F R E W hN (pt := .st 14) rfl (T := T2843) (ip := 2) (by decide) rfl
    (fun k d e hσ he hok =>
      st_event F (j := 14) rfl (cert_code% 2843) rfl (tr := true) rfl rfl
        (r0 := 1883) (r1 := 1884) (r2 := 1885) (r3 := 1886) rfl (by kernel_rfl)
        (s := .state 0 6) (by kernel_rfl) hσ he hok)
    IH

/-- The operands of a multiply-accumulate instance of ordinal 175 (instruction 2864: stmatrix). -/
theorem mops_175 (F : Followed L mem0 X) (R : ComputeRef P L X) (E : LoopExit P L X)
    {w0 w N : ℕ} (W : Warp L w0) (hN : N % 182 = 175) {xs : ℕ → Inputs}
    (IH : Val (L := L) xs w X w0 N) : MmaClaim X w0 N :=
  move_claim F R E W hN (pt := .st 15) rfl (T := T2864) (ip := 1) (by decide) rfl
    (fun k d e hσ he hok =>
      st_event F (j := 15) rfl (cert_code% 2864) rfl (tr := true) rfl rfl
        (r0 := 1888) (r1 := 1889) (r2 := 1890) (r3 := 1891) rfl (by kernel_rfl)
        (s := .state 1 6) (by kernel_rfl) hσ he hok)
    IH

/-- The operands of a multiply-accumulate instance of ordinal 176 (instruction 2865: mma). -/
theorem mops_176 (F : Followed L mem0 X) (R : ComputeRef P L X) (E : LoopExit P L X)
    {w0 w N : ℕ} (W : Warp L w0) (hN : N % 182 = 176) {xs : ℕ → Inputs}
    (IH : Val (L := L) xs w X w0 N) : MmaClaim X w0 N :=
  mma_claim F R E W hN (jj := 100) rfl rfl (cert_code% 2865) rfl rfl rfl
    (a0 := 1896) (a1 := 1897) (a2 := 1898) (a3 := 1899) (b0 := 1628) (b1 := 1629) (c0 := 1168)
    (c1 := 1168) (c2 := 1168) (c3 := 1168) rfl (by kernel_rfl)
    (T := T2865) (ip := 1) (by decide) rfl
    (A := .keyBlockT 7) (B := .correction 0 0) (C := none) (by kernel_rfl) IH

/-- The operands of a multiply-accumulate instance of ordinal 177 (instruction 2866: mma). -/
theorem mops_177 (F : Followed L mem0 X) (R : ComputeRef P L X) (E : LoopExit P L X)
    {w0 w N : ℕ} (W : Warp L w0) (hN : N % 182 = 177) {xs : ℕ → Inputs}
    (IH : Val (L := L) xs w X w0 N) : MmaClaim X w0 N :=
  mma_claim F R E W hN (jj := 101) rfl rfl (cert_code% 2866) rfl rfl rfl
    (a0 := 1896) (a1 := 1897) (a2 := 1898) (a3 := 1899) (b0 := 1634) (b1 := 1635) (c0 := 1168)
    (c1 := 1168) (c2 := 1168) (c3 := 1168) rfl (by kernel_rfl)
    (T := T2866) (ip := 0) (by decide) rfl
    (A := .keyBlockT 7) (B := .correction 0 1) (C := none) (by kernel_rfl) IH

/-- The operands of a multiply-accumulate instance of ordinal 178 (instruction 2867: mma). -/
theorem mops_178 (F : Followed L mem0 X) (R : ComputeRef P L X) (E : LoopExit P L X)
    {w0 w N : ℕ} (W : Warp L w0) (hN : N % 182 = 178) {xs : ℕ → Inputs}
    (IH : Val (L := L) xs w X w0 N) : MmaClaim X w0 N :=
  mma_claim F R E W hN (jj := 102) rfl rfl (cert_code% 2867) rfl rfl rfl
    (a0 := 1896) (a1 := 1897) (a2 := 1898) (a3 := 1899) (b0 := 1652) (b1 := 1653) (c0 := 1168)
    (c1 := 1168) (c2 := 1168) (c3 := 1168) rfl (by kernel_rfl)
    (T := T2867) (ip := 0) (by decide) rfl
    (A := .keyBlockT 7) (B := .correction 1 0) (C := none) (by kernel_rfl) IH

/-- The operands of a multiply-accumulate instance of ordinal 179 (instruction 2868: mma). -/
theorem mops_179 (F : Followed L mem0 X) (R : ComputeRef P L X) (E : LoopExit P L X)
    {w0 w N : ℕ} (W : Warp L w0) (hN : N % 182 = 179) {xs : ℕ → Inputs}
    (IH : Val (L := L) xs w X w0 N) : MmaClaim X w0 N :=
  mma_claim F R E W hN (jj := 103) rfl rfl (cert_code% 2868) rfl rfl rfl
    (a0 := 1896) (a1 := 1897) (a2 := 1898) (a3 := 1899) (b0 := 1658) (b1 := 1659) (c0 := 1168)
    (c1 := 1168) (c2 := 1168) (c3 := 1168) rfl (by kernel_rfl)
    (T := T2868) (ip := 0) (by decide) rfl
    (A := .keyBlockT 7) (B := .correction 1 1) (C := none) (by kernel_rfl) IH

/-- The operands of a multiply-accumulate instance of ordinal 180 (instruction 2889: stmatrix). -/
theorem mops_180 (F : Followed L mem0 X) (R : ComputeRef P L X) (E : LoopExit P L X)
    {w0 w N : ℕ} (W : Warp L w0) (hN : N % 182 = 180) {xs : ℕ → Inputs}
    (IH : Val (L := L) xs w X w0 N) : MmaClaim X w0 N :=
  move_claim F R E W hN (pt := .st 16) rfl (T := T2889) (ip := 0) (by decide) rfl
    (fun k d e hσ he hok =>
      st_event F (j := 16) rfl (cert_code% 2889) rfl (tr := true) rfl rfl
        (r0 := 1912) (r1 := 1913) (r2 := 1914) (r3 := 1915) rfl (by kernel_rfl)
        (s := .state 0 7) (by kernel_rfl) hσ he hok)
    IH

/-- The operands of a multiply-accumulate instance of ordinal 181 (instruction 2910: stmatrix). -/
theorem mops_181 (F : Followed L mem0 X) (R : ComputeRef P L X) (E : LoopExit P L X)
    {w0 w N : ℕ} (W : Warp L w0) (hN : N % 182 = 181) {xs : ℕ → Inputs}
    (IH : Val (L := L) xs w X w0 N) : MmaClaim X w0 N :=
  move_claim F R E W hN (pt := .st 17) rfl (T := T2910) (ip := 1) (by decide) rfl
    (fun k d e hσ he hok =>
      st_event F (j := 17) rfl (cert_code% 2910) rfl (tr := true) rfl rfl
        (r0 := 1917) (r1 := 1918) (r2 := 1919) (r3 := 1920) rfl (by kernel_rfl)
        (s := .state 1 7) (by kernel_rfl) hσ he hok)
    IH

/-- **The matrix step** at every ordinal. -/
theorem mstep (F : Followed L mem0 X) (R : ComputeRef P L X) (E : LoopExit P L X)
    {w0 w N : ℕ} (W : Warp L w0) (hw : w < 4) {xs : ℕ → Inputs}
    (hch : ∀ l < 32, Chain xs (tileCount P L (w0 + l))) (IH : Val (L := L) xs w X w0 N)
    {l k : ℕ} (hl : l < 32) (hk : X.MatrixK (w0 + l, k) N) :
    (∃ d', stateAt (code L) X (w0 + l) (k + 1) = some (some d')) ∧
      ValAt (L := L) xs w X w0 l (k + 1) := by
  have hn : N % 182 < 182 := Nat.mod_lt _ (by decide)
  generalize hN : N % 182 = n at hn
  interval_cases n
  · exact mstep_0 F R E W hw hN hch IH hl hk
  · exact mstep_1 F R E W hw hN hch IH hl hk
  · exact mstep_2 F R E W hw hN hch IH hl hk
  · exact mstep_3 F R E W hw hN hch IH hl hk
  · exact mstep_4 F R E W hw hN hch IH hl hk
  · exact mstep_5 F R E W hw hN hch IH hl hk
  · exact mstep_6 F R E W hw hN hch IH hl hk
  · exact mstep_7 F R E W hw hN hch IH hl hk
  · exact mstep_8 F R E W hw hN hch IH hl hk
  · exact mstep_9 F R E W hw hN hch IH hl hk
  · exact mstep_10 F R E W hw hN hch IH hl hk
  · exact mstep_11 F R E W hw hN hch IH hl hk
  · exact mstep_12 F R E W hw hN hch IH hl hk
  · exact mstep_13 F R E W hw hN hch IH hl hk
  · exact mstep_14 F R E W hw hN hch IH hl hk
  · exact mstep_15 F R E W hw hN hch IH hl hk
  · exact mstep_16 F R E W hw hN hch IH hl hk
  · exact mstep_17 F R E W hw hN hch IH hl hk
  · exact mstep_18 F R E W hw hN hch IH hl hk
  · exact mstep_19 F R E W hw hN hch IH hl hk
  · exact mstep_20 F R E W hw hN hch IH hl hk
  · exact mstep_21 F R E W hw hN hch IH hl hk
  · exact mstep_22 F R E W hw hN hch IH hl hk
  · exact mstep_23 F R E W hw hN hch IH hl hk
  · exact mstep_24 F R E W hw hN hch IH hl hk
  · exact mstep_25 F R E W hw hN hch IH hl hk
  · exact mstep_26 F R E W hw hN hch IH hl hk
  · exact mstep_27 F R E W hw hN hch IH hl hk
  · exact mstep_28 F R E W hw hN hch IH hl hk
  · exact mstep_29 F R E W hw hN hch IH hl hk
  · exact mstep_30 F R E W hw hN hch IH hl hk
  · exact mstep_31 F R E W hw hN hch IH hl hk
  · exact mstep_32 F R E W hw hN hch IH hl hk
  · exact mstep_33 F R E W hw hN hch IH hl hk
  · exact mstep_34 F R E W hw hN hch IH hl hk
  · exact mstep_35 F R E W hw hN hch IH hl hk
  · exact mstep_36 F R E W hw hN hch IH hl hk
  · exact mstep_37 F R E W hw hN hch IH hl hk
  · exact mstep_38 F R E W hw hN hch IH hl hk
  · exact mstep_39 F R E W hw hN hch IH hl hk
  · exact mstep_40 F R E W hw hN hch IH hl hk
  · exact mstep_41 F R E W hw hN hch IH hl hk
  · exact mstep_42 F R E W hw hN hch IH hl hk
  · exact mstep_43 F R E W hw hN hch IH hl hk
  · exact mstep_44 F R E W hw hN hch IH hl hk
  · exact mstep_45 F R E W hw hN hch IH hl hk
  · exact mstep_46 F R E W hw hN hch IH hl hk
  · exact mstep_47 F R E W hw hN hch IH hl hk
  · exact mstep_48 F R E W hw hN hch IH hl hk
  · exact mstep_49 F R E W hw hN hch IH hl hk
  · exact mstep_50 F R E W hw hN hch IH hl hk
  · exact mstep_51 F R E W hw hN hch IH hl hk
  · exact mstep_52 F R E W hw hN hch IH hl hk
  · exact mstep_53 F R E W hw hN hch IH hl hk
  · exact mstep_54 F R E W hw hN hch IH hl hk
  · exact mstep_55 F R E W hw hN hch IH hl hk
  · exact mstep_56 F R E W hw hN hch IH hl hk
  · exact mstep_57 F R E W hw hN hch IH hl hk
  · exact mstep_58 F R E W hw hN hch IH hl hk
  · exact mstep_59 F R E W hw hN hch IH hl hk
  · exact mstep_60 F R E W hw hN hch IH hl hk
  · exact mstep_61 F R E W hw hN hch IH hl hk
  · exact mstep_62 F R E W hw hN hch IH hl hk
  · exact mstep_63 F R E W hw hN hch IH hl hk
  · exact mstep_64 F R E W hw hN hch IH hl hk
  · exact mstep_65 F R E W hw hN hch IH hl hk
  · exact mstep_66 F R E W hw hN hch IH hl hk
  · exact mstep_67 F R E W hw hN hch IH hl hk
  · exact mstep_68 F R E W hw hN hch IH hl hk
  · exact mstep_69 F R E W hw hN hch IH hl hk
  · exact mstep_70 F R E W hw hN hch IH hl hk
  · exact mstep_71 F R E W hw hN hch IH hl hk
  · exact mstep_72 F R E W hw hN hch IH hl hk
  · exact mstep_73 F R E W hw hN hch IH hl hk
  · exact mstep_74 F R E W hw hN hch IH hl hk
  · exact mstep_75 F R E W hw hN hch IH hl hk
  · exact mstep_76 F R E W hw hN hch IH hl hk
  · exact mstep_77 F R E W hw hN hch IH hl hk
  · exact mstep_78 F R E W hw hN hch IH hl hk
  · exact mstep_79 F R E W hw hN hch IH hl hk
  · exact mstep_80 F R E W hw hN hch IH hl hk
  · exact mstep_81 F R E W hw hN hch IH hl hk
  · exact mstep_82 F R E W hw hN hch IH hl hk
  · exact mstep_83 F R E W hw hN hch IH hl hk
  · exact mstep_84 F R E W hw hN hch IH hl hk
  · exact mstep_85 F R E W hw hN hch IH hl hk
  · exact mstep_86 F R E W hw hN hch IH hl hk
  · exact mstep_87 F R E W hw hN hch IH hl hk
  · exact mstep_88 F R E W hw hN hch IH hl hk
  · exact mstep_89 F R E W hw hN hch IH hl hk
  · exact mstep_90 F R E W hw hN hch IH hl hk
  · exact mstep_91 F R E W hw hN hch IH hl hk
  · exact mstep_92 F R E W hw hN hch IH hl hk
  · exact mstep_93 F R E W hw hN hch IH hl hk
  · exact mstep_94 F R E W hw hN hch IH hl hk
  · exact mstep_95 F R E W hw hN hch IH hl hk
  · exact mstep_96 F R E W hw hN hch IH hl hk
  · exact mstep_97 F R E W hw hN hch IH hl hk
  · exact mstep_98 F R E W hw hN hch IH hl hk
  · exact mstep_99 F R E W hw hN hch IH hl hk
  · exact mstep_100 F R E W hw hN hch IH hl hk
  · exact mstep_101 F R E W hw hN hch IH hl hk
  · exact mstep_102 F R E W hw hN hch IH hl hk
  · exact mstep_103 F R E W hw hN hch IH hl hk
  · exact mstep_104 F R E W hw hN hch IH hl hk
  · exact mstep_105 F R E W hw hN hch IH hl hk
  · exact mstep_106 F R E W hw hN hch IH hl hk
  · exact mstep_107 F R E W hw hN hch IH hl hk
  · exact mstep_108 F R E W hw hN hch IH hl hk
  · exact mstep_109 F R E W hw hN hch IH hl hk
  · exact mstep_110 F R E W hw hN hch IH hl hk
  · exact mstep_111 F R E W hw hN hch IH hl hk
  · exact mstep_112 F R E W hw hN hch IH hl hk
  · exact mstep_113 F R E W hw hN hch IH hl hk
  · exact mstep_114 F R E W hw hN hch IH hl hk
  · exact mstep_115 F R E W hw hN hch IH hl hk
  · exact mstep_116 F R E W hw hN hch IH hl hk
  · exact mstep_117 F R E W hw hN hch IH hl hk
  · exact mstep_118 F R E W hw hN hch IH hl hk
  · exact mstep_119 F R E W hw hN hch IH hl hk
  · exact mstep_120 F R E W hw hN hch IH hl hk
  · exact mstep_121 F R E W hw hN hch IH hl hk
  · exact mstep_122 F R E W hw hN hch IH hl hk
  · exact mstep_123 F R E W hw hN hch IH hl hk
  · exact mstep_124 F R E W hw hN hch IH hl hk
  · exact mstep_125 F R E W hw hN hch IH hl hk
  · exact mstep_126 F R E W hw hN hch IH hl hk
  · exact mstep_127 F R E W hw hN hch IH hl hk
  · exact mstep_128 F R E W hw hN hch IH hl hk
  · exact mstep_129 F R E W hw hN hch IH hl hk
  · exact mstep_130 F R E W hw hN hch IH hl hk
  · exact mstep_131 F R E W hw hN hch IH hl hk
  · exact mstep_132 F R E W hw hN hch IH hl hk
  · exact mstep_133 F R E W hw hN hch IH hl hk
  · exact mstep_134 F R E W hw hN hch IH hl hk
  · exact mstep_135 F R E W hw hN hch IH hl hk
  · exact mstep_136 F R E W hw hN hch IH hl hk
  · exact mstep_137 F R E W hw hN hch IH hl hk
  · exact mstep_138 F R E W hw hN hch IH hl hk
  · exact mstep_139 F R E W hw hN hch IH hl hk
  · exact mstep_140 F R E W hw hN hch IH hl hk
  · exact mstep_141 F R E W hw hN hch IH hl hk
  · exact mstep_142 F R E W hw hN hch IH hl hk
  · exact mstep_143 F R E W hw hN hch IH hl hk
  · exact mstep_144 F R E W hw hN hch IH hl hk
  · exact mstep_145 F R E W hw hN hch IH hl hk
  · exact mstep_146 F R E W hw hN hch IH hl hk
  · exact mstep_147 F R E W hw hN hch IH hl hk
  · exact mstep_148 F R E W hw hN hch IH hl hk
  · exact mstep_149 F R E W hw hN hch IH hl hk
  · exact mstep_150 F R E W hw hN hch IH hl hk
  · exact mstep_151 F R E W hw hN hch IH hl hk
  · exact mstep_152 F R E W hw hN hch IH hl hk
  · exact mstep_153 F R E W hw hN hch IH hl hk
  · exact mstep_154 F R E W hw hN hch IH hl hk
  · exact mstep_155 F R E W hw hN hch IH hl hk
  · exact mstep_156 F R E W hw hN hch IH hl hk
  · exact mstep_157 F R E W hw hN hch IH hl hk
  · exact mstep_158 F R E W hw hN hch IH hl hk
  · exact mstep_159 F R E W hw hN hch IH hl hk
  · exact mstep_160 F R E W hw hN hch IH hl hk
  · exact mstep_161 F R E W hw hN hch IH hl hk
  · exact mstep_162 F R E W hw hN hch IH hl hk
  · exact mstep_163 F R E W hw hN hch IH hl hk
  · exact mstep_164 F R E W hw hN hch IH hl hk
  · exact mstep_165 F R E W hw hN hch IH hl hk
  · exact mstep_166 F R E W hw hN hch IH hl hk
  · exact mstep_167 F R E W hw hN hch IH hl hk
  · exact mstep_168 F R E W hw hN hch IH hl hk
  · exact mstep_169 F R E W hw hN hch IH hl hk
  · exact mstep_170 F R E W hw hN hch IH hl hk
  · exact mstep_171 F R E W hw hN hch IH hl hk
  · exact mstep_172 F R E W hw hN hch IH hl hk
  · exact mstep_173 F R E W hw hN hch IH hl hk
  · exact mstep_174 F R E W hw hN hch IH hl hk
  · exact mstep_175 F R E W hw hN hch IH hl hk
  · exact mstep_176 F R E W hw hN hch IH hl hk
  · exact mstep_177 F R E W hw hN hch IH hl hk
  · exact mstep_178 F R E W hw hN hch IH hl hk
  · exact mstep_179 F R E W hw hN hch IH hl hk
  · exact mstep_180 F R E W hw hN hch IH hl hk
  · exact mstep_181 F R E W hw hN hch IH hl hk

/-- **What holds at the points** of every count. -/
theorem lpts (F : Followed L mem0 X) (R : ComputeRef P L X) {w0 w : ℕ} (W : Warp L w0)
    {xs : ℕ → Inputs} (hsc : ScalarsRead (L := L) xs X w0) {l k N : ℕ} (hl : l < 32)
    {n : ℕ} (hn : n < 182) :
    AllOf (PtLocal (L := L) xs w X w0 l k N n) (pointsAt n) := by
  interval_cases n
  · exact lpts_0 F R W hsc hl
  · exact lpts_1 F R W hsc hl
  · exact lpts_2 F R W hsc hl
  · exact lpts_3 F R W hsc hl
  · exact lpts_4 F R W hsc hl
  · exact lpts_5 F R W hsc hl
  · exact lpts_6 F R W hsc hl
  · exact lpts_7 F R W hsc hl
  · exact lpts_8 F R W hsc hl
  · exact lpts_9 F R W hsc hl
  · exact lpts_10 F R W hsc hl
  · exact lpts_11 F R W hsc hl
  · exact lpts_12 F R W hsc hl
  · exact lpts_13 F R W hsc hl
  · exact lpts_14 F R W hsc hl
  · exact lpts_15 F R W hsc hl
  · exact lpts_16 F R W hsc hl
  · exact lpts_17 F R W hsc hl
  · exact lpts_18 F R W hsc hl
  · exact lpts_19 F R W hsc hl
  · exact lpts_20 F R W hsc hl
  · exact lpts_21 F R W hsc hl
  · exact lpts_22 F R W hsc hl
  · exact lpts_23 F R W hsc hl
  · exact lpts_24 F R W hsc hl
  · exact lpts_25 F R W hsc hl
  · exact lpts_26 F R W hsc hl
  · exact lpts_27 F R W hsc hl
  · exact lpts_28 F R W hsc hl
  · exact lpts_29 F R W hsc hl
  · exact lpts_30 F R W hsc hl
  · exact lpts_31 F R W hsc hl
  · exact lpts_32 F R W hsc hl
  · exact lpts_33 F R W hsc hl
  · exact lpts_34 F R W hsc hl
  · exact lpts_35 F R W hsc hl
  · exact lpts_36 F R W hsc hl
  · exact lpts_37 F R W hsc hl
  · exact lpts_38 F R W hsc hl
  · exact lpts_39 F R W hsc hl
  · exact lpts_40 F R W hsc hl
  · exact lpts_41 F R W hsc hl
  · exact lpts_42 F R W hsc hl
  · exact lpts_43 F R W hsc hl
  · exact lpts_44 F R W hsc hl
  · exact lpts_45 F R W hsc hl
  · exact lpts_46 F R W hsc hl
  · exact lpts_47 F R W hsc hl
  · exact lpts_48 F R W hsc hl
  · exact lpts_49 F R W hsc hl
  · exact lpts_50 F R W hsc hl
  · exact lpts_51 F R W hsc hl
  · exact lpts_52 F R W hsc hl
  · exact lpts_53 F R W hsc hl
  · exact lpts_54 F R W hsc hl
  · exact lpts_55 F R W hsc hl
  · exact lpts_56 F R W hsc hl
  · exact lpts_57 F R W hsc hl
  · exact lpts_58 F R W hsc hl
  · exact lpts_59 F R W hsc hl
  · exact lpts_60 F R W hsc hl
  · exact lpts_61 F R W hsc hl
  · exact lpts_62 F R W hsc hl
  · exact lpts_63 F R W hsc hl
  · exact lpts_64 F R W hsc hl
  · exact lpts_65 F R W hsc hl
  · exact lpts_66 F R W hsc hl
  · exact lpts_67 F R W hsc hl
  · exact lpts_68 F R W hsc hl
  · exact lpts_69 F R W hsc hl
  · exact lpts_70 F R W hsc hl
  · exact lpts_71 F R W hsc hl
  · exact lpts_72 F R W hsc hl
  · exact lpts_73 F R W hsc hl
  · exact lpts_74 F R W hsc hl
  · exact lpts_75 F R W hsc hl
  · exact lpts_76 F R W hsc hl
  · exact lpts_77 F R W hsc hl
  · exact lpts_78 F R W hsc hl
  · exact lpts_79 F R W hsc hl
  · exact lpts_80 F R W hsc hl
  · exact lpts_81 F R W hsc hl
  · exact lpts_82 F R W hsc hl
  · exact lpts_83 F R W hsc hl
  · exact lpts_84 F R W hsc hl
  · exact lpts_85 F R W hsc hl
  · exact lpts_86 F R W hsc hl
  · exact lpts_87 F R W hsc hl
  · exact lpts_88 F R W hsc hl
  · exact lpts_89 F R W hsc hl
  · exact lpts_90 F R W hsc hl
  · exact lpts_91 F R W hsc hl
  · exact lpts_92 F R W hsc hl
  · exact lpts_93 F R W hsc hl
  · exact lpts_94 F R W hsc hl
  · exact lpts_95 F R W hsc hl
  · exact lpts_96 F R W hsc hl
  · exact lpts_97 F R W hsc hl
  · exact lpts_98 F R W hsc hl
  · exact lpts_99 F R W hsc hl
  · exact lpts_100 F R W hsc hl
  · exact lpts_101 F R W hsc hl
  · exact lpts_102 F R W hsc hl
  · exact lpts_103 F R W hsc hl
  · exact lpts_104 F R W hsc hl
  · exact lpts_105 F R W hsc hl
  · exact lpts_106 F R W hsc hl
  · exact lpts_107 F R W hsc hl
  · exact lpts_108 F R W hsc hl
  · exact lpts_109 F R W hsc hl
  · exact lpts_110 F R W hsc hl
  · exact lpts_111 F R W hsc hl
  · exact lpts_112 F R W hsc hl
  · exact lpts_113 F R W hsc hl
  · exact lpts_114 F R W hsc hl
  · exact lpts_115 F R W hsc hl
  · exact lpts_116 F R W hsc hl
  · exact lpts_117 F R W hsc hl
  · exact lpts_118 F R W hsc hl
  · exact lpts_119 F R W hsc hl
  · exact lpts_120 F R W hsc hl
  · exact lpts_121 F R W hsc hl
  · exact lpts_122 F R W hsc hl
  · exact lpts_123 F R W hsc hl
  · exact lpts_124 F R W hsc hl
  · exact lpts_125 F R W hsc hl
  · exact lpts_126 F R W hsc hl
  · exact lpts_127 F R W hsc hl
  · exact lpts_128 F R W hsc hl
  · exact lpts_129 F R W hsc hl
  · exact lpts_130 F R W hsc hl
  · exact lpts_131 F R W hsc hl
  · exact lpts_132 F R W hsc hl
  · exact lpts_133 F R W hsc hl
  · exact lpts_134 F R W hsc hl
  · exact lpts_135 F R W hsc hl
  · exact lpts_136 F R W hsc hl
  · exact lpts_137 F R W hsc hl
  · exact lpts_138 F R W hsc hl
  · exact lpts_139 F R W hsc hl
  · exact lpts_140 F R W hsc hl
  · exact lpts_141 F R W hsc hl
  · exact lpts_142 F R W hsc hl
  · exact lpts_143 F R W hsc hl
  · exact lpts_144 F R W hsc hl
  · exact lpts_145 F R W hsc hl
  · exact lpts_146 F R W hsc hl
  · exact lpts_147 F R W hsc hl
  · exact lpts_148 F R W hsc hl
  · exact lpts_149 F R W hsc hl
  · exact lpts_150 F R W hsc hl
  · exact lpts_151 F R W hsc hl
  · exact lpts_152 F R W hsc hl
  · exact lpts_153 F R W hsc hl
  · exact lpts_154 F R W hsc hl
  · exact lpts_155 F R W hsc hl
  · exact lpts_156 F R W hsc hl
  · exact lpts_157 F R W hsc hl
  · exact lpts_158 F R W hsc hl
  · exact lpts_159 F R W hsc hl
  · exact lpts_160 F R W hsc hl
  · exact lpts_161 F R W hsc hl
  · exact lpts_162 F R W hsc hl
  · exact lpts_163 F R W hsc hl
  · exact lpts_164 F R W hsc hl
  · exact lpts_165 F R W hsc hl
  · exact lpts_166 F R W hsc hl
  · exact lpts_167 F R W hsc hl
  · exact lpts_168 F R W hsc hl
  · exact lpts_169 F R W hsc hl
  · exact lpts_170 F R W hsc hl
  · exact lpts_171 F R W hsc hl
  · exact lpts_172 F R W hsc hl
  · exact lpts_173 F R W hsc hl
  · exact lpts_174 F R W hsc hl
  · exact lpts_175 F R W hsc hl
  · exact lpts_176 F R W hsc hl
  · exact lpts_177 F R W hsc hl
  · exact lpts_178 F R W hsc hl
  · exact lpts_179 F R W hsc hl
  · exact lpts_180 F R W hsc hl
  · exact lpts_181 F R W hsc hl

/-- **The machine after the matrix event of an `stmatrix`**: at the row write of the same store,
with the bytes it received (the transition of every store site). -/
theorem store_next (j : Fin 18) (g : ℕ) (d : D) (pc : ℕ) (op : MatrixOp)
    (own recv : List (Option Byte)) (hs : d.site = .matrixStore j) :
    Thread.next L g d ⟨pc, .matrix op own recv⟩ = stRecv d recv (.matrixStoreWr j) := by
  obtain ⟨s, dw, dp, dx⟩ := d
  cases hs
  fin_cases j
  · exact next_matrixStore_0 dw dp dx _
  · exact next_matrixStore_1 dw dp dx _
  · exact next_matrixStore_2 dw dp dx _
  · exact next_matrixStore_3 dw dp dx _
  · exact next_matrixStore_4 dw dp dx _
  · exact next_matrixStore_5 dw dp dx _
  · exact next_matrixStore_6 dw dp dx _
  · exact next_matrixStore_7 dw dp dx _
  · exact next_matrixStore_8 dw dp dx _
  · exact next_matrixStore_9 dw dp dx _
  · exact next_matrixStore_10 dw dp dx _
  · exact next_matrixStore_11 dw dp dx _
  · exact next_matrixStore_12 dw dp dx _
  · exact next_matrixStore_13 dw dp dx _
  · exact next_matrixStore_14 dw dp dx _
  · exact next_matrixStore_15 dw dp dx _
  · exact next_matrixStore_16 dw dp dx _
  · exact next_matrixStore_17 dw dp dx _

/-- **The operands of the multiply-accumulates** at every ordinal. -/
theorem mops (F : Followed L mem0 X) (R : ComputeRef P L X) (E : LoopExit P L X)
    {w0 w N : ℕ} (W : Warp L w0) {xs : ℕ → Inputs} (IH : Val (L := L) xs w X w0 N) :
    MmaClaim X w0 N := by
  have hn : N % 182 < 182 := Nat.mod_lt _ (by decide)
  generalize hN : N % 182 = n at hn
  interval_cases n
  · exact mops_0 F R E W hN IH
  · exact mops_1 F R E W hN IH
  · exact mops_2 F R E W hN IH
  · exact mops_3 F R E W hN IH
  · exact mops_4 F R E W hN IH
  · exact mops_5 F R E W hN IH
  · exact mops_6 F R E W hN IH
  · exact mops_7 F R E W hN IH
  · exact mops_8 F R E W hN IH
  · exact mops_9 F R E W hN IH
  · exact mops_10 F R E W hN IH
  · exact mops_11 F R E W hN IH
  · exact mops_12 F R E W hN IH
  · exact mops_13 F R E W hN IH
  · exact mops_14 F R E W hN IH
  · exact mops_15 F R E W hN IH
  · exact mops_16 F R E W hN IH
  · exact mops_17 F R E W hN IH
  · exact mops_18 F R E W hN IH
  · exact mops_19 F R E W hN IH
  · exact mops_20 F R E W hN IH
  · exact mops_21 F R E W hN IH
  · exact mops_22 F R E W hN IH
  · exact mops_23 F R E W hN IH
  · exact mops_24 F R E W hN IH
  · exact mops_25 F R E W hN IH
  · exact mops_26 F R E W hN IH
  · exact mops_27 F R E W hN IH
  · exact mops_28 F R E W hN IH
  · exact mops_29 F R E W hN IH
  · exact mops_30 F R E W hN IH
  · exact mops_31 F R E W hN IH
  · exact mops_32 F R E W hN IH
  · exact mops_33 F R E W hN IH
  · exact mops_34 F R E W hN IH
  · exact mops_35 F R E W hN IH
  · exact mops_36 F R E W hN IH
  · exact mops_37 F R E W hN IH
  · exact mops_38 F R E W hN IH
  · exact mops_39 F R E W hN IH
  · exact mops_40 F R E W hN IH
  · exact mops_41 F R E W hN IH
  · exact mops_42 F R E W hN IH
  · exact mops_43 F R E W hN IH
  · exact mops_44 F R E W hN IH
  · exact mops_45 F R E W hN IH
  · exact mops_46 F R E W hN IH
  · exact mops_47 F R E W hN IH
  · exact mops_48 F R E W hN IH
  · exact mops_49 F R E W hN IH
  · exact mops_50 F R E W hN IH
  · exact mops_51 F R E W hN IH
  · exact mops_52 F R E W hN IH
  · exact mops_53 F R E W hN IH
  · exact mops_54 F R E W hN IH
  · exact mops_55 F R E W hN IH
  · exact mops_56 F R E W hN IH
  · exact mops_57 F R E W hN IH
  · exact mops_58 F R E W hN IH
  · exact mops_59 F R E W hN IH
  · exact mops_60 F R E W hN IH
  · exact mops_61 F R E W hN IH
  · exact mops_62 F R E W hN IH
  · exact mops_63 F R E W hN IH
  · exact mops_64 F R E W hN IH
  · exact mops_65 F R E W hN IH
  · exact mops_66 F R E W hN IH
  · exact mops_67 F R E W hN IH
  · exact mops_68 F R E W hN IH
  · exact mops_69 F R E W hN IH
  · exact mops_70 F R E W hN IH
  · exact mops_71 F R E W hN IH
  · exact mops_72 F R E W hN IH
  · exact mops_73 F R E W hN IH
  · exact mops_74 F R E W hN IH
  · exact mops_75 F R E W hN IH
  · exact mops_76 F R E W hN IH
  · exact mops_77 F R E W hN IH
  · exact mops_78 F R E W hN IH
  · exact mops_79 F R E W hN IH
  · exact mops_80 F R E W hN IH
  · exact mops_81 F R E W hN IH
  · exact mops_82 F R E W hN IH
  · exact mops_83 F R E W hN IH
  · exact mops_84 F R E W hN IH
  · exact mops_85 F R E W hN IH
  · exact mops_86 F R E W hN IH
  · exact mops_87 F R E W hN IH
  · exact mops_88 F R E W hN IH
  · exact mops_89 F R E W hN IH
  · exact mops_90 F R E W hN IH
  · exact mops_91 F R E W hN IH
  · exact mops_92 F R E W hN IH
  · exact mops_93 F R E W hN IH
  · exact mops_94 F R E W hN IH
  · exact mops_95 F R E W hN IH
  · exact mops_96 F R E W hN IH
  · exact mops_97 F R E W hN IH
  · exact mops_98 F R E W hN IH
  · exact mops_99 F R E W hN IH
  · exact mops_100 F R E W hN IH
  · exact mops_101 F R E W hN IH
  · exact mops_102 F R E W hN IH
  · exact mops_103 F R E W hN IH
  · exact mops_104 F R E W hN IH
  · exact mops_105 F R E W hN IH
  · exact mops_106 F R E W hN IH
  · exact mops_107 F R E W hN IH
  · exact mops_108 F R E W hN IH
  · exact mops_109 F R E W hN IH
  · exact mops_110 F R E W hN IH
  · exact mops_111 F R E W hN IH
  · exact mops_112 F R E W hN IH
  · exact mops_113 F R E W hN IH
  · exact mops_114 F R E W hN IH
  · exact mops_115 F R E W hN IH
  · exact mops_116 F R E W hN IH
  · exact mops_117 F R E W hN IH
  · exact mops_118 F R E W hN IH
  · exact mops_119 F R E W hN IH
  · exact mops_120 F R E W hN IH
  · exact mops_121 F R E W hN IH
  · exact mops_122 F R E W hN IH
  · exact mops_123 F R E W hN IH
  · exact mops_124 F R E W hN IH
  · exact mops_125 F R E W hN IH
  · exact mops_126 F R E W hN IH
  · exact mops_127 F R E W hN IH
  · exact mops_128 F R E W hN IH
  · exact mops_129 F R E W hN IH
  · exact mops_130 F R E W hN IH
  · exact mops_131 F R E W hN IH
  · exact mops_132 F R E W hN IH
  · exact mops_133 F R E W hN IH
  · exact mops_134 F R E W hN IH
  · exact mops_135 F R E W hN IH
  · exact mops_136 F R E W hN IH
  · exact mops_137 F R E W hN IH
  · exact mops_138 F R E W hN IH
  · exact mops_139 F R E W hN IH
  · exact mops_140 F R E W hN IH
  · exact mops_141 F R E W hN IH
  · exact mops_142 F R E W hN IH
  · exact mops_143 F R E W hN IH
  · exact mops_144 F R E W hN IH
  · exact mops_145 F R E W hN IH
  · exact mops_146 F R E W hN IH
  · exact mops_147 F R E W hN IH
  · exact mops_148 F R E W hN IH
  · exact mops_149 F R E W hN IH
  · exact mops_150 F R E W hN IH
  · exact mops_151 F R E W hN IH
  · exact mops_152 F R E W hN IH
  · exact mops_153 F R E W hN IH
  · exact mops_154 F R E W hN IH
  · exact mops_155 F R E W hN IH
  · exact mops_156 F R E W hN IH
  · exact mops_157 F R E W hN IH
  · exact mops_158 F R E W hN IH
  · exact mops_159 F R E W hN IH
  · exact mops_160 F R E W hN IH
  · exact mops_161 F R E W hN IH
  · exact mops_162 F R E W hN IH
  · exact mops_163 F R E W hN IH
  · exact mops_164 F R E W hN IH
  · exact mops_165 F R E W hN IH
  · exact mops_166 F R E W hN IH
  · exact mops_167 F R E W hN IH
  · exact mops_168 F R E W hN IH
  · exact mops_169 F R E W hN IH
  · exact mops_170 F R E W hN IH
  · exact mops_171 F R E W hN IH
  · exact mops_172 F R E W hN IH
  · exact mops_173 F R E W hN IH
  · exact mops_174 F R E W hN IH
  · exact mops_175 F R E W hN IH
  · exact mops_176 F R E W hN IH
  · exact mops_177 F R E W hN IH
  · exact mops_178 F R E W hN IH
  · exact mops_179 F R E W hN IH
  · exact mops_180 F R E W hN IH
  · exact mops_181 F R E W hN IH

end PTX.Kernels.FlashKdaFwd.Proof.Values.Gen

end
