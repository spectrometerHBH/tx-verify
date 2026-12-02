-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.TmlFa4Fwd.Proof.Ref.SoftRoundsOps
import Kernels.TmlFa4Fwd.Proof.Cert.Shard6
public import Kernels.TmlFa4Fwd.Data.Shard6Code
import Kernels.TmlFa4Fwd.Proof.Cert.Regs
public import Kernels.TmlFa4Fwd.Assumptions.Transparency
public import Lemmas.V5.Cert.ShardLookup
public import Lemmas.V5.Step.OutRun
public import Lemmas.V5.Step.Combinators
public import Lemmas.V5.Core.Tmpl
public import Lemmas.V5.SiteStep.Sync
public import Lemmas.V5.SiteStep.Mem
public import Lemmas.Exec.Assumption.Facts
public import Lemmas.Exec.Execution.EventFrameSource
public import Lemmas.Hw.Register.RegisterFrame
import Tactics.KernelRfl
import Tactics.PccClose
import Mathlib.Tactic.FinCases
public import Kernels.TmlFa4Fwd.Proof.Ref.StrictEvent
public import Kernels.TmlFa4Fwd.Proof.Ref.CorrStrictBase

public section

namespace PTX.Kernels.TmlFa4Fwd.Proof.CorrStrict
open PTX PTX.Assumption PTX.V5 PTX.V5.Cert PTX.V5.Step PTX.Kernels.TmlFa4Fwd.Proof.Cert
open PTX.Kernels.TmlFa4Fwd.Proof.SoftOps
noncomputable section

theorem landS8231_0 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    {u : TState} (hpc : u.pc = 8232) (hf : u.fault = none)
    (ht : EnvTyped (inQ 8231 (atdF 1 0 ++ startEnv)) u) : LandQ L g u :=
  LandQ.seg hp (lo := 8232) (n := 25)
    (envOut := [(1631, .bits 32), (1630, .bits 32), (1612, .bits 32), (1632, .bits 32),
      (1629, .bits 32), prd 685, (1616, .bits 32), (1613, .bits 32), (5967, .bits 32),
      (1635, .bits 32), (9605, .bits 64), (1634, .bits 32), (1618, .bits 32), (7278, .bits 32)])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    hpc hf ht fun _ p0 f0 e0 _ =>
    LandQ.stop (pc := 8257) (by decide +kernel) (by decide +kernel) p0 f0 e0

theorem landS8231_1 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    {u : TState} (hpc : u.pc = 8232) (hf : u.fault = none)
    (ht : EnvTyped (inQ 8231 (atdB 1 0 ++ startEnv)) u) : LandQ L g u :=
  LandQ.seg hp (lo := 8232) (n := 25)
    (envOut := [(1631, .bits 32), (1630, .bits 32), (1612, .bits 32), (1632, .bits 32),
      (1629, .bits 32), prd 685, (1616, .bits 32), (1613, .bits 32), (5967, .bits 32),
      (1635, .bits 32), (9605, .bits 64), (1634, .bits 32), (1618, .bits 32), (7278, .bits 32)])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    hpc hf ht fun _ p0 f0 e0 _ =>
    LandQ.stop (pc := 8257) (by decide +kernel) (by decide +kernel) p0 f0 e0

theorem landS8257 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (_hp : Pre p L m)
    {u : TState} (hpc : u.pc = 8258) (hf : u.fault = none)
    (ht : EnvTyped (inQ 8257 (startEnv)) u) : LandQ L g u :=
  LandQ.stop (pc := 8258) (by decide +kernel) (by decide +kernel) hpc hf ht

theorem landS8258_0 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    {u : TState} (hpc : u.pc = 8259) (hf : u.fault = none)
    (ht : EnvTyped (inQ 8258 (atdF 1 1 ++ startEnv)) u) : LandQ L g u :=
  LandQ.seg hp (lo := 8259) (n := 24)
    (envOut := [(1631, .bits 32), (1630, .bits 32), (1612, .bits 32), (1632, .bits 32),
      (1629, .bits 32), prd 685, (1616, .bits 32), (1613, .bits 32), (5967, .bits 32),
      (1635, .bits 32), (9605, .bits 64), (1634, .bits 32), (1618, .bits 32), (7278, .bits 32)])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    hpc hf ht fun _ p0 f0 e0 _ =>
    LandQ.stop (pc := 8283) (by decide +kernel) (by decide +kernel) p0 f0 e0

theorem landS8258_1 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    {u : TState} (hpc : u.pc = 8259) (hf : u.fault = none)
    (ht : EnvTyped (inQ 8258 (atdB 1 1 ++ startEnv)) u) : LandQ L g u :=
  LandQ.seg hp (lo := 8259) (n := 24)
    (envOut := [(1631, .bits 32), (1630, .bits 32), (1612, .bits 32), (1632, .bits 32),
      (1629, .bits 32), prd 685, (1616, .bits 32), (1613, .bits 32), (5967, .bits 32),
      (1635, .bits 32), (9605, .bits 64), (1634, .bits 32), (1618, .bits 32), (7278, .bits 32)])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    hpc hf ht fun _ p0 f0 e0 _ =>
    LandQ.stop (pc := 8283) (by decide +kernel) (by decide +kernel) p0 f0 e0

theorem landS8283 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (_hp : Pre p L m)
    {u : TState} (hpc : u.pc = 8284) (hf : u.fault = none)
    (ht : EnvTyped (inQ 8283 (startEnv)) u) : LandQ L g u :=
  LandQ.stop (pc := 8284) (by decide +kernel) (by decide +kernel) hpc hf ht

theorem landS8284_0 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    {u : TState} (hpc : u.pc = 8285) (hf : u.fault = none)
    (ht : EnvTyped (inQ 8284 (atdF 1 2 ++ startEnv)) u) : LandQ L g u :=
  LandQ.seg hp (lo := 8285) (n := 24)
    (envOut := [(1631, .bits 32), (1630, .bits 32), (1612, .bits 32), (1632, .bits 32),
      (1629, .bits 32), prd 685, (1616, .bits 32), (1613, .bits 32), (5967, .bits 32),
      (1635, .bits 32), (9605, .bits 64), (1634, .bits 32), (1618, .bits 32), (7278, .bits 32)])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    hpc hf ht fun _ p0 f0 e0 _ =>
    LandQ.stop (pc := 8309) (by decide +kernel) (by decide +kernel) p0 f0 e0

theorem landS8284_1 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    {u : TState} (hpc : u.pc = 8285) (hf : u.fault = none)
    (ht : EnvTyped (inQ 8284 (atdB 1 2 ++ startEnv)) u) : LandQ L g u :=
  LandQ.seg hp (lo := 8285) (n := 24)
    (envOut := [(1631, .bits 32), (1630, .bits 32), (1612, .bits 32), (1632, .bits 32),
      (1629, .bits 32), prd 685, (1616, .bits 32), (1613, .bits 32), (5967, .bits 32),
      (1635, .bits 32), (9605, .bits 64), (1634, .bits 32), (1618, .bits 32), (7278, .bits 32)])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    hpc hf ht fun _ p0 f0 e0 _ =>
    LandQ.stop (pc := 8309) (by decide +kernel) (by decide +kernel) p0 f0 e0

theorem landS8309 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (_hp : Pre p L m)
    {u : TState} (hpc : u.pc = 8310) (hf : u.fault = none)
    (ht : EnvTyped (inQ 8309 (startEnv)) u) : LandQ L g u :=
  LandQ.stop (pc := 8310) (by decide +kernel) (by decide +kernel) hpc hf ht

theorem landS8310_0 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    {u : TState} (hpc : u.pc = 8311) (hf : u.fault = none)
    (ht : EnvTyped (inQ 8310 (atdF 1 3 ++ startEnv)) u) : LandQ L g u :=
  LandQ.seg hp (lo := 8311) (n := 24)
    (envOut := [(1631, .bits 32), (1630, .bits 32), (1612, .bits 32), (1632, .bits 32),
      (1629, .bits 32), prd 685, (1618, .bits 32), (1616, .bits 32), (1613, .bits 32),
      (5967, .bits 32), (1635, .bits 32), (9605, .bits 64), (1634, .bits 32), (7278, .bits 32)])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    hpc hf ht fun _ p0 f0 e0 _ =>
    LandQ.stop (pc := 8335) (by decide +kernel) (by decide +kernel) p0 f0 e0

theorem landS8310_1 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    {u : TState} (hpc : u.pc = 8311) (hf : u.fault = none)
    (ht : EnvTyped (inQ 8310 (atdB 1 3 ++ startEnv)) u) : LandQ L g u :=
  LandQ.seg hp (lo := 8311) (n := 24)
    (envOut := [(1631, .bits 32), (1630, .bits 32), (1612, .bits 32), (1632, .bits 32),
      (1629, .bits 32), prd 685, (1618, .bits 32), (1616, .bits 32), (1613, .bits 32),
      (5967, .bits 32), (1635, .bits 32), (9605, .bits 64), (1634, .bits 32), (7278, .bits 32)])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    hpc hf ht fun _ p0 f0 e0 _ =>
    LandQ.stop (pc := 8335) (by decide +kernel) (by decide +kernel) p0 f0 e0

theorem landS8335 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (_hp : Pre p L m)
    {u : TState} (hpc : u.pc = 8336) (hf : u.fault = none)
    (ht : EnvTyped (inQ 8335 (startEnv)) u) : LandQ L g u :=
  LandQ.stop (pc := 8336) (by decide +kernel) (by decide +kernel) hpc hf ht

theorem landS8336_0 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    {u : TState} (hpc : u.pc = 8337) (hf : u.fault = none)
    (ht : EnvTyped (inQ 8336 (atdF 1 4 ++ startEnv)) u) : LandQ L g u :=
  LandQ.seg hp (lo := 8337) (n := 24)
    (envOut := [(1631, .bits 32), (1630, .bits 32), (1612, .bits 32), (1632, .bits 32),
      (1629, .bits 32), (1616, .bits 32), (1613, .bits 32), (5967, .bits 32), (1635, .bits 32),
      (9605, .bits 64), (1634, .bits 32), prd 685, (1618, .bits 32), (7278, .bits 32)])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    hpc hf ht fun _ p0 f0 e0 _ =>
    LandQ.stop (pc := 8361) (by decide +kernel) (by decide +kernel) p0 f0 e0

theorem landS8336_1 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    {u : TState} (hpc : u.pc = 8337) (hf : u.fault = none)
    (ht : EnvTyped (inQ 8336 (atdB 1 4 ++ startEnv)) u) : LandQ L g u :=
  LandQ.seg hp (lo := 8337) (n := 24)
    (envOut := [(1631, .bits 32), (1630, .bits 32), (1612, .bits 32), (1632, .bits 32),
      (1629, .bits 32), (1616, .bits 32), (1613, .bits 32), (5967, .bits 32), (1635, .bits 32),
      (9605, .bits 64), (1634, .bits 32), prd 685, (1618, .bits 32), (7278, .bits 32)])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    hpc hf ht fun _ p0 f0 e0 _ =>
    LandQ.stop (pc := 8361) (by decide +kernel) (by decide +kernel) p0 f0 e0

theorem landS8361 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (_hp : Pre p L m)
    {u : TState} (hpc : u.pc = 8362) (hf : u.fault = none)
    (ht : EnvTyped (inQ 8361 (startEnv)) u) : LandQ L g u :=
  LandQ.stop (pc := 8362) (by decide +kernel) (by decide +kernel) hpc hf ht

theorem landS8362_0 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    {u : TState} (hpc : u.pc = 8363) (hf : u.fault = none)
    (ht : EnvTyped (inQ 8362 (atdF 1 5 ++ startEnv)) u) : LandQ L g u :=
  LandQ.seg hp (lo := 8363) (n := 24)
    (envOut := [(1631, .bits 32), (1630, .bits 32), (1612, .bits 32), (1632, .bits 32),
      (1629, .bits 32), prd 685, (1616, .bits 32), (1613, .bits 32), (5967, .bits 32),
      (1635, .bits 32), (9605, .bits 64), (1634, .bits 32), (1618, .bits 32), (7278, .bits 32)])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    hpc hf ht fun _ p0 f0 e0 _ =>
    LandQ.stop (pc := 8387) (by decide +kernel) (by decide +kernel) p0 f0 e0

theorem landS8362_1 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    {u : TState} (hpc : u.pc = 8363) (hf : u.fault = none)
    (ht : EnvTyped (inQ 8362 (atdB 1 5 ++ startEnv)) u) : LandQ L g u :=
  LandQ.seg hp (lo := 8363) (n := 24)
    (envOut := [(1631, .bits 32), (1630, .bits 32), (1612, .bits 32), (1632, .bits 32),
      (1629, .bits 32), prd 685, (1616, .bits 32), (1613, .bits 32), (5967, .bits 32),
      (1635, .bits 32), (9605, .bits 64), (1634, .bits 32), (1618, .bits 32), (7278, .bits 32)])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    hpc hf ht fun _ p0 f0 e0 _ =>
    LandQ.stop (pc := 8387) (by decide +kernel) (by decide +kernel) p0 f0 e0

theorem landS8387 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (_hp : Pre p L m)
    {u : TState} (hpc : u.pc = 8388) (hf : u.fault = none)
    (ht : EnvTyped (inQ 8387 (startEnv)) u) : LandQ L g u :=
  LandQ.stop (pc := 8388) (by decide +kernel) (by decide +kernel) hpc hf ht

theorem landS8388_0 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    {u : TState} (hpc : u.pc = 8389) (hf : u.fault = none)
    (ht : EnvTyped (inQ 8388 (atdF 1 6 ++ startEnv)) u) : LandQ L g u :=
  LandQ.seg hp (lo := 8389) (n := 24)
    (envOut := [(1631, .bits 32), (1630, .bits 32), (1612, .bits 32), (1632, .bits 32),
      (1629, .bits 32), prd 685, (1616, .bits 32), (1613, .bits 32), (5967, .bits 32),
      (1635, .bits 32), (9605, .bits 64), (1634, .bits 32), (1618, .bits 32), (7278, .bits 32)])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    hpc hf ht fun _ p0 f0 e0 _ =>
    LandQ.stop (pc := 8413) (by decide +kernel) (by decide +kernel) p0 f0 e0

theorem landS8388_1 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    {u : TState} (hpc : u.pc = 8389) (hf : u.fault = none)
    (ht : EnvTyped (inQ 8388 (atdB 1 6 ++ startEnv)) u) : LandQ L g u :=
  LandQ.seg hp (lo := 8389) (n := 24)
    (envOut := [(1631, .bits 32), (1630, .bits 32), (1612, .bits 32), (1632, .bits 32),
      (1629, .bits 32), prd 685, (1616, .bits 32), (1613, .bits 32), (5967, .bits 32),
      (1635, .bits 32), (9605, .bits 64), (1634, .bits 32), (1618, .bits 32), (7278, .bits 32)])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    hpc hf ht fun _ p0 f0 e0 _ =>
    LandQ.stop (pc := 8413) (by decide +kernel) (by decide +kernel) p0 f0 e0

theorem landS8413 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (_hp : Pre p L m)
    {u : TState} (hpc : u.pc = 8414) (hf : u.fault = none)
    (ht : EnvTyped (inQ 8413 (startEnv)) u) : LandQ L g u :=
  LandQ.stop (pc := 8414) (by decide +kernel) (by decide +kernel) hpc hf ht

theorem landS8414_0 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    {u : TState} (hpc : u.pc = 8415) (hf : u.fault = none)
    (ht : EnvTyped (inQ 8414 (atdF 1 7 ++ startEnv)) u) : LandQ L g u :=
  LandQ.seg hp (lo := 8415) (n := 24)
    (envOut := [(1631, .bits 32), (1630, .bits 32), (1612, .bits 32), (1632, .bits 32),
      (1629, .bits 32), prd 685, (1616, .bits 32), (1613, .bits 32), (5967, .bits 32),
      (1635, .bits 32), (9605, .bits 64), (1634, .bits 32), (1618, .bits 32), (7278, .bits 32)])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    hpc hf ht fun _ p0 f0 e0 _ =>
    LandQ.stop (pc := 8439) (by decide +kernel) (by decide +kernel) p0 f0 e0

theorem landS8414_1 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    {u : TState} (hpc : u.pc = 8415) (hf : u.fault = none)
    (ht : EnvTyped (inQ 8414 (atdB 1 7 ++ startEnv)) u) : LandQ L g u :=
  LandQ.seg hp (lo := 8415) (n := 24)
    (envOut := [(1631, .bits 32), (1630, .bits 32), (1612, .bits 32), (1632, .bits 32),
      (1629, .bits 32), prd 685, (1616, .bits 32), (1613, .bits 32), (5967, .bits 32),
      (1635, .bits 32), (9605, .bits 64), (1634, .bits 32), (1618, .bits 32), (7278, .bits 32)])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    hpc hf ht fun _ p0 f0 e0 _ =>
    LandQ.stop (pc := 8439) (by decide +kernel) (by decide +kernel) p0 f0 e0

theorem landS8439 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (_hp : Pre p L m)
    {u : TState} (hpc : u.pc = 8440) (hf : u.fault = none)
    (ht : EnvTyped (inQ 8439 (startEnv)) u) : LandQ L g u :=
  LandQ.stop (pc := 8440) (by decide +kernel) (by decide +kernel) hpc hf ht

theorem landS8440 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    {u : TState} (hpc : u.pc = 8441) (hf : u.fault = none)
    (ht : EnvTyped (inQ 8440 (startEnv)) u) : LandQ L g u :=
  LandQ.seg hp (lo := 8441) (n := 1)
    (envOut := [(1631, .bits 32), (1630, .bits 32), (1612, .bits 32), (1632, .bits 32),
      (1629, .bits 32), prd 685, (1618, .bits 32), (1616, .bits 32), (1613, .bits 32),
      (5967, .bits 32), (1635, .bits 32), (9605, .bits 64), (1634, .bits 32), (7278, .bits 32)])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    hpc hf ht fun _ p0 f0 e0 _ =>
    LandQ.stop (pc := 8442) (by decide +kernel) (by decide +kernel) p0 f0 e0

theorem landS8442 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (_hp : Pre p L m)
    {u : TState} (hpc : u.pc = 8443) (hf : u.fault = none)
    (ht : EnvTyped (inQ 8442 (startEnv)) u) : LandQ L g u :=
  LandQ.stop (pc := 8443) (by decide +kernel) (by decide +kernel) hpc hf ht

theorem landS8443 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    {u : TState} (hpc : u.pc = 8444) (hf : u.fault = none)
    (ht : EnvTyped (inQ 8443 (startEnv)) u) : LandQ L g u :=
  LandQ.seg hp (lo := 8444) (n := 2)
    (envOut := [prd 735, (7278, .bits 32), (1631, .bits 32), (1630, .bits 32),
      (1612, .bits 32), (1632, .bits 32), (1629, .bits 32), (1616, .bits 32), (1613, .bits 32),
      (5967, .bits 32), (1635, .bits 32), (9605, .bits 64), (1634, .bits 32), prd 685,
      (1618, .bits 32), (7278, .bits 32)])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    hpc hf ht fun _ p0 f0 e0 _ =>
    LandQ.gbra (pc := 8446) (pr := 735) (tgt := 8006) (neg := false)
      (uni := false) (by decide +kernel) (by decide +kernel)
      p0 f0 e0
      (fun _ p1 f1 r1 =>
      have e1 := envTyped_of_regs e0 r1
      LandQ.stop (pc := 8006) (by decide +kernel) (by decide +kernel) p1 f1 e1
      )
      (fun _ p1 f1 r1 =>
      have e1 := envTyped_of_regs e0 r1
      LandQ.seg hp (lo := 8447) (n := 17)
        (envOut := [(6511, .bits 32), (6508, .bits 32), (6504, .bits 32), (6502, .bits 32),
          (6500, .bits 32), (1629, .bits 32), (1616, .bits 32), (1613, .bits 32),
          (5967, .bits 32), (1635, .bits 32), (9605, .bits 64), (1634, .bits 32), prd 685,
          (1618, .bits 32)])
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        p1 f1 e1 fun _ p2 f2 e2 _ =>
        LandQ.stop (pc := 8464) (by decide +kernel) (by decide +kernel) p2 f2 e2
      )

theorem landS8464 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (_hp : Pre p L m)
    {u : TState} (hpc : u.pc = 8465) (hf : u.fault = none)
    (ht : EnvTyped (inQ 8464 (startEnv)) u) : LandQ L g u :=
  LandQ.stop (pc := 8465) (by decide +kernel) (by decide +kernel) hpc hf ht

theorem landS8465 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (_hp : Pre p L m)
    {u : TState} (hpc : u.pc = 8466) (hf : u.fault = none)
    (ht : EnvTyped (inQ 8465 (startEnv)) u) : LandQ L g u :=
  LandQ.stop (pc := 8466) (by decide +kernel) (by decide +kernel) hpc hf ht

theorem landS8466 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (_hp : Pre p L m)
    {u : TState} (hpc : u.pc = 8467) (hf : u.fault = none)
    (ht : EnvTyped (inQ 8466 (startEnv)) u) : LandQ L g u :=
  LandQ.stop (pc := 8467) (by decide +kernel) (by decide +kernel) hpc hf ht

theorem landS8467 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (_hp : Pre p L m)
    {u : TState} (hpc : u.pc = 8468) (hf : u.fault = none)
    (ht : EnvTyped (inQ 8467 (startEnv)) u) : LandQ L g u :=
  LandQ.stop (pc := 8468) (by decide +kernel) (by decide +kernel) hpc hf ht

theorem landS8473 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (_hp : Pre p L m)
    {u : TState} (hpc : u.pc = 8474) (hf : u.fault = none)
    (ht : EnvTyped (inQ 8473 (startEnv)) u) : LandQ L g u :=
  LandQ.gbra (pc := 8474) (pr := 9888) (tgt := 8476) (neg := false)
    (uni := true) (by decide +kernel) (by decide +kernel)
    hpc hf ht
    (fun _ p0 f0 r0 =>
    have e0 := envTyped_of_regs ht r0
    LandQ.stop (pc := 8476) (by decide +kernel) (by decide +kernel) p0 f0 e0
    )
    (fun _ p0 f0 r0 =>
    have e0 := envTyped_of_regs ht r0
    LandQ.bra (pc := 8475) (tgt := 8473) (uni := true) (by decide +kernel)
      p0 f0 fun _ p1 f1 r1 =>
      have e1 := envTyped_of_regs e0 r1
      LandQ.stop (pc := 8473) (by decide +kernel) (by decide +kernel) p1 f1 e1
    )

theorem landS8476 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    {u : TState} (hpc : u.pc = 8477) (hf : u.fault = none)
    (ht : EnvTyped (inQ 8476 (startEnv)) u) : LandQ L g u :=
  LandQ.gbra (pc := 8477) (pr := 9889) (tgt := 8479) (neg := false)
    (uni := true) (by decide +kernel) (by decide +kernel)
    hpc hf ht
    (fun _ p0 f0 r0 =>
    have e0 := envTyped_of_regs ht r0
    LandQ.seg hp (lo := 8479) (n := 1)
      (envOut := [(9259, .floatPair .f32), prd 685, (1618, .bits 32), (1616, .bits 32),
        (1613, .bits 32), (5967, .bits 32), (1635, .bits 32), (9605, .bits 64), (1634, .bits 32),
        (1629, .bits 32), (6500, .bits 32), (6502, .bits 32), (6508, .bits 32), (6504, .bits 32),
        (6511, .bits 32)])
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      p0 f0 e0 fun _ p1 f1 e1 _ =>
      LandQ.stop (pc := 8480) (by decide +kernel) (by decide +kernel) p1 f1 e1
    )
    (fun _ p0 f0 r0 =>
    have e0 := envTyped_of_regs ht r0
    LandQ.bra (pc := 8478) (tgt := 8476) (uni := true) (by decide +kernel)
      p0 f0 fun _ p1 f1 r1 =>
      have e1 := envTyped_of_regs e0 r1
      LandQ.stop (pc := 8476) (by decide +kernel) (by decide +kernel) p1 f1 e1
    )

theorem landS8480 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    {u : TState} (hpc : u.pc = 8481) (hf : u.fault = none)
    (ht : EnvTyped (inQ 8480 (startEnv)) u) : LandQ L g u :=
  LandQ.seg hp (lo := 8481) (n := 4)
    (envOut := [(9263, .floatPair .f32), (9262, .floatPair .f32), (9261, .floatPair .f32),
      (9260, .floatPair .f32), prd 685, (1618, .bits 32), (1616, .bits 32), (1613, .bits 32),
      (5967, .bits 32), (1635, .bits 32), (9605, .bits 64), (1634, .bits 32), (1629, .bits 32),
      (6500, .bits 32), (6502, .bits 32), (6508, .bits 32), (6504, .bits 32),
      (9259, .floatPair .f32), (6511, .bits 32)])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    hpc hf ht fun _ p0 f0 e0 _ =>
    LandQ.stop (pc := 8485) (by decide +kernel) (by decide +kernel) p0 f0 e0

theorem landS8485 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    {u : TState} (hpc : u.pc = 8486) (hf : u.fault = none)
    (ht : EnvTyped (inQ 8485 (startEnv)) u) : LandQ L g u :=
  LandQ.seg hp (lo := 8486) (n := 6)
    (envOut := [(9267, .floatPair .f32), (9266, .floatPair .f32), prd 685, (1618, .bits 32),
      (1616, .bits 32), (1613, .bits 32), (5967, .bits 32), (1635, .bits 32), (9605, .bits 64),
      (1634, .bits 32), (1629, .bits 32), (6500, .bits 32), (6502, .bits 32), (6508, .bits 32),
      (6504, .bits 32), (9259, .floatPair .f32), (6511, .bits 32)])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    hpc hf ht fun _ p0 f0 e0 _ =>
    LandQ.stop (pc := 8492) (by decide +kernel) (by decide +kernel) p0 f0 e0

theorem landS8492 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    {u : TState} (hpc : u.pc = 8493) (hf : u.fault = none)
    (ht : EnvTyped (inQ 8492 (startEnv)) u) : LandQ L g u :=
  LandQ.seg hp (lo := 8493) (n := 3)
    (envOut := [prd 685, (1618, .bits 32), (1616, .bits 32), (1613, .bits 32),
      (5967, .bits 32), (1635, .bits 32), (9605, .bits 64), (1634, .bits 32), (1629, .bits 32),
      (6500, .bits 32), (6502, .bits 32), (6508, .bits 32), (6504, .bits 32),
      (9259, .floatPair .f32), (6511, .bits 32)])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    hpc hf ht fun _ p0 f0 e0 _ =>
    LandQ.stop (pc := 8496) (by decide +kernel) (by decide +kernel) p0 f0 e0

theorem landS8496 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    {u : TState} (hpc : u.pc = 8497) (hf : u.fault = none)
    (ht : EnvTyped (inQ 8496 (startEnv)) u) : LandQ L g u :=
  LandQ.seg hp (lo := 8497) (n := 2)
    (envOut := [(6534, .bits 32), prd 685, (1618, .bits 32), (1616, .bits 32),
      (1613, .bits 32), (5967, .bits 32), (1635, .bits 32), (9605, .bits 64), (1634, .bits 32),
      (1629, .bits 32), (6500, .bits 32), (6502, .bits 32), (6508, .bits 32), (6504, .bits 32),
      (9259, .floatPair .f32), (6511, .bits 32)])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    hpc hf ht fun _ p0 f0 e0 _ =>
    LandQ.stop (pc := 8499) (by decide +kernel) (by decide +kernel) p0 f0 e0

theorem landS8499 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    {u : TState} (hpc : u.pc = 8500) (hf : u.fault = none)
    (ht : EnvTyped (inQ 8499 (startEnv)) u) : LandQ L g u :=
  LandQ.seg hp (lo := 8500) (n := 4)
    (envOut := [(9271, .floatPair .f32), (9270, .floatPair .f32), (9269, .floatPair .f32),
      (9268, .floatPair .f32), prd 685, (1618, .bits 32), (1616, .bits 32), (1613, .bits 32),
      (5967, .bits 32), (1635, .bits 32), (9605, .bits 64), (1634, .bits 32), (1629, .bits 32),
      (6500, .bits 32), (6502, .bits 32), (6508, .bits 32), (6504, .bits 32),
      (9259, .floatPair .f32), (6511, .bits 32), (6534, .bits 32)])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    hpc hf ht fun _ p0 f0 e0 _ =>
    LandQ.stop (pc := 8504) (by decide +kernel) (by decide +kernel) p0 f0 e0

theorem landS8504 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    {u : TState} (hpc : u.pc = 8505) (hf : u.fault = none)
    (ht : EnvTyped (inQ 8504 (startEnv)) u) : LandQ L g u :=
  LandQ.seg hp (lo := 8505) (n := 6)
    (envOut := [(9275, .floatPair .f32), (9274, .floatPair .f32), prd 685, (1618, .bits 32),
      (1616, .bits 32), (1613, .bits 32), (5967, .bits 32), (1635, .bits 32), (9605, .bits 64),
      (1634, .bits 32), (1629, .bits 32), (6500, .bits 32), (6502, .bits 32), (6508, .bits 32),
      (6504, .bits 32), (9259, .floatPair .f32), (6511, .bits 32), (6534, .bits 32)])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    hpc hf ht fun _ p0 f0 e0 _ =>
    LandQ.stop (pc := 8511) (by decide +kernel) (by decide +kernel) p0 f0 e0

theorem landS8511 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    {u : TState} (hpc : u.pc = 8512) (hf : u.fault = none)
    (ht : EnvTyped (inQ 8511 (startEnv)) u) : LandQ L g u :=
  LandQ.seg hp (lo := 8512) (n := 3)
    (envOut := [prd 685, (1618, .bits 32), (1616, .bits 32), (1613, .bits 32),
      (5967, .bits 32), (1635, .bits 32), (9605, .bits 64), (1634, .bits 32), (1629, .bits 32),
      (6500, .bits 32), (6502, .bits 32), (6508, .bits 32), (6504, .bits 32),
      (9259, .floatPair .f32), (6511, .bits 32)])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    hpc hf ht fun _ p0 f0 e0 _ =>
    LandQ.stop (pc := 8515) (by decide +kernel) (by decide +kernel) p0 f0 e0

theorem landS8515 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    {u : TState} (hpc : u.pc = 8516) (hf : u.fault = none)
    (ht : EnvTyped (inQ 8515 (startEnv)) u) : LandQ L g u :=
  LandQ.seg hp (lo := 8516) (n := 2)
    (envOut := [(6553, .bits 32), prd 685, (1618, .bits 32), (1616, .bits 32),
      (1613, .bits 32), (5967, .bits 32), (1635, .bits 32), (9605, .bits 64), (1634, .bits 32),
      (1629, .bits 32), (6500, .bits 32), (6502, .bits 32), (6508, .bits 32), (6504, .bits 32),
      (9259, .floatPair .f32)])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    hpc hf ht fun _ p0 f0 e0 _ =>
    LandQ.stop (pc := 8518) (by decide +kernel) (by decide +kernel) p0 f0 e0

theorem landS8518 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    {u : TState} (hpc : u.pc = 8519) (hf : u.fault = none)
    (ht : EnvTyped (inQ 8518 (startEnv)) u) : LandQ L g u :=
  LandQ.seg hp (lo := 8519) (n := 4)
    (envOut := [(9279, .floatPair .f32), (9278, .floatPair .f32), (9277, .floatPair .f32),
      (9276, .floatPair .f32), prd 685, (1618, .bits 32), (1616, .bits 32), (1613, .bits 32),
      (5967, .bits 32), (1635, .bits 32), (9605, .bits 64), (1634, .bits 32), (1629, .bits 32),
      (6500, .bits 32), (6502, .bits 32), (6508, .bits 32), (6504, .bits 32),
      (9259, .floatPair .f32), (6553, .bits 32)])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    hpc hf ht fun _ p0 f0 e0 _ =>
    LandQ.stop (pc := 8523) (by decide +kernel) (by decide +kernel) p0 f0 e0

theorem landS8523 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    {u : TState} (hpc : u.pc = 8524) (hf : u.fault = none)
    (ht : EnvTyped (inQ 8523 (startEnv)) u) : LandQ L g u :=
  LandQ.seg hp (lo := 8524) (n := 6)
    (envOut := [(9283, .floatPair .f32), (9282, .floatPair .f32), prd 685, (1618, .bits 32),
      (1616, .bits 32), (1613, .bits 32), (5967, .bits 32), (1635, .bits 32), (9605, .bits 64),
      (1634, .bits 32), (1629, .bits 32), (6500, .bits 32), (6502, .bits 32), (6508, .bits 32),
      (6504, .bits 32), (9259, .floatPair .f32), (6553, .bits 32)])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    hpc hf ht fun _ p0 f0 e0 _ =>
    LandQ.stop (pc := 8530) (by decide +kernel) (by decide +kernel) p0 f0 e0

theorem landS8530 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    {u : TState} (hpc : u.pc = 8531) (hf : u.fault = none)
    (ht : EnvTyped (inQ 8530 (startEnv)) u) : LandQ L g u :=
  LandQ.seg hp (lo := 8531) (n := 3)
    (envOut := [prd 685, (1618, .bits 32), (1616, .bits 32), (1613, .bits 32),
      (5967, .bits 32), (1635, .bits 32), (9605, .bits 64), (1634, .bits 32), (1629, .bits 32),
      (6500, .bits 32), (6502, .bits 32), (6508, .bits 32), (6504, .bits 32),
      (9259, .floatPair .f32), (6553, .bits 32)])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    hpc hf ht fun _ p0 f0 e0 _ =>
    LandQ.stop (pc := 8534) (by decide +kernel) (by decide +kernel) p0 f0 e0

theorem landS8534 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    {u : TState} (hpc : u.pc = 8535) (hf : u.fault = none)
    (ht : EnvTyped (inQ 8534 (startEnv)) u) : LandQ L g u :=
  LandQ.seg hp (lo := 8535) (n := 2)
    (envOut := [(6572, .bits 32), prd 685, (1618, .bits 32), (1616, .bits 32),
      (1613, .bits 32), (5967, .bits 32), (1635, .bits 32), (9605, .bits 64), (1634, .bits 32),
      (1629, .bits 32), (6500, .bits 32), (6502, .bits 32), (6508, .bits 32), (6504, .bits 32),
      (9259, .floatPair .f32)])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    hpc hf ht fun _ p0 f0 e0 _ =>
    LandQ.stop (pc := 8537) (by decide +kernel) (by decide +kernel) p0 f0 e0

theorem landS8537 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    {u : TState} (hpc : u.pc = 8538) (hf : u.fault = none)
    (ht : EnvTyped (inQ 8537 (startEnv)) u) : LandQ L g u :=
  LandQ.seg hp (lo := 8538) (n := 4)
    (envOut := [(9287, .floatPair .f32), (9286, .floatPair .f32), (9285, .floatPair .f32),
      (9284, .floatPair .f32), prd 685, (1618, .bits 32), (1616, .bits 32), (1613, .bits 32),
      (5967, .bits 32), (1635, .bits 32), (9605, .bits 64), (1634, .bits 32), (1629, .bits 32),
      (6500, .bits 32), (6502, .bits 32), (6508, .bits 32), (6504, .bits 32),
      (9259, .floatPair .f32), (6572, .bits 32)])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    hpc hf ht fun _ p0 f0 e0 _ =>
    LandQ.stop (pc := 8542) (by decide +kernel) (by decide +kernel) p0 f0 e0

theorem landS8542 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    {u : TState} (hpc : u.pc = 8543) (hf : u.fault = none)
    (ht : EnvTyped (inQ 8542 (startEnv)) u) : LandQ L g u :=
  LandQ.seg hp (lo := 8543) (n := 6)
    (envOut := [(9291, .floatPair .f32), (9290, .floatPair .f32), prd 685, (1618, .bits 32),
      (1616, .bits 32), (1613, .bits 32), (5967, .bits 32), (1635, .bits 32), (9605, .bits 64),
      (1634, .bits 32), (1629, .bits 32), (6500, .bits 32), (6502, .bits 32), (6508, .bits 32),
      (6504, .bits 32), (9259, .floatPair .f32), (6572, .bits 32)])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    hpc hf ht fun _ p0 f0 e0 _ =>
    LandQ.stop (pc := 8549) (by decide +kernel) (by decide +kernel) p0 f0 e0

theorem landS8549 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    {u : TState} (hpc : u.pc = 8550) (hf : u.fault = none)
    (ht : EnvTyped (inQ 8549 (startEnv)) u) : LandQ L g u :=
  LandQ.seg hp (lo := 8550) (n := 3)
    (envOut := [prd 685, (1618, .bits 32), (1616, .bits 32), (1613, .bits 32),
      (5967, .bits 32), (1635, .bits 32), (9605, .bits 64), (1634, .bits 32), (1629, .bits 32),
      (6500, .bits 32), (6502, .bits 32), (6508, .bits 32), (6504, .bits 32),
      (9259, .floatPair .f32)])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    hpc hf ht fun _ p0 f0 e0 _ =>
    LandQ.stop (pc := 8553) (by decide +kernel) (by decide +kernel) p0 f0 e0

theorem landS8553 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    {u : TState} (hpc : u.pc = 8554) (hf : u.fault = none)
    (ht : EnvTyped (inQ 8553 (startEnv)) u) : LandQ L g u :=
  LandQ.seg hp (lo := 8554) (n := 1)
    (envOut := [prd 685, (1618, .bits 32), (1616, .bits 32), (1613, .bits 32),
      (5967, .bits 32), (1635, .bits 32), (9605, .bits 64), (1634, .bits 32), (1629, .bits 32),
      (6500, .bits 32), (6502, .bits 32), (6508, .bits 32), (6504, .bits 32),
      (9259, .floatPair .f32)])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    hpc hf ht fun _ p0 f0 e0 _ =>
    LandQ.stop (pc := 8555) (by decide +kernel) (by decide +kernel) p0 f0 e0

theorem landS8555 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    {u : TState} (hpc : u.pc = 8556) (hf : u.fault = none)
    (ht : EnvTyped (inQ 8555 (startEnv)) u) : LandQ L g u :=
  LandQ.seg hp (lo := 8556) (n := 4)
    (envOut := [(9295, .floatPair .f32), (9294, .floatPair .f32), (9293, .floatPair .f32),
      (9292, .floatPair .f32), prd 685, (1618, .bits 32), (1616, .bits 32), (1613, .bits 32),
      (5967, .bits 32), (1635, .bits 32), (9605, .bits 64), (1634, .bits 32), (1629, .bits 32),
      (6500, .bits 32), (6502, .bits 32), (6508, .bits 32), (6504, .bits 32),
      (9259, .floatPair .f32)])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    hpc hf ht fun _ p0 f0 e0 _ =>
    LandQ.stop (pc := 8560) (by decide +kernel) (by decide +kernel) p0 f0 e0

theorem landS8560 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    {u : TState} (hpc : u.pc = 8561) (hf : u.fault = none)
    (ht : EnvTyped (inQ 8560 (startEnv)) u) : LandQ L g u :=
  LandQ.seg hp (lo := 8561) (n := 6)
    (envOut := [(9299, .floatPair .f32), (9298, .floatPair .f32), prd 685, (1618, .bits 32),
      (1616, .bits 32), (1613, .bits 32), (5967, .bits 32), (1635, .bits 32), (9605, .bits 64),
      (1634, .bits 32), (1629, .bits 32), (6500, .bits 32), (6502, .bits 32), (6508, .bits 32),
      (6504, .bits 32), (9259, .floatPair .f32)])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    hpc hf ht fun _ p0 f0 e0 _ =>
    LandQ.stop (pc := 8567) (by decide +kernel) (by decide +kernel) p0 f0 e0

theorem landS8567 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    {u : TState} (hpc : u.pc = 8568) (hf : u.fault = none)
    (ht : EnvTyped (inQ 8567 (startEnv)) u) : LandQ L g u :=
  LandQ.seg hp (lo := 8568) (n := 2)
    (envOut := [prd 685, (1618, .bits 32), (1616, .bits 32), (1613, .bits 32),
      (5967, .bits 32), (1635, .bits 32), (9605, .bits 64), (1634, .bits 32), (1629, .bits 32),
      (6500, .bits 32), (6502, .bits 32), (6508, .bits 32), (6504, .bits 32),
      (9259, .floatPair .f32)])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    hpc hf ht fun _ p0 f0 e0 _ =>
    LandQ.stop (pc := 8570) (by decide +kernel) (by decide +kernel) p0 f0 e0

theorem landS8570 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    {u : TState} (hpc : u.pc = 8571) (hf : u.fault = none)
    (ht : EnvTyped (inQ 8570 (startEnv)) u) : LandQ L g u :=
  LandQ.seg hp (lo := 8571) (n := 1)
    (envOut := [prd 685, (1618, .bits 32), (1616, .bits 32), (1613, .bits 32),
      (5967, .bits 32), (1635, .bits 32), (9605, .bits 64), (1634, .bits 32), (1629, .bits 32),
      (6500, .bits 32), (6502, .bits 32), (6508, .bits 32), (6504, .bits 32),
      (9259, .floatPair .f32)])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    hpc hf ht fun _ p0 f0 e0 _ =>
    LandQ.stop (pc := 8572) (by decide +kernel) (by decide +kernel) p0 f0 e0

theorem landS8572 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    {u : TState} (hpc : u.pc = 8573) (hf : u.fault = none)
    (ht : EnvTyped (inQ 8572 (startEnv)) u) : LandQ L g u :=
  LandQ.seg hp (lo := 8573) (n := 4)
    (envOut := [(9303, .floatPair .f32), (9302, .floatPair .f32), (9301, .floatPair .f32),
      (9300, .floatPair .f32), prd 685, (1618, .bits 32), (1616, .bits 32), (1613, .bits 32),
      (5967, .bits 32), (1635, .bits 32), (9605, .bits 64), (1634, .bits 32), (1629, .bits 32),
      (6500, .bits 32), (6502, .bits 32), (6508, .bits 32), (6504, .bits 32),
      (9259, .floatPair .f32)])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    hpc hf ht fun _ p0 f0 e0 _ =>
    LandQ.stop (pc := 8577) (by decide +kernel) (by decide +kernel) p0 f0 e0

theorem landS8577 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    {u : TState} (hpc : u.pc = 8578) (hf : u.fault = none)
    (ht : EnvTyped (inQ 8577 (startEnv)) u) : LandQ L g u :=
  LandQ.seg hp (lo := 8578) (n := 6)
    (envOut := [(9307, .floatPair .f32), (9306, .floatPair .f32), prd 685, (1618, .bits 32),
      (1616, .bits 32), (1613, .bits 32), (5967, .bits 32), (1635, .bits 32), (9605, .bits 64),
      (1634, .bits 32), (1629, .bits 32), (6500, .bits 32), (6502, .bits 32), (6508, .bits 32),
      (6504, .bits 32), (9259, .floatPair .f32)])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    hpc hf ht fun _ p0 f0 e0 _ =>
    LandQ.stop (pc := 8584) (by decide +kernel) (by decide +kernel) p0 f0 e0

theorem landS8584 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    {u : TState} (hpc : u.pc = 8585) (hf : u.fault = none)
    (ht : EnvTyped (inQ 8584 (startEnv)) u) : LandQ L g u :=
  LandQ.seg hp (lo := 8585) (n := 2)
    (envOut := [prd 685, (1618, .bits 32), (1616, .bits 32), (1613, .bits 32),
      (5967, .bits 32), (1635, .bits 32), (9605, .bits 64), (1634, .bits 32), (1629, .bits 32),
      (6500, .bits 32), (6502, .bits 32), (6508, .bits 32), (6504, .bits 32),
      (9259, .floatPair .f32)])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    hpc hf ht fun _ p0 f0 e0 _ =>
    LandQ.stop (pc := 8587) (by decide +kernel) (by decide +kernel) p0 f0 e0

theorem landS8587 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    {u : TState} (hpc : u.pc = 8588) (hf : u.fault = none)
    (ht : EnvTyped (inQ 8587 (startEnv)) u) : LandQ L g u :=
  LandQ.seg hp (lo := 8588) (n := 1)
    (envOut := [prd 685, (1618, .bits 32), (1616, .bits 32), (1613, .bits 32),
      (5967, .bits 32), (1635, .bits 32), (9605, .bits 64), (1634, .bits 32), (1629, .bits 32),
      (6500, .bits 32), (6502, .bits 32), (6508, .bits 32), (6504, .bits 32),
      (9259, .floatPair .f32)])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    hpc hf ht fun _ p0 f0 e0 _ =>
    LandQ.stop (pc := 8589) (by decide +kernel) (by decide +kernel) p0 f0 e0

theorem landS8589 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    {u : TState} (hpc : u.pc = 8590) (hf : u.fault = none)
    (ht : EnvTyped (inQ 8589 (startEnv)) u) : LandQ L g u :=
  LandQ.seg hp (lo := 8590) (n := 4)
    (envOut := [(9311, .floatPair .f32), (9310, .floatPair .f32), (9309, .floatPair .f32),
      (9308, .floatPair .f32), prd 685, (1618, .bits 32), (1616, .bits 32), (1613, .bits 32),
      (5967, .bits 32), (1635, .bits 32), (9605, .bits 64), (1634, .bits 32), (1629, .bits 32),
      (6500, .bits 32), (6502, .bits 32), (6508, .bits 32), (6504, .bits 32),
      (9259, .floatPair .f32)])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    hpc hf ht fun _ p0 f0 e0 _ =>
    LandQ.stop (pc := 8594) (by decide +kernel) (by decide +kernel) p0 f0 e0

theorem landS8594 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    {u : TState} (hpc : u.pc = 8595) (hf : u.fault = none)
    (ht : EnvTyped (inQ 8594 (startEnv)) u) : LandQ L g u :=
  LandQ.seg hp (lo := 8595) (n := 6)
    (envOut := [(9315, .floatPair .f32), (9314, .floatPair .f32), prd 685, (1618, .bits 32),
      (1616, .bits 32), (1613, .bits 32), (5967, .bits 32), (1635, .bits 32), (9605, .bits 64),
      (1634, .bits 32), (1629, .bits 32), (6500, .bits 32), (6502, .bits 32), (6508, .bits 32),
      (6504, .bits 32), (9259, .floatPair .f32)])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    hpc hf ht fun _ p0 f0 e0 _ =>
    LandQ.stop (pc := 8601) (by decide +kernel) (by decide +kernel) p0 f0 e0

theorem landS8601 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    {u : TState} (hpc : u.pc = 8602) (hf : u.fault = none)
    (ht : EnvTyped (inQ 8601 (startEnv)) u) : LandQ L g u :=
  LandQ.seg hp (lo := 8602) (n := 2)
    (envOut := [prd 685, (1618, .bits 32), (1616, .bits 32), (1613, .bits 32),
      (5967, .bits 32), (1635, .bits 32), (9605, .bits 64), (1634, .bits 32), (1629, .bits 32),
      (6500, .bits 32), (6502, .bits 32), (6508, .bits 32), (6504, .bits 32),
      (9259, .floatPair .f32)])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    hpc hf ht fun _ p0 f0 e0 _ =>
    LandQ.stop (pc := 8604) (by decide +kernel) (by decide +kernel) p0 f0 e0

theorem landS8604 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    {u : TState} (hpc : u.pc = 8605) (hf : u.fault = none)
    (ht : EnvTyped (inQ 8604 (startEnv)) u) : LandQ L g u :=
  LandQ.seg hp (lo := 8605) (n := 1)
    (envOut := [prd 685, (1618, .bits 32), (1616, .bits 32), (1613, .bits 32),
      (5967, .bits 32), (1635, .bits 32), (9605, .bits 64), (1634, .bits 32), (1629, .bits 32),
      (6500, .bits 32), (6502, .bits 32), (6508, .bits 32), (6504, .bits 32),
      (9259, .floatPair .f32)])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    hpc hf ht fun _ p0 f0 e0 _ =>
    LandQ.stop (pc := 8606) (by decide +kernel) (by decide +kernel) p0 f0 e0

theorem landS8606 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    {u : TState} (hpc : u.pc = 8607) (hf : u.fault = none)
    (ht : EnvTyped (inQ 8606 (startEnv)) u) : LandQ L g u :=
  LandQ.seg hp (lo := 8607) (n := 4)
    (envOut := [(9319, .floatPair .f32), (9318, .floatPair .f32), (9317, .floatPair .f32),
      (9316, .floatPair .f32), prd 685, (1618, .bits 32), (1616, .bits 32), (1613, .bits 32),
      (5967, .bits 32), (1635, .bits 32), (9605, .bits 64), (1634, .bits 32), (1629, .bits 32),
      (6500, .bits 32), (6502, .bits 32), (6508, .bits 32), (6504, .bits 32),
      (9259, .floatPair .f32)])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    hpc hf ht fun _ p0 f0 e0 _ =>
    LandQ.stop (pc := 8611) (by decide +kernel) (by decide +kernel) p0 f0 e0

theorem landS8611 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    {u : TState} (hpc : u.pc = 8612) (hf : u.fault = none)
    (ht : EnvTyped (inQ 8611 (startEnv)) u) : LandQ L g u :=
  LandQ.seg hp (lo := 8612) (n := 6)
    (envOut := [(9323, .floatPair .f32), (9322, .floatPair .f32), prd 685, (1618, .bits 32),
      (1616, .bits 32), (1613, .bits 32), (5967, .bits 32), (1635, .bits 32), (9605, .bits 64),
      (1634, .bits 32), (1629, .bits 32), (6500, .bits 32), (6502, .bits 32), (6508, .bits 32),
      (6504, .bits 32), (9259, .floatPair .f32)])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    hpc hf ht fun _ p0 f0 e0 _ =>
    LandQ.stop (pc := 8618) (by decide +kernel) (by decide +kernel) p0 f0 e0
end
end PTX.Kernels.TmlFa4Fwd.Proof.CorrStrict
