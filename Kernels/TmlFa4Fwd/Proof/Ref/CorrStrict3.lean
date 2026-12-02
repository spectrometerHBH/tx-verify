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

theorem landS8883 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    {u : TState} (hpc : u.pc = 8884) (hf : u.fault = none)
    (ht : EnvTyped (inQ 8883 (startEnv)) u) : LandQ L g u :=
  LandQ.seg hp (lo := 8884) (n := 1)
    (envOut := [prd 685, (1618, .bits 32), (1616, .bits 32), (1613, .bits 32),
      (1653, .float .f32), (5967, .bits 32), (1635, .bits 32), (9605, .bits 64), (1634, .bits 32),
      (9391, .floatPair .f32), (1629, .bits 32)])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    hpc hf ht fun _ p0 f0 e0 _ =>
    LandQ.stop (pc := 8885) (by decide +kernel) (by decide +kernel) p0 f0 e0

theorem landS8890 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    {u : TState} (hpc : u.pc = 8891) (hf : u.fault = none)
    (ht : EnvTyped (inQ 8890 (startEnv)) u) : LandQ L g u :=
  LandQ.seg hp (lo := 8891) (n := 6)
    (envOut := [(9447, .floatPair .f32), (9446, .floatPair .f32), prd 685, (1618, .bits 32),
      (1616, .bits 32), (1613, .bits 32), (1653, .float .f32), (5967, .bits 32), (1635, .bits 32),
      (9605, .bits 64), (1634, .bits 32), (9391, .floatPair .f32), (1629, .bits 32)])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    hpc hf ht fun _ p0 f0 e0 _ =>
    LandQ.stop (pc := 8897) (by decide +kernel) (by decide +kernel) p0 f0 e0

theorem landS8897 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    {u : TState} (hpc : u.pc = 8898) (hf : u.fault = none)
    (ht : EnvTyped (inQ 8897 (startEnv)) u) : LandQ L g u :=
  LandQ.seg hp (lo := 8898) (n := 2)
    (envOut := [prd 685, (1618, .bits 32), (1616, .bits 32), (1613, .bits 32),
      (1653, .float .f32), (5967, .bits 32), (1635, .bits 32), (9605, .bits 64), (1634, .bits 32),
      (9391, .floatPair .f32), (1629, .bits 32)])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    hpc hf ht fun _ p0 f0 e0 _ =>
    LandQ.stop (pc := 8900) (by decide +kernel) (by decide +kernel) p0 f0 e0

theorem landS8900 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    {u : TState} (hpc : u.pc = 8901) (hf : u.fault = none)
    (ht : EnvTyped (inQ 8900 (startEnv)) u) : LandQ L g u :=
  LandQ.seg hp (lo := 8901) (n := 1)
    (envOut := [prd 685, (1618, .bits 32), (1616, .bits 32), (1613, .bits 32),
      (1653, .float .f32), (5967, .bits 32), (1635, .bits 32), (9605, .bits 64), (1634, .bits 32),
      (9391, .floatPair .f32), (1629, .bits 32)])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    hpc hf ht fun _ p0 f0 e0 _ =>
    LandQ.stop (pc := 8902) (by decide +kernel) (by decide +kernel) p0 f0 e0

theorem landS8907 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    {u : TState} (hpc : u.pc = 8908) (hf : u.fault = none)
    (ht : EnvTyped (inQ 8907 (startEnv)) u) : LandQ L g u :=
  LandQ.seg hp (lo := 8908) (n := 6)
    (envOut := [(9455, .floatPair .f32), (9454, .floatPair .f32), prd 685, (1618, .bits 32),
      (1616, .bits 32), (1613, .bits 32), (1653, .float .f32), (5967, .bits 32), (1635, .bits 32),
      (9605, .bits 64), (1634, .bits 32), (9391, .floatPair .f32), (1629, .bits 32)])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    hpc hf ht fun _ p0 f0 e0 _ =>
    LandQ.stop (pc := 8914) (by decide +kernel) (by decide +kernel) p0 f0 e0

theorem landS8914 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    {u : TState} (hpc : u.pc = 8915) (hf : u.fault = none)
    (ht : EnvTyped (inQ 8914 (startEnv)) u) : LandQ L g u :=
  LandQ.seg hp (lo := 8915) (n := 2)
    (envOut := [prd 685, (1618, .bits 32), (1616, .bits 32), (1613, .bits 32),
      (1653, .float .f32), (5967, .bits 32), (1635, .bits 32), (9605, .bits 64), (1634, .bits 32),
      (9391, .floatPair .f32), (1629, .bits 32)])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    hpc hf ht fun _ p0 f0 e0 _ =>
    LandQ.stop (pc := 8917) (by decide +kernel) (by decide +kernel) p0 f0 e0

theorem landS8917 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    {u : TState} (hpc : u.pc = 8918) (hf : u.fault = none)
    (ht : EnvTyped (inQ 8917 (startEnv)) u) : LandQ L g u :=
  LandQ.seg hp (lo := 8918) (n := 1)
    (envOut := [prd 685, (1618, .bits 32), (1616, .bits 32), (1613, .bits 32),
      (1653, .float .f32), (5967, .bits 32), (1635, .bits 32), (9605, .bits 64), (1634, .bits 32),
      (9391, .floatPair .f32), (1629, .bits 32)])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    hpc hf ht fun _ p0 f0 e0 _ =>
    LandQ.stop (pc := 8919) (by decide +kernel) (by decide +kernel) p0 f0 e0

theorem landS8924 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    {u : TState} (hpc : u.pc = 8925) (hf : u.fault = none)
    (ht : EnvTyped (inQ 8924 (startEnv)) u) : LandQ L g u :=
  LandQ.seg hp (lo := 8925) (n := 6)
    (envOut := [(9463, .floatPair .f32), (9462, .floatPair .f32), prd 685, (1618, .bits 32),
      (1616, .bits 32), (1613, .bits 32), (1653, .float .f32), (5967, .bits 32), (1635, .bits 32),
      (9605, .bits 64), (1634, .bits 32), (9391, .floatPair .f32), (1629, .bits 32)])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    hpc hf ht fun _ p0 f0 e0 _ =>
    LandQ.stop (pc := 8931) (by decide +kernel) (by decide +kernel) p0 f0 e0

theorem landS8931 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    {u : TState} (hpc : u.pc = 8932) (hf : u.fault = none)
    (ht : EnvTyped (inQ 8931 (startEnv)) u) : LandQ L g u :=
  LandQ.seg hp (lo := 8932) (n := 2)
    (envOut := [prd 685, (1618, .bits 32), (1616, .bits 32), (1613, .bits 32),
      (1653, .float .f32), (5967, .bits 32), (1635, .bits 32), (9605, .bits 64), (1634, .bits 32),
      (9391, .floatPair .f32), (1629, .bits 32)])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    hpc hf ht fun _ p0 f0 e0 _ =>
    LandQ.stop (pc := 8934) (by decide +kernel) (by decide +kernel) p0 f0 e0

theorem landS8934 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    {u : TState} (hpc : u.pc = 8935) (hf : u.fault = none)
    (ht : EnvTyped (inQ 8934 (startEnv)) u) : LandQ L g u :=
  LandQ.seg hp (lo := 8935) (n := 1)
    (envOut := [prd 685, (1618, .bits 32), (1616, .bits 32), (1613, .bits 32),
      (1653, .float .f32), (5967, .bits 32), (1635, .bits 32), (9605, .bits 64), (1634, .bits 32),
      (9391, .floatPair .f32), (1629, .bits 32)])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    hpc hf ht fun _ p0 f0 e0 _ =>
    LandQ.stop (pc := 8936) (by decide +kernel) (by decide +kernel) p0 f0 e0

theorem landS8941 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    {u : TState} (hpc : u.pc = 8942) (hf : u.fault = none)
    (ht : EnvTyped (inQ 8941 (startEnv)) u) : LandQ L g u :=
  LandQ.seg hp (lo := 8942) (n := 6)
    (envOut := [(9471, .floatPair .f32), (9470, .floatPair .f32), prd 685, (1618, .bits 32),
      (1616, .bits 32), (1613, .bits 32), (1653, .float .f32), (5967, .bits 32), (1635, .bits 32),
      (9605, .bits 64), (1634, .bits 32), (9391, .floatPair .f32), (1629, .bits 32)])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    hpc hf ht fun _ p0 f0 e0 _ =>
    LandQ.stop (pc := 8948) (by decide +kernel) (by decide +kernel) p0 f0 e0

theorem landS8948 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    {u : TState} (hpc : u.pc = 8949) (hf : u.fault = none)
    (ht : EnvTyped (inQ 8948 (startEnv)) u) : LandQ L g u :=
  LandQ.seg hp (lo := 8949) (n := 2)
    (envOut := [prd 685, (1618, .bits 32), (1616, .bits 32), (1613, .bits 32),
      (1653, .float .f32), (5967, .bits 32), (1635, .bits 32), (9605, .bits 64), (1634, .bits 32),
      (9391, .floatPair .f32), (1629, .bits 32)])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    hpc hf ht fun _ p0 f0 e0 _ =>
    LandQ.stop (pc := 8951) (by decide +kernel) (by decide +kernel) p0 f0 e0

theorem landS8951 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    {u : TState} (hpc : u.pc = 8952) (hf : u.fault = none)
    (ht : EnvTyped (inQ 8951 (startEnv)) u) : LandQ L g u :=
  LandQ.seg hp (lo := 8952) (n := 1)
    (envOut := [prd 685, (1618, .bits 32), (1616, .bits 32), (1613, .bits 32),
      (1653, .float .f32), (5967, .bits 32), (1635, .bits 32), (9605, .bits 64), (1634, .bits 32),
      (9391, .floatPair .f32), (1629, .bits 32)])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    hpc hf ht fun _ p0 f0 e0 _ =>
    LandQ.stop (pc := 8953) (by decide +kernel) (by decide +kernel) p0 f0 e0

theorem landS8958 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    {u : TState} (hpc : u.pc = 8959) (hf : u.fault = none)
    (ht : EnvTyped (inQ 8958 (startEnv)) u) : LandQ L g u :=
  LandQ.seg hp (lo := 8959) (n := 6)
    (envOut := [(9479, .floatPair .f32), (9478, .floatPair .f32), prd 685, (1618, .bits 32),
      (1616, .bits 32), (1613, .bits 32), (1653, .float .f32), (5967, .bits 32), (1635, .bits 32),
      (9605, .bits 64), (1634, .bits 32), (9391, .floatPair .f32), (1629, .bits 32)])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    hpc hf ht fun _ p0 f0 e0 _ =>
    LandQ.stop (pc := 8965) (by decide +kernel) (by decide +kernel) p0 f0 e0

theorem landS8965 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    {u : TState} (hpc : u.pc = 8966) (hf : u.fault = none)
    (ht : EnvTyped (inQ 8965 (startEnv)) u) : LandQ L g u :=
  LandQ.seg hp (lo := 8966) (n := 2)
    (envOut := [prd 685, (1618, .bits 32), (1616, .bits 32), (1613, .bits 32),
      (1653, .float .f32), (5967, .bits 32), (1635, .bits 32), (9605, .bits 64), (1634, .bits 32),
      (9391, .floatPair .f32), (1629, .bits 32)])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    hpc hf ht fun _ p0 f0 e0 _ =>
    LandQ.stop (pc := 8968) (by decide +kernel) (by decide +kernel) p0 f0 e0

theorem landS8968 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    {u : TState} (hpc : u.pc = 8969) (hf : u.fault = none)
    (ht : EnvTyped (inQ 8968 (startEnv)) u) : LandQ L g u :=
  LandQ.seg hp (lo := 8969) (n := 1)
    (envOut := [prd 685, (1618, .bits 32), (1616, .bits 32), (1613, .bits 32),
      (1653, .float .f32), (5967, .bits 32), (1635, .bits 32), (9605, .bits 64), (1634, .bits 32),
      (9391, .floatPair .f32), (1629, .bits 32)])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    hpc hf ht fun _ p0 f0 e0 _ =>
    LandQ.stop (pc := 8970) (by decide +kernel) (by decide +kernel) p0 f0 e0

theorem landS8975 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    {u : TState} (hpc : u.pc = 8976) (hf : u.fault = none)
    (ht : EnvTyped (inQ 8975 (startEnv)) u) : LandQ L g u :=
  LandQ.seg hp (lo := 8976) (n := 6)
    (envOut := [(9487, .floatPair .f32), (9486, .floatPair .f32), prd 685, (1618, .bits 32),
      (1616, .bits 32), (1613, .bits 32), (1653, .float .f32), (5967, .bits 32), (1635, .bits 32),
      (9605, .bits 64), (1634, .bits 32), (9391, .floatPair .f32), (1629, .bits 32)])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    hpc hf ht fun _ p0 f0 e0 _ =>
    LandQ.stop (pc := 8982) (by decide +kernel) (by decide +kernel) p0 f0 e0

theorem landS8982 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    {u : TState} (hpc : u.pc = 8983) (hf : u.fault = none)
    (ht : EnvTyped (inQ 8982 (startEnv)) u) : LandQ L g u :=
  LandQ.seg hp (lo := 8983) (n := 2)
    (envOut := [prd 685, (1618, .bits 32), (1616, .bits 32), (1613, .bits 32),
      (1653, .float .f32), (5967, .bits 32), (1635, .bits 32), (9605, .bits 64), (1634, .bits 32),
      (9391, .floatPair .f32), (1629, .bits 32)])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    hpc hf ht fun _ p0 f0 e0 _ =>
    LandQ.stop (pc := 8985) (by decide +kernel) (by decide +kernel) p0 f0 e0

theorem landS8985 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    {u : TState} (hpc : u.pc = 8986) (hf : u.fault = none)
    (ht : EnvTyped (inQ 8985 (startEnv)) u) : LandQ L g u :=
  LandQ.seg hp (lo := 8986) (n := 1)
    (envOut := [prd 685, (1618, .bits 32), (1616, .bits 32), (1613, .bits 32),
      (1653, .float .f32), (5967, .bits 32), (1635, .bits 32), (9605, .bits 64), (1634, .bits 32),
      (9391, .floatPair .f32), (1629, .bits 32)])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    hpc hf ht fun _ p0 f0 e0 _ =>
    LandQ.stop (pc := 8987) (by decide +kernel) (by decide +kernel) p0 f0 e0

theorem landS8992 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    {u : TState} (hpc : u.pc = 8993) (hf : u.fault = none)
    (ht : EnvTyped (inQ 8992 (startEnv)) u) : LandQ L g u :=
  LandQ.seg hp (lo := 8993) (n := 6)
    (envOut := [(9495, .floatPair .f32), (9494, .floatPair .f32), prd 685, (1618, .bits 32),
      (1616, .bits 32), (1613, .bits 32), (1653, .float .f32), (5967, .bits 32), (1635, .bits 32),
      (9605, .bits 64), (1634, .bits 32), (9391, .floatPair .f32), (1629, .bits 32)])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    hpc hf ht fun _ p0 f0 e0 _ =>
    LandQ.stop (pc := 8999) (by decide +kernel) (by decide +kernel) p0 f0 e0

theorem landS8999 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    {u : TState} (hpc : u.pc = 9000) (hf : u.fault = none)
    (ht : EnvTyped (inQ 8999 (startEnv)) u) : LandQ L g u :=
  LandQ.seg hp (lo := 9000) (n := 2)
    (envOut := [prd 685, (1618, .bits 32), (1616, .bits 32), (1613, .bits 32),
      (1653, .float .f32), (5967, .bits 32), (1635, .bits 32), (9605, .bits 64), (1634, .bits 32),
      (9391, .floatPair .f32), (1629, .bits 32)])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    hpc hf ht fun _ p0 f0 e0 _ =>
    LandQ.stop (pc := 9002) (by decide +kernel) (by decide +kernel) p0 f0 e0

theorem landS9002 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    {u : TState} (hpc : u.pc = 9003) (hf : u.fault = none)
    (ht : EnvTyped (inQ 9002 (startEnv)) u) : LandQ L g u :=
  LandQ.seg hp (lo := 9003) (n := 1)
    (envOut := [prd 685, (1618, .bits 32), (1616, .bits 32), (1613, .bits 32),
      (1653, .float .f32), (5967, .bits 32), (1635, .bits 32), (9605, .bits 64), (1634, .bits 32),
      (9391, .floatPair .f32), (1629, .bits 32)])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    hpc hf ht fun _ p0 f0 e0 _ =>
    LandQ.stop (pc := 9004) (by decide +kernel) (by decide +kernel) p0 f0 e0

theorem landS9009 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    {u : TState} (hpc : u.pc = 9010) (hf : u.fault = none)
    (ht : EnvTyped (inQ 9009 (startEnv)) u) : LandQ L g u :=
  LandQ.seg hp (lo := 9010) (n := 6)
    (envOut := [(9503, .floatPair .f32), (9502, .floatPair .f32), prd 685, (1618, .bits 32),
      (1616, .bits 32), (1613, .bits 32), (1653, .float .f32), (5967, .bits 32), (1635, .bits 32),
      (9605, .bits 64), (1634, .bits 32), (9391, .floatPair .f32), (1629, .bits 32)])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    hpc hf ht fun _ p0 f0 e0 _ =>
    LandQ.stop (pc := 9016) (by decide +kernel) (by decide +kernel) p0 f0 e0

theorem landS9016 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    {u : TState} (hpc : u.pc = 9017) (hf : u.fault = none)
    (ht : EnvTyped (inQ 9016 (startEnv)) u) : LandQ L g u :=
  LandQ.seg hp (lo := 9017) (n := 2)
    (envOut := [prd 685, (1618, .bits 32), (1616, .bits 32), (1613, .bits 32),
      (1653, .float .f32), (5967, .bits 32), (1635, .bits 32), (9605, .bits 64), (1634, .bits 32),
      (9391, .floatPair .f32), (1629, .bits 32)])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    hpc hf ht fun _ p0 f0 e0 _ =>
    LandQ.stop (pc := 9019) (by decide +kernel) (by decide +kernel) p0 f0 e0

theorem landS9019 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    {u : TState} (hpc : u.pc = 9020) (hf : u.fault = none)
    (ht : EnvTyped (inQ 9019 (startEnv)) u) : LandQ L g u :=
  LandQ.seg hp (lo := 9020) (n := 1)
    (envOut := [prd 685, (1618, .bits 32), (1616, .bits 32), (1613, .bits 32),
      (1653, .float .f32), (5967, .bits 32), (1635, .bits 32), (9605, .bits 64), (1634, .bits 32),
      (9391, .floatPair .f32), (1629, .bits 32)])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    hpc hf ht fun _ p0 f0 e0 _ =>
    LandQ.stop (pc := 9021) (by decide +kernel) (by decide +kernel) p0 f0 e0

theorem landS9026 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    {u : TState} (hpc : u.pc = 9027) (hf : u.fault = none)
    (ht : EnvTyped (inQ 9026 (startEnv)) u) : LandQ L g u :=
  LandQ.seg hp (lo := 9027) (n := 6)
    (envOut := [(9511, .floatPair .f32), (9510, .floatPair .f32), prd 685, (1618, .bits 32),
      (1616, .bits 32), (1613, .bits 32), (1653, .float .f32), (5967, .bits 32), (1635, .bits 32),
      (9605, .bits 64), (1634, .bits 32), (9391, .floatPair .f32), (1629, .bits 32)])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    hpc hf ht fun _ p0 f0 e0 _ =>
    LandQ.stop (pc := 9033) (by decide +kernel) (by decide +kernel) p0 f0 e0

theorem landS9033 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    {u : TState} (hpc : u.pc = 9034) (hf : u.fault = none)
    (ht : EnvTyped (inQ 9033 (startEnv)) u) : LandQ L g u :=
  LandQ.seg hp (lo := 9034) (n := 2)
    (envOut := [prd 685, (1618, .bits 32), (1616, .bits 32), (1613, .bits 32),
      (1653, .float .f32), (5967, .bits 32), (1635, .bits 32), (9605, .bits 64), (1634, .bits 32),
      (9391, .floatPair .f32), (1629, .bits 32)])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    hpc hf ht fun _ p0 f0 e0 _ =>
    LandQ.stop (pc := 9036) (by decide +kernel) (by decide +kernel) p0 f0 e0

theorem landS9036 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    {u : TState} (hpc : u.pc = 9037) (hf : u.fault = none)
    (ht : EnvTyped (inQ 9036 (startEnv)) u) : LandQ L g u :=
  LandQ.seg hp (lo := 9037) (n := 1)
    (envOut := [prd 685, (1618, .bits 32), (1616, .bits 32), (1613, .bits 32),
      (1653, .float .f32), (5967, .bits 32), (1635, .bits 32), (9605, .bits 64), (1634, .bits 32),
      (9391, .floatPair .f32)])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    hpc hf ht fun _ p0 f0 e0 _ =>
    LandQ.stop (pc := 9038) (by decide +kernel) (by decide +kernel) p0 f0 e0

theorem landS9043 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    {u : TState} (hpc : u.pc = 9044) (hf : u.fault = none)
    (ht : EnvTyped (inQ 9043 (startEnv)) u) : LandQ L g u :=
  LandQ.seg hp (lo := 9044) (n := 6)
    (envOut := [(9519, .floatPair .f32), (9518, .floatPair .f32), prd 685, (1618, .bits 32),
      (1616, .bits 32), (1613, .bits 32), (1653, .float .f32), (5967, .bits 32), (1635, .bits 32),
      (9605, .bits 64), (1634, .bits 32)])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    hpc hf ht fun _ p0 f0 e0 _ =>
    LandQ.stop (pc := 9050) (by decide +kernel) (by decide +kernel) p0 f0 e0

theorem landS9050 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    {u : TState} (hpc : u.pc = 9051) (hf : u.fault = none)
    (ht : EnvTyped (inQ 9050 (startEnv)) u) : LandQ L g u :=
  LandQ.seg hp (lo := 9051) (n := 2)
    (envOut := [prd 685, (1618, .bits 32), (1616, .bits 32), (1613, .bits 32),
      (1653, .float .f32), (5967, .bits 32), (1635, .bits 32), (9605, .bits 64), (1634, .bits 32)])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    hpc hf ht fun _ p0 f0 e0 _ =>
    LandQ.stop (pc := 9053) (by decide +kernel) (by decide +kernel) p0 f0 e0

theorem landS9053 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (_hp : Pre p L m)
    {u : TState} (hpc : u.pc = 9054) (hf : u.fault = none)
    (ht : EnvTyped (inQ 9053 (startEnv)) u) : LandQ L g u :=
  LandQ.stop (pc := 9054) (by decide +kernel) (by decide +kernel) hpc hf ht

theorem landS9054 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (_hp : Pre p L m)
    {u : TState} (hpc : u.pc = 9055) (hf : u.fault = none)
    (ht : EnvTyped (inQ 9054 (startEnv)) u) : LandQ L g u :=
  LandQ.stop (pc := 9055) (by decide +kernel) (by decide +kernel) hpc hf ht

theorem landS9055 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (_hp : Pre p L m)
    {u : TState} (hpc : u.pc = 9056) (hf : u.fault = none)
    (ht : EnvTyped (inQ 9055 (startEnv)) u) : LandQ L g u :=
  LandQ.stop (pc := 9056) (by decide +kernel) (by decide +kernel) hpc hf ht

theorem landS9089 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (_hp : Pre p L m)
    {u : TState} (hpc : u.pc = 9090) (hf : u.fault = none)
    (ht : EnvTyped (inQ 9089 (startEnv)) u) : LandQ L g u :=
  LandQ.stop (pc := 9090) (by decide +kernel) (by decide +kernel) hpc hf ht

theorem landS9110 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    {u : TState} (hpc : u.pc = 9111) (hf : u.fault = none)
    (ht : EnvTyped (inQ 9110 (startEnv)) u) : LandQ L g u :=
  LandQ.seg hp (lo := 9111) (n := 2)
    (envOut := [(7091, .bits 32), (1618, .bits 32), (7143, .bits 32), (7153, .bits 32),
      (1616, .bits 32), prd 748, prd 749, prd 750, prd 751])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    hpc hf ht fun _ p0 f0 e0 _ =>
    LandQ.stop (pc := 9113) (by decide +kernel) (by decide +kernel) p0 f0 e0

theorem landS9113 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    {u : TState} (hpc : u.pc = 9114) (hf : u.fault = none)
    (ht : EnvTyped (inQ 9113 (startEnv)) u) : LandQ L g u :=
  LandQ.seg hp (lo := 9114) (n := 2)
    (envOut := [(7094, .bits 32), (1618, .bits 32), (7143, .bits 32), (7153, .bits 32),
      (1616, .bits 32), prd 748, prd 749, prd 750])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    hpc hf ht fun _ p0 f0 e0 _ =>
    LandQ.stop (pc := 9116) (by decide +kernel) (by decide +kernel) p0 f0 e0

theorem landS9116 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    {u : TState} (hpc : u.pc = 9117) (hf : u.fault = none)
    (ht : EnvTyped (inQ 9116 (startEnv)) u) : LandQ L g u :=
  LandQ.seg hp (lo := 9117) (n := 2)
    (envOut := [(7097, .bits 32), (1618, .bits 32), (7143, .bits 32), (7153, .bits 32),
      (1616, .bits 32), prd 748, prd 749])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    hpc hf ht fun _ p0 f0 e0 _ =>
    LandQ.stop (pc := 9119) (by decide +kernel) (by decide +kernel) p0 f0 e0

theorem landS9119 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    {u : TState} (hpc : u.pc = 9120) (hf : u.fault = none)
    (ht : EnvTyped (inQ 9119 (startEnv)) u) : LandQ L g u :=
  LandQ.seg hp (lo := 9120) (n := 2)
    (envOut := [(7100, .bits 32), (1618, .bits 32), (7143, .bits 32), (7153, .bits 32),
      (1616, .bits 32), prd 748])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    hpc hf ht fun _ p0 f0 e0 _ =>
    LandQ.stop (pc := 9122) (by decide +kernel) (by decide +kernel) p0 f0 e0

theorem landS9122 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    {u : TState} (hpc : u.pc = 9123) (hf : u.fault = none)
    (ht : EnvTyped (inQ 9122 (startEnv)) u) : LandQ L g u :=
  LandQ.seg hp (lo := 9123) (n := 2)
    (envOut := [(7283, .bits 32), (1618, .bits 32), (7143, .bits 32), (7153, .bits 32),
      (1616, .bits 32)])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    hpc hf ht fun _ p0 f0 e0 _ =>
    LandQ.stop (pc := 9125) (by decide +kernel) (by decide +kernel) p0 f0 e0

theorem landS9144 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    {u : TState} (hpc : u.pc = 9145) (hf : u.fault = none)
    (ht : EnvTyped (inQ 9144 (startEnv)) u) : LandQ L g u :=
  LandQ.seg hp (lo := 9145) (n := 1)
    (envOut := [prd 756, (7281, .bits 32), (1618, .bits 32), (7143, .bits 32),
      (7153, .bits 32), (1616, .bits 32), (1658, .bits 32), (7285, .bits 32), (7280, .bits 32),
      (1660, .bits 32)])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    hpc hf ht fun _ p0 f0 e0 _ =>
    LandQ.stop (pc := 9146) (by decide +kernel) (by decide +kernel) p0 f0 e0

theorem landS9167 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    {u : TState} (hpc : u.pc = 9168) (hf : u.fault = none)
    (ht : EnvTyped (inQ 9167 (startEnv)) u) : LandQ L g u :=
  LandQ.seg hp (lo := 9168) (n := 2)
    (envOut := [(7112, .bits 32), (1618, .bits 32), (7143, .bits 32), (7153, .bits 32),
      (1616, .bits 32), (1658, .bits 32), (7285, .bits 32), (7280, .bits 32), prd 762,
      prd 763, prd 764, prd 765])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    hpc hf ht fun _ p0 f0 e0 _ =>
    LandQ.stop (pc := 9170) (by decide +kernel) (by decide +kernel) p0 f0 e0

theorem landS9170 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    {u : TState} (hpc : u.pc = 9171) (hf : u.fault = none)
    (ht : EnvTyped (inQ 9170 (startEnv)) u) : LandQ L g u :=
  LandQ.seg hp (lo := 9171) (n := 2)
    (envOut := [(7115, .bits 32), (1618, .bits 32), (7143, .bits 32), (7153, .bits 32),
      (1616, .bits 32), (1658, .bits 32), (7285, .bits 32), (7280, .bits 32), prd 762,
      prd 763, prd 764])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    hpc hf ht fun _ p0 f0 e0 _ =>
    LandQ.stop (pc := 9173) (by decide +kernel) (by decide +kernel) p0 f0 e0

theorem landS9173 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    {u : TState} (hpc : u.pc = 9174) (hf : u.fault = none)
    (ht : EnvTyped (inQ 9173 (startEnv)) u) : LandQ L g u :=
  LandQ.seg hp (lo := 9174) (n := 2)
    (envOut := [(7118, .bits 32), (1618, .bits 32), (7143, .bits 32), (7153, .bits 32),
      (1616, .bits 32), (1658, .bits 32), (7285, .bits 32), (7280, .bits 32), prd 762,
      prd 763])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    hpc hf ht fun _ p0 f0 e0 _ =>
    LandQ.stop (pc := 9176) (by decide +kernel) (by decide +kernel) p0 f0 e0

theorem landS9176 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    {u : TState} (hpc : u.pc = 9177) (hf : u.fault = none)
    (ht : EnvTyped (inQ 9176 (startEnv)) u) : LandQ L g u :=
  LandQ.seg hp (lo := 9177) (n := 2)
    (envOut := [(7121, .bits 32), (1618, .bits 32), (7143, .bits 32), (7153, .bits 32),
      (1616, .bits 32), (1658, .bits 32), (7285, .bits 32), (7280, .bits 32), prd 762])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    hpc hf ht fun _ p0 f0 e0 _ =>
    LandQ.stop (pc := 9179) (by decide +kernel) (by decide +kernel) p0 f0 e0

theorem landS9179 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    {u : TState} (hpc : u.pc = 9180) (hf : u.fault = none)
    (ht : EnvTyped (inQ 9179 (startEnv)) u) : LandQ L g u :=
  LandQ.seg hp (lo := 9180) (n := 2)
    (envOut := [(7283, .bits 32), (1618, .bits 32), (7143, .bits 32), (7153, .bits 32),
      (1616, .bits 32), (1658, .bits 32), (7285, .bits 32), (7280, .bits 32)])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    hpc hf ht fun _ p0 f0 e0 _ =>
    LandQ.stop (pc := 9182) (by decide +kernel) (by decide +kernel) p0 f0 e0

theorem landS9199 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (_hp : Pre p L m)
    {u : TState} (hpc : u.pc = 9200) (hf : u.fault = none)
    (ht : EnvTyped (inQ 9199 (startEnv)) u) : LandQ L g u :=
  LandQ.stop (pc := 9200) (by decide +kernel) (by decide +kernel) hpc hf ht

theorem landS9200 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (_hp : Pre p L m)
    {u : TState} (hpc : u.pc = 9201) (hf : u.fault = none)
    (ht : EnvTyped (inQ 9200 (startEnv)) u) : LandQ L g u :=
  LandQ.stop (pc := 9201) (by decide +kernel) (by decide +kernel) hpc hf ht

theorem landS9204 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (_hp : Pre p L m)
    {u : TState} (hpc : u.pc = 9205) (hf : u.fault = none)
    (ht : EnvTyped (inQ 9204 (startEnv)) u) : LandQ L g u :=
  LandQ.stop (pc := 9205) (by decide +kernel) (by decide +kernel) hpc hf ht

end
end PTX.Kernels.TmlFa4Fwd.Proof.CorrStrict
