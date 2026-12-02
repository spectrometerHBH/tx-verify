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

theorem landS8618 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    {u : TState} (hpc : u.pc = 8619) (hf : u.fault = none)
    (ht : EnvTyped (inQ 8618 (startEnv)) u) : LandQ L g u :=
  LandQ.seg hp (lo := 8619) (n := 2)
    (envOut := [prd 685, (1618, .bits 32), (1616, .bits 32), (1613, .bits 32),
      (5967, .bits 32), (1635, .bits 32), (9605, .bits 64), (1634, .bits 32), (1629, .bits 32),
      (6500, .bits 32), (6502, .bits 32), (6508, .bits 32), (6504, .bits 32),
      (9259, .floatPair .f32)])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    hpc hf ht fun _ p0 f0 e0 _ =>
    LandQ.stop (pc := 8621) (by decide +kernel) (by decide +kernel) p0 f0 e0

theorem landS8621 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    {u : TState} (hpc : u.pc = 8622) (hf : u.fault = none)
    (ht : EnvTyped (inQ 8621 (startEnv)) u) : LandQ L g u :=
  LandQ.seg hp (lo := 8622) (n := 1)
    (envOut := [prd 685, (1618, .bits 32), (1616, .bits 32), (1613, .bits 32),
      (5967, .bits 32), (1635, .bits 32), (9605, .bits 64), (1634, .bits 32), (1629, .bits 32),
      (6500, .bits 32), (6502, .bits 32), (6508, .bits 32), (6504, .bits 32),
      (9259, .floatPair .f32)])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    hpc hf ht fun _ p0 f0 e0 _ =>
    LandQ.stop (pc := 8623) (by decide +kernel) (by decide +kernel) p0 f0 e0

theorem landS8628 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    {u : TState} (hpc : u.pc = 8629) (hf : u.fault = none)
    (ht : EnvTyped (inQ 8628 (startEnv)) u) : LandQ L g u :=
  LandQ.seg hp (lo := 8629) (n := 6)
    (envOut := [(9331, .floatPair .f32), (9330, .floatPair .f32), prd 685, (1618, .bits 32),
      (1616, .bits 32), (1613, .bits 32), (5967, .bits 32), (1635, .bits 32), (9605, .bits 64),
      (1634, .bits 32), (1629, .bits 32), (6500, .bits 32), (6502, .bits 32), (6508, .bits 32),
      (6504, .bits 32), (9259, .floatPair .f32)])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    hpc hf ht fun _ p0 f0 e0 _ =>
    LandQ.stop (pc := 8635) (by decide +kernel) (by decide +kernel) p0 f0 e0

theorem landS8635 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    {u : TState} (hpc : u.pc = 8636) (hf : u.fault = none)
    (ht : EnvTyped (inQ 8635 (startEnv)) u) : LandQ L g u :=
  LandQ.seg hp (lo := 8636) (n := 2)
    (envOut := [prd 685, (1618, .bits 32), (1616, .bits 32), (1613, .bits 32),
      (5967, .bits 32), (1635, .bits 32), (9605, .bits 64), (1634, .bits 32), (1629, .bits 32),
      (6500, .bits 32), (6502, .bits 32), (6508, .bits 32), (6504, .bits 32),
      (9259, .floatPair .f32)])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    hpc hf ht fun _ p0 f0 e0 _ =>
    LandQ.stop (pc := 8638) (by decide +kernel) (by decide +kernel) p0 f0 e0

theorem landS8638 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    {u : TState} (hpc : u.pc = 8639) (hf : u.fault = none)
    (ht : EnvTyped (inQ 8638 (startEnv)) u) : LandQ L g u :=
  LandQ.seg hp (lo := 8639) (n := 1)
    (envOut := [prd 685, (1618, .bits 32), (1616, .bits 32), (1613, .bits 32),
      (5967, .bits 32), (1635, .bits 32), (9605, .bits 64), (1634, .bits 32), (1629, .bits 32),
      (6500, .bits 32), (6502, .bits 32), (6508, .bits 32), (6504, .bits 32),
      (9259, .floatPair .f32)])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    hpc hf ht fun _ p0 f0 e0 _ =>
    LandQ.stop (pc := 8640) (by decide +kernel) (by decide +kernel) p0 f0 e0

theorem landS8645 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    {u : TState} (hpc : u.pc = 8646) (hf : u.fault = none)
    (ht : EnvTyped (inQ 8645 (startEnv)) u) : LandQ L g u :=
  LandQ.seg hp (lo := 8646) (n := 6)
    (envOut := [(9339, .floatPair .f32), (9338, .floatPair .f32), prd 685, (1618, .bits 32),
      (1616, .bits 32), (1613, .bits 32), (5967, .bits 32), (1635, .bits 32), (9605, .bits 64),
      (1634, .bits 32), (1629, .bits 32), (6500, .bits 32), (6502, .bits 32), (6508, .bits 32),
      (6504, .bits 32), (9259, .floatPair .f32)])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    hpc hf ht fun _ p0 f0 e0 _ =>
    LandQ.stop (pc := 8652) (by decide +kernel) (by decide +kernel) p0 f0 e0

theorem landS8652 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    {u : TState} (hpc : u.pc = 8653) (hf : u.fault = none)
    (ht : EnvTyped (inQ 8652 (startEnv)) u) : LandQ L g u :=
  LandQ.seg hp (lo := 8653) (n := 2)
    (envOut := [prd 685, (1618, .bits 32), (1616, .bits 32), (1613, .bits 32),
      (5967, .bits 32), (1635, .bits 32), (9605, .bits 64), (1634, .bits 32), (1629, .bits 32),
      (6500, .bits 32), (6502, .bits 32), (6508, .bits 32), (6504, .bits 32),
      (9259, .floatPair .f32)])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    hpc hf ht fun _ p0 f0 e0 _ =>
    LandQ.stop (pc := 8655) (by decide +kernel) (by decide +kernel) p0 f0 e0

theorem landS8655 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    {u : TState} (hpc : u.pc = 8656) (hf : u.fault = none)
    (ht : EnvTyped (inQ 8655 (startEnv)) u) : LandQ L g u :=
  LandQ.seg hp (lo := 8656) (n := 1)
    (envOut := [prd 685, (1618, .bits 32), (1616, .bits 32), (1613, .bits 32),
      (5967, .bits 32), (1635, .bits 32), (9605, .bits 64), (1634, .bits 32), (1629, .bits 32),
      (6500, .bits 32), (6502, .bits 32), (6508, .bits 32), (6504, .bits 32),
      (9259, .floatPair .f32)])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    hpc hf ht fun _ p0 f0 e0 _ =>
    LandQ.stop (pc := 8657) (by decide +kernel) (by decide +kernel) p0 f0 e0

theorem landS8662 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    {u : TState} (hpc : u.pc = 8663) (hf : u.fault = none)
    (ht : EnvTyped (inQ 8662 (startEnv)) u) : LandQ L g u :=
  LandQ.seg hp (lo := 8663) (n := 6)
    (envOut := [(9347, .floatPair .f32), (9346, .floatPair .f32), prd 685, (1618, .bits 32),
      (1616, .bits 32), (1613, .bits 32), (5967, .bits 32), (1635, .bits 32), (9605, .bits 64),
      (1634, .bits 32), (1629, .bits 32), (6500, .bits 32), (6502, .bits 32), (6508, .bits 32),
      (6504, .bits 32), (9259, .floatPair .f32)])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    hpc hf ht fun _ p0 f0 e0 _ =>
    LandQ.stop (pc := 8669) (by decide +kernel) (by decide +kernel) p0 f0 e0

theorem landS8669 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    {u : TState} (hpc : u.pc = 8670) (hf : u.fault = none)
    (ht : EnvTyped (inQ 8669 (startEnv)) u) : LandQ L g u :=
  LandQ.seg hp (lo := 8670) (n := 2)
    (envOut := [prd 685, (1618, .bits 32), (1616, .bits 32), (1613, .bits 32),
      (5967, .bits 32), (1635, .bits 32), (9605, .bits 64), (1634, .bits 32), (1629, .bits 32),
      (6500, .bits 32), (6502, .bits 32), (6508, .bits 32), (6504, .bits 32),
      (9259, .floatPair .f32)])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    hpc hf ht fun _ p0 f0 e0 _ =>
    LandQ.stop (pc := 8672) (by decide +kernel) (by decide +kernel) p0 f0 e0

theorem landS8672 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    {u : TState} (hpc : u.pc = 8673) (hf : u.fault = none)
    (ht : EnvTyped (inQ 8672 (startEnv)) u) : LandQ L g u :=
  LandQ.seg hp (lo := 8673) (n := 1)
    (envOut := [prd 685, (1618, .bits 32), (1616, .bits 32), (1613, .bits 32),
      (5967, .bits 32), (1635, .bits 32), (9605, .bits 64), (1634, .bits 32), (1629, .bits 32),
      (6500, .bits 32), (6502, .bits 32), (6508, .bits 32), (6504, .bits 32),
      (9259, .floatPair .f32)])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    hpc hf ht fun _ p0 f0 e0 _ =>
    LandQ.stop (pc := 8674) (by decide +kernel) (by decide +kernel) p0 f0 e0

theorem landS8679 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    {u : TState} (hpc : u.pc = 8680) (hf : u.fault = none)
    (ht : EnvTyped (inQ 8679 (startEnv)) u) : LandQ L g u :=
  LandQ.seg hp (lo := 8680) (n := 6)
    (envOut := [(9355, .floatPair .f32), (9354, .floatPair .f32), prd 685, (1618, .bits 32),
      (1616, .bits 32), (1613, .bits 32), (5967, .bits 32), (1635, .bits 32), (9605, .bits 64),
      (1634, .bits 32), (1629, .bits 32), (6500, .bits 32), (6502, .bits 32), (6508, .bits 32),
      (6504, .bits 32), (9259, .floatPair .f32)])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    hpc hf ht fun _ p0 f0 e0 _ =>
    LandQ.stop (pc := 8686) (by decide +kernel) (by decide +kernel) p0 f0 e0

theorem landS8686 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    {u : TState} (hpc : u.pc = 8687) (hf : u.fault = none)
    (ht : EnvTyped (inQ 8686 (startEnv)) u) : LandQ L g u :=
  LandQ.seg hp (lo := 8687) (n := 2)
    (envOut := [prd 685, (1618, .bits 32), (1616, .bits 32), (1613, .bits 32),
      (5967, .bits 32), (1635, .bits 32), (9605, .bits 64), (1634, .bits 32), (1629, .bits 32),
      (6500, .bits 32), (6502, .bits 32), (6508, .bits 32), (6504, .bits 32),
      (9259, .floatPair .f32)])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    hpc hf ht fun _ p0 f0 e0 _ =>
    LandQ.stop (pc := 8689) (by decide +kernel) (by decide +kernel) p0 f0 e0

theorem landS8689 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    {u : TState} (hpc : u.pc = 8690) (hf : u.fault = none)
    (ht : EnvTyped (inQ 8689 (startEnv)) u) : LandQ L g u :=
  LandQ.seg hp (lo := 8690) (n := 1)
    (envOut := [prd 685, (1618, .bits 32), (1616, .bits 32), (1613, .bits 32),
      (5967, .bits 32), (1635, .bits 32), (9605, .bits 64), (1634, .bits 32), (1629, .bits 32),
      (6500, .bits 32), (6502, .bits 32), (6508, .bits 32), (6504, .bits 32),
      (9259, .floatPair .f32)])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    hpc hf ht fun _ p0 f0 e0 _ =>
    LandQ.stop (pc := 8691) (by decide +kernel) (by decide +kernel) p0 f0 e0

theorem landS8696 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    {u : TState} (hpc : u.pc = 8697) (hf : u.fault = none)
    (ht : EnvTyped (inQ 8696 (startEnv)) u) : LandQ L g u :=
  LandQ.seg hp (lo := 8697) (n := 6)
    (envOut := [(9363, .floatPair .f32), (9362, .floatPair .f32), prd 685, (1618, .bits 32),
      (1616, .bits 32), (1613, .bits 32), (5967, .bits 32), (1635, .bits 32), (9605, .bits 64),
      (1634, .bits 32), (1629, .bits 32), (6500, .bits 32), (6502, .bits 32), (6508, .bits 32),
      (6504, .bits 32), (9259, .floatPair .f32)])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    hpc hf ht fun _ p0 f0 e0 _ =>
    LandQ.stop (pc := 8703) (by decide +kernel) (by decide +kernel) p0 f0 e0

theorem landS8703 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    {u : TState} (hpc : u.pc = 8704) (hf : u.fault = none)
    (ht : EnvTyped (inQ 8703 (startEnv)) u) : LandQ L g u :=
  LandQ.seg hp (lo := 8704) (n := 2)
    (envOut := [prd 685, (1618, .bits 32), (1616, .bits 32), (1613, .bits 32),
      (5967, .bits 32), (1635, .bits 32), (9605, .bits 64), (1634, .bits 32), (1629, .bits 32),
      (6500, .bits 32), (6502, .bits 32), (6508, .bits 32), (6504, .bits 32),
      (9259, .floatPair .f32)])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    hpc hf ht fun _ p0 f0 e0 _ =>
    LandQ.stop (pc := 8706) (by decide +kernel) (by decide +kernel) p0 f0 e0

theorem landS8706 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    {u : TState} (hpc : u.pc = 8707) (hf : u.fault = none)
    (ht : EnvTyped (inQ 8706 (startEnv)) u) : LandQ L g u :=
  LandQ.seg hp (lo := 8707) (n := 1)
    (envOut := [prd 685, (1618, .bits 32), (1616, .bits 32), (1613, .bits 32),
      (5967, .bits 32), (1635, .bits 32), (9605, .bits 64), (1634, .bits 32), (1629, .bits 32),
      (6500, .bits 32), (6502, .bits 32), (6508, .bits 32), (6504, .bits 32),
      (9259, .floatPair .f32)])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    hpc hf ht fun _ p0 f0 e0 _ =>
    LandQ.stop (pc := 8708) (by decide +kernel) (by decide +kernel) p0 f0 e0

theorem landS8713 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    {u : TState} (hpc : u.pc = 8714) (hf : u.fault = none)
    (ht : EnvTyped (inQ 8713 (startEnv)) u) : LandQ L g u :=
  LandQ.seg hp (lo := 8714) (n := 6)
    (envOut := [(9371, .floatPair .f32), (9370, .floatPair .f32), prd 685, (1618, .bits 32),
      (1616, .bits 32), (1613, .bits 32), (5967, .bits 32), (1635, .bits 32), (9605, .bits 64),
      (1634, .bits 32), (1629, .bits 32), (6500, .bits 32), (6502, .bits 32), (6508, .bits 32),
      (6504, .bits 32), (9259, .floatPair .f32)])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    hpc hf ht fun _ p0 f0 e0 _ =>
    LandQ.stop (pc := 8720) (by decide +kernel) (by decide +kernel) p0 f0 e0

theorem landS8720 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    {u : TState} (hpc : u.pc = 8721) (hf : u.fault = none)
    (ht : EnvTyped (inQ 8720 (startEnv)) u) : LandQ L g u :=
  LandQ.seg hp (lo := 8721) (n := 2)
    (envOut := [prd 685, (1618, .bits 32), (1616, .bits 32), (1613, .bits 32),
      (5967, .bits 32), (1635, .bits 32), (9605, .bits 64), (1634, .bits 32), (1629, .bits 32),
      (6500, .bits 32), (6502, .bits 32), (6508, .bits 32), (6504, .bits 32),
      (9259, .floatPair .f32)])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    hpc hf ht fun _ p0 f0 e0 _ =>
    LandQ.stop (pc := 8723) (by decide +kernel) (by decide +kernel) p0 f0 e0

theorem landS8723 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    {u : TState} (hpc : u.pc = 8724) (hf : u.fault = none)
    (ht : EnvTyped (inQ 8723 (startEnv)) u) : LandQ L g u :=
  LandQ.seg hp (lo := 8724) (n := 1)
    (envOut := [prd 685, (1618, .bits 32), (1616, .bits 32), (1613, .bits 32),
      (5967, .bits 32), (1635, .bits 32), (9605, .bits 64), (1634, .bits 32), (1629, .bits 32),
      (6500, .bits 32), (6502, .bits 32), (6508, .bits 32), (6504, .bits 32),
      (9259, .floatPair .f32)])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    hpc hf ht fun _ p0 f0 e0 _ =>
    LandQ.stop (pc := 8725) (by decide +kernel) (by decide +kernel) p0 f0 e0

theorem landS8725 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    {u : TState} (hpc : u.pc = 8726) (hf : u.fault = none)
    (ht : EnvTyped (inQ 8725 (startEnv)) u) : LandQ L g u :=
  LandQ.seg hp (lo := 8726) (n := 4)
    (envOut := [(9375, .floatPair .f32), (9374, .floatPair .f32), (9373, .floatPair .f32),
      (9372, .floatPair .f32), prd 685, (1618, .bits 32), (1616, .bits 32), (1613, .bits 32),
      (5967, .bits 32), (1635, .bits 32), (9605, .bits 64), (1634, .bits 32), (1629, .bits 32),
      (6500, .bits 32), (6502, .bits 32), (6508, .bits 32), (6504, .bits 32),
      (9259, .floatPair .f32)])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    hpc hf ht fun _ p0 f0 e0 _ =>
    LandQ.stop (pc := 8730) (by decide +kernel) (by decide +kernel) p0 f0 e0

theorem landS8730 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    {u : TState} (hpc : u.pc = 8731) (hf : u.fault = none)
    (ht : EnvTyped (inQ 8730 (startEnv)) u) : LandQ L g u :=
  LandQ.seg hp (lo := 8731) (n := 6)
    (envOut := [(9379, .floatPair .f32), (9378, .floatPair .f32), prd 685, (1618, .bits 32),
      (1616, .bits 32), (1613, .bits 32), (5967, .bits 32), (1635, .bits 32), (9605, .bits 64),
      (1634, .bits 32), (1629, .bits 32), (6500, .bits 32), (6502, .bits 32), (6508, .bits 32),
      (6504, .bits 32), (9259, .floatPair .f32)])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    hpc hf ht fun _ p0 f0 e0 _ =>
    LandQ.stop (pc := 8737) (by decide +kernel) (by decide +kernel) p0 f0 e0

theorem landS8737 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    {u : TState} (hpc : u.pc = 8738) (hf : u.fault = none)
    (ht : EnvTyped (inQ 8737 (startEnv)) u) : LandQ L g u :=
  LandQ.seg hp (lo := 8738) (n := 2)
    (envOut := [prd 685, (1618, .bits 32), (1616, .bits 32), (1613, .bits 32),
      (5967, .bits 32), (1635, .bits 32), (9605, .bits 64), (1634, .bits 32), (1629, .bits 32),
      (6500, .bits 32), (6502, .bits 32), (6508, .bits 32), (6504, .bits 32),
      (9259, .floatPair .f32)])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    hpc hf ht fun _ p0 f0 e0 _ =>
    LandQ.stop (pc := 8740) (by decide +kernel) (by decide +kernel) p0 f0 e0

theorem landS8740 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    {u : TState} (hpc : u.pc = 8741) (hf : u.fault = none)
    (ht : EnvTyped (inQ 8740 (startEnv)) u) : LandQ L g u :=
  LandQ.seg hp (lo := 8741) (n := 1)
    (envOut := [prd 685, (1618, .bits 32), (1616, .bits 32), (1613, .bits 32),
      (5967, .bits 32), (1635, .bits 32), (9605, .bits 64), (1634, .bits 32), (1629, .bits 32),
      (6500, .bits 32), (6502, .bits 32), (6508, .bits 32), (6504, .bits 32),
      (9259, .floatPair .f32)])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    hpc hf ht fun _ p0 f0 e0 _ =>
    LandQ.stop (pc := 8742) (by decide +kernel) (by decide +kernel) p0 f0 e0

theorem landS8742 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    {u : TState} (hpc : u.pc = 8743) (hf : u.fault = none)
    (ht : EnvTyped (inQ 8742 (startEnv)) u) : LandQ L g u :=
  LandQ.seg hp (lo := 8743) (n := 4)
    (envOut := [(9383, .floatPair .f32), (9382, .floatPair .f32), (9381, .floatPair .f32),
      (9380, .floatPair .f32), prd 685, (1618, .bits 32), (1616, .bits 32), (1613, .bits 32),
      (5967, .bits 32), (1635, .bits 32), (9605, .bits 64), (1634, .bits 32), (1629, .bits 32),
      (6500, .bits 32), (6502, .bits 32), (6508, .bits 32), (6504, .bits 32),
      (9259, .floatPair .f32)])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    hpc hf ht fun _ p0 f0 e0 _ =>
    LandQ.stop (pc := 8747) (by decide +kernel) (by decide +kernel) p0 f0 e0

theorem landS8747 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    {u : TState} (hpc : u.pc = 8748) (hf : u.fault = none)
    (ht : EnvTyped (inQ 8747 (startEnv)) u) : LandQ L g u :=
  LandQ.seg hp (lo := 8748) (n := 6)
    (envOut := [(9387, .floatPair .f32), (9386, .floatPair .f32), prd 685, (1618, .bits 32),
      (1616, .bits 32), (1613, .bits 32), (5967, .bits 32), (1635, .bits 32), (9605, .bits 64),
      (1634, .bits 32), (1629, .bits 32), (6500, .bits 32), (6502, .bits 32), (6508, .bits 32),
      (6504, .bits 32)])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    hpc hf ht fun _ p0 f0 e0 _ =>
    LandQ.stop (pc := 8754) (by decide +kernel) (by decide +kernel) p0 f0 e0

theorem landS8754 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    {u : TState} (hpc : u.pc = 8755) (hf : u.fault = none)
    (ht : EnvTyped (inQ 8754 (startEnv)) u) : LandQ L g u :=
  LandQ.seg hp (lo := 8755) (n := 2)
    (envOut := [prd 685, (1618, .bits 32), (1616, .bits 32), (1613, .bits 32),
      (5967, .bits 32), (1635, .bits 32), (9605, .bits 64), (1634, .bits 32), (1629, .bits 32),
      (6500, .bits 32), (6502, .bits 32), (6508, .bits 32), (6504, .bits 32)])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    hpc hf ht fun _ p0 f0 e0 _ =>
    LandQ.stop (pc := 8757) (by decide +kernel) (by decide +kernel) p0 f0 e0

theorem landS8757 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (_hp : Pre p L m)
    {u : TState} (hpc : u.pc = 8758) (hf : u.fault = none)
    (ht : EnvTyped (inQ 8757 (startEnv)) u) : LandQ L g u :=
  LandQ.stop (pc := 8758) (by decide +kernel) (by decide +kernel) hpc hf ht

theorem landS8758 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (_hp : Pre p L m)
    {u : TState} (hpc : u.pc = 8759) (hf : u.fault = none)
    (ht : EnvTyped (inQ 8758 (startEnv)) u) : LandQ L g u :=
  LandQ.stop (pc := 8759) (by decide +kernel) (by decide +kernel) hpc hf ht

theorem landS8759 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (_hp : Pre p L m)
    {u : TState} (hpc : u.pc = 8760) (hf : u.fault = none)
    (ht : EnvTyped (inQ 8759 (startEnv)) u) : LandQ L g u :=
  LandQ.stop (pc := 8760) (by decide +kernel) (by decide +kernel) hpc hf ht

theorem landS8760 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (_hp : Pre p L m)
    {u : TState} (hpc : u.pc = 8761) (hf : u.fault = none)
    (ht : EnvTyped (inQ 8760 (startEnv)) u) : LandQ L g u :=
  LandQ.stop (pc := 8761) (by decide +kernel) (by decide +kernel) hpc hf ht

theorem landS8761 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (_hp : Pre p L m)
    {u : TState} (hpc : u.pc = 8762) (hf : u.fault = none)
    (ht : EnvTyped (inQ 8761 (startEnv)) u) : LandQ L g u :=
  LandQ.stop (pc := 8762) (by decide +kernel) (by decide +kernel) hpc hf ht

theorem landS8762 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (_hp : Pre p L m)
    {u : TState} (hpc : u.pc = 8763) (hf : u.fault = none)
    (ht : EnvTyped (inQ 8762 (startEnv)) u) : LandQ L g u :=
  LandQ.stop (pc := 8763) (by decide +kernel) (by decide +kernel) hpc hf ht

theorem landS8763 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (_hp : Pre p L m)
    {u : TState} (hpc : u.pc = 8764) (hf : u.fault = none)
    (ht : EnvTyped (inQ 8763 (startEnv)) u) : LandQ L g u :=
  LandQ.stop (pc := 8764) (by decide +kernel) (by decide +kernel) hpc hf ht

theorem landS8769 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (_hp : Pre p L m)
    {u : TState} (hpc : u.pc = 8770) (hf : u.fault = none)
    (ht : EnvTyped (inQ 8769 (startEnv)) u) : LandQ L g u :=
  LandQ.gbra (pc := 8770) (pr := 9890) (tgt := 8772) (neg := false)
    (uni := true) (by decide +kernel) (by decide +kernel)
    hpc hf ht
    (fun _ p0 f0 r0 =>
    have e0 := envTyped_of_regs ht r0
    LandQ.stop (pc := 8772) (by decide +kernel) (by decide +kernel) p0 f0 e0
    )
    (fun _ p0 f0 r0 =>
    have e0 := envTyped_of_regs ht r0
    LandQ.bra (pc := 8771) (tgt := 8769) (uni := true) (by decide +kernel)
      p0 f0 fun _ p1 f1 r1 =>
      have e1 := envTyped_of_regs e0 r1
      LandQ.stop (pc := 8769) (by decide +kernel) (by decide +kernel) p1 f1 e1
    )

theorem landS8781 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    {u : TState} (hpc : u.pc = 8782) (hf : u.fault = none)
    (ht : EnvTyped (inQ 8781 (startEnv)) u) : LandQ L g u :=
  LandQ.seg hp (lo := 8782) (n := 6)
    (envOut := [(9399, .floatPair .f32), (9398, .floatPair .f32), prd 685, (1618, .bits 32),
      (1616, .bits 32), (1613, .bits 32), (1653, .float .f32), (5967, .bits 32), (1635, .bits 32),
      (9605, .bits 64), (1634, .bits 32), (9391, .floatPair .f32), (1629, .bits 32),
      (6500, .bits 32), (6502, .bits 32), (6508, .bits 32), (6504, .bits 32)])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    hpc hf ht fun _ p0 f0 e0 _ =>
    LandQ.stop (pc := 8788) (by decide +kernel) (by decide +kernel) p0 f0 e0

theorem landS8788 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    {u : TState} (hpc : u.pc = 8789) (hf : u.fault = none)
    (ht : EnvTyped (inQ 8788 (startEnv)) u) : LandQ L g u :=
  LandQ.seg hp (lo := 8789) (n := 3)
    (envOut := [prd 685, (1618, .bits 32), (1616, .bits 32), (1613, .bits 32),
      (1653, .float .f32), (5967, .bits 32), (1635, .bits 32), (9605, .bits 64), (1634, .bits 32),
      (9391, .floatPair .f32), (1629, .bits 32), (6500, .bits 32), (6502, .bits 32),
      (6508, .bits 32), (6504, .bits 32)])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    hpc hf ht fun _ p0 f0 e0 _ =>
    LandQ.stop (pc := 8792) (by decide +kernel) (by decide +kernel) p0 f0 e0

theorem landS8792 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    {u : TState} (hpc : u.pc = 8793) (hf : u.fault = none)
    (ht : EnvTyped (inQ 8792 (startEnv)) u) : LandQ L g u :=
  LandQ.seg hp (lo := 8793) (n := 2)
    (envOut := [(6814, .bits 32), prd 685, (1618, .bits 32), (1616, .bits 32),
      (1613, .bits 32), (1653, .float .f32), (5967, .bits 32), (1635, .bits 32), (9605, .bits 64),
      (1634, .bits 32), (9391, .floatPair .f32), (1629, .bits 32), (6500, .bits 32),
      (6502, .bits 32), (6508, .bits 32), (6504, .bits 32)])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    hpc hf ht fun _ p0 f0 e0 _ =>
    LandQ.stop (pc := 8795) (by decide +kernel) (by decide +kernel) p0 f0 e0

theorem landS8800 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    {u : TState} (hpc : u.pc = 8801) (hf : u.fault = none)
    (ht : EnvTyped (inQ 8800 (startEnv)) u) : LandQ L g u :=
  LandQ.seg hp (lo := 8801) (n := 6)
    (envOut := [(9407, .floatPair .f32), (9406, .floatPair .f32), prd 685, (1618, .bits 32),
      (1616, .bits 32), (1613, .bits 32), (1653, .float .f32), (5967, .bits 32), (1635, .bits 32),
      (9605, .bits 64), (1634, .bits 32), (9391, .floatPair .f32), (1629, .bits 32),
      (6500, .bits 32), (6502, .bits 32), (6508, .bits 32), (6504, .bits 32), (6814, .bits 32)])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    hpc hf ht fun _ p0 f0 e0 _ =>
    LandQ.stop (pc := 8807) (by decide +kernel) (by decide +kernel) p0 f0 e0

theorem landS8807 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    {u : TState} (hpc : u.pc = 8808) (hf : u.fault = none)
    (ht : EnvTyped (inQ 8807 (startEnv)) u) : LandQ L g u :=
  LandQ.seg hp (lo := 8808) (n := 3)
    (envOut := [prd 685, (1618, .bits 32), (1616, .bits 32), (1613, .bits 32),
      (1653, .float .f32), (5967, .bits 32), (1635, .bits 32), (9605, .bits 64), (1634, .bits 32),
      (9391, .floatPair .f32), (1629, .bits 32), (6500, .bits 32), (6502, .bits 32),
      (6508, .bits 32), (6504, .bits 32)])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    hpc hf ht fun _ p0 f0 e0 _ =>
    LandQ.stop (pc := 8811) (by decide +kernel) (by decide +kernel) p0 f0 e0

theorem landS8811 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    {u : TState} (hpc : u.pc = 8812) (hf : u.fault = none)
    (ht : EnvTyped (inQ 8811 (startEnv)) u) : LandQ L g u :=
  LandQ.seg hp (lo := 8812) (n := 2)
    (envOut := [(6833, .bits 32), prd 685, (1618, .bits 32), (1616, .bits 32),
      (1613, .bits 32), (1653, .float .f32), (5967, .bits 32), (1635, .bits 32), (9605, .bits 64),
      (1634, .bits 32), (9391, .floatPair .f32), (1629, .bits 32), (6500, .bits 32),
      (6502, .bits 32)])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    hpc hf ht fun _ p0 f0 e0 _ =>
    LandQ.stop (pc := 8814) (by decide +kernel) (by decide +kernel) p0 f0 e0

theorem landS8819 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    {u : TState} (hpc : u.pc = 8820) (hf : u.fault = none)
    (ht : EnvTyped (inQ 8819 (startEnv)) u) : LandQ L g u :=
  LandQ.seg hp (lo := 8820) (n := 6)
    (envOut := [(9415, .floatPair .f32), (9414, .floatPair .f32), prd 685, (1618, .bits 32),
      (1616, .bits 32), (1613, .bits 32), (1653, .float .f32), (5967, .bits 32), (1635, .bits 32),
      (9605, .bits 64), (1634, .bits 32), (9391, .floatPair .f32), (1629, .bits 32),
      (6500, .bits 32), (6833, .bits 32), (6502, .bits 32)])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    hpc hf ht fun _ p0 f0 e0 _ =>
    LandQ.stop (pc := 8826) (by decide +kernel) (by decide +kernel) p0 f0 e0

theorem landS8826 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    {u : TState} (hpc : u.pc = 8827) (hf : u.fault = none)
    (ht : EnvTyped (inQ 8826 (startEnv)) u) : LandQ L g u :=
  LandQ.seg hp (lo := 8827) (n := 3)
    (envOut := [prd 685, (1618, .bits 32), (1616, .bits 32), (1613, .bits 32),
      (1653, .float .f32), (5967, .bits 32), (1635, .bits 32), (9605, .bits 64), (1634, .bits 32),
      (9391, .floatPair .f32), (1629, .bits 32), (6500, .bits 32), (6833, .bits 32),
      (6502, .bits 32)])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    hpc hf ht fun _ p0 f0 e0 _ =>
    LandQ.stop (pc := 8830) (by decide +kernel) (by decide +kernel) p0 f0 e0

theorem landS8830 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    {u : TState} (hpc : u.pc = 8831) (hf : u.fault = none)
    (ht : EnvTyped (inQ 8830 (startEnv)) u) : LandQ L g u :=
  LandQ.seg hp (lo := 8831) (n := 2)
    (envOut := [(6852, .bits 32), prd 685, (1618, .bits 32), (1616, .bits 32),
      (1613, .bits 32), (1653, .float .f32), (5967, .bits 32), (1635, .bits 32), (9605, .bits 64),
      (1634, .bits 32), (9391, .floatPair .f32), (1629, .bits 32), (6500, .bits 32)])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    hpc hf ht fun _ p0 f0 e0 _ =>
    LandQ.stop (pc := 8833) (by decide +kernel) (by decide +kernel) p0 f0 e0

theorem landS8833 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    {u : TState} (hpc : u.pc = 8834) (hf : u.fault = none)
    (ht : EnvTyped (inQ 8833 (startEnv)) u) : LandQ L g u :=
  LandQ.seg hp (lo := 8834) (n := 4)
    (envOut := [(9419, .floatPair .f32), (9418, .floatPair .f32), (9417, .floatPair .f32),
      (9416, .floatPair .f32), prd 685, (1618, .bits 32), (1616, .bits 32), (1613, .bits 32),
      (1653, .float .f32), (5967, .bits 32), (1635, .bits 32), (9605, .bits 64), (1634, .bits 32),
      (9391, .floatPair .f32), (1629, .bits 32), (6852, .bits 32), (6500, .bits 32)])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    hpc hf ht fun _ p0 f0 e0 _ =>
    LandQ.stop (pc := 8838) (by decide +kernel) (by decide +kernel) p0 f0 e0

theorem landS8838 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    {u : TState} (hpc : u.pc = 8839) (hf : u.fault = none)
    (ht : EnvTyped (inQ 8838 (startEnv)) u) : LandQ L g u :=
  LandQ.seg hp (lo := 8839) (n := 6)
    (envOut := [(9423, .floatPair .f32), (9422, .floatPair .f32), prd 685, (1618, .bits 32),
      (1616, .bits 32), (1613, .bits 32), (1653, .float .f32), (5967, .bits 32), (1635, .bits 32),
      (9605, .bits 64), (1634, .bits 32), (9391, .floatPair .f32), (1629, .bits 32),
      (6852, .bits 32), (6500, .bits 32)])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    hpc hf ht fun _ p0 f0 e0 _ =>
    LandQ.stop (pc := 8845) (by decide +kernel) (by decide +kernel) p0 f0 e0

theorem landS8845 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    {u : TState} (hpc : u.pc = 8846) (hf : u.fault = none)
    (ht : EnvTyped (inQ 8845 (startEnv)) u) : LandQ L g u :=
  LandQ.seg hp (lo := 8846) (n := 3)
    (envOut := [prd 685, (1618, .bits 32), (1616, .bits 32), (1613, .bits 32),
      (1653, .float .f32), (5967, .bits 32), (1635, .bits 32), (9605, .bits 64), (1634, .bits 32),
      (9391, .floatPair .f32), (1629, .bits 32)])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    hpc hf ht fun _ p0 f0 e0 _ =>
    LandQ.stop (pc := 8849) (by decide +kernel) (by decide +kernel) p0 f0 e0

theorem landS8849 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    {u : TState} (hpc : u.pc = 8850) (hf : u.fault = none)
    (ht : EnvTyped (inQ 8849 (startEnv)) u) : LandQ L g u :=
  LandQ.seg hp (lo := 8850) (n := 1)
    (envOut := [prd 685, (1618, .bits 32), (1616, .bits 32), (1613, .bits 32),
      (1653, .float .f32), (5967, .bits 32), (1635, .bits 32), (9605, .bits 64), (1634, .bits 32),
      (9391, .floatPair .f32), (1629, .bits 32)])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    hpc hf ht fun _ p0 f0 e0 _ =>
    LandQ.stop (pc := 8851) (by decide +kernel) (by decide +kernel) p0 f0 e0

theorem landS8851 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    {u : TState} (hpc : u.pc = 8852) (hf : u.fault = none)
    (ht : EnvTyped (inQ 8851 (startEnv)) u) : LandQ L g u :=
  LandQ.seg hp (lo := 8852) (n := 4)
    (envOut := [(9427, .floatPair .f32), (9426, .floatPair .f32), (9425, .floatPair .f32),
      (9424, .floatPair .f32), prd 685, (1618, .bits 32), (1616, .bits 32), (1613, .bits 32),
      (1653, .float .f32), (5967, .bits 32), (1635, .bits 32), (9605, .bits 64), (1634, .bits 32),
      (9391, .floatPair .f32), (1629, .bits 32)])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    hpc hf ht fun _ p0 f0 e0 _ =>
    LandQ.stop (pc := 8856) (by decide +kernel) (by decide +kernel) p0 f0 e0

theorem landS8856 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    {u : TState} (hpc : u.pc = 8857) (hf : u.fault = none)
    (ht : EnvTyped (inQ 8856 (startEnv)) u) : LandQ L g u :=
  LandQ.seg hp (lo := 8857) (n := 6)
    (envOut := [(9431, .floatPair .f32), (9430, .floatPair .f32), prd 685, (1618, .bits 32),
      (1616, .bits 32), (1613, .bits 32), (1653, .float .f32), (5967, .bits 32), (1635, .bits 32),
      (9605, .bits 64), (1634, .bits 32), (9391, .floatPair .f32), (1629, .bits 32)])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    hpc hf ht fun _ p0 f0 e0 _ =>
    LandQ.stop (pc := 8863) (by decide +kernel) (by decide +kernel) p0 f0 e0

theorem landS8863 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    {u : TState} (hpc : u.pc = 8864) (hf : u.fault = none)
    (ht : EnvTyped (inQ 8863 (startEnv)) u) : LandQ L g u :=
  LandQ.seg hp (lo := 8864) (n := 2)
    (envOut := [prd 685, (1618, .bits 32), (1616, .bits 32), (1613, .bits 32),
      (1653, .float .f32), (5967, .bits 32), (1635, .bits 32), (9605, .bits 64), (1634, .bits 32),
      (9391, .floatPair .f32), (1629, .bits 32)])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    hpc hf ht fun _ p0 f0 e0 _ =>
    LandQ.stop (pc := 8866) (by decide +kernel) (by decide +kernel) p0 f0 e0

theorem landS8866 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    {u : TState} (hpc : u.pc = 8867) (hf : u.fault = none)
    (ht : EnvTyped (inQ 8866 (startEnv)) u) : LandQ L g u :=
  LandQ.seg hp (lo := 8867) (n := 1)
    (envOut := [prd 685, (1618, .bits 32), (1616, .bits 32), (1613, .bits 32),
      (1653, .float .f32), (5967, .bits 32), (1635, .bits 32), (9605, .bits 64), (1634, .bits 32),
      (9391, .floatPair .f32), (1629, .bits 32)])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    hpc hf ht fun _ p0 f0 e0 _ =>
    LandQ.stop (pc := 8868) (by decide +kernel) (by decide +kernel) p0 f0 e0

theorem landS8868 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    {u : TState} (hpc : u.pc = 8869) (hf : u.fault = none)
    (ht : EnvTyped (inQ 8868 (startEnv)) u) : LandQ L g u :=
  LandQ.seg hp (lo := 8869) (n := 4)
    (envOut := [(9435, .floatPair .f32), (9434, .floatPair .f32), (9433, .floatPair .f32),
      (9432, .floatPair .f32), prd 685, (1618, .bits 32), (1616, .bits 32), (1613, .bits 32),
      (1653, .float .f32), (5967, .bits 32), (1635, .bits 32), (9605, .bits 64), (1634, .bits 32),
      (9391, .floatPair .f32), (1629, .bits 32)])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    hpc hf ht fun _ p0 f0 e0 _ =>
    LandQ.stop (pc := 8873) (by decide +kernel) (by decide +kernel) p0 f0 e0

theorem landS8873 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    {u : TState} (hpc : u.pc = 8874) (hf : u.fault = none)
    (ht : EnvTyped (inQ 8873 (startEnv)) u) : LandQ L g u :=
  LandQ.seg hp (lo := 8874) (n := 6)
    (envOut := [(9439, .floatPair .f32), (9438, .floatPair .f32), prd 685, (1618, .bits 32),
      (1616, .bits 32), (1613, .bits 32), (1653, .float .f32), (5967, .bits 32), (1635, .bits 32),
      (9605, .bits 64), (1634, .bits 32), (9391, .floatPair .f32), (1629, .bits 32)])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    hpc hf ht fun _ p0 f0 e0 _ =>
    LandQ.stop (pc := 8880) (by decide +kernel) (by decide +kernel) p0 f0 e0

theorem landS8880 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    {u : TState} (hpc : u.pc = 8881) (hf : u.fault = none)
    (ht : EnvTyped (inQ 8880 (startEnv)) u) : LandQ L g u :=
  LandQ.seg hp (lo := 8881) (n := 2)
    (envOut := [prd 685, (1618, .bits 32), (1616, .bits 32), (1613, .bits 32),
      (1653, .float .f32), (5967, .bits 32), (1635, .bits 32), (9605, .bits 64), (1634, .bits 32),
      (9391, .floatPair .f32), (1629, .bits 32)])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    hpc hf ht fun _ p0 f0 e0 _ =>
    LandQ.stop (pc := 8883) (by decide +kernel) (by decide +kernel) p0 f0 e0
end
end PTX.Kernels.TmlFa4Fwd.Proof.CorrStrict
