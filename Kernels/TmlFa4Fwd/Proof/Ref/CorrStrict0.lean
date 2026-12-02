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

/-! ## The generated landings of the correction crossings -/

theorem landS7746 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (_hp : Pre p L m)
    {u : TState} (hpc : u.pc = 7747) (hf : u.fault = none)
    (ht : EnvTyped (inQ 7746 ([(7277, .bits 32)] ++ startEnv)) u) : LandQ L g u :=
  LandQ.stop (pc := 7747) (by decide +kernel) (by decide +kernel) hpc hf ht

theorem landS7747 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    {u : TState} (hpc : u.pc = 7748) (hf : u.fault = none)
    (ht : EnvTyped (inQ 7747 (startEnv)) u) : LandQ L g u :=
  LandQ.seg hp (lo := 7748) (n := 4)
    (envOut := [(1613, .bits 32), (1612, .bits 32), (7277, .bits 32)])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    hpc hf ht fun _ p0 f0 e0 _ =>
    LandQ.stop (pc := 7752) (by decide +kernel) (by decide +kernel) p0 f0 e0

theorem landS7752 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    {u : TState} (hpc : u.pc = 7753) (hf : u.fault = none)
    (ht : EnvTyped (inQ 7752 (startEnv)) u) : LandQ L g u :=
  LandQ.seg hp (lo := 7753) (n := 1)
    (envOut := [(1613, .bits 32), (1612, .bits 32), (7277, .bits 32)])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    hpc hf ht fun _ p0 f0 e0 _ =>
    LandQ.stop (pc := 7754) (by decide +kernel) (by decide +kernel) p0 f0 e0

theorem landS7754 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    {u : TState} (hpc : u.pc = 7755) (hf : u.fault = none)
    (ht : EnvTyped (inQ 7754 (startEnv)) u) : LandQ L g u :=
  LandQ.seg hp (lo := 7755) (n := 3)
    (envOut := [(7267, .bits 32), prd 682, (1616, .bits 32), (7506, .bits 64),
      (1613, .bits 32), (1612, .bits 32), (7277, .bits 32)])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    hpc hf ht fun _ p0 f0 e0 _ =>
    LandQ.gbra (pc := 7758) (pr := 682) (tgt := 7762) (neg := false)
      (uni := false) (by decide +kernel) (by decide +kernel)
      p0 f0 e0
      (fun _ p1 f1 r1 =>
      have e1 := envTyped_of_regs e0 r1
      LandQ.stop (pc := 7762) (by decide +kernel) (by decide +kernel) p1 f1 e1
      )
      (fun _ p1 f1 r1 =>
      have e1 := envTyped_of_regs e0 r1
      LandQ.seg hp (lo := 7759) (n := 2)
        (envOut := [(1616, .bits 32), (1613, .bits 32), (1612, .bits 32), (7277, .bits 32)])
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        p1 f1 e1 fun _ p2 f2 e2 _ =>
        LandQ.stop (pc := 7761) (by decide +kernel) (by decide +kernel) p2 f2 e2
      )

theorem landS7761 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (_hp : Pre p L m)
    {u : TState} (hpc : u.pc = 7762) (hf : u.fault = none)
    (ht : EnvTyped (inQ 7761 (startEnv)) u) : LandQ L g u :=
  LandQ.stop (pc := 7762) (by decide +kernel) (by decide +kernel) hpc hf ht

theorem landS7762 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    {u : TState} (hpc : u.pc = 7763) (hf : u.fault = none)
    (ht : EnvTyped (inQ 7762 (startEnv)) u) : LandQ L g u :=
  LandQ.seg hp (lo := 7763) (n := 6)
    (envOut := [prd 685, (7270, .bits 32), (1617, .bits 32), (1616, .bits 32),
      (1613, .bits 32), (1612, .bits 32), (7277, .bits 32)])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    hpc hf ht fun _ p0 f0 e0 _ =>
    LandQ.gbra (pc := 7769) (pr := 685) (tgt := 7780) (neg := false)
      (uni := false) (by decide +kernel) (by decide +kernel)
      p0 f0 e0
      (fun _ p1 f1 r1 =>
      have e1 := envTyped_of_regs e0 r1
      LandQ.seg hp (lo := 7780) (n := 1)
        (envOut := [(7142, .bits 32), prd 685, (7270, .bits 32), (1616, .bits 32),
          (1613, .bits 32), (1612, .bits 32), (7277, .bits 32)])
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        p1 f1 e1 fun _ p2 f2 e2 _ =>
        LandQ.stop (pc := 7781) (by decide +kernel) (by decide +kernel) p2 f2 e2
      )
      (fun _ p1 f1 r1 =>
      have e1 := envTyped_of_regs e0 r1
      LandQ.seg hp (lo := 7770) (n := 11)
        (envOut := [(7142, .bits 32), (7270, .bits 32), prd 685, (7270, .bits 32),
          (1616, .bits 32), (1613, .bits 32), (1612, .bits 32), (7277, .bits 32)])
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        p1 f1 e1 fun _ p2 f2 e2 _ =>
        LandQ.stop (pc := 7781) (by decide +kernel) (by decide +kernel) p2 f2 e2
      )

theorem landS7781 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    {u : TState} (hpc : u.pc = 7782) (hf : u.fault = none)
    (ht : EnvTyped (inQ 7781 (startEnv)) u) : LandQ L g u :=
  LandQ.seg hp (lo := 7782) (n := 3)
    (envOut := [(5878, .bits 32), prd 685, (1616, .bits 32), (1613, .bits 32),
      (1612, .bits 32), (7277, .bits 32), (7142, .bits 32)])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    hpc hf ht fun _ p0 f0 e0 _ =>
    LandQ.stop (pc := 7785) (by decide +kernel) (by decide +kernel) p0 f0 e0

theorem landS7785 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    {u : TState} (hpc : u.pc = 7786) (hf : u.fault = none)
    (ht : EnvTyped (inQ 7785 (startEnv)) u) : LandQ L g u :=
  LandQ.seg hp (lo := 7786) (n := 3)
    (envOut := [(5881, .bits 32), prd 685, (1616, .bits 32), (1613, .bits 32),
      (1612, .bits 32), (7277, .bits 32), (7142, .bits 32)])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    hpc hf ht fun _ p0 f0 e0 _ =>
    LandQ.stop (pc := 7789) (by decide +kernel) (by decide +kernel) p0 f0 e0

theorem landS7789 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    {u : TState} (hpc : u.pc = 7790) (hf : u.fault = none)
    (ht : EnvTyped (inQ 7789 (startEnv)) u) : LandQ L g u :=
  LandQ.seg hp (lo := 7790) (n := 3)
    (envOut := [(5884, .bits 32), prd 685, (1616, .bits 32), (1613, .bits 32),
      (1612, .bits 32), (7277, .bits 32), (7142, .bits 32)])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    hpc hf ht fun _ p0 f0 e0 _ =>
    LandQ.stop (pc := 7793) (by decide +kernel) (by decide +kernel) p0 f0 e0

theorem landS7793 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    {u : TState} (hpc : u.pc = 7794) (hf : u.fault = none)
    (ht : EnvTyped (inQ 7793 (startEnv)) u) : LandQ L g u :=
  LandQ.seg hp (lo := 7794) (n := 3)
    (envOut := [(5887, .bits 32), prd 685, (1616, .bits 32), (1613, .bits 32),
      (1612, .bits 32), (7277, .bits 32), (7142, .bits 32)])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    hpc hf ht fun _ p0 f0 e0 _ =>
    LandQ.stop (pc := 7797) (by decide +kernel) (by decide +kernel) p0 f0 e0

theorem landS7797 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    {u : TState} (hpc : u.pc = 7798) (hf : u.fault = none)
    (ht : EnvTyped (inQ 7797 (startEnv)) u) : LandQ L g u :=
  LandQ.seg hp (lo := 7798) (n := 3)
    (envOut := [(7271, .bits 32), prd 685, (1616, .bits 32), (1613, .bits 32),
      (1612, .bits 32), (7277, .bits 32), (7142, .bits 32)])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    hpc hf ht fun _ p0 f0 e0 _ =>
    LandQ.stop (pc := 7801) (by decide +kernel) (by decide +kernel) p0 f0 e0

theorem landS7821 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    {u : TState} (hpc : u.pc = 7822) (hf : u.fault = none)
    (ht : EnvTyped (inQ 7821 (startEnv)) u) : LandQ L g u :=
  LandQ.seg hp (lo := 7822) (n := 1)
    (envOut := [prd 697, (7269, .bits 32), prd 685, (1618, .bits 32), (1616, .bits 32),
      (1613, .bits 32), (1612, .bits 32), (7277, .bits 32), (7142, .bits 32), (1619, .bits 32),
      (7273, .bits 32), (7268, .bits 32), (1621, .bits 32)])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    hpc hf ht fun _ p0 f0 e0 _ =>
    LandQ.stop (pc := 7823) (by decide +kernel) (by decide +kernel) p0 f0 e0

theorem landS7823 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    {u : TState} (hpc : u.pc = 7824) (hf : u.fault = none)
    (ht : EnvTyped (inQ 7823 (startEnv)) u) : LandQ L g u :=
  LandQ.seg hp (lo := 7824) (n := 4)
    (envOut := [prd 699, (7270, .bits 32), (1622, .bits 32), prd 685, (1618, .bits 32),
      (1616, .bits 32), (1613, .bits 32), (1612, .bits 32), (7277, .bits 32), (7142, .bits 32),
      (1619, .bits 32), (7273, .bits 32), (7268, .bits 32)])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    hpc hf ht fun _ p0 f0 e0 _ =>
    LandQ.gbra (pc := 7828) (pr := 699) (tgt := 7839) (neg := false)
      (uni := false) (by decide +kernel) (by decide +kernel)
      p0 f0 e0
      (fun _ p1 f1 r1 =>
      have e1 := envTyped_of_regs e0 r1
      LandQ.seg hp (lo := 7839) (n := 5)
        (envOut := [prd 707, prd 706, prd 705, prd 704, prd 703,
          (7270, .bits 32), prd 685, (1618, .bits 32), (1616, .bits 32), (1613, .bits 32),
          (1612, .bits 32), (7277, .bits 32), (7142, .bits 32), (1619, .bits 32),
          (7273, .bits 32), (7268, .bits 32)])
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        p1 f1 e1 fun _ p2 f2 e2 _ =>
        LandQ.stop (pc := 7844) (by decide +kernel) (by decide +kernel) p2 f2 e2
      )
      (fun _ p1 f1 r1 =>
      have e1 := envTyped_of_regs e0 r1
      LandQ.seg hp (lo := 7829) (n := 15)
        (envOut := [prd 707, prd 706, prd 705, prd 704, prd 703,
          (7270, .bits 32), (7270, .bits 32), prd 685, (1618, .bits 32), (1616, .bits 32),
          (1613, .bits 32), (1612, .bits 32), (7277, .bits 32), (7142, .bits 32),
          (1619, .bits 32), (7273, .bits 32), (7268, .bits 32)])
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        p1 f1 e1 fun _ p2 f2 e2 _ =>
        LandQ.stop (pc := 7844) (by decide +kernel) (by decide +kernel) p2 f2 e2
      )

theorem landS7844 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    {u : TState} (hpc : u.pc = 7845) (hf : u.fault = none)
    (ht : EnvTyped (inQ 7844 (startEnv)) u) : LandQ L g u :=
  LandQ.seg hp (lo := 7845) (n := 2)
    (envOut := [(5899, .bits 32), prd 685, (1618, .bits 32), (1616, .bits 32),
      (1613, .bits 32), (1612, .bits 32), (7277, .bits 32), (7142, .bits 32), (1619, .bits 32),
      (7273, .bits 32), (7268, .bits 32), prd 703, prd 704, prd 705, prd 706])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    hpc hf ht fun _ p0 f0 e0 _ =>
    LandQ.stop (pc := 7847) (by decide +kernel) (by decide +kernel) p0 f0 e0

theorem landS7847 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    {u : TState} (hpc : u.pc = 7848) (hf : u.fault = none)
    (ht : EnvTyped (inQ 7847 (startEnv)) u) : LandQ L g u :=
  LandQ.seg hp (lo := 7848) (n := 2)
    (envOut := [(5902, .bits 32), prd 685, (1618, .bits 32), (1616, .bits 32),
      (1613, .bits 32), (1612, .bits 32), (7277, .bits 32), (7142, .bits 32), (1619, .bits 32),
      (7273, .bits 32), (7268, .bits 32), prd 703, prd 704, prd 705])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    hpc hf ht fun _ p0 f0 e0 _ =>
    LandQ.stop (pc := 7850) (by decide +kernel) (by decide +kernel) p0 f0 e0

theorem landS7850 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    {u : TState} (hpc : u.pc = 7851) (hf : u.fault = none)
    (ht : EnvTyped (inQ 7850 (startEnv)) u) : LandQ L g u :=
  LandQ.seg hp (lo := 7851) (n := 2)
    (envOut := [(5905, .bits 32), prd 685, (1618, .bits 32), (1616, .bits 32),
      (1613, .bits 32), (1612, .bits 32), (7277, .bits 32), (7142, .bits 32), (1619, .bits 32),
      (7273, .bits 32), (7268, .bits 32), prd 703, prd 704])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    hpc hf ht fun _ p0 f0 e0 _ =>
    LandQ.stop (pc := 7853) (by decide +kernel) (by decide +kernel) p0 f0 e0

theorem landS7853 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    {u : TState} (hpc : u.pc = 7854) (hf : u.fault = none)
    (ht : EnvTyped (inQ 7853 (startEnv)) u) : LandQ L g u :=
  LandQ.seg hp (lo := 7854) (n := 2)
    (envOut := [(5908, .bits 32), prd 685, (1618, .bits 32), (1616, .bits 32),
      (1613, .bits 32), (1612, .bits 32), (7277, .bits 32), (7142, .bits 32), (1619, .bits 32),
      (7273, .bits 32), (7268, .bits 32), prd 703])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    hpc hf ht fun _ p0 f0 e0 _ =>
    LandQ.stop (pc := 7856) (by decide +kernel) (by decide +kernel) p0 f0 e0

theorem landS7856 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    {u : TState} (hpc : u.pc = 7857) (hf : u.fault = none)
    (ht : EnvTyped (inQ 7856 (startEnv)) u) : LandQ L g u :=
  LandQ.seg hp (lo := 7857) (n := 2)
    (envOut := [(7271, .bits 32), prd 685, (1618, .bits 32), (1616, .bits 32),
      (1613, .bits 32), (1612, .bits 32), (7277, .bits 32), (7142, .bits 32), (1619, .bits 32),
      (7273, .bits 32), (7268, .bits 32)])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    hpc hf ht fun _ p0 f0 e0 _ =>
    LandQ.stop (pc := 7859) (by decide +kernel) (by decide +kernel) p0 f0 e0

theorem landS7873 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    {u : TState} (hpc : u.pc = 7874) (hf : u.fault = none)
    (ht : EnvTyped (inQ 7873 (startEnv)) u) : LandQ L g u :=
  LandQ.seg hp (lo := 7874) (n := 4)
    (envOut := [(7275, .bits 32), prd 711, (7277, .bits 32), (1624, .bits 32), prd 685,
      (1618, .bits 32), (1616, .bits 32), (1613, .bits 32), (1612, .bits 32), (7142, .bits 32),
      (1623, .bits 32)])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    hpc hf ht fun _ p0 f0 e0 _ =>
    LandQ.gbra (pc := 7878) (pr := 711) (tgt := 7882) (neg := false)
      (uni := false) (by decide +kernel) (by decide +kernel)
      p0 f0 e0
      (fun _ p1 f1 r1 =>
      have e1 := envTyped_of_regs e0 r1
      LandQ.seg hp (lo := 7882) (n := 2)
        (envOut := [(7152, .bits 32), (7158, .bits 32), (7275, .bits 32), (7277, .bits 32),
          prd 685, (1618, .bits 32), (1616, .bits 32), (1613, .bits 32), (1612, .bits 32),
          (7142, .bits 32), (1623, .bits 32)])
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        p1 f1 e1 fun _ p2 f2 e2 _ =>
        LandQ.stop (pc := 7884) (by decide +kernel) (by decide +kernel) p2 f2 e2
      )
      (fun _ p1 f1 r1 =>
      have e1 := envTyped_of_regs e0 r1
      LandQ.seg hp (lo := 7879) (n := 1)
        (envOut := [(7277, .bits 32), prd 685, (1618, .bits 32), (1616, .bits 32),
          (1613, .bits 32), (1612, .bits 32), (7142, .bits 32), (1623, .bits 32)])
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        p1 f1 e1 fun _ p2 f2 e2 _ =>
        LandQ.stop (pc := 7880) (by decide +kernel) (by decide +kernel) p2 f2 e2
      )

theorem landS7880 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    {u : TState} (hpc : u.pc = 7881) (hf : u.fault = none)
    (ht : EnvTyped (inQ 7880 (startEnv)) u) : LandQ L g u :=
  LandQ.seg hp (lo := 7881) (n := 3)
    (envOut := [(7152, .bits 32), (7158, .bits 32), (7275, .bits 32), prd 685,
      (1618, .bits 32), (1616, .bits 32), (1613, .bits 32), (1612, .bits 32), (7277, .bits 32),
      (7142, .bits 32), (1623, .bits 32)])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    hpc hf ht fun _ p0 f0 e0 _ =>
    LandQ.stop (pc := 7884) (by decide +kernel) (by decide +kernel) p0 f0 e0

theorem landS7955 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (_hp : Pre p L m)
    {u : TState} (hpc : u.pc = 7956) (hf : u.fault = none)
    (ht : EnvTyped (inQ 7955 (startEnv)) u) : LandQ L g u :=
  LandQ.stop (pc := 7956) (by decide +kernel) (by decide +kernel) hpc hf ht

theorem landS7956 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    {u : TState} (hpc : u.pc = 7957) (hf : u.fault = none)
    (ht : EnvTyped (inQ 7956 (startEnv)) u) : LandQ L g u :=
  LandQ.seg hp (lo := 7957) (n := 2)
    (envOut := [(1635, .bits 32), prd 685, (1618, .bits 32), (1616, .bits 32),
      (1613, .bits 32), (9605, .bits 64), (1634, .bits 32), (1629, .bits 32), (1631, .bits 32),
      (1630, .bits 32), (1612, .bits 32), (1632, .bits 32), (7276, .bits 32)])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    hpc hf ht fun _ p0 f0 e0 _ =>
    LandQ.stop (pc := 7959) (by decide +kernel) (by decide +kernel) p0 f0 e0

theorem landS7959 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    {u : TState} (hpc : u.pc = 7960) (hf : u.fault = none)
    (ht : EnvTyped (inQ 7959 (startEnv)) u) : LandQ L g u :=
  LandQ.seg hp (lo := 7960) (n := 25)
    (envOut := [(1636, .bits 32), (5967, .bits 32), prd 685, (1618, .bits 32),
      (1616, .bits 32), (1613, .bits 32), (1635, .bits 32), (9605, .bits 64), (1634, .bits 32),
      (1629, .bits 32), (1631, .bits 32), (1630, .bits 32), (1612, .bits 32), (1632, .bits 32)])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    hpc hf ht fun _ p0 f0 e0 _ =>
    LandQ.stop (pc := 7985) (by decide +kernel) (by decide +kernel) p0 f0 e0

theorem landS7985 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    {u : TState} (hpc : u.pc = 7986) (hf : u.fault = none)
    (ht : EnvTyped (inQ 7985 (startEnv)) u) : LandQ L g u :=
  LandQ.seg hp (lo := 7986) (n := 1)
    (envOut := [prd 685, (1618, .bits 32), (1616, .bits 32), (1613, .bits 32),
      (5967, .bits 32), (1635, .bits 32), (9605, .bits 64), (1634, .bits 32), (1629, .bits 32),
      (1631, .bits 32), (1630, .bits 32), (1612, .bits 32), (1632, .bits 32), (1636, .bits 32)])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    hpc hf ht fun _ p0 f0 e0 _ =>
    LandQ.stop (pc := 7987) (by decide +kernel) (by decide +kernel) p0 f0 e0

theorem landS7987 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (_hp : Pre p L m)
    {u : TState} (hpc : u.pc = 7988) (hf : u.fault = none)
    (ht : EnvTyped (inQ 7987 (startEnv)) u) : LandQ L g u :=
  LandQ.stop (pc := 7988) (by decide +kernel) (by decide +kernel) hpc hf ht

theorem landS7988 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    {u : TState} (hpc : u.pc = 7989) (hf : u.fault = none)
    (ht : EnvTyped (inQ 7988 (startEnv)) u) : LandQ L g u :=
  LandQ.seg hp (lo := 7989) (n := 1)
    (envOut := [prd 730, prd 685, (1618, .bits 32), (1616, .bits 32), (1613, .bits 32),
      (5967, .bits 32), (1635, .bits 32), (9605, .bits 64), (1634, .bits 32), (1629, .bits 32),
      (1631, .bits 32), (1630, .bits 32), (1612, .bits 32), (1632, .bits 32), (1636, .bits 32)])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    hpc hf ht fun _ p0 f0 e0 _ =>
    LandQ.gbra (pc := 7990) (pr := 730) (tgt := 8447) (neg := false)
      (uni := false) (by decide +kernel) (by decide +kernel)
      p0 f0 e0
      (fun _ p1 f1 r1 =>
      have e1 := envTyped_of_regs e0 r1
      LandQ.seg hp (lo := 8447) (n := 17)
        (envOut := [(6511, .bits 32), (6508, .bits 32), (6504, .bits 32), (6502, .bits 32),
          (6500, .bits 32), prd 685, (1618, .bits 32), (1616, .bits 32), (1613, .bits 32),
          (5967, .bits 32), (1635, .bits 32), (9605, .bits 64), (1634, .bits 32),
          (1629, .bits 32)])
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        p1 f1 e1 fun _ p2 f2 e2 _ =>
        LandQ.stop (pc := 8464) (by decide +kernel) (by decide +kernel) p2 f2 e2
      )
      (fun _ p1 f1 r1 =>
      have e1 := envTyped_of_regs e0 r1
      LandQ.seg hp (lo := 7991) (n := 15)
        (envOut := [(7278, .bits 32), prd 685, (1618, .bits 32), (1616, .bits 32),
          (1613, .bits 32), (5967, .bits 32), (1635, .bits 32), (9605, .bits 64),
          (1634, .bits 32), (1629, .bits 32), (1631, .bits 32), (1630, .bits 32),
          (1612, .bits 32), (1632, .bits 32)])
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        p1 f1 e1 fun _ p2 f2 e2 _ =>
        LandQ.stop (pc := 8006) (by decide +kernel) (by decide +kernel) p2 f2 e2
      )

theorem landS8006 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (_hp : Pre p L m)
    {u : TState} (hpc : u.pc = 8007) (hf : u.fault = none)
    (ht : EnvTyped (inQ 8006 (startEnv)) u) : LandQ L g u :=
  LandQ.stop (pc := 8007) (by decide +kernel) (by decide +kernel) hpc hf ht

theorem landS8007 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    {u : TState} (hpc : u.pc = 8008) (hf : u.fault = none)
    (ht : EnvTyped (inQ 8007 (startEnv)) u) : LandQ L g u :=
  LandQ.seg hp (lo := 8008) (n := 1)
    (envOut := [(1631, .bits 32), (1630, .bits 32), (1612, .bits 32), (1632, .bits 32),
      (1629, .bits 32), prd 685, (1616, .bits 32), (1613, .bits 32), (5967, .bits 32),
      (1635, .bits 32), (9605, .bits 64), (1634, .bits 32), (1618, .bits 32), (7278, .bits 32)])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    hpc hf ht fun _ p0 f0 e0 _ =>
    LandQ.stop (pc := 8009) (by decide +kernel) (by decide +kernel) p0 f0 e0

theorem landS8009 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    {u : TState} (hpc : u.pc = 8010) (hf : u.fault = none)
    (ht : EnvTyped (inQ 8009 (startEnv)) u) : LandQ L g u :=
  LandQ.seg hp (lo := 8010) (n := 1)
    (envOut := [prd 732, (1631, .bits 32), (1630, .bits 32), (1612, .bits 32),
      (1632, .bits 32), (1629, .bits 32), prd 685, (1616, .bits 32), (1613, .bits 32),
      (5967, .bits 32), (1635, .bits 32), (9605, .bits 64), (1634, .bits 32), (1618, .bits 32),
      (7278, .bits 32)])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    hpc hf ht fun _ p0 f0 e0 _ =>
    LandQ.gbra (pc := 8011) (pr := 732) (tgt := 8222) (neg := false)
      (uni := false) (by decide +kernel) (by decide +kernel)
      p0 f0 e0
      (fun _ p1 f1 r1 =>
      have e1 := envTyped_of_regs e0 r1
      LandQ.seg hp (lo := 8222) (n := 1)
        (envOut := [(1631, .bits 32), (1630, .bits 32), (1612, .bits 32), (1632, .bits 32),
          (1629, .bits 32), prd 685, (1616, .bits 32), (1613, .bits 32), (5967, .bits 32),
          (1635, .bits 32), (9605, .bits 64), (1634, .bits 32), (1618, .bits 32),
          (7278, .bits 32)])
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        p1 f1 e1 fun _ p2 f2 e2 _ =>
        LandQ.stop (pc := 8223) (by decide +kernel) (by decide +kernel) p2 f2 e2
      )
      (fun _ p1 f1 r1 =>
      have e1 := envTyped_of_regs e0 r1
      LandQ.stop (pc := 8012) (by decide +kernel) (by decide +kernel) p1 f1 e1
      )

theorem landS8012_0 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    {u : TState} (hpc : u.pc = 8013) (hf : u.fault = none)
    (ht : EnvTyped (inQ 8012 (atdF 0 0 ++ startEnv)) u) : LandQ L g u :=
  LandQ.seg hp (lo := 8013) (n := 25)
    (envOut := [(1631, .bits 32), (1630, .bits 32), (1612, .bits 32), (1632, .bits 32),
      (1629, .bits 32), prd 685, (1618, .bits 32), (1616, .bits 32), (1613, .bits 32),
      (5967, .bits 32), (1635, .bits 32), (9605, .bits 64), (1634, .bits 32), (7278, .bits 32)])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    hpc hf ht fun _ p0 f0 e0 _ =>
    LandQ.stop (pc := 8038) (by decide +kernel) (by decide +kernel) p0 f0 e0

theorem landS8012_1 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    {u : TState} (hpc : u.pc = 8013) (hf : u.fault = none)
    (ht : EnvTyped (inQ 8012 (atdB 0 0 ++ startEnv)) u) : LandQ L g u :=
  LandQ.seg hp (lo := 8013) (n := 25)
    (envOut := [(1631, .bits 32), (1630, .bits 32), (1612, .bits 32), (1632, .bits 32),
      (1629, .bits 32), prd 685, (1618, .bits 32), (1616, .bits 32), (1613, .bits 32),
      (5967, .bits 32), (1635, .bits 32), (9605, .bits 64), (1634, .bits 32), (7278, .bits 32)])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    hpc hf ht fun _ p0 f0 e0 _ =>
    LandQ.stop (pc := 8038) (by decide +kernel) (by decide +kernel) p0 f0 e0

theorem landS8038 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (_hp : Pre p L m)
    {u : TState} (hpc : u.pc = 8039) (hf : u.fault = none)
    (ht : EnvTyped (inQ 8038 (startEnv)) u) : LandQ L g u :=
  LandQ.stop (pc := 8039) (by decide +kernel) (by decide +kernel) hpc hf ht

theorem landS8039_0 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    {u : TState} (hpc : u.pc = 8040) (hf : u.fault = none)
    (ht : EnvTyped (inQ 8039 (atdF 0 1 ++ startEnv)) u) : LandQ L g u :=
  LandQ.seg hp (lo := 8040) (n := 24)
    (envOut := [(1631, .bits 32), (1630, .bits 32), (1612, .bits 32), (1632, .bits 32),
      (1629, .bits 32), prd 685, (1618, .bits 32), (1616, .bits 32), (1613, .bits 32),
      (5967, .bits 32), (1635, .bits 32), (9605, .bits 64), (1634, .bits 32), (7278, .bits 32)])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    hpc hf ht fun _ p0 f0 e0 _ =>
    LandQ.stop (pc := 8064) (by decide +kernel) (by decide +kernel) p0 f0 e0

theorem landS8039_1 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    {u : TState} (hpc : u.pc = 8040) (hf : u.fault = none)
    (ht : EnvTyped (inQ 8039 (atdB 0 1 ++ startEnv)) u) : LandQ L g u :=
  LandQ.seg hp (lo := 8040) (n := 24)
    (envOut := [(1631, .bits 32), (1630, .bits 32), (1612, .bits 32), (1632, .bits 32),
      (1629, .bits 32), prd 685, (1618, .bits 32), (1616, .bits 32), (1613, .bits 32),
      (5967, .bits 32), (1635, .bits 32), (9605, .bits 64), (1634, .bits 32), (7278, .bits 32)])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    hpc hf ht fun _ p0 f0 e0 _ =>
    LandQ.stop (pc := 8064) (by decide +kernel) (by decide +kernel) p0 f0 e0

theorem landS8064 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (_hp : Pre p L m)
    {u : TState} (hpc : u.pc = 8065) (hf : u.fault = none)
    (ht : EnvTyped (inQ 8064 (startEnv)) u) : LandQ L g u :=
  LandQ.stop (pc := 8065) (by decide +kernel) (by decide +kernel) hpc hf ht

theorem landS8065_0 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    {u : TState} (hpc : u.pc = 8066) (hf : u.fault = none)
    (ht : EnvTyped (inQ 8065 (atdF 0 2 ++ startEnv)) u) : LandQ L g u :=
  LandQ.seg hp (lo := 8066) (n := 24)
    (envOut := [(1631, .bits 32), (1630, .bits 32), (1612, .bits 32), (1632, .bits 32),
      (1629, .bits 32), prd 685, (1616, .bits 32), (1613, .bits 32), (5967, .bits 32),
      (1635, .bits 32), (9605, .bits 64), (1634, .bits 32), (1618, .bits 32), (7278, .bits 32)])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    hpc hf ht fun _ p0 f0 e0 _ =>
    LandQ.stop (pc := 8090) (by decide +kernel) (by decide +kernel) p0 f0 e0

theorem landS8065_1 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    {u : TState} (hpc : u.pc = 8066) (hf : u.fault = none)
    (ht : EnvTyped (inQ 8065 (atdB 0 2 ++ startEnv)) u) : LandQ L g u :=
  LandQ.seg hp (lo := 8066) (n := 24)
    (envOut := [(1631, .bits 32), (1630, .bits 32), (1612, .bits 32), (1632, .bits 32),
      (1629, .bits 32), prd 685, (1616, .bits 32), (1613, .bits 32), (5967, .bits 32),
      (1635, .bits 32), (9605, .bits 64), (1634, .bits 32), (1618, .bits 32), (7278, .bits 32)])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    hpc hf ht fun _ p0 f0 e0 _ =>
    LandQ.stop (pc := 8090) (by decide +kernel) (by decide +kernel) p0 f0 e0

theorem landS8090 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (_hp : Pre p L m)
    {u : TState} (hpc : u.pc = 8091) (hf : u.fault = none)
    (ht : EnvTyped (inQ 8090 (startEnv)) u) : LandQ L g u :=
  LandQ.stop (pc := 8091) (by decide +kernel) (by decide +kernel) hpc hf ht

theorem landS8091_0 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    {u : TState} (hpc : u.pc = 8092) (hf : u.fault = none)
    (ht : EnvTyped (inQ 8091 (atdF 0 3 ++ startEnv)) u) : LandQ L g u :=
  LandQ.seg hp (lo := 8092) (n := 24)
    (envOut := [(1631, .bits 32), (1630, .bits 32), (1612, .bits 32), (1632, .bits 32),
      (1629, .bits 32), prd 685, (1616, .bits 32), (1613, .bits 32), (5967, .bits 32),
      (1635, .bits 32), (9605, .bits 64), (1634, .bits 32), (1618, .bits 32), (7278, .bits 32)])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    hpc hf ht fun _ p0 f0 e0 _ =>
    LandQ.stop (pc := 8116) (by decide +kernel) (by decide +kernel) p0 f0 e0

theorem landS8091_1 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    {u : TState} (hpc : u.pc = 8092) (hf : u.fault = none)
    (ht : EnvTyped (inQ 8091 (atdB 0 3 ++ startEnv)) u) : LandQ L g u :=
  LandQ.seg hp (lo := 8092) (n := 24)
    (envOut := [(1631, .bits 32), (1630, .bits 32), (1612, .bits 32), (1632, .bits 32),
      (1629, .bits 32), prd 685, (1616, .bits 32), (1613, .bits 32), (5967, .bits 32),
      (1635, .bits 32), (9605, .bits 64), (1634, .bits 32), (1618, .bits 32), (7278, .bits 32)])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    hpc hf ht fun _ p0 f0 e0 _ =>
    LandQ.stop (pc := 8116) (by decide +kernel) (by decide +kernel) p0 f0 e0

theorem landS8116 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (_hp : Pre p L m)
    {u : TState} (hpc : u.pc = 8117) (hf : u.fault = none)
    (ht : EnvTyped (inQ 8116 (startEnv)) u) : LandQ L g u :=
  LandQ.stop (pc := 8117) (by decide +kernel) (by decide +kernel) hpc hf ht

theorem landS8117_0 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    {u : TState} (hpc : u.pc = 8118) (hf : u.fault = none)
    (ht : EnvTyped (inQ 8117 (atdF 0 4 ++ startEnv)) u) : LandQ L g u :=
  LandQ.seg hp (lo := 8118) (n := 24)
    (envOut := [(1631, .bits 32), (1630, .bits 32), (1612, .bits 32), (1632, .bits 32),
      (1629, .bits 32), prd 685, (1616, .bits 32), (1613, .bits 32), (5967, .bits 32),
      (1635, .bits 32), (9605, .bits 64), (1634, .bits 32), (1618, .bits 32), (7278, .bits 32)])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    hpc hf ht fun _ p0 f0 e0 _ =>
    LandQ.stop (pc := 8142) (by decide +kernel) (by decide +kernel) p0 f0 e0

theorem landS8117_1 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    {u : TState} (hpc : u.pc = 8118) (hf : u.fault = none)
    (ht : EnvTyped (inQ 8117 (atdB 0 4 ++ startEnv)) u) : LandQ L g u :=
  LandQ.seg hp (lo := 8118) (n := 24)
    (envOut := [(1631, .bits 32), (1630, .bits 32), (1612, .bits 32), (1632, .bits 32),
      (1629, .bits 32), prd 685, (1616, .bits 32), (1613, .bits 32), (5967, .bits 32),
      (1635, .bits 32), (9605, .bits 64), (1634, .bits 32), (1618, .bits 32), (7278, .bits 32)])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    hpc hf ht fun _ p0 f0 e0 _ =>
    LandQ.stop (pc := 8142) (by decide +kernel) (by decide +kernel) p0 f0 e0

theorem landS8142 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (_hp : Pre p L m)
    {u : TState} (hpc : u.pc = 8143) (hf : u.fault = none)
    (ht : EnvTyped (inQ 8142 (startEnv)) u) : LandQ L g u :=
  LandQ.stop (pc := 8143) (by decide +kernel) (by decide +kernel) hpc hf ht

theorem landS8143_0 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    {u : TState} (hpc : u.pc = 8144) (hf : u.fault = none)
    (ht : EnvTyped (inQ 8143 (atdF 0 5 ++ startEnv)) u) : LandQ L g u :=
  LandQ.seg hp (lo := 8144) (n := 24)
    (envOut := [(1631, .bits 32), (1630, .bits 32), (1612, .bits 32), (1632, .bits 32),
      (1629, .bits 32), prd 685, (1618, .bits 32), (1616, .bits 32), (1613, .bits 32),
      (5967, .bits 32), (1635, .bits 32), (9605, .bits 64), (1634, .bits 32), (7278, .bits 32)])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    hpc hf ht fun _ p0 f0 e0 _ =>
    LandQ.stop (pc := 8168) (by decide +kernel) (by decide +kernel) p0 f0 e0

theorem landS8143_1 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    {u : TState} (hpc : u.pc = 8144) (hf : u.fault = none)
    (ht : EnvTyped (inQ 8143 (atdB 0 5 ++ startEnv)) u) : LandQ L g u :=
  LandQ.seg hp (lo := 8144) (n := 24)
    (envOut := [(1631, .bits 32), (1630, .bits 32), (1612, .bits 32), (1632, .bits 32),
      (1629, .bits 32), prd 685, (1618, .bits 32), (1616, .bits 32), (1613, .bits 32),
      (5967, .bits 32), (1635, .bits 32), (9605, .bits 64), (1634, .bits 32), (7278, .bits 32)])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    hpc hf ht fun _ p0 f0 e0 _ =>
    LandQ.stop (pc := 8168) (by decide +kernel) (by decide +kernel) p0 f0 e0

theorem landS8168 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (_hp : Pre p L m)
    {u : TState} (hpc : u.pc = 8169) (hf : u.fault = none)
    (ht : EnvTyped (inQ 8168 (startEnv)) u) : LandQ L g u :=
  LandQ.stop (pc := 8169) (by decide +kernel) (by decide +kernel) hpc hf ht

theorem landS8169_0 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    {u : TState} (hpc : u.pc = 8170) (hf : u.fault = none)
    (ht : EnvTyped (inQ 8169 (atdF 0 6 ++ startEnv)) u) : LandQ L g u :=
  LandQ.seg hp (lo := 8170) (n := 24)
    (envOut := [(1631, .bits 32), (1630, .bits 32), (1612, .bits 32), (1632, .bits 32),
      (1629, .bits 32), prd 685, (1618, .bits 32), (1616, .bits 32), (1613, .bits 32),
      (5967, .bits 32), (1635, .bits 32), (9605, .bits 64), (1634, .bits 32), (7278, .bits 32)])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    hpc hf ht fun _ p0 f0 e0 _ =>
    LandQ.stop (pc := 8194) (by decide +kernel) (by decide +kernel) p0 f0 e0

theorem landS8169_1 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    {u : TState} (hpc : u.pc = 8170) (hf : u.fault = none)
    (ht : EnvTyped (inQ 8169 (atdB 0 6 ++ startEnv)) u) : LandQ L g u :=
  LandQ.seg hp (lo := 8170) (n := 24)
    (envOut := [(1631, .bits 32), (1630, .bits 32), (1612, .bits 32), (1632, .bits 32),
      (1629, .bits 32), prd 685, (1618, .bits 32), (1616, .bits 32), (1613, .bits 32),
      (5967, .bits 32), (1635, .bits 32), (9605, .bits 64), (1634, .bits 32), (7278, .bits 32)])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    hpc hf ht fun _ p0 f0 e0 _ =>
    LandQ.stop (pc := 8194) (by decide +kernel) (by decide +kernel) p0 f0 e0

theorem landS8194 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (_hp : Pre p L m)
    {u : TState} (hpc : u.pc = 8195) (hf : u.fault = none)
    (ht : EnvTyped (inQ 8194 (startEnv)) u) : LandQ L g u :=
  LandQ.stop (pc := 8195) (by decide +kernel) (by decide +kernel) hpc hf ht

theorem landS8195_0 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    {u : TState} (hpc : u.pc = 8196) (hf : u.fault = none)
    (ht : EnvTyped (inQ 8195 (atdF 0 7 ++ startEnv)) u) : LandQ L g u :=
  LandQ.seg hp (lo := 8196) (n := 24)
    (envOut := [(1631, .bits 32), (1630, .bits 32), (1612, .bits 32), (1632, .bits 32),
      (1629, .bits 32), prd 685, (1616, .bits 32), (1613, .bits 32), (5967, .bits 32),
      (1635, .bits 32), (9605, .bits 64), (1634, .bits 32), (1618, .bits 32), (7278, .bits 32)])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    hpc hf ht fun _ p0 f0 e0 _ =>
    LandQ.stop (pc := 8220) (by decide +kernel) (by decide +kernel) p0 f0 e0

theorem landS8195_1 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    {u : TState} (hpc : u.pc = 8196) (hf : u.fault = none)
    (ht : EnvTyped (inQ 8195 (atdB 0 7 ++ startEnv)) u) : LandQ L g u :=
  LandQ.seg hp (lo := 8196) (n := 24)
    (envOut := [(1631, .bits 32), (1630, .bits 32), (1612, .bits 32), (1632, .bits 32),
      (1629, .bits 32), prd 685, (1616, .bits 32), (1613, .bits 32), (5967, .bits 32),
      (1635, .bits 32), (9605, .bits 64), (1634, .bits 32), (1618, .bits 32), (7278, .bits 32)])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    hpc hf ht fun _ p0 f0 e0 _ =>
    LandQ.stop (pc := 8220) (by decide +kernel) (by decide +kernel) p0 f0 e0

theorem landS8220 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (_hp : Pre p L m)
    {u : TState} (hpc : u.pc = 8221) (hf : u.fault = none)
    (ht : EnvTyped (inQ 8220 (startEnv)) u) : LandQ L g u :=
  LandQ.stop (pc := 8221) (by decide +kernel) (by decide +kernel) hpc hf ht

theorem landS8221 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    {u : TState} (hpc : u.pc = 8222) (hf : u.fault = none)
    (ht : EnvTyped (inQ 8221 (startEnv)) u) : LandQ L g u :=
  LandQ.seg hp (lo := 8222) (n := 1)
    (envOut := [(1631, .bits 32), (1630, .bits 32), (1612, .bits 32), (1632, .bits 32),
      (1629, .bits 32), prd 685, (1616, .bits 32), (1613, .bits 32), (5967, .bits 32),
      (1635, .bits 32), (9605, .bits 64), (1634, .bits 32), (1618, .bits 32), (7278, .bits 32)])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    hpc hf ht fun _ p0 f0 e0 _ =>
    LandQ.stop (pc := 8223) (by decide +kernel) (by decide +kernel) p0 f0 e0

theorem landS8223 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (_hp : Pre p L m)
    {u : TState} (hpc : u.pc = 8224) (hf : u.fault = none)
    (ht : EnvTyped (inQ 8223 (startEnv)) u) : LandQ L g u :=
  LandQ.stop (pc := 8224) (by decide +kernel) (by decide +kernel) hpc hf ht

theorem landS8224 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (_hp : Pre p L m)
    {u : TState} (hpc : u.pc = 8225) (hf : u.fault = none)
    (ht : EnvTyped (inQ 8224 (startEnv)) u) : LandQ L g u :=
  LandQ.stop (pc := 8225) (by decide +kernel) (by decide +kernel) hpc hf ht

theorem landS8225 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (_hp : Pre p L m)
    {u : TState} (hpc : u.pc = 8226) (hf : u.fault = none)
    (ht : EnvTyped (inQ 8225 (startEnv)) u) : LandQ L g u :=
  LandQ.stop (pc := 8226) (by decide +kernel) (by decide +kernel) hpc hf ht

theorem landS8226 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    {u : TState} (hpc : u.pc = 8227) (hf : u.fault = none)
    (ht : EnvTyped (inQ 8226 (startEnv)) u) : LandQ L g u :=
  LandQ.seg hp (lo := 8227) (n := 1)
    (envOut := [(1631, .bits 32), (1630, .bits 32), (1612, .bits 32), (1632, .bits 32),
      (1629, .bits 32), prd 685, (1618, .bits 32), (1616, .bits 32), (1613, .bits 32),
      (5967, .bits 32), (1635, .bits 32), (9605, .bits 64), (1634, .bits 32), (7278, .bits 32)])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    hpc hf ht fun _ p0 f0 e0 _ =>
    LandQ.stop (pc := 8228) (by decide +kernel) (by decide +kernel) p0 f0 e0

theorem landS8228 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    {u : TState} (hpc : u.pc = 8229) (hf : u.fault = none)
    (ht : EnvTyped (inQ 8228 (startEnv)) u) : LandQ L g u :=
  LandQ.seg hp (lo := 8229) (n := 1)
    (envOut := [prd 734, (1631, .bits 32), (1630, .bits 32), (1612, .bits 32),
      (1632, .bits 32), (1629, .bits 32), prd 685, (1618, .bits 32), (1616, .bits 32),
      (1613, .bits 32), (5967, .bits 32), (1635, .bits 32), (9605, .bits 64), (1634, .bits 32),
      (7278, .bits 32)])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    hpc hf ht fun _ p0 f0 e0 _ =>
    LandQ.gbra (pc := 8230) (pr := 734) (tgt := 8441) (neg := false)
      (uni := false) (by decide +kernel) (by decide +kernel)
      p0 f0 e0
      (fun _ p1 f1 r1 =>
      have e1 := envTyped_of_regs e0 r1
      LandQ.seg hp (lo := 8441) (n := 1)
        (envOut := [(1631, .bits 32), (1630, .bits 32), (1612, .bits 32), (1632, .bits 32),
          (1629, .bits 32), prd 685, (1618, .bits 32), (1616, .bits 32), (1613, .bits 32),
          (5967, .bits 32), (1635, .bits 32), (9605, .bits 64), (1634, .bits 32),
          (7278, .bits 32)])
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        p1 f1 e1 fun _ p2 f2 e2 _ =>
        LandQ.stop (pc := 8442) (by decide +kernel) (by decide +kernel) p2 f2 e2
      )
      (fun _ p1 f1 r1 =>
      have e1 := envTyped_of_regs e0 r1
      LandQ.stop (pc := 8231) (by decide +kernel) (by decide +kernel) p1 f1 e1
      )

theorem landS8623 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    {u : TState} (hpc : u.pc = 8624) (hf : u.fault = none)
    (ht : EnvTyped (inQ 8623 (startEnv)) u) : LandQ L g u :=
  LandQ.seg hp (lo := 8624) (n := 4)
    (envOut := [(9327, .floatPair .f32), (9326, .floatPair .f32), (9325, .floatPair .f32),
      (9324, .floatPair .f32), prd 685, (1618, .bits 32), (1616, .bits 32), (1613, .bits 32),
      (5967, .bits 32), (1635, .bits 32), (9605, .bits 64), (1634, .bits 32), (1629, .bits 32),
      (6500, .bits 32), (6502, .bits 32), (6508, .bits 32), (6504, .bits 32),
      (9259, .floatPair .f32)])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    hpc hf ht fun _ p0 f0 e0 _ =>
    LandQ.stop (pc := 8628) (by decide +kernel) (by decide +kernel) p0 f0 e0

theorem landS8640 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    {u : TState} (hpc : u.pc = 8641) (hf : u.fault = none)
    (ht : EnvTyped (inQ 8640 (startEnv)) u) : LandQ L g u :=
  LandQ.seg hp (lo := 8641) (n := 4)
    (envOut := [(9335, .floatPair .f32), (9334, .floatPair .f32), (9333, .floatPair .f32),
      (9332, .floatPair .f32), prd 685, (1618, .bits 32), (1616, .bits 32), (1613, .bits 32),
      (5967, .bits 32), (1635, .bits 32), (9605, .bits 64), (1634, .bits 32), (1629, .bits 32),
      (6500, .bits 32), (6502, .bits 32), (6508, .bits 32), (6504, .bits 32),
      (9259, .floatPair .f32)])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    hpc hf ht fun _ p0 f0 e0 _ =>
    LandQ.stop (pc := 8645) (by decide +kernel) (by decide +kernel) p0 f0 e0

theorem landS8657 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    {u : TState} (hpc : u.pc = 8658) (hf : u.fault = none)
    (ht : EnvTyped (inQ 8657 (startEnv)) u) : LandQ L g u :=
  LandQ.seg hp (lo := 8658) (n := 4)
    (envOut := [(9343, .floatPair .f32), (9342, .floatPair .f32), (9341, .floatPair .f32),
      (9340, .floatPair .f32), prd 685, (1618, .bits 32), (1616, .bits 32), (1613, .bits 32),
      (5967, .bits 32), (1635, .bits 32), (9605, .bits 64), (1634, .bits 32), (1629, .bits 32),
      (6500, .bits 32), (6502, .bits 32), (6508, .bits 32), (6504, .bits 32),
      (9259, .floatPair .f32)])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    hpc hf ht fun _ p0 f0 e0 _ =>
    LandQ.stop (pc := 8662) (by decide +kernel) (by decide +kernel) p0 f0 e0

theorem landS8674 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    {u : TState} (hpc : u.pc = 8675) (hf : u.fault = none)
    (ht : EnvTyped (inQ 8674 (startEnv)) u) : LandQ L g u :=
  LandQ.seg hp (lo := 8675) (n := 4)
    (envOut := [(9351, .floatPair .f32), (9350, .floatPair .f32), (9349, .floatPair .f32),
      (9348, .floatPair .f32), prd 685, (1618, .bits 32), (1616, .bits 32), (1613, .bits 32),
      (5967, .bits 32), (1635, .bits 32), (9605, .bits 64), (1634, .bits 32), (1629, .bits 32),
      (6500, .bits 32), (6502, .bits 32), (6508, .bits 32), (6504, .bits 32),
      (9259, .floatPair .f32)])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    hpc hf ht fun _ p0 f0 e0 _ =>
    LandQ.stop (pc := 8679) (by decide +kernel) (by decide +kernel) p0 f0 e0

theorem landS8691 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    {u : TState} (hpc : u.pc = 8692) (hf : u.fault = none)
    (ht : EnvTyped (inQ 8691 (startEnv)) u) : LandQ L g u :=
  LandQ.seg hp (lo := 8692) (n := 4)
    (envOut := [(9359, .floatPair .f32), (9358, .floatPair .f32), (9357, .floatPair .f32),
      (9356, .floatPair .f32), prd 685, (1618, .bits 32), (1616, .bits 32), (1613, .bits 32),
      (5967, .bits 32), (1635, .bits 32), (9605, .bits 64), (1634, .bits 32), (1629, .bits 32),
      (6500, .bits 32), (6502, .bits 32), (6508, .bits 32), (6504, .bits 32),
      (9259, .floatPair .f32)])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    hpc hf ht fun _ p0 f0 e0 _ =>
    LandQ.stop (pc := 8696) (by decide +kernel) (by decide +kernel) p0 f0 e0

theorem landS8708 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    {u : TState} (hpc : u.pc = 8709) (hf : u.fault = none)
    (ht : EnvTyped (inQ 8708 (startEnv)) u) : LandQ L g u :=
  LandQ.seg hp (lo := 8709) (n := 4)
    (envOut := [(9367, .floatPair .f32), (9366, .floatPair .f32), (9365, .floatPair .f32),
      (9364, .floatPair .f32), prd 685, (1618, .bits 32), (1616, .bits 32), (1613, .bits 32),
      (5967, .bits 32), (1635, .bits 32), (9605, .bits 64), (1634, .bits 32), (1629, .bits 32),
      (6500, .bits 32), (6502, .bits 32), (6508, .bits 32), (6504, .bits 32),
      (9259, .floatPair .f32)])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    hpc hf ht fun _ p0 f0 e0 _ =>
    LandQ.stop (pc := 8713) (by decide +kernel) (by decide +kernel) p0 f0 e0

theorem landS8772 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    {u : TState} (hpc : u.pc = 8773) (hf : u.fault = none)
    (ht : EnvTyped (inQ 8772 (startEnv)) u) : LandQ L g u :=
  LandQ.gbra (pc := 8773) (pr := 9891) (tgt := 8775) (neg := false)
    (uni := true) (by decide +kernel) (by decide +kernel)
    hpc hf ht
    (fun _ p0 f0 r0 =>
    have e0 := envTyped_of_regs ht r0
    LandQ.seg hp (lo := 8775) (n := 1)
      (envOut := [(9391, .floatPair .f32), prd 685, (1618, .bits 32), (1616, .bits 32),
        (1613, .bits 32), (1653, .float .f32), (5967, .bits 32), (1635, .bits 32),
        (9605, .bits 64), (1634, .bits 32), (1629, .bits 32), (6500, .bits 32), (6502, .bits 32),
        (6508, .bits 32), (6504, .bits 32)])
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      p0 f0 e0 fun _ p1 f1 e1 _ =>
      LandQ.stop (pc := 8776) (by decide +kernel) (by decide +kernel) p1 f1 e1
    )
    (fun _ p0 f0 r0 =>
    have e0 := envTyped_of_regs ht r0
    LandQ.bra (pc := 8774) (tgt := 8772) (uni := true) (by decide +kernel)
      p0 f0 fun _ p1 f1 r1 =>
      have e1 := envTyped_of_regs e0 r1
      LandQ.stop (pc := 8772) (by decide +kernel) (by decide +kernel) p1 f1 e1
    )

theorem landS8776 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    {u : TState} (hpc : u.pc = 8777) (hf : u.fault = none)
    (ht : EnvTyped (inQ 8776 (startEnv)) u) : LandQ L g u :=
  LandQ.seg hp (lo := 8777) (n := 4)
    (envOut := [(9395, .floatPair .f32), (9394, .floatPair .f32), (9393, .floatPair .f32),
      (9392, .floatPair .f32), prd 685, (1618, .bits 32), (1616, .bits 32), (1613, .bits 32),
      (1653, .float .f32), (5967, .bits 32), (1635, .bits 32), (9605, .bits 64), (1634, .bits 32),
      (9391, .floatPair .f32), (1629, .bits 32), (6500, .bits 32), (6502, .bits 32),
      (6508, .bits 32), (6504, .bits 32)])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    hpc hf ht fun _ p0 f0 e0 _ =>
    LandQ.stop (pc := 8781) (by decide +kernel) (by decide +kernel) p0 f0 e0

theorem landS8795 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    {u : TState} (hpc : u.pc = 8796) (hf : u.fault = none)
    (ht : EnvTyped (inQ 8795 (startEnv)) u) : LandQ L g u :=
  LandQ.seg hp (lo := 8796) (n := 4)
    (envOut := [(9403, .floatPair .f32), (9402, .floatPair .f32), (9401, .floatPair .f32),
      (9400, .floatPair .f32), prd 685, (1618, .bits 32), (1616, .bits 32), (1613, .bits 32),
      (1653, .float .f32), (5967, .bits 32), (1635, .bits 32), (9605, .bits 64), (1634, .bits 32),
      (9391, .floatPair .f32), (1629, .bits 32), (6500, .bits 32), (6502, .bits 32),
      (6508, .bits 32), (6504, .bits 32), (6814, .bits 32)])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    hpc hf ht fun _ p0 f0 e0 _ =>
    LandQ.stop (pc := 8800) (by decide +kernel) (by decide +kernel) p0 f0 e0

theorem landS8814 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    {u : TState} (hpc : u.pc = 8815) (hf : u.fault = none)
    (ht : EnvTyped (inQ 8814 (startEnv)) u) : LandQ L g u :=
  LandQ.seg hp (lo := 8815) (n := 4)
    (envOut := [(9411, .floatPair .f32), (9410, .floatPair .f32), (9409, .floatPair .f32),
      (9408, .floatPair .f32), prd 685, (1618, .bits 32), (1616, .bits 32), (1613, .bits 32),
      (1653, .float .f32), (5967, .bits 32), (1635, .bits 32), (9605, .bits 64), (1634, .bits 32),
      (9391, .floatPair .f32), (1629, .bits 32), (6500, .bits 32), (6833, .bits 32),
      (6502, .bits 32)])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    hpc hf ht fun _ p0 f0 e0 _ =>
    LandQ.stop (pc := 8819) (by decide +kernel) (by decide +kernel) p0 f0 e0

theorem landS8885 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    {u : TState} (hpc : u.pc = 8886) (hf : u.fault = none)
    (ht : EnvTyped (inQ 8885 (startEnv)) u) : LandQ L g u :=
  LandQ.seg hp (lo := 8886) (n := 4)
    (envOut := [(9443, .floatPair .f32), (9442, .floatPair .f32), (9441, .floatPair .f32),
      (9440, .floatPair .f32), prd 685, (1618, .bits 32), (1616, .bits 32), (1613, .bits 32),
      (1653, .float .f32), (5967, .bits 32), (1635, .bits 32), (9605, .bits 64), (1634, .bits 32),
      (9391, .floatPair .f32), (1629, .bits 32)])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    hpc hf ht fun _ p0 f0 e0 _ =>
    LandQ.stop (pc := 8890) (by decide +kernel) (by decide +kernel) p0 f0 e0

theorem landS8902 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    {u : TState} (hpc : u.pc = 8903) (hf : u.fault = none)
    (ht : EnvTyped (inQ 8902 (startEnv)) u) : LandQ L g u :=
  LandQ.seg hp (lo := 8903) (n := 4)
    (envOut := [(9451, .floatPair .f32), (9450, .floatPair .f32), (9449, .floatPair .f32),
      (9448, .floatPair .f32), prd 685, (1618, .bits 32), (1616, .bits 32), (1613, .bits 32),
      (1653, .float .f32), (5967, .bits 32), (1635, .bits 32), (9605, .bits 64), (1634, .bits 32),
      (9391, .floatPair .f32), (1629, .bits 32)])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    hpc hf ht fun _ p0 f0 e0 _ =>
    LandQ.stop (pc := 8907) (by decide +kernel) (by decide +kernel) p0 f0 e0

theorem landS8919 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    {u : TState} (hpc : u.pc = 8920) (hf : u.fault = none)
    (ht : EnvTyped (inQ 8919 (startEnv)) u) : LandQ L g u :=
  LandQ.seg hp (lo := 8920) (n := 4)
    (envOut := [(9459, .floatPair .f32), (9458, .floatPair .f32), (9457, .floatPair .f32),
      (9456, .floatPair .f32), prd 685, (1618, .bits 32), (1616, .bits 32), (1613, .bits 32),
      (1653, .float .f32), (5967, .bits 32), (1635, .bits 32), (9605, .bits 64), (1634, .bits 32),
      (9391, .floatPair .f32), (1629, .bits 32)])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    hpc hf ht fun _ p0 f0 e0 _ =>
    LandQ.stop (pc := 8924) (by decide +kernel) (by decide +kernel) p0 f0 e0

theorem landS8936 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    {u : TState} (hpc : u.pc = 8937) (hf : u.fault = none)
    (ht : EnvTyped (inQ 8936 (startEnv)) u) : LandQ L g u :=
  LandQ.seg hp (lo := 8937) (n := 4)
    (envOut := [(9467, .floatPair .f32), (9466, .floatPair .f32), (9465, .floatPair .f32),
      (9464, .floatPair .f32), prd 685, (1618, .bits 32), (1616, .bits 32), (1613, .bits 32),
      (1653, .float .f32), (5967, .bits 32), (1635, .bits 32), (9605, .bits 64), (1634, .bits 32),
      (9391, .floatPair .f32), (1629, .bits 32)])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    hpc hf ht fun _ p0 f0 e0 _ =>
    LandQ.stop (pc := 8941) (by decide +kernel) (by decide +kernel) p0 f0 e0

theorem landS8953 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    {u : TState} (hpc : u.pc = 8954) (hf : u.fault = none)
    (ht : EnvTyped (inQ 8953 (startEnv)) u) : LandQ L g u :=
  LandQ.seg hp (lo := 8954) (n := 4)
    (envOut := [(9475, .floatPair .f32), (9474, .floatPair .f32), (9473, .floatPair .f32),
      (9472, .floatPair .f32), prd 685, (1618, .bits 32), (1616, .bits 32), (1613, .bits 32),
      (1653, .float .f32), (5967, .bits 32), (1635, .bits 32), (9605, .bits 64), (1634, .bits 32),
      (9391, .floatPair .f32), (1629, .bits 32)])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    hpc hf ht fun _ p0 f0 e0 _ =>
    LandQ.stop (pc := 8958) (by decide +kernel) (by decide +kernel) p0 f0 e0

theorem landS9082 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    {u : TState} (hpc : u.pc = 9083) (hf : u.fault = none)
    (ht : EnvTyped (inQ 9082 (startEnv)) u) : LandQ L g u :=
  LandQ.seg hp (lo := 9083) (n := 3)
    (envOut := [(7279, .bits 32), prd 744, (7153, .bits 32), (7506, .bits 64), prd 685,
      (1618, .bits 32), (1616, .bits 32)])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    hpc hf ht fun _ p0 f0 e0 _ =>
    LandQ.gbra (pc := 9086) (pr := 744) (tgt := 9090) (neg := false)
      (uni := false) (by decide +kernel) (by decide +kernel)
      p0 f0 e0
      (fun _ p1 f1 r1 =>
      have e1 := envTyped_of_regs e0 r1
      LandQ.stop (pc := 9090) (by decide +kernel) (by decide +kernel) p1 f1 e1
      )
      (fun _ p1 f1 r1 =>
      have e1 := envTyped_of_regs e0 r1
      LandQ.seg hp (lo := 9087) (n := 2)
        (envOut := [(7153, .bits 32), prd 685, (1618, .bits 32), (1616, .bits 32)])
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        p1 f1 e1 fun _ p2 f2 e2 _ =>
        LandQ.stop (pc := 9089) (by decide +kernel) (by decide +kernel) p2 f2 e2
      )

theorem landS9090 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    {u : TState} (hpc : u.pc = 9091) (hf : u.fault = none)
    (ht : EnvTyped (inQ 9090 (startEnv)) u) : LandQ L g u :=
  LandQ.seg hp (lo := 9091) (n := 2)
    (envOut := [(7282, .bits 32), (1657, .bits 32), prd 685, (1618, .bits 32),
      (7153, .bits 32), (1616, .bits 32)])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    hpc hf ht fun _ p0 f0 e0 _ =>
    LandQ.gbra (pc := 9093) (pr := 685) (tgt := 9104) (neg := false)
      (uni := false) (by decide +kernel) (by decide +kernel)
      p0 f0 e0
      (fun _ p1 f1 r1 =>
      have e1 := envTyped_of_regs e0 r1
      LandQ.seg hp (lo := 9104) (n := 6)
        (envOut := [prd 752, prd 751, prd 750, prd 749, prd 748,
          (7143, .bits 32), (7282, .bits 32), (1618, .bits 32), (7153, .bits 32),
          (1616, .bits 32)])
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        p1 f1 e1 fun _ p2 f2 e2 _ =>
        LandQ.stop (pc := 9110) (by decide +kernel) (by decide +kernel) p2 f2 e2
      )
      (fun _ p1 f1 r1 =>
      have e1 := envTyped_of_regs e0 r1
      LandQ.seg hp (lo := 9094) (n := 16)
        (envOut := [prd 752, prd 751, prd 750, prd 749, prd 748,
          (7143, .bits 32), (7282, .bits 32), (7282, .bits 32), (1618, .bits 32),
          (7153, .bits 32), (1616, .bits 32)])
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        p1 f1 e1 fun _ p2 f2 e2 _ =>
        LandQ.stop (pc := 9110) (by decide +kernel) (by decide +kernel) p2 f2 e2
      )

theorem landS9146 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    {u : TState} (hpc : u.pc = 9147) (hf : u.fault = none)
    (ht : EnvTyped (inQ 9146 (startEnv)) u) : LandQ L g u :=
  LandQ.seg hp (lo := 9147) (n := 4)
    (envOut := [prd 758, (7282, .bits 32), (1661, .bits 32), (1618, .bits 32),
      (7143, .bits 32), (7153, .bits 32), (1616, .bits 32), (1658, .bits 32), (7285, .bits 32),
      (7280, .bits 32)])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    hpc hf ht fun _ p0 f0 e0 _ =>
    LandQ.gbra (pc := 9151) (pr := 758) (tgt := 9162) (neg := false)
      (uni := false) (by decide +kernel) (by decide +kernel)
      p0 f0 e0
      (fun _ p1 f1 r1 =>
      have e1 := envTyped_of_regs e0 r1
      LandQ.seg hp (lo := 9162) (n := 5)
        (envOut := [prd 766, prd 765, prd 764, prd 763, prd 762,
          (7282, .bits 32), (1618, .bits 32), (7143, .bits 32), (7153, .bits 32),
          (1616, .bits 32), (1658, .bits 32), (7285, .bits 32), (7280, .bits 32)])
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        p1 f1 e1 fun _ p2 f2 e2 _ =>
        LandQ.stop (pc := 9167) (by decide +kernel) (by decide +kernel) p2 f2 e2
      )
      (fun _ p1 f1 r1 =>
      have e1 := envTyped_of_regs e0 r1
      LandQ.seg hp (lo := 9152) (n := 15)
        (envOut := [prd 766, prd 765, prd 764, prd 763, prd 762,
          (7282, .bits 32), (7282, .bits 32), (1618, .bits 32), (7143, .bits 32),
          (7153, .bits 32), (1616, .bits 32), (1658, .bits 32), (7285, .bits 32),
          (7280, .bits 32)])
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        p1 f1 e1 fun _ p2 f2 e2 _ =>
        LandQ.stop (pc := 9167) (by decide +kernel) (by decide +kernel) p2 f2 e2
      )

theorem landS9194 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    {u : TState} (hpc : u.pc = 9195) (hf : u.fault = none)
    (ht : EnvTyped (inQ 9194 (startEnv)) u) : LandQ L g u :=
  LandQ.seg hp (lo := 9195) (n := 2)
    (envOut := [prd 770, (1662, .bits 32)])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    hpc hf ht fun _ p0 f0 e0 _ =>
    LandQ.gbra (pc := 9197) (pr := 770) (tgt := 9200) (neg := false)
      (uni := false) (by decide +kernel) (by decide +kernel)
      p0 f0 e0
      (fun _ p1 f1 r1 =>
      have e1 := envTyped_of_regs e0 r1
      LandQ.stop (pc := 9200) (by decide +kernel) (by decide +kernel) p1 f1 e1
      )
      (fun _ p1 f1 r1 =>
      have e1 := envTyped_of_regs e0 r1
      LandQ.seg hp (lo := 9198) (n := 1)
        (envOut := [])
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        p1 f1 e1 fun _ p2 f2 e2 _ =>
        LandQ.stop (pc := 9199) (by decide +kernel) (by decide +kernel) p2 f2 e2
      )

theorem landS9201 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (_hp : Pre p L m)
    {u : TState} (hpc : u.pc = 9202) (hf : u.fault = none)
    (ht : EnvTyped (inQ 9201 (startEnv)) u) : LandQ L g u :=
  LandQ.gbra (pc := 9202) (pr := 9892) (tgt := 9204) (neg := false)
    (uni := true) (by decide +kernel) (by decide +kernel)
    hpc hf ht
    (fun _ p0 f0 r0 =>
    have e0 := envTyped_of_regs ht r0
    LandQ.stop (pc := 9204) (by decide +kernel) (by decide +kernel) p0 f0 e0
    )
    (fun _ p0 f0 r0 =>
    have e0 := envTyped_of_regs ht r0
    LandQ.bra (pc := 9203) (tgt := 9201) (uni := true) (by decide +kernel)
      p0 f0 fun _ p1 f1 r1 =>
      have e1 := envTyped_of_regs e0 r1
      LandQ.stop (pc := 9201) (by decide +kernel) (by decide +kernel) p1 f1 e1
    )


theorem landS8970 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    {u : TState} (hpc : u.pc = 8971) (hf : u.fault = none)
    (ht : EnvTyped (inQ 8970 (startEnv)) u) : LandQ L g u :=
  LandQ.seg hp (lo := 8971) (n := 4)
    (envOut := [(9483, .floatPair .f32), (9482, .floatPair .f32), (9481, .floatPair .f32),
      (9480, .floatPair .f32), prd 685, (1618, .bits 32), (1616, .bits 32), (1613, .bits 32),
      (1653, .float .f32), (5967, .bits 32), (1635, .bits 32), (9605, .bits 64), (1634, .bits 32),
      (9391, .floatPair .f32), (1629, .bits 32)])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    hpc hf ht fun _ p0 f0 e0 _ =>
    LandQ.stop (pc := 8975) (by decide +kernel) (by decide +kernel) p0 f0 e0

theorem landS8987 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    {u : TState} (hpc : u.pc = 8988) (hf : u.fault = none)
    (ht : EnvTyped (inQ 8987 (startEnv)) u) : LandQ L g u :=
  LandQ.seg hp (lo := 8988) (n := 4)
    (envOut := [(9491, .floatPair .f32), (9490, .floatPair .f32), (9489, .floatPair .f32),
      (9488, .floatPair .f32), prd 685, (1618, .bits 32), (1616, .bits 32), (1613, .bits 32),
      (1653, .float .f32), (5967, .bits 32), (1635, .bits 32), (9605, .bits 64), (1634, .bits 32),
      (9391, .floatPair .f32), (1629, .bits 32)])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    hpc hf ht fun _ p0 f0 e0 _ =>
    LandQ.stop (pc := 8992) (by decide +kernel) (by decide +kernel) p0 f0 e0

theorem landS9004 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    {u : TState} (hpc : u.pc = 9005) (hf : u.fault = none)
    (ht : EnvTyped (inQ 9004 (startEnv)) u) : LandQ L g u :=
  LandQ.seg hp (lo := 9005) (n := 4)
    (envOut := [(9499, .floatPair .f32), (9498, .floatPair .f32), (9497, .floatPair .f32),
      (9496, .floatPair .f32), prd 685, (1618, .bits 32), (1616, .bits 32), (1613, .bits 32),
      (1653, .float .f32), (5967, .bits 32), (1635, .bits 32), (9605, .bits 64), (1634, .bits 32),
      (9391, .floatPair .f32), (1629, .bits 32)])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    hpc hf ht fun _ p0 f0 e0 _ =>
    LandQ.stop (pc := 9009) (by decide +kernel) (by decide +kernel) p0 f0 e0

theorem landS9021 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    {u : TState} (hpc : u.pc = 9022) (hf : u.fault = none)
    (ht : EnvTyped (inQ 9021 (startEnv)) u) : LandQ L g u :=
  LandQ.seg hp (lo := 9022) (n := 4)
    (envOut := [(9507, .floatPair .f32), (9506, .floatPair .f32), (9505, .floatPair .f32),
      (9504, .floatPair .f32), prd 685, (1618, .bits 32), (1616, .bits 32), (1613, .bits 32),
      (1653, .float .f32), (5967, .bits 32), (1635, .bits 32), (9605, .bits 64), (1634, .bits 32),
      (9391, .floatPair .f32), (1629, .bits 32)])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    hpc hf ht fun _ p0 f0 e0 _ =>
    LandQ.stop (pc := 9026) (by decide +kernel) (by decide +kernel) p0 f0 e0

theorem landS9038 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    {u : TState} (hpc : u.pc = 9039) (hf : u.fault = none)
    (ht : EnvTyped (inQ 9038 (startEnv)) u) : LandQ L g u :=
  LandQ.seg hp (lo := 9039) (n := 4)
    (envOut := [(9515, .floatPair .f32), (9514, .floatPair .f32), (9513, .floatPair .f32),
      (9512, .floatPair .f32), prd 685, (1618, .bits 32), (1616, .bits 32), (1613, .bits 32),
      (1653, .float .f32), (5967, .bits 32), (1635, .bits 32), (9605, .bits 64), (1634, .bits 32),
      (9391, .floatPair .f32)])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    hpc hf ht fun _ p0 f0 e0 _ =>
    LandQ.stop (pc := 9043) (by decide +kernel) (by decide +kernel) p0 f0 e0

end
end PTX.Kernels.TmlFa4Fwd.Proof.CorrStrict
