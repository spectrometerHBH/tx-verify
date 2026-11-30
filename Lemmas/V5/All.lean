-- SPDX-License-Identifier: Apache-2.0
module

public import Lemmas.V5.Contracts
public import Lemmas.V5.Phase
public import Lemmas.V5.SiteStep
public import Lemmas.V5.SiteStep.Tc
public import Lemmas.V5.SiteStep.Matrix
public import Lemmas.V5.ThreadKit
public import Lemmas.V5.SafetyKit
public import Lemmas.V5.Domain.WarpUniform
public import Lemmas.V5.Domain.LocalMem
public import Lemmas.V5.Step.OutRun
public import Lemmas.V5.Progress.Bar
public import Lemmas.V5.Progress.BarPhased
public import Lemmas.V5.Progress.Blocked
public import Lemmas.V5.Progress.BulkWait
public import Lemmas.V5.Progress.Cluster
public import Lemmas.V5.Progress.Matrix
public import Lemmas.V5.Progress.Poll
public import Lemmas.V5.Progress.Rank
public import Lemmas.V5.Progress.Sched
public import Lemmas.V5.Progress.SetMaxReg
public import Lemmas.V5.Progress.Shfl
public import Lemmas.V5.Progress.Tc1
public import Lemmas.V5.Progress.Tma
public import Lemmas.V5.Progress.Warp
public import Lemmas.V5.Protocol.Arena
public import Lemmas.V5.Protocol.MbarRing
public import Lemmas.V5.Protocol.SharedLife
public import Lemmas.V5.Cert.CodeCert
public import Lemmas.V5.Cert.SymExec
public import Lemmas.V5.Cert.TypedRun
public import Lemmas.V5.Cert.StaticSafe
public import Lemmas.V5.Cert.StaticTc
public import Lemmas.V5.Cert.UnrollCheck

@[expose] public section

/-! # TxVerify v5.2 shared Pure-PCC verification engine

Umbrella export for the v5.2 architecture (used by tests/CI; individual kernel proof files import
only the minimal modules they need — e.g. `Cert*.lean` imports `Lemmas.V5.Cert.CodeCert` only):
* `Contracts`: state-free `CorrectBundle` dependency inversion
* `Phase`: longitudinal `Phase` algebra and transverse `AxisLift` (`Ctrl`/`Addr`/`Val`)
* `SiteStep` / `ThreadKit` / `SafetyKit`: declarative event-site, thread-frame, and safety kits
* `Protocol.{Arena,MbarRing,SharedLife}`: declarative memory arenas, mbarrier rings, shared life
* `Cert.{CodeCert,SymExec,TypedRun,StaticSafe,StaticTc,UnrollCheck}`: O(N) reflective
  code/site/static/typed/unroll certificates and instruction-general symbolic execution -/
