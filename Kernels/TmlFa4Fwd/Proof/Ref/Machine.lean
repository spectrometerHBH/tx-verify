-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.TmlFa4Fwd.Proof.Ref.Startup
public import Kernels.TmlFa4Fwd.Proof.Ref.Loader
public import Kernels.TmlFa4Fwd.Proof.Ref.Mma
public import Kernels.TmlFa4Fwd.Proof.Ref.Epilogue
public import Kernels.TmlFa4Fwd.Proof.Ref.Softmax
public import Kernels.TmlFa4Fwd.Proof.Ref.Correction
public import Lemmas.V5.Glue

public section

/-! # Pure-PCC v5.3 thread machine of `TmlFa4Fwd` (`Ref/Machine.lean`)

Every thread runs the startup (`Startup.code`) and then the role its warp index selects. The
thread machine is the V5 `SiteMachine.branch` of the startup into the role machines, entered at the
startup's `enter r` states (`exit`):

* the startup's two shuffled words the roles rely on are the CTA's shared base (`x1`) and the
  thread's own warp index (`x3`); `gate` checks both. When the gate holds and the dispatch target
  `r` is the entry of the thread's warp, the thread enters `Role.ofWarp (warp L g)`; otherwise it
  enters the stub of `r` (`stop`), which stops following the thread at its first event. That the
  gate holds on every thread is a warp-uniformity fact of the execution (lane 0 broadcasts both
  words), proved above this layer; `enterOf_site` (in `Ref/Sound.lean`) then excludes the stubs.
* the value machine `code` runs the data machines of the softmax and correction warps
  (`Softmax.Data.warpCode`, `Correction.Data.code`); the control machine `ctl` runs their control
  machines. `code` erases to `ctl` by `erase` (`Sound.erases`), so control facts proved on `ctl`
  transfer to `code` (`V5.Frame.stateAt_erase`).
* `RoleOk` is the per-thread invariant: a followed role state is the role of the thread's warp or
  a stub (`Sound.roleOk_after`).

This file holds definitions only and imports only the role def files (`Ref/<Role>.lean`). -/

namespace PTX.Kernels.TmlFa4Fwd.Proof.Thread
open PTX PTX.V5

noncomputable section

/-! ### Roles of warps -/

/-- The thread's warp index in its CTA. -/
@[expose] def warp (L : Launch) (g : Nat) : Nat := g % L.block / 32

/-- The role the dispatch selects for warp `w` (warps `0 … 15` of a 512-thread CTA). -/
@[expose] def _root_.PTX.Kernels.TmlFa4Fwd.Proof.Role.ofWarp (w : Nat) : Role :=
  if w < 8 then .softmax
  else if w < 12 then .correction
  else if w = 12 then .mma
  else if w = 13 then .epilogue
  else if w = 14 then .loader false
  else if w = 15 then .loader true
  else .stub .none

/-- The dispatch entry of a role. -/
@[expose] def _root_.PTX.Kernels.TmlFa4Fwd.Proof.Role.entry : Role → Startup.Entry
  | .epilogue => .epilogue
  | .mma => .mma
  | .correction => .correction
  | .loader _ => .loader
  | .stub r => r
  | .softmax => .softmax

/-- The startup words the roles rely on: the shared base (`x1`) and the warp index (`x3`). -/
@[expose] def gate (L : Launch) (g : Nat) (d : Startup.D) : Bool :=
  d.x1 == BitVec.ofNat 64 L.sharedBase && d.x3 == BitVec.ofNat 64 (warp L g)

/-- The role entered at a dispatch to `r`: the thread's warp role when the gate holds and `r` is
its entry, else the stub of `r`. -/
@[expose] def enterRole (L : Launch) (g : Nat) (d : Startup.D) (r : Startup.Entry) : Role :=
  if gate L g d && (Role.ofWarp (warp L g)).entry == r then Role.ofWarp (warp L g) else .stub r

/-- The startup's exits: the state `enter r` enters `enterRole L g d r`. -/
@[expose] def exit (L : Launch) (g : Nat) (d : Startup.D) : Option Role :=
  match d.site with
  | .enter r => some (enterRole L g d r)
  | _ => none

/-! ### The stub -/

/-- A one-site machine at `pc` that stops following the thread at its first event. -/
@[expose, reducible]
def stop (L : Launch) (g pc : Nat) : SiteMachine .deferred kernel Assumptions.all L g where
  D := Unit
  init := ()
  pc := fun _ => pc
  AtD := fun _ t => t.pc = pc ∧ t.fault = none
  atD_pc h := h.1
  atD_fault h := h.2
  guardOk _ gd := gd = none
  guardOk_sound _ h := by subst h; rfl
  inv _ := True
  next := fun _ _ => some none

/-! ### Role machines -/

/-- The value machine of each role (data machines for the softmax and correction warps). -/
@[expose, reducible]
def role (p : Params) (L : Launch) (g : Nat) :
    Role → SiteMachine .deferred kernel Assumptions.all L g
  | .epilogue => Epilogue.code p L g
  | .mma => Mma.M p L g
  | .correction => Correction.Data.code p L g
  | .loader b => Loader.F p L g b
  | .stub r => stop L g r.pc
  | .softmax => Softmax.Data.warpCode p L g

/-- The control machine of each role. -/
@[expose, reducible]
def roleCtl (p : Params) (L : Launch) (g : Nat) :
    Role → SiteMachine .deferred kernel Assumptions.all L g
  | .epilogue => Epilogue.code p L g
  | .mma => Mma.M p L g
  | .correction => Correction.Control.code p L g
  | .loader b => Loader.F p L g b
  | .stub r => stop L g r.pc
  | .softmax => Softmax.Control.warpCode p L g

/-- Erase a role's value state to its control state. -/
@[expose] def roleErase (p : Params) (L : Launch) (g : Nat) :
    (i : Role) → (role p L g i).D → (roleCtl p L g i).D
  | .epilogue => id
  | .mma => id
  | .correction => Correction.Control.erase
  | .loader _ => id
  | .stub _ => id
  | .softmax => Softmax.erase

/-! ### The thread machines -/

/-- **The thread machine** (value level): the startup, then the role of the thread's warp. -/
@[expose, reducible]
def code (p : Params) (L : Launch) (g : Nat) :
    SiteMachine .deferred kernel Assumptions.all L g :=
  SiteMachine.branch (Startup.code p L g) (role p L g) (exit L g)

/-- **The thread control machine**: the startup, then the role's control machine. -/
@[expose, reducible]
def ctl (p : Params) (L : Launch) (g : Nat) :
    SiteMachine .deferred kernel Assumptions.all L g :=
  SiteMachine.branch (Startup.code p L g) (roleCtl p L g) (exit L g)

/-- Erase a thread state of `code` to a thread state of `ctl`. -/
@[expose] def erase (p : Params) (L : Launch) (g : Nat) : (code p L g).D → (ctl p L g).D :=
  SiteMachine.eraseSum (roleErase p L g)

/-! ### The per-thread invariant -/

/-- A role index the thread may be in: the role of its warp, or a stub. -/
@[expose] def RoleIdx (L : Launch) (g : Nat) (i : Role) : Prop :=
  i = Role.ofWarp (warp L g) ∨ ∃ r, i = .stub r

/-- **Per-thread invariant** of the value machine: a role state is in a `RoleIdx` role. -/
@[expose] def RoleOk (p : Params) (L : Launch) (g : Nat) : (code p L g).D → Prop
  | .inl _ => True
  | .inr s => RoleIdx L g s.1

/-- Per-thread invariant of the control machine. -/
@[expose] def CtlRoleOk (p : Params) (L : Launch) (g : Nat) : (ctl p L g).D → Prop
  | .inl _ => True
  | .inr s => RoleIdx L g s.1

end
end PTX.Kernels.TmlFa4Fwd.Proof.Thread
