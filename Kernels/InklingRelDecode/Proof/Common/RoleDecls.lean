-- SPDX-License-Identifier: Apache-2.0
-- domain: consistent
module

public import Lemmas.V5.Progress.BarPhased
public import Lemmas.V5.Kernel.Next
public import Lemmas.V5.Domain.Trace
import Lemmas.Hw.Step.BarArrival
import Lemmas.Hw.Step.BulkWait
public import Lemmas.V5.Cert.StaticSafe
public import Tactics.KernelRfl
public import Lemmas.V5.Glue
import Lemmas.V5.Arith
public import Lemmas.V5.Progress.Warp
public import Kernels.InklingRelDecode.Assumptions

/-! ## Common.Sites -/

section

public section

namespace PTX.Kernels.InklingRelDecode.Proof
open PTX

/-- The instruction ranges of a role and the sites where it hands off control. -/
structure RoleDecl where
  region : List (Nat × Nat)
  exits : List Nat

/-- The program counters an instruction may reach on the next local step. -/
@[expose] def successors (pc : Nat) (ins : Instr) : List Nat :=
  match ins.op with
  | .bra target _ => if ins.guard.isSome then [target, pc + 1] else [target]
  | .brx _ targets _ => if ins.guard.isSome then (pc + 1) :: targets else targets
  | .ret | .exit | .trap => if ins.guard.isSome then [pc + 1] else []
  | _ => [pc + 1]

/-- Whether the role's intervals include this instruction. -/
@[expose] def RoleDecl.contains (d : RoleDecl) (pc : Nat) : Bool :=
  d.region.any fun (lo, hi) => lo ≤ pc && pc < hi

/-- Check that each instruction keeps control within the role, except at the declared exits. -/
@[expose] def RoleDecl.closedFrom (d : RoleDecl) : Nat → List Instr → Bool
  | _, [] => true
  | pc, ins :: rest =>
    (!d.contains pc || d.exits.contains pc || (successors pc ins).all d.contains) &&
      d.closedFrom (pc + 1) rest

/-- List the role's event instructions. -/
@[expose] def RoleDecl.sitesFrom (d : RoleDecl) : Nat → List Instr → List Nat
  | _, [] => []
  | pc, ins :: rest =>
    if d.contains pc && !ins.op.isLocal then pc :: d.sitesFrom (pc + 1) rest
    else d.sitesFrom (pc + 1) rest

@[expose] def startupDecl : RoleDecl := ⟨[(0, 28), (2331, 2333), (2337, 2338)], [27, 2337]⟩
@[expose] def proADecl : RoleDecl := ⟨[(27, 575)], [574]⟩
@[expose] def smDecl : RoleDecl := ⟨[(574, 2331), (2560, 2566)], [2565]⟩
@[expose] def epiDecl : RoleDecl := ⟨[(2565, 2853), (2855, 2856)], []⟩
@[expose] def dispatchDecl : RoleDecl :=
  ⟨[(2337, 2345), (2422, 2423), (2333, 2334), (2853, 2854), (2557, 2558)],
    [2344, 2422, 2333, 2853, 2557]⟩
@[expose] def loaderDecl : RoleDecl := ⟨[(2344, 2422), (2337, 2338)], [2337]⟩
@[expose] def mmaDecl : RoleDecl := ⟨[(2422, 2557), (2337, 2338)], [2337]⟩
@[expose] def idleDecl : RoleDecl := ⟨[(2333, 2338)], [2337]⟩
@[expose] def badRoleDecl : RoleDecl := ⟨[(2557, 2560), (2337, 2338)], [2337]⟩
@[expose] def workerExitDecl : RoleDecl := ⟨[(2853, 2856)], []⟩

/-- Every region is closed up to its exits. -/
theorem closed : [startupDecl, proADecl, smDecl, epiDecl, dispatchDecl, loaderDecl, mmaDecl,
    idleDecl, badRoleDecl, workerExitDecl].all
    (fun d => d.closedFrom 0 kernel.code) = true := by
  kernel_rfl

/-- The startup's event instructions: its sites and the two roles' first instructions. -/
@[expose] def startupSites : List Nat := [11, 12, 13, 14, 15, 17, 27, 2337]

theorem startup_sites : startupDecl.sitesFrom 0 kernel.code = startupSites := by
  kernel_rfl

/-- The prologue's event instructions: its sites and the softmax region's first instruction. -/
@[expose] def proASites : List Nat :=
  [27, 34, 37, 41, 130, 134, 135, 138, 139, 142, 143, 146, 147, 150, 151, 154, 155, 158,
    159, 162, 163, 166, 167, 170, 171, 174, 175, 178, 179, 180, 192, 193, 197, 201, 202, 203,
    211, 212, 213, 217, 220, 222, 223, 226, 227, 228, 231, 236, 237, 241, 243, 244, 245, 253,
    254, 255, 259, 262, 264, 265, 268, 269, 270, 273, 278, 279, 283, 285, 286, 287, 295, 296,
    297, 301, 304, 306, 307, 310, 311, 312, 315, 388, 390, 392, 394, 396, 398, 400, 402, 404,
    406, 408, 410, 412, 414, 416, 418, 420, 422, 424, 426, 428, 430, 432, 434, 436, 438, 440,
    442, 444, 446, 448, 450, 452, 454, 456, 458, 460, 462, 464, 466, 468, 470, 472, 474, 476,
    478, 480, 482, 484, 486, 488, 490, 492, 494, 496, 498, 500, 502, 504, 506, 508, 510, 512,
    514, 526, 532, 538, 544, 550, 556, 562, 568, 569, 570, 571, 573, 574]

theorem proA_sites : proADecl.sitesFrom 0 kernel.code = proASites := by
  kernel_rfl

end PTX.Kernels.InklingRelDecode.Proof

end
end
