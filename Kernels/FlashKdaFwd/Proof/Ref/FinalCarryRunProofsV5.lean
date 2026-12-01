-- SPDX-License-Identifier: Apache-2.0
module

public import Tactics.KernelRfl
public import Kernels.FlashKdaFwd.Spec
import Kernels.FlashKdaFwd.Proof.Ref.InstructionLookup
import Kernels.FlashKdaFwd.Proof.Cert.Shard0
import Kernels.FlashKdaFwd.Proof.Cert.Shard1
import Kernels.FlashKdaFwd.Proof.Cert.Shard2
import Kernels.FlashKdaFwd.Proof.Cert.Shard3
import Kernels.FlashKdaFwd.Proof.Cert.Shard4
import Kernels.FlashKdaFwd.Proof.Cert.Shard5
import Kernels.FlashKdaFwd.Proof.Cert.Shard6
import Kernels.FlashKdaFwd.Proof.Cert.Shard7
public import Kernels.FlashKdaFwd.Proof.Ref.Thread_DataLib
public import Kernels.FlashKdaFwd.Proof.Ref.FinalCarryRuns

/-! # FinalCarry scalar run correctness -/

section

public section

namespace PTX.Kernels.FlashKdaFwd.Proof.Thread.Run
open PTX PTX.Flow PTX.Proof PTX.Assumption

noncomputable section

set_option maxRecDepth 4096

theorem r3458_piece0 (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD PTX.Kernels.FlashKdaFwd.kernel PTX.Kernels.FlashKdaFwd.Assumptions.all L g 4 3458
        (r3458_facts0 V) 3462
      (r3458_facts1 V) (scalarCondition (scalarLookup (r3458_facts0 V)) r3458_items0) :=
  scalarRun (steps := r3458_items0)
    ⟨⟨(cert_code% 3458), rfl,
          (fun t ht => ScalarStep.fn_rule (Rules.rule_add64K 3458 t ht))⟩,
     ⟨(cert_code% 3459), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_swShrK 3459 t ht))⟩,
     ⟨(cert_code% 3460), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_and64 3460 t ht))⟩,
     ⟨(cert_code% 3461), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_swXor 3461 t ht))⟩,
     trivial⟩
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)

theorem r3458_run (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD PTX.Kernels.FlashKdaFwd.kernel PTX.Kernels.FlashKdaFwd.Assumptions.all L g 4 3458
        (r3458_facts0 V) 3462
      (r3458_facts1 V) (r3458_cond V) :=
  r3458_piece0 L g V

theorem r3463_piece0 (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD PTX.Kernels.FlashKdaFwd.kernel PTX.Kernels.FlashKdaFwd.Assumptions.all L g 4 3463
        (r3463_facts0 V) 3467
      (r3463_facts1 V) (scalarCondition (scalarLookup (r3463_facts0 V)) r3463_items0) :=
  scalarRun (steps := r3463_items0)
    ⟨⟨(cert_code% 3463), rfl,
          (fun t ht => ScalarStep.fn_rule (Rules.rule_add64K 3463 t ht))⟩,
     ⟨(cert_code% 3464), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_swShrK 3464 t ht))⟩,
     ⟨(cert_code% 3465), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_and64 3465 t ht))⟩,
     ⟨(cert_code% 3466), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_swXor 3466 t ht))⟩,
     trivial⟩
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)

theorem r3463_run (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD PTX.Kernels.FlashKdaFwd.kernel PTX.Kernels.FlashKdaFwd.Assumptions.all L g 4 3463
        (r3463_facts0 V) 3467
      (r3463_facts1 V) (r3463_cond V) :=
  r3463_piece0 L g V

theorem r3468_piece0 (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD PTX.Kernels.FlashKdaFwd.kernel PTX.Kernels.FlashKdaFwd.Assumptions.all L g 4 3468
        (r3468_facts0 V) 3472
      (r3468_facts1 V) (scalarCondition (scalarLookup (r3468_facts0 V)) r3468_items0) :=
  scalarRun (steps := r3468_items0)
    ⟨⟨(cert_code% 3468), rfl,
          (fun t ht => ScalarStep.fn_rule (Rules.rule_add64K 3468 t ht))⟩,
     ⟨(cert_code% 3469), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_swShrK 3469 t ht))⟩,
     ⟨(cert_code% 3470), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_and64 3470 t ht))⟩,
     ⟨(cert_code% 3471), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_swXor 3471 t ht))⟩,
     trivial⟩
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)

theorem r3468_run (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD PTX.Kernels.FlashKdaFwd.kernel PTX.Kernels.FlashKdaFwd.Assumptions.all L g 4 3468
        (r3468_facts0 V) 3472
      (r3468_facts1 V) (r3468_cond V) :=
  r3468_piece0 L g V

theorem r3473_piece0 (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD PTX.Kernels.FlashKdaFwd.kernel PTX.Kernels.FlashKdaFwd.Assumptions.all L g 4 3473
        (r3473_facts0 V) 3477
      (r3473_facts1 V) (scalarCondition (scalarLookup (r3473_facts0 V)) r3473_items0) :=
  scalarRun (steps := r3473_items0)
    ⟨⟨(cert_code% 3473), rfl,
          (fun t ht => ScalarStep.fn_rule (Rules.rule_add64K 3473 t ht))⟩,
     ⟨(cert_code% 3474), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_swShrK 3474 t ht))⟩,
     ⟨(cert_code% 3475), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_and64 3475 t ht))⟩,
     ⟨(cert_code% 3476), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_swXor 3476 t ht))⟩,
     trivial⟩
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)

theorem r3473_run (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD PTX.Kernels.FlashKdaFwd.kernel PTX.Kernels.FlashKdaFwd.Assumptions.all L g 4 3473
        (r3473_facts0 V) 3477
      (r3473_facts1 V) (r3473_cond V) :=
  r3473_piece0 L g V

theorem r3478_piece0 (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD PTX.Kernels.FlashKdaFwd.kernel PTX.Kernels.FlashKdaFwd.Assumptions.all L g 4 3478
        (r3478_facts0 V) 3482
      (r3478_facts1 V) (scalarCondition (scalarLookup (r3478_facts0 V)) r3478_items0) :=
  scalarRun (steps := r3478_items0)
    ⟨⟨(cert_code% 3478), rfl,
          (fun t ht => ScalarStep.fn_rule (Rules.rule_add64K 3478 t ht))⟩,
     ⟨(cert_code% 3479), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_swShrK 3479 t ht))⟩,
     ⟨(cert_code% 3480), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_and64 3480 t ht))⟩,
     ⟨(cert_code% 3481), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_swXor 3481 t ht))⟩,
     trivial⟩
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)

theorem r3478_run (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD PTX.Kernels.FlashKdaFwd.kernel PTX.Kernels.FlashKdaFwd.Assumptions.all L g 4 3478
        (r3478_facts0 V) 3482
      (r3478_facts1 V) (r3478_cond V) :=
  r3478_piece0 L g V

theorem r3483_piece0 (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD PTX.Kernels.FlashKdaFwd.kernel PTX.Kernels.FlashKdaFwd.Assumptions.all L g 4 3483
        (r3483_facts0 V) 3487
      (r3483_facts1 V) (scalarCondition (scalarLookup (r3483_facts0 V)) r3483_items0) :=
  scalarRun (steps := r3483_items0)
    ⟨⟨(cert_code% 3483), rfl,
          (fun t ht => ScalarStep.fn_rule (Rules.rule_add64K 3483 t ht))⟩,
     ⟨(cert_code% 3484), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_swShrK 3484 t ht))⟩,
     ⟨(cert_code% 3485), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_and64 3485 t ht))⟩,
     ⟨(cert_code% 3486), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_swXor 3486 t ht))⟩,
     trivial⟩
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)

theorem r3483_run (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD PTX.Kernels.FlashKdaFwd.kernel PTX.Kernels.FlashKdaFwd.Assumptions.all L g 4 3483
        (r3483_facts0 V) 3487
      (r3483_facts1 V) (r3483_cond V) :=
  r3483_piece0 L g V

theorem r3488_piece0 (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD PTX.Kernels.FlashKdaFwd.kernel PTX.Kernels.FlashKdaFwd.Assumptions.all L g 4 3488
        (r3488_facts0 V) 3492
      (r3488_facts1 V) (scalarCondition (scalarLookup (r3488_facts0 V)) r3488_items0) :=
  scalarRun (steps := r3488_items0)
    ⟨⟨(cert_code% 3488), rfl,
          (fun t ht => ScalarStep.fn_rule (Rules.rule_add64K 3488 t ht))⟩,
     ⟨(cert_code% 3489), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_swShrK 3489 t ht))⟩,
     ⟨(cert_code% 3490), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_and64 3490 t ht))⟩,
     ⟨(cert_code% 3491), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_swXor 3491 t ht))⟩,
     trivial⟩
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)

theorem r3488_run (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD PTX.Kernels.FlashKdaFwd.kernel PTX.Kernels.FlashKdaFwd.Assumptions.all L g 4 3488
        (r3488_facts0 V) 3492
      (r3488_facts1 V) (r3488_cond V) :=
  r3488_piece0 L g V

theorem r3493_piece0 (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD PTX.Kernels.FlashKdaFwd.kernel PTX.Kernels.FlashKdaFwd.Assumptions.all L g 4 3493
        (r3493_facts0 V) 3497
      (r3493_facts1 V) (scalarCondition (scalarLookup (r3493_facts0 V)) r3493_items0) :=
  scalarRun (steps := r3493_items0)
    ⟨⟨(cert_code% 3493), rfl,
          (fun t ht => ScalarStep.fn_rule (Rules.rule_add64K 3493 t ht))⟩,
     ⟨(cert_code% 3494), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_swShrK 3494 t ht))⟩,
     ⟨(cert_code% 3495), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_and64 3495 t ht))⟩,
     ⟨(cert_code% 3496), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_swXor 3496 t ht))⟩,
     trivial⟩
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)

theorem r3493_run (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD PTX.Kernels.FlashKdaFwd.kernel PTX.Kernels.FlashKdaFwd.Assumptions.all L g 4 3493
        (r3493_facts0 V) 3497
      (r3493_facts1 V) (r3493_cond V) :=
  r3493_piece0 L g V

theorem r3498_piece0 (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD PTX.Kernels.FlashKdaFwd.kernel PTX.Kernels.FlashKdaFwd.Assumptions.all L g 4 3498
        (r3498_facts0 V) 3502
      (r3498_facts1 V) (scalarCondition (scalarLookup (r3498_facts0 V)) r3498_items0) :=
  scalarRun (steps := r3498_items0)
    ⟨⟨(cert_code% 3498), rfl,
          (fun t ht => ScalarStep.fn_rule (Rules.rule_add64K 3498 t ht))⟩,
     ⟨(cert_code% 3499), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_swShrK 3499 t ht))⟩,
     ⟨(cert_code% 3500), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_and64 3500 t ht))⟩,
     ⟨(cert_code% 3501), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_swXor 3501 t ht))⟩,
     trivial⟩
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)

theorem r3498_run (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD PTX.Kernels.FlashKdaFwd.kernel PTX.Kernels.FlashKdaFwd.Assumptions.all L g 4 3498
        (r3498_facts0 V) 3502
      (r3498_facts1 V) (r3498_cond V) :=
  r3498_piece0 L g V

theorem r3503_piece0 (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD PTX.Kernels.FlashKdaFwd.kernel PTX.Kernels.FlashKdaFwd.Assumptions.all L g 4 3503
        (r3503_facts0 V) 3507
      (r3503_facts1 V) (scalarCondition (scalarLookup (r3503_facts0 V)) r3503_items0) :=
  scalarRun (steps := r3503_items0)
    ⟨⟨(cert_code% 3503), rfl,
          (fun t ht => ScalarStep.fn_rule (Rules.rule_add64K 3503 t ht))⟩,
     ⟨(cert_code% 3504), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_swShrK 3504 t ht))⟩,
     ⟨(cert_code% 3505), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_and64 3505 t ht))⟩,
     ⟨(cert_code% 3506), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_swXor 3506 t ht))⟩,
     trivial⟩
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)

theorem r3503_run (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD PTX.Kernels.FlashKdaFwd.kernel PTX.Kernels.FlashKdaFwd.Assumptions.all L g 4 3503
        (r3503_facts0 V) 3507
      (r3503_facts1 V) (r3503_cond V) :=
  r3503_piece0 L g V

theorem r3508_piece0 (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD PTX.Kernels.FlashKdaFwd.kernel PTX.Kernels.FlashKdaFwd.Assumptions.all L g 4 3508
        (r3508_facts0 V) 3512
      (r3508_facts1 V) (scalarCondition (scalarLookup (r3508_facts0 V)) r3508_items0) :=
  scalarRun (steps := r3508_items0)
    ⟨⟨(cert_code% 3508), rfl,
          (fun t ht => ScalarStep.fn_rule (Rules.rule_add64K 3508 t ht))⟩,
     ⟨(cert_code% 3509), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_swShrK 3509 t ht))⟩,
     ⟨(cert_code% 3510), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_and64 3510 t ht))⟩,
     ⟨(cert_code% 3511), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_swXor 3511 t ht))⟩,
     trivial⟩
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)

theorem r3508_run (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD PTX.Kernels.FlashKdaFwd.kernel PTX.Kernels.FlashKdaFwd.Assumptions.all L g 4 3508
        (r3508_facts0 V) 3512
      (r3508_facts1 V) (r3508_cond V) :=
  r3508_piece0 L g V

theorem r3513_piece0 (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD PTX.Kernels.FlashKdaFwd.kernel PTX.Kernels.FlashKdaFwd.Assumptions.all L g 4 3513
        (r3513_facts0 V) 3517
      (r3513_facts1 V) (scalarCondition (scalarLookup (r3513_facts0 V)) r3513_items0) :=
  scalarRun (steps := r3513_items0)
    ⟨⟨(cert_code% 3513), rfl,
          (fun t ht => ScalarStep.fn_rule (Rules.rule_add64K 3513 t ht))⟩,
     ⟨(cert_code% 3514), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_swShrK 3514 t ht))⟩,
     ⟨(cert_code% 3515), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_and64 3515 t ht))⟩,
     ⟨(cert_code% 3516), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_swXor 3516 t ht))⟩,
     trivial⟩
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)

theorem r3513_run (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD PTX.Kernels.FlashKdaFwd.kernel PTX.Kernels.FlashKdaFwd.Assumptions.all L g 4 3513
        (r3513_facts0 V) 3517
      (r3513_facts1 V) (r3513_cond V) :=
  r3513_piece0 L g V

theorem r3518_piece0 (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD PTX.Kernels.FlashKdaFwd.kernel PTX.Kernels.FlashKdaFwd.Assumptions.all L g 4 3518
        (r3518_facts0 V) 3522
      (r3518_facts1 V) (scalarCondition (scalarLookup (r3518_facts0 V)) r3518_items0) :=
  scalarRun (steps := r3518_items0)
    ⟨⟨(cert_code% 3518), rfl,
          (fun t ht => ScalarStep.fn_rule (Rules.rule_add64K 3518 t ht))⟩,
     ⟨(cert_code% 3519), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_swShrK 3519 t ht))⟩,
     ⟨(cert_code% 3520), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_and64 3520 t ht))⟩,
     ⟨(cert_code% 3521), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_swXor 3521 t ht))⟩,
     trivial⟩
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)

theorem r3518_run (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD PTX.Kernels.FlashKdaFwd.kernel PTX.Kernels.FlashKdaFwd.Assumptions.all L g 4 3518
        (r3518_facts0 V) 3522
      (r3518_facts1 V) (r3518_cond V) :=
  r3518_piece0 L g V

theorem r3523_piece0 (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD PTX.Kernels.FlashKdaFwd.kernel PTX.Kernels.FlashKdaFwd.Assumptions.all L g 4 3523
        (r3523_facts0 V) 3527
      (r3523_facts1 V) (scalarCondition (scalarLookup (r3523_facts0 V)) r3523_items0) :=
  scalarRun (steps := r3523_items0)
    ⟨⟨(cert_code% 3523), rfl,
          (fun t ht => ScalarStep.fn_rule (Rules.rule_add64K 3523 t ht))⟩,
     ⟨(cert_code% 3524), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_swShrK 3524 t ht))⟩,
     ⟨(cert_code% 3525), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_and64 3525 t ht))⟩,
     ⟨(cert_code% 3526), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_swXor 3526 t ht))⟩,
     trivial⟩
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)

theorem r3523_run (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD PTX.Kernels.FlashKdaFwd.kernel PTX.Kernels.FlashKdaFwd.Assumptions.all L g 4 3523
        (r3523_facts0 V) 3527
      (r3523_facts1 V) (r3523_cond V) :=
  r3523_piece0 L g V

theorem r3528_piece0 (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD PTX.Kernels.FlashKdaFwd.kernel PTX.Kernels.FlashKdaFwd.Assumptions.all L g 4 3528
        (r3528_facts0 V) 3532
      (r3528_facts1 V) (scalarCondition (scalarLookup (r3528_facts0 V)) r3528_items0) :=
  scalarRun (steps := r3528_items0)
    ⟨⟨(cert_code% 3528), rfl,
          (fun t ht => ScalarStep.fn_rule (Rules.rule_add64K 3528 t ht))⟩,
     ⟨(cert_code% 3529), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_swShrK 3529 t ht))⟩,
     ⟨(cert_code% 3530), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_and64 3530 t ht))⟩,
     ⟨(cert_code% 3531), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_swXor 3531 t ht))⟩,
     trivial⟩
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)

theorem r3528_run (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD PTX.Kernels.FlashKdaFwd.kernel PTX.Kernels.FlashKdaFwd.Assumptions.all L g 4 3528
        (r3528_facts0 V) 3532
      (r3528_facts1 V) (r3528_cond V) :=
  r3528_piece0 L g V

theorem r3533_piece0 (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD PTX.Kernels.FlashKdaFwd.kernel PTX.Kernels.FlashKdaFwd.Assumptions.all L g 4 3533
        (r3533_facts0 V) 3537
      (r3533_facts1 V) (scalarCondition (scalarLookup (r3533_facts0 V)) r3533_items0) :=
  scalarRun (steps := r3533_items0)
    ⟨⟨(cert_code% 3533), rfl,
          (fun t ht => ScalarStep.fn_rule (Rules.rule_add64K 3533 t ht))⟩,
     ⟨(cert_code% 3534), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_swShrK 3534 t ht))⟩,
     ⟨(cert_code% 3535), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_and64 3535 t ht))⟩,
     ⟨(cert_code% 3536), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_swXor 3536 t ht))⟩,
     trivial⟩
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)

theorem r3533_run (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD PTX.Kernels.FlashKdaFwd.kernel PTX.Kernels.FlashKdaFwd.Assumptions.all L g 4 3533
        (r3533_facts0 V) 3537
      (r3533_facts1 V) (r3533_cond V) :=
  r3533_piece0 L g V

theorem r3538_piece0 (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD PTX.Kernels.FlashKdaFwd.kernel PTX.Kernels.FlashKdaFwd.Assumptions.all L g 4 3538
        (r3538_facts0 V) 3542
      (r3538_facts1 V) (scalarCondition (scalarLookup (r3538_facts0 V)) r3538_items0) :=
  scalarRun (steps := r3538_items0)
    ⟨⟨(cert_code% 3538), rfl,
          (fun t ht => ScalarStep.fn_rule (Rules.rule_add64K 3538 t ht))⟩,
     ⟨(cert_code% 3539), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_swShrK 3539 t ht))⟩,
     ⟨(cert_code% 3540), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_and64 3540 t ht))⟩,
     ⟨(cert_code% 3541), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_swXor 3541 t ht))⟩,
     trivial⟩
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)

theorem r3538_run (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD PTX.Kernels.FlashKdaFwd.kernel PTX.Kernels.FlashKdaFwd.Assumptions.all L g 4 3538
        (r3538_facts0 V) 3542
      (r3538_facts1 V) (r3538_cond V) :=
  r3538_piece0 L g V

theorem r3543_piece0 (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD PTX.Kernels.FlashKdaFwd.kernel PTX.Kernels.FlashKdaFwd.Assumptions.all L g 4 3543
        (r3543_facts0 V) 3547
      (r3543_facts1 V) (scalarCondition (scalarLookup (r3543_facts0 V)) r3543_items0) :=
  scalarRun (steps := r3543_items0)
    ⟨⟨(cert_code% 3543), rfl,
          (fun t ht => ScalarStep.fn_rule (Rules.rule_add64K 3543 t ht))⟩,
     ⟨(cert_code% 3544), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_swShrK 3544 t ht))⟩,
     ⟨(cert_code% 3545), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_and64 3545 t ht))⟩,
     ⟨(cert_code% 3546), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_swXor 3546 t ht))⟩,
     trivial⟩
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)

theorem r3543_run (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD PTX.Kernels.FlashKdaFwd.kernel PTX.Kernels.FlashKdaFwd.Assumptions.all L g 4 3543
        (r3543_facts0 V) 3547
      (r3543_facts1 V) (r3543_cond V) :=
  r3543_piece0 L g V

theorem r3548_piece0 (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD PTX.Kernels.FlashKdaFwd.kernel PTX.Kernels.FlashKdaFwd.Assumptions.all L g 4 3548
        (r3548_facts0 V) 3552
      (r3548_facts1 V) (scalarCondition (scalarLookup (r3548_facts0 V)) r3548_items0) :=
  scalarRun (steps := r3548_items0)
    ⟨⟨(cert_code% 3548), rfl,
          (fun t ht => ScalarStep.fn_rule (Rules.rule_add64K 3548 t ht))⟩,
     ⟨(cert_code% 3549), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_swShrK 3549 t ht))⟩,
     ⟨(cert_code% 3550), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_and64 3550 t ht))⟩,
     ⟨(cert_code% 3551), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_swXor 3551 t ht))⟩,
     trivial⟩
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)

theorem r3548_run (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD PTX.Kernels.FlashKdaFwd.kernel PTX.Kernels.FlashKdaFwd.Assumptions.all L g 4 3548
        (r3548_facts0 V) 3552
      (r3548_facts1 V) (r3548_cond V) :=
  r3548_piece0 L g V

theorem r3553_piece0 (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD PTX.Kernels.FlashKdaFwd.kernel PTX.Kernels.FlashKdaFwd.Assumptions.all L g 4 3553
        (r3553_facts0 V) 3557
      (r3553_facts1 V) (scalarCondition (scalarLookup (r3553_facts0 V)) r3553_items0) :=
  scalarRun (steps := r3553_items0)
    ⟨⟨(cert_code% 3553), rfl,
          (fun t ht => ScalarStep.fn_rule (Rules.rule_add64K 3553 t ht))⟩,
     ⟨(cert_code% 3554), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_swShrK 3554 t ht))⟩,
     ⟨(cert_code% 3555), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_and64 3555 t ht))⟩,
     ⟨(cert_code% 3556), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_swXor 3556 t ht))⟩,
     trivial⟩
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)

theorem r3553_run (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD PTX.Kernels.FlashKdaFwd.kernel PTX.Kernels.FlashKdaFwd.Assumptions.all L g 4 3553
        (r3553_facts0 V) 3557
      (r3553_facts1 V) (r3553_cond V) :=
  r3553_piece0 L g V

theorem r3558_piece0 (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD PTX.Kernels.FlashKdaFwd.kernel PTX.Kernels.FlashKdaFwd.Assumptions.all L g 4 3558
        (r3558_facts0 V) 3562
      (r3558_facts1 V) (scalarCondition (scalarLookup (r3558_facts0 V)) r3558_items0) :=
  scalarRun (steps := r3558_items0)
    ⟨⟨(cert_code% 3558), rfl,
          (fun t ht => ScalarStep.fn_rule (Rules.rule_add64K 3558 t ht))⟩,
     ⟨(cert_code% 3559), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_swShrK 3559 t ht))⟩,
     ⟨(cert_code% 3560), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_and64 3560 t ht))⟩,
     ⟨(cert_code% 3561), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_swXor 3561 t ht))⟩,
     trivial⟩
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)

theorem r3558_run (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD PTX.Kernels.FlashKdaFwd.kernel PTX.Kernels.FlashKdaFwd.Assumptions.all L g 4 3558
        (r3558_facts0 V) 3562
      (r3558_facts1 V) (r3558_cond V) :=
  r3558_piece0 L g V

theorem r3563_piece0 (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD PTX.Kernels.FlashKdaFwd.kernel PTX.Kernels.FlashKdaFwd.Assumptions.all L g 4 3563
        (r3563_facts0 V) 3567
      (r3563_facts1 V) (scalarCondition (scalarLookup (r3563_facts0 V)) r3563_items0) :=
  scalarRun (steps := r3563_items0)
    ⟨⟨(cert_code% 3563), rfl,
          (fun t ht => ScalarStep.fn_rule (Rules.rule_add64K 3563 t ht))⟩,
     ⟨(cert_code% 3564), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_swShrK 3564 t ht))⟩,
     ⟨(cert_code% 3565), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_and64 3565 t ht))⟩,
     ⟨(cert_code% 3566), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_swXor 3566 t ht))⟩,
     trivial⟩
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)

theorem r3563_run (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD PTX.Kernels.FlashKdaFwd.kernel PTX.Kernels.FlashKdaFwd.Assumptions.all L g 4 3563
        (r3563_facts0 V) 3567
      (r3563_facts1 V) (r3563_cond V) :=
  r3563_piece0 L g V

theorem r3568_piece0 (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD PTX.Kernels.FlashKdaFwd.kernel PTX.Kernels.FlashKdaFwd.Assumptions.all L g 4 3568
        (r3568_facts0 V) 3572
      (r3568_facts1 V) (scalarCondition (scalarLookup (r3568_facts0 V)) r3568_items0) :=
  scalarRun (steps := r3568_items0)
    ⟨⟨(cert_code% 3568), rfl,
          (fun t ht => ScalarStep.fn_rule (Rules.rule_add64K 3568 t ht))⟩,
     ⟨(cert_code% 3569), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_swShrK 3569 t ht))⟩,
     ⟨(cert_code% 3570), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_and64 3570 t ht))⟩,
     ⟨(cert_code% 3571), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_swXor 3571 t ht))⟩,
     trivial⟩
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)

theorem r3568_run (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD PTX.Kernels.FlashKdaFwd.kernel PTX.Kernels.FlashKdaFwd.Assumptions.all L g 4 3568
        (r3568_facts0 V) 3572
      (r3568_facts1 V) (r3568_cond V) :=
  r3568_piece0 L g V

theorem r3573_piece0 (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD PTX.Kernels.FlashKdaFwd.kernel PTX.Kernels.FlashKdaFwd.Assumptions.all L g 4 3573
        (r3573_facts0 V) 3577
      (r3573_facts1 V) (scalarCondition (scalarLookup (r3573_facts0 V)) r3573_items0) :=
  scalarRun (steps := r3573_items0)
    ⟨⟨(cert_code% 3573), rfl,
          (fun t ht => ScalarStep.fn_rule (Rules.rule_add64K 3573 t ht))⟩,
     ⟨(cert_code% 3574), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_swShrK 3574 t ht))⟩,
     ⟨(cert_code% 3575), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_and64 3575 t ht))⟩,
     ⟨(cert_code% 3576), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_swXor 3576 t ht))⟩,
     trivial⟩
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)

theorem r3573_run (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD PTX.Kernels.FlashKdaFwd.kernel PTX.Kernels.FlashKdaFwd.Assumptions.all L g 4 3573
        (r3573_facts0 V) 3577
      (r3573_facts1 V) (r3573_cond V) :=
  r3573_piece0 L g V

theorem r3578_piece0 (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD PTX.Kernels.FlashKdaFwd.kernel PTX.Kernels.FlashKdaFwd.Assumptions.all L g 4 3578
        (r3578_facts0 V) 3582
      (r3578_facts1 V) (scalarCondition (scalarLookup (r3578_facts0 V)) r3578_items0) :=
  scalarRun (steps := r3578_items0)
    ⟨⟨(cert_code% 3578), rfl,
          (fun t ht => ScalarStep.fn_rule (Rules.rule_add64K 3578 t ht))⟩,
     ⟨(cert_code% 3579), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_swShrK 3579 t ht))⟩,
     ⟨(cert_code% 3580), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_and64 3580 t ht))⟩,
     ⟨(cert_code% 3581), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_swXor 3581 t ht))⟩,
     trivial⟩
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)

theorem r3578_run (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD PTX.Kernels.FlashKdaFwd.kernel PTX.Kernels.FlashKdaFwd.Assumptions.all L g 4 3578
        (r3578_facts0 V) 3582
      (r3578_facts1 V) (r3578_cond V) :=
  r3578_piece0 L g V

theorem r3583_piece0 (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD PTX.Kernels.FlashKdaFwd.kernel PTX.Kernels.FlashKdaFwd.Assumptions.all L g 4 3583
        (r3583_facts0 V) 3587
      (r3583_facts1 V) (scalarCondition (scalarLookup (r3583_facts0 V)) r3583_items0) :=
  scalarRun (steps := r3583_items0)
    ⟨⟨(cert_code% 3583), rfl,
          (fun t ht => ScalarStep.fn_rule (Rules.rule_add64K 3583 t ht))⟩,
     ⟨(cert_code% 3584), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_swShrK 3584 t ht))⟩,
     ⟨(cert_code% 3585), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_and64 3585 t ht))⟩,
     ⟨(cert_code% 3586), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_swXor 3586 t ht))⟩,
     trivial⟩
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)

theorem r3583_run (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD PTX.Kernels.FlashKdaFwd.kernel PTX.Kernels.FlashKdaFwd.Assumptions.all L g 4 3583
        (r3583_facts0 V) 3587
      (r3583_facts1 V) (r3583_cond V) :=
  r3583_piece0 L g V

theorem r3588_piece0 (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD PTX.Kernels.FlashKdaFwd.kernel PTX.Kernels.FlashKdaFwd.Assumptions.all L g 4 3588
        (r3588_facts0 V) 3592
      (r3588_facts1 V) (scalarCondition (scalarLookup (r3588_facts0 V)) r3588_items0) :=
  scalarRun (steps := r3588_items0)
    ⟨⟨(cert_code% 3588), rfl,
          (fun t ht => ScalarStep.fn_rule (Rules.rule_add64K 3588 t ht))⟩,
     ⟨(cert_code% 3589), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_swShrK 3589 t ht))⟩,
     ⟨(cert_code% 3590), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_and64 3590 t ht))⟩,
     ⟨(cert_code% 3591), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_swXor 3591 t ht))⟩,
     trivial⟩
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)

theorem r3588_run (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD PTX.Kernels.FlashKdaFwd.kernel PTX.Kernels.FlashKdaFwd.Assumptions.all L g 4 3588
        (r3588_facts0 V) 3592
      (r3588_facts1 V) (r3588_cond V) :=
  r3588_piece0 L g V

theorem r3593_piece0 (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD PTX.Kernels.FlashKdaFwd.kernel PTX.Kernels.FlashKdaFwd.Assumptions.all L g 4 3593
        (r3593_facts0 V) 3597
      (r3593_facts1 V) (scalarCondition (scalarLookup (r3593_facts0 V)) r3593_items0) :=
  scalarRun (steps := r3593_items0)
    ⟨⟨(cert_code% 3593), rfl,
          (fun t ht => ScalarStep.fn_rule (Rules.rule_add64K 3593 t ht))⟩,
     ⟨(cert_code% 3594), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_swShrK 3594 t ht))⟩,
     ⟨(cert_code% 3595), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_and64 3595 t ht))⟩,
     ⟨(cert_code% 3596), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_swXor 3596 t ht))⟩,
     trivial⟩
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)

theorem r3593_run (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD PTX.Kernels.FlashKdaFwd.kernel PTX.Kernels.FlashKdaFwd.Assumptions.all L g 4 3593
        (r3593_facts0 V) 3597
      (r3593_facts1 V) (r3593_cond V) :=
  r3593_piece0 L g V

theorem r3598_piece0 (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD PTX.Kernels.FlashKdaFwd.kernel PTX.Kernels.FlashKdaFwd.Assumptions.all L g 4 3598
        (r3598_facts0 V) 3602
      (r3598_facts1 V) (scalarCondition (scalarLookup (r3598_facts0 V)) r3598_items0) :=
  scalarRun (steps := r3598_items0)
    ⟨⟨(cert_code% 3598), rfl,
          (fun t ht => ScalarStep.fn_rule (Rules.rule_add64K 3598 t ht))⟩,
     ⟨(cert_code% 3599), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_swShrK 3599 t ht))⟩,
     ⟨(cert_code% 3600), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_and64 3600 t ht))⟩,
     ⟨(cert_code% 3601), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_swXor 3601 t ht))⟩,
     trivial⟩
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)

theorem r3598_run (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD PTX.Kernels.FlashKdaFwd.kernel PTX.Kernels.FlashKdaFwd.Assumptions.all L g 4 3598
        (r3598_facts0 V) 3602
      (r3598_facts1 V) (r3598_cond V) :=
  r3598_piece0 L g V

theorem r3603_piece0 (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD PTX.Kernels.FlashKdaFwd.kernel PTX.Kernels.FlashKdaFwd.Assumptions.all L g 4 3603
        (r3603_facts0 V) 3607
      (r3603_facts1 V) (scalarCondition (scalarLookup (r3603_facts0 V)) r3603_items0) :=
  scalarRun (steps := r3603_items0)
    ⟨⟨(cert_code% 3603), rfl,
          (fun t ht => ScalarStep.fn_rule (Rules.rule_add64K 3603 t ht))⟩,
     ⟨(cert_code% 3604), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_swShrK 3604 t ht))⟩,
     ⟨(cert_code% 3605), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_and64 3605 t ht))⟩,
     ⟨(cert_code% 3606), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_swXor 3606 t ht))⟩,
     trivial⟩
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)

theorem r3603_run (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD PTX.Kernels.FlashKdaFwd.kernel PTX.Kernels.FlashKdaFwd.Assumptions.all L g 4 3603
        (r3603_facts0 V) 3607
      (r3603_facts1 V) (r3603_cond V) :=
  r3603_piece0 L g V

theorem r3608_piece0 (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD PTX.Kernels.FlashKdaFwd.kernel PTX.Kernels.FlashKdaFwd.Assumptions.all L g 4 3608
        (r3608_facts0 V) 3612
      (r3608_facts1 V) (scalarCondition (scalarLookup (r3608_facts0 V)) r3608_items0) :=
  scalarRun (steps := r3608_items0)
    ⟨⟨(cert_code% 3608), rfl,
          (fun t ht => ScalarStep.fn_rule (Rules.rule_add64K 3608 t ht))⟩,
     ⟨(cert_code% 3609), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_swShrK 3609 t ht))⟩,
     ⟨(cert_code% 3610), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_and64 3610 t ht))⟩,
     ⟨(cert_code% 3611), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_swXor 3611 t ht))⟩,
     trivial⟩
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)

theorem r3608_run (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD PTX.Kernels.FlashKdaFwd.kernel PTX.Kernels.FlashKdaFwd.Assumptions.all L g 4 3608
        (r3608_facts0 V) 3612
      (r3608_facts1 V) (r3608_cond V) :=
  r3608_piece0 L g V

theorem r3613_piece0 (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD PTX.Kernels.FlashKdaFwd.kernel PTX.Kernels.FlashKdaFwd.Assumptions.all L g 4 3613
        (r3613_facts0 V) 3617
      (r3613_facts1 V) (scalarCondition (scalarLookup (r3613_facts0 V)) r3613_items0) :=
  scalarRun (steps := r3613_items0)
    ⟨⟨(cert_code% 3613), rfl,
          (fun t ht => ScalarStep.fn_rule (Rules.rule_add64K 3613 t ht))⟩,
     ⟨(cert_code% 3614), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_swShrK 3614 t ht))⟩,
     ⟨(cert_code% 3615), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_and64 3615 t ht))⟩,
     ⟨(cert_code% 3616), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_swXor 3616 t ht))⟩,
     trivial⟩
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)

theorem r3613_run (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD PTX.Kernels.FlashKdaFwd.kernel PTX.Kernels.FlashKdaFwd.Assumptions.all L g 4 3613
        (r3613_facts0 V) 3617
      (r3613_facts1 V) (r3613_cond V) :=
  r3613_piece0 L g V

end

end PTX.Kernels.FlashKdaFwd.Proof.Thread.Run

end
end

section

public section

namespace PTX.Kernels.FlashKdaFwd.Proof.Thread.Run
open PTX PTX.Flow PTX.Proof PTX.Assumption

noncomputable section

theorem r3618_piece0 (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD PTX.Kernels.FlashKdaFwd.kernel PTX.Kernels.FlashKdaFwd.Assumptions.all L g 4 3618
        (r3618_facts0 V) 3622
      (r3618_facts1 V) (scalarCondition (scalarLookup (r3618_facts0 V)) r3618_items0) :=
  scalarRun (steps := r3618_items0)
    ⟨⟨(cert_code% 3618), rfl,
          (fun t ht => ScalarStep.fn_rule (Rules.rule_add64K 3618 t ht))⟩,
     ⟨(cert_code% 3619), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_swShrK 3619 t ht))⟩,
     ⟨(cert_code% 3620), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_and64 3620 t ht))⟩,
     ⟨(cert_code% 3621), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_swXor 3621 t ht))⟩,
     trivial⟩
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)

theorem r3618_run (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD PTX.Kernels.FlashKdaFwd.kernel PTX.Kernels.FlashKdaFwd.Assumptions.all L g 4 3618
        (r3618_facts0 V) 3622
      (r3618_facts1 V) (r3618_cond V) :=
  r3618_piece0 L g V

theorem r3623_piece0 (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD PTX.Kernels.FlashKdaFwd.kernel PTX.Kernels.FlashKdaFwd.Assumptions.all L g 4 3623
        (r3623_facts0 V) 3627
      (r3623_facts1 V) (scalarCondition (scalarLookup (r3623_facts0 V)) r3623_items0) :=
  scalarRun (steps := r3623_items0)
    ⟨⟨(cert_code% 3623), rfl,
          (fun t ht => ScalarStep.fn_rule (Rules.rule_add64K 3623 t ht))⟩,
     ⟨(cert_code% 3624), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_swShrK 3624 t ht))⟩,
     ⟨(cert_code% 3625), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_and64 3625 t ht))⟩,
     ⟨(cert_code% 3626), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_swXor 3626 t ht))⟩,
     trivial⟩
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)

theorem r3623_run (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD PTX.Kernels.FlashKdaFwd.kernel PTX.Kernels.FlashKdaFwd.Assumptions.all L g 4 3623
        (r3623_facts0 V) 3627
      (r3623_facts1 V) (r3623_cond V) :=
  r3623_piece0 L g V

theorem r3628_piece0 (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD PTX.Kernels.FlashKdaFwd.kernel PTX.Kernels.FlashKdaFwd.Assumptions.all L g 4 3628
        (r3628_facts0 V) 3632
      (r3628_facts1 V) (scalarCondition (scalarLookup (r3628_facts0 V)) r3628_items0) :=
  scalarRun (steps := r3628_items0)
    ⟨⟨(cert_code% 3628), rfl,
          (fun t ht => ScalarStep.fn_rule (Rules.rule_add64K 3628 t ht))⟩,
     ⟨(cert_code% 3629), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_swShrK 3629 t ht))⟩,
     ⟨(cert_code% 3630), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_and64 3630 t ht))⟩,
     ⟨(cert_code% 3631), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_swXor 3631 t ht))⟩,
     trivial⟩
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)

theorem r3628_run (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD PTX.Kernels.FlashKdaFwd.kernel PTX.Kernels.FlashKdaFwd.Assumptions.all L g 4 3628
        (r3628_facts0 V) 3632
      (r3628_facts1 V) (r3628_cond V) :=
  r3628_piece0 L g V

theorem r3633_piece0 (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD PTX.Kernels.FlashKdaFwd.kernel PTX.Kernels.FlashKdaFwd.Assumptions.all L g 4 3633
        (r3633_facts0 V) 3637
      (r3633_facts1 V) (scalarCondition (scalarLookup (r3633_facts0 V)) r3633_items0) :=
  scalarRun (steps := r3633_items0)
    ⟨⟨(cert_code% 3633), rfl,
          (fun t ht => ScalarStep.fn_rule (Rules.rule_add64K 3633 t ht))⟩,
     ⟨(cert_code% 3634), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_swShrK 3634 t ht))⟩,
     ⟨(cert_code% 3635), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_and64 3635 t ht))⟩,
     ⟨(cert_code% 3636), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_swXor 3636 t ht))⟩,
     trivial⟩
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)

theorem r3633_run (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD PTX.Kernels.FlashKdaFwd.kernel PTX.Kernels.FlashKdaFwd.Assumptions.all L g 4 3633
        (r3633_facts0 V) 3637
      (r3633_facts1 V) (r3633_cond V) :=
  r3633_piece0 L g V

theorem r3638_piece0 (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD PTX.Kernels.FlashKdaFwd.kernel PTX.Kernels.FlashKdaFwd.Assumptions.all L g 4 3638
        (r3638_facts0 V) 3642
      (r3638_facts1 V) (scalarCondition (scalarLookup (r3638_facts0 V)) r3638_items0) :=
  scalarRun (steps := r3638_items0)
    ⟨⟨(cert_code% 3638), rfl,
          (fun t ht => ScalarStep.fn_rule (Rules.rule_add64K 3638 t ht))⟩,
     ⟨(cert_code% 3639), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_swShrK 3639 t ht))⟩,
     ⟨(cert_code% 3640), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_and64 3640 t ht))⟩,
     ⟨(cert_code% 3641), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_swXor 3641 t ht))⟩,
     trivial⟩
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)

theorem r3638_run (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD PTX.Kernels.FlashKdaFwd.kernel PTX.Kernels.FlashKdaFwd.Assumptions.all L g 4 3638
        (r3638_facts0 V) 3642
      (r3638_facts1 V) (r3638_cond V) :=
  r3638_piece0 L g V

theorem r3643_piece0 (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD PTX.Kernels.FlashKdaFwd.kernel PTX.Kernels.FlashKdaFwd.Assumptions.all L g 4 3643
        (r3643_facts0 V) 3647
      (r3643_facts1 V) (scalarCondition (scalarLookup (r3643_facts0 V)) r3643_items0) :=
  scalarRun (steps := r3643_items0)
    ⟨⟨(cert_code% 3643), rfl,
          (fun t ht => ScalarStep.fn_rule (Rules.rule_add64K 3643 t ht))⟩,
     ⟨(cert_code% 3644), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_swShrK 3644 t ht))⟩,
     ⟨(cert_code% 3645), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_and64 3645 t ht))⟩,
     ⟨(cert_code% 3646), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_swXor 3646 t ht))⟩,
     trivial⟩
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)

theorem r3643_run (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD PTX.Kernels.FlashKdaFwd.kernel PTX.Kernels.FlashKdaFwd.Assumptions.all L g 4 3643
        (r3643_facts0 V) 3647
      (r3643_facts1 V) (r3643_cond V) :=
  r3643_piece0 L g V

theorem r3648_piece0 (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD PTX.Kernels.FlashKdaFwd.kernel PTX.Kernels.FlashKdaFwd.Assumptions.all L g 4 3648
        (r3648_facts0 V) 3652
      (r3648_facts1 V) (scalarCondition (scalarLookup (r3648_facts0 V)) r3648_items0) :=
  scalarRun (steps := r3648_items0)
    ⟨⟨(cert_code% 3648), rfl,
          (fun t ht => ScalarStep.fn_rule (Rules.rule_add64K 3648 t ht))⟩,
     ⟨(cert_code% 3649), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_swShrK 3649 t ht))⟩,
     ⟨(cert_code% 3650), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_and64 3650 t ht))⟩,
     ⟨(cert_code% 3651), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_swXor 3651 t ht))⟩,
     trivial⟩
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)

theorem r3648_run (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD PTX.Kernels.FlashKdaFwd.kernel PTX.Kernels.FlashKdaFwd.Assumptions.all L g 4 3648
        (r3648_facts0 V) 3652
      (r3648_facts1 V) (r3648_cond V) :=
  r3648_piece0 L g V

theorem r3653_piece0 (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD PTX.Kernels.FlashKdaFwd.kernel PTX.Kernels.FlashKdaFwd.Assumptions.all L g 4 3653
        (r3653_facts0 V) 3657
      (r3653_facts1 V) (scalarCondition (scalarLookup (r3653_facts0 V)) r3653_items0) :=
  scalarRun (steps := r3653_items0)
    ⟨⟨(cert_code% 3653), rfl,
          (fun t ht => ScalarStep.fn_rule (Rules.rule_add64K 3653 t ht))⟩,
     ⟨(cert_code% 3654), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_swShrK 3654 t ht))⟩,
     ⟨(cert_code% 3655), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_and64 3655 t ht))⟩,
     ⟨(cert_code% 3656), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_swXor 3656 t ht))⟩,
     trivial⟩
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)

theorem r3653_run (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD PTX.Kernels.FlashKdaFwd.kernel PTX.Kernels.FlashKdaFwd.Assumptions.all L g 4 3653
        (r3653_facts0 V) 3657
      (r3653_facts1 V) (r3653_cond V) :=
  r3653_piece0 L g V

theorem r3658_piece0 (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD PTX.Kernels.FlashKdaFwd.kernel PTX.Kernels.FlashKdaFwd.Assumptions.all L g 4 3658
        (r3658_facts0 V) 3662
      (r3658_facts1 V) (scalarCondition (scalarLookup (r3658_facts0 V)) r3658_items0) :=
  scalarRun (steps := r3658_items0)
    ⟨⟨(cert_code% 3658), rfl,
          (fun t ht => ScalarStep.fn_rule (Rules.rule_add64K 3658 t ht))⟩,
     ⟨(cert_code% 3659), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_swShrK 3659 t ht))⟩,
     ⟨(cert_code% 3660), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_and64 3660 t ht))⟩,
     ⟨(cert_code% 3661), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_swXor 3661 t ht))⟩,
     trivial⟩
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)

theorem r3658_run (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD PTX.Kernels.FlashKdaFwd.kernel PTX.Kernels.FlashKdaFwd.Assumptions.all L g 4 3658
        (r3658_facts0 V) 3662
      (r3658_facts1 V) (r3658_cond V) :=
  r3658_piece0 L g V

theorem r3663_piece0 (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD PTX.Kernels.FlashKdaFwd.kernel PTX.Kernels.FlashKdaFwd.Assumptions.all L g 4 3663
        (r3663_facts0 V) 3667
      (r3663_facts1 V) (scalarCondition (scalarLookup (r3663_facts0 V)) r3663_items0) :=
  scalarRun (steps := r3663_items0)
    ⟨⟨(cert_code% 3663), rfl,
          (fun t ht => ScalarStep.fn_rule (Rules.rule_add64K 3663 t ht))⟩,
     ⟨(cert_code% 3664), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_swShrK 3664 t ht))⟩,
     ⟨(cert_code% 3665), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_and64 3665 t ht))⟩,
     ⟨(cert_code% 3666), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_swXor 3666 t ht))⟩,
     trivial⟩
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)

theorem r3663_run (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD PTX.Kernels.FlashKdaFwd.kernel PTX.Kernels.FlashKdaFwd.Assumptions.all L g 4 3663
        (r3663_facts0 V) 3667
      (r3663_facts1 V) (r3663_cond V) :=
  r3663_piece0 L g V

theorem r3668_piece0 (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD PTX.Kernels.FlashKdaFwd.kernel PTX.Kernels.FlashKdaFwd.Assumptions.all L g 4 3668
        (r3668_facts0 V) 3672
      (r3668_facts1 V) (scalarCondition (scalarLookup (r3668_facts0 V)) r3668_items0) :=
  scalarRun (steps := r3668_items0)
    ⟨⟨(cert_code% 3668), rfl,
          (fun t ht => ScalarStep.fn_rule (Rules.rule_add64K 3668 t ht))⟩,
     ⟨(cert_code% 3669), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_swShrK 3669 t ht))⟩,
     ⟨(cert_code% 3670), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_and64 3670 t ht))⟩,
     ⟨(cert_code% 3671), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_swXor 3671 t ht))⟩,
     trivial⟩
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)

theorem r3668_run (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD PTX.Kernels.FlashKdaFwd.kernel PTX.Kernels.FlashKdaFwd.Assumptions.all L g 4 3668
        (r3668_facts0 V) 3672
      (r3668_facts1 V) (r3668_cond V) :=
  r3668_piece0 L g V

theorem r3673_piece0 (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD PTX.Kernels.FlashKdaFwd.kernel PTX.Kernels.FlashKdaFwd.Assumptions.all L g 4 3673
        (r3673_facts0 V) 3677
      (r3673_facts1 V) (scalarCondition (scalarLookup (r3673_facts0 V)) r3673_items0) :=
  scalarRun (steps := r3673_items0)
    ⟨⟨(cert_code% 3673), rfl,
          (fun t ht => ScalarStep.fn_rule (Rules.rule_add64K 3673 t ht))⟩,
     ⟨(cert_code% 3674), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_swShrK 3674 t ht))⟩,
     ⟨(cert_code% 3675), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_and64 3675 t ht))⟩,
     ⟨(cert_code% 3676), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_swXor 3676 t ht))⟩,
     trivial⟩
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)

theorem r3673_run (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD PTX.Kernels.FlashKdaFwd.kernel PTX.Kernels.FlashKdaFwd.Assumptions.all L g 4 3673
        (r3673_facts0 V) 3677
      (r3673_facts1 V) (r3673_cond V) :=
  r3673_piece0 L g V

theorem r3678_piece0 (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD PTX.Kernels.FlashKdaFwd.kernel PTX.Kernels.FlashKdaFwd.Assumptions.all L g 4 3678
        (r3678_facts0 V) 3682
      (r3678_facts1 V) (scalarCondition (scalarLookup (r3678_facts0 V)) r3678_items0) :=
  scalarRun (steps := r3678_items0)
    ⟨⟨(cert_code% 3678), rfl,
          (fun t ht => ScalarStep.fn_rule (Rules.rule_add64K 3678 t ht))⟩,
     ⟨(cert_code% 3679), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_swShrK 3679 t ht))⟩,
     ⟨(cert_code% 3680), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_and64 3680 t ht))⟩,
     ⟨(cert_code% 3681), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_swXor 3681 t ht))⟩,
     trivial⟩
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)

theorem r3678_run (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD PTX.Kernels.FlashKdaFwd.kernel PTX.Kernels.FlashKdaFwd.Assumptions.all L g 4 3678
        (r3678_facts0 V) 3682
      (r3678_facts1 V) (r3678_cond V) :=
  r3678_piece0 L g V

theorem r3683_piece0 (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD PTX.Kernels.FlashKdaFwd.kernel PTX.Kernels.FlashKdaFwd.Assumptions.all L g 4 3683
        (r3683_facts0 V) 3687
      (r3683_facts1 V) (scalarCondition (scalarLookup (r3683_facts0 V)) r3683_items0) :=
  scalarRun (steps := r3683_items0)
    ⟨⟨(cert_code% 3683), rfl,
          (fun t ht => ScalarStep.fn_rule (Rules.rule_add64K 3683 t ht))⟩,
     ⟨(cert_code% 3684), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_swShrK 3684 t ht))⟩,
     ⟨(cert_code% 3685), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_and64 3685 t ht))⟩,
     ⟨(cert_code% 3686), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_swXor 3686 t ht))⟩,
     trivial⟩
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)

theorem r3683_run (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD PTX.Kernels.FlashKdaFwd.kernel PTX.Kernels.FlashKdaFwd.Assumptions.all L g 4 3683
        (r3683_facts0 V) 3687
      (r3683_facts1 V) (r3683_cond V) :=
  r3683_piece0 L g V

theorem r3688_piece0 (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD PTX.Kernels.FlashKdaFwd.kernel PTX.Kernels.FlashKdaFwd.Assumptions.all L g 4 3688
        (r3688_facts0 V) 3692
      (r3688_facts1 V) (scalarCondition (scalarLookup (r3688_facts0 V)) r3688_items0) :=
  scalarRun (steps := r3688_items0)
    ⟨⟨(cert_code% 3688), rfl,
          (fun t ht => ScalarStep.fn_rule (Rules.rule_add64K 3688 t ht))⟩,
     ⟨(cert_code% 3689), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_swShrK 3689 t ht))⟩,
     ⟨(cert_code% 3690), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_and64 3690 t ht))⟩,
     ⟨(cert_code% 3691), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_swXor 3691 t ht))⟩,
     trivial⟩
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)

theorem r3688_run (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD PTX.Kernels.FlashKdaFwd.kernel PTX.Kernels.FlashKdaFwd.Assumptions.all L g 4 3688
        (r3688_facts0 V) 3692
      (r3688_facts1 V) (r3688_cond V) :=
  r3688_piece0 L g V

theorem r3693_piece0 (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD PTX.Kernels.FlashKdaFwd.kernel PTX.Kernels.FlashKdaFwd.Assumptions.all L g 4 3693
        (r3693_facts0 V) 3697
      (r3693_facts1 V) (scalarCondition (scalarLookup (r3693_facts0 V)) r3693_items0) :=
  scalarRun (steps := r3693_items0)
    ⟨⟨(cert_code% 3693), rfl,
          (fun t ht => ScalarStep.fn_rule (Rules.rule_add64K 3693 t ht))⟩,
     ⟨(cert_code% 3694), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_swShrK 3694 t ht))⟩,
     ⟨(cert_code% 3695), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_and64 3695 t ht))⟩,
     ⟨(cert_code% 3696), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_swXor 3696 t ht))⟩,
     trivial⟩
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)

theorem r3693_run (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD PTX.Kernels.FlashKdaFwd.kernel PTX.Kernels.FlashKdaFwd.Assumptions.all L g 4 3693
        (r3693_facts0 V) 3697
      (r3693_facts1 V) (r3693_cond V) :=
  r3693_piece0 L g V

theorem r3698_piece0 (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD PTX.Kernels.FlashKdaFwd.kernel PTX.Kernels.FlashKdaFwd.Assumptions.all L g 4 3698
        (r3698_facts0 V) 3702
      (r3698_facts1 V) (scalarCondition (scalarLookup (r3698_facts0 V)) r3698_items0) :=
  scalarRun (steps := r3698_items0)
    ⟨⟨(cert_code% 3698), rfl,
          (fun t ht => ScalarStep.fn_rule (Rules.rule_add64K 3698 t ht))⟩,
     ⟨(cert_code% 3699), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_swShrK 3699 t ht))⟩,
     ⟨(cert_code% 3700), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_and64 3700 t ht))⟩,
     ⟨(cert_code% 3701), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_swXor 3701 t ht))⟩,
     trivial⟩
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)

theorem r3698_run (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD PTX.Kernels.FlashKdaFwd.kernel PTX.Kernels.FlashKdaFwd.Assumptions.all L g 4 3698
        (r3698_facts0 V) 3702
      (r3698_facts1 V) (r3698_cond V) :=
  r3698_piece0 L g V

theorem r3703_piece0 (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD PTX.Kernels.FlashKdaFwd.kernel PTX.Kernels.FlashKdaFwd.Assumptions.all L g 4 3703
        (r3703_facts0 V) 3707
      (r3703_facts1 V) (scalarCondition (scalarLookup (r3703_facts0 V)) r3703_items0) :=
  scalarRun (steps := r3703_items0)
    ⟨⟨(cert_code% 3703), rfl,
          (fun t ht => ScalarStep.fn_rule (Rules.rule_add64K 3703 t ht))⟩,
     ⟨(cert_code% 3704), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_swShrK 3704 t ht))⟩,
     ⟨(cert_code% 3705), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_and64 3705 t ht))⟩,
     ⟨(cert_code% 3706), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_swXor 3706 t ht))⟩,
     trivial⟩
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)

theorem r3703_run (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD PTX.Kernels.FlashKdaFwd.kernel PTX.Kernels.FlashKdaFwd.Assumptions.all L g 4 3703
        (r3703_facts0 V) 3707
      (r3703_facts1 V) (r3703_cond V) :=
  r3703_piece0 L g V

theorem r3708_piece0 (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD PTX.Kernels.FlashKdaFwd.kernel PTX.Kernels.FlashKdaFwd.Assumptions.all L g 4 3708
        (r3708_facts0 V) 3712
      (r3708_facts1 V) (scalarCondition (scalarLookup (r3708_facts0 V)) r3708_items0) :=
  scalarRun (steps := r3708_items0)
    ⟨⟨(cert_code% 3708), rfl,
          (fun t ht => ScalarStep.fn_rule (Rules.rule_add64K 3708 t ht))⟩,
     ⟨(cert_code% 3709), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_swShrK 3709 t ht))⟩,
     ⟨(cert_code% 3710), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_and64 3710 t ht))⟩,
     ⟨(cert_code% 3711), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_swXor 3711 t ht))⟩,
     trivial⟩
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)

theorem r3708_run (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD PTX.Kernels.FlashKdaFwd.kernel PTX.Kernels.FlashKdaFwd.Assumptions.all L g 4 3708
        (r3708_facts0 V) 3712
      (r3708_facts1 V) (r3708_cond V) :=
  r3708_piece0 L g V

theorem r3713_piece0 (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD PTX.Kernels.FlashKdaFwd.kernel PTX.Kernels.FlashKdaFwd.Assumptions.all L g 4 3713
        (r3713_facts0 V) 3717
      (r3713_facts1 V) (scalarCondition (scalarLookup (r3713_facts0 V)) r3713_items0) :=
  scalarRun (steps := r3713_items0)
    ⟨⟨(cert_code% 3713), rfl,
          (fun t ht => ScalarStep.fn_rule (Rules.rule_add64K 3713 t ht))⟩,
     ⟨(cert_code% 3714), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_swShrK 3714 t ht))⟩,
     ⟨(cert_code% 3715), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_and64 3715 t ht))⟩,
     ⟨(cert_code% 3716), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_swXor 3716 t ht))⟩,
     trivial⟩
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)

theorem r3713_run (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD PTX.Kernels.FlashKdaFwd.kernel PTX.Kernels.FlashKdaFwd.Assumptions.all L g 4 3713
        (r3713_facts0 V) 3717
      (r3713_facts1 V) (r3713_cond V) :=
  r3713_piece0 L g V

theorem r3718_piece0 (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD PTX.Kernels.FlashKdaFwd.kernel PTX.Kernels.FlashKdaFwd.Assumptions.all L g 4 3718
        (r3718_facts0 V) 3722
      (r3718_facts1 V) (scalarCondition (scalarLookup (r3718_facts0 V)) r3718_items0) :=
  scalarRun (steps := r3718_items0)
    ⟨⟨(cert_code% 3718), rfl,
          (fun t ht => ScalarStep.fn_rule (Rules.rule_add64K 3718 t ht))⟩,
     ⟨(cert_code% 3719), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_swShrK 3719 t ht))⟩,
     ⟨(cert_code% 3720), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_and64 3720 t ht))⟩,
     ⟨(cert_code% 3721), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_swXor 3721 t ht))⟩,
     trivial⟩
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)

theorem r3718_run (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD PTX.Kernels.FlashKdaFwd.kernel PTX.Kernels.FlashKdaFwd.Assumptions.all L g 4 3718
        (r3718_facts0 V) 3722
      (r3718_facts1 V) (r3718_cond V) :=
  r3718_piece0 L g V

theorem r3723_piece0 (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD PTX.Kernels.FlashKdaFwd.kernel PTX.Kernels.FlashKdaFwd.Assumptions.all L g 4 3723
        (r3723_facts0 V) 3727
      (r3723_facts1 V) (scalarCondition (scalarLookup (r3723_facts0 V)) r3723_items0) :=
  scalarRun (steps := r3723_items0)
    ⟨⟨(cert_code% 3723), rfl,
          (fun t ht => ScalarStep.fn_rule (Rules.rule_add64K 3723 t ht))⟩,
     ⟨(cert_code% 3724), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_swShrK 3724 t ht))⟩,
     ⟨(cert_code% 3725), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_and64 3725 t ht))⟩,
     ⟨(cert_code% 3726), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_swXor 3726 t ht))⟩,
     trivial⟩
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)

theorem r3723_run (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD PTX.Kernels.FlashKdaFwd.kernel PTX.Kernels.FlashKdaFwd.Assumptions.all L g 4 3723
        (r3723_facts0 V) 3727
      (r3723_facts1 V) (r3723_cond V) :=
  r3723_piece0 L g V

theorem r3728_piece0 (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD PTX.Kernels.FlashKdaFwd.kernel PTX.Kernels.FlashKdaFwd.Assumptions.all L g 4 3728
        (r3728_facts0 V) 3732
      (r3728_facts1 V) (scalarCondition (scalarLookup (r3728_facts0 V)) r3728_items0) :=
  scalarRun (steps := r3728_items0)
    ⟨⟨(cert_code% 3728), rfl,
          (fun t ht => ScalarStep.fn_rule (Rules.rule_add64K 3728 t ht))⟩,
     ⟨(cert_code% 3729), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_swShrK 3729 t ht))⟩,
     ⟨(cert_code% 3730), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_and64 3730 t ht))⟩,
     ⟨(cert_code% 3731), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_swXor 3731 t ht))⟩,
     trivial⟩
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)

theorem r3728_run (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD PTX.Kernels.FlashKdaFwd.kernel PTX.Kernels.FlashKdaFwd.Assumptions.all L g 4 3728
        (r3728_facts0 V) 3732
      (r3728_facts1 V) (r3728_cond V) :=
  r3728_piece0 L g V

theorem r3733_piece0 (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD PTX.Kernels.FlashKdaFwd.kernel PTX.Kernels.FlashKdaFwd.Assumptions.all L g 4 3733
        (r3733_facts0 V) 3737
      (r3733_facts1 V) (scalarCondition (scalarLookup (r3733_facts0 V)) r3733_items0) :=
  scalarRun (steps := r3733_items0)
    ⟨⟨(cert_code% 3733), rfl,
          (fun t ht => ScalarStep.fn_rule (Rules.rule_add64K 3733 t ht))⟩,
     ⟨(cert_code% 3734), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_swShrK 3734 t ht))⟩,
     ⟨(cert_code% 3735), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_and64 3735 t ht))⟩,
     ⟨(cert_code% 3736), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_swXor 3736 t ht))⟩,
     trivial⟩
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)

theorem r3733_run (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD PTX.Kernels.FlashKdaFwd.kernel PTX.Kernels.FlashKdaFwd.Assumptions.all L g 4 3733
        (r3733_facts0 V) 3737
      (r3733_facts1 V) (r3733_cond V) :=
  r3733_piece0 L g V

theorem r3738_piece0 (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD PTX.Kernels.FlashKdaFwd.kernel PTX.Kernels.FlashKdaFwd.Assumptions.all L g 4 3738
        (r3738_facts0 V) 3742
      (r3738_facts1 V) (scalarCondition (scalarLookup (r3738_facts0 V)) r3738_items0) :=
  scalarRun (steps := r3738_items0)
    ⟨⟨(cert_code% 3738), rfl,
          (fun t ht => ScalarStep.fn_rule (Rules.rule_add64K 3738 t ht))⟩,
     ⟨(cert_code% 3739), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_swShrK 3739 t ht))⟩,
     ⟨(cert_code% 3740), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_and64 3740 t ht))⟩,
     ⟨(cert_code% 3741), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_swXor 3741 t ht))⟩,
     trivial⟩
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)

theorem r3738_run (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD PTX.Kernels.FlashKdaFwd.kernel PTX.Kernels.FlashKdaFwd.Assumptions.all L g 4 3738
        (r3738_facts0 V) 3742
      (r3738_facts1 V) (r3738_cond V) :=
  r3738_piece0 L g V

theorem r3743_piece0 (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD PTX.Kernels.FlashKdaFwd.kernel PTX.Kernels.FlashKdaFwd.Assumptions.all L g 4 3743
        (r3743_facts0 V) 3747
      (r3743_facts1 V) (scalarCondition (scalarLookup (r3743_facts0 V)) r3743_items0) :=
  scalarRun (steps := r3743_items0)
    ⟨⟨(cert_code% 3743), rfl,
          (fun t ht => ScalarStep.fn_rule (Rules.rule_add64K 3743 t ht))⟩,
     ⟨(cert_code% 3744), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_swShrK 3744 t ht))⟩,
     ⟨(cert_code% 3745), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_and64 3745 t ht))⟩,
     ⟨(cert_code% 3746), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_swXor 3746 t ht))⟩,
     trivial⟩
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)

theorem r3743_run (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD PTX.Kernels.FlashKdaFwd.kernel PTX.Kernels.FlashKdaFwd.Assumptions.all L g 4 3743
        (r3743_facts0 V) 3747
      (r3743_facts1 V) (r3743_cond V) :=
  r3743_piece0 L g V

theorem r3748_piece0 (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD PTX.Kernels.FlashKdaFwd.kernel PTX.Kernels.FlashKdaFwd.Assumptions.all L g 4 3748
        (r3748_facts0 V) 3752
      (r3748_facts1 V) (scalarCondition (scalarLookup (r3748_facts0 V)) r3748_items0) :=
  scalarRun (steps := r3748_items0)
    ⟨⟨(cert_code% 3748), rfl,
          (fun t ht => ScalarStep.fn_rule (Rules.rule_add64K 3748 t ht))⟩,
     ⟨(cert_code% 3749), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_swShrK 3749 t ht))⟩,
     ⟨(cert_code% 3750), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_and64 3750 t ht))⟩,
     ⟨(cert_code% 3751), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_swXor 3751 t ht))⟩,
     trivial⟩
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)

theorem r3748_run (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD PTX.Kernels.FlashKdaFwd.kernel PTX.Kernels.FlashKdaFwd.Assumptions.all L g 4 3748
        (r3748_facts0 V) 3752
      (r3748_facts1 V) (r3748_cond V) :=
  r3748_piece0 L g V

theorem r3753_piece0 (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD PTX.Kernels.FlashKdaFwd.kernel PTX.Kernels.FlashKdaFwd.Assumptions.all L g 4 3753
        (r3753_facts0 V) 3757
      (r3753_facts1 V) (scalarCondition (scalarLookup (r3753_facts0 V)) r3753_items0) :=
  scalarRun (steps := r3753_items0)
    ⟨⟨(cert_code% 3753), rfl,
          (fun t ht => ScalarStep.fn_rule (Rules.rule_add64K 3753 t ht))⟩,
     ⟨(cert_code% 3754), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_swShrK 3754 t ht))⟩,
     ⟨(cert_code% 3755), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_and64 3755 t ht))⟩,
     ⟨(cert_code% 3756), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_swXor 3756 t ht))⟩,
     trivial⟩
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)

theorem r3753_run (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD PTX.Kernels.FlashKdaFwd.kernel PTX.Kernels.FlashKdaFwd.Assumptions.all L g 4 3753
        (r3753_facts0 V) 3757
      (r3753_facts1 V) (r3753_cond V) :=
  r3753_piece0 L g V

theorem r3758_piece0 (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD PTX.Kernels.FlashKdaFwd.kernel PTX.Kernels.FlashKdaFwd.Assumptions.all L g 4 3758
        (r3758_facts0 V) 3762
      (r3758_facts1 V) (scalarCondition (scalarLookup (r3758_facts0 V)) r3758_items0) :=
  scalarRun (steps := r3758_items0)
    ⟨⟨(cert_code% 3758), rfl,
          (fun t ht => ScalarStep.fn_rule (Rules.rule_add64K 3758 t ht))⟩,
     ⟨(cert_code% 3759), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_swShrK 3759 t ht))⟩,
     ⟨(cert_code% 3760), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_and64 3760 t ht))⟩,
     ⟨(cert_code% 3761), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_swXor 3761 t ht))⟩,
     trivial⟩
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)

theorem r3758_run (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD PTX.Kernels.FlashKdaFwd.kernel PTX.Kernels.FlashKdaFwd.Assumptions.all L g 4 3758
        (r3758_facts0 V) 3762
      (r3758_facts1 V) (r3758_cond V) :=
  r3758_piece0 L g V

theorem r3763_piece0 (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD PTX.Kernels.FlashKdaFwd.kernel PTX.Kernels.FlashKdaFwd.Assumptions.all L g 4 3763
        (r3763_facts0 V) 3767
      (r3763_facts1 V) (scalarCondition (scalarLookup (r3763_facts0 V)) r3763_items0) :=
  scalarRun (steps := r3763_items0)
    ⟨⟨(cert_code% 3763), rfl,
          (fun t ht => ScalarStep.fn_rule (Rules.rule_add64K 3763 t ht))⟩,
     ⟨(cert_code% 3764), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_swShrK 3764 t ht))⟩,
     ⟨(cert_code% 3765), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_and64 3765 t ht))⟩,
     ⟨(cert_code% 3766), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_swXor 3766 t ht))⟩,
     trivial⟩
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)

theorem r3763_run (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD PTX.Kernels.FlashKdaFwd.kernel PTX.Kernels.FlashKdaFwd.Assumptions.all L g 4 3763
        (r3763_facts0 V) 3767
      (r3763_facts1 V) (r3763_cond V) :=
  r3763_piece0 L g V

end

end PTX.Kernels.FlashKdaFwd.Proof.Thread.Run

end
end

section

public section

namespace PTX.Kernels.FlashKdaFwd.Proof.Thread.Run
open PTX PTX.Flow PTX.Proof PTX.Assumption

noncomputable section

set_option maxRecDepth 4096

theorem r421_piece0 (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD PTX.Kernels.FlashKdaFwd.kernel PTX.Kernels.FlashKdaFwd.Assumptions.all L g 5 421
        (r421_facts0 V) 426
      (r421_facts1 V) (scalarCondition (scalarLookup (r421_facts0 V)) r421_items0) :=
  scalarRun (steps := r421_items0)
    ⟨⟨(cert_code% 421), rfl,
          (fun t ht => ScalarStep.fn_rule (Rules.rule_add64 421 t ht))⟩,
     ⟨(cert_code% 422), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_add64K 422 t ht))⟩,
     ⟨(cert_code% 423), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_swShrK 423 t ht))⟩,
     ⟨(cert_code% 424), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_and64 424 t ht))⟩,
     ⟨(cert_code% 425), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_swXor 425 t ht))⟩,
     trivial⟩
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)

theorem r421_run (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD PTX.Kernels.FlashKdaFwd.kernel PTX.Kernels.FlashKdaFwd.Assumptions.all L g 5 421
        (r421_facts0 V) 426
      (r421_facts1 V) (r421_cond V) :=
  r421_piece0 L g V

theorem r438_piece0 (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD PTX.Kernels.FlashKdaFwd.kernel PTX.Kernels.FlashKdaFwd.Assumptions.all L g 5 438
        (r438_facts0 V) 443
      (r438_facts1 V) (scalarCondition (scalarLookup (r438_facts0 V)) r438_items0) :=
  scalarRun (steps := r438_items0)
    ⟨⟨(cert_code% 438), rfl,
          (fun t ht => ScalarStep.fn_rule (Rules.rule_add64 438 t ht))⟩,
     ⟨(cert_code% 439), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_add64K 439 t ht))⟩,
     ⟨(cert_code% 440), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_swShrK 440 t ht))⟩,
     ⟨(cert_code% 441), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_and64 441 t ht))⟩,
     ⟨(cert_code% 442), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_swXor 442 t ht))⟩,
     trivial⟩
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)

theorem r438_run (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD PTX.Kernels.FlashKdaFwd.kernel PTX.Kernels.FlashKdaFwd.Assumptions.all L g 5 438
        (r438_facts0 V) 443
      (r438_facts1 V) (r438_cond V) :=
  r438_piece0 L g V

theorem r468_piece0 (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD PTX.Kernels.FlashKdaFwd.kernel PTX.Kernels.FlashKdaFwd.Assumptions.all L g 5 468
        (r468_facts0 V) 473
      (r468_facts1 V) (scalarCondition (scalarLookup (r468_facts0 V)) r468_items0) :=
  scalarRun (steps := r468_items0)
    ⟨⟨(cert_code% 468), rfl,
          (fun t ht => ScalarStep.fn_rule (Rules.rule_add64 468 t ht))⟩,
     ⟨(cert_code% 469), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_add64K 469 t ht))⟩,
     ⟨(cert_code% 470), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_swShrK 470 t ht))⟩,
     ⟨(cert_code% 471), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_and64 471 t ht))⟩,
     ⟨(cert_code% 472), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_swXor 472 t ht))⟩,
     trivial⟩
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)

theorem r468_run (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD PTX.Kernels.FlashKdaFwd.kernel PTX.Kernels.FlashKdaFwd.Assumptions.all L g 5 468
        (r468_facts0 V) 473
      (r468_facts1 V) (r468_cond V) :=
  r468_piece0 L g V

theorem r485_piece0 (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD PTX.Kernels.FlashKdaFwd.kernel PTX.Kernels.FlashKdaFwd.Assumptions.all L g 5 485
        (r485_facts0 V) 490
      (r485_facts1 V) (scalarCondition (scalarLookup (r485_facts0 V)) r485_items0) :=
  scalarRun (steps := r485_items0)
    ⟨⟨(cert_code% 485), rfl,
          (fun t ht => ScalarStep.fn_rule (Rules.rule_add64 485 t ht))⟩,
     ⟨(cert_code% 486), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_add64K 486 t ht))⟩,
     ⟨(cert_code% 487), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_swShrK 487 t ht))⟩,
     ⟨(cert_code% 488), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_and64 488 t ht))⟩,
     ⟨(cert_code% 489), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_swXor 489 t ht))⟩,
     trivial⟩
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)

theorem r485_run (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD PTX.Kernels.FlashKdaFwd.kernel PTX.Kernels.FlashKdaFwd.Assumptions.all L g 5 485
        (r485_facts0 V) 490
      (r485_facts1 V) (r485_cond V) :=
  r485_piece0 L g V

theorem r508_piece0 (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD PTX.Kernels.FlashKdaFwd.kernel PTX.Kernels.FlashKdaFwd.Assumptions.all L g 5 508
        (r508_facts0 V) 513
      (r508_facts1 V) (scalarCondition (scalarLookup (r508_facts0 V)) r508_items0) :=
  scalarRun (steps := r508_items0)
    ⟨⟨(cert_code% 508), rfl,
          (fun t ht => ScalarStep.fn_rule (Rules.rule_add64 508 t ht))⟩,
     ⟨(cert_code% 509), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_add64K 509 t ht))⟩,
     ⟨(cert_code% 510), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_swShrK 510 t ht))⟩,
     ⟨(cert_code% 511), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_and64 511 t ht))⟩,
     ⟨(cert_code% 512), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_swXor 512 t ht))⟩,
     trivial⟩
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)

theorem r508_run (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD PTX.Kernels.FlashKdaFwd.kernel PTX.Kernels.FlashKdaFwd.Assumptions.all L g 5 508
        (r508_facts0 V) 513
      (r508_facts1 V) (r508_cond V) :=
  r508_piece0 L g V

theorem r525_piece0 (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD PTX.Kernels.FlashKdaFwd.kernel PTX.Kernels.FlashKdaFwd.Assumptions.all L g 5 525
        (r525_facts0 V) 530
      (r525_facts1 V) (scalarCondition (scalarLookup (r525_facts0 V)) r525_items0) :=
  scalarRun (steps := r525_items0)
    ⟨⟨(cert_code% 525), rfl,
          (fun t ht => ScalarStep.fn_rule (Rules.rule_add64 525 t ht))⟩,
     ⟨(cert_code% 526), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_add64K 526 t ht))⟩,
     ⟨(cert_code% 527), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_swShrK 527 t ht))⟩,
     ⟨(cert_code% 528), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_and64 528 t ht))⟩,
     ⟨(cert_code% 529), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_swXor 529 t ht))⟩,
     trivial⟩
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)

theorem r525_run (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD PTX.Kernels.FlashKdaFwd.kernel PTX.Kernels.FlashKdaFwd.Assumptions.all L g 5 525
        (r525_facts0 V) 530
      (r525_facts1 V) (r525_cond V) :=
  r525_piece0 L g V

theorem r548_piece0 (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD PTX.Kernels.FlashKdaFwd.kernel PTX.Kernels.FlashKdaFwd.Assumptions.all L g 5 548
        (r548_facts0 V) 553
      (r548_facts1 V) (scalarCondition (scalarLookup (r548_facts0 V)) r548_items0) :=
  scalarRun (steps := r548_items0)
    ⟨⟨(cert_code% 548), rfl,
          (fun t ht => ScalarStep.fn_rule (Rules.rule_add64 548 t ht))⟩,
     ⟨(cert_code% 549), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_add64K 549 t ht))⟩,
     ⟨(cert_code% 550), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_swShrK 550 t ht))⟩,
     ⟨(cert_code% 551), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_and64 551 t ht))⟩,
     ⟨(cert_code% 552), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_swXor 552 t ht))⟩,
     trivial⟩
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)

theorem r548_run (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD PTX.Kernels.FlashKdaFwd.kernel PTX.Kernels.FlashKdaFwd.Assumptions.all L g 5 548
        (r548_facts0 V) 553
      (r548_facts1 V) (r548_cond V) :=
  r548_piece0 L g V

theorem r565_piece0 (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD PTX.Kernels.FlashKdaFwd.kernel PTX.Kernels.FlashKdaFwd.Assumptions.all L g 5 565
        (r565_facts0 V) 570
      (r565_facts1 V) (scalarCondition (scalarLookup (r565_facts0 V)) r565_items0) :=
  scalarRun (steps := r565_items0)
    ⟨⟨(cert_code% 565), rfl,
          (fun t ht => ScalarStep.fn_rule (Rules.rule_add64 565 t ht))⟩,
     ⟨(cert_code% 566), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_add64K 566 t ht))⟩,
     ⟨(cert_code% 567), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_swShrK 567 t ht))⟩,
     ⟨(cert_code% 568), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_and64 568 t ht))⟩,
     ⟨(cert_code% 569), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_swXor 569 t ht))⟩,
     trivial⟩
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)

theorem r565_run (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD PTX.Kernels.FlashKdaFwd.kernel PTX.Kernels.FlashKdaFwd.Assumptions.all L g 5 565
        (r565_facts0 V) 570
      (r565_facts1 V) (r565_cond V) :=
  r565_piece0 L g V

theorem r588_piece0 (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD PTX.Kernels.FlashKdaFwd.kernel PTX.Kernels.FlashKdaFwd.Assumptions.all L g 5 588
        (r588_facts0 V) 593
      (r588_facts1 V) (scalarCondition (scalarLookup (r588_facts0 V)) r588_items0) :=
  scalarRun (steps := r588_items0)
    ⟨⟨(cert_code% 588), rfl,
          (fun t ht => ScalarStep.fn_rule (Rules.rule_add64 588 t ht))⟩,
     ⟨(cert_code% 589), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_add64K 589 t ht))⟩,
     ⟨(cert_code% 590), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_swShrK 590 t ht))⟩,
     ⟨(cert_code% 591), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_and64 591 t ht))⟩,
     ⟨(cert_code% 592), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_swXor 592 t ht))⟩,
     trivial⟩
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)

theorem r588_run (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD PTX.Kernels.FlashKdaFwd.kernel PTX.Kernels.FlashKdaFwd.Assumptions.all L g 5 588
        (r588_facts0 V) 593
      (r588_facts1 V) (r588_cond V) :=
  r588_piece0 L g V

theorem r605_piece0 (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD PTX.Kernels.FlashKdaFwd.kernel PTX.Kernels.FlashKdaFwd.Assumptions.all L g 5 605
        (r605_facts0 V) 610
      (r605_facts1 V) (scalarCondition (scalarLookup (r605_facts0 V)) r605_items0) :=
  scalarRun (steps := r605_items0)
    ⟨⟨(cert_code% 605), rfl,
          (fun t ht => ScalarStep.fn_rule (Rules.rule_add64 605 t ht))⟩,
     ⟨(cert_code% 606), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_add64K 606 t ht))⟩,
     ⟨(cert_code% 607), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_swShrK 607 t ht))⟩,
     ⟨(cert_code% 608), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_and64 608 t ht))⟩,
     ⟨(cert_code% 609), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_swXor 609 t ht))⟩,
     trivial⟩
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)

theorem r605_run (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD PTX.Kernels.FlashKdaFwd.kernel PTX.Kernels.FlashKdaFwd.Assumptions.all L g 5 605
        (r605_facts0 V) 610
      (r605_facts1 V) (r605_cond V) :=
  r605_piece0 L g V

theorem r631_piece0 (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD PTX.Kernels.FlashKdaFwd.kernel PTX.Kernels.FlashKdaFwd.Assumptions.all L g 1 631
        (r631_facts0 V) 632
      (r631_facts1 V) (scalarCondition (scalarLookup (r631_facts0 V)) r631_items0) :=
  scalarRun (steps := r631_items0)
    ⟨⟨(cert_code% 631), rfl,
          (fun t ht => ScalarStep.fn_rule (Rules.rule_add64 631 t ht))⟩,
     trivial⟩
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)

theorem r631_run (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD PTX.Kernels.FlashKdaFwd.kernel PTX.Kernels.FlashKdaFwd.Assumptions.all L g 1 631
        (r631_facts0 V) 632
      (r631_facts1 V) (r631_cond V) :=
  r631_piece0 L g V

theorem r633_piece0 (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD PTX.Kernels.FlashKdaFwd.kernel PTX.Kernels.FlashKdaFwd.Assumptions.all L g 16 633
        (r633_facts0 V) 649
      (r633_facts1 V) (scalarCondition (scalarLookup (r633_facts0 V)) r633_items0) :=
  scalarRun (steps := r633_items0)
    ⟨⟨(cert_code% 633), rfl,
          Rules.rule_mov 633⟩,
     ⟨(cert_code% 634), rfl,
         Rules.rule_mov 634⟩,
     ⟨(cert_code% 635), rfl,
         Rules.rule_mov 635⟩,
     ⟨(cert_code% 636), rfl,
         Rules.rule_mov 636⟩,
     ⟨(cert_code% 637), rfl,
         Rules.rule_mov 637⟩,
     ⟨(cert_code% 638), rfl,
         Rules.rule_mov 638⟩,
     ⟨(cert_code% 639), rfl,
         Rules.rule_mov 639⟩,
     ⟨(cert_code% 640), rfl,
         Rules.rule_mov 640⟩,
     ⟨(cert_code% 641), rfl,
         Rules.rule_mov 641⟩,
     ⟨(cert_code% 642), rfl,
         Rules.rule_mov 642⟩,
     ⟨(cert_code% 643), rfl,
         Rules.rule_mov 643⟩,
     ⟨(cert_code% 644), rfl,
         Rules.rule_mov 644⟩,
     ⟨(cert_code% 645), rfl,
         Rules.rule_mov 645⟩,
     ⟨(cert_code% 646), rfl,
         Rules.rule_mov 646⟩,
     ⟨(cert_code% 647), rfl,
         Rules.rule_mov 647⟩,
     ⟨(cert_code% 648), rfl,
         Rules.rule_mov 648⟩,
     trivial⟩
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)

theorem r633_piece1 (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD PTX.Kernels.FlashKdaFwd.kernel PTX.Kernels.FlashKdaFwd.Assumptions.all L g 16 649
        (r633_facts1 V) 665
      (r633_facts2 V) (scalarCondition (scalarLookup (r633_facts1 V)) r633_items1) :=
  scalarRun (steps := r633_items1)
    ⟨⟨(cert_code% 649), rfl,
          Rules.rule_mov 649⟩,
     ⟨(cert_code% 650), rfl,
         Rules.rule_mov 650⟩,
     ⟨(cert_code% 651), rfl,
         Rules.rule_mov 651⟩,
     ⟨(cert_code% 652), rfl,
         Rules.rule_mov 652⟩,
     ⟨(cert_code% 653), rfl,
         Rules.rule_mov 653⟩,
     ⟨(cert_code% 654), rfl,
         Rules.rule_mov 654⟩,
     ⟨(cert_code% 655), rfl,
         Rules.rule_mov 655⟩,
     ⟨(cert_code% 656), rfl,
         Rules.rule_mov 656⟩,
     ⟨(cert_code% 657), rfl,
         Rules.rule_mov 657⟩,
     ⟨(cert_code% 658), rfl,
         Rules.rule_mov 658⟩,
     ⟨(cert_code% 659), rfl,
         Rules.rule_mov 659⟩,
     ⟨(cert_code% 660), rfl,
         Rules.rule_mov 660⟩,
     ⟨(cert_code% 661), rfl,
         Rules.rule_mov 661⟩,
     ⟨(cert_code% 662), rfl,
         Rules.rule_mov 662⟩,
     ⟨(cert_code% 663), rfl,
         Rules.rule_mov 663⟩,
     ⟨(cert_code% 664), rfl,
         Rules.rule_mov 664⟩,
     trivial⟩
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)

theorem r633_piece2 (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD PTX.Kernels.FlashKdaFwd.kernel PTX.Kernels.FlashKdaFwd.Assumptions.all L g 16 665
        (r633_facts2 V) 681
      (r633_facts3 V) (scalarCondition (scalarLookup (r633_facts2 V)) r633_items2) :=
  scalarRun (steps := r633_items2)
    ⟨⟨(cert_code% 665), rfl,
          Rules.rule_mov 665⟩,
     ⟨(cert_code% 666), rfl,
         Rules.rule_mov 666⟩,
     ⟨(cert_code% 667), rfl,
         Rules.rule_mov 667⟩,
     ⟨(cert_code% 668), rfl,
         Rules.rule_mov 668⟩,
     ⟨(cert_code% 669), rfl,
         Rules.rule_mov 669⟩,
     ⟨(cert_code% 670), rfl,
         Rules.rule_mov 670⟩,
     ⟨(cert_code% 671), rfl,
         Rules.rule_mov 671⟩,
     ⟨(cert_code% 672), rfl,
         Rules.rule_mov 672⟩,
     ⟨(cert_code% 673), rfl,
         Rules.rule_mov 673⟩,
     ⟨(cert_code% 674), rfl,
         Rules.rule_mov 674⟩,
     ⟨(cert_code% 675), rfl,
         Rules.rule_mov 675⟩,
     ⟨(cert_code% 676), rfl,
         Rules.rule_mov 676⟩,
     ⟨(cert_code% 677), rfl,
         Rules.rule_mov 677⟩,
     ⟨(cert_code% 678), rfl,
         Rules.rule_mov 678⟩,
     ⟨(cert_code% 679), rfl,
         Rules.rule_mov 679⟩,
     ⟨(cert_code% 680), rfl,
         Rules.rule_mov 680⟩,
     trivial⟩
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)

theorem r633_piece3 (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD PTX.Kernels.FlashKdaFwd.kernel PTX.Kernels.FlashKdaFwd.Assumptions.all L g 16 681
        (r633_facts3 V) 697
      (r633_facts4 V) (scalarCondition (scalarLookup (r633_facts3 V)) r633_items3) :=
  scalarRun (steps := r633_items3)
    ⟨⟨(cert_code% 681), rfl,
          Rules.rule_mov 681⟩,
     ⟨(cert_code% 682), rfl,
         Rules.rule_mov 682⟩,
     ⟨(cert_code% 683), rfl,
         Rules.rule_mov 683⟩,
     ⟨(cert_code% 684), rfl,
         Rules.rule_mov 684⟩,
     ⟨(cert_code% 685), rfl,
         Rules.rule_mov 685⟩,
     ⟨(cert_code% 686), rfl,
         Rules.rule_mov 686⟩,
     ⟨(cert_code% 687), rfl,
         Rules.rule_mov 687⟩,
     ⟨(cert_code% 688), rfl,
         Rules.rule_mov 688⟩,
     ⟨(cert_code% 689), rfl,
         Rules.rule_mov 689⟩,
     ⟨(cert_code% 690), rfl,
         Rules.rule_mov 690⟩,
     ⟨(cert_code% 691), rfl,
         Rules.rule_mov 691⟩,
     ⟨(cert_code% 692), rfl,
         Rules.rule_mov 692⟩,
     ⟨(cert_code% 693), rfl,
         Rules.rule_mov 693⟩,
     ⟨(cert_code% 694), rfl,
         Rules.rule_mov 694⟩,
     ⟨(cert_code% 695), rfl,
         Rules.rule_mov 695⟩,
     ⟨(cert_code% 696), rfl,
         Rules.rule_mov 696⟩,
     trivial⟩
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)

theorem r633_piece4 (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD PTX.Kernels.FlashKdaFwd.kernel PTX.Kernels.FlashKdaFwd.Assumptions.all L g 16 697
        (r633_facts4 V) 713
      (r633_facts5 V) (scalarCondition (scalarLookup (r633_facts4 V)) r633_items4) :=
  scalarRun (steps := r633_items4)
    ⟨⟨(cert_code% 697), rfl,
          Rules.rule_mov 697⟩,
     ⟨(cert_code% 698), rfl,
         Rules.rule_mov 698⟩,
     ⟨(cert_code% 699), rfl,
         Rules.rule_mov 699⟩,
     ⟨(cert_code% 700), rfl,
         Rules.rule_mov 700⟩,
     ⟨(cert_code% 701), rfl,
         Rules.rule_mov 701⟩,
     ⟨(cert_code% 702), rfl,
         Rules.rule_mov 702⟩,
     ⟨(cert_code% 703), rfl,
         Rules.rule_mov 703⟩,
     ⟨(cert_code% 704), rfl,
         Rules.rule_mov 704⟩,
     ⟨(cert_code% 705), rfl,
         Rules.rule_mov 705⟩,
     ⟨(cert_code% 706), rfl,
         Rules.rule_mov 706⟩,
     ⟨(cert_code% 707), rfl,
         Rules.rule_mov 707⟩,
     ⟨(cert_code% 708), rfl,
         Rules.rule_mov 708⟩,
     ⟨(cert_code% 709), rfl,
         Rules.rule_mov 709⟩,
     ⟨(cert_code% 710), rfl,
         Rules.rule_mov 710⟩,
     ⟨(cert_code% 711), rfl,
         Rules.rule_mov 711⟩,
     ⟨(cert_code% 712), rfl,
         Rules.rule_mov 712⟩,
     trivial⟩
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)

theorem r633_piece5 (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD PTX.Kernels.FlashKdaFwd.kernel PTX.Kernels.FlashKdaFwd.Assumptions.all L g 16 713
        (r633_facts5 V) 729
      (r633_facts6 V) (scalarCondition (scalarLookup (r633_facts5 V)) r633_items5) :=
  scalarRun (steps := r633_items5)
    ⟨⟨(cert_code% 713), rfl,
          Rules.rule_mov 713⟩,
     ⟨(cert_code% 714), rfl,
         Rules.rule_mov 714⟩,
     ⟨(cert_code% 715), rfl,
         Rules.rule_mov 715⟩,
     ⟨(cert_code% 716), rfl,
         Rules.rule_mov 716⟩,
     ⟨(cert_code% 717), rfl,
         Rules.rule_mov 717⟩,
     ⟨(cert_code% 718), rfl,
         Rules.rule_mov 718⟩,
     ⟨(cert_code% 719), rfl,
         Rules.rule_mov 719⟩,
     ⟨(cert_code% 720), rfl,
         Rules.rule_mov 720⟩,
     ⟨(cert_code% 721), rfl,
         Rules.rule_mov 721⟩,
     ⟨(cert_code% 722), rfl,
         Rules.rule_mov 722⟩,
     ⟨(cert_code% 723), rfl,
         Rules.rule_mov 723⟩,
     ⟨(cert_code% 724), rfl,
         Rules.rule_mov 724⟩,
     ⟨(cert_code% 725), rfl,
         Rules.rule_mov 725⟩,
     ⟨(cert_code% 726), rfl,
         Rules.rule_mov 726⟩,
     ⟨(cert_code% 727), rfl,
         Rules.rule_mov 727⟩,
     ⟨(cert_code% 728), rfl,
         Rules.rule_mov 728⟩,
     trivial⟩
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)

theorem r633_piece6 (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD PTX.Kernels.FlashKdaFwd.kernel PTX.Kernels.FlashKdaFwd.Assumptions.all L g 16 729
        (r633_facts6 V) 745
      (r633_facts7 V) (scalarCondition (scalarLookup (r633_facts6 V)) r633_items6) :=
  scalarRun (steps := r633_items6)
    ⟨⟨(cert_code% 729), rfl,
          Rules.rule_mov 729⟩,
     ⟨(cert_code% 730), rfl,
         Rules.rule_mov 730⟩,
     ⟨(cert_code% 731), rfl,
         Rules.rule_mov 731⟩,
     ⟨(cert_code% 732), rfl,
         Rules.rule_mov 732⟩,
     ⟨(cert_code% 733), rfl,
         Rules.rule_mov 733⟩,
     ⟨(cert_code% 734), rfl,
         Rules.rule_mov 734⟩,
     ⟨(cert_code% 735), rfl,
         Rules.rule_mov 735⟩,
     ⟨(cert_code% 736), rfl,
         Rules.rule_mov 736⟩,
     ⟨(cert_code% 737), rfl,
         Rules.rule_mov 737⟩,
     ⟨(cert_code% 738), rfl,
         Rules.rule_mov 738⟩,
     ⟨(cert_code% 739), rfl,
         Rules.rule_mov 739⟩,
     ⟨(cert_code% 740), rfl,
         Rules.rule_mov 740⟩,
     ⟨(cert_code% 741), rfl,
         Rules.rule_mov 741⟩,
     ⟨(cert_code% 742), rfl,
         Rules.rule_mov 742⟩,
     ⟨(cert_code% 743), rfl,
         Rules.rule_mov 743⟩,
     ⟨(cert_code% 744), rfl,
         Rules.rule_mov 744⟩,
     trivial⟩
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)

theorem r633_piece7 (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD PTX.Kernels.FlashKdaFwd.kernel PTX.Kernels.FlashKdaFwd.Assumptions.all L g 15 745
        (r633_facts7 V) 760
      (r633_facts8 V) (scalarCondition (scalarLookup (r633_facts7 V)) r633_items7) :=
  scalarRun (steps := r633_items7)
    ⟨⟨(cert_code% 745), rfl,
          Rules.rule_mov 745⟩,
     ⟨(cert_code% 746), rfl,
         Rules.rule_mov 746⟩,
     ⟨(cert_code% 747), rfl,
         Rules.rule_mov 747⟩,
     ⟨(cert_code% 748), rfl,
         Rules.rule_mov 748⟩,
     ⟨(cert_code% 749), rfl,
         Rules.rule_mov 749⟩,
     ⟨(cert_code% 750), rfl,
         Rules.rule_mov 750⟩,
     ⟨(cert_code% 751), rfl,
         Rules.rule_mov 751⟩,
     ⟨(cert_code% 752), rfl,
         Rules.rule_mov 752⟩,
     ⟨(cert_code% 753), rfl,
         Rules.rule_mov 753⟩,
     ⟨(cert_code% 754), rfl,
         Rules.rule_mov 754⟩,
     ⟨(cert_code% 755), rfl,
         Rules.rule_mov 755⟩,
     ⟨(cert_code% 756), rfl,
         Rules.rule_mov 756⟩,
     ⟨(cert_code% 757), rfl,
         Rules.rule_mov 757⟩,
     ⟨(cert_code% 758), rfl,
         Rules.rule_mov 758⟩,
     ⟨(cert_code% 759), rfl,
         Rules.rule_mov 759⟩,
     trivial⟩
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)

theorem r633_run (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD PTX.Kernels.FlashKdaFwd.kernel PTX.Kernels.FlashKdaFwd.Assumptions.all L g 127 633
        (r633_facts0 V) 760
      (r633_facts8 V) (r633_cond V) :=
  (((((((r633_piece0 L g V).comp (r633_piece1 L g V)).comp (r633_piece2 L g V)).comp
            (r633_piece3 L g V)).comp (r633_piece4 L g V)).comp (r633_piece5 L g V)).comp
      (r633_piece6 L g V)).comp (r633_piece7 L g V)

theorem r761_piece0 (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD PTX.Kernels.FlashKdaFwd.kernel PTX.Kernels.FlashKdaFwd.Assumptions.all L g 4 761
        (r761_facts0 V) 765
      (r761_facts1 V) (scalarCondition (scalarLookup (r761_facts0 V)) r761_items0) :=
  scalarRun (steps := r761_items0)
    ⟨⟨(cert_code% 761), rfl,
          (fun t ht => ScalarStep.fn_rule (Rules.rule_add64K 761 t ht))⟩,
     ⟨(cert_code% 762), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_swShrK 762 t ht))⟩,
     ⟨(cert_code% 763), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_and64 763 t ht))⟩,
     ⟨(cert_code% 764), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_swXor 764 t ht))⟩,
     trivial⟩
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)

theorem r761_run (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD PTX.Kernels.FlashKdaFwd.kernel PTX.Kernels.FlashKdaFwd.Assumptions.all L g 4 761
        (r761_facts0 V) 765
      (r761_facts1 V) (r761_cond V) :=
  r761_piece0 L g V

theorem r3127_piece0 (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD PTX.Kernels.FlashKdaFwd.kernel PTX.Kernels.FlashKdaFwd.Assumptions.all L g 5 3127
        (r3127_facts0 V) 3132
      (r3127_facts1 V) (scalarCondition (scalarLookup (r3127_facts0 V)) r3127_items0) :=
  scalarRun (steps := r3127_items0)
    ⟨⟨(cert_code% 3127), rfl,
          (fun t ht => ScalarStep.fn_rule (Rules.rule_add64 3127 t ht))⟩,
     ⟨(cert_code% 3128), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_add64K 3128 t ht))⟩,
     ⟨(cert_code% 3129), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_swShrK 3129 t ht))⟩,
     ⟨(cert_code% 3130), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_and64 3130 t ht))⟩,
     ⟨(cert_code% 3131), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_swXor 3131 t ht))⟩,
     trivial⟩
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)

theorem r3127_run (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD PTX.Kernels.FlashKdaFwd.kernel PTX.Kernels.FlashKdaFwd.Assumptions.all L g 5 3127
        (r3127_facts0 V) 3132
      (r3127_facts1 V) (r3127_cond V) :=
  r3127_piece0 L g V

end

end PTX.Kernels.FlashKdaFwd.Proof.Thread.Run

end
end
