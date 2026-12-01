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
public import Kernels.FlashKdaFwd.Proof.Ref.ComputeTailRuns
import Kernels.FlashKdaFwd.Proof.Cert.Paths5

/-! # ComputeTail scalar run correctness -/

section

public section

namespace PTX.Kernels.FlashKdaFwd.Proof.Thread.Run
open PTX PTX.Flow PTX.Proof PTX.Assumption

noncomputable section

theorem r2573_piece0 (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD PTX.Kernels.FlashKdaFwd.kernel PTX.Kernels.FlashKdaFwd.Assumptions.all L g 16 2573
        (r2573_facts0 V) 2589
      (r2573_facts1 V) (scalarCondition (scalarLookup (r2573_facts0 V)) r2573_items0) :=
  scalarRun (steps := r2573_items0)
    ⟨⟨(cert_code% 2573), rfl,
          (fun t ht => ScalarStep.fn_rule (Rules.rule_fma 2573 t ht))⟩,
     ⟨(cert_code% 2574), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_narrow 2574 t ht))⟩,
     ⟨(cert_code% 2575), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_fma 2575 t ht))⟩,
     ⟨(cert_code% 2576), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_narrow 2576 t ht))⟩,
     ⟨(cert_code% 2577), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_pack32 2577 t ht))⟩,
     ⟨(cert_code% 2578), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_fma 2578 t ht))⟩,
     ⟨(cert_code% 2579), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_narrow 2579 t ht))⟩,
     ⟨(cert_code% 2580), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_fma 2580 t ht))⟩,
     ⟨(cert_code% 2581), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_narrow 2581 t ht))⟩,
     ⟨(cert_code% 2582), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_pack32 2582 t ht))⟩,
     ⟨(cert_code% 2583), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_fma 2583 t ht))⟩,
     ⟨(cert_code% 2584), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_narrow 2584 t ht))⟩,
     ⟨(cert_code% 2585), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_fma 2585 t ht))⟩,
     ⟨(cert_code% 2586), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_narrow 2586 t ht))⟩,
     ⟨(cert_code% 2587), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_pack32 2587 t ht))⟩,
     ⟨(cert_code% 2588), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_fma 2588 t ht))⟩,
     trivial⟩
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)

theorem r2573_piece1 (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD PTX.Kernels.FlashKdaFwd.kernel PTX.Kernels.FlashKdaFwd.Assumptions.all L g 4 2589
        (r2573_facts1 V) 2593
      (r2573_facts2 V) (scalarCondition (scalarLookup (r2573_facts1 V)) r2573_items1) :=
  scalarRun (steps := r2573_items1)
    ⟨⟨(cert_code% 2589), rfl,
          (fun t ht => ScalarStep.fn_rule (Rules.rule_narrow 2589 t ht))⟩,
     ⟨(cert_code% 2590), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_fma 2590 t ht))⟩,
     ⟨(cert_code% 2591), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_narrow 2591 t ht))⟩,
     ⟨(cert_code% 2592), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_pack32 2592 t ht))⟩,
     trivial⟩
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)

theorem r2573_run (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD PTX.Kernels.FlashKdaFwd.kernel PTX.Kernels.FlashKdaFwd.Assumptions.all L g 20 2573
        (r2573_facts0 V) 2593
      (r2573_facts2 V) (r2573_cond V) :=
  (r2573_piece0 L g V).comp (r2573_piece1 L g V)

theorem r2594_piece0 (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD PTX.Kernels.FlashKdaFwd.kernel PTX.Kernels.FlashKdaFwd.Assumptions.all L g 16 2594
        (r2594_facts0 V) 2610
      (r2594_facts1 V) (scalarCondition (scalarLookup (r2594_facts0 V)) r2594_items0) :=
  scalarRun (steps := r2594_items0)
    ⟨⟨(cert_code% 2594), rfl,
          (fun t ht => ScalarStep.fn_rule (Rules.rule_fma 2594 t ht))⟩,
     ⟨(cert_code% 2595), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_narrow 2595 t ht))⟩,
     ⟨(cert_code% 2596), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_fma 2596 t ht))⟩,
     ⟨(cert_code% 2597), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_narrow 2597 t ht))⟩,
     ⟨(cert_code% 2598), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_pack32 2598 t ht))⟩,
     ⟨(cert_code% 2599), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_fma 2599 t ht))⟩,
     ⟨(cert_code% 2600), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_narrow 2600 t ht))⟩,
     ⟨(cert_code% 2601), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_fma 2601 t ht))⟩,
     ⟨(cert_code% 2602), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_narrow 2602 t ht))⟩,
     ⟨(cert_code% 2603), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_pack32 2603 t ht))⟩,
     ⟨(cert_code% 2604), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_fma 2604 t ht))⟩,
     ⟨(cert_code% 2605), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_narrow 2605 t ht))⟩,
     ⟨(cert_code% 2606), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_fma 2606 t ht))⟩,
     ⟨(cert_code% 2607), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_narrow 2607 t ht))⟩,
     ⟨(cert_code% 2608), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_pack32 2608 t ht))⟩,
     ⟨(cert_code% 2609), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_fma 2609 t ht))⟩,
     trivial⟩
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)

theorem r2594_piece1 (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD PTX.Kernels.FlashKdaFwd.kernel PTX.Kernels.FlashKdaFwd.Assumptions.all L g 4 2610
        (r2594_facts1 V) 2614
      (r2594_facts2 V) (scalarCondition (scalarLookup (r2594_facts1 V)) r2594_items1) :=
  scalarRun (steps := r2594_items1)
    ⟨⟨(cert_code% 2610), rfl,
          (fun t ht => ScalarStep.fn_rule (Rules.rule_narrow 2610 t ht))⟩,
     ⟨(cert_code% 2611), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_fma 2611 t ht))⟩,
     ⟨(cert_code% 2612), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_narrow 2612 t ht))⟩,
     ⟨(cert_code% 2613), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_pack32 2613 t ht))⟩,
     trivial⟩
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)

theorem r2594_run (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD PTX.Kernels.FlashKdaFwd.kernel PTX.Kernels.FlashKdaFwd.Assumptions.all L g 20 2594
        (r2594_facts0 V) 2614
      (r2594_facts2 V) (r2594_cond V) :=
  (r2594_piece0 L g V).comp (r2594_piece1 L g V)

theorem r2623_piece0 (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD PTX.Kernels.FlashKdaFwd.kernel PTX.Kernels.FlashKdaFwd.Assumptions.all L g 16 2623
        (r2623_facts0 V) 2639
      (r2623_facts1 V) (scalarCondition (scalarLookup (r2623_facts0 V)) r2623_items0) :=
  scalarRun (steps := r2623_items0)
    ⟨⟨(cert_code% 2623), rfl,
          (fun t ht => ScalarStep.fn_rule (Rules.rule_fma 2623 t ht))⟩,
     ⟨(cert_code% 2624), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_narrow 2624 t ht))⟩,
     ⟨(cert_code% 2625), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_fma 2625 t ht))⟩,
     ⟨(cert_code% 2626), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_narrow 2626 t ht))⟩,
     ⟨(cert_code% 2627), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_pack32 2627 t ht))⟩,
     ⟨(cert_code% 2628), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_fma 2628 t ht))⟩,
     ⟨(cert_code% 2629), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_narrow 2629 t ht))⟩,
     ⟨(cert_code% 2630), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_fma 2630 t ht))⟩,
     ⟨(cert_code% 2631), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_narrow 2631 t ht))⟩,
     ⟨(cert_code% 2632), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_pack32 2632 t ht))⟩,
     ⟨(cert_code% 2633), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_fma 2633 t ht))⟩,
     ⟨(cert_code% 2634), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_narrow 2634 t ht))⟩,
     ⟨(cert_code% 2635), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_fma 2635 t ht))⟩,
     ⟨(cert_code% 2636), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_narrow 2636 t ht))⟩,
     ⟨(cert_code% 2637), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_pack32 2637 t ht))⟩,
     ⟨(cert_code% 2638), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_fma 2638 t ht))⟩,
     trivial⟩
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)

theorem r2623_piece1 (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD PTX.Kernels.FlashKdaFwd.kernel PTX.Kernels.FlashKdaFwd.Assumptions.all L g 4 2639
        (r2623_facts1 V) 2643
      (r2623_facts2 V) (scalarCondition (scalarLookup (r2623_facts1 V)) r2623_items1) :=
  scalarRun (steps := r2623_items1)
    ⟨⟨(cert_code% 2639), rfl,
          (fun t ht => ScalarStep.fn_rule (Rules.rule_narrow 2639 t ht))⟩,
     ⟨(cert_code% 2640), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_fma 2640 t ht))⟩,
     ⟨(cert_code% 2641), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_narrow 2641 t ht))⟩,
     ⟨(cert_code% 2642), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_pack32 2642 t ht))⟩,
     trivial⟩
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)

theorem r2623_run (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD PTX.Kernels.FlashKdaFwd.kernel PTX.Kernels.FlashKdaFwd.Assumptions.all L g 20 2623
        (r2623_facts0 V) 2643
      (r2623_facts2 V) (r2623_cond V) :=
  (r2623_piece0 L g V).comp (r2623_piece1 L g V)

theorem r2644_piece0 (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD PTX.Kernels.FlashKdaFwd.kernel PTX.Kernels.FlashKdaFwd.Assumptions.all L g 16 2644
        (r2644_facts0 V) 2660
      (r2644_facts1 V) (scalarCondition (scalarLookup (r2644_facts0 V)) r2644_items0) :=
  scalarRun (steps := r2644_items0)
    ⟨⟨(cert_code% 2644), rfl,
          (fun t ht => ScalarStep.fn_rule (Rules.rule_fma 2644 t ht))⟩,
     ⟨(cert_code% 2645), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_narrow 2645 t ht))⟩,
     ⟨(cert_code% 2646), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_fma 2646 t ht))⟩,
     ⟨(cert_code% 2647), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_narrow 2647 t ht))⟩,
     ⟨(cert_code% 2648), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_pack32 2648 t ht))⟩,
     ⟨(cert_code% 2649), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_fma 2649 t ht))⟩,
     ⟨(cert_code% 2650), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_narrow 2650 t ht))⟩,
     ⟨(cert_code% 2651), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_fma 2651 t ht))⟩,
     ⟨(cert_code% 2652), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_narrow 2652 t ht))⟩,
     ⟨(cert_code% 2653), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_pack32 2653 t ht))⟩,
     ⟨(cert_code% 2654), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_fma 2654 t ht))⟩,
     ⟨(cert_code% 2655), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_narrow 2655 t ht))⟩,
     ⟨(cert_code% 2656), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_fma 2656 t ht))⟩,
     ⟨(cert_code% 2657), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_narrow 2657 t ht))⟩,
     ⟨(cert_code% 2658), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_pack32 2658 t ht))⟩,
     ⟨(cert_code% 2659), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_fma 2659 t ht))⟩,
     trivial⟩
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)

theorem r2644_piece1 (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD PTX.Kernels.FlashKdaFwd.kernel PTX.Kernels.FlashKdaFwd.Assumptions.all L g 4 2660
        (r2644_facts1 V) 2664
      (r2644_facts2 V) (scalarCondition (scalarLookup (r2644_facts1 V)) r2644_items1) :=
  scalarRun (steps := r2644_items1)
    ⟨⟨(cert_code% 2660), rfl,
          (fun t ht => ScalarStep.fn_rule (Rules.rule_narrow 2660 t ht))⟩,
     ⟨(cert_code% 2661), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_fma 2661 t ht))⟩,
     ⟨(cert_code% 2662), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_narrow 2662 t ht))⟩,
     ⟨(cert_code% 2663), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_pack32 2663 t ht))⟩,
     trivial⟩
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)

theorem r2644_run (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD PTX.Kernels.FlashKdaFwd.kernel PTX.Kernels.FlashKdaFwd.Assumptions.all L g 20 2644
        (r2644_facts0 V) 2664
      (r2644_facts2 V) (r2644_cond V) :=
  (r2644_piece0 L g V).comp (r2644_piece1 L g V)

theorem r2673_piece0 (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD PTX.Kernels.FlashKdaFwd.kernel PTX.Kernels.FlashKdaFwd.Assumptions.all L g 16 2673
        (r2673_facts0 V) 2689
      (r2673_facts1 V) (scalarCondition (scalarLookup (r2673_facts0 V)) r2673_items0) :=
  scalarRun (steps := r2673_items0)
    ⟨⟨(cert_code% 2673), rfl,
          (fun t ht => ScalarStep.fn_rule (Rules.rule_fma 2673 t ht))⟩,
     ⟨(cert_code% 2674), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_narrow 2674 t ht))⟩,
     ⟨(cert_code% 2675), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_fma 2675 t ht))⟩,
     ⟨(cert_code% 2676), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_narrow 2676 t ht))⟩,
     ⟨(cert_code% 2677), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_pack32 2677 t ht))⟩,
     ⟨(cert_code% 2678), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_fma 2678 t ht))⟩,
     ⟨(cert_code% 2679), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_narrow 2679 t ht))⟩,
     ⟨(cert_code% 2680), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_fma 2680 t ht))⟩,
     ⟨(cert_code% 2681), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_narrow 2681 t ht))⟩,
     ⟨(cert_code% 2682), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_pack32 2682 t ht))⟩,
     ⟨(cert_code% 2683), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_fma 2683 t ht))⟩,
     ⟨(cert_code% 2684), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_narrow 2684 t ht))⟩,
     ⟨(cert_code% 2685), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_fma 2685 t ht))⟩,
     ⟨(cert_code% 2686), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_narrow 2686 t ht))⟩,
     ⟨(cert_code% 2687), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_pack32 2687 t ht))⟩,
     ⟨(cert_code% 2688), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_fma 2688 t ht))⟩,
     trivial⟩
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)

theorem r2673_piece1 (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD PTX.Kernels.FlashKdaFwd.kernel PTX.Kernels.FlashKdaFwd.Assumptions.all L g 4 2689
        (r2673_facts1 V) 2693
      (r2673_facts2 V) (scalarCondition (scalarLookup (r2673_facts1 V)) r2673_items1) :=
  scalarRun (steps := r2673_items1)
    ⟨⟨(cert_code% 2689), rfl,
          (fun t ht => ScalarStep.fn_rule (Rules.rule_narrow 2689 t ht))⟩,
     ⟨(cert_code% 2690), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_fma 2690 t ht))⟩,
     ⟨(cert_code% 2691), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_narrow 2691 t ht))⟩,
     ⟨(cert_code% 2692), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_pack32 2692 t ht))⟩,
     trivial⟩
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)

theorem r2673_run (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD PTX.Kernels.FlashKdaFwd.kernel PTX.Kernels.FlashKdaFwd.Assumptions.all L g 20 2673
        (r2673_facts0 V) 2693
      (r2673_facts2 V) (r2673_cond V) :=
  (r2673_piece0 L g V).comp (r2673_piece1 L g V)

theorem r2694_piece0 (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD PTX.Kernels.FlashKdaFwd.kernel PTX.Kernels.FlashKdaFwd.Assumptions.all L g 16 2694
        (r2694_facts0 V) 2710
      (r2694_facts1 V) (scalarCondition (scalarLookup (r2694_facts0 V)) r2694_items0) :=
  scalarRun (steps := r2694_items0)
    ⟨⟨(cert_code% 2694), rfl,
          (fun t ht => ScalarStep.fn_rule (Rules.rule_fma 2694 t ht))⟩,
     ⟨(cert_code% 2695), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_narrow 2695 t ht))⟩,
     ⟨(cert_code% 2696), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_fma 2696 t ht))⟩,
     ⟨(cert_code% 2697), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_narrow 2697 t ht))⟩,
     ⟨(cert_code% 2698), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_pack32 2698 t ht))⟩,
     ⟨(cert_code% 2699), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_fma 2699 t ht))⟩,
     ⟨(cert_code% 2700), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_narrow 2700 t ht))⟩,
     ⟨(cert_code% 2701), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_fma 2701 t ht))⟩,
     ⟨(cert_code% 2702), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_narrow 2702 t ht))⟩,
     ⟨(cert_code% 2703), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_pack32 2703 t ht))⟩,
     ⟨(cert_code% 2704), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_fma 2704 t ht))⟩,
     ⟨(cert_code% 2705), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_narrow 2705 t ht))⟩,
     ⟨(cert_code% 2706), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_fma 2706 t ht))⟩,
     ⟨(cert_code% 2707), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_narrow 2707 t ht))⟩,
     ⟨(cert_code% 2708), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_pack32 2708 t ht))⟩,
     ⟨(cert_code% 2709), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_fma 2709 t ht))⟩,
     trivial⟩
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)

theorem r2694_piece1 (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD PTX.Kernels.FlashKdaFwd.kernel PTX.Kernels.FlashKdaFwd.Assumptions.all L g 4 2710
        (r2694_facts1 V) 2714
      (r2694_facts2 V) (scalarCondition (scalarLookup (r2694_facts1 V)) r2694_items1) :=
  scalarRun (steps := r2694_items1)
    ⟨⟨(cert_code% 2710), rfl,
          (fun t ht => ScalarStep.fn_rule (Rules.rule_narrow 2710 t ht))⟩,
     ⟨(cert_code% 2711), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_fma 2711 t ht))⟩,
     ⟨(cert_code% 2712), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_narrow 2712 t ht))⟩,
     ⟨(cert_code% 2713), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_pack32 2713 t ht))⟩,
     trivial⟩
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)

theorem r2694_run (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD PTX.Kernels.FlashKdaFwd.kernel PTX.Kernels.FlashKdaFwd.Assumptions.all L g 20 2694
        (r2694_facts0 V) 2714
      (r2694_facts2 V) (r2694_cond V) :=
  (r2694_piece0 L g V).comp (r2694_piece1 L g V)

end

end PTX.Kernels.FlashKdaFwd.Proof.Thread.Run

end
end

section

public section

namespace PTX.Kernels.FlashKdaFwd.Proof.Thread.Run
open PTX PTX.Flow PTX.Proof PTX.Assumption

noncomputable section

theorem r2723_piece0 (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD PTX.Kernels.FlashKdaFwd.kernel PTX.Kernels.FlashKdaFwd.Assumptions.all L g 16 2723
        (r2723_facts0 V) 2739
      (r2723_facts1 V) (scalarCondition (scalarLookup (r2723_facts0 V)) r2723_items0) :=
  scalarRun (steps := r2723_items0)
    ⟨⟨(cert_code% 2723), rfl,
          (fun t ht => ScalarStep.fn_rule (Rules.rule_fma 2723 t ht))⟩,
     ⟨(cert_code% 2724), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_narrow 2724 t ht))⟩,
     ⟨(cert_code% 2725), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_fma 2725 t ht))⟩,
     ⟨(cert_code% 2726), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_narrow 2726 t ht))⟩,
     ⟨(cert_code% 2727), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_pack32 2727 t ht))⟩,
     ⟨(cert_code% 2728), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_fma 2728 t ht))⟩,
     ⟨(cert_code% 2729), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_narrow 2729 t ht))⟩,
     ⟨(cert_code% 2730), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_fma 2730 t ht))⟩,
     ⟨(cert_code% 2731), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_narrow 2731 t ht))⟩,
     ⟨(cert_code% 2732), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_pack32 2732 t ht))⟩,
     ⟨(cert_code% 2733), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_fma 2733 t ht))⟩,
     ⟨(cert_code% 2734), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_narrow 2734 t ht))⟩,
     ⟨(cert_code% 2735), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_fma 2735 t ht))⟩,
     ⟨(cert_code% 2736), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_narrow 2736 t ht))⟩,
     ⟨(cert_code% 2737), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_pack32 2737 t ht))⟩,
     ⟨(cert_code% 2738), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_fma 2738 t ht))⟩,
     trivial⟩
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)

theorem r2723_piece1 (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD PTX.Kernels.FlashKdaFwd.kernel PTX.Kernels.FlashKdaFwd.Assumptions.all L g 4 2739
        (r2723_facts1 V) 2743
      (r2723_facts2 V) (scalarCondition (scalarLookup (r2723_facts1 V)) r2723_items1) :=
  scalarRun (steps := r2723_items1)
    ⟨⟨(cert_code% 2739), rfl,
          (fun t ht => ScalarStep.fn_rule (Rules.rule_narrow 2739 t ht))⟩,
     ⟨(cert_code% 2740), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_fma 2740 t ht))⟩,
     ⟨(cert_code% 2741), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_narrow 2741 t ht))⟩,
     ⟨(cert_code% 2742), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_pack32 2742 t ht))⟩,
     trivial⟩
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)

theorem r2723_run (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD PTX.Kernels.FlashKdaFwd.kernel PTX.Kernels.FlashKdaFwd.Assumptions.all L g 20 2723
        (r2723_facts0 V) 2743
      (r2723_facts2 V) (r2723_cond V) :=
  (r2723_piece0 L g V).comp (r2723_piece1 L g V)

theorem r2744_piece0 (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD PTX.Kernels.FlashKdaFwd.kernel PTX.Kernels.FlashKdaFwd.Assumptions.all L g 16 2744
        (r2744_facts0 V) 2760
      (r2744_facts1 V) (scalarCondition (scalarLookup (r2744_facts0 V)) r2744_items0) :=
  scalarRun (steps := r2744_items0)
    ⟨⟨(cert_code% 2744), rfl,
          (fun t ht => ScalarStep.fn_rule (Rules.rule_fma 2744 t ht))⟩,
     ⟨(cert_code% 2745), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_narrow 2745 t ht))⟩,
     ⟨(cert_code% 2746), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_fma 2746 t ht))⟩,
     ⟨(cert_code% 2747), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_narrow 2747 t ht))⟩,
     ⟨(cert_code% 2748), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_pack32 2748 t ht))⟩,
     ⟨(cert_code% 2749), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_fma 2749 t ht))⟩,
     ⟨(cert_code% 2750), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_narrow 2750 t ht))⟩,
     ⟨(cert_code% 2751), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_fma 2751 t ht))⟩,
     ⟨(cert_code% 2752), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_narrow 2752 t ht))⟩,
     ⟨(cert_code% 2753), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_pack32 2753 t ht))⟩,
     ⟨(cert_code% 2754), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_fma 2754 t ht))⟩,
     ⟨(cert_code% 2755), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_narrow 2755 t ht))⟩,
     ⟨(cert_code% 2756), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_fma 2756 t ht))⟩,
     ⟨(cert_code% 2757), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_narrow 2757 t ht))⟩,
     ⟨(cert_code% 2758), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_pack32 2758 t ht))⟩,
     ⟨(cert_code% 2759), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_fma 2759 t ht))⟩,
     trivial⟩
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)

theorem r2744_piece1 (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD PTX.Kernels.FlashKdaFwd.kernel PTX.Kernels.FlashKdaFwd.Assumptions.all L g 4 2760
        (r2744_facts1 V) 2764
      (r2744_facts2 V) (scalarCondition (scalarLookup (r2744_facts1 V)) r2744_items1) :=
  scalarRun (steps := r2744_items1)
    ⟨⟨(cert_code% 2760), rfl,
          (fun t ht => ScalarStep.fn_rule (Rules.rule_narrow 2760 t ht))⟩,
     ⟨(cert_code% 2761), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_fma 2761 t ht))⟩,
     ⟨(cert_code% 2762), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_narrow 2762 t ht))⟩,
     ⟨(cert_code% 2763), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_pack32 2763 t ht))⟩,
     trivial⟩
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)

theorem r2744_run (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD PTX.Kernels.FlashKdaFwd.kernel PTX.Kernels.FlashKdaFwd.Assumptions.all L g 20 2744
        (r2744_facts0 V) 2764
      (r2744_facts2 V) (r2744_cond V) :=
  (r2744_piece0 L g V).comp (r2744_piece1 L g V)

theorem r2773_piece0 (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD PTX.Kernels.FlashKdaFwd.kernel PTX.Kernels.FlashKdaFwd.Assumptions.all L g 16 2773
        (r2773_facts0 V) 2789
      (r2773_facts1 V) (scalarCondition (scalarLookup (r2773_facts0 V)) r2773_items0) :=
  scalarRun (steps := r2773_items0)
    ⟨⟨(cert_code% 2773), rfl,
          (fun t ht => ScalarStep.fn_rule (Rules.rule_fma 2773 t ht))⟩,
     ⟨(cert_code% 2774), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_narrow 2774 t ht))⟩,
     ⟨(cert_code% 2775), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_fma 2775 t ht))⟩,
     ⟨(cert_code% 2776), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_narrow 2776 t ht))⟩,
     ⟨(cert_code% 2777), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_pack32 2777 t ht))⟩,
     ⟨(cert_code% 2778), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_fma 2778 t ht))⟩,
     ⟨(cert_code% 2779), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_narrow 2779 t ht))⟩,
     ⟨(cert_code% 2780), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_fma 2780 t ht))⟩,
     ⟨(cert_code% 2781), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_narrow 2781 t ht))⟩,
     ⟨(cert_code% 2782), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_pack32 2782 t ht))⟩,
     ⟨(cert_code% 2783), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_fma 2783 t ht))⟩,
     ⟨(cert_code% 2784), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_narrow 2784 t ht))⟩,
     ⟨(cert_code% 2785), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_fma 2785 t ht))⟩,
     ⟨(cert_code% 2786), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_narrow 2786 t ht))⟩,
     ⟨(cert_code% 2787), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_pack32 2787 t ht))⟩,
     ⟨(cert_code% 2788), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_fma 2788 t ht))⟩,
     trivial⟩
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)

theorem r2773_piece1 (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD PTX.Kernels.FlashKdaFwd.kernel PTX.Kernels.FlashKdaFwd.Assumptions.all L g 4 2789
        (r2773_facts1 V) 2793
      (r2773_facts2 V) (scalarCondition (scalarLookup (r2773_facts1 V)) r2773_items1) :=
  scalarRun (steps := r2773_items1)
    ⟨⟨(cert_code% 2789), rfl,
          (fun t ht => ScalarStep.fn_rule (Rules.rule_narrow 2789 t ht))⟩,
     ⟨(cert_code% 2790), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_fma 2790 t ht))⟩,
     ⟨(cert_code% 2791), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_narrow 2791 t ht))⟩,
     ⟨(cert_code% 2792), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_pack32 2792 t ht))⟩,
     trivial⟩
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)

theorem r2773_run (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD PTX.Kernels.FlashKdaFwd.kernel PTX.Kernels.FlashKdaFwd.Assumptions.all L g 20 2773
        (r2773_facts0 V) 2793
      (r2773_facts2 V) (r2773_cond V) :=
  (r2773_piece0 L g V).comp (r2773_piece1 L g V)

theorem r2794_piece0 (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD PTX.Kernels.FlashKdaFwd.kernel PTX.Kernels.FlashKdaFwd.Assumptions.all L g 16 2794
        (r2794_facts0 V) 2810
      (r2794_facts1 V) (scalarCondition (scalarLookup (r2794_facts0 V)) r2794_items0) :=
  scalarRun (steps := r2794_items0)
    ⟨⟨(cert_code% 2794), rfl,
          (fun t ht => ScalarStep.fn_rule (Rules.rule_fma 2794 t ht))⟩,
     ⟨(cert_code% 2795), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_narrow 2795 t ht))⟩,
     ⟨(cert_code% 2796), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_fma 2796 t ht))⟩,
     ⟨(cert_code% 2797), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_narrow 2797 t ht))⟩,
     ⟨(cert_code% 2798), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_pack32 2798 t ht))⟩,
     ⟨(cert_code% 2799), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_fma 2799 t ht))⟩,
     ⟨(cert_code% 2800), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_narrow 2800 t ht))⟩,
     ⟨(cert_code% 2801), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_fma 2801 t ht))⟩,
     ⟨(cert_code% 2802), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_narrow 2802 t ht))⟩,
     ⟨(cert_code% 2803), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_pack32 2803 t ht))⟩,
     ⟨(cert_code% 2804), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_fma 2804 t ht))⟩,
     ⟨(cert_code% 2805), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_narrow 2805 t ht))⟩,
     ⟨(cert_code% 2806), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_fma 2806 t ht))⟩,
     ⟨(cert_code% 2807), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_narrow 2807 t ht))⟩,
     ⟨(cert_code% 2808), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_pack32 2808 t ht))⟩,
     ⟨(cert_code% 2809), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_fma 2809 t ht))⟩,
     trivial⟩
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)

theorem r2794_piece1 (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD PTX.Kernels.FlashKdaFwd.kernel PTX.Kernels.FlashKdaFwd.Assumptions.all L g 4 2810
        (r2794_facts1 V) 2814
      (r2794_facts2 V) (scalarCondition (scalarLookup (r2794_facts1 V)) r2794_items1) :=
  scalarRun (steps := r2794_items1)
    ⟨⟨(cert_code% 2810), rfl,
          (fun t ht => ScalarStep.fn_rule (Rules.rule_narrow 2810 t ht))⟩,
     ⟨(cert_code% 2811), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_fma 2811 t ht))⟩,
     ⟨(cert_code% 2812), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_narrow 2812 t ht))⟩,
     ⟨(cert_code% 2813), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_pack32 2813 t ht))⟩,
     trivial⟩
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)

theorem r2794_run (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD PTX.Kernels.FlashKdaFwd.kernel PTX.Kernels.FlashKdaFwd.Assumptions.all L g 20 2794
        (r2794_facts0 V) 2814
      (r2794_facts2 V) (r2794_cond V) :=
  (r2794_piece0 L g V).comp (r2794_piece1 L g V)

theorem r2823_piece0 (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD PTX.Kernels.FlashKdaFwd.kernel PTX.Kernels.FlashKdaFwd.Assumptions.all L g 16 2823
        (r2823_facts0 V) 2839
      (r2823_facts1 V) (scalarCondition (scalarLookup (r2823_facts0 V)) r2823_items0) :=
  scalarRun (steps := r2823_items0)
    ⟨⟨(cert_code% 2823), rfl,
          (fun t ht => ScalarStep.fn_rule (Rules.rule_fma 2823 t ht))⟩,
     ⟨(cert_code% 2824), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_narrow 2824 t ht))⟩,
     ⟨(cert_code% 2825), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_fma 2825 t ht))⟩,
     ⟨(cert_code% 2826), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_narrow 2826 t ht))⟩,
     ⟨(cert_code% 2827), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_pack32 2827 t ht))⟩,
     ⟨(cert_code% 2828), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_fma 2828 t ht))⟩,
     ⟨(cert_code% 2829), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_narrow 2829 t ht))⟩,
     ⟨(cert_code% 2830), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_fma 2830 t ht))⟩,
     ⟨(cert_code% 2831), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_narrow 2831 t ht))⟩,
     ⟨(cert_code% 2832), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_pack32 2832 t ht))⟩,
     ⟨(cert_code% 2833), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_fma 2833 t ht))⟩,
     ⟨(cert_code% 2834), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_narrow 2834 t ht))⟩,
     ⟨(cert_code% 2835), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_fma 2835 t ht))⟩,
     ⟨(cert_code% 2836), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_narrow 2836 t ht))⟩,
     ⟨(cert_code% 2837), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_pack32 2837 t ht))⟩,
     ⟨(cert_code% 2838), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_fma 2838 t ht))⟩,
     trivial⟩
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)

theorem r2823_piece1 (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD PTX.Kernels.FlashKdaFwd.kernel PTX.Kernels.FlashKdaFwd.Assumptions.all L g 4 2839
        (r2823_facts1 V) 2843
      (r2823_facts2 V) (scalarCondition (scalarLookup (r2823_facts1 V)) r2823_items1) :=
  scalarRun (steps := r2823_items1)
    ⟨⟨(cert_code% 2839), rfl,
          (fun t ht => ScalarStep.fn_rule (Rules.rule_narrow 2839 t ht))⟩,
     ⟨(cert_code% 2840), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_fma 2840 t ht))⟩,
     ⟨(cert_code% 2841), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_narrow 2841 t ht))⟩,
     ⟨(cert_code% 2842), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_pack32 2842 t ht))⟩,
     trivial⟩
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)

theorem r2823_run (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD PTX.Kernels.FlashKdaFwd.kernel PTX.Kernels.FlashKdaFwd.Assumptions.all L g 20 2823
        (r2823_facts0 V) 2843
      (r2823_facts2 V) (r2823_cond V) :=
  (r2823_piece0 L g V).comp (r2823_piece1 L g V)

theorem r2844_piece0 (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD PTX.Kernels.FlashKdaFwd.kernel PTX.Kernels.FlashKdaFwd.Assumptions.all L g 16 2844
        (r2844_facts0 V) 2860
      (r2844_facts1 V) (scalarCondition (scalarLookup (r2844_facts0 V)) r2844_items0) :=
  scalarRun (steps := r2844_items0)
    ⟨⟨(cert_code% 2844), rfl,
          (fun t ht => ScalarStep.fn_rule (Rules.rule_fma 2844 t ht))⟩,
     ⟨(cert_code% 2845), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_narrow 2845 t ht))⟩,
     ⟨(cert_code% 2846), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_fma 2846 t ht))⟩,
     ⟨(cert_code% 2847), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_narrow 2847 t ht))⟩,
     ⟨(cert_code% 2848), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_pack32 2848 t ht))⟩,
     ⟨(cert_code% 2849), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_fma 2849 t ht))⟩,
     ⟨(cert_code% 2850), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_narrow 2850 t ht))⟩,
     ⟨(cert_code% 2851), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_fma 2851 t ht))⟩,
     ⟨(cert_code% 2852), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_narrow 2852 t ht))⟩,
     ⟨(cert_code% 2853), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_pack32 2853 t ht))⟩,
     ⟨(cert_code% 2854), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_fma 2854 t ht))⟩,
     ⟨(cert_code% 2855), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_narrow 2855 t ht))⟩,
     ⟨(cert_code% 2856), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_fma 2856 t ht))⟩,
     ⟨(cert_code% 2857), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_narrow 2857 t ht))⟩,
     ⟨(cert_code% 2858), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_pack32 2858 t ht))⟩,
     ⟨(cert_code% 2859), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_fma 2859 t ht))⟩,
     trivial⟩
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)

theorem r2844_piece1 (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD PTX.Kernels.FlashKdaFwd.kernel PTX.Kernels.FlashKdaFwd.Assumptions.all L g 4 2860
        (r2844_facts1 V) 2864
      (r2844_facts2 V) (scalarCondition (scalarLookup (r2844_facts1 V)) r2844_items1) :=
  scalarRun (steps := r2844_items1)
    ⟨⟨(cert_code% 2860), rfl,
          (fun t ht => ScalarStep.fn_rule (Rules.rule_narrow 2860 t ht))⟩,
     ⟨(cert_code% 2861), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_fma 2861 t ht))⟩,
     ⟨(cert_code% 2862), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_narrow 2862 t ht))⟩,
     ⟨(cert_code% 2863), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_pack32 2863 t ht))⟩,
     trivial⟩
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)

theorem r2844_run (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD PTX.Kernels.FlashKdaFwd.kernel PTX.Kernels.FlashKdaFwd.Assumptions.all L g 20 2844
        (r2844_facts0 V) 2864
      (r2844_facts2 V) (r2844_cond V) :=
  (r2844_piece0 L g V).comp (r2844_piece1 L g V)

end

end PTX.Kernels.FlashKdaFwd.Proof.Thread.Run

end
end

section

public section

namespace PTX.Kernels.FlashKdaFwd.Proof.Thread.Run
open PTX PTX.Flow PTX.Proof PTX.Assumption

noncomputable section

theorem r2869_piece0 (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD PTX.Kernels.FlashKdaFwd.kernel PTX.Kernels.FlashKdaFwd.Assumptions.all L g 16 2869
        (r2869_facts0 V) 2885
      (r2869_facts1 V) (scalarCondition (scalarLookup (r2869_facts0 V)) r2869_items0) :=
  scalarRun (steps := r2869_items0)
    ⟨⟨(PTX.V5.Cert.codeTable_at Paths5.path_mma_179_to_mma_180_ok (i := 0) rfl), rfl,
          (fun t ht => ScalarStep.fn_rule (Rules.rule_fma 2869 t ht))⟩,
     ⟨(PTX.V5.Cert.codeTable_at Paths5.path_mma_179_to_mma_180_ok (i := 1) rfl), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_narrow 2870 t ht))⟩,
     ⟨(PTX.V5.Cert.codeTable_at Paths5.path_mma_179_to_mma_180_ok (i := 2) rfl), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_fma 2871 t ht))⟩,
     ⟨(PTX.V5.Cert.codeTable_at Paths5.path_mma_179_to_mma_180_ok (i := 3) rfl), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_narrow 2872 t ht))⟩,
     ⟨(PTX.V5.Cert.codeTable_at Paths5.path_mma_179_to_mma_180_ok (i := 4) rfl), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_pack32 2873 t ht))⟩,
     ⟨(PTX.V5.Cert.codeTable_at Paths5.path_mma_179_to_mma_180_ok (i := 5) rfl), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_fma 2874 t ht))⟩,
     ⟨(PTX.V5.Cert.codeTable_at Paths5.path_mma_179_to_mma_180_ok (i := 6) rfl), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_narrow 2875 t ht))⟩,
     ⟨(PTX.V5.Cert.codeTable_at Paths5.path_mma_179_to_mma_180_ok (i := 7) rfl), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_fma 2876 t ht))⟩,
     ⟨(PTX.V5.Cert.codeTable_at Paths5.path_mma_179_to_mma_180_ok (i := 8) rfl), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_narrow 2877 t ht))⟩,
     ⟨(PTX.V5.Cert.codeTable_at Paths5.path_mma_179_to_mma_180_ok (i := 9) rfl), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_pack32 2878 t ht))⟩,
     ⟨(PTX.V5.Cert.codeTable_at Paths5.path_mma_179_to_mma_180_ok (i := 10) rfl), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_fma 2879 t ht))⟩,
     ⟨(PTX.V5.Cert.codeTable_at Paths5.path_mma_179_to_mma_180_ok (i := 11) rfl), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_narrow 2880 t ht))⟩,
     ⟨(PTX.V5.Cert.codeTable_at Paths5.path_mma_179_to_mma_180_ok (i := 12) rfl), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_fma 2881 t ht))⟩,
     ⟨(PTX.V5.Cert.codeTable_at Paths5.path_mma_179_to_mma_180_ok (i := 13) rfl), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_narrow 2882 t ht))⟩,
     ⟨(PTX.V5.Cert.codeTable_at Paths5.path_mma_179_to_mma_180_ok (i := 14) rfl), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_pack32 2883 t ht))⟩,
     ⟨(PTX.V5.Cert.codeTable_at Paths5.path_mma_179_to_mma_180_ok (i := 15) rfl), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_fma 2884 t ht))⟩,
     trivial⟩
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)

theorem r2869_piece1 (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD PTX.Kernels.FlashKdaFwd.kernel PTX.Kernels.FlashKdaFwd.Assumptions.all L g 4 2885
        (r2869_facts1 V) 2889
      (r2869_facts2 V) (scalarCondition (scalarLookup (r2869_facts1 V)) r2869_items1) :=
  scalarRun (steps := r2869_items1)
    ⟨⟨(PTX.V5.Cert.codeTable_at Paths5.path_mma_179_to_mma_180_ok (i := 16) rfl), rfl,
          (fun t ht => ScalarStep.fn_rule (Rules.rule_narrow 2885 t ht))⟩,
     ⟨(PTX.V5.Cert.codeTable_at Paths5.path_mma_179_to_mma_180_ok (i := 17) rfl), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_fma 2886 t ht))⟩,
     ⟨(PTX.V5.Cert.codeTable_at Paths5.path_mma_179_to_mma_180_ok (i := 18) rfl), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_narrow 2887 t ht))⟩,
     ⟨(PTX.V5.Cert.codeTable_at Paths5.path_mma_179_to_mma_180_ok (i := 19) rfl), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_pack32 2888 t ht))⟩,
     trivial⟩
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)

theorem r2869_run (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD PTX.Kernels.FlashKdaFwd.kernel PTX.Kernels.FlashKdaFwd.Assumptions.all L g 20 2869
        (r2869_facts0 V) 2889
      (r2869_facts2 V) (r2869_cond V) :=
  (r2869_piece0 L g V).comp (r2869_piece1 L g V)

theorem r2890_piece0 (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD PTX.Kernels.FlashKdaFwd.kernel PTX.Kernels.FlashKdaFwd.Assumptions.all L g 16 2890
        (r2890_facts0 V) 2906
      (r2890_facts1 V) (scalarCondition (scalarLookup (r2890_facts0 V)) r2890_items0) :=
  scalarRun (steps := r2890_items0)
    ⟨⟨(cert_code% 2890), rfl,
          (fun t ht => ScalarStep.fn_rule (Rules.rule_fma 2890 t ht))⟩,
     ⟨(cert_code% 2891), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_narrow 2891 t ht))⟩,
     ⟨(cert_code% 2892), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_fma 2892 t ht))⟩,
     ⟨(cert_code% 2893), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_narrow 2893 t ht))⟩,
     ⟨(cert_code% 2894), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_pack32 2894 t ht))⟩,
     ⟨(cert_code% 2895), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_fma 2895 t ht))⟩,
     ⟨(cert_code% 2896), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_narrow 2896 t ht))⟩,
     ⟨(cert_code% 2897), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_fma 2897 t ht))⟩,
     ⟨(cert_code% 2898), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_narrow 2898 t ht))⟩,
     ⟨(cert_code% 2899), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_pack32 2899 t ht))⟩,
     ⟨(cert_code% 2900), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_fma 2900 t ht))⟩,
     ⟨(cert_code% 2901), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_narrow 2901 t ht))⟩,
     ⟨(cert_code% 2902), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_fma 2902 t ht))⟩,
     ⟨(cert_code% 2903), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_narrow 2903 t ht))⟩,
     ⟨(cert_code% 2904), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_pack32 2904 t ht))⟩,
     ⟨(cert_code% 2905), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_fma 2905 t ht))⟩,
     trivial⟩
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)

theorem r2890_piece1 (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD PTX.Kernels.FlashKdaFwd.kernel PTX.Kernels.FlashKdaFwd.Assumptions.all L g 4 2906
        (r2890_facts1 V) 2910
      (r2890_facts2 V) (scalarCondition (scalarLookup (r2890_facts1 V)) r2890_items1) :=
  scalarRun (steps := r2890_items1)
    ⟨⟨(cert_code% 2906), rfl,
          (fun t ht => ScalarStep.fn_rule (Rules.rule_narrow 2906 t ht))⟩,
     ⟨(cert_code% 2907), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_fma 2907 t ht))⟩,
     ⟨(cert_code% 2908), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_narrow 2908 t ht))⟩,
     ⟨(cert_code% 2909), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_pack32 2909 t ht))⟩,
     trivial⟩
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)

theorem r2890_run (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD PTX.Kernels.FlashKdaFwd.kernel PTX.Kernels.FlashKdaFwd.Assumptions.all L g 20 2890
        (r2890_facts0 V) 2910
      (r2890_facts2 V) (r2890_cond V) :=
  (r2890_piece0 L g V).comp (r2890_piece1 L g V)

theorem r3021_piece0 (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD PTX.Kernels.FlashKdaFwd.kernel PTX.Kernels.FlashKdaFwd.Assumptions.all L g 1 3021
        (r3021_facts0 V) 3022
      (r3021_facts1 V) (∃ x, unpackE 32 (scalarLookup (r3021_facts0 V) 1129) = .ok x) :=
  Rules.unpack32_piece (lo := 106) (hi := 107) (a := 1129)
    (cert_code% 3021) rfl rfl (by kernel_rfl) (by kernel_rfl)

theorem r3021_piece1 (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD PTX.Kernels.FlashKdaFwd.kernel PTX.Kernels.FlashKdaFwd.Assumptions.all L g 1 3022
        (r3021_facts1 V) 3023
      (r3021_facts2 V) (∃ x, unpackE 32 (scalarLookup (r3021_facts1 V) 1128) = .ok x) :=
  Rules.unpack32_piece (lo := 108) (hi := 109) (a := 1128)
    (cert_code% 3022) rfl rfl (by kernel_rfl) (by kernel_rfl)

theorem r3021_piece2 (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD PTX.Kernels.FlashKdaFwd.kernel PTX.Kernels.FlashKdaFwd.Assumptions.all L g 1 3023
        (r3021_facts2 V) 3024
      (r3021_facts3 V) (∃ x, unpackE 32 (scalarLookup (r3021_facts2 V) 1127) = .ok x) :=
  Rules.unpack32_piece (lo := 110) (hi := 111) (a := 1127)
    (cert_code% 3023) rfl rfl (by kernel_rfl) (by kernel_rfl)

theorem r3021_piece3 (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD PTX.Kernels.FlashKdaFwd.kernel PTX.Kernels.FlashKdaFwd.Assumptions.all L g 1 3024
        (r3021_facts3 V) 3025
      (r3021_facts4 V) (∃ x, unpackE 32 (scalarLookup (r3021_facts3 V) 1126) = .ok x) :=
  Rules.unpack32_piece (lo := 112) (hi := 113) (a := 1126)
    (cert_code% 3024) rfl rfl (by kernel_rfl) (by kernel_rfl)

theorem r3021_run (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD PTX.Kernels.FlashKdaFwd.kernel PTX.Kernels.FlashKdaFwd.Assumptions.all L g 4 3021
        (r3021_facts0 V) 3025
      (r3021_facts4 V) (r3021_cond V) :=
  (((r3021_piece0 L g V).comp (r3021_piece1 L g V)).comp (r3021_piece2 L g V)).comp
      (r3021_piece3 L g V)

end

end PTX.Kernels.FlashKdaFwd.Proof.Thread.Run

end
end
