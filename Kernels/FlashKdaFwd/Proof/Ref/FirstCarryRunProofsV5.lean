-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.FlashKdaFwd.Proof.Ref.FirstCarryRuns
import Kernels.FlashKdaFwd.Proof.Ref.InstructionLookup
import Lemmas.V5.Step.OutRun
import Kernels.FlashKdaFwd.Proof.Cert.Shard1
import Kernels.FlashKdaFwd.Proof.Cert.Shard2

/-! # FirstCarry scalar run correctness -/

namespace PTX.Kernels.FlashKdaFwd.Proof.Thread.Run

open PTX PTX.Flow

noncomputable section

private theorem certifiedWrite {L : Launch} {g pc d : Nat} {op : Op}
    {F : List (Nat × Value)} {value : Exec Value}
    (hc : kernel.code[pc]? = some ⟨none, op⟩) (hl : op.isLocal = true)
    (hfresh : ∀ p ∈ F, p.1 ≠ d)
    (he : ∀ t, PTX.Proof.At t pc F →
      execLocalA Assumptions.all L g t op = value.map fun v => PTX.next (setReg t d v)) :
    SegD kernel Assumptions.all L g 1 pc F (pc + 1)
      ((d, okVal (.bits 32 0) value) :: F) (∃ v, value = .ok v) := by
  intro t ht
  have hs := PTX.V5.Step.localStep_or_dead (A := Assumptions.all) (L := L) (g := g)
    hc ht.1 ht.2.2.2.1 hl
  rw [he t ht] at hs
  cases value with
  | ok v =>
    have hstep : Tau kernel Assumptions.all L g t (PTX.next (setReg t d v)) := hs
    refine ⟨fun _ => ⟨PTX.next (setReg t d v), ?_, PTX.Proof.At.set ht hfresh⟩, ?_⟩
    · exact congrArg (fun s => s.bind (PTX.run kernel Assumptions.all L g 0))
        (PTX.V5.Core.tauStep_iff.mpr hstep)
    · exact fun h => False.elim (h ⟨v, rfl⟩)
  | error f =>
    refine ⟨?_, fun _ => ?_⟩
    · rintro ⟨w, hw⟩
      cases hw
    · obtain ⟨u, fault, hrun, hout⟩ :
          PTX.V5.Core.Machine.Dead (K := kernel) (A := Assumptions.all) (L := L) (g := g) t := hs
      exact ⟨u, fault, hrun, hout⟩

/-- The four instructions that form a carry address and apply its shared swizzle. -/
public theorem carrySwizzle {L : Launch} {g pc base p s m d : Nat} {k : Int} {v : Value}
    (hn : [base, p, s, m, d].Nodup)
    (hadd : kernel.code[pc]? = some ⟨none, Rules.add64KOp k p [base]⟩)
    (hshr : kernel.code[pc + 1]? = some ⟨none, Rules.swShrOpK 3 s [p]⟩)
    (hand : kernel.code[pc + 2]? = some ⟨none, Rules.and64Op 16 m [s]⟩)
    (hxor : kernel.code[pc + 3]? = some ⟨none, Rules.swXorOp d [m, p]⟩) :
    let add := Rules.add64KE k [v]
    let vp := okVal (.bits 32 0) add
    let shr := Rules.swShrEK 3 [vp]
    let vs := okVal (.bits 32 0) shr
    let mask := Rules.and64E 16 [vs]
    let vm := okVal (.bits 32 0) mask
    let xor := Rules.swXorE [vm, vp]
    SegD kernel Assumptions.all L g 4 pc [(base, v)] (pc + 4)
      [(d, okVal (.bits 32 0) xor)]
      ((∃ w, add = .ok w) ∧ (∃ w, shr = .ok w) ∧ (∃ w, mask = .ok w) ∧
        (∃ w, xor = .ok w) ∧ True) := by
  dsimp only
  let vp := okVal (.bits 32 0) (Rules.add64KE k [v])
  let vs := okVal (.bits 32 0) (Rules.swShrEK 3 [vp])
  let vm := okVal (.bits 32 0) (Rules.and64E 16 [vs])
  let F₁ := [(base, v)]
  let F₂ := (p, vp) :: F₁
  let F₃ := (s, vs) :: F₂
  let F₄ := (m, vm) :: F₃
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true] at hn
  rcases hn with ⟨⟨hbp, hbs, hbm, hbd⟩, ⟨hps, hpm, hpd⟩, ⟨hsm, hsd⟩, hmd⟩
  have h₁ := certifiedWrite (L := L) (g := g) (F := F₁) (value := Rules.add64KE k [v])
    hadd rfl (by simp [F₁, hbp]) fun t ht =>
      Rules.rule_add64K pc t ht.1 (fun _ => v) fun r hr => by
        obtain rfl := List.mem_singleton.mp hr
        exact ht.2.2.2.2.1
  have h₂ := certifiedWrite (L := L) (g := g) (F := F₂) (value := Rules.swShrEK 3 [vp])
    hshr rfl (by simp [F₂, F₁, hps, hbs]) fun t ht =>
      Rules.rule_swShrK (pc + 1) t ht.1 (fun _ => vp) fun r hr => by
        obtain rfl := List.mem_singleton.mp hr
        exact ht.2.2.2.2.1
  have h₃ := certifiedWrite (L := L) (g := g) (F := F₃) (value := Rules.and64E 16 [vs])
    hand rfl (by simp [F₃, F₂, F₁, hsm, hpm, hbm]) fun t ht =>
      Rules.rule_and64 (pc + 2) t ht.1 (fun _ => vs) fun r hr => by
        obtain rfl := List.mem_singleton.mp hr
        exact ht.2.2.2.2.1
  have h₄ := certifiedWrite (L := L) (g := g) (F := F₄) (d := d)
    (value := Rules.swXorE [vm, vp])
    hxor rfl (by simp [F₄, F₃, F₂, F₁, hmd.1, hsd, hpd, hbd]) fun t ht => by
      have hread : ∀ r ∈ [m, p], t.regs r = some (if r = m then vm else vp) := by
        intro r hr
        simp at hr
        rcases hr with rfl | rfl
        · simpa using ht.2.2.2.2.1
        · simpa [hpm] using ht.2.2.2.2.2.2.1
      simpa [hpm] using
        Rules.rule_swXor (d := d) (m := m) (a := p) (pc + 3) t ht.1
          (fun r => if r = m then vm else vp) hread
  have hs := ((h₁.comp h₂).comp h₃).comp h₄
  refine (hs.weaken_end (G' := [_]) ?_).iff (by tauto)
  intro regs hregs
  exact ⟨hregs.1, trivial⟩

set_option maxRecDepth 4096

public section

theorem r766_run (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD kernel Assumptions.all L g 4 766 (r766_facts0 V) 770
      (r766_facts1 V) (r766_cond V) :=
  carrySwizzle (base := 2250) (p := 2363) (s := 2364) (m := 2365) (d := 2366) (k := 32800)
    (by decide) (cert_code% 766) (cert_code% 767) (cert_code% 768) (cert_code% 769)

theorem r771_run (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD kernel Assumptions.all L g 4 771 (r771_facts0 V) 775
      (r771_facts1 V) (r771_cond V) :=
  carrySwizzle (base := 2250) (p := 2367) (s := 2368) (m := 2369) (d := 2370) (k := 36864)
    (by decide) (cert_code% 771) (cert_code% 772) (cert_code% 773) (cert_code% 774)

theorem r776_run (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD kernel Assumptions.all L g 4 776 (r776_facts0 V) 780
      (r776_facts1 V) (r776_cond V) :=
  carrySwizzle (base := 2250) (p := 2371) (s := 2372) (m := 2373) (d := 2374) (k := 36896)
    (by decide) (cert_code% 776) (cert_code% 777) (cert_code% 778) (cert_code% 779)

theorem r781_run (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD kernel Assumptions.all L g 4 781 (r781_facts0 V) 785
      (r781_facts1 V) (r781_cond V) :=
  carrySwizzle (base := 2250) (p := 2375) (s := 2376) (m := 2377) (d := 2378) (k := 33024)
    (by decide) (cert_code% 781) (cert_code% 782) (cert_code% 783) (cert_code% 784)

theorem r786_run (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD kernel Assumptions.all L g 4 786 (r786_facts0 V) 790
      (r786_facts1 V) (r786_cond V) :=
  carrySwizzle (base := 2250) (p := 2379) (s := 2380) (m := 2381) (d := 2382) (k := 33056)
    (by decide) (cert_code% 786) (cert_code% 787) (cert_code% 788) (cert_code% 789)

theorem r791_run (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD kernel Assumptions.all L g 4 791 (r791_facts0 V) 795
      (r791_facts1 V) (r791_cond V) :=
  carrySwizzle (base := 2250) (p := 2383) (s := 2384) (m := 2385) (d := 2386) (k := 37120)
    (by decide) (cert_code% 791) (cert_code% 792) (cert_code% 793) (cert_code% 794)

theorem r796_run (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD kernel Assumptions.all L g 4 796 (r796_facts0 V) 800
      (r796_facts1 V) (r796_cond V) :=
  carrySwizzle (base := 2250) (p := 2387) (s := 2388) (m := 2389) (d := 2390) (k := 37152)
    (by decide) (cert_code% 796) (cert_code% 797) (cert_code% 798) (cert_code% 799)

theorem r801_run (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD kernel Assumptions.all L g 4 801 (r801_facts0 V) 805
      (r801_facts1 V) (r801_cond V) :=
  carrySwizzle (base := 2250) (p := 2391) (s := 2392) (m := 2393) (d := 2394) (k := 33280)
    (by decide) (cert_code% 801) (cert_code% 802) (cert_code% 803) (cert_code% 804)

theorem r806_run (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD kernel Assumptions.all L g 4 806 (r806_facts0 V) 810
      (r806_facts1 V) (r806_cond V) :=
  carrySwizzle (base := 2250) (p := 2395) (s := 2396) (m := 2397) (d := 2398) (k := 33312)
    (by decide) (cert_code% 806) (cert_code% 807) (cert_code% 808) (cert_code% 809)

theorem r811_run (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD kernel Assumptions.all L g 4 811 (r811_facts0 V) 815
      (r811_facts1 V) (r811_cond V) :=
  carrySwizzle (base := 2250) (p := 2399) (s := 2400) (m := 2401) (d := 2402) (k := 37376)
    (by decide) (cert_code% 811) (cert_code% 812) (cert_code% 813) (cert_code% 814)

theorem r816_run (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD kernel Assumptions.all L g 4 816 (r816_facts0 V) 820
      (r816_facts1 V) (r816_cond V) :=
  carrySwizzle (base := 2250) (p := 2403) (s := 2404) (m := 2405) (d := 2406) (k := 37408)
    (by decide) (cert_code% 816) (cert_code% 817) (cert_code% 818) (cert_code% 819)

theorem r821_run (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD kernel Assumptions.all L g 4 821 (r821_facts0 V) 825
      (r821_facts1 V) (r821_cond V) :=
  carrySwizzle (base := 2250) (p := 2407) (s := 2408) (m := 2409) (d := 2410) (k := 33536)
    (by decide) (cert_code% 821) (cert_code% 822) (cert_code% 823) (cert_code% 824)

theorem r826_run (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD kernel Assumptions.all L g 4 826 (r826_facts0 V) 830
      (r826_facts1 V) (r826_cond V) :=
  carrySwizzle (base := 2250) (p := 2411) (s := 2412) (m := 2413) (d := 2414) (k := 33568)
    (by decide) (cert_code% 826) (cert_code% 827) (cert_code% 828) (cert_code% 829)

theorem r831_run (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD kernel Assumptions.all L g 4 831 (r831_facts0 V) 835
      (r831_facts1 V) (r831_cond V) :=
  carrySwizzle (base := 2250) (p := 2415) (s := 2416) (m := 2417) (d := 2418) (k := 37632)
    (by decide) (cert_code% 831) (cert_code% 832) (cert_code% 833) (cert_code% 834)

theorem r836_run (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD kernel Assumptions.all L g 4 836 (r836_facts0 V) 840
      (r836_facts1 V) (r836_cond V) :=
  carrySwizzle (base := 2250) (p := 2419) (s := 2420) (m := 2421) (d := 2422) (k := 37664)
    (by decide) (cert_code% 836) (cert_code% 837) (cert_code% 838) (cert_code% 839)

theorem r841_run (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD kernel Assumptions.all L g 4 841 (r841_facts0 V) 845
      (r841_facts1 V) (r841_cond V) :=
  carrySwizzle (base := 2250) (p := 2423) (s := 2424) (m := 2425) (d := 2426) (k := 40960)
    (by decide) (cert_code% 841) (cert_code% 842) (cert_code% 843) (cert_code% 844)

theorem r846_run (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD kernel Assumptions.all L g 4 846 (r846_facts0 V) 850
      (r846_facts1 V) (r846_cond V) :=
  carrySwizzle (base := 2250) (p := 2427) (s := 2428) (m := 2429) (d := 2430) (k := 40992)
    (by decide) (cert_code% 846) (cert_code% 847) (cert_code% 848) (cert_code% 849)

theorem r851_run (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD kernel Assumptions.all L g 4 851 (r851_facts0 V) 855
      (r851_facts1 V) (r851_cond V) :=
  carrySwizzle (base := 2250) (p := 2431) (s := 2432) (m := 2433) (d := 2434) (k := 45056)
    (by decide) (cert_code% 851) (cert_code% 852) (cert_code% 853) (cert_code% 854)

theorem r856_run (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD kernel Assumptions.all L g 4 856 (r856_facts0 V) 860
      (r856_facts1 V) (r856_cond V) :=
  carrySwizzle (base := 2250) (p := 2435) (s := 2436) (m := 2437) (d := 2438) (k := 45088)
    (by decide) (cert_code% 856) (cert_code% 857) (cert_code% 858) (cert_code% 859)

theorem r861_run (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD kernel Assumptions.all L g 4 861 (r861_facts0 V) 865
      (r861_facts1 V) (r861_cond V) :=
  carrySwizzle (base := 2250) (p := 2439) (s := 2440) (m := 2441) (d := 2442) (k := 41216)
    (by decide) (cert_code% 861) (cert_code% 862) (cert_code% 863) (cert_code% 864)

theorem r866_run (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD kernel Assumptions.all L g 4 866 (r866_facts0 V) 870
      (r866_facts1 V) (r866_cond V) :=
  carrySwizzle (base := 2250) (p := 2443) (s := 2444) (m := 2445) (d := 2446) (k := 41248)
    (by decide) (cert_code% 866) (cert_code% 867) (cert_code% 868) (cert_code% 869)

theorem r871_run (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD kernel Assumptions.all L g 4 871 (r871_facts0 V) 875
      (r871_facts1 V) (r871_cond V) :=
  carrySwizzle (base := 2250) (p := 2447) (s := 2448) (m := 2449) (d := 2450) (k := 45312)
    (by decide) (cert_code% 871) (cert_code% 872) (cert_code% 873) (cert_code% 874)

theorem r876_run (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD kernel Assumptions.all L g 4 876 (r876_facts0 V) 880
      (r876_facts1 V) (r876_cond V) :=
  carrySwizzle (base := 2250) (p := 2451) (s := 2452) (m := 2453) (d := 2454) (k := 45344)
    (by decide) (cert_code% 876) (cert_code% 877) (cert_code% 878) (cert_code% 879)

theorem r881_run (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD kernel Assumptions.all L g 4 881 (r881_facts0 V) 885
      (r881_facts1 V) (r881_cond V) :=
  carrySwizzle (base := 2250) (p := 2455) (s := 2456) (m := 2457) (d := 2458) (k := 41472)
    (by decide) (cert_code% 881) (cert_code% 882) (cert_code% 883) (cert_code% 884)

theorem r886_run (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD kernel Assumptions.all L g 4 886 (r886_facts0 V) 890
      (r886_facts1 V) (r886_cond V) :=
  carrySwizzle (base := 2250) (p := 2459) (s := 2460) (m := 2461) (d := 2462) (k := 41504)
    (by decide) (cert_code% 886) (cert_code% 887) (cert_code% 888) (cert_code% 889)

theorem r891_run (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD kernel Assumptions.all L g 4 891 (r891_facts0 V) 895
      (r891_facts1 V) (r891_cond V) :=
  carrySwizzle (base := 2250) (p := 2463) (s := 2464) (m := 2465) (d := 2466) (k := 45568)
    (by decide) (cert_code% 891) (cert_code% 892) (cert_code% 893) (cert_code% 894)

theorem r896_run (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD kernel Assumptions.all L g 4 896 (r896_facts0 V) 900
      (r896_facts1 V) (r896_cond V) :=
  carrySwizzle (base := 2250) (p := 2467) (s := 2468) (m := 2469) (d := 2470) (k := 45600)
    (by decide) (cert_code% 896) (cert_code% 897) (cert_code% 898) (cert_code% 899)

theorem r901_run (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD kernel Assumptions.all L g 4 901 (r901_facts0 V) 905
      (r901_facts1 V) (r901_cond V) :=
  carrySwizzle (base := 2250) (p := 2471) (s := 2472) (m := 2473) (d := 2474) (k := 41728)
    (by decide) (cert_code% 901) (cert_code% 902) (cert_code% 903) (cert_code% 904)

theorem r906_run (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD kernel Assumptions.all L g 4 906 (r906_facts0 V) 910
      (r906_facts1 V) (r906_cond V) :=
  carrySwizzle (base := 2250) (p := 2475) (s := 2476) (m := 2477) (d := 2478) (k := 41760)
    (by decide) (cert_code% 906) (cert_code% 907) (cert_code% 908) (cert_code% 909)

theorem r911_run (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD kernel Assumptions.all L g 4 911 (r911_facts0 V) 915
      (r911_facts1 V) (r911_cond V) :=
  carrySwizzle (base := 2250) (p := 2479) (s := 2480) (m := 2481) (d := 2482) (k := 45824)
    (by decide) (cert_code% 911) (cert_code% 912) (cert_code% 913) (cert_code% 914)

theorem r916_run (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD kernel Assumptions.all L g 4 916 (r916_facts0 V) 920
      (r916_facts1 V) (r916_cond V) :=
  carrySwizzle (base := 2250) (p := 2483) (s := 2484) (m := 2485) (d := 2486) (k := 45856)
    (by decide) (cert_code% 916) (cert_code% 917) (cert_code% 918) (cert_code% 919)

theorem r921_run (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD kernel Assumptions.all L g 4 921 (r921_facts0 V) 925
      (r921_facts1 V) (r921_cond V) :=
  carrySwizzle (base := 2250) (p := 2487) (s := 2488) (m := 2489) (d := 2490) (k := 49152)
    (by decide) (cert_code% 921) (cert_code% 922) (cert_code% 923) (cert_code% 924)

theorem r926_run (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD kernel Assumptions.all L g 4 926 (r926_facts0 V) 930
      (r926_facts1 V) (r926_cond V) :=
  carrySwizzle (base := 2250) (p := 2491) (s := 2492) (m := 2493) (d := 2494) (k := 49184)
    (by decide) (cert_code% 926) (cert_code% 927) (cert_code% 928) (cert_code% 929)

theorem r931_run (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD kernel Assumptions.all L g 4 931 (r931_facts0 V) 935
      (r931_facts1 V) (r931_cond V) :=
  carrySwizzle (base := 2250) (p := 2495) (s := 2496) (m := 2497) (d := 2498) (k := 53248)
    (by decide) (cert_code% 931) (cert_code% 932) (cert_code% 933) (cert_code% 934)

theorem r936_run (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD kernel Assumptions.all L g 4 936 (r936_facts0 V) 940
      (r936_facts1 V) (r936_cond V) :=
  carrySwizzle (base := 2250) (p := 2499) (s := 2500) (m := 2501) (d := 2502) (k := 53280)
    (by decide) (cert_code% 936) (cert_code% 937) (cert_code% 938) (cert_code% 939)

theorem r941_run (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD kernel Assumptions.all L g 4 941 (r941_facts0 V) 945
      (r941_facts1 V) (r941_cond V) :=
  carrySwizzle (base := 2250) (p := 2503) (s := 2504) (m := 2505) (d := 2506) (k := 49408)
    (by decide) (cert_code% 941) (cert_code% 942) (cert_code% 943) (cert_code% 944)

theorem r946_run (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD kernel Assumptions.all L g 4 946 (r946_facts0 V) 950
      (r946_facts1 V) (r946_cond V) :=
  carrySwizzle (base := 2250) (p := 2507) (s := 2508) (m := 2509) (d := 2510) (k := 49440)
    (by decide) (cert_code% 946) (cert_code% 947) (cert_code% 948) (cert_code% 949)

theorem r951_run (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD kernel Assumptions.all L g 4 951 (r951_facts0 V) 955
      (r951_facts1 V) (r951_cond V) :=
  carrySwizzle (base := 2250) (p := 2511) (s := 2512) (m := 2513) (d := 2514) (k := 53504)
    (by decide) (cert_code% 951) (cert_code% 952) (cert_code% 953) (cert_code% 954)

theorem r956_run (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD kernel Assumptions.all L g 4 956 (r956_facts0 V) 960
      (r956_facts1 V) (r956_cond V) :=
  carrySwizzle (base := 2250) (p := 2515) (s := 2516) (m := 2517) (d := 2518) (k := 53536)
    (by decide) (cert_code% 956) (cert_code% 957) (cert_code% 958) (cert_code% 959)

theorem r961_run (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD kernel Assumptions.all L g 4 961 (r961_facts0 V) 965
      (r961_facts1 V) (r961_cond V) :=
  carrySwizzle (base := 2250) (p := 2519) (s := 2520) (m := 2521) (d := 2522) (k := 49664)
    (by decide) (cert_code% 961) (cert_code% 962) (cert_code% 963) (cert_code% 964)

theorem r966_run (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD kernel Assumptions.all L g 4 966 (r966_facts0 V) 970
      (r966_facts1 V) (r966_cond V) :=
  carrySwizzle (base := 2250) (p := 2523) (s := 2524) (m := 2525) (d := 2526) (k := 49696)
    (by decide) (cert_code% 966) (cert_code% 967) (cert_code% 968) (cert_code% 969)

theorem r971_run (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD kernel Assumptions.all L g 4 971 (r971_facts0 V) 975
      (r971_facts1 V) (r971_cond V) :=
  carrySwizzle (base := 2250) (p := 2527) (s := 2528) (m := 2529) (d := 2530) (k := 53760)
    (by decide) (cert_code% 971) (cert_code% 972) (cert_code% 973) (cert_code% 974)

theorem r976_run (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD kernel Assumptions.all L g 4 976 (r976_facts0 V) 980
      (r976_facts1 V) (r976_cond V) :=
  carrySwizzle (base := 2250) (p := 2531) (s := 2532) (m := 2533) (d := 2534) (k := 53792)
    (by decide) (cert_code% 976) (cert_code% 977) (cert_code% 978) (cert_code% 979)

theorem r981_run (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD kernel Assumptions.all L g 4 981 (r981_facts0 V) 985
      (r981_facts1 V) (r981_cond V) :=
  carrySwizzle (base := 2250) (p := 2535) (s := 2536) (m := 2537) (d := 2538) (k := 49920)
    (by decide) (cert_code% 981) (cert_code% 982) (cert_code% 983) (cert_code% 984)

theorem r986_run (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD kernel Assumptions.all L g 4 986 (r986_facts0 V) 990
      (r986_facts1 V) (r986_cond V) :=
  carrySwizzle (base := 2250) (p := 2539) (s := 2540) (m := 2541) (d := 2542) (k := 49952)
    (by decide) (cert_code% 986) (cert_code% 987) (cert_code% 988) (cert_code% 989)

theorem r991_run (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD kernel Assumptions.all L g 4 991 (r991_facts0 V) 995
      (r991_facts1 V) (r991_cond V) :=
  carrySwizzle (base := 2250) (p := 2543) (s := 2544) (m := 2545) (d := 2546) (k := 54016)
    (by decide) (cert_code% 991) (cert_code% 992) (cert_code% 993) (cert_code% 994)

theorem r996_run (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD kernel Assumptions.all L g 4 996 (r996_facts0 V) 1000
      (r996_facts1 V) (r996_cond V) :=
  carrySwizzle (base := 2250) (p := 2547) (s := 2548) (m := 2549) (d := 2550) (k := 54048)
    (by decide) (cert_code% 996) (cert_code% 997) (cert_code% 998) (cert_code% 999)

theorem r1001_run (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD kernel Assumptions.all L g 4 1001 (r1001_facts0 V) 1005
      (r1001_facts1 V) (r1001_cond V) :=
  carrySwizzle (base := 2250) (p := 2551) (s := 2552) (m := 2553) (d := 2554) (k := 57344)
    (by decide) (cert_code% 1001) (cert_code% 1002) (cert_code% 1003) (cert_code% 1004)

theorem r1006_run (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD kernel Assumptions.all L g 4 1006 (r1006_facts0 V) 1010
      (r1006_facts1 V) (r1006_cond V) :=
  carrySwizzle (base := 2250) (p := 2555) (s := 2556) (m := 2557) (d := 2558) (k := 57376)
    (by decide) (cert_code% 1006) (cert_code% 1007) (cert_code% 1008) (cert_code% 1009)

theorem r1011_run (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD kernel Assumptions.all L g 4 1011 (r1011_facts0 V) 1015
      (r1011_facts1 V) (r1011_cond V) :=
  carrySwizzle (base := 2250) (p := 2559) (s := 2560) (m := 2561) (d := 2562) (k := 61440)
    (by decide) (cert_code% 1011) (cert_code% 1012) (cert_code% 1013) (cert_code% 1014)

theorem r1016_run (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD kernel Assumptions.all L g 4 1016 (r1016_facts0 V) 1020
      (r1016_facts1 V) (r1016_cond V) :=
  carrySwizzle (base := 2250) (p := 2563) (s := 2564) (m := 2565) (d := 2566) (k := 61472)
    (by decide) (cert_code% 1016) (cert_code% 1017) (cert_code% 1018) (cert_code% 1019)

theorem r1021_run (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD kernel Assumptions.all L g 4 1021 (r1021_facts0 V) 1025
      (r1021_facts1 V) (r1021_cond V) :=
  carrySwizzle (base := 2250) (p := 2567) (s := 2568) (m := 2569) (d := 2570) (k := 57600)
    (by decide) (cert_code% 1021) (cert_code% 1022) (cert_code% 1023) (cert_code% 1024)

theorem r1026_run (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD kernel Assumptions.all L g 4 1026 (r1026_facts0 V) 1030
      (r1026_facts1 V) (r1026_cond V) :=
  carrySwizzle (base := 2250) (p := 2571) (s := 2572) (m := 2573) (d := 2574) (k := 57632)
    (by decide) (cert_code% 1026) (cert_code% 1027) (cert_code% 1028) (cert_code% 1029)

theorem r1031_run (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD kernel Assumptions.all L g 4 1031 (r1031_facts0 V) 1035
      (r1031_facts1 V) (r1031_cond V) :=
  carrySwizzle (base := 2250) (p := 2575) (s := 2576) (m := 2577) (d := 2578) (k := 61696)
    (by decide) (cert_code% 1031) (cert_code% 1032) (cert_code% 1033) (cert_code% 1034)

theorem r1036_run (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD kernel Assumptions.all L g 4 1036 (r1036_facts0 V) 1040
      (r1036_facts1 V) (r1036_cond V) :=
  carrySwizzle (base := 2250) (p := 2579) (s := 2580) (m := 2581) (d := 2582) (k := 61728)
    (by decide) (cert_code% 1036) (cert_code% 1037) (cert_code% 1038) (cert_code% 1039)

theorem r1041_run (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD kernel Assumptions.all L g 4 1041 (r1041_facts0 V) 1045
      (r1041_facts1 V) (r1041_cond V) :=
  carrySwizzle (base := 2250) (p := 2583) (s := 2584) (m := 2585) (d := 2586) (k := 57856)
    (by decide) (cert_code% 1041) (cert_code% 1042) (cert_code% 1043) (cert_code% 1044)

theorem r1046_run (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD kernel Assumptions.all L g 4 1046 (r1046_facts0 V) 1050
      (r1046_facts1 V) (r1046_cond V) :=
  carrySwizzle (base := 2250) (p := 2587) (s := 2588) (m := 2589) (d := 2590) (k := 57888)
    (by decide) (cert_code% 1046) (cert_code% 1047) (cert_code% 1048) (cert_code% 1049)

theorem r1051_run (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD kernel Assumptions.all L g 4 1051 (r1051_facts0 V) 1055
      (r1051_facts1 V) (r1051_cond V) :=
  carrySwizzle (base := 2250) (p := 2591) (s := 2592) (m := 2593) (d := 2594) (k := 61952)
    (by decide) (cert_code% 1051) (cert_code% 1052) (cert_code% 1053) (cert_code% 1054)

theorem r1056_run (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD kernel Assumptions.all L g 4 1056 (r1056_facts0 V) 1060
      (r1056_facts1 V) (r1056_cond V) :=
  carrySwizzle (base := 2250) (p := 2595) (s := 2596) (m := 2597) (d := 2598) (k := 61984)
    (by decide) (cert_code% 1056) (cert_code% 1057) (cert_code% 1058) (cert_code% 1059)

theorem r1061_run (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD kernel Assumptions.all L g 4 1061 (r1061_facts0 V) 1065
      (r1061_facts1 V) (r1061_cond V) :=
  carrySwizzle (base := 2250) (p := 2599) (s := 2600) (m := 2601) (d := 2602) (k := 58112)
    (by decide) (cert_code% 1061) (cert_code% 1062) (cert_code% 1063) (cert_code% 1064)

theorem r1066_run (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD kernel Assumptions.all L g 4 1066 (r1066_facts0 V) 1070
      (r1066_facts1 V) (r1066_cond V) :=
  carrySwizzle (base := 2250) (p := 2603) (s := 2604) (m := 2605) (d := 2606) (k := 58144)
    (by decide) (cert_code% 1066) (cert_code% 1067) (cert_code% 1068) (cert_code% 1069)

theorem r1071_run (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD kernel Assumptions.all L g 4 1071 (r1071_facts0 V) 1075
      (r1071_facts1 V) (r1071_cond V) :=
  carrySwizzle (base := 2250) (p := 2607) (s := 2608) (m := 2609) (d := 2610) (k := 62208)
    (by decide) (cert_code% 1071) (cert_code% 1072) (cert_code% 1073) (cert_code% 1074)

theorem r1076_run (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD kernel Assumptions.all L g 4 1076 (r1076_facts0 V) 1080
      (r1076_facts1 V) (r1076_cond V) :=
  carrySwizzle (base := 2250) (p := 2611) (s := 2612) (m := 2613) (d := 2614) (k := 62240)
    (by decide) (cert_code% 1076) (cert_code% 1077) (cert_code% 1078) (cert_code% 1079)

theorem r1081_run (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD kernel Assumptions.all L g 4 1081 (r1081_facts0 V) 1085
      (r1081_facts1 V) (r1081_cond V) :=
  carrySwizzle (base := 2250) (p := 2615) (s := 2616) (m := 2617) (d := 2618) (k := 65536)
    (by decide) (cert_code% 1081) (cert_code% 1082) (cert_code% 1083) (cert_code% 1084)

theorem r1086_run (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD kernel Assumptions.all L g 4 1086 (r1086_facts0 V) 1090
      (r1086_facts1 V) (r1086_cond V) :=
  carrySwizzle (base := 2250) (p := 2619) (s := 2620) (m := 2621) (d := 2622) (k := 65568)
    (by decide) (cert_code% 1086) (cert_code% 1087) (cert_code% 1088) (cert_code% 1089)

theorem r1091_run (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD kernel Assumptions.all L g 4 1091 (r1091_facts0 V) 1095
      (r1091_facts1 V) (r1091_cond V) :=
  carrySwizzle (base := 2250) (p := 2623) (s := 2624) (m := 2625) (d := 2626) (k := 69632)
    (by decide) (cert_code% 1091) (cert_code% 1092) (cert_code% 1093) (cert_code% 1094)

theorem r1096_run (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD kernel Assumptions.all L g 4 1096 (r1096_facts0 V) 1100
      (r1096_facts1 V) (r1096_cond V) :=
  carrySwizzle (base := 2250) (p := 2627) (s := 2628) (m := 2629) (d := 2630) (k := 69664)
    (by decide) (cert_code% 1096) (cert_code% 1097) (cert_code% 1098) (cert_code% 1099)

theorem r1101_run (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD kernel Assumptions.all L g 4 1101 (r1101_facts0 V) 1105
      (r1101_facts1 V) (r1101_cond V) :=
  carrySwizzle (base := 2250) (p := 2631) (s := 2632) (m := 2633) (d := 2634) (k := 65792)
    (by decide) (cert_code% 1101) (cert_code% 1102) (cert_code% 1103) (cert_code% 1104)

theorem r1106_run (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD kernel Assumptions.all L g 4 1106 (r1106_facts0 V) 1110
      (r1106_facts1 V) (r1106_cond V) :=
  carrySwizzle (base := 2250) (p := 2635) (s := 2636) (m := 2637) (d := 2638) (k := 65824)
    (by decide) (cert_code% 1106) (cert_code% 1107) (cert_code% 1108) (cert_code% 1109)

theorem r1111_run (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD kernel Assumptions.all L g 4 1111 (r1111_facts0 V) 1115
      (r1111_facts1 V) (r1111_cond V) :=
  carrySwizzle (base := 2250) (p := 2639) (s := 2640) (m := 2641) (d := 2642) (k := 69888)
    (by decide) (cert_code% 1111) (cert_code% 1112) (cert_code% 1113) (cert_code% 1114)

theorem r1116_run (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD kernel Assumptions.all L g 4 1116 (r1116_facts0 V) 1120
      (r1116_facts1 V) (r1116_cond V) :=
  carrySwizzle (base := 2250) (p := 2643) (s := 2644) (m := 2645) (d := 2646) (k := 69920)
    (by decide) (cert_code% 1116) (cert_code% 1117) (cert_code% 1118) (cert_code% 1119)

theorem r1121_run (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD kernel Assumptions.all L g 4 1121 (r1121_facts0 V) 1125
      (r1121_facts1 V) (r1121_cond V) :=
  carrySwizzle (base := 2250) (p := 2647) (s := 2648) (m := 2649) (d := 2650) (k := 66048)
    (by decide) (cert_code% 1121) (cert_code% 1122) (cert_code% 1123) (cert_code% 1124)

theorem r1126_run (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD kernel Assumptions.all L g 4 1126 (r1126_facts0 V) 1130
      (r1126_facts1 V) (r1126_cond V) :=
  carrySwizzle (base := 2250) (p := 2651) (s := 2652) (m := 2653) (d := 2654) (k := 66080)
    (by decide) (cert_code% 1126) (cert_code% 1127) (cert_code% 1128) (cert_code% 1129)

theorem r1131_run (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD kernel Assumptions.all L g 4 1131 (r1131_facts0 V) 1135
      (r1131_facts1 V) (r1131_cond V) :=
  carrySwizzle (base := 2250) (p := 2655) (s := 2656) (m := 2657) (d := 2658) (k := 70144)
    (by decide) (cert_code% 1131) (cert_code% 1132) (cert_code% 1133) (cert_code% 1134)

theorem r1136_run (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD kernel Assumptions.all L g 4 1136 (r1136_facts0 V) 1140
      (r1136_facts1 V) (r1136_cond V) :=
  carrySwizzle (base := 2250) (p := 2659) (s := 2660) (m := 2661) (d := 2662) (k := 70176)
    (by decide) (cert_code% 1136) (cert_code% 1137) (cert_code% 1138) (cert_code% 1139)

theorem r1141_run (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD kernel Assumptions.all L g 4 1141 (r1141_facts0 V) 1145
      (r1141_facts1 V) (r1141_cond V) :=
  carrySwizzle (base := 2250) (p := 2663) (s := 2664) (m := 2665) (d := 2666) (k := 66304)
    (by decide) (cert_code% 1141) (cert_code% 1142) (cert_code% 1143) (cert_code% 1144)

theorem r1146_run (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD kernel Assumptions.all L g 4 1146 (r1146_facts0 V) 1150
      (r1146_facts1 V) (r1146_cond V) :=
  carrySwizzle (base := 2250) (p := 2667) (s := 2668) (m := 2669) (d := 2670) (k := 66336)
    (by decide) (cert_code% 1146) (cert_code% 1147) (cert_code% 1148) (cert_code% 1149)

theorem r1151_run (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD kernel Assumptions.all L g 4 1151 (r1151_facts0 V) 1155
      (r1151_facts1 V) (r1151_cond V) :=
  carrySwizzle (base := 2250) (p := 2671) (s := 2672) (m := 2673) (d := 2674) (k := 70400)
    (by decide) (cert_code% 1151) (cert_code% 1152) (cert_code% 1153) (cert_code% 1154)

theorem r1156_run (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD kernel Assumptions.all L g 4 1156 (r1156_facts0 V) 1160
      (r1156_facts1 V) (r1156_cond V) :=
  carrySwizzle (base := 2250) (p := 2675) (s := 2676) (m := 2677) (d := 2678) (k := 70432)
    (by decide) (cert_code% 1156) (cert_code% 1157) (cert_code% 1158) (cert_code% 1159)

theorem r1161_run (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD kernel Assumptions.all L g 4 1161 (r1161_facts0 V) 1165
      (r1161_facts1 V) (r1161_cond V) :=
  carrySwizzle (base := 2250) (p := 2679) (s := 2680) (m := 2681) (d := 2682) (k := 73728)
    (by decide) (cert_code% 1161) (cert_code% 1162) (cert_code% 1163) (cert_code% 1164)

theorem r1166_run (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD kernel Assumptions.all L g 4 1166 (r1166_facts0 V) 1170
      (r1166_facts1 V) (r1166_cond V) :=
  carrySwizzle (base := 2250) (p := 2683) (s := 2684) (m := 2685) (d := 2686) (k := 73760)
    (by decide) (cert_code% 1166) (cert_code% 1167) (cert_code% 1168) (cert_code% 1169)

theorem r1171_run (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD kernel Assumptions.all L g 4 1171 (r1171_facts0 V) 1175
      (r1171_facts1 V) (r1171_cond V) :=
  carrySwizzle (base := 2250) (p := 2687) (s := 2688) (m := 2689) (d := 2690) (k := 77824)
    (by decide) (cert_code% 1171) (cert_code% 1172) (cert_code% 1173) (cert_code% 1174)

theorem r1176_run (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD kernel Assumptions.all L g 4 1176 (r1176_facts0 V) 1180
      (r1176_facts1 V) (r1176_cond V) :=
  carrySwizzle (base := 2250) (p := 2691) (s := 2692) (m := 2693) (d := 2694) (k := 77856)
    (by decide) (cert_code% 1176) (cert_code% 1177) (cert_code% 1178) (cert_code% 1179)

theorem r1181_run (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD kernel Assumptions.all L g 4 1181 (r1181_facts0 V) 1185
      (r1181_facts1 V) (r1181_cond V) :=
  carrySwizzle (base := 2250) (p := 2695) (s := 2696) (m := 2697) (d := 2698) (k := 73984)
    (by decide) (cert_code% 1181) (cert_code% 1182) (cert_code% 1183) (cert_code% 1184)

theorem r1186_run (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD kernel Assumptions.all L g 4 1186 (r1186_facts0 V) 1190
      (r1186_facts1 V) (r1186_cond V) :=
  carrySwizzle (base := 2250) (p := 2699) (s := 2700) (m := 2701) (d := 2702) (k := 74016)
    (by decide) (cert_code% 1186) (cert_code% 1187) (cert_code% 1188) (cert_code% 1189)

theorem r1191_run (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD kernel Assumptions.all L g 4 1191 (r1191_facts0 V) 1195
      (r1191_facts1 V) (r1191_cond V) :=
  carrySwizzle (base := 2250) (p := 2703) (s := 2704) (m := 2705) (d := 2706) (k := 78080)
    (by decide) (cert_code% 1191) (cert_code% 1192) (cert_code% 1193) (cert_code% 1194)

theorem r1196_run (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD kernel Assumptions.all L g 4 1196 (r1196_facts0 V) 1200
      (r1196_facts1 V) (r1196_cond V) :=
  carrySwizzle (base := 2250) (p := 2707) (s := 2708) (m := 2709) (d := 2710) (k := 78112)
    (by decide) (cert_code% 1196) (cert_code% 1197) (cert_code% 1198) (cert_code% 1199)

theorem r1201_run (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD kernel Assumptions.all L g 4 1201 (r1201_facts0 V) 1205
      (r1201_facts1 V) (r1201_cond V) :=
  carrySwizzle (base := 2250) (p := 2711) (s := 2712) (m := 2713) (d := 2714) (k := 74240)
    (by decide) (cert_code% 1201) (cert_code% 1202) (cert_code% 1203) (cert_code% 1204)

theorem r1206_run (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD kernel Assumptions.all L g 4 1206 (r1206_facts0 V) 1210
      (r1206_facts1 V) (r1206_cond V) :=
  carrySwizzle (base := 2250) (p := 2715) (s := 2716) (m := 2717) (d := 2718) (k := 74272)
    (by decide) (cert_code% 1206) (cert_code% 1207) (cert_code% 1208) (cert_code% 1209)

theorem r1211_run (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD kernel Assumptions.all L g 4 1211 (r1211_facts0 V) 1215
      (r1211_facts1 V) (r1211_cond V) :=
  carrySwizzle (base := 2250) (p := 2719) (s := 2720) (m := 2721) (d := 2722) (k := 78336)
    (by decide) (cert_code% 1211) (cert_code% 1212) (cert_code% 1213) (cert_code% 1214)

theorem r1216_run (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD kernel Assumptions.all L g 4 1216 (r1216_facts0 V) 1220
      (r1216_facts1 V) (r1216_cond V) :=
  carrySwizzle (base := 2250) (p := 2723) (s := 2724) (m := 2725) (d := 2726) (k := 78368)
    (by decide) (cert_code% 1216) (cert_code% 1217) (cert_code% 1218) (cert_code% 1219)

theorem r1221_run (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD kernel Assumptions.all L g 4 1221 (r1221_facts0 V) 1225
      (r1221_facts1 V) (r1221_cond V) :=
  carrySwizzle (base := 2250) (p := 2727) (s := 2728) (m := 2729) (d := 2730) (k := 74496)
    (by decide) (cert_code% 1221) (cert_code% 1222) (cert_code% 1223) (cert_code% 1224)

theorem r1226_run (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD kernel Assumptions.all L g 4 1226 (r1226_facts0 V) 1230
      (r1226_facts1 V) (r1226_cond V) :=
  carrySwizzle (base := 2250) (p := 2731) (s := 2732) (m := 2733) (d := 2734) (k := 74528)
    (by decide) (cert_code% 1226) (cert_code% 1227) (cert_code% 1228) (cert_code% 1229)

theorem r1231_run (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD kernel Assumptions.all L g 4 1231 (r1231_facts0 V) 1235
      (r1231_facts1 V) (r1231_cond V) :=
  carrySwizzle (base := 2250) (p := 2735) (s := 2736) (m := 2737) (d := 2738) (k := 78592)
    (by decide) (cert_code% 1231) (cert_code% 1232) (cert_code% 1233) (cert_code% 1234)

theorem r1236_run (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD kernel Assumptions.all L g 4 1236 (r1236_facts0 V) 1240
      (r1236_facts1 V) (r1236_cond V) :=
  carrySwizzle (base := 2250) (p := 2739) (s := 2740) (m := 2741) (d := 2742) (k := 78624)
    (by decide) (cert_code% 1236) (cert_code% 1237) (cert_code% 1238) (cert_code% 1239)

theorem r1241_run (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD kernel Assumptions.all L g 4 1241 (r1241_facts0 V) 1245
      (r1241_facts1 V) (r1241_cond V) :=
  carrySwizzle (base := 2250) (p := 2743) (s := 2744) (m := 2745) (d := 2746) (k := 81920)
    (by decide) (cert_code% 1241) (cert_code% 1242) (cert_code% 1243) (cert_code% 1244)

end

end

end PTX.Kernels.FlashKdaFwd.Proof.Thread.Run
