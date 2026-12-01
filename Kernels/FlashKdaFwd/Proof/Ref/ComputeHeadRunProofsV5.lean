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
public import Kernels.FlashKdaFwd.Proof.Ref.ComputeHeadRuns

/-! # ComputeHead scalar run correctness -/

section

public section

namespace PTX.Kernels.FlashKdaFwd.Proof.Thread.Run
open PTX PTX.Flow PTX.Proof PTX.Assumption

noncomputable section

theorem r554_piece0 (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD PTX.Kernels.FlashKdaFwd.kernel PTX.Kernels.FlashKdaFwd.Assumptions.all L g 1 554
        (r554_facts0 V) 555
      (r554_facts1 V) (scalarCondition (scalarLookup (r554_facts0 V)) r554_items0) :=
  scalarRun (steps := r554_items0)
    ⟨⟨(cert_code% 554), rfl,
          (fun t ht => ScalarStep.fn_rule (Rules.rule_narrow 554 t ht))⟩,
     trivial⟩
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)

theorem r554_run (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD PTX.Kernels.FlashKdaFwd.kernel PTX.Kernels.FlashKdaFwd.Assumptions.all L g 1 554
        (r554_facts0 V) 555
      (r554_facts1 V) (r554_cond V) :=
  r554_piece0 L g V

theorem r571_piece0 (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD PTX.Kernels.FlashKdaFwd.kernel PTX.Kernels.FlashKdaFwd.Assumptions.all L g 1 571
        (r571_facts0 V) 572
      (r571_facts1 V) (scalarCondition (scalarLookup (r571_facts0 V)) r571_items0) :=
  scalarRun (steps := r571_items0)
    ⟨⟨(cert_code% 571), rfl,
          (fun t ht => ScalarStep.fn_rule (Rules.rule_narrow 571 t ht))⟩,
     trivial⟩
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)

theorem r571_run (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD PTX.Kernels.FlashKdaFwd.kernel PTX.Kernels.FlashKdaFwd.Assumptions.all L g 1 571
        (r571_facts0 V) 572
      (r571_facts1 V) (r571_cond V) :=
  r571_piece0 L g V

theorem r594_piece0 (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD PTX.Kernels.FlashKdaFwd.kernel PTX.Kernels.FlashKdaFwd.Assumptions.all L g 1 594
        (r594_facts0 V) 595
      (r594_facts1 V) (scalarCondition (scalarLookup (r594_facts0 V)) r594_items0) :=
  scalarRun (steps := r594_items0)
    ⟨⟨(cert_code% 594), rfl,
          (fun t ht => ScalarStep.fn_rule (Rules.rule_narrow 594 t ht))⟩,
     trivial⟩
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)

theorem r594_run (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD PTX.Kernels.FlashKdaFwd.kernel PTX.Kernels.FlashKdaFwd.Assumptions.all L g 1 594
        (r594_facts0 V) 595
      (r594_facts1 V) (r594_cond V) :=
  r594_piece0 L g V

theorem r611_piece0 (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD PTX.Kernels.FlashKdaFwd.kernel PTX.Kernels.FlashKdaFwd.Assumptions.all L g 1 611
        (r611_facts0 V) 612
      (r611_facts1 V) (scalarCondition (scalarLookup (r611_facts0 V)) r611_items0) :=
  scalarRun (steps := r611_items0)
    ⟨⟨(cert_code% 611), rfl,
          (fun t ht => ScalarStep.fn_rule (Rules.rule_narrow 611 t ht))⟩,
     trivial⟩
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)

theorem r611_run (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD PTX.Kernels.FlashKdaFwd.kernel PTX.Kernels.FlashKdaFwd.Assumptions.all L g 1 611
        (r611_facts0 V) 612
      (r611_facts1 V) (r611_cond V) :=
  r611_piece0 L g V

theorem r2316_piece0 (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD PTX.Kernels.FlashKdaFwd.kernel PTX.Kernels.FlashKdaFwd.Assumptions.all L g 5 2316
        (r2316_facts0 V) 2321
      (r2316_facts1 V) (scalarCondition (scalarLookup (r2316_facts0 V)) r2316_items0) :=
  scalarRun (steps := r2316_items0)
    ⟨⟨(cert_code% 2316), rfl,
          (fun t ht => ScalarStep.fn_rule (Rules.rule_shl 2316 t ht))⟩,
     ⟨(cert_code% 2317), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_mulK 2317 t ht))⟩,
     ⟨(cert_code% 2318), rfl,
         Rules.rule_ex2 2318⟩,
     ⟨(cert_code% 2319), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_addK 2319 t ht))⟩,
     ⟨(cert_code% 2320), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_rcp 2320 t ht))⟩,
     trivial⟩
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)

theorem r2316_run (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD PTX.Kernels.FlashKdaFwd.kernel PTX.Kernels.FlashKdaFwd.Assumptions.all L g 5 2316
        (r2316_facts0 V) 2321
      (r2316_facts1 V) (r2316_cond V) :=
  r2316_piece0 L g V

theorem r2322_piece0 (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD PTX.Kernels.FlashKdaFwd.kernel PTX.Kernels.FlashKdaFwd.Assumptions.all L g 5 2322
        (r2322_facts0 V) 2327
      (r2322_facts1 V) (scalarCondition (scalarLookup (r2322_facts0 V)) r2322_items0) :=
  scalarRun (steps := r2322_items0)
    ⟨⟨(cert_code% 2322), rfl,
          (fun t ht => ScalarStep.fn_rule (Rules.rule_shl 2322 t ht))⟩,
     ⟨(cert_code% 2323), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_mulK 2323 t ht))⟩,
     ⟨(cert_code% 2324), rfl,
         Rules.rule_ex2 2324⟩,
     ⟨(cert_code% 2325), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_addK 2325 t ht))⟩,
     ⟨(cert_code% 2326), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_rcp 2326 t ht))⟩,
     trivial⟩
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)

theorem r2322_piece1 (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD PTX.Kernels.FlashKdaFwd.kernel PTX.Kernels.FlashKdaFwd.Assumptions.all L g 1 2327
        (r2322_facts1 V) 2328
      (r2322_facts2 V) (∃ x, unpackE 32 (scalarLookup (r2322_facts1 V) 1552) = .ok x) :=
  Rules.unpack32_piece (lo := 290) (hi := 291) (a := 1552)
    (cert_code% 2327) rfl rfl (by kernel_rfl) (by kernel_rfl)

theorem r2322_piece2 (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD PTX.Kernels.FlashKdaFwd.kernel PTX.Kernels.FlashKdaFwd.Assumptions.all L g 5 2328
        (r2322_facts2 V) 2333
      (r2322_facts3 V) (scalarCondition (scalarLookup (r2322_facts2 V)) r2322_items2) :=
  scalarRun (steps := r2322_items2)
    ⟨⟨(cert_code% 2328), rfl,
          (fun t ht => ScalarStep.fn_rule (Rules.rule_zext16 2328 t ht))⟩,
     ⟨(cert_code% 2329), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_shl 2329 t ht))⟩,
     ⟨(cert_code% 2330), rfl,
         Rules.rule_sub 2330⟩,
     ⟨(cert_code% 2331), rfl,
         Rules.rule_mul 2331⟩,
     ⟨(cert_code% 2332), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_narrow 2332 t ht))⟩,
     trivial⟩
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)

theorem r2322_piece3 (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD PTX.Kernels.FlashKdaFwd.kernel PTX.Kernels.FlashKdaFwd.Assumptions.all L g 1 2333
        (r2322_facts3 V) 2334
      (r2322_facts4 V) (∃ x, unpackE 32 (scalarLookup (r2322_facts3 V) 1553) = .ok x) :=
  Rules.unpack32_piece (lo := 292) (hi := 293) (a := 1553)
    (cert_code% 2333) rfl rfl (by kernel_rfl) (by kernel_rfl)

theorem r2322_piece4 (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD PTX.Kernels.FlashKdaFwd.kernel PTX.Kernels.FlashKdaFwd.Assumptions.all L g 5 2334
        (r2322_facts4 V) 2339
      (r2322_facts5 V) (scalarCondition (scalarLookup (r2322_facts4 V)) r2322_items4) :=
  scalarRun (steps := r2322_items4)
    ⟨⟨(cert_code% 2334), rfl,
          (fun t ht => ScalarStep.fn_rule (Rules.rule_zext16 2334 t ht))⟩,
     ⟨(cert_code% 2335), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_shl 2335 t ht))⟩,
     ⟨(cert_code% 2336), rfl,
         Rules.rule_sub 2336⟩,
     ⟨(cert_code% 2337), rfl,
         Rules.rule_mul 2337⟩,
     ⟨(cert_code% 2338), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_narrow 2338 t ht))⟩,
     trivial⟩
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)

theorem r2322_piece5 (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD PTX.Kernels.FlashKdaFwd.kernel PTX.Kernels.FlashKdaFwd.Assumptions.all L g 1 2339
        (r2322_facts5 V) 2340
      (r2322_facts6 V) (∃ x, unpackE 32 (scalarLookup (r2322_facts5 V) 1554) = .ok x) :=
  Rules.unpack32_piece (lo := 294) (hi := 295) (a := 1554)
    (cert_code% 2339) rfl rfl (by kernel_rfl) (by kernel_rfl)

theorem r2322_piece6 (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD PTX.Kernels.FlashKdaFwd.kernel PTX.Kernels.FlashKdaFwd.Assumptions.all L g 5 2340
        (r2322_facts6 V) 2345
      (r2322_facts7 V) (scalarCondition (scalarLookup (r2322_facts6 V)) r2322_items6) :=
  scalarRun (steps := r2322_items6)
    ⟨⟨(cert_code% 2340), rfl,
          (fun t ht => ScalarStep.fn_rule (Rules.rule_zext16 2340 t ht))⟩,
     ⟨(cert_code% 2341), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_shl 2341 t ht))⟩,
     ⟨(cert_code% 2342), rfl,
         Rules.rule_sub 2342⟩,
     ⟨(cert_code% 2343), rfl,
         Rules.rule_mul 2343⟩,
     ⟨(cert_code% 2344), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_narrow 2344 t ht))⟩,
     trivial⟩
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)

theorem r2322_piece7 (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD PTX.Kernels.FlashKdaFwd.kernel PTX.Kernels.FlashKdaFwd.Assumptions.all L g 1 2345
        (r2322_facts7 V) 2346
      (r2322_facts8 V) (∃ x, unpackE 32 (scalarLookup (r2322_facts7 V) 1555) = .ok x) :=
  Rules.unpack32_piece (lo := 296) (hi := 297) (a := 1555)
    (cert_code% 2345) rfl rfl (by kernel_rfl) (by kernel_rfl)

theorem r2322_piece8 (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD PTX.Kernels.FlashKdaFwd.kernel PTX.Kernels.FlashKdaFwd.Assumptions.all L g 16 2346
        (r2322_facts8 V) 2362
      (r2322_facts9 V) (scalarCondition (scalarLookup (r2322_facts8 V)) r2322_items8) :=
  scalarRun (steps := r2322_items8)
    ⟨⟨(cert_code% 2346), rfl,
          (fun t ht => ScalarStep.fn_rule (Rules.rule_zext16 2346 t ht))⟩,
     ⟨(cert_code% 2347), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_shl 2347 t ht))⟩,
     ⟨(cert_code% 2348), rfl,
         Rules.rule_sub 2348⟩,
     ⟨(cert_code% 2349), rfl,
         Rules.rule_mul 2349⟩,
     ⟨(cert_code% 2350), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_narrow 2350 t ht))⟩,
     ⟨(cert_code% 2351), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_zext16 2351 t ht))⟩,
     ⟨(cert_code% 2352), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_shl 2352 t ht))⟩,
     ⟨(cert_code% 2353), rfl,
         Rules.rule_sub 2353⟩,
     ⟨(cert_code% 2354), rfl,
         Rules.rule_mul 2354⟩,
     ⟨(cert_code% 2355), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_narrow 2355 t ht))⟩,
     ⟨(cert_code% 2356), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_pack32 2356 t ht))⟩,
     ⟨(cert_code% 2357), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_zext16 2357 t ht))⟩,
     ⟨(cert_code% 2358), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_shl 2358 t ht))⟩,
     ⟨(cert_code% 2359), rfl,
         Rules.rule_sub 2359⟩,
     ⟨(cert_code% 2360), rfl,
         Rules.rule_mul 2360⟩,
     ⟨(cert_code% 2361), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_narrow 2361 t ht))⟩,
     trivial⟩
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)

theorem r2322_piece9 (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD PTX.Kernels.FlashKdaFwd.kernel PTX.Kernels.FlashKdaFwd.Assumptions.all L g 13 2362
        (r2322_facts9 V) 2375
      (r2322_facts10 V) (scalarCondition (scalarLookup (r2322_facts9 V)) r2322_items9) :=
  scalarRun (steps := r2322_items9)
    ⟨⟨(cert_code% 2362), rfl,
          (fun t ht => ScalarStep.fn_rule (Rules.rule_pack32 2362 t ht))⟩,
     ⟨(cert_code% 2363), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_zext16 2363 t ht))⟩,
     ⟨(cert_code% 2364), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_shl 2364 t ht))⟩,
     ⟨(cert_code% 2365), rfl,
         Rules.rule_sub 2365⟩,
     ⟨(cert_code% 2366), rfl,
         Rules.rule_mul 2366⟩,
     ⟨(cert_code% 2367), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_narrow 2367 t ht))⟩,
     ⟨(cert_code% 2368), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_pack32 2368 t ht))⟩,
     ⟨(cert_code% 2369), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_zext16 2369 t ht))⟩,
     ⟨(cert_code% 2370), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_shl 2370 t ht))⟩,
     ⟨(cert_code% 2371), rfl,
         Rules.rule_sub 2371⟩,
     ⟨(cert_code% 2372), rfl,
         Rules.rule_mul 2372⟩,
     ⟨(cert_code% 2373), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_narrow 2373 t ht))⟩,
     ⟨(cert_code% 2374), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_pack32 2374 t ht))⟩,
     trivial⟩
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)

theorem r2322_run (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD PTX.Kernels.FlashKdaFwd.kernel PTX.Kernels.FlashKdaFwd.Assumptions.all L g 53 2322
        (r2322_facts0 V) 2375
      (r2322_facts10 V) (r2322_cond V) :=
  (((((((((r2322_piece0 L g V).comp (r2322_piece1 L g V)).comp (r2322_piece2 L g V)).comp
                (r2322_piece3 L g V)).comp (r2322_piece4 L g V)).comp (r2322_piece5 L g V)).comp
          (r2322_piece6 L g V)).comp (r2322_piece7 L g V)).comp (r2322_piece8 L g V)).comp
      (r2322_piece9 L g V)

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

theorem r2381_piece0 (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD PTX.Kernels.FlashKdaFwd.kernel PTX.Kernels.FlashKdaFwd.Assumptions.all L g 12 2381
        (r2381_facts0 V) 2393
      (r2381_facts1 V) (scalarCondition (scalarLookup (r2381_facts0 V)) r2381_items0) :=
  scalarRun (steps := r2381_items0)
    ⟨⟨(cert_code% 2381), rfl,
          (fun t ht => ScalarStep.fn_rule (Rules.rule_narrow 2381 t ht))⟩,
     ⟨(cert_code% 2382), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_narrow 2382 t ht))⟩,
     ⟨(cert_code% 2383), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_pack32 2383 t ht))⟩,
     ⟨(cert_code% 2384), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_narrow 2384 t ht))⟩,
     ⟨(cert_code% 2385), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_narrow 2385 t ht))⟩,
     ⟨(cert_code% 2386), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_pack32 2386 t ht))⟩,
     ⟨(cert_code% 2387), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_narrow 2387 t ht))⟩,
     ⟨(cert_code% 2388), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_narrow 2388 t ht))⟩,
     ⟨(cert_code% 2389), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_pack32 2389 t ht))⟩,
     ⟨(cert_code% 2390), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_narrow 2390 t ht))⟩,
     ⟨(cert_code% 2391), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_narrow 2391 t ht))⟩,
     ⟨(cert_code% 2392), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_pack32 2392 t ht))⟩,
     trivial⟩
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)

theorem r2381_piece1 (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD PTX.Kernels.FlashKdaFwd.kernel PTX.Kernels.FlashKdaFwd.Assumptions.all L g 1 2393
        (r2381_facts1 V) 2394
      (r2381_facts2 V) (∃ x, unpackE 32 (scalarLookup (r2381_facts1 V) 1557) = .ok x) :=
  Rules.unpack32_piece (lo := 298) (hi := 299) (a := 1557)
    (cert_code% 2393) rfl rfl (by kernel_rfl) (by kernel_rfl)

theorem r2381_piece2 (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD PTX.Kernels.FlashKdaFwd.kernel PTX.Kernels.FlashKdaFwd.Assumptions.all L g 5 2394
        (r2381_facts2 V) 2399
      (r2381_facts3 V) (scalarCondition (scalarLookup (r2381_facts2 V)) r2381_items2) :=
  scalarRun (steps := r2381_items2)
    ⟨⟨(cert_code% 2394), rfl,
          (fun t ht => ScalarStep.fn_rule (Rules.rule_zext16 2394 t ht))⟩,
     ⟨(cert_code% 2395), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_shl 2395 t ht))⟩,
     ⟨(cert_code% 2396), rfl,
         Rules.rule_sub 2396⟩,
     ⟨(cert_code% 2397), rfl,
         Rules.rule_mul 2397⟩,
     ⟨(cert_code% 2398), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_narrow 2398 t ht))⟩,
     trivial⟩
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)

theorem r2381_piece3 (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD PTX.Kernels.FlashKdaFwd.kernel PTX.Kernels.FlashKdaFwd.Assumptions.all L g 1 2399
        (r2381_facts3 V) 2400
      (r2381_facts4 V) (∃ x, unpackE 32 (scalarLookup (r2381_facts3 V) 1558) = .ok x) :=
  Rules.unpack32_piece (lo := 300) (hi := 301) (a := 1558)
    (cert_code% 2399) rfl rfl (by kernel_rfl) (by kernel_rfl)

theorem r2381_piece4 (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD PTX.Kernels.FlashKdaFwd.kernel PTX.Kernels.FlashKdaFwd.Assumptions.all L g 5 2400
        (r2381_facts4 V) 2405
      (r2381_facts5 V) (scalarCondition (scalarLookup (r2381_facts4 V)) r2381_items4) :=
  scalarRun (steps := r2381_items4)
    ⟨⟨(cert_code% 2400), rfl,
          (fun t ht => ScalarStep.fn_rule (Rules.rule_zext16 2400 t ht))⟩,
     ⟨(cert_code% 2401), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_shl 2401 t ht))⟩,
     ⟨(cert_code% 2402), rfl,
         Rules.rule_sub 2402⟩,
     ⟨(cert_code% 2403), rfl,
         Rules.rule_mul 2403⟩,
     ⟨(cert_code% 2404), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_narrow 2404 t ht))⟩,
     trivial⟩
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)

theorem r2381_piece5 (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD PTX.Kernels.FlashKdaFwd.kernel PTX.Kernels.FlashKdaFwd.Assumptions.all L g 1 2405
        (r2381_facts5 V) 2406
      (r2381_facts6 V) (∃ x, unpackE 32 (scalarLookup (r2381_facts5 V) 1559) = .ok x) :=
  Rules.unpack32_piece (lo := 302) (hi := 303) (a := 1559)
    (cert_code% 2405) rfl rfl (by kernel_rfl) (by kernel_rfl)

theorem r2381_piece6 (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD PTX.Kernels.FlashKdaFwd.kernel PTX.Kernels.FlashKdaFwd.Assumptions.all L g 5 2406
        (r2381_facts6 V) 2411
      (r2381_facts7 V) (scalarCondition (scalarLookup (r2381_facts6 V)) r2381_items6) :=
  scalarRun (steps := r2381_items6)
    ⟨⟨(cert_code% 2406), rfl,
          (fun t ht => ScalarStep.fn_rule (Rules.rule_zext16 2406 t ht))⟩,
     ⟨(cert_code% 2407), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_shl 2407 t ht))⟩,
     ⟨(cert_code% 2408), rfl,
         Rules.rule_sub 2408⟩,
     ⟨(cert_code% 2409), rfl,
         Rules.rule_mul 2409⟩,
     ⟨(cert_code% 2410), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_narrow 2410 t ht))⟩,
     trivial⟩
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)

theorem r2381_piece7 (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD PTX.Kernels.FlashKdaFwd.kernel PTX.Kernels.FlashKdaFwd.Assumptions.all L g 1 2411
        (r2381_facts7 V) 2412
      (r2381_facts8 V) (∃ x, unpackE 32 (scalarLookup (r2381_facts7 V) 1560) = .ok x) :=
  Rules.unpack32_piece (lo := 304) (hi := 305) (a := 1560)
    (cert_code% 2411) rfl rfl (by kernel_rfl) (by kernel_rfl)

theorem r2381_piece8 (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD PTX.Kernels.FlashKdaFwd.kernel PTX.Kernels.FlashKdaFwd.Assumptions.all L g 16 2412
        (r2381_facts8 V) 2428
      (r2381_facts9 V) (scalarCondition (scalarLookup (r2381_facts8 V)) r2381_items8) :=
  scalarRun (steps := r2381_items8)
    ⟨⟨(cert_code% 2412), rfl,
          (fun t ht => ScalarStep.fn_rule (Rules.rule_zext16 2412 t ht))⟩,
     ⟨(cert_code% 2413), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_shl 2413 t ht))⟩,
     ⟨(cert_code% 2414), rfl,
         Rules.rule_sub 2414⟩,
     ⟨(cert_code% 2415), rfl,
         Rules.rule_mul 2415⟩,
     ⟨(cert_code% 2416), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_narrow 2416 t ht))⟩,
     ⟨(cert_code% 2417), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_zext16 2417 t ht))⟩,
     ⟨(cert_code% 2418), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_shl 2418 t ht))⟩,
     ⟨(cert_code% 2419), rfl,
         Rules.rule_sub 2419⟩,
     ⟨(cert_code% 2420), rfl,
         Rules.rule_mul 2420⟩,
     ⟨(cert_code% 2421), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_narrow 2421 t ht))⟩,
     ⟨(cert_code% 2422), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_pack32 2422 t ht))⟩,
     ⟨(cert_code% 2423), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_zext16 2423 t ht))⟩,
     ⟨(cert_code% 2424), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_shl 2424 t ht))⟩,
     ⟨(cert_code% 2425), rfl,
         Rules.rule_sub 2425⟩,
     ⟨(cert_code% 2426), rfl,
         Rules.rule_mul 2426⟩,
     ⟨(cert_code% 2427), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_narrow 2427 t ht))⟩,
     trivial⟩
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)

theorem r2381_piece9 (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD PTX.Kernels.FlashKdaFwd.kernel PTX.Kernels.FlashKdaFwd.Assumptions.all L g 13 2428
        (r2381_facts9 V) 2441
      (r2381_facts10 V) (scalarCondition (scalarLookup (r2381_facts9 V)) r2381_items9) :=
  scalarRun (steps := r2381_items9)
    ⟨⟨(cert_code% 2428), rfl,
          (fun t ht => ScalarStep.fn_rule (Rules.rule_pack32 2428 t ht))⟩,
     ⟨(cert_code% 2429), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_zext16 2429 t ht))⟩,
     ⟨(cert_code% 2430), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_shl 2430 t ht))⟩,
     ⟨(cert_code% 2431), rfl,
         Rules.rule_sub 2431⟩,
     ⟨(cert_code% 2432), rfl,
         Rules.rule_mul 2432⟩,
     ⟨(cert_code% 2433), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_narrow 2433 t ht))⟩,
     ⟨(cert_code% 2434), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_pack32 2434 t ht))⟩,
     ⟨(cert_code% 2435), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_zext16 2435 t ht))⟩,
     ⟨(cert_code% 2436), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_shl 2436 t ht))⟩,
     ⟨(cert_code% 2437), rfl,
         Rules.rule_sub 2437⟩,
     ⟨(cert_code% 2438), rfl,
         Rules.rule_mul 2438⟩,
     ⟨(cert_code% 2439), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_narrow 2439 t ht))⟩,
     ⟨(cert_code% 2440), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_pack32 2440 t ht))⟩,
     trivial⟩
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)

theorem r2381_run (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD PTX.Kernels.FlashKdaFwd.kernel PTX.Kernels.FlashKdaFwd.Assumptions.all L g 60 2381
        (r2381_facts0 V) 2441
      (r2381_facts10 V) (r2381_cond V) :=
  (((((((((r2381_piece0 L g V).comp (r2381_piece1 L g V)).comp (r2381_piece2 L g V)).comp
                (r2381_piece3 L g V)).comp (r2381_piece4 L g V)).comp (r2381_piece5 L g V)).comp
          (r2381_piece6 L g V)).comp (r2381_piece7 L g V)).comp (r2381_piece8 L g V)).comp
      (r2381_piece9 L g V)

theorem r2447_piece0 (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD PTX.Kernels.FlashKdaFwd.kernel PTX.Kernels.FlashKdaFwd.Assumptions.all L g 12 2447
        (r2447_facts0 V) 2459
      (r2447_facts1 V) (scalarCondition (scalarLookup (r2447_facts0 V)) r2447_items0) :=
  scalarRun (steps := r2447_items0)
    ⟨⟨(cert_code% 2447), rfl,
          (fun t ht => ScalarStep.fn_rule (Rules.rule_narrow 2447 t ht))⟩,
     ⟨(cert_code% 2448), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_narrow 2448 t ht))⟩,
     ⟨(cert_code% 2449), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_pack32 2449 t ht))⟩,
     ⟨(cert_code% 2450), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_narrow 2450 t ht))⟩,
     ⟨(cert_code% 2451), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_narrow 2451 t ht))⟩,
     ⟨(cert_code% 2452), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_pack32 2452 t ht))⟩,
     ⟨(cert_code% 2453), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_narrow 2453 t ht))⟩,
     ⟨(cert_code% 2454), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_narrow 2454 t ht))⟩,
     ⟨(cert_code% 2455), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_pack32 2455 t ht))⟩,
     ⟨(cert_code% 2456), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_narrow 2456 t ht))⟩,
     ⟨(cert_code% 2457), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_narrow 2457 t ht))⟩,
     ⟨(cert_code% 2458), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_pack32 2458 t ht))⟩,
     trivial⟩
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)

theorem r2447_run (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD PTX.Kernels.FlashKdaFwd.kernel PTX.Kernels.FlashKdaFwd.Assumptions.all L g 12 2447
        (r2447_facts0 V) 2459
      (r2447_facts1 V) (r2447_cond V) :=
  r2447_piece0 L g V

theorem r2467_piece0 (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD PTX.Kernels.FlashKdaFwd.kernel PTX.Kernels.FlashKdaFwd.Assumptions.all L g 12 2467
        (r2467_facts0 V) 2479
      (r2467_facts1 V) (scalarCondition (scalarLookup (r2467_facts0 V)) r2467_items0) :=
  scalarRun (steps := r2467_items0)
    ⟨⟨(cert_code% 2467), rfl,
          (fun t ht => ScalarStep.fn_rule (Rules.rule_narrow 2467 t ht))⟩,
     ⟨(cert_code% 2468), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_narrow 2468 t ht))⟩,
     ⟨(cert_code% 2469), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_pack32 2469 t ht))⟩,
     ⟨(cert_code% 2470), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_narrow 2470 t ht))⟩,
     ⟨(cert_code% 2471), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_narrow 2471 t ht))⟩,
     ⟨(cert_code% 2472), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_pack32 2472 t ht))⟩,
     ⟨(cert_code% 2473), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_narrow 2473 t ht))⟩,
     ⟨(cert_code% 2474), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_narrow 2474 t ht))⟩,
     ⟨(cert_code% 2475), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_pack32 2475 t ht))⟩,
     ⟨(cert_code% 2476), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_narrow 2476 t ht))⟩,
     ⟨(cert_code% 2477), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_narrow 2477 t ht))⟩,
     ⟨(cert_code% 2478), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_pack32 2478 t ht))⟩,
     trivial⟩
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)

theorem r2467_run (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD PTX.Kernels.FlashKdaFwd.kernel PTX.Kernels.FlashKdaFwd.Assumptions.all L g 12 2467
        (r2467_facts0 V) 2479
      (r2467_facts1 V) (r2467_cond V) :=
  r2467_piece0 L g V

theorem r2485_piece0 (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD PTX.Kernels.FlashKdaFwd.kernel PTX.Kernels.FlashKdaFwd.Assumptions.all L g 12 2485
        (r2485_facts0 V) 2497
      (r2485_facts1 V) (scalarCondition (scalarLookup (r2485_facts0 V)) r2485_items0) :=
  scalarRun (steps := r2485_items0)
    ⟨⟨(cert_code% 2485), rfl,
          (fun t ht => ScalarStep.fn_rule (Rules.rule_narrow 2485 t ht))⟩,
     ⟨(cert_code% 2486), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_narrow 2486 t ht))⟩,
     ⟨(cert_code% 2487), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_pack32 2487 t ht))⟩,
     ⟨(cert_code% 2488), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_narrow 2488 t ht))⟩,
     ⟨(cert_code% 2489), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_narrow 2489 t ht))⟩,
     ⟨(cert_code% 2490), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_pack32 2490 t ht))⟩,
     ⟨(cert_code% 2491), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_narrow 2491 t ht))⟩,
     ⟨(cert_code% 2492), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_narrow 2492 t ht))⟩,
     ⟨(cert_code% 2493), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_pack32 2493 t ht))⟩,
     ⟨(cert_code% 2494), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_narrow 2494 t ht))⟩,
     ⟨(cert_code% 2495), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_narrow 2495 t ht))⟩,
     ⟨(cert_code% 2496), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_pack32 2496 t ht))⟩,
     trivial⟩
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)

theorem r2485_run (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD PTX.Kernels.FlashKdaFwd.kernel PTX.Kernels.FlashKdaFwd.Assumptions.all L g 12 2485
        (r2485_facts0 V) 2497
      (r2485_facts1 V) (r2485_cond V) :=
  r2485_piece0 L g V

theorem r2523_piece0 (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD PTX.Kernels.FlashKdaFwd.kernel PTX.Kernels.FlashKdaFwd.Assumptions.all L g 16 2523
        (r2523_facts0 V) 2539
      (r2523_facts1 V) (scalarCondition (scalarLookup (r2523_facts0 V)) r2523_items0) :=
  scalarRun (steps := r2523_items0)
    ⟨⟨(cert_code% 2523), rfl,
          (fun t ht => ScalarStep.fn_rule (Rules.rule_fma 2523 t ht))⟩,
     ⟨(cert_code% 2524), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_narrow 2524 t ht))⟩,
     ⟨(cert_code% 2525), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_fma 2525 t ht))⟩,
     ⟨(cert_code% 2526), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_narrow 2526 t ht))⟩,
     ⟨(cert_code% 2527), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_pack32 2527 t ht))⟩,
     ⟨(cert_code% 2528), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_fma 2528 t ht))⟩,
     ⟨(cert_code% 2529), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_narrow 2529 t ht))⟩,
     ⟨(cert_code% 2530), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_fma 2530 t ht))⟩,
     ⟨(cert_code% 2531), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_narrow 2531 t ht))⟩,
     ⟨(cert_code% 2532), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_pack32 2532 t ht))⟩,
     ⟨(cert_code% 2533), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_fma 2533 t ht))⟩,
     ⟨(cert_code% 2534), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_narrow 2534 t ht))⟩,
     ⟨(cert_code% 2535), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_fma 2535 t ht))⟩,
     ⟨(cert_code% 2536), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_narrow 2536 t ht))⟩,
     ⟨(cert_code% 2537), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_pack32 2537 t ht))⟩,
     ⟨(cert_code% 2538), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_fma 2538 t ht))⟩,
     trivial⟩
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)

theorem r2523_piece1 (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD PTX.Kernels.FlashKdaFwd.kernel PTX.Kernels.FlashKdaFwd.Assumptions.all L g 4 2539
        (r2523_facts1 V) 2543
      (r2523_facts2 V) (scalarCondition (scalarLookup (r2523_facts1 V)) r2523_items1) :=
  scalarRun (steps := r2523_items1)
    ⟨⟨(cert_code% 2539), rfl,
          (fun t ht => ScalarStep.fn_rule (Rules.rule_narrow 2539 t ht))⟩,
     ⟨(cert_code% 2540), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_fma 2540 t ht))⟩,
     ⟨(cert_code% 2541), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_narrow 2541 t ht))⟩,
     ⟨(cert_code% 2542), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_pack32 2542 t ht))⟩,
     trivial⟩
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)

theorem r2523_run (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD PTX.Kernels.FlashKdaFwd.kernel PTX.Kernels.FlashKdaFwd.Assumptions.all L g 20 2523
        (r2523_facts0 V) 2543
      (r2523_facts2 V) (r2523_cond V) :=
  (r2523_piece0 L g V).comp (r2523_piece1 L g V)

theorem r2544_piece0 (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD PTX.Kernels.FlashKdaFwd.kernel PTX.Kernels.FlashKdaFwd.Assumptions.all L g 16 2544
        (r2544_facts0 V) 2560
      (r2544_facts1 V) (scalarCondition (scalarLookup (r2544_facts0 V)) r2544_items0) :=
  scalarRun (steps := r2544_items0)
    ⟨⟨(cert_code% 2544), rfl,
          (fun t ht => ScalarStep.fn_rule (Rules.rule_fma 2544 t ht))⟩,
     ⟨(cert_code% 2545), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_narrow 2545 t ht))⟩,
     ⟨(cert_code% 2546), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_fma 2546 t ht))⟩,
     ⟨(cert_code% 2547), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_narrow 2547 t ht))⟩,
     ⟨(cert_code% 2548), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_pack32 2548 t ht))⟩,
     ⟨(cert_code% 2549), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_fma 2549 t ht))⟩,
     ⟨(cert_code% 2550), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_narrow 2550 t ht))⟩,
     ⟨(cert_code% 2551), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_fma 2551 t ht))⟩,
     ⟨(cert_code% 2552), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_narrow 2552 t ht))⟩,
     ⟨(cert_code% 2553), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_pack32 2553 t ht))⟩,
     ⟨(cert_code% 2554), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_fma 2554 t ht))⟩,
     ⟨(cert_code% 2555), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_narrow 2555 t ht))⟩,
     ⟨(cert_code% 2556), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_fma 2556 t ht))⟩,
     ⟨(cert_code% 2557), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_narrow 2557 t ht))⟩,
     ⟨(cert_code% 2558), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_pack32 2558 t ht))⟩,
     ⟨(cert_code% 2559), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_fma 2559 t ht))⟩,
     trivial⟩
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)

theorem r2544_piece1 (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD PTX.Kernels.FlashKdaFwd.kernel PTX.Kernels.FlashKdaFwd.Assumptions.all L g 4 2560
        (r2544_facts1 V) 2564
      (r2544_facts2 V) (scalarCondition (scalarLookup (r2544_facts1 V)) r2544_items1) :=
  scalarRun (steps := r2544_items1)
    ⟨⟨(cert_code% 2560), rfl,
          (fun t ht => ScalarStep.fn_rule (Rules.rule_narrow 2560 t ht))⟩,
     ⟨(cert_code% 2561), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_fma 2561 t ht))⟩,
     ⟨(cert_code% 2562), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_narrow 2562 t ht))⟩,
     ⟨(cert_code% 2563), rfl,
         (fun t ht => ScalarStep.fn_rule (Rules.rule_pack32 2563 t ht))⟩,
     trivial⟩
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)

theorem r2544_run (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD PTX.Kernels.FlashKdaFwd.kernel PTX.Kernels.FlashKdaFwd.Assumptions.all L g 20 2544
        (r2544_facts0 V) 2564
      (r2544_facts2 V) (r2544_cond V) :=
  (r2544_piece0 L g V).comp (r2544_piece1 L g V)

end

end PTX.Kernels.FlashKdaFwd.Proof.Thread.Run

end
end
