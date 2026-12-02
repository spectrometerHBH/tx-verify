-- SPDX-License-Identifier: Apache-2.0
module

import Tactics.KernelRfl
public import Kernels.FlashAttn4Fwd.Proof.Ref.SoftmaxV5Common
import Kernels.FlashAttn4Fwd.Proof.Cert.Shard2
import Kernels.FlashAttn4Fwd.Proof.Cert.Shard3
import Kernels.FlashAttn4Fwd.Proof.Cert.Shard4
import Kernels.FlashAttn4Fwd.Proof.Cert.Shard5
import Kernels.FlashAttn4Fwd.Proof.Cert.Shard6
import Kernels.FlashAttn4Fwd.Proof.Cert.Shard7
import Kernels.FlashAttn4Fwd.Proof.Cert.Shard9
import Lemmas.V5.Cert.ShardLookup
import Lemmas.V5.SiteStep.Sync
import Lemmas.V5.SiteStep.Tc
import Lemmas.V5.SiteStep.Tma
import Lemmas.V5.SiteStep.Mem
import Tactics.PccClose


public section

/-! # Probability unpack and store transitions of the softmax warps -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof.Softmax
open PTX PTX.Proof PTX.V5 PTX.V5.Core PTX.V5.Cert PTX.V5.Step

noncomputable section
set_option maxRecDepth 100000
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false

variable {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat}
/-! ## 11. The unpacks between the stores -/

/-- The packs a store's sources are split from, and the store's sources. -/
@[expose] def cvtTbl (L : Launch) (lp : Bool) (d : D) (c : Fin 4) : List (Nat × Value) :=
  (List.range 8).map fun m => (rCvt lp c m, cvtPackV L lp d (8 * c.val + m))
@[expose] def stTbl (L : Launch) (lp : Bool) (d : D) (c : Fin 4) : List (Nat × Value) :=
  (List.range 16).map fun k => (rSt lp c k, stV L lp d c.val k)

theorem range8 : List.range 8 = [0, 1, 2, 3, 4, 5, 6, 7] := rfl
theorem range16 : List.range 16 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] := rfl

theorem cvtPack_ok (L : Launch) (lp : Bool) (d : D) (q : Nat) : UnpackOk (cvtPackV L lp d q) :=
  unpackOk_join (cvtV_bytes _ _) (cvtV_bytes _ _) (cvtV_ns _ _)
theorem cvtPackV_bytes (L : Launch) (lp : Bool) (d : D) (q : Nat) :
    (cvtPackV L lp d q).bytes = 8 := (cvtPack_ok L lp d q).1
theorem cvtPackV_fst (L : Launch) (lp : Bool) (d : D) (q : Nat) :
    (splitValue 64 (cvtPackV L lp d q)).1.bytes = 4 := (cvtPack_ok L lp d q).2.1
theorem cvtPackV_snd (L : Launch) (lp : Bool) (d : D) (q : Nat) :
    (splitValue 64 (cvtPackV L lp d q)).2.bytes = 4 := (cvtPack_ok L lp d q).2.2

theorem regs_pk_01 : rSt false 1 0 = 1937 ∧ rSt false 1 1 = 1938 ∧ rSt false 1 2 = 1931 ∧
    rSt false 1 3 = 1932 ∧ rSt false 1 4 = 1929 ∧ rSt false 1 5 = 1930 ∧ rSt false 1 6 = 1935 ∧
    rSt false 1 7 = 1936 ∧ rSt false 1 8 = 1923 ∧ rSt false 1 9 = 1924 ∧ rSt false 1 10 = 1933 ∧
    rSt false 1 11 = 1934 ∧ rSt false 1 12 = 1927 ∧ rSt false 1 13 = 1928 ∧ rSt false 1 14 = 1925 ∧
    rSt false 1 15 = 1926 ∧ rCvt false 1 0 = 4297 ∧ rCvt false 1 1 = 4293 ∧ rCvt false 1 2 = 4294 ∧
    rCvt false 1 3 = 4298 ∧ rCvt false 1 4 = 4292 ∧ rCvt false 1 5 = 4299 ∧ rCvt false 1 6 = 4295 ∧
    rCvt false 1 7 = 4296 := by
  decide +kernel

theorem regs_pk_02 : rSt false 2 0 = 1953 ∧ rSt false 2 1 = 1954 ∧ rSt false 2 2 = 1947 ∧
    rSt false 2 3 = 1948 ∧ rSt false 2 4 = 1945 ∧ rSt false 2 5 = 1946 ∧ rSt false 2 6 = 1951 ∧
    rSt false 2 7 = 1952 ∧ rSt false 2 8 = 1939 ∧ rSt false 2 9 = 1940 ∧ rSt false 2 10 = 1949 ∧
    rSt false 2 11 = 1950 ∧ rSt false 2 12 = 1943 ∧ rSt false 2 13 = 1944 ∧ rSt false 2 14 = 1941 ∧
    rSt false 2 15 = 1942 ∧ rCvt false 2 0 = 4347 ∧ rCvt false 2 1 = 4343 ∧ rCvt false 2 2 = 4344 ∧
    rCvt false 2 3 = 4348 ∧ rCvt false 2 4 = 4342 ∧ rCvt false 2 5 = 4349 ∧ rCvt false 2 6 = 4345 ∧
    rCvt false 2 7 = 4346 := by
  decide +kernel

theorem regs_pk_03 : rSt false 3 0 = 1970 ∧ rSt false 3 1 = 1971 ∧ rSt false 3 2 = 1968 ∧
    rSt false 3 3 = 1969 ∧ rSt false 3 4 = 1966 ∧ rSt false 3 5 = 1967 ∧ rSt false 3 6 = 1964 ∧
    rSt false 3 7 = 1965 ∧ rSt false 3 8 = 1962 ∧ rSt false 3 9 = 1963 ∧ rSt false 3 10 = 1960 ∧
    rSt false 3 11 = 1961 ∧ rSt false 3 12 = 1958 ∧ rSt false 3 13 = 1959 ∧ rSt false 3 14 = 1956 ∧
    rSt false 3 15 = 1957 ∧ rCvt false 3 0 = 4350 ∧ rCvt false 3 1 = 4351 ∧ rCvt false 3 2 = 4352 ∧
    rCvt false 3 3 = 4353 ∧ rCvt false 3 4 = 4354 ∧ rCvt false 3 5 = 4355 ∧ rCvt false 3 6 = 4356 ∧
    rCvt false 3 7 = 4357 := by
  decide +kernel

theorem regs_pk_11 : rSt true 1 0 = 2650 ∧ rSt true 1 1 = 2651 ∧ rSt true 1 2 = 2644 ∧
    rSt true 1 3 = 2645 ∧ rSt true 1 4 = 2642 ∧ rSt true 1 5 = 2643 ∧ rSt true 1 6 = 2648 ∧
    rSt true 1 7 = 2649 ∧ rSt true 1 8 = 2636 ∧ rSt true 1 9 = 2637 ∧ rSt true 1 10 = 2646 ∧
    rSt true 1 11 = 2647 ∧ rSt true 1 12 = 2640 ∧ rSt true 1 13 = 2641 ∧ rSt true 1 14 = 2638 ∧
    rSt true 1 15 = 2639 ∧ rCvt true 1 0 = 4615 ∧ rCvt true 1 1 = 4611 ∧ rCvt true 1 2 = 4612 ∧
    rCvt true 1 3 = 4616 ∧ rCvt true 1 4 = 4610 ∧ rCvt true 1 5 = 4617 ∧ rCvt true 1 6 = 4613 ∧
    rCvt true 1 7 = 4614 := by
  decide +kernel

theorem regs_pk_12 : rSt true 2 0 = 2666 ∧ rSt true 2 1 = 2667 ∧ rSt true 2 2 = 2660 ∧
    rSt true 2 3 = 2661 ∧ rSt true 2 4 = 2658 ∧ rSt true 2 5 = 2659 ∧ rSt true 2 6 = 2664 ∧
    rSt true 2 7 = 2665 ∧ rSt true 2 8 = 2652 ∧ rSt true 2 9 = 2653 ∧ rSt true 2 10 = 2662 ∧
    rSt true 2 11 = 2663 ∧ rSt true 2 12 = 2656 ∧ rSt true 2 13 = 2657 ∧ rSt true 2 14 = 2654 ∧
    rSt true 2 15 = 2655 ∧ rCvt true 2 0 = 4665 ∧ rCvt true 2 1 = 4661 ∧ rCvt true 2 2 = 4662 ∧
    rCvt true 2 3 = 4666 ∧ rCvt true 2 4 = 4660 ∧ rCvt true 2 5 = 4667 ∧ rCvt true 2 6 = 4663 ∧
    rCvt true 2 7 = 4664 := by
  decide +kernel

theorem regs_pk_13 : rSt true 3 0 = 2683 ∧ rSt true 3 1 = 2684 ∧ rSt true 3 2 = 2681 ∧
    rSt true 3 3 = 2682 ∧ rSt true 3 4 = 2679 ∧ rSt true 3 5 = 2680 ∧ rSt true 3 6 = 2677 ∧
    rSt true 3 7 = 2678 ∧ rSt true 3 8 = 2675 ∧ rSt true 3 9 = 2676 ∧ rSt true 3 10 = 2673 ∧
    rSt true 3 11 = 2674 ∧ rSt true 3 12 = 2671 ∧ rSt true 3 13 = 2672 ∧ rSt true 3 14 = 2669 ∧
    rSt true 3 15 = 2670 ∧ rCvt true 3 0 = 4668 ∧ rCvt true 3 1 = 4669 ∧ rCvt true 3 2 = 4670 ∧
    rCvt true 3 3 = 4671 ∧ rCvt true 3 4 = 4672 ∧ rCvt true 3 5 = 4673 ∧ rCvt true 3 6 = 4674 ∧
    rCvt true 3 7 = 4675 := by
  decide +kernel

/-- One unpack of a pack the unpack accepts, as a piece. -/
theorem seg_unpack {pc lo hi a : Nat} {F : List (Nat × Value)} {v : Value}
    (hc : slook pc = some ⟨none, .move ⟨.unpack, .int .b 64, [some lo, some hi], [.reg a]⟩⟩)
    (hs : pc ∉ Correction.segPcs) (ha : (a, v) ∈ F) (hok : UnpackOk v)
    (hlo : lo ∉ F.map Prod.fst) (hhi : hi ∉ F.map Prod.fst) (hlh : lo ≠ hi)
    (hw : pathW [pc] = [lo, hi]) :
    Seg L g pc [pc] F (pc + 1) ((hi, (splitValue 64 v).2) :: (lo, (splitValue 64 v).1) :: F) := by
  intro regs cf hF
  have hx := exec_unpack (A := asms) (L := L) (g := g) (t := ⟨pc, regs, cf, 0, [], none⟩)
    (lo := lo) (hi := hi)
    (fun x hx L' g' t' ht' => Correction.asms_plain.noSeg x hx L' g' t' (ht' ▸ hs)) (holds_mem hF
        ha)
    (fun x hx => asms_localRule_none rfl rfl x hx)
  simp only [hok.1, hok.2.1, hok.2.2, and_self, ↓reduceIte] at hx
  refine ⟨PTX.next (setReg (setReg ⟨pc, regs, cf, 0, [], none⟩ lo (splitValue 64 v).1) hi
    (splitValue 64 v).2), ?_, rfl, rfl, rfl, rfl, ⟨?_, ?_, holds_frame hF fun r hr => ?_⟩, fun r
        hr _ => ?_⟩
  · simp only [spath, List.map, hc, Option.getD_some]
    exact execPath_step rfl (execInstr_unguarded rfl rfl hx) rfl
  · simp [PTX.next, setReg]
  · simp [PTX.next, setReg, hlh]
  · have h1 : r ≠ lo := fun h => hlo (h ▸ hr)
    have h2 : r ≠ hi := fun h => hhi (h ▸ hr)
    simp [PTX.next, setReg, h1, h2]
  · rw [hw] at hr
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    simp [PTX.next, setReg, hr.1, hr.2]

theorem cvtTbl_mem (L : Launch) (lp : Bool) (d : D) (c : Fin 4) {m : Nat} (hm : m < 8) :
    (rCvt lp c m, cvtPackV L lp d (8 * c.val + m)) ∈ cvtTbl L lp d c :=
  List.mem_map.mpr ⟨m, List.mem_range.mpr hm, rfl⟩

/-- The instruction at `pc` is `mov.b64 {lo, hi}, a`. -/
def isUnpack (pc lo hi a : Nat) : Bool :=
  match slook pc with
  | some ⟨none, .move ⟨.unpack, .int .b 64, [some lo', some hi'], [.reg a']⟩⟩ =>
    lo' == lo && hi' == hi && a' == a
  | _ => false

theorem isUnpack_spec {pc lo hi a : Nat} (h : isUnpack pc lo hi a = true) :
    slook pc = some ⟨none, .move ⟨.unpack, .int .b 64, [some lo, some hi], [.reg a]⟩⟩ := by
  unfold isUnpack at h
  split at h
  · rename_i lo' hi' a' hc
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
    exact hc
  · cases h

theorem pathW_unpack {pc lo hi a : Nat} (h : isUnpack pc lo hi a = true) :
    pathW [pc] = [lo, hi] := by
  simp [pathW, spath, isUnpack_spec h, instrWrites, opWrites]

/-- The registers a run of unpacks writes, the last first. -/
def unpOut (V : Nat → Value) : List (Nat × Nat × Nat) → List (Nat × Value)
  | [] => []
  | (lo, hi, a) :: us => unpOut V us ++ [(hi, (splitValue 64 (V a)).2), (lo, (splitValue 64 (V
      a)).1)]

/-- The conditions of a run of unpacks from `pc` (checked by the kernel): each instruction is
its unpack off the segment sites, its destinations are fresh, its source is not an earlier
destination. -/
def unpOk (keys : List Nat) : Nat → List (Nat × Nat × Nat) → Bool
  | _, [] => true
  | pc, (lo, hi, a) :: us => isUnpack pc lo hi a && !Correction.segPcs.contains pc &&
      !keys.contains lo && !keys.contains hi && lo != hi &&
      us.all (fun u => u.2.2 != lo && u.2.2 != hi) && unpOk (hi :: lo :: keys) (pc + 1) us

theorem seg_unpacks {V : Nat → Value} : ∀ (us : List (Nat × Nat × Nat)) (pc : Nat)
    (F : List (Nat × Value)), unpOk (F.map Prod.fst) pc us = true →
    (∀ u ∈ us, (u.2.2, V u.2.2) ∈ F ∧ UnpackOk (V u.2.2)) →
    Seg L g pc (List.range' pc us.length) F (pc + us.length) (unpOut V us ++ F)
  | [], pc, F, _, _ => fun regs cf hF =>
    ⟨⟨pc, regs, cf, 0, [], none⟩, rfl, rfl, rfl, rfl, rfl, hF, fun _ _ _ => rfl⟩
  | (lo, hi, a) :: us, pc, F, hok, hs => by
    simp only [unpOk, Bool.and_eq_true, Bool.not_eq_true', bne_iff_ne, ne_eq,
      List.all_eq_true] at hok
    obtain ⟨⟨⟨⟨⟨⟨hu, hseg⟩, hlo⟩, hhi⟩, hlh⟩, hsrc⟩, hrest⟩ := hok
    obtain ⟨ha, hok1⟩ := hs (lo, hi, a) List.mem_cons_self
    have h1 : Seg L g pc [pc] F (pc + 1)
        ((hi, (splitValue 64 (V a)).2) :: (lo, (splitValue 64 (V a)).1) :: F) :=
      seg_unpack (isUnpack_spec hu) (fun hm => by rw [List.contains_iff_mem.mpr hm] at hseg; cases
          hseg)
        ha hok1 (fun hm => by rw [List.contains_iff_mem.mpr hm] at hlo; cases hlo)
        (fun hm => by rw [List.contains_iff_mem.mpr hm] at hhi; cases hhi) hlh (pathW_unpack hu)
    have h2 := seg_unpacks us (pc + 1)
      ((hi, (splitValue 64 (V a)).2) :: (lo, (splitValue 64 (V a)).1) :: F)
      (by simpa using hrest) (fun u hu' => by
        obtain ⟨hm, hk⟩ := hs u (List.mem_cons_of_mem _ hu')
        exact ⟨List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm), hk⟩)
    have h3 := h1.comp h2 (fun r hr hw => by
      simp only [List.map_cons, List.mem_cons] at hr
      rw [pathW_unpack hu] at hw
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hw
      rcases hr with rfl | rfl | hr
      · exact absurd rfl hw.2
      · exact absurd rfl hw.1
      · exact hr)
    simp only [List.length_cons, unpOut, List.append_assoc, List.cons_append, List.nil_append]
    rw [show pc + (us.length + 1) = pc + 1 + us.length by omega]
    exact h3

/-- The unpacks before store `1`. -/
abbrev unpList01 : List (Nat × Nat × Nat) :=
  [(rSt false 1 8, rSt false 1 9, rCvt false 1 4),
        (rSt false 1 14, rSt false 1 15, rCvt false 1 7),
        (rSt false 1 12, rSt false 1 13, rCvt false 1 6),
        (rSt false 1 4, rSt false 1 5, rCvt false 1 2),
        (rSt false 1 2, rSt false 1 3, rCvt false 1 1),
        (rSt false 1 10, rSt false 1 11, rCvt false 1 5),
        (rSt false 1 6, rSt false 1 7, rCvt false 1 3),
        (rSt false 1 0, rSt false 1 1, rCvt false 1 0)]

theorem unpacks_01 (i tt : Nat) (w : Nat → Value) (m l : Value) :
    Seg L g 2530 (List.range' 2530 8)
      (cvtTbl L false ⟨.pst false 0, i, tt, w, m, l⟩ 1 ++ regTbl L g ⟨.pst false 0, i, tt, w, m,
          l⟩) 2538
      (stTbl L false ⟨.pst false 0, i, tt, w, m, l⟩ 1 ++ regTbl L g ⟨.pst false 1, i, tt, w, m,
          l⟩) := by
  have h := seg_unpacks (L := L) (g := g)
    (V := fun r => ((cvtTbl L false ⟨.pst false 0, i, tt, w, m, l⟩ 1).lookup r).getD (b32 0))
    unpList01 2530 (cvtTbl L false ⟨.pst false 0, i, tt, w, m, l⟩ 1 ++ regTbl L g ⟨.pst false 0,
        i, tt, w, m, l⟩) (by
      simp only [cvtTbl, range8, List.map_cons, List.map_nil]
      tbl_regs'
      simp only [regs_pk_01]
      kernel_rfl) (by
      intro u hu
      simp only [unpList01, List.mem_cons, List.not_mem_nil, or_false] at hu
      simp only [cvtTbl, range8, List.map_cons, List.map_nil]
      rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        (simp only [regs_pk_01]
         simp only [List.lookup, Nat.reduceBEq, Option.getD_some]
         exact ⟨by simp, cvtPack_ok _ _ _ _⟩))
  refine Seg.mono h (fun _ h => h) ?_
  simp only [unpOut, stTbl, range16, List.map_cons, List.map_nil, stV, cvtTbl,
    range8, List.nil_append, List.cons_append]
  tbl_regs'
  simp only [regs_pk_01]
  simp only [List.lookup, Nat.reduceBEq, Option.getD_some]
  sub_ok

/-- The unpacks before store `2`. -/
abbrev unpList02 : List (Nat × Nat × Nat) :=
  [(rSt false 2 8, rSt false 2 9, rCvt false 2 4),
        (rSt false 2 14, rSt false 2 15, rCvt false 2 7),
        (rSt false 2 12, rSt false 2 13, rCvt false 2 6),
        (rSt false 2 4, rSt false 2 5, rCvt false 2 2),
        (rSt false 2 2, rSt false 2 3, rCvt false 2 1),
        (rSt false 2 10, rSt false 2 11, rCvt false 2 5),
        (rSt false 2 6, rSt false 2 7, rCvt false 2 3),
        (rSt false 2 0, rSt false 2 1, rCvt false 2 0)]

theorem unpacks_02 (i tt : Nat) (w : Nat → Value) (m l : Value) :
    Seg L g 2539 (List.range' 2539 8)
      (cvtTbl L false ⟨.pst false 1, i, tt, w, m, l⟩ 2 ++ regTbl L g ⟨.pst false 1, i, tt, w, m,
          l⟩) 2547
      (stTbl L false ⟨.pst false 1, i, tt, w, m, l⟩ 2 ++ regTbl L g ⟨.pst false 2, i, tt, w, m,
          l⟩) := by
  have h := seg_unpacks (L := L) (g := g)
    (V := fun r => ((cvtTbl L false ⟨.pst false 1, i, tt, w, m, l⟩ 2).lookup r).getD (b32 0))
    unpList02 2539 (cvtTbl L false ⟨.pst false 1, i, tt, w, m, l⟩ 2 ++ regTbl L g ⟨.pst false 1,
        i, tt, w, m, l⟩) (by
      simp only [cvtTbl, range8, List.map_cons, List.map_nil]
      tbl_regs'
      simp only [regs_pk_02]
      kernel_rfl) (by
      intro u hu
      simp only [unpList02, List.mem_cons, List.not_mem_nil, or_false] at hu
      simp only [cvtTbl, range8, List.map_cons, List.map_nil]
      rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        (simp only [regs_pk_02]
         simp only [List.lookup, Nat.reduceBEq, Option.getD_some]
         exact ⟨by simp, cvtPack_ok _ _ _ _⟩))
  refine Seg.mono h (fun _ h => h) ?_
  simp only [unpOut, stTbl, range16, List.map_cons, List.map_nil, stV, cvtTbl,
    range8, List.nil_append, List.cons_append]
  tbl_regs'
  simp only [regs_pk_02]
  simp only [List.lookup, Nat.reduceBEq, Option.getD_some]
  sub_ok

/-- The unpacks before store `3`. -/
abbrev unpList03 : List (Nat × Nat × Nat) :=
  [(rSt false 3 14, rSt false 3 15, rCvt false 3 7),
        (rSt false 3 12, rSt false 3 13, rCvt false 3 6),
        (rSt false 3 10, rSt false 3 11, rCvt false 3 5),
        (rSt false 3 8, rSt false 3 9, rCvt false 3 4),
        (rSt false 3 6, rSt false 3 7, rCvt false 3 3),
        (rSt false 3 4, rSt false 3 5, rCvt false 3 2),
        (rSt false 3 2, rSt false 3 3, rCvt false 3 1),
        (rSt false 3 0, rSt false 3 1, rCvt false 3 0)]

theorem unpacks_03 (i tt : Nat) (w : Nat → Value) (m l : Value) :
    Seg L g 2551 (List.range' 2551 8)
      (cvtTbl L false ⟨.pArr false, i, tt, w, m, l⟩ 3 ++ regTbl L g ⟨.pArr false, i, tt, w, m, l⟩)
          2559
      (stTbl L false ⟨.pArr false, i, tt, w, m, l⟩ 3 ++ regTbl L g ⟨.pst false 3, i, tt, w, m, l⟩)
          := by
  have h := seg_unpacks (L := L) (g := g)
    (V := fun r => ((cvtTbl L false ⟨.pArr false, i, tt, w, m, l⟩ 3).lookup r).getD (b32 0))
    unpList03 2551 (cvtTbl L false ⟨.pArr false, i, tt, w, m, l⟩ 3 ++ regTbl L g ⟨.pArr false, i,
        tt, w, m, l⟩) (by
      simp only [cvtTbl, range8, List.map_cons, List.map_nil]
      tbl_regs'
      simp only [regs_pk_03]
      kernel_rfl) (by
      intro u hu
      simp only [unpList03, List.mem_cons, List.not_mem_nil, or_false] at hu
      simp only [cvtTbl, range8, List.map_cons, List.map_nil]
      rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        (simp only [regs_pk_03]
         simp only [List.lookup, Nat.reduceBEq, Option.getD_some]
         exact ⟨by simp, cvtPack_ok _ _ _ _⟩))
  refine Seg.mono h (fun _ h => h) ?_
  simp only [unpOut, stTbl, range16, List.map_cons, List.map_nil, stV, cvtTbl,
    range8, List.nil_append, List.cons_append]
  tbl_regs'
  simp only [regs_pk_03]
  simp only [List.lookup, Nat.reduceBEq, Option.getD_some]
  sub_ok

/-- The unpacks before store `1`. -/
abbrev unpList11 : List (Nat × Nat × Nat) :=
  [(rSt true 1 8, rSt true 1 9, rCvt true 1 4),
        (rSt true 1 14, rSt true 1 15, rCvt true 1 7),
        (rSt true 1 12, rSt true 1 13, rCvt true 1 6),
        (rSt true 1 4, rSt true 1 5, rCvt true 1 2), (rSt true 1 2, rSt true 1 3, rCvt true 1 1),
        (rSt true 1 10, rSt true 1 11, rCvt true 1 5),
        (rSt true 1 6, rSt true 1 7, rCvt true 1 3), (rSt true 1 0, rSt true 1 1, rCvt true 1 0)]

theorem unpacks_11 (i tt : Nat) (w : Nat → Value) (m l : Value) :
    Seg L g 3545 (List.range' 3545 8)
      (cvtTbl L true ⟨.pst true 0, i, tt, w, m, l⟩ 1 ++ regTbl L g ⟨.pst true 0, i, tt, w, m, l⟩)
          3553
      (stTbl L true ⟨.pst true 0, i, tt, w, m, l⟩ 1 ++ regTbl L g ⟨.pst true 1, i, tt, w, m, l⟩)
          := by
  have h := seg_unpacks (L := L) (g := g)
    (V := fun r => ((cvtTbl L true ⟨.pst true 0, i, tt, w, m, l⟩ 1).lookup r).getD (b32 0))
    unpList11 3545 (cvtTbl L true ⟨.pst true 0, i, tt, w, m, l⟩ 1 ++ regTbl L g ⟨.pst true 0, i,
        tt, w, m, l⟩) (by
      simp only [cvtTbl, range8, List.map_cons, List.map_nil]
      tbl_regs'
      simp only [regs_pk_11]
      kernel_rfl) (by
      intro u hu
      simp only [unpList11, List.mem_cons, List.not_mem_nil, or_false] at hu
      simp only [cvtTbl, range8, List.map_cons, List.map_nil]
      rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        (simp only [regs_pk_11]
         simp only [List.lookup, Nat.reduceBEq, Option.getD_some]
         exact ⟨by simp, cvtPack_ok _ _ _ _⟩))
  refine Seg.mono h (fun _ h => h) ?_
  simp only [unpOut, stTbl, range16, List.map_cons, List.map_nil, stV, cvtTbl,
    range8, List.nil_append, List.cons_append]
  tbl_regs'
  simp only [regs_pk_11]
  simp only [List.lookup, Nat.reduceBEq, Option.getD_some]
  sub_ok

/-- The unpacks before store `2`. -/
abbrev unpList12 : List (Nat × Nat × Nat) :=
  [(rSt true 2 8, rSt true 2 9, rCvt true 2 4),
        (rSt true 2 14, rSt true 2 15, rCvt true 2 7),
        (rSt true 2 12, rSt true 2 13, rCvt true 2 6),
        (rSt true 2 4, rSt true 2 5, rCvt true 2 2), (rSt true 2 2, rSt true 2 3, rCvt true 2 1),
        (rSt true 2 10, rSt true 2 11, rCvt true 2 5),
        (rSt true 2 6, rSt true 2 7, rCvt true 2 3), (rSt true 2 0, rSt true 2 1, rCvt true 2 0)]

theorem unpacks_12 (i tt : Nat) (w : Nat → Value) (m l : Value) :
    Seg L g 3554 (List.range' 3554 8)
      (cvtTbl L true ⟨.pst true 1, i, tt, w, m, l⟩ 2 ++ regTbl L g ⟨.pst true 1, i, tt, w, m, l⟩)
          3562
      (stTbl L true ⟨.pst true 1, i, tt, w, m, l⟩ 2 ++ regTbl L g ⟨.pst true 2, i, tt, w, m, l⟩)
          := by
  have h := seg_unpacks (L := L) (g := g)
    (V := fun r => ((cvtTbl L true ⟨.pst true 1, i, tt, w, m, l⟩ 2).lookup r).getD (b32 0))
    unpList12 3554 (cvtTbl L true ⟨.pst true 1, i, tt, w, m, l⟩ 2 ++ regTbl L g ⟨.pst true 1, i,
        tt, w, m, l⟩) (by
      simp only [cvtTbl, range8, List.map_cons, List.map_nil]
      tbl_regs'
      simp only [regs_pk_12]
      kernel_rfl) (by
      intro u hu
      simp only [unpList12, List.mem_cons, List.not_mem_nil, or_false] at hu
      simp only [cvtTbl, range8, List.map_cons, List.map_nil]
      rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        (simp only [regs_pk_12]
         simp only [List.lookup, Nat.reduceBEq, Option.getD_some]
         exact ⟨by simp, cvtPack_ok _ _ _ _⟩))
  refine Seg.mono h (fun _ h => h) ?_
  simp only [unpOut, stTbl, range16, List.map_cons, List.map_nil, stV, cvtTbl,
    range8, List.nil_append, List.cons_append]
  tbl_regs'
  simp only [regs_pk_12]
  simp only [List.lookup, Nat.reduceBEq, Option.getD_some]
  sub_ok

/-- The unpacks before store `3`. -/
abbrev unpList13 : List (Nat × Nat × Nat) :=
  [(rSt true 3 14, rSt true 3 15, rCvt true 3 7),
        (rSt true 3 12, rSt true 3 13, rCvt true 3 6),
        (rSt true 3 10, rSt true 3 11, rCvt true 3 5),
        (rSt true 3 8, rSt true 3 9, rCvt true 3 4), (rSt true 3 6, rSt true 3 7, rCvt true 3 3),
        (rSt true 3 4, rSt true 3 5, rCvt true 3 2), (rSt true 3 2, rSt true 3 3, rCvt true 3 1),
        (rSt true 3 0, rSt true 3 1, rCvt true 3 0)]

theorem unpacks_13 (i tt : Nat) (w : Nat → Value) (m l : Value) :
    Seg L g 3566 (List.range' 3566 8)
      (cvtTbl L true ⟨.pArr true, i, tt, w, m, l⟩ 3 ++ regTbl L g ⟨.pArr true, i, tt, w, m, l⟩) 3574
      (stTbl L true ⟨.pArr true, i, tt, w, m, l⟩ 3 ++ regTbl L g ⟨.pst true 3, i, tt, w, m, l⟩) :=
          by
  have h := seg_unpacks (L := L) (g := g)
    (V := fun r => ((cvtTbl L true ⟨.pArr true, i, tt, w, m, l⟩ 3).lookup r).getD (b32 0))
    unpList13 3566 (cvtTbl L true ⟨.pArr true, i, tt, w, m, l⟩ 3 ++ regTbl L g ⟨.pArr true, i, tt,
        w, m, l⟩) (by
      simp only [cvtTbl, range8, List.map_cons, List.map_nil]
      tbl_regs'
      simp only [regs_pk_13]
      kernel_rfl) (by
      intro u hu
      simp only [unpList13, List.mem_cons, List.not_mem_nil, or_false] at hu
      simp only [cvtTbl, range8, List.map_cons, List.map_nil]
      rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        (simp only [regs_pk_13]
         simp only [List.lookup, Nat.reduceBEq, Option.getD_some]
         exact ⟨by simp, cvtPack_ok _ _ _ _⟩))
  refine Seg.mono h (fun _ h => h) ?_
  simp only [unpOut, stTbl, range16, List.map_cons, List.map_nil, stV, cvtTbl,
    range8, List.nil_append, List.cons_append]
  tbl_regs'
  simp only [regs_pk_13]
  simp only [List.lookup, Nat.reduceBEq, Option.getD_some]
  sub_ok

/-! ### Frames of the floating families -/

theorem holds_of_mem {R : Nat → Option Value} :
    ∀ {l : List (Nat × Value)}, (∀ x ∈ l, R x.1 = some x.2) → Holds R l
  | [], _ => trivial
  | _ :: _, h => ⟨h _ List.mem_cons_self, holds_of_mem fun x hx => h x (List.mem_cons_of_mem _ hx)⟩

theorem stRegs_of_tbl {lp : Bool} {c : Fin 4} {d d' : D} {t : TState}
    (hv : ∀ k, stV L lp d' c.val k = stV L lp d c.val k) (h : Holds t.regs (stTbl L lp d c)) :
    StRegs L lp c d' t := fun k => by
  rw [hv]
  exact holds_mem h (List.mem_map.mpr ⟨k.val, List.mem_range.mpr k.isLt, rfl⟩)

theorem cvtTbl_holds {lp : Bool} {c0 : Nat} {c : Fin 4} {d : D} {t : TState}
    (h : CvtRegs L lp c0 d t) (hc : c0 < c.val) : Holds t.regs (cvtTbl L lp d c) :=
  holds_of_mem fun x hx => by
    obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hx
    exact h c hc ⟨m, List.mem_range.mp hm⟩

theorem step_pst0_0 (d : D) (hs : d.site = .pst false 0) : (machine L g).StepAt d := by
  obtain ⟨s, i, tt, w, m, l⟩ := d
  simp only at hs; subst hs
  refine stepAt_of_post (code_pst false 0) rfl (fun _ _ => rfl) ?_
  intro t e u hat hi hf
  obtain ⟨-, -, -, rfl⟩ := fires_tcSt hf (by rw [hat.1]; exact noWait_pst false 0)
  have hfam : ProbRegs L false (⟨.pst false 0, i, tt, w, m, l⟩ : D) t ∧ StRegs L false 0 (⟨.pst
      false 0, i, tt, w, m, l⟩ : D) t ∧ CvtRegs L false 0 (⟨.pst false 0, i, tt, w, m, l⟩ : D) t
          := atD_fam hat
  refine .lands (d' := (⟨.pst false 1, i, tt, w, m, l⟩ : D)) (by simp [next]) (spath_table (by
      decide +kernel))
    (lands_seg hat rfl rfl (unpacks_01 i tt w m l)
      (holds_append.mpr ⟨cvtTbl_holds hfam.2.2 (by decide), regsHold_iff.mp (atD_regs hat)⟩) ?_
      (by inv_tac hi))
  intro t' h1 h2 h3 h4 hG fr
  obtain ⟨hst, hreg⟩ := holds_append.mp hG
  refine ⟨h1, h2, h3, h4, regsHold_iff.mpr hreg, ?_⟩
  show ProbRegs L false (⟨.pst false 1, i, tt, w, m, l⟩ : D) t' ∧ StRegs L false 1 (⟨.pst false 1,
      i, tt, w, m, l⟩ : D) t' ∧ CvtRegs L false 1 (⟨.pst false 1, i, tt, w, m, l⟩ : D) t'
  exact ⟨probRegs_frame (fun _ => rfl) hfam.1 (frame_of_ok (by kernel_rfl) fr),
    stRegs_of_tbl (fun _ => rfl) hst,
    cvtRegs_frame (by decide) (fun _ => rfl) hfam.2.2 (frame_of_ok (by kernel_rfl) fr)⟩

theorem step_pst1_0 (d : D) (hs : d.site = .pst false 1) : (machine L g).StepAt d := by
  obtain ⟨s, i, tt, w, m, l⟩ := d
  simp only at hs; subst hs
  refine stepAt_of_post (code_pst false 1) rfl (fun _ _ => rfl) ?_
  intro t e u hat hi hf
  obtain ⟨-, -, -, rfl⟩ := fires_tcSt hf (by rw [hat.1]; exact noWait_pst false 1)
  have hfam : ProbRegs L false (⟨.pst false 1, i, tt, w, m, l⟩ : D) t ∧ StRegs L false 1 (⟨.pst
      false 1, i, tt, w, m, l⟩ : D) t ∧ CvtRegs L false 1 (⟨.pst false 1, i, tt, w, m, l⟩ : D) t
          := atD_fam hat
  refine .lands (d' := (⟨.pst false 2, i, tt, w, m, l⟩ : D)) (by simp [next]) (spath_table (by
      decide +kernel))
    (lands_seg hat rfl rfl (unpacks_02 i tt w m l)
      (holds_append.mpr ⟨cvtTbl_holds hfam.2.2 (by decide), regsHold_iff.mp (atD_regs hat)⟩) ?_
      (by inv_tac hi))
  intro t' h1 h2 h3 h4 hG fr
  obtain ⟨hst, hreg⟩ := holds_append.mp hG
  refine ⟨h1, h2, h3, h4, regsHold_iff.mpr hreg, ?_⟩
  show ProbRegs L false (⟨.pst false 2, i, tt, w, m, l⟩ : D) t' ∧ StRegs L false 2 (⟨.pst false 2,
      i, tt, w, m, l⟩ : D) t' ∧ CvtRegs L false 2 (⟨.pst false 2, i, tt, w, m, l⟩ : D) t'
  exact ⟨probRegs_frame (fun _ => rfl) hfam.1 (frame_of_ok (by kernel_rfl) fr),
    stRegs_of_tbl (fun _ => rfl) hst,
    cvtRegs_frame (by decide) (fun _ => rfl) hfam.2.2 (frame_of_ok (by kernel_rfl) fr)⟩

theorem step_pArr_0 (d : D) (hs : d.site = .pArr false) : (machine L g).StepAt d := by
  obtain ⟨s, i, tt, w, m, l⟩ := d
  simp only at hs; subst hs
  refine stepAt_of_post (ins := Cert.Shard4.instr_mbarArrive_10) Cert.Shard4.code_mbarArrive_10 rfl
    (fun _ _ => rfl) ?_
  intro t e u hat hi hf
  simp only [Cert.Shard4.instr_mbarArrive_10] at hf
  obtain rfl := Correction.fires_arrive_cont hf
  rw [mbarStateDest_none]
  have hfam : ProbRegs L false (⟨.pArr false, i, tt, w, m, l⟩ : D) t ∧ CvtRegs L false 2 (⟨.pArr
      false, i, tt, w, m, l⟩ : D) t := atD_fam hat
  refine .lands (d' := (⟨.pst false 3, i, tt, w, m, l⟩ : D)) (by simp [next]) (spath_table (by
      decide +kernel))
    (lands_seg hat rfl rfl (unpacks_03 i tt w m l)
      (holds_append.mpr ⟨cvtTbl_holds hfam.2 (by decide), regsHold_iff.mp (atD_regs hat)⟩) ?_
      (by inv_tac hi))
  intro t' h1 h2 h3 h4 hG fr
  obtain ⟨hst, hreg⟩ := holds_append.mp hG
  refine ⟨h1, h2, h3, h4, regsHold_iff.mpr hreg, ?_⟩
  show ProbRegs L false (⟨.pst false 3, i, tt, w, m, l⟩ : D) t' ∧ StRegs L false 3 (⟨.pst false 3,
      i, tt, w, m, l⟩ : D) t' ∧ CvtRegs L false 3 (⟨.pst false 3, i, tt, w, m, l⟩ : D) t'
  exact ⟨probRegs_frame (fun _ => rfl) hfam.1 (frame_of_ok (by kernel_rfl) fr),
    stRegs_of_tbl (fun _ => rfl) hst,
    cvtRegs_frame (by decide) (fun _ => rfl) hfam.2 (frame_of_ok (by kernel_rfl) fr)⟩

theorem step_pst0_1 (d : D) (hs : d.site = .pst true 0) : (machine L g).StepAt d := by
  obtain ⟨s, i, tt, w, m, l⟩ := d
  simp only at hs; subst hs
  refine stepAt_of_post (code_pst true 0) rfl (fun _ _ => rfl) ?_
  intro t e u hat hi hf
  obtain ⟨-, -, -, rfl⟩ := fires_tcSt hf (by rw [hat.1]; exact noWait_pst true 0)
  have hfam : ProbRegs L true (⟨.pst true 0, i, tt, w, m, l⟩ : D) t ∧ StRegs L true 0 (⟨.pst true
      0, i, tt, w, m, l⟩ : D) t ∧ CvtRegs L true 0 (⟨.pst true 0, i, tt, w, m, l⟩ : D) t :=
          atD_fam hat
  refine .lands (d' := (⟨.pst true 1, i, tt, w, m, l⟩ : D)) (by simp [next]) (spath_table (by
      decide +kernel))
    (lands_seg hat rfl rfl (unpacks_11 i tt w m l)
      (holds_append.mpr ⟨cvtTbl_holds hfam.2.2 (by decide), regsHold_iff.mp (atD_regs hat)⟩) ?_
      (by inv_tac hi))
  intro t' h1 h2 h3 h4 hG fr
  obtain ⟨hst, hreg⟩ := holds_append.mp hG
  refine ⟨h1, h2, h3, h4, regsHold_iff.mpr hreg, ?_⟩
  show ProbRegs L true (⟨.pst true 1, i, tt, w, m, l⟩ : D) t' ∧ StRegs L true 1 (⟨.pst true 1, i,
      tt, w, m, l⟩ : D) t' ∧ CvtRegs L true 1 (⟨.pst true 1, i, tt, w, m, l⟩ : D) t'
  exact ⟨probRegs_frame (fun _ => rfl) hfam.1 (frame_of_ok (by kernel_rfl) fr),
    stRegs_of_tbl (fun _ => rfl) hst,
    cvtRegs_frame (by decide) (fun _ => rfl) hfam.2.2 (frame_of_ok (by kernel_rfl) fr)⟩

theorem step_pst1_1 (d : D) (hs : d.site = .pst true 1) : (machine L g).StepAt d := by
  obtain ⟨s, i, tt, w, m, l⟩ := d
  simp only at hs; subst hs
  refine stepAt_of_post (code_pst true 1) rfl (fun _ _ => rfl) ?_
  intro t e u hat hi hf
  obtain ⟨-, -, -, rfl⟩ := fires_tcSt hf (by rw [hat.1]; exact noWait_pst true 1)
  have hfam : ProbRegs L true (⟨.pst true 1, i, tt, w, m, l⟩ : D) t ∧ StRegs L true 1 (⟨.pst true
      1, i, tt, w, m, l⟩ : D) t ∧ CvtRegs L true 1 (⟨.pst true 1, i, tt, w, m, l⟩ : D) t :=
          atD_fam hat
  refine .lands (d' := (⟨.pst true 2, i, tt, w, m, l⟩ : D)) (by simp [next]) (spath_table (by
      decide +kernel))
    (lands_seg hat rfl rfl (unpacks_12 i tt w m l)
      (holds_append.mpr ⟨cvtTbl_holds hfam.2.2 (by decide), regsHold_iff.mp (atD_regs hat)⟩) ?_
      (by inv_tac hi))
  intro t' h1 h2 h3 h4 hG fr
  obtain ⟨hst, hreg⟩ := holds_append.mp hG
  refine ⟨h1, h2, h3, h4, regsHold_iff.mpr hreg, ?_⟩
  show ProbRegs L true (⟨.pst true 2, i, tt, w, m, l⟩ : D) t' ∧ StRegs L true 2 (⟨.pst true 2, i,
      tt, w, m, l⟩ : D) t' ∧ CvtRegs L true 2 (⟨.pst true 2, i, tt, w, m, l⟩ : D) t'
  exact ⟨probRegs_frame (fun _ => rfl) hfam.1 (frame_of_ok (by kernel_rfl) fr),
    stRegs_of_tbl (fun _ => rfl) hst,
    cvtRegs_frame (by decide) (fun _ => rfl) hfam.2.2 (frame_of_ok (by kernel_rfl) fr)⟩

theorem step_pArr_1 (d : D) (hs : d.site = .pArr true) : (machine L g).StepAt d := by
  obtain ⟨s, i, tt, w, m, l⟩ := d
  simp only at hs; subst hs
  refine stepAt_of_post (ins := Cert.Shard6.instr_mbarArrive_12) Cert.Shard6.code_mbarArrive_12 rfl
    (fun _ _ => rfl) ?_
  intro t e u hat hi hf
  simp only [Cert.Shard6.instr_mbarArrive_12] at hf
  obtain rfl := Correction.fires_arrive_cont hf
  rw [mbarStateDest_none]
  have hfam : ProbRegs L true (⟨.pArr true, i, tt, w, m, l⟩ : D) t ∧ CvtRegs L true 2 (⟨.pArr
      true, i, tt, w, m, l⟩ : D) t := atD_fam hat
  refine .lands (d' := (⟨.pst true 3, i, tt, w, m, l⟩ : D)) (by simp [next]) (spath_table (by
      decide +kernel))
    (lands_seg hat rfl rfl (unpacks_13 i tt w m l)
      (holds_append.mpr ⟨cvtTbl_holds hfam.2 (by decide), regsHold_iff.mp (atD_regs hat)⟩) ?_
      (by inv_tac hi))
  intro t' h1 h2 h3 h4 hG fr
  obtain ⟨hst, hreg⟩ := holds_append.mp hG
  refine ⟨h1, h2, h3, h4, regsHold_iff.mpr hreg, ?_⟩
  show ProbRegs L true (⟨.pst true 3, i, tt, w, m, l⟩ : D) t' ∧ StRegs L true 3 (⟨.pst true 3, i,
      tt, w, m, l⟩ : D) t' ∧ CvtRegs L true 3 (⟨.pst true 3, i, tt, w, m, l⟩ : D) t'
  exact ⟨probRegs_frame (fun _ => rfl) hfam.1 (frame_of_ok (by kernel_rfl) fr),
    stRegs_of_tbl (fun _ => rfl) hst,
    cvtRegs_frame (by decide) (fun _ => rfl) hfam.2 (frame_of_ok (by kernel_rfl) fr)⟩

end
end PTX.Kernels.FlashAttn4Fwd.Proof.Softmax
