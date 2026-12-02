-- SPDX-License-Identifier: Apache-2.0
module
import Tactics.ExecRun

import Tactics.KernelRfl
public import Lemmas.V5.Step.OutRun
import Kernels.InklingRelDecode.Proof.Cert.Shard4
import Kernels.InklingRelDecode.Proof.Cert.Shard1
import Kernels.InklingRelDecode.Proof.Cert.Shard2
import Kernels.InklingRelDecode.Proof.Cert.Shard3
import Lemmas.Exec.Execution.EventFrame
import Kernels.InklingRelDecode.Proof.Cert.Shard5
public import Kernels.InklingRelDecode.Proof.Ref.SoftmaxV5Ev
public import Kernels.InklingRelDecode.Proof.Ref.SoftmaxV5Num
public import Kernels.InklingRelDecode.Proof.Ref.SoftmaxV5Sites
import Kernels.InklingRelDecode.Proof.Lib.CodeLookup

/-! ## Ref.SoftmaxV5Havoc -/

section

public section

/-! # Havoc stretches of the softmax code (`Ref/SoftmaxV5Havoc.lean`)

`hv` instantiates the havoc crossing for the kernel: the software `exp2` table, the softmax
write set, and the stretch check by kernel reduction. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Ref.Softmax
open PTX PTX.V5 PTX.V5.Core PTX.V5.Cert
open PTX.Kernels.InklingRelDecode.Proof.Softmax.Control

noncomputable section

variable {L : Launch} {g : Nat}

theorem code_length : kernel.code.length = 2856 := by kernel_rfl

/-- Away from the software `exp2` instances no segment is selected. -/
theorem hooks_far {pc : Nat} (h : pc < 1913 ∨ 2078 < pc) : hooks pc = none := by
  have hn : pc ∉ Assumptions.emuSites := by
    simp only [Assumptions.emuSites, List.mem_map, List.mem_range, not_exists, not_and]
    intro i hi he
    omega
  simp [hooks, hn, guard]

/-- The registers the software `exp2` instances clobber are written by their instructions. -/
private theorem hook_writes_at :
    ((List.range 16).all fun k =>
      ((hooks (1913 + 11 * k)).map (·.writes)).getD [] |>.all fun r =>
        (List.range 11).any fun j =>
          (writesOf (instrAt (1913 + 11 * k + j)).op).contains r) = true := by
  decide +kernel

theorem hooks_writes {pc : Nat} {h : Hook} (hh : hooks pc = some h) :
    ∀ r ∈ h.writes, r ∈ softmaxWrites := by
  have hs : pc ∈ Assumptions.emuSites := by
    by_contra hn
    simp [hooks, hn, guard] at hh
  obtain ⟨k, hk, rfl⟩ : ∃ k, k < 16 ∧ 1913 + 11 * k = pc := by
    simpa [Assumptions.emuSites, eq_comm] using hs
  intro r hr
  have h1 := List.all_eq_true.mp hook_writes_at k (List.mem_range.mpr hk)
  rw [hh] at h1
  have h2 := List.all_eq_true.mp h1 r hr
  obtain ⟨j, hj, hm⟩ := List.any_eq_true.mp h2
  have hj' : j < 11 := List.mem_range.mp hj
  exact mem_writes (mem_region (by omega)) (List.contains_iff_mem.mp hm)

/-- **A havoc stretch of the softmax code.** -/
theorem hv {keep : List Nat} {offs : List (Nat × Bool)} {a b : Nat}
    {P : (Nat → Option Value) → Prop} (hab : a ≤ b)
    (hr : (574 ≤ a ∧ b ≤ 2332) ∨ (2560 ≤ a ∧ b ≤ 2566))
    (hc : check hooks keep offs a b ((kernel.code.drop a).take (b - a)) = true)
    (hP : Stable keep softmaxWrites P) (hoff : ∀ R, P R → ∀ x ∈ offs, R x.1 = some (.pred x.2)) :
    SegL L g a b P P :=
  havocL hooks_ok hab (by rw [code_length]; omega) hc (writes_of hr)
    (fun _ _ _ _ hh => hooks_writes hh) hP hoff

end
end PTX.Kernels.InklingRelDecode.Proof.Ref.Softmax

end
end

/-! ## Ref.SoftmaxV5Body -/

section

public section

/-! # The fixed-successor sites of the round (`Ref/SoftmaxV5Body.lean`)

The S tile's load and wait, the score, maximum, exponential and sum code between the row
shuffles, the butterfly shuffles of the cross-warp maximum, the row sum's store and reload, the O
tile's load and wait, and the P store: every such site continues at a fixed successor in the same
round, across a havoc stretch that keeps the row words and the loop registers. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Ref.Softmax
open PTX PTX.V5 PTX.V5.Core PTX.V5.Cert PTX.EventFrame
open PTX.Kernels.InklingRelDecode.Proof.Softmax.Control

noncomputable section

variable {L : Launch} {g : Nat} {e : Entry} {R0 : Nat → Option Value}

/-! ## Event kinds of shuffles and loads -/

theorem shfl_event {t u : TState} {pc : Nat} {ev : Event} {m : ShflMode} {d : Nat}
    {a b c mask : Opnd} (hf : Fires pc (shflTmpl L g t m d none a b c mask) ev (some u)) :
    ∃ av bv cv recv ok, readValue L g t 32 a = .ok av ∧
      ev = ⟨pc, .shfl m av bv cv recv ok⟩ ∧ u = PTX.next (setReg t d recv) := by
  unfold shflTmpl at hf
  split at hf
  · rename_i m' av bv cv hm ha hb hc
    split at hf
    · split at hf
      · obtain ⟨recv, ok, he, hu⟩ := hf
        exact ⟨av, bv.toNat, cv.toNat, recv, ok, ha, he, Option.some.inj hu.symm ▸ rfl⟩
      · exact absurd hf.2 (by simp)
    · exact absurd hf.2 (by simp)
  all_goals exact absurd hf.2 (by simp)

theorem load_event {A : List Assumption} {t u : TState} {pc : Nat} {ev : Event} {sp : Space}
    {w base : Nat} {off : Int} {ds : List Nat}
    (hf : Fires pc (loadTmpl A L g t sp false w ds base off) ev (some u)) :
    ∃ a bs, ev = ⟨pc, .rd a bs⟩ := by
  unfold loadTmpl at hf
  split at hf
  · exact absurd hf.2 (by simp)
  · simp only [Bool.false_eq_true, ↓reduceIte] at hf
    obtain ⟨bs, -, he, -⟩ := hf
    exact ⟨_, bs, he⟩

/-! ## The body crossings -/

/-- The registers of a body site survive an event that writes none of them. -/
theorem body_post {d : D} {t : TState} {W : List Nat} {R : Nat → Option Value}
    (ha : AtD e L g R0 d t) (hs : SiteBody d.site)
    (hW : ∀ r ∈ W, r ∈ softmaxWrites ∧ r ∉ keepSite) (h : ∀ r, r ∉ W → R r = t.regs r) :
    SiteR e L g R0 d R :=
  transfer (stable_site (fun _ h => h)) hW (site_of ha hs) h

/-- A havoc stretch between two unguarded body sites. -/
theorem body_hv {a b : Nat} {s : Site} {i : Nat} {v : Carry} (hab : a ≤ b)
    (hr : (574 ≤ a ∧ b ≤ 2332) ∨ (2560 ≤ a ∧ b ≤ 2566))
    (hc : check hooks keepSite [] a b ((kernel.code.drop a).take (b - a)) = true)
    (hs : SiteBody s) (hg : ¬ Guarded s) :
    SegL L g a b (SiteR e L g R0 ⟨s, i, v⟩) (AtR e L g R0 ⟨s, i, v⟩) :=
  (hv hab hr hc (stable_site (fun _ h => h)) (by simp)).mono (fun _ h => h)
    (fun _ h => atR_body hs hg h)

/-- A body site directly followed by another unguarded body site. -/
theorem body_here {a : Nat} {s : Site} {i : Nat} {v : Carry} (hs : SiteBody s)
    (hg : ¬ Guarded s) : SegL L g a a (SiteR e L g R0 ⟨s, i, v⟩) (AtR e L g R0 ⟨s, i, v⟩) :=
  SegL.refl fun _ h => atR_body hs hg h

end
end PTX.Kernels.InklingRelDecode.Proof.Ref.Softmax

end
end

/-! ## Ref.SoftmaxV5Head -/

section

public section

/-! # The row words before the first block (`Ref/SoftmaxV5Head.lean`)

From the named barrier at pc 575 to the first bias load at pc 680 the softmax code computes the
row words of the thread (token, head, row predicate, column offset) and the predicate of the
first block's bias loads. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Ref.Softmax
open PTX PTX.V5 PTX.V5.Core PTX.V5.Cert
open PTX.Kernels.InklingRelDecode.Proof.Softmax.Control

noncomputable section

set_option maxRecDepth 8000

variable {L : Launch} {g : Nat} {e : Entry} {R0 : Nat → Option Value}

/-- Stability of a conjunction of register facts and the frame. -/
macro "stab" : tactic => `(tactic| (
  repeat' first
    | exact stable_true
    | exact stable_frame
    | (apply stable_reg; decide)
    | apply stable_and))

set_option hygiene false in
/-- A word of the thread index alone, checked for each of the 256 threads. -/
macro "tid_check" : tactic => `(tactic| (
  simp only [Option.some.injEq, Value.bits.injEq, b32, true_and]
  clear * - ht
  revert ht
  generalize g % L.block = m
  revert m
  apply forall_tid
  decide +kernel))

/-! ## The row words -/

/-- The words of the row after pc 583. -/
@[expose] def Q1 (n : Nat) (R : Nat → Option Value) : Prop :=
  R 796 = some (b32 (row n)) ∧ R 496 = some (b32 (token n)) ∧
  R 327 = some (.bits 16 (BitVec.ofNat 64 (row n))) ∧
  R 329 = some (.bits 16 (BitVec.ofNat 64 (token n)))

private theorem seg_a1 (hE : EntryRegs e L g R0) (ht : g % L.block < 256) :
    SegL L g 576 584 (fun R => Frame R0 { regs := R } ∧ True)
      (fun R => Frame R0 { regs := R } ∧ True ∧ Q1 (g % L.block) R) := by
  apply seg_eval (p := spath [576, 577, 578, 579, 580, 581, 582, 583]) (keep := [])
    (spath_table (by decide +kernel)) (by decide +kernel) (spath_region (by decide))
    (by simp) stable_true
  intro t hpc hs ha hf hF _
  obtain ⟨h462, -⟩ := input_regs hE hF
  simp only [reduceSPath]
  apply Exists.intro; constructor
  · pcc_unroll_run [h462, hpc]
  · refine ⟨rfl, hs, ha, rfl, ?_, ?_, ?_, ?_⟩ <;> pcc_read_eval [] <;> tid_check

/-- The row predicate after pc 586. -/
private theorem seg_a2 (hE : EntryRegs e L g R0) (ok : e.Ok) (_ht : g % L.block < 256) :
    SegL L g 584 587 (fun R => Frame R0 { regs := R } ∧ Q1 (g % L.block) R)
      (fun R => Frame R0 { regs := R } ∧ Q1 (g % L.block) R ∧
        R 175 = some (.pred (validRow e (g % L.block)))) := by
  apply seg_eval (p := spath [584, 585, 586]) (keep := [796, 496, 327, 329])
    (spath_table (by decide +kernel)) (by decide +kernel) (spath_region (by decide))
    (by decide +kernel) (by unfold Q1; stab)
  rintro t hpc hs ha hf hF ⟨h796, h496, -, -⟩
  obtain ⟨-, h481, -⟩ := input_regs hE hF
  have hq := ok.query
  simp only [reduceSPath]
  apply Exists.intro; constructor
  · pcc_unroll_run [h796, h496, h481, hpc]
  · refine ⟨rfl, hs, ha, rfl, ?_⟩
    pcc_read_eval []
    nf_close [row, token]

/-- The column offset and the head index after pc 596. -/
@[expose] def Q3 (n : Nat) (R : Nat → Option Value) : Prop :=
  R 798 = some (b32 (n / 16 % 2 * 64)) ∧ R 802 = some (b32 (headInGroup n))

private theorem seg_a3 (hE : EntryRegs e L g R0) (ht : g % L.block < 256) :
    SegL L g 587 597 (fun R => Frame R0 { regs := R } ∧
        (Q1 (g % L.block) R ∧ R 175 = some (.pred (validRow e (g % L.block)))))
      (fun R => Frame R0 { regs := R } ∧
        (Q1 (g % L.block) R ∧ R 175 = some (.pred (validRow e (g % L.block)))) ∧
        Q3 (g % L.block) R) := by
  apply seg_eval (p := spath [587, 588, 589, 590, 591, 592, 593, 594, 595, 596])
    (keep := [796, 496, 327, 329, 175])
    (spath_table (by decide +kernel)) (by decide +kernel) (spath_region (by decide))
    (by decide +kernel) (by unfold Q1; stab)
  rintro t hpc hs ha hf hF ⟨⟨-, -, h327, h329⟩, -⟩
  obtain ⟨h462, -⟩ := input_regs hE hF
  simp only [reduceSPath]
  apply Exists.intro; constructor
  · pcc_unroll_run [h462, h327, h329, hpc]
  · refine ⟨rfl, hs, ha, rfl, ?_, ?_⟩ <;> pcc_read_eval [] <;> tid_check

/-- The head of the row after pc 597. -/
private theorem seg_a4 (hE : EntryRegs e L g R0) :
    SegL L g 597 598 (fun R => Frame R0 { regs := R } ∧
        ((Q1 (g % L.block) R ∧ R 175 = some (.pred (validRow e (g % L.block)))) ∧
          Q3 (g % L.block) R))
      (fun R => Frame R0 { regs := R } ∧
        ((Q1 (g % L.block) R ∧ R 175 = some (.pred (validRow e (g % L.block)))) ∧
          Q3 (g % L.block) R) ∧
        R 497 = some (u32 (e.head + headInGroup (g % L.block)))) := by
  apply seg_eval (p := spath [597]) (keep := [796, 496, 327, 329, 175, 798, 802])
    (spath_table (by decide +kernel)) (by decide +kernel) (spath_region (by decide))
    (by decide +kernel) (by unfold Q1 Q3; stab)
  rintro t hpc hs ha hf hF ⟨-, -, h802⟩
  obtain ⟨-, -, -, -, -, -, -, h490, -⟩ := input_regs hE hF
  simp only [reduceSPath]
  apply Exists.intro; constructor
  · pcc_unroll_run [h490, h802, hpc]
  · refine ⟨rfl, hs, ha, rfl, ?_⟩
    pcc_read_eval []
    nf_close []

/-- The column offset as a 64-bit word at pc 609. -/
private theorem seg_c (n : Nat) :
    SegL L g 609 610 (fun R => Frame R0 { regs := R } ∧
        (R 496 = some (b32 (token n)) ∧ R 497 = some (u32 (e.head + headInGroup n)) ∧
          R 175 = some (.pred (validRow e n)) ∧ R 798 = some (b32 (n / 16 % 2 * 64))))
      (fun R => Frame R0 { regs := R } ∧
        (R 496 = some (b32 (token n)) ∧ R 497 = some (u32 (e.head + headInGroup n)) ∧
          R 175 = some (.pred (validRow e n)) ∧ R 798 = some (b32 (n / 16 % 2 * 64))) ∧
        R 1956 = some (b64 (n / 16 % 2 * 64))) := by
  apply seg_eval (p := spath [609]) (keep := [496, 497, 175, 798])
    (spath_table (by decide +kernel)) (by decide +kernel) (spath_region (by decide))
    (by decide +kernel) (by stab)
  rintro t hpc hs ha hf hF ⟨-, -, -, h798⟩
  simp only [reduceSPath]
  apply Exists.intro; constructor
  · pcc_unroll_run [h798, hpc]
  · refine ⟨rfl, hs, ha, rfl, ?_⟩
    pcc_read_eval []
    nf_close []

/-- The predicate of the first block's bias loads at pc 614. -/
private theorem seg_e (hE : EntryRegs e L g R0) (ok : e.Ok) :
    SegL L g 611 615 (fun R => Frame R0 { regs := R } ∧ Early e (g % L.block) { regs := R })
      (fun R => Frame R0 { regs := R } ∧ Early e (g % L.block) { regs := R } ∧
        R 85 = some (.pred (preEnabled e (g % L.block)))) := by
  apply seg_eval (p := spath [611, 612, 613, 614]) (keep := [496, 497, 175, 1956])
    (spath_table (by decide +kernel)) (by decide +kernel) (spath_region (by decide))
    (by decide +kernel) (by unfold Early; soft_regs; stab)
  intro t hpc hs ha hf hF hEarly
  obtain ⟨-, -, h478, h483, h486, -⟩ := input_regs hE hF
  have h175 := hEarly.2.2.1
  soft_regs
  have hb := ok.blockWord; have hn := ok.bias; have hk := ok.keyRange
  simp only [reduceSPath]
  apply Exists.intro; constructor
  · pcc_unroll_run [h478, h483, h486, h175, hpc]
  · refine ⟨rfl, hs, ha, rfl, ?_⟩
    pcc_read_eval []
    have hs0 : toSigned 32 (truncBits 32 (BitVec.ofInt 64 (Int.ofNat 0))) = 0 := by
      rw [ofInt_ofNat64]; exact toSigned_small (by decide)
    have hc : (decide (toSigned 32 (truncBits 32 (BitVec.ofInt 64 (Int.ofNat 0))) <
          toSigned 32 (truncBits 32 (BitVec.ofNat 64 e.blocks))) &&
        decide ((truncBits 32 (BitVec.ofNat 64 e.nbias)).toNat ≤
          (truncBits 32 (BitVec.ofNat 64 e.split)).toNat)) =
        decide (0 < e.blocks ∧ e.blocks < 2 ^ 31 ∧ e.nbias ≤ e.split) := by
      rw [hs0, toSigned_word hb, nf_trunc, nf_trunc, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
      simp only [Bool.decide_and, Nat.reducePow]
      simp (disch := omega) only [Nat.mod_eq_of_lt]
      split_ifs <;> (rw [Bool.eq_iff_iff]; simp only [Bool.and_eq_true, decide_eq_true_eq]; omega)
    simp only [Option.some.injEq, Value.pred.injEq, preEnabled]
    rw [← hc]
    cases validRow e (g % L.block) <;> simp [Bool.and_comm]

/-- **The row words and the first block's bias predicate**, from the named barrier to the first
bias load. -/
theorem seg_early (hE : EntryRegs e L g R0) (ok : e.Ok) (ht : g % L.block < 256) :
    SegL L g 576 680 (fun R => Frame R0 { regs := R } ∧ True)
      (fun R => (Frame R0 { regs := R } ∧ Early e (g % L.block) { regs := R }) ∧
        R 85 = some (.pred (preEnabled e (g % L.block)))) := by
  have sB := hv (L := L) (g := g) (a := 598) (b := 609) (offs := [])
    (keep := [496, 497, 175, 798])
    (P := fun R => Frame R0 { regs := R } ∧
      (R 496 = some (b32 (token (g % L.block))) ∧
        R 497 = some (u32 (e.head + headInGroup (g % L.block))) ∧
        R 175 = some (.pred (validRow e (g % L.block))) ∧
        R 798 = some (b32 (g % L.block / 16 % 2 * 64))))
    (by decide) (by decide) (by kernel_rfl) (by stab) (by simp)
  have sD := hv (L := L) (g := g) (a := 610) (b := 611) (offs := [])
    (keep := [496, 497, 175, 1956])
    (P := fun R => Frame R0 { regs := R } ∧ Early e (g % L.block) { regs := R })
    (by decide) (by decide) (by kernel_rfl) (by unfold Early; soft_regs; stab) (by simp)
  have sF := hv (L := L) (g := g) (a := 615) (b := 680) (offs := [])
    (keep := [496, 497, 175, 1956, 85])
    (P := fun R => Frame R0 { regs := R } ∧ Early e (g % L.block) { regs := R } ∧
      R 85 = some (.pred (preEnabled e (g % L.block))))
    (by decide) (by decide) (by kernel_rfl) (by unfold Early; soft_regs; stab) (by simp)
  refine (seg_a1 hE ht).comp ((seg_a2 hE ok ht).mono (fun R h => ⟨h.1, h.2.2⟩)
    (fun R h => h) |>.comp ?_)
  refine ((seg_a3 hE ht).mono (fun R h => ⟨h.1, h.2.1, h.2.2⟩) (fun R h => h)).comp ?_
  refine (seg_a4 hE).comp ?_
  refine (sB.mono ?_ (fun R h => h)).comp ?_
  · rintro R ⟨hF, ⟨⟨⟨-, h496, -, -⟩, h175⟩, h798, -⟩, h497⟩
    exact ⟨hF, h496, h497, h175, h798⟩
  refine (seg_c (e := e) (R0 := R0) (L := L) (g := g) (g % L.block)).comp ?_
  refine (sD.mono ?_ (fun R h => h)).comp ?_
  · rintro R ⟨hF, ⟨h496, h497, h175, -⟩, h1956⟩
    refine ⟨hF, ?_⟩
    simp only [Early]; soft_regs
    exact ⟨h496, h497, h175, h1956⟩
  refine (seg_e hE ok).comp (sF.mono (fun R h => h) (fun R h => ⟨⟨h.1, h.2.1⟩, h.2.2⟩))

end
end PTX.Kernels.InklingRelDecode.Proof.Ref.Softmax

end
end

/-! ## Ref.SoftmaxV5Shfl12 -/

section

public section

/-! # The step at the rescale decision (`Ref/SoftmaxV5Shfl12.lean`)

The last reduction shuffle (pc 2255) receives the partner's word into `%r1545` next to the sent
word in `%r1544`. The minimum (pc 2256) and the comparison with `1.0` (pc 2257) read only these two
words, so the predicate `%p170` they leave is `skipRescale` of the sent and received words, or
the lane faults. The branch at pc 2258 then leads to the `bar20` site through the havoc stretch
from pc 949, or to the `ldO` site through the add at pc 2259. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Ref.Softmax
open PTX PTX.V5 PTX.V5.Core PTX.V5.Cert PTX.EventFrame
open PTX.Kernels.InklingRelDecode.Proof.Softmax.Control

noncomputable section

set_option maxRecDepth 8000

variable {L : Launch} {g : Nat} {e : Entry} {R0 : Nat → Option Value}

/-- A write of a softmax register outside `keepSite` keeps the registers of a body site. -/
private theorem body_set {s : D} {d : Nat} {x : Value} {R : Nat → Option Value}
    (hd : d ∈ softmaxWrites) (hk : d ∉ keepSite) (h : SiteR e L g R0 s R) :
    SiteR e L g R0 s (Function.update R d (some x)) :=
  stable_site (fun _ h => h) R _
    (fun r hr => Function.update_of_ne (by rintro rfl; exact hk hr) _ _)
    (fun r hr => Function.update_of_ne (by rintro rfl; exact hr hd) _ _) h

/-- The two-register minimum used by the reduction and rescale decision. -/
abbrev minInstr (d a b : Nat) : FloatInstr :=
  { op := .min, ty := { fmt := .f32, lanes := 1 }, srcTys := [], cmpTy := none, rnd := none,
    mode := .ieee, ftz := false, sat := false, relu := false, oob := false, nanMod := false,
    xorsign := false, absMod := false, dsts := [some d], srcs := [.reg a, .reg b] }

abbrev minI : FloatInstr := minInstr 1546 1544 1545

/-- The comparison of the rescale decision with `1.0`. -/
abbrev cmpI : FloatInstr :=
  { op := .setp (.unord .ge) none, ty := { fmt := .f32, lanes := 1 }, srcTys := [],
    cmpTy := none, rnd := none, mode := .ieee, ftz := false, sat := false, relu := false,
    oob := false, nanMod := false, xorsign := false, absMod := false, dsts := [some 170],
    srcs := [.reg 1546, .f32imm 1065353216] }

private theorem code_min : kernel.code[2256]? = some ⟨none, .float minI⟩ :=
  code_at% 2256
private theorem code_cmp : kernel.code[2257]? = some ⟨none, .float cmpI⟩ :=
  code_at% 2257

/-! ## The local rule at the decision -/

set_option linter.unusedSimpArgs false in
/-- The reductions and rescale decision use the ideal reading, with declines left to Core. -/
private theorem rule_at {s : TState} {f : FloatInstr} (hpc : 2243 ≤ s.pc ∧ s.pc ≤ 2257)
    (hform : Assumption.FloatForm.ofOp (.float f) = some (.min .f32) ∨
      Assumption.FloatForm.ofOp (.float f) = some (.setp .f32))
    (happ : Assumption.ApproxForm.ofOp (.float f) = none) :
    execLocalA Assumptions.all L g s (.float f) =
      match Assumption.execIdealFloat L g s (.float f) with
      | some r => r
      | none => execLocal L g s (.float f) := by
  have hseg : ∀ a ∈ Assumptions.all, a.segmentRule L g s = none := by
    intro a ha
    simp only [Assumptions.all, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first
      | rfl
      | (have hn : s.pc ∉ Assumptions.emuSites := by
           simp only [Assumptions.emuSites, List.mem_map, List.mem_range]
           rintro ⟨i, hi, he⟩
           omega
         simp [Assumptions.swExp2, hn])
  rw [execLocalA_noSegment hseg]
  unfold execLocalRule
  have hpc' : s.pc ∉ Assumptions.lg2Sites ∧ s.pc ∉ Assumptions.divFullSites ∧
      s.pc ∉ Assumptions.negSites := by
    simp only [Assumptions.lg2Sites, Assumptions.divFullSites, Assumptions.negSites,
      List.mem_singleton]
    omega
  obtain ⟨n1, n2, n3⟩ := hpc'
  have r1 : Assumptions.commitOrder.localRule L g s (.float f) = none := rfl
  have r2 : Assumptions.pollAgree.localRule L g s (.float f) = none := rfl
  have r3 : Assumptions.setMaxNRegSync.localRule L g s (.float f) = none := rfl
  have r4 : Assumptions.inputReadOnly.localRule L g s (.float f) = none := rfl
  rcases hform with hf | hf <;>
  · cases hI : Assumption.execIdealFloat L g s (.float f) with
    | none =>
      simp [Assumptions.all, List.findSome?, Assumptions.idealArith, Assumption.idealReal, hf,
        hI, Assumptions.approx, Assumption.approxExact, happ, Assumptions.lg2Exact,
        Assumptions.divFullExact, Assumptions.negExact, Assumptions.bf16Exact, Assumptions.swExp2,
        n1, n2, n3, r1, r2, r3, r4]
    | some r =>
      simp [Assumptions.all, List.findSome?, Assumptions.idealArith, Assumption.idealReal, hf, hI]


/-! ## The minimum and the comparison read only their operands -/

private theorem ideal_min {s : TState} {a b : Value} {d ra rb : Nat}
    (h1 : s.regs ra = some a) (h2 : s.regs rb = some b) :
    Assumption.execIdealFloat L g s (.float (minInstr d ra rb)) =
      (Step.idealBin (fun x y => some (min x y)) a b).map
        (Except.map fun v => PTX.next (setReg s d v)) := by
  simp only [Assumption.execIdealFloat, Step.readERealOpnd_reg h1, Step.readERealOpnd_reg h2,
    Step.idealBin, Step.bindRead_map, Option.map_map]
  rfl

/-- The ideal comparison with `1.0`. -/
private def cmpV (m : Value) : Option (Exec Value) :=
  Assumption.bindRead (Assumption.readEReal .f32 m) fun x =>
    Assumption.bindRead (Assumption.readEReal .f32 (.bits 32 (BitVec.ofNat 64 1065353216)))
      fun y => some (.ok (.pred (Assumption.erealCompare .ge x y)))

private theorem ideal_cmp {s : TState} {m : Value} (h : s.regs 1546 = some m) :
    Assumption.execIdealFloat L g s (.float cmpI) =
      (cmpV m).map (Except.map fun v => PTX.next (setReg s 170 v)) := by
  simp only [Assumption.execIdealFloat, Assumption.readERealOpnd, readReg, h, cmpV,
    Step.bindRead_map, Option.map_some, Except.map, pure, Except.pure]

/-! ## The minimum and the comparison on their operand values -/

/-- The Core rule's value of the one-lane minimum on source values. -/
@[expose] def coreMin (a b : Value) : Exec Value := do
  let xa ← classify .f32 (floatLane minI.ty a 0)
  let xb ← classify .f32 (floatLane minI.ty b 0)
  match minI.lane [xa, xb] with
  | some (.val v) => pure (v.toValue .f32)
  | _ => throw .noRule

/-- The outcome of the minimum at pc 2256: the ideal minimum, or the Core rule's where the
ideal rule declines. -/
@[expose] def minV (a b : Value) : Exec Value :=
  Step.idealOr (Step.idealBin (fun x y => some (min x y)) a b) (coreMin a b)

/-- The Core rule's Boolean of the comparison with `1.0` on its first source value. -/
@[expose] def coreCmp (m : Value) : Exec Bool := do
  let xa ← classify .f32 m
  let xb ← classify .f32 (.bits 32 (BitVec.ofNat 64 1065353216))
  match cmpI.lane [xa, xb] with
  | some (.pred r) => pure r
  | _ => throw .noRule

/-- The ideal comparison with `1.0` as a Boolean. -/
@[expose] def cmpIdeal (m : Value) : Option (Exec Bool) :=
  Assumption.bindRead (Assumption.readEReal .f32 m) fun x =>
    Assumption.bindRead (Assumption.readEReal .f32 (.bits 32 (BitVec.ofNat 64 1065353216)))
      fun y => some (.ok (Assumption.erealCompare .ge x y))

/-- The outcome of the comparison at pc 2257. -/
@[expose] def cmpB (m : Value) : Exec Bool := (cmpIdeal m).getD (coreCmp m)

set_option hygiene false in
/-- The Core rule's steps on register sources. -/
local macro "core_reg" : tactic => `(tactic|
  simp [execLocal, Op.rule, FloatInstr.rule, execFloat, boolCombine, coreMin, coreCmp,
    FloatFmt.bytes, floatLane, readValue, readReg, readBits, bind, Except.bind, Except.map,
    pure, Except.pure, throw, throwThe, MonadExceptOf.throw, *])

private theorem core_min {t : TState} {a b : Value} {d ra rb : Nat}
    (h1 : t.regs ra = some a) (h2 : t.regs rb = some b) :
    execLocal L g t (.float (minInstr d ra rb)) =
      (coreMin a b).map fun v => PTX.next (setReg t d v) := by
  have lane_eq : ∀ xs, (minInstr d ra rb).lane xs = minI.lane xs := fun _ => rfl
  cases hxa : classify .f32 a with
  | error e => core_reg
  | ok xa =>
  cases hxb : classify .f32 b with
  | error e => core_reg
  | ok xb =>
  cases hlane : FloatInstr.lane minI [xa, xb] with
  | none => core_reg
  | some o => cases o <;> core_reg

private theorem core_cmp {t : TState} {m : Value} (h : t.regs 1546 = some m) :
    execLocal L g t (.float cmpI) = (coreCmp m).map fun r => PTX.next (setReg t 170 (.pred r)) := by
  cases hxa : classify .f32 m with
  | error e => core_reg
  | ok xa =>
  cases hxb : classify .f32 (.bits 32 (BitVec.ofNat 64 1065353216)) with
  | error e => core_reg
  | ok xb =>
  cases hlane : FloatInstr.lane cmpI [xa, xb] with
  | none => core_reg
  | some o =>
    cases o with
    | pred r => core_reg
    | val v => simp [FloatInstr.lane, FloatInstr.rule] at hlane

/-- The local step of a two-register minimum in the reduction. -/
theorem exec_min_at {t : TState} {a b : Value} {d ra rb : Nat}
    (hpc : 2243 ≤ t.pc ∧ t.pc ≤ 2257) (h1 : t.regs ra = some a) (h2 : t.regs rb = some b) :
    execLocalA Assumptions.all L g t (.float (minInstr d ra rb)) =
      (minV a b).map fun v => PTX.next (setReg t d v) := by
  rw [rule_at hpc (.inl rfl) rfl, ideal_min h1 h2]
  unfold minV Step.idealOr
  cases hv : Step.idealBin (fun x y => some (min x y)) a b with
  | none => exact core_min h1 h2
  | some r => cases r <;> rfl

/-- **The local step of the comparison at pc 2257.** -/
theorem exec_cmp {t : TState} {m : Value} (hpc : t.pc = 2257) (h : t.regs 1546 = some m) :
    execLocalA Assumptions.all L g t (.float cmpI) =
      (cmpB m).map fun r => PTX.next (setReg t 170 (.pred r)) := by
  have hi : cmpV m = (cmpIdeal m).map (Except.map Value.pred) := by
    unfold cmpV cmpIdeal
    rcases Assumption.readEReal .f32 m with _ | (e | x)
    · rfl
    · rfl
    rcases Assumption.readEReal .f32 (.bits 32 (BitVec.ofNat 64 1065353216)) with
      _ | (e | y) <;> rfl
  rw [rule_at (by omega) (.inr rfl) rfl, ideal_cmp h, hi]
  unfold cmpB
  cases hv : cmpIdeal m with
  | none => exact core_cmp h
  | some r => cases r <;> rfl

/-- **The decision depends only on the sent and received words.** -/
theorem skipRescale_eq (a b : Value) :
    skipRescale L g a b = ((minV a b).bind cmpB).toOption.getD false := by
  let t : TState := {pc := 2256, regs := fun r =>
    if r = 1544 then some a else if r = 1545 then some b else none}
  unfold skipRescale
  rw [code_min, code_cmp]
  have hpc : 2243 ≤ t.pc ∧ t.pc ≤ 2257 := by
    change 2243 ≤ 2256 ∧ 2256 ≤ 2257
    decide
  have hm := exec_min_at (L := L) (g := g) (d := 1546) hpc (a := a) (b := b)
    (ra := 1544) (rb := 1545) rfl rfl
  change Id.run (match execLocalA Assumptions.all L g t (.float minI) with
    | .ok u => match execLocalA Assumptions.all L g u (.float cmpI) with
      | .ok s => pure (decide (s.regs 170 = some (Value.pred true)))
      | _ => pure false
    | _ => pure false) = _
  rw [hm]
  cases h : minV a b with
  | error f => rfl
  | ok m =>
    have hc := exec_cmp (L := L) (g := g) (t := PTX.next (setReg t 1546 m)) (m := m)
      rfl (by simp [PTX.next, setReg])
    simp only [Except.map, Except.bind]
    rw [hc]
    cases cmpB m with
    | error _ => rfl
    | ok r => cases r <;> rfl

/-! ## The crossing -/

/-- The minimum at pc 2256. -/
private theorem seg_min (i : Nat) (v : Carry) (a b : Value) :
    SegL L g 2256 2257
      (fun R => SiteR e L g R0 ⟨.shfl12, i, v⟩ R ∧ R 1544 = some a ∧ R 1545 = some b)
      (fun R => SiteR e L g R0 ⟨.shfl12, i, v⟩ R ∧ ∃ m, minV a b = .ok m ∧ R 1546 = some m) := by
  apply seg_oneL code_min rfl
  rintro t hpc hs ha hf ⟨hB, h1, h2⟩
  rw [exec_min_at (by omega) h1 h2]
  cases hm : minV a b with
  | error f => exact .inl ⟨f, rfl⟩
  | ok m =>
    refine .inr ⟨_, rfl, by simp [PTX.next, setReg, hpc], hs, ha, hf, ?_, m, rfl, ?_⟩
    · exact body_set (mem_writes (pc := 2256) (mem_region (by decide)) (by decide +kernel))
        (by decide) hB
    · simp [PTX.next, setReg]

/-- The comparison at pc 2257. -/
private theorem seg_cmp12 (i : Nat) (v : Carry) (a b : Value) :
    SegL L g 2257 2258
      (fun R => SiteR e L g R0 ⟨.shfl12, i, v⟩ R ∧ ∃ m, minV a b = .ok m ∧ R 1546 = some m)
      (fun R => SiteR e L g R0 ⟨.shfl12, i, v⟩ R ∧ R 170 = some (.pred (skipRescale L g a b))) := by
  apply seg_oneL code_cmp rfl
  rintro t hpc hs ha hf ⟨hB, m, hm, h1546⟩
  rw [exec_cmp hpc h1546]
  cases hq : cmpB m with
  | error f => exact .inl ⟨f, rfl⟩
  | ok r =>
    have eq : skipRescale L g a b = r := by
      rw [skipRescale_eq, hm]
      exact congrArg (fun x : Exec Bool => x.toOption.getD false) hq
    refine .inr ⟨_, rfl, by simp [PTX.next, setReg, hpc], hs, ha, hf, ?_, ?_⟩
    · exact body_set (mem_writes (pc := 2257) (mem_region (by decide)) (by decide +kernel))
        (by decide) hB
    · simp [PTX.next, setReg, eq]

private theorem add_off (w : Nat) (h : w < 2 ^ 23) :
    truncBits 32 (truncBits 32 (BitVec.ofNat 64 w) + truncBits 32 256#64) =
      BitVec.ofNat 64 (256 + w) := by
  apply BitVec.eq_of_toNat_eq
  simp only [truncBits, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

/-- The accumulator's address over a zero base word at pc 2259. -/
private theorem seg_acc (hE : EntryRegs e L g R0) (hb : e.base = b32 0) {i : Nat} {d : D} :
    SegL L g 2259 2260 (fun R => BodyR e L g R0 i R ∧ RoundRegs L i R ∧ MidRegs e d R)
      (fun R => (BodyR e L g R0 i R ∧ RoundRegs L i R ∧ MidRegs e d R) ∧
        R 1611 = some (b32 (256 + offOf d.held.base))) := by
  refine (seg_eval (L := L) (g := g) (R0 := R0) (a := 2259) (b := 2260)
    (p := spath [2259]) (keep := keepBody ++ [504, 874, 875, 506, 1676])
    (C := fun R => (Early e (g % L.block) { regs := R } ∧ LoopRegs e i { regs := R }) ∧
      RoundRegs L i R ∧ MidRegs e d R)
    (Q := fun R => R 1611 = some (b32 (256 + offOf d.held.base)))
    (spath_table (by decide +kernel)) (by decide +kernel) (spath_region (by decide))
    (by decide +kernel) ?_ ?_).mono
    (fun _ h => ⟨h.1.1, ⟨h.1.2.1, h.1.2.2⟩, h.2⟩)
    (fun _ h => ⟨⟨⟨h.1, h.2.1.1⟩, h.2.1.2⟩, h.2.2⟩)
  · refine stable_and (stable_and ?_ ?_) (stable_and (stable_round (by decide))
      (stable_mid (by decide)))
    · intro R R' k _ h
      simp only [Early] at h ⊢; soft_regs
      exact ⟨(k 496 (by decide)).trans h.1, (k 497 (by decide)).trans h.2.1,
        (k 175 (by decide)).trans h.2.2.1, (k 1956 (by decide)).trans h.2.2.2⟩
    · intro R R' k _ h
      simp only [LoopRegs] at h ⊢; soft_regs
      exact ⟨(k 1958 (by decide)).trans h.1, (k 1959 (by decide)).trans h.2.1,
        (k 2446 (by decide)).trans h.2.2.1, (k 1913 (by decide)).trans h.2.2.2.1,
        (k 1993 (by decide)).trans h.2.2.2.2.1, (k 502 (by decide)).trans h.2.2.2.2.2⟩
  rintro t hpc hs ha hf hF ⟨-, -, h506, -⟩
  have h491 : t.regs 491 = some (b32 256) :=
    (hF 491 (input_fresh (by simp))).trans (hE.tm256 hb)
  have lt : offOf d.held.base < 2 ^ 23 := by unfold offOf; omega
  generalize offOf d.held.base = w at h506 lt ⊢
  simp only [reduceSPath]
  apply Exists.intro; constructor
  · pcc_unroll_run [h506, h491, hpc]
  · refine ⟨rfl, hs, ha, rfl, ?_⟩
    simp only [PTX.V5.Tactics.reduceToRegsOver, b32, Option.some.injEq,
      Value.bits.injEq, true_and]
    exact add_off w lt

/-- **From the rescale decision to the site it chooses.** -/
private theorem seg_decide (hE : EntryRegs e L g R0) (i : Nat) (v : Carry) (a b : Value) :
    SegL L g 2256 (Site.pc (if skipRescale L g a b then .bar20 else .ldO))
      (fun R => SiteR e L g R0 ⟨.shfl12, i, v⟩ R ∧ R 1544 = some a ∧ R 1545 = some b)
      (AtR e L g R0 ⟨if skipRescale L g a b then .bar20 else .ldO, i, v⟩) := by
  have hbr := seg_braL (L := L) (g := g)
    (P := fun R => SiteR e L g R0 ⟨.shfl12, i, v⟩ R ∧ R 170 = some (.pred (skipRescale L g a b)))
    (pc := 2258) (target := 949) (p := 170) (neg := false) (uni := false)
    (skipRescale L g a b) (slook_code (by kernel_rfl)) (by decide) (fun R h => h.2)
  refine (seg_min i v a b).comp ((seg_cmp12 i v a b).comp (hbr.comp ?_))
  cases skipRescale L g a b
  · change SegL L g 2259 2260 _ _
    refine SegL.cases (e.base = b32 0) (fun h0 => ?_) (fun h0 => ?_)
    · refine (seg_acc hE h0 (d := ⟨.shfl12, i, v⟩)).mono
        (fun R h => ⟨h.1.1, h.1.2.1, h.1.2.2⟩) ?_
      rintro R ⟨⟨hB, hR, hM⟩, h1611⟩
      exact atR_body rfl (by simp [Guarded]) ⟨hB, hR, hM, fun _ => h1611⟩
    · refine (hv (offs := []) (keep := keepBody ++ [504, 874, 875, 506, 1676]) (by decide)
        (by decide) (by kernel_rfl)
        (P := fun R => BodyR e L g R0 i R ∧ RoundRegs L i R ∧ MidRegs e ⟨.shfl12, i, v⟩ R)
        (stable_and (stable_body (by decide)) (stable_and (stable_round (by decide))
          (stable_mid (by decide)))) (by simp)).mono
        (fun R h => ⟨h.1.1, h.1.2.1, h.1.2.2⟩) ?_
      rintro R ⟨hB, hR, hM⟩
      exact atR_body rfl (by simp [Guarded]) ⟨hB, hR, hM, fun h => absurd h h0⟩
  · exact (body_hv (s := .bar20) (by decide) (by decide) (by kernel_rfl) rfl
      (by simp [Guarded])).mono (fun R h => h.1) (fun R h => h)

/-- The event of the last reduction shuffle. -/
private theorem shfl12_event {t u : TState} {pc : Nat} {ev : Event}
    (hf : Fires pc (eventTmpl Assumptions.all L g t Cert.Shard4.instr_shfl_12.op) ev (some u)) :
    ∃ av bv cv recv ok, t.regs 1544 = some av ∧ ev = ⟨pc, .shfl .bfly av bv cv recv ok⟩ ∧
      u = PTX.next (setReg t 1545 recv) := by
  obtain ⟨av, bv, cv, recv, ok, ha, he, hu⟩ := shfl_event (L := L) (g := g) (t := t)
    (m := .bfly) (d := 1545) (a := .reg 1544) (b := .imm 1) (c := .imm 31)
    (mask := .imm (-1)) hf
  refine ⟨av, bv, cv, recv, ok, ?_, he, hu⟩
  simp only [readValue, readReg] at ha
  split at ha
  · rename_i w hw
    cases ha
    exact hw
  · cases ha

/-- **The step at the rescale decision.** -/
theorem step_shfl12 (hE : EntryRegs e L g R0) (i : Nat) (v : Carry) :
    StepAtL e L g R0 ⟨.shfl12, i, v⟩ := by
  refine stepAt_of Cert.Shard4.code_shfl_12 rfl (.inl rfl) ?_
  intro t ev u ha hi hf
  right
  obtain ⟨av, bv, cv, recv, ok, h1544, rfl, rfl⟩ := shfl12_event hf
  refine ⟨⟨if skipRescale L g av recv then .bar20 else .ldO, i, v⟩, rfl,
    inv_body hi rfl (by split <;> rfl), ?_⟩
  have hpc : t.pc = 2255 := ha.1
  refine seg_decide hE i v av recv _ (by simp [PTX.next, setReg, hpc]) ha.2.1 ha.2.2.1
    ha.2.2.2.1 ⟨?_, ?_, ?_⟩
  · exact body_set (mem_writes (pc := 2255) (mem_region (by decide)) (by decide +kernel))
      (by decide) (site_of ha rfl)
  · simp [PTX.next, setReg, h1544]
  · simp [PTX.next, setReg]

end
end PTX.Kernels.InklingRelDecode.Proof.Ref.Softmax

end
end

/-! ## Ref.SoftmaxV5StepsA -/

section

public section

/-! # Steps of the fixed-successor sites (`Ref/SoftmaxV5StepsA.lean`) -/

namespace PTX.Kernels.InklingRelDecode.Proof.Ref.Softmax
open PTX PTX.V5 PTX.V5.Core PTX.V5.Cert PTX.EventFrame
open PTX.Kernels.InklingRelDecode.Proof.Softmax.Control

noncomputable section

set_option maxRecDepth 8000

variable {L : Launch} {g : Nat} {e : Entry} {R0 : Nat → Option Value}

/-- **A body site with a fixed body successor in the same round.** -/
theorem step_body {s s' : Site} {i : Nat} {v : Carry} {ins : Instr}
    (hcode : kernel.code[Site.pc s]? = some ins) (hloc : ins.op.isLocal = false)
    (hg : guardOk ⟨s, i, v⟩ ins.guard)
    (hfr : ∀ t, Plain t → CallbackFrame (EvPost t (writesOf ins.op))
      (eventTmpl Assumptions.all L g t ins.op))
    (hn : ∀ {t ev u}, Fires (Site.pc s) (eventTmpl Assumptions.all L g t ins.op) ev (some u) →
      ∃ v', Proof.Softmax.Control.next e L g ⟨s, i, v⟩ ev = some (some ⟨s', i, v'⟩) ∧
        v'.base = v.base)
    (hs : SiteBody s) (hs' : SiteBody s') (hpc : 574 ≤ Site.pc s ∧ Site.pc s < 2332)
    (hW : ∀ r ∈ writesOf ins.op, r ∉ keepSite)
    (hx : ∀ R, Late e ⟨s, i, v⟩ R → Late e ⟨s', i, v⟩ R)
    (hseg : SegL L g (Site.pc s + 1) (Site.pc s') (SiteR e L g R0 ⟨s', i, v⟩)
      (AtR e L g R0 ⟨s', i, v⟩)) :
    StepAtL e L g R0 ⟨s, i, v⟩ := by
  have hi : instrAt (Site.pc s) = ins := by simp [instrAt, hcode]
  refine step_cross hcode hloc hg hfr hn (fun v' hi => inv_body hi hs hs') ?_ (fun _ => hseg)
  intro t R ha h
  have hw : ∀ r ∈ writesOf ins.op, r ∈ softmaxWrites ∧ r ∉ keepSite :=
    fun r hr => ⟨event_writes (.inl hpc) r (hi ▸ hr), hW r hr⟩
  obtain ⟨hB, hR, hL⟩ := body_post ha hs hw h
  exact ⟨hB, hR, hx R hL⟩

/-- A `go` transition. -/
theorem go_next {s s' : Site} {i : Nat} {v : Carry} {ev : Event}
    (h : ∀ ev, Proof.Softmax.Control.next e L g ⟨s, i, v⟩ ev = some (some ⟨s', i, v⟩)) :
    ∃ v', Proof.Softmax.Control.next e L g ⟨s, i, v⟩ ev = some (some ⟨s', i, v'⟩) ∧
      v'.base = v.base :=
  ⟨v, h ev, rfl⟩

private theorem shfl_kind {t u : TState} {pc : Nat} {ev : Event} {w : WarpInstr} {m : ShflMode}
    {d : Nat} {a b c mask : Opnd} (hw : warpTmpl L g t w = shflTmpl L g t m d none a b c mask)
    (hf : Fires pc (eventTmpl Assumptions.all L g t (.warp w)) ev (some u)) :
    ∃ av bv cv recv ok, ev = ⟨pc, .shfl m av bv cv recv ok⟩ := by
  change Fires pc (warpTmpl L g t w) ev (some u) at hf
  rw [hw] at hf
  obtain ⟨av, bv, cv, recv, ok, -, he, -⟩ := shfl_event hf
  exact ⟨av, bv, cv, recv, ok, he⟩

/-! ## The broadcast before the score load (pc 1261) -/

section Bcast
variable {i : Nat}

/-- The loop and round registers with the score column of a zero base word. -/
@[expose] def PreB (e : Entry) (L : Launch) (g : Nat) (R0 : Nat → Option Value) (i : Nat)
    (R : Nat → Option Value) : Prop :=
  BodyR e L g R0 i R ∧ RoundRegs L i R ∧ (e.base = b32 0 → R 943 = some (b32 (i % 2 * 128)))

private theorem preB_set {r : Nat} {x : Value} {R : Nat → Option Value}
    (hd : r ∈ softmaxWrites) (hk : r ∉ keepBody ++ [504, 874, 875, 943])
    (h : PreB e L g R0 i R) : PreB e L g R0 i (Function.update R r (some x)) := by
  have k : ∀ q ∈ keepBody ++ [504, 874, 875, 943], Function.update R r (some x) q = R q :=
    fun q hq => Function.update_of_ne (by rintro rfl; exact hk hq) _ _
  obtain ⟨hB, hR, h943⟩ := h
  have w : ∀ q, q ∉ softmaxWrites → Function.update R r (some x) q = R q :=
    fun q hq => Function.update_of_ne (by rintro rfl; exact hq hd) _ _
  refine ⟨stable_body (fun _ h => List.mem_append_left _ h) R _ k w hB,
    stable_round (fun q h => List.mem_append_right _ (by simp at h ⊢; omega)) R _ k w hR,
    fun hb => (k 943 (by decide)).trans (h943 hb)⟩

private theorem read_none {t : TState} {r : Nat} {v : Value} (hr : t.regs r = some v)
    (hv : bitsOf v = none) : ∃ f, readBits L g t 32 (.reg r) = .error f := by
  cases v with
  | bits => simp [bitsOf] at hv
  | ptr => exact ⟨_, by simp [readBits, readReg, hr, bind, Except.bind]; rfl⟩
  | policy => exact ⟨_, by simp [readBits, readReg, hr, bind, Except.bind]; rfl⟩
  | _ =>
    simp only [bitsOf, Option.map_eq_none_iff] at hv
    refine ⟨.typeMismatch, ?_⟩
    simp only [readBits, readReg, hr, bind, Except.bind, pure, Except.pure]
    rw [hv]
    rfl

private theorem read_some {t : TState} {r : Nat} {v : Value} {x : BitVec 64}
    (hr : t.regs r = some v) (hv : bitsOf v = some x) :
    readBits L g t 32 (.reg r) = .ok (truncBits 32 x) := by
  cases v with
  | bits w' y =>
    simp only [bitsOf, Option.some.injEq] at hv
    subst hv
    simp [readBits, readReg, hr, bind, Except.bind, pure, Except.pure]
  | ptr => simp [bitsOf] at hv
  | policy => simp [bitsOf, Value.bitPattern] at hv
  | _ =>
    simp only [bitsOf] at hv
    obtain ⟨n, hn, rfl⟩ := Option.map_eq_some_iff.mp hv
    simp only [readBits, readReg, hr, bind, Except.bind, pure, Except.pure]
    rw [hn]

/-- The shift of the received word at pc 1262. -/
private theorem seg_shl (rv : Value) :
    SegL L g 1262 1263 (fun R => PreB e L g R0 i R ∧ R 944 = some rv)
      (fun R => PreB e L g R0 i R ∧
        R 945 = some (b32 (((bitsOf rv).getD 0).toNat * 2 ^ 21 % 2 ^ 32))) := by
  apply seg_oneL (op := .int ⟨.shl, .int .b 32, false, [some 945], [.reg 944, .imm 21]⟩)
    (slook_code (by kernel_rfl)) rfl
  rintro t hpc hs ha hf ⟨hP, h944⟩
  rw [execLocalA_plain (by rw [hpc]; decide) rfl]
  have hrule : (Op.int ⟨.shl, .int .b 32, false, [some 945], [.reg 944, .imm 21]⟩).rule =
      some .threadInt := rfl
  cases hx : bitsOf rv with
  | none =>
    obtain ⟨f, hf⟩ := read_none (L := L) (g := g) h944 hx
    refine .inl ⟨f, ?_⟩
    simp only [execLocal, hrule, execInt, DType.width, hf, bind, Except.bind]
  | some x =>
    have hex : execLocal L g t
        (.int ⟨.shl, .int .b 32, false, [some 945], [.reg 944, .imm 21]⟩) =
        .ok (PTX.next (setReg t 945 (b32 (x.toNat * 2 ^ 21 % 2 ^ 32)))) := by
      simp only [execLocal, hrule, execInt, DType.width, read_some h944 hx, bind,
        Except.bind]
      have h21 : (truncBits 32 (BitVec.ofInt 64 21)).toNat = 21 := by
        simp [truncBits]
      have hval : truncBits 32 (truncBits 32 x <<< 21) =
          BitVec.ofNat 64 (x.toNat * 2 ^ 21 % 2 ^ 32) := by
        apply BitVec.eq_of_toNat_eq
        simp only [truncBits, BitVec.toNat_ofNat, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
        omega
      simp only [readBits, pure, Except.pure]
      rw [h21]
      simp only [ge_iff_le, Nat.reduceLeDiff, ↓reduceIte, hval]
      rfl
    refine .inr ⟨_, hex, by simp [PTX.next, setReg, hpc], hs, ha, hf, ?_, ?_⟩
    · exact preB_set (mem_writes (pc := 1262) (mem_region (by decide)) (by decide +kernel))
        (by decide) hP
    · simp [PTX.next, setReg]

/-- The mask keeps bits 21 and 22 of the shifted word. -/
private theorem and_lane (m : Nat) :
    (m * 2097152 % 4294967296 &&& 6291456) % 4294967296 = m % 4 * 2097152 := by
  have h1 : m * 2097152 % 4294967296 = (m % 2048) <<< 21 := by
    rw [Nat.shiftLeft_eq]
    omega
  have h2 : (6291456 : Nat) = 3 <<< 21 := by rw [Nat.shiftLeft_eq]
  have h3 : (m % 2048) &&& 3 = m % 4 := by
    have := Nat.and_two_pow_sub_one_eq_mod (m % 2048) 2
    norm_num at this
    rw [this]
  rw [h1, h2, ← Nat.shiftLeft_and_distrib, h3, Nat.shiftLeft_eq]
  have := Nat.mod_lt m (by decide : 0 < 4)
  norm_num
  omega

private theorem mask_bits (n : Nat) :
    Value.bits 32 (truncBits 32 (BitVec.ofNat 64 (n * 2 ^ 21 % 2 ^ 32)) &&&
      truncBits 32 (BitVec.ofInt 64 6291456)) = b32 (n % 4 * 2 ^ 21) := by
  change _ = Value.bits 32 _
  congr 1
  apply BitVec.eq_of_toNat_eq
  have h := and_lane n
  have h1 : (BitVec.ofInt 64 6291456).toNat = 6291456 := by decide
  simp only [truncBits, BitVec.toNat_and, BitVec.toNat_ofNat, h1]
  have e1 : n * 2 ^ 21 % 2 ^ 32 % 2 ^ 64 % 2 ^ 32 % 2 ^ 64 = n * 2097152 % 4294967296 := by
    omega
  have e2 : 6291456 % 2 ^ 32 % 2 ^ 64 = 6291456 := by norm_num
  have hb : (n * 2097152 % 4294967296 &&& 6291456) ≤ 6291456 := Nat.and_le_right
  rw [e1, e2]
  omega

/-- The lane field of the received word at pc 1263. -/
private theorem seg_and (n : Nat) :
    SegL L g 1263 1264 (fun R => PreB e L g R0 i R ∧ R 945 = some (b32 (n * 2 ^ 21 % 2 ^ 32)))
      (fun R => PreB e L g R0 i R ∧ R 506 = some (b32 (n % 4 * 2 ^ 21))) := by
  apply seg_oneL (op := .int ⟨.and, .int .b 32, false, [some 506], [.reg 945, .imm 6291456]⟩)
    (slook_code (by kernel_rfl)) rfl
  rintro t hpc hs ha hf ⟨hP, h945⟩
  rw [execLocalA_plain (by rw [hpc]; decide) rfl]
  have hrule : (Op.int ⟨.and, .int .b 32, false, [some 506], [.reg 945, .imm 6291456]⟩).rule =
      some .threadInt := rfl
  have hex : execLocal L g t
      (.int ⟨.and, .int .b 32, false, [some 506], [.reg 945, .imm 6291456]⟩) =
      .ok (PTX.next (setReg t 506 (b32 (n % 4 * 2 ^ 21)))) := by
    have hm := mask_bits n
    simp only [b32] at h945 hm
    simp only [execLocal, hrule, execInt, DType.width, bind, Except.bind, Nat.reduceEqDiff,
      ↓reduceIte, readBits, readReg, h945, pure, Except.pure, hm]
    rfl
  refine .inr ⟨_, hex, by simp [PTX.next, setReg, hpc], hs, ha, hf, ?_, ?_⟩
  · exact preB_set (mem_writes (pc := 1263) (mem_region (by decide)) (by decide +kernel))
      (by decide) hP
  · simp [PTX.next, setReg]

/-- The score tile's address over a zero base word at pc 1264. -/
private theorem seg_add (hb : e.base = b32 0) (w : Nat) (hw : w < 2 ^ 23) :
    SegL L g 1264 1265 (fun R => PreB e L g R0 i R ∧ R 506 = some (b32 w))
      (fun R => (BodyR e L g R0 i R ∧ RoundRegs L i R) ∧ R 506 = some (b32 w) ∧
        R 1676 = some (b32 (i % 2 * 128 + w))) := by
  apply seg_oneL (op := .int ⟨.add, .int .s 32, false, [some 1676], [.reg 943, .reg 506]⟩)
    (slook_code (by kernel_rfl)) rfl
  rintro t hpc hs ha hf ⟨⟨hB, hR, h943⟩, h506⟩
  have h943 := h943 hb
  rw [execLocalA_plain (by rw [hpc]; decide) rfl]
  have hrule : (Op.int ⟨.add, .int .s 32, false, [some 1676], [.reg 943, .reg 506]⟩).rule =
      some .threadInt := rfl
  have hsum : Value.bits 32 (truncBits 32 (truncBits 32 (BitVec.ofNat 64 (i % 2 * 128)) +
      truncBits 32 (BitVec.ofNat 64 w))) = b32 (i % 2 * 128 + w) := by
    change _ = Value.bits 32 _
    congr 1
    apply BitVec.eq_of_toNat_eq
    simp only [truncBits, BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  have hex : execLocal L g t
      (.int ⟨.add, .int .s 32, false, [some 1676], [.reg 943, .reg 506]⟩) =
      .ok (PTX.next (setReg t 1676 (b32 (i % 2 * 128 + w)))) := by
    simp only [b32] at h943 h506 hsum
    simp only [execLocal, hrule, execInt, DType.width, bind, Except.bind, readValue, readBits,
      readReg, h943, h506, pure, Except.pure, hsum]
    rfl
  have k : ∀ q, q ≠ 1676 → (PTX.next (setReg t 1676 (b32 (i % 2 * 128 + w)))).regs q =
      t.regs q := fun q hq => Function.update_of_ne hq _ _
  have w1 : 1676 ∈ softmaxWrites :=
    mem_writes (pc := 1264) (mem_region (by decide)) (by decide +kernel)
  refine .inr ⟨_, hex, by simp [PTX.next, setReg, hpc], hs, ha, hf, ⟨?_, ?_⟩, ?_, ?_⟩
  · exact stable_body (keep := keepBody) (fun _ h => h) _ _ (fun q hq => k q (by
      rintro rfl; revert hq; decide)) (fun q hq => k q (by rintro rfl; exact hq w1)) hB
  · exact stable_round (keep := [504, 874, 875]) (fun _ h => h) _ _
      (fun q hq => k q (by rintro rfl; revert hq; decide))
      (fun q hq => k q (by rintro rfl; exact hq w1)) hR
  · exact (k 506 (by decide)).trans h506
  · simp [PTX.next, setReg]

/-- From the broadcast's received word to the score load. -/
private theorem seg_bcast (v : Carry) (rv : Value) :
    SegL L g 1262 1265 (fun R => PreB e L g R0 i R ∧ R 944 = some rv)
      (AtR e L g R0 ⟨.ldS, i, {v with base := rv}⟩) := by
  have lt : ((bitsOf rv).getD 0).toNat % 4 * 2 ^ 21 < 2 ^ 23 := by omega
  refine (seg_shl rv).comp ((seg_and _).comp ?_)
  refine SegL.cases (e.base = b32 0) (fun hb => ?_) (fun hb => ?_)
  · refine (seg_add hb _ lt).mono (fun _ h => h) ?_
    rintro R ⟨⟨hB, hR⟩, h506, h1676⟩
    exact atR_body rfl (by simp [Guarded]) ⟨hB, hR, h506, fun _ => h1676⟩
  · refine (hv (L := L) (g := g) (a := 1264) (b := 1265) (offs := [])
      (keep := keepBody ++ [504, 874, 875, 506])
      (P := fun R => (BodyR e L g R0 i R ∧ RoundRegs L i R) ∧
        R 506 = some (b32 (((bitsOf rv).getD 0).toNat % 4 * 2 ^ 21)))
      (by decide) (by decide) (by kernel_rfl)
      (stable_and (stable_and (stable_body (by decide)) (stable_round (by decide)))
        (stable_reg (by decide))) (by simp)).mono
      (fun _ h => ⟨⟨h.1.1, h.1.2.1⟩, h.2⟩) ?_
    rintro R ⟨⟨hB, hR⟩, h506⟩
    exact atR_body rfl (by simp [Guarded]) ⟨hB, hR, h506, fun h => absurd h hb⟩

/-- **The broadcast before the score load** records the received word. -/
theorem step_shfl4 {v : Carry} : StepAtL e L g R0 ⟨.shfl4, i, v⟩ := by
  refine stepAt_of Cert.Shard2.code_shfl_4 rfl (.inl rfl) ?_
  intro t ev u ha hi hf
  right
  obtain ⟨av, bv, cv, rv, ok, -, rfl, rfl⟩ := shfl_event (L := L) (g := g) (t := t)
    (m := .idx) (d := 944) (a := .reg 464) (b := .imm 0) (c := .imm 31) (mask := .imm (-1)) hf
  refine ⟨⟨.ldS, i, {v with base := rv}⟩, rfl, inv_body hi rfl rfl, ?_⟩
  have hpc : t.pc = 1261 := ha.1
  obtain ⟨hB, hR, h943⟩ := site_of ha rfl
  refine seg_bcast v rv _ (by simp [PTX.next, setReg, hpc]) ha.2.1 ha.2.2.1 ha.2.2.2.1 ⟨?_, ?_⟩
  · exact preB_set (mem_writes (pc := 1261) (mem_region (by decide)) (by decide +kernel))
      (by decide) ⟨hB, hR, h943⟩
  · simp [PTX.next, setReg]

end Bcast

/-! ## The sites -/

section Sites
variable {i : Nat} {v : Carry}

theorem step_ldS : StepAtL e L g R0 ⟨.ldS, i, v⟩ :=
  step_body (s' := .waitLd) Cert.Shard2.code_tc_4 rfl (.inl rfl) (fun t hp => ev_tcLd hp)
    (fun _ => ⟨v, rfl, rfl⟩) rfl rfl (by decide) (by decide) (fun _ h => h)
    (body_hv (by decide) (by decide) (by kernel_rfl) rfl (by simp [Guarded]))

theorem step_waitLd : StepAtL e L g R0 ⟨.waitLd, i, v⟩ :=
  step_body (s' := .shfl5) Cert.Shard2.code_tc_5 rfl (.inl rfl) (fun t hp => ev_tcWaitLd hp)
    (fun _ => ⟨v, rfl, rfl⟩) rfl rfl (by decide) (by decide) (fun _ h => h)
    (body_hv (by decide) (by decide) (by kernel_rfl) rfl (by simp [Guarded]))

theorem step_shfl5 : StepAtL e L g R0 ⟨.shfl5, i, v⟩ :=
  step_body (s' := .shfl6) Cert.Shard3.code_shfl_5 rfl (.inl rfl)
    (fun t hp => ev_shfl rfl (by decide) hp) (fun _ => ⟨v, rfl, rfl⟩) rfl rfl (by decide)
    (by decide) (fun _ h => h)
    (body_hv (by decide) (by decide) (by kernel_rfl) rfl (by simp [Guarded]))

theorem step_bar22 : StepAtL e L g R0 ⟨.bar22, i, v⟩ :=
  step_body (s' := .shfl7) Cert.Shard4.code_bar_22 rfl (.inl rfl) (fun t hp => ev_barN hp)
    (fun _ => ⟨v, rfl, rfl⟩) rfl rfl (by decide) (by decide) (fun _ h => h)
    (body_here rfl (by simp [Guarded]))

private theorem fold_step {s s' : Site} {ins : Instr} {w : WarpInstr} {m : ShflMode} {d : Nat}
    {a b c mask : Opnd} (hcode : kernel.code[Site.pc s]? = some ins) (hop : ins.op = .warp w)
    (hgd : ins.guard = none)
    (hw : ∀ t : TState, warpTmpl L g t w = shflTmpl L g t m d none a b c mask)
    (hd : d ∈ writesOf (.warp w))
    (hn : ∀ m' av bv cv recv ok, Proof.Softmax.Control.next e L g ⟨s, i, v⟩
      ⟨Site.pc s, .shfl m' av bv cv recv ok⟩ =
        some (some ⟨s', i, { v with word := av, peer := recv }⟩))
    (hs : SiteBody s) (hs' : SiteBody s') (hpc : 574 ≤ Site.pc s ∧ Site.pc s < 2332)
    (hW : ∀ r ∈ writesOf ins.op, r ∉ keepSite)
    (hx : ∀ R, Late e ⟨s, i, v⟩ R → Late e ⟨s', i, v⟩ R)
    (hseg : SegL L g (Site.pc s + 1) (Site.pc s') (SiteR e L g R0 ⟨s', i, v⟩)
      (AtR e L g R0 ⟨s', i, v⟩)) :
    StepAtL e L g R0 ⟨s, i, v⟩ := by
  refine step_body hcode (by rw [hop]; rfl) (.inl hgd) (fun t hp => hop ▸ ev_shfl (hw t) hd hp)
    ?_ hs hs' hpc hW hx hseg
  intro t ev u hf
  rw [hop] at hf
  obtain ⟨av, bv, cv, recv, ok, rfl⟩ := shfl_kind (hw t) hf
  exact ⟨_, hn _ av bv cv recv ok, rfl⟩

theorem step_shfl7 : StepAtL e L g R0 ⟨.shfl7, i, v⟩ :=
  fold_step (s := .shfl7) (s' := .shfl8) Cert.Shard4.code_shfl_7 rfl rfl (fun _ => rfl) (by decide)
    (fun _ _ _ _ _ _ => rfl) rfl rfl (by decide) (by decide) (fun _ h => h)
    (body_hv (by decide) (by decide) (by kernel_rfl) rfl (by simp [Guarded]))

theorem step_shfl8 : StepAtL e L g R0 ⟨.shfl8, i, v⟩ :=
  fold_step (s := .shfl8) (s' := .shfl9) Cert.Shard4.code_shfl_8 rfl rfl (fun _ => rfl) (by decide)
    (fun _ _ _ _ _ _ => rfl) rfl rfl (by decide) (by decide) (fun _ h => h)
    (body_hv (by decide) (by decide) (by kernel_rfl) rfl (by simp [Guarded]))

theorem step_shfl9 : StepAtL e L g R0 ⟨.shfl9, i, v⟩ :=
  fold_step (s := .shfl9) (s' := .shfl10) Cert.Shard4.code_shfl_9 rfl rfl (fun _ => rfl) (by decide)
    (fun _ _ _ _ _ _ => rfl) rfl rfl (by decide) (by decide) (fun _ h => h)
    (body_hv (by decide) (by decide) (by kernel_rfl) rfl (by simp [Guarded]))

theorem step_shfl10 : StepAtL e L g R0 ⟨.shfl10, i, v⟩ :=
  fold_step (s := .shfl10) (s' := .store10) Cert.Shard4.code_shfl_10 rfl rfl (fun _ => rfl)
    (by decide)
    (fun _ _ _ _ _ _ => rfl) rfl rfl (by decide) (by decide) (fun _ h => h)
    (body_hv (by decide) (by decide) (by kernel_rfl) rfl (by simp [Guarded]))

theorem step_store10 : StepAtL e L g R0 ⟨.store10, i, v⟩ :=
  step_body (s' := .bar23) Cert.Shard4.code_store_10 rfl (.inl rfl)
    (fun t hp => ev_store rfl rfl rfl rfl rfl rfl hp) (fun _ => ⟨v, rfl, rfl⟩) rfl rfl
    (by decide) (by decide) (fun _ h => h) (body_here rfl (by simp [Guarded]))

theorem step_bar23 : StepAtL e L g R0 ⟨.bar23, i, v⟩ :=
  step_body (s' := .ldL) Cert.Shard4.code_bar_23 rfl (.inl rfl) (fun t hp => ev_barN hp)
    (fun _ => ⟨v, rfl, rfl⟩) rfl rfl (by decide) (by decide) (fun _ h => h)
    (body_here rfl (by simp [Guarded]))

theorem step_ldL : StepAtL e L g R0 ⟨.ldL, i, v⟩ := by
  refine step_body (s' := .shfl11) Cert.Shard4.code_load_202 rfl (.inl rfl)
    (fun t hp => ev_load rfl rfl rfl rfl rfl rfl hp) ?_ rfl rfl (by decide) (by decide)
    (fun _ h => h)
    (body_here rfl (by simp [Guarded]))
  intro t ev u hf
  unfold Cert.Shard4.instr_load_202 at hf
  simp only [eventTmpl] at hf
  rw [memTmpl_direct_weakLoad rfl rfl rfl rfl rfl] at hf
  obtain ⟨a, bs, rfl⟩ := load_event hf
  exact ⟨_, rfl, rfl⟩

theorem step_shfl11 : StepAtL e L g R0 ⟨.shfl11, i, v⟩ := by
  refine step_body (s' := .shfl12) Cert.Shard4.code_shfl_11 rfl (.inl rfl)
    (fun t hp => ev_shfl rfl (by decide) hp) ?_ rfl rfl (by decide) (by decide) (fun _ h => h)
    (body_hv (by decide) (by decide) (by kernel_rfl) rfl (by simp [Guarded]))
  intro t ev u hf
  obtain ⟨_, _, _, recv, _, rfl⟩ := shfl_kind rfl hf
  exact ⟨_, rfl, rfl⟩

theorem step_ldO : StepAtL e L g R0 ⟨.ldO, i, v⟩ :=
  step_body (s' := .waitLdO) Cert.Shard4.code_tc_6 rfl (.inl rfl) (fun t hp => ev_tcLd hp)
    (fun _ => ⟨v, rfl, rfl⟩) rfl rfl (by decide) (by decide) (fun _ h => h)
    (body_here rfl (by simp [Guarded]))

theorem step_waitLdO : StepAtL e L g R0 ⟨.waitLdO, i, v⟩ :=
  step_body (s' := .bar24) Cert.Shard4.code_tc_7 rfl (.inl rfl) (fun t hp => ev_tcWaitLd hp)
    (fun _ => ⟨v, rfl, rfl⟩) rfl rfl (by decide) (by decide) (fun _ h => h)
    (body_hv (by decide) (by decide) (by kernel_rfl) rfl (by simp [Guarded]))

theorem step_tmemWait : StepAtL e L g R0 ⟨.tmemWait, i, v⟩ :=
  step_body (s' := .bar21) Cert.Shard1.code_tc_3 rfl (.inl rfl) (fun t hp => ev_tcWaitSt hp)
    (fun _ => ⟨v, rfl, rfl⟩) rfl rfl (by decide) (by decide) (fun _ h => h)
    (body_hv (by decide) (by decide) (by kernel_rfl) rfl (by simp [Guarded]))

theorem step_waitStO : StepAtL e L g R0 ⟨.waitStO, i, v⟩ :=
  step_body (s' := .bar20) Cert.Shard4.code_tc_9 rfl (.inl rfl) (fun t hp => ev_tcWaitSt hp)
    (fun _ => ⟨v, rfl, rfl⟩) rfl rfl (by decide) (by decide) (fun _ h => h)
    ((seg_jmpL (pc := 2330) (target := 949) (uni := true) (slook_code (by kernel_rfl))
      (by decide)).comp
      (body_hv (by decide) (by decide) (by kernel_rfl) rfl (by simp [Guarded])))

/-- A guarded Tensor Memory store whose guard the state predicate makes true. -/
private theorem guarded_body {s s' : Site} {ins : Instr} {p : Nat}
    (hcode : kernel.code[Site.pc s]? = some ins) (hloc : ins.op.isLocal = false)
    (hgd : ins.guard = some (p, false)) (hgp : guardAt (Site.pc s) = p) (hG : Guarded s)
    (hfr : ∀ t, Plain t → CallbackFrame (EvPost t (writesOf ins.op))
      (eventTmpl Assumptions.all L g t ins.op))
    (hn : ∀ ev, Proof.Softmax.Control.next e L g ⟨s, i, v⟩ ev = some (some ⟨s', i, v⟩))
    (_hs' : SiteBody s') (hpc : 574 ≤ Site.pc s ∧ Site.pc s < 2332)
    (hW : ∀ r ∈ writesOf ins.op, r ∉ keepSite)
    (hctl : ∀ R, AtR e L g R0 ⟨s, i, v⟩ R → SiteR e L g R0 ⟨s', i, v⟩ R)
    (hinv : ∀ v', Inv e (g % L.block) ⟨s, i, v⟩ → Inv e (g % L.block) ⟨s', i, v'⟩)
    (hseg : SegL L g (Site.pc s + 1) (Site.pc s') (SiteR e L g R0 ⟨s', i, v⟩)
      (AtR e L g R0 ⟨s', i, v⟩)) :
    StepAtL e L g R0 ⟨s, i, v⟩ := by
  have hi : instrAt (Site.pc s) = ins := by simp [instrAt, hcode]
  refine step_cross hcode hloc (.inr ⟨hG, by rw [hgd, hgp]⟩) hfr (fun _ => ⟨v, hn _, rfl⟩)
    hinv ?_ (fun _ => hseg)
  intro t R ha h
  exact transfer (stable_site (fun _ h => h))
    (fun r hr => ⟨event_writes (.inl hpc) r (hi ▸ hr), hW r hr⟩) (hctl _ (atR_of ha)) h

theorem step_stO : StepAtL e L g R0 ⟨.stO, i, v⟩ :=
  guarded_body (s' := .waitStO) Cert.Shard4.code_tc_8 rfl rfl (by kernel_rfl) trivial
    (fun t hp => ev_tcSt hp) (fun _ => rfl) rfl (by decide) (by decide)
    (fun R ⟨hF, ⟨hE, hL, hR, hT⟩, _⟩ => ⟨⟨hF, hE, hL⟩, hR, hT.1⟩)
    (fun _ hi => inv_body hi rfl rfl)
    (body_here rfl (by simp [Guarded]))

theorem step_tmemSt : StepAtL e L g R0 ⟨.tmemSt, i, v⟩ :=
  guarded_body (s' := .tmemWait) Cert.Shard1.code_tc_2 rfl rfl (by kernel_rfl) trivial
    (fun t hp => ev_tcSt hp) (fun _ => rfl) rfl (by decide) (by decide)
    (fun R ⟨hF, ⟨hE, hL, hR, hT⟩, _⟩ => ⟨⟨hF, hE, hL⟩, hR, hT⟩)
    (fun _ hi => inv_body hi rfl rfl)
    (body_here rfl (by simp [Guarded]))

end Sites

end
end PTX.Kernels.InklingRelDecode.Proof.Ref.Softmax

end
end

/-! ## Ref.SoftmaxV5Loop -/

section

public section

/-! # The loop head, its exit and the round increment (`Ref/SoftmaxV5Loop.lean`)

From the first block's bias loads to the loop head at pc 1049 the softmax code sets the loop
registers; the loop head leaves for the epilogue at the limit, and otherwise computes the next
round's key block and the predicate of the prefetch of its bias. After the `p_ready` arrival the
round increments the loop registers and branches back to the loop head. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Ref.Softmax
open PTX PTX.V5 PTX.V5.Core PTX.V5.Cert
open PTX.Kernels.InklingRelDecode.Proof.Softmax.Control

noncomputable section

set_option maxRecDepth 8000

variable {L : Launch} {g : Nat} {e : Entry} {R0 : Nat → Option Value}

/-- The row words with the frame. -/
@[expose] def EarlyP (e : Entry) (L : Launch) (g : Nat) (R0 : Nat → Option Value)
    (R : Nat → Option Value) : Prop :=
  Frame R0 { regs := R } ∧ Early e (g % L.block) { regs := R }

/-- The loop registers at the loop head of round `i`. -/
@[expose] def HeadR (e : Entry) (i : Nat) (R : Nat → Option Value) : Prop :=
  R 1958 = some (b64 (sx e.blocks)) ∧ R 1959 = some (b64 e.limit) ∧ R 2446 = some (b64 i) ∧
  R 1913 = some (u32 (block e i))

theorem stable_earlyP {keep : List Nat} (hk : ∀ r ∈ [496, 497, 175, 1956], r ∈ keep) :
    Stable keep softmaxWrites (EarlyP e L g R0) := by
  intro R R' hkr hW ⟨hF, hE⟩
  refine ⟨stable_frame R R' hkr hW hF, ?_⟩
  simp only [Early] at hE ⊢
  soft_regs
  obtain ⟨h1, h2, h3, h4⟩ := hE
  exact ⟨(hkr _ (hk 496 (by decide))).trans h1, (hkr _ (hk 497 (by decide))).trans h2,
    (hkr _ (hk 175 (by decide))).trans h3, (hkr _ (hk 1956 (by decide))).trans h4⟩

/-! ## From the first block's bias loads to the loop head -/

/-- The bias loads of the first block are skipped. -/
theorem seg_preSkip :
    SegL L g 680 807 (fun R => EarlyP e L g R0 R ∧ R 85 = some (.pred false))
      (fun R => EarlyP e L g R0 R ∧ R 85 = some (.pred false)) :=
  hv (offs := [(85, false)]) (keep := [496, 497, 175, 1956, 85]) (by decide) (by decide)
    (by kernel_rfl) (stable_and (stable_earlyP (by decide)) (stable_reg (by decide)))
    (fun R h x hx => by simp only [List.mem_singleton] at hx; subst hx; exact h.2)

/-- The sign extension of a 32-bit word to 64 bits. -/
theorem cvt_sx (a : Nat) :
    truncBits 64 (cvtIntBits false .s 64 .s 32 (truncBits 32 (BitVec.ofNat 64 a))) =
      BitVec.ofNat 64 (sx a) := by
  apply BitVec.eq_of_toNat_eq
  simp only [cvtIntBits, intSat, intOf, intBits, truncBits, toSigned, BitVec.toNat_ofNat,
    BitVec.toNat_ofInt, Bool.not_false, ite_true, sx]
  split <;> omega

/-- The 64-bit block count and limit at pc 813. -/
private theorem seg_p2 (hE : EntryRegs e L g R0) (ok : e.Ok) :
    SegL L g 812 814 (fun R => Frame R0 { regs := R } ∧ Early e (g % L.block) { regs := R })
      (fun R => Frame R0 { regs := R } ∧ Early e (g % L.block) { regs := R } ∧
        (R 1958 = some (b64 (sx e.blocks)) ∧ R 1959 = some (b64 e.limit))) := by
  apply seg_eval (p := spath [812, 813]) (keep := [496, 497, 175, 1956])
    (spath_table (by decide +kernel)) (by decide +kernel) (spath_region (by decide))
    (by decide +kernel) (by unfold Early; soft_regs; stab)
  intro t hpc hs ha hf hF _
  obtain ⟨-, -, -, -, h486, h487, -⟩ := input_regs hE hF
  have hb := ok.blockWord; have hl := ok.limitEq
  simp only [reduceSPath]
  apply Exists.intro; constructor
  · pcc_unroll_run [h486, h487, hpc]
  · refine ⟨rfl, hs, ha, rfl, ?_, ?_⟩ <;> pcc_read_eval []
    · rw [cvt_sx]; rfl
    · have hll : e.limit < 2 ^ 31 := by rw [hl]; split <;> omega
      nf_close []

/-- The round index and key block of the first round at pc 947. -/
private theorem seg_p4 (hE : EntryRegs e L g R0) (ok : e.Ok) :
    SegL L g 946 948 (fun R => EarlyP e L g R0 R ∧
        (R 1958 = some (b64 (sx e.blocks)) ∧ R 1959 = some (b64 e.limit)))
      (fun R => EarlyP e L g R0 R ∧
        (R 1958 = some (b64 (sx e.blocks)) ∧ R 1959 = some (b64 e.limit)) ∧
        (R 2446 = some (b64 0) ∧ R 1913 = some (u32 (block e 0)))) := by
  have key := seg_eval (L := L) (g := g) (R0 := R0) (a := 946) (b := 948) (p := spath [946, 947])
    (keep := [496, 497, 175, 1956, 1958, 1959])
    (C := fun R => Early e (g % L.block) { regs := R } ∧
      (R 1958 = some (b64 (sx e.blocks)) ∧ R 1959 = some (b64 e.limit)))
    (Q := fun R => R 2446 = some (b64 0) ∧ R 1913 = some (u32 (block e 0)))
    (spath_table (by decide +kernel)) (by decide +kernel) (spath_region (by decide))
    (by decide +kernel) (by unfold Early; soft_regs; stab) (by
      intro t hpc hs ha hf hF _
      obtain ⟨-, -, h478, -⟩ := input_regs hE hF
      have hk := ok.keyRange
      simp only [reduceSPath]
      apply Exists.intro; constructor
      · pcc_unroll_run [h478, hpc]
      · refine ⟨rfl, hs, ha, rfl, ?_, ?_⟩
        · pcc_read_eval []
        · pcc_read_eval []
          nf_close [block])
  exact key.mono (fun R h => ⟨h.1.1, h.1.2, h.2⟩) (fun R h => ⟨⟨h.1, h.2.1.1⟩, h.2.1.2, h.2.2⟩)

/-- **From the first block's bias loads to the loop head of round 0.** -/
theorem seg_pretail (hE : EntryRegs e L g R0) (ok : e.Ok) :
    SegL L g 807 1049 (EarlyP e L g R0) (fun R => EarlyP e L g R0 R ∧ HeadR e 0 R) := by
  have s1 : SegL L g 807 812 (EarlyP e L g R0) (EarlyP e L g R0) :=
    hv (offs := []) (keep := [496, 497, 175, 1956]) (by decide) (by decide) (by kernel_rfl)
      (stable_earlyP (by decide)) (by simp)
  have s3 : SegL L g 814 946
      (fun R => EarlyP e L g R0 R ∧
        (R 1958 = some (b64 (sx e.blocks)) ∧ R 1959 = some (b64 e.limit)))
      (fun R => EarlyP e L g R0 R ∧
        (R 1958 = some (b64 (sx e.blocks)) ∧ R 1959 = some (b64 e.limit))) :=
    hv (offs := []) (keep := [496, 497, 175, 1956, 1958, 1959]) (by decide) (by decide)
      (by kernel_rfl) (stable_and (stable_earlyP (by decide)) (by stab)) (by simp)
  have s5 : SegL L g 948 1049 (fun R => EarlyP e L g R0 R ∧ HeadR e 0 R)
      (fun R => EarlyP e L g R0 R ∧ HeadR e 0 R) :=
    seg_jmpL (uni := true) (slook_code (by kernel_rfl)) (by decide)
  refine (s1.comp ((seg_p2 hE ok).mono (fun R h => h) (fun R h => ⟨⟨h.1, h.2.1⟩, h.2.2⟩))).comp
    (s3.comp (((seg_p4 hE ok).mono (fun R h => h)
      (fun R h => ⟨h.1, h.2.1.1, h.2.1.2, h.2.2.1, h.2.2.2⟩)).comp s5))


/-! ## The loop head -/

theorem limit_lt (ok : e.Ok) : e.limit < 2 ^ 31 := by
  rw [ok.limitEq]; split <;> omega

/-- The loop-exit predicate at pc 1049. -/
private theorem seg_h1 (ok : e.Ok) {i : Nat} (hi : i ≤ e.limit) :
    SegL L g 1049 1050 (fun R => EarlyP e L g R0 R ∧ HeadR e i R)
      (fun R => (EarlyP e L g R0 R ∧ HeadR e i R) ∧
        R 91 = some (.pred (decide (i = e.limit)))) := by
  have key := seg_eval (L := L) (g := g) (R0 := R0) (a := 1049) (b := 1050) (p := spath [1049])
    (keep := [496, 497, 175, 1956, 1958, 1959, 2446, 1913])
    (C := fun R => Early e (g % L.block) { regs := R } ∧ HeadR e i R)
    (Q := fun R => R 91 = some (.pred (decide (i = e.limit))))
    (spath_table (by decide +kernel)) (by decide +kernel) (spath_region (by decide))
    (by decide +kernel) (by unfold Early HeadR; soft_regs; stab) (by
      rintro t hpc hs ha hf hF ⟨-, -, h1959, h2446, -⟩
      have hl := limit_lt ok
      simp only [reduceSPath]
      apply Exists.intro; constructor
      · pcc_unroll_run [h1959, h2446, hpc]
      · refine ⟨rfl, hs, ha, rfl, ?_⟩
        pcc_read_eval []
        nf_close [])
  exact key.mono (fun R h => ⟨h.1.1, h.1.2, h.2⟩) (fun R h => ⟨⟨⟨h.1, h.2.1.1⟩, h.2.1.2⟩, h.2.2⟩)

/-- The skip predicate of the epilogue at pc 2560. -/
private theorem seg_x1 (hE : EntryRegs e L g R0) (ok : e.Ok) :
    SegL L g 2560 2561 (EarlyP e L g R0)
      (fun R => EarlyP e L g R0 R ∧
        R 173 = some (.pred (decide (e.blocks = 0 ∨ 2 ^ 31 ≤ e.blocks)))) := by
  have key := seg_eval (L := L) (g := g) (R0 := R0) (a := 2560) (b := 2561) (p := spath [2560])
    (keep := [496, 497, 175, 1956])
    (C := fun R => Early e (g % L.block) { regs := R })
    (Q := fun R => R 173 = some (.pred (decide (e.blocks = 0 ∨ 2 ^ 31 ≤ e.blocks))))
    (spath_table (by decide +kernel)) (by decide +kernel) (spath_region (by decide))
    (by decide +kernel) (by unfold Early; soft_regs; stab) (by
      intro t hpc hs ha hf hF _
      obtain ⟨-, -, -, -, h486, -⟩ := input_regs hE hF
      have hb := ok.blockWord
      simp only [reduceSPath]
      apply Exists.intro; constructor
      · pcc_unroll_run [h486, hpc]
      · refine ⟨rfl, hs, ha, rfl, ?_⟩
        pcc_read_eval []
        nf_close [])
  exact key.mono (fun R h => h) (fun R h => ⟨⟨h.1, h.2.1⟩, h.2.2⟩)

/-- The epilogue's poll parity at pc 2564. -/
private theorem seg_x3 :
    SegL L g 2564 2565 (fun R => EarlyP e L g R0 R ∧
        R 173 = some (.pred (decide (e.blocks = 0 ∨ 2 ^ 31 ≤ e.blocks))))
      (fun R => EarlyP e L g R0 R ∧
        R 173 = some (.pred (decide (e.blocks = 0 ∨ 2 ^ 31 ≤ e.blocks))) ∧
        R 1760 = some (b32 0)) := by
  have key := seg_eval (L := L) (g := g) (R0 := R0) (a := 2564) (b := 2565) (p := spath [2564])
    (keep := [496, 497, 175, 1956, 173])
    (C := fun R => Early e (g % L.block) { regs := R } ∧
      R 173 = some (.pred (decide (e.blocks = 0 ∨ 2 ^ 31 ≤ e.blocks))))
    (Q := fun R => R 1760 = some (b32 0))
    (spath_table (by decide +kernel)) (by decide +kernel) (spath_region (by decide))
    (by decide +kernel) (by unfold Early; soft_regs; stab) (by
      intro t hpc hs ha hf hF _
      simp only [reduceSPath]
      apply Exists.intro; constructor
      · pcc_unroll_run [hpc]
      · exact ⟨rfl, hs, ha, rfl, by pcc_read_eval []⟩)
  exact key.mono (fun R h => ⟨h.1.1, h.1.2, h.2⟩) (fun R h => ⟨⟨h.1, h.2.1.1⟩, h.2.1.2, h.2.2⟩)

/-- **The loop exit**: from the loop-exit branch to the epilogue's first poll. -/
theorem seg_exit (hE : EntryRegs e L g R0) (ok : e.Ok) {i : Nat} {v : Carry} :
    SegL L g 2560 2565 (EarlyP e L g R0) (AtR e L g R0 ⟨.epilogue, i, v⟩) := by
  have s2 : SegL L g 2561 2564 (fun R => EarlyP e L g R0 R ∧
        R 173 = some (.pred (decide (e.blocks = 0 ∨ 2 ^ 31 ≤ e.blocks))))
      (fun R => EarlyP e L g R0 R ∧
        R 173 = some (.pred (decide (e.blocks = 0 ∨ 2 ^ 31 ≤ e.blocks)))) :=
    hv (offs := []) (keep := [496, 497, 175, 1956, 173]) (by decide) (by decide)
      (by kernel_rfl) (stable_and (stable_earlyP (by decide)) (by stab)) (by simp)
  refine ((seg_x1 hE ok).comp (s2.comp seg_x3)).mono (fun R h => h) ?_
  rintro R ⟨⟨hF, hEarly⟩, h173, h1760⟩
  refine ⟨hF, ⟨hEarly, ?_, ?_⟩, fun h => h.elim⟩ <;> soft_regs <;> assumption

/-- The words of the next round after pc 1053. -/
@[expose] def NextW (e : Entry) (i : Nat) (R : Nat → Option Value) : Prop :=
  R 502 = some (u32 (block e i + e.splits)) ∧ R 1993 = some (b64 (i + 1)) ∧
  R 93 = some (.pred (decide (e.nbias ≤ block e i + e.splits)))

/-- The comparison of the bias count with the next key block at pc 1053. -/
private theorem pred_bias {e : Entry} {i : Nat} (hn : e.nbias < 2 ^ 31)
    (hbk : block e i + e.splits < 2 ^ 31) :
    some (Value.pred (decide (toSigned 32 (truncBits 32 (BitVec.ofNat 64 e.nbias)) ≤
        toSigned 32 (truncBits 32 (truncBits 32 (BitVec.ofNat 64 e.splits) +
          truncBits 32 (BitVec.ofNat 64 (block e i % 2 ^ 32))))))) =
      some (.pred (decide (e.nbias ≤ block e i + e.splits))) := by
  simp only [Option.some.injEq, Value.pred.injEq, decide_eq_decide]
  simp only [toSigned, truncBits, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.reducePow]
  simp (disch := omega) only [Nat.mod_eq_of_lt]
  split_ifs <;> omega

/-- The next round's key block, round index and bias comparison after pc 1053. -/
private theorem seg_n1a (hE : EntryRegs e L g R0) (ok : e.Ok) {i : Nat} (hi : i < e.limit) :
    SegL L g 1051 1054 (fun R => Frame R0 { regs := R } ∧
        (Early e (g % L.block) { regs := R } ∧ HeadR e i R))
      (fun R => Frame R0 { regs := R } ∧
        (Early e (g % L.block) { regs := R } ∧ HeadR e i R) ∧ NextW e i R) := by
  apply seg_eval (p := spath [1051, 1052, 1053])
    (keep := [496, 497, 175, 1956, 1958, 1959, 2446, 1913])
    (spath_table (by decide +kernel)) (by decide +kernel) (spath_region (by decide))
    (by decide +kernel) (by unfold Early HeadR; soft_regs; stab)
  rintro t hpc hs ha hf hF ⟨-, -, -, h2446, h1913⟩
  obtain ⟨-, -, -, h483, -, -, h532, -⟩ := input_regs hE hF
  have hn := ok.bias; have hk := ok.keyRange
  have hl := limit_lt ok
  have hm : (i + 1) * e.splits ≤ (e.limit + 1) * e.splits := Nat.mul_le_mul_right _ (by omega)
  have hbk : block e i + e.splits < 2 ^ 31 := by
    have : (i + 1) * e.splits = i * e.splits + e.splits := Nat.succ_mul _ _
    unfold block; omega
  simp only [reduceSPath]
  apply Exists.intro; constructor
  · pcc_unroll_run [h532, h1913, h483, h2446, hpc]
  · refine ⟨rfl, hs, ha, rfl, ?_, ?_, ?_⟩ <;> pcc_read_eval []
    · nf_close [block]
    · nf_close []
    · exact pred_bias hn hbk

/-- The predicate of the next round's prefetch at pc 1056. -/
private theorem pred_next {e : Entry} {i n : Nat} (hb : e.blocks < 2 ^ 32)
    (hl : e.limit < 2 ^ 31) (hi : i < e.limit)
    (hblk : block e i + e.splits = e.split + i * e.splits + e.splits) :
    some (Value.pred (validRow e n &&
      (decide (toSigned 64 (truncBits 64 (BitVec.ofNat 64 (i + 1))) <
        toSigned 64 (truncBits 64 (BitVec.ofNat 64 (sx e.blocks)))) &&
      decide (e.nbias ≤ block e i + e.splits)))) =
      some (.pred (nextEnabled e n i)) := by
  simp only [Option.some.injEq, Value.pred.injEq, nextEnabled]
  congr 1
  rw [Bool.eq_iff_iff]
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  simp only [toSigned, truncBits, BitVec.toNat_ofNat, sx, Nat.reducePow]
  simp (disch := omega) only [Nat.mod_eq_of_lt]
  simp only [Nat.reducePow] at *
  split_ifs <;> omega

/-- The registers read by the prefetch predicate at pc 1054 to 1056. -/
@[expose] def CmpW (I S : Nat) (b c : Bool) (R : Nat → Option Value) : Prop :=
  R 1993 = some (b64 I) ∧ R 1958 = some (b64 S) ∧ R 93 = some (.pred b) ∧
  R 175 = some (.pred c)

/-- The prefetch predicate at pc 1054 to 1056 over the words it reads. -/
private theorem seg_cmp {C : (Nat → Option Value) → Prop}
    (hC : Stable [496, 497, 175, 1956, 1958, 1959, 2446, 1913, 502, 1993, 93] softmaxWrites C)
    (I S : Nat) (b c : Bool) :
    SegL L g 1054 1057 (fun R => Frame R0 { regs := R } ∧ (C R ∧ CmpW I S b c R))
      (fun R => Frame R0 { regs := R } ∧ (C R ∧ CmpW I S b c R) ∧
        R 92 = some (.pred (c && (decide (toSigned 64 (truncBits 64 (BitVec.ofNat 64 I)) <
          toSigned 64 (truncBits 64 (BitVec.ofNat 64 S))) && b)))) := by
  apply seg_eval (p := spath [1054, 1055, 1056])
    (keep := [496, 497, 175, 1956, 1958, 1959, 2446, 1913, 502, 1993, 93])
    (spath_table (by decide +kernel)) (by decide +kernel) (spath_region (by decide))
    (by decide +kernel) (stable_and hC (by unfold CmpW; stab))
  rintro t hpc hs ha hf hF ⟨-, h1993, h1958, h93, h175⟩
  simp only [reduceSPath]
  apply Exists.intro; constructor
  · pcc_unroll_run [h1993, h1958, h93, h175, hpc]
  · refine ⟨rfl, hs, ha, rfl, ?_⟩
    pcc_read_eval []

/-- The predicate of the next round's prefetch at pc 1056. -/
private theorem seg_n1b (ok : e.Ok) {i : Nat} (hi : i < e.limit) :
    SegL L g 1054 1057 (fun R => Frame R0 { regs := R } ∧
        ((Early e (g % L.block) { regs := R } ∧ HeadR e i R) ∧ NextW e i R))
      (fun R => Frame R0 { regs := R } ∧
        ((Early e (g % L.block) { regs := R } ∧ HeadR e i R) ∧ NextW e i R) ∧
        R 92 = some (.pred (nextEnabled e (g % L.block) i))) := by
  have key := seg_cmp (L := L) (g := g) (R0 := R0)
    (C := fun R => (Early e (g % L.block) { regs := R } ∧ HeadR e i R) ∧ NextW e i R)
    (by unfold Early HeadR NextW; soft_regs; stab) (i + 1) (sx e.blocks)
    (decide (e.nbias ≤ block e i + e.splits)) (validRow e (g % L.block))
  have hb := ok.blockWord
  have hl := limit_lt ok
  have hblk : block e i + e.splits = e.split + i * e.splits + e.splits := rfl
  refine key.mono ?_ ?_
  · rintro R ⟨hF, hC⟩
    obtain ⟨⟨hEarly, h1958, -⟩, -, h1993, h93⟩ := id hC
    have h175 := hEarly.2.2.1
    soft_regs
    exact ⟨hF, hC, h1993, h1958, h93, h175⟩
  · rintro R ⟨hF, ⟨hC, -⟩, h92⟩
    refine ⟨hF, hC, ?_⟩
    rw [h92]
    exact pred_next hb hl hi hblk

/-- The next round's key block and the predicate of the prefetch at pc 1056. -/
private theorem seg_n1 (hE : EntryRegs e L g R0) (ok : e.Ok) {i : Nat} (hi : i < e.limit) :
    SegL L g 1051 1057 (fun R => EarlyP e L g R0 R ∧ HeadR e i R)
      (fun R => BodyR e L g R0 i R ∧ R 92 = some (.pred (nextEnabled e (g % L.block) i))) := by
  refine ((seg_n1a hE ok hi).mono (fun R h => ⟨h.1.1, h.1.2, h.2⟩) (fun R h => h)).comp
    ((seg_n1b ok hi).mono (fun R h => ⟨h.1, h.2.1, h.2.2⟩) ?_)
  rintro R ⟨hF, ⟨⟨hEarly, h1958, h1959, h2446, h1913⟩, h502, h1993, -⟩, h92⟩
  refine ⟨⟨hF, hEarly, ?_⟩, h92⟩
  simp only [LoopRegs]; soft_regs
  exact ⟨h1958, h1959, h2446, h1913, h1993, h502⟩

theorem smem_fresh : 666 ∉ softmaxWrites := input_fresh (by simp)

private theorem bits_congr {w : Nat} {f f' : Nat → Bool} (h : ∀ i < w, f i = f' i) :
    bitsFrom w f = bitsFrom w f' := by
  unfold bitsFrom
  have : ∀ l : List Nat, (∀ j ∈ l, f j = f' j) →
      l.foldr (fun j acc => if f j then acc + 2 ^ j else acc) 0 =
        l.foldr (fun j acc => if f' j then acc + 2 ^ j else acc) 0 := by
    intro l hl
    induction l with
    | nil => rfl
    | cons j l ih =>
      simp only [List.foldr_cons]
      rw [hl j (by simp), ih (fun k hk => hl k (by simp [hk]))]
  exact this _ (fun j hj => h j (List.mem_range.mp hj))

/-- The phase bit `bfe.u32 d, x, 1, 1`. -/
theorem bfe_one (x : Nat) : bfeBits .u 32 x 1 1 = x / 2 % 2 := by
  have h1 : bfeBits .u 32 x 1 1 = bfeBits .u 32 (x % 4) 1 1 := by
    unfold bfeBits
    apply bits_congr
    intro i hi
    split
    · rw [show (4 : Nat) = 2 ^ 2 from rfl, Nat.testBit_mod_two_pow]
      simp only [show 1 + i < 2 by omega, decide_true, Bool.true_and]
    · rfl
  have h2 : ∀ y < 4, bfeBits .u 32 y 1 1 = y / 2 % 2 := by decide +kernel
  rw [h1, h2 _ (Nat.mod_lt _ (by decide))]
  omega

/-- **The round's registers** before the `s_ready` poll (pcs 1251 to 1256): the buffer parity,
the poll's address and its phase. -/
theorem seg_round (hE : EntryRegs e L g R0) {i : Nat} :
    SegL L g 1251 1257 (BodyR e L g R0 i)
      (fun R => BodyR e L g R0 i R ∧ RoundRegs L i R) := by
  refine (seg_eval (L := L) (g := g) (R0 := R0) (a := 1251) (b := 1257)
    (p := spath [1251, 1252, 1253, 1254, 1255, 1256]) (keep := keepBody)
    (C := fun R => Early e (g % L.block) { regs := R } ∧ LoopRegs e i { regs := R })
    (Q := RoundRegs L i)
    (spath_table (by decide +kernel)) (by decide +kernel) (spath_region (by decide))
    (by decide +kernel) (by unfold Early LoopRegs; soft_regs; stab) ?_).mono
    (fun _ h => h) (fun _ h => ⟨⟨h.1, h.2.1⟩, h.2.2⟩)
  rintro t hpc hs ha hf hF ⟨-, hL⟩
  have h2446 := hL.2.2.1
  have h666 : t.regs 666 = some (u32 L.sharedBase) := (hF 666 smem_fresh).trans hE.smem
  soft_regs
  simp only [reduceSPath]
  apply Exists.intro; constructor
  · pcc_unroll_run [h2446, h666, hpc]
  · refine ⟨rfl, hs, ha, rfl, ?_, ?_, ?_⟩ <;>
      simp only [PTX.V5.Tactics.reduceToRegsOver, u32, b32, Option.some.injEq,
        Value.bits.injEq, true_and, DType.width] <;>
      apply BitVec.eq_of_toNat_eq <;>
      simp [truncBits, BitVec.toNat_add, BitVec.toNat_and, BitVec.toNat_shiftLeft,
        Nat.shiftLeft_eq, Nat.and_one_is_mod, bfe_one] <;>
      omega

/-- **The loop head of round `i`** reaches the site `loopSite` chooses. -/
theorem reach_loop (hE : EntryRegs e L g R0) (ok : e.Ok) {i : Nat} (hi : i ≤ e.limit)
    (v : Carry) {t : TState} (hpc : t.pc = 1049) (hs : t.sub = 0) (ha : t.acc = [])
    (hf : t.fault = none) (hP : EarlyP e L g R0 t.regs ∧ HeadR e i t.regs) :
    ReachesL L g t (Site.pc (loopSite e (g % L.block) i))
      (AtR e L g R0 ⟨loopSite e (g % L.block) i, i, v⟩) := by
  have h1 := seg_h1 (R0 := R0) (L := L) (g := g) ok hi
  have h2 := seg_braL (L := L) (g := g)
    (P := fun R => (EarlyP e L g R0 R ∧ HeadR e i R) ∧
      R 91 = some (.pred (decide (i = e.limit))))
    (pc := 1050) (target := 2560) (p := 91) (neg := false) (uni := false)
    (decide (i = e.limit)) (slook_code (by kernel_rfl)) (by decide) (fun R h => h.2)
  unfold loopSite
  by_cases hl : i = e.limit
  · subst hl
    simp only [decide_true, ↓reduceIte] at h1 h2 ⊢
    have h3 := seg_exit (i := e.limit) (v := v) hE ok
    exact (h1.comp (h2.comp (h3.mono (fun R h => h.1.1) (fun R h => h)))) t hpc hs ha hf hP
  · have hlt : i < e.limit := by omega
    simp only [hl, decide_false, ↓reduceIte] at h1 h2 ⊢
    have h3 := seg_n1 hE ok hlt
    have h4 : SegL L g 1057 1124
        (fun R => BodyR e L g R0 i R ∧ R 92 = some (.pred (nextEnabled e (g % L.block) i)))
        (fun R => BodyR e L g R0 i R ∧ R 92 = some (.pred (nextEnabled e (g % L.block) i))) :=
      hv (offs := []) (keep := keepBody ++ [92]) (by decide) (by decide) (by kernel_rfl)
        (stable_and (stable_body (by decide)) (stable_reg (by decide))) (by simp)
    have pre := h1.comp (h2.comp ((h3.mono (fun R h => h.1) (fun R h => h)).comp h4))
    by_cases hn : nextEnabled e (g % L.block) i = true
    · simp only [hn, ↓reduceIte]
      refine (pre.mono (fun R h => h) ?_) t hpc hs ha hf hP
      rintro R ⟨⟨hF, hEarly, hL⟩, h92⟩
      refine ⟨hF, ⟨hEarly, hL⟩, fun _ => ?_⟩
      have hg : guardAt (Site.pc (.nxt 0)) = 92 := by kernel_rfl
      rw [hg, h92, hn]
    · have hn' : nextEnabled e (g % L.block) i = false := by simpa using hn
      simp only [hn', Bool.false_eq_true, ↓reduceIte]
      have h5 : SegL L g 1124 1251
          (fun R => BodyR e L g R0 i R ∧ R 92 = some (.pred false))
          (fun R => BodyR e L g R0 i R ∧ R 92 = some (.pred false)) :=
        hv (offs := [(92, false)]) (keep := keepBody ++ [92]) (by decide) (by decide)
          (by kernel_rfl) (stable_and (stable_body (by decide)) (stable_reg (by decide)))
          (fun R h x hx => by simp only [List.mem_singleton] at hx; subst hx; exact h.2)
      rw [hn'] at pre
      refine ((pre.comp (h5.comp ((seg_round hE).mono (fun R h => h.1) (fun R h => h)))).mono
        (fun R h => h) ?_) t hpc hs ha hf hP
      rintro R ⟨hB, hR⟩
      exact atR_body rfl (by simp [Guarded]) ⟨hB, hR, trivial⟩

/-! ## The round increment -/

/-- The next round's registers after the `p_ready` arrival. -/
theorem seg_inc (_ok : e.Ok) {i : Nat} :
    SegL L g 1014 1049 (BodyR e L g R0 i) (fun R => EarlyP e L g R0 R ∧ HeadR e (i + 1) R) := by
  have s1 : SegL L g 1014 1046 (BodyR e L g R0 i) (BodyR e L g R0 i) :=
    hv (offs := []) (keep := keepBody) (by decide) (by decide) (by kernel_rfl)
      (stable_body (by decide)) (by simp)
  have s2 := seg_eval (L := L) (g := g) (R0 := R0) (a := 1046) (b := 1047) (p := spath [1046])
    (keep := [496, 497, 175, 1956, 1958, 1959, 1993, 502])
    (C := fun R => Early e (g % L.block) { regs := R } ∧ R 1958 = some (b64 (sx e.blocks)) ∧
      R 1959 = some (b64 e.limit) ∧ R 1993 = some (b64 (i + 1)) ∧
      R 502 = some (u32 (block e i + e.splits)))
    (Q := fun R => R 1913 = some (u32 (block e (i + 1))))
    (spath_table (by decide +kernel)) (by decide +kernel) (spath_region (by decide))
    (by decide +kernel) (by unfold Early; soft_regs; stab) (by
      rintro t hpc hs ha hf hF ⟨-, -, -, -, h502⟩
      have hblk : block e (i + 1) = block e i + e.splits := by
        unfold block; rw [Nat.succ_mul]; omega
      simp only [reduceSPath]
      apply Exists.intro; constructor
      · pcc_unroll_run [h502, hpc]
      · refine ⟨rfl, hs, ha, rfl, ?_⟩
        pcc_read_eval [hblk])
  have s3 := hv (L := L) (g := g) (a := 1047) (b := 1048) (offs := [])
    (keep := [496, 497, 175, 1956, 1958, 1959, 1993, 502, 1913])
    (P := fun R => Frame R0 { regs := R } ∧ (Early e (g % L.block) { regs := R } ∧
      R 1958 = some (b64 (sx e.blocks)) ∧ R 1959 = some (b64 e.limit) ∧
      R 1993 = some (b64 (i + 1)) ∧ R 502 = some (u32 (block e i + e.splits))) ∧
      R 1913 = some (u32 (block e (i + 1))))
    (by decide) (by decide) (by kernel_rfl) (by unfold Early; soft_regs; stab) (by simp)
  have s4 := seg_eval (L := L) (g := g) (R0 := R0) (a := 1048) (b := 1049) (p := spath [1048])
    (keep := [496, 497, 175, 1956, 1958, 1959, 1993, 1913])
    (C := fun R => Early e (g % L.block) { regs := R } ∧ R 1958 = some (b64 (sx e.blocks)) ∧
      R 1959 = some (b64 e.limit) ∧ R 1993 = some (b64 (i + 1)) ∧
      R 1913 = some (u32 (block e (i + 1))))
    (Q := fun R => R 2446 = some (b64 (i + 1)))
    (spath_table (by decide +kernel)) (by decide +kernel) (spath_region (by decide))
    (by decide +kernel) (by unfold Early; soft_regs; stab) (by
      rintro t hpc hs ha hf hF ⟨-, -, -, h1993, -⟩
      simp only [reduceSPath]
      apply Exists.intro; constructor
      · pcc_unroll_run [h1993, hpc]
      · exact ⟨rfl, hs, ha, rfl, by pcc_read_eval []⟩)
  refine s1.comp ((s2.mono ?_ (fun R h => h)).comp (s3.comp (s4.mono ?_ ?_)))
  · rintro R ⟨hF, hEarly, hL⟩
    simp only [LoopRegs] at hL; soft_regs
    obtain ⟨h1, h2, -, -, h5, h6⟩ := hL
    exact ⟨hF, hEarly, h1, h2, h5, h6⟩
  · rintro R ⟨hF, ⟨hEarly, h1, h2, h3, -⟩, h4⟩
    exact ⟨hF, hEarly, h1, h2, h3, h4⟩
  · rintro R ⟨hF, ⟨hEarly, h1, h2, -, h4⟩, h5⟩
    exact ⟨⟨hF, hEarly⟩, h1, h2, h5, h4⟩

end
end PTX.Kernels.InklingRelDecode.Proof.Ref.Softmax

end
end

/-! ## Ref.SoftmaxV5StepsB -/

section

public section

/-! # Steps of the branching sites (`Ref/SoftmaxV5StepsB.lean`)

The prologue hand-off, the named barrier with the first block's bias loads, the two polls, the
`i = 0` branch after the row shuffles, the two predicate-setting barriers, the `p_ready` arrival
and the hand-off to the epilogue. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Ref.Softmax
open PTX PTX.V5 PTX.V5.Core PTX.V5.Cert PTX.EventFrame
open PTX.Kernels.InklingRelDecode.Proof.Softmax.Control

noncomputable section

set_option maxRecDepth 8000

variable {L : Launch} {g : Nat} {e : Entry} {R0 : Nat → Option Value}

/-! ## Tools -/

/-- The writes of an event that avoid the frame keep the frame. -/
theorem frame_post {t : TState} {W : List Nat} {R : Nat → Option Value}
    (hF : Frame R0 t) (hW : ∀ r ∈ W, r ∈ softmaxWrites) (h : ∀ r, r ∉ W → R r = t.regs r) :
    Frame R0 { regs := R } :=
  fun r hr => (h r (fun hm => hr (hW r hm))).trans (hF r hr)

/-- `mov.pred d, -1` sets `d` to true. -/
theorem seg_movTrue {pc d : Nat} {keep : List Nat} {P : (Nat → Option Value) → Prop}
    (hc : kernel.code[pc]? = some ⟨none, .move ⟨.scalar, .pred, [some d], [.imm (-1)]⟩⟩)
    (hemu : Assumptions.emuSites.contains pc = false) (hS : Stable keep softmaxWrites P)
    (hd : d ∈ softmaxWrites) (hdk : d ∉ keep) :
    SegL L g pc (pc + 1) P (fun R => P R ∧ R d = some (.pred true)) := by
  apply seg_oneL hc rfl
  intro t hpc hs ha hf hp
  right
  refine ⟨PTX.next (setReg t d (.pred true)), ?_, by simp [PTX.next, setReg, hpc], hs, ha, hf,
    ?_, ?_⟩
  · rw [execLocalA_plain (hpc ▸ hemu) rfl]; rfl
  · refine hS _ _ (fun r hr => ?_) (fun r hr => ?_) hp
    · exact Function.update_of_ne (by rintro rfl; exact hdk hr) _ _
    · exact Function.update_of_ne (by rintro rfl; exact hr hd) _ _
  · simp [PTX.next, setReg]

/-- The registers of a body site survive a poll; the poll writes its predicate. -/
theorem reach_poll {d : D} {t u : TState} {ins : Instr} {p : Nat} {ok : Bool} {b : Nat}
    {Q : (Nat → Option Value) → Prop} (ha : AtD e L g R0 d t) (hs : SiteBody d.site)
    (hcode : kernel.code[Site.pc d.site]? = some ins) (hW : writesOf ins.op = [p])
    (hpk : p ∉ keepSite) (hpc : 574 ≤ Site.pc d.site ∧ Site.pc d.site < 2332)
    (hev : EvPost t (writesOf ins.op) u) (hp : u.regs p = some (.pred ok))
    (hseg : SegL L g (Site.pc d.site + 1) b
      (fun R => SiteR e L g R0 d R ∧ R p = some (.pred ok)) Q) :
    ReachesL L g u b Q := by
  have hi : instrAt (Site.pc d.site) = ins := by simp [instrAt, hcode]
  rcases hev with ⟨f, hf⟩ | ⟨h1, h2, h3, h4, h5⟩
  · exact reachesL_fault hf
  · refine hseg u (h1.trans (by rw [ha.1])) h2 h3 h4 ⟨?_, hp⟩
    refine body_post ha hs (fun r hr => ⟨event_writes (.inl hpc) r (hi ▸ hr), ?_⟩) h5
    rw [hW] at hr; simp only [List.mem_singleton] at hr; subst hr; exact hpk

/-! ## The sites -/

section Sites
variable {i : Nat} {v : Carry}

theorem step_setMaxReg : StepAtL e L g R0 ⟨.setMaxReg, i, v⟩ := by
  refine step_cross (s' := .bar0) (P := fun R => Frame R0 { regs := R })
    Cert.Shard1.code_setMaxReg_1 rfl (.inl rfl) (fun t hp => ev_setMaxReg hp)
    (fun _ => ⟨v, rfl, rfl⟩) ?_ ?_ (fun _ => SegL.refl fun R h => ⟨h, trivial, fun h => h.elim⟩)
  · intro v' hi
    have hz := hi.init (.inl rfl)
    exact ⟨hi.entry, hi.thread, hi.bound, fun _ => hz, fun _ h => (by cases h),
      fun _ h => (by cases h), fun h => (by cases h), fun _ _ h => (h rfl).elim⟩
  · intro t R ha h
    exact frame_post ha.2.2.2.2.1 (fun r hr => by
      simp [Cert.Shard1.instr_setMaxReg_1, writesOf, Proof.writesRegs] at hr) h

theorem step_epilogue : StepAtL e L g R0 ⟨.epilogue, i, v⟩ :=
  stepAt_of Cert.Shard5.code_mbarWait_5 rfl (.inl rfl) fun _ _ _ => .inl rfl

theorem step_bar0 (hE : EntryRegs e L g R0) : StepAtL e L g R0 ⟨.bar0, i, v⟩ := by
  refine stepAt_of Cert.Shard1.code_bar_19 rfl (.inl rfl) ?_
  intro t ev u ha hi hf
  right
  have hi0 : i = 0 := hi.init (.inr rfl)
  subst hi0
  have hev := callbackFrame_fires (ev_bar (L := L) (g := g) ⟨ha.2.1, ha.2.2.1, ha.2.2.2.1⟩) hf
  have hpc : t.pc = 575 := ha.1
  have ok := hi.entry
  have ht := hi.thread
  have early := seg_early hE ok ht
  have hP : ∀ R, (∀ r, r ∉ writesOf (Op.barSync (.imm 1) false) → R r = t.regs r) →
      Frame R0 { regs := R } ∧ True :=
    fun R h => ⟨frame_post ha.2.2.2.2.1 (fun r hr => by simp [writesOf,
      Proof.writesRegs] at hr) h, trivial⟩
  by_cases hp : preEnabled e (g % L.block) = true
  · refine ⟨⟨.pre 0, 0, v⟩, by simp [Proof.Softmax.Control.next, hp], ?_, ?_⟩
    · exact ⟨ok, ht, Nat.zero_le _, fun _ => rfl, fun _ _ => ⟨rfl, hp⟩, fun _ h => (by cases h),
        fun h => (by cases h), fun _ _ _ h => (h 0 rfl).elim⟩
    · refine reaches_of_post hev hP ?_
      rw [hpc]
      refine early.mono (fun R h => h) ?_
      rintro R ⟨⟨hF, hEarly⟩, h85⟩
      refine ⟨hF, hEarly, fun _ => ?_⟩
      have hg : guardAt (Site.pc (.pre 0)) = 85 := by kernel_rfl
      rw [hg, h85, hp]
  · have hp' : preEnabled e (g % L.block) = false := by simpa using hp
    refine ⟨⟨loopSite e (g % L.block) 0, 0, v⟩, by simp [Proof.Softmax.Control.next, hp'],
      inv_loopSite ok ht (Nat.zero_le _), ?_⟩
    refine reaches_of_post hev hP ?_
    rw [hpc]
    rw [hp'] at early
    have skip := seg_preSkip (e := e) (L := L) (g := g) (R0 := R0)
    have tail := seg_pretail hE ok
    exact (early.comp ((skip.mono (fun R h => ⟨h.1, h.2⟩) (fun R h => h.1)).comp tail)).comp
      (fun t hpc hs ha hf hP => reach_loop hE ok (Nat.zero_le _) v hpc hs ha hf hP)

/-- The score column `i % 2 * 128` over a zero base word (pcs 1259, 1260). -/
private theorem seg_col (hE : EntryRegs e L g R0) (hb : e.base = b32 0) {i : Nat} :
    SegL L g 1259 1261 (fun R => BodyR e L g R0 i R ∧ RoundRegs L i R)
      (fun R => (BodyR e L g R0 i R ∧ RoundRegs L i R) ∧
        R 943 = some (b32 (i % 2 * 128))) := by
  refine (seg_eval (L := L) (g := g) (R0 := R0) (a := 1259) (b := 1261)
    (p := spath [1259, 1260]) (keep := keepBody ++ [504, 874, 875])
    (C := fun R => (Early e (g % L.block) { regs := R } ∧ LoopRegs e i { regs := R }) ∧
      RoundRegs L i R)
    (Q := fun R => R 943 = some (b32 (i % 2 * 128)))
    (spath_table (by decide +kernel)) (by decide +kernel) (spath_region (by decide))
    (by decide +kernel) (by unfold Early LoopRegs RoundRegs; soft_regs; stab) ?_).mono
    (fun _ h => ⟨h.1.1, h.1.2, h.2⟩) (fun _ h => ⟨⟨⟨h.1, h.2.1.1⟩, h.2.1.2⟩, h.2.2⟩)
  rintro t hpc hs ha hf hF ⟨-, h504, -⟩
  have h463 : t.regs 463 = some (b32 0) :=
    (hF 463 (input_fresh (by simp))).trans (hE.tmem.trans (congrArg some hb))
  simp only [reduceSPath]
  apply Exists.intro; constructor
  · pcc_unroll_run [h504, h463, hpc]
  · refine ⟨rfl, hs, ha, rfl, ?_⟩
    simp only [PTX.V5.Tactics.reduceToRegsOver, b32, Option.some.injEq,
      Value.bits.injEq, true_and]
    apply BitVec.eq_of_toNat_eq
    have h7 : (truncBits 32 (BitVec.ofInt 64 (Int.ofNat 7))).toNat = 7 := by decide
    rw [h7]
    simp only [show ¬ (32 ≤ 7) by decide, ite_false]
    have : i % 2 < 2 := Nat.mod_lt _ (by decide)
    simp only [truncBits, BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat,
      Nat.shiftLeft_eq]
    omega

theorem step_waitS (hE : EntryRegs e L g R0) : StepAtL e L g R0 ⟨.waitS, i, v⟩ := by
  refine stepAt_of Cert.Shard2.code_mbarWait_0 rfl (.inl rfl) ?_
  intro t ev u ha hi hf
  right
  have hp : Plain t := ⟨ha.2.1, ha.2.2.1, ha.2.2.2.1⟩
  have hev := callbackFrame_fires (ev_wait (L := L) (g := g) hp) hf
  rw [← ha.1] at hf
  obtain ⟨m, par, ok, sc, rfl, -, hup⟩ := mbarWait_fires hf
  refine ⟨⟨if ok then .shfl4 else .waitS, i, v⟩, by cases ok <;> rfl,
    inv_body hi rfl (by cases ok <;> rfl), ?_⟩
  refine reach_poll ha rfl Cert.Shard2.code_mbarWait_0 rfl (by decide) (by simp [Site.pc]) hev hup
    ?_
  have hb := seg_braL (L := L) (g := g)
    (P := fun R => SiteR e L g R0 ⟨.waitS, i, v⟩ R ∧ R 2511 = some (.pred ok))
    (pc := 1258) (target := 1257) (p := 2511) (neg := true) (uni := true) ok
    (slook_code (by kernel_rfl)) (by decide) (fun R h => h.2)
  cases ok
  · exact hb.mono (fun R h => h) (fun R h => atR_body rfl (by simp [Guarded]) h.1)
  · refine hb.comp ?_
    change SegL L g 1259 1261 _ _
    refine SegL.cases (e.base = b32 0) (fun h0 => ?_) (fun h0 => ?_)
    · refine (seg_col hE h0).mono (fun R h => ⟨h.1.1, h.1.2.1⟩) ?_
      rintro R ⟨⟨hB, hR⟩, h943⟩
      exact atR_body rfl (by simp [Guarded]) ⟨hB, hR, fun _ => h943⟩
    · refine (hv (offs := []) (keep := keepBody ++ [504, 874, 875]) (by decide) (by decide)
        (by kernel_rfl) (P := fun R => BodyR e L g R0 i R ∧ RoundRegs L i R)
        (stable_and (stable_body (by decide)) (stable_round (by decide))) (by simp)).mono
        (fun R h => ⟨h.1.1, h.1.2.1⟩) ?_
      rintro R ⟨hB, hR⟩
      exact atR_body rfl (by simp [Guarded]) ⟨hB, hR, fun h => absurd h h0⟩

theorem step_waitO : StepAtL e L g R0 ⟨.waitO, i, v⟩ := by
  refine stepAt_of Cert.Shard4.code_mbarWait_1 rfl (.inl rfl) ?_
  intro t ev u ha hi hf
  right
  have hp : Plain t := ⟨ha.2.1, ha.2.2.1, ha.2.2.2.1⟩
  have hev := callbackFrame_fires (ev_wait (L := L) (g := g) hp) hf
  rw [← ha.1] at hf
  obtain ⟨m, par, ok, sc, rfl, -, hup⟩ := mbarWait_fires hf
  refine ⟨⟨if ok then .bar22 else .waitO, i, v⟩, by cases ok <;> rfl,
    inv_body hi rfl (by cases ok <;> rfl), ?_⟩
  refine reach_poll ha rfl Cert.Shard4.code_mbarWait_1 rfl (by decide) (by simp [Site.pc]) hev hup
    ?_
  have hb := seg_braL (L := L) (g := g)
    (P := fun R => SiteR e L g R0 ⟨.waitO, i, v⟩ R ∧ R 2608 = some (.pred ok))
    (pc := 2240) (target := 2239) (p := 2608) (neg := true) (uni := true) ok
    (slook_code (by kernel_rfl)) (by decide) (fun R h => h.2)
  cases ok
  · exact hb.mono (fun R h => h) (fun R h => atR_body rfl (by simp [Guarded]) h.1)
  · exact hb.mono (fun R h => h) (fun R h => atR_body rfl (by simp [Guarded])
      ⟨h.1.1, h.1.2.1, h.1.2.2.1⟩)

/-- The `o_done` phase of round `i` at pc 2238. -/
private theorem seg_phase {i : Nat} {d : D} :
    SegL L g 2238 2239 (fun R => BodyR e L g R0 i R ∧ RoundRegs L i R ∧ MidRegs e d R)
      (fun R => (BodyR e L g R0 i R ∧ RoundRegs L i R ∧ MidRegs e d R) ∧
        R 1532 = some (b32 ((i + 1) % 2))) := by
  refine (seg_eval (L := L) (g := g) (R0 := R0) (a := 2238) (b := 2239)
    (p := spath [2238]) (keep := keepBody ++ [504, 874, 875, 506, 1676])
    (C := fun R => (Early e (g % L.block) { regs := R } ∧ LoopRegs e i { regs := R }) ∧
      RoundRegs L i R ∧ MidRegs e d R)
    (Q := fun R => R 1532 = some (b32 ((i + 1) % 2)))
    (spath_table (by decide +kernel)) (by decide +kernel) (spath_region (by decide))
    (by decide +kernel) ?_ ?_).mono
    (fun _ h => ⟨h.1.1, ⟨h.1.2.1, h.1.2.2⟩, h.2⟩)
    (fun _ h => ⟨⟨⟨h.1, h.2.1.1⟩, h.2.1.2⟩, h.2.2⟩)
  · refine stable_and (stable_and ?_ ?_) (stable_and (stable_round (by decide))
      (stable_mid (by decide)))
    · intro R R' k _ h
      simp only [Early] at h ⊢; soft_regs
      exact ⟨(k 496 (by decide)).trans h.1, (k 497 (by decide)).trans h.2.1,
        (k 175 (by decide)).trans h.2.2.1, (k 1956 (by decide)).trans h.2.2.2⟩
    · intro R R' k _ h
      simp only [LoopRegs] at h ⊢; soft_regs
      exact ⟨(k 1958 (by decide)).trans h.1, (k 1959 (by decide)).trans h.2.1,
        (k 2446 (by decide)).trans h.2.2.1, (k 1913 (by decide)).trans h.2.2.2.1,
        (k 1993 (by decide)).trans h.2.2.2.2.1, (k 502 (by decide)).trans h.2.2.2.2.2⟩
  rintro t hpc hs ha hf hF ⟨-, ⟨h504, -⟩, -⟩
  simp only [reduceSPath]
  apply Exists.intro; constructor
  · pcc_unroll_run [h504, hpc]
  · refine ⟨rfl, hs, ha, rfl, ?_⟩
    simp only [PTX.V5.Tactics.reduceToRegsOver, b32, Option.some.injEq,
      Value.bits.injEq, true_and]
    apply BitVec.eq_of_toNat_eq
    rcases Nat.mod_two_eq_zero_or_one i with h | h <;>
      simp [truncBits, h, Nat.add_mod]

theorem step_shfl6 (_hE : EntryRegs e L g R0) : StepAtL e L g R0 ⟨.shfl6, i, v⟩ := by
  refine stepAt_of Cert.Shard4.code_shfl_6 rfl (.inl rfl) ?_
  intro t ev u ha hi hf
  right
  have hp : Plain t := ⟨ha.2.1, ha.2.2.1, ha.2.2.2.1⟩
  have hev := callbackFrame_fires (ev_shfl (L := L) (g := g) rfl (by decide) hp) hf
  have hlt := iter_lt_of hi rfl
  have hl := limit_lt hi.entry
  refine ⟨⟨if i = 0 then .bar20 else .waitO, i, v⟩, rfl,
    inv_body hi rfl (by split <;> rfl), ?_⟩
  have hi' : instrAt (Site.pc .shfl6) = Cert.Shard4.instr_shfl_6 := by
    unfold instrAt
    rw [show Site.pc .shfl6 = 2234 from rfl,
      slook_code (pc := 2234) (ins := Cert.Shard4.instr_shfl_6) (by kernel_rfl)]
    rfl
  refine reaches_of_post hev (P := SiteR e L g R0 ⟨.shfl6, i, v⟩)
    (fun R h => body_post ha rfl (fun r hr => ⟨event_writes (pc := Site.pc .shfl6)
      (.inl (by simp only [Site.pc]; omega)) r (by rw [hi']; exact hr),
      by revert r hr; decide⟩) h) ?_
  rw [ha.1]
  change SegL L g 2235 _ _ _
  have s1 : SegL L g 2235 2236 (SiteR e L g R0 ⟨.shfl6, i, v⟩)
      (SiteR e L g R0 ⟨.shfl6, i, v⟩) :=
    hv (offs := []) (keep := keepSite) (by decide) (by decide) (by kernel_rfl)
      (stable_site (by decide)) (by simp)
  have s2 := seg_eval (L := L) (g := g) (R0 := R0) (a := 2236) (b := 2237) (p := spath [2236])
    (keep := keepSite)
    (C := SiteR e L g R0 ⟨.shfl6, i, v⟩)
    (Q := fun R => R 169 = some (.pred (decide (i = 0))))
    (spath_table (by decide +kernel)) (by decide +kernel) (spath_region (by decide))
    (by decide +kernel) (stable_site (fun _ h => h)) (by
      rintro t hpc hs ha hf hF ⟨⟨-, -, hL⟩, -, -⟩
      have h2446 := hL.2.2.1
      soft_regs
      simp only [reduceSPath]
      apply Exists.intro; constructor
      · pcc_unroll_run [h2446, hpc]
      · refine ⟨rfl, hs, ha, rfl, ?_⟩
        pcc_read_eval []
        nf_close [])
  have s3 := seg_braL (L := L) (g := g)
    (P := fun R => SiteR e L g R0 ⟨.shfl6, i, v⟩ R ∧ R 169 = some (.pred (decide (i = 0))))
    (pc := 2237) (target := 949) (p := 169) (neg := false) (uni := false)
    (decide (i = 0)) (slook_code (by kernel_rfl)) (by decide) (fun R h => h.2)
  refine s1.comp ((s2.mono (Q' := fun R => SiteR e L g R0 ⟨.shfl6, i, v⟩ R ∧
    R 169 = some (.pred (decide (i = 0))))
    (fun R h => ⟨h.1.1, h⟩) (fun R h => h.2)).comp ?_)
  by_cases h0 : i = 0
  · simp only [h0, decide_true, ↓reduceIte] at s3 ⊢
    subst h0
    exact s3.comp ((body_hv (s := .bar20) (by decide) (by decide) (by kernel_rfl) rfl
      (by simp [Guarded])).mono (fun R h => h.1) (fun R h => h))
  · simp only [h0, decide_false, ↓reduceIte] at s3 ⊢
    refine s3.comp ((seg_phase (d := ⟨.waitO, i, v⟩)).mono
      (fun R h => ⟨h.1.1, h.1.2.1, h.1.2.2⟩) ?_)
    rintro R ⟨⟨hB, hR, hM⟩, h1532⟩
    exact atR_body rfl (by simp [Guarded]) ⟨hB, hR, hM, h1532⟩

theorem step_bar20 : StepAtL e L g R0 ⟨.bar20, i, v⟩ := by
  refine step_cross (s' := .tmemSt) (P := SiteR e L g R0 ⟨.bar20, i, v⟩)
    Cert.Shard1.code_bar_20 rfl
    (.inl rfl) (fun t hp => ev_barN hp) (fun _ => ⟨v, rfl, rfl⟩) (fun _ hi => inv_body hi rfl rfl)
    ?_ (fun _ => ?_)
  · intro t R ha h
    exact body_post ha rfl (fun r hr => by
      simp [Cert.Shard1.instr_bar_20, writesOf, Proof.writesRegs] at hr) h
  · have s1 : SegL L g 1000 1008 (SiteR e L g R0 ⟨.bar20, i, v⟩)
        (SiteR e L g R0 ⟨.bar20, i, v⟩) :=
      hv (offs := []) (keep := keepSite) (by decide) (by decide) (by kernel_rfl)
        (stable_site (by decide)) (by simp)
    have s2 := seg_movTrue (L := L) (g := g) (pc := 1008) (d := 172) (keep := keepSite)
      (P := SiteR e L g R0 ⟨.bar20, i, v⟩)
      (slook_code (by kernel_rfl)) (by decide) (stable_site (by decide))
      (mem_writes (pc := 1008) (mem_region (by decide)) (by decide +kernel)) (by decide)
    refine s1.comp (s2.mono (fun R h => h) ?_)
    rintro R ⟨⟨⟨hF, hE, hL⟩, hR, hT⟩, h172⟩
    refine ⟨hF, ⟨hE, hL, hR, hT⟩, fun _ => ?_⟩
    have hg : guardAt (Site.pc .tmemSt) = 172 := by kernel_rfl
    rw [hg, h172]

theorem step_bar24 : StepAtL e L g R0 ⟨.bar24, i, v⟩ := by
  refine step_cross (s' := .stO) (P := SiteR e L g R0 ⟨.bar24, i, v⟩)
    Cert.Shard4.code_bar_24 rfl
    (.inl rfl) (fun t hp => ev_barN hp) (fun _ => ⟨v, rfl, rfl⟩) (fun _ hi => inv_body hi rfl rfl)
    ?_ (fun _ => ?_)
  · intro t R ha h
    exact body_post ha rfl (fun r hr => by
      simp [Cert.Shard4.instr_bar_24, writesOf, Proof.writesRegs] at hr) h
  · have s2 := seg_movTrue (L := L) (g := g) (pc := 2327) (d := 171) (keep := keepSite)
      (P := SiteR e L g R0 ⟨.bar24, i, v⟩)
      (slook_code (by kernel_rfl)) (by decide) (stable_site (by decide))
      (mem_writes (pc := 2327) (mem_region (by decide)) (by decide +kernel)) (by decide)
    refine s2.mono (fun R h => h) ?_
    rintro R ⟨⟨⟨hF, hE, hL⟩, hR, hT⟩, h171⟩
    refine ⟨hF, ⟨hE, hL, hR, hT⟩, fun _ => ?_⟩
    have hg : guardAt (Site.pc .stO) = 171 := by kernel_rfl
    rw [hg, h171]

/-- From the lead check of the `p_ready` arrival to the next loop head. -/
private theorem reach_next (hE : EntryRegs e L g R0) (ok : e.Ok) {i : Nat} (hlt : i < e.limit)
    {t : TState} (hpc : t.pc = 1014) (hs : t.sub = 0) (ha : t.acc = []) (hf : t.fault = none)
    (hP : BodyR e L g R0 i t.regs) :
    ReachesL L g t (Site.pc (loopSite e (g % L.block) (i + 1)))
      (AtR e L g R0 ⟨loopSite e (g % L.block) (i + 1), i + 1, v⟩) :=
  ((seg_inc (L := L) (g := g) (R0 := R0) ok (i := i)).comp
    (fun t hpc hs ha hf hP => reach_loop hE ok (by omega) v hpc hs ha hf hP)) t hpc hs ha hf hP

theorem step_arrive (hE : EntryRegs e L g R0) : StepAtL e L g R0 ⟨.arrive, i, v⟩ := by
  refine stepAt_of Cert.Shard1.code_mbarArrive_3 rfl (.inr ⟨trivial, by kernel_rfl⟩) ?_
  intro t ev u ha hi hf
  right
  have hp : Plain t := ⟨ha.2.1, ha.2.2.1, ha.2.2.2.1⟩
  have hev := callbackFrame_fires (ev_arrive (L := L) (g := g) hp) hf
  have hlt : i < e.limit := hi.loop (by intro h; cases h) (by intro h; cases h)
    (by intro h; cases h) (by intro _ h; cases h)
  refine ⟨advance e (g % L.block) ⟨.arrive, i, v⟩, rfl, inv_advance hi hlt, ?_⟩
  refine reaches_of_post hev (P := BodyR e L g R0 i) (fun R h => ?_) ?_
  · obtain ⟨-, -, -, -, hF, hC, -⟩ := ha
    exact transfer (stable_body (fun _ h => h)) (fun r hr => by
      simp [writesOf, Proof.writesRegs] at hr) ⟨hF, hC⟩ h
  · rw [ha.1]
    exact fun t hpc hs ha hf hP => reach_next hE hi.entry hlt hpc hs ha hf hP

theorem step_bar21 (hE : EntryRegs e L g R0) : StepAtL e L g R0 ⟨.bar21, i, v⟩ := by
  refine stepAt_of Cert.Shard1.code_bar_21 rfl (.inl rfl) ?_
  intro t ev u ha hi hf
  right
  have hp : Plain t := ⟨ha.2.1, ha.2.2.1, ha.2.2.2.1⟩
  have hev := callbackFrame_fires (ev_barN (L := L) (g := g) hp) hf
  have hlt := iter_lt_of hi rfl
  have hP : ∀ R, (∀ r, r ∉ writesOf (Op.barSyncN (.imm 0) (.imm 128) true) →
      R r = t.regs r) → BodyR e L g R0 i R :=
    fun R h => (body_post ha rfl (fun r hr => by simp [writesOf, Proof.writesRegs] at hr) h).1
  have h177 : ∀ R, BodyR e L g R0 i R →
      R 177 = some (.pred (decide (g % L.block % 128 = 0))) :=
    fun R h => (input_regs hE h.1).2.2.2.2.2.2.2.2
  by_cases hl : g % L.block % 128 = 0
  · refine ⟨⟨.arrive, i, v⟩, by simp [Proof.Softmax.Control.next, hl], inv_arrive hi hl, ?_⟩
    refine reaches_of_post hev hP ?_
    rw [ha.1]
    refine SegL.refl fun R h => ⟨h.1, h.2, fun _ => ?_⟩
    have hg : guardAt (Site.pc .arrive) = 177 := by kernel_rfl
    rw [hg, h177 R h, hl]; rfl
  · refine ⟨advance e (g % L.block) ⟨.bar21, i, v⟩, by simp [Proof.Softmax.Control.next, hl],
      inv_advance hi hlt, ?_⟩
    refine reaches_of_post hev (P := fun R => BodyR e L g R0 i R ∧ R 177 = some (.pred false))
      (fun R h => ⟨hP R h, by rw [h177 R (hP R h)]; simp [hl]⟩) ?_
    rw [ha.1]
    have s := hv (L := L) (g := g) (a := 1013) (b := 1014) (offs := [(177, false)])
      (keep := keepBody ++ [177]) (P := fun R => BodyR e L g R0 i R ∧ R 177 = some (.pred false))
      (by decide) (by decide) (by kernel_rfl)
      (stable_and (stable_body (by decide)) (stable_reg (by decide)))
      (fun R h x hx => by simp only [List.mem_singleton] at hx; subst hx; exact h.2)
    exact s.comp fun t hpc hs ha hf hP => reach_next hE hi.entry hlt hpc hs ha hf hP.1

end Sites

end
end PTX.Kernels.InklingRelDecode.Proof.Ref.Softmax

end
end

/-! ## Ref.SoftmaxV5StepsC -/

section

public section

/-! # Steps of the bias loads (`Ref/SoftmaxV5StepsC.lean`)

The 64 bias loads of the first block (`.pre j`, guarded by `%p85`) and the 64 prefetch loads of
the next block (`.nxt j`, guarded by `%p92`). -/

namespace PTX.Kernels.InklingRelDecode.Proof.Ref.Softmax
open PTX PTX.V5 PTX.V5.Core PTX.V5.Cert PTX.EventFrame
open PTX.Kernels.InklingRelDecode.Proof.Softmax.Control

noncomputable section

set_option maxRecDepth 8000

variable {L : Launch} {g : Nat} {e : Entry} {R0 : Nat → Option Value}

/-- A weak scalar load of one register through a register address. -/
@[expose] def isLoad1 : Op → Bool
  | .mem a => (a.rule == some .threadAccess) && (a.locSpace?.isSome) &&
      (match a.addr.base with | .reg _ _ => true | _ => false) && (a.kind == .load) &&
      (a.sem == .weak) && (a.regs.length == 1)
  | _ => false

theorem ev_load1 {t : TState} {op : Op} (h : isLoad1 op = true) (hp : Plain t) :
    CallbackFrame (EvPost t (writesOf op)) (eventTmpl Assumptions.all L g t op) := by
  cases op with
  | mem a =>
    simp only [isLoad1, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨⟨⟨hr, hl⟩, hb⟩, hk⟩, hs⟩, hn⟩ := h
    obtain ⟨sp, hsp⟩ := Option.isSome_iff_exists.mp hl
    cases hbase : a.addr.base with
    | reg base w =>
      cases hregs : a.regs with
      | nil => simp [hregs] at hn
      | cons d rest =>
        cases rest with
        | nil => exact ev_load hr hsp hbase hk hs hregs hp
        | cons _ _ => simp [hregs] at hn
    | _ => simp [hbase] at hb
  | _ => simp [isLoad1] at h

/-- The instruction at a pc of the shards. -/
@[expose] def insAt (pc : Nat) : Instr := (slook pc).getD ⟨none, .ret⟩

/-! ## The first block's bias loads -/

private theorem pre_facts : ∀ j : Fin 64,
    (slook (680 + 2 * j.val)).isSome = true ∧
    (insAt (680 + 2 * j.val)).guard = some (85, false) ∧
    isLoad1 (insAt (680 + 2 * j.val)).op = true ∧
    (insAt (680 + 2 * j.val)).op.isLocal = false ∧
    ((writesOf (insAt (680 + 2 * j.val)).op).all fun r =>
      !([496, 497, 175, 1956, 85].contains r)) = true ∧
    guardAt (680 + 2 * j.val) = 85 := by
  decide +kernel

private theorem pre_checks : ∀ j : Fin 63,
    check hooks [496, 497, 175, 1956, 85] [] (681 + 2 * j.val) (682 + 2 * j.val)
      ((kernel.code.drop (681 + 2 * j.val)).take
        (682 + 2 * j.val - (681 + 2 * j.val))) = true := by
  decide +kernel

theorem step_pre (hE : EntryRegs e L g R0) (j : Fin 64) {i : Nat} {v : Carry} :
    StepAtL e L g R0 ⟨.pre j, i, v⟩ := by
  obtain ⟨hsome, hgd, hld, hloc, hwr, hgA⟩ := pre_facts j
  have hcode : kernel.code[Site.pc (.pre j)]? = some (insAt (680 + 2 * j.val)) := code_at hsome
  refine stepAt_of hcode hloc
    (.inr ⟨trivial, by rw [hgd]; exact congrArg _ (by rw [← hgA]; rfl)⟩) ?_
  intro t ev u ha hi hf
  right
  have hp : Plain t := ⟨ha.2.1, ha.2.2.1, ha.2.2.2.1⟩
  have hev := callbackFrame_fires (ev_load1 (L := L) (g := g) hld hp) hf
  obtain ⟨hi0, -⟩ := hi.pre j rfl
  subst hi0
  have hi' : instrAt (Site.pc (.pre j)) = insAt (680 + 2 * j.val) := by simp [instrAt, hcode]
  have hP : ∀ R, (∀ r, r ∉ writesOf (insAt (680 + 2 * j.val)).op → R r = t.regs r) →
      EarlyP e L g R0 R ∧ R 85 = some (.pred true) := by
    intro R h
    obtain ⟨-, -, -, -, hF, hC, hG⟩ := ha
    have h85 : t.regs 85 = some (.pred true) := by
      have := hG trivial; rwa [show Site.pc (.pre j) = 680 + 2 * j.val from rfl, hgA] at this
    refine transfer (keep := [496, 497, 175, 1956, 85])
      (stable_and (stable_earlyP (by decide)) (stable_reg (by decide)))
      (fun r hr => ⟨event_writes (.inl (by simp only [Site.pc]; omega)) r (hi' ▸ hr), ?_⟩)
      ⟨⟨hF, hC⟩, h85⟩ h
    have := List.all_eq_true.mp hwr r hr
    simpa using this
  by_cases hj : j.val + 1 < 64
  · refine ⟨⟨.pre ⟨j.val + 1, hj⟩, 0, v⟩, by simp [Proof.Softmax.Control.next, hj],
      inv_pre hi _, ?_⟩
    refine reaches_of_post hev hP ?_
    rw [ha.1]
    have hs := pre_checks ⟨j.val, by omega⟩
    have hpc : Site.pc (.pre ⟨j.val + 1, hj⟩) = 682 + 2 * j.val := by simp only [Site.pc]; omega
    have hpc0 : Site.pc (.pre j) + 1 = 681 + 2 * j.val := by simp only [Site.pc]; omega
    rw [hpc, hpc0]
    refine (hv (offs := []) (by omega) (by omega) hs
      (stable_and (stable_earlyP (by decide)) (stable_reg (by decide))) (by simp)).mono
      (fun R h => h) (fun R h => ⟨h.1.1, h.1.2, fun _ => ?_⟩)
    have hg := (pre_facts ⟨j.val + 1, hj⟩).2.2.2.2.2
    rw [show Site.pc (.pre ⟨j.val + 1, hj⟩) = 680 + 2 * (j.val + 1) from rfl, hg]
    exact h.2
  · have hj63 : j.val = 63 := by omega
    refine ⟨⟨loopSite e (g % L.block) 0, 0, v⟩, by simp [Proof.Softmax.Control.next, hj],
      inv_loopSite hi.entry hi.thread (Nat.zero_le _), ?_⟩
    refine reaches_of_post hev hP ?_
    have hpc0 : t.pc + 1 = 807 := by rw [ha.1]; simp only [Site.pc]; omega
    rw [hpc0]
    exact ((seg_pretail hE hi.entry).mono (fun R h => h.1) (fun R h => h)).comp
      (fun t hpc hs ha hf hP => reach_loop hE hi.entry (Nat.zero_le _) v hpc hs ha hf hP)

/-! ## The prefetch of the next block's bias -/

private theorem nxt_facts : ∀ j : Fin 64,
    (slook (1124 + 2 * j.val)).isSome = true ∧
    (insAt (1124 + 2 * j.val)).guard = some (92, false) ∧
    isLoad1 (insAt (1124 + 2 * j.val)).op = true ∧
    (insAt (1124 + 2 * j.val)).op.isLocal = false ∧
    ((writesOf (insAt (1124 + 2 * j.val)).op).all fun r =>
      !((keepBody ++ [92]).contains r)) = true ∧
    guardAt (1124 + 2 * j.val) = 92 := by
  decide +kernel

private theorem nxt_checks : ∀ j : Fin 63,
    check hooks (keepBody ++ [92]) [] (1125 + 2 * j.val) (1126 + 2 * j.val)
      ((kernel.code.drop (1125 + 2 * j.val)).take
        (1126 + 2 * j.val - (1125 + 2 * j.val))) = true := by
  decide +kernel

theorem step_nxt (hE : EntryRegs e L g R0) (j : Fin 64) {i : Nat} {v : Carry} :
    StepAtL e L g R0 ⟨.nxt j, i, v⟩ := by
  obtain ⟨hsome, hgd, hld, hloc, hwr, hgA⟩ := nxt_facts j
  have hcode : kernel.code[Site.pc (.nxt j)]? = some (insAt (1124 + 2 * j.val)) := code_at hsome
  refine stepAt_of hcode hloc
    (.inr ⟨trivial, by rw [hgd]; exact congrArg _ (by rw [← hgA]; rfl)⟩) ?_
  intro t ev u ha hi hf
  right
  have hp : Plain t := ⟨ha.2.1, ha.2.2.1, ha.2.2.2.1⟩
  have hev := callbackFrame_fires (ev_load1 (L := L) (g := g) hld hp) hf
  have hi' : instrAt (Site.pc (.nxt j)) = insAt (1124 + 2 * j.val) := by simp [instrAt, hcode]
  have hP : ∀ R, (∀ r, r ∉ writesOf (insAt (1124 + 2 * j.val)).op → R r = t.regs r) →
      BodyR e L g R0 i R ∧ R 92 = some (.pred true) := by
    intro R h
    obtain ⟨-, -, -, -, hF, hC, hG⟩ := ha
    have h92 : t.regs 92 = some (.pred true) := by
      have := hG trivial; rwa [show Site.pc (.nxt j) = 1124 + 2 * j.val from rfl, hgA] at this
    refine transfer (keep := keepBody ++ [92])
      (stable_and (stable_body (by decide)) (stable_reg (by decide)))
      (fun r hr => ⟨event_writes (.inl (by simp only [Site.pc]; omega)) r (hi' ▸ hr), ?_⟩)
      ⟨⟨hF, hC⟩, h92⟩ h
    have := List.all_eq_true.mp hwr r hr
    simpa using this
  by_cases hj : j.val + 1 < 64
  · refine ⟨⟨.nxt ⟨j.val + 1, hj⟩, i, v⟩, by simp [Proof.Softmax.Control.next, hj],
      inv_nxt hi _, ?_⟩
    refine reaches_of_post hev hP ?_
    rw [ha.1]
    have hs := nxt_checks ⟨j.val, by omega⟩
    have hpc : Site.pc (.nxt ⟨j.val + 1, hj⟩) = 1126 + 2 * j.val := by simp only [Site.pc]; omega
    have hpc0 : Site.pc (.nxt j) + 1 = 1125 + 2 * j.val := by simp only [Site.pc]; omega
    rw [hpc, hpc0]
    refine (hv (offs := []) (by omega) (by omega) hs
      (stable_and (stable_body (by decide)) (stable_reg (by decide))) (by simp)).mono
      (fun R h => h) (fun R h => ⟨h.1.1, h.1.2, fun _ => ?_⟩)
    have hg := (nxt_facts ⟨j.val + 1, hj⟩).2.2.2.2.2
    rw [show Site.pc (.nxt ⟨j.val + 1, hj⟩) = 1124 + 2 * (j.val + 1) from rfl, hg]
    exact h.2
  · refine ⟨⟨.waitS, i, v⟩, by simp [Proof.Softmax.Control.next, hj], inv_nxt_wait hi, ?_⟩
    refine reaches_of_post hev hP ?_
    have hpc0 : t.pc + 1 = 1251 := by rw [ha.1]; simp only [Site.pc]; omega
    rw [hpc0]
    exact (seg_round hE).mono (fun R h => h.1)
      (fun R h => atR_body rfl (by simp [Guarded]) ⟨h.1, h.2, trivial⟩)

end
end PTX.Kernels.InklingRelDecode.Proof.Ref.Softmax

end
end
