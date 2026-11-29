-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.FlashMlaSparseDecodeH64.Proof.Wg1.Core
public import Kernels.FlashMlaSparseDecodeH64.Proof.Lib.LenRead
public import Kernels.FlashMlaSparseDecodeH64.Proof.Lib.IndexEntry
public import Lemmas.Flow.ShflU
public import Lemmas.Flow.ShflFor
public import Lemmas.Flow.StepsQShfl
import Lemmas.Flow.Step.SiteShape
import Kernels.FlashMlaSparseDecodeH64.Proof.Cert.Code5

import Kernels.FlashMlaSparseDecodeH64.Proof.Cert.Code3
import Kernels.FlashMlaSparseDecodeH64.Proof.Cert.Code5
import Kernels.FlashMlaSparseDecodeH64.Proof.Cert.Code7

public section
-- Merged from NcRead.lean
/-! # The idle code's length loads read the row's words

-- domain: consistent

The event the idle code fires at a length load whose pointer is set (`ldA`, pc 2596; `ldB`, pc
2601) is the `.nc` read of the four bytes of the row's word (`idle_topk_read`, `idle_extra_read`):
the address register holds the row's address in the array (`idleVal`, `Lib/Idle.lean`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg1
open PTX PTX.Proof PTX.Flow PTX.Flow.Arith32

noncomputable section

variable {P : Params} {L : Launch} {m : Mem0} {g : Nat}
  {s : IdleSite} {t : TState} {ins : Instr} {e : Event} {o : Option TState}

/-- **The top-k length load reads the row's word.** -/
theorem idle_topk_read (hp : Pre P L m) {x : Nat} (hx : P.topkLenBase = some x)
    (hs : s = .ldA) (hat : (idle P L g).AtD s t)
    (hc : kernel.code[(idle P L g).pc s]? = some ins)
    (hf : Fires ((idle P L g).pc s) (eventTmpl Assumptions.all L g t ins.op) e o) :
    ∃ bs, ReadsLaunchWord e (x + 4 * ctaidY L g) bs := by
  obtain ⟨-, hal, hrange⟩ := hp.topkLenAddressable x hx
  obtain ⟨hpc, hsub, -, -, hF⟩ := hat
  subst hs
  have hreg := regs_of_factsFrom hF (r := 3106) (by decide)
  simp only [idleVal, idleVals, hx, Option.getD_some, List.lookup] at hreg
  obtain rfl := Option.some.inj (hc.symm.trans Flow.code_2596)
  exact len_read hp hrange hal hpc hsub hreg
    (by show ncLoads.contains 2596 = true; decide) hf

/-- **The extra length load reads the row's word.** -/
theorem idle_extra_read (hp : Pre P L m) {x : Nat} (hx : P.extraTopkLenBase = some x)
    (hs : s = .ldB) (hat : (idle P L g).AtD s t)
    (hc : kernel.code[(idle P L g).pc s]? = some ins)
    (hf : Fires ((idle P L g).pc s) (eventTmpl Assumptions.all L g t ins.op) e o) :
    ∃ bs, ReadsLaunchWord e (x + 4 * ctaidY L g) bs := by
  obtain ⟨-, hal, hrange⟩ := hp.extraTopkLenAddressable x hx
  obtain ⟨hpc, hsub, -, -, hF⟩ := hat
  subst hs
  have hreg := regs_of_factsFrom hF (r := 3108) (by decide)
  simp only [idleVal, idleVals, hx, Option.getD_some, List.lookup] at hreg
  obtain rfl := Option.some.inj (hc.symm.trans Flow.code_2601)
  exact len_read hp hrange hal hpc hsub hreg
    (by show ncLoads.contains 2601 = true; decide) hf

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg1
end

public section
-- Merged from Steps.lean
/-! # Warpgroup 1's head and idle code: their obligations

The head's `setmaxnreg` steps to the shuffle; the shuffle's successor is the code's dispatch on
its word: the TMA or MMA election, the idle code's first event (`idleFirst`, by its cases), or
the index warp's first event (`ixFirst`, by its parameter prefix `ixw_entry`). The idle code's
loads continue by the extra pointer's test, its barrier to the return. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg1
open PTX PTX.Proof PTX.Flow PTX.Flow.Arith32

noncomputable section
set_option maxRecDepth 100000
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

variable {P : Params} {L : Launch} {m : Mem0} {g : Nat}

/-- The facts after the head shuffle returned the word `x` with validity `ok`. -/
abbrev hshFacts (L : Launch) (g : Nat) (x : BitVec 64) (ok : Bool) : List (Nat × Value) :=
  (10, .pred ok) :: (558, .bits 32 x) :: Flow.factsFrom (Flow.live 1843) (entryVal L g)

theorem head_tma (x : BitVec 64) (ok : Bool) (h7 : ¬ scmpi .eq .b x 7 = true)
    (h5 : scmpi .eq .b x 5 = true) :
    ∃ n, Seg kernel Assumptions.all L g n 1844 (hshFacts L g x ok) 2165
      (Flow.factsFrom (Flow.live 2165) (entryVal L g)) := by
  seg_sym using w1_seg

theorem head_mma (x : BitVec 64) (ok : Bool) (h7 : ¬ scmpi .eq .b x 7 = true)
    (h5 : ¬ scmpi .eq .b x 5 = true) (h4 : ¬ scmpi .ne .b x 4 = true) :
    ∃ n, Seg kernel Assumptions.all L g n 1844 (hshFacts L g x ok) 1853
      (Flow.factsFrom (Flow.live 1853) (entryVal L g)) := by
  seg_sym using w1_seg

/-- **The head's dispatch to the idle code**: the dispatch's tests to pc 2587, then the idle
code's walk (`IdleWalk.walk`). -/
theorem head_idle (hp : Pre P L m) (x : BitVec 64) (ok : Bool)
    (h7 : ¬ scmpi .eq .b x 7 = true) (h5 : ¬ scmpi .eq .b x 5 = true)
    (h4 : scmpi .ne .b x 4 = true) :
    ∃ n, Seg kernel Assumptions.all L g n 1844 (hshFacts L g x ok) (idleFirst P L g).pc
      (idleEnd P L g (idleFirst P L g)) :=
  Seg.comp_ex (q := 2587) (H := idleWk0 L g) (by seg_sym using w1_seg) (IdleWalk.walk hp)

/-- **The head's dispatch to the index warp**: the dispatch's test to pc 2332, then the index
warp's parameter prefix (`ixw_entry`). -/
theorem head_index (hp : Pre P L m) (x : BitVec 64) (ok : Bool) (h7 : scmpi .eq .b x 7 = true) :
    SegU kernel Assumptions.all L g 1844 (hshFacts L g x ok) (ixFirst P L g).1.pc
      (ixFacts P L g (ixFirst P L g).2 (ixFirst P L g).1) := by
  obtain ⟨n, h⟩ : ∃ n, Seg kernel Assumptions.all L g n 1844 (hshFacts L g x ok) 2332
      (Flow.factsFrom (Flow.live 2332) (entryVal L g)) := by seg_sym using w1_seg
  exact SegU.comp (SegU.of_seg h) (ixw_entry hp)

/-- The head's sites but the shuffle: the `setmaxnreg` steps to the shuffle. -/
theorem stepAt_head0 (s : Site) (hx : exitOf s = none) (hh : s ≠ .hsh) :
    (code P L g).StepAt s := by
  site_cases s except [.hsh => (absurd rfl hh)]
    skip_by (simp [exitOf] at hx)
    trans [succ, dispatch]
    seg_by (w1_seg) inv_by (exact fun _ => trivial) guard_by (trivial)

/-- The dispatch never stops on a received word. -/
theorem dispatch_ne (v : Value) : dispatch v ≠ none := by
  simp only [dispatch]
  split
  · split_ifs <;> simp
  · simp

/-- **The head's shuffle**: its successor is the dispatch on its word, reached by the dispatch's
walk (`head_index`, `head_tma`, `head_idle`, `head_mma`). -/
theorem stepAt_hsh (hp : Pre P L m) : (code P L g).StepAtU .hsh := by
  refine Code.step_shflU (nv := fun v _ => dispatch v)
    (by code_lookup) (by fact_free) (by fact_free) (by decide) (fun _ _ _ _ _ _ => rfl) rfl rfl
    (fun v _ => dispatch_ne v) ?_
  intro v ok d' hv
  simp only [dispatch] at hv
  split at hv
  · rename_i x
    split_ifs at hv with h7 h5 h4 <;> simp only [Option.some.injEq] at hv <;>
      subst hv
    · exact ⟨rfl, rfl, trivial, head_index hp x ok h7⟩
    · obtain ⟨_, h⟩ := head_tma (L := L) (g := g) x ok h7 h5
      exact ⟨rfl, rfl, trivial, SegU.of_seg h⟩
    · obtain ⟨_, h⟩ := head_idle hp x ok h7 h5 h4
      exact ⟨rfl, rfl, trivial, SegU.of_seg h⟩
    · obtain ⟨_, h⟩ := head_mma (L := L) (g := g) x ok h7 h5 h4
      exact ⟨rfl, rfl, trivial, SegU.of_seg h⟩
  · simp at hv

/-- **The head**: its `setmaxnreg` steps to the shuffle, and the shuffle's successor is the
dispatch on its word. -/
theorem stepAt_head (hp : Pre P L m) (s : Site) (hx : exitOf s = none) :
    (code P L g).StepAtU s := by
  by_cases hh : s = .hsh
  · subst hh
    exact stepAt_hsh hp
  · exact (stepAt_head0 s hx hh).toStepAtU

/-- **The idle code.** -/
theorem stepAt_idle (hp : Pre P L m) (s : IdleSite) : (idle P L g).StepAt s := by
  have _hobj := p0_eq hp
  site_cases s
    trans [isucc, idleAfterA, afterNc]
    seg_by (w1_seg) inv_by (exact fun _ => trivial) guard_by (trivial)

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg1
end

public section
-- Merged from StepFor.lean
/-! # The head's shuffle is strict for the words that are not the index warp's

`Wg1.stepFor_hsh`: the strict step (`Code.StepFor`) of the head's shuffle for an event whose
received word is not `7`. The words `4`, `5` and the idle code's reach their site by a strict
segment (`head_mma`, `head_tma`, `head_idle`); only the word `7`'s walk (`head_index`) is
tolerant. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg1
open PTX PTX.Proof PTX.Flow PTX.Flow.Arith32

noncomputable section
set_option maxRecDepth 100000

variable {P : Params} {L : Launch} {m : Mem0} {g : Nat}

/-- **The head's shuffle, strict for an event that received a word other than `7`.** -/
theorem stepFor_hsh (hp : Pre P L m) (e : Event)
    (h7 : ∀ md av bv cv x ok, e = ⟨Site.pc P L g .hsh, .shfl md av bv cv (.bits 32 x) ok⟩ →
      ¬ scmpi .eq .b x 7 = true) : (code P L g).StepFor .hsh e := by
  refine Code.step_shflFor (nv := fun v _ => dispatch v)
    (by code_lookup) (by fact_free) (by fact_free) (by decide) (fun _ _ _ _ _ _ => rfl) rfl rfl
    (fun v _ => dispatch_ne v) e ?_
  intro recv ok d' he hv
  obtain ⟨md, av, bv, cv, he⟩ := he
  simp only [dispatch] at hv
  split at hv
  · rename_i x
    have h7x := h7 md av bv cv x ok he
    by_cases c5 : scmpi .eq .b x 5 = true
    · simp [h7x, c5] at hv
      subst hv
      obtain ⟨n, h⟩ := head_tma (L := L) (g := g) x ok h7x c5
      exact ⟨fun _ => ⟨n, h⟩, rfl, rfl, fun _ => trivial⟩
    by_cases c4 : scmpi .ne .b x 4 = true
    · simp [h7x, c5, c4] at hv
      subst hv
      obtain ⟨n, h⟩ := head_idle hp x ok h7x c5 c4
      exact ⟨fun _ => ⟨n, h⟩, rfl, rfl, fun _ => trivial⟩
    · simp [h7x, c5, c4] at hv
      subst hv
      obtain ⟨n, h⟩ := head_mma (L := L) (g := g) x ok h7x c5 c4
      exact ⟨fun _ => ⟨n, h⟩, rfl, rfl, fun _ => trivial⟩
  · simp at hv

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg1
end

public section
-- Merged from StepQ.lean
/-! # The head's shuffle under an invariant, for the word `7`

`Wg1.stepForQ_hsh7`: the strict step obligation under an invariant `Q` of the concrete state
(`Code.StepForQ`) of the head's shuffle for an event that received the word `7`. The invariant
holds right after the shuffle (`hQ`), and the segment from there to the index warp's first event is
strict (`hseg`): the index warp's strict parameter prefix, which `Common/StrictIndex.lean`
supplies. -/

/-! # The head's dispatch to the index warp, as an exact segment

`Wg1.head_index_seg`: from the head's shuffle (pc 1844) with the word `7` the dispatch's tests lead
to pc 2332, with the entry registers' table. The index warp's strict parameter prefix
(`Index.qw_entry`) continues from there (`Common/StrictIndex.lean`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg1
open PTX PTX.Proof PTX.Flow PTX.Flow.Arith32

noncomputable section
set_option maxRecDepth 100000

variable {P : Params} {L : Launch} {g : Nat}

/-- **The head's walk to the index warp's entry.** -/
theorem head_index_seg (x : BitVec 64) (ok : Bool)
    (h7 : scmpi .eq .b x 7 = true) :
    ∃ n, Seg kernel Assumptions.all L g n 1844 (hshFacts L g x ok) 2332
      (Flow.factsFrom (Flow.live 2332) (entryVal L g)) := by
  seg_sym using w1_seg

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg1

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg1
open PTX PTX.Proof PTX.Flow PTX.Flow.Arith32 PTX.Flow.Havoc

noncomputable section
set_option maxRecDepth 100000

variable {P : Params} {L : Launch} {g : Nat}

/-- **The head's shuffle, strict under an invariant for the word `7`**: the events that satisfy
`Wf` at the shuffle's pc received the word `7`. -/
theorem stepForQ_hsh7 {Q : TState → Prop} {Wf : Event → Prop} (e : Event)
    (hW : ∀ e, Wf e → e.pc = Site.pc P L g .hsh → ∀ md av bv cv recv ok,
      e.kind = .shfl md av bv cv recv ok → ∃ x, recv = .bits 32 x ∧ scmpi .eq .b x 7 = true)
    (hQ : ∀ w : TState, w.pc = 1844 → Q w)
    (hseg : ∀ x ok, scmpi .eq .b x 7 = true →
      SegQ kernel Assumptions.all L g Q 1844 (hshFacts L g x ok) (Site.pc P L g .index)
        (headFacts P L g .index)) : (code P L g).StepForQ Q Wf .hsh e := by
  refine Code.step_shflForQ (nv := fun v _ => dispatch v)
    (by code_lookup) (by fact_free) (by fact_free) (by decide) (fun _ _ _ _ _ _ => rfl) rfl rfl e
    ?_
  intro recv ok hwe ⟨m, av, bv, cv, he⟩
  obtain ⟨x, rfl, hx⟩ := hW e hwe (by rw [he]) m av bv cv recv ok (by rw [he])
  refine ⟨.index, ?_, fun w hw => hQ w hw.1, rfl, rfl, fun _ => trivial, hseg x ok hx⟩
  simp [dispatch, hx]

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg1
end
