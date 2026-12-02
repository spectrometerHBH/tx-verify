-- SPDX-License-Identifier: Apache-2.0
module

import Kernels.FlashMlaSparseDecodeH64.Proof.Cert.Regs

public import Kernels.FlashMlaSparseDecodeH64.Proof.Index.StrictWalkC
import Kernels.FlashMlaSparseDecodeH64.Proof.Lib.CertLookup
public import Kernels.FlashMlaSparseDecodeH64.Proof.Lib.Launch
public import Kernels.FlashMlaSparseDecodeH64.Proof.Lib.Index
public import Kernels.FlashMlaSparseDecodeH64.Proof.Lib.Static
import Kernels.FlashMlaSparseDecodeH64.Proof.Cert.Shard5
public import Lemmas.Kernel.FailCounts
import Lemmas.V5.Core.Tmpl
import Lemmas.V5.Cert.SymExec
import Kernels.FlashMlaSparseDecodeH64.Proof.Cert.Shard4
import Kernels.FlashMlaSparseDecodeH64.Proof.Ref.ReturnV5

section

open scoped PTX.Kernels.FlashMlaSparseDecodeH64.Proof.CertLookup

section

public section

/-! # The strict walks of the main loop -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Index
open PTX PTX.Proof
open PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Word
open PTX.V5.Cert (VTag EnvTyped)

set_option maxRecDepth 100000


variable {P : Params} {L : Launch} {g : Nat}

/-- Establish the page pointer and starting lane position before reading the first block. -/
private theorem qk_entryM_setup (hP : Plain L g) (c : IxCtl) (y0 y1 : BitVec 64) :
    TagPath kernel Assumptions.all L g (QT ixQt) 2410
      (factsFrom (ixLive 2409)
        (ixVal P L g { c with m0 := y0, m1 := y1, slot := 0, par := false })) 2420
      (factsFrom (ixLive 2420) (ixVal P L g
        { c with
          m0 := y0, m1 := y1, slot := 0, par := false,
          aptr := ixAp0 P L g, wpos := ixPos0 L g })) := by
  ixq_seg

/-- After the first pair, into the main loop (pcs 2404–2425). -/
theorem qk_entryM (hP : Plain L g) (c : IxCtl) (y0 y1 : BitVec 64)
    (h : scmpi .lt .s (ixNmin c.l0 c.l1) 1 = false) :
    TagPath kernel Assumptions.all L g (QT ixQt) 2404
      ((2974, w32 y0) :: (2973, w32 y1) :: ixFacts P L g c .pre) 2426
      (factsFrom (ixLive 2426) (ixVal P L g (entryA P L g { c with m0 := y0, m1 := y1 }))) := by
  ixq_br 2409 18 (scmpi .lt .s (ixNmin c.l0 c.l1) 1)
    { c with m0 := y0, m1 := y1, slot := 0, par := false } (mla_code% 2409) with h
  refine TagPath.comp (qk_entryM_setup (P := P) (g := g) hP c y0 y1) ?_
  ixq_seg

/-- After the first pair, past the main loop (pcs 2404–2409). -/
theorem qk_entryD (hP : Plain L g) (c : IxCtl) (y0 y1 : BitVec 64)
    (h : scmpi .lt .s (ixNmin c.l0 c.l1) 1 = true) :
    TagPath kernel Assumptions.all L g (QT ixQt) 2404
      ((2974, w32 y0) :: (2973, w32 y1) :: ixFacts P L g c .pre) 2495
      (factsFrom (ixLive 2495)
        (ixVal P L g { c with m0 := y0, m1 := y1, slot := 0, par := false })) := by
  ixq_br 2409 18 (scmpi .lt .s (ixNmin c.l0 c.l1) 1)
    { c with m0 := y0, m1 := y1, slot := 0, par := false } (mla_code% 2409) with h
  ixq_seg

/-- **After the first pair.** -/
theorem qk_entry (hP : Plain L g) (c : IxCtl) (y0 y1 : BitVec 64) :
    TagPath kernel Assumptions.all L g (QT ixQt) 2404
      ((2974, w32 y0) :: (2973, w32 y1) :: ixFacts P L g c .pre)
      (afterPre P L g { c with m0 := y0, m1 := y1 }).1.pc
      (ixFacts P L g (afterPre P L g { c with m0 := y0, m1 := y1 }).2
        (afterPre P L g { c with m0 := y0, m1 := y1 }).1) := by
  cases h : scmpi .lt .s (ixNmin c.l0 c.l1) 1
  · rw [show afterPre P L g { c with m0 := y0, m1 := y1 } =
      mainTop (entryA P L g { c with m0 := y0, m1 := y1 }) by
      unfold afterPre mainEntry; rw [h]; rfl]
    exact TagPath.comp (qk_entryM hP c y0 y1 h) (qk_top hP _)
  · rw [show afterPre P L g { c with m0 := y0, m1 := y1 } =
      ixMainDone { c with m0 := y0, m1 := y1, slot := 0, par := false } by
      unfold afterPre ixNoMain; rw [h]; rfl]
    exact TagPath.comp (qk_entryD hP c y0 y1 h) (qw_done hP _)

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Index

end

section

-- domain: consistent
public section

/-! # The index warp's pair loads: the cores of their address

The state-level cores of `Index/Export/Addr.lean`, which need no `Follow`: from the index state at
a pair load (its site, element, the counters' invariant `Ctr` with the block `i`, the lane's length
words) the load's access is word `64 b + 2 lane + el` of the lane's row, below the array's length
(`main_pair_core`, `extra_pair_core`). The machine's no-stop obligation uses them before `Follow`
exists. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.Proof MbarRow FlashMlaSparseDecodeH64
open PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Word

noncomputable section

section
variable {K : Kernel} {A : List Assumption} {L : Launch} {g : Nat}

/-- A segment under one invariant is a segment under another, when they agree at its ends. -/
private theorem mapTags {Q Q' : TState → Prop} {a b : Nat} {F G : List (Nat × Value)}
    (h : TagPath K A L g Q a F b G) (h0 : ∀ t, At t a F → Q' t → Q t)
    (h1 : ∀ t, At t b G → Q t → Q' t) : TagPath K A L g Q' a F b G := by
  intro t ht hq
  obtain ⟨u, hr, hu, hQ⟩ := h t ht (h0 t ht hq)
  exact ⟨u, hr, hu, h1 u hu hQ⟩

end

variable {P : Params} {L : Launch}  {m : Mem0}

private theorem site_pc {s : IxSite} (h : s.pc = 2403 ∨ s.pc = 2429 ∨ s.pc = 2501 ∨ s.pc = 2517) :
    s = .pre ∨ s = .pf ∨ s = .xpre ∨ s = .xpf := by
  cases s <;> simp [IxSite.pc] at h ⊢

theorem pair_nc_at {pc el : Nat} {x : BitVec 64} {a : Acc} {bs : List (Option Byte)}
    (h : Index.NcAt x el ⟨pc, .nc a bs⟩) :
    a.loc = (⟨.global, 0, (truncBits 64 x + BitVec.ofInt 64 0).toNat⟩ : Loc).at (4 * el) ∧
      a.size = 4 := by
  rcases h with ⟨a', bs', hk, hloc, hsz⟩ | ⟨f, hk⟩
  · dsimp only at hk
    obtain ⟨rfl, rfl⟩ := Kind.nc.inj hk
    exact ⟨hloc, hsz⟩
  · cases hk

/-- **The main index array's pair load** (pcs `2403`, `2429`) at a state with block `i` reads word
`64 b + 2 lane + el` of the lane's row, below `topk`. -/
theorem main_pair_core (hp : Pre P L m) {g pc i : Nat} {a : Acc} {bs : List (Option Byte)}
    {d : Index.D} (hpcd : d.site.pc = pc) (hEv : Index.EvK P L g d ⟨pc, .nc a bs⟩)
    (hel : d.el < 2) (hct : Index.Ctr P L g d.site d.c i)
    (h0 : d.c.l0 = lenWA P L (g / L.block)) (hpc : pc = 2403 ∨ pc = 2429) :
    ∃ b : Nat, d.el < 2 ∧ (pc = 2403 → b = 0) ∧ (pc = 2429 → b = i + 1) ∧
      64 * b + 2 * (tidOf L g % 32) + d.el < P.topk ∧ a.size = 4 ∧
      a.loc = ⟨.global, 0, P.indicesBase + 4 * ((ctaidY L g * P.s_q + ctaidX L g) * P.topk +
        (64 * b + 2 * (tidOf L g % 32) + d.el))⟩ := by
  obtain ⟨site, el, ac, c⟩ := d
  have hl := Nat.mod_lt (tidOf L g) (show 0 < 32 by norm_num)
  obtain ⟨hwa, -, -, hle, -⟩ := len_words hp (g / L.block)
  have hk := hp.topkDiv64
  have hkp := hp.topkPos
  have hM : Index.nMain c.l0 = numOrigBlocks (P.topkLen (rowOf L (g / L.block))) := by
    rw [h0, hwa]; exact Index.nMain_val (by have := hp.topkAdd63Lt; omega)
  have hM64 := Index.blocks_main_le hle hk hkp
  have hrow : (ctaidY L g * P.s_q + ctaidX L g) * P.topk =
      ctaidX L g * P.topk + ctaidY L g * (P.s_q * P.topk) := by ring
  have hS := site_pc (s := site) (by rw [hpcd]; omega)
  dsimp only at hpcd hel hct hM
  dsimp only
  rcases hS with rfl | rfl | rfl | rfl
  · obtain ⟨hloc, hsz⟩ := pair_nc_at hEv
    have hv := ixA_main_lt hp g (j := 2 * (tidOf L g % 32)) (by omega)
    rw [ixAddr0_val hp g, ixA_addr (by omega)] at hloc
    refine ⟨0, hel, fun _ => rfl, fun h => by simp [IxSite.pc] at hpcd; omega, by omega, hsz,
      ?_⟩
    rw [hloc]
    simp only [Loc.at, Loc.mk.injEq, true_and]
    omega
  · obtain ⟨hloc, hsz⟩ := pair_nc_at hEv
    obtain ⟨⟨-, -, -, -, hap⟩, hnm⟩ := hct
    have hmn : Index.nMin c.l0 c.l1 ≤ Index.nMain c.l0 := Nat.min_le_left _ _
    have hv := ixA_main_lt hp g (j := 64 * (i + 1) + 2 * (tidOf L g % 32)) (by omega)
    rw [hap, ixApB_val hp g, ixAddr0_val hp g, BitVec.ofNat_add_ofNat] at hloc
    rw [ixA_addr (by omega)] at hloc
    refine ⟨i + 1, hel, fun h => by simp [IxSite.pc] at hpcd; omega, fun _ => by omega,
      by omega, hsz, ?_⟩
    rw [hloc]
    simp only [Loc.at, Loc.mk.injEq, true_and]
    omega
  all_goals simp [IxSite.pc] at hpcd; omega

/-- **The extra index array's pair load** (pcs `2501`, `2517`) at a state with block `i` reads word
`64 b + 2 lane + el` of the lane's row, below `extra_topk`. -/
theorem extra_pair_core (hp : Pre P L m) {g pc i : Nat} {a : Acc} {bs : List (Option Byte)}
    {d : Index.D} (hpcd : d.site.pc = pc) (hEv : Index.EvK P L g d ⟨pc, .nc a bs⟩)
    (hel : d.el < 2) (hct : Index.Ctr P L g d.site d.c i)
    (h0 : d.c.l0 = lenWA P L (g / L.block)) (h1 : d.c.l1 = lenWB P L (g / L.block))
    (hpc : pc = 2501 ∨ pc = 2517) :
    ∃ b : Nat, d.el < 2 ∧ (pc = 2501 → b = 0) ∧
      (pc = 2517 → b + numOrigBlocks (P.topkLen (ctaidY L g)) = i + 1) ∧
      64 * b + 2 * (tidOf L g % 32) + d.el < P.extra_topk ∧ a.size = 4 ∧
      a.loc = ⟨.global, 0, P.extraIndicesBase + 4 * ((ctaidY L g * P.s_q + ctaidX L g) *
        P.extra_topk + (64 * b + 2 * (tidOf L g % 32) + d.el))⟩ := by
  obtain ⟨site, el, ac, c⟩ := d
  have hl := Nat.mod_lt (tidOf L g) (show 0 < 32 by norm_num)
  obtain ⟨hwa, hwb, hr, hle, hle2⟩ := len_words hp (g / L.block)
  rw [rowOf_cta] at hwa hwb hr hle hle2
  have hk := hp.extraDiv64
  have hM : Index.nMain c.l0 = numOrigBlocks (P.topkLen (ctaidY L g)) := by
    rw [h0, hwa]; exact Index.nMain_val (by have := hp.topkAdd63Lt; omega)
  have hR : roundsOf c.l0 c.l1 =
      totalBlocks (P.topkLen (ctaidY L g)) (P.extraTopkLen (ctaidY L g)) := by
    rw [h0, h1, hwa, hwb]; exact rounds_val hr
  have hB64 := Index.blocks_extra_le (a := P.topkLen (ctaidY L g)) hle2 hk
  have hrlt := Index.rounds_lt c.l0 c.l1
  have hrow : (ctaidY L g * P.s_q + ctaidX L g) * P.extra_topk =
      ctaidX L g * P.extra_topk + ctaidY L g * (P.s_q * P.extra_topk) := by ring
  have hS := site_pc (s := site) (by rw [hpcd]; omega)
  dsimp only at hpcd hel hct hM hR
  dsimp only
  rcases hS with rfl | rfl | rfl | rfl
  · simp [IxSite.pc] at hpcd; omega
  · simp [IxSite.pc] at hpcd; omega
  · obtain ⟨hMR, hi, -⟩ := hct
    have hx : 0 < P.extra_topk := by
      simp only [totalBlocks, numOrigBlocks, origPadded, ceilToMultiple, topkBlock] at hR hM
      omega
    obtain ⟨hloc, hsz⟩ := pair_nc_at hEv
    have hv := ixA_extra_lt hp g hx (j := 2 * (tidOf L g % 32)) (by omega)
    rw [ixAddr1_val hp g hx, ixA_addr (by omega)] at hloc
    refine ⟨0, hel, fun _ => rfl, fun h => by simp [IxSite.pc] at hpcd; omega, by omega, hsz,
      ?_⟩
    rw [hloc]
    simp only [Loc.at, Loc.mk.injEq, true_and]
    omega
  · obtain ⟨⟨hMR, h1', h2', -, -, hxa⟩, hnm⟩ := hct
    have hx : 0 < P.extra_topk := by
      simp only [totalBlocks, numOrigBlocks, origPadded, ceilToMultiple, topkBlock] at hR hM
      omega
    obtain ⟨hloc, hsz⟩ := pair_nc_at hEv
    have hxe : ((ixXa0 L g).toNat + 64 * (i - Index.nMain c.l0)) % 2 ^ 32 =
        tidOf L g % 32 * 2 + 64 * (i + 1 - Index.nMain c.l0) := by
      rw [ixXa0_val hp g, toNat_W (by omega)]
      omega
    have hv := ixA_extra_lt hp g hx
      (j := 64 * (i + 1 - Index.nMain c.l0) + 2 * (tidOf L g % 32)) (by omega)
    rw [hxa, hxe, ixXad_val hp g hx (by omega)] at hloc
    rw [ixA_addr (by omega)] at hloc
    refine ⟨i + 1 - Index.nMain c.l0, hel, fun h => by simp [IxSite.pc] at hpcd; omega,
      fun _ => by omega, by omega, hsz, ?_⟩
    rw [hloc]
    simp only [Loc.at, Loc.mk.injEq, true_and]
    omega

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

end

section

-- domain: consistent
public section

/-! # The index warp's pair loads read the row's int32 words: the cores

At a pair load whose access is word `j` of the lane's index row (`main_pair_core`,
`extra_pair_core`), which `Pre` allocates (`idxInput`, `extraIdxInput`) and which the read-only
assumption returns (`rebuild_acc`), the bytes the read records rebuild to the int32 word of the
row's index (`main_pair_word`, `extra_pair_word`). No `Follow` is used. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.Proof

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution}

/-- **A read-only word** (`rebuild_word` for a load whose access has any flags). -/
theorem rebuild_acc (hX : Consistent L kernel Assumptions.all m X) {i : EvId}
    {pc addr n : Nat} {a : Acc} {bs : List (Option Byte)} (hget : X.get i = some ⟨pc, .nc a bs⟩)
    (hsite : ncLoads.contains pc = true) (hloc : a.loc = ⟨.global, 0, addr⟩) (hsz : a.size = 4)
    (hmem : ∀ k < 4, m ⟨.global, 0, addr + k⟩ = some (some (word32Byte n k))) :
    rebuild 3 bs = .ok (b32 n) := by
  have hc := hX.asm Assumptions.ncReadOnly (by simp [Assumptions.all])
  obtain ⟨hlen, hbytes⟩ := hc i pc a bs hget hsite
  have heq : bs = (b32 n).toBytes.map some := by
    apply List.ext_getElem?
    intro k
    by_cases hk : k < 4
    · have hv := hbytes k (by omega) _ (by
        have := hmem k hk
        rw [show a.loc.at k = ⟨.global, 0, addr + k⟩ by rw [hloc]; rfl]
        exact this)
      simp only [Execution.initialByte, Option.getD_some] at hv
      rw [hv]
      simp [Value.toBytes, b32, word32Byte, List.getElem?_range hk, Value.bytes]
    · have hb : bs.length = 4 := by rw [hlen, hsz]
      rw [List.getElem?_eq_none (by omega)]
      symm
      apply List.getElem?_eq_none
      simpa [Value.toBytes, b32, Value.bytes] using Nat.le_of_not_gt hk
  rw [heq]
  exact V5.Core.rebuild_scalar (show 0 < 4 by decide) rfl


/-- **A main pair load's payload is the int32 word of its index.** -/
theorem main_pair_word (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    {g k pc : Nat} {a : Acc} {bs : List (Option Byte)}
    (he : X.get (g, k) = some ⟨pc, .nc a bs⟩) (hpc : pc = 2403 ∨ pc = 2429) {b el : Nat}
    (hlt : 64 * b + 2 * (tidOf L g % 32) + el < P.topk) (hsz : a.size = 4)
    (hloc : a.loc = ⟨.global, 0, P.indicesBase + 4 * ((ctaidY L g * P.s_q + ctaidX L g) * P.topk +
        (64 * b + 2 * (tidOf L g % 32) + el))⟩) :
    rebuild 3 bs = .ok (b32 (i32Bits (P.idx (ctaidY L g) (ctaidX L g)
      (64 * b + 2 * (tidOf L g % 32) + el)))) := by
  obtain ⟨hx, hy⟩ := ctaid_lt hp g
  have hs : ncLoads.contains pc = true := by rcases hpc with rfl | rfl <;> decide
  exact rebuild_acc hX he hs hloc hsz fun k hk => hp.idxInput _ hy _ hx _ hlt k hk

/-- **An extra pair load's payload is the int32 word of its index.** -/
theorem extra_pair_word (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    {g k pc : Nat} {a : Acc} {bs : List (Option Byte)}
    (he : X.get (g, k) = some ⟨pc, .nc a bs⟩) (hpc : pc = 2501 ∨ pc = 2517) {b el : Nat}
    (hlt : 64 * b + 2 * (tidOf L g % 32) + el < P.extra_topk) (hsz : a.size = 4)
    (hloc : a.loc = ⟨.global, 0, P.extraIndicesBase + 4 * ((ctaidY L g * P.s_q + ctaidX L g) *
        P.extra_topk + (64 * b + 2 * (tidOf L g % 32) + el))⟩) :
    rebuild 3 bs = .ok (b32 (i32Bits (P.extraIdx (ctaidY L g) (ctaidX L g)
      (64 * b + 2 * (tidOf L g % 32) + el)))) := by
  obtain ⟨hx, hy⟩ := ctaid_lt hp g
  have hpos : 0 < P.extra_topk := by omega
  have hs : ncLoads.contains pc = true := by rcases hpc with rfl | rfl <;> decide
  rcases hp.extraIdxInput with h0 | ⟨-, h⟩
  · omega
  · exact rebuild_acc hX he hs hloc hsz fun k hk => h _ hy _ hx _ hlt k hk

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

end

section

public section

/-! # The index warp's local time

The role's states in the order of its events (`place`). The state does not hold its block
number (the ring's slot and parity only), so the block is read from the counts: block `i` is the
sum of the arrivals on the four slots of `valid_coord_ready` (`blockOf`; under the reference
invariant it is the invariant's block, `blockOf_eq`). The two length loads are at places 0 and 1
(glued 103 and 104, below the loops); a site of block `i` is at
`ixBlk0 + stride * i + ord s + min el 1` (`Lib/Slots.lean`: glued `frame i + ord + min el 1`):
the first index pair 0–1, the extra cache's first pair 2–3, the next pair 4–5, the wait on
`valid_coord_free` at `ixWait = 6`, the shuffles 7, 8, the coordinate pair's store 9–10, the
validity byte 11, the arrival on `valid_coord_ready` at `ixArr = 12`. The CTA barrier is at
glued `endSlot` (`endAt`, for at most `2 ^ 26 + 3` blocks, `endAt_eq`) and the exit after it. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Index
open PTX PTX.Proof

noncomputable section

variable {L : Launch} {g : Nat}

/-- **The block of the counts**: the arrivals on the four slots of `valid_coord_ready`. -/
@[expose]
def blockOf (L : Launch) (g : Nat) (n : Cnt → Nat) : Nat :=
  n (.arrive (MbarRow.loc L g (.coordReady 0))) + n (.arrive (MbarRow.loc L g (.coordReady 1))) +
    n (.arrive (MbarRow.loc L g (.coordReady 2))) + n (.arrive (MbarRow.loc L g (.coordReady 3)))

/-- A site's order in its block. -/
@[expose]
def ord : IxSite → Nat
  | .pre => 0
  | .xpre => 2
  | .pf | .xpf => 4
  | .wA | .wB => 6
  | .sA1 | .sB1 => 7
  | .sA2 | .sB2 => 8
  | .stA | .stB => 9
  | .bA | .bB => 11
  | .arrA | .arrB => 12
  | .lenA | .lenB | .bar | .exit => 0

/-- The local place of the CTA barrier: glued `endSlot`. -/
@[expose]
def ixEndPlace : Nat := endSlot - ixOrg

/-- The barrier's place after block `i`: `ixEndPlace`, or past the block if it is later. -/
@[expose]
def endAt (i : Nat) : Nat := max ixEndPlace (ixBlk0 + stride * i + ixSpan)

/-- The place of site `s` at element `el` in block `i`. -/
@[expose]
def placeAt (i : Nat) (s : IxSite) (el : Nat) : Nat :=
  match s with
  | .lenA => 0
  | .lenB => 1
  | .bar => endAt i
  | .exit => endAt i + 1
  | s => ixBlk0 + stride * i + ord s + min el 1

/-- **The place of a state** with counts `n`: its site's in the block of the counts. -/
@[expose]
def place (L : Launch) (g : Nat) (d : D) (n : Cnt → Nat) : Nat :=
  placeAt (blockOf L g n) d.site d.el

/-- **The local time of a state**: its place. -/
@[expose]
def time (L : Launch) (g : Nat) (d : D) (n : Cnt → Nat) : Nat := place L g d n

/-- **Under the reference invariant the block of the counts is the invariant's block.** -/
theorem blockOf_eq {n : Cnt → Nat} {i : Nat}
    (hc : RingCounts L g n i 0) : blockOf L g n = i := by
  unfold blockOf
  rw [(hc 0).2, (hc 1).2, (hc 2).2, (hc 3).2]
  exact ring_sum i

/-- **The barrier is at `ixEndPlace`** (glued `endSlot`) for at most `2 ^ 26 + 3` blocks. -/
theorem endAt_eq {i : Nat} (h : i ≤ blockCap + 3) : endAt i = ixEndPlace := by
  simp only [endAt, ixEndPlace, endSlot, ixOrg, ixBlk0, loopBase, ixOff, stride, ixSpan,
    blockCap] at h ⊢
  omega

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Index

end

section

public section

/-! # The index warp's pair loads are 8-byte aligned

-- domain: consistent

A pair load of the index warp reads at the word the machine's counters name (`ldAddr`): the lane's
first pair (`ixAddr0`, `ixAddr1`), or the next pair, 256 bytes (the main loop) or 4 words (the extra
loop) above. The word is 8-byte aligned: the arrays' bases are, the rows are of whole blocks of 64
words, and the lane's pair is 8 bytes in. The wrap of a sum modulo `2 ^ 64` (or `2 ^ 32`) keeps
the alignment. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Index
open PTX PTX.Proof
open PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Word

noncomputable section

variable {P : Params} {L : Launch} {m : Mem0} {g : Nat}

/-- The word of a register as the address a global access names. -/
theorem addr_toNat (x : BitVec 64) : (truncBits 64 x + BitVec.ofInt 64 0).toNat = x.toNat := by
  simp [truncBits, x.isLt]

/-- The extra loop is reached only for a positive `extra_topk`. -/
theorem extra_pos (hp : Pre P L m) {c : IxCtl} (h0 : c.l0 = lenWA P L (g / L.block))
    (h1 : c.l1 = lenWB P L (g / L.block)) (hlt : nMain c.l0 < roundsOf c.l0 c.l1) :
    0 < P.extra_topk := by
  obtain ⟨hwa, hwb, hr, hle, hle2⟩ := len_words hp (g / L.block)
  rw [rowOf_cta] at hwa hwb hr hle hle2
  have hM : nMain c.l0 = numOrigBlocks (P.topkLen (ctaidY L g)) := by
    rw [h0, hwa]; exact nMain_val (by have := hp.topkAdd63Lt; omega)
  have hR : roundsOf c.l0 c.l1 = totalBlocks (P.topkLen (ctaidY L g))
      (P.extraTopkLen (ctaidY L g)) := by
    rw [h0, h1, hwa, hwb]; exact rounds_val hr
  simp only [totalBlocks, numOrigBlocks, origPadded, ceilToMultiple, topkBlock] at hR hM
  omega

/-- **A pair load's address is 8-byte aligned.** -/
theorem ldAddr_m8 (hp : Pre P L m) {d : D} {i : Nat} (hct : Ctr P L g d.site d.c i)
    (hl : isLd d.site = true) (h0 : d.c.l0 = lenWA P L (g / L.block))
    (h1 : d.c.l1 = lenWB P L (g / L.block)) :
    (truncBits 64 (ldAddr P L g d) + BitVec.ofInt 64 0).toNat % 8 = 0 := by
  have hl2 := Nat.mod_lt (tidOf L g) (show 0 < 32 by norm_num)
  have hk := hp.topkDiv64
  have hib := hp.indicesBase
  have h2 : 2 ∣ P.topk := by omega
  have ha : ∀ X Y : Nat, (P.indicesBase + 4 * (X * P.topk + Y * (P.s_q * P.topk)) +
      8 * (tidOf L g % 32)) % 8 = 0 := fun X Y => by
    have e1 : 2 ∣ X * P.topk := h2.mul_left X
    have e2 : 2 ∣ Y * (P.s_q * P.topk) := (h2.mul_left P.s_q).mul_left Y
    omega
  rw [addr_toNat]
  obtain ⟨site, el, ac, c⟩ := d
  dsimp only [ldAddr] at hct hl h0 h1 ⊢
  have key : ∀ s : IxSite, isLd s = true → s = .pre ∨ s = .pf ∨ s = .xpre ∨ s = .xpf := by
    intro s h; cases s <;> simp [isLd] at h ⊢
  rcases key site hl with rfl | rfl | rfl | rfl
  · dsimp only [ldAddr]
    rw [ixAddr0_val hp g]
    simp only [W, BitVec.toNat_ofNat]
    have := ha (ctaidX L g) (ctaidY L g)
    omega
  · obtain ⟨⟨-, -, -, -, hap⟩, -⟩ := hct
    dsimp only [ldAddr]
    rw [hap, ixApB_val hp g, ixAddr0_val hp g]
    simp only [W, BitVec.toNat_add, BitVec.toNat_ofNat]
    have := ha (ctaidX L g) (ctaidY L g)
    omega
  · obtain ⟨hlt, -, -⟩ := hct
    have hx := extra_pos hp h0 h1 hlt
    have hk2 := hp.extraDiv64
    have hib2 : P.extraIndicesBase % 8 = 0 := by
      rcases hp.extraIdxInput with h | ⟨h, -⟩
      · omega
      · exact h
    have h3 : 2 ∣ P.extra_topk := by omega
    dsimp only [ldAddr]
    rw [ixAddr1_val hp g hx]
    simp only [W, BitVec.toNat_ofNat]
    have e1 : 2 ∣ ctaidX L g * P.extra_topk := h3.mul_left _
    have e2 : 2 ∣ ctaidY L g * (P.s_q * P.extra_topk) := (h3.mul_left P.s_q).mul_left _
    omega
  · obtain ⟨⟨hlt, -, -, -, -, hxa⟩, -⟩ := hct
    have hx := extra_pos hp h0 h1 hlt
    have hk2 := hp.extraDiv64
    have hib2 : P.extraIndicesBase % 8 = 0 := by
      rcases hp.extraIdxInput with h | ⟨h, -⟩
      · omega
      · exact h
    have h3 : 2 ∣ P.extra_topk := by omega
    dsimp only [ldAddr]
    rw [hxa, ixXad_val hp g hx (Nat.mod_lt _ (by norm_num))]
    simp only [W, BitVec.toNat_ofNat, ixXa0_val hp g, BitVec.toNat_ofNat]
    have e1 : 2 ∣ ctaidX L g * P.extra_topk := h3.mul_left _
    have e2 : 2 ∣ ctaidY L g * (P.s_q * P.extra_topk) := (h3.mul_left P.s_q).mul_left _
    omega

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Index

end

section

-- domain: consistent
public section

/-! # The index warp's pair words: the invariant

The words the machine keeps for the loops' pairs (`m0 m1`, `n0 n1`, `e0 e1`, `f0 f1`, the position
word `wpos`) are, at a loop site of block `i` (`Ctr`), the index words of the lane's row at the
block's positions `64 i + 2 lane + el`: the current pair `m` (`MRow`), the next pair `n` once the
next pair's load ran (`NRow`: only when the block is not the loop's last), and the extra loop's
(`ERow`, `FRow`). A pair load's first word is kept in the accumulator (`D.w0`). `IxV d i` is the
site-by-site statement; `ixv_*` are the machine's loop transitions on it. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Index
open PTX PTX.Proof
open PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Word

noncomputable section

variable {P : Params} {L : Launch} {g : Nat}

/-- The lane's word `2 lane` of a pair of the row. -/
abbrev lane2 (L : Launch) (g : Nat) : Nat := 2 * (tidOf L g % 32)

/-- The main loop's current pair and position word at block `i`. -/
@[expose]
def MRow (P : Params) (L : Launch) (g : Nat) (c : IxCtl) (i : Nat) : Prop :=
  c.m0 = ixWdM P L g (64 * i + lane2 L g) ∧ c.m1 = ixWdM P L g (64 * i + lane2 L g + 1) ∧
    c.wpos = W (lane2 L g + 1 + 64 * i)

/-- The main loop's next pair at block `i`, when the block is not the last. -/
@[expose]
def NRow (P : Params) (L : Launch) (g : Nat) (c : IxCtl) (i : Nat) : Prop :=
  i + 1 < nMin c.l0 c.l1 → c.n0 = ixWdM P L g (64 * (i + 1) + lane2 L g) ∧
    c.n1 = ixWdM P L g (64 * (i + 1) + lane2 L g + 1)

/-- The extra loop's current pair at its block `b`. -/
@[expose]
def ERow (P : Params) (L : Launch) (g : Nat) (c : IxCtl) (b : Nat) : Prop :=
  c.e0 = ixWdX P L g (64 * b + lane2 L g) ∧ c.e1 = ixWdX P L g (64 * b + lane2 L g + 1)

/-- The extra loop's next pair at block `i`, when the block is not the last. -/
@[expose]
def FRow (P : Params) (L : Launch) (g : Nat) (c : IxCtl) (i : Nat) : Prop :=
  i + 1 < roundsOf c.l0 c.l1 →
    c.f0 = ixWdX P L g (64 * (i + 1 - nMain c.l0) + lane2 L g) ∧
      c.f1 = ixWdX P L g (64 * (i + 1 - nMain c.l0) + lane2 L g + 1)

/-- **The pair words at a state in block `i`.** -/
@[expose]
def IxV (P : Params) (L : Launch) (g : Nat) (d : D) (i : Nat) : Prop :=
  match d.site with
  | .pre => d.el = 1 → d.w0 = ixWdM P L g (lane2 L g)
  | .pf => MRow P L g d.c i ∧ (d.el = 1 → d.w0 = ixWdM P L g (64 * (i + 1) + lane2 L g))
  | .wA | .sA1 | .sA2 | .stA | .bA | .arrA => MRow P L g d.c i ∧ NRow P L g d.c i
  | .xpre => d.el = 1 → d.w0 = ixWdX P L g (lane2 L g)
  | .xpf => ERow P L g d.c (i - nMain d.c.l0) ∧
      (d.el = 1 → d.w0 = ixWdX P L g (64 * (i + 1 - nMain d.c.l0) + lane2 L g))
  | .wB | .sB1 | .sB2 | .stB | .bB | .arrB => ERow P L g d.c (i - nMain d.c.l0) ∧ FRow P L g d.c i
  | _ => True

/-- **The word a pair load of the state returns**, for block `i`. -/
@[expose]
def ixLdWord (P : Params) (L : Launch) (g : Nat) (d : D) (i : Nat) : BitVec 64 :=
  match d.site with
  | .pre => ixWdM P L g (lane2 L g + d.el)
  | .pf => ixWdM P L g (64 * (i + 1) + lane2 L g + d.el)
  | .xpre => ixWdX P L g (lane2 L g + d.el)
  | _ => ixWdX P L g (64 * (i + 1 - nMain d.c.l0) + lane2 L g + d.el)

/-- The sites before the loops' blocks, after the loops and the exit: no word to keep. -/
@[expose]
def Vac : IxSite → Prop
  | .lenA | .lenB | .pre | .xpre | .bar | .exit => True
  | _ => False

/-- A state at the first element of a site without words satisfies the invariant. -/
theorem ixv_vac {p : IxSite × IxCtl} {i : Nat} (h : Vac p.1) : IxV P L g (ofC p) i := by
  obtain ⟨s, c⟩ := p
  cases s <;> simp only [Vac] at h <;> simp [IxV, ofC]

theorem vac_ixMainDone (c : IxCtl) : Vac (ixMainDone c).1 := by
  unfold ixMainDone; dsimp only; split <;> simp [Vac]

theorem vac_ixNoMain (c : IxCtl) : Vac (ixNoMain c).1 := by
  unfold ixNoMain; exact vac_ixMainDone _

theorem vac_ixLens (c : IxCtl) : Vac (ixLens c).1 := by
  unfold ixLens; dsimp only; split
  · exact vac_ixNoMain _
  · simp [Vac]

theorem vac_ixAfterA (P : Params) (c : IxCtl) : Vac (ixAfterA P c).1 := by
  unfold ixAfterA; split
  · exact vac_ixLens _
  · simp [Vac]

theorem vac_ixFirst (P : Params) (L : Launch) (g : Nat) : Vac (ixFirst P L g).1 := by
  unfold ixFirst; dsimp only; split
  · simp [Vac]
  · split
    · exact vac_ixAfterA _ _
    · simp [Vac]

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Index

end

section

public section

/-! # The strict parameter prefix of the index warp

`ixq_entry`: `Index/../Lib/IndexEntry.lean`'s `ixw_entry` as a strict segment under `QT ixQt`:
from pc 2332 with the entry registers to the first event. The `ld.param` pieces write control
registers (tags untouched: `ix_ldpQ`), except the page size `%r497` of pc 2349, whose nonzero tag
(`Pre.pagePos`) the invariant asks for from pc 2350 (`ix_ldpQnz`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Index
open PTX PTX.Proof
open PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Word
open PTX.V5.Cert (VTag EnvTyped)

set_option maxRecDepth 100000

variable {P : Params} {L : Launch} {m : Mem0} {g : Nat}

/-- A scalar `ld.param` whose register is no tagged register of the invariant. -/
theorem ix_ldpQ (hp : Pre P L m) (hP : Plain L g) {pc d off x n b : Nat} {ty : DType}
    {F G : List (Nat × Value)}
    (hc : kernel.code[pc]? = some (ldpIns ty off d))
    (hty : (ty = .int .b 32 ∧ n = 4) ∨ (ty = .int .b 64 ∧ n = 8)) (hal : off % n = 0)
    (hoff : off + n ≤ 304) (hf : (off, x, n) ∈ p0fields P L)
    (h2991 : (Regs.param0Base, .ptr 64 false (.param (param "0")) 0) ∈ F) (hd : d ∉ F.map Prod.fst)
    (hB : checkLinearFrame ((kernel.code.drop pc).take 1) ((ixQt (pc + 1)).map Prod.fst) = true)
    (hq : checkTagSubset (ixQt (pc + 1)) (ixQt pc) = true) (hr : pc + 1 ≤ 2600) (hl : 2332 ≤ pc)
    (rest : TagPath kernel Assumptions.all L g (QT ixQt) (pc + 1)
      ((d, .bits (8 * n) (BitVec.ofNat 64 (leNat x 0 n))) :: F) b G) :
    TagPath kernel Assumptions.all L g (QT ixQt) pc F b G :=
  TagPath.comp (typedFrameSegment rulesFrame (seg_ldp hp hc hty hal hoff hf h2991
    fun _ hq he => hd (by rw [← he]; exact List.mem_map_of_mem hq)) (by omega)
    (by obtain ⟨h, -⟩ := List.getElem?_eq_some_iff.mp hc; omega) (by omega)
    (restrictPlainSegs hP.segs hl hr) hB hq) rest

/-- A positive 32-bit parameter loads as a nonzero word. -/
theorem pw_nz {x : Nat} (h0 : 0 < x) (h1 : x < 2 ^ 32) : (pw x).toNat % 2 ^ 32 ≠ 0 := by
  have h : leNat x 0 4 = x := by
    rw [leNat_eq]; norm_num; omega
  simp only [pw, h, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega : x < 2 ^ 64), Nat.mod_eq_of_lt h1]
  omega

/-- The invariant at pc 2350 without the page size's nonzero tag. -/
@[expose]
noncomputable def ixQtP (pc : Nat) : TagEnv := if pc = 2350 then (ixQt 2350).dropLast else ixQt pc

theorem ixQt_2350 : ixQt 2350 = (ixQt 2350).dropLast ++ [(497, .nonzero 32)] := by
  decide +kernel

theorem lookup_append_single {l : TagEnv} {a : Nat × VTag} {r : Nat} {tg : VTag}
    (h : (l ++ [a]).lookup r = some tg) : l.lookup r = some tg ∨ (a.1 = r ∧ a.2 = tg) := by
  induction l with
  | nil =>
    obtain ⟨a1, a2⟩ := a
    simp only [List.nil_append, List.lookup] at h
    cases hc : (r == a1) <;> simp [hc] at h
    exact Or.inr ⟨(beq_iff_eq.mp hc).symm, h⟩
  | cons q l ih =>
    simp only [List.cons_append, List.lookup] at h ⊢
    split at h
    · exact Or.inl h
    · exact ih h

/-- **The page size's load** (pc 2349): the register's nonzero tag from `Pre.pagePos`. -/
theorem ix_ldp497 (hp : Pre P L m) (hP : Plain L g) {b : Nat} {F G : List (Nat × Value)}
    (h2991 : (Regs.param0Base, .ptr 64 false (.param (param "0")) 0) ∈ F)
        (hd : 497 ∉ F.map Prod.fst)
    (rest : TagPath kernel Assumptions.all L g (QT ixQt) 2350
      ((497, .bits 32 (pw P.page)) :: F) b G) :
    TagPath kernel Assumptions.all L g (QT ixQt) 2349 F b G := by
  refine TagPath.comp ?_ rest
  have hz : (pw P.page).toNat % 2 ^ 32 ≠ 0 :=
    pw_nz hp.pagePos (by have := hp.pageFits; have := hp.blockStrideRange; omega)
  have base : TagPath kernel Assumptions.all L g (QT ixQtP) 2349 F 2350
      ((497, .bits 32 (pw P.page)) :: F) :=
    typedFrameSegment (qt := ixQtP) rulesFrame (seg_ldp (d := 497) (off := 36) (x := P.page)
      (n := 4) (ty := .int .b 32) hp (mla_code% 2349) (by decide) (by decide) (by decide)
      (by simp [p0fields]) h2991 fun _ hq he => hd (by rw [← he]; exact List.mem_map_of_mem hq))
      (by omega) (by decide) (by omega) (restrictPlainSegs hP.segs (by omega) (by omega))
      (by decide +kernel) (by decide +kernel)
  refine mapTags base (fun t ht hq => ?_) (fun t ht hq => ?_)
  · simpa [QT, ixQtP, ht.1] using hq
  · have hQ : EnvTyped (ixQtP 2350) t := by simpa [QT, ht.1] using hq
    have hQ' : EnvTyped ((ixQt 2350).dropLast) t := by simpa [ixQtP] using hQ
    have hn := typedNonzeroFact (t := t) (r := 497) (w := 32)
      (x := BitVec.ofNat 64 (leNat P.page 0 4))
      (List.mem_cons_self ..) hz (atHolds ht)
    simp only [QT, ht.1]
    intro r tg hr
    rw [ixQt_2350] at hr
    rcases lookup_append_single hr with h | ⟨h1, h2⟩
    · exact hQ' r tg h
    · subst h1; subst h2; exact hn 497 _ (by simp [List.lookup])

/-- A two-word `ld.param` whose registers are no tagged registers of the invariant. -/
theorem ix_ldp2Q (hp : Pre P L m) (hP : Plain L g) {pc d1 d2 off x y b : Nat}
    {F G : List (Nat × Value)}
    (hc : kernel.code[pc]? = some (ldp2Ins off d1 d2)) (hal : off % 8 = 0)
    (hoff : off + 8 ≤ 304) (hx : (off, x, 4) ∈ p0fields P L) (hy : (off + 4, y, 4) ∈ p0fields P L)
    (h2991 : (Regs.param0Base, .ptr 64 false (.param (param "0")) 0) ∈ F)
    (hd : d1 ∉ F.map Prod.fst ∧ d2 ∉ F.map Prod.fst ∧ d1 ≠ d2)
    (hB : checkLinearFrame ((kernel.code.drop pc).take 1) ((ixQt (pc + 1)).map Prod.fst) = true)
    (hq : checkTagSubset (ixQt (pc + 1)) (ixQt pc) = true) (hr : pc + 1 ≤ 2600) (hl : 2332 ≤ pc)
    (rest : TagPath kernel Assumptions.all L g (QT ixQt) (pc + 1)
      ((d2, .bits 32 (BitVec.ofNat 64 (leNat y 0 4))) ::
        (d1, .bits 32 (BitVec.ofNat 64 (leNat x 0 4))) :: F) b G) :
    TagPath kernel Assumptions.all L g (QT ixQt) pc F b G :=
  TagPath.comp (typedFrameSegment rulesFrame (seg_ldp2 hp hc hal hoff hx hy h2991 hd) (by omega)
    (by obtain ⟨h, -⟩ := List.getElem?_eq_some_iff.mp hc; omega) (by omega)
    (restrictPlainSegs hP.segs hl hr) hB hq) rest

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Index

end

section

public section

/-! # The value of a coordinate pair's store

At a coordinate pair's store (sites `stA`, `stB`) the strict state's registers hold the coordinate
words of the pair (`%r142`, `%r146` and their extra twins, `ixPairs`), so the store writes the
bytes of the word of its element: `ixStW`, the coordinate of the machine's current pair word
(`m0`, `m1`; `e0`, `e1`) for the validity of its position. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Index
open PTX PTX.Proof
open PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Word

noncomputable section
set_option maxRecDepth 100000

variable {P : Params} {L : Launch} {m : Mem0} {g : Nat}

set_option hygiene false in
/-- Open the obligation of the state `d` at the site `hs` names. -/
macro "ixv_open" : tactic => `(tactic| (
  obtain ⟨s, el, ac, c⟩ := d
  dsimp only at hs; subst hs
  intro t ins e o hat hi hc hq hf
  obtain ⟨hpc, hsub, -, -, hF⟩ := hat
  dsimp only [sites, IxSite.pc] at hpc hsub hc hF hf hi ⊢
  obtain rfl := Option.some.inj (hc.symm.trans (by
    first
    | exact Shard5.code_store_49
    | exact Shard5.code_store_50
    | exact Shard5.code_mbarArrive_7
    | cert_code))))

/-- **The word a coordinate store writes**, from the machine's words. -/
@[expose]
def ixStW (P : Params) (d : D) : BitVec 64 :=
  match d.site with
  | .stA =>
    if d.el = 0 then ixCoord d.c.m0 (pw P.page) (ixDiv528 (pw P.blockStride))
      (ixOk d.c.m0 (addi d.c.wpos (-1)) d.c.l0)
    else ixCoord d.c.m1 (pw P.page) (ixDiv528 (pw P.blockStride)) (ixOk d.c.m1 d.c.wpos d.c.l0)
  | _ =>
    if d.el = 0 then ixCoord d.c.e0 (pw P.extraPage) (ixDiv528 (pw P.extraBlockStride))
      (ixOk d.c.e0 (addi d.c.xa (-64)) d.c.l1)
    else ixCoord d.c.e1 (pw P.extraPage) (ixDiv528 (pw P.extraBlockStride))
      (ixOk d.c.e1 (addi d.c.xa (-63)) d.c.l1)

/-- **A coordinate pair's store writes the bytes of its element's word.** -/
theorem noUbq_pairVal (hp : Pre P L m) (d : D) {s : IxSite} (hs : d.site = s)
    (hn : s = .stA ∨ s = .stB) :
    ∀ (t : TState) (ins : Instr) (e : Event) (o : Option TState), (sites P L g).AtD d t →
      (sites P L g).inv d → kernel.code[(sites P L g).pc d]? = some ins → QT ixQt t →
      Fires ((sites P L g).pc d) (eventTmpl Assumptions.all L g t ins.op) e o →
      ∃ a, e.kind = .wr a (Value.bits 32 (ixStW P d)).toBytes := by
  rcases hn with rfl | rfl <;> ixv_open
  · have h0 : t.regs 600 = some (.bits 32 (ixCoord c.m0 (pw P.page)
      (ixDiv528 (pw P.blockStride)) (ixOk c.m0 (addi c.wpos (-1)) c.l0))) := rgq 600
    have h1 : t.regs 604 = some (.bits 32 (ixCoord c.m1 (pw P.page)
      (ixDiv528 (pw P.blockStride)) (ixOk c.m1 c.wpos c.l0))) := rgq 604
    change Fires _ (storeTmpl L g t .shared 32 612 221728 [.reg 600, .reg 604]) e o at hf
    have hs2 : t.sub < 2 := by rw [hsub]; simpa [IxSite.elems] using hi
    obtain ⟨a, ha⟩ := stPair_eq (rgq 612) h0 h1 hs2 (pair_m8 (g := g) hp c)
    rw [ha] at hf
    simp only [Fires] at hf
    refine ⟨a, ?_⟩
    rw [congrArg Event.kind hf.1, hsub]
    simp only [ixStW]
  · have h0 : t.regs 638 = some (.bits 32 (ixCoord c.e0 (pw P.extraPage)
      (ixDiv528 (pw P.extraBlockStride)) (ixOk c.e0 (addi c.xa (-64)) c.l1))) := rgq 638
    have h1 : t.regs 643 = some (.bits 32 (ixCoord c.e1 (pw P.extraPage)
      (ixDiv528 (pw P.extraBlockStride)) (ixOk c.e1 (addi c.xa (-63)) c.l1))) := rgq 643
    change Fires _ (storeTmpl L g t .shared 32 651 221728 [.reg 638, .reg 643]) e o at hf
    have hs2 : t.sub < 2 := by rw [hsub]; simpa [IxSite.elems] using hi
    obtain ⟨a, ha⟩ := stPair_eq (rgq 651) h0 h1 hs2 (pair_m8 (g := g) hp c)
    rw [ha] at hf
    simp only [Fires] at hf
    refine ⟨a, ?_⟩
    rw [congrArg Event.kind hf.1, hsub]
    simp only [ixStW]


/-- **The word a validity byte's store takes its low byte of**, from the machine's words: the
lane's validity bits `or`ed with the two received words (`%r508`, `%r511`). -/
@[expose]
def ixByteW (L : Launch) (g : Nat) (d : D) : BitVec 64 :=
  match d.site with
  | .bA => or32 (or32 (rvw d.c.rv1) (ixQuadW L g (okM0 d.c) (okM1 d.c))) (rvw d.c.rv2)
  | _ => or32 (or32 (rvw d.c.rv1) (ixQuadW L g (okE0 d.c) (okE1 d.c))) (rvw d.c.rv2)

/-- **A validity byte's store writes the low byte of its word.** -/
theorem noUbq_byteVal (d : D) {s : IxSite} (hs : d.site = s)
    (hn : s = .bA ∨ s = .bB) :
    ∀ (t : TState) (ins : Instr) (e : Event) (o : Option TState), (sites P L g).AtD d t →
      (sites P L g).inv d → kernel.code[(sites P L g).pc d]? = some ins → QT ixQt t →
      Fires ((sites P L g).pc d) (eventTmpl Assumptions.all L g t ins.op) e o →
      ∃ a, e.kind = .wr a (Value.bits 8 (truncBits 8 (ixByteW L g d))).toBytes := by
  rcases hn with rfl | rfl <;> ixv_open
  · have h1 : t.regs 508 = some (.bits 32 (or32 (or32 (rvw c.rv1)
      (ixQuadW L g (okM0 c) (okM1 c))) (rvw c.rv2))) := rgq 508
    change Fires _ (storeTmpl L g t .shared 8 613 221696 [.reg 508]) e o at hf
    have hs0 : t.sub = 0 := by rw [hsub]; simpa [IxSite.elems] using hi
    obtain ⟨a, ha⟩ := stByte_eq (rgq 613) h1 hs0
    rw [ha] at hf
    simp only [Fires] at hf
    exact ⟨a, by rw [congrArg Event.kind hf.1]; rfl⟩
  · have h1 : t.regs 511 = some (.bits 32 (or32 (or32 (rvw c.rv1)
      (ixQuadW L g (okE0 c) (okE1 c))) (rvw c.rv2))) := rgq 511
    change Fires _ (storeTmpl L g t .shared 8 652 221696 [.reg 511]) e o at hf
    have hs0 : t.sub = 0 := by rw [hsub]; simpa [IxSite.elems] using hi
    obtain ⟨a, ha⟩ := stByte_eq (rgq 652) h1 hs0
    rw [ha] at hf
    simp only [Fires] at hf
    exact ⟨a, by rw [congrArg Event.kind hf.1]; rfl⟩

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Index

end

section

public section

/-! # The index warp's reference invariant is kept by every step

`ref_step`: from a state with `Ref`, an event of the state's shape that the machine follows
leads to a state with `Ref` for the bumped counts (an undefined-behaviour event bumps the class
`ub`, after which `Ref` asks nothing). `ref_init`: the first state with no counts. The loads,
shuffles, stores and the barrier count nothing on the ring (`body_quiet`); a successful poll
counts one on the slot's `coordFree` (`body_poll`); an arrival counts one on the slot's
`coordReady` and the block's end starts block `i + 1` with the next slot and parity
(`body_arrive`). The loops' counters of the next state (`Ctr`) come from `RefLoop.lean`. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Index
open PTX PTX.Proof
open PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Word

noncomputable section

variable {P : Params} {L : Launch} {m : Mem0} {g : Nat}

theorem loc_inj {f f' : MbarFam} (h : MbarRow.loc L g f = MbarRow.loc L g f') : f = f' := by
  simp only [MbarRow.loc, mbarLoc, Loc.mk.injEq, Nat.add_left_cancel_iff, true_and] at h
  exact MbarFam.off_inj h

/-- A class the event's kind is not in keeps its count. -/
theorem bump_eq {e : Event} {c : Cnt} (h : kindOf e ≠ some c) (n : Cnt → Nat) :
    V5.SiteMachine.bump cls n e c = n c := by
  simp [V5.SiteMachine.bump, cls, h]

/-- The class the event's kind is in, at a pc of the role, counts one more. -/
theorem bump_self {e : Event} {c : Cnt} (hin : inRole e = true) (h : kindOf e = some c)
    (n : Cnt → Nat) : V5.SiteMachine.bump cls n e c = n c + 1 := by
  simp [V5.SiteMachine.bump, cls, h, hin]

/-- Every site but the exit is at a pc of the role. -/
theorem site_inRole (s : IxSite) (h : s ≠ .exit) : 2332 ≤ s.pc ∧ s.pc ≤ 2586 := by
  cases s <;> first | exact absurd rfl h | decide

/-- After undefined behaviour the invariant asks nothing. -/
theorem ref_ub {d' : D} {n : Cnt → Nat} {e : Event} {f : Fault} (hin : inRole e = true)
    (hk : e.kind = .ub f) : Ref P L g d' (V5.SiteMachine.bump cls n e) := by
  intro h
  have := bump_self (c := .ub) hin (by simp [kindOf, hk]) n
  omega

/-- An event in no class of the ring: the body at the same block. -/
theorem body_quiet {d' : D} {n : Cnt → Nat} {e : Event} {i : Nat}
    (hq : ∀ l, kindOf e ≠ some (.acq l) ∧ kindOf e ≠ some (.arrive l))
    (hpre : preSite d'.site = true → i = 0) (hsl : d'.c.slot = MbarRow.slot4 i)
    (hpa : d'.c.par = decide (i / 4 % 2 = 1)) (hc : RingCounts L g n i (incW d'.site))
    (hct : Ctr P L g d'.site d'.c i) (hst : StEq L g d' (V5.SiteMachine.bump cls n e) i) :
    Body P L g d' (V5.SiteMachine.bump cls n e) := by
  refine ⟨i, hpre, hsl, hpa, fun s => ?_, hct, hst⟩
  rw [bump_eq (hq _).1, bump_eq (hq _).2]
  exact hc s

/-- A successful poll of the block's `coordFree`. -/
theorem body_poll {d' : D} {n : Cnt → Nat} {e : Event} {i : Nat} (hin : inRole e = true)
    (hk : kindOf e = some (.acq (MbarRow.loc L g (.coordFree (MbarRow.slot4 i)))))
    (hpre : preSite d'.site = false) (hsl : d'.c.slot = MbarRow.slot4 i)
    (hpa : d'.c.par = decide (i / 4 % 2 = 1)) (hw : incW d'.site = 1)
    (hc : RingCounts L g n i 0) (hct : Ctr P L g d'.site d'.c i)
    (hst : StEq L g d' (V5.SiteMachine.bump cls n e) i) :
    Body P L g d' (V5.SiteMachine.bump cls n e) := by
  refine ⟨i, by simp [hpre], hsl, hpa, fun s => ?_, hct, hst⟩
  obtain ⟨h1, h2⟩ := hc s
  rw [hw, ring_succ]
  refine ⟨?_, by rw [bump_eq (by rw [hk]; simp), h2]⟩
  by_cases hs : MbarRow.slot4 i = s
  · subst hs
    rw [bump_self hin hk, h1]; simp
  · have hne : kindOf e ≠ some (.acq (MbarRow.loc L g (.coordFree s))) := by
      rw [hk]; intro h
      simp only [Option.some.injEq, Cnt.acq.injEq] at h
      exact hs (MbarFam.coordFree.inj (loc_inj h))
    rw [bump_eq hne, h1]
    simp [hs]

/-- The block's arrival on its `coordReady`, and the next block. -/
theorem body_arrive {d' : D} {n : Cnt → Nat} {e : Event} {i : Nat} (hin : inRole e = true)
    (hk : kindOf e = some (.arrive (MbarRow.loc L g (.coordReady (MbarRow.slot4 i)))))
    (hpre : preSite d'.site = false) (hsl : d'.c.slot = MbarRow.slot4 (i + 1))
    (hpa : d'.c.par = decide ((i + 1) / 4 % 2 = 1)) (hw : incW d'.site = 0)
    (hc : RingCounts L g n i 1) (hct : Ctr P L g d'.site d'.c (i + 1))
    (hst : StEq L g d' (V5.SiteMachine.bump cls n e) (i + 1)) :
    Body P L g d' (V5.SiteMachine.bump cls n e) := by
  refine ⟨i + 1, by simp [hpre], hsl, hpa, fun s => ?_, hct, hst⟩
  obtain ⟨h1, h2⟩ := hc s
  rw [hw, Nat.add_zero, ring_succ]
  refine ⟨by rw [bump_eq (by rw [hk]; simp), h1, ring_succ], ?_⟩
  by_cases hs : MbarRow.slot4 i = s
  · subst hs
    rw [bump_self hin hk, h2]; simp
  · have hne : kindOf e ≠ some (.arrive (MbarRow.loc L g (.coordReady s))) := by
      rw [hk]; intro h
      simp only [Option.some.injEq, Cnt.arrive.injEq] at h
      exact hs (MbarFam.coordReady.inj (loc_inj h))
    rw [bump_eq hne, h2]
    simp [hs]

/-- **The first state has the invariant** with no counts. -/
theorem ref_init (hp : Pre P L m) : Ref P L g (ofC (ixFirst P L g)) (fun _ => 0) := by
  intro _
  obtain ⟨h1, h2, h3⟩ := zero_first P L g
  change incW (ixFirst P L g).1 = 0 at h3
  refine ⟨0, fun _ => rfl, h1, h2, fun s => ?_, ctr_first hp g, ?_⟩
  · simp only [h3, Nat.add_zero, ringUses_zero s.isLt, and_self]
  · refine ⟨?_, IxSite.elems_pos _, ?_⟩
    · show 0 = _ + stDone L g (ixFirst P L g).1 0
      rw [stDone_incW h3]; rfl
    · intro hb
      rcases hb with hb | hb <;> (change (ixFirst P L g).1 = _ at hb; rw [hb] at h3
                                  exact absurd h3 (by decide))

/-! ### The machine's transitions -/

theorem ncNext_some {f : BitVec 64 → D} {bs : List (Option Byte)} {d' : D}
    (h : ncWordNext f bs = some (some d')) : ∃ x, d' = f x := by
  unfold ncWordNext at h
  split at h
  · exact ⟨_, (Option.some.inj (Option.some.inj h)).symm⟩
  · cases h
  · cases h

/-- An element of an index pair: the same site and words, or the state after the pair. -/
theorem ldNext_cases (d : D) (y : BitVec 64) (n : BitVec 64 → BitVec 64 → D) :
    (ldNext d y n).site = d.site ∧ (ldNext d y n).c = d.c ∨ ∃ y0 y1, ldNext d y n = n y0 y1 := by
  unfold ldNext; split
  · exact .inl ⟨rfl, rfl⟩
  · exact .inr ⟨_, _, rfl⟩

theorem stNext_cases (d n : D) :
    (stNext d n).site = d.site ∧ (stNext d n).c = d.c ∨ stNext d n = n := by
  unfold stNext; split
  · exact .inl ⟨rfl, rfl⟩
  · exact .inr rfl

theorem afterSt_cases (b a : IxSite) : afterSt L g b a = b ∨ afterSt L g b a = a := by
  unfold afterSt; split
  · exact .inr rfl
  · exact .inl rfl

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Index

end

section

public section

/-! # The index warp keeps its length words

Away from the two length loads every step of the control machine keeps the length words `l0`,
`l1` and leads to a site that is not a length load (`words_step`): the loops' transitions change
only the counters, the ring and the extra loop's words (`KeepW`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Index
open PTX PTX.Proof
open PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Word

noncomputable section

variable {P : Params} {L : Launch} {g : Nat}

/-- A transition result keeps the length words of `c` and is not at a length load. -/
@[expose]
def KeepW (c : IxCtl) (p : IxSite × IxCtl) : Prop :=
  p.2.l0 = c.l0 ∧ p.2.l1 = c.l1 ∧ p.1 ≠ .lenA ∧ p.1 ≠ .lenB

theorem kw_mainTop (c : IxCtl) : KeepW c (mainTop c) := by
  unfold mainTop; dsimp only; split <;> exact ⟨rfl, rfl, by simp, by simp⟩

theorem kw_mainDone (c : IxCtl) : KeepW c (ixMainDone c) := by
  unfold ixMainDone; split <;> exact ⟨rfl, rfl, by simp, by simp⟩

theorem kw_afterPre (c : IxCtl) : KeepW c (afterPre P L g c) := by
  unfold afterPre; split
  · unfold ixNoMain; exact kw_mainDone _
  · unfold mainEntry; exact kw_mainTop _

theorem kw_mainEnd (c : IxCtl) : KeepW c (mainEnd c) := by
  unfold mainEnd; dsimp only; split
  · exact kw_mainTop _
  · exact kw_mainDone _

theorem kw_xTop (c : IxCtl) : KeepW c (xTop c) := by
  unfold xTop; dsimp only; split <;> exact ⟨rfl, rfl, by simp, by simp⟩

theorem kw_afterXpre (c : IxCtl) : KeepW c (afterXpre L g c) := by
  unfold afterXpre; split
  · exact ⟨rfl, rfl, by simp, by simp⟩
  · exact kw_xTop _

theorem kw_xEnd (c : IxCtl) : KeepW c (xEnd c) := by
  unfold xEnd; dsimp only; split
  · exact kw_xTop _
  · exact ⟨rfl, rfl, by simp, by simp⟩

/-- After the lengths: the words are kept and the site is not a length load. -/
theorem kw_lens (c : IxCtl) : KeepW c (ixLens c) := by
  unfold ixLens; dsimp only; split
  · unfold ixNoMain; exact kw_mainDone _
  · exact ⟨rfl, rfl, by simp, by simp⟩

/-- **A step away from the length loads keeps the length words.** -/
theorem words_step {P : Params} {L : Launch} {g : Nat} {d d' : D} {e : Event}
    (h : succ P L g d e = some (some d')) (hA : d.site ≠ .lenA) (hB : d.site ≠ .lenB) :
    d'.c.l0 = d.c.l0 ∧ d'.c.l1 = d.c.l1 ∧ d'.site ≠ .lenA ∧ d'.site ≠ .lenB := by
  obtain ⟨site, el, ac, c⟩ := d
  have same : KeepW c (site, c) := ⟨rfl, rfl, hA, hB⟩
  have ofp {p : IxSite × IxCtl} (hp : KeepW c p) : KeepW c ((ofC p).site, (ofC p).c) := hp
  have ld {y : BitVec 64} {p : BitVec 64 → BitVec 64 → IxSite × IxCtl}
      (hp : ∀ y0 y1, KeepW c (p y0 y1)) :
      KeepW c ((ldNext ⟨site, el, ac, c⟩ y fun y0 y1 => ofC (p y0 y1)).site,
        (ldNext ⟨site, el, ac, c⟩ y fun y0 y1 => ofC (p y0 y1)).c) := by
    rcases ldNext_cases ⟨site, el, ac, c⟩ y (fun y0 y1 => ofC (p y0 y1)) with
      ⟨h1, h2⟩ | ⟨y0, y1, h'⟩
    · rw [h1, h2]; exact same
    · rw [h']; exact hp y0 y1
  suffices hk : KeepW c (d'.site, d'.c) by exact hk
  cases site with
  | lenA => exact absurd rfl hA
  | lenB => exact absurd rfl hB
  | pre | pf | xpre | xpf =>
    simp only [succ] at h
    obtain ⟨y, rfl⟩ := ncPair_some h
    first
      | exact ld (fun y0 y1 => kw_afterPre { c with m0 := y0, m1 := y1 })
      | exact ld (p := fun y0 y1 => (.wA, { c with n0 := y0, n1 := y1 }))
          (fun _ _ => ⟨rfl, rfl, by simp, by simp⟩)
      | exact ld (fun y0 y1 => kw_afterXpre { c with e0 := y0, e1 := y1 })
      | exact ld (p := fun y0 y1 => (.wB, { c with f0 := y0, f1 := y1 }))
          (fun _ _ => ⟨rfl, rfl, by simp, by simp⟩)
  | wA | wB =>
    simp only [succ, poll] at h
    split at h
    · simp only [Option.some.injEq] at h
      subst h
      split
      · exact ⟨rfl, rfl, by simp, by simp⟩
      · exact same
    · cases h
  | stA | stB =>
    simp only [succ, Option.some.injEq] at h
    subst h
    rcases stNext_cases ⟨_, el, ac, c⟩ (ofC (afterSt L g _ _, c)) with ⟨h1, h2⟩ | h'
    · rw [h1, h2]; exact same
    · rw [h']
      refine ⟨rfl, rfl, ?_, ?_⟩ <;>
        rcases afterSt_cases (L := L) (g := g) (IxSite.bA) .arrA with h'' | h'' <;>
        first
          | (rcases afterSt_cases (L := L) (g := g) (IxSite.bB) .arrB with h3 | h3 <;>
              simp [h'', h3])
  | arrA =>
    simp only [succ, Option.some.injEq] at h
    subst h
    exact ofp (kw_mainEnd c)
  | arrB =>
    simp only [succ, Option.some.injEq] at h
    subst h
    exact ofp (kw_xEnd c)
  | exit => cases h
  | sA1 | sA2 | sB1 | sB2 =>
    simp only [succ] at h
    obtain ⟨r, rfl⟩ := shflNext_some h
    exact ⟨rfl, rfl, by simp, by simp⟩
  | _ =>
    simp only [succ, Option.some.injEq] at h
    subst h
    exact ⟨rfl, rfl, by simp, by simp⟩

/-- **A step leads to an element of the next site.** -/
theorem el_step {P : Params} {L : Launch} {g : Nat} {d d' : D} {e : Event}
    (h : succ P L g d e = some (some d')) (hel : d.el < d.site.elems) : d'.el < d'.site.elems := by
  obtain ⟨site, el, ac, c⟩ := d
  have h0 {p : IxSite × IxCtl} : (ofC p).el < (ofC p).site.elems := IxSite.elems_pos _
  have ld {y : BitVec 64} {n : BitVec 64 → BitVec 64 → D} (hn : ∀ y0 y1, (n y0 y1).el <
      (n y0 y1).site.elems) (h2 : site.elems = 2) :
      (ldNext ⟨site, el, ac, c⟩ y n).el < (ldNext ⟨site, el, ac, c⟩ y n).site.elems := by
    unfold ldNext; split
    · rename_i hh; simp only at hh; show el + 1 < site.elems; omega
    · exact hn _ _
  have st {n : D} (hn : n.el < n.site.elems) (h2 : site.elems = 2) :
      (stNext ⟨site, el, ac, c⟩ n).el < (stNext ⟨site, el, ac, c⟩ n).site.elems := by
    unfold stNext; split
    · rename_i hh; simp only at hh; show el + 1 < site.elems; omega
    · exact hn
  simp only at hel
  cases site with
  | lenA | lenB =>
    simp only [succ, lenNext] at h
    split at h
    · obtain ⟨x, rfl⟩ := ncNext_some h; exact h0
    · cases h
  | pre | pf | xpre | xpf =>
    simp only [succ] at h
    obtain ⟨y, rfl⟩ := ncPair_some h
    exact ld (fun _ _ => h0) rfl
  | wA | wB =>
    simp only [succ, poll] at h
    split at h
    · simp only [Option.some.injEq] at h; subst h
      split <;> exact hel
    · cases h
  | stA | stB =>
    simp only [succ, Option.some.injEq] at h; subst h; exact st h0 rfl
  | arrA | arrB => simp only [succ, Option.some.injEq] at h; subst h; exact h0
  | exit => cases h
  | sA1 | sA2 | sB1 | sB2 =>
    simp only [succ] at h
    obtain ⟨r, rfl⟩ := shflNext_some h
    simp only [IxSite.elems] at hel ⊢; omega
  | _ =>
    simp only [succ, Option.some.injEq] at h; subst h
    simp only [IxSite.elems] at hel ⊢; omega

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Index

end

section

-- domain: consistent
public section

/-! # The pair words are kept by every step

`ixv_step`: from an index state with the loops' counters in block `i` (`Ctr`) and the pair words
of the block (`IxV`), a step of the machine on an event leads to a state with counters in some block
`i'` and the pair words of it, when the pair load's payload (if the state is a pair load) is the
word of its position (`ixLdWord`). -/

/-! # The pair words across the loops' transitions

`ixv_mainTop`, `ixv_mainEnd`, `ixv_xTop`, `ixv_xEnd`: the machine's loop transitions (`mainTop`,
`mainEnd`, `xTop`, `xEnd`) keep the invariant `IxV` of the next block (`Index/ValInv.lean`). A
block's end moves the next pair `n` (`f`) to the current one and the position word on by 64; the
head loads the next pair only below the loop's count, where the pair's words are those of the
block. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Index
open PTX PTX.Proof
open PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Word

noncomputable section

variable {P : Params} {L : Launch} {g : Nat}

theorem ixv_ofC_pf {c : IxCtl} {i : Nat} (h : MRow P L g c i) : IxV P L g (ofC (.pf, c)) i :=
  ⟨h, fun h => absurd h (by simp)⟩

theorem ixv_ofC_wA {c : IxCtl} {i : Nat} (h : MRow P L g c i) (hn : NRow P L g c i) :
    IxV P L g (ofC (.wA, c)) i := ⟨h, hn⟩

theorem ixv_ofC_xpf {c : IxCtl} {i : Nat} (h : ERow P L g c (i - nMain c.l0)) :
    IxV P L g (ofC (.xpf, c)) i := ⟨h, fun h => absurd h (by simp)⟩

theorem ixv_ofC_wB {c : IxCtl} {i : Nat} (h : ERow P L g c (i - nMain c.l0))
    (hf : FRow P L g c i) : IxV P L g (ofC (.wB, c)) i := ⟨h, hf⟩

/-- **The main loop's head** keeps the words of block `i`; its branch to `wA` is the loop's last
block. -/
theorem ixv_mainTop {c : IxCtl} {i : Nat} (hi : i < nMin c.l0 c.l1) (hc : c.cnt = W i)
    (hM : MRow P L g c i) : IxV P L g (ofC (mainTop c)) i := by
  have hm := (nMain_bnd c.l0).2.1
  have hmin : nMin c.l0 c.l1 ≤ nMain c.l0 := Nat.min_le_left _ _
  have hw : addi c.cnt 1 = W (i + 1) := by rw [hc]; exact addi1_W (by omega)
  unfold mainTop; dsimp only
  split
  · rename_i h
    have hge : scmp .ge .s (W (i + 1)) (ixNmin c.l0 c.l1) = decide (nMin c.l0 c.l1 ≤ i + 1) := by
      obtain ⟨-, hm2, -⟩ := nMain_bnd c.l0
      have := rounds_lt c.l0 c.l1
      rw [(nmin_pos (by simp only [nMin] at hi; omega)).2]
      exact scmp_ge_W (by omega) (by omega)
    rw [hw, hge] at h
    simp only [decide_eq_true_eq] at h
    exact ixv_ofC_wA hM (fun h' => absurd h' (by simp only; omega))
  · exact ixv_ofC_pf hM

/-- The main loop's back-edge test at the end of block `i`: another block follows. -/
theorem neg_test {c : IxCtl} {i : Nat} (h : MainW P L g c i) :
    scmpi .ne .b (addi c.neg 1) 0 = decide (i + 1 ≠ nMin c.l0 c.l1) := by
  obtain ⟨hi, hc, hn, hx, ha⟩ := h
  obtain ⟨-, hm2, -⟩ := nMain_bnd c.l0
  have hn1 : addi c.neg 1 = W ((2 ^ 32 - nMin c.l0 c.l1 + (i + 1)) % 2 ^ 32) := by
    rw [hn, addi_Wm (by omega) (by omega)]
    congr 1
    simp only [Int.toNat_one]
    omega
  rw [hn1, scmpi_ne_b_W (by omega) (by omega) (by omega)]
  simp only [Int.toNat_zero, decide_eq_decide]
  simp only [nMin] at hi ⊢
  omega

/-- The position word advances by 64 within the block bound. -/
theorem wpos_next {c : IxCtl} {i : Nat} (hi : i < nMin c.l0 c.l1)
    (hw : c.wpos = W (lane2 L g + 1 + 64 * i)) :
    addi c.wpos 64 = W (lane2 L g + 1 + 64 * (i + 1)) := by
  have hl : tidOf L g % 32 < 32 := Nat.mod_lt _ (by norm_num)
  have hm := (nMain_bnd c.l0).2.1
  have hmin : nMin c.l0 c.l1 ≤ nMain c.l0 := Nat.min_le_left _ _
  rw [hw, addi_int (by norm_num) (by norm_num) (by simp only [Int.reduceToNat, lane2]; omega)]
  simp only [Int.reduceToNat]
  congr 1

/-- **The end of main block `i`** keeps the words of block `i + 1`. -/
theorem ixv_mainEnd {c : IxCtl} {i : Nat} (h : MainW P L g c i) (hM : MRow P L g c i)
    (hN : NRow P L g c i) : IxV P L g (ofC (mainEnd c)) (i + 1) := by
  have ht := neg_test h
  obtain ⟨hi, hc, hn, hx, ha⟩ := h
  unfold mainEnd; dsimp only
  rw [ht]
  split
  · rename_i h'
    simp only [decide_eq_true_eq] at h'
    have hlt : i + 1 < nMin c.l0 c.l1 := by omega
    obtain ⟨hn0, hn1⟩ := hN hlt
    exact ixv_mainTop hlt hc ⟨hn0, hn1, wpos_next hi hM.2.2⟩
  · exact ixv_vac (vac_ixMainDone _)

/-- **The extra loop's head** keeps the words of block `i`; its branch to `wB` is the last block. -/
theorem ixv_xTop {c : IxCtl} {i : Nat} (hMR : nMain c.l0 < roundsOf c.l0 c.l1)
    (h2 : i < roundsOf c.l0 c.l1) (hxb : c.xb = W i)
    (hE : ERow P L g c (i - nMain c.l0)) : IxV P L g (ofC (xTop c)) i := by
  have hr2 := (nblk_pos (tot_of_pos (Nat.lt_of_le_of_lt (Nat.zero_le _) hMR))).2.1
  have hw : addi c.xb 1 = W (i + 1) := by rw [hxb]; exact addi1_W (by omega)
  unfold xTop; dsimp only
  split
  · rename_i h
    have hge : scmp .ge .s (W (i + 1)) (ixNblk c.l0 c.l1) =
        decide (roundsOf c.l0 c.l1 ≤ i + 1) := by
      rw [(nmin_pos (by omega)).1]
      exact scmp_ge_W (by omega) (by omega)
    rw [hw, hge] at h
    simp only [decide_eq_true_eq] at h
    exact ixv_ofC_wB hE (fun h' => absurd h' (by simp only; omega))
  · exact ixv_ofC_xpf hE

/-- The extra loop's back-edge test at the end of block `i`. -/
theorem xneg_test {c : IxCtl} {i : Nat} (h : XW L g c i) :
    scmpi .ne .b (addi c.xn 1) 0 = decide (i + 1 ≠ roundsOf c.l0 c.l1) := by
  obtain ⟨hMR, h1, h2, hxb, hxn, hxa⟩ := h
  have hr2 := (nblk_pos (tot_of_pos (Nat.lt_of_le_of_lt (Nat.zero_le _) hMR))).2.1
  have hn1 : addi c.xn 1 = W ((2 ^ 32 - roundsOf c.l0 c.l1 + (i + 1)) % 2 ^ 32) := by
    rw [hxn, addi_Wm (by omega) (by omega)]
    congr 1
    simp only [Int.toNat_one]
    omega
  rw [hn1, scmpi_ne_b_W (by omega) (by omega) (by omega)]
  simp only [Int.toNat_zero, decide_eq_decide]
  omega

/-- **The end of extra block `i`** keeps the words of block `i + 1`. -/
theorem ixv_xEnd {c : IxCtl} {i : Nat} (h : XW L g c i) (hF : FRow P L g c i) :
    IxV P L g (ofC (xEnd c)) (i + 1) := by
  have ht := xneg_test h
  obtain ⟨hMR, h1, h2, hxb, hxn, hxa⟩ := h
  unfold xEnd; dsimp only
  rw [ht]
  split
  · rename_i h'
    simp only [decide_eq_true_eq] at h'
    have hlt : i + 1 < roundsOf c.l0 c.l1 := by omega
    obtain ⟨hf0, hf1⟩ := hF hlt
    exact ixv_xTop hMR hlt hxb ⟨hf0, hf1⟩
  · exact ixv_vac (by simp [Vac])

/-- The lane's first position word. -/
theorem ixPos0_W {m : Mem0} (hp : Pre P L m) (g : Nat) : ixPos0 L g = W (lane2 L g + 1) := by
  have hl := Nat.mod_lt (tidOf L g) (show 0 < 32 by norm_num)
  rw [ixPos0, ixA_lane2 hp]
  have := addi1_W (a := tidOf L g % 32 * 2) (by omega)
  rw [this]
  simp only [lane2]
  congr 1
  omega

/-- **After the main cache's first pair**: the main loop's block `0` (or no block). -/
theorem ixv_afterPre {m : Mem0} (hp : Pre P L m) {c : IxCtl}
    (hm0 : c.m0 = ixWdM P L g (lane2 L g)) (hm1 : c.m1 = ixWdM P L g (lane2 L g + 1)) :
    IxV P L g (ofC (afterPre P L g c)) 0 := by
  unfold afterPre
  split
  · exact ixv_vac (vac_ixNoMain _)
  · rename_i h
    have hR : 0 < roundsOf c.l0 c.l1 := by
      cases ht : scmpi .lt .s (totL c.l0 c.l1) 64
      · exact (nblk_pos ht).1
      · exact absurd (nblk_zero ht).2.1 h
    have h1 : 1 ≤ nMin c.l0 c.l1 := by
      have := (nMain_bnd c.l0).1
      simp only [nMin]; omega
    unfold mainEntry
    refine ixv_mainTop (by simp only; omega) rfl ⟨?_, ?_, ?_⟩
    · simpa using hm0
    · simpa using hm1
    · simp only [Nat.mul_zero, Nat.add_zero]
      exact ixPos0_W hp g

/-- **After the extra cache's first pair**: the extra loop's block `M` (or the barrier). -/
theorem ixv_afterXpre {c : IxCtl} (h : Ctr P L g .xpre c i)
    (he0 : c.e0 = ixWdX P L g (lane2 L g)) (he1 : c.e1 = ixWdX P L g (lane2 L g + 1)) :
    IxV P L g (ofC (afterXpre L g c)) i := by
  obtain ⟨hMR, rfl, hx⟩ := h
  have hR : 0 < roundsOf c.l0 c.l1 := by omega
  obtain ⟨-, hr2, -⟩ := nblk_pos (tot_of_pos hR)
  obtain ⟨-, hm2, -⟩ := nMain_bnd c.l0
  have ht : scmp .ge .s c.xb (ixNblk c.l0 c.l1) = false := by
    rw [hx, (nmin_pos hR).1, scmp_ge_W (by omega) (by omega)]
    simp only [decide_eq_false_iff_not, not_le]
    exact hMR
  unfold afterXpre
  rw [ht]
  simp only [Bool.false_eq_true, ↓reduceIte]
  refine ixv_xTop hMR hMR hx ⟨?_, ?_⟩
  · simpa using he0
  · simpa using he1

/-- The main loop's block is named by its counter. -/
theorem mainW_inj {c : IxCtl} {i i' : Nat} (h : MainW P L g c i) (h' : MainW P L g c i') :
    i = i' := by
  obtain ⟨hi, hc, -⟩ := h
  obtain ⟨hi', hc', -⟩ := h'
  have hm := (nMain_bnd c.l0).2.1
  have h1 : i < nMain c.l0 := lt_of_lt_of_le hi (Nat.min_le_left _ _)
  have h2 : i' < nMain c.l0 := lt_of_lt_of_le hi' (Nat.min_le_left _ _)
  have := congrArg BitVec.toNat (hc.symm.trans hc')
  simp only [toNat_W (show i + 1 < 2 ^ 64 by omega), toNat_W (show i' + 1 < 2 ^ 64 by omega)]
    at this
  omega

/-- The extra loop's block is named by its counter. -/
theorem xw_inj {c : IxCtl} {i i' : Nat} (h : XW L g c i) (h' : XW L g c i') : i = i' := by
  obtain ⟨-, -, hl, hb, -⟩ := h
  obtain ⟨-, -, hl', hb', -⟩ := h'
  have hr := rounds_lt c.l0 c.l1
  have := congrArg BitVec.toNat (hb.symm.trans hb')
  simp only [toNat_W (show i + 1 < 2 ^ 64 by omega), toNat_W (show i' + 1 < 2 ^ 64 by omega)]
    at this
  omega

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Index

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Index
open PTX PTX.Proof
open PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Word

noncomputable section

variable {P : Params} {L : Launch} {g : Nat}

/-- A pair load's step: the event's bytes rebuild to the 32-bit word, the successor is `ldNext`. -/
theorem ncPair_some' {e : Event} {d d' : D} {n : BitVec 64 → BitVec 64 → D}
    (h : ncPair e d n = some (some d')) :
    ∃ y ac bs, e.kind = .nc ac bs ∧ rebuild 3 bs = .ok (.bits 32 y) ∧ d' = ldNext d y n := by
  unfold ncPair at h
  split at h
  · rename_i ac bs hk
    split at h
    · rename_i y hy
      exact ⟨y, ac, bs, hk, hy, (Option.some.inj (Option.some.inj h)).symm⟩
    · cases h
    · cases h
  · cases h

theorem poll_cases {e : Event} {d a : D} {s : IxSite} (h : poll e d s = some (some a)) :
    a = d ∨ a = { d with site := s } := by
  unfold poll at h
  split at h
  · rename_i ok
    simp only [Option.some.injEq] at h
    subst h
    split <;> simp_all
  · cases h

theorem lenNext_some {e : Event} {f : BitVec 64 → D} {a : D}
    (h : lenNext e f = some (some a)) : ∃ x, a = f x := by
  unfold lenNext at h
  split at h
  · exact ncNext_some h
  · cases h

/-- **The pair words are kept by every step** the machine follows. -/
theorem ixv_step {m : Mem0} (hp : Pre P L m) {d a : D} {f : Event} {i : Nat}
    (hel : d.el < d.site.elems) (hct : Ctr P L g d.site d.c i) (hV : IxV P L g d i)
    (hpay : ∀ ac bs, f.kind = .nc ac bs → isLd d.site = true →
      rebuild 3 bs = .ok (.bits 32 (ixLdWord P L g d i)))
    (hs : succ P L g d f = some (some a)) :
    ∃ i', Ctr P L g a.site a.c i' ∧ IxV P L g a i' := by
  obtain ⟨site, el, ac, c⟩ := d
  dsimp only at hel hct hV hpay
  cases site with
  | exit => simp [succ] at hs
  | lenA | lenB =>
    simp only [succ] at hs
    obtain ⟨x, rfl⟩ := lenNext_some hs
    first
      | exact ⟨0, ctr_afterA P _, ixv_vac (vac_ixAfterA P _)⟩
      | exact ⟨0, ctr_lens _, ixv_vac (vac_ixLens _)⟩
  | pre | pf | xpre | xpf =>
    simp only [succ] at hs
    obtain ⟨y, ac', bs, hk, hr, rfl⟩ := ncPair_some' hs
    have hy := hpay ac' bs hk rfl
    rw [hr] at hy
    obtain rfl : y = ixLdWord P L g ⟨_, el, ac, c⟩ i := by
      have := Except.ok.inj hy
      exact (Value.bits.inj this).2
    have hel2 : el < 2 := by simpa [IxSite.elems] using hel
    unfold ldNext
    dsimp only
    split
    · obtain rfl : el = 0 := by omega
      refine ⟨i, hct, ?_⟩
      first
        | exact fun _ => rfl
        | exact ⟨hV.1, fun _ => rfl⟩
    · obtain rfl : el = 1 := by omega
      first
        | exact ⟨0, ctr_afterPre hct, ixv_afterPre hp (hV rfl) rfl⟩
        | exact ⟨i, hct.1, hV.1, fun _ => ⟨hV.2 rfl, rfl⟩⟩
        | exact ⟨i, ctr_afterXpre hct, ixv_afterXpre hct (hV rfl) rfl⟩
  | wA | wB =>
    simp only [succ] at hs
    rcases poll_cases hs with rfl | rfl <;> exact ⟨i, hct, hV⟩
  | sA1 | sA2 | sB1 | sB2 =>
    simp only [succ] at hs
    obtain ⟨r, rfl⟩ := shflNext_some hs
    exact ⟨i, hct, hV⟩
  | bA | bB | bar =>
    simp only [succ, Option.some.injEq] at hs
    subst hs
    exact ⟨i, hct, hV⟩
  | stA | stB =>
    simp only [succ, Option.some.injEq] at hs
    subst hs
    unfold stNext
    dsimp only
    split
    · exact ⟨i, hct, hV⟩
    · first
        | rcases afterSt_cases (L := L) (g := g) .bA .arrA with h | h <;> rw [h] <;>
            exact ⟨i, hct, hV⟩
        | rcases afterSt_cases (L := L) (g := g) .bB .arrB with h | h <;> rw [h] <;>
            exact ⟨i, hct, hV⟩
  | arrA =>
    simp only [succ, Option.some.injEq] at hs
    subst hs
    exact ⟨i + 1, ctr_mainEnd hct, ixv_mainEnd hct hV.1 hV.2⟩
  | arrB =>
    simp only [succ, Option.some.injEq] at hs
    subst hs
    exact ⟨i + 1, ctr_xEnd hct, ixv_xEnd hct hV.2⟩

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Index

end

section

public section

/-! # The index warp's reference invariant: the step

`ref_step`, by the site: the set-up's loads keep the zero ring (`body_zero`), the loops' loads,
shuffles, stores and the barrier keep the block (`body_same`, `body_keeps`), the polls and the
arrivals count on the ring (`body_poll`, `body_arrive`, `RefNext.lean`); the loops' counters of
each transition are `RefLoop.lean`'s. -/

/-! # The index warp's stores per block: the steps

`StEq` (`StCount.lean`) is kept by every step of the machine: an event that is no shared write
keeps the count and the state's stores (`stEq_const`, `stEq_ofC`); a coordinate pair's element
counts one store and advances the element (`stEq_pair`); the pair's last element leads to the
validity byte (lanes `0 mod 4`) or the arrival (`stEq_afterPair`); the validity byte leads to the
arrival (`stEq_byte`); the arrival starts the next block with no store made (`stEq_arrive`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Index
open PTX PTX.Proof
open PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Word

noncomputable section

variable {P : Params} {L : Launch} {m : Mem0} {g : Nat}

/-- The element of a coordinate pair's store is below its two. -/
theorem elems_pair {s : IxSite} (h : s = .stA ∨ s = .stB) : s.elems = 2 := by
  rcases h with rfl | rfl <;> rfl

/-- An event that stores nothing, a state with the same stores and a legal element. -/
theorem stEq_const {d d' : D} {n : Cnt → Nat} {e : Event} {i : Nat}
    (hk : kindOf e ≠ some .st) (h : StEq L g d n i)
    (hd : stDone L g d'.site d'.el = stDone L g d.site d.el) (he : d'.el < d'.site.elems)
    (hb : (d'.site = .bA ∨ d'.site = .bB) → ixSkipB L g = false) :
    StEq L g d' (V5.SiteMachine.bump cls n e) i := by
  obtain ⟨h1, -, -⟩ := h
  exact ⟨by rw [bump_eq hk, h1, hd], he, hb⟩

/-- A state at a site's first element before any store of its block, after an event that
stores nothing. -/
theorem stEq_ofC {p : IxSite × IxCtl} {d : D} {n : Cnt → Nat} {e : Event} {i : Nat}
    (hk : kindOf e ≠ some .st) (h : StEq L g d n i) (hd : stDone L g d.site d.el = 0)
    (hz : incW p.1 = 0) : StEq L g (ofC p) (V5.SiteMachine.bump cls n e) i := by
  refine stEq_const hk h ?_ (IxSite.elems_pos _) ?_
  · show stDone L g p.1 0 = _
    rw [hd, stDone_incW hz]
  · intro hb
    rcases hb with hb | hb <;> (change p.1 = _ at hb; rw [hb] at hz; exact absurd hz (by decide))

/-- A shared write of a coordinate pair's store: the next element, or the validity byte (lanes
`0 mod 4`) or the arrival. -/
theorem stEq_pair {site : IxSite} {el : Nat} {ac : List Value} {c : IxCtl} {d' : D}
    {n : Cnt → Nat} {e : Event} {i : Nat} {b a : IxSite} (hin : inRole e = true)
    (hk : kindOf e = some .st) (h : StEq L g ⟨site, el, ac, c⟩ n i)
    (hba : site = .stA ∧ b = .bA ∧ a = .arrA ∨ site = .stB ∧ b = .bB ∧ a = .arrB)
    (hs : stNext ⟨site, el, ac, c⟩ (ofC (afterSt L g b a, c)) = d') :
    StEq L g d' (V5.SiteMachine.bump cls n e) i := by
  obtain ⟨h1, h2, -⟩ := h
  have hsite : site = .stA ∨ site = .stB := by
    rcases hba with ⟨h, -⟩ | ⟨h, -⟩ <;> simp [h]
  have he := elems_pair hsite
  simp only [he] at h2
  have hd : ∀ x, stDone L g site x = x := by intro x; rcases hsite with rfl | rfl <;> rfl
  rw [hd] at h1
  unfold stNext at hs
  dsimp only at hs
  split at hs
  · subst hs
    refine ⟨by rw [bump_self hin hk, h1]; dsimp only; rw [hd]; omega, by simp [he]; omega, ?_⟩
    rintro (h | h) <;> (rcases hsite with rfl | rfl <;> simp at h)
  · subst hs
    have hel : el = 1 := by omega
    subst hel
    unfold afterSt
    split
    · rename_i hk2
      have hs0 : sgB L g = 0 := by simp [sgB, hk2]
      rcases hba with ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩ <;>
        refine ⟨by rw [bump_self hin hk, h1]; simp [stDone, hs0], by simp [IxSite.elems],
          by simp⟩
    · rename_i hk2
      rcases hba with ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩ <;>
        refine ⟨by rw [bump_self hin hk, h1]; simp [stDone], by simp [IxSite.elems],
          by simpa using hk2⟩

/-- A quiet event between two sites of one element, with no store made. -/
theorem stEq_site {d : D} {s : IxSite} {n : Cnt → Nat} {e : Event} {i : Nat}
    (hk : kindOf e ≠ some .st) (h : StEq L g d n i) (h1 : d.site.elems = 1) (h2 : 0 < s.elems)
    (hd : stDone L g d.site 0 = 0) (hz : stDone L g s 0 = 0) (hb : s ≠ .bA ∧ s ≠ .bB) :
    StEq L g { d with site := s } (V5.SiteMachine.bump cls n e) i := by
  have hel : d.el = 0 := by have := h.2.1; omega
  refine stEq_const hk h ?_ ?_ ?_
  · show stDone L g s d.el = _
    rw [hel, hd, hz]
  · show d.el < s.elems
    rw [hel]; exact h2
  · intro h; simp only at h; rcases h with h | h <;> simp [h] at hb

/-- The validity byte's store leads to the arrival, on a lane that stores the byte. -/
theorem stEq_byte {site : IxSite} {el : Nat} {ac : List Value} {c : IxCtl} {n : Cnt → Nat}
    {e : Event} {i : Nat} {a : IxSite} (hin : inRole e = true) (hk : kindOf e = some .st)
    (h : StEq L g ⟨site, el, ac, c⟩ n i) (hsite : site = .bA ∧ a = .arrA ∨ site = .bB ∧ a = .arrB) :
    StEq L g { (⟨site, el, ac, c⟩ : D) with site := a } (V5.SiteMachine.bump cls n e) i := by
  obtain ⟨h1, h2, h3⟩ := h
  have hb : ixSkipB L g = false := h3 (by rcases hsite with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> simp)
  have hs : sgB L g = 1 := by simp [sgB, hb]
  obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := hsite
  all_goals
    refine ⟨?_, ?_, by simp⟩
    · rw [bump_self hin hk, h1]; simp [stDone, hs]
    · simp only [IxSite.elems] at h2 ⊢; exact h2

/-- The arrival starts the next block, with no store made. -/
theorem stEq_arrive {site : IxSite} {el : Nat} {ac : List Value} {c : IxCtl} {n : Cnt → Nat}
    {e : Event} {i : Nat} {p : IxSite × IxCtl} (hk : kindOf e ≠ some .st)
    (h : StEq L g ⟨site, el, ac, c⟩ n i) (hsite : site = .arrA ∨ site = .arrB)
    (hz : incW p.1 = 0) : StEq L g (ofC p) (V5.SiteMachine.bump cls n e) (i + 1) := by
  obtain ⟨h1, -, -⟩ := h
  have hd : stDone L g site el = 2 + sgB L g := by rcases hsite with rfl | rfl <;> rfl
  refine ⟨?_, IxSite.elems_pos _, ?_⟩
  · rw [bump_eq hk, h1, hd]; show _ = _ + stDone L g p.1 0
    rw [stDone_incW hz]; ring
  · intro hb
    rcases hb with hb | hb <;> (change p.1 = _ at hb; rw [hb] at hz; exact absurd hz (by decide))

/-- A load of an index pair: its next element. -/
theorem stEq_load {site : IxSite} {el : Nat} {ac : List Value} {c : IxCtl} {d' : D}
    {n : Cnt → Nat} {e : Event} {i : Nat} (hk : kindOf e ≠ some .st)
    (h : StEq L g ⟨site, el, ac, c⟩ n i) (hl : isLd site = true) (hs : d'.site = site)
    (he : d'.el = el + 1) (hlt : el + 1 < 2) : StEq L g d' (V5.SiteMachine.bump cls n e) i := by
  refine stEq_const hk h ?_ ?_ ?_
  · rw [hs]; cases site <;> simp [isLd] at hl <;> rfl
  · rw [hs, he]; cases site <;> simp [isLd] at hl <;> exact hlt
  · intro hb; rw [hs] at hb; cases site <;> simp [isLd] at hl hb

/-- An element of an index pair: the next element of the same site, or the state `nx`. -/
theorem pair_cases' {d d' : D} {nx : BitVec 64 → BitVec 64 → D} {e : Event}
    (hs : ncPair e d nx = some (some d')) :
    (d'.site = d.site ∧ d'.c = d.c ∧ d'.el = d.el + 1 ∧ d.el + 1 < 2) ∨
      ∃ y0 y1, d' = nx y0 y1 := by
  obtain ⟨y, rfl⟩ := ncPair_some hs
  unfold ldNext; split
  · exact .inl ⟨rfl, rfl, rfl, by assumption⟩
  · exact .inr ⟨_, _, rfl⟩

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Index

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Index
open PTX PTX.Proof
open PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Word

noncomputable section

variable {P : Params} {L : Launch} {m : Mem0} {g : Nat}

/-- A set-up result, after a quiet event in block 0. -/
theorem body_zero {p : IxSite × IxCtl} {n : Cnt → Nat} {e : Event} (hz : Zero p)
    (hq : ∀ l, kindOf e ≠ some (.acq l) ∧ kindOf e ≠ some (.arrive l))
    (hc : RingCounts L g n 0 0) (hct : Ctr P L g p.1 p.2 0)
    (hst : StEq L g (ofC p) (V5.SiteMachine.bump cls n e) 0) :
    Body P L g (ofC p) (V5.SiteMachine.bump cls n e) := by
  obtain ⟨h1, h2, h3⟩ := hz
  refine body_quiet hq (fun _ => rfl) (by show p.2.slot = _; rw [h1]; rfl)
    (by show p.2.par = _; rw [h2]; rfl) ?_ hct hst
  show RingCounts L g n 0 (incW p.1); rw [h3]; exact hc

/-- A loop transition that keeps the ring, after a quiet event in block `i`. -/
theorem body_keeps {c : IxCtl} {p : IxSite × IxCtl} {n : Cnt → Nat} {e : Event} {i : Nat}
    (hk : Keeps c p) (hq : ∀ l, kindOf e ≠ some (.acq l) ∧ kindOf e ≠ some (.arrive l))
    (hsl : c.slot = MbarRow.slot4 i) (hpa : c.par = decide (i / 4 % 2 = 1))
    (hc : RingCounts L g n i 0) (hct : Ctr P L g p.1 p.2 i)
    (hst : StEq L g (ofC p) (V5.SiteMachine.bump cls n e) i) :
    Body P L g (ofC p) (V5.SiteMachine.bump cls n e) := by
  obtain ⟨h1, h2, h3, h4⟩ := hk
  refine body_quiet hq (by show preSite p.1 = true → _; simp [h4]) (h1.trans hsl) (h2.trans hpa)
    ?_ hct hst
  show RingCounts L g n i (incW p.1); rw [h3]; exact hc

/-- A state at the same site and words, after a quiet event. -/
theorem body_same {d d' : D} {n : Cnt → Nat} {e : Event} {i : Nat} (hs : d'.site = d.site)
    (hcc : d'.c = d.c) (hq : ∀ l, kindOf e ≠ some (.acq l) ∧ kindOf e ≠ some (.arrive l))
    (hpre : preSite d.site = true → i = 0) (hsl : d.c.slot = MbarRow.slot4 i)
    (hpa : d.c.par = decide (i / 4 % 2 = 1)) (hc : RingCounts L g n i (incW d.site))
    (hct : Ctr P L g d.site d.c i) (hst : StEq L g d' (V5.SiteMachine.bump cls n e) i) :
    Body P L g d' (V5.SiteMachine.bump cls n e) := by
  refine body_quiet hq (by rw [hs]; exact hpre) (by rw [hcc]; exact hsl) (by rw [hcc]; exact hpa)
    (by rw [hs]; exact hc) (by rw [hs, hcc]; exact hct) hst

/-- A load of an index pair: its next element, or the state `nx`. -/
theorem pair_cases {d d' : D} {nx : BitVec 64 → BitVec 64 → D} {e : Event}
    (hs : ncPair e d nx = some (some d')) :
    d'.site = d.site ∧ d'.c = d.c ∨ ∃ y0 y1, d' = nx y0 y1 := by
  obtain ⟨y, rfl⟩ := ncPair_some hs
  exact ldNext_cases _ _ _

/-- **The invariant is kept by every step** the machine follows. -/
theorem ref_step (hp : Pre P L m) {d d' : D} {n : Cnt → Nat} {e : Event} (hR : Ref P L g d n)
    (hev : Ev P L g d e) (hs : succ P L g d e = some (some d')) :
    Ref P L g d' (V5.SiteMachine.bump cls n e) := by
  obtain ⟨site, el, ac, c⟩ := d
  obtain ⟨hpc, hk⟩ := hev
  have hx : site ≠ .exit := by rintro rfl; simp [succ] at hs
  have hin : inRole e = true := by
    have := site_inRole site hx
    simp only [inRole, hpc, decide_eq_true_eq]; exact this
  by_cases hu : ∃ f, e.kind = .ub f
  · obtain ⟨f, hf⟩ := hu; exact ref_ub hin hf
  have hnu : kindOf e ≠ some .ub := by
    unfold kindOf; split <;> simp_all
  intro hu0
  rw [bump_eq hnu] at hu0
  obtain ⟨i, hpre, hsl, hpa, hc, hct, hst⟩ := hR hu0
  dsimp only at hpre hsl hpa hc hct
  obtain ⟨pc, kd⟩ := e
  dsimp only at hk hu hs hin
  cases site with
  | exit => exact absurd rfl hx
  | lenA | lenB =>
    rcases hk with ⟨a, bs, rfl⟩ | ⟨f, rfl⟩
    · simp only [succ, lenNext] at hs
      obtain ⟨x, rfl⟩ := ncNext_some hs
      obtain rfl := hpre rfl
      have h1 : c.slot = 0 := hsl.trans rfl
      have h2 : c.par = false := hpa.trans rfl
      first
        | exact body_zero (zero_afterA P (c := { c with l0 := x }) h1 h2)
            (fun l => by simp [kindOf]) hc (ctr_afterA P _)
            (stEq_ofC (by simp [kindOf]) hst rfl
              (zero_afterA P (c := { c with l0 := x }) h1 h2).2.2)
        | exact body_zero (zero_lens (c := { c with l1 := x }) h1 h2)
            (fun l => by simp [kindOf]) hc (ctr_lens _)
            (stEq_ofC (by simp [kindOf]) hst rfl (zero_lens (c := { c with l1 := x }) h1 h2).2.2)
    · exact absurd ⟨f, rfl⟩ hu
  | pre =>
    rcases hk with ⟨a, bs, hk, -⟩ | ⟨f, hk⟩
    · dsimp only at hk; subst hk
      simp only [succ] at hs
      rcases pair_cases' hs with ⟨h1, h2, h3, h4⟩ | ⟨y0, y1, rfl⟩
      · exact body_same h1 h2 (fun l => by simp [kindOf]) hpre hsl hpa hc hct
          (stEq_load (by simp [kindOf]) hst rfl h1 h3 h4)
      · obtain rfl := hpre rfl
        exact body_zero (zero_afterPre { c with m0 := y0, m1 := y1 }) (fun l => by simp [kindOf])
          hc (ctr_afterPre (c := { c with m0 := y0, m1 := y1 }) hct)
          (stEq_ofC (by simp [kindOf]) hst rfl (zero_afterPre { c with m0 := y0, m1 := y1 }).2.2)
    · exact absurd ⟨f, hk⟩ hu
  | pf | xpf =>
    rcases hk with ⟨a, bs, hk, -⟩ | ⟨f, hk⟩
    · dsimp only at hk; subst hk
      simp only [succ] at hs
      rcases pair_cases' hs with ⟨h1, h2, h3, h4⟩ | ⟨y0, y1, rfl⟩
      · exact body_same h1 h2 (fun l => by simp [kindOf]) hpre hsl hpa hc hct
          (stEq_load (by simp [kindOf]) hst rfl h1 h3 h4)
      · exact body_quiet (fun l => by simp [kindOf]) (by simp [preSite]) hsl hpa hc hct.1
          (stEq_ofC (by simp [kindOf]) hst rfl rfl)
    · exact absurd ⟨f, hk⟩ hu
  | xpre =>
    rcases hk with ⟨a, bs, hk, -⟩ | ⟨f, hk⟩
    · dsimp only at hk; subst hk
      simp only [succ] at hs
      rcases pair_cases' hs with ⟨h1, h2, h3, h4⟩ | ⟨y0, y1, rfl⟩
      · exact body_same h1 h2 (fun l => by simp [kindOf]) hpre hsl hpa hc hct
          (stEq_load (by simp [kindOf]) hst rfl h1 h3 h4)
      · exact body_keeps (keeps_afterXpre { c with e0 := y0, e1 := y1 })
          (fun l => by simp [kindOf]) hsl hpa hc
          (ctr_afterXpre (c := { c with e0 := y0, e1 := y1 }) hct)
          (stEq_ofC (by simp [kindOf]) hst rfl
            (keeps_afterXpre { c with e0 := y0, e1 := y1 }).2.2.1)
    · exact absurd ⟨f, hk⟩ hu
  | wA | wB =>
    rcases hk with ⟨ok, rfl⟩ | ⟨f, rfl⟩
    · simp only [succ, poll, Option.some.injEq] at hs
      subst hs
      cases ok
      · exact body_quiet (fun l => by simp [kindOf]) hpre hsl hpa hc hct
          (stEq_const (by simp [kindOf]) hst rfl hst.2.1 (fun h => hst.2.2 h))
      · refine body_poll hin ?_ rfl hsl hpa rfl hc hct
          (stEq_site (by simp [kindOf]) hst rfl (by decide) rfl rfl (by simp))
        simp only [kindOf, free_loc hp, hsl]
    · exact absurd ⟨f, rfl⟩ hu
  | sA1 | sA2 | sB1 | sB2 =>
    rcases hk with ⟨a, b, c', r, ok, rfl⟩ | ⟨f, rfl⟩
    · simp only [succ] at hs
      obtain ⟨r, rfl⟩ := shflNext_some hs
      exact body_quiet (fun l => by simp [kindOf]) (by simp [preSite]) hsl hpa hc hct
        (stEq_site (by simp [kindOf]) hst rfl (by decide) rfl rfl (by simp))
    · exact absurd ⟨f, rfl⟩ hu
  | stA | stB =>
    rcases hk with ⟨a, bs, rfl, -⟩ | ⟨f, rfl⟩
    · simp only [succ, Option.some.injEq] at hs
      subst hs
      first
        | have hst' := stEq_pair (b := .bA) (a := .arrA) hin (by simp [kindOf]) hst
            (Or.inl ⟨rfl, rfl, rfl⟩) rfl
        | have hst' := stEq_pair (b := .bB) (a := .arrB) hin (by simp [kindOf]) hst
            (Or.inr ⟨rfl, rfl, rfl⟩) rfl
      rcases stNext_cases ⟨_, el, ac, c⟩ (ofC (afterSt L g _ _, c)) with ⟨h1, h2⟩ | h
      · exact body_same h1 h2 (fun l => by simp [kindOf]) hpre hsl hpa hc hct hst'
      · rw [h] at hst'
        rw [h]
        have hcs : ∀ b a : IxSite, Ctr P L g b c i → Ctr P L g a c i →
            Ctr P L g (afterSt L g b a) c i :=
          fun b a h1 h2 => by
            rcases afterSt_cases (L := L) (g := g) b a with h' | h' <;> rw [h'] <;> assumption
        have hr : ∀ b a : IxSite, incW b = 1 → incW a = 1 → preSite b = false →
            preSite a = false → incW (afterSt L g b a) = 1 ∧ preSite (afterSt L g b a) = false :=
          fun b a h1 h2 h3 h4 => by
            rcases afterSt_cases (L := L) (g := g) b a with h' | h' <;> rw [h'] <;> simp [*]
        first
          | obtain ⟨hw, hpr⟩ := hr .bA .arrA rfl rfl rfl rfl
            exact body_quiet (fun l => by simp [kindOf]) (by simp [hpr]) hsl hpa
              (by show RingCounts L g n i (incW (afterSt L g .bA .arrA)); rw [hw]; exact hc)
              (hcs .bA .arrA hct hct) hst'
          | obtain ⟨hw, hpr⟩ := hr .bB .arrB rfl rfl rfl rfl
            exact body_quiet (fun l => by simp [kindOf]) (by simp [hpr]) hsl hpa
              (by show RingCounts L g n i (incW (afterSt L g .bB .arrB)); rw [hw]; exact hc)
              (hcs .bB .arrB hct hct) hst'
    · exact absurd ⟨f, rfl⟩ hu
  | bA | bB =>
    rcases hk with ⟨a, bs, rfl, -⟩ | ⟨f, rfl⟩
    · simp only [succ, Option.some.injEq] at hs
      subst hs
      exact body_quiet (fun l => by simp [kindOf]) (by simp [preSite]) hsl hpa hc hct
        (stEq_byte hin (by simp [kindOf]) hst
          (by first | exact Or.inl ⟨rfl, rfl⟩ | exact Or.inr ⟨rfl, rfl⟩))
    · exact absurd ⟨f, rfl⟩ hu
  | arrA =>
    simp only [EvK] at hk
    subst hk
    simp only [succ, Option.some.injEq] at hs
    subst hs
    obtain ⟨h1, h2, h3, h4⟩ := keeps_mainEnd c
    refine body_arrive hin ?_ h4 ?_ ?_ h3 hc (ctr_mainEnd hct)
      (stEq_arrive (by simp [kindOf]) hst (Or.inl rfl) h3)
    · simp only [kindOf, ready_loc hp, hsl]
    · exact h1.trans (by show c.slot + 1 = _; rw [hsl, slot_succ])
    · exact h2.trans (by show ixParNext c.par c.slot = _; rw [hpa, hsl, par_succ])
  | arrB =>
    simp only [EvK] at hk
    subst hk
    simp only [succ, Option.some.injEq] at hs
    subst hs
    obtain ⟨h1, h2, h3, h4⟩ := keeps_xEnd c
    refine body_arrive hin ?_ h4 ?_ ?_ h3 hc (ctr_xEnd hct)
      (stEq_arrive (by simp [kindOf]) hst (Or.inr rfl) h3)
    · simp only [kindOf, ready_loc hp, hsl]
    · exact h1.trans (by show c.slot + 1 = _; rw [hsl, slot_succ])
    · exact h2.trans (by show ixParNext c.par c.slot = _; rw [hpa, hsl, par_succ])
  | bar =>
    simp only [EvK] at hk
    subst hk
    simp only [succ, Option.some.injEq] at hs
    subst hs
    exact body_quiet (fun l => by simp [kindOf]) (by simp [preSite]) hsl hpa hc hct
      (stEq_site (by simp [kindOf]) hst rfl (by decide) rfl rfl (by simp))

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Index

end

section

public section

/-! # The index machine's invariant

`IxInv`: the invariant of a state of the index machine that the strict chain keeps (`succ_inv`):
the extra length word is nonzero only for a positive `extra_topk` (`ExtraOk`), the extra loop's
counter is the main cache's block count before the extra loop, the element is below the site's,
and the second element of an index pair's load has the first's 32-bit word. `IxWf`: the events'
well-formedness (the loaded words and the shuffled words are 32-bit; the second length's is
positive only for a positive `extra_topk`). -/

/-! # The extra loop's page size is nonzero

`extra_nz`: the extra loop is reached (`scmp .ge .s xb (ixNblk l0 l1) = false` with `xb` the
main cache's block count) only when the extra length word is nonzero, so `extra_topk` is
positive (`Pre.extraPos`) and the page size parameter loads as a nonzero word. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Index
open PTX PTX.Proof
open PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Word

noncomputable section

private theorem trunc_lt' (x : BitVec 64) : (truncBits 32 x).toNat < 2 ^ 32 := by
  simp only [truncBits, BitVec.toNat_ofNat]; omega

/-- The padded main length, at least 64 and below `2 ^ 31`. -/
theorem ixMax_bnd (a : BitVec 64) : 64 ≤ (ixMax a).toNat ∧ (ixMax a).toNat < 2 ^ 31 := by
  simp only [ixMax, max32]
  split
  · rename_i h
    have h64 : r32 (i32 64) = W 64 := by decide
    rw [h64] at h
    have hx : (r32 (ixPad a)).toNat < 2 ^ 32 := trunc_lt' _
    simp only [PTX.compare, toSigned, toNat_W (show 64 < 2 ^ 64 by omega),
      decide_eq_true_eq] at h
    split_ifs at h <;> omega
  · decide

/-- A zero length word adds no block: the extra loop's test holds at the main cache's count. -/
theorem ge_of_len_zero {l0 l1 : BitVec 64} (h : r32 l1 = 0) :
    scmp .ge .s (ixNmain l0) (ixNblk l0 l1) = true := by
  obtain ⟨hm1, hm2⟩ := ixMax_bnd l0
  have hp : ixPad l1 = 0 := by
    have : ixPad l1 = andi (add32 (addi l1 63) (shru (shrs (addi l1 63) 31) 26)) (-64) := rfl
    have h63 : addi l1 63 = W 63 := by simp only [addi, h]; decide
    rw [this, h63]; decide
  have hMW : ixMax l0 = W (ixMax l0).toNat := eq_W _
  generalize (ixMax l0).toNat = M at hm1 hm2 hMW
  have ht : totL l0 l1 = W M := by
    rw [totL_eq]
    have : padL l1 = 0 := hp
    rw [this]
    show add32 0 (ixMax l0) = _
    rw [hMW]
    have h0 : (0 : BitVec 64) = W 0 := rfl
    rw [h0]
    w32_norm
  have hn : ixNblk l0 l1 = W (M / 64) := by
    show nblkL l0 l1 = _
    unfold nblkL
    rw [ht]
    w32_norm
  have hm : ixNmain l0 = W (M / 64) := by
    unfold ixNmain
    rw [hMW]
    w32_norm
  rw [hn, hm]
  have hq : M / 64 < 2 ^ 32 := by omega
  simp only [scmp, r32_W hq, PTX.compare, toSigned]
  simp

theorem r32_eq_zero_iff (x : BitVec 64) : r32 x = 0 ↔ x.toNat % 2 ^ 32 = 0 := by
  have h0 : (0 : BitVec 64).toNat = 0 := rfl
  constructor
  · intro h
    have := congrArg BitVec.toNat h
    simp only [r32, truncBits, BitVec.toNat_ofNat] at this
    omega
  · intro h
    apply BitVec.eq_of_toNat_eq
    simp only [r32, truncBits, BitVec.toNat_ofNat]
    omega

variable {P : Params} {L : Launch} {m : Mem0}

/-- **The extra length word of the control words**: nonzero only when `extra_topk` is positive. -/
@[expose]
def ExtraOk (P : Params) (c : IxCtl) : Prop :=
  c.l1.toNat % 2 ^ 32 ≠ 0 → 0 < P.extra_topk

theorem extraOk_ctl0 : ExtraOk P (ixCtl0 P) := by
  intro h
  by_contra h0
  have : P.extra_topk = 0 := by omega
  apply h
  simp [pw, this, leNat_eq]

/-- **The extra loop's page size is nonzero**: the loop is reached from the main cache's count
(`xb`) only when the extra length word is nonzero. -/
theorem extra_nz (hp : Pre P L m) {c : IxCtl} (hxb : c.xb = ixNmain c.l0) (hx : ExtraOk P c)
    (h : scmp .ge .s c.xb (ixNblk c.l0 c.l1) = false) :
    (pw P.extraPage).toNat % 2 ^ 32 ≠ 0 := by
  have h1 : c.l1.toNat % 2 ^ 32 ≠ 0 := fun h0 => by
    rw [hxb, ge_of_len_zero ((r32_eq_zero_iff _).mpr h0)] at h
    cases h
  obtain ⟨h2, -, -, h3⟩ := hp.extraPos (hx h1)
  exact pw_nz h2 (by have := hp.extraBlockStrideRange; omega)

/-- The words a transition keeps. -/
@[expose]
def Keep (c c' : IxCtl) : Prop := c'.l0 = c.l0 ∧ c'.l1 = c.l1 ∧ c'.xb = c.xb

theorem Keep.refl (c : IxCtl) : Keep c c := ⟨rfl, rfl, rfl⟩

theorem Keep.trans {a b c : IxCtl} (h : Keep a b) (h' : Keep b c) : Keep a c :=
  ⟨h'.1.trans h.1, h'.2.1.trans h.2.1, h'.2.2.trans h.2.2⟩

theorem keep_mainTop (c : IxCtl) : Keep c (mainTop c).2 := by
  unfold mainTop; dsimp only; split <;> exact Keep.refl _

theorem keep_mainDone (c : IxCtl) : Keep c (ixMainDone c).2 := by
  unfold ixMainDone; split <;> exact Keep.refl _

theorem keep_noMain (c : IxCtl) : Keep c (ixNoMain c).2 := by
  unfold ixNoMain; exact keep_mainDone _

theorem keep_afterPre (P : Params) (L : Launch) (g : Nat) (c : IxCtl) :
    Keep c (afterPre P L g c).2 := by
  unfold afterPre
  split
  · exact keep_noMain _
  · unfold mainEntry; exact keep_mainTop _

theorem keep_mainEnd (c : IxCtl) : Keep c (mainEnd c).2 := by
  unfold mainEnd
  dsimp only
  split
  · exact keep_mainTop _
  · exact keep_mainDone _

/-- After the lengths: the extra loop's counter is the main cache's block count. -/
theorem lens_xb (c : IxCtl) : (ixLens c).2.l0 = c.l0 ∧ (ixLens c).2.l1 = c.l1 ∧
    (ixLens c).2.xb = ixNmain c.l0 := by
  unfold ixLens
  dsimp only
  split
  · have := keep_noMain { c with xb := ixNmain c.l0, m0 := 0, m1 := 0 }
    exact ⟨this.1, this.2.1, this.2.2⟩
  · exact ⟨rfl, rfl, rfl⟩

theorem l1_xTop (c : IxCtl) : (xTop c).2.l1 = c.l1 := by
  unfold xTop; dsimp only; split <;> rfl

theorem l1_afterXpre (L : Launch) (g : Nat) (c : IxCtl) : (afterXpre L g c).2.l1 = c.l1 := by
  unfold afterXpre
  split
  · rfl
  · rw [l1_xTop]

theorem l1_xEnd (c : IxCtl) : (xEnd c).2.l1 = c.l1 := by
  unfold xEnd; dsimp only
  split
  · rw [l1_xTop]
  · rfl

end

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Index

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Index
open PTX PTX.Proof
open PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Word

noncomputable section

variable {P : Params} {L : Launch} {m : Mem0}

/-- The sites before the extra loop's entry: the extra loop's counter is the main cache's count. -/
@[expose]
def mainSite : IxSite → Bool
  | .pre | .pf | .wA | .sA1 | .sA2 | .stA | .bA | .arrA | .xpre => true
  | _ => false

/-- **The invariant of an index state.** -/
structure IxInv (P : Params) (d : D) : Prop where
  extra : ExtraOk P d.c
  xb : mainSite d.site = true → d.c.xb = ixNmain d.c.l0
  el : d.el < d.site.elems
  acc : isLd d.site = true → d.el = 1 → ∃ y0, d.ac = [.bits 32 y0]

/-- **The events' well-formedness**: a loaded word is a 32-bit word (the second length's is
positive only for a positive `extra_topk`), a shuffle receives one. -/
structure IxWf (P : Params) (e : Event) : Prop where
  nc : ∀ x bs, e.kind = .nc x bs → ∃ y, rebuild 3 bs = .ok (.bits 32 y)
  len : e.pc = 2365 → ∀ x bs y, e.kind = .nc x bs → rebuild 3 bs = .ok (.bits 32 y) →
    y.toNat % 2 ^ 32 ≠ 0 → 0 < P.extra_topk
  shfl : ∀ m av bv cv recv ok, e.kind = .shfl m av bv cv recv ok → ∃ y, recv = .bits 32 y

/-- The state at a site's first element, from control words that satisfy the invariant. -/
theorem ixInv_ofC {s : IxSite} {c : IxCtl} (h1 : ExtraOk P c)
    (h2 : mainSite s = true → c.xb = ixNmain c.l0) : IxInv P (ofC (s, c)) :=
  ⟨h1, h2, IxSite.elems_pos s, fun _ h => absurd h Nat.zero_ne_one⟩

theorem ixInv_keep {d : D} {s : IxSite} {c : IxCtl} (h : IxInv P d)
    (hk : Keep d.c c) (hs : mainSite s = true → mainSite d.site = true) :
    IxInv P (ofC (s, c)) := by
  refine ixInv_ofC (fun h0 => h.extra ?_) fun hm => ?_
  · exact (by simpa [hk.2.1] using h0)
  · rw [hk.1, hk.2.2]; exact h.xb (hs hm)

theorem ixInv_lens {c : IxCtl} (h : ExtraOk P c) : IxInv P (ofC (ixLens c)) := by
  obtain ⟨h0, h1, h2⟩ := lens_xb c
  exact ixInv_ofC (fun h' => h (by rw [← h1]; exact h')) fun _ => by rw [h0, h2]

theorem ixInv_afterA {c : IxCtl} (h : ExtraOk P c) : IxInv P (ofC (ixAfterA P c)) := by
  unfold ixAfterA
  split
  · exact ixInv_lens h
  · exact ixInv_ofC h fun hm => by cases hm

/-- A step to another site of a one-element site: the element stays `0`. -/
theorem ixInv_site {d : D} {s : IxSite} (hi : IxInv P d) (h1 : d.site.elems = 1)
    (hs : mainSite s = true → mainSite d.site = true) : IxInv P { d with site := s } := by
  have h0 : d.el = 0 := by have := hi.el; omega
  have h3 : d.el < s.elems := by rw [h0]; exact IxSite.elems_pos s
  exact ⟨hi.extra, fun hm => hi.xb (hs hm), h3, fun _ h => absurd (h0.symm.trans h) Nat.zero_ne_one⟩

/-- A shuffle's step: the next site, the control words keep the counts (only a received word
changes). -/
theorem ixInv_shfl {d : D} {s : IxSite} {c' : IxCtl} (hi : IxInv P d) (h1 : d.site.elems = 1)
    (hk : Keep d.c c') (hs : mainSite s = true → mainSite d.site = true)
    (hl : isLd s = false) : IxInv P { d with site := s, c := c' } := by
  have h := ixInv_keep hi hk hs
  have h0 : d.el = 0 := by have := hi.el; omega
  refine ⟨h.extra, h.xb, by simp only; rw [h0]; exact IxSite.elems_pos s, fun hld _ => ?_⟩
  simp only at hld
  rw [hl] at hld
  cases hld

theorem main_afterXpre (L : Launch) (g : Nat) (c : IxCtl) :
    mainSite (afterXpre L g c).1 = false := by
  unfold afterXpre xTop
  dsimp only
  split
  · rfl
  · split <;> rfl

theorem main_xEnd (c : IxCtl) : mainSite (xEnd c).1 = false := by
  unfold xEnd xTop
  dsimp only
  split
  · split <;> rfl
  · rfl

theorem main_afterSt (L : Launch) (g : Nat) : mainSite (afterSt L g .bB .arrB) = false := by
  unfold afterSt; split <;> rfl

/-- A length load, for the loaded word `y`, continues to `f y`. -/
theorem lenNext_eq {e : Event} {f : BitVec 64 → D} {d' : D}
    (hw : ∀ x bs, e.kind = .nc x bs → ∃ y, rebuild 3 bs = .ok (.bits 32 y))
    (h : lenNext e f = some (some d')) :
    ∃ x bs y, e.kind = .nc x bs ∧ rebuild 3 bs = .ok (.bits 32 y) ∧ d' = f y := by
  unfold lenNext at h
  split at h
  · rename_i x bs hk
    obtain ⟨y, hy⟩ := hw x bs hk
    unfold ncWordNext at h
    rw [hy] at h
    simp only [Option.some.injEq] at h
    exact ⟨x, bs, y, hk, hy, h.symm⟩
  · cases h

theorem ld_elems {s : IxSite} (h : isLd s = true) : s.elems = 2 := by
  cases s <;> simp_all [isLd, IxSite.elems]

theorem ixInv_ncPair {e : Event} {d : D} {n : BitVec 64 → BitVec 64 → D} {d' : D}
    (hi : IxInv P d) (hn : ∀ y0 y1, IxInv P (n y0 y1)) (hld : isLd d.site = true)
    (h : ncPair e d n = some (some d')) : IxInv P d' := by
  obtain ⟨y, rfl⟩ := ncPair_some h
  unfold ldNext
  have h2 := ld_elems hld
  have hel := hi.el
  split
  · rename_i hm
    have h0 : d.el = 0 := by omega
    exact ⟨hi.extra, hi.xb, by show d.el + 1 < d.site.elems; omega, fun _ _ => ⟨y, rfl⟩⟩
  · exact hn _ _

theorem ixInv_poll {e : Event} {d : D} {t : IxSite} {d'' : D} (hi : IxInv P d)
    (h1 : d.site.elems = 1) (hs : mainSite t = true → mainSite d.site = true)
    (h : poll e d t = some (some d'')) : IxInv P d'' := by
  unfold poll at h
  split at h
  · simp only [Option.some.injEq] at h
    subst h
    split
    · exact ixInv_site hi h1 hs
    · exact hi
  · cases h

theorem ixInv_stNext {d n d' : D} (hi : IxInv P d) (hn : IxInv P n) (h2 : d.site.elems = 2)
    (hld : isLd d.site = false) (h : stNext d n = d') : IxInv P d' := by
  subst h
  unfold stNext
  split
  · rename_i hm
    refine ⟨hi.extra, hi.xb, by show d.el + 1 < d.site.elems; omega, fun h => ?_⟩
    simp [hld] at h
  · exact hn

/-- **The invariant is kept by every transition of the machine.** -/
theorem succ_inv {L : Launch} {g : Nat} {d d' : D} {e : Event} (hi : IxInv P d)
    (hw : IxWf P e) (hpc : e.pc = d.site.pc) (h : succ P L g d e = some (some d')) :
    IxInv P d' := by
  obtain ⟨site, el, ac, c⟩ := d
  have hi1 : ExtraOk P c := hi.extra
  cases site <;> simp only [succ] at h
  · -- lenA
    obtain ⟨x, bs, y, -, -, rfl⟩ := lenNext_eq hw.nc h
    exact ixInv_afterA fun h0 => hi1 h0
  · -- lenB
    obtain ⟨x, bs, y, hk, hy, rfl⟩ := lenNext_eq hw.nc h
    refine ixInv_lens fun h0 => ?_
    exact hw.len hpc x bs y hk hy h0
  · exact ixInv_ncPair hi (fun y0 y1 =>
      ixInv_keep hi (keep_afterPre P L g { c with m0 := y0, m1 := y1 }) fun _ => rfl) rfl h
  · exact ixInv_ncPair hi (fun y0 y1 => ixInv_keep (s := .wA) (c := { c with n0 := y0, n1 := y1 })
    hi ⟨rfl, rfl, rfl⟩ fun _ => rfl) rfl h
  · exact ixInv_poll hi rfl (fun _ => rfl) h
  · obtain ⟨r, rfl⟩ := shflNext_some h
    exact ixInv_shfl hi rfl ⟨rfl, rfl, rfl⟩ (fun _ => rfl) rfl
  · obtain ⟨r, rfl⟩ := shflNext_some h
    exact ixInv_shfl hi rfl ⟨rfl, rfl, rfl⟩ (fun _ => rfl) rfl
  · exact ixInv_stNext hi (ixInv_keep hi (Keep.refl c) fun _ => rfl) rfl rfl
      (Option.some.inj (Option.some.inj h))
  · obtain rfl := Option.some.inj (Option.some.inj h)
    exact ixInv_site hi rfl fun _ => rfl
  · obtain rfl := Option.some.inj (Option.some.inj h)
    exact ixInv_keep hi (keep_mainEnd c) fun _ => rfl
  · refine ixInv_ncPair hi (fun y0 y1 => ixInv_ofC
      (c := (afterXpre L g { c with e0 := y0, e1 := y1 }).2)
      (fun h0 => hi1 (by rw [l1_afterXpre] at h0; exact h0))
      fun hm => by rw [main_afterXpre] at hm; cases hm) rfl h
  · exact ixInv_ncPair hi (fun y0 y1 => ixInv_keep (s := .wB) (c := { c with f0 := y0, f1 := y1 })
    hi ⟨rfl, rfl, rfl⟩ fun hm => by cases hm) rfl h
  · exact ixInv_poll hi rfl (fun hm => by cases hm) h
  · obtain ⟨r, rfl⟩ := shflNext_some h
    exact ixInv_shfl hi rfl ⟨rfl, rfl, rfl⟩ (fun hm => by cases hm) rfl
  · obtain ⟨r, rfl⟩ := shflNext_some h
    exact ixInv_shfl hi rfl ⟨rfl, rfl, rfl⟩ (fun hm => by cases hm) rfl
  · exact ixInv_stNext hi (ixInv_keep hi (Keep.refl c) fun hm => by
      rw [main_afterSt] at hm; cases hm) rfl rfl (Option.some.inj (Option.some.inj h))
  · obtain rfl := Option.some.inj (Option.some.inj h)
    exact ixInv_site hi rfl fun hm => by cases hm
  · obtain rfl := Option.some.inj (Option.some.inj h)
    refine ixInv_ofC (fun h0 => hi1 (by rw [l1_xEnd] at h0; exact h0)) fun hm => ?_
    rw [main_xEnd] at hm; cases hm
  · obtain rfl := Option.some.inj (Option.some.inj h)
    exact ixInv_site hi rfl fun hm => by cases hm
  · cases h

/-- **The first state satisfies the invariant.** -/
theorem ixInv_first (P : Params) (L : Launch) (g : Nat) : IxInv P (ofC (ixFirst P L g)) := by
  unfold ixFirst
  dsimp only
  split
  · exact ixInv_ofC extraOk_ctl0 fun hm => by cases hm
  · split
    · exact ixInv_afterA extraOk_ctl0
    · exact ixInv_ofC extraOk_ctl0 fun hm => by cases hm

/-- **The extra loop's entry** (`qk_xentry`'s hypothesis): the page size is nonzero. -/
theorem ix_hz (hp : Pre P L m) {d : D} (hs : d.site = .xpre) (hi : IxInv P d) :
    scmp .ge .s d.c.xb (ixNblk d.c.l0 d.c.l1) = false → (pw P.extraPage).toNat % 2 ^ 32 ≠ 0 :=
  extra_nz hp (hi.xb (by rw [hs]; rfl)) hi.extra

end

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Index

end

section

public section

/-! # The index warp's termination measure

The measure of a state is its place capped at `top` (`measure`). A step the machine follows
(`place_step`) stays (a failed poll, the same block) or moves to a later place: inside a block a
step moves to a later site or element; the arrival on `valid_coord_ready` counts one more arrival
(`blockOf_arr`), so the next block's sites are one stride later; the barrier is past every block
(`endAt`). The block of the counts moves only at the arrival (`blockOf_quiet`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Index
open PTX PTX.Proof

noncomputable section

variable {P : Params} {L : Launch} {m : Mem0} {g : Nat}

attribute [local simp] placeAt ord endAt ixEndPlace endSlot ixOrg ixBlk0 loopBase ixOff stride
  ixSpan blockCap

/-- The largest place before the cap. -/
@[expose]
def top : Nat := ixEndPlace + 1

/-- **The index warp's measure.** -/
@[expose]
def measure (L : Launch) (g : Nat) (d : D) (n : Cnt → Nat) : Nat := min (place L g d n) top

theorem measure_le (d : D) (n : Cnt → Nat) : measure L g d n ≤ top := Nat.min_le_right _ _

/-! ### The block of the counts across a step -/

theorem loc_eq_iff {f f' : MbarFam} : MbarRow.loc L g f = MbarRow.loc L g f' ↔ f = f' :=
  ⟨loc_inj, congrArg _⟩

/-- An event that is no arrival keeps the block. -/
theorem blockOf_quiet {e : Event} (hq : ∀ l, kindOf e ≠ some (.arrive l)) (n : Cnt → Nat) :
    blockOf L g (V5.SiteMachine.bump cls n e) = blockOf L g n := by
  simp only [blockOf, bump_eq (hq _)]

/-- The arrival on a slot of `valid_coord_ready` counts one more block. -/
theorem blockOf_arr {e : Event} {s : Fin 4} (hin : inRole e = true)
    (hk : kindOf e = some (.arrive (MbarRow.loc L g (.coordReady s)))) (n : Cnt → Nat) :
    blockOf L g (V5.SiteMachine.bump cls n e) = blockOf L g n + 1 := by
  have h : ∀ j : Fin 4, V5.SiteMachine.bump cls n e (.arrive (MbarRow.loc L g (.coordReady j))) =
      n (.arrive (MbarRow.loc L g (.coordReady j))) + if s = j then 1 else 0 := fun j => by
    by_cases hj : s = j
    · subst hj; rw [bump_self hin hk]; simp
    · rw [bump_eq (by rw [hk]; simp [loc_eq_iff, hj])]; simp [hj]
  simp only [blockOf, h]
  fin_cases s <;> simp <;> omega

/-! ### The transitions' sites -/

theorem mem_sub {a : IxSite} {l l' : List IxSite} (h : ∀ x ∈ l, x ∈ l') (ha : a ∈ l) : a ∈ l' :=
  h a ha

theorem mainTop_site (c : IxCtl) : (mainTop c).1 ∈ [.wA, .pf] := by
  unfold mainTop; dsimp only; split <;> simp

theorem mainDone_site (c : IxCtl) : (ixMainDone c).1 ∈ [.bar, .xpre] := by
  unfold ixMainDone; split <;> simp

theorem xTop_site (c : IxCtl) : (xTop c).1 ∈ [.wB, .xpf] := by
  unfold xTop; dsimp only; split <;> simp

theorem afterPre_site (c : IxCtl) : (afterPre P L g c).1 ∈ [.bar, .xpre, .wA, .pf] := by
  unfold afterPre; split
  · unfold ixNoMain; exact mem_sub (by decide) (mainDone_site _)
  · unfold mainEntry; exact mem_sub (by decide) (mainTop_site _)

theorem afterXpre_site (c : IxCtl) : (afterXpre L g c).1 ∈ [.bar, .wB, .xpf] := by
  unfold afterXpre; split
  · simp
  · exact mem_sub (by decide) (xTop_site _)

theorem mainEnd_site (c : IxCtl) : (mainEnd c).1 ∈ [.bar, .xpre, .wA, .pf] := by
  unfold mainEnd; dsimp only; split
  · exact mem_sub (by decide) (mainTop_site _)
  · exact mem_sub (by decide) (mainDone_site _)

theorem xEnd_site (c : IxCtl) : (xEnd c).1 ∈ [.bar, .wB, .xpf] := by
  unfold xEnd; dsimp only; split
  · exact mem_sub (by decide) (xTop_site _)
  · simp

theorem lens_site (c : IxCtl) : (ixLens c).1 ∈ [.bar, .xpre, .pre] := by
  unfold ixLens; dsimp only; split
  · unfold ixNoMain; exact mem_sub (by decide) (mainDone_site _)
  · simp

theorem afterA_site (c : IxCtl) : (ixAfterA P c).1 ∈ [.bar, .xpre, .pre, .lenB] := by
  unfold ixAfterA; split
  · exact mem_sub (by decide) (lens_site _)
  · simp

/-! ### The step -/

/-- An event counted as an arrival is one. -/
theorem kindOf_arrive {e : Event} {l : Loc} (h : kindOf e = some (.arrive l)) :
    ∃ tx cn r sc, e.kind = .arrive l tx cn r sc := by
  obtain ⟨pc, kd⟩ := e
  unfold kindOf at h
  split at h <;> simp_all

/-- An event of a site other than the arrivals is no arrival. -/
theorem quiet_of {d : D} {e : Event} (hk : EvK P L g d e) (ha : d.site ≠ .arrA)
    (hb : d.site ≠ .arrB) : ∀ l, kindOf e ≠ some (.arrive l) := by
  intro l h
  obtain ⟨tx, cn, r, sc, he⟩ := kindOf_arrive h
  unfold EvK at hk
  cases hs : d.site <;> simp [hs, NcEv, NcAt, PollEv, ShflEv, StoreEv, he] at hk ha hb

theorem ldNext_or (d : D) (y : BitVec 64) (n : BitVec 64 → BitVec 64 → D) :
    (d.el + 1 < 2 ∧ (ldNext d y n).site = d.site ∧ (ldNext d y n).el = d.el + 1) ∨
      ∃ y0 y1, ldNext d y n = n y0 y1 := by
  unfold ldNext; split
  · exact .inl ⟨by omega, rfl, rfl⟩
  · exact .inr ⟨_, _, rfl⟩

theorem stNext_or (d n : D) : (d.el + 1 < 2 ∧ (stNext d n).site = d.site ∧
    (stNext d n).el = d.el + 1) ∨ stNext d n = n := by
  unfold stNext; split
  · exact .inl ⟨by omega, rfl, rfl⟩
  · exact .inr rfl

/-- **Every step the machine follows** stays (the same state and block) or moves to a later
place. -/
theorem place_step (hp : Pre P L m) {d d' : D} {n : Cnt → Nat} {e : Event} (hev : Ev P L g d e)
    (hs : succ P L g d e = some (some d')) :
    (d' = d ∧ blockOf L g (V5.SiteMachine.bump cls n e) = blockOf L g n) ∨
      place L g d n < place L g d' (V5.SiteMachine.bump cls n e) := by
  obtain ⟨site, el, ac, c⟩ := d
  obtain ⟨hpc, hk⟩ := hev
  have hx : site ≠ .exit := by rintro rfl; simp [succ] at hs
  have hin : inRole e = true := by
    have := site_inRole site hx
    simp only [inRole, hpc, decide_eq_true_eq]; exact this
  by_cases harr : site = .arrA ∨ site = .arrB
  · right
    have hk' : kindOf e = some (.arrive (MbarRow.loc L g (.coordReady c.slot))) := by
      rcases harr with rfl | rfl <;> simp only [EvK] at hk <;> simp [kindOf, hk, ready_loc hp]
    simp only [place]
    rw [blockOf_arr hin hk' n]
    rcases harr with rfl | rfl <;> simp only [succ, Option.some.injEq] at hs <;> subst hs
    · have h := mainEnd_site c
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with h | h | h | h <;> simp [h] <;> omega
    · have h := xEnd_site c
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with h | h | h <;> simp [h] <;> omega
  have hb := blockOf_quiet (L := L) (g := g)
    (quiet_of hk (fun h => harr (.inl h)) (fun h => harr (.inr h))) n
  simp only [place]
  rw [hb]
  generalize blockOf L g n = i
  have hsite : ∀ (p : IxSite × IxCtl) (l : List IxSite), p.1 ∈ l → (∀ t ∈ l,
      placeAt i site el < placeAt i t 0) → d' = ofC p →
      (d' = ⟨site, el, ac, c⟩ ∧ i = i) ∨ placeAt i site el < placeAt i d'.site d'.el :=
    fun p l hm ht hd => .inr (by rw [hd]; exact ht _ hm)
  cases site with
  | exit | arrA | arrB => simp at hx harr
  | lenA =>
    rcases hk with ⟨a, bs, hk⟩ | ⟨f, hk⟩ <;> simp only [succ, lenNext, hk] at hs
    · obtain ⟨x, rfl⟩ := ncNext_some hs
      exact hsite _ _ (afterA_site _) (by
        intro t ht; simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
        rcases ht with rfl | rfl | rfl | rfl <;> simp) rfl
    · cases hs
  | lenB =>
    rcases hk with ⟨a, bs, hk⟩ | ⟨f, hk⟩ <;> simp only [succ, lenNext, hk] at hs
    · obtain ⟨x, rfl⟩ := ncNext_some hs
      exact hsite _ _ (lens_site _) (by
        intro t ht; simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
        rcases ht with rfl | rfl | rfl
        all_goals first | (simp; done) | (simp; omega)) rfl
    · cases hs
  | pre | pf | xpre | xpf =>
    rcases hk with ⟨a, bs, hk⟩ | ⟨f, hk⟩ <;> simp only [succ] at hs
    · obtain ⟨y, rfl⟩ := ncPair_some hs
      rcases ldNext_or ⟨_, el, ac, c⟩ y _ with ⟨h1, h2, h3⟩ | ⟨y0, y1, h⟩
      · right; rw [h2, h3]; simp only at h1 ⊢; simp; omega
      · first
        | exact hsite _ _ (afterPre_site _) (by
            intro t ht; simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
            rcases ht with rfl | rfl | rfl | rfl <;> simp) h
        | exact hsite _ _ (afterXpre_site _) (by
            intro t ht; simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
            rcases ht with rfl | rfl | rfl <;> simp <;> omega) h
        | exact hsite (.wA, { c with n0 := y0, n1 := y1 }) [.wA] (by simp) (by
            intro t ht; simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
            subst ht; simp; omega) h
        | exact hsite (.wB, { c with f0 := y0, f1 := y1 }) [.wB] (by simp) (by
            intro t ht; simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
            subst ht; simp; omega) h
    · simp only [ncPair, hk] at hs; cases hs
  | wA | wB =>
    rcases hk with ⟨ok, hk⟩ | ⟨f, hk⟩ <;> simp only [succ, poll, hk] at hs
    · cases ok <;> simp only [Option.some.injEq, Bool.false_eq_true, ↓reduceIte] at hs <;>
        subst hs
      · exact .inl ⟨rfl, rfl⟩
      · right; simp
    · cases hs
  | sA1 | sA2 | sB1 | sB2 =>
    simp only [succ] at hs
    obtain ⟨r, rfl⟩ := shflNext_some hs
    right; simp
  | bA | bB | bar =>
    simp only [succ, Option.some.injEq] at hs
    subst hs
    right; simp
  | stA | stB =>
    simp only [succ, Option.some.injEq] at hs
    subst hs
    rcases stNext_or ⟨_, el, ac, c⟩ (ofC (afterSt L g _ _, c)) with ⟨h1, h2, h3⟩ | h
    · right; rw [h2, h3]; simp only at h1 ⊢; simp; omega
    · refine hsite _ [.bA, .arrA, .bB, .arrB] ?_ (by
        intro t ht; simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
        rcases ht with rfl | rfl | rfl | rfl <;> simp <;> omega) h
      rcases afterSt_cases (L := L) (g := g) (.bA : IxSite) .arrA with h | h <;>
        rcases afterSt_cases (L := L) (g := g) (.bB : IxSite) .arrB with h' | h' <;>
        simp [h, h']

/-! ### The bound measure: the loops ranked by their counters

The place above is read from the counts and is bounded only for at most `2 ^ 26 + 3` blocks,
which the reference invariant does not say. The bound measure (`bplace`) ranks the loops by
their own counters instead, as a loop ranked above its trip counter: the main loop's `neg` and
the extra loop's `xn` (32-bit words) each grow by one per block, and the loop leaves exactly when
the increment wraps to `0`, so a block's counter is below `2 ^ 32` and the next block's is one
more (`ctr_next`). It holds of every state (`bplace_le`) and every step stays at a failed poll or
raises it (`bplace_step`), with no invariant. -/

open PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Word in
/-- The counter of a block, as a number below `2 ^ 32`. -/
@[expose]
def ctr (x : BitVec 64) : Nat := (r32 x).toNat

theorem ctr_lt (x : BitVec 64) : ctr x < 2 ^ 32 := by
  simp only [ctr, Word.r32, truncBits, BitVec.toNat_ofNat]
  omega

open PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Word in
/-- **A loop's counter after a block that is not the last** is one more. -/
theorem ctr_next {x : BitVec 64} (h : scmpi .ne .b (addi x 1) 0 = true) :
    ctr (addi x 1) = ctr x + 1 := by
  simp only [ctr, scmpi, PTX.compare, addi, r32, i32, truncBits, BitVec.toNat_ofNat,
    BitVec.toNat_add, BitVec.toNat_ofInt, ne_eq, decide_eq_true_eq] at h ⊢
  omega

/-- The first place of the extra loop's region. -/
@[expose]
def xBase : Nat := 4 + 16 * 2 ^ 32

/-- The barrier's bound place. -/
@[expose]
def bEnd : Nat := xBase + 16 * 2 ^ 32 + 2

/-- **The bound place of a state.** -/
@[expose]
def bplace (d : D) : Nat :=
  match d.site with
  | .lenA => 0
  | .lenB => 1
  | .pre => 2 + min d.el 1
  | .pf | .wA | .sA1 | .sA2 | .stA | .bA | .arrA => 4 + 16 * ctr d.c.neg + ord d.site + min d.el 1
  | .xpre => xBase + min d.el 1
  | .xpf | .wB | .sB1 | .sB2 | .stB | .bB | .arrB =>
    xBase + 2 + 16 * ctr d.c.xn + ord d.site + min d.el 1
  | .bar => bEnd
  | .exit => bEnd + 1

/-- The largest bound place. -/
@[expose]
def btop : Nat := bEnd + 1

/-- The bound places' constants, for `omega`. -/
theorem bconsts : xBase = 4 + 16 * 2 ^ 32 ∧ bEnd = xBase + 16 * 2 ^ 32 + 2 ∧ btop = bEnd + 1 :=
  ⟨rfl, rfl, rfl⟩

/-- **Every state's bound place is at most `btop`.** -/
theorem bplace_le (d : D) : bplace d ≤ btop := by
  have h1 := ctr_lt d.c.neg
  have h2 := ctr_lt d.c.xn
  have := bconsts
  obtain ⟨s, el, ac, c⟩ := d
  cases s <;> simp only [bplace, ord] at h1 h2 ⊢ <;> omega

/-! #### The places the control words enter -/

theorem b_mainTop (c : IxCtl) : 8 + 16 * ctr c.neg ≤ bplace (ofC (mainTop c)) := by
  unfold mainTop; dsimp only; split <;> simp only [bplace, ord] <;> omega

theorem b_mainDone (c : IxCtl) : xBase ≤ bplace (ofC (ixMainDone c)) := by
  have := bconsts
  unfold ixMainDone; split <;> simp only [bplace] <;> omega

theorem b_noMain (c : IxCtl) : xBase ≤ bplace (ofC (ixNoMain c)) := by
  unfold ixNoMain; exact b_mainDone _

theorem b_afterPre (c : IxCtl) : 8 ≤ bplace (ofC (afterPre P L g c)) := by
  unfold afterPre; split
  · exact le_trans (by have := bconsts; omega) (b_noMain _)
  · unfold mainEntry; exact le_trans (by omega) (b_mainTop _)

theorem b_mainEnd (c : IxCtl) : 18 + 16 * ctr c.neg ≤ bplace (ofC (mainEnd c)) := by
  have hl := ctr_lt c.neg
  unfold mainEnd; dsimp only; split
  · rename_i h
    refine le_trans ?_ (b_mainTop _)
    dsimp only
    rw [ctr_next h]
    omega
  · refine le_trans ?_ (b_mainDone _)
    have := bconsts
    omega

theorem b_lens (c : IxCtl) : 2 ≤ bplace (ofC (ixLens c)) := by
  unfold ixLens; dsimp only; split
  · exact le_trans (by have := bconsts; omega) (b_noMain _)
  · simp only [bplace]; omega

theorem b_afterA (P : Params) (c : IxCtl) : 1 ≤ bplace (ofC (ixAfterA P c)) := by
  unfold ixAfterA; split
  · exact le_trans (by omega) (b_lens _)
  · simp only [bplace]; omega

theorem b_xTop (c : IxCtl) : xBase + 6 + 16 * ctr c.xn ≤ bplace (ofC (xTop c)) := by
  unfold xTop; dsimp only; split <;> simp only [bplace, ord] <;> omega

theorem b_afterXpre (c : IxCtl) : xBase + 2 ≤ bplace (ofC (afterXpre L g c)) := by
  unfold afterXpre; split
  · have := bconsts; simp only [bplace]; omega
  · exact le_trans (by omega) (b_xTop _)

theorem b_xEnd (c : IxCtl) : xBase + 16 + 16 * ctr c.xn ≤ bplace (ofC (xEnd c)) := by
  have hl := ctr_lt c.xn
  unfold xEnd; dsimp only; split
  · rename_i h
    refine le_trans ?_ (b_xTop _)
    dsimp only
    rw [ctr_next h]
    omega
  · have := bconsts
    simp only [bplace]
    omega

/-- **Every step of the machine stays at a failed poll (which does not count) or raises the
bound place.** -/
theorem bplace_step {d d' : D} {e : Event} (hs : succ P L g d e = some (some d')) :
    (d' = d ∧ e.counts = false) ∨ bplace d < bplace d' := by
  obtain ⟨site, el, ac, c⟩ := d
  have hn := ctr_lt c.neg
  have hx := ctr_lt c.xn
  have hb := bconsts
  have hpair : ∀ {n : BitVec 64 → BitVec 64 → D} {y : BitVec 64},
      (∀ y0 y1, bplace ⟨site, el, ac, c⟩ < bplace (n y0 y1)) →
      (el + 1 < 2 → bplace ⟨site, el, ac, c⟩ < bplace ⟨site, el + 1, [.bits 32 y], c⟩) →
      bplace ⟨site, el, ac, c⟩ < bplace (ldNext ⟨site, el, ac, c⟩ y n) := fun h1 h2 => by
    unfold ldNext; split
    · exact h2 ‹_›
    · exact h1 _ _
  have hst : ∀ {n : D}, bplace ⟨site, el, ac, c⟩ < bplace n →
      (el + 1 < 2 → bplace ⟨site, el, ac, c⟩ < bplace ⟨site, el + 1, [], c⟩) →
      bplace ⟨site, el, ac, c⟩ < bplace (stNext ⟨site, el, ac, c⟩ n) := fun h1 h2 => by
    unfold stNext; split
    · exact h2 ‹_›
    · exact h1
  cases site with
  | exit => simp [succ] at hs
  | lenA =>
    simp only [succ, lenNext] at hs
    split at hs
    · obtain ⟨x, rfl⟩ := ncNext_some hs
      exact .inr (lt_of_lt_of_le (by simp only [bplace]; omega) (b_afterA P _))
    · cases hs
  | lenB =>
    simp only [succ, lenNext] at hs
    split at hs
    · obtain ⟨x, rfl⟩ := ncNext_some hs
      exact .inr (lt_of_lt_of_le (by simp only [bplace]; omega) (b_lens _))
    · cases hs
  | pre =>
    simp only [succ] at hs
    obtain ⟨y, rfl⟩ := ncPair_some hs
    refine .inr (hpair (fun y0 y1 => lt_of_lt_of_le ?_
      (b_afterPre { c with m0 := y0, m1 := y1 })) fun h => ?_) <;>
      simp only [bplace] <;> omega
  | xpre =>
    simp only [succ] at hs
    obtain ⟨y, rfl⟩ := ncPair_some hs
    refine .inr (hpair (fun y0 y1 => lt_of_lt_of_le ?_
      (b_afterXpre { c with e0 := y0, e1 := y1 })) fun h => ?_) <;>
      simp only [bplace] <;> omega
  | pf | xpf =>
    simp only [succ] at hs
    obtain ⟨y, rfl⟩ := ncPair_some hs
    refine .inr (hpair (fun y0 y1 => ?_) fun h => ?_) <;> simp only [bplace, ord] <;> omega
  | wA | wB =>
    simp only [succ, poll] at hs
    split at hs
    next l q ok a sc hk =>
      cases ok <;> simp only [Option.some.injEq, Bool.false_eq_true, ↓reduceIte] at hs <;>
        subst hs
      · exact .inl ⟨rfl, Event.counts_of_fail hk (by simp)⟩
      · right; simp only [bplace, ord]; omega
    · cases hs
  | sA1 | sA2 | sB1 | sB2 =>
    simp only [succ] at hs
    obtain ⟨r, rfl⟩ := shflNext_some hs
    right; simp only [bplace, ord]; omega
  | bA | bB | bar =>
    simp only [succ, Option.some.injEq] at hs
    subst hs
    right; simp only [bplace, ord]; omega
  | stA | stB =>
    simp only [succ, Option.some.injEq] at hs
    subst hs
    refine .inr (hst ?_ fun h => ?_)
    · rcases afterSt_cases (L := L) (g := g) (.bA : IxSite) .arrA with h | h <;>
        rcases afterSt_cases (L := L) (g := g) (.bB : IxSite) .arrB with h' | h' <;>
        simp only [h, h', bplace, ord] <;> omega
    · simp only [bplace, ord]
      omega
  | arrA =>
    simp only [succ, Option.some.injEq] at hs
    subst hs
    exact .inr (lt_of_lt_of_le (by simp only [bplace, ord]; omega) (b_mainEnd c))
  | arrB =>
    simp only [succ, Option.some.injEq] at hs
    subst hs
    exact .inr (lt_of_lt_of_le (by simp only [bplace, ord]; omega) (b_xEnd c))

/-- **The bound measure along a step**: it never falls and a counted event raises it. -/
theorem bplace_mono {d d' : D} {e : Event} (hs : succ P L g d e = some (some d')) :
    bplace d ≤ bplace d' ∧ (e.counts = true → bplace d < bplace d') := by
  rcases bplace_step hs with ⟨rfl, hc⟩ | hlt
  · exact ⟨Nat.le_refl _, fun h => by rw [hc] at h; cases h⟩
  · exact ⟨Nat.le_of_lt hlt, fun _ => hlt⟩

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Index

end

end

section

open scoped PTX.Kernels.FlashMlaSparseDecodeH64.Proof.CertLookup

section

public section

/-! # Helpers for the index warp's strict steps

The V5 site steps preserve the register tags under `IxWf P`:
`one_elQ`/`ixq_site` open a one-element site's state, `pollQ` is a poll (the wait, the branch on
its predicate, the jump back), `pairQ` an element of an index pair's `.nc` load, `stQ` an element
of a coordinate pair's store. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Index
open PTX PTX.Proof
open PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Word
open PTX.V5.Cert (VTag EnvTyped)

set_option maxRecDepth 100000

variable {P : Params} {L : Launch} {g : Nat}

section
local notation "S" => sites P L g

/-- The site facts describe a scalar checkpoint when its substep and accumulator are empty. -/
private theorem atSiteStart {d : D} {t : TState} (h : (S).AtD d t)
    (hs : (S).sub d = 0) (ha : (S).acc d = []) :
    At t d.site.pc (ixFacts P L g d.c d.site) :=
  ⟨h.1, h.2.1.trans hs, h.2.2.1.trans ha, h.2.2.2⟩

/-- The tags at `pc + 1` are those of the registers the step writes (`ws`), or already held at
`pc`, or among those `ex` that the state's facts give (a divisor known nonzero). -/
@[expose]
def writesTags (qt : Nat → TagEnv) (pc : Nat) (ws : List (Nat × VTag)) (ex : TagEnv := []) : Bool :=
  (qt (pc + 1)).all fun p => match ws.lookup p.1 with
    | some tg => p.2 == tg
    | none => (qt pc).lookup p.1 == some p.2 || ex.lookup p.1 == some p.2

private theorem tagsAfter {qt : Nat → TagEnv} {t u : TState} {pc : Nat} {ws : List (Nat × VTag)}
    {ex : TagEnv} (ht : QT qt t) (hex : EnvTyped ex t) (hpc : t.pc = pc) (hu : u.pc = pc + 1)
    (hw : ∀ r tg, ws.lookup r = some tg → ∃ v, u.regs r = some v ∧ tg.sat v)
    (hf : ∀ r, ws.lookup r = none → u.regs r = t.regs r) (h : writesTags qt pc ws ex = true) :
    QT qt u := by
  intro r tg hr
  rw [hu] at hr
  simp only [writesTags, List.all_eq_true] at h
  have h1 := h _ (lookup_mem hr)
  have ht' : EnvTyped (qt pc) t := by simpa [QT, hpc] using ht
  cases hl : ws.lookup r with
  | some tg' =>
    simp only [hl, beq_iff_eq] at h1
    subst h1
    exact hw r _ hl
  | none =>
    simp only [hl, Bool.or_eq_true, beq_iff_eq] at h1
    rw [hf r hl]
    rcases h1 with h1 | h1
    · exact ht' r tg h1
    · exact hex r tg h1

private theorem tagsAtSamePc {qt : Nat → TagEnv} {t u : TState} (ht : QT qt t) (hpc : u.pc = t.pc)
    (hr : u.regs = t.regs) : QT qt u := by
  intro r tg h
  rw [hpc] at h
  rw [hr]
  exact ht r tg h

/-- A state reached by a segment from the state after an event is strictly good. -/
private theorem landQ {Q : TState → Prop} {d : D} {u : TState} {a : Nat} {F : List (Nat × Value)}
    (hu : At u a F) (hq : Q u)
    (hl : TagPath kernel Assumptions.all L g Q a F ((S).pc d) (ixFacts P L g d.c d.site))
    (hi : (S).inv d)
    (hs : (S).sub d = 0) (ha : (S).acc d = []) :
    ∃ t', Relation.ReflTransGen (Tau kernel Assumptions.all L g) u t' ∧
      (S).AtD d t' ∧ (S).inv d ∧ Q t' := by
  obtain ⟨s, hr, hA, hQ⟩ := hl u hu hq
  exact ⟨s, hr, ⟨hA.1, hA.2.1.trans hs.symm, hA.2.2.1.trans ha.symm, hA.2.2.2.1, hA.2.2.2.2⟩,
    hi, hQ⟩

private theorem lookup2_none {r r0 r1 : Nat} {a b : VTag} (h : [(r0, a), (r1, b)].lookup r = none) :
    ¬ r = r0 ∧ ¬ r = r1 := by
  constructor
  · intro h'; subst h'; simp [List.lookup] at h
  · intro h'; subst h'; by_cases h0 : r == r0 <;> simp [List.lookup, h0] at h

/-- **A poll under the tag invariant**: the wait writes the predicate `r`. -/
private theorem waitQ {qt : Nat → TagEnv} {ex : TagEnv} {Wf : Event → Prop} {d : D} {dst : Bool → D}
    {r base : Nat} {off : Int} {par : Opnd} {acq : Bool} {sc : MbarScope}
    (hc : kernel.code[(S).pc d]? = some ⟨none, .mbarWait r base off par acq sc⟩)
    (hoff : r ∉ (ixFacts P L g d.c d.site).map Prod.fst)
    (hn : ∀ m q ok s, (S).next d ⟨(S).pc d, .wait m q ok acq s⟩ = some (some (dst ok)))
    (hs : (S).sub d = 0) (ha : (S).acc d = []) (hs' : ∀ ok, (S).sub (dst ok) = 0)
    (ha' : ∀ ok, (S).acc (dst ok) = []) (hi : ∀ ok, (S).inv (dst ok))
    (hex : ∀ t, (S).AtD d t → EnvTyped ex t)
    (hq : writesTags qt ((S).pc d) [(r, .pred)] ex = true)
    (seg : ∀ ok, TagPath kernel Assumptions.all L g (QT qt) ((S).pc d + 1)
      ((r, .pred ok) :: ixFacts P L g d.c d.site)
      ((S).pc (dst ok)) (ixFacts P L g (dst ok).c (dst ok).site)) (e : Event) :
     (S).StepForQ (QT qt) Wf d e := by
  intro t u ins h _ hins hQ _ hf
  have hexT := hex t h
  obtain rfl := Option.some.inj (hins.symm.trans hc)
  rw [← show t.pc = (S).pc d from h.1] at hf
  obtain ⟨m, q, ok, s, rfl, rfl⟩ := pollFiring hf
  rw [show t.pc = (S).pc d from h.1]
  have ht := At.set (r := r) (v := .pred ok) (atSiteStart (P := P) (L := L) (g := g) h hs ha)
    (fun q hq he => hoff (he ▸ List.mem_map_of_mem hq))
  have hQ' : QT qt (PTX.next (setReg t r (.pred ok))) :=
    tagsAfter hQ hexT h.1 (congrArg (· + 1) h.1) (fun r' tg hl => by
      by_cases hr : r' = r
      · subst hr
        simp only [List.lookup, beq_self_eq_true, Option.some.injEq] at hl
        subst hl
        exact ⟨_, by simp [PTX.next, setReg], ok, rfl⟩
      · have : (r' == r) = false := by simpa using hr
        simp [List.lookup, this] at hl)
      (fun r' hl => by
        have : ¬ r' = r := fun h' => by simp [List.lookup, h'] at hl
        simp [PTX.next, setReg, Function.update_of_ne this]) hq
  obtain ⟨t', hr, hg, hi', hq'⟩ := landQ ht hQ' (seg ok) (hi ok) (hs' ok) (ha' ok)
  exact .inl ⟨dst ok, t', hn m q ok s, hr, hg, hi', hq'⟩

/-- **A continuing event under the tag invariant**: it advances to the next instruction and
writes nothing (an arrival, a fence), then goes on by a segment. -/
private theorem advanceQ {qt : Nat → TagEnv} {ex : TagEnv} {Wf : Event → Prop} {d dn : D} {op : Op}
    (hc : kernel.code[(S).pc d]? = some ⟨none, op⟩)
    (ha : ∀ {t u e}, Fires ((S).pc d) (eventTmpl Assumptions.all L g t op) e (some u) →
      u = PTX.next t)
    (hn : ∀ e, (S).next d e = some (some dn)) (hs : (S).sub d = 0) (hacc : (S).acc d = [])
    (hs' : (S).sub dn = 0) (hacc' : (S).acc dn = []) (hi : (S).inv dn)
    (hex : ∀ t, (S).AtD d t → EnvTyped ex t)
    (hq : writesTags qt ((S).pc d) [] ex = true)
    (seg : TagPath kernel Assumptions.all L g (QT qt) ((S).pc d + 1)
      (ixFacts P L g d.c d.site) ((S).pc dn) (ixFacts P L g dn.c dn.site)) (e : Event) :
    (S).StepForQ (QT qt) Wf d e := by
  intro t u ins h _ hins hQ _ hf
  have hexT := hex t h
  obtain rfl := Option.some.inj (hins.symm.trans hc)
  obtain rfl := ha hf
  have hQ' : QT qt (PTX.next t) :=
    tagsAfter hQ hexT h.1 (congrArg (· + 1) h.1) (fun r tg hl => by simp at hl)
      (fun r _ => rfl) hq
  have ht := atSiteStart (P := P) (L := L) (g := g) h hs hacc
  obtain ⟨t', hr, hg, hi', hq'⟩ := landQ (At.next ht) hQ' seg hi hs' hacc'
  exact .inl ⟨dn, t', hn e, hr, hg, hi', hq'⟩

/-- **A scalar store under the tag invariant**. -/
private theorem scalarStoreQ {qt : Nat → TagEnv} {ex : TagEnv} {Wf : Event → Prop}
    {d dn : D} {a : MemAccess}
    (hc : kernel.code[(S).pc d]? = some ⟨none, .mem a⟩) (hst : a.kind = .store)
    (hlen : a.srcs.length = 1) (hn : ∀ e, (S).next d e = some (some dn)) (hs : (S).sub d = 0)
    (ha : (S).acc d = []) (hs' : (S).sub dn = 0) (ha' : (S).acc dn = []) (hi : (S).inv dn)
    (hex : ∀ t, (S).AtD d t → EnvTyped ex t)
    (hq : writesTags qt ((S).pc d) [] ex = true)
    (seg : TagPath kernel Assumptions.all L g (QT qt) ((S).pc d + 1)
      (ixFacts P L g d.c d.site) ((S).pc dn) (ixFacts P L g dn.c dn.site)) (e : Event) :
    (S).StepForQ (QT qt) Wf d e := by
  intro t u ins h _ hins hQ _ hf
  have hexT := hex t h
  obtain rfl := Option.some.inj (hins.symm.trans hc)
  obtain ⟨_, _, rfl, rfl⟩ := V5.Core.fires_st hst hf
  have hfini : ¬ t.sub + 1 < a.srcs.length := by
    rw [show t.sub = (S).sub d from h.2.1, hs, hlen]
    decide
  simp only [afterStore, hfini, ↓reduceIte]
  have hQ' : QT qt { t with pc := t.pc + 1, sub := 0 } :=
    tagsAfter hQ hexT h.1 (congrArg (· + 1) h.1) (fun r tg hl => by simp at hl)
      (fun r _ => rfl) hq
  obtain ⟨t', hr, hg, hi', hq'⟩ := landQ (u := {t with pc := t.pc + 1, sub := 0})
    ⟨congrArg (· + 1) h.1, rfl, h.2.2.1.trans ha, h.2.2.2.1, h.2.2.2.2⟩ hQ' seg hi hs' ha'
  exact .inl ⟨dn, t', hn _, hr, hg, hi', hq'⟩

/-- **An element of a vector store under the tag invariant** (two elements): before the last the
machine counts it at the same instruction, at the last it continues by a segment. -/
private theorem vstQ {qt : Nat → TagEnv} {ex : TagEnv} {Wf : Event → Prop}
    {d dn : D} {a : MemAccess}
    (hc : kernel.code[(S).pc d]? = some ⟨none, .mem a⟩) (hst : a.kind = .store)
    (hn : ∀ e, (S).next d e = some (some dn)) (hacc : (S).acc d = [])
    (mid : (S).sub d + 1 < a.srcs.length → (S).pc dn = (S).pc d ∧ (S).sub dn = (S).sub d + 1 ∧
      (S).acc dn = [] ∧ ixFacts P L g dn.c dn.site = ixFacts P L g d.c d.site ∧ (S).inv dn)
    (hex : ∀ t, (S).AtD d t → EnvTyped ex t)
    (hq : writesTags qt ((S).pc d) [] ex = true)
    (last : ¬ (S).sub d + 1 < a.srcs.length → (S).sub dn = 0 ∧ (S).acc dn = [] ∧ (S).inv dn ∧
      TagPath kernel Assumptions.all L g (QT qt) ((S).pc d + 1)
      (ixFacts P L g d.c d.site) ((S).pc dn) (ixFacts P L g dn.c dn.site)) (e : Event) :
    (S).StepForQ (QT qt) Wf d e := by
  intro t u ins h _ hins hQ _ hf
  have hexT := hex t h
  obtain rfl := Option.some.inj (hins.symm.trans hc)
  obtain ⟨_, _, rfl, rfl⟩ := V5.Core.fires_st hst hf
  obtain ⟨hP, hS0, hA, hFl, hR⟩ := h
  by_cases hm : (S).sub d + 1 < a.srcs.length
  · obtain ⟨hpc, hs, ha, hF, hinv⟩ := mid hm
    have hfini : t.sub + 1 < a.srcs.length := hS0.symm ▸ hm
    simp only [afterStore, hfini, ↓reduceIte]
    refine .inl ⟨dn, _, hn _, .refl,
      ⟨hP.trans hpc.symm, ?_, hA.trans (hacc.trans ha.symm), hFl, hF ▸ hR⟩, hinv,
      tagsAtSamePc hQ rfl rfl⟩
    show t.sub + 1 = (S).sub dn
    rw [show t.sub = (S).sub d from hS0, hs]
  · obtain ⟨hs0, ha0, hinv, seg⟩ := last hm
    have hfini : ¬ t.sub + 1 < a.srcs.length := hS0.symm ▸ hm
    simp only [afterStore, hfini, ↓reduceIte]
    have hQ' : QT qt { t with pc := t.pc + 1, sub := 0 } :=
      tagsAfter hQ hexT hP (by show t.pc + 1 = (S).pc d + 1; rw [hP]) (fun r tg hl => by simp at hl)
        (fun r _ => rfl) hq
    obtain ⟨t', hr, hg, hi', hq'⟩ := landQ (u := { t with pc := t.pc + 1, sub := 0 })
      ⟨congrArg (· + 1) hP, rfl, hA.trans hacc, hFl, hR⟩ hQ' seg hinv hs0 ha0
    exact .inl ⟨dn, t', hn _, hr, hg, hi', hq'⟩

/-- **A shuffle under the tag invariant whose successor reads the received word**: the received
word is 32 bits (`hW`), the successor `dn y` a function of it; the word goes into `r`, the
validity into `p`. -/
private theorem shflRecvQ {qt : Nat → TagEnv} {ex : TagEnv} {Wf : Event → Prop} {d : D}
    {dn : BitVec 64 → D} {mode : ShflMode}
    {ty : Option DType} {r p : Nat} {a b c mask : Opnd}
    (hc0 : kernel.code[(S).pc d]? = some ⟨none, .warp ⟨.shfl mode, ty, [some r, some p], [a, b, c],
      some mask⟩⟩)
    (hr : ∀ q ∈ ixFacts P L g d.c d.site, q.1 ≠ r)
    (hp : ∀ q ∈ ixFacts P L g d.c d.site, q.1 ≠ p) (hrp : r ≠ p)
    (hW : ∀ e, Wf e → ∀ m av bv cv recv ok, e.kind = .shfl m av bv cv recv ok →
      ∃ y, recv = .bits 32 y)
    (hn : ∀ m av bv cv y ok, (S).next d ⟨(S).pc d, .shfl m av bv cv (.bits 32 y) ok⟩ =
      some (some (dn y))) (hs : (S).sub d = 0) (ha : (S).acc d = [])
    (hs' : ∀ y, (S).sub (dn y) = 0) (ha' : ∀ y, (S).acc (dn y) = []) (hi : ∀ y, (S).inv (dn y))
    (hex : ∀ t, (S).AtD d t → EnvTyped ex t)
    (hq : writesTags qt ((S).pc d) [(r, .bits 32), (p, .pred)] ex = true)
    (seg : ∀ y ok, TagPath kernel Assumptions.all L g (QT qt) ((S).pc d + 1)
      ((p, .pred ok) :: (r, .bits 32 y) :: ixFacts P L g d.c d.site)
      ((S).pc (dn y)) (ixFacts P L g (dn y).c (dn y).site)) (e : Event) :
    (S).StepForQ (QT qt) Wf d e := by
  intro t u ins h _ hc hQ hWe hf
  have hexT := hex t h
  obtain rfl := Option.some.inj (hc.symm.trans hc0)
  have h0 := atSiteStart (P := P) (L := L) (g := g) h hs ha
  obtain ⟨av, bv, cv, recv, ok, rfl, rfl⟩ := shuffleFiring hf
  obtain ⟨y, rfl⟩ := hW _ hWe _ av bv cv recv ok rfl
  have hat1 : At (setReg t r (.bits 32 y)) ((S).pc d)
      ((r, .bits 32 y) :: ixFacts P L g d.c d.site) :=
    ⟨h0.1, h0.2.1, h0.2.2.1, h0.2.2.2.1, Function.update_self .., holds_update h0.2.2.2.2 hr⟩
  have hp' : ∀ q ∈ (r, Value.bits 32 y) :: ixFacts P L g d.c d.site, q.1 ≠ p := by
    intro q hq
    rcases List.mem_cons.mp hq with rfl | hq
    · exact hrp
    · exact hp q hq
  have hu := At.set (v := .pred ok) hat1 hp'
  have hQ' : QT qt (PTX.next (setReg (setReg t r (.bits 32 y)) p (.pred ok))) := by
    refine tagsAfter hQ hexT h.1 (congrArg (· + 1) h.1) (fun r' tg hl => ?_)
      (fun r' hl => ?_) hq
    · by_cases h1 : r' = p
      · subst h1
        have e0 : (r' == r) = false := beq_eq_false_iff_ne.mpr (Ne.symm hrp)
        simp [List.lookup, e0] at hl
        subst hl
        exact ⟨_, by simp [PTX.next, setReg], ok, rfl⟩
      · by_cases h0 : r' = r
        · subst h0
          simp only [List.lookup, beq_self_eq_true, Option.some.injEq] at hl
          subst hl
          exact ⟨_, by simp [PTX.next, setReg, Function.update_of_ne h1], y, rfl⟩
        · have e1 : (r' == r) = false := by simpa using h0
          have e2 : (r' == p) = false := by simpa using h1
          simp [List.lookup, e1, e2] at hl
    · obtain ⟨h0, h1⟩ := lookup2_none hl
      simp [PTX.next, setReg, Function.update_of_ne h0, Function.update_of_ne h1]
  obtain ⟨t', hr', hg, hi', hq'⟩ := landQ hu hQ' (seg y ok) (hi y) (hs' y) (ha' y)
  exact .inl ⟨dn y, t', hn _ av bv cv y ok, hr', hg, hi', hq'⟩

end

/-- A zero-length strict segment between tables of the same state. -/
theorem segq_weaken {a : Nat} {F G : List (Nat × Value)} (h : ∀ R, Holds R F → Holds R G) :
    TagPath kernel Assumptions.all L g (QT ixQt) a F a G := by
  intro t ht hQ
  obtain ⟨h1, h2, h3, h4, h5⟩ := ht
  exact ⟨t, .refl, ⟨h1, h2, h3, h4, h _ h5⟩, hQ⟩

/-- The tags of the facts of a state are untouched by an event of one element at a site: a site of
one element is stepped at element 0. -/
theorem one_elQ {d : D} (h1 : d.site.elems = 1) {e : Event}
    (h : (sites P L g).StepForQ (QT ixQt) (IxWf P) { d with el := 0 } e) :
    (sites P L g).StepForQ (QT ixQt) (IxWf P) d e := by
  obtain ⟨s, el, ac, c⟩ := d
  intro t u ins hat hinv hc hq hw hf
  have hel : el = 0 := by
    have : el < s.elems := hinv
    have h1' : s.elems = 1 := h1
    omega
  subst hel
  exact h ins hat hinv hc hq hw hf

set_option hygiene false in
/-- Open a one-element site's state `d` (hypothesis `hs` names its site) at element 0. -/
macro "ixq_site" : tactic => `(tactic| (
  obtain ⟨s, el, ac, c⟩ := d
  dsimp only at hs; subst hs
  refine one_elQ rfl ?_))

/-- The tags of an empty environment hold. -/
theorem typed_nil {t : TState} : EnvTyped ([] : TagEnv) t := fun r tg h => by simp at h

/-- The failed poll's retry branch changes only the program counter. -/
private theorem pollRetry {L : Launch} {g pc dst : Nat} {F : List (Nat × Value)}
    (hc : kernel.code[pc]? = some ⟨none, .bra dst false⟩)
    (hq : checkTagSubset (ixQt dst) (ixQt pc) = true) :
    TagPath kernel Assumptions.all L g (QT ixQt) pc F dst F := by
  intro t ht hQ
  let path : List (Nat × Instr) := [(pc, ⟨none, .bra dst false⟩)]
  have htable : V5.Cert.checkCodeTable kernel path := by
    simp [V5.Cert.checkCodeTable, path, hc]
  let u := { t with pc := dst }
  have he : execLocalA Assumptions.all L g t (.bra dst false) = .ok u := by
    rw [V5.Core.NoSegments.exec noSegments, execLocalRule_of_none (bra_rule t)]
    rfl
  have hr : V5.Core.run kernel Assumptions.all L g 1 t = some u :=
    V5.Cert.runPath_generic htable (V5.Cert.execPath_step ht.1
      (V5.Cert.execInstr_unguarded ht.2.2.2.1 rfl he) rfl)
  have htyped : EnvTyped (ixQt pc) t := by simpa [QT, ht.1] using hQ
  exact ⟨u, V5.Core.run_rtg hr, ⟨rfl, ht.2.1, ht.2.2.1, ht.2.2.2.1, ht.2.2.2.2⟩,
    typedSubset hq htyped⟩

/-- **A poll** at `pc` (the branch on its predicate at `pc + 1` to `tgt`, the jump back at
`pc + 2`) at a state of element 0: on success the site `s` by the segment `seg`. -/
theorem pollQ {d : D} {s : IxSite} {pc r base tgt : Nat} {off : Int} {par : Opnd}
    {acq : Bool} {sc : MbarScope} (hp : d.site.pc = pc)
    (hc : kernel.code[pc]? = some ⟨none, .mbarWait r base off par acq sc⟩)
    (hb : kernel.code[pc + 1]? = some ⟨some (r, false), .bra tgt false⟩)
    (hj : kernel.code[pc + 2]? = some ⟨none, .bra pc false⟩)
    (hoff : r ∉ ixLive pc) (he : d.el = 0)
    (hn : ∀ m q ok sc', succ P L g d ⟨d.site.pc, .wait m q ok acq sc'⟩ =
      some (some (if ok then { d with site := s } else d)))
    (hq : writesTags ixQt pc [(r, .pred)] = true)
    (hq1 : checkTagSubset (ixQt (pc + 1 + 1)) (ixQt (pc + 1)) = true)
    (hq2 : checkTagSubset (ixQt tgt) (ixQt (pc + 1)) = true)
    (hq3 : checkTagSubset (ixQt pc) (ixQt (pc + 2)) = true)
    (seg : TagPath kernel Assumptions.all L g (QT ixQt) tgt (ixFacts P L g d.c d.site) s.pc
      (ixFacts P L g d.c s)) (e : Event) : (sites P L g).StepForQ (QT ixQt) (IxWf P) d e := by
  have ha : ∀ x : D, x.el = 0 → D.acc x = [] := fun x hx => by
    simp only [D.acc, hx]
  have hi : ∀ x : D, x.el = 0 → (sites P L g).inv x := fun x hx => by
    change x.el < x.site.elems; rw [hx]; exact IxSite.elems_pos _
  intro t u ins hat hinv hc' hq' hw hf
  refine waitQ (qt := ixQt) (ex := []) (Wf := IxWf P)
    (dst := fun ok => if ok then { d with site := s } else d)
    (by show kernel.code[d.site.pc]? = _; rw [hp]; exact hc)
    (by change _ ∉ (factsFrom _ _).map Prod.fst; rw [factsFrom_keys, hp]; exact hoff)
    hn he (ha d he) (fun ok => ?_) (fun ok => ?_) (fun ok => ?_) (fun _ _ => typed_nil)
    (by show writesTags ixQt d.site.pc _ = _; rw [hp]; exact hq) (fun ok => ?_) e
    ins hat hinv hc' hq' hw hf
  · cases ok <;> exact he
  · cases ok
    · exact ha d he
    · exact ha { d with site := s } he
  · cases ok
    · exact hi d he
    · exact hi { d with site := s } he
  · cases ok
    · change TagPath _ _ _ _ _ (d.site.pc + 1) _ d.site.pc _; rw [hp]
      refine TagPath.comp (b := pc + 1 + 1) (G := ixFacts P L g d.c d.site)
        (typedBranch false hb bra_rule noSegments.segFreePc hq1) ?_
      exact pollRetry hj hq3
    · change TagPath _ _ _ _ _ (d.site.pc + 1) _ s.pc _; rw [hp]
      exact TagPath.comp (typedBranch true hb bra_rule noSegments.segFreePc hq2) seg

/-- A continuing non-coherent load supplies its access, bytes, and exact continuation. -/
private theorem indexRead {L : Launch} {g pc base w : Nat} {t u : TState}
    {a : MemAccess} {e : Event} {sp : Space}
    (hru : a.rule = some .threadAccess) (hloc : a.locSpace? = some sp)
    (hb : a.addr.base = .reg base w) (hk : a.kind = .load) (hsem : a.sem = .weak)
    (hnc : a.nc = true)
    (hf : Fires pc (eventTmpl Assumptions.all L g t (.mem a)) e (some u)) :
    ∃ x bs, e = ⟨pc, .nc x bs⟩ ∧ u = afterLoad t a.regs bs := by
  change Fires pc (memTmpl Assumptions.all L g t a) e (some u) at hf
  rw [memTmpl_direct_weakLoad hru hloc hb hk hsem, hnc] at hf
  simp only [loadTmpl, ↓reduceIte] at hf
  split at hf
  · cases hf.2
  split at hf
  · obtain ⟨bs, _, he, hu⟩ := hf
    exact ⟨_, bs, he, Option.some.inj hu⟩
  · cases hf.2

/-- A length read writes a word and reaches the successor selected by that word. -/
private theorem lenQ {d : D} {f : BitVec 64 → D} {a : MemAccess}
    {r base w : Nat} {sp : Space}
    (hc : kernel.code[d.site.pc]? = some ⟨none, .mem a⟩)
    (hru : a.rule = some .threadAccess) (hloc : a.locSpace? = some sp)
    (hb : a.addr.base = .reg base w) (hk : a.kind = .load) (hsem : a.sem = .weak)
    (hnc : a.nc = true) (hr : a.regs = [r])
    (hn : ∀ x bs y, rebuild 3 bs = .ok (.bits 32 y) →
      succ P L g d ⟨d.site.pc, .nc x bs⟩ = some (some (f y)))
    (hsub : d.el = 0) (hacc : d.acc = [])
    (hoff : ∀ p ∈ ixFacts P L g d.c d.site, p.1 ≠ r)
    (hq : writesTags ixQt d.site.pc [(r, .bits 32)] = true)
    (hok : ∀ y, (f y).el = 0 ∧ (f y).acc = [] ∧ (sites P L g).inv (f y) ∧
      TagPath kernel Assumptions.all L g (QT ixQt) (d.site.pc + 1)
        ((r, .bits 32 y) :: ixFacts P L g d.c d.site) (f y).site.pc
        (ixFacts P L g (f y).c (f y).site)) (e : Event) :
    (sites P L g).StepForQ (QT ixQt) (IxWf P) d e := by
  intro t u ins ht _ hcode hQ hw hf
  obtain rfl := Option.some.inj (hcode.symm.trans hc)
  obtain ⟨x, bs, rfl, rfl⟩ := indexRead hru hloc hb hk hsem hnc hf
  obtain ⟨y, hy⟩ := hw.nc x bs rfl
  obtain ⟨hpc, hsub0, hacc0, hfl, hregs⟩ := ht
  rw [hr, V5.Core.afterLoad_ok (hsub0.trans hsub) (hacc0.trans hacc) hy]
  let u := { setReg t r (.bits 32 y) with pc := t.pc + 1, sub := 0, acc := [] }
  have hu : u.pc = d.site.pc + 1 := congrArg (· + 1) hpc
  have htag : QT ixQt u := by
    refine tagsAfter hQ typed_nil hpc hu ?_ ?_ hq
    · intro r' tg ht
      by_cases he : r' = r
      · subst r'
        simp only [List.lookup, beq_self_eq_true, Option.some.injEq] at ht
        subst tg
        exact ⟨_, by simp [u, setReg], y, rfl⟩
      · simp [List.lookup, beq_eq_false_iff_ne.mpr he] at ht
    · intro r' hn
      have he : r' ≠ r := fun he => by subst r'; simp [List.lookup] at hn
      simp [u, setReg, Function.update_of_ne he]
  have hAt : At u (d.site.pc + 1) ((r, .bits 32 y) :: ixFacts P L g d.c d.site) :=
    ⟨hu, rfl, rfl, hfl, Function.update_self .., holds_update hregs hoff⟩
  obtain ⟨hs, ha, hi, hseg⟩ := hok y
  obtain ⟨t', hrun, hgood, hi', htags⟩ := landQ hAt htag hseg hi hs ha
  exact .inl ⟨f y, t', hn x bs y hy, hrun, hgood, hi', htags⟩

/-- **An element of an index pair** at site `s` (pc `pc`): the payload is a 32-bit word; after the
second element the state `nf` of the pair's two words by the segment `seg`, from the facts with the
words' registers `r0 r1` (the first word is the state's `w0`). -/
theorem pairQ {d : D} {nf : BitVec 64 → BitVec 64 → D} {a : MemAccess}
    {pc base w r0 r1 : Nat} {sp : Space}
    (hp : d.site.pc = pc) (hld : isLd d.site = true) (h2 : d.site.elems = 2)
    (hc : kernel.code[pc]? = some ⟨none, .mem a⟩) (_hl : (Op.mem a).isLocal = false)
    (hru : a.rule = some .threadAccess) (hloc : a.locSpace? = some sp)
    (hb : a.addr.base = .reg base w) (hk : a.kind = .load) (hsem : a.sem = .weak)
    (hnc : a.nc = true) (hregs : a.regs = [r0, r1]) (hr01 : r0 ≠ r1)
    (hoff : ∀ x ∈ ixLive pc, x ∉ a.regs)
    (hn : ∀ x bs, succ P L g d ⟨d.site.pc, .nc x bs⟩ = ncPair ⟨d.site.pc, .nc x bs⟩ d nf)
    (hn0 : ∀ y0 y1, (nf y0 y1).el = 0)
    (hq : writesTags ixQt pc [(r0, .bits 32), (r1, .bits 32)] = true)
    (seg : ∀ y, TagPath kernel Assumptions.all L g (QT ixQt) (pc + 1)
      ((r0, .bits 32 d.w0) :: (r1, .bits 32 y) :: ixFacts P L g d.c d.site)
      (nf d.w0 y).site.pc (ixFacts P L g (nf d.w0 y).c (nf d.w0 y).site)) (e : Event) :
    (sites P L g).StepForQ (QT ixQt) (IxWf P) d e := by
  have hi0 : ∀ y0 y1, (sites P L g).inv (nf y0 y1) := fun y0 y1 => by
    change (nf y0 y1).el < (nf y0 y1).site.elems
    rw [hn0]; exact IxSite.elems_pos _
  intro t u ins hat _ hcode hQ hw hf
  have hcert : kernel.code[d.site.pc]? = some ⟨none, .mem a⟩ := by rw [hp]; exact hc
  obtain rfl := Option.some.inj (hcode.symm.trans hcert)
  obtain ⟨x, bs, rfl, rfl⟩ := indexRead hru hloc hb hk hsem hnc hf
  obtain ⟨y, hy⟩ := hw.nc x bs rfl
  have hnext : succ P L g d ⟨d.site.pc, .nc x bs⟩ = some (some (ldNext d y nf)) :=
    (hn x bs).trans (by simp only [ncPair, hy])
  obtain ⟨hpc, hsub, hacc, hfault, hfacts⟩ := hat
  change t.sub = d.el at hsub
  by_cases hm : d.el + 1 < 2
  · have hm' : t.sub + 1 < a.regs.length := by rw [hsub, hregs]; exact hm
    have hu : afterLoad t a.regs bs =
        { t with sub := t.sub + 1, acc := t.acc ++ [.bits 32 y] } := by
      simp [afterLoad, hy, hm']
    obtain ⟨hn', ha, hi⟩ := ld_more (y := y) (nf := nf) hld h2 hm
    rw [hn'] at hnext
    rw [hu]
    refine .inl ⟨_, _, hnext, .refl, ⟨hpc, ?_, ?_, hfault, hfacts⟩, hi,
      tagsAtSamePc hQ rfl rfl⟩
    · exact congrArg (· + 1) hsub
    · exact (congrArg (· ++ [.bits 32 y]) hacc).trans ha.symm
  · have hn' := ld_last (y := y) (nf := nf) hm
    rw [hn'] at hnext
    have hzero : t.sub ≠ 0 := fun hz => hm (by rw [← hsub, hz]; decide)
    have hfirst : t.acc = [.bits 32 d.w0] := by
      obtain ⟨k, h⟩ : ∃ k, d.el = k + 1 := ⟨d.el - 1, by omega⟩
      rw [hacc]
      simp only [D.acc, h, hld, Bool.cond_true]
    let u := { setRegs t [r0, r1] [.bits 32 d.w0, .bits 32 y] with
      pc := t.pc + 1, sub := 0, acc := [] }
    have hu : afterLoad t a.regs bs = u := by simp [u, afterLoad, hy, hzero, hfirst, hregs]
    have hpc' : t.pc = pc := hpc.trans hp
    have hu' : u.pc = pc + 1 := congrArg (· + 1) hpc'
    have hFrame : ∀ j, j ≠ r0 → j ≠ r1 → u.regs j = t.regs j := by
      intro j h0 h1
      simp [u, setRegs, setReg, Function.update_of_ne h0, Function.update_of_ne h1]
    have h0 : u.regs r0 = some (.bits 32 d.w0) := by
      simp [u, setRegs, setReg, Function.update_of_ne hr01]
    have h1 : u.regs r1 = some (.bits 32 y) := by simp [u, setRegs, setReg]
    have hAt : At u (pc + 1)
        ((r0, .bits 32 d.w0) :: (r1, .bits 32 y) :: ixFacts P L g d.c d.site) := by
      refine ⟨hu', rfl, rfl, ?_, ⟨h0, h1, ?_⟩⟩
      · simpa only [u, setRegs, setReg] using hfault
      · refine holds_of_pointwise fun j hj => ?_
        have hne := hoff j (hp ▸ hj)
        rw [hregs, List.mem_cons, List.mem_singleton, not_or] at hne
        rw [hFrame j hne.1 hne.2]
        exact holds_mem hfacts (mem_factsFrom hj)
    have htags : QT ixQt u := by
      refine tagsAfter hQ typed_nil hpc' hu' ?_ ?_ hq
      · intro j tg h
        by_cases h0' : j = r0
        · subst j
          simp only [List.lookup, beq_self_eq_true, Option.some.injEq] at h
          subst tg
          exact ⟨_, h0, d.w0, rfl⟩
        · by_cases h1' : j = r1
          · subst j
            simp only [List.lookup, beq_eq_false_iff_ne.mpr h0', beq_self_eq_true,
              Option.some.injEq] at h
            subst tg
            exact ⟨_, h1, y, rfl⟩
          · simp [List.lookup, beq_eq_false_iff_ne.mpr h0', beq_eq_false_iff_ne.mpr h1'] at h
      · intro j h
        have h0' : j ≠ r0 := fun he => by subst j; simp [List.lookup] at h
        have h1' : j ≠ r1 := fun he => by
          subst j
          simp [List.lookup, beq_eq_false_iff_ne.mpr h0'] at h
        exact hFrame j h0' h1'
    obtain ⟨t', hp', hgood, hi', htag⟩ := landQ
      hAt htags (seg y) (hi0 _ _) (hn0 _ _) (by simp only [D.acc, hn0])
    rw [hu]
    exact .inl ⟨_, t', hnext, hp', hgood, hi', htag⟩

/-- **An element of a coordinate pair's store**: after the second, the state `n` by the segment
`seg`. -/
theorem stQ {d n : D} {a : MemAccess} {pc : Nat} (hp : d.site.pc = pc)
    (hld : isLd d.site = false) (h2 : d.site.elems = 2)
    (hc : kernel.code[pc]? = some ⟨none, .mem a⟩) (hst : a.kind = .store)
    (hlen : a.srcs.length = 2)
    (hn : ∀ e, succ P L g d e = some (some (stNext d n))) (hn0 : n.el = 0)
    (hna : isLd n.site = false) (hq : writesTags ixQt pc [] = true)
    (seg : TagPath kernel Assumptions.all L g (QT ixQt) (pc + 1) (ixFacts P L g d.c d.site)
      n.site.pc (ixFacts P L g n.c n.site)) (e : Event) :
    (sites P L g).StepForQ (QT ixQt) (IxWf P) d e := by
  have hacc : ∀ x : D, isLd x.site = false → D.acc x = [] := fun x hx => by
    unfold D.acc; split <;> simp only [hx, Bool.cond_false]
  intro t u ins hat hinv hc' hq' hw hf
  refine vstQ (qt := ixQt) (ex := []) (Wf := IxWf P) (dn := stNext d n)
    (by show kernel.code[d.site.pc]? = _; rw [hp]; exact hc) hst hn (hacc d hld)
    (fun hm => ?_) (fun _ _ => typed_nil)
    (by show writesTags ixQt d.site.pc _ = _; rw [hp]; exact hq) (fun hm => ?_) e
    ins hat hinv hc' hq' hw hf
  · have h : d.el + 1 < 2 := by rw [hlen] at hm; exact hm
    have he : stNext d n = { d with el := d.el + 1, ac := [] } := ite_eq_left h
    rw [he]
    exact ⟨rfl, rfl, hacc { d with el := d.el + 1, ac := [] } hld, rfl,
      by show d.el + 1 < d.site.elems; rw [h2]; exact h⟩
  · have h : ¬ d.el + 1 < 2 := by rw [hlen] at hm; exact hm
    have he : stNext d n = n := ite_eq_right h
    rw [he]
    refine ⟨hn0, hacc n hna, ?_, ?_⟩
    · change n.el < n.site.elems; rw [hn0]; exact IxSite.elems_pos _
    · change TagPath _ _ _ _ _ (d.site.pc + 1) _ _ _; rw [hp]; exact seg

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Index

end

section

public section

/-! # The index warp's strict steps: the main loop

`stepQ_wA` .. `stepQ_arrA`: the strict obligations of the main loop's wait, the two data
shuffles, the coordinate pair's store, the validity byte and the arrival, as the `stepAt_*` of
`Index/StepsMain.lean`. -/

/-! # The index warp's strict steps: the lengths and the first pairs

`stepQ_lenA`, `stepQ_lenB`, `stepQ_pre`, `stepQ_pf`: the strict obligations
under `IxWf P` for the two length loads and the main loop's first and
following pair loads, as the UB-tolerant `stepAt_*` of `Index/StepsLen.lean`, `Index/StepsMain.lean`
with the walks' strict versions. -/

/-! # The strict parameter prefix of the index warp (continued)

`qw_entry`: `ixw_entry` (`Lib/IndexEntry.lean`) as a strict segment under `QT ixQt`: from pc 2332
with the entry registers to the first event. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Index
open PTX PTX.Proof
open PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Word
open PTX.V5.Cert (VTag EnvTyped)

set_option maxRecDepth 100000

variable {P : Params} {L : Launch} {m : Mem0} {g : Nat}

set_option hygiene false in
/-- An `ld.param` at code lemma `c` (field at `off` of `n` bytes into `d`), the facts before it
the table's at `pc`. -/
local macro "ldpq_at " pc:term:max c:term:max ty:term:max off:term:max d:term:max n:term:max
    x:term:max : tactic => `(tactic| (
  refine TagPath.comp (b := $pc) (G := factsFrom (ixLive $pc) (ixVal P L g (ixCtl0 P)))
    (by ixq_seg) ?_
  refine ix_ldpQ (ty := $ty) (off := $off) (d := $d) (n := $n) (x := $x) hp hP $c (by decide)
    (by decide) (by decide) (by simp [p0fields])
    (mem_factsFrom_eq (show 2991 ∈ ixLive $pc by decide +kernel) rfl)
    (by rw [factsFrom_keys]; decide +kernel) (by decide +kernel) (by decide +kernel)
    (by omega) (by omega) ?_))

/-- The prefix from the extra array's strides to the first length pointer's test
(pcs 2345–2356). -/
theorem qw_params1 (hp : Pre P L m) (hP : Plain L g) :
    TagPath kernel Assumptions.all L g (QT ixQt) 2345
      (factsFrom (ixLive 2345) (ixVal P L g (ixCtl0 P)))
      2357 (factsFrom (ixLive 2357) (ixVal P L g (ixCtl0 P))) := by
  refine ix_ldpQ (ty := .int .b 64) (off := 136) (d := 3012) (n := 8) (x := P.extraIndicesBase)
    hp hP (mla_code% 2345) (by decide) (by decide) (by decide) (by simp [p0fields])
    (mem_factsFrom_eq (show 2991 ∈ ixLive 2345 by decide +kernel) rfl)
    (by rw [factsFrom_keys]; decide +kernel) (by decide +kernel) (by decide +kernel)
    (by omega) (by omega) ?_
  refine TagPath.comp (b := 2346) (G := factsFrom (ixLive 2346) (ixVal P L g (ixCtl0 P)))
    (by ixq_seg) ?_
  refine ix_ldp2Q (d1 := 494) (d2 := 561) (x := P.s_q * P.extra_topk) (y := P.extra_topk) hp hP
    (mla_code% 2346) (by decide) (by decide) (by simp [p0fields]) (by simp [p0fields])
    (mem_factsFrom_eq (show 2991 ∈ ixLive 2346 by decide +kernel) rfl)
    (by rw [factsFrom_keys]; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by omega) (by omega) ?_
  refine TagPath.comp (b := 2349) (G := factsFrom (ixLive 2349) (ixVal P L g (ixCtl0 P)))
    (by ixq_seg) ?_
  refine ix_ldp497 hp hP (mem_factsFrom_eq (show 2991 ∈ ixLive 2349 by decide +kernel) rfl)
    (by rw [factsFrom_keys]; decide +kernel) ?_
  refine TagPath.comp (b := 2355) (G := factsFrom (ixLive 2355) (ixVal P L g (ixCtl0 P)))
    (by ixq_seg) ?_
  ldpq_at 2355 (mla_code% 2355) (.int .b 32) 116 502 4 P.extraPage
  ixq_seg

/-- A taken branch to the exit (pc 3611): the exit's registers are among the live ones. -/
theorem qw_exit (c : IxCtl) :
    TagPath kernel Assumptions.all L g (QT ixQt) 3611 (factsFrom (ixLive 2334) (ixVal P L g c))
      3611 (factsFrom (ixLive 3611) (ixVal P L g c)) := by
  refine TagPath.of_seg (n := 0) (Seg.weaken_end (Seg.refl 3611 _) fun R hR => ?_)
    fun ht _ _ hu => ?_
  · refine holds_of_pointwise fun r hr => ?_
    have hm : r ∈ ixLive 2334 := by
      have : ∀ r ∈ ixLive 3611, r ∈ ixLive 2334 := by decide +kernel
      exact this r hr
    rw [holds_mem hR (mem_factsFrom hm)]
  · intro r tg h
    simp [hu.1, show ixQt 3611 = [] by decide +kernel] at h

/-- The prefix inside the batch up to the first length pointer's test (pcs 2335–2356). -/
theorem qw_params (hp : Pre P L m) (hP : Plain L g) :
    TagPath kernel Assumptions.all L g (QT ixQt) 2335
      (factsFrom (ixLive 2335) (ixVal P L g (ixCtl0 P)))
      2357 (factsFrom (ixLive 2357) (ixVal P L g (ixCtl0 P))) := by
  ldpq_at 2335 (mla_code% 2335) (.int .b 32) 164 490 4 P.blockStride
  ldpq_at 2336 (mla_code% 2336) (.int .b 32) 200 491 4 P.extraBlockStride
  ldpq_at 2337 (mla_code% 2337) (.int .b 64) 80 3009 8 (P.topkLenBase.getD 0)
  ldpq_at 2338 (mla_code% 2338) (.int .b 32) 40 2968 4 P.topk
  ldpq_at 2339 (mla_code% 2339) (.int .b 64) 144 3010 8 (P.extraTopkLenBase.getD 0)
  ldpq_at 2340 (mla_code% 2340) (.int .b 32) 120 2969 4 P.extra_topk
  ldpq_at 2341 (mla_code% 2341) (.int .b 64) 72 3011 8 P.indicesBase
  ldpq_at 2342 (mla_code% 2342) (.int .b 32) 172 492 4 (P.s_q * P.topk)
  ldpq_at 2343 (mla_code% 2343) (.int .b 32) 176 560 4 P.topk
  refine TagPath.comp (b := 2345) (G := factsFrom (ixLive 2345) (ixVal P L g (ixCtl0 P)))
    (by ixq_seg) (qw_params1 hp hP)

/-- The first length pointer null, the second's test (pcs 2357–2366). -/
theorem qw_nullA (hP : Plain L g) (hA : eqz64 (pw8 (P.topkLenBase.getD 0)) = true) :
    TagPath kernel Assumptions.all L g (QT ixQt) 2357
      (factsFrom (ixLive 2357) (ixVal P L g (ixCtl0 P)))
      (ixAfterA P (ixCtl0 P)).1.pc
      (ixFacts P L g (ixAfterA P (ixCtl0 P)).2 (ixAfterA P (ixCtl0 P)).1) := by
  refine typedSelectFact (r := 15) (x := .pred (eqz64 (pw8 (P.topkLenBase.getD 0))))
    (mem_factsFrom_eq (show 15 ∈ ixLive 2357 by decide +kernel) rfl) ?_
  ixq_bra (mla_code% 2357) with hA
  cases hB : eqz64 (pw8 (P.extraTopkLenBase.getD 0))
  · rw [show ixAfterA P (ixCtl0 P) = (.lenB, ixCtl0 P) by unfold ixAfterA; rw [hB]; rfl]
    ixq_br 2362 16 (eqz64 (pw8 (P.extraTopkLenBase.getD 0))) (ixCtl0 P) (mla_code% 2362) with hB
    ixq_seg
  · rw [show ixAfterA P (ixCtl0 P) = ixLens (ixCtl0 P) by unfold ixAfterA; rw [hB]; rfl]
    ixq_br 2362 16 (eqz64 (pw8 (P.extraTopkLenBase.getD 0))) (ixCtl0 P) (mla_code% 2362) with hB
    exact TagPath.comp (b := 2366) (G := factsFrom (ixLive 2366) (ixVal P L g (ixCtl0 P)))
      (by ixq_seg) (qw_lens hP _)

/-- Inside the batch (pcs 2335–2360). -/
theorem qw_batch (hp : Pre P L m) (hP : Plain L g)
    (hb : scmp .ge .s (r2W L g) (pw P.b) = false) :
    TagPath kernel Assumptions.all L g (QT ixQt) 2335
      (factsFrom (ixLive 2335) (ixVal P L g (ixCtl0 P)))
      (ixFirst P L g).1.pc (ixFacts P L g (ixFirst P L g).2 (ixFirst P L g).1) := by
  refine TagPath.comp (qw_params hp hP) ?_
  cases hA : eqz64 (pw8 (P.topkLenBase.getD 0))
  · rw [show ixFirst P L g = (.lenA, ixCtl0 P) by unfold ixFirst; dsimp only; rw [hb, hA]; rfl]
    refine typedSelectFact (r := 15) (x := .pred (eqz64 (pw8 (P.topkLenBase.getD 0))))
      (mem_factsFrom_eq (show 15 ∈ ixLive 2357 by decide +kernel) rfl) ?_
    ixq_bra (mla_code% 2357) with hA
    ixq_seg
  · rw [show ixFirst P L g = ixAfterA P (ixCtl0 P) by
      unfold ixFirst; dsimp only; rw [hb, hA]; rfl]
    exact qw_nullA hP hA

/-- The prefix from the batch's load (pcs 2332–2334). -/
theorem qw_entry0 (hp : Pre P L m) (hP : Plain L g) :
    TagPath kernel Assumptions.all L g (QT ixQt) 2332
      (factsFrom (ixLive 2332) (ixVal P L g (ixCtl0 P)))
      (ixFirst P L g).1.pc (ixFacts P L g (ixFirst P L g).2 (ixFirst P L g).1) := by
  ldpq_at 2332 (PTX.V5.Cert.codeTable_at Paths4.path_entry_267_ok (i := 0) rfl)
    (.int .b 32) 0 Regs.reg_param_22 4 P.b
  cases hb : scmp .ge .s (r2W L g) (pw P.b)
  · ixq_br 2334 14 (scmp .ge .s (r2W L g) (pw P.b)) (ixCtl0 P)
      (PTX.V5.Cert.codeTable_at Paths4.path_entry_267_ok (i := 2) rfl) with hb
    exact TagPath.comp (b := 2335) (G := factsFrom (ixLive 2335) (ixVal P L g (ixCtl0 P)))
      (by ixq_seg) (qw_batch hp hP hb)
  · rw [show ixFirst P L g = (.exit, ixCtl0 P) by unfold ixFirst; dsimp only; rw [hb]; rfl]
    ixq_br 2334 14 (scmp .ge .s (r2W L g) (pw P.b)) (ixCtl0 P)
      (PTX.V5.Cert.codeTable_at Paths4.path_entry_267_ok (i := 2) rfl) with hb
    exact qw_exit _

/-- **The index warp's strict parameter prefix**: from pc 2332 with the entry registers to its
first event. -/
theorem qw_entry (hp : Pre P L m) (hP : Plain L g) :
    TagPath kernel Assumptions.all L g (QT ixQt) 2332 (factsFrom ixEntryRegs (entryVal L g))
      (ixFirst P L g).1.pc (ixFacts P L g (ixFirst P L g).2 (ixFirst P L g).1) := by
  refine TagPath.comp (TagPath.of_seg (n := 0) (Seg.weaken_end (Seg.refl 2332 _) ix_entry_facts)
    fun ht _ _ hu => ?_) (qw_entry0 hp hP)
  intro r tg h
  simp [hu.1, ixQt_entry] at h

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Index

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Index
open PTX PTX.Proof
open PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Word
open PTX.V5.Cert (VTag EnvTyped)

set_option maxRecDepth 100000

variable {P : Params} {L : Launch} {g : Nat}

/-- After the first length `x` (pcs 2361–2365). -/
theorem qlenA_seg (hP : Plain L g) (c : IxCtl) (x : BitVec 64) :
    TagPath kernel Assumptions.all L g (QT ixQt) 2361 ((2968, .bits 32 x) :: ixFacts P L g c .lenA)
      (ixAfterA P { c with l0 := x }).1.pc
      (ixFacts P L g (ixAfterA P { c with l0 := x }).2 (ixAfterA P { c with l0 := x }).1) := by
  cases hz : eqz64 (pw8 (P.extraTopkLenBase.getD 0))
  · rw [show ixAfterA P { c with l0 := x } = (.lenB, { c with l0 := x }) by
      unfold ixAfterA; rw [hz]; rfl]
    ixq_br 2362 16 (eqz64 (pw8 (P.extraTopkLenBase.getD 0))) { c with l0 := x } (mla_code% 2362)
      with hz
    ixq_seg
  · rw [show ixAfterA P { c with l0 := x } = ixLens { c with l0 := x } by
      unfold ixAfterA; rw [hz]; rfl]
    ixq_br 2362 16 (eqz64 (pw8 (P.extraTopkLenBase.getD 0))) { c with l0 := x } (mla_code% 2362)
      with hz
    exact TagPath.comp (b := 2366) (G := factsFrom (ixLive 2366) (ixVal P L g { c with l0 := x }))
      (by ixq_seg) (qw_lens hP _)

/-- After the second length `x` (pcs 2366 on). -/
theorem qlenB_seg (hP : Plain L g) (c : IxCtl) (x : BitVec 64) :
    TagPath kernel Assumptions.all L g (QT ixQt) 2366 ((2969, .bits 32 x) :: ixFacts P L g c .lenB)
      (ixLens { c with l1 := x }).1.pc
      (ixFacts P L g (ixLens { c with l1 := x }).2 (ixLens { c with l1 := x }).1) :=
  TagPath.comp (segq_weaken fun R hR => lenB_facts c x R hR) (qw_lens hP _)

theorem stepQ_lenA (hP : Plain L g) (d : D) (hs : d.site = .lenA) (e : Event) :
    (sites P L g).StepForQ (QT ixQt) (IxWf P) d e := by
  ixq_site
  intro t u ins hat hinv hc hq hw hf
  refine lenQ
    (d := ⟨.lenA, 0, ac, c⟩) (f := fun x => ofC (ixAfterA P { c with l0 := x }))
    (mla_code% 2360) rfl rfl rfl rfl rfl rfl rfl (fun x bs y hy => ?_) rfl rfl
    (not_mem_factsFrom (live := ixLive 2360) (by decide +kernel))
    (by show writesTags ixQt 2360 _ = _; decide +kernel)
    (fun x => ⟨rfl, rfl, inv_ofC (P := P) (L := L) (g := g) _, qlenA_seg hP c x⟩) e
    ins hat hinv hc hq hw hf
  show succ P L g ⟨.lenA, 0, ac, c⟩ ⟨2360, .nc x bs⟩ = _
  simp only [succ, lenNext, ncWordNext, hy]

theorem stepQ_lenB (hP : Plain L g) (d : D) (hs : d.site = .lenB) (e : Event) :
    (sites P L g).StepForQ (QT ixQt) (IxWf P) d e := by
  ixq_site
  intro t u ins hat hinv hc hq hw hf
  refine lenQ
    (d := ⟨.lenB, 0, ac, c⟩) (f := fun x => ofC (ixLens { c with l1 := x }))
    (mla_code% 2365) rfl rfl rfl rfl rfl rfl rfl (fun x bs y hy => ?_) rfl rfl
    (not_mem_factsFrom (live := ixLive 2365) (by decide +kernel))
    (by show writesTags ixQt 2365 _ = _; decide +kernel)
    (fun x => ⟨rfl, rfl, inv_ofC (P := P) (L := L) (g := g) _, qlenB_seg hP c x⟩) e
    ins hat hinv hc hq hw hf
  show succ P L g ⟨.lenB, 0, ac, c⟩ ⟨2365, .nc x bs⟩ = _
  simp only [succ, lenNext, ncWordNext, hy]

theorem stepQ_pre (hP : Plain L g) (d : D) (hs : d.site = .pre) (hi : IxInv P d) (e : Event) :
    (sites P L g).StepForQ (QT ixQt) (IxWf P) d e := by
  obtain ⟨s, el, ac, c⟩ := d
  dsimp only at hs; subst hs
  exact pairQ (nf := fun y0 y1 => ofC (afterPre P L g { c with m0 := y0, m1 := y1 }))
    (pc := 2403) (r0 := 2974) (r1 := 2973) rfl rfl rfl Shard4.code_load_37 rfl rfl rfl rfl rfl rfl
    rfl rfl (by decide) (by decide +kernel) (fun _ _ => rfl) (fun _ _ => rfl)
    (by decide +kernel) (fun y => qk_entry hP c (D.w0 ⟨_, el, ac, c⟩) y) e

theorem stepQ_pf (hP : Plain L g) (d : D) (hs : d.site = .pf) (hi : IxInv P d) (e : Event) :
    (sites P L g).StepForQ (QT ixQt) (IxWf P) d e := by
  obtain ⟨s, el, ac, c⟩ := d
  dsimp only at hs; subst hs
  refine pairQ (nf := fun y0 y1 => ofC (.wA, { c with n0 := y0, n1 := y1 })) (pc := 2429)
    (r0 := 2976) (r1 := 2975) rfl rfl rfl Shard4.code_load_38 rfl rfl rfl rfl rfl rfl rfl rfl
    (by decide) (by decide +kernel) (fun _ _ => rfl) (fun _ _ => rfl) (by decide +kernel)
    (fun y => ?_) e
  exact TagPath.comp (b := 2432)
    (G := factsFrom (ixLive 2432)
      (ixVal P L g { c with n0 := D.w0 ⟨_, el, ac, c⟩, n1 := y })) (by ixq_seg) (qk_head hP _)

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Index

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Index
open PTX PTX.Proof
open PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Word
open PTX.V5.Cert (VTag EnvTyped)

set_option maxRecDepth 100000

variable {P : Params} {L : Launch} {g : Nat}

theorem stepQ_wA (hP : Plain L g) (d : D) (hs : d.site = .wA) (e : Event) :
    (sites P L g).StepForQ (QT ixQt) (IxWf P) d e := by
  ixq_site
  exact pollQ (s := .sA1) (pc := 2446) rfl Shard4.code_mbarWait_11 (mla_code% 2447) (mla_code% 2448)
    (by decide +kernel) rfl (fun m q ok sc' => by cases ok <;> rfl) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (qk_val hP c) e

theorem stepQ_sA1 (hP : Plain L g) (d : D) (hs : d.site = .sA1) (e : Event) :
    (sites P L g).StepForQ (QT ixQt) (IxWf P) d e := by
  ixq_site
  intro t u ins hat hinv hc hq hw hf
  refine shflRecvQ (qt := ixQt) (ex := []) (Wf := IxWf P)
    (d := ⟨.sA1, 0, ac, c⟩) (dn := fun y => ⟨.sA2, 0, ac, { c with rv1 := .bits 32 y }⟩)
    Shard4.code_shfl_3
    (not_mem_factsFrom (live := ixLive 2464) (by decide +kernel))
    (not_mem_factsFrom (live := ixLive 2464) (by decide +kernel)) (by decide)
    (fun e he => he.shfl) (fun _ _ _ _ _ _ => rfl) rfl rfl (fun _ => rfl) (fun _ => rfl)
    (fun _ => IxSite.elems_pos _) (fun _ _ => typed_nil)
    (by show writesTags ixQt 2464 _ = _; decide +kernel)
    (fun _ _ => by ixq_seg) e ins hat hinv hc hq hw hf

theorem stepQ_sA2 (hP : Plain L g) (d : D) (hs : d.site = .sA2) (e : Event) :
    (sites P L g).StepForQ (QT ixQt) (IxWf P) d e := by
  ixq_site
  intro t u ins hat hinv hc hq hw hf
  refine shflRecvQ (qt := ixQt) (ex := []) (Wf := IxWf P)
    (d := ⟨.sA2, 0, ac, c⟩) (dn := fun y => ⟨.stA, 0, ac, { c with rv2 := .bits 32 y }⟩)
    Shard4.code_shfl_4
    (not_mem_factsFrom (live := ixLive 2467) (by decide +kernel))
    (not_mem_factsFrom (live := ixLive 2467) (by decide +kernel)) (by decide)
    (fun e he => he.shfl) (fun _ _ _ _ _ _ => rfl) rfl rfl (fun _ => rfl) (fun _ => rfl)
    (fun _ => IxSite.elems_pos _) (fun _ _ => typed_nil)
    (by show writesTags ixQt 2467 _ = _; decide +kernel)
    (fun _ _ => by ixq_seg) e ins hat hinv hc hq hw hf

/-- After the coordinate pair: the validity byte or the arrival, by the lane's test. -/
theorem qstA_seg (hP : Plain L g) (c : IxCtl) :
    TagPath kernel Assumptions.all L g (QT ixQt) 2472 (ixFacts P L g c .stA)
      (afterSt L g .bA .arrA).pc (ixFacts P L g c (afterSt L g .bA .arrA)) := by
  cases hk : ixSkipB L g
  · rw [show afterSt L g .bA .arrA = .bA by unfold afterSt; rw [hk]; rfl]
    ixq_br 2472 20 (ixSkipB L g) c (mla_code% 2472) with hk
    ixq_seg
  · rw [show afterSt L g .bA .arrA = .arrA by unfold afterSt; rw [hk]; rfl]
    ixq_br 2472 20 (ixSkipB L g) c (mla_code% 2472) with hk
    ixq_seg

theorem stepQ_stA (hP : Plain L g) (d : D) (hs : d.site = .stA) (e : Event) :
    (sites P L g).StepForQ (QT ixQt) (IxWf P) d e := by
  obtain ⟨s, el, ac, c⟩ := d
  dsimp only at hs; subst hs
  exact stQ (n := ofC (afterSt L g .bA .arrA, c)) (pc := 2471) rfl rfl rfl Shard4.code_store_47
    rfl rfl (fun _ => rfl) rfl (by unfold afterSt; split <;> rfl) (by decide +kernel)
    (qstA_seg hP c) e

theorem stepQ_bA (hP : Plain L g) (d : D) (hs : d.site = .bA) (e : Event) :
    (sites P L g).StepForQ (QT ixQt) (IxWf P) d e := by
  ixq_site
  intro t u ins hat hinv hc hq hw hf
  refine scalarStoreQ (qt := ixQt) (ex := []) (Wf := IxWf P)
    (d := ⟨.bA, 0, ac, c⟩) (dn := ⟨.arrA, 0, ac, c⟩) Shard4.code_store_48 rfl rfl (fun _ => rfl)
    rfl rfl rfl rfl (IxSite.elems_pos _) (fun _ _ => typed_nil)
    (by show writesTags ixQt 2474 _ = _; decide +kernel) (by ixq_seg) e
    ins hat hinv hc hq hw hf

theorem stepQ_arrA (hP : Plain L g) (d : D) (hs : d.site = .arrA) (e : Event) :
    (sites P L g).StepForQ (QT ixQt) (IxWf P) d e := by
  ixq_site
  intro t u ins hat hinv hc hq hw hf
  refine advanceQ (qt := ixQt) (ex := []) (Wf := IxWf P)
    (d := ⟨.arrA, 0, ac, c⟩) (dn := ofC (mainEnd c)) Shard4.code_mbarArrive_6
    (fun hf => mbarArriveContinues hf) (fun _ => rfl) rfl rfl rfl rfl
    (IxSite.elems_pos _) (fun _ _ => typed_nil)
    (by show writesTags ixQt 2476 _ = _; decide +kernel) (qk_endA hP c) e
    ins hat hinv hc hq hw hf

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Index

end

end

section

open scoped PTX.Kernels.FlashMlaSparseDecodeH64.Proof.CertLookup

public section

/-! # Every state of the index warp steps strictly

`Index.stepQ`: the strict V5 site step under the tag invariant and `IxWf P`
of every state of the index machine that satisfies `IxInv`, by its site. -/

/-! # The index warp's strict steps: the extra loop and the end

`stepQ_xpre` .. `stepQ_exit`: the strict obligations of the extra cache's first pair (whose
`div.u32` by the page size is defined: `ix_hz`), the extra loop's wait, shuffles, stores,
arrival, and the barrier and the return, as the `stepAt_*` of `Index/StepsExtra.lean`. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Index
open PTX PTX.Proof
open PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Word
open PTX.V5.Cert (VTag EnvTyped)

set_option maxRecDepth 100000

variable {P : Params} {L : Launch} {m : Mem0} {g : Nat}

theorem stepQ_xpre (hp : Pre P L m) (hP : Plain L g) (d : D) (hs : d.site = .xpre)
    (hi : IxInv P d) (e : Event) : (sites P L g).StepForQ (QT ixQt) (IxWf P) d e := by
  have hz := ix_hz hp hs hi
  obtain ⟨s, el, ac, c⟩ := d
  dsimp only at hs; subst hs
  intro t u ins hat hinv hc hq hw hf
  exact pairQ (nf := fun y0 y1 => ofC (afterXpre L g { c with e0 := y0, e1 := y1 }))
    (pc := 2501) (r0 := 2982) (r1 := 2981) rfl rfl rfl Shard4.code_load_39 rfl rfl rfl rfl rfl rfl
    rfl rfl (by decide) (by decide +kernel) (fun _ _ => rfl) (fun _ _ => rfl)
    (by decide +kernel) (fun y => qk_xentry hP c (D.w0 ⟨_, el, ac, c⟩) y hz) e ins hat hinv hc hq
    hw hf

theorem stepQ_xpf (hP : Plain L g) (d : D) (hs : d.site = .xpf) (hi : IxInv P d) (e : Event) :
    (sites P L g).StepForQ (QT ixQt) (IxWf P) d e := by
  obtain ⟨s, el, ac, c⟩ := d
  dsimp only at hs; subst hs
  refine pairQ (nf := fun y0 y1 => ofC (.wB, { c with f0 := y0, f1 := y1 })) (pc := 2517)
    (r0 := 2984) (r1 := 2983) rfl rfl rfl Shard4.code_load_40 rfl rfl rfl rfl rfl rfl rfl rfl
    (by decide) (by decide +kernel) (fun _ _ => rfl) (fun _ _ => rfl) (by decide +kernel)
    (fun y => ?_) e
  exact TagPath.comp (b := 2520)
    (G := factsFrom (ixLive 2520)
      (ixVal P L g { c with f0 := D.w0 ⟨_, el, ac, c⟩, f1 := y })) (by ixq_seg) (qk_xhead hP _)

theorem stepQ_wB (hP : Plain L g) (d : D) (hs : d.site = .wB) (e : Event) :
    (sites P L g).StepForQ (QT ixQt) (IxWf P) d e := by
  ixq_site
  exact pollQ (s := .sB1) (pc := 2534) rfl Shard4.code_mbarWait_12
    (PTX.V5.Cert.codeTable_getElem? Paths4.path_mbarWait_12_branch_ok (List.mem_cons_self ..))
    (PTX.V5.Cert.codeTable_getElem? Paths4.path_entry_295_ok (List.mem_cons_self ..))
    (by decide +kernel) rfl (fun m q ok sc' => by cases ok <;> rfl) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (qk_xval hP c) e

theorem stepQ_sB1 (hP : Plain L g) (d : D) (hs : d.site = .sB1) (e : Event) :
    (sites P L g).StepForQ (QT ixQt) (IxWf P) d e := by
  ixq_site
  intro t u ins hat hinv hc hq hw hf
  refine shflRecvQ (qt := ixQt) (ex := []) (Wf := IxWf P)
    (d := ⟨.sB1, 0, ac, c⟩) (dn := fun y => ⟨.sB2, 0, ac, { c with rv1 := .bits 32 y }⟩)
    Shard4.code_shfl_5
    (not_mem_factsFrom (live := ixLive 2553) (by decide +kernel))
    (not_mem_factsFrom (live := ixLive 2553) (by decide +kernel)) (by decide)
    (fun e he => he.shfl) (fun _ _ _ _ _ _ => rfl) rfl rfl (fun _ => rfl) (fun _ => rfl)
    (fun _ => IxSite.elems_pos _) (fun _ _ => typed_nil)
    (by show writesTags ixQt 2553 _ = _; decide +kernel)
    (fun _ _ => by ixq_seg) e ins hat hinv hc hq hw hf

theorem stepQ_sB2 (hP : Plain L g) (d : D) (hs : d.site = .sB2) (e : Event) :
    (sites P L g).StepForQ (QT ixQt) (IxWf P) d e := by
  ixq_site
  intro t u ins hat hinv hc hq hw hf
  refine shflRecvQ (qt := ixQt) (ex := []) (Wf := IxWf P)
    (d := ⟨.sB2, 0, ac, c⟩) (dn := fun y => ⟨.stB, 0, ac, { c with rv2 := .bits 32 y }⟩)
    Shard4.code_shfl_6
    (not_mem_factsFrom (live := ixLive 2556) (by decide +kernel))
    (not_mem_factsFrom (live := ixLive 2556) (by decide +kernel)) (by decide)
    (fun e he => he.shfl) (fun _ _ _ _ _ _ => rfl) rfl rfl (fun _ => rfl) (fun _ => rfl)
    (fun _ => IxSite.elems_pos _) (fun _ _ => typed_nil)
    (by show writesTags ixQt 2556 _ = _; decide +kernel)
    (fun _ _ => by ixq_seg) e ins hat hinv hc hq hw hf

/-- After the coordinate pair: the validity byte or the arrival, by the lane's test. -/
theorem qstB_seg (hP : Plain L g) (c : IxCtl) :
    TagPath kernel Assumptions.all L g (QT ixQt) 2561 (ixFacts P L g c .stB)
      (afterSt L g .bB .arrB).pc (ixFacts P L g c (afterSt L g .bB .arrB)) := by
  cases hk : ixSkipB L g
  · rw [show afterSt L g .bB .arrB = .bB by unfold afterSt; rw [hk]; rfl]
    ixq_br 2561 35 (ixSkipB L g) c extraStoreBranchCode with hk
    ixq_seg
  · rw [show afterSt L g .bB .arrB = .arrB by unfold afterSt; rw [hk]; rfl]
    ixq_br 2561 35 (ixSkipB L g) c extraStoreBranchCode with hk
    ixq_seg

theorem stepQ_stB (hP : Plain L g) (d : D) (hs : d.site = .stB) (e : Event) :
    (sites P L g).StepForQ (QT ixQt) (IxWf P) d e := by
  obtain ⟨s, el, ac, c⟩ := d
  dsimp only at hs; subst hs
  exact stQ (n := ofC (afterSt L g .bB .arrB, c)) (pc := 2560) rfl rfl rfl Shard5.code_store_49
    rfl rfl (fun _ => rfl) rfl (by unfold afterSt; split <;> rfl) (by decide +kernel)
    (qstB_seg hP c) e

theorem stepQ_bB (hP : Plain L g) (d : D) (hs : d.site = .bB) (e : Event) :
    (sites P L g).StepForQ (QT ixQt) (IxWf P) d e := by
  ixq_site
  intro t u ins hat hinv hc hq hw hf
  refine scalarStoreQ (qt := ixQt) (ex := []) (Wf := IxWf P)
    (d := ⟨.bB, 0, ac, c⟩) (dn := ⟨.arrB, 0, ac, c⟩)
    Shard5.code_store_50 rfl rfl (fun _ => rfl)
    rfl rfl rfl rfl (IxSite.elems_pos _) (fun _ _ => typed_nil)
    (by show writesTags ixQt 2563 _ = _; decide +kernel) (by ixq_seg) e
    ins hat hinv hc hq hw hf

theorem stepQ_arrB (hP : Plain L g) (d : D) (hs : d.site = .arrB) (e : Event) :
    (sites P L g).StepForQ (QT ixQt) (IxWf P) d e := by
  ixq_site
  intro t u ins hat hinv hc hq hw hf
  refine advanceQ (qt := ixQt) (ex := []) (Wf := IxWf P)
    (d := ⟨.arrB, 0, ac, c⟩) (dn := ofC (xEnd c)) Shard5.code_mbarArrive_7
    (fun hf => mbarArriveContinues hf) (fun _ => rfl) rfl rfl rfl rfl
    (IxSite.elems_pos _) (fun _ _ => typed_nil)
    (by show writesTags ixQt 2565 _ = _; decide +kernel) (qk_endB hP c) e
    ins hat hinv hc hq hw hf

/-- The return's table is among the barrier's live registers. -/
theorem stepQ_bar (d : D) (hs : d.site = .bar) (e : Event) :
    (sites P L g).StepForQ (QT ixQt) (IxWf P) d e := by
  ixq_site
  intro t u ins hat _ hc _ _ hf
  obtain ⟨hr, hv⟩ := barContinuation hat hc hf
  refine .inl ⟨⟨.exit, 0, ac, c⟩, _, rfl, hr, hv, IxSite.elems_pos _, ?_⟩
  change EnvTyped (ixQt 3611) _
  rw [show ixQt 3611 = [] by decide +kernel]
  exact typed_nil

/-- The return ends the thread: no step reaches a state. -/
theorem stepQ_exit (d : D) (hs : d.site = .exit) (e : Event) :
    (sites P L g).StepForQ (QT ixQt) (IxWf P) d e := by
  have hp : (sites P L g).pc d = 3611 := by show d.site.pc = 3611; rw [hs]; rfl
  intro t u ins _ _ hc _ _ hf
  exact (ReturnV5.noContinuation hp hc hf).elim

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Index

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Index
open PTX PTX.Proof
open PTX.V5.Cert (VTag EnvTyped)

variable {P : Params} {L : Launch} {m : Mem0} {g : Nat}

/-- **Every state of the index warp that satisfies the invariant steps strictly.** -/
theorem stepQ (hp : Pre P L m) (d : D) (hi : IxInv P d) (e : Event) :
    (sites P L g).StepForQ (QT ixQt) (IxWf P) d e := by
  have hP : Plain L g := Plain.mk'
  intro t u ins hat hinv hc hq hw hf
  cases hs : d.site
  · exact stepQ_lenA (P := P) hP d hs e ins hat hinv hc hq hw hf
  · exact stepQ_lenB (P := P) hP d hs e ins hat hinv hc hq hw hf
  · exact stepQ_pre (P := P) hP d hs hi e ins hat hinv hc hq hw hf
  · exact stepQ_pf (P := P) hP d hs hi e ins hat hinv hc hq hw hf
  · exact stepQ_wA (P := P) hP d hs e ins hat hinv hc hq hw hf
  · exact stepQ_sA1 (P := P) hP d hs e ins hat hinv hc hq hw hf
  · exact stepQ_sA2 (P := P) hP d hs e ins hat hinv hc hq hw hf
  · exact stepQ_stA (P := P) hP d hs e ins hat hinv hc hq hw hf
  · exact stepQ_bA (P := P) hP d hs e ins hat hinv hc hq hw hf
  · exact stepQ_arrA (P := P) hP d hs e ins hat hinv hc hq hw hf
  · exact stepQ_xpre (P := P) hp hP d hs hi e ins hat hinv hc hq hw hf
  · exact stepQ_xpf (P := P) hP d hs hi e ins hat hinv hc hq hw hf
  · exact stepQ_wB (P := P) hP d hs e ins hat hinv hc hq hw hf
  · exact stepQ_sB1 (P := P) hP d hs e ins hat hinv hc hq hw hf
  · exact stepQ_sB2 (P := P) hP d hs e ins hat hinv hc hq hw hf
  · exact stepQ_stB (P := P) hP d hs e ins hat hinv hc hq hw hf
  · exact stepQ_bB (P := P) hP d hs e ins hat hinv hc hq hw hf
  · exact stepQ_arrB (P := P) hP d hs e ins hat hinv hc hq hw hf
  · exact stepQ_bar (P := P) d hs e ins hat hinv hc hq hw hf
  · exact stepQ_exit (P := P) d hs e ins hat hinv hc hq hw hf

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Index

end
