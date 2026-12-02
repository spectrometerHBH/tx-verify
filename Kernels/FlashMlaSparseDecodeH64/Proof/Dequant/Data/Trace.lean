-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.FlashMlaSparseDecodeH64.Proof.Lib.Numeric.Dequant
public import Kernels.FlashMlaSparseDecodeH64.Proof.Contracts
public import Kernels.FlashMlaSparseDecodeH64.Spec
public import Tactics.KernelRfl
public import Kernels.FlashMlaSparseDecodeH64.Assumptions
public import Kernels.FlashMlaSparseDecodeH64.Proof.Cert.Regs
public import Kernels.FlashMlaSparseDecodeH64.Proof.Lib.Static
public import Kernels.FlashMlaSparseDecodeH64.Proof.Lib.ControlPath
public import Kernels.FlashMlaSparseDecodeH64.Proof.Lib.CertPath
public import Kernels.FlashMlaSparseDecodeH64.Proof.Lib.BarrierAddr
public import Lemmas.V5.Machine
public import Lemmas.V5.ThreadKit
import Kernels.FlashMlaSparseDecodeH64.Proof.Lib.SharedAccess
import Kernels.FlashMlaSparseDecodeH64.Proof.Lib.CertLookup
public import Kernels.FlashMlaSparseDecodeH64.Proof.Cert.Shard5
public import Kernels.FlashMlaSparseDecodeH64.Proof.Cert.Shard6
public import Kernels.FlashMlaSparseDecodeH64.Proof.Cert.Shard7
import Kernels.FlashMlaSparseDecodeH64.Proof.Ref.DequantV5
import Kernels.FlashMlaSparseDecodeH64.Proof.Ref.ReturnV5
public import Kernels.FlashMlaSparseDecodeH64.Proof.Lib.Seg
public import Kernels.FlashMlaSparseDecodeH64.Proof.Iface.Sync
import Kernels.FlashMlaSparseDecodeH64.Proof.Ref.DequantRawV5
import Mathlib.Tactic.FinCases
public import Kernels.FlashMlaSparseDecodeH64.Proof.Iface.Coord
public import Kernels.FlashMlaSparseDecodeH64.Proof.Lib.Generic
import Kernels.FlashMlaSparseDecodeH64.Proof.Ref.DequantChunkV5
import Kernels.FlashMlaSparseDecodeH64.Proof.Ref.DequantScaleV5

open scoped PTX.Kernels.FlashMlaSparseDecodeH64.Proof.CertLookup

section

section

-- domain: consistent
public section

/-! # The scale bytes of a row

A row's scale load (`ld.shared.v4.b32`) reads four words; the code splits them into the sixteen
scale bytes with `prmt.b32 d, w, 0, 0x777k` and `cvt.u16.u32`. The sixteen bytes form
`scWord`, with element 0 lowest. In `scaleFacts b sc`, register `b + 2 m` holds byte
`14 - 2 m` and register `b + 2 m + 1` holds byte `15 - 2 m`. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Dequant
open PTX
open PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Numeric.Dequant

noncomputable section

/-- The sixteen scale bytes of a row, from the four words of its scale load. -/
@[expose]
def scWord (w0 w1 w2 w3 : Nat) : Nat := w0 + 256 ^ 4 * (w1 + 256 ^ 4 * (w2 + 256 ^ 4 * w3))

theorem byteAt_high (a b m k : Nat) (ha : a < 256 ^ m) :
    byteAt (a + 256 ^ m * b) (m + k) = byteAt b k := by
  simp only [byteAt, pow_add, ← Nat.div_div_eq_div_mul]
  rw [Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt ha, Nat.zero_add]

theorem byteAt_low (a b m k : Nat) (hk : k < m) : byteAt (a + 256 ^ m * b) k = byteAt a k := by
  have e : 256 ^ m * b = 256 ^ k * (256 * (256 ^ (m - k - 1) * b)) := by
    rw [← Nat.mul_assoc, ← Nat.mul_assoc, ← pow_succ, ← pow_add]
    congr 2
    omega
  simp only [byteAt]
  rw [e, Nat.add_mul_div_left _ _ (by positivity), Nat.add_mul_mod_self_left]

/-- The halfword facts of the scale registers from `b`, in the code's order. -/
@[expose]
def scaleFacts (b sc : Nat) : List (Nat × Value) :=
  [(b, bits16 (byteAt sc 14)), (b + 1, bits16 (byteAt sc 15)),
    (b + 2, bits16 (byteAt sc 12)), (b + 3, bits16 (byteAt sc 13)),
    (b + 4, bits16 (byteAt sc 10)), (b + 5, bits16 (byteAt sc 11)),
    (b + 6, bits16 (byteAt sc 8)), (b + 7, bits16 (byteAt sc 9)),
    (b + 8, bits16 (byteAt sc 6)), (b + 9, bits16 (byteAt sc 7)),
    (b + 10, bits16 (byteAt sc 4)), (b + 11, bits16 (byteAt sc 5)),
    (b + 12, bits16 (byteAt sc 2)), (b + 13, bits16 (byteAt sc 3)),
    (b + 14, bits16 (byteAt sc 0)), (b + 15, bits16 (byteAt sc 1))]

/-- The bytes of `scWord` by word: element `i`'s byte `k` is byte `4 i + k`. -/
theorem byteAt_scWord {w0 w1 w2 w3 : Nat} (h0 : w0 < 2 ^ 32) (h1 : w1 < 2 ^ 32)
    (h2 : w2 < 2 ^ 32) (k : Nat) (hk : k < 4) :
    byteAt (scWord w0 w1 w2 w3) k = byteAt w0 k ∧
      byteAt (scWord w0 w1 w2 w3) (4 + k) = byteAt w1 k ∧
      byteAt (scWord w0 w1 w2 w3) (4 + (4 + k)) = byteAt w2 k ∧
      byteAt (scWord w0 w1 w2 w3) (4 + (4 + (4 + k))) = byteAt w3 k := by
  have l0 : w0 < 256 ^ 4 := by omega
  have l1 : w1 < 256 ^ 4 := by omega
  have l2 : w2 < 256 ^ 4 := by omega
  simp only [scWord, byteAt_high _ _ _ _ l0, byteAt_high _ _ _ _ l1, byteAt_high _ _ _ _ l2]
  exact ⟨byteAt_low _ _ _ _ hk, byteAt_low _ _ _ _ hk, byteAt_low _ _ _ _ hk, trivial⟩

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Dequant

end

section

public section

/-! # The sites of warpgroup 2 (the dequantizer)

Warpgroup 2 (warps 8–11, pcs 2606–3610 and the `ret` at 3611) has 78 event instructions and the
return. Its sites, read from the PTX:

* **Set-up**: the `setmaxnreg` (`smr`), the two length loads (`lenA`, `lenB`, each skipped for a
  null pointer), the poll of the Q barrier (`wq`, `q_utccp`).
* **Block loop** (pcs 2667–3607): the polls of the raw-ready and SV-done barriers of the slot
  (`wraw`, `wsv`); per row `r` of the thread's four, the 16 scale bytes (`scale r`, one
  `ld.shared.v4.b32`), the eight raw words (`raw r s`, `ld.shared.b64`) and the eight chunk stores
  (`store r s`, `st.shared.b128`); the proxy fence (`fpx`) and the arrivals on the
  dequant-ready and raw-free barriers (`arrD`, `arrF`).
* **End**: named barrier 12 (`bar`) and the return.

A row is 225 instructions after the previous one. Within a row the compiler hoisted each raw load
above the previous step's store: `raw r 0`, `raw r 1`, `store r 0`, `raw r 2`, …, `raw r 7`,
`store r 6`, `store r 7` (`Site.pc`).

`sites_pcs`: the sites' pcs are exactly the region's event instructions (`SiteRegion.sites` of the
region `Common/Sites.lean` names `dequant`, by evaluation of the decoded program). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Dequant
open PTX

/-- The first raw load of row `r`. -/
@[expose]
def rowBase (r : Nat) : Nat := 2729 + 225 * r

@[expose]
def Site.pc : Site → Nat
  | .smr => 2606 | .lenA => 2620 | .lenB => 2630 | .wq => 2644 | .wraw => 2677 | .wsv => 2684
  | .scale r => rowBase r.val - 34
  | .raw r s => if s.val = 0 then rowBase r.val
      else if s.val = 1 then rowBase r.val + 8 else rowBase r.val + 31 + 24 * (s.val - 2)
  | .store r s => rowBase r.val + 23 + 24 * s.val - (if s.val = 7 then 1 else 0)
  | .fpx => 3595 | .arrD => 3597 | .arrF => 3599 | .bar => 3610 | .exit => 3611

/-- A row's sites in program order. -/
@[expose]
def rowSites (r : Fin 4) : List Site :=
  [.scale r, .raw r 0, .raw r 1, .store r 0, .raw r 2, .store r 1, .raw r 3, .store r 2,
    .raw r 4, .store r 3, .raw r 5, .store r 4, .raw r 6, .store r 5, .raw r 7, .store r 6,
    .store r 7]

/-- Every site, in program order. -/
@[expose]
def allSites : List Site :=
  [Site.smr, Site.lenA, Site.lenB, Site.wq, Site.wraw, Site.wsv] ++
    (List.finRange 4).flatMap rowSites ++ [Site.fpx, Site.arrD, Site.arrF, Site.bar, Site.exit]

/-- The role's region (the region `Common/Sites.lean` names `dequant`). -/
@[expose]
def region : SiteRegion := ⟨[(2606, 3612)], [3611]⟩

/-- **The sites are the region's event instructions**, in program order. -/
theorem sites_pcs : allSites.map Site.pc = SiteRegion.sites kernel region := by
  kernel_rfl

/-- The site list has no repetition (so `Site.pc` is injective on it). -/
theorem sites_nodup : (allSites.map Site.pc).Nodup := by
  decide +kernel

/-- Every site is in the region: at pc 2606 or later, at the `ret` (3611) or before it. -/
theorem Site.pc_range (s : Site) : 2606 ≤ s.pc ∧ s.pc ≤ 3611 := by
  cases s with
  | scale r => have := r.isLt; simp only [Site.pc, rowBase]; omega
  | raw r i => have := r.isLt; have := i.isLt; simp only [Site.pc, rowBase]; split_ifs <;> omega
  | store r i => have := r.isLt; have := i.isLt; simp only [Site.pc, rowBase]; split_ifs <;> omega
  | _ => decide

/-- Every site but the `ret` is before it. -/
theorem Site.pc_lt (s : Site) (hx : s ≠ .exit) : s.pc < 3611 := by
  cases s with
  | exit => exact absurd rfl hx
  | scale r => have := r.isLt; simp only [Site.pc, rowBase]; omega
  | raw r i => have := r.isLt; have := i.isLt; simp only [Site.pc, rowBase]; split_ifs <;> omega
  | store r i => have := r.isLt; have := i.isLt; simp only [Site.pc, rowBase]; split_ifs <;> omega
  | _ => decide

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Dequant

end

section

public section

/-! # Warpgroup 2 as a control machine

One machine for the whole role (pcs 2606–3610 and the `ret`), from its first event, the
`setmaxnreg` at pc 2606. A state carries what decides control flow and the shapes of events:

* the site, the element of the scale load (`el`) and the elements read so far (`ac`);
* the two length words (`l0`, `l1`: `%r2527`, `%r2528`), the parameters unless a length pointer
  is set, then the loaded word;
* the block loop's registers: the negative block counter `cnt` (`%r2529`, from `-blocks` to `0`),
  the ring's slot (`sb`, `%r2530 = 1`) and parity (`pb`, `%rs318 = 1`). Slot and parity are
  `0` or `1` by the code (`mov 0`, then `(~slot) & 1` and `selp 1, 0`), so they are Booleans:
  a step proof splits on them and every slot and parity word is a literal.

Everything else is havocked: the data registers (`Live.lean`) are not stated, so the scale
bytes, the raw words and the dequantized chunks are free (their values: `Dequant/Data`). The data
loads continue on any payload (bytes that do not rebuild fault in the concrete continuation, which
the UB-tolerant soundness `Flow.CodeU` admits); the length loads decide control and are followed on
their word.

The warp word `w` is a parameter, as for every warpgroup's fragment; this role does not read it.
The value table states each control register as the code's term over the launch, the
parameters and the fields. -/

/-! # The control registers of warpgroup 2

The control machine states facts for its control registers only: `ctlLive pc` is the generated
liveness (`Regs.liveBefore`) without the data registers. The data registers (`dataRanges`, ids) are
the closure, under the role's local instructions, of the destinations of its scale and raw loads
from shared memory: the scale bytes and their selection, the halfwords, the converted and multiplied
pairs and the packed chunks. Read from the PTX: no branch and no event address reads a data
register; the stores' payloads do. The chunk addresses (`%r2014` and the 31 `add.s32` of it in
the float runs) are control registers. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Dequant.Control
open PTX

/-- The data registers of warpgroup 2 (ranges of register ids). -/
@[expose]
def dataRanges : List (Nat × Nat) :=
  [(191, 350), (353, 448), (2463, 2471), (2473, 2481), (2483, 2491), (2493, 2501), (2503, 2511),
   (2513, 2521), (2523, 2531), (2533, 2541), (2543, 2551), (2553, 2561), (2563, 2571),
   (2573, 2581), (2583, 2591), (2593, 2601), (2603, 2611), (2613, 2621), (2623, 2631),
   (2633, 2641), (2643, 2651), (2653, 2661), (2663, 2671), (2673, 2681), (2683, 2691),
   (2693, 2701), (2703, 2711), (2713, 2721), (2723, 2731), (2733, 2741), (2743, 2751),
   (2753, 2761), (2763, 2771), (2773, 2781), (2797, 2816), (2818, 2877), (3837, 4028),
   (4039, 4070)]

/-- A control register: not a data register. -/
@[expose]
def ctl (r : Nat) : Bool := !dataRanges.any fun (a, b) => Nat.ble a r && Nat.ble r b

/-- The control registers live at program counter `pc`. -/
@[expose]
noncomputable def ctlLive (pc : Nat) : List Nat :=
  (Regs.liveBefore pc).filter ctl

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Dequant.Control

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Dequant.Control
open PTX PTX.Proof
open PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Word

noncomputable section

/-- A state. -/
structure D where
  site : Site
  el : Nat := 0
  ac : List Value := []
  l0 : BitVec 64 := 0
  l1 : BitVec 64 := 0
  cnt : BitVec 64 := 0
  sb : Bool := false
  pb : Bool := false

/-! ### The code's terms -/

/-- The padded length `pad64 a` (pcs 2622–2626, 2631–2635). -/
abbrev pad (a : BitVec 64) : BitVec 64 :=
  andi (add32 (addi a 63) (shru (shrs (addi a 63) 31) 26)) (-64)
/-- `%r57`, the padded total (pcs 2631–2639). -/
abbrev r57 (a b : BitVec 64) : BitVec 64 :=
  add32 (add32 (addi b 63) (max32 (pad a) (i32 64))) (sub32 (pad b) (addi b 63))
/-- The block count (pcs 2650–2653). -/
abbrev nblk (a b : BitVec 64) : BitVec 64 :=
  shrs (add32 (r57 a b) (shru (shrs (r57 a b) 31) 26)) 6

/-- `%r5`, `%r54`, `%r55`: the thread's index in its warpgroup, its group of eight, its index in
the group. -/
abbrev r5W (L : Launch) (g : Nat) : BitVec 64 := andi (tw L g) 127
abbrev r54W (L : Launch) (g : Nat) : BitVec 64 := shru (r5W L g) 3
abbrev r55W (L : Launch) (g : Nat) : BitVec 64 := andi (tw L g) 7
/-- `%r58`: the thread's swizzled 16-byte column of the dequantized tile (pcs 2649–2662). -/
abbrev r58W (L : Launch) (g : Nat) : BitVec 64 :=
  or32 (or32 (andi (shl (r54W L g) 7) 896) (andi (shl (tw L g) 4) 1024))
    (shl (xor32 (andi (r54W L g) 7) (r55W L g)) 4)
/-- `%r59`, `%r60`: the raw word's offset in a row, the row's offset in the raw buffer. -/
abbrev r59W (L : Launch) (g : Nat) : BitVec 64 := shl (r55W L g) 3
abbrev r60W (L : Launch) (g : Nat) : BitVec 64 := mul32 (r54W L g) (i32 576)

/-- The slot and parity words. -/
@[expose, reducible] def slW : Bool → BitVec 64
  | true => i32 1
  | false => i32 0
@[expose, reducible] def parB : Bool → BitVec 64
  | true => i16 1
  | false => i16 0
/-- `%r2330`: the slot's barrier word base (pcs 2671–2673). -/
abbrev r2330W (L : Launch) (b : Bool) : BitVec 64 := add32 (sbw L) (shl (slW b) 3)
/-- `%p135`: the slot is `0`. -/
abbrev s0 (b : Bool) : Bool := scmpi .eq .b (slW b) 0
/-- `%r2338`: the row's scale and raw base in the slot's raw buffer (pcs 2688–2694). -/
abbrev r2338W (L : Launch) (g : Nat) (b : Bool) : BitVec 64 :=
  add32 (sel (s0 b) (addi (sbw L) 131072) (addi (sbw L) 167936)) (r60W L g)
/-- `%r2014`: the thread's first chunk address in the slot's dequantized buffer (2691–2693). -/
abbrev r2014W (L : Launch) (g : Nat) (b : Bool) : BitVec 64 :=
  add32 (r58W L g) (sel (s0 b) (sbw L) (addi (sbw L) 65536))

/-! ### Transitions -/

section
variable (P : Params) (L : Launch) (g : Nat)

/-- After the first length: the second length's load if its pointer is set, else the Q poll. -/
@[expose]
def afterA (d : D) : D :=
  if eqz64 (pw8 (P.extraTopkLenBase.getD 0)) then { d with site := .wq }
  else { d with site := .lenB }

/-- After `setmaxnreg` (pcs 2607–2617): the end for a CTA beyond the batch, else the length
loads the set pointers ask for; the lengths start as the parameters. -/
@[expose]
def afterSmr (d : D) : D :=
  let d1 : D := { d with l0 := pw P.topk, l1 := pw P.extra_topk }
  if scmp .ge .s (r2W L g) (pw P.b) then { d1 with site := .exit }
  else if eqz64 (pw8 (P.topkLenBase.getD 0)) then afterA P d1
  else { d1 with site := .lenA }
end

/-- After the Q poll (pcs 2647–2666): the closing barrier when there is no block, else the first
block with the ring at slot 0, parity 0. -/
@[expose]
def loopEntry (d : D) : D :=
  if scmpi .lt .s (r57 d.l0 d.l1) 64 then { d with site := .bar }
  else { d with site := .wraw, cnt := neg32 (nblk d.l0 d.l1), sb := false, pb := false }

/-- After the arrivals (pcs 3600–3607): the counter advances, the slot flips and the parity flips
after slot 1; the next block unless the counter reached `0`. -/
@[expose]
def advance (d : D) : D :=
  let d1 : D := { d with cnt := addi d.cnt 1, sb := !d.sb, pb := d.pb != d.sb }
  if scmpi .ne .b d1.cnt 0 then { d1 with site := .wraw } else { d1 with site := .bar }

/-- The next row's scale load after row `r`, or the fence. -/
@[expose]
def rowNext (r : Fin 4) : Site := [Site.scale 1, .scale 2, .scale 3].getD r.val .fpx
/-- The site after raw load `s` of row `r`. -/
@[expose]
def rawNext (r : Fin 4) (s : Fin 8) : Site :=
  [Site.raw r 1, .store r 0, .store r 1, .store r 2, .store r 3, .store r 4, .store r 5,
    .store r 6].getD s.val .fpx
/-- The site after store `s` of row `r`. -/
@[expose]
def storeNext (r : Fin 4) (s : Fin 8) : Site :=
  [Site.raw r 2, .raw r 3, .raw r 4, .raw r 5, .raw r 6, .raw r 7, .store r 7].getD s.val
    (rowNext r)

/-- The elements of a vector access read so far. -/
@[expose]
def D.acc (d : D) : List Value := if d.el = 0 then [] else d.ac

/-- An element of the scale load: the next element, after the last the row's first raw load. -/
@[expose]
def scaleNext (r : Fin 4) (d : D) (v : Value) : D :=
  if d.el + 1 < 4 then { d with el := d.el + 1, ac := d.acc ++ [v] }
  else { d with site := .raw r 0, el := 0, ac := [] }

/-- A data read: any payload continues. -/
@[expose]
def dataRd (e : Event) (d : D) : Option (Option D) :=
  match e.kind with
  | .rd _ _ => some (some d)
  | _ => none

/-- A poll: on success the next site, else the poll again. -/
@[expose]
def poll (e : Event) (d : D) (s : Site) : Option (Option D) :=
  match e.kind with
  | .wait _ _ ok _ _ => some (some (if ok then { d with site := s } else d))
  | _ => none

/-- **The successor after event `e`.** -/
@[expose]
def succ (P : Params) (L : Launch) (g : Nat) (d : D) (e : Event) : Option (Option D) :=
  match d.site with
  | .smr => some (some (afterSmr P L g d))
  | .lenA =>
    match e.kind with
    | .nc _ bs => ncWordNext (fun x => afterA P { d with l0 := x }) bs
    | _ => none
  | .lenB =>
    match e.kind with
    | .nc _ bs => ncWordNext (fun x => { d with site := .wq, l1 := x }) bs
    | _ => none
  | .wq =>
    match e.kind with
    | .wait _ _ ok _ _ => some (some (if ok then loopEntry d else d))
    | _ => none
  | .wraw => poll e d .wsv
  | .wsv => poll e d (.scale 0)
  | .scale r =>
    match e.kind with
    | .rd _ bs => some (some (scaleNext r d ((rebuild 3 bs).toOption.getD (.pred false))))
    | _ => none
  | .raw r s => dataRd e { d with site := rawNext r s }
  | .store r s => some (some { d with site := storeNext r s })
  | .fpx => some (some { d with site := .arrD })
  | .arrD => some (some { d with site := .arrF })
  | .arrF => some (some (advance d))
  | .bar => some (some { d with site := .exit })
  | .exit => none

/-- The number of elements of a site's access. -/
@[expose]
def elems : Site → Nat
  | .scale _ => 4
  | _ => 1

/-! ### The control registers' values -/

section
variable (P : Params) (L : Launch) (g : Nat) (d : D)

/-- The launch's registers and the set-up's: the thread's words, the parameter pointers and
their tests, the length words, the Q barrier's word and the loop's per-thread offsets. -/
@[expose]
def valuesSetup : List (Nat × Value) :=
  [(460, w32 (r2W L g)), (461, w32 (tw L g)), (463, w32 (r5W L g)),
   (Regs.dequantParamBase, .ptr 64 false (.param (param "0")) 0),
   (512, w32 (r54W L g)), (513, w32 (r55W L g)),
   (Regs.dequantPastBatch, .pred (scmp .ge .s (r2W L g) (pw P.b))),
   (Regs.reg_load_43_addr_lhs, .bits 64 (pw8 (P.topkLenBase.getD 0))),
   (Regs.dequantMainLengthAbsent, .pred (eqz64 (pw8 (P.topkLenBase.getD 0)))),
   (Regs.reg_load_44_addr_lhs, .bits 64 (pw8 (P.extraTopkLenBase.getD 0))),
   (Regs.dequantExtraLengthAbsent, .pred (eqz64 (pw8 (P.extraTopkLenBase.getD 0)))),
   (Regs.reg_load_43_addr, .bits 64 (add64 (pw8 (P.topkLenBase.getD 0)) (mulWide .u (r2W L g) 4))),
   (Regs.reg_load_44_addr,
    .bits 64 (add64 (pw8 (P.extraTopkLenBase.getD 0)) (mulWide .u (r2W L g) 4))),
   (Regs.reg_load_43_dst, w32 d.l0), (Regs.reg_load_44_dst, w32 d.l1),
   (514, w32 (pad d.l0)), (515, w32 (r57 d.l0 d.l1)),
   (Regs.dequantBelowBlock, .pred (scmpi .lt .s (r57 d.l0 d.l1) 64)),
   (2434, w32 (addi (sbw L) 222784)), (2435, w32 (i32 0)), (2436, w32 (i32 10000000)),
   (516, w32 (r58W L g)), (517, w32 (r59W L g)), (518, w32 (r60W L g)),
   (Regs.dequantScaleHigh, .pred (scmpi .gt .u (r55W L g) 3)),
   (Regs.reg_bar_15_src0, w32 (i32 12)), (Regs.reg_bar_15_src1, w32 (i32 384))]

/-- The first chunk offsets of the 31 chunks after the first, by register (`%r2024`, …). -/
@[expose]
def chunkOffs : List (Nat × Int) :=
  [(2482, 8192), (2492, 16384), (2502, 24576), (2512, 32768), (2522, 40960), (2532, 49152),
   (2542, 57344), (2552, 2048), (2562, 10240), (2572, 18432), (2582, 26624), (2592, 34816),
   (2602, 43008), (2612, 51200), (2622, 59392), (2632, 4096), (2642, 12288), (2652, 20480),
   (2662, 28672), (2672, 36864), (2682, 45056), (2692, 53248), (2702, 61440), (2712, 6144),
   (2722, 14336), (2732, 22528), (2742, 30720), (2752, 38912), (2762, 47104), (2772, 55296),
   (2782, 63488)]

/-- The block loop's registers: counter, slot and parity, the polls' words, the slot's bases and
the chunk addresses, the arrivals' words and the back-edge's test. -/
@[expose]
def valuesLoop : List (Nat × Value) :=
  [(2987, w32 d.cnt), (2988, w32 (slW d.sb)), (457, .bits 16 (parB d.pb)),
   (351, .bits 16 (truncBits 16 (parB d.pb) &&& i16 255)),
   (2787, w32 (sbw L)), (2788, w32 (r2330W L d.sb)), (2789, w32 (not32 (slW d.sb))),
   (2458, w32 (addi (r2330W L d.sb) 222808)),
   (2459, w32 (andi (zext16w (truncBits 16 (parB d.pb))) 255)), (2460, w32 (i32 10000000)),
   (2461, w32 (addi (r2330W L d.sb) 222936)),
   (2462, w32 (andi (zext16w (xor16 (parB d.pb))) 255)),
   (Regs.dequantSlotZero, .pred (s0 d.sb)),
   (2791, w32 (addi (sbw L) 167936)), (2792, w32 (addi (sbw L) 131072)),
   (2794, w32 (addi (sbw L) 65536)),
   (2793, w32 (sel (s0 d.sb) (addi (sbw L) 131072) (addi (sbw L) 167936))),
   (2796, w32 (r2338W L g d.sb)), (2817, w32 (add32 (r2338W L g d.sb) (r59W L g))),
   (Regs.reg_store_51_addr, w32 (r2014W L g d.sb)),
   (Regs.reg_mbarArrive_8_addr, w32 (addi (r2330W L d.sb) 222792)),
   (Regs.reg_mbarArrive_9_addr, w32 (addi (r2330W L d.sb) 222824)),
   (Regs.dequantBlocksRemain, .pred (scmpi .ne .b d.cnt 0))] ++
  chunkOffs.map fun (r, c) => (r, w32 (addi (r2014W L g d.sb) c))

/-- **The value table.** -/
@[expose]
def values : List (Nat × Value) := valuesLoop L g d ++ valuesSetup P L g d

/-- The value of register `r` at state `d`. -/
@[expose]
def valueOf (r : Nat) : Value := ((values P L g d).lookup r).getD (.pred false)

/-- The facts at state `d`: the control registers live at its pc. -/
abbrev facts : List (Nat × Value) := factsFrom (ctlLive d.site.pc) (valueOf P L g d)
end

/-- The dequantizer's site predicate and event successor. -/
@[expose, reducible]
def sites (P : Params) (L : Launch) (g : Nat) (_w : BitVec 64) :
    V5.SiteMachine .deferred kernel Assumptions.all L g where
  D := D
  init := { site := .smr }
  pc := (·.site.pc)
  sub := (·.el)
  acc := D.acc
  AtD d t := t.pc = d.site.pc ∧ t.sub = d.el ∧ t.acc = d.acc ∧ t.fault = none ∧
    Holds t.regs (facts P L g d)
  atD_pc h := h.1
  atD_fault h := h.2.2.2.1
  guardOk d := V5.Cert.SiteGuardTrue (facts P L g d)
  guardOk_sound ha hg := V5.guardHolds_of_facts ha.2.2.2.2 hg
  inv d := d.el < elems d.site
  next := succ P L g

/-- Every firing of this site's instruction satisfies the event property. -/
@[expose]
def SiteFires (P : Params) (L : Launch) (g : Nat) (w : BitVec 64) (d : D)
    (Q : Event → Prop) : Prop :=
  ∀ {t : TState} {ins : Instr} {e : Event} {o : Option TState},
    (sites P L g w).AtD d t → (sites P L g w).inv d → kernel.code[d.site.pc]? = some ins →
    Fires d.site.pc (eventTmpl Assumptions.all L g t ins.op) e o → Q e

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Dequant.Control

end

end

section

section

-- domain: valid-rows
public section

/-! # Warpgroup 2 as a data machine

The control machine (`Control.sites`) with the data a row reads: the sixteen scale bytes of the
row (`sc`, from the four words of its scale load, `scWord`) and the raw word of each step
(`ws`), from the last raw load of that step. A step is the control step; on the data it adds:

* at the last element of a scale load, the scale word from the four elements, followed only when
  every element is a 32-bit word and every scale byte is below 255 (`ScOk`);
* at raw load `s`, the word of step `s` replaced, followed only when it is a 64-bit word of
  valid e4m3 bytes (`RawOk`).

The state keeps its data valid (`scOk`, `wsOk`): the start's zeros are, and the guards keep them.

The guards are on data only, so the machine lies over the control machine (`over`). Its data facts
(`dF`) are what the coming float runs read: the row's scale halfwords (`scaleFacts`) from the
first raw load to the last store but one; at a raw load `s + 1 ≥ 1` the halfwords of raw word
`s`; at a store `s` the chunk it stores and, before the last, the next raw word. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Dequant.Data
open PTX PTX.Proof
open PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Word
open PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Numeric.Dequant
open Classical

noncomputable section

/-- Every scale byte of the row is below 255 (no NaN scale). -/
@[expose]
def ScOk (sc : Nat) : Prop := ∀ i < 16, byteAt sc i < 255

theorem scOk_zero : ScOk 0 := fun i _ => by simp [byteAt]

/-- A raw word: valid e4m3 bytes, 64 bits. -/
@[expose]
def WordOk (x : Nat) : Prop := RawOk x ∧ x < 2 ^ 64

theorem wordOk_zero : WordOk 0 := ⟨fun i _ => by simp [byteAt], by norm_num⟩

/-- A state: the control state, the row's scale bytes and the raw word of each step, valid. -/
structure D where
  c : Control.D
  sc : Nat
  ws : Nat → Nat
  scOk : ScOk sc
  wsOk : ∀ i, WordOk (ws i)

/-- The bits of a loaded value of `n` bits. -/
@[expose]
def wordOf (n : Nat) : Value → Option Nat
  | .bits m x => if m = n ∧ x.toNat < 2 ^ n then some x.toNat else none
  | _ => none

/-- The value a load's bytes rebuild to (as the control machine reads it). -/
@[expose]
def loadVal (bs : List (Option Byte)) : Value := (rebuild 3 bs).toOption.getD (.pred false)

/-- The scale word of four loaded elements, if each is a 32-bit word and the bytes are valid. -/
@[expose]
def scaleOf : List Value → Option {sc // ScOk sc}
  | [v0, v1, v2, v3] =>
    match wordOf 32 v0, wordOf 32 v1, wordOf 32 v2, wordOf 32 v3 with
    | some w0, some w1, some w2, some w3 =>
      if h : ScOk (scWord w0 w1 w2 w3) then some ⟨_, h⟩ else none
    | _, _, _, _ => none
  | _ => none

/-- The raw word of a load, if it is a 64-bit word of valid bytes. -/
@[expose]
def rawOf (v : Value) : Option {x // WordOk x} :=
  match wordOf 64 v with
  | some x => if h : WordOk x then some ⟨x, h⟩ else none
  | none => none

theorem update_ok {ws : Nat → Nat} (h : ∀ i, WordOk (ws i)) (s : Nat) (x : {x // WordOk x}) :
    ∀ i, WordOk (Function.update ws s x.1 i) := fun i => by
  by_cases e : i = s
  · subst e; rw [Function.update_self]; exact x.2
  · rw [Function.update_of_ne e]; exact h i

/-- The data after the control step to `c'` on event `e` (`none`: no longer followed). -/
@[expose]
def dataNext (d : D) (c' : Control.D) (e : Event) : Option D :=
  match d.c.site, e.kind with
  | .scale _, .rd _ bs =>
    if d.c.el + 1 < 4 then some { d with c := c' }
    else (scaleOf (d.c.acc ++ [loadVal bs])).map fun sc =>
      { d with c := c', sc := sc.1, scOk := sc.2 }
  | .raw _ s, .rd _ bs =>
    (rawOf (loadVal bs)).map fun x =>
      { d with c := c', ws := Function.update d.ws s.val x.1, wsOk := update_ok d.wsOk s.val x }
  | _, _ => some { d with c := c' }

theorem dataNext_c {d : D} {c' : Control.D} {e : Event} {d' : D}
    (h : dataNext d c' e = some d') : d'.c = c' := by
  unfold dataNext at h
  split at h
  · split at h
    · cases h; rfl
    · obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.mp h; rfl
  · obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.mp h; rfl
  · cases h; rfl

/-- **The successor**: the control successor, with the data. -/
@[expose]
def succ (P : Params) (L : Launch) (g : Nat) (d : D) (e : Event) : Option (Option D) :=
  match Control.succ P L g d.c e with
  | none => none
  | some none => some none
  | some (some c') => some (dataNext d c' e)

/-! ### The data facts -/

/-- The first scale halfword register of row `r` (`%rs214` for row 0). -/
@[expose]
def scBase (r : Nat) : Nat := 353 + 24 * r
/-- The halfword registers of raw word `s` of row `r`. -/
@[expose]
def halfReg (r s k : Nat) : Nat := 192 + 40 * r + 5 * s + k
/-- The register of raw word `s` of row `r`. -/
@[expose]
def rawReg (r s : Nat) : Nat :=
  if s = 0 then 3837 + 48 * r else if s = 1 then 3841 + 48 * r else 3847 + 6 * (s - 2) + 48 * r
/-- The chunk register of step `s` of row `r`. -/
@[expose]
def chunkReg (r s : Nat) : Nat := 4039 + 8 * r + s

/-- The halfword facts of a raw word. -/
@[expose]
def halfFacts (r s w : Nat) : List (Nat × Value) :=
  [(halfReg r s 0, bits16 (byteAt w 0 + 256 * byteAt w 1)),
    (halfReg r s 1, bits16 (byteAt w 2 + 256 * byteAt w 3)),
    (halfReg r s 2, bits16 (byteAt w 4 + 256 * byteAt w 5)),
    (halfReg r s 3, bits16 (byteAt w 6 + 256 * byteAt w 7))]

/-- The lane's selector of the scale byte (`%p134`: lanes `4–7` of eight take the odd byte). -/
@[expose]
def hiSel (L : Launch) (g : Nat) : Bool := scmpi .gt .u (Control.r55W L g) 3

/-- The scale byte step `s` of a lane multiplies by. -/
@[expose]
def selByte (L : Launch) (g : Nat) (sc s : Nat) : Nat :=
  if hiSel L g then byteAt sc (2 * s + 1) else byteAt sc (2 * s)

/-- The chunk a lane stores at step `s` of a row. -/
@[expose]
def chunkVal (L : Launch) (g : Nat) (d : D) (s : Nat) : Value :=
  dequantChunk (d.ws s) (selByte L g d.sc s)

/-- **The data facts** of a state, by site. -/
@[expose]
def dF (L : Launch) (g : Nat) (d : D) : List (Nat × Value) :=
  match d.c.site with
  | .raw r s =>
    scaleFacts (scBase r) d.sc ++
      (if s.val = 0 then [] else halfFacts r (s.val - 1) (d.ws (s.val - 1)))
  | .store r s =>
    (if s.val < 7 then
      scaleFacts (scBase r) d.sc ++
        [(rawReg r (s.val + 1), .bits 64 (BitVec.ofNat 64 (d.ws (s.val + 1))))]
    else []) ++ [(chunkReg r s, chunkVal L g d s)]
  | _ => []

abbrev stateFacts (P : Params) (L : Launch) (g : Nat) (d : D) : List (Nat × Value) :=
  Control.facts P L g d.c ++ dF L g d

/-- Warpgroup two's abstract site state includes its scale and raw words. -/
@[expose, reducible]
def sites (P : Params) (L : Launch) (g : Nat) (w : BitVec 64) :
    V5.SiteMachine .deferred kernel Assumptions.all L g where
  D := D
  init := ⟨(Control.sites P L g w).init, 0, fun _ => 0,
    scOk_zero, fun _ => wordOk_zero⟩
  pc d := d.c.site.pc
  sub d := d.c.el
  acc d := d.c.acc
  AtD d t := t.pc = d.c.site.pc ∧ t.sub = d.c.el ∧ t.acc = d.c.acc ∧ t.fault = none ∧
    Holds t.regs (stateFacts P L g d)
  atD_pc h := h.1
  atD_fault h := h.2.2.2.1
  guardOk d := V5.Cert.SiteGuardTrue (stateFacts P L g d)
  guardOk_sound ha hg := V5.guardHolds_of_facts ha.2.2.2.2 hg
  inv d := d.c.el < Control.elems d.c.site
  next := succ P L g

/-- The V5 data obligation records the successor's scale and raw-word facts. -/
abbrev ValueStep {P : Params} {w : BitVec 64} (L : Launch) (g : Nat) (d : D) :=
  V5.SiteMachine.Over.DataStep (sites P L g w) (fun d t => Holds t.regs (dF L g d)) d

/-- The data site machine refines the control machine with the row's register facts. -/
theorem siteOver (P : Params) (L : Launch) (g : Nat) (w : BitVec 64) :
    V5.SiteMachine.Over (sites P L g w) (Control.sites P L g w) D.c
      (fun d t => Holds t.regs (dF L g d)) where
  pc _ := rfl
  inv _ := Iff.rfl
  atD d t := by
    simp only [holds_append]
    tauto
  guard d gd h := by
    cases gd with
    | none => exact trivial
    | some g =>
      change (_, _) ∈ _ at h ⊢
      exact List.mem_append_left _ h
  next := by
    intro d e d' h
    change succ P L g d e = _ at h
    unfold succ at h
    split at h
    · cases h
    · cases h
    · rename_i c' hc
      cases h' : dataNext d c' e with
      | none => rw [h'] at h; cases h
      | some d'' =>
        rw [h'] at h
        cases h
        exact hc.trans (by rw [dataNext_c h'])
  stop := by
    intro d e h
    change succ P L g d e = _ at h
    unfold succ at h
    split at h
    · assumption
    · cases h
    · cases h

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Dequant.Data

end

section

-- domain: valid-rows
public section

/-! # The data steps of warpgroup 2, by kind

A V5 data step for each kind of site uses the local code after
its event stated as `LocalReach` (from the facts after the event, the first state that performs an
event holds the successor's data facts, or the thread is dead). The per-site `LocalReach` facts are
proved in `EventFacts` using the exact continuations.

* `ds_quiet`: every successor has no data facts (the set-up, the polls, the arrivals, the
  elements of a scale load before its last, the last store of a row);
* `ds_scale`: the last element of a row's scale load; the scale run states the sixteen scale
  halfwords (`scaleFacts`) of the four words;
* `ds_raw0`, `ds_raw`: raw load `s` of a row (`s = 0`: the halfword run; `s ≥ 1`: the chunk
  run of step `s - 1`);
* `ds_store`, `ds_store6`: a store of a row before the last but one (the next word's halfword
  run), the last but one (the last word's halfword and chunk runs). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Dequant.Data
open PTX PTX.Proof PTX.Kernels.FlashMlaSparseDecodeH64
open PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Numeric.Dequant

noncomputable section

variable {P : Params} {L : Launch} {g : Nat} {w : BitVec 64}

/-- A followed step is a control step and a data step. -/
theorem next_ctl {d d' : D} {e : Event} (h : (sites P L g w).next d e = some (some d')) :
    ∃ c', Control.succ P L g d.c e = some (some c') ∧ dataNext d c' e = some d' := by
  change succ P L g d e = _ at h
  unfold succ at h
  split at h
  · cases h
  · cases h
  · rename_i c' hc; exact ⟨c', hc, Option.some.inj h⟩

/-- A site without data facts. -/
@[expose]
def Quiet : Site → Prop
  | .raw _ _ => False
  | .store _ _ => False
  | _ => True

theorem dF_quiet {d : D} (h : Quiet d.c.site) : dF L g d = [] := by
  unfold dF
  split <;> simp_all [Quiet]

/-- **Quiet successors**: no data step. -/
theorem ds_quiet {d : D} (h : ∀ e c', Control.succ P L g d.c e = some (some c') → Quiet c'.site) :
    ValueStep (P := P) (w := w) L g d :=
  quietDataSite (C := sites P L g w) fun e d' hn => by
    obtain ⟨c', hc, hd⟩ := next_ctl (w := w) hn
    exact dF_quiet (dataNext_c hd ▸ h e c' hc)

/-- The words of four elements. -/
@[expose]
def words (l : List Nat) : List Value := l.map fun x => .bits 32 (BitVec.ofNat 64 x)

theorem wordOf_some {n x : Nat} {v : Value} (h : wordOf n v = some x) :
    x < 2 ^ n ∧ v = .bits n (BitVec.ofNat 64 x) := by
  unfold wordOf at h
  split at h
  · split at h
    · rename_i m y _ hc
      obtain ⟨rfl, hb⟩ := hc
      cases h
      exact ⟨hb, by simp⟩
    · cases h
  · cases h

theorem scaleOf_some {l : List Value} {sc : {sc // ScOk sc}} (h : scaleOf l = some sc) :
    ∃ w0 w1 w2 w3, w0 < 2 ^ 32 ∧ w1 < 2 ^ 32 ∧ w2 < 2 ^ 32 ∧ w3 < 2 ^ 32 ∧
      l = words [w0, w1, w2, w3] ∧ sc.1 = scWord w0 w1 w2 w3 := by
  unfold scaleOf at h
  split at h
  · split at h
    · rename_i h0 h1 h2 h3
      split at h
      · cases h
        obtain ⟨b0, rfl⟩ := wordOf_some h0
        obtain ⟨b1, rfl⟩ := wordOf_some h1
        obtain ⟨b2, rfl⟩ := wordOf_some h2
        obtain ⟨b3, rfl⟩ := wordOf_some h3
        exact ⟨_, _, _, _, b0, b1, b2, b3, rfl, rfl⟩
      · cases h
    · cases h
  · cases h

theorem rawOf_some {v : Value} {x : {x // WordOk x}} (h : rawOf v = some x) :
    x.1 < 2 ^ 64 ∧ v = .bits 64 (BitVec.ofNat 64 x.1) := by
  unfold rawOf at h
  split at h
  · rename_i y hy
    split at h
    · cases h; exact wordOf_some hy
    · cases h
  · cases h

/-- A load's value that is a word is the bytes' rebuilt value. -/
theorem loadVal_ok {bs : List (Option Byte)} {n : Nat} {x : BitVec 64}
    (h : loadVal bs = .bits n x) : rebuild 3 bs = .ok (loadVal bs) := by
  unfold loadVal at h ⊢
  cases hr : rebuild 3 bs with
  | ok v => rfl
  | error f => rw [hr] at h; cases h

theorem pc_eq {d : D} {s : Site} (hs : d.c.site = s) : (sites P L g w).pc d = s.pc := by
  show d.c.site.pc = _; rw [hs]

/-- The state after a one-register load or a store, with the start state's facts. -/
theorem at_after {t : TState} {d : D} {s : Site} {ds : List Nat} {vs : List Value}
    (hs : d.c.site = s) (hat : (sites P L g w).AtD d t)
    (hoff : ∀ q ∈ Control.facts P L g d.c ++ dF L g d, q.1 ∉ ds) (hnd : ds.Nodup) :
    At { setRegs t ds vs with pc := t.pc + 1, sub := 0, acc := [] } (s.pc + 1)
      (ds.zip vs ++ (Control.facts P L g d.c ++ dF L g d)) := by
  obtain ⟨hp, -, -, hf, hF⟩ := hat
  obtain ⟨-, -, -, hskF⟩ := setRegsPreservesControl t ds vs
  refine ⟨?_, rfl, rfl, hskF.trans hf, (holds_append _ _ _).mpr
    ⟨holds_setRegs_zip t ds vs hnd, holds_setRegs_off hF hoff⟩⟩
  show t.pc + 1 = _; rw [hp, hs]

/-- **The last element of a scale load.** -/
theorem ds_scale {d : D} {r : Fin 4} {a : MemAccess} (hs : d.c.site = .scale r)
    (hc : kernel.code[(Site.scale r).pc]? = some ⟨none, .mem a⟩) (hk : a.kind = .load)
    (hnc : a.nc = false) (he : a.ext = .same) (hlen : a.regs.length = 4) (hnd : a.regs.Nodup)
    (hoff : ∀ q ∈ Control.facts P L g d.c, q.1 ∉ a.regs)
    (hR : ∀ w0 w1 w2 w3 : Nat, w0 < 2 ^ 32 → w1 < 2 ^ 32 → w2 < 2 ^ 32 → w3 < 2 ^ 32 →
      LocalReach kernel Assumptions.all L g ((Site.scale r).pc + 1)
        (a.regs.zip (words [w0, w1, w2, w3]) ++ Control.facts P L g d.c)
        (scaleFacts (scBase r) (scWord w0 w1 w2 w3))) :
    ValueStep (P := P) (w := w) L g d := by
  have hF0 : dF L g d = [] := dF_quiet (by rw [hs]; trivial)
  refine @dataQuietLoadSite kernel Assumptions.all L g (sites P L g w) (dF L g) d a
    (fun v d' => ∃ w0 w1 w2 w3, w0 < 2 ^ 32 ∧ w1 < 2 ^ 32 ∧
      w2 < 2 ^ 32 ∧ w3 < 2 ^ 32 ∧ d.c.acc ++ [v] = words [w0, w1, w2, w3] ∧
      dF L g d' = scaleFacts (scBase r) (scWord w0 w1 w2 w3))
    (fun h => h.2.1) (by rw [pc_eq (P := P) (L := L) (g := g) (w := w) hs]; exact hc)
    hk hnc he ?_ ?_ ?_
  · intro hm e d' hn
    obtain ⟨c', hc', hd⟩ := next_ctl hn
    rw [hlen] at hm
    have hm' : d.c.el + 1 < 4 := hm
    apply dF_quiet
    rw [dataNext_c hd]
    simp only [Control.succ, hs] at hc'
    split at hc'
    · obtain rfl := Option.some.inj (Option.some.inj hc').symm
      simp only [Control.scaleNext, hm', ↓reduceIte, hs]; trivial
    · cases hc'
  · intro hm x bs d' hn
    rw [hlen] at hm
    have hm' : ¬ d.c.el + 1 < 4 := hm
    obtain ⟨c', hc', hd⟩ := next_ctl hn
    simp only [Control.succ, hs] at hc'
    obtain rfl := Option.some.inj (Option.some.inj hc').symm
    simp only [dataNext, hs, hm', ↓reduceIte] at hd
    obtain ⟨sc, hsc, rfl⟩ := Option.map_eq_some_iff.mp hd
    obtain ⟨w0, w1, w2, w3, b0, b1, b2, b3, hl, hsw⟩ := scaleOf_some hsc
    have hv : loadVal bs = .bits 32 (BitVec.ofNat 64 w3) := by
      have := congrArg List.getLast? hl; simpa [words] using this
    refine ⟨loadVal bs, loadVal_ok hv, w0, w1, w2, w3, b0, b1, b2, b3, hl, ?_⟩
    simp [dF, Control.scaleNext, hm', hsw]
  · intro _ v d' t hq hat
    obtain ⟨w0, w1, w2, w3, b0, b1, b2, b3, hl, hdF⟩ := hq
    have e : t.acc ++ [v] = words [w0, w1, w2, w3] := by
      obtain ⟨-, -, ha, -⟩ := hat
      rw [← hl]; exact congrArg (· ++ [v]) ha
    rw [e, hdF]
    have hu := at_after (vs := words [w0, w1, w2, w3]) hs hat
      (by rw [hF0, List.append_nil]; exact hoff) hnd
    rw [hF0, List.append_nil] at hu
    exact hR w0 w1 w2 w3 b0 b1 b2 b3 _ hu

theorem acc_nil {d : D} {t : TState} (hat : (sites P L g w).AtD d t)
    (hi : (sites P L g w).inv d) (he : Control.elems d.c.site = 1) : t.acc = [] := by
  have h0 : d.c.el = 0 := by
    have : d.c.el < Control.elems d.c.site := hi
    omega
  obtain ⟨-, -, ha, -⟩ := hat
  exact ha.trans (by simp [Control.D.acc, h0])

/-- **A raw load** (any step): the successor's data facts from the word loaded. -/
theorem ds_rawG {d : D} {r : Fin 4} {s : Fin 8} {a : MemAccess} (hs : d.c.site = .raw r s)
    (hc : kernel.code[(Site.raw r s).pc]? = some ⟨none, .mem a⟩) (hk : a.kind = .load)
    (hnc : a.nc = false) (he : a.ext = .same) (hr : a.regs = [rawReg r s])
    (hoff : ∀ q ∈ Control.facts P L g d.c ++ dF L g d, q.1 ≠ rawReg r s)
    (hR : ∀ x : {x // WordOk x}, LocalReach kernel Assumptions.all L g ((Site.raw r s).pc + 1)
      ((rawReg r s, .bits 64 (BitVec.ofNat 64 x.1)) :: (Control.facts P L g d.c ++ dF L g d))
      (dF L g ⟨{ d.c with site := Control.rawNext r s }, d.sc, Function.update d.ws s.val x.1,
        d.scOk, update_ok d.wsOk s.val x⟩)) :
    ValueStep (P := P) (w := w) L g d := by
  refine @dataQuietLoadSite kernel Assumptions.all L g (sites P L g w) (dF L g) d a
    (fun v d' => ∃ x : {x // WordOk x},
      v = .bits 64 (BitVec.ofNat 64 x.1) ∧ d' = ⟨{ d.c with site := Control.rawNext r s }, d.sc,
        Function.update d.ws s.val x.1, d.scOk, update_ok d.wsOk s.val x⟩)
    (fun h => h.2.1) (by rw [pc_eq (P := P) (L := L) (g := g) (w := w) hs]; exact hc)
    hk hnc he ?_ ?_ ?_
  · intro hm; rw [hr] at hm; exact absurd hm (by simp)
  · intro _ x bs d' hn
    obtain ⟨c', hc', hd⟩ := next_ctl hn
    simp only [Control.succ, hs, Control.dataRd] at hc'
    obtain rfl := Option.some.inj (Option.some.inj hc').symm
    simp only [dataNext, hs] at hd
    obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.mp hd
    obtain ⟨-, hv⟩ := rawOf_some hy
    exact ⟨_, loadVal_ok hv, y, hv, rfl⟩
  · intro hi v d' t hq hat
    obtain ⟨x, rfl, rfl⟩ := hq
    rw [acc_nil hat hi (by rw [hs]; rfl), List.nil_append, hr]
    exact hR x _ (at_after hs hat (fun q hq => by simpa using hoff q hq) (List.nodup_singleton _))

/-- **Raw load 0 of a row**: the halfwords of its word. -/
theorem ds_raw0 {d : D} {r : Fin 4} {a : MemAccess} (hs : d.c.site = .raw r 0)
    (hc : kernel.code[(Site.raw r 0).pc]? = some ⟨none, .mem a⟩) (hk : a.kind = .load)
    (hnc : a.nc = false) (he : a.ext = .same) (hr : a.regs = [rawReg r 0])
    (hoff : ∀ q ∈ Control.facts P L g d.c ++ scaleFacts (scBase r) d.sc, q.1 ≠ rawReg r 0)
    (hR : ∀ x, x < 2 ^ 64 → LocalReach kernel Assumptions.all L g ((Site.raw r 0).pc + 1)
      ((rawReg r 0, .bits 64 (BitVec.ofNat 64 x)) ::
        (Control.facts P L g d.c ++ scaleFacts (scBase r) d.sc))
      (scaleFacts (scBase r) d.sc ++ halfFacts r 0 x)) :
    ValueStep (P := P) (w := w) L g d := by
  have hF : dF L g d = scaleFacts (scBase r) d.sc := by simp [dF, hs]
  apply ds_rawG hs hc hk hnc he hr (by rw [hF]; exact hoff)
  intro x
  rw [hF]
  have e : Control.rawNext r 0 = .raw r 1 := rfl
  obtain ⟨x, -, hx⟩ := x
  simpa [dF, e] using hR x hx

/-- **Raw load `s + 1` of a row**: the chunk of step `s`. -/
theorem ds_raw {d : D} {r : Fin 4} {s s1 : Fin 8} {a : MemAccess} (hs : d.c.site = .raw r s1)
    (h1 : s1.val = s.val + 1) (hn : Control.rawNext r s1 = .store r s)
    (hc : kernel.code[(Site.raw r s1).pc]? = some ⟨none, .mem a⟩) (hk : a.kind = .load)
    (hnc : a.nc = false) (he : a.ext = .same) (hr : a.regs = [rawReg r s1])
    (hoff : ∀ q ∈ Control.facts P L g d.c ++ (scaleFacts (scBase r) d.sc ++
      halfFacts r s (d.ws s)), q.1 ≠ rawReg r s1)
    (hR : ∀ x, x < 2 ^ 64 → LocalReach kernel Assumptions.all L g ((Site.raw r s1).pc + 1)
      ((rawReg r s1, .bits 64 (BitVec.ofNat 64 x)) ::
        (Control.facts P L g d.c ++ (scaleFacts (scBase r) d.sc ++ halfFacts r s (d.ws s))))
      ((scaleFacts (scBase r) d.sc ++ [(rawReg r s1, .bits 64 (BitVec.ofNat 64 x))]) ++
        [(chunkReg r s, dequantChunk (d.ws s) (selByte L g d.sc s))])) :
    ValueStep (P := P) (w := w) L g d := by
  have hF : dF L g d = scaleFacts (scBase r) d.sc ++ halfFacts r s (d.ws s) := by
    simp [dF, hs, h1]
  apply ds_rawG hs hc hk hnc he hr (by rw [hF]; exact hoff)
  intro x
  rw [hF]
  have h7 : s.val < 7 := by omega
  have hne : s.val ≠ s1.val := by omega
  obtain ⟨x, -, hx⟩ := x
  simpa [dF, hn, h7, chunkVal, Function.update_of_ne hne, ← h1] using hR x hx

/-- **A store** (any step): the successor's data facts from the start state's. -/
theorem ds_storeG {d : D} {r : Fin 4} {s : Fin 8} {a : MemAccess} (hs : d.c.site = .store r s)
    (hc : kernel.code[(Site.store r s).pc]? = some ⟨none, .mem a⟩) (hk : a.kind = .store)
    (hsr : a.srcs.length = 1)
    (hR : LocalReach kernel Assumptions.all L g ((Site.store r s).pc + 1)
      (Control.facts P L g d.c ++ dF L g d)
      (dF L g { d with c := { d.c with site := Control.storeNext r s } })) :
    ValueStep (P := P) (w := w) L g d := by
  refine storeDataSite (C := sites P L g w) (DataAt := fun d t => Holds t.regs (dF L g d))
    (d := d)
    (by rw [pc_eq hs]; exact hc) hk hsr ?_
  intro hi e d' t hn hat
  obtain ⟨c', hc', hd⟩ := next_ctl hn
  simp only [Control.succ, hs] at hc'
  obtain rfl := Option.some.inj (Option.some.inj hc').symm
  unfold dataNext at hd
  split at hd
  · rename_i h _; rw [hs] at h; cases h
  · rename_i h _; rw [hs] at h; cases h
  · obtain rfl := (Option.some.inj hd).symm
    have ha := acc_nil (t := t) hat hi (by rw [hs]; rfl)
    obtain ⟨hp, -, -, hf, hF⟩ := hat
    refine hR _ ⟨?_, rfl, ha, hf, hF⟩
    show t.pc + 1 = _; rw [hp, hs]

/-- **Store `s ≤ 5` of a row**: the halfwords of the next word. -/
theorem ds_store {d : D} {r : Fin 4} {s s2 : Fin 8} {a : MemAccess} (hs : d.c.site = .store r s)
    (h2 : s2.val = s.val + 2) (hn : Control.storeNext r s = .raw r s2)
    (hc : kernel.code[(Site.store r s).pc]? = some ⟨none, .mem a⟩) (hk : a.kind = .store)
    (hsr : a.srcs.length = 1)
    (hR : LocalReach kernel Assumptions.all L g ((Site.store r s).pc + 1)
      (Control.facts P L g d.c ++ ((scaleFacts (scBase r) d.sc ++
        [(rawReg r (s.val + 1), .bits 64 (BitVec.ofNat 64 (d.ws (s.val + 1))))]) ++
        [(chunkReg r s, chunkVal L g d s)]))
      (scaleFacts (scBase r) d.sc ++ halfFacts r (s.val + 1) (d.ws (s.val + 1)))) :
    ValueStep (P := P) (w := w) L g d := by
  apply ds_storeG hs hc hk hsr
  have h7 : s.val < 7 := by omega
  have h0 : s2.val ≠ 0 := by omega
  have e : s2.val - 1 = s.val + 1 := by omega
  simpa [dF, hs, hn, h7, h0, e] using hR

/-- **Store 6 of a row**: the last word's halfwords and chunk. -/
theorem ds_store6 {d : D} {r : Fin 4} {a : MemAccess} (hs : d.c.site = .store r 6)
    (hc : kernel.code[(Site.store r 6).pc]? = some ⟨none, .mem a⟩) (hk : a.kind = .store)
    (hsr : a.srcs.length = 1)
    (hR : LocalReach kernel Assumptions.all L g ((Site.store r 6).pc + 1)
      (Control.facts P L g d.c ++ ((scaleFacts (scBase r) d.sc ++
        [(rawReg r 7, .bits 64 (BitVec.ofNat 64 (d.ws 7)))]) ++ [(chunkReg r 6, chunkVal L g d 6)]))
      [(chunkReg r 7, dequantChunk (d.ws 7) (selByte L g d.sc 7))]) :
    ValueStep (P := P) (w := w) L g d := by
  apply ds_storeG hs hc hk hsr
  have e : Control.storeNext r 6 = .store r 7 := rfl
  simpa [dF, hs, e, chunkVal] using hR

/-! ### Quiet successors and the registers a load writes -/

/-- A site whose successors have no data facts. -/
@[expose]
def QuietSrc : Site → Prop
  | .scale _ => False
  | .raw _ _ => False
  | .store _ s => s.val = 7
  | _ => True

/-- **The successors of a quiet source are quiet.** -/
theorem quiet_succ {c c' : Control.D} {e : Event} (h : Control.succ P L g c e = some (some c'))
    (hq : QuietSrc c.site) : Quiet c'.site := by
  obtain ⟨site, el, ac, l0, l1, cnt, sb, pb⟩ := c
  cases site with
  | smr =>
    obtain rfl := Option.some.inj (Option.some.inj h)
    unfold Control.afterSmr Control.afterA
    dsimp only
    repeat' split
    all_goals exact .intro
  | lenA =>
    simp only [Control.succ] at h
    split at h
    · unfold ncWordNext at h
      split at h
      · obtain rfl := Option.some.inj (Option.some.inj h)
        unfold Control.afterA
        split <;> exact .intro
      · cases h
      · cases h
    · cases h
  | lenB =>
    simp only [Control.succ] at h
    split at h
    · unfold ncWordNext at h
      split at h
      · obtain rfl := Option.some.inj (Option.some.inj h)
        exact .intro
      · cases h
      · cases h
    · cases h
  | wq =>
    simp only [Control.succ] at h
    split at h
    · obtain rfl := Option.some.inj (Option.some.inj h)
      unfold Control.loopEntry
      repeat' split
      all_goals exact .intro
    · cases h
  | wraw | wsv =>
    simp only [Control.succ, Control.poll] at h
    split at h
    · obtain rfl := Option.some.inj (Option.some.inj h)
      split <;> exact .intro
    · cases h
  | scale | raw => exact hq.elim
  | store r s =>
    obtain rfl : s = 7 := Fin.ext hq
    obtain rfl := Option.some.inj (Option.some.inj h)
    show Quiet (Control.rowNext r)
    fin_cases r <;> exact .intro
  | fpx | arrD | bar =>
    obtain rfl := Option.some.inj (Option.some.inj h)
    exact .intro
  | arrF =>
    obtain rfl := Option.some.inj (Option.some.inj h)
    unfold Control.advance
    dsimp only
    split <;> exact .intro
  | exit => cases h

theorem key_scale {b sc : Nat} {q : Nat × Value} (h : q ∈ scaleFacts b sc) :
    b ≤ q.1 ∧ q.1 < b + 16 := by
  simp only [scaleFacts, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl <;> dsimp only <;> omega

/-- The control facts of a scale load leave its word registers. -/
theorem hoff_scale {d : D} {r : Fin 4} (hs : d.c.site = .scale r) {regs : List Nat}
    (h : ∀ k ∈ regs, k ∉ Control.ctlLive (Site.scale r).pc) :
    ∀ q ∈ Control.facts P L g d.c, q.1 ∉ regs := fun q hq hk =>
  not_mem_factsFrom (by rw [hs]; exact h _ hk) q hq rfl

/-- The facts before a raw load leave its register. -/
theorem hoff_raw {d : D} {r : Fin 4} {s1 : Fin 8} (hs : d.c.site = .raw r s1) (s : Fin 8) (y : Nat)
    (hk : rawReg r s1 ∉ Control.ctlLive (Site.raw r s1).pc) :
    ∀ q ∈ Control.facts P L g d.c ++ (scaleFacts (scBase r) d.sc ++ halfFacts r s y),
      q.1 ≠ rawReg r s1 := by
  intro q hq
  have h0 : 3837 ≤ rawReg r s1 := by unfold rawReg; split_ifs <;> omega
  have hr := r.isLt
  have hs8 := s.isLt
  rcases List.mem_append.mp hq with hq | hq
  · exact not_mem_factsFrom (by rw [hs]; exact hk) q hq
  rcases List.mem_append.mp hq with hq | hq
  · have := key_scale hq; unfold scBase at this; omega
  · simp only [halfFacts, halfReg, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl <;> dsimp only <;> omega

theorem hoff_raw0 {d : D} {r : Fin 4} (hs : d.c.site = .raw r 0)
    (hk : rawReg r 0 ∉ Control.ctlLive (Site.raw r 0).pc) :
    ∀ q ∈ Control.facts P L g d.c ++ scaleFacts (scBase r) d.sc, q.1 ≠ rawReg r 0 :=
  fun q hq => hoff_raw hs 0 0 hk q (by
    rcases List.mem_append.mp hq with h | h
    · exact List.mem_append_left _ h
    · exact List.mem_append_right _ (List.mem_append_left _ h))

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Dequant.Data

end

end

section

section

public section

/-! # Warpgroup 2's sites below pc 2695

The set-up's sites and the block's two waits are the only sites below pc 2695 (`small_site`); for
the role's time exports (`Dequant/Export/Time.lean`, `Dequant/Export/Wait.lean`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Dequant

/-- A site below pc 2695 is one of the set-up's or the block's two waits. -/
theorem small_site {s : Site} (h : s.pc < 2695) :
    s = .smr ∨ s = .lenA ∨ s = .lenB ∨ s = .wq ∨ s = .wraw ∨ s = .wsv := by
  cases s with
  | scale r => have := r.isLt; simp only [Site.pc, rowBase] at h; omega
  | raw r i =>
    have := r.isLt; have := i.isLt
    simp only [Site.pc, rowBase] at h
    split_ifs at h <;> omega
  | store r i =>
    have := r.isLt; have := i.isLt
    simp only [Site.pc, rowBase] at h
    split_ifs at h <;> omega
  | smr | lenA | lenB | wq | wraw | wsv => simp
  | _ => simp [Site.pc] at h

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Dequant

end

section

public section

/-! # Warpgroup 2's events by state: the table

The event a state of warpgroup 2 fires is the event of its site (`Ev`): the `setmaxnreg`
(increase to 208), the two `.nc` length reads, the poll of `bar_q_utccp` with parity 0, per
block the polls of the slot's raw-ready barrier with the parity word and of its SV-done barrier
with the opposite parity word, the shared reads of the scale bytes (four 4-byte elements at
`%r2338 + 512 + 9216 r`) and the raw words (8 bytes at `%r2359 + 9216 r + 64 s`), the 32 chunk
stores of 16 bytes at the slot's dequantized buffer (`chunkW`: row `r`, step `s` at
`2048 r + 8192 s` above the thread's first chunk), the proxy fence, the arrivals (count 1, no
bytes) on the slot's dequant-ready and raw-free barriers, named barrier 12 of the whole CTA
(384 threads) and the exit. An address-reading event may instead fault (`ub`). The obligations
are `Shape*.lean`; `dq_open` (`ShapeBase.lean`) opens one site's obligation. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Dequant
open PTX PTX.Proof Control
open PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Word

noncomputable section

/-- The shared words of the role's mbarriers (`%r2434`, and the loop's `%r2458`, `%r2461`,
`%r2783`, `%r2784` of the slot `b`). -/
abbrev qW (L : Launch) : BitVec 64 := addi (sbw L) 222784
abbrev rawW (L : Launch) (b : Bool) : BitVec 64 := addi (r2330W L b) 222808
abbrev svW (L : Launch) (b : Bool) : BitVec 64 := addi (r2330W L b) 222936
abbrev readyW (L : Launch) (b : Bool) : BitVec 64 := addi (r2330W L b) 222792
abbrev freeW (L : Launch) (b : Bool) : BitVec 64 := addi (r2330W L b) 222824
/-- The parity words of the raw-ready and SV-done polls (`%r2459`, `%r2462`) at parity `p`. -/
abbrev rawPar (p : Bool) : BitVec 64 := andi (zext16w (truncBits 16 (parB p))) 255
abbrev svPar (p : Bool) : BitVec 64 := andi (zext16w (xor16 (parB p))) 255
/-- The word of chunk `s` of row `r` (slot `b`): `%r2014`, and its 31 offsets `2048 r + 8192 s`
(`chunkOffs`). -/
@[expose]
def chunkW (L : Launch) (g : Nat) (b : Bool) (r : Fin 4) (s : Fin 8) : BitVec 64 :=
  if r.val = 0 ∧ s.val = 0 then r2014W L g b
  else addi (r2014W L g b) (Int.ofNat (2048 * r.val + 8192 * s.val))

/-- A poll of the word `x` with the parity of the word `q`, or undefined behaviour. -/
@[expose]
def PollEv (L : Launch) (g : Nat) (x q : BitVec 64) (e : Event) : Prop :=
  (∃ ok, e.kind = .wait (smLoc L g x 0) ((truncBits 32 q).toNat % 2) ok true .cta) ∨
    ∃ f, e.kind = .ub f

/-- The 32-bit word of the row's raw words (`%r2359` = `%r2338 + %r59`). -/
abbrev rawRowW (L : Launch) (g : Nat) (b : Bool) : BitVec 64 := add32 (r2338W L g b) (r59W L g)
/-- The offsets of row `r`'s scale vector (from `%r2338`) and of its raw word `s` (from
`%r2359`). -/
@[expose]
def scaleOff (r : Fin 4) : Int := 512 + 9216 * r.val
@[expose]
def rawOff (r : Fin 4) (s : Fin 8) : Int := 9216 * r.val + 64 * s.val

/-- A shared read of `n` bytes, element `j` of the access at the word `x` plus `off`, or undefined
behaviour. -/
@[expose]
def LoadEv (L : Launch) (g : Nat) (x : BitVec 64) (off : Int) (n j : Nat) (e : Event) : Prop :=
  (∃ a bs, e.kind = .rd a bs ∧ a.loc = (smLoc L g x off).at (n * j) ∧ a.size = n) ∨
    ∃ f, e.kind = .ub f

/-- A 16-byte write at the word `x`, or undefined behaviour. -/
@[expose]
def StoreEv (L : Launch) (g : Nat) (x : BitVec 64) (e : Event) : Prop :=
  (∃ a bs, e.kind = .wr a bs ∧ a.loc = smLoc L g x 0 ∧ a.size = 16) ∨ ∃ f, e.kind = .ub f

/-- The event kind of each site. -/
@[expose]
def EvK (L : Launch) (g : Nat) (d : D) (e : Event) : Prop :=
  match d.site with
  | .smr => ∃ inst, e.kind = .setMaxReg true 208 inst
  | .lenA | .lenB => (∃ a bs, e.kind = .nc a bs) ∨ ∃ f, e.kind = .ub f
  | .wq => PollEv L g (qW L) (i32 0) e
  | .wraw => PollEv L g (rawW L d.sb) (rawPar d.pb) e
  | .wsv => PollEv L g (svW L d.sb) (svPar d.pb) e
  | .scale r => LoadEv L g (r2338W L g d.sb) (scaleOff r) 4 d.el e
  | .raw r s => LoadEv L g (rawRowW L g d.sb) (rawOff r s) 8 0 e
  | .store r s => StoreEv L g (chunkW L g d.sb r s) e
  | .fpx => e.kind = .fenceProxy (.async (some (.shared .cta))) none
  | .arrD => e.kind = .arrive (smLoc L g (readyW L d.sb) 0) 0 1 true .cta
  | .arrF => e.kind = .arrive (smLoc L g (freeW L d.sb) 0) 0 1 true .cta
  | .bar => e.kind = .bar 12 none .sync
  | .exit => e.kind = .exit

/-- **The event-shape table of warpgroup 2**: the site's pc and kind. -/
@[expose]
def Ev (L : Launch) (g : Nat) (d : D) (e : Event) : Prop := e.pc = d.site.pc ∧ EvK L g d e

variable {A : List Assumption} {L : Launch} {g : Nat}

/-- The shared-memory window adds the offset to the low 32 bits of the address register. -/
theorem sharedWordAddress {t : TState} {base : Nat} {x : BitVec 64} {off : Int}
    (hr : t.regs base = some (.bits 32 x)) :
    effAddr L g t .shared base off = .ok (smLoc L g x off) := by
  simp [effAddr, sharedEffAddr, readBits, readReg, hr, smLoc, bind, Except.bind, pure, Except.pure]

/-- A weak store of the first element through a 32-bit shared address register: a write at
the register's word of `w / 8` bytes, or undefined behaviour. -/
theorem fires_store_reg {t : TState} {w base pc : Nat} {srcs : List Opnd} {x : BitVec 64}
    {e : Event} {o : Option TState} (hr : t.regs base = some (.bits 32 x)) (hs : t.sub = 0)
    (hf : Fires pc (storeTmpl L g t .shared w base 0 srcs) e o) :
    (∃ a bs, e.kind = .wr a bs ∧ a.loc = smLoc L g x 0 ∧ a.size = w / 8) ∨
      ∃ f, e.kind = .ub f := by
  simp only [storeTmpl, sharedWordAddress hr, hs, elemAcc, bind, Except.bind, smLoc] at hf
  split_ifs at hf
  · simp only [throw, throwThe, MonadExceptOf.throw, Fires] at hf
    exact .inr ⟨_, congrArg Event.kind hf.1⟩
  · simp only [pure, Except.pure] at hf
    split at hf
    · simp only [Fires] at hf
      exact .inr ⟨_, congrArg Event.kind hf.1⟩
    · split at hf
      · simp only [Fires] at hf
        exact .inr ⟨_, congrArg Event.kind hf.1⟩
      · simp only [Fires] at hf
        refine .inl ⟨_, _, congrArg Event.kind hf.1, ?_, rfl⟩
        simp [smLoc, Loc.at]

/-- A weak shared load through a 32-bit address register: element `j` of the access at the
register's word plus the offset, or undefined behaviour. -/
theorem fires_load_ev {t : TState} {w base pc n j : Nat} {ds : List Nat} {off off' : Int}
    {x : BitVec 64} {e : Event} {o : Option TState} (hr : t.regs base = some (.bits 32 x))
    (hoff : off = off') (hw : w / 8 = n) (hj : t.sub = j)
    (hf : Fires pc (loadTmpl A L g t .shared false w ds base off) e o) :
    LoadEv L g x off' n j e := by
  subst hoff hw hj
  simp only [loadTmpl, sharedWordAddress hr, smLoc, elemAcc, bind, Except.bind, Bool.false_eq_true,
    ↓reduceIte] at hf
  by_cases hm : w / 8 = 0 ∨
      (truncBits 32 (truncBits 32 x + BitVec.ofInt 64 off)).toNat % (w / 8 * ds.length) ≠ 0
  · simp only [hm, ↓reduceIte, throw, throwThe, MonadExceptOf.throw, Fires] at hf
    exact .inr ⟨_, congrArg Event.kind hf.1⟩
  · simp only [hm, ↓reduceIte, pure, Except.pure, Fires] at hf
    obtain ⟨bs, -, he, -⟩ := hf
    exact .inl ⟨_, bs, congrArg Event.kind he, by simp [smLoc], rfl⟩

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Dequant

end

section

public section

/-! # Warpgroup 2's ledger classes

The definitions of `Dequant/Ledger.lean`, apart from its step facts (the glued machine's classes
`Cls` import only these). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Dequant
open PTX PTX.Proof

noncomputable section

/-- The event classes of the ledger. -/
inductive Cnt where
  /-- mbarrier arrivals on an object. -/
  | arrive (l : Loc)
  /-- Successful polls of an object. -/
  | acq (l : Loc)
  /-- Named-barrier arrivals on an id. -/
  | bar (id : Nat)
  /-- Memory stores. -/
  | st
  /-- Undefined behaviour. -/
  | ub
  deriving DecidableEq, Repr

/-- An event at a pc of the role's code. -/
@[expose]
def inRole (e : Event) : Bool := decide (2606 ≤ e.pc ∧ e.pc ≤ 3610)

/-- The class of an event's kind, if any (a failed poll, a load and a fence are in none). -/
@[expose]
def kindOf (e : Event) : Option Cnt :=
  match e.kind with
  | .arrive m .. => some (.arrive m)
  | .wait m _ true .. => some (.acq m)
  | .bar i .. => some (.bar i)
  | .wr .. => some .st
  | .ub _ => some .ub
  | _ => none

/-- **The classes of an event**: its kind class, at a pc of the role. -/
@[expose]
def cls (c : Cnt) (e : Event) : Bool := inRole e && decide (kindOf e = some c)

/-- An event outside the role's pcs is in no class. -/
theorem cls_of_not_inRole {e : Event} (h : inRole e = false) (c : Cnt) : cls c e = false := by
  simp [cls, h]


end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Dequant

end

section

public section

/-! # Helpers for warpgroup 2's shape obligations

`ring_m8`: a slot's barrier word is 8-byte aligned; `readW`: a register read of a stated word;
the tactics `dq_open` (open one site's obligation: the facts `hF`, the pc `hpc`, the sub-step
`hsub`, the instruction by its lookup, the table's row) and `rg r` (a register's fact). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Dequant
open PTX PTX.Proof Control
open PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Word

noncomputable section

variable {P : Params} {L : Launch} {m : Mem0} {g : Nat}

/-- A slot's barrier word, `c` above the slot's 8-byte step from the shared base (`c` a multiple
of 8), is 8-byte aligned. -/
theorem ring_m8 (hp : Pre P L m) (b : Bool) {c : Nat} (hc : c % 8 = 0) :
    (truncBits 32 (truncBits 32 (addi (r2330W L b) c) + BitVec.ofInt 64 0)).toNat % 8 = 0 := by
  have h1 := hp.sharedAlignment
  have h2 := hp.sharedBase
  have h3 := hp.sharedRange
  unfold sharedBytes at h3
  have hs : shl (slW b) 3 = BitVec.ofNat 64 (if b then 8 else 0) := by cases b <;> decide
  simp only [r2330W, hs]
  cases b <;>
  simp only [add32, addi, r32, i32, sbw, truncBits, BitVec.toNat_ofNat, BitVec.toNat_add,
    BitVec.toNat_ofInt, Bool.false_eq_true, ↓reduceIte] <;> omega

/-- A 32-bit read of a register holding a word. -/
theorem readW {t : TState} {r w : Nat} {x : BitVec 64} (h : t.regs r = some (.bits w x)) :
    readBits L g t 32 (.reg r) = .ok (truncBits 32 x) := by
  simp [readBits, readReg, h, bind, Except.bind, pure, Except.pure]

set_option hygiene false in
/-- Open the shape obligation of a concrete site. -/
macro "dq_open_with " lookup:tacticSeq : tactic => `(tactic| (
  intro t ins e o hat hi hc hf
  obtain ⟨hpc, hsub, -, -, hF⟩ := hat
  try dsimp only [sites, facts, Site.pc, rowBase, Fin.isValue,
    Fin.val_zero, Fin.val_one, Fin.val_two] at hpc hsub hc hF ⊢
  try simp only [Nat.reduceMul, Nat.reduceAdd, Nat.reduceSub, ↓reduceIte, Nat.reduceLT,
    Nat.reduceEqDiff, Fin.isValue, Fin.val_ofNat, Nat.reduceMod] at hpc hc hF ⊢
  obtain rfl := Option.some.inj (hc.symm.trans (by $lookup))
  try simp only [EvK, PollEv, LoadEv, StoreEv]))

macro "dq_open" : tactic => `(tactic| dq_open_with cert_code)

set_option hygiene false in
/-- A register's fact at an opened site. -/
macro "rg " r:num : term => `(holds_mem hF (mem_factsFrom (r := $r) (by decide +kernel)))

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Dequant

end

section

public section

/-! # Warpgroup 2's events by state: the set-up, the polls, the arrivals, the barrier, the exit -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Dequant
open PTX PTX.Proof Control
open PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Word

noncomputable section
set_option maxRecDepth 100000

variable {P : Params} {L : Launch} {m : Mem0} {g : Nat} {w : BitVec 64}

theorem shapeAt_smr (d : D) (hs : d.site = .smr) : SiteFires P L g w d (EvK L g d) := by
  obtain ⟨s, el, ac, l0, l1, cnt, sb, pb⟩ := d
  cases hs
  dq_open_with exact DequantV5.acquireCode
  obtain ⟨inst, he, _⟩ := DequantV5.acquire DequantV5.acquireCode hf
  exact ⟨inst, congrArg Event.kind he⟩

theorem shapeAt_len (d : D) (hs : d.site = .lenA ∨ d.site = .lenB) :
    SiteFires P L g w d (EvK L g d) := by
  obtain ⟨s, el, ac, l0, l1, cnt, sb, pb⟩ := d
  rcases hs with hs | hs <;> cases hs <;> dq_open <;> exact ncLoad_event hf

theorem shapeAt_wq (d : D) (hs : d.site = .wq) : SiteFires P L g w d (EvK L g d) := by
  obtain ⟨s, el, ac, l0, l1, cnt, sb, pb⟩ := d
  cases hs
  dq_open
  exact (pollAtWord (by rw [hpc]; decide) (rg 2434) (rg 2435) hf).imp id
    fun ⟨f, he, _⟩ => ⟨f, he⟩

theorem shapeAt_wraw (d : D) (hs : d.site = .wraw) : SiteFires P L g w d (EvK L g d) := by
  obtain ⟨s, el, ac, l0, l1, cnt, sb, pb⟩ := d
  cases hs
  dq_open
  exact (pollAtWord (by rw [hpc]; decide) (rg 2458) (rg 2459) hf).imp id
    fun ⟨f, he, _⟩ => ⟨f, he⟩

theorem shapeAt_wsv (d : D) (hs : d.site = .wsv) : SiteFires P L g w d (EvK L g d) := by
  obtain ⟨s, el, ac, l0, l1, cnt, sb, pb⟩ := d
  cases hs
  dq_open
  exact (pollAtWord (by rw [hpc]; decide) (rg 2461) (rg 2462) hf).imp id
    fun ⟨f, he, _⟩ => ⟨f, he⟩

theorem shapeAt_fpx (d : D) (hs : d.site = .fpx) : SiteFires P L g w d (EvK L g d) := by
  obtain ⟨s, el, ac, l0, l1, cnt, sb, pb⟩ := d
  cases hs
  dq_open_with exact DequantV5.fenceCode
  exact congrArg Event.kind (DequantV5.fence DequantV5.fenceCode hf).1

theorem shapeAt_arrD (hp : Pre P L m) (d : D) (hs : d.site = .arrD) :
    SiteFires P L g w d (EvK L g d) := by
  obtain ⟨s, el, ac, l0, l1, cnt, sb, pb⟩ := d
  cases hs
  dq_open_with exact Shard7.code_mbarArrive_8
  have ha := holds_mem hF (mem_factsFrom (r := Regs.reg_mbarArrive_8_addr) (by decide +kernel))
  exact arriveAt (by rw [hpc]; decide) rfl rfl
    (mbarLoc_word ha (ring_m8 hp sb (by decide))) hf

theorem shapeAt_arrF (hp : Pre P L m) (d : D) (hs : d.site = .arrF) :
    SiteFires P L g w d (EvK L g d) := by
  obtain ⟨s, el, ac, l0, l1, cnt, sb, pb⟩ := d
  cases hs
  dq_open_with exact Shard7.code_mbarArrive_9
  have ha := holds_mem hF (mem_factsFrom (r := Regs.reg_mbarArrive_9_addr) (by decide +kernel))
  exact arriveAt (by rw [hpc]; decide) rfl rfl
    (mbarLoc_word ha (ring_m8 hp sb (by decide))) hf

theorem shapeAt_bar (hp : Pre P L m) (d : D) (hs : d.site = .bar) :
    SiteFires P L g w d (EvK L g d) := by
  obtain ⟨s, el, ac, l0, l1, cnt, sb, pb⟩ := d
  cases hs
  dq_open_with exact Shard7.code_bar_15
  have hid := holds_mem hF (mem_factsFrom (r := Regs.reg_bar_15_src0) (by decide +kernel))
  have hn := holds_mem hF (mem_factsFrom (r := Regs.reg_bar_15_src1) (by decide +kernel))
  have he := (DequantV5.closingBar Shard7.code_bar_15 hid hn hf).1
  simpa [hp.block] using congrArg Event.kind he

theorem shapeAt_exit (d : D) (hs : d.site = .exit) : SiteFires P L g w d (EvK L g d) := by
  intro t ins e o _ _ hc hf
  have hp : d.site.pc = 3611 := by rw [hs]; rfl
  simpa only [EvK, hs] using congrArg Event.kind (ReturnV5.fired hp hc hf).1

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Dequant

end

section

public section

/-! # Warpgroup 2's events by state: the rows' reads and chunk stores -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Dequant
open PTX PTX.Proof Control
open PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Word

noncomputable section
set_option maxRecDepth 100000

variable {P : Params} {L : Launch} {m : Mem0} {g : Nat} {w : BitVec 64}

theorem shapeAt_scale (d : D) (hs : ∃ r, d.site = .scale r) :
    SiteFires P L g w d (EvK L g d) := by
  obtain ⟨s, el, ac, l0, l1, cnt, sb, pb⟩ := d
  obtain ⟨r, hs⟩ := hs
  cases hs
  fin_cases r <;> dq_open <;>
  · change Fires _ (loadTmpl _ L g t .shared false _ _ _ _) e o at hf
    exact fires_load_ev (holds_mem hF (mem_factsFrom (by decide +kernel))) (by decide) rfl hsub hf

theorem shapeAt_raw (d : D) (hs : ∃ r i, d.site = .raw r i) :
    SiteFires P L g w d (EvK L g d) := by
  obtain ⟨s, el, ac, l0, l1, cnt, sb, pb⟩ := d
  obtain ⟨r, i, hs⟩ := hs
  cases hs
  fin_cases r <;> fin_cases i <;> dq_open <;>
  · change Fires _ (loadTmpl _ L g t .shared false _ _ _ _) e o at hf
    exact fires_load_ev (holds_mem hF (mem_factsFrom (by decide +kernel))) (by decide) rfl
      (hsub.trans (by change el < 1 at hi; omega)) hf

theorem shapeAt_store (d : D) (hs : ∃ r i, d.site = .store r i) :
    SiteFires P L g w d (EvK L g d) := by
  obtain ⟨s, el, ac, l0, l1, cnt, sb, pb⟩ := d
  obtain ⟨r, i, hs⟩ := hs
  cases hs
  fin_cases r <;> fin_cases i <;>
    dq_open <;>
  · have h0 : t.sub = 0 := hsub.trans (by change el < 1 at hi; omega)
    change Fires _ (storeTmpl L g t .shared _ _ 0 _) e o at hf
    refine fires_store_reg (holds_mem hF (mem_factsFrom ?_)) h0 hf
    decide +kernel

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Dequant

end

section

public section

/-! # Warpgroup 2's events by state

`shape`: the event a state of warpgroup 2 fires is its site's (`Ev.lean`), from the obligations
of `ShapeSetup.lean` and `ShapeRows.lean`. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Dequant
open PTX PTX.Proof Control

noncomputable section

variable {P : Params} {L : Launch} {m : Mem0} {g : Nat} {w : BitVec 64}

/-- The event kind a state of warpgroup 2 fires is its site's. -/
theorem shapeK (hp : Pre P L m) : ∀ {d : D}, SiteFires P L g w d (EvK L g d) := by
  intro d
  cases hs : d.site with
  | smr => exact shapeAt_smr d hs
  | lenA => exact shapeAt_len d (.inl hs)
  | lenB => exact shapeAt_len d (.inr hs)
  | wq => exact shapeAt_wq d hs
  | wraw => exact shapeAt_wraw d hs
  | wsv => exact shapeAt_wsv d hs
  | scale r => exact shapeAt_scale d ⟨r, hs⟩
  | raw r i => exact shapeAt_raw d ⟨r, i, hs⟩
  | store r i => exact shapeAt_store d ⟨r, i, hs⟩
  | fpx => exact shapeAt_fpx d hs
  | arrD => exact shapeAt_arrD hp d hs
  | arrF => exact shapeAt_arrF hp d hs
  | bar => exact shapeAt_bar hp d hs
  | exit => exact shapeAt_exit d hs

/-- **The event a state of warpgroup 2 fires is the event of its site, at its pc.** -/
theorem shape (hp : Pre P L m) : ∀ {d : D}, SiteFires P L g w d (Ev L g d) :=
  fun hat hi hc hf => ⟨PTX.Proof.fires_event_pc hf, shapeK hp hat hi hc hf⟩


end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Dequant

end

section

public section

/-! # Warpgroup 2's length loads read the row's words

-- domain: consistent

The event a warpgroup-2 state at a length load fires (`Dequant.Nc`'s `deq_topk`, `deq_extra`) is
the `.nc` read of the four bytes of the row's word (`topk_read`, `extra_read`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Dequant.Control
open PTX PTX.Proof
open PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Word

noncomputable section

variable {P : Params} {L : Launch} {m : Mem0} {g : Nat} {w : BitVec 64}
  {d : D} {t : TState} {ins : Instr} {e : Event} {o : Option TState}

/-- **The top-k length load reads the row's word.** -/
theorem topk_read (hp : Pre P L m) {x : Nat} (hx : P.topkLenBase = some x)
    (hs : d.site = .lenA) (hat : (sites P L g w).AtD d t) (hi : (sites P L g w).inv d)
    (hc : kernel.code[(sites P L g w).pc d]? = some ins)
    (hf : Fires ((sites P L g w).pc d) (eventTmpl Assumptions.all L g t ins.op) e o) :
    ∃ bs, ReadsLaunchWord e (x + 4 * ctaidY L g) bs := by
  obtain ⟨-, hal, hrange⟩ := hp.topkLenAddressable x hx
  obtain ⟨hpc, hsub, -, -, hF⟩ := hat
  have hpd : d.site.pc = 2620 := by simp [hs, Site.pc]
  change kernel.code[d.site.pc]? = some ins at hc
  change Fires d.site.pc _ e o at hf
  rw [hpd] at hpc hc hf
  have hreg := holds_mem hF (mem_factsFrom (r := 3833) (by rw [hs]; decide))
  simp only [valueOf, values, valuesSetup, valuesLoop, chunkOffs, List.map, List.lookup,
    List.cons_append, List.nil_append, hx, Option.getD_some] at hreg
  norm_num at hreg
  obtain rfl := Option.some.inj (hc.symm.trans Shard5.code_load_43)
  have hs0 : t.sub = 0 := by
    have h1 : d.el < elems d.site := hi
    rw [hs] at h1
    simp only [elems] at h1
    rw [hsub]
    show d.el = 0
    omega
  exact len_read hp hrange hal hpc hs0 hreg (by decide) hf

/-- **The extra length load reads the row's word.** -/
theorem extra_read (hp : Pre P L m) {x : Nat} (hx : P.extraTopkLenBase = some x)
    (hs : d.site = .lenB) (hat : (sites P L g w).AtD d t) (hi : (sites P L g w).inv d)
    (hc : kernel.code[(sites P L g w).pc d]? = some ins)
    (hf : Fires ((sites P L g w).pc d) (eventTmpl Assumptions.all L g t ins.op) e o) :
    ∃ bs, ReadsLaunchWord e (x + 4 * ctaidY L g) bs := by
  obtain ⟨-, hal, hrange⟩ := hp.extraTopkLenAddressable x hx
  obtain ⟨hpc, hsub, -, -, hF⟩ := hat
  have hpd : d.site.pc = 2630 := by simp [hs, Site.pc]
  change kernel.code[d.site.pc]? = some ins at hc
  change Fires d.site.pc _ e o at hf
  rw [hpd] at hpc hc hf
  have hreg := holds_mem hF (mem_factsFrom (r := 3835) (by rw [hs]; decide))
  simp only [valueOf, values, valuesSetup, valuesLoop, chunkOffs, List.map, List.lookup,
    List.cons_append, List.nil_append, hx, Option.getD_some] at hreg
  norm_num at hreg
  obtain rfl := Option.some.inj (hc.symm.trans Shard5.code_load_44)
  have hs0 : t.sub = 0 := by
    have h1 : d.el < elems d.site := hi
    rw [hs] at h1
    simp only [elems] at h1
    rw [hsub]
    show d.el = 0
    omega
  exact len_read hp hrange hal hpc hs0 hreg (by decide) hf

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Dequant.Control

end

section

public section

/-! # Warpgroup 2's two length loads read the row's lengths

-- domain: consistent

At a length load whose pointer is set, the state's event is the `.nc` read of the row's four
bytes (`len_read`, `Lib/LenRead.lean`); in a consistent execution it returns the row's length
word (`rebuild_topk`, `rebuild_extra`), so the machine continues with that word (`deq_topk`,
`deq_extra`), as the TMA warp's (`Tma/Nc.lean`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Dequant.Control
open PTX PTX.Proof
open PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Word

noncomputable section

variable {P : Params} {L : Launch} {m : Mem0} {g : Nat} {w : BitVec 64}

section
variable {X : Execution} {i : EvId} {d : D} {t : TState} {ins : Instr} {e : Event}
  {o : Option TState}
  (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X) (hget : X.get i = some e)
  (hat : (sites P L g w).AtD d t) (hi : (sites P L g w).inv d)
  (hc : kernel.code[(sites P L g w).pc d]? = some ins)
  (hf : Fires ((sites P L g w).pc d) (eventTmpl Assumptions.all L g t ins.op) e o)
include hp hX hget hat hi hc hf

/-- **The top-k length load continues with the row's length.** -/
theorem deq_topk (hptr : eqz64 (pw8 (P.topkLenBase.getD 0)) = false) (hs : d.site = .lenA) :
    succ P L g d e =
      some (some (afterA P { d with l0 := BitVec.ofNat 64 (P.topkLen (ctaidY L g)) })) := by
  obtain ⟨x, hx⟩ := len_ptr hptr
  obtain ⟨bs, hk, hpcE⟩ := topk_read hp hx hs hat hi hc hf
  have hr := rebuild_topk hp hX (ctaid_lt hp g).2 hx hget ⟨hk, hpcE⟩
  simp [succ, hs, ncWordNext, hk, hr, b32]

/-- **The extra length load continues with the row's length.** -/
theorem deq_extra (hptr : eqz64 (pw8 (P.extraTopkLenBase.getD 0)) = false)
    (hs : d.site = .lenB) :
    succ P L g d e =
      some (some { d with site := .wq, l1 := BitVec.ofNat 64 (P.extraTopkLen (ctaidY L g)) }) := by
  obtain ⟨x, hx⟩ := len_ptr hptr
  obtain ⟨bs, hk, hpcE⟩ := extra_read hp hx hs hat hi hc hf
  have hr := rebuild_extra hp hX (ctaid_lt hp g).2 hx hget ⟨hk, hpcE⟩
  simp [succ, hs, ncWordNext, hk, hr, b32]

end

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Dequant.Control

end

section

-- domain: valid-rows
public section

/-! # Strict twins of the data runs: the shared lemmas

The proofs in `Continuations` state the run between two events of a data site
as an exact segment (`Seg`), from the facts after the event to the successor's facts, control facts
included: the run reads and writes data registers only, so the successor's control facts are carried
across it (`frameLocalSegment`). `SegD.strict` makes the conditional run a strict segment, and
`ctl_sub` gives the control facts the frame carries from those the state has. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Dequant.Data
open PTX PTX.Proof PTX.Kernels.FlashMlaSparseDecodeH64

noncomputable section

/-- Facts that are among those of a holding list hold. -/
theorem holds_sub {R : Nat → Option Value} {F F' : List (Nat × Value)} (h : Holds R F')
    (hs : ∀ x ∈ F, x ∈ F') : Holds R F :=
  holds_of_mem fun _ _ hm => holds_mem h (hs _ hm)

/-- Facts of the state's value table over registers live at its site are among its control
facts. -/
theorem ctl_sub {P : Params} {L : Launch} {g : Nat} {c : Control.D} {s : Site} {l : List Nat}
    (hc : c.site = s) (hl : ∀ r ∈ l, r ∈ Control.ctlLive s.pc) :
    ∀ x ∈ factsFrom l (Control.valueOf P L g c), x ∈ Control.facts P L g c := by
  intro x hx
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hx
  exact List.mem_map.mpr ⟨r, by rw [hc]; exact hl r hr, rfl⟩

/-- The facts over live registers: those not written by a run, and those it wrote. -/
theorem holds_ctl_split {R : Nat → Option Value} {live W : List Nat} {v : Nat → Value}
    (hH : Holds R (factsFrom (live.filter fun r => !W.contains r) v))
    (hW : ∀ r ∈ W, R r = some (v r)) : Holds R (factsFrom live v) := by
  refine holds_of_mem fun r x hm => ?_
  obtain ⟨r', hr', hx⟩ := List.mem_map.mp hm
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hx
  by_cases hw : r' ∈ W
  · exact hW r' hw
  · exact holds_mem hH (mem_factsFrom (List.mem_filter.mpr ⟨hr', by simpa using hw⟩))

/-- A run under its condition, as an exact segment between restated facts. -/
theorem SegD.strict {K : Kernel} {A : List Assumption} {L : Launch} {g n s b : Nat}
    {F F' G G' : List (Nat × Value)} {C : Prop} (h : SegD K A L g n s F b G C) (hC : C)
    (hF : ∀ R, Holds R F' → Holds R F) (hG : ∀ R, Holds R G → Holds R G') :
    ∃ n, Seg K A L g n s F' b G' :=
  ⟨n, ((h.seg hC).weaken_end hG).weaken_start hF⟩

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Dequant.Data

end

section

public section

/-! # Warpgroup 2 register segments and length-load transitions -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Dequant.Control
open PTX PTX.Proof

/-- Follow a 32-bit word. -/
@[expose]
def word32 (v : Value) (f : BitVec 64 → D) : Option (Option D) :=
  match v with
  | .bits 32 x => some (some (f x))
  | _ => some none

/-- A length load's successor, by the value its bytes rebuild to. -/
theorem ncNext_eq {f : BitVec 64 → D} {bs : List (Option Byte)} :
    ncWordNext f bs = match rebuild 3 bs with | .ok v => word32 v f | .error _ => none := by
  unfold ncWordNext word32
  rcases h : rebuild 3 bs with _ | v
  · rfl
  · dsimp only
    rcases v with ⟨n, x⟩ | _ <;> try rfl
    all_goals
      by_cases hn : n = 32
      · subst hn; rfl
      · simp [hn]

/-- Warpgroup 2's segments, closed by the table's terms. -/
macro "dq_segS" : tactic => `(tactic| (
  intro t h
  cert_path h using first |
    (simp only [slW, parB, Bool.not_true, Bool.not_false]; decide +kernel) | cert_close))

set_option hygiene false in
macro "dq_state " d:ident : tactic => `(tactic|
  obtain ⟨s, el, ac, l0, l1, cnt, sb, pb⟩ := $d)

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Dequant.Control

end

section

public section

/-! # Helpers for the dequantizer's step obligations

* `one_el`: a site of one element is stepped at element 0 (at any other element the invariant
  is false and the obligation is void).
* `dq_site` opens a one-element site at element 0 and `dq_seg` checks its local path. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Dequant.Control
open PTX PTX.Proof

variable {P : Params} {L : Launch} {g : Nat} {w : BitVec 64}

/-- A site of one element: the obligation at element 0 is the obligation. -/
theorem one_el {d : D} (h1 : elems d.site = 1)
    (h : (sites P L g w).StepAt { d with el := 0 }) : (sites P L g w).StepAt d := by
  have key : (sites P L g w).inv d → d = { d with el := 0 } := by
    intro hi
    change d.el < elems d.site at hi
    cases d; simp only [D.mk.injEq]; simp_all
  exact ⟨fun hi => key hi ▸ h.site (by rw [← key hi]; exact hi),
    fun ins ht hi => key hi ▸ h.step ins (key hi ▸ ht) (key hi ▸ hi)⟩

set_option hygiene false in
/-- Open a one-element site's state `d` (hypothesis `hs` names its site) at element 0. -/
macro "dq_site" : tactic => `(tactic| (
  obtain ⟨s, el, ac, l0, l1, cnt, sb, pb⟩ := d
  dsimp only at hs; subst hs
  refine one_el rfl ?_))

set_option hygiene false in
/-- A control segment of warpgroup 2 between two states' facts. -/
macro "dq_seg" : tactic => `(tactic| (
  try dsimp only [sites, facts, Site.pc, rowBase, Bool.not_true, Bool.not_false, ↓reduceIte]
  ctl_seg))

/-- A scalar data load at a state of element 0 into a register that is not a control register
live at its pc: any payload goes on to `dn` by a segment. -/
theorem loadAt {d dn : D} {a : MemAccess} {r pc : Nat} (hp : d.site.pc = pc)
    (hc : kernel.code[pc]? = some ⟨none, .mem a⟩) (hl : (Op.mem a).isLocal = false)
    (hk : a.kind = .load) (hnc : a.nc = false) (hx : a.ext = .same) (hr : a.regs = [r])
    (hoff : r ∉ ctlLive pc) (he : d.el = 0) (hz : dn.el = 0)
    (hn : ∀ x bs, succ P L g d ⟨pc, .rd x bs⟩ = some (some dn)) (hi : elems dn.site = 1)
    (seg : SegU kernel Assumptions.all L g (pc + 1) (facts P L g d) dn.site.pc (facts P L g dn)) :
    (sites P L g w).StepAt d := by
  subst hp
  exact discardLoadSite (C := sites P L g w) (facts := facts P L g)
    (fun _ _ => Iff.rfl) trivial hc hl hk hnc hx hr he
    (by simp only [D.acc, he, ↓reduceIte]) hz (by simp only [D.acc, hz, ↓reduceIte])
    hn (by change dn.el < _; omega)
    (by change _ ∉ (factsFrom _ _).map Prod.fst; rw [factsFrom_keys]; exact hoff) seg

/-- An element of a row's scale load (four elements, the bytes not tracked): before the last the
machine counts the element at the same pc, after the last it goes on to the row's first raw
load by a segment. -/
theorem scaleAt {d : D} {r : Fin 4} {a : MemAccess} {pc : Nat} (hsite : d.site = .scale r)
    (hp : d.site.pc = pc) (hc0 : kernel.code[pc]? = some ⟨none, .mem a⟩)
    (hl : (Op.mem a).isLocal = false) (hk : a.kind = .load) (hnc : a.nc = false)
    (hx : a.ext = .same) (hlen : a.regs.length = 4) (hoff : ∀ x ∈ ctlLive pc, x ∉ a.regs)
    (seg : SegU kernel Assumptions.all L g (pc + 1) (facts P L g d) (Site.raw r 0).pc
      (facts P L g { d with site := .raw r 0, el := 0, ac := [] })) :
    (sites P L g w).StepAt d := by
  refine vectorReadSite (C := sites P L g w) (facts := facts P L g) (dok := scaleNext r d)
    (dbad := scaleNext r d (.pred false)) (fun _ _ => Iff.rfl) trivial
    (by rw [← hp] at hc0; exact hc0) hl hk hnc hx (fun x bs v hv => ?_) (fun x bs f hf => ?_)
    (fun hm v => ?_) rfl (by rw [hp]; exact hoff) (fun hm v => ?_)
  · simp only [sites, succ, hsite, hv, Except.toOption, Option.getD_some]
  · simp only [sites, succ, hsite, hf, Except.toOption, Option.getD_none]
  · have h4 : d.el + 1 < 4 := by rw [hlen] at hm; exact hm
    have he : scaleNext r d v = { d with el := d.el + 1, ac := D.acc d ++ [v] } := ite_eq_left h4
    rw [he]
    exact ⟨rfl, rfl, by simp only [D.acc, Nat.add_one_ne_zero, ↓reduceIte], rfl,
      by show d.el + 1 < elems d.site; rw [hsite]; exact h4⟩
  · have h4 : ¬ d.el + 1 < 4 := by rw [hlen] at hm; exact hm
    have he : scaleNext r d v = { d with site := .raw r 0, el := 0, ac := [] } := ite_eq_right h4
    rw [he]
    refine ⟨rfl, rfl, Nat.one_pos, ?_⟩
    rw [← hp] at seg; exact seg

set_option hygiene false in
/-- A raw-word load at code lemma `c`: any payload goes on to the next site by a segment. -/
macro "raw_at " c:term:max : tactic => `(tactic| (
  refine loadAt (by rfl) $c rfl rfl rfl rfl rfl (by decide +kernel) rfl rfl (fun _ _ => rfl) rfl ?_
  dq_seg))

set_option hygiene false in
/-- A chunk store at code lemma `c`: on to the next site by a segment. -/
macro "st_at " c:term:max : tactic => `(tactic| (
  refine scalarStoreSite (C := sites P L g w) (facts := facts P L g)
    (fun _ _ => Iff.rfl) trivial $c rfl rfl rfl (fun _ => rfl) rfl rfl rfl rfl
    (by dsimp only [sites, storeNext, rowNext]; decide) ?_
  dq_seg))

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Dequant.Control

end

section

public section

/-! # Warpgroup 2's obligations in row 3 of a block (pcs 3370–3594)

The scale load (`scale 3`, four elements), the eight raw-word loads (`raw 3 s`, any payload
continues) and the eight chunk stores (`store 3 s`); the float runs between them write data
registers only and are havocked, the chunk addresses are stepped exactly. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Dequant.Control
open PTX PTX.Proof

set_option maxRecDepth 100000

variable {P : Params} {L : Launch} {g : Nat} {w : BitVec 64}

/-- The scale load of row 3, element by element. -/
theorem stepAt_scale3 (d : D) (hs : d.site = .scale 3) : (sites P L g w).StepAt d := by
  obtain ⟨s, el, ac, l0, l1, cnt, sb, pb⟩ := d
  dsimp only at hs; subst hs
  refine scaleAt rfl (by rfl) Shard6.code_load_72 rfl rfl rfl rfl rfl (by decide +kernel) ?_
  dq_seg

/-- The raw-word loads of row 3. -/
theorem stepAt_raw3 (d : D) (s : Fin 8) (hs : d.site = .raw 3 s) :
    (sites P L g w).StepAt d := by
  dq_site
  fin_cases s
  · raw_at Shard6.code_load_73
  · raw_at Shard6.code_load_74
  · raw_at Shard6.code_load_75
  · raw_at Shard6.code_load_76
  · raw_at Shard6.code_load_77
  · raw_at Shard6.code_load_78
  · raw_at Shard6.code_load_79
  · raw_at Shard6.code_load_80

/-- The chunk stores of row 3. -/
theorem stepAt_store3 (d : D) (s : Fin 8) (hs : d.site = .store 3 s) :
    (sites P L g w).StepAt d := by
  dq_site
  fin_cases s
  · st_at Shard6.code_store_75
  · st_at Shard6.code_store_76
  · st_at Shard6.code_store_77
  · st_at Shard6.code_store_78
  · st_at Shard6.code_store_79
  · st_at Shard6.code_store_80
  · st_at Shard6.code_store_81
  · st_at Shard7.code_store_82

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Dequant.Control

end

section

public section

/-! # Warpgroup 2's mbarrier words as the named objects

The shared words of the role's mbarrier registers (`Ev.lean`) are the mbarriers of the families of
`Iface/Sync.lean` in the thread's CTA (`MbarRow.loc`): `qUtccp`, and per slot `b` (the slot bit
`sb`, `slotF b`) the slot's `rawReady`, `svDone`, `dequantReady` and `rawFree`. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Dequant
open PTX PTX.Proof Control
open PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Word

noncomputable section

variable {P : Params} {L : Launch} {m : Mem0} {g : Nat}

/-- The ring slot of the slot bit. -/
@[expose]
def slotF (b : Bool) : Fin 2 := if b then 1 else 0

/-- A slot's word `c` bytes above the slot's barrier base names the object at `c + 8 b`. -/
theorem smLoc_slot (hp : Pre P L m) (b : Bool) {c : Nat} (hc : c ≤ 222936) :
    smLoc L g (addi (r2330W L b) c) 0 =
      ⟨.shared, g / L.block, L.sharedBase + (c + 8 * (slotF b).val)⟩ := by
  have h3 := sharedBase_lt hp
  have hs : shl (slW b) 3 = BitVec.ofNat 64 (if b then 8 else 0) := by cases b <;> decide
  simp only [r2330W, hs]
  cases b <;>
  simp only [smLoc, addi, add32, r32, i32, sbw, slotF, truncBits, BitVec.toNat_ofNat,
    BitVec.toNat_add, BitVec.toNat_ofInt, Loc.mk.injEq, true_and, Bool.false_eq_true,
    ↓reduceIte] <;> simp <;> omega

theorem q_loc (hp : Pre P L m) : smLoc L g (qW L) 0 = MbarRow.loc L g .qUtccp := by
  have h3 := sharedBase_lt hp
  simp only [smLoc, qW, addi, r32, i32, sbw, truncBits, BitVec.toNat_ofNat, BitVec.toNat_add,
    BitVec.toNat_ofInt, MbarRow.loc, mbarLoc, MbarFam.off, Loc.mk.injEq, true_and]
  omega

theorem raw_loc (hp : Pre P L m) (b : Bool) :
    smLoc L g (rawW L b) 0 = MbarRow.loc L g (.rawReady (slotF b)) :=
  smLoc_slot hp b (by decide)

theorem sv_loc (hp : Pre P L m) (b : Bool) :
    smLoc L g (svW L b) 0 = MbarRow.loc L g (.svDone (slotF b)) :=
  smLoc_slot hp b (by decide)

theorem ready_loc (hp : Pre P L m) (b : Bool) :
    smLoc L g (readyW L b) 0 = MbarRow.loc L g (.dequantReady (slotF b)) :=
  smLoc_slot hp b (by decide)

theorem free_loc (hp : Pre P L m) (b : Bool) :
    smLoc L g (freeW L b) 0 = MbarRow.loc L g (.rawFree (slotF b)) :=
  smLoc_slot hp b (by decide)

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Dequant

end

section

-- domain: valid-rows
public section

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Dequant.Data
open PTX PTX.Proof PTX.Kernels.FlashMlaSparseDecodeH64

open PTX.V5.Cert

/-- The first local instruction after a raw word becomes available. -/
abbrev splitStart (r : Fin 4) (s : Fin 8) : Nat :=
  if s.val = 0 then (Site.raw r 0).pc + 1
  else (Site.store r ⟨s.val - 1, by omega⟩).pc + 1

/-- The three shifts use consecutive registers above the input word. -/
abbrev splitTemp (r : Fin 4) (s : Fin 8) : Nat :=
  rawReg r s + if s.val = 0 then 1 else 3

abbrev splitWrites (r : Fin 4) (s : Fin 8) : List Nat :=
  [halfReg r s 0, halfReg r s 1, halfReg r s 2, halfReg r s 3,
    splitTemp r s, splitTemp r s + 1, splitTemp r s + 2]

private theorem check_prefix {K : Kernel} {path : List (Nat × Instr)}
    (n : Nat) (h : checkCodeTable K path) : checkCodeTable K (path.take n) := by
  unfold checkCodeTable at h ⊢
  simpa only [List.map_take] using congrArg (fun entries => entries.take n) h

private theorem split_code (r : Fin 4) (s : Fin 8) :
    checkCodeTable kernel
      (DequantRawV5.path (splitStart r s) (rawReg r s) (halfReg r s 0) (splitTemp r s)) := by
  fin_cases r <;> fin_cases s
  · exact Paths5.path_entry_330_ok
  · exact Paths5.path_entry_332_ok
  · exact Paths5.path_entry_334_ok
  · exact Paths5.path_entry_336_ok
  · exact Paths5.path_entry_338_ok
  · exact Paths5.path_entry_340_ok
  · exact Paths5.path_entry_342_ok
  · exact check_prefix 7 Paths5.path_entry_344_ok
  · exact Paths5.path_entry_346_ok
  · exact Paths5.path_entry_348_ok
  · exact Paths5.path_entry_350_ok
  · exact Paths5.path_entry_352_ok
  · exact Paths5.path_entry_354_ok
  · exact Paths6.path_entry_356_ok
  · exact Paths6.path_entry_358_ok
  · exact check_prefix 7 Paths6.path_entry_360_ok
  · exact Paths6.path_entry_362_ok
  · exact Paths6.path_entry_364_ok
  · exact Paths6.path_entry_366_ok
  · exact Paths6.path_entry_368_ok
  · exact Paths6.path_entry_370_ok
  · exact Paths6.path_entry_372_ok
  · exact Paths6.path_entry_374_ok
  · exact check_prefix 7 Paths6.path_entry_376_ok
  · exact Paths6.path_entry_378_ok
  · exact Paths6.path_entry_380_ok
  · exact Paths6.path_entry_382_ok
  · exact Paths6.path_entry_384_ok
  · exact Paths6.path_entry_386_ok
  · exact Paths6.path_entry_388_ok
  · exact Paths6.path_entry_390_ok
  · exact check_prefix 7 Paths6.path_entry_392_ok

private theorem split_types (r : Fin 4) (s : Fin 8) :
    DequantRawV5.splitCheck (splitStart r s) (rawReg r s) (halfReg r s 0) (splitTemp r s) =
      true := by
  fin_cases r <;> fin_cases s <;> decide

/-- The certified halfword split with the register facts carried to the next event. -/
theorem rawSplit {L : Launch} {g x : Nat} (r : Fin 4) (s : Fin 8)
    {H : List (Nat × Value)} (hw : x < 2 ^ 64)
    (hH : ∀ a ∈ H.map Prod.fst, a ∉ splitWrites r s) :
    Seg kernel Assumptions.all L g 7 (splitStart r s)
      ((rawReg r s, .bits 64 (BitVec.ofNat 64 x)) :: H) (splitStart r s + 7)
      (halfFacts r s x ++ H) := by
  intro t ht
  have hp : 2696 ≤ splitStart r s := by
    fin_cases r <;> fin_cases s <;> decide
  have hd : halfReg r s 3 < rawReg r s := by
    unfold halfReg rawReg
    split_ifs <;> omega
  have ha : rawReg r s < splitTemp r s := by
    unfold splitTemp
    split <;> omega
  obtain ⟨u, hr, hpc, hsub, hacc, hf, hout, hframe⟩ :=
    DequantRawV5.run_split (split_code r s) (split_types r s)
      ht.1 hp ht.2.2.2.1 hw hd ha ht.2.2.2.2.1
  refine ⟨u, hr, hpc, hsub.trans ht.2.1, hacc.trans ht.2.2.1, hf, ?_⟩
  apply (holds_append _ _ _).mpr
  refine ⟨⟨hout 0 (by decide), hout 1 (by decide), hout 2 (by decide),
    hout 3 (by decide), trivial⟩, holds_of_mem ?_⟩
  intro a v hm
  rw [hframe a (hH a (List.mem_map.mpr ⟨(a, v), hm, rfl⟩))]
  exact holds_mem ht.2.2.2.2.2 hm

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Dequant.Data

end

section

-- domain: valid-rows
public section

/-! # The data machine along the trace

`InvD l d`: a followed data state `d` after the events `l` of its lane holds what the trace's
last loads read: the partial scale vector (the last `el` scale-load elements), the row's scale
word (the last four elements of the row's scale load) and each raw word done in the row (the
last load at its pc). It is kept by every followed step (`invD_step`). On valid data
(`GoodEv`) the data machine follows wherever the control machine follows (`dataNext_ok`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Dequant.Data
open PTX PTX.Proof PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Numeric.Dequant

noncomputable section

variable {P : Params} {L : Launch} {g : Nat}

/-! ### Trace words and the data machine's words -/

@[expose]
def readVal (e : Event) : Value :=
  match e.kind with
  | .rd _ bs => loadVal bs
  | _ => .pred false

theorem readWord_eq (n : Nat) (e : Event) : readWord n e = wordOf n (readVal e) := by
  obtain ⟨pc, k⟩ := e
  cases k with
  | rd a bs =>
    simp only [readWord, readVal, loadVal]
    cases (rebuild 3 bs).toOption with
    | none => rfl
    | some v => cases v <;> rfl
  | _ => rfl

theorem bitsWord_lt {n x : Nat} {v : Value} (h : wordOf n v = some x) : x < 2 ^ n := by
  unfold wordOf at h
  split at h
  · split at h
    · cases h; omega
    · cases h
  · cases h

@[expose]
def atPc (l : List Event) (p : Nat) : List Event := l.filter fun e => decide (e.pc = p)

theorem atPc_snoc (l : List Event) (e : Event) (p : Nat) :
    atPc (l ++ [e]) p = atPc l p ++ (if e.pc = p then [e] else []) := by
  unfold atPc
  rw [List.filter_append]
  by_cases h : e.pc = p <;> simp [h]

theorem atPc_ne {l : List Event} {e : Event} {p : Nat} (h : e.pc ≠ p) :
    atPc (l ++ [e]) p = atPc l p := by
  rw [atPc_snoc]; simp [h]

theorem atPc_eq {l : List Event} {e : Event} {p : Nat} (h : e.pc = p) :
    atPc (l ++ [e]) p = atPc l p ++ [e] := by
  rw [atPc_snoc]; simp [h]

theorem lastN_snoc {α : Type} (n : Nat) (l : List α) (x : α) :
    lastN (n + 1) (l ++ [x]) = lastN n l ++ [x] := by
  unfold lastN
  rw [List.length_append, List.length_singleton, Nat.add_sub_add_right,
    List.drop_append_of_le_length (by omega)]

theorem lastN_length {α : Type} {n : Nat} {l : List α} (h : n ≤ l.length) :
    (lastN n l).length = n := by
  unfold lastN; rw [List.length_drop]; omega

/-! ### The invariant -/

@[expose]
def InRow : Site → Fin 4 → Bool
  | .raw r' _, r => r' = r
  | .store r' _, r => r' = r
  | _, _ => false

@[expose]
def Done : Site → Fin 4 → Fin 8 → Bool
  | .raw r' s', r, i => r' = r ∧ i.val < s'.val
  | .store r' s', r, i => r' = r ∧ i.val ≤ s'.val + 1
  | _, _, _ => false

/-- An event of a row of a block: a scale load, a raw load or a chunk store. -/
@[expose]
def RowPc (e : Event) : Prop := 2695 ≤ e.pc ∧ e.pc ≤ 3594

/-- The last `n` events at pc `p` all come after a point from which every event is a row event
(no poll, no arrival among them). -/
@[expose]
def Since (l : List Event) (p n : Nat) : Prop :=
  ∃ l1 l2, l = l1 ++ l2 ∧ n ≤ (atPc l2 p).length ∧ ∀ x ∈ l2, RowPc x

theorem ite0_ne {p : Prop} [Decidable p] {a : Nat} (h : ¬p) : (if p then a else 0) = 0 := by
  simp [h]

theorem ite0_eq {p : Prop} [Decidable p] {a : Nat} (h : p) : (if p then a else 0) = a := by
  simp [h]

theorem since_zero (l : List Event) (p : Nat) : Since l p 0 :=
  ⟨l, [], by simp, Nat.zero_le _, by simp⟩

theorem since_snoc_ne {l : List Event} {e : Event} {p n : Nat} (h : Since l p n) (he : RowPc e)
    (hne : e.pc ≠ p) : Since (l ++ [e]) p n := by
  obtain ⟨l1, l2, rfl, hn, hr⟩ := h
  refine ⟨l1, l2 ++ [e], by simp, ?_, ?_⟩
  · rw [atPc_ne hne]; exact hn
  · intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact hr x hx
    · obtain rfl := List.mem_singleton.mp hx; exact he

theorem since_snoc_eq {l : List Event} {e : Event} {p n : Nat} (h : Since l p n) (he : RowPc e)
    (heq : e.pc = p) : Since (l ++ [e]) p (n + 1) := by
  obtain ⟨l1, l2, rfl, hn, hr⟩ := h
  refine ⟨l1, l2 ++ [e], by simp, ?_, ?_⟩
  · rw [atPc_eq heq, List.length_append, List.length_singleton]; omega
  · intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact hr x hx
    · obtain rfl := List.mem_singleton.mp hx; exact he

theorem since_one {l : List Event} {e : Event} {p : Nat} (he : RowPc e) (heq : e.pc = p) :
    Since (l ++ [e]) p 1 :=
  ⟨l, [e], rfl, by simp [atPc, heq], by simp [he]⟩

/-- **The invariant**: the partial scale vector, the row's scale word and the raw words are what
the trace's last loads read. -/
structure InvD (l : List Event) (d : D) : Prop where
  acc : ∀ r : Fin 4, d.c.site = .scale r → d.c.el ≤ (atPc l (dqScalePc r)).length ∧
    d.c.acc = (lastN d.c.el (atPc l (dqScalePc r))).map readVal
  sc : ∀ r, InRow d.c.site r → d.sc = scaleWordOf (lastN 4 (atPc l (dqScalePc r)))
  ws : ∀ r i, Done d.c.site r i → d.ws i = rawWordOf (lastN 1 (atPc l (dqRawPc r i)))
  pos : ∀ r : Fin 4, (atPc l (dqScalePc r)).length % 4 =
    if d.c.site = .scale r then d.c.el else 0
  qsw : ∀ r : Fin 4, d.c.site = .scale r → Since l (dqScalePc r) d.c.el
  qsc : ∀ r, InRow d.c.site r → Since l (dqScalePc r) 4
  qrw : ∀ r i, Done d.c.site r i → Since l (dqRawPc r i) 1

theorem scale_pc (r : Fin 4) : (Site.scale r).pc = dqScalePc r := by
  simp only [Site.pc, rowBase, dqScalePc]; omega

theorem raw_pc (r : Fin 4) (s : Fin 8) : (Site.raw r s).pc = dqRawPc r s := by
  simp only [Site.pc, rowBase, dqRawPc]; split_ifs <;> omega

theorem store_pc (r : Fin 4) (s : Fin 8) : (Site.store r s).pc = dqStorePc r s := by
  simp only [Site.pc, rowBase, dqStorePc]; split_ifs <;> omega

theorem raw_inj {r r' : Fin 4} {s i : Fin 8} (h : (Site.raw r s).pc = dqRawPc r' i) :
    r = r' ∧ s = i := by
  have := r.isLt; have := r'.isLt; have := s.isLt; have := i.isLt
  rw [raw_pc] at h
  unfold dqRawPc at h
  constructor <;> apply Fin.ext <;> split_ifs at h <;> omega

theorem raw_ne_scale (r r' : Fin 4) (s : Fin 8) : (Site.raw r s).pc ≠ dqScalePc r' := by
  have := r.isLt; have := r'.isLt; have := s.isLt
  rw [raw_pc]; unfold dqRawPc dqScalePc; split_ifs <;> omega

theorem store_ne_raw (r r' : Fin 4) (s i : Fin 8) : (Site.store r s).pc ≠ dqRawPc r' i := by
  have := r.isLt; have := r'.isLt; have := s.isLt; have := i.isLt
  rw [store_pc]; unfold dqRawPc dqStorePc; split_ifs <;> omega

theorem store_ne_scale (r r' : Fin 4) (s : Fin 8) : (Site.store r s).pc ≠ dqScalePc r' := by
  have := r.isLt; have := r'.isLt; have := s.isLt
  rw [store_pc]; unfold dqStorePc dqScalePc; split_ifs <;> omega

theorem scale_ne_raw (r r' : Fin 4) (i : Fin 8) : (Site.scale r).pc ≠ dqRawPc r' i := by
  have := r.isLt; have := r'.isLt; have := i.isLt
  rw [scale_pc]; unfold dqRawPc dqScalePc; split_ifs <;> omega

theorem scalePc_inj {r r' : Fin 4} (h : dqScalePc r = dqScalePc r') : r = r' := by
  have := r.isLt; have := r'.isLt
  unfold dqScalePc at h
  exact Fin.ext (by omega)

theorem scale_rowPc (r : Fin 4) : 2695 ≤ (Site.scale r).pc ∧ (Site.scale r).pc ≤ 3594 := by
  have := r.isLt; simp only [Site.pc, rowBase]; omega

theorem raw_rowPc (r : Fin 4) (s : Fin 8) :
    2695 ≤ (Site.raw r s).pc ∧ (Site.raw r s).pc ≤ 3594 := by
  have := r.isLt; have := s.isLt; simp only [Site.pc, rowBase]; split_ifs <;> omega

theorem store_rowPc (r : Fin 4) (s : Fin 8) :
    2695 ≤ (Site.store r s).pc ∧ (Site.store r s).pc ≤ 3594 := by
  have := r.isLt; have := s.isLt; simp only [Site.pc, rowBase]; split_ifs <;> omega

theorem quietSrc_pc {x : Site} (h : QuietSrc x) (r : Fin 4) : x.pc ≠ dqScalePc r := by
  have := r.isLt
  cases x with
  | scale _ => exact h.elim
  | raw _ _ => exact h.elim
  | store r' s' =>
    have := r'.isLt
    have : s'.val = 7 := h
    rw [store_pc]; unfold dqStorePc dqScalePc; split_ifs; omega
  | _ => simp only [Site.pc]; unfold dqScalePc; omega

/-- The rows' successor sites. -/
theorem raw_next_done : ∀ r r' : Fin 4, ∀ s i : Fin 8, Done (Control.rawNext r s) r' i →
    r' = r ∧ (i = s ∨ Done (.raw r s) r' i) := by decide +kernel
theorem raw_next_row : ∀ r r' : Fin 4, ∀ s : Fin 8, InRow (Control.rawNext r s) r' →
    r' = r := by decide +kernel
theorem raw_next_scale : ∀ r r' : Fin 4, ∀ s : Fin 8, Control.rawNext r s ≠ .scale r' := by
  decide +kernel
theorem store_next_done : ∀ r r' : Fin 4, ∀ s i : Fin 8,
    Done (Control.storeNext r s) r' i → Done (.store r s) r' i := by decide +kernel
theorem store_next_row : ∀ r r' : Fin 4, ∀ s : Fin 8,
    InRow (Control.storeNext r s) r' → InRow (.store r s) r' := by decide +kernel

/-! ### Control steps keep the element counter off the scale load -/

theorem el_afterA (d : Control.D) : (Control.afterA P d).el = d.el := by
  unfold Control.afterA; rw [apply_ite Control.D.el]; dsimp only; simp only [ite_self]

theorem el_afterSmr (d : Control.D) : (Control.afterSmr P L g d).el = d.el := by
  unfold Control.afterSmr
  rw [apply_ite Control.D.el, apply_ite Control.D.el, el_afterA]
  dsimp only
  simp only [ite_self]

theorem el_loopEntry (d : Control.D) : (Control.loopEntry d).el = d.el := by
  unfold Control.loopEntry; rw [apply_ite Control.D.el]; dsimp only; simp only [ite_self]

theorem el_advance (d : Control.D) : (Control.advance d).el = d.el := by
  unfold Control.advance; rw [apply_ite Control.D.el]; dsimp only; simp only [ite_self]

theorem ctl_el {c c' : Control.D} {e : Event} (h : Control.succ P L g c e = some (some c'))
    (hs : ∀ r, c.site ≠ .scale r) : c'.el = c.el := by
  have hc := fun (x : Control.D) (hx : some (some x) = some (some c')) =>
    Option.some.inj (Option.some.inj hx)
  rcases c with ⟨site⟩
  cases site
  case scale r => exact absurd rfl (hs r)
  case smr => rw [← hc _ h]; exact el_afterSmr _
  case lenA | lenB =>
    simp only [Control.succ] at h
    split at h
    · unfold ncWordNext at h
      split at h
      · rw [← hc _ h]; try exact el_afterA _
      all_goals cases h
    · cases h
  case wq =>
    simp only [Control.succ] at h
    split at h
    · rw [← hc _ h]; split
      · exact el_loopEntry _
      · rfl
    · cases h
  case wraw | wsv =>
    simp only [Control.succ, Control.poll] at h
    split at h
    · rw [← hc _ h]; split <;> rfl
    · cases h
  case raw =>
    simp only [Control.succ, Control.dataRd] at h
    split at h
    · rw [← hc _ h]
    · cases h
  case store | fpx | arrD | bar => rw [← hc _ h]
  case arrF => rw [← hc _ h]; exact el_advance _
  case exit => cases h

/-! ### The invariant along a step -/

theorem quiet_row {s : Site} (h : Quiet s) (r : Fin 4) (i : Fin 8) :
    InRow s r = false ∧ Done s r i = false := by
  cases s <;> simp_all [Quiet, InRow, Done]

theorem rawOf_word {v : Value} {x : {x // WordOk x}} (h : rawOf v = some x) :
    wordOf 64 v = some x.1 := by
  unfold rawOf at h
  split at h
  · split at h
    · cases h; assumption
    · cases h
  · cases h

theorem scaleWordOf_words {M : List Event} {w0 w1 w2 w3 : Nat} (h0 : w0 < 2 ^ 32)
    (h1 : w1 < 2 ^ 32) (h2 : w2 < 2 ^ 32) (h3 : w3 < 2 ^ 32)
    (h : M.map readVal = words [w0, w1, w2, w3]) : scaleWordOf M = scWord w0 w1 w2 w3 := by
  have hw : ∀ f w, w < 2 ^ 32 → readVal f = .bits 32 (BitVec.ofNat 64 w) →
      (readWord 32 f).getD 0 = w := by
    intro f w hw hf
    rw [readWord_eq, hf]
    have : w % 18446744073709551616 = w := Nat.mod_eq_of_lt (by omega)
    have hw' : w < 4294967296 := hw
    simp [wordOf, this, hw']
  have hl : M.length = 4 := by simpa [words] using congrArg List.length h
  rcases M with _ | ⟨f0, _ | ⟨f1, _ | ⟨f2, _ | ⟨f3, _ | ⟨f4, M⟩⟩⟩⟩⟩ <;> simp at hl
  simp only [List.map, words, List.cons.injEq] at h
  obtain ⟨e0, e1, e2, e3, -⟩ := h
  simp only [scaleWordOf, scWord, hw f0 w0 h0 e0, hw f1 w1 h1 e1, hw f2 w2 h2 e2,
    hw f3 w3 h3 e3]

theorem acc_zero {l : List Event} {d' : D} (h0 : d'.c.el = 0) (r : Fin 4) :
    d'.c.el ≤ (atPc l (dqScalePc r)).length ∧
      d'.c.acc = (lastN d'.c.el (atPc l (dqScalePc r))).map readVal := by
  rw [h0]
  exact ⟨Nat.zero_le _, by simp [Control.D.acc, h0, lastN]⟩

/-- **The invariant is kept** by a followed step. -/
theorem invD_step {l : List Event} {d d' : D} {c' : Control.D} {e : Event}
    (hI : InvD l d) (hel : d.c.el < Control.elems d.c.site) (hpc : e.pc = d.c.site.pc)
    (hc : Control.succ P L g d.c e = some (some c')) (hd : dataNext d c' e = some d') :
    InvD (l ++ [e]) d' := by
  have hc' := dataNext_c hd
  have hq : QuietSrc d.c.site → InvD (l ++ [e]) d' := fun hq' => by
    have h0 : d'.c.el = 0 := by
      rw [hc', ctl_el hc (fun r h => by rw [h] at hq'; exact hq')]
      cases hs : d.c.site <;> simp_all [Control.elems, QuietSrc]
    refine ⟨fun r _ => acc_zero h0 r, fun r h => ?_, fun r i h => ?_, fun r => ?_,
      fun r _ => by rw [h0]; exact since_zero _ _, fun r h => ?_, fun r i h => ?_⟩
    · rw [hc'] at h; simp [quiet_row (quiet_succ hc hq') r 0] at h
    · rw [hc'] at h; simp [quiet_row (quiet_succ hc hq') r i] at h
    · have hns : d.c.site ≠ .scale r := fun h => by rw [h] at hq'; exact hq'
      have h1 := hI.pos r
      rw [ite0_ne hns] at h1
      rw [atPc_ne (hpc ▸ quietSrc_pc hq' r), h1, h0]
      simp
    · rw [hc'] at h; simp [quiet_row (quiet_succ hc hq') r 0] at h
    · rw [hc'] at h; simp [quiet_row (quiet_succ hc hq') r i] at h
  rcases hs : d.c.site with _ | _ | _ | _ | _ | _ | r | ⟨r, s⟩ | ⟨r, s⟩ | _ | _ | _ | _ | _
  case scale =>
    rw [hs] at hpc hel
    obtain ⟨a, bs, hk⟩ : ∃ a bs, e.kind = .rd a bs := by
      simp only [Control.succ, hs] at hc
      split at hc
      · exact ⟨_, _, ‹_›⟩
      · cases hc
    simp only [Control.succ, hs, hk] at hc
    have hc2 := (Option.some.inj (Option.some.inj hc)).symm
    have hv : loadVal bs = readVal e := by simp [readVal, hk]
    have hL := atPc_eq (l := l) (hpc.trans (scale_pc r))
    have hrow : RowPc e := by show 2695 ≤ e.pc ∧ e.pc ≤ 3594; rw [hpc]; exact scale_rowPc r
    obtain ⟨hle, hacc⟩ := hI.acc r hs
    have hpos := fun r' => hI.pos r'
    have hqs := hI.qsw r hs
    simp only [dataNext, hs, hk] at hd
    by_cases h4 : d.c.el + 1 < 4
    · simp only [Control.scaleNext, h4, ite_true] at hc2
      simp only [h4, ite_true, Option.some.injEq] at hd
      subst hc2 hd
      refine ⟨fun r' h => ?_, fun r' h => ?_, fun r' i h => ?_, fun r' => ?_, fun r' h => ?_,
        fun r' h => by dsimp only at h; rw [hs] at h; simp [InRow] at h,
        fun r' i h => by dsimp only at h; rw [hs] at h; simp [Done] at h⟩
      · dsimp only at h
        rw [hs] at h
        cases (Site.scale.inj h : r = r')
        rw [hL, List.length_append, List.length_singleton, lastN_snoc, List.map_append,
          ← hacc, List.map_singleton, ← hv]
        exact ⟨by dsimp only; omega, by simp [Control.D.acc, loadVal]⟩
      · dsimp only at h; rw [hs] at h; simp [InRow] at h
      · dsimp only at h; rw [hs] at h; simp [Done] at h
      · have h1 := hpos r'
        rw [hs] at h1
        dsimp only
        rw [hs]
        by_cases hr : r = r'
        · subst hr
          rw [hL, List.length_append, List.length_singleton]
          rw [ite0_eq rfl] at h1
          rw [ite0_eq rfl]
          omega
        · have hne : Site.scale r ≠ Site.scale r' := fun h => hr (Site.scale.inj h)
          rw [atPc_ne (fun h => hr (scalePc_inj ((hpc.trans (scale_pc r)).symm.trans h))),
            h1, ite0_ne hne, ite0_ne hne]
      · dsimp only at h; rw [hs] at h
        cases (Site.scale.inj h : r = r')
        exact since_snoc_eq hqs hrow (hpc.trans (scale_pc r))
    · simp only [Control.scaleNext, h4, ite_false] at hc2
      simp only [h4, ite_false] at hd
      obtain ⟨sc0, hsc, rfl⟩ := Option.map_eq_some_iff.mp hd
      subst hc2
      obtain ⟨w0, w1, w2, w3, h0, h1, h2, h3, hw, hs0⟩ := scaleOf_some hsc
      have h3' : d.c.el = 3 := by simp [Control.elems] at hel; omega
      refine ⟨fun r' h => by simp at h, fun r' h => ?_, fun r' i h => by simp [Done] at h,
        fun r' => ?_, fun r' h => by simp at h, fun r' h => ?_,
        fun r' i h => by simp [Done] at h⟩
      · simp only [InRow, decide_eq_true_eq] at h
        subst h
        dsimp only
        rw [hs0, hL, lastN_snoc 3]
        refine (scaleWordOf_words h0 h1 h2 h3 ?_).symm
        rw [List.map_append, ← hw, ← h3', ← hacc, hv]
        rfl
      · have h1 := hpos r'
        rw [hs] at h1
        dsimp only
        have hne : Site.raw r 0 ≠ Site.scale r' := fun h => by cases h
        rw [ite0_ne hne]
        by_cases hr : r = r'
        · subst hr
          rw [hL, List.length_append, List.length_singleton]
          rw [ite0_eq rfl] at h1
          omega
        · have hne' : Site.scale r ≠ Site.scale r' := fun h => hr (Site.scale.inj h)
          rw [atPc_ne (fun h => hr (scalePc_inj ((hpc.trans (scale_pc r)).symm.trans h))),
            h1, ite0_ne hne']
      · simp only [InRow, decide_eq_true_eq] at h
        subst h
        have := since_snoc_eq hqs hrow (hpc.trans (scale_pc r))
        rwa [h3'] at this
  case raw =>
    rw [hs] at hpc hel
    obtain ⟨a, bs, hk⟩ : ∃ a bs, e.kind = .rd a bs := by
      simp only [Control.succ, hs, Control.dataRd] at hc
      split at hc
      · exact ⟨_, _, ‹_›⟩
      · cases hc
    have hc2 : c' = { d.c with site := Control.rawNext r s } := by
      simp only [Control.succ, hs, Control.dataRd, hk] at hc
      exact (Option.some.inj (Option.some.inj hc)).symm
    subst hc2
    simp only [dataNext, hs, hk] at hd
    obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.mp hd
    have h0 : d.c.el = 0 := by simpa [Control.elems] using hel
    have hrow : RowPc e := by show 2695 ≤ e.pc ∧ e.pc ≤ 3594; rw [hpc]; exact raw_rowPc r s
    have hnsc : ∀ r' : Fin 4, e.pc ≠ dqScalePc r' := fun r' => hpc ▸ raw_ne_scale r r' s
    refine ⟨fun r' _ => acc_zero h0 r', fun r' h => ?_, fun r' i h => ?_, fun r' => ?_,
      fun r' h => absurd h (raw_next_scale r r' s), fun r' h => ?_, fun r' i h => ?_⟩
    · rw [raw_next_row r r' s h, atPc_ne (hpc ▸ raw_ne_scale r r s)]
      exact hI.sc r (by rw [hs]; simp [InRow])
    · obtain ⟨hr, hi | hi⟩ := raw_next_done r r' s i h <;> rw [hr]
      · subst hi
        dsimp only
        rw [Function.update_self, atPc_eq (hpc.trans (raw_pc r i))]
        have hw := rawOf_word hx
        simp only [lastN, List.length_append, List.length_singleton, Nat.add_sub_cancel,
          List.drop_left', rawWordOf, readWord_eq, readVal, hk] at hw ⊢
        rw [hw]; rfl
      · have hne : i ≠ s := by simp [Done] at hi; omega
        dsimp only
        rw [Function.update_of_ne (Fin.val_injective.ne hne),
          atPc_ne (fun h => hne (raw_inj (hpc ▸ h)).2.symm)]
        exact hI.ws r i (by rw [hs]; exact hr ▸ hi)
    · have h1 := hI.pos r'
      rw [hs, ite0_ne (fun h => by cases h)] at h1
      dsimp only
      rw [atPc_ne (hnsc r'), h1, ite0_ne (fun h => raw_next_scale r r' s h)]
    · rw [raw_next_row r r' s h]
      exact since_snoc_ne (hI.qsc r (by rw [hs]; simp [InRow])) hrow (hnsc r)
    · obtain ⟨hr, hi | hi⟩ := raw_next_done r r' s i h <;> rw [hr]
      · subst hi
        exact since_one hrow (hpc.trans (raw_pc r i))
      · have hne : i ≠ s := by simp [Done] at hi; omega
        exact since_snoc_ne (hI.qrw r i (by rw [hs]; exact hr ▸ hi)) hrow
          (fun h => hne (raw_inj (hpc ▸ h)).2.symm)
  case store =>
    rw [hs] at hpc hel
    have hc2 : c' = { d.c with site := Control.storeNext r s } := by
      simp only [Control.succ, hs] at hc
      exact (Option.some.inj (Option.some.inj hc)).symm
    subst hc2
    have hd2 : d' = { d with c := { d.c with site := Control.storeNext r s } } := by
      simp only [dataNext, hs] at hd
      exact (Option.some.inj hd).symm
    subst hd2
    have h0 : d.c.el = 0 := by simpa [Control.elems] using hel
    have hrow : RowPc e := by show 2695 ≤ e.pc ∧ e.pc ≤ 3594; rw [hpc]; exact store_rowPc r s
    refine ⟨fun r' _ => acc_zero h0 r', fun r' h => ?_, fun r' i h => ?_, fun r' => ?_,
      fun r' _ => by dsimp only; rw [h0]; exact since_zero _ _, fun r' h => ?_, fun r' i h => ?_⟩
    · rw [atPc_ne (hpc ▸ store_ne_scale r r' s)]
      exact hI.sc r' (by rw [hs]; exact store_next_row r r' s h)
    · rw [atPc_ne (hpc ▸ store_ne_raw r r' s i)]
      exact hI.ws r' i (by rw [hs]; exact store_next_done r r' s i h)
    · have h1 := hI.pos r'
      rw [hs, ite0_ne (fun h => by cases h)] at h1
      dsimp only
      rw [atPc_ne (hpc ▸ store_ne_scale r r' s), h1, h0]
      simp
    · exact since_snoc_ne (hI.qsc r' (by rw [hs]; exact store_next_row r r' s h)) hrow
        (hpc ▸ store_ne_scale r r' s)
    · exact since_snoc_ne (hI.qrw r' i (by rw [hs]; exact store_next_done r r' s i h)) hrow
        (hpc ▸ store_ne_raw r r' s i)
  all_goals exact hq (by rw [hs]; exact trivial)

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Dequant.Data

end

section

-- domain: valid-rows
public section

/-! # Valid data keeps the data machine following

`dataNext_ok`: on valid data (`GoodEv`) the data machine follows wherever the control machine
follows, from a state that holds the invariant `InvD` (`Data/Trace.lean`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Dequant.Data
open PTX PTX.Proof PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Numeric.Dequant

noncomputable section

variable {P : Params} {L : Launch} {g : Nat}

/-! ### Valid data keeps the data machine following -/

/-- A load event of valid data (`DqValid`'s clause). -/
@[expose]
def GoodEv (f : Event) : Prop :=
  (∀ r s, r < 4 → s < 8 → f.pc = dqRawPc r s →
      ∃ x, readWord 64 f = some x ∧ ∀ i < 8, byteAt x i ≠ 127 ∧ byteAt x i ≠ 255) ∧
    (∀ r, r < 4 → f.pc = dqScalePc r → ∃ w, readWord 32 f = some w ∧ ∀ i < 4, byteAt w i < 255)

theorem scOk_of {w0 w1 w2 w3 : Nat} (h0 : w0 < 2 ^ 32) (h1 : w1 < 2 ^ 32)
    (h2 : w2 < 2 ^ 32) (b0 : ∀ i < 4, byteAt w0 i < 255) (b1 : ∀ i < 4, byteAt w1 i < 255)
    (b2 : ∀ i < 4, byteAt w2 i < 255) (b3 : ∀ i < 4, byteAt w3 i < 255) :
    ScOk (scWord w0 w1 w2 w3) := by
  intro i hi
  have hk := Nat.mod_lt i (show 4 > 0 by decide)
  obtain ⟨e0, e1, e2, e3⟩ := byteAt_scWord (w3 := w3) h0 h1 h2 (i % 4) hk
  rcases (by omega : i = i % 4 ∨ i = 4 + i % 4 ∨ i = 4 + (4 + i % 4) ∨
    i = 4 + (4 + (4 + i % 4))) with h | h | h | h <;> rw [h]
  · rw [e0]; exact b0 _ hk
  · rw [e1]; exact b1 _ hk
  · rw [e2]; exact b2 _ hk
  · rw [e3]; exact b3 _ hk

theorem mem_lastN_atPc {l : List Event} {f : Event} {n p : Nat}
    (h : f ∈ lastN n (atPc l p)) : f ∈ l ∧ f.pc = p := by
  have h' := List.mem_of_mem_drop h
  simpa [atPc] using h'

/-- **Valid data keeps the data machine following** where the control machine follows. -/
theorem dataNext_ok {l : List Event} {d : D} {c' : Control.D} {e : Event}
    (hI : InvD l d) (hel : d.c.el < Control.elems d.c.site) (hpc : e.pc = d.c.site.pc)
    (hc : Control.succ P L g d.c e = some (some c')) (hv : ∀ f ∈ l ++ [e], GoodEv f) :
    ∃ d', dataNext d c' e = some d' := by
  rcases hs : d.c.site with _ | _ | _ | _ | _ | _ | r | ⟨r, s⟩ | ⟨r, s⟩ | _ | _ | _ | _ | _
  case scale =>
    rw [hs] at hpc hel
    obtain ⟨a, bs, hk⟩ : ∃ a bs, e.kind = .rd a bs := by
      simp only [Control.succ, hs] at hc
      split at hc
      · exact ⟨_, _, ‹_›⟩
      · cases hc
    simp only [dataNext, hs, hk]
    split
    · exact ⟨_, rfl⟩
    obtain ⟨hle, hacc⟩ := hI.acc r hs
    have h3 : d.c.el = 3 := by simp [Control.elems] at hel; omega
    have hM : ∀ f ∈ lastN 3 (atPc l (dqScalePc r)) ++ [e], ∃ w, wordOf 32 (readVal f) = some w ∧
        w < 2 ^ 32 ∧ ∀ i < 4, byteAt w i < 255 := by
      intro f hf
      have hf' : f ∈ l ++ [e] ∧ f.pc = dqScalePc r := by
        rcases List.mem_append.mp hf with hf | hf
        · obtain ⟨h1, h2⟩ := mem_lastN_atPc hf
          exact ⟨List.mem_append_left _ h1, h2⟩
        · obtain rfl := List.mem_singleton.mp hf
          exact ⟨by simp, hpc.trans (scale_pc r)⟩
      obtain ⟨w, hw, hb⟩ := (hv f hf'.1).2 r r.isLt hf'.2
      rw [readWord_eq] at hw
      exact ⟨w, hw, bitsWord_lt hw, hb⟩
    have hl : (lastN 3 (atPc l (dqScalePc r)) ++ [e]).length = 4 := by
      rw [List.length_append, lastN_length (h3 ▸ hle)]; rfl
    have hacc' : d.c.acc ++ [loadVal bs] =
        (lastN 3 (atPc l (dqScalePc r)) ++ [e]).map readVal := by
      rw [hacc, h3, List.map_append]; simp [readVal, hk]
    rw [hacc']
    generalize lastN 3 (atPc l (dqScalePc r)) ++ [e] = M at hM hl
    rcases M with _ | ⟨f0, _ | ⟨f1, _ | ⟨f2, _ | ⟨f3, _ | ⟨f4, M⟩⟩⟩⟩⟩ <;> simp at hl
    obtain ⟨w0, hw0, l0, b0⟩ := hM f0 (by simp)
    obtain ⟨w1, hw1, l1, b1⟩ := hM f1 (by simp)
    obtain ⟨w2, hw2, l2, b2⟩ := hM f2 (by simp)
    obtain ⟨w3, hw3, -, b3⟩ := hM f3 (by simp)
    simp only [List.map, scaleOf, hw0, hw1, hw2, hw3, scOk_of l0 l1 l2 b0 b1 b2 b3, ↓reduceDIte,
      Option.map_some]
    exact ⟨_, rfl⟩
  case raw =>
    rw [hs] at hpc
    obtain ⟨a, bs, hk⟩ : ∃ a bs, e.kind = .rd a bs := by
      simp only [Control.succ, hs, Control.dataRd] at hc
      split at hc
      · exact ⟨_, _, ‹_›⟩
      · cases hc
    simp only [dataNext, hs, hk]
    obtain ⟨x, hx, hb⟩ := (hv e (by simp)).1 r s r.isLt s.isLt (hpc.trans (raw_pc r s))
    have hx' : wordOf 64 (loadVal bs) = some x := by
      rw [readWord_eq] at hx; simpa [readVal, hk] using hx
    simp only [rawOf, hx', show WordOk x from ⟨hb, bitsWord_lt hx'⟩,
      ↓reduceDIte, Option.map_some]
    exact ⟨_, rfl⟩
  all_goals simp only [dataNext, hs]
  all_goals exact ⟨_, rfl⟩

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Dequant.Data

end

section

public section

/-! # Warpgroup 2's reference invariant

The counts of the role's ledger (`Cnt.lean`) at each state, before any undefined behaviour:

* in the set-up (`smr` to the Q poll `wq`): no successful poll of `qUtccp` and no use of the
  slots' barriers yet;
* in block `i` of the loop (`wraw` to the raw-free arrival `arrF`): the slot bit is `i % 2`, the
  parity bit `i / 2 % 2`, and each slot `b`'s count of successful polls of `rawReady b` and
  `svDone b` and of arrivals on `dequantReady b` and `rawFree b` is its uses before block `i`
  (`uses b i`), plus one for the uses of block `i` the site has passed (`incR`, ...); the
  block counter `cnt` is `i - R` modulo `2 ^ 32` for the block count `R` of the two lengths
  (`rounds`, `LoopWords`), and `i < R`;
* at the closing barrier (`bar`) and the exit after it: every slot count is its uses among all
  `R` blocks (the loop exits exactly after the last block, or at once when there is none; the
  early exit of a CTA beyond the batch does not happen, `batch_in`).

The counts on `n` are the thread's prefix counts (the glued ledger, `Common/Roles.lean`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Dequant
open PTX PTX.Proof Control
open PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Word

noncomputable section

/-- The blocks before block `i` that used slot `b`. -/
@[expose]
def uses (b : Fin 2) (i : Nat) : Nat := (i + 1 - b.val) / 2

/-- The barrier uses of the block a site has passed (`0` or `1` each): the raw-ready poll
(`incR`), the SV-done poll (`incS`), the dequant-ready arrival (`incD`), the raw-free arrival
(`incF`). -/
@[expose]
def incR : Site → Nat
  | .wraw => 0
  | _ => 1
@[expose]
def incS : Site → Nat
  | .wraw | .wsv => 0
  | _ => 1
@[expose]
def incD : Site → Nat
  | .arrF => 1
  | _ => 0
@[expose]
def incF (_ : Site) : Nat := 0

/-- The blocks the two lengths give (none for a padded total below 64). -/
@[expose]
def rounds (l0 l1 : BitVec 64) : Nat :=
  if scmpi .lt .s (r57 l0 l1) 64 then 0 else (nblk l0 l1).toNat

/-- The block counter of block `i`: `i - R` modulo `2 ^ 32`, with `i < R < 2 ^ 26`. -/
@[expose]
def LoopWords (d : D) (i : Nat) : Prop :=
  i < rounds d.l0 d.l1 ∧ rounds d.l0 d.l1 < 2 ^ 26 ∧
    d.cnt = BitVec.ofNat 64 ((2 ^ 32 - rounds d.l0 d.l1 + i) % 2 ^ 32)

/-- The four barrier counts of slot `b` are the uses `a`, `s`, `r`, `f`. -/
@[expose]
def SlotCounts (L : Launch) (g : Nat) (n : Cnt → Nat) (b : Fin 2) (a s r f : Nat) : Prop :=
  n (.acq (MbarRow.loc L g (.rawReady b))) = a ∧ n (.acq (MbarRow.loc L g (.svDone b))) = s ∧
    n (.arrive (MbarRow.loc L g (.dequantReady b))) = r ∧
    n (.arrive (MbarRow.loc L g (.rawFree b))) = f

/-- The loop's counts at block `i`. -/
@[expose]
def LoopCounts (L : Launch) (g : Nat) (d : D) (n : Cnt → Nat) (i : Nat) : Prop :=
  d.sb = decide (i % 2 = 1) ∧ d.pb = decide (i / 2 % 2 = 1) ∧
    ∀ b, SlotCounts L g n b (uses b (i + incR d.site)) (uses b (i + incS d.site))
      (uses b (i + incD d.site)) (uses b (i + incF d.site))

/-- **The reference invariant** of a state with counts `n`, before undefined behaviour. -/
@[expose]
def Ref (L : Launch) (g : Nat) (d : D) (n : Cnt → Nat) : Prop :=
  n .ub = 0 →
    match d.site with
    | .smr | .lenA | .lenB | .wq =>
      n (.acq (MbarRow.loc L g .qUtccp)) = 0 ∧ ∀ b, SlotCounts L g n b 0 0 0 0
    | .bar => ∀ b, SlotCounts L g n b (uses b (rounds d.l0 d.l1)) (uses b (rounds d.l0 d.l1))
        (uses b (rounds d.l0 d.l1)) (uses b (rounds d.l0 d.l1))
    | .exit => ∀ b, SlotCounts L g n b (uses b (rounds d.l0 d.l1)) (uses b (rounds d.l0 d.l1))
        (uses b (rounds d.l0 d.l1)) (uses b (rounds d.l0 d.l1))
    | _ => ∃ i, LoopWords d i ∧ LoopCounts L g d n i

/-! ### The ring's arithmetic -/

/-- The two slots' uses before block `i` are `i`. -/
theorem uses_sum (i : Nat) : uses 0 i + uses 1 i = i := by
  simp only [uses, Fin.val_zero, Fin.val_one]; omega

/-- The slot bit of block `i` is its ring slot. -/
theorem slotF_slot2 (i : Nat) : slotF (decide (i % 2 = 1)) = MbarRow.slot2 i := by
  unfold slotF MbarRow.slot2
  rcases Nat.mod_two_eq_zero_or_one i with h | h <;> simp [h]

/-- The uses of block `i`'s slot before it are `i / 2`. -/
theorem uses_slot (i : Nat) : uses (MbarRow.slot2 i) i = i / 2 := by
  simp only [uses, MbarRow.slot2]; omega

/-- A parity bit's word reads as the bit. -/
theorem rawPar_bit (p : Bool) : (truncBits 32 (rawPar p)).toNat % 2 = if p then 1 else 0 := by
  cases p <;> decide

theorem svPar_bit (p : Bool) : (truncBits 32 (svPar p)).toNat % 2 = if p then 0 else 1 := by
  cases p <;> decide

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Dequant

end

section

public section

/-! # Warpgroup 2's events by pc class

An event of a state of the role (no undefined behaviour, at a pc of the role's code, so not the
exit) is a poll at one of the three wait sites, on its named object (`Objs.lean`): `bar_q_utccp`
with parity 0 at pc 2644, the slot's `rawReady` and `svDone` at pcs 2677 and 2684; named barrier
12 at pc 3610; or neither a poll nor an exit (`ev_class`). No reference invariant is needed: the
shape table names the objects. The code at a wait site is an acquiring poll (`wait_op`). -/

/-! # Warpgroup 2's polls by state

A state's event is a poll only at the three wait sites (`evK_wait_site`: `wq`, `wraw`, `wsv`),
and two polls of one state name the same object with the same parity (`evK_wait_det`): the
progress row of the role (`Common/Export.lean`) reads the blocker of a waiting lane from its next
event. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Dequant
open PTX PTX.Proof Control

noncomputable section

variable {L : Launch} {g : Nat}

/-- **A poll is fired only at a wait site.** -/
theorem evK_wait_site {d : D} {e : Event} {l : Loc} {q : Nat} {ok a : Bool} {sc : MbarScope}
    (h : EvK L g d e) (hk : e.kind = .wait l q ok a sc) :
    d.site = .wq ∨ d.site = .wraw ∨ d.site = .wsv := by
  obtain ⟨site, el, ac, l0, l1, cnt, sb, pb⟩ := d
  obtain ⟨pc, kd⟩ := e
  simp only at hk
  subst hk
  cases site <;> simp [EvK, PollEv, LoadEv, StoreEv] at h ⊢

/-- **Two polls of one state name one object with one parity.** -/
theorem evK_wait_det {d : D} {e e' : Event} {l l' : Loc} {q q' : Nat} {ok ok' a a' : Bool}
    {sc sc' : MbarScope} (h : EvK L g d e) (h' : EvK L g d e')
    (hk : e.kind = .wait l q ok a sc) (hk' : e'.kind = .wait l' q' ok' a' sc') :
    l' = l ∧ q' = q := by
  obtain ⟨site, el, ac, l0, l1, cnt, sb, pb⟩ := d
  obtain ⟨pc, kd⟩ := e
  obtain ⟨pc', kd'⟩ := e'
  simp only at hk hk'
  subst hk hk'
  cases site <;> simp [EvK, PollEv, LoadEv, StoreEv] at h h' ⊢ <;>
    exact ⟨h'.1.trans h.1.symm, h'.2.1.trans h.2.1.symm⟩

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Dequant

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Dequant
open PTX PTX.Proof Control

noncomputable section

variable {P : Params} {L : Launch} {m : Mem0} {g : Nat} {e : Event}

/-- The pc classes of the role's events. -/
@[expose]
def PcClass (L : Launch) (g : Nat) (e : Event) : Prop :=
  (e.pc = 2644 ∧ ∃ ok, e.kind = .wait (MbarRow.loc L g .qUtccp) 0 ok true .cta) ∨
    (e.pc = 2677 ∧ ∃ b q ok, e.kind = .wait (MbarRow.loc L g (.rawReady b)) q ok true .cta) ∨
    (e.pc = 2684 ∧ ∃ b q ok, e.kind = .wait (MbarRow.loc L g (.svDone b)) q ok true .cta) ∨
    (e.pc = 3610 ∧ e.kind = .bar 12 none .sync) ∨
    ((∀ l q ok a sc, e.kind ≠ .wait l q ok a sc) ∧ e.kind ≠ .exit)

/-- An event that neither polls nor exits is in the last class. -/
theorem pcClass_other {pc : Nat} {kd k' : Kind} (h : kd = k')
    (h1 : ∀ l q ok a sc, k' ≠ .wait l q ok a sc := by simp) (h2 : k' ≠ .exit := by simp) :
    PcClass L g ⟨pc, kd⟩ :=
  .inr (.inr (.inr (.inr ⟨h ▸ h1, h ▸ h2⟩)))

/-- **The event of a warpgroup-2 state by its pc class.** -/
theorem ev_class (hp : Pre P L m) {d : D} (hev : Ev L g d e) (hub : ∀ f, e.kind ≠ .ub f)
    (hpc0 : e.pc ≤ 3610) : PcClass L g e := by
  obtain ⟨hpc, hk⟩ := hev
  obtain ⟨pc, kd⟩ := e
  simp only at hpc hk hub ⊢
  subst hpc
  obtain ⟨site, el, ac, l0, l1, cnt, sb, pb⟩ := d
  cases site with
  | wq =>
    rcases hk with ⟨ok, hk⟩ | ⟨f, hk⟩
    · exact .inl ⟨rfl, ok, hk.trans (by rw [q_loc hp]; rfl)⟩
    · exact absurd hk (hub f)
  | wraw =>
    rcases hk with ⟨ok, hk⟩ | ⟨f, hk⟩
    · exact .inr (.inl ⟨rfl, slotF sb, _, ok, hk.trans (by rw [raw_loc hp])⟩)
    · exact absurd hk (hub f)
  | wsv =>
    rcases hk with ⟨ok, hk⟩ | ⟨f, hk⟩
    · exact .inr (.inr (.inl ⟨rfl, slotF sb, _, ok, hk.trans (by rw [sv_loc hp])⟩))
    · exact absurd hk (hub f)
  | bar => exact .inr (.inr (.inr (.inl ⟨rfl, hk⟩)))
  | exit => simp [Site.pc] at hpc0
  | smr => obtain ⟨_, hk⟩ := hk; exact pcClass_other hk
  | lenA | lenB =>
    rcases hk with ⟨_, _, hk⟩ | ⟨f, hk⟩
    · exact pcClass_other hk
    · exact absurd hk (hub f)
  | scale _ | raw _ _ =>
    rcases hk with ⟨_, _, hk, -⟩ | ⟨f, hk⟩
    · exact pcClass_other hk
    · exact absurd hk (hub f)
  | store _ _ =>
    rcases hk with ⟨_, _, hk, -⟩ | ⟨f, hk⟩
    · exact pcClass_other hk
    · exact absurd hk (hub f)
  | fpx | arrD | arrF => exact pcClass_other hk

/-- **The code at a wait site is an acquiring poll.** -/
theorem wait_op {d : D} (hw : d.site = .wq ∨ d.site = .wraw ∨ d.site = .wsv) :
    ∀ ins, kernel.code[d.site.pc]? = some ins → VProgress.waitOp ins.op = true := by
  intro ins hc
  rcases hw with h | h | h <;> rw [h] at hc <;> simp only [Site.pc] at hc
  · obtain rfl := Option.some.inj (hc.symm.trans Shard5.code_mbarWait_13)
    rfl
  · obtain rfl := Option.some.inj (hc.symm.trans Shard5.code_mbarWait_14)
    rfl
  · obtain rfl := Option.some.inj (hc.symm.trans Shard5.code_mbarWait_15)
    rfl

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Dequant

end

section

-- domain: valid-rows
public section

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Dequant.Data
open PTX PTX.Proof PTX.Kernels.FlashMlaSparseDecodeH64
open Numeric.Dequant PTX.V5.Cert DequantChunkV5

abbrev chunkStart (r : Fin 4) (s : Fin 8) : Nat :=
  if h : s.val < 7 then (Site.raw r ⟨s.val + 1, by omega⟩).pc + 1
  else (Site.store r 6).pc + 8

abbrev chunkSteps (s : Fin 8) : Nat := if s.val = 0 then 14 else 15

abbrev chunkBaseAddress (r : Fin 4) (s : Fin 8) : Nat :=
  if s.val = 0 then 2472 + 80 * r.val else 2472

abbrev chunkAddress (r : Fin 4) (s : Fin 8) : Nat :=
  2472 + 80 * r.val + 10 * s.val

abbrev scaleLo (r : Fin 4) (s : Fin 8) : Nat := scBase r + 14 - 2 * s.val

abbrev chunkDelta (r : Fin 4) (s : Fin 8) : Int :=
  (2048 * r.val + 8192 * s.val : Nat)

private abbrev addressOffset (r : Fin 4) (s : Fin 8) : Option Int :=
  if s.val = 0 then none else some (chunkDelta r s)

private def chunkLayout (r : Fin 4) (s : Fin 8) : ChunkRegs where
  predicate := Regs.dequantScaleHigh
  duplicate := halfReg r s 0 - 1
  scaleLo := scaleLo r s
  selected := scBase r + 16 + s.val
  pairs := 2463 + 80 * r.val + 10 * s.val
  address := chunkBaseAddress r s
  packHi := rawReg r s + if s.val = 0 then 5 else if s.val = 7 then 6 else 7
  chunk := chunkReg r s

private theorem check_suffix {K : Kernel} {path : List (Nat × Instr)}
    (n : Nat) (h : checkCodeTable K path) : checkCodeTable K (path.drop n) := by
  unfold checkCodeTable at h ⊢
  simpa only [List.map_drop] using congrArg (fun entries => entries.drop n) h

private theorem chunk_code (r : Fin 4) (s : Fin 8) :
    checkCodeTable kernel ((chunkLayout r s).path (chunkStart r s) (addressOffset r s)) := by
  fin_cases r <;> fin_cases s
  · exact Paths5.path_entry_331_ok
  · exact Paths5.path_entry_333_ok
  · exact Paths5.path_entry_335_ok
  · exact Paths5.path_entry_337_ok
  · exact Paths5.path_entry_339_ok
  · exact Paths5.path_entry_341_ok
  · exact Paths5.path_entry_343_ok
  · exact check_suffix 7 Paths5.path_entry_344_ok
  · exact Paths5.path_entry_347_ok
  · exact Paths5.path_entry_349_ok
  · exact Paths5.path_entry_351_ok
  · exact Paths5.path_entry_353_ok
  · exact Paths5.path_entry_355_ok
  · exact Paths6.path_entry_357_ok
  · exact Paths6.path_entry_359_ok
  · exact check_suffix 7 Paths6.path_entry_360_ok
  · exact Paths6.path_entry_363_ok
  · exact Paths6.path_entry_365_ok
  · exact Paths6.path_entry_367_ok
  · exact Paths6.path_entry_369_ok
  · exact Paths6.path_entry_371_ok
  · exact Paths6.path_entry_373_ok
  · exact Paths6.path_entry_375_ok
  · exact check_suffix 7 Paths6.path_entry_376_ok
  · exact Paths6.path_entry_379_ok
  · exact Paths6.path_entry_381_ok
  · exact Paths6.path_entry_383_ok
  · exact Paths6.path_entry_385_ok
  · exact Paths6.path_entry_387_ok
  · exact Paths6.path_entry_389_ok
  · exact Paths6.path_entry_391_ok
  · exact check_suffix 7 Paths6.path_entry_392_ok

abbrev chunkAddrValue (r : Fin 4) (s : Fin 8) (base : BitVec 64) : Value :=
  .bits 32 (if s.val = 0 then base
    else truncBits 32 (truncBits 32 base + truncBits 32 (BitVec.ofInt 64 (chunkDelta r s))))

/-- Execute the packed products under the kernel's scale and BF16 readings. -/
theorem chunkSeg {L : Launch} {g : Nat} (r : Fin 4) (s : Fin 8)
    {w lo hi : Nat} (p : Bool) (hw : RawOk w)
    (hlo : lo < 255) (hhi : hi < 255) (base : BitVec 64) :
    Seg kernel Assumptions.all L g (chunkSteps s) (chunkStart r s)
      ([(Regs.dequantScaleHigh, .pred p)] ++ halfFacts r s w ++
        [(scaleLo r s, bits16 lo), (scaleLo r s + 1, bits16 hi),
          (chunkBaseAddress r s, .bits 32 base)])
      (chunkStart r s + chunkSteps s)
      [(chunkAddress r s, chunkAddrValue r s base),
        (chunkReg r s, dequantChunk w (if p then hi else lo))] := by
  intro t ht
  have hpc : 2696 ≤ chunkStart r s := by
    fin_cases r <;> fin_cases s <;> decide
  have ho : (chunkLayout r s).ordered := by
    fin_cases r <;> fin_cases s <;> decide
  obtain ⟨hpred, h0, h1, h2, h3, hl, hh, hbase, -⟩ := ht.2.2.2.2
  have hhalf : ∀ k < 4,
      t.regs ((chunkLayout r s).duplicate + 1 + k) =
        some (DequantChunkV5.rawHalf w k) := by
    have hd : (chunkLayout r s).duplicate + 1 = halfReg r s 0 := by
      simp only [chunkLayout, halfReg]
      omega
    intro k hk
    rw [hd]
    rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 by omega) with rfl | rfl | rfl | rfl
    · exact h0
    · exact h1
    · exact h2
    · exact h3
  obtain ⟨u, hr, hupc, hus, hua, huf, hchunk, haddr⟩ :=
    run_chunk (L := L) (g := g) (chunkLayout r s) (addressOffset r s) (chunk_code r s)
      ht.1 hpc ht.2.2.2.1 ho hw hlo hhi hpred hl hh hhalf hbase
  have hn : 14 + (addressOffset r s).toList.length = chunkSteps s := by
    by_cases hz : s.val = 0 <;> simp [addressOffset, chunkSteps, hz]
  rw [hn] at hr hupc
  refine ⟨u, ?_, hupc, hus.trans ht.2.1, hua.trans ht.2.2.1, huf, ?_, hchunk, trivial⟩
  · by_cases hz : s.val = 0
    · rw [chunkSteps, ite_eq_left hz] at hr ⊢
      exact hr
    · rw [chunkSteps, ite_eq_right hz] at hr ⊢
      exact hr
  by_cases hz : s.val = 0
  · have hOff : addressOffset r s = none := ite_eq_left hz
    rw [hOff] at haddr
    change u.regs (chunkLayout r s).address = t.regs (chunkLayout r s).address at haddr
    have ha : u.regs (chunkBaseAddress r s) = some (.bits 32 base) := haddr.trans hbase
    simpa only [chunkAddress, chunkBaseAddress, chunkAddrValue, hz, ite_true,
      Nat.mul_zero, Nat.add_zero] using ha
  · have hOff : addressOffset r s = some (chunkDelta r s) := ite_eq_right hz
    rw [hOff] at haddr
    have hReg : (chunkLayout r s).derivedAddress = chunkAddress r s := by
      simp only [ChunkRegs.derivedAddress, chunkLayout, chunkAddress]
      omega
    simpa only [hReg, chunkAddrValue, hz, ↓reduceIte] using haddr

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Dequant.Data

end

section

-- domain: valid-rows
public section

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Dequant.Data
open PTX PTX.Proof
open PTX.V5.Cert DequantScaleV5 Numeric.Dequant

/-- The first of the scale load's four consecutive output registers. -/
abbrev scaleInput (r : Fin 4) : Nat := if r.val = 0 then 2797 else 2798 + 20 * r.val

abbrev scaleAddress (r : Fin 4) : Nat := if r.val = 0 then 2817 else 2472 + 80 * r.val
abbrev scaleAddressBase (r : Fin 4) : Nat := if r.val = 0 then 2796 else 2472
abbrev scaleAddressOffset (r : Fin 4) : Int := ((2048 * r.val : Nat) : Int)

abbrev scaleAddressOps (r : Fin 4) (x y : BitVec 64) : List (Nat × Value) :=
  (scaleAddressBase r, .bits 32 x) :: (if r.val = 0 then [(517, .bits 32 y)] else [])

abbrev scaleAddressValue (r : Fin 4) (x y : BitVec 64) : Value :=
  .bits 32 (truncBits 32 (truncBits 32 x +
    if r.val = 0 then truncBits 32 y else truncBits 32 (BitVec.ofInt 64 (scaleAddressOffset r))))

private def move (r : Fin 4) (i : Fin 16) : ByteMove :=
  ⟨scaleInput r + (3 - i.val / 4), scaleInput r + 4 + i.val, scBase r + i.val, (i.val + 2) % 4⟩

private def scalePath (r : Fin 4) : List (Nat × Instr) :=
  path ((Site.scale r).pc + 1) (List.ofFn (move r)) ++
    [((Site.scale r).pc + 33, ⟨none,
      .int (addressAdd (scaleAddress r) (.reg (scaleAddressBase r))
        (if r.val = 0 then .reg 517 else .imm (scaleAddressOffset r)))⟩)]

private theorem scale_code (r : Fin 4) : checkCodeTable kernel (scalePath r) := by
  fin_cases r
  · exact Paths5.path_entry_329_ok
  · exact Paths5.path_entry_345_ok
  · exact Paths6.path_entry_361_ok
  · exact Paths6.path_entry_377_ok

private def scalePlan (r : Fin 4) (w0 w1 w2 w3 : Nat) : List (ByteMove × Nat) :=
  List.ofFn fun (i : Fin 16) => (move r i, [w0, w1, w2, w3].getD (3 - i.val / 4) 0)

private theorem scale_fact_order (r : Fin 4) {w0 w1 w2 w3 : Nat}
    (h0 : w0 < 2 ^ 32) (h1 : w1 < 2 ^ 32) (h2 : w2 < 2 ^ 32) :
    (scalePlan r w0 w1 w2 w3).map (fun (m, w) => (m.target, bits16 (byteAt w m.byte))) =
      scaleFacts (scBase r) (scWord w0 w1 w2 w3) := by
  obtain ⟨b00, b10, b20, b30⟩ := byteAt_scWord (w3 := w3) h0 h1 h2 0 (by decide)
  obtain ⟨b01, b11, b21, b31⟩ := byteAt_scWord (w3 := w3) h0 h1 h2 1 (by decide)
  obtain ⟨b02, b12, b22, b32⟩ := byteAt_scWord (w3 := w3) h0 h1 h2 2 (by decide)
  obtain ⟨b03, b13, b23, b33⟩ := byteAt_scWord (w3 := w3) h0 h1 h2 3 (by decide)
  simp only [Nat.reduceAdd] at *
  rw [scaleFacts, b00, b10, b20, b30, b01, b11, b21, b31, b02, b12, b22, b32,
    b03, b13, b23, b33]
  rfl

/-- Extract the loaded scale bytes and compute the next raw address. -/
theorem scaleLoadSeg {L : Launch} {g : Nat} (r : Fin 4) (w0 w1 w2 w3 : Nat)
    (h0 : w0 < 2 ^ 32) (h1 : w1 < 2 ^ 32) (h2 : w2 < 2 ^ 32) (h3 : w3 < 2 ^ 32)
    (x y : BitVec 64) :
    Seg kernel Assumptions.all L g 33 ((Site.scale r).pc + 1)
      ([scaleInput r, scaleInput r + 1, scaleInput r + 2, scaleInput r + 3].zip
        (words [w0, w1, w2, w3]) ++ scaleAddressOps r x y)
      ((Site.scale r).pc + 34)
      ((scaleAddress r, scaleAddressValue r x y) ::
        scaleFacts (scBase r) (scWord w0 w1 w2 w3)) := by
  intro t ht
  obtain ⟨hr0, hr1, hr2, hr3, had⟩ := ht.2.2.2.2
  change Proof.Holds t.regs (scaleAddressOps r x y) at had
  let ms := scalePlan r w0 w1 w2 w3
  have hlo : 2696 ≤ (Site.scale r).pc + 1 := by fin_cases r <;> decide
  have hKeys : writes ms = writes (scalePlan r 0 0 0 0) := rfl
  have hnd : (writes ms).Nodup := by
    rw [hKeys]
    fin_cases r <;> decide
  have hs {i : Nat} (hi : i < 4) : scaleInput r + i ∉ writes ms := by
    rw [hKeys]
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl | rfl | rfl | rfl
    all_goals fin_cases r <;> decide
  obtain ⟨u, hu, hup, hsub, hacc, hf, hBytes, hframe⟩ :=
    exec_bytes (L := L) (g := g) (ms := ms) ht.1 hlo ht.2.2.2.1 hnd (by
      intro m w hm
      obtain ⟨i, hi⟩ := List.mem_ofFn.mp hm
      cases hi
      refine ⟨Nat.mod_lt _ (by decide), ?_, hs (by omega), ?_⟩
      all_goals
        fin_cases i <;> first
          | exact h0
          | exact h1
          | exact h2
          | exact h3
          | exact hr0
          | exact hr1
          | exact hr2
          | exact hr3)
  have hpc : u.pc = (Site.scale r).pc + 33 := by
    simpa only [ms, scalePlan, List.length_ofFn, Nat.reduceMul, Nat.add_assoc, Nat.reduceAdd]
      using hup
  have ha : u.regs (scaleAddressBase r) = some (.bits 32 x) := by
    exact (hframe _ (by rw [hKeys]; fin_cases r <;> decide)).trans had.1
  let rhs : Opnd := if r.val = 0 then .reg 517 else .imm (scaleAddressOffset r)
  let value := if r.val = 0 then truncBits 32 y
    else truncBits 32 (BitVec.ofInt 64 (scaleAddressOffset r))
  have hRhs : readBits L g u 32 rhs = .ok value ∧
      ∃ z, readValue L g u 32 rhs = .ok (.bits 32 z) := by
    by_cases h : r.val = 0
    · have hAddr : u.regs 517 = some (.bits 32 y) := by
        apply (hframe _ (by rw [hKeys]; fin_cases r <;> decide)).trans
        obtain ⟨-, hy, -⟩ : Proof.Holds t.regs [(2796, .bits 32 x), (517, .bits 32 y)] := by
          simpa only [scaleAddressOps, scaleAddressBase, h, ↓reduceIte] using had
        exact hy
      simp [rhs, value, h, readBits, readValue, readReg, hAddr, bind, Except.bind,
        pure, Except.pure]
    · simp [rhs, value, h, readValue, readBits, bind, Except.bind, pure, Except.pure]
  have he := address_step (L := L) (g := g) (d := scaleAddress r) (t := u)
    (by omega) hf ha (by by_cases h : r.val = 0 <;> simp [rhs, h, Op.isLocal,
      Op.varyingSregs, Opnd.varying?]) hRhs.1 hRhs.2
  let v := PTX.next (setReg u (scaleAddress r) (scaleAddressValue r x y))
  have htail : execPath Assumptions.all L g (scalePath r |>.drop 32) u = some v := by
    change execPath Assumptions.all L g
      [((Site.scale r).pc + 33, ⟨none,
        .int (addressAdd (scaleAddress r) (.reg (scaleAddressBase r))
          (if r.val = 0 then .reg 517 else .imm (scaleAddressOffset r)))⟩)] u = some v
    exact execPath_step hpc he (execPath_nil _ _ _ _)
  have hPrefix : List.take 32 (scalePath r) = path ((Site.scale r).pc + 1) (ms.map Prod.fst) := by
    simp only [scalePath, ms, scalePlan, List.map_ofFn, Function.comp_def]
    rfl
  have hrun : V5.Core.run kernel Assumptions.all L g 33 t = some v := by
    refine runPath_generic (scale_code r) ?_
    rw [← List.take_append_drop 32 (scalePath r), execPath_append, hPrefix, hu]
    exact htail
  refine ⟨v, hrun, by simp [v, PTX.next, setReg, hpc], hsub.trans ht.2.1,
    hacc.trans ht.2.2.1, hf, by simp [v, PTX.next, setReg], ?_⟩
  rw [← scale_fact_order r h0 h1 h2]
  refine holds_of_mem fun a val hm => ?_
  obtain ⟨⟨m, w⟩, hm', heq⟩ := List.mem_map.mp hm
  cases heq
  obtain ⟨i, hi⟩ := List.mem_ofFn.mp hm'
  cases hi
  have hd : (move r i).target ≠ scaleAddress r := by
    have hsmall : (move r i).target ≤ 440 := by
      change scBase r + i.val ≤ 440
      unfold scBase
      omega
    have hlarge : 2472 ≤ scaleAddress r := by
      unfold scaleAddress
      split_ifs <;> omega
    omega
  simpa [v, PTX.next, setReg, Function.update, hd] using hBytes _ _ hm'

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Dequant.Data

end

section

public section

/-! # Warpgroup 2's strict step at its `setmaxnreg` (pcs 2606-2630)

`stepAt_smrS`: the strict V5 step at the `setmaxnreg`, for a state at
element 0. The walk to the successor (`smrSeg_*`) pairs the five `ld.param` reads of `param_0`
under `Pre` with fixed instruction counts between the reads. Branches use the decoded
test and the predicate established at their program counter. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Dequant.Control
open PTX PTX.Proof
open PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Word

noncomputable section
set_option maxRecDepth 100000

variable {P : Params} {L : Launch} {g : Nat} {w : BitVec 64} {m : Mem0}

theorem ldp_ex (hp : Pre P L m) {pc d off x n b : Nat} {ty : DType} {F G : List (Nat × Value)}
    (hc : kernel.code[pc]? = some (ldpIns ty off d))
    (hty : (ty = .int .b 32 ∧ n = 4) ∨ (ty = .int .b 64 ∧ n = 8)) (hal : off % n = 0)
    (hoff : off + n ≤ 304) (hf : (off, x, n) ∈ p0fields P L)
    (hbase : (Regs.dequantParamBase, .ptr 64 false (.param (param "0")) 0) ∈ F)
    (hd : d ∉ F.map Prod.fst)
    (rest : ∃ k, Seg kernel Assumptions.all L g k (pc + 1)
      ((d, .bits (8 * n) (BitVec.ofNat 64 (leNat x 0 n))) :: F) b G) :
    ∃ k, Seg kernel Assumptions.all L g k pc F b G :=
  certThen ⟨1, seg_ldp hp hc hty hal hoff hf hbase
    fun _ hq he => hd (by rw [← he]; exact List.mem_map_of_mem hq)⟩ rest

set_option hygiene false in
local macro "ldp_at " c:term:max ty:term:max off:term:max d:term:max n:term:max x:term:max :
    tactic => `(tactic| (
  refine ldp_ex (ty := $ty) (off := $off) (d := $d) (n := $n) (x := $x) hp $c (by decide)
    (by decide) (by decide) (by simp [p0fields])
    (by repeat (first | exact mem_factsFrom_eq (by decide +kernel) rfl |
      apply List.mem_cons_of_mem))
    (by simp only [List.map_cons, factsFrom_keys]; decide +kernel) ?_))

set_option hygiene false in
local macro "cut_at " q:term:max " steps " n:term:max : tactic => `(tactic| (
  refine certThen (q := $q) (H := factsFrom (ctlLive $q)
    (valueOf P L g ⟨.smr, 0, ac, pw P.topk, pw P.extra_topk, cnt, sb, pb⟩))
    ⟨$n, by dq_segS⟩ ?_))

set_option hygiene false in
local macro "batch_check" : tactic => `(tactic| (
  cut_at 2609 steps 2
  ldp_at (mla_code% 2609) (.int .b 32) 0 2429 4 P.b
  cut_at 2611 steps 1))

set_option hygiene false in
local macro "smr_pre" : tactic => `(tactic| (
  batch_check
  refine certPredicate (p := 130) (c := scmp .ge .s (r2W L g) (pw P.b)) (c' := false)
    (mem_factsFrom_eq (show 130 ∈ ctlLive 2611 by decide +kernel) rfl) h1 ?_
  cut_at 2612 steps 1))

set_option hygiene false in
local macro "smr_extra" : tactic => `(tactic| (
  cut_at 2617 steps 1
  refine certPredicate (p := 131) (c := eqz64 (pw8 (P.topkLenBase.getD 0))) (c' := true)
    (mem_factsFrom_eq (show 131 ∈ ctlLive 2617 by decide +kernel) rfl) h2 ?_
  cut_at 2627 steps 7))

set_option hygiene false in
local macro "smr_lens" : tactic => `(tactic| (
  ldp_at
    (PTX.V5.Cert.codeSlice_at Shard5.shardCode_ok (i := 52) rfl)
     (.int .b 64) 80 3017 8 (P.topkLenBase.getD 0)
  ldp_at (PTX.V5.Cert.codeSlice_at Shard5.shardCode_ok (i := 53) rfl) (.int .b 32) 40 2985 4 P.topk
  ldp_at
    (PTX.V5.Cert.codeSlice_at Shard5.shardCode_ok (i := 54) rfl)
     (.int .b 64) 144 3018 8 (P.extraTopkLenBase.getD 0)
  ldp_at
    (PTX.V5.Cert.codeSlice_at Shard5.shardCode_ok (i := 55) rfl)
     (.int .b 32) 120 2986 4 P.extra_topk))

/-- The set-up's walk to the first length load (pc 2607 to 2620). -/
theorem smrSeg_lenA (hp : Pre P L m) (ac : List Value) (l0 l1 cnt : BitVec 64) (sb pb : Bool)
    (h1 : scmp .ge .s (r2W L g) (pw P.b) = false)
    (h2 : eqz64 (pw8 (P.topkLenBase.getD 0)) = false) :
    ∃ n, Seg kernel Assumptions.all L g n (2606 + 1)
      (factsFrom (ctlLive 2606) (valueOf P L g ⟨.smr, 0, ac, l0, l1, cnt, sb, pb⟩)) 2620
      (factsFrom (ctlLive 2620)
        (valueOf P L g ⟨.lenA, 0, ac, pw P.topk, pw P.extra_topk, cnt, sb, pb⟩)) := by
  smr_pre; smr_lens
  cut_at 2617 steps 1
  refine certPredicate (p := 131) (c := eqz64 (pw8 (P.topkLenBase.getD 0))) (c' := false)
    (mem_factsFrom_eq (show 131 ∈ ctlLive 2617 by decide +kernel) rfl) h2 ?_
  exact ⟨3, by dq_segS⟩

/-- To the second length load (pc 2630): the first pointer is null. -/
theorem smrSeg_lenB (hp : Pre P L m) (ac : List Value) (l0 l1 cnt : BitVec 64) (sb pb : Bool)
    (h1 : scmp .ge .s (r2W L g) (pw P.b) = false)
    (h2 : eqz64 (pw8 (P.topkLenBase.getD 0)) = true)
    (h3 : eqz64 (pw8 (P.extraTopkLenBase.getD 0)) = false) :
    ∃ n, Seg kernel Assumptions.all L g n (2606 + 1)
      (factsFrom (ctlLive 2606) (valueOf P L g ⟨.smr, 0, ac, l0, l1, cnt, sb, pb⟩)) 2630
      (factsFrom (ctlLive 2630)
        (valueOf P L g ⟨.lenB, 0, ac, pw P.topk, pw P.extra_topk, cnt, sb, pb⟩)) := by
  smr_pre; smr_lens
  smr_extra
  refine certPredicate (p := 132) (c := eqz64 (pw8 (P.extraTopkLenBase.getD 0))) (c' := _)
    (mem_factsFrom_eq (show 132 ∈ ctlLive 2627 by decide +kernel) rfl) h3 ?_
  exact ⟨3, by dq_segS⟩

private theorem smrQTail (ac : List Value) (cnt : BitVec 64) (sb pb : Bool) :
    Seg kernel Assumptions.all L g 14 2627
      ((Regs.dequantExtraLengthAbsent, .pred true) :: factsFrom (ctlLive 2627)
        (valueOf P L g ⟨.smr, 0, ac, pw P.topk, pw P.extra_topk, cnt, sb, pb⟩)) 2644
      (factsFrom (ctlLive 2644)
        (valueOf P L g ⟨.wq, 0, ac, pw P.topk, pw P.extra_topk, cnt, sb, pb⟩)) := by
  dq_segS

/-- To the Q poll (pc 2644): both pointers are null. -/
theorem smrSeg_wq (hp : Pre P L m) (ac : List Value) (l0 l1 cnt : BitVec 64) (sb pb : Bool)
    (h1 : scmp .ge .s (r2W L g) (pw P.b) = false)
    (h2 : eqz64 (pw8 (P.topkLenBase.getD 0)) = true)
    (h3 : eqz64 (pw8 (P.extraTopkLenBase.getD 0)) = true) :
    ∃ n, Seg kernel Assumptions.all L g n (2606 + 1)
      (factsFrom (ctlLive 2606) (valueOf P L g ⟨.smr, 0, ac, l0, l1, cnt, sb, pb⟩)) 2644
      (factsFrom (ctlLive 2644)
        (valueOf P L g ⟨.wq, 0, ac, pw P.topk, pw P.extra_topk, cnt, sb, pb⟩)) := by
  smr_pre; smr_lens
  smr_extra
  refine certPredicate (p := 132) (c := eqz64 (pw8 (P.extraTopkLenBase.getD 0))) (c' := _)
    (mem_factsFrom_eq (show 132 ∈ ctlLive 2627 by decide +kernel) rfl) h3 ?_
  exact ⟨14, smrQTail ac cnt sb pb⟩

/-- To the return (pc 3611): the CTA is beyond the batch. -/
theorem smrSeg_exit (hp : Pre P L m) (ac : List Value) (l0 l1 cnt : BitVec 64) (sb pb : Bool)
    (h1 : scmp .ge .s (r2W L g) (pw P.b) = true) :
    ∃ n, Seg kernel Assumptions.all L g n (2606 + 1)
      (factsFrom (ctlLive 2606) (valueOf P L g ⟨.smr, 0, ac, l0, l1, cnt, sb, pb⟩)) 3611
      (factsFrom (ctlLive 3611)
        (valueOf P L g ⟨.exit, 0, ac, pw P.topk, pw P.extra_topk, cnt, sb, pb⟩)) := by
  batch_check
  refine certPredicate (p := 130) (c := scmp .ge .s (r2W L g) (pw P.b)) (c' := true)
    (mem_factsFrom_eq (show 130 ∈ ctlLive 2611 by decide +kernel) rfl) h1 ?_
  exact ⟨1, by dq_segS⟩

private theorem dqAdvance {d dn : D} {op : Op}
    (hc : kernel.code[d.site.pc]? = some ⟨none, op⟩) (hl : op.isLocal = false)
    (hf : ∀ {t e u}, Fires d.site.pc (eventTmpl Assumptions.all L g t op) e (some u) →
      u = PTX.next t)
    (hn : ∀ e, succ P L g d e = some (some dn))
    (hd : d.el = 0) (hdn : dn.el = 0) (hi : dn.el < elems dn.site)
    (hpath : ∃ n, Seg kernel Assumptions.all L g n (d.site.pc + 1)
      (facts P L g d) dn.site.pc (facts P L g dn)) : (sites P L g w).toInline.StepAt d := by
  refine advanceStrictSite hc hl trivial hf hn ?_ ?_ hi hpath
  · intro t ht
    exact ⟨ht.1, ht.2.1.trans hd, ht.2.2.1.trans (by simp [D.acc, hd]), ht.2.2.2⟩
  · intro t ht
    exact ⟨ht.1, ht.2.1.trans hdn.symm, ht.2.2.1.trans (by simp [D.acc, hdn]), ht.2.2.2⟩

set_option hygiene false in
local macro "smr_to " S:term:max " using " hs:Lean.Parser.Tactic.simpLemma,+ : tactic => `(tactic| (
  refine dqAdvance (dn := ⟨$S, 0, ac, pw P.topk, pw P.extra_topk, cnt, sb, pb⟩)
    DequantV5.acquireCode rfl
    (fun hf => by
      obtain ⟨_, _, hu⟩ := DequantV5.acquire DequantV5.acquireCode hf
      exact Option.some.inj hu)
    (fun _ => by simp only [succ, afterSmr, afterA, $hs,*, Bool.false_eq_true, ↓reduceIte])
    rfl rfl Nat.one_pos ?_
  dsimp only [facts, Site.pc, rowBase]))


theorem stepAt_smrS (hp : Pre P L m) (d : D) (hs : d.site = .smr) (he : d.el = 0) :
    (sites P L g w).toInline.StepAt d := by
  dq_state d
  simp only at hs he
  subst he hs
  cases h1 : scmp .ge .s (r2W L g) (pw P.b)
  · cases h2 : eqz64 (pw8 (P.topkLenBase.getD 0))
    · smr_to .lenA using h1, h2
      exact smrSeg_lenA hp ac l0 l1 cnt sb pb h1 h2
    · cases h3 : eqz64 (pw8 (P.extraTopkLenBase.getD 0))
      · smr_to .lenB using h1, h2, h3
        exact smrSeg_lenB hp ac l0 l1 cnt sb pb h1 h2 h3
      · smr_to .wq using h1, h2, h3
        exact smrSeg_wq hp ac l0 l1 cnt sb pb h1 h2 h3
  · smr_to .exit using h1
    exact smrSeg_exit hp ac l0 l1 cnt sb pb h1
end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Dequant.Control

end

section

public section

/-! # Warpgroup 2's strict steps at the sites without data

`stepAt_<site>S`: the strict V5 step of the control machine at
`wq`, `wraw`, `wsv`, `fpx`, `arrD`, `bar`,
`exit`, the two length loads (`lenA`, `lenB`) and the last store of a row (`store r 7`), for a
state at element 0 (the other elements have a false invariant). The control segments are exact
The segments write only control registers.
`stepAt_arrFS` cuts the ring's advance at pc 3603 (`ringSegS`); the set-up's `smr` is in
`StepForSmr.lean`. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Dequant.Control
open PTX PTX.Proof
open PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Word

noncomputable section
set_option maxRecDepth 100000

variable {P : Params} {L : Launch} {g : Nat} {w : BitVec 64}

theorem stepAt_fpxS (d : D) (hs : d.site = .fpx) (he : d.el = 0) :
    (sites P L g w).toInline.StepAt d := by
  dq_state d
  simp only at hs he
  subst he hs
  refine ⟨fun _ => ⟨_, DequantV5.fenceCode, rfl, trivial⟩, ?_⟩
  intro t e u ins hat _ hc hf
  obtain ⟨_, hu⟩ := DequantV5.fence hc hf
  cases hu
  have hbase : t.regs 2788 = some (w32 (r2330W L sb)) :=
    holds_mem hat.2.2.2.2 (mem_factsFrom (show 2788 ∈ ctlLive 3595 by decide +kernel))
  have hp : (PTX.next t).pc = 3596 := congrArg (· + 1) hat.1
  have hrun := DequantV5.readySetup (L := L) (g := g) hp hat.2.2.2.1 hbase
  let v := DequantV5.readyState (PTX.next t) (r2330W L sb)
  refine .inl (.inr ⟨⟨.arrD, 0, ac, l0, l1, cnt, sb, pb⟩, v, rfl,
    PTX.V5.Core.run_rtg hrun, ⟨?_, hat.2.1, hat.2.2.1, hat.2.2.2.1, ?_⟩, Nat.one_pos⟩)
  · simp only [v, DequantV5.readyState, PTX.next, setReg, hat.1]
    rfl
  · refine holds_of_pointwise fun r hmem => ?_
    by_cases h : r = 2783
    · subst r
      simp [v, DequantV5.readyState, PTX.next, setReg]
      rfl
    · have hframe : ∀ r ∈ ctlLive 3597, r ≠ 2783 → r ∈ ctlLive 3595 := by decide +kernel
      have hreg := holds_mem hat.2.2.2.2 (mem_factsFrom (hframe r hmem h))
      change v.regs r = some (valueOf P L g ⟨.fpx, 0, ac, l0, l1, cnt, sb, pb⟩ r)
      simpa [v, DequantV5.readyState, PTX.next, setReg, Function.update, h] using hreg

private theorem dqStrictPoll {d : D} {dst : Bool → D} {p base : Nat} {off : Int}
    {par : Opnd} {acq : Bool} {sc : MbarScope}
    (hc : kernel.code[d.site.pc]? = some ⟨none, .mbarWait p base off par acq sc⟩)
    (hfree : ∀ q ∈ facts P L g d, q.1 ≠ p)
    (hd : d.el = 0) (hdn : ∀ ok, (dst ok).el = 0) (hi : ∀ ok, (dst ok).el < elems (dst ok).site)
    (hn : ∀ m q ok scope, succ P L g d ⟨d.site.pc, .wait m q ok acq scope⟩ =
      some (some (dst ok)))
    (hpath : ∀ ok, ∃ n, Seg kernel Assumptions.all L g n (d.site.pc + 1)
      ((p, .pred ok) :: facts P L g d) (dst ok).site.pc (facts P L g (dst ok))) :
    (sites P L g w).toInline.StepAt d := by
  refine ⟨fun _ => ⟨_, hc, rfl, trivial⟩, ?_⟩
  intro t e u ins hat _ hcode hf
  obtain rfl := Option.some.inj (hcode.symm.trans hc)
  obtain ⟨m, q, ok, scope, rfl, rfl⟩ := pollFiring hf
  have ht : At t d.site.pc (facts P L g d) :=
    ⟨hat.1, hat.2.1.trans hd, hat.2.2.1.trans (by simp [D.acc, hd]), hat.2.2.2⟩
  obtain ⟨n, hp⟩ := hpath ok
  obtain ⟨v, hrun, hv⟩ := hp _ (ht.set hfree)
  exact .inl (.inr ⟨dst ok, v, hn m q ok scope,
    V5.Core.run_rtg hrun,
    ⟨hv.1, hv.2.1.trans (hdn ok).symm,
      hv.2.2.1.trans (by simp [D.acc, hdn ok]), hv.2.2.2⟩, hi ok⟩)

set_option hygiene false in
local macro "dq_wait " cert:term:max " from " site:term:max " to " target:term
    " using " succPath:tacticSeq : tactic => `(tactic| (
  subst s
  let src : D := ⟨$site, 0, ac, l0, l1, cnt, sb, pb⟩
  refine dqStrictPoll (d := src) (dst := fun ok => if ok then $target else src)
    $cert (by fresh_fact) rfl ?_ ?_ (fun _ _ _ _ => rfl) ?_
  · intro ok
    cases ok <;> (try simp only [Bool.false_eq_true, Bool.true_eq, ↓reduceIte])
    all_goals first | rfl | (simp only [loopEntry]; split <;> rfl)
  · intro ok
    cases ok <;> (try simp only [Bool.false_eq_true, Bool.true_eq, ↓reduceIte])
    all_goals first
      | exact Nat.one_pos
      | exact (by decide : 0 < 4)
      | (simp only [loopEntry]; split <;> exact Nat.one_pos)
  · intro ok
    cases ok <;> (try simp only [Bool.false_eq_true, Bool.true_eq, ↓reduceIte])
    · refine ⟨2, ?_⟩
      dq_segS
    · ($succPath)))


theorem stepAt_wrawS (d : D) (hs : d.site = .wraw) (he : d.el = 0) :
    (sites P L g w).toInline.StepAt d := by
  dq_state d
  simp only at hs he
  subst he
  dq_wait Shard5.code_mbarWait_14 from .wraw to { src with site := .wsv } using
  refine ⟨5, ?_⟩
  dq_segS

theorem stepAt_arrDS (d : D) (hs : d.site = .arrD) (he : d.el = 0) :
    (sites P L g w).toInline.StepAt d := by
  dq_state d
  simp only at hs he
  subst he hs
  refine dqAdvance (dn := ⟨.arrF, 0, ac, l0, l1, cnt, sb, pb⟩)
    DequantV5.readyArriveCode rfl DequantV5.readyArriveNext (fun _ => rfl)
    rfl rfl Nat.one_pos ?_
  dsimp only [facts, Site.pc, rowBase]
  cert_span using dq_segS

theorem stepAt_barS (d : D) (hs : d.site = .bar) (he : d.el = 0) :
    (sites P L g w).toInline.StepAt d := by
  dq_state d
  simp only at hs he
  subst he hs
  refine ⟨?_, ?_⟩
  · intro _
    obtain ⟨ins, hc, hl, hg⟩ := DequantV5.closingBarSite
    exact ⟨ins, hc, hl, hg ▸ trivial⟩
  · intro t e u ins hat _ hc hf
    have hid : t.regs 2878 = some (w32 (i32 12)) :=
      holds_mem hat.2.2.2.2 (mem_factsFrom (show 2878 ∈ ctlLive 3610 by decide +kernel))
    have hn : t.regs 2879 = some (w32 (i32 384)) :=
      holds_mem hat.2.2.2.2 (mem_factsFrom (show 2879 ∈ ctlLive 3610 by decide +kernel))
    obtain ⟨_, hu⟩ := DequantV5.closingBar hc hid hn hf
    cases hu
    refine .inl (.inr ⟨⟨.exit, 0, ac, l0, l1, cnt, sb, pb⟩, PTX.next t, rfl, .refl, ?_,
      Nat.one_pos⟩)
    exact ⟨congrArg (· + 1) hat.1, hat.2.1, hat.2.2.1, hat.2.2.2.1, trivial⟩

theorem stepAt_wsvS (d : D) (hs : d.site = .wsv) (he : d.el = 0) :
    (sites P L g w).toInline.StepAt d := by
  dq_state d
  simp only at hs he
  subst he
  dq_wait Shard5.code_mbarWait_15 from .wsv to { src with site := .scale 0 } using
  cases sb <;> refine ⟨9, ?_⟩ <;> dq_segS

private abbrev qPollFacts (P : Params) (L : Launch) (g : Nat) (d : D) :=
  (4124, Value.pred true) :: facts P L g { d with site := .wq }

private abbrev qTestFacts (P : Params) (L : Launch) (g : Nat) (d : D) :=
  (133, Value.pred (scmpi .lt .s (r57 d.l0 d.l1) 64)) :: qPollFacts P L g d

private theorem qTestPath (d : D) :
    Seg kernel Assumptions.all L g 2 2645 (qPollFacts P L g d) 2648 (qTestFacts P L g d) := by
  intro t ht
  cert_path_frame ht

private theorem qTestBranch (d : D) {b : Bool} (hb : scmpi .lt .s (r57 d.l0 d.l1) 64 = b) :
    Seg kernel Assumptions.all L g 1 2648 (qTestFacts P L g d)
      (if b then 3608 else 2649) (qTestFacts P L g d) := by
  have hmem : (133, Value.pred b) ∈ qTestFacts P L g d := by
    rw [← hb]
    exact List.mem_cons_self
  exact exactBranch b (mla_code% 2648) bra_rule noSegments.segFreePc hmem

private theorem qPollPath (d : D) :
    ∃ n, Seg kernel Assumptions.all L g n 2645 (qPollFacts P L g d)
      (loopEntry d).site.pc (facts P L g (loopEntry d)) := by
  unfold loopEntry
  split <;> rename_i hb
  · refine certThen ⟨3, (qTestPath d).comp (qTestBranch d hb)⟩ ⟨2, ?_⟩
    dq_segS
  · refine certThen ⟨3, (qTestPath d).comp (qTestBranch d (Bool.eq_false_iff.mpr hb))⟩ ?_
    let dn : D := { d with site := .wraw, cnt := neg32 (nblk d.l0 d.l1), sb := false, pb := false }
    refine certThen (q := 2655)
      (H := (2446, w32 (andi (r54W L g) 7)) ::
        factsFrom ((ctlLive 2655).erase 2446) (valueOf P L g dn))
      ⟨6, ?_⟩ ?_
    · dsimp only [dn]
      intro t ht
      cert_path_frame ht
    · refine certThen (q := 2667) (H := factsFrom (ctlLive 2667) (valueOf P L g dn))
        ⟨12, ?_⟩ ⟨10, ?_⟩
      · dsimp only [dn]
        intro t ht
        cert_path_frame ht
      · dsimp only [dn]
        intro t ht
        cert_path_frame ht

theorem stepAt_wqS (d : D) (hs : d.site = .wq) (he : d.el = 0) :
    (sites P L g w).toInline.StepAt d := by
  dq_state d
  simp only at hs he
  subst he
  dq_wait Shard5.code_mbarWait_13 from .wq to (loopEntry src) using
  exact qPollPath src

theorem ringSegS (ac : List Value) (l0 l1 cnt : BitVec 64) (sb pb : Bool) :
    ∃ n, Seg kernel Assumptions.all L g n 3600
      (factsFrom (ctlLive 3599) (valueOf P L g ⟨.arrF, 0, ac, l0, l1, cnt, sb, pb⟩))
      3607 (factsFrom (ctlLive 3607)
        (valueOf P L g ⟨.bar, 0, ac, l0, l1, addi cnt 1, !sb, pb != sb⟩)) := by
  refine certThen (q := 3603) (H := (Regs.dequantNextParity, .pred (pb != sb)) ::
    factsFrom ((ctlLive 3603).erase Regs.dequantNextParity)
      (valueOf P L g ⟨.arrF, 0, ac, l0, l1, cnt, sb, pb⟩)) ?_ ?_
  · refine ⟨3, ?_⟩
    intro t ht
    have hs := holds_mem ht.2.2.2.2
      (mem_factsFrom (show 2988 ∈ ctlLive 3599 by decide +kernel))
    have hb := holds_mem ht.2.2.2.2
      (mem_factsFrom (show 351 ∈ ctlLive 3599 by decide +kernel))
    have hslot : t.regs 2988 = some (.bits 32 (if sb then 1 else 0)) := by
      cases sb <;> exact hs
    have hparity : t.regs 351 = some (.bits 16 (if pb then 1 else 0)) := by
      change t.regs 351 = some (.bits 16 (truncBits 16 (parB pb) &&& i16 255)) at hb
      have hlow : truncBits 16 (parB pb) &&& i16 255 = (if pb then 1 else 0) := by
        cases pb <;> decide +kernel
      rwa [hlow] at hb
    have hrun := DequantV5.paritySetup (L := L) (g := g) ht.1 ht.2.2.2.1 hslot hparity
    refine ⟨_, hrun, ?_, ht.2.1, ht.2.2.1, ht.2.2.2.1, ?_⟩
    · simp [DequantV5.parityState, PTX.next, setReg, ht.1]
    · refine ⟨by simp [Regs.dequantNextParity, DequantV5.parityState, PTX.next, setReg], ?_⟩
      refine holds_of_pointwise fun r hr => ?_
      have hframe : ∀ r ∈ (ctlLive 3603).erase Regs.dequantNextParity,
          r ∈ ctlLive 3599 ∧ r ≠ 136 ∧ r ≠ 450 ∧ r ≠ 449 := by decide +kernel
      obtain ⟨hm, h136, h450, h449⟩ := hframe r hr
      have h := holds_mem ht.2.2.2.2 (mem_factsFrom hm)
      simpa [DequantV5.parityState, PTX.next, setReg, Function.update_apply, h136, h450, h449]
        using h
  · refine ⟨4, ?_⟩
    intro t ht
    have hkeys : (ctlLive 3603).erase Regs.dequantNextParity =
        [513, 516, 517, 518, 2789, 2987] := by decide +kernel
    have hF := ht.2.2.2.2.2
    rw [hkeys] at hF
    have hs := hF.2.2.2.2.1
    have hn := hF.2.2.2.2.2.1
    have hslot : t.regs 2789 = some (.bits 32 (if sb then 4294967294 else 4294967295)) := by
      change t.regs 2789 = some (.bits 32 (not32 (slW sb))) at hs
      have hword : not32 (slW sb) = (if sb then 4294967294 else 4294967295) := by
        cases sb <;> decide +kernel
      rwa [hword] at hs
    have hrun := DequantV5.advanceSetup (L := L) (g := g)
      ht.1 ht.2.2.2.1 hslot ht.2.2.2.2.1 hn
    refine ⟨_, hrun, ?_, ht.2.1, ht.2.2.1, ht.2.2.2.1, ?_⟩
    · simp [DequantV5.advanceState, PTX.next, setReg, ht.1]
    · refine holds_of_pointwise fun r hr => ?_
      have hregs : ∀ r ∈ ctlLive 3607,
          r = 137 ∨ r = 457 ∨ r = 513 ∨ r = 516 ∨ r = 517 ∨ r = 518 ∨
            r = 2987 ∨ r = 2988 :=
        by decide +kernel
      rcases hregs r hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals simp only [DequantV5.advanceState, PTX.next, setReg, Function.update_apply,
        Nat.reduceEqDiff, ↓reduceIte]
      · rfl
      · cases sb <;> cases pb <;> rfl
      · change t.regs 513 = some (w32 (r55W L g))
        exact hF.1
      · change t.regs 516 = some (w32 (r58W L g))
        exact hF.2.1
      · change t.regs 517 = some (w32 (r59W L g))
        exact hF.2.2.1
      · change t.regs 518 = some (w32 (r60W L g))
        exact hF.2.2.2.1
      · rfl
      · cases sb <;> rfl


set_option hygiene false in
local macro "arr_step " S:term:max : tactic => `(tactic| (
  refine dqAdvance (dn := ⟨$S, 0, ac, l0, l1, addi cnt 1, !sb, pb != sb⟩)
    DequantV5.freeArriveCode rfl DequantV5.freeArriveNext
    (fun _ => by simp only [succ, advance, hz, Bool.false_eq_true, ↓reduceIte])
    rfl rfl Nat.one_pos ?_
  dsimp only [facts, Site.pc, rowBase]
  refine certThen (q := 3607) (H := factsFrom (ctlLive 3607)
    (valueOf P L g ⟨.bar, 0, ac, l0, l1, addi cnt 1, !sb, pb != sb⟩))
    (ringSegS ac l0 l1 cnt sb pb) ?_
  refine certPredicate (p := Regs.dequantBlocksRemain) (c := scmpi .ne .b (addi cnt 1) 0) (c' := _)
    (mem_factsFrom_eq (show 137 ∈ ctlLive 3607 by decide +kernel) rfl) hz ?_
  cert_span using dq_segS))

theorem stepAt_arrFS (d : D) (hs : d.site = .arrF) (he : d.el = 0) :
    (sites P L g w).toInline.StepAt d := by
  dq_state d
  simp only at hs he
  subst he hs
  cases hz : scmpi .ne .b (addi cnt 1) 0
  · arr_step .bar
  · arr_step .wraw


set_option hygiene false in
local macro "dq_store_last " cert:term:max row:term:max dst:term:max : tactic => `(tactic| (
  subst s
  let src : D := ⟨.store $row 7, 0, ac, l0, l1, cnt, sb, pb⟩
  let dn : D := ⟨$dst, 0, ac, l0, l1, cnt, sb, pb⟩
  refine ⟨fun _ => ⟨_, $cert, rfl, trivial⟩, ?_⟩
  intro t e u ins ht hi hc hf
  refine finishStoreFor (C := (sites P L g w).toInline) (d := src) (dn := dn)
    (F := facts P L g src) (G := facts P L g dn) $cert rfl rfl ?_ (fun _ hv => hv)
    (by change 0 < elems $dst; decide) ?_ ins ht hi hc hf
  · intro v hv
    refine ⟨hv.1, ?_, hv.2.2.1, hv.2.2.2⟩
    rw [hv.2.1]
    change ¬ 1 < 1
    exact Nat.lt_irrefl _
  · cert_span using dq_segS))

theorem stepAt_store7S (r : Fin 4) (d : D) (hs : d.site = .store r 7) (he : d.el = 0) :
    (sites P L g w).toInline.StepAt d := by
  dq_state d
  simp only at hs he
  subst he
  fin_cases r
  · dq_store_last Shard5.code_store_58 0 (.scale 1)
  · dq_store_last Shard6.code_store_66 1 (.scale 2)
  · dq_store_last Shard6.code_store_74 2 (.scale 3)
  · dq_store_last Shard7.code_store_82 3 .fpx

theorem stepAt_exitS (d : D) (hs : d.site = .exit) : (sites P L g w).toInline.StepAt d := by
  have hp : d.site.pc = 3611 := by show d.site.pc = 3611; rw [hs]; rfl
  refine ⟨fun _ => ⟨⟨none, .ret⟩, ReturnV5.code hp, rfl, trivial⟩,
    fun ins _ _ hc hf => ?_⟩
  exact (ReturnV5.noContinuation hp hc hf).elim

set_option hygiene false in
local macro "dq_first_word " site:term:max " with " flag:term:max " steps " n:term:max :
    tactic => `(tactic| (
  let dst (x : BitVec 64) := { src with site := $site, l0 := x }
  refine strictWordSite (C := (sites P L g w).toInline) (d := src)
    (facts := facts P L g) (dst := dst) Shard5.code_load_43
    rfl trivial rfl rfl rfl rfl rfl rfl rfl ?_
    (by fresh_fact) (fun _ h => h) (fun _ _ h => h) (fun _ => Nat.one_pos) ?_
  · intro x bs
    simp only [sites, V5.SiteMachine.toInline, succ, src, afterA, hz, dst,
      Bool.false_eq_true, ↓reduceIte]
  · intro x
    refine certThen (q := 2627)
      (H := factsFrom (ctlLive 2627) (valueOf P L g { src with l0 := x }))
      ⟨6, ?_⟩ ?_
    · dsimp only [src]
      dq_segS
    · refine certPredicate (p := Regs.dequantExtraLengthAbsent)
        (c := eqz64 (pw8 (P.extraTopkLenBase.getD 0))) (c' := $flag)
        (mem_factsFrom_eq (show 132 ∈ ctlLive 2627 by decide +kernel) rfl) hz ?_
      refine ⟨$n, ?_⟩
      dsimp only [src, dst]
      dq_segS))

theorem stepAt_lenAS (d : D) (hs : d.site = .lenA) (he : d.el = 0) :
    (sites P L g w).toInline.StepAt d := by
  dq_state d
  simp only at hs he
  subst he hs
  let src : D := ⟨.lenA, 0, ac, l0, l1, cnt, sb, pb⟩
  cases hz : eqz64 (pw8 (P.extraTopkLenBase.getD 0))
  · dq_first_word .lenB with false steps 3
  · dq_first_word .wq with true steps 14

theorem stepAt_lenBS (d : D) (hs : d.site = .lenB) (he : d.el = 0) :
    (sites P L g w).toInline.StepAt d := by
  dq_state d
  simp only at hs he
  subst he hs
  let src : D := ⟨.lenB, 0, ac, l0, l1, cnt, sb, pb⟩
  let dst (x : BitVec 64) := { src with site := .wq, l1 := x }
  refine strictWordSite (C := (sites P L g w).toInline) (d := src)
    (facts := facts P L g) (dst := dst) Shard5.code_load_44
    rfl trivial rfl rfl rfl rfl rfl rfl rfl (fun _ _ => rfl)
    (by fresh_fact) (fun _ h => h) (fun _ _ h => h) (fun _ => Nat.one_pos) ?_
  intro x
  unfold dst
  cert_span using dq_segS

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Dequant.Control

end

section

-- domain: valid-rows
public section

/-! # The strict steps of warpgroup 2's data machine, by kind

`sk_<kind>`: the strict step (`V5.SiteMachine.StepFor`) of the data machine at a data site.
Each event reads or writes, the control successor is followed with its data, and the
local code from there reaches the successor's site with its facts, control facts included.
`EventSteps` supplies the certified event instruction and the exact continuation
from `Continuations`.

* `sk_scale_mid`, `sk_scale_last`: an element of a row's scale load (the vector load of four
  words); the middle elements keep the value read, the last follows only valid scale bytes;
* `sk_raw0`, `sk_raw`: raw load `s` of a row (`sk_rawG`: any); follows only a valid raw word;
* `sk_store`, `sk_store6`: store `s ≤ 5` (the next word's halfwords) and store 6 (the last
  word's halfwords and chunk). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Dequant.Data
open PTX PTX.Proof PTX.Kernels.FlashMlaSparseDecodeH64
open PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Numeric.Dequant

noncomputable section

variable {P : Params} {L : Launch} {g : Nat} {w : BitVec 64}

/-- An event that, when it reads, reads bytes that rebuild to a value. -/
@[expose]
def WfE (e : Event) : Prop := ∀ x bs, e.kind = .rd x bs → ∃ v, rebuild 3 bs = .ok v

theorem elems_pos (s : Site) : 0 < Control.elems s := by
  unfold Control.elems; split <;> decide

theorem sk_rawG {d : D} {r : Fin 4} {s : Fin 8} {a : MemAccess} {nx : Nat}
    (hs : d.c.site = .raw r s) (he0 : d.c.el = 0)
    (hc : kernel.code[(Site.raw r s).pc]? = some ⟨none, .mem a⟩) (hk : a.kind = .load)
    (hnc : a.nc = false) (he : a.ext = .same) (hr : a.regs = [rawReg r s])
    (hoff : ∀ q ∈ stateFacts P L g d, q.1 ≠ rawReg r s)
    (hpc : (Control.rawNext r s).pc = nx)
    (hR : ∀ x : {x // WordOk x}, ∃ n, Seg kernel Assumptions.all L g n ((Site.raw r s).pc + 1)
      ((rawReg r s, .bits 64 (BitVec.ofNat 64 x.1)) :: stateFacts P L g d) nx
      (stateFacts P L g ⟨{ d.c with site := Control.rawNext r s }, d.sc,
        Function.update d.ws s.val x.1, d.scOk, update_ok d.wsOk s.val x⟩)) (e : Event) :
    (sites P L g w).StepFor d e := by
  let C := sites P L g w
  have hsite : C.pc d = (Site.raw r s).pc := pc_eq (P := P) (L := L) (g := g) (w := w) hs
  have hstep : C.StepFor d e := by
    intro t u ins ht _ hc' hf
    obtain rfl : ins = ⟨none, .mem a⟩ :=
      Option.some.inj (hc'.symm.trans (hsite.symm ▸ hc))
    obtain ⟨loc, bs, rfl, rfl⟩ := readFiring hk hnc hf he
    cases hv : rebuild 3 bs with
    | error f =>
      exact .inl (.inl (by
        simp [C, sites, succ, Control.succ, hs, Control.dataRd, dataNext, loadVal,
          hv, Except.toOption, rawOf, wordOf]))
    | ok v =>
      have hlast : ¬ t.sub + 1 < a.regs.length := by
        rw [ht.2.1, hr, List.length_singleton]
        rw [he0]
        decide
      simp only [afterLoad, hv, hlast, ↓reduceIte]
      have hn : C.next d ⟨C.pc d, .rd loc bs⟩ = some ((rawOf v).map fun x =>
          ⟨{d.c with site := Control.rawNext r s}, d.sc, Function.update d.ws s.val x.1,
            d.scOk, update_ok d.wsOk s.val x⟩) := by
        simp [C, sites, succ, Control.succ, hs, Control.dataRd, dataNext, loadVal,
          hv, Except.toOption]
      cases hx : rawOf v with
      | none => exact .inl (.inl (by simpa only [hx, Option.map_none] using hn))
      | some x =>
        obtain ⟨_, rfl⟩ := rawOf_some hx
        let dn : D := ⟨{d.c with site := Control.rawNext r s}, d.sc,
          Function.update d.ws s.val x.1, d.scOk, update_ok d.wsOk s.val x⟩
        obtain ⟨_, hseg⟩ := hR x
        let after := {setRegs t a.regs (t.acc ++ [.bits 64 (BitVec.ofNat 64 x.1)]) with
          pc := t.pc + 1, sub := 0, acc := []}
        have ha : t.acc = [] := ht.2.2.1.trans (by simp [Control.D.acc, he0])
        have hat : At after ((Site.raw r s).pc + 1)
            ((rawReg r s, .bits 64 (BitVec.ofNat 64 x.1)) :: stateFacts P L g d) := by
          refine ⟨congrArg (· + 1) (ht.1.trans hsite), rfl, rfl, ?_, ?_⟩
          · simpa only [after, ha, hr, List.nil_append, setRegs, setReg] using ht.2.2.2.1
          · change Holds (setRegs t a.regs (t.acc ++ [_])).regs _
            rw [ha, hr, List.nil_append]
            exact ⟨by simp [setRegs, setReg], holds_setRegs_off ht.2.2.2.2 (by
              intro q hq hmem
              exact hoff q hq (List.mem_singleton.mp hmem))⟩
        obtain ⟨v', hv', hp', hsub, hacc, hnf, hOut⟩ := hseg after hat
        refine .inl (.inr ⟨dn, v', ?_, V5.Core.run_rtg hv', ⟨?_, ?_, ?_, hnf, hOut⟩, ?_⟩)
        · simpa only [hx, Option.map_some] using hn
        · change v'.pc = (Control.rawNext r s).pc
          exact hp'.trans hpc.symm
        · exact hsub.trans he0.symm
        · simp only [hacc, dn, Control.D.acc, he0, ite_true]
        · show d.c.el < Control.elems (Control.rawNext r s)
          rw [he0]
          exact elems_pos _
  exact fun {_ _} ins ht hi hc' hf => hstep ins ht hi hc' hf

theorem sk_raw0 {d : D} {r : Fin 4} {a : MemAccess} {nx : Nat} (hs : d.c.site = .raw r 0)
    (he0 : d.c.el = 0) (hc : kernel.code[(Site.raw r 0).pc]? = some ⟨none, .mem a⟩)
    (hk : a.kind = .load) (hnc : a.nc = false) (he : a.ext = .same)
    (hr : a.regs = [rawReg r 0]) (hno : rawReg r 0 ∉ Control.ctlLive (Site.raw r 0).pc)
    (hpc : (Site.raw r 1).pc = nx)
    (hR : ∀ x, x < 2 ^ 64 → ∃ n, Seg kernel Assumptions.all L g n ((Site.raw r 0).pc + 1)
      ((rawReg r 0, .bits 64 (BitVec.ofNat 64 x)) ::
        (Control.facts P L g d.c ++ scaleFacts (scBase r) d.sc)) nx
      (Control.facts P L g { d.c with site := .raw r 1 } ++
        (scaleFacts (scBase r) d.sc ++ halfFacts r 0 x))) (e : Event) :
    (sites P L g w).StepFor d e := by
  have hF : stateFacts P L g d = Control.facts P L g d.c ++ scaleFacts (scBase r) d.sc := by
    simp [dF, hs]
  apply sk_rawG hs he0 hc hk hnc he hr (by rw [hF]; exact hoff_raw0 hs hno) hpc
  intro x
  obtain ⟨x, -, hx⟩ := x
  simpa [stateFacts, dF, hs, Control.rawNext] using hR x hx

theorem sk_raw {d : D} {r : Fin 4} {s s1 : Fin 8} {a : MemAccess} {nx : Nat}
    (hs : d.c.site = .raw r s1) (he0 : d.c.el = 0) (h1 : s1.val = s.val + 1)
    (hn : Control.rawNext r s1 = .store r s)
    (hc : kernel.code[(Site.raw r s1).pc]? = some ⟨none, .mem a⟩) (hk : a.kind = .load)
    (hnc : a.nc = false) (he : a.ext = .same) (hr : a.regs = [rawReg r s1])
    (hno : rawReg r s1 ∉ Control.ctlLive (Site.raw r s1).pc) (hpc : (Site.store r s).pc = nx)
    (hR : ∀ x, x < 2 ^ 64 → ∃ n, Seg kernel Assumptions.all L g n ((Site.raw r s1).pc + 1)
      ((rawReg r s1, .bits 64 (BitVec.ofNat 64 x)) ::
        (Control.facts P L g d.c ++ (scaleFacts (scBase r) d.sc ++ halfFacts r s (d.ws s)))) nx
      (Control.facts P L g { d.c with site := .store r s } ++
        ((scaleFacts (scBase r) d.sc ++ [(rawReg r s1, .bits 64 (BitVec.ofNat 64 x))]) ++
          [(chunkReg r s, dequantChunk (d.ws s) (selByte L g d.sc s))]))) (e : Event) :
    (sites P L g w).StepFor d e := by
  have hF : stateFacts P L g d = Control.facts P L g d.c ++
      (scaleFacts (scBase r) d.sc ++ halfFacts r s (d.ws s)) := by
    simp [dF, hs, h1]
  apply sk_rawG hs he0 hc hk hnc he hr (by rw [hF]; exact hoff_raw hs s _ hno)
    (hn ▸ hpc)
  intro x
  have h7 : s.val < 7 := by omega
  have hz : s1.val ≠ 0 := by omega
  have hs1 : s1.val - 1 = s.val := by omega
  have hne : s.val ≠ s1.val := by omega
  obtain ⟨x, -, hx⟩ := x
  simpa [stateFacts, dF, hs, hn, h7, hz, hs1, chunkVal, Function.update_of_ne hne, ← h1]
    using hR x hx

private theorem storeExact {d : D} {r : Fin 4} {s : Fin 8} {a : MemAccess}
    (hs : d.c.site = .store r s) (he0 : d.c.el = 0)
    (hc : kernel.code[(Site.store r s).pc]? = some ⟨none, .mem a⟩)
    (hk : a.kind = .store) (hsr : a.srcs.length = 1)
    (hseg : ∃ n, Seg kernel Assumptions.all L g n ((Site.store r s).pc + 1)
      (stateFacts P L g d) (Control.storeNext r s).pc
      (stateFacts P L g {d with c := {d.c with site := Control.storeNext r s}}))
    (e : Event) : (sites P L g w).StepFor d e := by
  let C := (sites P L g w).toMode .inline
  have hsite : C.pc d = (Site.store r s).pc := pc_eq (P := P) (L := L) (g := g) (w := w) hs
  have hstep : C.StepFor d e := by
    apply DequantV5.storeStep (C := C) (a := a)
      (hsite.symm ▸ hc) hk hsr
    · intro t ht
      exact ht.2.1.trans he0
    · intro t loc bs ht _
      let dn := {d with c := {d.c with site := Control.storeNext r s}}
      let u := {t with pc := t.pc + 1, sub := 0}
      obtain ⟨n, hrun⟩ := hseg
      have hat : At u ((Site.store r s).pc + 1) (stateFacts P L g d) :=
        ⟨congrArg (· + 1) (ht.1.trans hsite), rfl,
          ht.2.2.1.trans (by simp [Control.D.acc, he0]), ht.2.2.2.1, ht.2.2.2.2⟩
      obtain ⟨v, hv, hpc, hsub, hacc, hnf, hregs⟩ := hrun u hat
      refine ⟨dn, v, ?_, V5.Core.run_rtg hv, ⟨hpc, ?_, ?_, hnf, hregs⟩, ?_⟩
      · simp [C, sites, dn, succ, Control.succ, hs, dataNext]
      · exact hsub.trans he0.symm
      · simp only [hacc, dn, Control.D.acc, he0, ite_true]
      · show d.c.el < Control.elems (Control.storeNext r s)
        rw [he0]
        exact elems_pos _
  exact fun {_ _} ins ht hi hc' hf => hstep ins ht hi hc' hf

theorem sk_store {d : D} {r : Fin 4} {s s2 : Fin 8} {a : MemAccess} {nx : Nat}
    (hs : d.c.site = .store r s) (he0 : d.c.el = 0)
    (h2 : s2.val = s.val + 2) (hn : Control.storeNext r s = .raw r s2)
    (hc : kernel.code[(Site.store r s).pc]? = some ⟨none, .mem a⟩) (hk : a.kind = .store)
    (hsr : a.srcs.length = 1) (hpc : (Site.raw r s2).pc = nx)
    (hR : ∃ n, Seg kernel Assumptions.all L g n ((Site.store r s).pc + 1)
      (Control.facts P L g d.c ++ ((scaleFacts (scBase r) d.sc ++
        [(rawReg r (s.val + 1), .bits 64 (BitVec.ofNat 64 (d.ws (s.val + 1))))]) ++
        [(chunkReg r s, chunkVal L g d s)])) nx
      (Control.facts P L g { d.c with site := .raw r s2 } ++
        (scaleFacts (scBase r) d.sc ++ halfFacts r (s.val + 1) (d.ws (s.val + 1)))))
    (e : Event) : (sites P L g w).StepFor d e := by
  have h7 : s.val < 7 := by omega
  have h0 : s2.val ≠ 0 := by omega
  have e1 : s2.val - 1 = s.val + 1 := by omega
  refine fun {_ _} ins ht hi hc' hf =>
    storeExact (P := P) (L := L) (g := g) (w := w) hs he0 hc hk hsr ?_ e ins ht hi hc' hf
  have hF : stateFacts P L g d = Control.facts P L g d.c ++ ((scaleFacts (scBase r) d.sc ++
      [(rawReg r (s.val + 1), .bits 64 (BitVec.ofNat 64 (d.ws (s.val + 1))))]) ++
      [(chunkReg r s, chunkVal L g d s)]) := by
    simp [dF, hs, h7]
  have hG : stateFacts P L g {d with c := {d.c with site := Control.storeNext r s}} =
      Control.facts P L g {d.c with site := .raw r s2} ++
        (scaleFacts (scBase r) d.sc ++ halfFacts r (s.val + 1) (d.ws (s.val + 1))) := by
    simp [dF, hn, h0, e1]
  rw [hF, hG, hn, hpc]
  exact hR

theorem sk_store6 {d : D} {r : Fin 4} {a : MemAccess} {nx : Nat} (hs : d.c.site = .store r 6)
    (he0 : d.c.el = 0) (hc : kernel.code[(Site.store r 6).pc]? = some ⟨none, .mem a⟩)
    (hk : a.kind = .store) (hsr : a.srcs.length = 1) (hpc : (Site.store r 7).pc = nx)
    (hR : ∃ n, Seg kernel Assumptions.all L g n ((Site.store r 6).pc + 1)
      (Control.facts P L g d.c ++ ((scaleFacts (scBase r) d.sc ++
        [(rawReg r 7, .bits 64 (BitVec.ofNat 64 (d.ws 7)))]) ++ [(chunkReg r 6, chunkVal L g d 6)]))
      nx (Control.facts P L g { d.c with site := .store r 7 } ++
        [(chunkReg r 7, dequantChunk (d.ws 7) (selByte L g d.sc 7))])) (e : Event) :
    (sites P L g w).StepFor d e := by
  have hn : Control.storeNext r 6 = .store r 7 := rfl
  refine fun {_ _} ins ht hi hc' hf =>
    storeExact (P := P) (L := L) (g := g) (w := w) hs he0 hc hk hsr ?_ e ins ht hi hc' hf
  have hF : stateFacts P L g d = Control.facts P L g d.c ++ ((scaleFacts (scBase r) d.sc ++
      [(rawReg r 7, .bits 64 (BitVec.ofNat 64 (d.ws 7)))]) ++
      [(chunkReg r 6, chunkVal L g d 6)]) := by
    simp [dF, hs]
  have hG : stateFacts P L g {d with c := {d.c with site := Control.storeNext r 6}} =
      Control.facts P L g {d.c with site := .store r 7} ++
        [(chunkReg r 7, dequantChunk (d.ws 7) (selByte L g d.sc 7))] := by
    simp [dF, hn, chunkVal]
  rw [hF, hG, hn, hpc]
  exact hR

theorem sk_scale_mid {d : D} {r : Fin 4} {a : MemAccess} (hs : d.c.site = .scale r)
    (hm : d.c.el + 1 < 4)
    (hc : kernel.code[(Site.scale r).pc]? = some ⟨none, .mem a⟩) (hk : a.kind = .load)
    (hnc : a.nc = false) (he : a.ext = .same) (hlen : a.regs.length = 4) {e : Event}
    (hwf : ∀ x bs, e = ⟨(Site.scale r).pc, .rd x bs⟩ → ∃ v, rebuild 3 bs = .ok v) :
    (sites P L g w).StepFor d e := by
  let C := sites P L g w
  have hsite : C.pc d = (Site.scale r).pc := pc_eq (P := P) (L := L) (g := g) (w := w) hs
  have hstep : C.StepFor d e := by
    intro t u ins ht _ hc' hf
    obtain rfl : ins = ⟨none, .mem a⟩ :=
      Option.some.inj (hc'.symm.trans (hsite.symm ▸ hc))
    obtain ⟨loc, bs, rfl, rfl⟩ := readFiring hk hnc hf he
    obtain ⟨v, hv⟩ := hwf loc bs (by rw [hsite])
    have hlt : t.sub + 1 < a.regs.length := by
      rw [ht.2.1, hlen]
      exact hm
    simp only [afterLoad, hv, hlt, ↓reduceIte]
    let dn : D := {d with c := Control.scaleNext r d.c v}
    refine .inl (.inr ⟨dn, _, ?_, .refl, ⟨?_, ?_, ?_, ht.2.2.2.1, ?_⟩, ?_⟩)
    · simp [C, sites, dn, succ, Control.succ, hs, dataNext, hm, hv, Except.toOption]
    · change t.pc = dn.c.site.pc
      rw [ht.1]
      simp [dn, Control.scaleNext, hm]
    · change t.sub + 1 = dn.c.el
      rw [ht.2.1]
      simp [dn, Control.scaleNext, hm]
    · change t.acc ++ [v] = dn.c.acc
      rw [ht.2.2.1]
      simp [dn, Control.scaleNext, hm, Control.D.acc]
    · show Holds t.regs (stateFacts P L g dn)
      have hEq : stateFacts P L g dn = stateFacts P L g d := by
        simp only [stateFacts, dn, dF, Control.scaleNext, hm, hs, ↓reduceIte, List.append_nil]
        unfold Control.facts
        rw [hs]
        rfl
      rw [hEq]
      exact ht.2.2.2.2
    · show dn.c.el < Control.elems dn.c.site
      simp [dn, Control.scaleNext, hm, hs, Control.elems]
  exact fun {_ _} ins ht hi hc' hf => hstep ins ht hi hc' hf

theorem scaleOf_pred (l : List Value) (b : Bool) : scaleOf (l ++ [.pred b]) = none := by
  unfold scaleOf
  split
  · rename_i v0 v1 v2 v3 h
    have h3 : v3 = .pred b := by
      have := congrArg List.getLast? h
      simpa using this.symm
    subst h3
    simp [wordOf]
  · rfl

theorem sk_scale_last {d : D} {r : Fin 4} {a : MemAccess} {nx : Nat} {rs : List Nat}
    (hs : d.c.site = .scale r) (hl : ¬ d.c.el + 1 < 4)
    (hc : kernel.code[(Site.scale r).pc]? = some ⟨none, .mem a⟩) (hk : a.kind = .load)
    (hnc : a.nc = false) (he : a.ext = .same) (hregs : a.regs = rs) (hnd : rs.Nodup)
    (hno : ∀ k ∈ rs, k ∉ Control.ctlLive (Site.scale r).pc) (hlen : rs.length = 4)
    (hpc : (Site.raw r 0).pc = nx)
    (hR : ∀ w0 w1 w2 w3 : Nat, w0 < 2 ^ 32 → w1 < 2 ^ 32 → w2 < 2 ^ 32 → w3 < 2 ^ 32 →
      ∃ n, Seg kernel Assumptions.all L g n ((Site.scale r).pc + 1)
        (rs.zip (words [w0, w1, w2, w3]) ++ Control.facts P L g d.c) nx
        (Control.facts P L g { d.c with site := .raw r 0, el := 0, ac := [] } ++
          scaleFacts (scBase r) (scWord w0 w1 w2 w3))) (e : Event) :
    (sites P L g w).StepFor d e := by
  let C := sites P L g w
  have hsite : C.pc d = (Site.scale r).pc := pc_eq (P := P) (L := L) (g := g) (w := w) hs
  have hF0 : dF L g d = [] := dF_quiet (by rw [hs]; trivial)
  have hF : stateFacts P L g d = Control.facts P L g d.c := by simp [hF0]
  have hstep : C.StepFor d e := by
    intro t u ins ht _ hc' hf
    obtain rfl : ins = ⟨none, .mem a⟩ :=
      Option.some.inj (hc'.symm.trans (hsite.symm ▸ hc))
    obtain ⟨loc, bs, rfl, rfl⟩ := readFiring hk hnc hf he
    cases hv : rebuild 3 bs with
    | error f =>
      apply Or.inl
      apply Or.inl
      simp [C, sites, succ, Control.succ, hs, dataNext, hl, loadVal, hv, Except.toOption,
        scaleOf_pred]
    | ok v =>
      have hlast : ¬ t.sub + 1 < a.regs.length := by
        rw [ht.2.1, hregs, hlen]
        exact hl
      simp only [afterLoad, hv, hlast, ↓reduceIte]
      have hnext : C.next d ⟨C.pc d, .rd loc bs⟩ = some
          ((scaleOf (d.c.acc ++ [v])).map fun sc =>
            ⟨Control.scaleNext r d.c v, sc.1, d.ws, sc.2, d.wsOk⟩) := by
        simp [C, sites, succ, Control.succ, hs, dataNext, hl, loadVal, hv, Except.toOption]
      cases hsc : scaleOf (d.c.acc ++ [v]) with
      | none =>
        exact .inl (.inl (by simpa only [hsc, Option.map_none] using hnext))
      | some sc =>
        let dn : D := ⟨Control.scaleNext r d.c v, sc.1, d.ws, sc.2, d.wsOk⟩
        obtain ⟨w0, w1, w2, w3, b0, b1, b2, b3, hw, hsw⟩ := scaleOf_some hsc
        obtain ⟨_, hseg⟩ := hR w0 w1 w2 w3 b0 b1 b2 b3
        let after := { setRegs t a.regs (t.acc ++ [v]) with
          pc := t.pc + 1, sub := 0, acc := [] }
        have hwords : t.acc ++ [v] = words [w0, w1, w2, w3] := by
          rw [ht.2.2.1]
          exact hw
        have hat : At after ((Site.scale r).pc + 1)
            (rs.zip (words [w0, w1, w2, w3]) ++ Control.facts P L g d.c) := by
          have hcur : Holds t.regs (Control.facts P L g d.c) := hF ▸ ht.2.2.2.2
          have hnd' : a.regs.Nodup := hregs ▸ hnd
          obtain ⟨-, -, -, hfs⟩ := setRegsPreservesControl t a.regs (t.acc ++ [v])
          refine ⟨congrArg (· + 1) (ht.1.trans hsite), rfl, rfl,
            hfs.trans ht.2.2.2.1, (holds_append _ _ _).mpr ⟨?_, ?_⟩⟩
          · rw [← hwords, ← hregs]
            exact holds_setRegs_zip t a.regs (t.acc ++ [v]) hnd'
          · exact holds_setRegs_off hcur (by
              intro q hq
              rw [hregs]
              exact fun hq' => hoff_scale hs hno q hq hq')
        obtain ⟨v', hv', hpc', hsub, hacc, hnf, hOut⟩ := hseg after hat
        refine .inl (.inr ⟨dn, v', ?_, V5.Core.run_rtg hv', ⟨?_, ?_, ?_, hnf, ?_⟩, ?_⟩)
        · simpa only [hsc, Option.map_some] using hnext
        · simpa [dn, Control.scaleNext, hl, hpc] using hpc'
        · simp [dn, Control.scaleNext, hl, hsub]
        · simp [dn, Control.scaleNext, hl, hacc, Control.D.acc]
        · show Holds v'.regs (stateFacts P L g dn)
          simpa [dn, dF, Control.scaleNext, hl, hsw] using hOut
        · show dn.c.el < Control.elems dn.c.site
          simp [dn, Control.scaleNext, hl, Control.elems]
  exact fun {_ _} ins ht hi hc' hf => hstep ins ht hi hc' hf

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Dequant.Data

end

end
