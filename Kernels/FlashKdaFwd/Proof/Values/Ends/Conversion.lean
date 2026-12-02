-- SPDX-License-Identifier: Apache-2.0
module

import Tactics.KernelRfl
import Mathlib.Tactic.IntervalCases
public import Kernels.FlashKdaFwd.Proof.Values.Ends.Defs
import Kernels.FlashKdaFwd.Proof.Ref.TileBoundaryValuesV5
public import Kernels.FlashKdaFwd.Proof.Protocol.UnionClass
import Kernels.FlashKdaFwd.Proof.Ref.InstructionLookup
import Kernels.FlashKdaFwd.Proof.Cert.Shard0
import Kernels.FlashKdaFwd.Proof.Cert.Shard1
import Kernels.FlashKdaFwd.Proof.Cert.Shard2
import Kernels.FlashKdaFwd.Proof.Cert.Shard3
import Kernels.FlashKdaFwd.Proof.Cert.Shard4
import Kernels.FlashKdaFwd.Proof.Cert.Shard5
import Kernels.FlashKdaFwd.Proof.Cert.Shard6
import Kernels.FlashKdaFwd.Proof.Cert.Shard7
public import Kernels.FlashKdaFwd.Proof.Ref.ComputeTailRuns
import Kernels.FlashKdaFwd.Proof.Ref.TransitionEquationsV5
public import Kernels.FlashKdaFwd.Proof.Values.TileAlgebra
public import Kernels.FlashKdaFwd.Proof.Ref.Swizzle

section

public section

/-!
# A. The conversion loop: `state_acc` receives the bfloat16 payloads of the initial state

Before the tile loop every thread of a block converts its share of the 128 × 128 FP32 initial
state: `ld.b32` of an element of the FP32 buffer through a swizzled generic pointer,
`cvt.rn.bf16.f32`, `st.shared.b16` into the bfloat16 copy `state_acc` (ten such triples in the
code, in two loops).

* `conv_alive`: at a conversion load the thread is followed across the load and the
  conversion. The four bytes it reads are those of the binary32 payload of an entry of the
  initial state (`EarlyRead`: the buffer holds what the sixteen tensor loads wrote), so the
  loaded value is that payload and the conversion (assumption `narrow`: a finite number keeps
  its real value) writes the bfloat16 payload of the same number. No data value makes the run
  after the load fault. The successor is at the store, whose source register holds the payload.
* `conv_store_ok`: at that store the source converts to the store's width, so the store is not
  undefined behaviour because of its value.
* `acc_content`: **a write of a byte of `state_acc` with three `bar.sync 0` before it writes
  `accInitByte`**, the byte of the bfloat16 payload of the initial state at that offset. This
  is the hypothesis `hcontent` of the protocol layer's `StateAccFacts.acc_read`, in its exact
  shape (`accInit := accInitByte P (c % N) (c / N)`: block `c` works on sequence `c % N` and
  head `c / N`).

Hypotheses: `Followed` (the thread layer: the machine is sound and follows every thread),
`ConvRef` (the Conversion phase: addresses), `EarlyRead` (protocol layer and startup phase: what
a read of the buffer returns, `Contract.lean: earlyRead`), and that the shared base is a
multiple of 32 (`Pre.sharedAlignment` and `Pre.sharedBase`).
-/

namespace PTX.Kernels.FlashKdaFwd.Proof.Values.Ends
open PTX PTX.Proof PTX.PCC PTX.Kernels.FlashKdaFwd.Frame
open PTX.Kernels.FlashKdaFwd.Proof.Thread
open PTX.Kernels.FlashKdaFwd.Protocol (bar0Before InStateAcc)

noncomputable section

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}

/-- **What a read of an element of the FP32 buffer returns before the tile loop**: the four
bytes of the binary32 payload of the element's entry of the initial state. -/
theorem early_elem (hrd : EarlyRead P L X) (hb : L.sharedBase % 32 = 0) {g k pc el : ℕ}
    {a : Acc} {bs : List (Option Byte)} (he : X.get (g, k) = some ⟨pc, .rd a bs⟩)
    (hbar : bar0Before X (g, k) ≤ 5) (hel : el < 16384) (hsz : a.size = 4)
    (hloc : a.loc = ⟨.shared, g / L.block, swzAddr (L.sharedBase + 32768 + 4 * el)⟩) :
    bs = f32Bytes (entry (initState P (g / L.block)) el) := by
  obtain ⟨h1, h2⟩ := swzAddr_sub (o := 4 * el) hb
  have h3 := swzAddr_mod (L.sharedBase + 32768 + 4 * el)
  generalize ho : swzAddr (L.sharedBase + 32768 + 4 * el) - (L.sharedBase + 32768) = o at h2
  have hsw : swzAddr (L.sharedBase + 32768 + 4 * el) = L.sharedBase + (32768 + o) := by omega
  have h := hrd g k pc a bs o he hbar (by rw [hloc, hsw]) (by omega)
  have hbyte : ∀ i < 4, initBuf P L (g / L.block) (o + i) =
      some ((Value.float .f32 (entry (initState P (g / L.block)) el)).byteAt i) := by
    intro i hi
    rw [← ho]
    exact bufByte_elem _ hb hel hi
  rw [h, hsz, range_map4, f32Bytes, range_map4, hbyte 0 (by omega), hbyte 1 (by omega),
    hbyte 2 (by omega), hbyte 3 (by omega)]

/-- **A conversion load is followed, and the store after it holds the narrowed entry.** At the
`j`-th load site, with an event, the machine follows the thread to the `j`-th store; the store's
source register holds the bfloat16 payload of the entry of an element `el` of the initial
state; and if the next event is a write, it is the two bytes of element `el` of `state_acc`. -/
theorem conv_alive (R : ConvRef L X) (hrd : EarlyRead P L X) (hb : L.sharedBase % 32 = 0)
    {g k : ℕ} {d : D} {e : Event} (j : Fin 10)
    (hσ : stateAt (code L) X g k = some (some d)) (hs : d.site = .load ⟨21 + j.val, by omega⟩)
    (he : X.get (g, k) = some e) :
    ∃ el < 16384, ∃ d', stateAt (code L) X g (k + 1) = some (some d') ∧
      d'.site = .store ⟨j.val, by omega⟩ ∧
      d'.x (convReg j.val) = .float .bf16 (entry (initState P (g / L.block)) el) ∧
      ∀ pc' a' bs', X.get (g, k + 1) = some ⟨pc', .wr a' bs'⟩ →
        a'.size = 2 ∧ a'.loc = ⟨.shared, g / L.block, L.sharedBase + 2 * el⟩ := by
  obtain ⟨el, hel, a, bs, rfl, hsz, hloc, hbar, hnext⟩ := R.load g k d e j hσ hs he
  have hbs := early_elem hrd hb he (by omega) hel hsz hloc
  obtain ⟨d', hn, hs', hx⟩ := Gen.conv_load (L := L) (g := g) j hs (pc := d.site.pc) (a := a)
    (hbs ▸ ldVal_f32 _)
  exact ⟨el, hel, d', (stateAt_step he hσ).trans hn, hs', hx, hnext⟩

/-- **A conversion store is not undefined behaviour because of its value**: at the state after
a conversion load, the source register of the store holds a 16-bit payload, which a 16-bit
store writes as it is. -/
theorem conv_store_ok {d' : D} {j : ℕ} {r : ℝ} (hx : d'.x (convReg j) = .float .bf16 r) :
    storeValue 16 (d'.x (convReg j)) = .ok (.float .bf16 r) := by
  rw [hx]
  exact storeValue_bf16 r

/-- **The content of the conversion stores** (`hcontent` of `StateAccFacts.acc_read`): a write
event that covers a byte `l` of `state_acc` of block `c` and has three `bar.sync 0` before it
writes at `l` the byte `accInitByte` of the bfloat16 payload of the initial state. -/
theorem acc_content (F : Followed L mem0 X) (R : ConvRef L X) (hrd : EarlyRead P L X)
    (hb : L.sharedBase % 32 = 0) {c h i pcw : ℕ} {aw : Acc} {bw : List Byte} {l : Loc}
    (hw : X.get (h, i) = some ⟨pcw, .wr aw bw⟩) (hc : aw.Covers l) (hl : InStateAcc L c l)
    (hbar : bar0Before X (h, i) = 3) :
    wbyte aw bw l = accInitByte P (c % P.sequences) (c / P.sequences) (l.addr - L.sharedBase) := by
  obtain ⟨k0, d, j, rfl, hσ, hs⟩ := R.store h i pcw aw bw hw hbar
  obtain ⟨e, he⟩ := get_of_lt hw (Nat.lt_succ_self k0)
  obtain ⟨el, hel, d', hσ', hs', hx, hnext⟩ := conv_alive R hrd hb j hσ hs he
  obtain ⟨hsz, hloc⟩ := hnext pcw aw bw hw
  obtain ⟨v', hv', rfl⟩ := Gen.conv_wr F j hw hσ' hs'
  have hv : v' = .float .bf16 (entry (initState P (h / L.block)) el) :=
    Except.ok.inj (hv'.symm.trans (conv_store_ok hx))
  subst hv
  obtain ⟨h1, h2, h3, h4⟩ := hc
  rw [hloc] at h1 h2 h3
  rw [hloc, hsz] at h4
  simp only at h1 h2 h3 h4
  have hcta : c = h / L.block := hl.2.1.symm.trans h2
  obtain ⟨i', hi', hi⟩ : ∃ i', i' < 2 ∧ l.addr = L.sharedBase + 2 * el + i' :=
    ⟨l.addr - (L.sharedBase + 2 * el), by omega, by omega⟩
  have e1 : l.addr - L.sharedBase = 2 * el + i' := by omega
  rw [e1, accInitByte_elem P _ _ hel hi', wbyte, hloc, toBytes_bf16]
  have e2 : l.addr - (L.sharedBase + 2 * el) = i' := by omega
  simp only [e2, hcta, initState]
  interval_cases i' <;> rfl

end

end PTX.Kernels.FlashKdaFwd.Proof.Values.Ends

end
end

section

public section

/-!
# B. The carry loads: the carry registers receive the initial state

After the conversion loop a compute thread loads its 128 entries of the FP32 initial state
into the carry registers, with 128 `ld.b32` through swizzled generic pointers (instructions
765 to 1400), each followed by the pointer arithmetic of the next address.

* `carry_read`: the `j`-th carry load returns the four bytes of the binary32 payload of the
  thread's `j`-th entry (`carryElem j tid`) of the initial state.
* `carry_load_ok`: so the loaded bytes rebuild into that payload: the load does not make the
  thread fault because of the data. (What remains for the thread to be followed across the
  site is the condition of the pointer run after the load, which is about addresses only: the
  reference layer's part.)
* `carries_at`: **the base case of the value induction of the tile loop.** A compute thread at
  the `j`-th carry load holds the initial state in its first `j` carries; at the proxy fence
  after the loads (`carrySite 128`, instruction 1401) it holds it in all 128
  (`carries_initial`: `CarriesHold (initState P c) tid d.x`). `Bridge.lean` restates
  `CarriesHold` as the invariant `(tableAt 0).Holds` of the tile loop.

The proof follows the thread from the first load (`CarryRef.first`), one site at a time, with
the generated successor `Gen.carry_step`: the slot of the carry receives the loaded value and
no other data slot changes.
-/

namespace PTX.Kernels.FlashKdaFwd.Proof.Values.Ends
open PTX PTX.Proof PTX.PCC PTX.Kernels.FlashKdaFwd.Frame
open PTX.Kernels.FlashKdaFwd.Proof.Thread
open PTX.Kernels.FlashKdaFwd.Protocol (bar0Before)

noncomputable section

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}

/-- The first `n` carries (in the order of their loads) hold the state `S`. -/
@[expose]
def CarriesTo (S : State) (tid n : ℕ) (val : ℕ → Value) : Prop :=
  ∀ j < n, val (carryReg j) = .float .f32 (entry S (carryElem j tid))

theorem carriesHold_iff {S : State} {tid : ℕ} {val : ℕ → Value} :
    CarriesHold S tid val ↔ CarriesTo S tid 128 val := Iff.rfl

/-- **What the `j`-th carry load returns**: the bytes of the binary32 payload of the thread's
`j`-th entry of the initial state. -/
theorem carry_read (R : CarryRef L X) (hrd : EarlyRead P L X) (hb : L.sharedBase % 32 = 0)
    {g k : ℕ} {d : D} {e : Event} (j : Fin 128) (hg : g % L.block < 128)
    (hσ : stateAt (code L) X g k = some (some d)) (hs : d.site = carrySite j.val)
    (he : X.get (g, k) = some e) :
    ∃ a, e = ⟨d.site.pc, .rd a
      (f32Bytes (entry (initState P (g / L.block)) (carryElem j.val (g % L.block))))⟩ := by
  obtain ⟨a, bs, rfl, hsz, hloc, hbar⟩ := R.load g k d e j hg hσ hs he
  have haddr := carry_addr (g % L.block) j.isLt
  have hloc' : a.loc = ⟨.shared, g / L.block,
      swzAddr (L.sharedBase + 32768 + 4 * carryElem j.val (g % L.block))⟩ := by
    rw [hloc]
    congr 2
    omega
  exact ⟨a, by rw [early_elem hrd hb he hbar (carryElem_lt j.isLt hg) hsz hloc']⟩

/-- **A carry load does not fault because of the data**: its bytes load as the payload. -/
theorem carry_load_ok (R : CarryRef L X) (hrd : EarlyRead P L X) (hb : L.sharedBase % 32 = 0)
    {g k : ℕ} {d : D} {e : Event} (j : Fin 128) (hg : g % L.block < 128)
    (hσ : stateAt (code L) X g k = some (some d)) (hs : d.site = carrySite j.val)
    (he : X.get (g, k) = some e) :
    ∃ a bs, e = ⟨d.site.pc, .rd a bs⟩ ∧ ldVal .same 32 bs =
      .ok (.float .f32 (entry (initState P (g / L.block)) (carryElem j.val (g % L.block)))) := by
  obtain ⟨a, rfl⟩ := carry_read R hrd hb j hg hσ hs he
  exact ⟨a, _, rfl, ldVal_f32 _⟩

/-- From the first carry load on: `n` positions later the thread is at the `n`-th site and its
first `n` carries hold the initial state. -/
theorem carry_prefix (F : Followed L mem0 X) (R : CarryRef L X) (hrd : EarlyRead P L X)
    (hb : L.sharedBase % 32 = 0) {g k0 : ℕ} {d0 : D} (hg : g % L.block < 128)
    (hσ0 : stateAt (code L) X g k0 = some (some d0)) (hs0 : d0.site = carrySite 0) :
    ∀ n ≤ 128, ∀ d, k0 + n ≤ (X.tr g).length → stateAt (code L) X g (k0 + n) = some (some d) →
      d.site = carrySite n ∧ CarriesTo (initState P (g / L.block)) (g % L.block) n d.x := by
  intro n
  induction n with
  | zero =>
    intro _ d _ hσ
    rw [Nat.add_zero, hσ0] at hσ
    cases hσ
    exact ⟨hs0, fun j hj => absurd hj (Nat.not_lt_zero j)⟩
  | succ n ih =>
    intro hn d' hlen hσ'
    obtain ⟨e, he⟩ := get_of_lt_length (X := X) (g := g) (k := k0 + n) (by omega)
    obtain ⟨d, hσ⟩ := state_before F (lt_threads F he) hσ' (Nat.le_succ (k0 + n))
    obtain ⟨hs, hc⟩ := ih (by omega) d (by omega) hσ
    obtain ⟨a, bs, v, hk, hv, hs', hx⟩ := Gen.carry_step (by omega) hs (next_some he hσ hσ')
    obtain ⟨a', bs', rfl, hok⟩ := carry_load_ok R hrd hb ⟨n, by omega⟩ hg hσ hs he
    cases hk
    rw [hv] at hok
    cases hok
    refine ⟨hs', fun j hj => ?_⟩
    obtain ⟨-, -, -, -, -, -, hlt⟩ := carryRow_ok (j := j) (by omega)
    rw [hx _ hlt]
    by_cases hjn : j = n
    · subst hjn
      simp
    · have hne : carryReg j ≠ carryReg n := fun h =>
        hjn (carryReg_inj j (by omega) n (by omega) h)
      simp only [hne, ↓reduceIte]
      exact hc j (by omega)

/-- **The carries at a carry load**: a compute thread at the `j`-th carry load (at the proxy
fence after the loads for `j = 128`) holds the initial state in its first `j` carries. -/
theorem carries_at (F : Followed L mem0 X) (R : CarryRef L X) (hrd : EarlyRead P L X)
    (hb : L.sharedBase % 32 = 0) {g k j : ℕ} {d : D} (hg : g % L.block < 128) (hj : j ≤ 128)
    (hk : k ≤ (X.tr g).length) (hσ : stateAt (code L) X g k = some (some d))
    (hs : d.site = carrySite j) :
    CarriesTo (initState P (g / L.block)) (g % L.block) j d.x := by
  obtain ⟨hjk, d0, hσ0, hs0⟩ := R.first g k d j hg hj hk hσ hs
  have e : k - j + j = k := by omega
  exact (carry_prefix F R hrd hb hg hσ0 hs0 j hj d (by omega) (by rw [e]; exact hσ)).2

/-- **The base case of the tile loop**: after its 128 carry loads (at the proxy fence at
instruction 1401) a compute thread holds, in each carry register, the binary32 payload of its
entry of the initial state of its block. -/
theorem carries_initial (F : Followed L mem0 X) (R : CarryRef L X) (hrd : EarlyRead P L X)
    (hb : L.sharedBase % 32 = 0) {g k : ℕ} {d : D} (hg : g % L.block < 128)
    (hk : k ≤ (X.tr g).length) (hσ : stateAt (code L) X g k = some (some d))
    (hs : d.site = .fenceProxy 1) :
    CarriesHold (initState P (g / L.block)) (g % L.block) d.x :=
  carries_at F R hrd hb hg le_rfl hk hσ hs

end

end PTX.Kernels.FlashKdaFwd.Proof.Values.Ends

end
end

section

public section

/-!
# C. The final stores: the FP32 buffer receives the state after the last token

After the tile loop a compute thread stores its 128 carry registers into the FP32 state buffer
with 128 generic `st.b32` through swizzled pointers (instructions 3132 to 3767); the store
leader then copies the buffer to the final-state array with sixteen tensor stores.

* `final_carries`: the stores do not change the carries: a compute thread at any of the 128
  final store sites holds the final state in its carry registers (`FinalCarries`, the result
  of the tile loop, is the hypothesis at the first of them; `FinalRef.first` and the generated
  successor `Gen.final_step` carry it along).
* `final_store_ok`: so the source of each store is a binary32 payload, which a 32-bit store
  writes as it is: the store is not undefined behaviour because of its value.
* `final_content`: **a write with seven `bar.sync 0` before it writes, at each byte it covers,
  the byte `finalBuf`** of the buffer that holds the final state behind the swizzle.
* `out_final`: **the field `final` of `Protocol.OutContent`** (`Proof/Protocol/ResultGlue.lean`),
  verbatim: the owning compute thread's last epilogue write of the shared byte that a slot of
  a final-state tensor store reads carries the byte of the binary32 payload of the final state
  that the slot writes. With `final_content`, what remains is which shared byte a slot reads:
  the hypothesis `FinalSlots`, proved in `Ref/Assembly/ValuesEnds.lean: finalSlots` from the
  Epilogue phase (the exact `readLoc` of its sixteen stores and the 32-byte swizzle of tensor
  map 9, `Ref/Swizzle.lean: swzAbs_base`).
-/

namespace PTX.Kernels.FlashKdaFwd.Proof.Values.Ends
open PTX PTX.Proof PTX.PCC PTX.Kernels.FlashKdaFwd.Frame
open PTX.Kernels.FlashKdaFwd.Proof.Thread
open PTX.Kernels.FlashKdaFwd.Protocol (bar0Before storeLeader computeThread blockOf FinalLast
  Owners thr_mod thr_div)

noncomputable section

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}

/-- From the first final store on: `n` positions later the thread is at the `n`-th final
store, with the data slots it had at the first. -/
theorem final_prefix (F : Followed L mem0 X) {g k0 : ℕ} {d0 : D}
    (hσ0 : stateAt (code L) X g k0 = some (some d0)) (hs0 : d0.site = finalSite 0) :
    ∀ n, ∀ hn : n < 128, ∀ d, k0 + n ≤ (X.tr g).length →
      stateAt (code L) X g (k0 + n) = some (some d) →
      d.site = finalSite ⟨n, hn⟩ ∧ ∀ r < 2246, d.x r = d0.x r := by
  intro n
  induction n with
  | zero =>
    intro _ d _ hσ
    rw [Nat.add_zero, hσ0] at hσ
    cases hσ
    exact ⟨hs0, fun _ _ => rfl⟩
  | succ n ih =>
    intro hn d' hlen hσ'
    obtain ⟨e, he⟩ := get_of_lt_length (X := X) (g := g) (k := k0 + n) (by omega)
    obtain ⟨d, hσ⟩ := state_before F (lt_threads F he) hσ' (Nat.le_succ (k0 + n))
    obtain ⟨hs, hc⟩ := ih (by omega) d (by omega) hσ
    obtain ⟨hs', hx⟩ := Gen.final_step (j := n) (by omega) hs (next_some he hσ hσ')
    exact ⟨hs', fun r hr => (hx r hr).trans (hc r hr)⟩

/-- **The carries at a final store**: a compute thread at any of the 128 final store sites
holds the state after the last token in its carry registers. -/
theorem final_carries (F : Followed L mem0 X) (R : FinalRef L X) (hfin : FinalCarries P L X)
    {g k : ℕ} {d : D} (j : Fin 128) (hg : g % L.block < 128) (hk : k ≤ (X.tr g).length)
    (hσ : stateAt (code L) X g k = some (some d)) (hs : d.site = finalSite j) :
    CarriesHold (finalState P (g / L.block)) (g % L.block) d.x := by
  obtain ⟨hjk, d0, hσ0, hs0⟩ := R.first g k d j hk hσ hs
  have e : k - j.val + j.val = k := by omega
  have h := (final_prefix F hσ0 hs0 j.val j.isLt d (by omega) (by rw [e]; exact hσ)).2
  intro i hi
  obtain ⟨-, -, -, -, -, -, hlt⟩ := carryRow_ok (j := i) hi
  rw [h _ hlt]
  exact hfin g (k - j.val) d0 hg hσ0 hs0 i hi

/-- **A final store is not undefined behaviour because of its value**: its source register
holds a binary32 payload, which a 32-bit store writes as it is. -/
theorem final_store_ok (F : Followed L mem0 X) (R : FinalRef L X) (hfin : FinalCarries P L X)
    {g k : ℕ} {d : D} (j : Fin 128) (hg : g % L.block < 128) (hk : k ≤ (X.tr g).length)
    (hσ : stateAt (code L) X g k = some (some d)) (hs : d.site = finalSite j) :
    storeValue 32 (d.x (carryReg j.val)) = .ok (.float .f32
      (entry (finalState P (g / L.block)) (carryElem j.val (g % L.block)))) := by
  rw [final_carries F R hfin j hg hk hσ hs j.val j.isLt]
  exact storeValue_f32 _

/-- **The content of the final stores**: a write event with seven `bar.sync 0` before it
writes, at each byte `l` it covers, the byte of the FP32 buffer that holds the final state of
the thread's block. -/
theorem final_content (F : Followed L mem0 X) (R : FinalRef L X) (hfin : FinalCarries P L X)
    (hb : L.sharedBase % 32 = 0) {g k pc : ℕ} {aw : Acc} {bw : List Byte} {l : Loc}
    (hw : X.get (g, k) = some ⟨pc, .wr aw bw⟩) (hc : aw.Covers l)
    (hbar : bar0Before X (g, k) = 7) :
    wbyte aw bw l = finalBuf P L (g / L.block) (l.addr - (L.sharedBase + 32768)) := by
  obtain ⟨hg, d, j, hσ, hs⟩ := R.site g k pc aw bw hw hbar
  obtain ⟨hsz, hloc⟩ := R.store g k d pc aw bw j hg hσ hs hw
  have hk : k ≤ (X.tr g).length := Nat.le_of_lt (List.getElem?_eq_some_iff.mp hw).1
  obtain ⟨v', hv', rfl⟩ := Gen.final_wr F j.isLt hw hσ hs
  rw [final_store_ok F R hfin j hg hk hσ hs] at hv'
  cases hv'
  have hel := carryElem_lt j.isLt hg
  have haddr := carry_addr (g % L.block) j.isLt
  have hloc' : aw.loc = ⟨.shared, g / L.block,
      swzAddr (L.sharedBase + 32768 + 4 * carryElem j.val (g % L.block))⟩ := by
    rw [hloc]
    congr 2
    omega
  obtain ⟨h1, h2, h3, h4⟩ := hc
  rw [hloc'] at h3
  rw [hloc', hsz] at h4
  simp only at h3 h4
  have hge := (swzAddr_sub (o := 4 * carryElem j.val (g % L.block)) hb).1
  obtain ⟨i', hi', hi⟩ : ∃ i', i' < 4 ∧ l.addr =
      swzAddr (L.sharedBase + 32768 + 4 * carryElem j.val (g % L.block)) + i' :=
    ⟨l.addr - swzAddr (L.sharedBase + 32768 + 4 * carryElem j.val (g % L.block)), by omega,
      by omega⟩
  have e1 : l.addr - (L.sharedBase + 32768) =
      swzAddr (L.sharedBase + 32768 + 4 * carryElem j.val (g % L.block)) -
        (L.sharedBase + 32768) + i' := by omega
  have e2 : l.addr - aw.loc.addr = i' := by
    rw [hloc']
    simp only
    omega
  rw [finalBuf, e1, bufByte_elem _ hb hel hi', wbyte, e2, toBytes_f32]
  interval_cases i' <;> rfl

/-- **From the Epilogue phase: the shared byte that a slot of a final-state store reads.** A
tensor store of the store leader of the block of sequence `s` and head `h` whose slot
`(x, y, z)` writes byte `b` of the final-state entry of value channel `v` and key feature `k`
reads, at that slot, byte `b` of the element `elemOf v k` of the FP32 buffer, behind the
swizzle. -/
@[expose]
def FinalSlots (P : Params) (L : Launch) (X : Execution) : Prop :=
  ∀ {s h b i pc al x y z : ℕ} {sp : TensorStore.Spec} {l : Loc} {v k : Fin 128},
    s < P.sequences → h < P.heads → b < 4 →
    X.get (storeLeader L (blockOf P s h), i) = some ⟨pc, .tensorStore al sp⟩ →
    TensorStore.writeLoc sp x y z = some ((P.stateLoc s h v k).at b) →
    TensorStore.readLoc sp x y z = some l →
    l = ⟨.shared, blockOf P s h,
      swzAddr (L.sharedBase + 32768 + 4 * elemOf v.val k.val) + b⟩

/-- **The field `final` of `Protocol.OutContent`**: the owning compute thread's last write in
the epilogue of the shared byte that a final-state store copies to byte `b` of entry `(v, k)`
carries the byte of the binary32 payload of the state after the last token. -/
theorem out_final (F : Followed L mem0 X) (R : FinalRef L X) (hfin : FinalCarries P L X)
    (hslots : FinalSlots P L X) (hblock : L.block = 192) (hb : L.sharedBase % 32 = 0)
    {O : Owners} {s h b i pc al x y z : ℕ} {sp : TensorStore.Spec} {l : Loc} {v k : Fin 128}
    (hs : s < P.sequences) (hh : h < P.heads) (hb4 : b < 4)
    (hst : X.get (storeLeader L (blockOf P s h), i) = some ⟨pc, .tensorStore al sp⟩)
    (hwl : TensorStore.writeLoc sp x y z = some ((P.stateLoc s h v k).at b))
    (hrl : TensorStore.readLoc sp x y z = some l) (ga : Fin 128) (iw : ℕ) (aw : Acc)
    (bw : List Byte) (_hown : O.final l = ga.val)
    (hlast : FinalLast L X (blockOf P s h) ga l iw aw bw) :
    wbyte aw bw l = some ((Value.float .f32 (P.state s h v (P.length s) k)).byteAt b) := by
  obtain ⟨pcw, hw⟩ := hlast.get
  have hdiv : computeThread L (blockOf P s h) ga / L.block = blockOf P s h :=
    thr_div hblock (by have := ga.isLt; omega)
  have hwb := final_content F R hfin hb hw hlast.covers hlast.count
  rw [hdiv, hslots hs hh hb4 hst hwl hrl] at hwb
  have hl := hslots hs hh hb4 hst hwl hrl
  rw [hl, hwb]
  have hel := elemOf_lt v.isLt k.isLt
  have hge := (swzAddr_sub (o := 4 * elemOf v.val k.val) hb).1
  have e1 : swzAddr (L.sharedBase + 32768 + 4 * elemOf v.val k.val) + b -
      (L.sharedBase + 32768) =
      swzAddr (L.sharedBase + 32768 + 4 * elemOf v.val k.val) - (L.sharedBase + 32768) + b := by
    omega
  simp only [finalBuf]
  rw [e1, bufByte_elem _ hb hel hb4, entry_elemOf]
  have e2 : blockOf P s h % P.sequences = s := by
    unfold blockOf
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hs]
  have e3 : blockOf P s h / P.sequences = h := by
    unfold blockOf
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hs, Nat.zero_add]
  simp only [finalState, e2, e3]

end

end PTX.Kernels.FlashKdaFwd.Proof.Values.Ends

end
end

section

public section

/-!
# D. The store path of a partial last tile: the outputs pass through the leader's registers

A full tile of outputs goes from the output stage to global memory by tensor stores; nothing
passes through registers. For a partial last tile the store leader copies each live row itself:
sixteen times per row, a vector load `ld.shared.v4.b32` of 16 bytes of the output stage (four
read events of four bytes each, the sites `load 177`, `loadEl1`, `loadEl2`, `loadEl3`), four
`mov.b32 {lo, hi}, r` that unpack the four registers into eight 16-bit registers (the run
`r3021`), and eight `st.global.b16` (the sites `store 10` to `store 17`).

* **The machine along one chunk.** `chunk_step0` to `chunk_step3`: a followed successor of a
  read site was reached by a read whose bytes rebuild into a value, which the next site
  carries; after the fourth, the run has unpacked the four values. `chunk_next0` to
  `chunk_next3` are the converse (the thread is alive): when the bytes of each read are those
  of two bfloat16 payloads, they rebuild into a pair, the four unpacks succeed (`pair_cond`),
  and the machine continues to `store 10` with the eight payloads in the eight source registers
  (`pair_unpacked`). `elem_step`: the stores change no register. `elem_wr`: a write event at
  the `i`-th store writes the bytes of the stored form of its source register.
* `chunk_state`: the state at an element store, from the vector load of its chunk: the
  store's source register holds the bfloat16 payload of the output it stores.
* `out_elem`: **the field `elem` of `Protocol.OutContent`** (`Proof/Protocol/ResultGlue.lean`),
  verbatim: a write event of the store leader that covers an output byte of token `t` and
  channel `v` writes there the byte of the bfloat16 payload of `P.output s h t v`, given that
  the leader's earlier reads of live rows of the output stage returned the specified content
  `Protocol.outStage` of their tile. Hypotheses: `Followed`, `StoreRef` (the Store phase),
  `L.block = 192`.
* `elem_store_ok`: the source of an element store is a 16-bit payload, so the store is not
  undefined behaviour because of its value.
-/

namespace PTX.Kernels.FlashKdaFwd.Proof.Values.Ends
open PTX PTX.Proof PTX.PCC PTX.Kernels.FlashKdaFwd.Frame PTX.WarpMatrix
open PTX.Kernels.FlashKdaFwd.Proof.Thread
open PTX.Kernels.FlashKdaFwd.Protocol (storeLeader blockOf stageOf outByte outStage Bar
  storeLeader_div)
open PTX.Kernels.FlashKdaFwd.Recurrence (firstToken)

noncomputable section

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution} {g : ℕ}

/-! ## The machine along one chunk -/

/-- The slots after the vector load, when its four elements are pairs of bfloat16 payloads
`(lo m, hi m)`. -/
@[expose]
def pairSlots (x : ℕ → Value) (lo hi : ℕ → ℝ) : ℕ → Value :=
  valueEx x ([1126, 1127, 1128, 1129].zip [bf16Pair (lo 0) (hi 0), bf16Pair (lo 1) (hi 1),
    bf16Pair (lo 2) (hi 2), bf16Pair (lo 3) (hi 3)])

/-- **The four unpacks succeed on pairs**: the condition of the run after the vector load. -/
theorem pair_cond (s : Site) (w : ℕ → BitVec 64) (p : ℕ → Bool) (x : ℕ → Value)
    (lo hi : ℕ → ℝ) : Run.r3021_cond (valueOf ⟨s, w, p, pairSlots x lo hi⟩) :=
  ⟨⟨⟨⟨_, Rules.unpackE32_pair (a := .float .bf16 (lo 3)) (b := .float .bf16 (hi 3)) rfl rfl⟩,
    ⟨_, Rules.unpackE32_pair (a := .float .bf16 (lo 2)) (b := .float .bf16 (hi 2)) rfl rfl⟩⟩,
    ⟨_, Rules.unpackE32_pair (a := .float .bf16 (lo 1)) (b := .float .bf16 (hi 1)) rfl rfl⟩⟩,
    ⟨_, Rules.unpackE32_pair (a := .float .bf16 (lo 0)) (b := .float .bf16 (hi 0)) rfl rfl⟩⟩

/-- **The unpacked registers**: the source register of the `i`-th element store holds half
`i % 2` of element `i / 2` of the vector load. -/
theorem pair_unpacked (s : Site) (w : ℕ → BitVec 64) (p : ℕ → Bool) (x : ℕ → Value)
    (lo hi : ℕ → ℝ) (i : ℕ) (hi' : i < 8) :
    valueEx (pairSlots x lo hi) (Run.r3021_facts4 (valueOf ⟨s, w, p, pairSlots x lo hi⟩))
        (elemReg i) =
      .float .bf16 (if i % 2 = 0 then lo (i / 2) else hi (i / 2)) := by
  interval_cases i <;> rfl

/-- The thread is alive after the first read of the vector load when its bytes rebuild. -/
theorem chunk_next0 {w : ℕ → BitVec 64} {p : ℕ → Bool} {x : ℕ → Value} {pc : ℕ} {a : Acc}
    {bs : List (Option Byte)} {v : Value} (hv : rebuild 3 bs = .ok v) :
    Thread.next L g ⟨.load 177, w, p, x⟩ ⟨pc, .rd a bs⟩ =
      some (some ⟨.loadEl1 0 v, w, p, x⟩) := by
  rw [next_load_177]
  simp only [hv]

theorem chunk_next1 {w : ℕ → BitVec 64} {p : ℕ → Bool} {x : ℕ → Value} {pc : ℕ} {a : Acc}
    {bs : List (Option Byte)} {v0 v : Value} (hv : rebuild 3 bs = .ok v) :
    Thread.next L g ⟨.loadEl1 0 v0, w, p, x⟩ ⟨pc, .rd a bs⟩ =
      some (some ⟨.loadEl2 0 v0 v, w, p, x⟩) := by
  rw [next_loadEl1_0]
  simp only [hv]

theorem chunk_next2 {w : ℕ → BitVec 64} {p : ℕ → Bool} {x : ℕ → Value} {pc : ℕ} {a : Acc}
    {bs : List (Option Byte)} {v0 v1 v : Value} (hv : rebuild 3 bs = .ok v) :
    Thread.next L g ⟨.loadEl2 0 v0 v1, w, p, x⟩ ⟨pc, .rd a bs⟩ =
      some (some ⟨.loadEl3 0 v0 v1 v, w, p, x⟩) := by
  rw [next_loadEl2_0]
  simp only [hv]

/-- **The thread is alive after the vector load of four pairs**: the fourth read rebuilds, the
four unpacks succeed, and the machine is at the first element store with the eight payloads in
the source registers of the eight stores. -/
theorem chunk_next3 {w : ℕ → BitVec 64} {p : ℕ → Bool} {x : ℕ → Value} {pc : ℕ} {a : Acc}
    {bs : List (Option Byte)} (lo hi : ℕ → ℝ)
    (hv : rebuild 3 bs = .ok (bf16Pair (lo 3) (hi 3))) :
    ∃ d', Thread.next L g ⟨.loadEl3 0 (bf16Pair (lo 0) (hi 0)) (bf16Pair (lo 1) (hi 1))
        (bf16Pair (lo 2) (hi 2)), w, p, x⟩ ⟨pc, .rd a bs⟩ = some (some d') ∧
      d'.site = .store 10 ∧ ∀ i < 8, d'.x (elemReg i) =
        .float .bf16 (if i % 2 = 0 then lo (i / 2) else hi (i / 2)) := by
  refine ⟨after_loadEl3_0 L g ⟨.loadEl3 0 (bf16Pair (lo 0) (hi 0)) (bf16Pair (lo 1) (hi 1))
      (bf16Pair (lo 2) (hi 2)), w, p, x⟩ (bf16Pair (lo 0) (hi 0)) (bf16Pair (lo 1) (hi 1))
      (bf16Pair (lo 2) (hi 2)) (bf16Pair (lo 3) (hi 3)), ?_, rfl,
    fun i hi' => pair_unpacked _ w p x lo hi i hi'⟩
  rw [next_loadEl3_0]
  simp only [hv]
  exact across_pos (pair_cond _ w p x lo hi)

/-- A followed successor of the first read site: the event was a read whose bytes rebuild. -/
theorem chunk_step0 {d d' : D} {e : Event} (hs : d.site = .load 177)
    (hn : Thread.next L g d e = some (some d')) :
    ∃ a bs v, e.kind = .rd a bs ∧ rebuild 3 bs = .ok v ∧ d' = ⟨.loadEl1 0 v, d.w, d.p, d.x⟩ := by
  obtain ⟨s, w, p, x⟩ := d
  cases hs
  rw [next_load_177] at hn
  split at hn
  · rename_i a bs hk
    split at hn
    · rename_i v hv
      cases hn
      exact ⟨a, bs, v, hk, hv, rfl⟩
    · cases hn
  · cases hn

theorem chunk_step1 {d d' : D} {e : Event} {v0 : Value} (hs : d.site = .loadEl1 0 v0)
    (hn : Thread.next L g d e = some (some d')) :
    ∃ a bs v, e.kind = .rd a bs ∧ rebuild 3 bs = .ok v ∧
      d' = ⟨.loadEl2 0 v0 v, d.w, d.p, d.x⟩ := by
  obtain ⟨s, w, p, x⟩ := d
  cases hs
  rw [next_loadEl1_0] at hn
  split at hn
  · rename_i a bs hk
    split at hn
    · rename_i v hv
      cases hn
      exact ⟨a, bs, v, hk, hv, rfl⟩
    · cases hn
  · cases hn

theorem chunk_step2 {d d' : D} {e : Event} {v0 v1 : Value} (hs : d.site = .loadEl2 0 v0 v1)
    (hn : Thread.next L g d e = some (some d')) :
    ∃ a bs v, e.kind = .rd a bs ∧ rebuild 3 bs = .ok v ∧
      d' = ⟨.loadEl3 0 v0 v1 v, d.w, d.p, d.x⟩ := by
  obtain ⟨s, w, p, x⟩ := d
  cases hs
  rw [next_loadEl2_0] at hn
  split at hn
  · rename_i a bs hk
    split at hn
    · rename_i v hv
      cases hn
      exact ⟨a, bs, v, hk, hv, rfl⟩
    · cases hn
  · cases hn

/-- A followed successor of the fourth read site is at the first element store, after the run
of the four unpacks on the four values read. -/
theorem chunk_step3 {d d' : D} {e : Event} {v0 v1 v2 : Value}
    (hs : d.site = .loadEl3 0 v0 v1 v2) (hn : Thread.next L g d e = some (some d')) :
    ∃ a bs v, e.kind = .rd a bs ∧ rebuild 3 bs = .ok v ∧ d'.site = .store 10 ∧
      d'.x = valueEx (valueEx d.x ([1126, 1127, 1128, 1129].zip [v0, v1, v2, v]))
        (Run.r3021_facts4 (valueOf ⟨d.site, d.w, d.p,
          valueEx d.x ([1126, 1127, 1128, 1129].zip [v0, v1, v2, v])⟩)) := by
  obtain ⟨s, w, p, x⟩ := d
  cases hs
  rw [next_loadEl3_0] at hn
  split at hn
  · rename_i a bs hk
    split at hn
    · rename_i v hv
      obtain ⟨-, rfl⟩ := across_eq_some hn
      exact ⟨a, bs, v, hk, hv, rfl, rfl⟩
    · cases hn
  · cases hn

private theorem elem_step_at {j j' : Fin 146} {d d' : D} {e : Event} (hs : d.site = .store j)
    (hnext : ∀ w p x, Thread.next L g ⟨.store j, w, p, x⟩ e = some (some ⟨.store j', w, p, x⟩))
    (hn : Thread.next L g d e = some (some d')) : d'.site = .store j' ∧ d'.x = d.x := by
  obtain ⟨s, w, p, x⟩ := d
  cases hs
  rw [hnext] at hn
  cases hn
  exact ⟨rfl, rfl⟩

/-- **An element store changes no register**: a followed successor of the `n`-th of the first
seven is at the next one, with the same slots. -/
theorem elem_step {n : ℕ} (hn : n < 7) {d d' : D} {e : Event}
    (hs : d.site = .store ⟨10 + n, by omega⟩) (hnx : Thread.next L g d e = some (some d')) :
    d'.site = .store ⟨11 + n, by omega⟩ ∧ d'.x = d.x := by
  interval_cases n
  · have hs' : d.site = .store 10 := hs
    exact elem_step_at (j := 10) (j' := 11) hs' (fun w p x => next_store_10 w p x e) hnx
  · have hs' : d.site = .store 11 := hs
    exact elem_step_at (j := 11) (j' := 12) hs' (fun w p x => next_store_11 w p x e) hnx
  · have hs' : d.site = .store 12 := hs
    exact elem_step_at (j := 12) (j' := 13) hs' (fun w p x => next_store_12 w p x e) hnx
  · have hs' : d.site = .store 13 := hs
    exact elem_step_at (j := 13) (j' := 14) hs' (fun w p x => next_store_13 w p x e) hnx
  · have hs' : d.site = .store 14 := hs
    exact elem_step_at (j := 14) (j' := 15) hs' (fun w p x => next_store_14 w p x e) hnx
  · have hs' : d.site = .store 15 := hs
    exact elem_step_at (j := 15) (j' := 16) hs' (fun w p x => next_store_15 w p x e) hnx
  · have hs' : d.site = .store 16 := hs
    exact elem_step_at (j := 16) (j' := 17) hs' (fun w p x => next_store_16 w p x e) hnx

/-- **The bytes of an element store**: those of the stored form of its source register. -/
theorem elem_wr (F : Followed L mem0 X) {n : ℕ} (hn : n < 8) {k pc : ℕ} {a : Acc}
    {bs : List Byte} {d : D} (he : X.get (g, k) = some ⟨pc, .wr a bs⟩)
    (hσ : stateAt (code L) X g k = some (some d)) (hs : d.site = .store ⟨10 + n, by omega⟩) :
    ∃ v', storeValue 16 (d.x (elemReg n)) = .ok v' ∧ bs = v'.toBytes := by
  interval_cases n
  · exact store_bytes_direct F he hσ (by rw [hs]; exact (cert_code% 3025)) rfl
      (fun _ => memTmpl_direct_weakStore rfl rfl rfl rfl rfl) (by rw [hs]; rfl)
      (by rw [hs]; kernel_rfl) rfl
  · exact store_bytes_direct F he hσ (by rw [hs]; exact (cert_code% 3026)) rfl
      (fun _ => memTmpl_direct_weakStore rfl rfl rfl rfl rfl) (by rw [hs]; rfl)
      (by rw [hs]; kernel_rfl) rfl
  · exact store_bytes_direct F he hσ (by rw [hs]; exact (cert_code% 3027)) rfl
      (fun _ => memTmpl_direct_weakStore rfl rfl rfl rfl rfl) (by rw [hs]; rfl)
      (by rw [hs]; kernel_rfl) rfl
  · exact store_bytes_direct F he hσ (by rw [hs]; exact (cert_code% 3028)) rfl
      (fun _ => memTmpl_direct_weakStore rfl rfl rfl rfl rfl) (by rw [hs]; rfl)
      (by rw [hs]; kernel_rfl) rfl
  · exact store_bytes_direct F he hσ (by rw [hs]; exact (cert_code% 3029)) rfl
      (fun _ => memTmpl_direct_weakStore rfl rfl rfl rfl rfl) (by rw [hs]; rfl)
      (by rw [hs]; kernel_rfl) rfl
  · exact store_bytes_direct F he hσ (by rw [hs]; exact (cert_code% 3030)) rfl
      (fun _ => memTmpl_direct_weakStore rfl rfl rfl rfl rfl) (by rw [hs]; rfl)
      (by rw [hs]; kernel_rfl) rfl
  · exact store_bytes_direct F he hσ (by rw [hs]; exact (cert_code% 3031)) rfl
      (fun _ => memTmpl_direct_weakStore rfl rfl rfl rfl rfl) (by rw [hs]; rfl)
      (by rw [hs]; kernel_rfl) rfl
  · exact store_bytes_direct F he hσ (by rw [hs]; exact (cert_code% 3032)) rfl
      (fun _ => memTmpl_direct_weakStore rfl rfl rfl rfl rfl) (by rw [hs]; rfl)
      (by rw [hs]; kernel_rfl) rfl

/-- From the first element store on: `n` positions later the thread is at the `n`-th element
store, with the slots it had at the first. -/
theorem elem_prefix (F : Followed L mem0 X) {k4 : ℕ} {d4 : D}
    (hσ4 : stateAt (code L) X g k4 = some (some d4)) (hs4 : d4.site = .store 10) :
    ∀ n, ∀ hn : n < 8, ∀ d, k4 + n ≤ (X.tr g).length →
      stateAt (code L) X g (k4 + n) = some (some d) →
      d.site = .store ⟨10 + n, by omega⟩ ∧ d.x = d4.x := by
  intro n
  induction n with
  | zero =>
    intro _ d _ hσ
    rw [Nat.add_zero, hσ4] at hσ
    cases hσ
    exact ⟨hs4, rfl⟩
  | succ n ih =>
    intro hn d' hlen hσ'
    obtain ⟨e, he⟩ := get_of_lt_length (X := X) (g := g) (k := k4 + n) (by omega)
    obtain ⟨d, hσ⟩ := state_before F (lt_threads F he) hσ' (Nat.le_succ (k4 + n))
    obtain ⟨hs, hc⟩ := ih (by omega) d (by omega) hσ
    obtain ⟨hs', hx⟩ := elem_step (n := n) (by omega) hs (next_some he hσ hσ')
    refine ⟨?_, hx.trans hc⟩
    rw [hs']
    congr 2
    omega

/-- **An element store is not undefined behaviour because of its value**: a 16-bit payload is
stored as it is. -/
theorem elem_store_ok {d : D} {r : ℕ} {x : ℝ} (hx : d.x r = .float .bf16 x) :
    storeValue 16 (d.x r) = .ok (.float .bf16 x) := by
  rw [hx]
  exact storeValue_bf16 x

/-! ## The content of the output stage, by chunk -/

/-- A byte of the specified content of the output stage, by its token, channel and byte. -/
theorem outStage_eq {s h b off tok β : ℕ} {ch : Fin 128} (h1 : 16 * b + off % 256 / 16 = tok)
    (h2 : (8 * (off / 256) + off % 16 / 2) % 128 = ch.val) (h3 : off % 2 = β) :
    outStage P s h b off = some ((Value.float .bf16 (P.output s h tok ch)).byteAt β) := by
  subst h1 h3
  unfold outStage
  congr 4
  exact Fin.ext h2

/-- Output `e` of chunk `c` of a token: the output of value channel `8 c + e`. -/
@[expose]
def chunkOut (P : Params) (s h tok c e : ℕ) : ℝ :=
  P.output s h tok ⟨(8 * c + e) % 128, Nat.mod_lt _ (by decide)⟩

/-- **The four bytes of element `m` of a chunk** of the specified content of the output stage:
the bytes of the bfloat16 payloads of the outputs `2 m` and `2 m + 1` of the chunk. -/
theorem outStage_chunk (P : Params) (s h t : ℕ) {row c m : ℕ} (hrow : row < 16) (hm : m < 4) :
    ((List.range 4).map fun n => outStage P s h t (16 * row + 256 * c + 4 * m + n)) =
      [some ((Value.float .bf16 (chunkOut P s h (16 * t + row) c (2 * m))).byteAt 0),
        some ((Value.float .bf16 (chunkOut P s h (16 * t + row) c (2 * m))).byteAt 1),
        some ((Value.float .bf16 (chunkOut P s h (16 * t + row) c (2 * m + 1))).byteAt 0),
        some ((Value.float .bf16 (chunkOut P s h (16 * t + row) c (2 * m + 1))).byteAt 1)] := by
  rw [range_map4]
  unfold chunkOut
  rw [outStage_eq (tok := 16 * t + row) (β := 0)
      (ch := ⟨(8 * c + 2 * m) % 128, Nat.mod_lt _ (by decide)⟩) (by omega) (by simp only; omega)
      (by omega),
    outStage_eq (tok := 16 * t + row) (β := 1)
      (ch := ⟨(8 * c + 2 * m) % 128, Nat.mod_lt _ (by decide)⟩) (by omega) (by simp only; omega)
      (by omega),
    outStage_eq (tok := 16 * t + row) (β := 0)
      (ch := ⟨(8 * c + (2 * m + 1)) % 128, Nat.mod_lt _ (by decide)⟩) (by omega)
      (by simp only; omega) (by omega),
    outStage_eq (tok := 16 * t + row) (β := 1)
      (ch := ⟨(8 * c + (2 * m + 1)) % 128, Nat.mod_lt _ (by decide)⟩) (by omega)
      (by simp only; omega) (by omega)]

/-! ## The element stores -/

/-- The blocks of a launch in terms of sequences and heads: block `h * N + s`. -/
theorem blockOf_mod {s h : ℕ} (hs : s < P.sequences) : blockOf P s h % P.sequences = s := by
  unfold blockOf
  rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hs]

theorem blockOf_div {s h : ℕ} (hs : s < P.sequences) : blockOf P s h / P.sequences = h := by
  unfold blockOf
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hs, Nat.zero_add]

/-- **The state at an element store, from the vector load of its chunk.** Thread `g` is the
store leader of the block of sequence `s` and head `h`; it was at the vector load before
position `k0` and is followed before position `k0 + 4 + i`, where it has an event; its reads
before that position returned the specified content of the output stage (`hread`, the premise
of `OutContent.elem`). Then it is at the `i`-th element store, the store's source register
holds the bfloat16 payload of output `i` of a chunk `c'` of a token `16 t' + row` of the
sequence, and if its event is a write, it is the two bytes of that output in global memory. -/
theorem chunk_state (F : Followed L mem0 X) (R : StoreRef P L X) (hblock : L.block = 192)
    {s h : ℕ} (hs : s < P.sequences) {k0 i : ℕ} {d0 d : D} {e : Event}
    (hg : storeLeader L (blockOf P s h) = g) (hi : i < 8)
    (hσ0 : stateAt (code L) X g k0 = some (some d0)) (hs0 : d0.site = .load 177)
    (hσ : stateAt (code L) X g (k0 + 4 + i) = some (some d))
    (he : X.get (g, k0 + 4 + i) = some e)
    (hread : ∀ j < k0 + 4 + i, ∀ (pcr : ℕ) (ar : Acc) (br : List (Option Byte)) (b off : ℕ),
      X.get (g, j) = some ⟨pcr, .rd ar br⟩ →
      ar.loc = outByte L (blockOf P s h) (stageOf b).val off → off + ar.size ≤ 4096 →
      okPolls ((Bar.storeFull (stageOf b)).loc L (blockOf P s h)) ((X.tr g).take j) =
        b / 2 + 1 →
      (∀ n < ar.size, 16 * b + (off + n) % 256 / 16 < P.length s) →
        br = (List.range ar.size).map fun n => outStage P s h b (off + n)) :
    ∃ t' row c', 16 * t' + row < P.length s ∧ d.site = .store ⟨10 + i, by omega⟩ ∧
      d.x (elemReg i) = .float .bf16 (chunkOut P s h (16 * t' + row) c' i) ∧
      ∀ pc a bs, e = ⟨pc, .wr a bs⟩ → a.size = 2 ∧
        ∃ v : Fin 128, v.val = 8 * c' + i ∧ a.loc = P.outLoc s h (16 * t' + row) v := by
  have hdiv : g / L.block = blockOf P s h := hg ▸ storeLeader_div hblock
  have hseq : seqOf P L g = s := by rw [seqOf, hdiv, blockOf_mod hs]
  have hhead : headOf P L g = h := by rw [headOf, hdiv, blockOf_div hs]
  obtain ⟨-, t', row, c', hrow, hc', hlive, hreads, hwrites⟩ := R.chunk g k0 d0 hσ0 hs0
  rw [hseq] at hlive
  have hgt := lt_threads F he
  have hlen : k0 + 4 + i < (X.tr g).length := (List.getElem?_eq_some_iff.mp he).1
  -- what each of the four reads returns
  have key : ∀ m < 4, ∀ (e : Event) (am : Acc) (bm : List (Option Byte)) (vm : Value),
      X.get (g, k0 + m) = some e → e.kind = .rd am bm → rebuild 3 bm = .ok vm →
      vm = bf16Pair (chunkOut P s h (16 * t' + row) c' (2 * m))
        (chunkOut P s h (16 * t' + row) c' (2 * m + 1)) := by
    intro m hm e am bm vm he hkind hvm
    obtain ⟨pce, ke⟩ := e
    simp only at hkind
    subst hkind
    obtain ⟨hsz, hloc, hpolls⟩ := hreads m hm pce am bm he
    have hb := hread (k0 + m) (by omega) pce am bm t' (16 * row + 256 * c' + 4 * m) he
      (by rw [hloc, hdiv]; rfl) (by omega)
      (by
        have hp := hpolls
        unfold storeFullBar at hp
        rw [hdiv] at hp
        exact hp)
      (fun n hn => by
        have : (16 * row + 256 * c' + 4 * m + n) % 256 / 16 = row := by omega
        omega)
    rw [hsz, outStage_chunk P s h t' hrow hm] at hb
    rw [hb, rebuild_pair] at hvm
    exact (Except.ok.inj hvm).symm
  -- the four reads
  obtain ⟨e0, he0⟩ := get_of_lt he (show k0 < k0 + 4 + i by omega)
  obtain ⟨e1, he1⟩ := get_of_lt he (show k0 + 1 < k0 + 4 + i by omega)
  obtain ⟨e2, he2⟩ := get_of_lt he (show k0 + 2 < k0 + 4 + i by omega)
  obtain ⟨e3, he3⟩ := get_of_lt he (show k0 + 3 < k0 + 4 + i by omega)
  obtain ⟨d1, hσ1⟩ := state_before F hgt hσ (show k0 + 1 ≤ k0 + 4 + i by omega)
  obtain ⟨d2, hσ2⟩ := state_before F hgt hσ (show k0 + 2 ≤ k0 + 4 + i by omega)
  obtain ⟨d3, hσ3⟩ := state_before F hgt hσ (show k0 + 3 ≤ k0 + 4 + i by omega)
  obtain ⟨d4, hσ4⟩ := state_before F hgt hσ (show k0 + 4 ≤ k0 + 4 + i by omega)
  obtain ⟨a0, b0, v0, hk0, hv0, rfl⟩ := chunk_step0 hs0 (next_some he0 hσ0 hσ1)
  obtain ⟨a1, b1, v1, hk1, hv1, rfl⟩ := chunk_step1 rfl (next_some he1 hσ1 hσ2)
  obtain ⟨a2, b2, v2, hk2, hv2, rfl⟩ := chunk_step2 rfl (next_some he2 hσ2 hσ3)
  obtain ⟨a3, b3, v3, hk3, hv3, hs4, hx4⟩ := chunk_step3 rfl (next_some he3 hσ3 hσ4)
  have h0 := key 0 (by omega) e0 a0 b0 v0 he0 hk0 hv0
  have h1 := key 1 (by omega) e1 a1 b1 v1 he1 hk1 hv1
  have h2 := key 2 (by omega) e2 a2 b2 v2 he2 hk2 hv2
  have h3 := key 3 (by omega) e3 a3 b3 v3 he3 hk3 hv3
  subst h0 h1 h2 h3
  -- the store
  obtain ⟨hsW, hxW⟩ := elem_prefix F hσ4 hs4 i hi d (by omega) hσ
  have hsrc : d.x (elemReg i) =
      .float .bf16 (chunkOut P s h (16 * t' + row) c' i) := by
    rw [hxW, hx4]
    refine (pair_unpacked _ d0.w d0.p d0.x (fun m => chunkOut P s h (16 * t' + row) c' (2 * m))
      (fun m => chunkOut P s h (16 * t' + row) c' (2 * m + 1)) i hi).trans ?_
    congr 1
    split_ifs with hpar
    · congr 1
      omega
    · congr 1
      omega
  refine ⟨t', row, c', hlive, hsW, hsrc, ?_⟩
  rintro pc a bs rfl
  obtain ⟨hsz, v0', hv0', hloc⟩ := hwrites ⟨i, hi⟩ pc a bs he
  rw [hseq, hhead] at hloc
  exact ⟨hsz, v0', hv0', hloc⟩

/-- **The field `elem` of `Protocol.OutContent`**: a write event of the store leader that
covers an output byte carries the byte of the bfloat16 payload of the specified output there,
given that the leader's earlier reads of live rows of the output buffers returned the specified
content of their tiles. -/
theorem out_elem (F : Followed L mem0 X) (R : StoreRef P L X) (hblock : L.block = 192)
    {s h t k i pc : ℕ} {a : Acc} {bs : List Byte} {v : Fin 128} (hs : s < P.sequences)
    (hh : h < P.heads) (_ht : t < P.length s) (hk : k < 2)
    (hw : X.get (storeLeader L (blockOf P s h), i) = some ⟨pc, .wr a bs⟩)
    (hc : a.Covers ((P.outLoc s h t v).at k))
    (hread : ∀ j < i, ∀ (pcr : ℕ) (ar : Acc) (br : List (Option Byte)) (b off : ℕ),
      X.get (storeLeader L (blockOf P s h), j) = some ⟨pcr, .rd ar br⟩ →
      ar.loc = outByte L (blockOf P s h) (stageOf b).val off → off + ar.size ≤ 4096 →
      okPolls ((Bar.storeFull (stageOf b)).loc L (blockOf P s h))
        ((X.tr (storeLeader L (blockOf P s h))).take j) = b / 2 + 1 →
      (∀ n < ar.size, 16 * b + (off + n) % 256 / 16 < P.length s) →
        br = (List.range ar.size).map fun n => outStage P s h b (off + n)) :
    wbyte a bs ((P.outLoc s h t v).at k) =
      some ((Value.float .bf16 (P.output s h t v)).byteAt k) := by
  generalize hgg : storeLeader L (blockOf P s h) = g at hw hread
  obtain ⟨k0, d0, ii, rfl, hσ0, hs0⟩ := R.elem g i pc a bs hw (hc.1.symm.trans rfl)
  obtain ⟨dW, hσW⟩ := state_of_wr F hw
  obtain ⟨t', row, c', -, hsW, hsrc, hwr⟩ :=
    chunk_state F R hblock hs hgg ii.isLt hσ0 hs0 hσW hw hread
  obtain ⟨hsz, v0', hv0', hloc⟩ := hwr pc a bs rfl
  obtain ⟨v', hv', rfl⟩ := elem_wr F ii.isLt hw hσW hsW
  rw [elem_store_ok hsrc] at hv'
  cases hv'
  have hout : chunkOut P s h (16 * t' + row) c' ii.val = P.output s h (16 * t' + row) v0' := by
    unfold chunkOut
    congr 1
    exact Fin.ext (by
      have := v0'.isLt
      simp only
      omega)
  obtain ⟨-, -, h3, h4⟩ := hc
  rw [hloc] at h3
  rw [hloc, hsz] at h4
  simp only [Params.outLoc, Loc.at] at h3 h4
  have hv2 := v.isLt
  have hv2' := v0'.isLt
  have hA : (firstToken P.length s + (16 * t' + row)) * P.heads + h =
      (firstToken P.length s + t) * P.heads + h := by omega
  have ht' : 16 * t' + row = t := by
    have := Nat.eq_of_mul_eq_mul_right (show 0 < P.heads by omega) (Nat.add_right_cancel hA)
    omega
  have hvv : v0' = v := Fin.ext (by omega)
  subst ht' hvv
  rw [wbyte, hloc, hout, toBytes_bf16]
  have e4 : ((P.outLoc s h (16 * t' + row) v0').at k).addr -
      (P.outLoc s h (16 * t' + row) v0').addr = k := by
    simp only [Params.outLoc, Loc.at]
    omega
  rw [e4]
  interval_cases k <;> rfl

end

end PTX.Kernels.FlashKdaFwd.Proof.Values.Ends

end
end

section

public section

/-!
# The data half of "no undefined behaviour" at the ends of the tile loop

An event of a thread is undefined behaviour (`⟨pc, .ub f⟩`) when its instruction faults; a
thread also stops being followed (`stateAt … = none`) when a local instruction after an event
faults, and its next event is then undefined behaviour. At the sites of the four stretches the
faults have two sources: the *control* (an address that is none, is misaligned or leaves the
window: the reference layer's part) and the *data* (a loaded value that does not rebuild, a
conversion or an unpack of a value of the wrong kind, a store of a value of the wrong width).
This file states the data half, per stretch, against the machine's own transitions.

* A, conversion load: `conv_load_not_ub` (the phase's claim, restated) and
  `Conversion.lean: conv_alive`: the successor is followed (the run `cvt.rn.bf16.f32` after
  the load does not fault).
* A, conversion store: `conv_store_wr`, `conv_store_not_ub`: the event is the write of the
  bfloat16 payload.
* B, carry load: `carry_not_ub` (the phase's claim) and `CarryLoad.lean: carry_load_ok`: the
  loaded bytes rebuild into the payload.
* C, final store: `final_store_wr`, `final_store_not_ub`: the event is the write of the
  binary32 payload.
* D, vector load: `chunk_alive`: when the four events are reads, the thread is followed
  through them and the four unpacks, to the first element store.
* D, element store: `elem_store_wr`, `elem_store_not_ub`: the event is the write of the
  bfloat16 payload of an output.

What is *not* here, because no data value is involved: that a load event is a read (a load
faults on its address only: `ConvRef.load` and `CarryRef.load` assert it, and `chunk_alive`
takes it as its hypothesis `hrds`), and the conditions of the pointer runs after a carry load
and after a final store (`Run.r766_cond`, …, `Run.r3133_cond`, …: the arithmetic of the next
address on the base pointer; `Proof/Thread/RunPtr.lean`). After a carry load the machine's
transition is `match ldVal .same 32 bs with | .ok v => across (pointer run condition) … |
.error _ => none`: `carry_load_ok` excludes the second branch.

The store statements combine the value half (the source register holds a payload of the
store's width) with the control half `StoreCtl` ("if the source converts, the event is the
write of its bytes").
-/

namespace PTX.Kernels.FlashKdaFwd.Proof.Values.Ends
open PTX PTX.Proof PTX.PCC PTX.Kernels.FlashKdaFwd.Frame PTX.WarpMatrix
open PTX.Kernels.FlashKdaFwd.Proof.Thread
open PTX.Kernels.FlashKdaFwd.Protocol (storeLeader blockOf stageOf outByte outStage Bar
  storeLeader_div cta_lt)

noncomputable section

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution} {g : ℕ}

/-- A write event is not undefined behaviour. -/
theorem wr_not_ub {e : Event} {pc : ℕ} {a : Acc} {bs : List Byte} (h : e = ⟨pc, .wr a bs⟩) :
    ∀ pc' f, e ≠ ⟨pc', .ub f⟩ := by
  rintro pc' f rfl
  cases h

/-- A read event is not undefined behaviour. -/
theorem rd_not_ub {e : Event} {pc : ℕ} {a : Acc} {bs : List (Option Byte)}
    (h : e = ⟨pc, .rd a bs⟩) : ∀ pc' f, e ≠ ⟨pc', .ub f⟩ := by
  rintro pc' f rfl
  cases h

/-! ## A. The conversion loop -/

/-- A conversion load is a read (`ConvRef.load`), so no undefined behaviour. -/
theorem conv_load_not_ub (R : ConvRef L X) {k : ℕ} {d : D} {e : Event} (j : Fin 10)
    (hσ : stateAt (code L) X g k = some (some d)) (hs : d.site = .load ⟨21 + j.val, by omega⟩)
    (he : X.get (g, k) = some e) : ∀ pc f, e ≠ ⟨pc, .ub f⟩ := by
  obtain ⟨el, -, a, bs, h, -⟩ := R.load g k d e j hσ hs he
  exact rd_not_ub h

/-- **A conversion store is the write of a bfloat16 payload of the initial state.** -/
theorem conv_store_wr (R : ConvRef L X) (C : StoreCtl L X) (hrd : EarlyRead P L X)
    (hb : L.sharedBase % 32 = 0) {k : ℕ} {d : D} {e : Event} (j : Fin 10)
    (hσ : stateAt (code L) X g k = some (some d)) (hs : d.site = .store ⟨j.val, by omega⟩)
    (he : X.get (g, k) = some e) :
    ∃ el < 16384, ∃ a, e = ⟨d.site.pc, .wr a
      (Value.float .bf16 (entry (initState P (g / L.block)) el)).toBytes⟩ := by
  obtain ⟨⟨k0, d0, rfl, hσ0, hs0⟩, hctl⟩ := C.conv g k d e j hσ hs he
  obtain ⟨e0, he0⟩ := get_of_lt he (Nat.lt_succ_self k0)
  obtain ⟨el, hel, d', hσ', -, hx, -⟩ := conv_alive (P := P) R hrd hb j hσ0 hs0 he0
  rw [hσ] at hσ'
  cases hσ'
  obtain ⟨a, ha⟩ := hctl _ (conv_store_ok hx)
  exact ⟨el, hel, a, ha⟩

/-- **A conversion store is not undefined behaviour.** -/
theorem conv_store_not_ub (R : ConvRef L X) (C : StoreCtl L X) (hrd : EarlyRead P L X)
    (hb : L.sharedBase % 32 = 0) {k : ℕ} {d : D} {e : Event} (j : Fin 10)
    (hσ : stateAt (code L) X g k = some (some d)) (hs : d.site = .store ⟨j.val, by omega⟩)
    (he : X.get (g, k) = some e) : ∀ pc f, e ≠ ⟨pc, .ub f⟩ := by
  obtain ⟨el, -, a, h⟩ := conv_store_wr (P := P) R C hrd hb j hσ hs he
  exact wr_not_ub h

/-! ## B. The carry loads -/

/-- A carry load is a read (`CarryRef.load`), so no undefined behaviour. -/
theorem carry_not_ub (R : CarryRef L X) {k : ℕ} {d : D} {e : Event} (j : Fin 128)
    (hg : g % L.block < 128) (hσ : stateAt (code L) X g k = some (some d))
    (hs : d.site = carrySite j.val) (he : X.get (g, k) = some e) :
    ∀ pc f, e ≠ ⟨pc, .ub f⟩ := by
  obtain ⟨a, bs, h, -⟩ := R.load g k d e j hg hσ hs he
  exact rd_not_ub h

/-! ## C. The final stores -/

/-- **A final store is the write of the binary32 payload of an entry of the final state.** -/
theorem final_store_wr (F : Followed L mem0 X) (R : FinalRef L X) (C : StoreCtl L X)
    (hfin : FinalCarries P L X) {k : ℕ} {d : D} {e : Event} (j : Fin 128)
    (hg : g % L.block < 128) (hσ : stateAt (code L) X g k = some (some d))
    (hs : d.site = finalSite j) (he : X.get (g, k) = some e) :
    ∃ a, e = ⟨d.site.pc, .wr a (Value.float .f32
      (entry (finalState P (g / L.block)) (carryElem j.val (g % L.block)))).toBytes⟩ :=
  C.final g k d e j hg hσ hs he _
    (final_store_ok F R hfin j hg (Nat.le_of_lt (List.getElem?_eq_some_iff.mp he).1) hσ hs)

/-- **A final store is not undefined behaviour.** -/
theorem final_store_not_ub (F : Followed L mem0 X) (R : FinalRef L X) (C : StoreCtl L X)
    (hfin : FinalCarries P L X) {k : ℕ} {d : D} {e : Event} (j : Fin 128)
    (hg : g % L.block < 128) (hσ : stateAt (code L) X g k = some (some d))
    (hs : d.site = finalSite j) (he : X.get (g, k) = some e) : ∀ pc f, e ≠ ⟨pc, .ub f⟩ := by
  obtain ⟨a, h⟩ := final_store_wr F R C hfin j hg hσ hs he
  exact wr_not_ub h

/-! ## D. The store path of a partial tile -/

/-- The block of a launched thread, as the block of a sequence and a head. -/
theorem block_eq (hblock : L.block = 192) (hgrid : L.grid = P.sequences * P.heads)
    (hgt : g < L.threads) :
    g / L.block % P.sequences < P.sequences ∧ g / L.block / P.sequences < P.heads ∧
      blockOf P (g / L.block % P.sequences) (g / L.block / P.sequences) = g / L.block := by
  have hc : g / L.block < P.sequences * P.heads := hgrid ▸ cta_lt hblock hgt
  have hN : 0 < P.sequences := Nat.pos_of_ne_zero fun h0 => by
    rw [h0, Nat.zero_mul] at hc
    exact Nat.not_lt_zero _ hc
  exact ⟨Nat.mod_lt _ hN, Nat.div_lt_of_lt_mul hc, Nat.div_add_mod' _ _⟩

/-- The standing read-back of the store leader, for a thread that is the leader of its
block. -/
theorem leaderReads_at (hrd : LeaderReads P L X) (hblock : L.block = 192)
    (hgrid : L.grid = P.sequences * P.heads) (hgt : g < L.threads)
    (hlead : g = storeLeader L (g / L.block)) :
    ∀ (j pcr : ℕ) (ar : Acc) (br : List (Option Byte)) (b off : ℕ),
      X.get (g, j) = some ⟨pcr, .rd ar br⟩ →
      ar.loc = outByte L (blockOf P (seqOf P L g) (headOf P L g)) (stageOf b).val off →
      off + ar.size ≤ 4096 →
      okPolls ((Bar.storeFull (stageOf b)).loc L (blockOf P (seqOf P L g) (headOf P L g)))
        ((X.tr g).take j) = b / 2 + 1 →
      (∀ n < ar.size, 16 * b + (off + n) % 256 / 16 < P.length (seqOf P L g)) →
        br = (List.range ar.size).map fun n =>
          outStage P (seqOf P L g) (headOf P L g) b (off + n) := by
  obtain ⟨hs, hh, hbl⟩ := block_eq (P := P) hblock hgrid hgt
  have h := hrd hs hh
  rw [hbl, ← hlead] at h
  intro j pcr ar br b off he hloc hsz hpolls hlive
  unfold seqOf headOf at hloc hpolls
  rw [hbl] at hloc hpolls
  exact h j pcr ar br b off he hloc hsz hpolls hlive

/-- **An element store is the write of the bfloat16 payload of an output.** -/
theorem elem_store_wr (F : Followed L mem0 X) (R : StoreRef P L X) (C : StoreCtl L X)
    (hrd : LeaderReads P L X) (hblock : L.block = 192) (hgrid : L.grid = P.sequences * P.heads)
    {k : ℕ} {d : D} {e : Event} (i : Fin 8) (hσ : stateAt (code L) X g k = some (some d))
    (hs : d.site = .store ⟨10 + i.val, by omega⟩) (he : X.get (g, k) = some e) :
    ∃ a tok c, tok < P.length (seqOf P L g) ∧ e = ⟨d.site.pc, .wr a
      (Value.float .bf16 (chunkOut P (seqOf P L g) (headOf P L g) tok c i.val)).toBytes⟩ := by
  obtain ⟨⟨k0, d0, rfl, hσ0, hs0⟩, hctl⟩ := C.elem g k d e i hσ hs he
  have hgt := lt_threads F he
  obtain ⟨hlead, -⟩ := R.chunk g k0 d0 hσ0 hs0
  obtain ⟨hsq, -, hbl⟩ := block_eq (P := P) hblock hgrid hgt
  have hread := leaderReads_at hrd hblock hgrid hgt hlead
  obtain ⟨t', row, c', hlive, -, hsrc, -⟩ := chunk_state F R hblock hsq
    (by
      have h1 := hlead.symm
      rw [← hbl] at h1
      exact h1) i.isLt hσ0 hs0 hσ he
    (fun j _ pcr ar br b off => hread j pcr ar br b off)
  obtain ⟨a, ha⟩ := hctl _ (elem_store_ok hsrc)
  exact ⟨a, _, c', hlive, ha⟩

/-- **An element store is not undefined behaviour.** -/
theorem elem_store_not_ub (F : Followed L mem0 X) (R : StoreRef P L X) (C : StoreCtl L X)
    (hrd : LeaderReads P L X) (hblock : L.block = 192) (hgrid : L.grid = P.sequences * P.heads)
    {k : ℕ} {d : D} {e : Event} (i : Fin 8) (hσ : stateAt (code L) X g k = some (some d))
    (hs : d.site = .store ⟨10 + i.val, by omega⟩) (he : X.get (g, k) = some e) :
    ∀ pc f, e ≠ ⟨pc, .ub f⟩ := by
  obtain ⟨a, tok, c, -, h⟩ := elem_store_wr F R C hrd hblock hgrid i hσ hs he
  exact wr_not_ub h

/-- **The thread is followed through the vector load and the four unpacks.** At the vector
load, when the next four events are reads (the control half: a load faults on its address
only), the bytes they return are pairs of bfloat16 payloads of outputs, so each rebuilds into
a pair, the four unpacks succeed, and four positions later the machine is at the first element
store with the eight outputs of the chunk in the source registers of the eight stores. -/
theorem chunk_alive (F : Followed L mem0 X) (R : StoreRef P L X) (hrd : LeaderReads P L X)
    (hblock : L.block = 192) (hgrid : L.grid = P.sequences * P.heads) {k0 : ℕ} {d0 : D}
    (hσ0 : stateAt (code L) X g k0 = some (some d0)) (hs0 : d0.site = .load 177)
    (hrds : ∀ m < 4, ∃ pc a bs, X.get (g, k0 + m) = some ⟨pc, .rd a bs⟩) :
    ∃ d4 tok c, stateAt (code L) X g (k0 + 4) = some (some d4) ∧ d4.site = .store 10 ∧
      ∀ i < 8, d4.x (elemReg i) =
        .float .bf16 (chunkOut P (seqOf P L g) (headOf P L g) tok c i) := by
  obtain ⟨pc0, a0, b0, he0⟩ := hrds 0 (by omega)
  obtain ⟨pc1, a1, b1, he1⟩ := hrds 1 (by omega)
  obtain ⟨pc2, a2, b2, he2⟩ := hrds 2 (by omega)
  obtain ⟨pc3, a3, b3, he3⟩ := hrds 3 (by omega)
  have hgt := lt_threads F he0
  obtain ⟨hlead, t', row, c', hrow, hc', hlive, hreads, -⟩ := R.chunk g k0 d0 hσ0 hs0
  obtain ⟨hsq, -, hbl⟩ := block_eq (P := P) hblock hgrid hgt
  have hread := leaderReads_at hrd hblock hgrid hgt hlead
  have hdiv : g / L.block = blockOf P (seqOf P L g) (headOf P L g) := hbl.symm
  -- what each of the four reads returns
  have key : ∀ m < 4, ∀ (pcm : ℕ) (am : Acc) (bm : List (Option Byte)),
      X.get (g, k0 + m) = some ⟨pcm, .rd am bm⟩ →
      rebuild 3 bm = .ok (bf16Pair
        (chunkOut P (seqOf P L g) (headOf P L g) (16 * t' + row) c' (2 * m))
        (chunkOut P (seqOf P L g) (headOf P L g) (16 * t' + row) c' (2 * m + 1))) := by
    intro m hm pcm am bm he
    obtain ⟨hsz, hloc, hpolls⟩ := hreads m hm pcm am bm he
    have hb := hread (k0 + m) pcm am bm t' (16 * row + 256 * c' + 4 * m) he
      (by rw [hloc, hdiv]; rfl) (by omega)
      (by
        have hp := hpolls
        unfold storeFullBar at hp
        rw [hdiv] at hp
        exact hp)
      (fun n hn => by
        have : (16 * row + 256 * c' + 4 * m + n) % 256 / 16 = row := by omega
        omega)
    rw [hsz, outStage_chunk P _ _ t' hrow hm] at hb
    rw [hb, rebuild_pair]
  obtain ⟨s0, w, p, x⟩ := d0
  cases hs0
  have hσ1 := (stateAt_step he0 hσ0).trans (chunk_next0 (key 0 (by omega) _ _ _ he0))
  have hσ2 := (stateAt_step he1 hσ1).trans (chunk_next1 (key 1 (by omega) _ _ _ he1))
  have hσ3 := (stateAt_step he2 hσ2).trans (chunk_next2 (key 2 (by omega) _ _ _ he2))
  obtain ⟨d4, hn, hs4, hx⟩ := chunk_next3 (L := L) (g := g) (w := w) (p := p) (x := x)
    (pc := pc3) (a := a3)
    (fun m => chunkOut P (seqOf P L g) (headOf P L g) (16 * t' + row) c' (2 * m))
    (fun m => chunkOut P (seqOf P L g) (headOf P L g) (16 * t' + row) c' (2 * m + 1))
    (key 3 (by omega) _ _ _ he3)
  refine ⟨d4, 16 * t' + row, c', (stateAt_step he3 hσ3).trans hn, hs4, fun i hi => ?_⟩
  rw [hx i hi]
  congr 1
  split_ifs with hpar
  · congr 1
    omega
  · congr 1
    omega

end

end PTX.Kernels.FlashKdaFwd.Proof.Values.Ends

end
end

section

public section

/-!
# Bridges to the value induction of the tile loop and to the reference layer

* `carriesHold_iff_holds`: the predicate `CarriesHold S tid val` of this directory ("the 128
  carry registers hold the state `S`") is the invariant of the tile loop at the first matrix
  instruction of a tile, `(tableAt 0).Holds x w l val` (`Proof/Values/Forms.lean`,
  `Contract.lean`), for arrays `x` whose carry is `S` (`x.carry k ch = S ch k`: the tile loop
  indexes the state by key feature first), warp `w = tid / 32` and lane `l = tid % 32`. So
  `carries_initial` is the base case `Val` at ordinal 0 of tile 0 up to the sites between the
  proxy fence 1401 and the first `ldmatrix`, and `FinalCarries` is the invariant at ordinal 0
  after the last tile, carried to the first final store.
  It rests on one evaluated check: the table of ordinal 0 lists exactly the carry registers of
  `carryTable`, each with the form `carry m bi q r` of its row (`tableAt_zero`).
* `swzAddr_eq_swzAbs`: the swizzle of this directory is the reference layer's `Ref.swzAbs`
  (`Proof/Ref/Swizzle.lean`), by definition.
-/

namespace PTX.Kernels.FlashKdaFwd.Proof.Values.Ends
open PTX PTX.PCC PTX.WarpMatrix
open PTX.Kernels.FlashKdaFwd.Math.Fragments (Inputs halfBase)

noncomputable section

/-- The swizzle of the generic pointers is the reference layer's. -/
theorem swzAddr_eq_swzAbs : swzAddr = Ref.swzAbs := rfl

/-- The carries with their forms, in the order of `carryTable`. -/
@[expose]
def carryForms : Table :=
  carryTable.map fun p => (p.1, Form.carry p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1)

/-- **The table of the tile loop at ordinal 0 is the table of the carries** (as sets). -/
theorem tableAt_zero : ((tableAt 0).all fun p => carryForms.contains p) = true ∧
    (carryForms.all fun p => (tableAt 0).contains p) = true := by
  decide +kernel

theorem exists_carryRow {q : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ} (hq : q ∈ carryTable) :
    ∃ j < 128, carryRow j = q := by
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hq
  have hn := List.mem_range.mp hj
  exact ⟨j, hn, ite_eq_left hn⟩

/-- **`CarriesHold` is the invariant of the tile loop at ordinal 0.** -/
theorem carriesHold_iff_holds {S : State} {tid : ℕ} {val : ℕ → Value} (ht : tid < 128)
    {x : Inputs}
    (hx : ∀ k ch (hk : k < 128) (hch : ch < 128), x.carry k ch = S ⟨ch, hch⟩ ⟨k, hk⟩) :
    CarriesHold S tid val ↔ (tableAt 0).Holds x (tid / 32) (tid % 32) val := by
  have hval : ∀ j < 128, x.carry (carryKey j tid) (carryChan j tid) =
      entry S (carryElem j tid) := fun j hj => by
    rw [hx _ _ (carryKey_lt hj) (carryChan_lt hj ht)]
    exact (entry_elemOf S ⟨_, carryChan_lt hj ht⟩ ⟨_, carryKey_lt hj⟩).symm
  constructor
  · intro h p hp
    have hp' : p ∈ carryForms := by
      simpa using List.all_eq_true.mp tableAt_zero.1 p hp
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp'
    obtain ⟨j, hj, rfl⟩ := exists_carryRow hq
    show val (carryReg j) = .float .f32 (x.carry (carryKey j tid) (carryChan j tid))
    rw [h j hj, hval j hj]
  · intro h j hj
    have hm : (carryReg j, Form.carry (carryRow j).2.1 (carryRow j).2.2.1 (carryRow j).2.2.2.1
        (carryRow j).2.2.2.2.1) ∈ tableAt 0 := by
      have : (carryReg j, Form.carry (carryRow j).2.1 (carryRow j).2.2.1 (carryRow j).2.2.2.1
          (carryRow j).2.2.2.2.1) ∈ carryForms :=
        List.mem_map.mpr ⟨carryRow j, carryRow_mem hj, rfl⟩
      simpa using List.all_eq_true.mp tableAt_zero.2 _ this
    have h1 : val (carryReg j) =
        .float .f32 (x.carry (carryKey j tid) (carryChan j tid)) := h _ hm
    rw [h1, hval j hj]

end

end PTX.Kernels.FlashKdaFwd.Proof.Values.Ends

end
end
